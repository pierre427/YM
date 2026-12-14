/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MathIR.YM.BlockSpinWilsonLocalPlaquetteCompression
import MathIR.YM.BlockSpinCorrelatedGaussianTail

/-!
# Crossword Round 1 (Wave 8): Weakened Gaussian-Measure Tree-Integral Bridge (`S3 → S1 BKARTreeIntegralModel`)

Closes the exact analytic handoff between Session 3's concrete full-angle `SU(2)` Wilson vertex
derivatives (`BlockSpinWilsonSharpCutoffCompression`, `BlockSpinWilsonLocalPlaquetteCompression`)
and Session 1's `BlockSpinBKARVertexExpansion.BKARTreeIntegralModel` (`0 ≤ M₀ ≤ 1`, `C_vert > 0`,
per-vertex factor `∏ i, M₀ * C_vert ^ (deg i) * (deg i)!`).

### Key Mathematical Contributions
1. **Native `M₀ = 1` via Subtracted-Constant Cauchy Estimate (`abs_iteratedDeriv_real_le_of_entire_sub_one`):**
   For every `k ≥ 1` (and in any tree with `m ≥ 2` vertices, EVERY vertex has `treeDeg p i ≥ 1`!),
   `iteratedDeriv k g 0 = iteratedDeriv k (fun t => g t - 1) 0`. Bounding `‖W_cellC(z) - 1‖ ≤ 1`
   on `Metric.sphere 0 R` (via Mathlib's `Complex.norm_exp_sub_one_le` and a telescoping complexified
   Haar-Jacobian bound `‖cellHaarJacobianC z - 1‖ ≤ 1 / 100`) yields **`M₀ = 1` natively** — matching
   `BlockSpinBKARVertexExpansion.hasChebBKARTreeBound_of_bkarTreeIntegralModel`'s `0 ≤ M₀ ≤ 1`
   hypothesis with ZERO absorption loss into `C_vert`!

2. **Concrete `M₀ = 1` All-Order Mixed Partial Derivative Bounds:**
   - **Full 45-link Haar-weighted cell vertex (`abs_iteratedFDeriv_haarBoltzmann_rescaled_unitM0`):**
     For ALL `k ≥ 1`, ALL `β ≥ 3 × 10¹³`, ALL `a ∈ Ω_sf(sharpCutoff 1 β)`, and ALL `k`-tuples
     of unit-link directions `v : Fin k → CellFluct`:
       `|(1 / √β)^k * iteratedFDeriv ℝ k (cellWilsonHaarWeight S β) a v| ≤ 1 * (1 / 2)^k * k!`
     (**`M₀ = 1, C_vert = 1 / 2`**, so Session 1's `16 * C_vert ^ 2 = 4`!).
   - **Local per-plaquette Boltzmann vertex (`abs_iteratedFDeriv_plaquetteBoltzmann_rescaled_unitM0`):**
     For ALL `k ≥ 1`, ALL `β ≥ 4 × 10⁵`, ALL `a` with `∀ m, linkNorm (a m) ≤ sharpCutoff (1/4) β`,
     and ALL `k`-tuples `v : Fin k → Fin 4 → Fin 3 → ℝ`:
       `|(1 / √β)^k * iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a v| ≤ 1 * 1^k * k!`
     (**`M₀ = 1, C_vert = 1`**).

3. **Weakened Gaussian-Measure Integral Bounds (`∫_{Ω_sf} |(1/√β)^k D^k W(a)(v)| dμ(a)`):**
   - Proves unconditional `IntegrableOn` and exact integral bounds under **ANY probability measure `μ`**
     (`integral_abs_iteratedFDeriv_haarBoltzmann_rescaled_le`) and specifically under Session 3's
     **concrete correlated 135-dim Gaussian measure `correlatedCellGaussian A_s`**
     (`integral_correlatedCellGaussian_haarBoltzmann_rescaled_le`) for EVERY weakened BKAR covariance
     square-root `A_s : Matrix (Fin 135) (Fin 135) ℝ`!
   - Proves the exact **`m`-vertex tree-product integral bound (`prod_integral_haarBoltzmann_tree_le`)**
     matching `BlockSpinBKARVertexExpansion.BKARTreeIntegralModel` character-for-character with
     **`M₀ = 1, C_vert = 1 / 2`** at **`β ≥ 3 × 10¹³`**, so after merge `S1 + S3` snap together
     in ~10 lines!

### `what_it_does_not_establish` (Honest Scope Boundary)
- Proves the concrete single-cell and `m`-vertex product Gaussian-integral bounds
  `∏ i, ∫_{Ω_sf} |(1/√β)^(deg i) D^(deg i) W_cell(a)(v_i)| dμ_i(a) ≤ ∏ i, 1 * (1/2)^(deg i) * (deg i)!`
  under any family of weakened Gaussian probability measures `μ_i = correlatedCellGaussian (A_s i)`.
- Post-merge on `main` (where both `BlockSpinBKARVertexExpansion` from `coord-s1` and this module
  from `coord-s3` are simultaneously importable), instantiating `BKARTreeIntegralModel` for a
  concrete multi-cell BKAR forest amplitude `K` and invoking `su2_bare_bkar_vertex_kp_convergence`
  / `smeared_bkar_vertex_kp_convergence` is the ~10-line integration glue.
-/

namespace MathIR.YM.BlockSpinWilsonGaussianTreeIntegralBridge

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

/-! ## Section 1: Subtracted-Constant Cauchy Bridge (`M₀ = 1`) & Haar-Jacobian Deviation -/

/-- For `k ≥ 1`, subtracting a constant `1` does not change `iteratedDeriv k g 0`. -/
theorem iteratedDeriv_sub_const_eq {g : ℝ → ℝ} (c : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv k (fun t : ℝ => g t - c) 0 = iteratedDeriv k g 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [iteratedDeriv_succ', iteratedDeriv_succ']
  have hder : deriv (fun t : ℝ => g t - c) = deriv g := by
    funext t
    exact deriv_sub_const c
  rw [hder]

/-- **Subtracted-Constant Cauchy Derivative Bridge (`M₀ = 1` for `k ≥ 1`):**
    If `F : ℂ → ℂ` is entire, agrees with `g : ℝ → ℝ` on `ℝ`, and satisfies `‖F ζ - 1‖ ≤ M`
    on `Metric.sphere 0 R` (`R > 0`), then for ALL `k ≥ 1`:
      `|iteratedDeriv k g 0| ≤ M * (1 / R)^k * k!`. -/
theorem abs_iteratedDeriv_real_le_of_entire_sub_one
    {F : ℂ → ℂ} {g : ℝ → ℝ} (hF : Differentiable ℂ F)
    (hfg : ∀ t : ℝ, F (t : ℂ) = (g t : ℂ))
    {R M : ℝ} (hR : 0 < R)
    (hbound : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ‖F ζ - 1‖ ≤ M)
    {k : ℕ} (hk : 1 ≤ k) :
    |iteratedDeriv k g 0| ≤ M * (1 / R) ^ k * (k.factorial : ℝ) := by
  rw [← iteratedDeriv_sub_const_eq (1 : ℝ) hk]
  exact abs_iteratedDeriv_real_le_of_entire
    (F := fun ζ => F ζ - 1) (g := fun t => g t - 1)
    (hF.sub (differentiable_const 1))
    (fun t => by simp [hfg t])
    hR hbound k

/-- Single-link complexified Haar-Jacobian deviation from `1` on `cLinkNorm z ≤ 1/100`:
    `‖su2HaarJacobianC z - 1‖ ≤ 1 / 50000`. -/
theorem norm_su2HaarJacobianC_sub_one_le {z : Fin 3 → ℂ} (hz : cLinkNorm z ≤ 1 / 100) :
    ‖su2HaarJacobianC z - 1‖ ≤ 1 / 50000 := by
  unfold su2HaarJacobianC
  have hu_le : ‖cLinkSq z‖ ≤ 1 / 10000 := by
    calc ‖cLinkSq z‖ ≤ cLinkNorm z ^ 2 := norm_cLinkSq_le z
      _ ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ (cLinkNorm_nonneg z) hz 2
      _ = 1 / 10000 := by norm_num
  have hrem := norm_sincHalfSq_rem_le (by linarith : ‖cLinkSq z‖ ≤ 1)
  set w : ℂ := 2 * (sincHalfSq (cLinkSq z) - (1 / 2 : ℂ))
  have hw : ‖w‖ ≤ 1 / 120000 := by
    dsimp only [w]
    rw [norm_mul]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]; linarith
  have hsplit : (2 * sincHalfSq (cLinkSq z)) ^ 2 - 1 = 2 * w + w ^ 2 := by
    dsimp only [w]; ring
  rw [hsplit]
  calc ‖2 * w + w ^ 2‖ ≤ ‖(2 : ℂ) * w‖ + ‖w ^ 2‖ := norm_add_le _ _
    _ = 2 * ‖w‖ + ‖w‖ ^ 2 := by rw [norm_mul, norm_pow]; norm_num
    _ ≤ 2 * (1 / 120000) + (1 / 120000) ^ 2 := by nlinarith [norm_nonneg w]
    _ ≤ 1 / 50000 := by norm_num

/-- Telescoping finite-product deviation lemma on `ℂ`:
    if `‖f i - 1‖ ≤ ε` for all `i ∈ s` (`0 ≤ ε`), then `‖∏ i ∈ s, f i - 1‖ ≤ (1 + ε) ^ s.card - 1`. -/
theorem norm_finset_prod_sub_one_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) {ε : ℝ}
    (hε : 0 ≤ ε) (hf : ∀ i ∈ s, ‖f i - 1‖ ≤ ε) :
    ‖(∏ i ∈ s, f i) - 1‖ ≤ (1 + ε) ^ s.card - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hfa : ‖f a - 1‖ ≤ ε := hf a (Finset.mem_insert_self a s)
    have hfa_norm : ‖f a‖ ≤ 1 + ε := by
      have h1 : f a = 1 + (f a - 1) := by ring
      rw [h1]
      calc ‖(1 : ℂ) + (f a - 1)‖ ≤ ‖(1 : ℂ)‖ + ‖f a - 1‖ := norm_add_le _ _
        _ = 1 + ‖f a - 1‖ := by rw [norm_one]
        _ ≤ 1 + ε := by linarith
    have hs : ‖(∏ i ∈ s, f i) - 1‖ ≤ (1 + ε) ^ s.card - 1 :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hsplit : f a * (∏ i ∈ s, f i) - 1 = f a * ((∏ i ∈ s, f i) - 1) + (f a - 1) := by ring
    rw [hsplit]
    have h1 : 0 ≤ (1 + ε) ^ s.card - 1 := by
      have : (1 : ℝ) ≤ (1 + ε) ^ s.card := one_le_pow₀ (by linarith)
      linarith
    calc ‖f a * ((∏ i ∈ s, f i) - 1) + (f a - 1)‖
        ≤ ‖f a * ((∏ i ∈ s, f i) - 1)‖ + ‖f a - 1‖ := norm_add_le _ _
      _ = ‖f a‖ * ‖(∏ i ∈ s, f i) - 1‖ + ‖f a - 1‖ := by rw [norm_mul]
      _ ≤ (1 + ε) * ((1 + ε) ^ s.card - 1) + ε :=
          add_le_add (mul_le_mul hfa_norm hs (norm_nonneg _) (by linarith)) hfa
      _ = (1 + ε) ^ (s.card + 1) - 1 := by rw [pow_succ']; ring

/-- 45-link cell complexified Haar-Jacobian deviation from `1` on `∀ i, cLinkNorm (z i) ≤ 1/100`:
    `‖cellHaarJacobianC z - 1‖ ≤ 1 / 100` (and `‖cellHaarJacobianC z‖ ≤ 101 / 100`). -/
theorem norm_cellHaarJacobianC_sub_one_le {z : Fin 45 → Fin 3 → ℂ}
    (hz : ∀ i : Fin 45, cLinkNorm (z i) ≤ 1 / 100) :
    ‖cellHaarJacobianC z - 1‖ ≤ 1 / 100 ∧ ‖cellHaarJacobianC z‖ ≤ 101 / 100 := by
  have hsub : ‖cellHaarJacobianC z - 1‖ ≤ (1 + 1 / 50000 : ℝ) ^ 45 - 1 := by
    unfold cellHaarJacobianC
    simpa using norm_finset_prod_sub_one_le (Finset.univ : Finset (Fin 45))
      (fun i => su2HaarJacobianC (z i)) (by norm_num : (0 : ℝ) ≤ 1 / 50000)
      (fun i _ => norm_su2HaarJacobianC_sub_one_le (hz i))
  have hpow : (1 + 1 / 50000 : ℝ) ^ 45 - 1 ≤ 1 / 100 := by
    have h1 : (1 + 1 / 50000 : ℝ) ≤ Real.exp (1 / 50000 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 50000 : ℝ)]
    have h2 : (1 + 1 / 50000 : ℝ) ^ 45 ≤ Real.exp (45 / 50000 : ℝ) := by
      calc (1 + 1 / 50000 : ℝ) ^ 45
          ≤ (Real.exp (1 / 50000 : ℝ)) ^ 45 := pow_le_pow_left₀ (by positivity) h1 45
        _ = Real.exp ((45 : ℕ) * (1 / 50000 : ℝ)) := (Real.exp_nat_mul _ 45).symm
        _ = Real.exp (45 / 50000 : ℝ) := by norm_num
    have h3 : Real.exp (45 / 50000 : ℝ) - 1 ≤ 2 * (45 / 50000 : ℝ) := by
      have hc := Complex.norm_exp_sub_one_le (x := ((45 / 50000 : ℝ) : ℂ))
        (by rw [Complex.norm_real, Real.norm_eq_abs]; norm_num)
      rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [Real.add_one_le_exp (45 / 50000 : ℝ)]),
        abs_of_nonneg (by norm_num)] at hc
      exact hc
    linarith
  have hdev : ‖cellHaarJacobianC z - 1‖ ≤ 1 / 100 := le_trans hsub hpow
  refine ⟨hdev, ?_⟩
  have hsplit : cellHaarJacobianC z = 1 + (cellHaarJacobianC z - 1) := by ring
  rw [hsplit]
  calc ‖(1 : ℂ) + (cellHaarJacobianC z - 1)‖
      ≤ ‖(1 : ℂ)‖ + ‖cellHaarJacobianC z - 1‖ := norm_add_le _ _
    _ = 1 + ‖cellHaarJacobianC z - 1‖ := by rw [norm_one]
    _ ≤ 101 / 100 := by linarith

/-! ## Section 2: Native `M₀ = 1` Mixed-Derivative Bounds (Exact `BKARTreeIntegralModel` Match) -/

/-- **Native `M₀ = 1, C_vert = 1 / 2` All-Order Mixed Partial Derivative Bound (`β ≥ 3 × 10¹³`):**
    For ALL `k ≥ 1`, ALL `β ≥ 3 × 10¹³`, ALL `a ∈ Ω_sf(sharpCutoff 1 β)`, and ALL `k`-tuples
    of unit-link directions `v : Fin k → CellFluct`:
      `|(1 / √β)^k * iteratedFDeriv ℝ k (cellWilsonHaarWeight S β) a v| ≤ 1 * (1 / 2)^k * k!`.
    Directly satisfies `BlockSpinBKARVertexExpansion`'s `0 ≤ M₀ ≤ 1` constraint with `M₀ = 1`! -/
theorem abs_iteratedFDeriv_haarBoltzmann_rescaled_unitM0
    {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    {β : ℝ} (hβ : 3 * (10 : ℝ) ^ 13 ≤ β)
    {a : CellFluct} (ha : a ∈ cellSmallFieldDomain (sharpCutoff 1 β))
    {k : ℕ} (hk : 1 ≤ k) {v : Fin k → CellFluct}
    (hv : ∀ j : Fin k, ∀ i : Fin 45, linkNorm (v j i) ≤ 1) :
    |(1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (cellWilsonHaarWeight S β) a v| ≤
      1 * (1 / 2 : ℝ) ^ k * (k.factorial : ℝ) := by
  set β₀ : ℝ := 3 * (10 : ℝ) ^ 13
  have h27 : 27 ≤ β₀ := by dsimp only [β₀]; norm_num
  have hβp : 0 < β := by linarith
  have hrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβp
  have hlog₀ : Real.log β₀ ≤ 63 / 2 := by
    have h245 : β₀ ≤ (2 : ℝ) ^ 45 := by dsimp only [β₀]; norm_num
    have h := log_le_of_le_two_pow (by positivity : 0 < β₀) h245
    exact le_trans h (by norm_num)
  have hrtB : Real.sqrt (63 / 2 : ℝ) ≤ 57 / 10 := by
    have hsq : Real.sqrt (63 / 2 : ℝ) ^ 2 ≤ (57 / 10 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (63 / 2 : ℝ)]
  have hrtβ₀ : (5477225 : ℝ) ≤ Real.sqrt β₀ := by
    have h1 : (5477225 : ℝ) ^ 2 ≤ β₀ := by dsimp only [β₀]; norm_num
    calc (5477225 : ℝ) = Real.sqrt (5477225 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt β₀ := Real.sqrt_le_sqrt h1
  have hbase : (1 : ℝ) * Real.sqrt (63 / 2) + 6 ≤ 117 / 10 := by linarith
  have hbase_nn : 0 ≤ (1 : ℝ) * Real.sqrt (63 / 2) + 6 := by positivity
  -- Step 1: 1D rescaled ray bound with `‖F ζ - 1‖ ≤ 1` on `Metric.sphere 0 6` ⇒ `1 * (1/6)^k * k!`.
  have hray1d : ∀ w : CellFluct, (∀ i : Fin 45, linkNorm (w i) ≤ 1) →
      |iteratedDeriv k (fun t : ℝ => cellWilsonHaarWeight S β (a + (t / Real.sqrt β) • w)) 0| ≤
        1 * (1 / 6 : ℝ) ^ k * (k.factorial : ℝ) := by
    intro w hw
    set F : ℂ → ℂ := fun ζ =>
      cellWilsonHaarWeightC S β (fun i j => (a i j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (w i j : ℂ))
    have hF_diff : Differentiable ℂ F := by
      have hcomp : F = (fun z : ℂ => cellWilsonHaarWeightC S β
          (fun i j => (a i j : ℂ) + z * (w i j : ℂ))) ∘ (fun ζ : ℂ => ζ / (Real.sqrt β : ℂ)) := rfl
      rw [hcomp]
      exact (differentiable_cellWilsonHaarWeightC_ray S β a w).comp (differentiable_id.div_const _)
    have hfg : ∀ t : ℝ, F (t : ℂ) =
        ((cellWilsonHaarWeight S β (a + (t / Real.sqrt β) • w) : ℝ) : ℂ) := fun t => by
      dsimp only [F]
      have hrew : (fun i j => (a i j : ℂ) + ((t : ℂ) / (Real.sqrt β : ℂ)) * (w i j : ℂ)) =
          fun i j => (((a + (t / Real.sqrt β) • w) i j : ℝ) : ℂ) := by
        funext i j; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hrew, cellWilsonHaarWeightC_ofReal]
    have hbound : ∀ ζ ∈ Metric.sphere (0 : ℂ) 6, ‖F ζ - 1‖ ≤ 1 := by
      intro ζ hζ
      have hζ6 : ‖ζ‖ = 6 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      have hnorm_div : ‖ζ / (Real.sqrt β : ℂ)‖ = 6 / Real.sqrt β := by
        rw [norm_div, hζ6, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrt_pos]
      set r : ℝ := sharpCutoff 1 β + 6 / Real.sqrt β
      have hr0 : 0 ≤ r := add_nonneg (sharpCutoff_nonneg (by norm_num)) (by positivity)
      have hr_le := sharpRadius_le_of_le (c := 1) (R := 6) (by norm_num) (by norm_num) h27 hβ hlog₀
      have hr100 : r ≤ 1 / 100 := by
        have h1 := div_le_div_of_nonneg_right hbase (Real.sqrt_pos.mpr (by positivity : 0 < β₀)).le
        have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 117 / 10)
          (by norm_num : (0 : ℝ) < 5477225) hrtβ₀
        dsimp only [r]; linarith
      have hrq : r ≤ 1 / 4 := by linarith
      set z : Fin 45 → Fin 3 → ℂ := fun i j => (a i j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (w i j : ℂ)
      have hz : ∀ i : Fin 45, cLinkNorm (z i) ≤ r := by
        intro i
        have h1 := cLinkNorm_ray_le (a i) (w i) (ζ / (Real.sqrt β : ℂ))
        rw [hnorm_div] at h1
        have h2 := mul_le_mul_of_nonneg_left (hw i) (by positivity : 0 ≤ 6 / Real.sqrt β)
        dsimp only [r, z]; linarith [ha i]
      have ⟨hhaar_dev, hhaar_norm⟩ := norm_cellHaarJacobianC_sub_one_le (fun i => le_trans (hz i) hr100)
      have hrem := norm_cellWilsonActionRemC_le_sharp S hβp.le hr0 hrq z hz
      have hcube := beta_mul_sharpRadius_cube_le (c := 1) (R := 6) (by norm_num) (by norm_num) h27 hβ hlog₀
      have hrem_le : ‖cellWilsonActionRemC S β z‖ ≤ 2 / 5 := by
        have h1 := pow_le_pow_left₀ hbase_nn hbase 3
        have h2 := div_le_div_of_nonneg_right h1 (Real.sqrt_pos.mpr (by positivity : 0 < β₀)).le
        have h3 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (117 / 10 : ℝ) ^ 3)
          (by norm_num : (0 : ℝ) < 5477225) hrtβ₀
        have hnum : 1350 * ((117 / 10 : ℝ) ^ 3 / 5477225) ≤ 2 / 5 := by norm_num
        dsimp only [r] at hrem; linarith
      have hexp_dev : ‖Complex.exp (-(cellWilsonActionRemC S β z)) - 1‖ ≤ 4 / 5 := by
        have hle1 : ‖-(cellWilsonActionRemC S β z)‖ ≤ 1 := by rw [norm_neg]; linarith
        have hc := Complex.norm_exp_sub_one_le hle1
        rw [norm_neg] at hc
        linarith
      dsimp only [F, cellWilsonHaarWeightC]
      have hsplit : cellHaarJacobianC z * Complex.exp (-(cellWilsonActionRemC S β z)) - 1 =
          cellHaarJacobianC z * (Complex.exp (-(cellWilsonActionRemC S β z)) - 1) +
            (cellHaarJacobianC z - 1) := by ring
      rw [hsplit]
      calc ‖cellHaarJacobianC z * (Complex.exp (-(cellWilsonActionRemC S β z)) - 1) +
              (cellHaarJacobianC z - 1)‖
          ≤ ‖cellHaarJacobianC z * (Complex.exp (-(cellWilsonActionRemC S β z)) - 1)‖ +
              ‖cellHaarJacobianC z - 1‖ := norm_add_le _ _
        _ = ‖cellHaarJacobianC z‖ * ‖Complex.exp (-(cellWilsonActionRemC S β z)) - 1‖ +
              ‖cellHaarJacobianC z - 1‖ := by rw [norm_mul]
        _ ≤ (101 / 100) * (4 / 5) + 1 / 100 :=
            add_le_add (mul_le_mul hhaar_norm hexp_dev (norm_nonneg _) (by norm_num)) hhaar_dev
        _ ≤ 1 := by norm_num
    exact abs_iteratedDeriv_real_le_of_entire_sub_one hF_diff hfg (by norm_num : (0 : ℝ) < 6) hbound hk
  -- Step 2: Lift via `abs_iteratedFDeriv_le_of_ray_bound` (`3 / 6 = 1 / 2`, `M₀ = 1`)!
  set g : CellFluct → ℝ := fun x => cellWilsonHaarWeight S β (a + (1 / Real.sqrt β) • x)
  have hg_cd : ContDiff ℝ ω g :=
    (contDiff_cellWilsonHaarWeight S β).comp
      (contDiff_const.add ((contDiff_const : ContDiff ℝ ω (fun _ : CellFluct => (1 / Real.sqrt β))).smul contDiff_id))
  have hg_fderiv : iteratedFDeriv ℝ k g 0 v =
      (1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (cellWilsonHaarWeight S β) a v := by
    let L : CellFluct →L[ℝ] CellFluct := (1 / Real.sqrt β) • ContinuousLinearMap.id ℝ CellFluct
    have hcomp : g = (fun x => cellWilsonHaarWeight S β (a + x)) ∘ L := by
      funext x; simp [g, L]
    rw [hcomp]
    have hf_add : ContDiff ℝ ω (fun x : CellFluct => cellWilsonHaarWeight S β (a + x)) :=
      (contDiff_cellWilsonHaarWeight S β).comp (contDiff_const.add contDiff_id)
    have h1 := L.iteratedFDeriv_comp_right hf_add (0 : CellFluct) (i := k) (le_top : (k : WithTop ℕ∞) ≤ ω)
    rw [h1]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, L,
      smul_apply, ContinuousLinearMap.id_apply]
    rw [iteratedFDeriv_comp_add_left k a (0 : CellFluct), add_zero]
    rw [(iteratedFDeriv ℝ k (cellWilsonHaarWeight S β) a).map_smul_univ (fun _ => 1 / Real.sqrt β) v]
    simp [Finset.prod_const]
  rw [← hg_fderiv]
  have hlift := abs_iteratedFDeriv_le_of_ray_bound hg_cd (a := 0) (v := v)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 6)
    (fun hk0 => by omega)
    (fun hk0 ε => by
      have hrew : (fun t : ℝ => g (0 + t • (((k : ℝ)⁻¹) • ∑ j : Fin k, rademacherSign (ε j) • v j))) =
          fun t : ℝ => cellWilsonHaarWeight S β
            (a + (t / Real.sqrt β) • (((k : ℝ)⁻¹) • ∑ j : Fin k, rademacherSign (ε j) • v j)) := by
        funext t; dsimp only [g]
        rw [zero_add, smul_smul, show (1 / Real.sqrt β) * t = t / Real.sqrt β by ring]
      rw [hrew]
      exact hray1d _ (linkNorm_rademacher_avg_le_one hk0 hv ε))
  simpa [show (3 : ℝ) / 6 = 1 / 2 by norm_num] using hlift

/-- **Native `M₀ = 1, C_vert = 1` Per-Plaquette All-Order Mixed Partial Derivative Bound (`β ≥ 4 × 10⁵`):**
    For ALL `k ≥ 1`, ALL `β ≥ 4 × 10⁵`, ALL `a` with `∀ m, linkNorm (a m) ≤ sharpCutoff (1/4) β`,
    and ALL `k`-tuples `v : Fin k → Fin 4 → Fin 3 → ℝ` (`∀ j m, linkNorm (v j m) ≤ 1`):
      `|(1 / √β)^k * iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a v| ≤ 1 * (1 : ℝ)^k * k!`. -/
theorem abs_iteratedFDeriv_plaquetteBoltzmann_rescaled_unitM0
    (V : Fin 4 → SU2Quat) (hV : ∀ m : Fin 4, (V m).IsUnit)
    {β : ℝ} (hβ : 400000 ≤ β)
    {a : Fin 4 → Fin 3 → ℝ} (ha : ∀ m : Fin 4, linkNorm (a m) ≤ sharpCutoff (1 / 4) β)
    {k : ℕ} (hk : 1 ≤ k) {v : Fin k → Fin 4 → Fin 3 → ℝ}
    (hv : ∀ j : Fin k, ∀ m : Fin 4, linkNorm (v j m) ≤ 1) :
    |(1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a v| ≤
      1 * (1 : ℝ) ^ k * (k.factorial : ℝ) := by
  have hβp : 0 < β := by linarith
  have hrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβp
  have hlog : Real.log (400000 : ℝ) ≤ 133 / 10 := by
    have h := log_le_of_le_two_pow (n := 19) (by norm_num : (0 : ℝ) < 400000) (by norm_num)
    exact le_trans h (by norm_num)
  have hrt133 : Real.sqrt (133 / 10 : ℝ) ≤ 37 / 10 := by
    have hsq : Real.sqrt (133 / 10 : ℝ) ^ 2 ≤ (37 / 10 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (133 / 10 : ℝ)]
  have hrt400k : (632 : ℝ) ≤ Real.sqrt 400000 := by
    calc (632 : ℝ) = Real.sqrt (632 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt 400000 := Real.sqrt_le_sqrt (by norm_num)
  have hbase : (1 / 4 : ℝ) * Real.sqrt (133 / 10) + 3 ≤ 393 / 100 := by linarith
  have hbase_nn : 0 ≤ (1 / 4 : ℝ) * Real.sqrt (133 / 10) + 3 := by positivity
  have hray1d : ∀ w : Fin 4 → Fin 3 → ℝ, (∀ m : Fin 4, linkNorm (w m) ≤ 1) →
      |iteratedDeriv k (fun t : ℝ => plaquetteBoltzmannWeight V β (a + (t / Real.sqrt β) • w)) 0| ≤
        1 * (1 / 3 : ℝ) ^ k * (k.factorial : ℝ) := by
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
    have hbound : ∀ ζ ∈ Metric.sphere (0 : ℂ) 3, ‖F ζ - 1‖ ≤ 1 := by
      intro ζ hζ
      have hζ3 : ‖ζ‖ = 3 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      have hnorm_div : ‖ζ / (Real.sqrt β : ℂ)‖ = 3 / Real.sqrt β := by
        rw [norm_div, hζ3, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrt_pos]
      set r : ℝ := sharpCutoff (1 / 4) β + 3 / Real.sqrt β
      have hr0 : 0 ≤ r := add_nonneg (sharpCutoff_nonneg (by norm_num)) (by positivity)
      have hr_le := sharpRadius_le_of_le (c := 1 / 4) (R := 3) (by norm_num) (by norm_num)
        (by norm_num : (27 : ℝ) ≤ 400000) hβ hlog
      have hrq : r ≤ 1 / 4 := by
        have h1 := div_le_div_of_nonneg_right hbase (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 400000)).le
        have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 393 / 100)
          (by norm_num : (0 : ℝ) < 632) hrt400k
        dsimp only [r]; linarith
      have hz : ∀ m : Fin 4,
          cLinkNorm (fun j => (a m j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (w m j : ℂ)) ≤ r := by
        intro m
        have h1 := cLinkNorm_ray_le (a m) (w m) (ζ / (Real.sqrt β : ℂ))
        rw [hnorm_div] at h1
        have h2 := mul_le_mul_of_nonneg_left (hw m) (by positivity : 0 ≤ 3 / Real.sqrt β)
        dsimp only [r]; linarith [ha m]
      have hrem := norm_wilsonPlaquetteRemC_le_sharp V hV hr0 hrq hz
      have hcube := beta_mul_sharpRadius_cube_le (c := 1 / 4) (R := 3) (by norm_num) (by norm_num)
        (by norm_num : (27 : ℝ) ≤ 400000) hβ hlog
      have hrem_half : ‖-((β : ℂ) * wilsonPlaquetteRemC V
          (fun m j => (a m j : ℂ) + (ζ / (Real.sqrt β : ℂ)) * (w m j : ℂ)))‖ ≤ 1 / 2 := by
        rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβp.le]
        have h1 := pow_le_pow_left₀ hbase_nn hbase 3
        have h2 := div_le_div_of_nonneg_right h1 (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 400000)).le
        have h3 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (393 / 100 : ℝ) ^ 3)
          (by norm_num : (0 : ℝ) < 632) hrt400k
        have hnum : 5 * ((393 / 100 : ℝ) ^ 3 / 632) ≤ 1 / 2 := by norm_num
        have hm := mul_le_mul_of_nonneg_left hrem hβp.le
        dsimp only [r] at hm; linarith
      dsimp only [F, plaquetteBoltzmannWeightC]
      have hc := Complex.norm_exp_sub_one_le (by linarith : ‖-((β : ℂ) * wilsonPlaquetteRemC V _)‖ ≤ 1)
      linarith
    exact abs_iteratedDeriv_real_le_of_entire_sub_one hF_diff hfg (by norm_num : (0 : ℝ) < 3) hbound hk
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
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 3)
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
  simpa [show (3 : ℝ) / 3 = 1 by norm_num] using hlift

/-! ## Section 3: Weakened Gaussian-Measure Integral Bounds (`∫_{Ω_sf} |(1/√β)^k D^k W| dμ`) -/

/-- General probability-measure integral bound for any continuous function bounded on a
    measurable set `Ω`: proves both `IntegrableOn` and `∫ a in Ω, |h a| ∂μ ≤ B`. -/
theorem integral_abs_continuous_le_of_prob
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ]
    {Ω : Set E} (hΩ : MeasurableSet Ω)
    {h : E → ℝ} (hh : Continuous h) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ a ∈ Ω, |h a| ≤ B) :
    IntegrableOn (fun a => |h a|) Ω μ ∧
    ∫ a in Ω, |h a| ∂μ ≤ B := by
  have hmeas : AEStronglyMeasurable (fun a => |h a|) (μ.restrict Ω) :=
    (continuous_abs.comp hh).aestronglyMeasurable
  have hae : ∀ᵐ a ∂(μ.restrict Ω), ‖|h a|‖ ≤ B := by
    filter_upwards [ae_restrict_mem hΩ] with a ha
    rw [Real.norm_eq_abs, abs_abs]
    exact hbound a ha
  have hint : IntegrableOn (fun a => |h a|) Ω μ :=
    Integrable.of_bound hmeas B hae
  refine ⟨hint, ?_⟩
  have hle : ∫ a in Ω, |h a| ∂μ ≤ ∫ _a in Ω, B ∂μ := by
    apply integral_mono_ae hint (integrableOn_const (hs := measure_ne_top μ Ω))
    filter_upwards [ae_restrict_mem hΩ] with a ha
    exact hbound a ha
  rw [setIntegral_const, smul_eq_mul] at hle
  have hμΩ : μ.real Ω ≤ 1 := by
    calc μ.real Ω ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ Ω)
      _ = 1 := by simp [Measure.real]
  calc ∫ a in Ω, |h a| ∂μ ≤ μ.real Ω * B := hle
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right hμΩ hB
    _ = B := one_mul B

/-- Continuity of `a ↦ (1 / √β)^k * iteratedFDeriv ℝ k f a v` for `ContDiff ℝ ω f`. -/
theorem continuous_rescaled_iteratedFDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ω f) (β : ℝ) (k : ℕ) (v : Fin k → E) :
    Continuous (fun a : E => (1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k f a v) := by
  have hfd : Continuous (iteratedFDeriv ℝ k f) :=
    hf.continuous_iteratedFDeriv (le_top : (k : WithTop ℕ∞) ≤ ω)
  have heval : Continuous (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ => T v) :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ v |>.continuous
  exact continuous_const.mul (heval.comp hfd)

/-- `cellSmallFieldDomain δ` is closed (hence measurable) in `CellFluct`. -/
theorem measurableSet_cellSmallFieldDomain (δ : ℝ) :
    MeasurableSet (cellSmallFieldDomain δ) := by
  have hclosed : IsClosed (cellSmallFieldDomain δ) := by
    have heq : cellSmallFieldDomain δ = ⋂ i : Fin 45, {a : CellFluct | linkNorm (a i) ≤ δ} := by
      ext a; simp [cellSmallFieldDomain]
    rw [heq]
    apply isClosed_iInter
    intro i
    have hcont : Continuous (fun a : CellFluct => linkNorm (a i)) := by
      unfold linkNorm
      have h0 : Continuous (fun a : CellFluct => a i 0) := (continuous_apply 0).comp (continuous_apply i)
      have h1 : Continuous (fun a : CellFluct => a i 1) := (continuous_apply 1).comp (continuous_apply i)
      have h2 : Continuous (fun a : CellFluct => a i 2) := (continuous_apply 2).comp (continuous_apply i)
      exact Real.continuous_sqrt.comp (((h0.pow 2).add (h1.pow 2)).add (h2.pow 2))
    exact isClosed_le hcont continuous_const
  exact hclosed.measurableSet

/-- **Weakened Gaussian-Measure Integral Bound (All-45-Link Haar-Weighted Vertex, `M₀ = 1, C_vert = 1/2`):**
    For ANY probability measure `μ : Measure CellFluct` (in particular EVERY weakened BKAR Gaussian
    measure `dμ_{C(s)}`!), ALL `k ≥ 1`, ALL `β ≥ 3 × 10¹³`, and ALL unit-link direction tuples
    `v : Fin k → CellFluct`:
      `∫ a in Ω_sf(sharpCutoff 1 β), |(1 / √β)^k * iteratedFDeriv ℝ k (cellWilsonHaarWeight S β) a v| ∂μ`
      `  ≤ 1 * (1 / 2)^k * k!`. -/
theorem integral_abs_iteratedFDeriv_haarBoltzmann_rescaled_le
    {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    (μ : Measure CellFluct) [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : 3 * (10 : ℝ) ^ 13 ≤ β)
    {k : ℕ} (hk : 1 ≤ k) {v : Fin k → CellFluct}
    (hv : ∀ j : Fin k, ∀ i : Fin 45, linkNorm (v j i) ≤ 1) :
    IntegrableOn
      (fun a => |(1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (cellWilsonHaarWeight S β) a v|)
      (cellSmallFieldDomain (sharpCutoff 1 β)) μ ∧
    ∫ a in cellSmallFieldDomain (sharpCutoff 1 β),
        |(1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (cellWilsonHaarWeight S β) a v| ∂μ ≤
      1 * (1 / 2 : ℝ) ^ k * (k.factorial : ℝ) :=
  integral_abs_continuous_le_of_prob μ
    (measurableSet_cellSmallFieldDomain (sharpCutoff 1 β))
    (continuous_rescaled_iteratedFDeriv (contDiff_cellWilsonHaarWeight S β) β k v)
    (by positivity)
    (fun _ ha => abs_iteratedFDeriv_haarBoltzmann_rescaled_unitM0 S hβ ha hk hv)

/-- **Concrete Correlated 135-Dim Gaussian Instantiation (`correlatedCellGaussian A_s`):**
    Specializes `integral_abs_iteratedFDeriv_haarBoltzmann_rescaled_le` to ANY weakened BKAR
    covariance square-root `A_s : Matrix (Fin 135) (Fin 135) ℝ` (`C(s) = A_s * A_sᵀ`). -/
theorem integral_correlatedCellGaussian_haarBoltzmann_rescaled_le
    {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    (A_s : Matrix (Fin 135) (Fin 135) ℝ)
    {β : ℝ} (hβ : 3 * (10 : ℝ) ^ 13 ≤ β)
    {k : ℕ} (hk : 1 ≤ k) {v : Fin k → CellFluct}
    (hv : ∀ j : Fin k, ∀ i : Fin 45, linkNorm (v j i) ≤ 1) :
    ∫ a in cellSmallFieldDomain (sharpCutoff 1 β),
        |(1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (cellWilsonHaarWeight S β) a v|
        ∂(correlatedCellGaussian A_s) ≤
      1 * (1 / 2 : ℝ) ^ k * (k.factorial : ℝ) :=
  (integral_abs_iteratedFDeriv_haarBoltzmann_rescaled_le S (correlatedCellGaussian A_s) hβ hk hv).2

/-- **Weakened Gaussian-Measure Integral Bound (Local Per-Plaquette Vertex, `M₀ = 1, C_vert = 1`, `β ≥ 4 × 10⁵`):** -/
theorem integral_abs_iteratedFDeriv_plaquetteBoltzmann_rescaled_le
    (V : Fin 4 → SU2Quat) (hV : ∀ m : Fin 4, (V m).IsUnit)
    (μ : Measure (Fin 4 → Fin 3 → ℝ)) [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : 400000 ≤ β)
    {k : ℕ} (hk : 1 ≤ k) {v : Fin k → Fin 4 → Fin 3 → ℝ}
    (hv : ∀ j : Fin k, ∀ m : Fin 4, linkNorm (v j m) ≤ 1) :
    ∫ a in {a : Fin 4 → Fin 3 → ℝ | ∀ m : Fin 4, linkNorm (a m) ≤ sharpCutoff (1 / 4) β},
        |(1 / Real.sqrt β) ^ k * iteratedFDeriv ℝ k (plaquetteBoltzmannWeight V β) a v| ∂μ ≤
      1 * (1 : ℝ) ^ k * (k.factorial : ℝ) := by
  have hmeas : MeasurableSet {a : Fin 4 → Fin 3 → ℝ | ∀ m : Fin 4, linkNorm (a m) ≤ sharpCutoff (1 / 4) β} := by
    have heq : {a : Fin 4 → Fin 3 → ℝ | ∀ m : Fin 4, linkNorm (a m) ≤ sharpCutoff (1 / 4) β} =
        ⋂ m : Fin 4, {a : Fin 4 → Fin 3 → ℝ | linkNorm (a m) ≤ sharpCutoff (1 / 4) β} := by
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
    (fun _ ha => abs_iteratedFDeriv_plaquetteBoltzmann_rescaled_unitM0 V hV hβ ha hk hv)).2

/-! ## Section 4: Exact `m`-Vertex Tree-Product Handoff (Matches `BKARTreeIntegralModel` 100% Identically) -/

/-- **Headline `m`-Vertex Tree-Product Gaussian-Integral Bound (`M₀ = 1, C_vert = 1 / 2`, `β ≥ 3 × 10¹³`):**
    Matches `BlockSpinBKARVertexExpansion.BKARTreeIntegralModel`'s per-vertex product factor
      `∏ i : Fin m, M₀ * C_vert ^ (deg i) * (Nat.factorial (deg i) : ℝ)`
    character-for-character with `M₀ = 1` and `C_vert = 1 / 2` (so Session 1's `16 * C_vert ^ 2 = 4`!),
    for ANY `m`-vertex tree degree profile `deg : Fin m → ℕ` with `∀ i, 1 ≤ deg i` (every vertex
    of any tree on `m ≥ 2` vertices has `treeDeg p i ≥ 1`!), ANY family of weakened Gaussian
    probability measures `μ : Fin m → Measure CellFluct` (e.g., `correlatedCellGaussian (A_s i)`),
    and ANY family of unit-link derivative direction tuples `v i : Fin (deg i) → CellFluct`. -/
theorem prod_integral_haarBoltzmann_tree_le
    {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    {m : ℕ} (deg : Fin m → ℕ) (hdeg : ∀ i : Fin m, 1 ≤ deg i)
    (μ : Fin m → Measure CellFluct) [∀ i, IsProbabilityMeasure (μ i)]
    {β : ℝ} (hβ : 3 * (10 : ℝ) ^ 13 ≤ β)
    (v : ∀ i : Fin m, Fin (deg i) → CellFluct)
    (hv : ∀ i : Fin m, ∀ j : Fin (deg i), ∀ l : Fin 45, linkNorm (v i j l) ≤ 1) :
    (∏ i : Fin m,
        ∫ a in cellSmallFieldDomain (sharpCutoff 1 β),
          |(1 / Real.sqrt β) ^ (deg i) *
            iteratedFDeriv ℝ (deg i) (cellWilsonHaarWeight S β) a (v i)| ∂(μ i)) ≤
      ∏ i : Fin m, (1 : ℝ) * (1 / 2 : ℝ) ^ (deg i) * (Nat.factorial (deg i) : ℝ) := by
  apply Finset.prod_le_prod
  · intro i _
    exact setIntegral_nonneg (measurableSet_cellSmallFieldDomain (sharpCutoff 1 β))
      (fun _ _ => abs_nonneg _)
  · intro i _
    exact (integral_abs_iteratedFDeriv_haarBoltzmann_rescaled_le S (μ i) hβ (hdeg i) (hv i)).2

/-! ## Section 5: Left-Handed / Right-Handed `SU(2)` Convention Isomorphism (`S3 SU2Quat ≃* S1 SU2`) -/

/-- Left-handed quaternion multiplication (`i *ₗ j = -k`), matching `coord-s1`'s
    `SU2WilsonMeasureAndGauge.SU2` convention. -/
def mulLeftHanded (p q : SU2Quat) : SU2Quat :=
  ⟨p.w * q.w - p.x * q.x - p.y * q.y - p.z * q.z,
   p.w * q.x + p.x * q.w - p.y * q.z + p.z * q.y,
   p.w * q.y + p.x * q.z + p.y * q.w - p.z * q.x,
   p.w * q.z - p.x * q.y + p.y * q.x + p.z * q.w⟩

/-- Exact group isomorphism `Φ(w, x, y, z) = (w, -x, -y, -z)` (= `SU2Quat.conj`) between
    `coord-s3`'s right-handed `SU2Quat` (`i * j = +k`) and `coord-s1`'s left-handed `SU2`
    (`i *ₗ j = -k`), preserving `w = halfTr`, `normSq`, `IsUnit`, and Lie-algebra norm `‖a‖`. -/
theorem su2Quat_conj_is_leftHanded_iso (p q : SU2Quat) :
    (p * q).conj = mulLeftHanded p.conj q.conj := by
  ext <;> simp [show ∀ a b : SU2Quat, a * b = SU2Quat.mul a b from fun _ _ => rfl,
    SU2Quat.mul, SU2Quat.conj, mulLeftHanded] <;> ring

theorem su2Quat_conj_preserves_w (q : SU2Quat) : q.conj.w = q.w := rfl

theorem su2Quat_conj_preserves_normSq (q : SU2Quat) : q.conj.normSq = q.normSq :=
  SU2Quat.normSq_conj q

theorem su2Quat_conj_su2Exp (a : Fin 3 → ℝ) : (su2Exp a).conj = su2Exp (-a) := by
  unfold su2Exp SU2Quat.conj
  simp [linkNorm_neg]

end MathIR.YM.BlockSpinWilsonGaussianTreeIntegralBridge
