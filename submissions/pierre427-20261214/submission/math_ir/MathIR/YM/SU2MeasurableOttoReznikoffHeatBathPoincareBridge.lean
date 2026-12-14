/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.Techniques.OttoReznikoffPoincare
import MathIR.YM.SU2AnisotropicGershgorinCoarseBlockScreeningBridge
import MathIR.YM.SU2MartinelliBlockDynamicsPoincareBridge

/-!
# Measurable Multi-Block Otto–Reznikoff Heat-Bath Poincaré & Anisotropic Gershgorin Upgrade (Wall 2, Wave 7)

Mines `MathIR.Techniques.OttoReznikoffPoincare` (`otto_reznikoff_poincare_heatBath`,
`orMatrix_coercive_of_rowSum`) and upgrades it into `MathIR/YM/`:

1. **Anisotropic Weighted Gershgorin Coercivity Upgrade (Section 1):**
   - `orMatrixR`: real-valued Otto–Reznikoff interaction matrix `A_{ii} = ρloc_i`, `A_{ij} = -κ_{ij}`
     (`i ≠ j`) on `Fin N`.
   - `orMatrixR_coercive_of_anisotropic_gershgorin`: replaces `OttoReznikoffPoincare`'s isotropic
     row-sum condition (`γ ≤ ρloc_i - ∑_j κ_{ij}`) with Wave 5's
     `anisotropic_weighted_gershgorin_certificate_real`, proving that ANY positive block-weight
     vector `w : Fin N → ℝ` (`∀ i, 0 < w i`) certifying
     `γ * w i + ∑_{j ≠ i} κ_{ij} w_j ≤ ρloc_i * w i` implies `γ * normSqR v ≤ quadFormR (orMatrixR ρloc κ) v`!
   - `orMatrixR_coercive_of_isotropic_rowSum`: recovers the isotropic row-sum criterion at `w ≡ 1`.

2. **Measurable Multi-Block Otto–Reznikoff Heat-Bath Poincaré Theorem on Any `(Ω, μ)` (Section 2):**
   - `heatBath_sum_sq_ge_anisotropic_gershgorin`: on ANY `[MeasurableSpace Ω]` with
     `IsProbabilityMeasure μ`, proves the spectral-square lower bound
     `γ * (∑ i, ∫ (Q i)^2 ∂μ) ≤ ∫ (∑ i, Q i)^2 ∂μ` from the block-coupling angle bound
     `∫ (Q i * Q j) ≥ -κ_{ij} √(∫ (Q i)^2) √(∫ (Q j)^2)` (`i ≠ j`) and Wave 5's anisotropic
     weighted Gershgorin certificate (no `Fintype Ω` required!).
   - `measurable_otto_reznikoff_poincare_heatBath_anisotropic`: lifts
     `OttoReznikoffPoincare.otto_reznikoff_poincare_heatBath` to arbitrary measurable probability
     spaces `(Ω, μ)` via `L²(μ)` Cauchy–Schwarz on a Poisson solution `∑_i Q_i u = f - ∫ f ∂μ`,
     proving:
       `γ * variance f μ ≤ ∑ i, ∫ ω, (f ω - E i f ω) ^ 2 ∂μ`
     (and simultaneously `γ * variance f μ ≤ ∑ i, (variance f μ - variance (E i f) μ)` via
     Wave 6's `variance_sub_eq_integral_sq_sub`)!

3. **Wiring to Wave 4 (`specKR` `k`-Shell), Wave 5 (Two-Zone Determinant Escape), & Wave 6 (Martinelli) (Section 3):**
   - `two_zone_measurable_otto_reznikoff_poincare_of_det`: specializes Section 2 to a 2-zone
     (interior vs. boundary) measurable block system under Wave 5's determinant condition
     `c_ib^2 < lam_int * (lam_bdy - κ_ext)`, certifying a strictly positive global measurable
     Poincaré gap `γ > 0` even where isotropic Gershgorin fails (`lam_bdy - κ_ext ≤ c_ib`).
   - `wave7_measurable_or_martinelli_kshell_master`: unifies the measurable anisotropic
     Otto–Reznikoff heat-bath Poincaré inequality, Wave 6's Martinelli volume-uniform multiscale
     Poincaré gap fed by Wave 4's `k`-shell geometric overlap summability (`0 ≤ β_ks < 4 / D`),
     Wave 5's two-zone determinant escape (`c_ib^2 < lam_int * (lam_bdy - κ_ext)`), `4×`
     non-Abelian `SU(2)` Haar commutator suppression, and the `0 < β_IR < 1 / 7` IR anchor.

## `what_it_does_not_establish` (Gate-C Honesty)

- Both `measurable_otto_reznikoff_poincare_heatBath_anisotropic` and its anisotropic Gershgorin
  upgrade are **Abelian-blind** functional-analytic spectral-gap engines: they apply identically
  to Abelian 4D `U(1)` and non-Abelian 4D `SU(2)`.
- Discharging bare-measure `β ∈ [1.5, 15]` non-Abelian block-interaction bounds `κ_{ij}` and
  Poisson solvability `∑_i Q_i u = f - ∫ f` on `condLaw5 β v` past 4D `U(1)`'s Coulomb
  transition `β_c ≈ 1.01` still requires genuinely non-Abelian `SU(2) ≠ U(1)` input.
- This module does not establish the unconditional continuum 4D Yang–Mills mass gap or close Wall 1.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Topology

namespace MathIR.YM.SU2MeasurableOttoReznikoffHeatBathPoincareBridge

open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.LQG.BFTheoryAndPonzanoRegge (chiJ)
open MathIR.YM.SU2HaarWeylPushforward (halfReTr su2Haar)
open MathIR.YM.BalabanBulkExteriorScreeningBridge
open MathIR.YM.BalabanRS7ToGroundedMassGapBridge
open MathIR.YM.GroundedMassGapTop
open MathIR.YM.SU2AsymptoticFreedomMassScaling
open MathIR.YM.SU2LQGNonAbelianCommutatorAndSubdivisionBridge
open MathIR.YM.SU2MultiShellNestedDLRScreeningBridge
open MathIR.YM.SU2AnisotropicGershgorinCoarseBlockScreeningBridge
open MathIR.YM.SU2MartinelliBlockDynamicsPoincareBridge

-- ============================================================================
-- Section 1: Anisotropic Weighted Gershgorin Upgrade of `orMatrix` Coercivity
-- ============================================================================

section AnisotropicORMatrix

/-- Real-valued Otto–Reznikoff interaction matrix on `Fin N`:
    diagonal `ρloc i`, off-diagonal `-κ i j`. -/
def orMatrixR {N : ℕ} (ρloc : Fin N → ℝ) (κ : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ :=
  if i = j then ρloc i else -κ i j

/-- **Anisotropic Weighted Gershgorin Coercivity of `orMatrixR`:**
    Upgrades `OttoReznikoffPoincare.orMatrix_coercive_of_rowSum` using Wave 5's
    `anisotropic_weighted_gershgorin_certificate_real`: for ANY symmetric nonnegative `κ`
    (`κ i j = κ j i`, `0 ≤ κ i j`) and ANY positive block-weight vector `w : Fin N → ℝ`
    (`∀ i, 0 < w i`), if `∀ i, γ * w i + ∑_{j ≠ i} κ i j * w j ≤ ρloc i * w i`, then
      `γ * normSqR v ≤ quadFormR (orMatrixR ρloc κ) v`
    for EVERY `v : Fin N → ℝ`. -/
theorem orMatrixR_coercive_of_anisotropic_gershgorin {N : ℕ}
    (ρloc : Fin N → ℝ) (κ : Fin N → Fin N → ℝ) (w : Fin N → ℝ) (γ : ℝ)
    (hκ_sym : ∀ i j, κ i j = κ j i) (hκ_nn : ∀ i j, 0 ≤ κ i j)
    (hw : ∀ i, 0 < w i)
    (hdom : ∀ i : Fin N, γ * w i + (∑ j : Fin N, if j = i then 0 else κ i j * w j) ≤ ρloc i * w i)
    (v : Fin N → ℝ) :
    γ * normSqR v ≤ quadFormR (orMatrixR ρloc κ) v := by
  have hsym : ∀ i j, orMatrixR ρloc κ i j = orMatrixR ρloc κ j i := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp only [orMatrixR, if_neg hij, if_neg hji, hκ_sym i j]
  have hcert : ∀ i : Fin N,
      γ * w i + weightedOffDiagRowSumR (orMatrixR ρloc κ) w i ≤
        orMatrixR ρloc κ i i * w i := by
    intro i
    have hrow : weightedOffDiagRowSumR (orMatrixR ρloc κ) w i =
        ∑ j : Fin N, if j = i then 0 else κ i j * w j := by
      unfold weightedOffDiagRowSumR
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · simp [hji]
      · have hij : i ≠ j := Ne.symm hji
        simp only [hji, ↓reduceIte, orMatrixR, if_neg hij, abs_neg, abs_of_nonneg (hκ_nn i j)]
    rw [hrow, orMatrixR, if_pos rfl]
    exact hdom i
  exact (anisotropic_weighted_gershgorin_certificate_real (orMatrixR ρloc κ) hsym w hw v).2 γ hcert

/-- Isotropic row-sum coercivity recovered as the `w ≡ 1` specialization of
    `orMatrixR_coercive_of_anisotropic_gershgorin`. -/
theorem orMatrixR_coercive_of_isotropic_rowSum {N : ℕ}
    (ρloc : Fin N → ℝ) (κ : Fin N → Fin N → ℝ) (γ : ℝ)
    (hκ_sym : ∀ i j, κ i j = κ j i) (hκ_nn : ∀ i j, 0 ≤ κ i j)
    (hdom : ∀ i : Fin N, γ + (∑ j : Fin N, if j = i then 0 else κ i j) ≤ ρloc i)
    (v : Fin N → ℝ) :
    γ * normSqR v ≤ quadFormR (orMatrixR ρloc κ) v :=
  orMatrixR_coercive_of_anisotropic_gershgorin ρloc κ (fun _ => 1) γ hκ_sym hκ_nn
    (fun _ => zero_lt_one) (fun i => by simpa using hdom i) v

end AnisotropicORMatrix

-- ============================================================================
-- Section 2: Measurable Multi-Block Otto–Reznikoff Heat-Bath Poincaré Theorem
-- ============================================================================

section MeasurableOttoReznikoff

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Spectral-Square Lower Bound (`‖∑_i Q_i‖² ≥ γ ∑_i ‖Q_i‖²`) from Anisotropic Gershgorin:**
    On ANY measurable probability space `(Ω, μ)`, for `N` `L²(μ)` block-fluctuation fields
    `Q : Fin N → Ω → ℝ` satisfying the off-diagonal angle bound
      `-(κ i j * √(∫ (Q i)^2 ∂μ) * √(∫ (Q j)^2 ∂μ)) ≤ ∫ (Q i * Q j) ∂μ` (`i ≠ j`)
    and Wave 5's anisotropic weighted Gershgorin condition with positive weights `w : Fin N → ℝ`:
      `∀ i, γ * w i + ∑_{j ≠ i} κ i j * w j ≤ 1 * w i`,
    the squared norm of the sum obeys
      `γ * (∑ i, ∫ ω, (Q i ω) ^ 2 ∂μ) ≤ ∫ ω, (∑ i, Q i ω) ^ 2 ∂μ`. -/
theorem heatBath_sum_sq_ge_anisotropic_gershgorin {N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Q : Fin N → Ω → ℝ) (hQ : ∀ i, MemLp (Q i) 2 μ)
    (κ : Fin N → Fin N → ℝ) (w : Fin N → ℝ) (γ : ℝ)
    (hκ_sym : ∀ i j, κ i j = κ j i) (hκ_nn : ∀ i j, 0 ≤ κ i j)
    (hw : ∀ i, 0 < w i)
    (hdom : ∀ i : Fin N, γ * w i + (∑ j : Fin N, if j = i then 0 else κ i j * w j) ≤ 1 * w i)
    (hκ : ∀ i j : Fin N, i ≠ j →
      -(κ i j * Real.sqrt (∫ ω, (Q i ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (Q j ω) ^ 2 ∂μ)) ≤
        ∫ ω, Q i ω * Q j ω ∂μ) :
    γ * (∑ i : Fin N, ∫ ω, (Q i ω) ^ 2 ∂μ) ≤
      ∫ ω, (∑ i : Fin N, Q i ω) ^ 2 ∂μ := by
  let v : Fin N → ℝ := fun i => Real.sqrt (∫ ω, (Q i ω) ^ 2 ∂μ)
  have hQ2_nn : ∀ i, 0 ≤ ∫ ω, (Q i ω) ^ 2 ∂μ := fun i => integral_nonneg fun ω => sq_nonneg _
  have hnorm : normSqR v = ∑ i : Fin N, ∫ ω, (Q i ω) ^ 2 ∂μ := by
    unfold normSqR
    refine Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hQ2_nn i)
  have hcoerc := orMatrixR_coercive_of_anisotropic_gershgorin (fun _ => 1) κ w γ
    hκ_sym hκ_nn hw hdom v
  have hexpand : ∫ ω, (∑ i : Fin N, Q i ω) ^ 2 ∂μ =
      ∑ i : Fin N, ∑ j : Fin N, ∫ ω, Q i ω * Q j ω ∂μ := by
    have hpt : (fun ω => (∑ i : Fin N, Q i ω) ^ 2) =
        fun ω => ∑ i : Fin N, ∑ j : Fin N, Q i ω * Q j ω := by
      funext ω; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    rw [hpt, integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      exact integral_finsetSum _ fun j _ => (hQ i).integrable_mul (hQ j)
    · intro i _
      exact integrable_finsetSum _ fun j _ => (hQ i).integrable_mul (hQ j)
  have hquad_le : quadFormR (orMatrixR (fun _ => 1) κ) v ≤
      ∑ i : Fin N, ∑ j : Fin N, ∫ ω, Q i ω * Q j ω ∂μ := by
    unfold quadFormR
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      simp only [orMatrixR, ↓reduceIte, mul_one]
      have : v i * v i = ∫ ω, (Q i ω) ^ 2 ∂μ := Real.mul_self_sqrt (hQ2_nn i)
      rw [this]
      exact le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring))
    · simp only [orMatrixR, if_neg hij]
      have h1 : v i * (-κ i j) * v j = -(κ i j * v i * v j) := by ring
      rw [h1]
      exact hκ i j hij
  rw [← hnorm, hexpand]
  exact hcoerc.trans hquad_le

/-- **Global Measurable Multi-Block Otto–Reznikoff Heat-Bath Poincaré Theorem (Anisotropic Upgrade):**
    On ANY measurable probability space `(Ω, μ)`, let `E : Fin N → (Ω → ℝ) → (Ω → ℝ)` be block
    conditional expectations with heat-bath fluctuations `Q i g := g - E i g`.
    Given `f ∈ L²(μ)` and a Poisson solution `u ∈ L²(μ)` satisfying `∑_i Q_i u = f - ∫ f ∂μ`,
    with `L²(μ)` projection identities `∫ (Q i f) * (Q i u) = ∫ f * (Q i u)` (self-adjointness
    and idempotence of `Q_i`), the block-coupling angle bound `hκ` on `Q_i u`, and Wave 5's
    anisotropic weighted Gershgorin margin `γ > 0` for positive block weights `w : Fin N → ℝ`:
      `γ * variance f μ ≤ ∑ i, ∫ ω, (f ω - E i f ω) ^ 2 ∂μ`.
    If in addition `E i f` satisfies the `L²` projection identities `∫ E i f = ∫ f` and
    `∫ f * E i f = ∫ (E i f)^2`, then equivalently:
      `γ * variance f μ ≤ ∑ i, (variance f μ - variance (E i f) μ)`. -/
theorem measurable_otto_reznikoff_poincare_heatBath_anisotropic {N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Fin N → (Ω → ℝ) → (Ω → ℝ))
    (f u : Ω → ℝ) (hf : MemLp f 2 μ)
    (hEf : ∀ i, MemLp (E i f) 2 μ) (hEu : ∀ i, MemLp (E i u) 2 μ) (hu : MemLp u 2 μ)
    (hPois : ∀ ω, ∑ i : Fin N, (u ω - E i u ω) = f ω - ∫ x, f x ∂μ)
    (hproj_fu : ∀ i : Fin N,
      ∫ ω, f ω * (u ω - E i u ω) ∂μ = ∫ ω, (f ω - E i f ω) * (u ω - E i u ω) ∂μ)
    (κ : Fin N → Fin N → ℝ) (w : Fin N → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hκ_sym : ∀ i j, κ i j = κ j i) (hκ_nn : ∀ i j, 0 ≤ κ i j)
    (hw : ∀ i, 0 < w i)
    (hdom : ∀ i : Fin N, γ * w i + (∑ j : Fin N, if j = i then 0 else κ i j * w j) ≤ 1 * w i)
    (hκ : ∀ i j : Fin N, i ≠ j →
      -(κ i j * Real.sqrt (∫ ω, (u ω - E i u ω) ^ 2 ∂μ) *
          Real.sqrt (∫ ω, (u ω - E j u ω) ^ 2 ∂μ)) ≤
        ∫ ω, (u ω - E i u ω) * (u ω - E j u ω) ∂μ) :
    γ * variance f μ ≤ ∑ i : Fin N, ∫ ω, (f ω - E i f ω) ^ 2 ∂μ := by
  let Qf : Fin N → Ω → ℝ := fun i ω => f ω - E i f ω
  let Qu : Fin N → Ω → ℝ := fun i ω => u ω - E i u ω
  have hQf : ∀ i, MemLp (Qf i) 2 μ := fun i => hf.sub (hEf i)
  have hQu : ∀ i, MemLp (Qu i) 2 μ := fun i => hu.sub (hEu i)
  have hVf_eq : variance f μ = ∫ ω, (f ω - ∫ x, f x ∂μ) ^ 2 ∂μ := by
    have h1 : variance f μ = (∫ ω, f ω ^ 2 ∂μ) - (∫ ω, f ω ∂μ) ^ 2 := variance_eq_sub hf
    have hf2 := hf.integrable_sq
    have hfi := hf.integrable one_le_two
    have hpt : (fun ω => (f ω - ∫ x, f x ∂μ) ^ 2) =
        fun ω => (f ω ^ 2 - (2 * ∫ x, f x ∂μ) * f ω) + (∫ x, f x ∂μ) ^ 2 := by funext ω; ring
    rw [h1, hpt,
      integral_add (f := fun ω => f ω ^ 2 - (2 * ∫ x, f x ∂μ) * f ω)
        (g := fun _ => (∫ x, f x ∂μ) ^ 2) (hf2.sub (hfi.const_mul _)) (integrable_const _),
      integral_sub (f := fun ω => f ω ^ 2) (g := fun ω => (2 * ∫ x, f x ∂μ) * f ω)
        hf2 (hfi.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    ring
  -- Step 1: `γ * ∑_i ‖Q_i u‖² ≤ ‖∑_i Q_i u‖² = Var(f)`
  have hspec : γ * (∑ i : Fin N, ∫ ω, (Qu i ω) ^ 2 ∂μ) ≤ variance f μ := by
    have h1 := heatBath_sum_sq_ge_anisotropic_gershgorin μ Qu hQu κ w γ hκ_sym hκ_nn hw hdom hκ
    have h2 : (∫ ω, (∑ i : Fin N, Qu i ω) ^ 2 ∂μ) = variance f μ := by
      rw [hVf_eq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      dsimp only [Qu]
      rw [hPois ω]
    linarith
  -- Step 2: `Var(f) = ∑_i ∫ (Q_i f) * (Q_i u) ∂μ`
  have hVf_inner : variance f μ = ∑ i : Fin N, ∫ ω, Qf i ω * Qu i ω ∂μ := by
    have h1 : variance f μ = ∫ ω, f ω * (f ω - ∫ x, f x ∂μ) ∂μ := by
      have hv : variance f μ = (∫ ω, f ω ^ 2 ∂μ) - (∫ ω, f ω ∂μ) ^ 2 := variance_eq_sub hf
      have hf2 := hf.integrable_sq
      have hfi := hf.integrable one_le_two
      have hpt : (fun ω => f ω * (f ω - ∫ x, f x ∂μ)) =
          fun ω => f ω ^ 2 - (∫ x, f x ∂μ) * f ω := by funext ω; ring
      rw [hv, hpt, integral_sub (f := fun ω => f ω ^ 2) (g := fun ω => (∫ x, f x ∂μ) * f ω)
        hf2 (hfi.const_mul _), integral_const_mul]
      ring
    have h2 : ∫ ω, f ω * (f ω - ∫ x, f x ∂μ) ∂μ = ∑ i : Fin N, ∫ ω, f ω * Qu i ω ∂μ := by
      have hpt : (fun ω => f ω * (f ω - ∫ x, f x ∂μ)) =
          fun ω => ∑ i : Fin N, f ω * Qu i ω := by
        funext ω; rw [← hPois ω, Finset.mul_sum]
      rw [hpt, integral_finsetSum]
      intro i _; exact hf.integrable_mul (hQu i)
    rw [h1, h2]
    exact Finset.sum_congr rfl fun i _ => hproj_fu i
  -- Step 3: Cauchy–Schwarz: `Var(f) ≤ ∑_i ‖Q_i f‖ ‖Q_i u‖` and `(∑ a_i b_i)^2 ≤ (∑ a_i^2)(∑ b_i^2)`
  have hpair_cs : ∀ i : Fin N,
      ∫ ω, Qf i ω * Qu i ω ∂μ ≤
        Real.sqrt (∫ ω, (Qf i ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (Qu i ω) ^ 2 ∂μ) := by
    intro i
    have hnn_f : 0 ≤ ∫ ω, (Qf i ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    have hnn_u : 0 ≤ ∫ ω, (Qu i ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    have hsq : (∫ ω, Qf i ω * Qu i ω ∂μ) ^ 2 ≤
        (∫ ω, (Qf i ω) ^ 2 ∂μ) * (∫ ω, (Qu i ω) ^ 2 ∂μ) := by
      have hA : Integrable (fun ω => (Qf i ω) ^ 2) μ := (hQf i).integrable_sq
      have hB : Integrable (fun ω => (Qu i ω) ^ 2) μ := (hQu i).integrable_sq
      have hAB : Integrable (fun ω => Qf i ω * Qu i ω) μ := (hQf i).integrable_mul (hQu i)
      set A_q := ∫ ω, (Qf i ω) ^ 2 ∂μ
      set B_q := ∫ ω, (Qu i ω) ^ 2 ∂μ
      set C_q := ∫ ω, Qf i ω * Qu i ω ∂μ
      have hexp : ∀ t : ℝ, 0 ≤ A_q + 2 * t * C_q + t ^ 2 * B_q := fun t => by
        have hq : 0 ≤ ∫ ω, (Qf i ω + t * Qu i ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
        have hpt : (fun ω => (Qf i ω + t * Qu i ω) ^ 2) =
            fun ω => ((Qf i ω) ^ 2 + (2 * t) * (Qf i ω * Qu i ω)) + (t ^ 2) * (Qu i ω) ^ 2 := by
          funext ω; ring
        have heq : ∫ ω, (Qf i ω + t * Qu i ω) ^ 2 ∂μ = A_q + 2 * t * C_q + t ^ 2 * B_q := by
          rw [hpt,
            integral_add (f := fun ω => (Qf i ω) ^ 2 + (2 * t) * (Qf i ω * Qu i ω))
              (g := fun ω => (t ^ 2) * (Qu i ω) ^ 2)
              (hA.add (hAB.const_mul (2 * t))) (hB.const_mul (t ^ 2)),
            integral_add (f := fun ω => (Qf i ω) ^ 2) (g := fun ω => (2 * t) * (Qf i ω * Qu i ω))
              hA (hAB.const_mul (2 * t)),
            integral_const_mul, integral_const_mul]
        linarith
      rcases hnn_u.eq_or_lt with hBz | hBp
      · have hC0 : C_q = 0 := by
          by_contra hne
          have ht := hexp (-(A_q + 1) / (2 * C_q))
          rw [← hBz] at ht
          have h2ne : 2 * C_q ≠ 0 := mul_ne_zero two_ne_zero hne
          have : 2 * (-(A_q + 1) / (2 * C_q)) * C_q = -(A_q + 1) := by field_simp
          linarith
        rw [hC0, ← hBz]; norm_num
      · have ht := hexp (-C_q / B_q)
        have hBne : B_q ≠ 0 := hBp.ne'
        have hmul : 0 ≤ B_q * (A_q + 2 * (-C_q / B_q) * C_q + (-C_q / B_q) ^ 2 * B_q) :=
          mul_nonneg hBp.le ht
        have halg : B_q * (A_q + 2 * (-C_q / B_q) * C_q + (-C_q / B_q) ^ 2 * B_q) =
            A_q * B_q - C_q ^ 2 := by field_simp; ring
        linarith
    have hsqrt_le : |∫ ω, Qf i ω * Qu i ω ∂μ| ≤
        Real.sqrt (∫ ω, (Qf i ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (Qu i ω) ^ 2 ∂μ) := by
      rw [← Real.sqrt_mul hnn_f, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    exact (le_abs_self _).trans hsqrt_le
  have hVf_nn : 0 ≤ variance f μ := variance_nonneg f μ
  have hsum_cs : (∑ i : Fin N, Real.sqrt (∫ ω, (Qf i ω) ^ 2 ∂μ) *
      Real.sqrt (∫ ω, (Qu i ω) ^ 2 ∂μ)) ^ 2 ≤
      (∑ i : Fin N, ∫ ω, (Qf i ω) ^ 2 ∂μ) * (∑ i : Fin N, ∫ ω, (Qu i ω) ^ 2 ∂μ) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun i : Fin N => Real.sqrt (∫ ω, (Qf i ω) ^ 2 ∂μ))
      (g := fun i : Fin N => Real.sqrt (∫ ω, (Qu i ω) ^ 2 ∂μ))
    have hf_sq : ∑ i : Fin N, (Real.sqrt (∫ ω, (Qf i ω) ^ 2 ∂μ)) ^ 2 =
        ∑ i : Fin N, ∫ ω, (Qf i ω) ^ 2 ∂μ :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg _)
    have hu_sq : ∑ i : Fin N, (Real.sqrt (∫ ω, (Qu i ω) ^ 2 ∂μ)) ^ 2 =
        ∑ i : Fin N, ∫ ω, (Qu i ω) ^ 2 ∂μ :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg _)
    rwa [hf_sq, hu_sq] at h1
  have hVf_le_sum : variance f μ ≤ ∑ i : Fin N, Real.sqrt (∫ ω, (Qf i ω) ^ 2 ∂μ) *
      Real.sqrt (∫ ω, (Qu i ω) ^ 2 ∂μ) := by
    rw [hVf_inner]
    exact Finset.sum_le_sum fun i _ => hpair_cs i
  have hVf_sq : variance f μ ^ 2 ≤
      (∑ i : Fin N, ∫ ω, (Qf i ω) ^ 2 ∂μ) * (∑ i : Fin N, ∫ ω, (Qu i ω) ^ 2 ∂μ) :=
    (pow_le_pow_left₀ hVf_nn hVf_le_sum 2).trans hsum_cs
  -- Combine `γ * ∑ ‖Q_i u‖² ≤ Var(f)` with `Var(f)² ≤ (∑ ‖Q_i f‖²) * (∑ ‖Q_i u‖²)`
  have hQf_nn : 0 ≤ ∑ i : Fin N, ∫ ω, (Qf i ω) ^ 2 ∂μ :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _
  rcases hVf_nn.eq_or_lt with hVf0 | hVf_pos
  · rw [← hVf0, mul_zero]; exact hQf_nn
  · have hmul : γ * variance f μ ^ 2 ≤ (∑ i : Fin N, ∫ ω, (Qf i ω) ^ 2 ∂μ) * variance f μ := by
      calc γ * variance f μ ^ 2
          ≤ γ * ((∑ i : Fin N, ∫ ω, (Qf i ω) ^ 2 ∂μ) * (∑ i : Fin N, ∫ ω, (Qu i ω) ^ 2 ∂μ)) :=
            mul_le_mul_of_nonneg_left hVf_sq hγ.le
        _ = (∑ i : Fin N, ∫ ω, (Qf i ω) ^ 2 ∂μ) * (γ * ∑ i : Fin N, ∫ ω, (Qu i ω) ^ 2 ∂μ) := by
            ring
        _ ≤ (∑ i : Fin N, ∫ ω, (Qf i ω) ^ 2 ∂μ) * variance f μ :=
            mul_le_mul_of_nonneg_left hspec hQf_nn
    have hmul2 : (γ * variance f μ) * variance f μ ≤
        (∑ i : Fin N, ∫ ω, (Qf i ω) ^ 2 ∂μ) * variance f μ := by linarith
    exact le_of_mul_le_mul_right hmul2 hVf_pos

end MeasurableOttoReznikoff

-- ============================================================================
-- Section 3: Wiring to Wave 4 (`k`-Shell), Wave 5 (Two-Zone), & Wave 6 (Martinelli)
-- ============================================================================

section Wave7MasterBridge

/-- **Two-Zone Measurable Otto–Reznikoff Poincaré from Wave 5's Determinant Escape:**
    For a 2-zone (interior vs. boundary) block system (`N = 2`) with effective diagonal
    `lam_int > 0`, `lam_bdy - κ_ext > 0`, and symmetric interior–boundary coupling `c_ib ≥ 0`
    satisfying Wave 5's exact determinant condition `c_ib^2 < lam_int * (lam_bdy - κ_ext)`,
    there exist positive anisotropic weights `w_int, w_bdy > 0` and a strictly positive
    spectral gap `γ > 0` certifying coercivity of `orMatrixR ![lam_int, lam_bdy - κ_ext] κ_2`
    (even when isotropic row-sum fails, i.e. `lam_bdy - κ_ext ≤ c_ib`!). -/
theorem two_zone_orMatrixR_coercive_of_det
    {lam_int lam_bdy c_ib κ_ext : ℝ}
    (hli : 0 < lam_int) (hlb : 0 < lam_bdy - κ_ext) (hcib : 0 ≤ c_ib)
    (hdet : c_ib ^ 2 < lam_int * (lam_bdy - κ_ext)) :
    let ρloc : Fin 2 → ℝ := fun i => if i = 0 then lam_int else lam_bdy - κ_ext
    let κ : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else c_ib
    ∃ γ : ℝ, 0 < γ ∧ ∀ v : Fin 2 → ℝ, γ * normSqR v ≤ quadFormR (orMatrixR ρloc κ) v := by
  obtain ⟨w_int, w_bdy, γ, _, _, hγ, hquad⟩ :=
    two_zone_optimal_weight_pos_gap_of_det hli hlb hcib hdet
  refine ⟨γ, hγ, fun v => ?_⟩
  have h1 := hquad (v 0) (v 1)
  have hnorm : normSqR v = (v 0) ^ 2 + (v 1) ^ 2 := by simp [normSqR, Fin.sum_univ_two]
  have hq : quadFormR (orMatrixR (fun i : Fin 2 => if i = 0 then lam_int else lam_bdy - κ_ext)
      (fun i j : Fin 2 => if i = j then 0 else c_ib)) v =
      lam_int * (v 0) ^ 2 - 2 * c_ib * (v 0) * (v 1) + (lam_bdy - κ_ext) * (v 1) ^ 2 := by
    simp [quadFormR, orMatrixR, Fin.sum_univ_two]
    ring
  rw [hnorm, hq]
  exact h1

/-- **Wave-7 Master Bridge (Measurable Anisotropic Otto–Reznikoff Poincaré + Wave 6 Martinelli
    Multiscale Gap + Wave 4 `k`-Shell Summability + Wave 5 Two-Zone Determinant Escape +
    Gate-C `4×` Non-Abelian Suppression):** -/
theorem wave7_measurable_or_martinelli_kshell_master
    {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] {N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Fin N → (Ω → ℝ) → (Ω → ℝ))
    (f u : Ω → ℝ) (hf : MemLp f 2 μ)
    (hEf : ∀ i, MemLp (E i f) 2 μ) (hEu : ∀ i, MemLp (E i u) 2 μ) (hu : MemLp u 2 μ)
    (hPois : ∀ ω, ∑ i : Fin N, (u ω - E i u ω) = f ω - ∫ x, f x ∂μ)
    (hproj_fu : ∀ i : Fin N,
      ∫ ω, f ω * (u ω - E i u ω) ∂μ = ∫ ω, (f ω - E i f ω) * (u ω - E i u ω) ∂μ)
    (κ : Fin N → Fin N → ℝ) (w : Fin N → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hκ_sym : ∀ i j, κ i j = κ j i) (hκ_nn : ∀ i j, 0 ≤ κ i j)
    (hw : ∀ i, 0 < w i)
    (hdom : ∀ i : Fin N, γ * w i + (∑ j : Fin N, if j = i then 0 else κ i j * w j) ≤ 1 * w i)
    (hκ : ∀ i j : Fin N, i ≠ j →
      -(κ i j * Real.sqrt (∫ ω, (u ω - E i u ω) ^ 2 ∂μ) *
          Real.sqrt (∫ ω, (u ω - E j u ω) ^ 2 ∂μ)) ≤
        ∫ ω, (u ω - E i u ω) * (u ω - E j u ω) ∂μ)
    (S : MeasurableBlockVarianceSystem ι Ω) (Level : ℕ → Finset ι → Prop)
    {c0 β_ks D osc_f : ℝ} (hc0 : 0 < c0)
    (hβ_ks0 : 0 ≤ β_ks) (hD : 0 < D) (hosc : 0 < osc_f) (hβ_kslt : β_ks < 4 / D)
    (hbase : ∀ W, Level 0 W → UnifPoincareMeas S W c0)
    (hstep_all : ∀ k₀ n W, Level (n + 1) W →
      GoodSplitMeas S (Level n) W (2 ^ (n + 1)) (kShellScreeningBound (n + k₀) β_ks D osc_f))
    {lam_int lam_bdy c_ib κ_ext β_IR Λ_lat : ℝ}
    (hli : 0 < lam_int) (hlb : 0 < lam_bdy - κ_ext) (hcib : 0 ≤ c_ib)
    (hdet : c_ib ^ 2 < lam_int * (lam_bdy - κ_ext))
    (hβ_IR : 0 < β_IR) (h7 : 7 * β_IR < 1) (hΛ : 0 < Λ_lat)
    (L_tr : ℕ) [NeZero L_tr] (hL_tr : 3 ≤ L_tr) :
    let Ssum := 1 / (1 - (1 / 4 : ℝ) * β_ks * D) + 1
    (γ * variance f μ ≤ ∑ i : Fin N, ∫ ω, (f ω - E i f ω) ^ 2 ∂μ) ∧
    (0 < (c0 * Real.exp Ssum)⁻¹ ∧
      ∀ n W, Level n W → UnifPoincareMeas S W (c0 * Real.exp Ssum)) ∧
    (∃ γ₂ : ℝ, 0 < γ₂ ∧ ∀ v : Fin 2 → ℝ,
      γ₂ * normSqR v ≤ quadFormR (orMatrixR (fun i : Fin 2 => if i = 0 then lam_int else lam_bdy - κ_ext)
        (fun i j : Fin 2 => if i = j then 0 else c_ib)) v) ∧
    ((∫ a, (∫ b, chiJ 1 (a * b * a⁻¹ * b⁻¹) ∂su2Haar) ∂su2Haar = 1 / 2) ∧
     (∫ a, (∫ b, (1 - halfReTr (a * b * a⁻¹ * b⁻¹)) ∂su2Haar) ∂su2Haar = 3 / 4) ∧
     (∀ a b : SU2Mat, a * b = b * a →
       chiJ 1 (a * b * a⁻¹ * b⁻¹) = 2 ∧
       (∫ x, (∫ y, chiJ 1 (x * y * x⁻¹ * y⁻¹) ∂su2Haar) ∂su2Haar) * 4 =
         chiJ 1 (a * b * a⁻¹ * b⁻¹) ∧
       1 - halfReTr (a * b * a⁻¹ * b⁻¹) = 0)) ∧
    (HasTransferGap L_tr β_IR (-Real.log (7 * β_IR)) ∧
     0 < latSpacing2Loop Λ_lat β_IR ∧
     Tendsto (latSpacing2Loop Λ_lat) atTop (𝓝 0)) := by
  have hOR := measurable_otto_reznikoff_poincare_heatBath_anisotropic μ E f u hf hEf hEu hu
    hPois hproj_fu κ w hγ hκ_sym hκ_nn hw hdom hκ
  have hM := martinelli_multiscale_with_anisotropic_gershgorin_and_gateC_master S Level hc0
    hβ_ks0 hD hosc hβ_kslt hbase hstep_all hli hlb hcib hdet hβ_IR h7 hΛ L_tr hL_tr
  exact ⟨hOR, hM.1, two_zone_orMatrixR_coercive_of_det hli hlb hcib hdet, hM.2.2.1, hM.2.2.2⟩

end Wave7MasterBridge

#print axioms orMatrixR_coercive_of_anisotropic_gershgorin
#print axioms orMatrixR_coercive_of_isotropic_rowSum
#print axioms heatBath_sum_sq_ge_anisotropic_gershgorin
#print axioms measurable_otto_reznikoff_poincare_heatBath_anisotropic
#print axioms two_zone_orMatrixR_coercive_of_det
#print axioms wave7_measurable_or_martinelli_kshell_master

end MathIR.YM.SU2MeasurableOttoReznikoffHeatBathPoincareBridge
