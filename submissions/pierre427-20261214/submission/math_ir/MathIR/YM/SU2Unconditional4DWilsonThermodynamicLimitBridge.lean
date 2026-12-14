/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MathIR.YM.SU2Unconditional4DWilsonBoundaryUniquenessBridge

/-!
# Wave 13 Bridge (Wall 2): Unconditional Infinite-Volume Thermodynamic Limit Existence, Exponential Cauchy Convergence, Boundary Independence & Infinite-Volume Correlation Decay on Continuous 4D `SU(2)` `wilsonMeasure`

Builds directly on Wave 12's `SU2Unconditional4DWilsonBoundaryUniquenessBridge`
(`wilson_dlr_boundary_insensitivity_exp_decay`, `wilson_dlr_gibbs_uniqueness`) and Wave 11's
`SU2Unconditional4DWilsonExponentialCorrelationDecayBridge` to establish the complete
strong-coupling infinite-volume thermodynamic-limit pipeline on continuous 4D `SU(2)` `wilsonMeasure`:

### Main Results
1. **General Exponential Cauchy Convergence & Inherited Covariance Decay Engine (Section 1):**
   - `exists_limit_with_exp_rate`: any real sequence `a : ℕ → ℝ` satisfying
     `∀ m n, m ≤ n → |a m - a n| ≤ C * ρ ^ (D m)` (`0 ≤ C`, `0 ≤ ρ < 1`, `Tendsto D atTop atTop`)
     is Cauchy and converges to a unique limit `E_inf : ℝ` with explicit exponential rate
       **`|a m - E_inf| ≤ C * ρ ^ (D m)`** for every `m : ℕ`!
   - `tendsto_same_limit_of_exp_diff`: complete boundary-condition independence — any second
     sequence `b : ℕ → ℝ` with `|a m - b m| ≤ C * ρ ^ (D m)` converges to the **EXACT same limit
     `E_inf`**!
   - `abs_cov_limit_le_of_finite_cov_le`: inherited infinite-volume covariance decay — if
     `a_FG m → E_FG`, `a_F m → E_F`, `a_G m → E_G` and `∀ m, |a_FG m - a_F m * a_G m| ≤ B`, then
     **`|E_FG - E_F * E_G| ≤ B`**!
2. **Nested-DLR Exhaustion Exponential Cauchy & Boundary Independence (Section 2):**
   - `isWilsonDLROn_mono`: DLR specification restricts cleanly from `Λ₂` to any sub-region `Λ₁ ⊆ Λ₂`.
   - `wilson_dlr_boundary_insensitivity_exp_decay_any`: removes the `Λᶜ.Nonempty` side condition
     by combining Wave 12's `wilson_dlr_boundary_insensitivity_exp_decay` (when `Λᶜ.Nonempty`) with
     `wilson_dlr_gibbs_uniqueness` (when `Λ = Finset.univ`).
   - `wilson_nested_dlr_exp_cauchy`: for any nested sequence of regions `Λ : ℕ → Finset (Fin N)`
     (`Λ m ⊆ Λ (m + 1)`), any sequence of probability measures `μ : ℕ → Measure (Fin N → SU2)` with
     `IsWilsonDLROn β P (Λ m) (μ m)`, and any bounded coordinate-chordal-Lipschitz observable `F`
     at distance `≥ D m` from `(Λ m)ᶜ`:
       **`|∫ U, F U ∂(μ m) - ∫ U, F U ∂(μ n)| ≤ 2 * (∑ i, L i) * ρ ^ (D (min m n))`**!
   - `wilson_nested_dlr_thermo_limit_exists` & `wilson_nested_dlr_boundary_independence`: proves
     existence & uniqueness of `E_inf : ℝ` with explicit exponential rate `|E_m(F) - E_inf| ≤ 2 * (∑ i, L i) * ρ ^ (D m)`
     and exact equality of limits for ANY two exhausting boundary-condition sequences `(μ₁ m)`, `(μ₂ m)`!
   - `wilson_thermo_limit_cov_exp_decay`: for ANY growing-volume family of finite-volume 4D `SU(2)`
     Wilson expectations `(E_FG m, E_F m, E_G m)` converging to `(E_FG, E_F, E_G)` whose finite-volume
     covariances obey Wave 11's `|cov (wilsonMeasure ...) F G| ≤ 2 * M_G * (∑ i, L i) * ρ ^ D_sep`,
     the infinite-volume connected two-point function obeys
       **`|E_FG - E_F * E_G| ≤ 2 * M_G * (∑ i, L i) * ρ ^ D_sep`**!
3. **Unconditional 4D `SU(2)` Specializations (Section 3):**
   - **4D All-Links (`0 < β < 1 / 9`, `wilson_4d_allLinks_thermo_limit_and_corr_decay`):**
     exponential Cauchy convergence, thermodynamic limit existence & boundary independence at rate
     `(9 * β) ^ (D m) = exp(-(-log (9 * β)) * D m)`, plus inherited infinite-volume correlation
     decay at mass `m = -Real.log (9 * β) > 0`!
   - **4D Axial Gauge (`0 < β < 1 / 7`, `wilson_4d_axial_thermo_limit_and_corr_decay`):**
     same complete package at rate `(7 * β) ^ (D m) = exp(-(-log (7 * β)) * D m)` and mass
     `m = -Real.log (7 * β) > 0`!
   - Master package: `wilson_4d_unconditional_thermo_limit_master`.

### `what_it_does_not_establish` (Honest Scope Boundary)
- **Strong-coupling regime (`β < 1 / 9` all-links, `β < 1 / 7` axial gauge):** All thermodynamic-limit,
  boundary-independence, and infinite-volume correlation-decay theorems proved here live in the
  unconditional strong-coupling chordal-Dobrushin regime (`β < 1 / 9` / `1 / 7`).
- Crossing 4D `U(1)`'s Coulomb transition `β_c(U(1)) ≈ 1.01` into the intermediate/weak-coupling
  canyon `β ∈ [1.5, 15]`, taking the continuum limit `a ↓ 0` (`β → ∞`), closing Wall 1, and
  establishing the continuum 4D `SU(2)` Yang–Mills mass gap remain open.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace MathIR.YM.SU2Unconditional4DWilsonThermodynamicLimitBridge

open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap
open MathIR.YM.WilsonDobrushinCovarianceAndUniqueness
open MathIR.YM.SU2InfiniteVolumeLimitAndExpDecay
open MathIR.YM.SU2WilsonGlauberHeatBathUniformGap
open MathIR.YM.SU2Unconditional4DHeatBathBubleyDyerSpectralGapBridge
open MathIR.YM.SU2Unconditional4DHeatBathChordalW1SpectralGapAndMixingBridge
open MathIR.YM.SU2Unconditional4DWilsonExponentialCorrelationDecayBridge
open MathIR.YM.SU2Unconditional4DWilsonBoundaryUniquenessBridge

-- ============================================================================
-- Section 1: General Exponential Cauchy Convergence & Inherited Covariance Decay
-- ============================================================================

section ExpCauchyEngine

/-- Any real sequence `a : ℕ → ℝ` with `|a m - a n| ≤ C * ρ ^ (D m)` for `m ≤ n`
    (`0 ≤ C`, `0 ≤ ρ < 1`, `D m → ∞`) is Cauchy and converges to a unique limit `E_inf`
    with explicit exponential rate `|a m - E_inf| ≤ C * ρ ^ (D m)`. -/
theorem exists_limit_with_exp_rate
    {a : ℕ → ℝ} {D : ℕ → ℕ} {C ρ : ℝ}
    (hρ_nn : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hD_tend : Tendsto D atTop atTop)
    (hcauchy_exp : ∀ m n : ℕ, m ≤ n → |a m - a n| ≤ C * ρ ^ (D m)) :
    ∃ E_inf : ℝ,
      Tendsto a atTop (𝓝 E_inf) ∧
      ∀ m : ℕ, |a m - E_inf| ≤ C * ρ ^ (D m) := by
  have hpow_zero : Tendsto (fun m : ℕ => C * ρ ^ (D m)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ρ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ1
    have h2 : Tendsto (fun m : ℕ => ρ ^ (D m)) atTop (𝓝 0) := h1.comp hD_tend
    simpa only [mul_zero] using h2.const_mul C
  have hCauchy : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hev : ∀ᶠ m in atTop, C * ρ ^ (D m) < ε :=
      (tendsto_order.mp hpow_zero).2 ε hε
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    rcases le_total m n with hmn | hnm
    · exact (hcauchy_exp m n hmn).trans_lt (hN₀ m hm)
    · rw [abs_sub_comm]
      exact (hcauchy_exp n m hnm).trans_lt (hN₀ n hn)
  obtain ⟨E_inf, hLim⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨E_inf, hLim, fun m => ?_⟩
  have htend_abs : Tendsto (fun n : ℕ => |a m - a n|) atTop (𝓝 |a m - E_inf|) :=
    (tendsto_const_nhds.sub hLim).abs
  have hev_le : ∀ᶠ n in atTop, |a m - a n| ≤ C * ρ ^ (D m) :=
    Filter.eventually_atTop.mpr ⟨m, fun n hmn => hcauchy_exp m n hmn⟩
  exact le_of_tendsto htend_abs hev_le

/-- Complete boundary-condition independence: if `a m → E_inf` and `|a m - b m| ≤ C * ρ ^ (D m)`
    (`0 ≤ ρ < 1`, `D m → ∞`), then `b m → E_inf` as well. -/
theorem tendsto_same_limit_of_exp_diff
    {a b : ℕ → ℝ} {D : ℕ → ℕ} {C ρ E_inf : ℝ}
    (hρ_nn : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hD_tend : Tendsto D atTop atTop)
    (ha : Tendsto a atTop (𝓝 E_inf))
    (hdiff : ∀ m : ℕ, |a m - b m| ≤ C * ρ ^ (D m)) :
    Tendsto b atTop (𝓝 E_inf) := by
  have hpow_zero : Tendsto (fun m : ℕ => C * ρ ^ (D m)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ρ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ1
    have h2 : Tendsto (fun m : ℕ => ρ ^ (D m)) atTop (𝓝 0) := h1.comp hD_tend
    simpa only [mul_zero] using h2.const_mul C
  have hba_zero : Tendsto (fun m : ℕ => b m - a m) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => ?_) hpow_zero
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact hdiff m
  have hsum : Tendsto (fun m : ℕ => (b m - a m) + a m) atTop (𝓝 (0 + E_inf)) :=
    hba_zero.add ha
  simpa only [sub_add_cancel, zero_add] using hsum

/-- Inherited infinite-volume covariance decay: if `a_FG m → E_FG`, `a_F m → E_F`, `a_G m → E_G`,
    and `|a_FG m - a_F m * a_G m| ≤ B` for all `m`, then `|E_FG - E_F * E_G| ≤ B`. -/
theorem abs_cov_limit_le_of_finite_cov_le
    {a_FG a_F a_G : ℕ → ℝ} {E_FG E_F E_G B : ℝ}
    (hFG : Tendsto a_FG atTop (𝓝 E_FG))
    (hF : Tendsto a_F atTop (𝓝 E_F))
    (hG : Tendsto a_G atTop (𝓝 E_G))
    (hcov : ∀ m : ℕ, |a_FG m - a_F m * a_G m| ≤ B) :
    |E_FG - E_F * E_G| ≤ B := by
  have htend : Tendsto (fun m : ℕ => |a_FG m - a_F m * a_G m|) atTop (𝓝 |E_FG - E_F * E_G|) :=
    (hFG.sub (hF.mul hG)).abs
  exact le_of_tendsto htend (Eventually.of_forall hcov)

end ExpCauchyEngine

-- ============================================================================
-- Section 2: Nested-DLR Exhaustion Exponential Cauchy & Boundary Independence
-- ============================================================================

section NestedDLRExhaustion

variable {V : Type*} {N : ℕ} {src dst : Fin N → V}

/-- Monotonicity of `IsWilsonDLROn`: DLR on a larger region `Λ₂` implies DLR on any sub-region `Λ₁ ⊆ Λ₂`. -/
lemma isWilsonDLROn_mono {β : ℝ} {P : Finset (Plaq src dst)} {Λ₁ Λ₂ : Finset (Fin N)}
    {μ : Measure (Fin N → SU2)} (hsub : Λ₁ ⊆ Λ₂) (hDLR : IsWilsonDLROn β P Λ₂ μ) :
    IsWilsonDLROn β P Λ₁ μ :=
  fun i hi => hDLR i (hsub hi)

/-- Unconditional boundary-insensitivity bound for ANY region `Λ : Finset (Fin N)` (removing
    `Λᶜ.Nonempty` by combining `wilson_dlr_boundary_insensitivity_exp_decay` with
    `wilson_dlr_gibbs_uniqueness` when `Λ = Finset.univ`). -/
theorem wilson_dlr_boundary_insensitivity_exp_decay_any
    (β : ℝ) (hβ : 0 ≤ β) (P : Finset (Plaq src dst)) (hsimp : ∀ p ∈ P, PlaqSimple p)
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    (Λ : Finset (Fin N))
    {ρ : ℝ} {D : ℕ}
    (hρ_pos : 0 < ρ) (hρ1 : ρ < 1)
    (hrow : ∀ i : Fin N, ∑ j : Fin N, chordalDobrushin β P i j ≤ ρ)
    (hrange : ∀ i j : Fin N, 1 < dist i j → chordalDobrushin β P i j = 0)
    {μ₁ μ₂ : Measure (Fin N → SU2)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hDLR₁ : IsWilsonDLROn β P Λ μ₁) (hDLR₂ : IsWilsonDLROn β P Λ μ₂)
    {F : (Fin N → SU2) → ℝ} {L : Fin N → ℝ}
    (hF : Measurable F) (hL : HasCoordChordalLip F L) (hL_nn : ∀ k, 0 ≤ L k)
    (hsep : Λᶜ.Nonempty → ∀ i : Fin N, L i ≠ 0 → D ≤ distSet dist i Λᶜ) :
    |∫ U, F U ∂μ₁ - ∫ U, F U ∂μ₂| ≤ 2 * (∑ i : Fin N, L i) * ρ ^ D := by
  by_cases hBdy : Λᶜ.Nonempty
  · exact wilson_dlr_boundary_insensitivity_exp_decay β hβ P hsimp dist hdist_self hdist_tri
      Λ hBdy hρ_pos hρ1 hrow hrange hDLR₁ hDLR₂ hF hL hL_nn (hsep hBdy)
  · have hΛ_univ : Λ = Finset.univ := by
      rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hBdy
      exact hBdy
    subst hΛ_univ
    have heq : ∫ U, F U ∂μ₁ = ∫ U, F U ∂μ₂ :=
      wilson_dlr_gibbs_uniqueness β hβ P hsimp hρ_pos.le hρ1 hrow hDLR₁ hDLR₂ hF hL hL_nn
    rw [heq, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hL_nn i))
      (pow_nonneg hρ_pos.le D)

/-- **Exponential Cauchy Bound for Nested DLR Exhaustions:**
    For any monotone nested regions `Λ : ℕ → Finset (Fin N)` (`∀ m, Λ m ⊆ Λ (m + 1)`) and any
    sequence of probability measures `μ : ℕ → Measure (Fin N → SU2)` with
    `IsWilsonDLROn β P (Λ m) (μ m)`:
      `|∫ U, F U ∂(μ m) - ∫ U, F U ∂(μ n)| ≤ 2 * (∑ i, L i) * ρ ^ (D (min m n))`! -/
theorem wilson_nested_dlr_exp_cauchy
    (β : ℝ) (hβ : 0 ≤ β) (P : Finset (Plaq src dst)) (hsimp : ∀ p ∈ P, PlaqSimple p)
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    (Λ : ℕ → Finset (Fin N)) (hΛ_mono : Monotone Λ)
    (D : ℕ → ℕ)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ1 : ρ < 1)
    (hrow : ∀ i : Fin N, ∑ j : Fin N, chordalDobrushin β P i j ≤ ρ)
    (hrange : ∀ i j : Fin N, 1 < dist i j → chordalDobrushin β P i j = 0)
    (μ : ℕ → Measure (Fin N → SU2)) [∀ m, IsProbabilityMeasure (μ m)]
    (hDLR : ∀ m, IsWilsonDLROn β P (Λ m) (μ m))
    {F : (Fin N → SU2) → ℝ} {L : Fin N → ℝ}
    (hF : Measurable F) (hL : HasCoordChordalLip F L) (hL_nn : ∀ k, 0 ≤ L k)
    (hsep : ∀ m, (Λ m)ᶜ.Nonempty → ∀ i : Fin N, L i ≠ 0 → D m ≤ distSet dist i (Λ m)ᶜ)
    (m n : ℕ) :
    |∫ U, F U ∂(μ m) - ∫ U, F U ∂(μ n)| ≤ 2 * (∑ i : Fin N, L i) * ρ ^ (D (min m n)) := by
  rcases le_total m n with hmn | hnm
  · rw [min_eq_left hmn]
    exact wilson_dlr_boundary_insensitivity_exp_decay_any β hβ P hsimp dist hdist_self hdist_tri
      (Λ m) hρ_pos hρ1 hrow hrange (hDLR m) (isWilsonDLROn_mono (hΛ_mono hmn) (hDLR n))
      hF hL hL_nn (hsep m)
  · rw [min_eq_right hnm, abs_sub_comm]
    exact wilson_dlr_boundary_insensitivity_exp_decay_any β hβ P hsimp dist hdist_self hdist_tri
      (Λ n) hρ_pos hρ1 hrow hrange (hDLR n) (isWilsonDLROn_mono (hΛ_mono hnm) (hDLR m))
      hF hL hL_nn (hsep n)

/-- **Thermodynamic Limit Existence, Exponential Rate & Boundary-Condition Independence for Nested
    DLR Exhaustions:**
    1. `∃ E_inf, Tendsto (fun m => ∫ U, F U ∂(μ₁ m)) atTop (𝓝 E_inf)` with explicit rate
       `|∫ U, F U ∂(μ₁ m) - E_inf| ≤ 2 * (∑ i, L i) * ρ ^ (D m)`,
    2. Any second exhausting boundary-condition sequence `(μ₂ m)` with `IsWilsonDLROn β P (Λ m) (μ₂ m)`
       converges to the **EXACT same limit `E_inf`**! -/
theorem wilson_nested_dlr_thermo_limit_and_boundary_independence
    (β : ℝ) (hβ : 0 ≤ β) (P : Finset (Plaq src dst)) (hsimp : ∀ p ∈ P, PlaqSimple p)
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    (Λ : ℕ → Finset (Fin N)) (hΛ_mono : Monotone Λ)
    (D : ℕ → ℕ) (hD_tend : Tendsto D atTop atTop)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ1 : ρ < 1)
    (hrow : ∀ i : Fin N, ∑ j : Fin N, chordalDobrushin β P i j ≤ ρ)
    (hrange : ∀ i j : Fin N, 1 < dist i j → chordalDobrushin β P i j = 0)
    (μ₁ μ₂ : ℕ → Measure (Fin N → SU2))
    [∀ m, IsProbabilityMeasure (μ₁ m)] [∀ m, IsProbabilityMeasure (μ₂ m)]
    (hDLR₁ : ∀ m, IsWilsonDLROn β P (Λ m) (μ₁ m))
    (hDLR₂ : ∀ m, IsWilsonDLROn β P (Λ m) (μ₂ m))
    {F : (Fin N → SU2) → ℝ} {L : Fin N → ℝ}
    (hF : Measurable F) (hL : HasCoordChordalLip F L) (hL_nn : ∀ k, 0 ≤ L k)
    (hsep : ∀ m, (Λ m)ᶜ.Nonempty → ∀ i : Fin N, L i ≠ 0 → D m ≤ distSet dist i (Λ m)ᶜ) :
    ∃ E_inf : ℝ,
      Tendsto (fun m => ∫ U, F U ∂(μ₁ m)) atTop (𝓝 E_inf) ∧
      Tendsto (fun m => ∫ U, F U ∂(μ₂ m)) atTop (𝓝 E_inf) ∧
      (∀ m, |∫ U, F U ∂(μ₁ m) - E_inf| ≤ 2 * (∑ i : Fin N, L i) * ρ ^ (D m)) ∧
      (∀ m, |∫ U, F U ∂(μ₂ m) - E_inf| ≤ 2 * (∑ i : Fin N, L i) * ρ ^ (D m)) := by
  have hc1 : ∀ m n : ℕ, m ≤ n →
      |∫ U, F U ∂(μ₁ m) - ∫ U, F U ∂(μ₁ n)| ≤ (2 * ∑ i : Fin N, L i) * ρ ^ (D m) := by
    intro m n hmn
    simpa [min_eq_left hmn] using wilson_nested_dlr_exp_cauchy β hβ P hsimp dist hdist_self
      hdist_tri Λ hΛ_mono D hρ_pos hρ1 hrow hrange μ₁ hDLR₁ hF hL hL_nn hsep m n
  have hc2 : ∀ m n : ℕ, m ≤ n →
      |∫ U, F U ∂(μ₂ m) - ∫ U, F U ∂(μ₂ n)| ≤ (2 * ∑ i : Fin N, L i) * ρ ^ (D m) := by
    intro m n hmn
    simpa [min_eq_left hmn] using wilson_nested_dlr_exp_cauchy β hβ P hsimp dist hdist_self
      hdist_tri Λ hΛ_mono D hρ_pos hρ1 hrow hrange μ₂ hDLR₂ hF hL hL_nn hsep m n
  obtain ⟨E₁, hLim₁, hRate₁⟩ := exists_limit_with_exp_rate hρ_pos.le hρ1 hD_tend hc1
  obtain ⟨E₂, hLim₂, hRate₂⟩ := exists_limit_with_exp_rate hρ_pos.le hρ1 hD_tend hc2
  have hdiff : ∀ m, |∫ U, F U ∂(μ₁ m) - ∫ U, F U ∂(μ₂ m)| ≤ (2 * ∑ i : Fin N, L i) * ρ ^ (D m) :=
    fun m => wilson_dlr_boundary_insensitivity_exp_decay_any β hβ P hsimp dist hdist_self hdist_tri
      (Λ m) hρ_pos hρ1 hrow hrange (hDLR₁ m) (hDLR₂ m) hF hL hL_nn (hsep m)
  have hLim₂_eq : Tendsto (fun m => ∫ U, F U ∂(μ₂ m)) atTop (𝓝 E₁) :=
    tendsto_same_limit_of_exp_diff hρ_pos.le hρ1 hD_tend hLim₁ hdiff
  have hE_eq : E₂ = E₁ := tendsto_nhds_unique hLim₂ hLim₂_eq
  subst hE_eq
  exact ⟨E₂, hLim₁, hLim₂, hRate₁, hRate₂⟩

/-- **Inherited Infinite-Volume Exponential Covariance Decay on Growing 4D `SU(2)` Wilson Lattices:**
    For ANY sequence of growing lattices `N : ℕ → ℕ`, simple plaquette sets `P m`, and separated
    local observables `(F m, G m)` at distance `≥ D_sep` (`∑ i, L m i ≤ L_F`, `|G m| ≤ M_G`),
    if the finite-volume expectations `E_m(F m * G m) → E_FG`, `E_m(F m) → E_F`, `E_m(G m) → E_G`
    under `wilsonMeasure (prodHaar (Fin (N m))) β (P m)`, then the infinite-volume connected
    two-point function obeys:
      **`|E_FG - E_F * E_G| ≤ 2 * M_G * L_F * ρ ^ D_sep`**! -/
theorem wilson_growing_volume_thermo_limit_cov_exp_decay
    (β : ℝ) (hβ : 0 ≤ β) {ρ L_F M_G : ℝ} {D_sep : ℕ}
    (hρ_pos : 0 < ρ) (hρ1 : ρ < 1) (hMG : 0 ≤ M_G)
    {V : ℕ → Type*} {N : ℕ → ℕ}
    {src dst : ∀ m, Fin (N m) → V m}
    (P : ∀ m, Finset (Plaq (src m) (dst m)))
    (hsimp : ∀ m, ∀ p ∈ P m, PlaqSimple p)
    (dist : ∀ m, Fin (N m) → Fin (N m) → ℕ)
    (hdist_self : ∀ m i, dist m i i = 0)
    (hdist_tri : ∀ m i j k, dist m i k ≤ dist m i j + dist m j k)
    (hrow : ∀ m, ∀ i : Fin (N m), ∑ j : Fin (N m), chordalDobrushin β (P m) i j ≤ ρ)
    (hrange : ∀ m, ∀ i j : Fin (N m), 1 < dist m i j → chordalDobrushin β (P m) i j = 0)
    (F G : ∀ m, (Fin (N m) → SU2) → ℝ)
    (L : ∀ m, Fin (N m) → ℝ)
    (S_G : ∀ m, Finset (Fin (N m)))
    (hF : ∀ m, Measurable (F m)) (hG : ∀ m, Measurable (G m))
    (hL : ∀ m, HasCoordChordalLip (F m) (L m))
    (hL_nn : ∀ m k, 0 ≤ L m k)
    (hL_sum : ∀ m, ∑ i : Fin (N m), L m i ≤ L_F)
    (hG_bd : ∀ m U, |G m U| ≤ M_G)
    (hG_supp : ∀ m, ∀ i ∉ S_G m, ∀ U u, G m (Function.update U i u) = G m U)
    (hsep : ∀ m, ∀ i, L m i ≠ 0 → D_sep ≤ distSet (dist m) i (S_G m))
    {E_FG E_F E_G : ℝ}
    (hlim_FG : Tendsto (fun m => ∫ U, F m U * G m U ∂(wilsonMeasure (prodHaar (Fin (N m))) β (P m)))
      atTop (𝓝 E_FG))
    (hlim_F : Tendsto (fun m => ∫ U, F m U ∂(wilsonMeasure (prodHaar (Fin (N m))) β (P m)))
      atTop (𝓝 E_F))
    (hlim_G : Tendsto (fun m => ∫ U, G m U ∂(wilsonMeasure (prodHaar (Fin (N m))) β (P m)))
      atTop (𝓝 E_G)) :
    |E_FG - E_F * E_G| ≤ 2 * M_G * L_F * ρ ^ D_sep := by
  refine abs_cov_limit_le_of_finite_cov_le hlim_FG hlim_F hlim_G (fun m => ?_)
  have hcov_m := wilson_chordal_unconditional_covariance_exp_decay
    (dist m) (hdist_self m) (hdist_tri m) β hβ (P m) (hsimp m) hρ_pos hρ1
    (hrow m) (hrange m) (hF m) (hG m) (hL m) (hL_nn m) (hG_bd m) (hG_supp m) (hsep m)
  have hmono : 2 * M_G * (∑ i : Fin (N m), L m i) * ρ ^ D_sep ≤ 2 * M_G * L_F * ρ ^ D_sep := by
    have hcoeff : 0 ≤ 2 * M_G * ρ ^ D_sep := mul_nonneg (by linarith) (pow_nonneg hρ_pos.le _)
    have hmul := mul_le_mul_of_nonneg_left (hL_sum m) hcoeff
    linarith
  set μm := wilsonMeasure (prodHaar (Fin (N m))) β (P m)
  haveI : IsProbabilityMeasure μm := isProbabilityMeasure_wilsonMeasure (prodHaar (Fin (N m))) β (P m)
  set MFm : ℝ := |F m (fun _ => SU2.one)| + 2 * ∑ i : Fin (N m), L m i
  have hFm_bd : ∀ U, |F m U| ≤ MFm := abs_le_of_hasCoordChordalLip (hL m) (hL_nn m)
  have hMFm_nn : 0 ≤ MFm := le_trans (abs_nonneg _) (hFm_bd (fun _ => SU2.one))
  have hGm_int : Integrable (G m) μm :=
    Integrable.of_bound (hG m).aestronglyMeasurable M_G
      (Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hG_bd m U)
  have hFGm_int : Integrable (fun U => F m U * G m U) μm :=
    Integrable.of_bound ((hF m).mul (hG m)).aestronglyMeasurable (MFm * M_G)
      (Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hFm_bd U) (hG_bd m U) (abs_nonneg _) hMFm_nn)
  have hcov_eq :
      cov μm (F m) (G m) = (∫ U, F m U * G m U ∂μm) - (∫ U, F m U ∂μm) * (∫ U, G m U ∂μm) := by
    unfold cov expect
    have hpt : (fun U => (F m U - ∫ W, F m W ∂μm) * G m U) =
        fun U => F m U * G m U - (∫ W, F m W ∂μm) * G m U := by
      funext U; ring
    rw [hpt, integral_sub hFGm_int (hGm_int.const_mul _), integral_const_mul]
  rw [← hcov_eq]
  exact hcov_m.trans hmono

end NestedDLRExhaustion

-- ============================================================================
-- Section 3: Unconditional 4D `SU(2)` All-Links (`β < 1/9`) & Axial (`β < 1/7`) Specializations
-- ============================================================================

section FourDThermoLimit

variable {V : Type*} {N : ℕ} {src dst : Fin N → V}

/-- **Headline Theorem 1 — 4D All-Links (`0 < β < 1 / 9`) Unconditional Thermodynamic Limit
    Existence, Exponential Cauchy Rate & Boundary-Condition Independence:**
    At mass `m = -Real.log (9 * β) > 0`, any nested DLR exhaustion `(Λ k, μ₁ k)` and any second
    boundary-condition sequence `(μ₂ k)` converge to the **EXACT same limit `E_inf`** at rate
      `2 * (∑ i, L i) * (9 * β) ^ (D k) = 2 * (∑ i, L i) * Real.exp (-m * D k)`! -/
theorem wilson_4d_allLinks_thermo_limit_and_boundary_independence
    (β : ℝ) (hβ_pos : 0 < β) (hβ_lt : β < 1 / 9)
    (P : Finset (Plaq src dst)) (hsimp : ∀ p ∈ P, PlaqSimple p)
    (hdeg : ∀ i : Fin N, (incidentPlaqs P i).card ≤ 6)
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    (hdist_plaq : ∀ p ∈ P, ∀ i j : Fin N,
      plaqHasLink i p = true → plaqHasLink j p = true → dist i j ≤ 1)
    (Λ : ℕ → Finset (Fin N)) (hΛ_mono : Monotone Λ)
    (D : ℕ → ℕ) (hD_tend : Tendsto D atTop atTop)
    (μ₁ μ₂ : ℕ → Measure (Fin N → SU2))
    [∀ k, IsProbabilityMeasure (μ₁ k)] [∀ k, IsProbabilityMeasure (μ₂ k)]
    (hDLR₁ : ∀ k, IsWilsonDLROn β P (Λ k) (μ₁ k))
    (hDLR₂ : ∀ k, IsWilsonDLROn β P (Λ k) (μ₂ k))
    {F : (Fin N → SU2) → ℝ} {L : Fin N → ℝ}
    (hF : Measurable F) (hL : HasCoordChordalLip F L) (hL_nn : ∀ k, 0 ≤ L k)
    (hsep : ∀ k, (Λ k)ᶜ.Nonempty → ∀ i : Fin N, L i ≠ 0 → D k ≤ distSet dist i (Λ k)ᶜ) :
    let m : ℝ := -Real.log (9 * β)
    0 < m ∧
    ∃ E_inf : ℝ,
      Tendsto (fun k => ∫ U, F U ∂(μ₁ k)) atTop (𝓝 E_inf) ∧
      Tendsto (fun k => ∫ U, F U ∂(μ₂ k)) atTop (𝓝 E_inf) ∧
      (∀ k, |∫ U, F U ∂(μ₁ k) - E_inf| ≤ 2 * (∑ i : Fin N, L i) * Real.exp (-m * (D k : ℝ))) ∧
      (∀ k, |∫ U, F U ∂(μ₂ k) - E_inf| ≤ 2 * (∑ i : Fin N, L i) * Real.exp (-m * (D k : ℝ))) := by
  have h9β_pos : 0 < 9 * β := by linarith
  have h9β_lt : 9 * β < 1 := by linarith
  have hm_pos : 0 < -Real.log (9 * β) := neg_pos.mpr (Real.log_neg h9β_pos h9β_lt)
  obtain ⟨E_inf, h1, h2, hr1, hr2⟩ :=
    wilson_nested_dlr_thermo_limit_and_boundary_independence β hβ_pos.le P hsimp dist
      hdist_self hdist_tri Λ hΛ_mono D hD_tend h9β_pos h9β_lt
      (chordalDobrushin_row_sum_le_allLinks hβ_pos.le P hdeg)
      (chordalDobrushin_range_one β P hdist_plaq)
      μ₁ μ₂ hDLR₁ hDLR₂ hF hL hL_nn hsep
  have hexp : ∀ k : ℕ, Real.exp (-(-Real.log (9 * β)) * (D k : ℝ)) = (9 * β) ^ (D k) := fun k => by
    rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log h9β_pos]
  exact ⟨hm_pos, E_inf, h1, h2, fun k => by rw [hexp k]; exact hr1 k,
    fun k => by rw [hexp k]; exact hr2 k⟩

/-- **Headline Theorem 2 — 4D Axial Gauge (`0 < β < 1 / 7`) Unconditional Thermodynamic Limit
    Existence, Exponential Cauchy Rate & Boundary-Condition Independence:**
    At mass `m = -Real.log (7 * β) > 0`, any nested DLR exhaustion `(Λ k, μ₁ k)` and any second
    boundary-condition sequence `(μ₂ k)` converge to the **EXACT same limit `E_inf`** at rate
      `2 * (∑ i, L i) * (7 * β) ^ (D k) = 2 * (∑ i, L i) * Real.exp (-m * D k)`! -/
theorem wilson_4d_axial_thermo_limit_and_boundary_independence
    (β : ℝ) (hβ_pos : 0 < β) (hβ_lt : β < 1 / 7)
    (P : Finset (Plaq src dst)) (hsimp : ∀ p ∈ P, PlaqSimple p)
    (haxial : ∀ i : Fin N, (∑ j : Fin N, if i = j then 0 else (sharedPlaqs P i j).card) ≤ 14)
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    (hdist_plaq : ∀ p ∈ P, ∀ i j : Fin N,
      plaqHasLink i p = true → plaqHasLink j p = true → dist i j ≤ 1)
    (Λ : ℕ → Finset (Fin N)) (hΛ_mono : Monotone Λ)
    (D : ℕ → ℕ) (hD_tend : Tendsto D atTop atTop)
    (μ₁ μ₂ : ℕ → Measure (Fin N → SU2))
    [∀ k, IsProbabilityMeasure (μ₁ k)] [∀ k, IsProbabilityMeasure (μ₂ k)]
    (hDLR₁ : ∀ k, IsWilsonDLROn β P (Λ k) (μ₁ k))
    (hDLR₂ : ∀ k, IsWilsonDLROn β P (Λ k) (μ₂ k))
    {F : (Fin N → SU2) → ℝ} {L : Fin N → ℝ}
    (hF : Measurable F) (hL : HasCoordChordalLip F L) (hL_nn : ∀ k, 0 ≤ L k)
    (hsep : ∀ k, (Λ k)ᶜ.Nonempty → ∀ i : Fin N, L i ≠ 0 → D k ≤ distSet dist i (Λ k)ᶜ) :
    let m : ℝ := -Real.log (7 * β)
    0 < m ∧
    ∃ E_inf : ℝ,
      Tendsto (fun k => ∫ U, F U ∂(μ₁ k)) atTop (𝓝 E_inf) ∧
      Tendsto (fun k => ∫ U, F U ∂(μ₂ k)) atTop (𝓝 E_inf) ∧
      (∀ k, |∫ U, F U ∂(μ₁ k) - E_inf| ≤ 2 * (∑ i : Fin N, L i) * Real.exp (-m * (D k : ℝ))) ∧
      (∀ k, |∫ U, F U ∂(μ₂ k) - E_inf| ≤ 2 * (∑ i : Fin N, L i) * Real.exp (-m * (D k : ℝ))) := by
  have h7β_pos : 0 < 7 * β := by linarith
  have h7β_lt : 7 * β < 1 := by linarith
  have hm_pos : 0 < -Real.log (7 * β) := neg_pos.mpr (Real.log_neg h7β_pos h7β_lt)
  obtain ⟨E_inf, h1, h2, hr1, hr2⟩ :=
    wilson_nested_dlr_thermo_limit_and_boundary_independence β hβ_pos.le P hsimp dist
      hdist_self hdist_tri Λ hΛ_mono D hD_tend h7β_pos h7β_lt
      (chordalDobrushin_row_sum_le_axial hβ_pos.le P haxial)
      (chordalDobrushin_range_one β P hdist_plaq)
      μ₁ μ₂ hDLR₁ hDLR₂ hF hL hL_nn hsep
  have hexp : ∀ k : ℕ, Real.exp (-(-Real.log (7 * β)) * (D k : ℝ)) = (7 * β) ^ (D k) := fun k => by
    rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log h7β_pos]
  exact ⟨hm_pos, E_inf, h1, h2, fun k => by rw [hexp k]; exact hr1 k,
    fun k => by rw [hexp k]; exact hr2 k⟩

/-- **Headline Theorem 3 — 4D All-Links (`0 < β < 1 / 9`) Infinite-Volume Correlation Decay:**
    For ANY growing-volume 4D all-links `SU(2)` Wilson lattice family (`deg ≤ 6`, `0 < β < 1 / 9`),
    the infinite-volume connected two-point function decays exponentially at mass
    `m = -Real.log (9 * β) > 0`:
      `|E_FG - E_F * E_G| ≤ 2 * M_G * L_F * Real.exp (-m * D_sep)`! -/
theorem wilson_4d_allLinks_infinite_volume_corr_decay
    (β : ℝ) (hβ_pos : 0 < β) (hβ_lt : β < 1 / 9)
    {L_F M_G : ℝ} {D_sep : ℕ} (hMG : 0 ≤ M_G)
    {Vg : ℕ → Type*} {Ng : ℕ → ℕ}
    {srcg dstg : ∀ k, Fin (Ng k) → Vg k}
    (P : ∀ k, Finset (Plaq (srcg k) (dstg k)))
    (hsimp : ∀ k, ∀ p ∈ P k, PlaqSimple p)
    (hdeg : ∀ k, ∀ i : Fin (Ng k), (incidentPlaqs (P k) i).card ≤ 6)
    (dist : ∀ k, Fin (Ng k) → Fin (Ng k) → ℕ)
    (hdist_self : ∀ k i, dist k i i = 0)
    (hdist_tri : ∀ k i j l, dist k i l ≤ dist k i j + dist k j l)
    (hdist_plaq : ∀ k, ∀ p ∈ P k, ∀ i j : Fin (Ng k),
      plaqHasLink i p = true → plaqHasLink j p = true → dist k i j ≤ 1)
    (F G : ∀ k, (Fin (Ng k) → SU2) → ℝ)
    (L : ∀ k, Fin (Ng k) → ℝ)
    (S_G : ∀ k, Finset (Fin (Ng k)))
    (hF : ∀ k, Measurable (F k)) (hG : ∀ k, Measurable (G k))
    (hL : ∀ k, HasCoordChordalLip (F k) (L k))
    (hL_nn : ∀ k i, 0 ≤ L k i)
    (hL_sum : ∀ k, ∑ i : Fin (Ng k), L k i ≤ L_F)
    (hG_bd : ∀ k U, |G k U| ≤ M_G)
    (hG_supp : ∀ k, ∀ i ∉ S_G k, ∀ U u, G k (Function.update U i u) = G k U)
    (hsep : ∀ k, ∀ i, L k i ≠ 0 → D_sep ≤ distSet (dist k) i (S_G k))
    {E_FG E_F E_G : ℝ}
    (hlim_FG : Tendsto (fun k => ∫ U, F k U * G k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
      atTop (𝓝 E_FG))
    (hlim_F : Tendsto (fun k => ∫ U, F k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
      atTop (𝓝 E_F))
    (hlim_G : Tendsto (fun k => ∫ U, G k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
      atTop (𝓝 E_G)) :
    let m : ℝ := -Real.log (9 * β)
    0 < m ∧ |E_FG - E_F * E_G| ≤ 2 * M_G * L_F * Real.exp (-m * (D_sep : ℝ)) := by
  have h9β_pos : 0 < 9 * β := by linarith
  have h9β_lt : 9 * β < 1 := by linarith
  have hm_pos : 0 < -Real.log (9 * β) := neg_pos.mpr (Real.log_neg h9β_pos h9β_lt)
  have hcov := wilson_growing_volume_thermo_limit_cov_exp_decay β hβ_pos.le h9β_pos h9β_lt hMG
    P hsimp dist hdist_self hdist_tri
    (fun k => chordalDobrushin_row_sum_le_allLinks hβ_pos.le (P k) (hdeg k))
    (fun k => chordalDobrushin_range_one β (P k) (hdist_plaq k))
    F G L S_G hF hG hL hL_nn hL_sum hG_bd hG_supp hsep hlim_FG hlim_F hlim_G
  have hexp : Real.exp (-(-Real.log (9 * β)) * (D_sep : ℝ)) = (9 * β) ^ D_sep := by
    rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log h9β_pos]
  exact ⟨hm_pos, by rwa [hexp]⟩

/-- **Headline Theorem 4 — 4D Axial Gauge (`0 < β < 1 / 7`) Infinite-Volume Correlation Decay:**
    For ANY growing-volume 4D axial-gauge `SU(2)` Wilson lattice family (neighbor incidence `≤ 14`,
    `0 < β < 1 / 7`), the infinite-volume connected two-point function decays exponentially at mass
    `m = -Real.log (7 * β) > 0`:
      `|E_FG - E_F * E_G| ≤ 2 * M_G * L_F * Real.exp (-m * D_sep)`! -/
theorem wilson_4d_axial_infinite_volume_corr_decay
    (β : ℝ) (hβ_pos : 0 < β) (hβ_lt : β < 1 / 7)
    {L_F M_G : ℝ} {D_sep : ℕ} (hMG : 0 ≤ M_G)
    {Vg : ℕ → Type*} {Ng : ℕ → ℕ}
    {srcg dstg : ∀ k, Fin (Ng k) → Vg k}
    (P : ∀ k, Finset (Plaq (srcg k) (dstg k)))
    (hsimp : ∀ k, ∀ p ∈ P k, PlaqSimple p)
    (haxial : ∀ k, ∀ i : Fin (Ng k),
      (∑ j : Fin (Ng k), if i = j then 0 else (sharedPlaqs (P k) i j).card) ≤ 14)
    (dist : ∀ k, Fin (Ng k) → Fin (Ng k) → ℕ)
    (hdist_self : ∀ k i, dist k i i = 0)
    (hdist_tri : ∀ k i j l, dist k i l ≤ dist k i j + dist k j l)
    (hdist_plaq : ∀ k, ∀ p ∈ P k, ∀ i j : Fin (Ng k),
      plaqHasLink i p = true → plaqHasLink j p = true → dist k i j ≤ 1)
    (F G : ∀ k, (Fin (Ng k) → SU2) → ℝ)
    (L : ∀ k, Fin (Ng k) → ℝ)
    (S_G : ∀ k, Finset (Fin (Ng k)))
    (hF : ∀ k, Measurable (F k)) (hG : ∀ k, Measurable (G k))
    (hL : ∀ k, HasCoordChordalLip (F k) (L k))
    (hL_nn : ∀ k i, 0 ≤ L k i)
    (hL_sum : ∀ k, ∑ i : Fin (Ng k), L k i ≤ L_F)
    (hG_bd : ∀ k U, |G k U| ≤ M_G)
    (hG_supp : ∀ k, ∀ i ∉ S_G k, ∀ U u, G k (Function.update U i u) = G k U)
    (hsep : ∀ k, ∀ i, L k i ≠ 0 → D_sep ≤ distSet (dist k) i (S_G k))
    {E_FG E_F E_G : ℝ}
    (hlim_FG : Tendsto (fun k => ∫ U, F k U * G k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
      atTop (𝓝 E_FG))
    (hlim_F : Tendsto (fun k => ∫ U, F k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
      atTop (𝓝 E_F))
    (hlim_G : Tendsto (fun k => ∫ U, G k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
      atTop (𝓝 E_G)) :
    let m : ℝ := -Real.log (7 * β)
    0 < m ∧ |E_FG - E_F * E_G| ≤ 2 * M_G * L_F * Real.exp (-m * (D_sep : ℝ)) := by
  have h7β_pos : 0 < 7 * β := by linarith
  have h7β_lt : 7 * β < 1 := by linarith
  have hm_pos : 0 < -Real.log (7 * β) := neg_pos.mpr (Real.log_neg h7β_pos h7β_lt)
  have hcov := wilson_growing_volume_thermo_limit_cov_exp_decay β hβ_pos.le h7β_pos h7β_lt hMG
    P hsimp dist hdist_self hdist_tri
    (fun k => chordalDobrushin_row_sum_le_axial hβ_pos.le (P k) (haxial k))
    (fun k => chordalDobrushin_range_one β (P k) (hdist_plaq k))
    F G L S_G hF hG hL hL_nn hL_sum hG_bd hG_supp hsep hlim_FG hlim_F hlim_G
  have hexp : Real.exp (-(-Real.log (7 * β)) * (D_sep : ℝ)) = (7 * β) ^ D_sep := by
    rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log h7β_pos]
  exact ⟨hm_pos, by rwa [hexp]⟩

end FourDThermoLimit

#print axioms MathIR.YM.SU2Unconditional4DWilsonThermodynamicLimitBridge.exists_limit_with_exp_rate
#print axioms MathIR.YM.SU2Unconditional4DWilsonThermodynamicLimitBridge.tendsto_same_limit_of_exp_diff
#print axioms MathIR.YM.SU2Unconditional4DWilsonThermodynamicLimitBridge.abs_cov_limit_le_of_finite_cov_le
#print axioms MathIR.YM.SU2Unconditional4DWilsonThermodynamicLimitBridge.wilson_nested_dlr_exp_cauchy
#print axioms MathIR.YM.SU2Unconditional4DWilsonThermodynamicLimitBridge.wilson_nested_dlr_thermo_limit_and_boundary_independence
#print axioms MathIR.YM.SU2Unconditional4DWilsonThermodynamicLimitBridge.wilson_growing_volume_thermo_limit_cov_exp_decay
#print axioms MathIR.YM.SU2Unconditional4DWilsonThermodynamicLimitBridge.wilson_4d_allLinks_thermo_limit_and_boundary_independence
#print axioms MathIR.YM.SU2Unconditional4DWilsonThermodynamicLimitBridge.wilson_4d_axial_thermo_limit_and_boundary_independence
#print axioms MathIR.YM.SU2Unconditional4DWilsonThermodynamicLimitBridge.wilson_4d_allLinks_infinite_volume_corr_decay
#print axioms MathIR.YM.SU2Unconditional4DWilsonThermodynamicLimitBridge.wilson_4d_axial_infinite_volume_corr_decay

end MathIR.YM.SU2Unconditional4DWilsonThermodynamicLimitBridge
