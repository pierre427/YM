/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MathIR.YM.SU2Unconditional4DWilsonExponentialCorrelationDecayBridge

/-!
# Wave 12 Bridge (Wall 2): Unconditional Exponential Boundary-Condition Insensitivity & Infinite-Volume DLR Gibbs Uniqueness on Continuous 4D `SU(2)` `wilsonMeasure`

Builds directly on Wave 11's `SU2Unconditional4DWilsonExponentialCorrelationDecayBridge`
(`hasCoordChordalLip_iter_heatBathSweepOff`, `weighted_sum_iter_oscSweepOff_le`,
`sum_iter_oscSweepOff_compl_le`) to prove **unconditional, volume-uniform exponential
boundary-condition insensitivity** and **exact DLR Gibbs uniqueness** directly on continuous
4D `SU(2)` `wilsonMeasure` across the entire chordal-Dobrushin strong-coupling regime
(`0 ≤ β < 1 / 9` all-links and `0 ≤ β < 1 / 7` axial gauge):

### Main Results
1. **Finite-Volume Heat-Bath DLR Specification & Sweep Invariance (Section 1):**
   - `IsWilsonDLROn β P Λ μ`: probability measure `μ` satisfying the single-link heat-bath DLR
     equation `∫ heatBathOp su2Haar β P i F ∂μ = ∫ F ∂μ` for every interior link `i ∈ Λ` and
     every bounded measurable observable `F`.
   - `IsWilsonDLR β P μ := IsWilsonDLROn β P Finset.univ μ`: full-lattice heat-bath DLR.
   - `isWilsonDLR_wilsonMeasure`: proves unconditionally that `wilsonMeasure (prodHaar (Fin N)) β P`
     satisfies `IsWilsonDLR β P`.
   - `integral_iter_heatBathSweepOff_eq_of_dlr`: proves that ANY measure `μ` satisfying
     `IsWilsonDLROn β P Λ μ` is invariant under ALL iterated interior sweeps
     `(heatBathSweepOff su2Haar β P Λᶜ)^[m]`.
2. **Volume-Uniform Exponential Boundary-Condition Insensitivity (Section 2):**
   - `iter_heatBathSweepOff_boundary_insensitivity`: for ANY interior region `Λ ⊆ Fin N`, ANY
     bounded coordinate-chordal-Lipschitz observable `F` (`HasCoordChordalLip F L`) supported at
     graph distance `≥ D` from `Λᶜ`, ANY two configurations `U, V : Fin N → SU2`, and EVERY `m : ℕ`:
       `|((heatBathSweepOff su2Haar β P Λᶜ)^[m] F) U - ((heatBathSweepOff su2Haar β P Λᶜ)^[m] F) V| ≤ 2 * (∑ i, L i) * (ρ ^ D + ρ ^ m)`.
   - `wilson_dlr_boundary_insensitivity_exp_decay`: taking `m → ∞` proves that ANY TWO probability
     measures `μ₁, μ₂` satisfying the `Λ`-interior heat-bath DLR equations (e.g., two arbitrary
     boundary conditions `U_bdy, V_bdy` on `Λᶜ`) satisfy the **volume-uniform exponential
     boundary-condition insensitivity bound**:
       **`|∫ U, F U ∂μ₁ - ∫ U, F U ∂μ₂| ≤ 2 * (∑ i, L i) * ρ ^ D`**
     (and `= 2 * (∑ i, L i) * Real.exp (-(-Real.log ρ) * D)` with explicit mass `m = -log ρ > 0`)!
3. **Exact Full-Lattice DLR Gibbs Uniqueness (Section 3):**
   - `wilson_dlr_gibbs_uniqueness`: for ANY `0 ≤ ρ < 1` (`0 ≤ β`, including `β = 0`!), ANY TWO
     probability measures `μ₁, μ₂` satisfying `IsWilsonDLR β P μ₁` and `IsWilsonDLR β P μ₂` agree
     identically on EVERY bounded coordinate-chordal-Lipschitz observable `F`:
       **`∫ U, F U ∂μ₁ = ∫ U, F U ∂μ₂`**,
     and in particular **`∫ U, F U ∂μ = ∫ U, F U ∂(wilsonMeasure (prodHaar (Fin N)) β P)`**!
4. **Unconditional 4D `SU(2)` Specializations & Master Package (Section 4):**
   - **4D All-Links (`0 < β < 1 / 9`, `wilson_4d_allLinks_boundary_insensitivity_and_uniqueness`):**
     exponential boundary insensitivity at rate **`(9 * β)^D = exp(-(-log (9 * β)) * D)`**
     uniformly in volume `N`, plus exact DLR Gibbs uniqueness (extended to `0 ≤ β < 1 / 9`!).
   - **4D Axial Gauge (`0 < β < 1 / 7`, `wilson_4d_axial_boundary_insensitivity_and_uniqueness`):**
     exponential boundary insensitivity at rate **`(7 * β)^D = exp(-(-log (7 * β)) * D)`**
     uniformly in volume `N`, plus exact DLR Gibbs uniqueness (extended to `0 ≤ β < 1 / 7`!).
   - **Master Package (`wilson_4d_unconditional_boundary_uniqueness_and_corr_decay_master`):**
     unifies exponential boundary insensitivity, exact DLR Gibbs uniqueness, and Wave 11's
     unconditional exponential spatial correlation decay on continuous 4D `SU(2)` `wilsonMeasure`!

### `what_it_does_not_establish` (Honest Scope Boundary)
- **Strong-coupling regime (`β < 1 / 9` all-links, `β < 1 / 7` axial gauge):** Both exponential
  boundary-condition insensitivity and DLR Gibbs uniqueness are proved here in the unconditional
  strong-coupling chordal-Dobrushin regime (`β < 1 / 9` / `1 / 7`). Crossing 4D `U(1)`'s Coulomb
  transition `β_c(U(1)) ≈ 1.01` into the intermediate/weak-coupling canyon `β ∈ [1.5, 15]` remains
  open and requires genuinely non-Abelian `SU(2) ≠ U(1)` coarse-block contraction.
- Does not close Wall 1 or establish the continuum 4D `SU(2)` Yang–Mills mass gap.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace MathIR.YM.SU2Unconditional4DWilsonBoundaryUniquenessBridge

open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap
open MathIR.YM.WilsonDobrushinCovarianceAndUniqueness
open MathIR.YM.SU2InfiniteVolumeLimitAndExpDecay
open MathIR.YM.SU2WilsonGlauberHeatBathUniformGap
open MathIR.YM.SU2Unconditional4DHeatBathBubleyDyerSpectralGapBridge
open MathIR.YM.SU2Unconditional4DHeatBathChordalW1SpectralGapAndMixingBridge
open MathIR.YM.SU2Unconditional4DWilsonExponentialCorrelationDecayBridge

-- ============================================================================
-- Section 1: Finite-Volume Heat-Bath DLR Specification & Sweep Invariance
-- ============================================================================

section DLRSpecification

variable {V : Type*} {N : ℕ} {src dst : Fin N → V}

/-- A probability measure `μ` on `Fin N → SU2` satisfies the finite-volume 4D `SU(2)` heat-bath
    DLR equations on a region `Λ : Finset (Fin N)` if every single-link heat-bath update `i ∈ Λ`
    leaves the expectation of every bounded measurable observable `F` invariant. -/
def IsWilsonDLROn (β : ℝ) (P : Finset (Plaq src dst)) (Λ : Finset (Fin N))
    (μ : Measure (Fin N → SU2)) : Prop :=
  ∀ (i : Fin N), i ∈ Λ → ∀ (F : (Fin N → SU2) → ℝ) (M : ℝ),
    Measurable F → (∀ U, |F U| ≤ M) →
      ∫ U, heatBathOp su2Haar β P i F U ∂μ = ∫ U, F U ∂μ

/-- Full-lattice heat-bath DLR specification (`Λ = Finset.univ`). -/
def IsWilsonDLR (β : ℝ) (P : Finset (Plaq src dst)) (μ : Measure (Fin N → SU2)) : Prop :=
  IsWilsonDLROn β P Finset.univ μ

/-- `wilsonMeasure (prodHaar (Fin N)) β P` satisfies `IsWilsonDLR β P` unconditionally. -/
theorem isWilsonDLR_wilsonMeasure (β : ℝ) (P : Finset (Plaq src dst)) :
    IsWilsonDLR β P (wilsonMeasure (prodHaar (Fin N)) β P) := by
  intro i _ F M hF hF_bd
  rw [integral_wilsonMeasure_eq_wilsonExpect, integral_wilsonMeasure_eq_wilsonExpect]
  exact wilsonExpect_heatBathOp su2Haar β P i hF hF_bd

/-- Any measure `μ` satisfying `IsWilsonDLROn β P Λ μ` is invariant under `heatBathPrefixOff Λᶜ k`. -/
lemma integral_heatBathPrefixOff_eq_of_dlr
    (β : ℝ) (P : Finset (Plaq src dst)) (Λ : Finset (Fin N))
    {μ : Measure (Fin N → SU2)} (hDLR : IsWilsonDLROn β P Λ μ)
    {F : (Fin N → SU2) → ℝ} {M : ℝ} (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M) :
    ∀ k : ℕ, ∫ U, heatBathPrefixOff su2Haar β P Λᶜ k F U ∂μ = ∫ U, F U ∂μ := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [heatBathPrefixOff, heatBathStepOff]
    split_ifs with hlt hmem
    · exact ih
    · have hi_mem : (⟨k, hlt⟩ : Fin N) ∈ Λ := by
        simpa [Finset.mem_compl] using hmem
      have hm_k : Measurable (heatBathPrefixOff su2Haar β P Λᶜ k F) :=
        measurable_heatBathPrefixOff su2Haar β P Λᶜ hF k
      have hbd_k : ∀ U, |heatBathPrefixOff su2Haar β P Λᶜ k F U| ≤ M :=
        abs_heatBathPrefixOff_le su2Haar β P Λᶜ hF hF_bd k
      rw [hDLR ⟨k, hlt⟩ hi_mem _ M hm_k hbd_k, ih]
    · exact ih

/-- Any measure `μ` satisfying `IsWilsonDLROn β P Λ μ` is invariant under ALL iterated interior
    sweeps `(heatBathSweepOff su2Haar β P Λᶜ)^[m]`. -/
theorem integral_iter_heatBathSweepOff_eq_of_dlr
    (β : ℝ) (P : Finset (Plaq src dst)) (Λ : Finset (Fin N))
    {μ : Measure (Fin N → SU2)} (hDLR : IsWilsonDLROn β P Λ μ)
    {F : (Fin N → SU2) → ℝ} {M : ℝ} (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M) :
    ∀ m : ℕ, ∫ U, ((heatBathSweepOff su2Haar β P Λᶜ)^[m] F) U ∂μ = ∫ U, F U ∂μ := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    have hmeas_bd : ∀ n : ℕ,
        Measurable ((heatBathSweepOff su2Haar β P Λᶜ)^[n] F) ∧
        (∀ U, |((heatBathSweepOff su2Haar β P Λᶜ)^[n] F) U| ≤ M) := by
      intro n
      induction n with
      | zero => exact ⟨hF, hF_bd⟩
      | succ n ihn =>
        rw [Function.iterate_succ_apply']
        exact ⟨measurable_heatBathSweepOff su2Haar β P Λᶜ ihn.1,
          abs_heatBathSweepOff_le su2Haar β P Λᶜ ihn.1 ihn.2⟩
    rw [Function.iterate_succ_apply']
    have hstep := integral_heatBathPrefixOff_eq_of_dlr β P Λ hDLR (hmeas_bd m).1 (hmeas_bd m).2 N
    exact hstep.trans ih

end DLRSpecification

-- ============================================================================
-- Section 2: Uniform Exponential Boundary-Condition Insensitivity
-- ============================================================================

section BoundaryInsensitivity

variable {V : Type*} {N : ℕ} {src dst : Fin N → V}

/-- Pointwise uniform oscillation contraction of `(heatBathSweepOff su2Haar β P Λᶜ)^[m] F`
    for any observable `F` supported at graph distance `≥ D` from the boundary `Λᶜ`. -/
theorem iter_heatBathSweepOff_boundary_insensitivity
    (β : ℝ) (hβ : 0 ≤ β) (P : Finset (Plaq src dst)) (hsimp : ∀ p ∈ P, PlaqSimple p)
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    (Λ : Finset (Fin N)) (hBdy : Λᶜ.Nonempty)
    {ρ : ℝ} {D : ℕ}
    (hρ_pos : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hrow : ∀ i : Fin N, ∑ j : Fin N, chordalDobrushin β P i j ≤ ρ)
    (hrange : ∀ i j : Fin N, 1 < dist i j → chordalDobrushin β P i j = 0)
    {F : (Fin N → SU2) → ℝ} {L : Fin N → ℝ}
    (hF : Measurable F) (hL : HasCoordChordalLip F L) (hL_nn : ∀ k, 0 ≤ L k)
    (hsep : ∀ i : Fin N, L i ≠ 0 → D ≤ distSet dist i Λᶜ)
    (m : ℕ) (U W : Fin N → SU2) :
    |((heatBathSweepOff su2Haar β P Λᶜ)^[m] F) U -
      ((heatBathSweepOff su2Haar β P Λᶜ)^[m] F) W| ≤
      2 * (∑ i : Fin N, L i) * (ρ ^ D + ρ ^ m) := by
  set F_m := (heatBathSweepOff su2Haar β P Λᶜ)^[m] F
  set L_m := (oscSweepOff (chordalDobrushin β P) Λᶜ)^[m] L
  rcases hasCoordChordalLip_iter_heatBathSweepOff β hβ P hsimp Λᶜ hF hL hL_nn m with
    ⟨_, _, hFm_lip, hLm_nn⟩
  have hFm_osc : HasSiteOsc F_m (fun j => 2 * L_m j) :=
    hasSiteOsc_of_hasCoordChordalLip hFm_lip hLm_nn
  have hBdy_L : ∑ j ∈ Λᶜ, L_m j ≤ (∑ i : Fin N, L i) * ρ ^ D := by
    have hmon := weighted_sum_iter_oscSweepOff_le dist hdist_tri
      (chordalDobrushin_nonneg hβ P) (chordalDobrushin_diag β P)
      hρ_pos hρ1 hrow hrange hBdy hL_nn m
    have hdist_zero : ∀ j ∈ Λᶜ, distSet dist j Λᶜ = 0 := fun j hj =>
      Nat.eq_zero_of_le_zero (by
        have hle := distSet_le_of_mem (dist := dist) (e := j) hj
        rwa [hdist_self j] at hle)
    calc
      ∑ j ∈ Λᶜ, L_m j
          = ∑ j ∈ Λᶜ, ρ ^ (distSet dist j Λᶜ) * L_m j :=
            Finset.sum_congr rfl fun j hj => by rw [hdist_zero j hj, pow_zero, one_mul]
      _ ≤ ∑ j : Fin N, ρ ^ (distSet dist j Λᶜ) * L_m j :=
            Finset.sum_le_univ_sum_of_nonneg fun j =>
              mul_nonneg (pow_nonneg hρ_pos.le _) (hLm_nn j)
      _ ≤ ∑ i : Fin N, ρ ^ (distSet dist i Λᶜ) * L i := hmon
      _ ≤ ∑ i : Fin N, ρ ^ D * L i := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases h0 : L i = 0
            · simp [h0]
            · exact mul_le_mul_of_nonneg_right
                (pow_le_pow_of_le_one hρ_pos.le hρ1 (hsep i h0)) (hL_nn i)
      _ = (∑ i : Fin N, L i) * ρ ^ D := by rw [← Finset.mul_sum]; ring
  have hInt_L : ∑ j ∈ (Λᶜ)ᶜ, L_m j ≤ (∑ i : Fin N, L i) * ρ ^ m := by
    have hc := (sum_iter_oscSweepOff_compl_le (chordalDobrushin_nonneg hβ P)
      hρ_pos.le hρ1 hrow Λᶜ hL_nn m).2
    have hle : ∑ j ∈ (Λᶜ)ᶜ, L j ≤ ∑ i : Fin N, L i :=
      Finset.sum_le_univ_sum_of_nonneg hL_nn
    calc
      ∑ j ∈ (Λᶜ)ᶜ, L_m j ≤ ρ ^ m * ∑ j ∈ (Λᶜ)ᶜ, L j := hc
      _ ≤ ρ ^ m * ∑ i : Fin N, L i := mul_le_mul_of_nonneg_left hle (pow_nonneg hρ_pos.le m)
      _ = (∑ i : Fin N, L i) * ρ ^ m := by ring
  have htot_L : ∑ j : Fin N, L_m j ≤ (∑ i : Fin N, L i) * (ρ ^ D + ρ ^ m) := by
    have hpart : ∑ j : Fin N, L_m j = (∑ j ∈ Λᶜ, L_m j) + ∑ j ∈ (Λᶜ)ᶜ, L_m j :=
      (Finset.sum_add_sum_compl Λᶜ L_m).symm
    rw [hpart]; linarith
  have hdiff := le_trans (telescoping_diff_le_sum_osc hFm_osc U W).1
    (telescoping_diff_le_sum_osc hFm_osc U W).2
  have hsum2 : ∑ j : Fin N, 2 * L_m j = 2 * ∑ j : Fin N, L_m j := (Finset.mul_sum _ _ _).symm
  linarith

/-- **Volume-Uniform Exponential Boundary-Condition Insensitivity (General `0 < ρ < 1`):**
    For ANY TWO probability measures `μ₁, μ₂` satisfying the `Λ`-interior heat-bath DLR equations
    `IsWilsonDLROn β P Λ μ₁` and `IsWilsonDLROn β P Λ μ₂` (e.g., two arbitrary boundary conditions
    `U_bdy, V_bdy` on `Λᶜ`), and ANY bounded coordinate-chordal-Lipschitz observable `F` supported
    at graph distance `≥ D` from `Λᶜ`:
      **`|∫ U, F U ∂μ₁ - ∫ U, F U ∂μ₂| ≤ 2 * (∑ i, L i) * ρ ^ D`**! -/
theorem wilson_dlr_boundary_insensitivity_exp_decay
    (β : ℝ) (hβ : 0 ≤ β) (P : Finset (Plaq src dst)) (hsimp : ∀ p ∈ P, PlaqSimple p)
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    (Λ : Finset (Fin N)) (hBdy : Λᶜ.Nonempty)
    {ρ : ℝ} {D : ℕ}
    (hρ_pos : 0 < ρ) (hρ1 : ρ < 1)
    (hrow : ∀ i : Fin N, ∑ j : Fin N, chordalDobrushin β P i j ≤ ρ)
    (hrange : ∀ i j : Fin N, 1 < dist i j → chordalDobrushin β P i j = 0)
    {μ₁ μ₂ : Measure (Fin N → SU2)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hDLR₁ : IsWilsonDLROn β P Λ μ₁) (hDLR₂ : IsWilsonDLROn β P Λ μ₂)
    {F : (Fin N → SU2) → ℝ} {L : Fin N → ℝ}
    (hF : Measurable F) (hL : HasCoordChordalLip F L) (hL_nn : ∀ k, 0 ≤ L k)
    (hsep : ∀ i : Fin N, L i ≠ 0 → D ≤ distSet dist i Λᶜ) :
    |∫ U, F U ∂μ₁ - ∫ U, F U ∂μ₂| ≤ 2 * (∑ i : Fin N, L i) * ρ ^ D := by
  set MF : ℝ := |F (fun _ => SU2.one)| + 2 * ∑ i : Fin N, L i
  have hF_bd : ∀ W, |F W| ≤ MF := abs_le_of_hasCoordChordalLip hL hL_nn
  have hbound_m : ∀ m : ℕ,
      |∫ U, F U ∂μ₁ - ∫ U, F U ∂μ₂| ≤ 2 * (∑ i : Fin N, L i) * (ρ ^ D + ρ ^ m) := by
    intro m
    set F_m := (heatBathSweepOff su2Haar β P Λᶜ)^[m] F
    rcases hasCoordChordalLip_iter_heatBathSweepOff β hβ P hsimp Λᶜ hF hL hL_nn m with
      ⟨hFm_meas, hFm_bd, _, _⟩
    rw [← integral_iter_heatBathSweepOff_eq_of_dlr β P Λ hDLR₁ hF hF_bd m,
        ← integral_iter_heatBathSweepOff_eq_of_dlr β P Λ hDLR₂ hF hF_bd m]
    have hFm_int1 : Integrable F_m μ₁ :=
      Integrable.of_bound hFm_meas.aestronglyMeasurable MF
        (Eventually.of_forall fun W => by rw [Real.norm_eq_abs]; exact hFm_bd W)
    have hFm_int2 : Integrable F_m μ₂ :=
      Integrable.of_bound hFm_meas.aestronglyMeasurable MF
        (Eventually.of_forall fun W => by rw [Real.norm_eq_abs]; exact hFm_bd W)
    have hprod_eq :
        (∫ U, F_m U ∂μ₁) - (∫ W, F_m W ∂μ₂) =
          ∫ p : (Fin N → SU2) × (Fin N → SU2), (F_m p.1 - F_m p.2) ∂(μ₁.prod μ₂) := by
      have h1 : Integrable (fun p : (Fin N → SU2) × (Fin N → SU2) => F_m p.1) (μ₁.prod μ₂) :=
        hFm_int1.comp_fst μ₂
      have h2 : Integrable (fun p : (Fin N → SU2) × (Fin N → SU2) => F_m p.2) (μ₁.prod μ₂) :=
        hFm_int2.comp_snd μ₁
      rw [integral_sub h1 h2, integral_prod _ h1, integral_prod _ h2]
      simp [integral_const, probReal_univ]
    rw [hprod_eq]
    calc
      |∫ p, (F_m p.1 - F_m p.2) ∂(μ₁.prod μ₂)|
          = ‖∫ p, (F_m p.1 - F_m p.2) ∂(μ₁.prod μ₂)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ p, ‖F_m p.1 - F_m p.2‖ ∂(μ₁.prod μ₂) := norm_integral_le_integral_norm _
      _ ≤ ∫ _p, 2 * (∑ i : Fin N, L i) * (ρ ^ D + ρ ^ m) ∂(μ₁.prod μ₂) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _)
            (ae_of_all _ fun p => by
              dsimp only; rw [Real.norm_eq_abs]
              exact iter_heatBathSweepOff_boundary_insensitivity β hβ P hsimp dist
                hdist_self hdist_tri Λ hBdy hρ_pos hρ1.le hrow hrange hF hL hL_nn hsep m p.1 p.2)
      _ = 2 * (∑ i : Fin N, L i) * (ρ ^ D + ρ ^ m) := by simp [integral_const, probReal_univ]
  have htend : Tendsto (fun m : ℕ => 2 * (∑ i : Fin N, L i) * (ρ ^ D + ρ ^ m))
      atTop (𝓝 (2 * (∑ i : Fin N, L i) * (ρ ^ D + 0))) := by
    refine Tendsto.const_mul _ (Tendsto.const_add _ ?_)
    exact tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ1
  have hlim := ge_of_tendsto htend (Eventually.of_forall hbound_m)
  simpa only [add_zero] using hlim

end BoundaryInsensitivity

-- ============================================================================
-- Section 3: Exact Full-Lattice DLR Gibbs Uniqueness (`0 ≤ ρ < 1`)
-- ============================================================================

section DLRUniqueness

variable {V : Type*} {N : ℕ} {src dst : Fin N → V}

/-- **Exact Full-Lattice DLR Gibbs Uniqueness (all `0 ≤ ρ < 1`, including `β = 0`!):**
    If every row sum of `chordalDobrushin β P` is `≤ ρ < 1`, then ANY TWO probability measures
    `μ₁, μ₂` satisfying the full-lattice heat-bath DLR equations `IsWilsonDLR β P` have IDENTICAL
    expectations on EVERY bounded coordinate-chordal-Lipschitz measurable observable `F`:
      **`∫ U, F U ∂μ₁ = ∫ U, F U ∂μ₂`**! -/
theorem wilson_dlr_gibbs_uniqueness
    (β : ℝ) (hβ : 0 ≤ β) (P : Finset (Plaq src dst)) (hsimp : ∀ p ∈ P, PlaqSimple p)
    {ρ : ℝ} (hρ_nn : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hrow : ∀ i : Fin N, ∑ j : Fin N, chordalDobrushin β P i j ≤ ρ)
    {μ₁ μ₂ : Measure (Fin N → SU2)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hDLR₁ : IsWilsonDLR β P μ₁) (hDLR₂ : IsWilsonDLR β P μ₂)
    {F : (Fin N → SU2) → ℝ} {L : Fin N → ℝ}
    (hF : Measurable F) (hL : HasCoordChordalLip F L) (hL_nn : ∀ k, 0 ≤ L k) :
    ∫ U, F U ∂μ₁ = ∫ U, F U ∂μ₂ := by
  set MF : ℝ := |F (fun _ => SU2.one)| + 2 * ∑ i : Fin N, L i
  have hF_bd : ∀ W, |F W| ≤ MF := abs_le_of_hasCoordChordalLip hL hL_nn
  have hbound_m : ∀ m : ℕ,
      |∫ U, F U ∂μ₁ - ∫ U, F U ∂μ₂| ≤ 2 * (∑ i : Fin N, L i) * ρ ^ m := by
    intro m
    set F_m := (heatBathSweepOff su2Haar β P (Finset.univᶜ : Finset (Fin N)))^[m] F
    set L_m := (oscSweepOff (chordalDobrushin β P) (Finset.univᶜ : Finset (Fin N)))^[m] L
    rcases hasCoordChordalLip_iter_heatBathSweepOff β hβ P hsimp (Finset.univᶜ) hF hL hL_nn m with
      ⟨hFm_meas, hFm_bd, hFm_lip, hLm_nn⟩
    have hFm_osc : HasSiteOsc F_m (fun j => 2 * L_m j) :=
      hasSiteOsc_of_hasCoordChordalLip hFm_lip hLm_nn
    have htot_L : ∑ j : Fin N, L_m j ≤ (∑ i : Fin N, L i) * ρ ^ m := by
      have hc := (sum_iter_oscSweepOff_compl_le (chordalDobrushin_nonneg hβ P)
        hρ_nn hρ1.le hrow (Finset.univᶜ : Finset (Fin N)) hL_nn m).2
      have hcc : ((Finset.univᶜ : Finset (Fin N))ᶜ) = Finset.univ := compl_compl Finset.univ
      rw [hcc] at hc
      linarith
    rw [← integral_iter_heatBathSweepOff_eq_of_dlr β P Finset.univ hDLR₁ hF hF_bd m,
        ← integral_iter_heatBathSweepOff_eq_of_dlr β P Finset.univ hDLR₂ hF hF_bd m]
    have hFm_int1 : Integrable F_m μ₁ :=
      Integrable.of_bound hFm_meas.aestronglyMeasurable MF
        (Eventually.of_forall fun W => by rw [Real.norm_eq_abs]; exact hFm_bd W)
    have hFm_int2 : Integrable F_m μ₂ :=
      Integrable.of_bound hFm_meas.aestronglyMeasurable MF
        (Eventually.of_forall fun W => by rw [Real.norm_eq_abs]; exact hFm_bd W)
    have hprod_eq :
        (∫ U, F_m U ∂μ₁) - (∫ W, F_m W ∂μ₂) =
          ∫ p : (Fin N → SU2) × (Fin N → SU2), (F_m p.1 - F_m p.2) ∂(μ₁.prod μ₂) := by
      have h1 : Integrable (fun p : (Fin N → SU2) × (Fin N → SU2) => F_m p.1) (μ₁.prod μ₂) :=
        hFm_int1.comp_fst μ₂
      have h2 : Integrable (fun p : (Fin N → SU2) × (Fin N → SU2) => F_m p.2) (μ₁.prod μ₂) :=
        hFm_int2.comp_snd μ₁
      rw [integral_sub h1 h2, integral_prod _ h1, integral_prod _ h2]
      simp [integral_const, probReal_univ]
    rw [hprod_eq]
    calc
      |∫ p, (F_m p.1 - F_m p.2) ∂(μ₁.prod μ₂)|
          = ‖∫ p, (F_m p.1 - F_m p.2) ∂(μ₁.prod μ₂)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ p, ‖F_m p.1 - F_m p.2‖ ∂(μ₁.prod μ₂) := norm_integral_le_integral_norm _
      _ ≤ ∫ _p, 2 * (∑ i : Fin N, L i) * ρ ^ m ∂(μ₁.prod μ₂) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _)
            (ae_of_all _ fun p => by
              dsimp only; rw [Real.norm_eq_abs]
              have hdiff := le_trans (telescoping_diff_le_sum_osc hFm_osc p.1 p.2).1
                (telescoping_diff_le_sum_osc hFm_osc p.1 p.2).2
              have hsum2 : ∑ j : Fin N, 2 * L_m j = 2 * ∑ j : Fin N, L_m j :=
                (Finset.mul_sum _ _ _).symm
              linarith)
      _ = 2 * (∑ i : Fin N, L i) * ρ ^ m := by simp [integral_const, probReal_univ]
  have htend : Tendsto (fun m : ℕ => 2 * (∑ i : Fin N, L i) * ρ ^ m)
      atTop (𝓝 (2 * (∑ i : Fin N, L i) * 0)) :=
    Tendsto.const_mul _ (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ1)
  have hle0 : |∫ U, F U ∂μ₁ - ∫ U, F U ∂μ₂| ≤ 0 := by
    simpa only [mul_zero] using ge_of_tendsto htend (Eventually.of_forall hbound_m)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _)))

/-- Corollary: every full-lattice DLR measure `μ` agrees with `wilsonMeasure (prodHaar (Fin N)) β P`
    on every bounded coordinate-chordal-Lipschitz observable `F`. -/
theorem wilson_dlr_eq_wilsonMeasure
    (β : ℝ) (hβ : 0 ≤ β) (P : Finset (Plaq src dst)) (hsimp : ∀ p ∈ P, PlaqSimple p)
    {ρ : ℝ} (hρ_nn : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hrow : ∀ i : Fin N, ∑ j : Fin N, chordalDobrushin β P i j ≤ ρ)
    {μ : Measure (Fin N → SU2)} [IsProbabilityMeasure μ]
    (hDLR : IsWilsonDLR β P μ)
    {F : (Fin N → SU2) → ℝ} {L : Fin N → ℝ}
    (hF : Measurable F) (hL : HasCoordChordalLip F L) (hL_nn : ∀ k, 0 ≤ L k) :
    ∫ U, F U ∂μ = ∫ U, F U ∂(wilsonMeasure (prodHaar (Fin N)) β P) := by
  haveI : IsProbabilityMeasure (wilsonMeasure (prodHaar (Fin N)) β P) :=
    isProbabilityMeasure_wilsonMeasure (prodHaar (Fin N)) β P
  exact wilson_dlr_gibbs_uniqueness β hβ P hsimp hρ_nn hρ1 hrow hDLR
    (isWilsonDLR_wilsonMeasure β P) hF hL hL_nn

end DLRUniqueness

-- ============================================================================
-- Section 4: Unconditional 4D `SU(2)` All-Links (`β < 1/9`) & Axial (`β < 1/7`) Specializations
-- ============================================================================

section FourDSpecializations

variable {V : Type*} {N : ℕ} {src dst : Fin N → V}

/-- **Headline Theorem 1 — 4D All-Links (`0 < β < 1 / 9`) Unconditional Exponential
    Boundary-Condition Insensitivity & Exact DLR Gibbs Uniqueness:**
    On ANY 4D simple plaquette lattice (`deg ≤ 6`, `9 * β < 1`):
    1. Mass rate `m = -Real.log (9 * β) > 0`,
    2. For ANY interior region `Λ` (`Λᶜ.Nonempty`), ANY two `Λ`-DLR probability measures `μ₁, μ₂`,
       and ANY bounded coordinate-chordal-Lipschitz observable `F` at distance `≥ D` from `Λᶜ`:
         `|∫ F ∂μ₁ - ∫ F ∂μ₂| ≤ 2 * (∑ i, L i) * (9 * β) ^ D = 2 * (∑ i, L i) * exp(-m * D)`,
    3. Exact full-lattice DLR Gibbs uniqueness (`∀ μ₁ μ₂, IsWilsonDLR → ∫ F ∂μ₁ = ∫ F ∂μ₂`). -/
theorem wilson_4d_allLinks_boundary_insensitivity_and_uniqueness
    (β : ℝ) (hβ_pos : 0 < β) (hβ_lt : β < 1 / 9)
    (P : Finset (Plaq src dst)) (hsimp : ∀ p ∈ P, PlaqSimple p)
    (hdeg : ∀ i : Fin N, (incidentPlaqs P i).card ≤ 6)
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    (hdist_plaq : ∀ p ∈ P, ∀ i j : Fin N,
      plaqHasLink i p = true → plaqHasLink j p = true → dist i j ≤ 1) :
    let m : ℝ := -Real.log (9 * β)
    0 < m ∧
    (∀ (Λ : Finset (Fin N)), Λᶜ.Nonempty → ∀ (D : ℕ)
      (μ₁ μ₂ : Measure (Fin N → SU2)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      IsWilsonDLROn β P Λ μ₁ → IsWilsonDLROn β P Λ μ₂ →
      ∀ (F : (Fin N → SU2) → ℝ) (L : Fin N → ℝ),
        Measurable F → HasCoordChordalLip F L → (∀ k, 0 ≤ L k) →
        (∀ i, L i ≠ 0 → D ≤ distSet dist i Λᶜ) →
        |∫ U, F U ∂μ₁ - ∫ U, F U ∂μ₂| ≤ 2 * (∑ i : Fin N, L i) * (9 * β) ^ D ∧
        |∫ U, F U ∂μ₁ - ∫ U, F U ∂μ₂| ≤ 2 * (∑ i : Fin N, L i) * Real.exp (-m * (D : ℝ))) ∧
    (∀ (μ₁ μ₂ : Measure (Fin N → SU2)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      IsWilsonDLR β P μ₁ → IsWilsonDLR β P μ₂ →
      ∀ (F : (Fin N → SU2) → ℝ) (L : Fin N → ℝ),
        Measurable F → HasCoordChordalLip F L → (∀ k, 0 ≤ L k) →
        ∫ U, F U ∂μ₁ = ∫ U, F U ∂μ₂) := by
  have h9β_pos : 0 < 9 * β := by linarith
  have h9β_lt : 9 * β < 1 := by linarith
  have hrow : ∀ i : Fin N, ∑ j : Fin N, chordalDobrushin β P i j ≤ 9 * β :=
    chordalDobrushin_row_sum_le_allLinks hβ_pos.le P hdeg
  have hrange : ∀ i j : Fin N, 1 < dist i j → chordalDobrushin β P i j = 0 :=
    chordalDobrushin_range_one β P hdist_plaq
  have hm_pos : 0 < -Real.log (9 * β) := neg_pos.mpr (Real.log_neg h9β_pos h9β_lt)
  refine ⟨hm_pos, ?_, ?_⟩
  · intro Λ hBdy D μ₁ μ₂ _ _ hDLR₁ hDLR₂ F L hF hL hL_nn hsep
    have hpow := wilson_dlr_boundary_insensitivity_exp_decay β hβ_pos.le P hsimp dist
      hdist_self hdist_tri Λ hBdy h9β_pos h9β_lt hrow hrange hDLR₁ hDLR₂ hF hL hL_nn hsep
    have hexp : Real.exp (-(-Real.log (9 * β)) * (D : ℝ)) = (9 * β) ^ D := by
      rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log h9β_pos]
    exact ⟨hpow, by rwa [hexp]⟩
  · intro μ₁ μ₂ _ _ hDLR₁ hDLR₂ F L hF hL hL_nn
    exact wilson_dlr_gibbs_uniqueness β hβ_pos.le P hsimp h9β_pos.le h9β_lt hrow hDLR₁ hDLR₂ hF hL hL_nn

/-- **Headline Theorem 2 — 4D Axial Gauge (`0 < β < 1 / 7`) Unconditional Exponential
    Boundary-Condition Insensitivity & Exact DLR Gibbs Uniqueness:**
    On ANY 4D axial-gauge simple plaquette lattice (neighbor incidence `≤ 14`, `7 * β < 1`):
    1. Mass rate `m = -Real.log (7 * β) > 0`,
    2. Volume-uniform exponential boundary-condition insensitivity at rate `(7 * β)^D = exp(-m * D)`,
    3. Exact full-lattice DLR Gibbs uniqueness (`∀ μ₁ μ₂, IsWilsonDLR → ∫ F ∂μ₁ = ∫ F ∂μ₂`). -/
theorem wilson_4d_axial_boundary_insensitivity_and_uniqueness
    (β : ℝ) (hβ_pos : 0 < β) (hβ_lt : β < 1 / 7)
    (P : Finset (Plaq src dst)) (hsimp : ∀ p ∈ P, PlaqSimple p)
    (haxial : ∀ i : Fin N, (∑ j : Fin N, if i = j then 0 else (sharedPlaqs P i j).card) ≤ 14)
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    (hdist_plaq : ∀ p ∈ P, ∀ i j : Fin N,
      plaqHasLink i p = true → plaqHasLink j p = true → dist i j ≤ 1) :
    let m : ℝ := -Real.log (7 * β)
    0 < m ∧
    (∀ (Λ : Finset (Fin N)), Λᶜ.Nonempty → ∀ (D : ℕ)
      (μ₁ μ₂ : Measure (Fin N → SU2)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      IsWilsonDLROn β P Λ μ₁ → IsWilsonDLROn β P Λ μ₂ →
      ∀ (F : (Fin N → SU2) → ℝ) (L : Fin N → ℝ),
        Measurable F → HasCoordChordalLip F L → (∀ k, 0 ≤ L k) →
        (∀ i, L i ≠ 0 → D ≤ distSet dist i Λᶜ) →
        |∫ U, F U ∂μ₁ - ∫ U, F U ∂μ₂| ≤ 2 * (∑ i : Fin N, L i) * (7 * β) ^ D ∧
        |∫ U, F U ∂μ₁ - ∫ U, F U ∂μ₂| ≤ 2 * (∑ i : Fin N, L i) * Real.exp (-m * (D : ℝ))) ∧
    (∀ (μ₁ μ₂ : Measure (Fin N → SU2)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      IsWilsonDLR β P μ₁ → IsWilsonDLR β P μ₂ →
      ∀ (F : (Fin N → SU2) → ℝ) (L : Fin N → ℝ),
        Measurable F → HasCoordChordalLip F L → (∀ k, 0 ≤ L k) →
        ∫ U, F U ∂μ₁ = ∫ U, F U ∂μ₂) := by
  have h7β_pos : 0 < 7 * β := by linarith
  have h7β_lt : 7 * β < 1 := by linarith
  have hrow : ∀ i : Fin N, ∑ j : Fin N, chordalDobrushin β P i j ≤ 7 * β :=
    chordalDobrushin_row_sum_le_axial hβ_pos.le P haxial
  have hrange : ∀ i j : Fin N, 1 < dist i j → chordalDobrushin β P i j = 0 :=
    chordalDobrushin_range_one β P hdist_plaq
  have hm_pos : 0 < -Real.log (7 * β) := neg_pos.mpr (Real.log_neg h7β_pos h7β_lt)
  refine ⟨hm_pos, ?_, ?_⟩
  · intro Λ hBdy D μ₁ μ₂ _ _ hDLR₁ hDLR₂ F L hF hL hL_nn hsep
    have hpow := wilson_dlr_boundary_insensitivity_exp_decay β hβ_pos.le P hsimp dist
      hdist_self hdist_tri Λ hBdy h7β_pos h7β_lt hrow hrange hDLR₁ hDLR₂ hF hL hL_nn hsep
    have hexp : Real.exp (-(-Real.log (7 * β)) * (D : ℝ)) = (7 * β) ^ D := by
      rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log h7β_pos]
    exact ⟨hpow, by rwa [hexp]⟩
  · intro μ₁ μ₂ _ _ hDLR₁ hDLR₂ F L hF hL hL_nn
    exact wilson_dlr_gibbs_uniqueness β hβ_pos.le P hsimp h7β_pos.le h7β_lt hrow hDLR₁ hDLR₂ hF hL hL_nn

/-- **Exact DLR Gibbs Uniqueness Across `0 ≤ β < 1 / 9` (All-Links, Including `β = 0`):** -/
theorem wilson_4d_allLinks_dlr_uniqueness_zero_to_one_div_9
    (β : ℝ) (hβ_nn : 0 ≤ β) (hβ_lt : β < 1 / 9)
    (P : Finset (Plaq src dst)) (hsimp : ∀ p ∈ P, PlaqSimple p)
    (hdeg : ∀ i : Fin N, (incidentPlaqs P i).card ≤ 6)
    {μ₁ μ₂ : Measure (Fin N → SU2)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hDLR₁ : IsWilsonDLR β P μ₁) (hDLR₂ : IsWilsonDLR β P μ₂)
    {F : (Fin N → SU2) → ℝ} {L : Fin N → ℝ}
    (hF : Measurable F) (hL : HasCoordChordalLip F L) (hL_nn : ∀ k, 0 ≤ L k) :
    ∫ U, F U ∂μ₁ = ∫ U, F U ∂μ₂ :=
  wilson_dlr_gibbs_uniqueness β hβ_nn P hsimp (by linarith : 0 ≤ 9 * β) (by linarith : 9 * β < 1)
    (chordalDobrushin_row_sum_le_allLinks hβ_nn P hdeg) hDLR₁ hDLR₂ hF hL hL_nn

/-- **Exact DLR Gibbs Uniqueness Across `0 ≤ β < 1 / 7` (Axial Gauge, Including `β = 0`):** -/
theorem wilson_4d_axial_dlr_uniqueness_zero_to_one_div_7
    (β : ℝ) (hβ_nn : 0 ≤ β) (hβ_lt : β < 1 / 7)
    (P : Finset (Plaq src dst)) (hsimp : ∀ p ∈ P, PlaqSimple p)
    (haxial : ∀ i : Fin N, (∑ j : Fin N, if i = j then 0 else (sharedPlaqs P i j).card) ≤ 14)
    {μ₁ μ₂ : Measure (Fin N → SU2)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hDLR₁ : IsWilsonDLR β P μ₁) (hDLR₂ : IsWilsonDLR β P μ₂)
    {F : (Fin N → SU2) → ℝ} {L : Fin N → ℝ}
    (hF : Measurable F) (hL : HasCoordChordalLip F L) (hL_nn : ∀ k, 0 ≤ L k) :
    ∫ U, F U ∂μ₁ = ∫ U, F U ∂μ₂ :=
  wilson_dlr_gibbs_uniqueness β hβ_nn P hsimp (by linarith : 0 ≤ 7 * β) (by linarith : 7 * β < 1)
    (chordalDobrushin_row_sum_le_axial hβ_nn P haxial) hDLR₁ hDLR₂ hF hL hL_nn

/-- **Master Wave 12 Package (`wilson_4d_unconditional_boundary_uniqueness_and_corr_decay_master`):**
    On ANY 4D all-links simple plaquette lattice at `0 < β < 1 / 9`, simultaneously delivers:
    1. Volume-uniform exponential boundary-condition insensitivity at rate `(9 * β)^D = exp(-m * D)`,
    2. Exact full-lattice DLR Gibbs uniqueness (`∀ μ₁ μ₂, IsWilsonDLR → ∫ F ∂μ₁ = ∫ F ∂μ₂`),
    3. Wave 11's unconditional volume-uniform exponential spatial correlation decay on `wilsonMeasure`! -/
theorem wilson_4d_unconditional_boundary_uniqueness_and_corr_decay_master
    (β : ℝ) (hβ_pos : 0 < β) (hβ_lt : β < 1 / 9)
    (P : Finset (Plaq src dst)) (hsimp : ∀ p ∈ P, PlaqSimple p)
    (hdeg : ∀ i : Fin N, (incidentPlaqs P i).card ≤ 6)
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    (hdist_plaq : ∀ p ∈ P, ∀ i j : Fin N,
      plaqHasLink i p = true → plaqHasLink j p = true → dist i j ≤ 1) :
    let m : ℝ := -Real.log (9 * β)
    0 < m ∧
    (∀ (Λ : Finset (Fin N)), Λᶜ.Nonempty → ∀ (D : ℕ)
      (μ₁ μ₂ : Measure (Fin N → SU2)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      IsWilsonDLROn β P Λ μ₁ → IsWilsonDLROn β P Λ μ₂ →
      ∀ (F : (Fin N → SU2) → ℝ) (L : Fin N → ℝ),
        Measurable F → HasCoordChordalLip F L → (∀ k, 0 ≤ L k) →
        (∀ i, L i ≠ 0 → D ≤ distSet dist i Λᶜ) →
        |∫ U, F U ∂μ₁ - ∫ U, F U ∂μ₂| ≤ 2 * (∑ i : Fin N, L i) * Real.exp (-m * (D : ℝ))) ∧
    (∀ (μ₁ μ₂ : Measure (Fin N → SU2)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      IsWilsonDLR β P μ₁ → IsWilsonDLR β P μ₂ →
      ∀ (F : (Fin N → SU2) → ℝ) (L : Fin N → ℝ),
        Measurable F → HasCoordChordalLip F L → (∀ k, 0 ≤ L k) →
        ∫ U, F U ∂μ₁ = ∫ U, F U ∂μ₂) ∧
    (∀ (D : ℕ) (M_G : ℝ) (S_G : Finset (Fin N)) (F G : (Fin N → SU2) → ℝ) (L : Fin N → ℝ),
      Measurable F → Measurable G → HasCoordChordalLip F L → (∀ k, 0 ≤ L k) →
      (∀ U, |G U| ≤ M_G) → (∀ i ∉ S_G, ∀ U u, G (Function.update U i u) = G U) →
      (∀ i, L i ≠ 0 → D ≤ distSet dist i S_G) →
      |cov (wilsonMeasure (prodHaar (Fin N)) β P) F G| ≤
        2 * M_G * (∑ i : Fin N, L i) * Real.exp (-m * (D : ℝ))) := by
  have hb := wilson_4d_allLinks_boundary_insensitivity_and_uniqueness β hβ_pos hβ_lt P hsimp hdeg
    dist hdist_self hdist_tri hdist_plaq
  exact ⟨hb.1,
    fun Λ hBdy D μ₁ μ₂ _ _ h1 h2 F L hF hL hL_nn hsep =>
      (hb.2.1 Λ hBdy D μ₁ μ₂ h1 h2 F L hF hL hL_nn hsep).2,
    hb.2.2,
    fun D M_G S_G F G L hF hG hL hL_nn hG_bd hG_supp hsep =>
      (wilson_4d_allLinks_exp_corr_decay_beta_lt_one_div_9 dist hdist_self hdist_tri
        β hβ_pos hβ_lt P hsimp hdeg hdist_plaq hF hG hL hL_nn hG_bd hG_supp hsep).2.2⟩

end FourDSpecializations

#print axioms MathIR.YM.SU2Unconditional4DWilsonBoundaryUniquenessBridge.isWilsonDLR_wilsonMeasure
#print axioms MathIR.YM.SU2Unconditional4DWilsonBoundaryUniquenessBridge.iter_heatBathSweepOff_boundary_insensitivity
#print axioms MathIR.YM.SU2Unconditional4DWilsonBoundaryUniquenessBridge.wilson_dlr_boundary_insensitivity_exp_decay
#print axioms MathIR.YM.SU2Unconditional4DWilsonBoundaryUniquenessBridge.wilson_dlr_gibbs_uniqueness
#print axioms MathIR.YM.SU2Unconditional4DWilsonBoundaryUniquenessBridge.wilson_dlr_eq_wilsonMeasure
#print axioms MathIR.YM.SU2Unconditional4DWilsonBoundaryUniquenessBridge.wilson_4d_allLinks_boundary_insensitivity_and_uniqueness
#print axioms MathIR.YM.SU2Unconditional4DWilsonBoundaryUniquenessBridge.wilson_4d_axial_boundary_insensitivity_and_uniqueness
#print axioms MathIR.YM.SU2Unconditional4DWilsonBoundaryUniquenessBridge.wilson_4d_allLinks_dlr_uniqueness_zero_to_one_div_9
#print axioms MathIR.YM.SU2Unconditional4DWilsonBoundaryUniquenessBridge.wilson_4d_axial_dlr_uniqueness_zero_to_one_div_7
#print axioms MathIR.YM.SU2Unconditional4DWilsonBoundaryUniquenessBridge.wilson_4d_unconditional_boundary_uniqueness_and_corr_decay_master

end MathIR.YM.SU2Unconditional4DWilsonBoundaryUniquenessBridge
