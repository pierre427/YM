/-
  MathIR/YM/SU2LocalPlaquetteUVLocalizationBridge.lean
  ----------------------------------------------------
  Individual-Plaquette and Local-Block UV Small-Field Localization Directly on
  the Actual 4D `SU(2)` Wilson Measure (`leanprover/lean4:v4.32.0`, targeted
  Mathlib imports only, zero `sorry`, zero warnings, standard axioms only).

  Constructive Yang–Mills Follow-Up Wave (Categories C & D):
  Upgrades `SU2Wilson4DUVStabilityAndSchwingerDysonBridge`'s *average* plaquette
  concentration (`wilson_uv_plaquette_concentration_all_beta`) to **individual-
  plaquette and local-block UV small-field localization** on the actual 4D
  product-Haar `SU(2)` Wilson measure (`wilsonMeasure` and `torusWilsonMeasure`):

  1. **Individual-Plaquette UV Concentration (General Equal-Expectation Lattices):**
     - `wilson_individual_plaquette_uv_concentration_of_equal_expect`:
       on any finite lattice `(L, P)` (`P.Nonempty`) whose plaquettes have equal
       expectation (e.g., translation/rotation-symmetric lattices), EVERY
       individual plaquette `p ∈ P` satisfies
       `0 ≤ 1 - E_{β,P}[W_p] ≤ (1 + (|L| / |P|) * ((3 / 2) * log β + 6)) / β`
       for ALL `β ≥ 1`, uniformly in lattice volume.
  2. **Markov / Chebyshev Individual-Plaquette Large-Field Tail Bound:**
     - `wilsonMeasure_plaq_large_field_markov`:
       for ANY probability measure `μ₀`, ANY `β`, ANY `p`, and ANY `ε > 0`,
       `P_{β,P}(1 - W_p ≥ ε) ≤ (1 - E_{β,P}[W_p]) / ε`.
     - `wilsonMeasure_individual_plaq_large_field_uv_bound`:
       under equal-expectation plaquettes on `prodHaar L su2HaarOnSU2`, for ALL
       `β ≥ 1` and `ε > 0`,
       `P_{β,P}(1 - W_p ≥ ε) ≤ uvPlaqDefectBound (|L| / |P|) β / ε`,
       which vanishes as `β → +∞`, uniformly in lattice volume.
  3. **Local `k`-Plaquette Block Small-Field Union Localization & Continuum Trajectory:**
     - `wilsonMeasure_block_large_field_union_bound`:
       for any finite block `B ⊆ P` of `k = B.card` plaquettes,
       `P_{β,P}(∃ p ∈ B, 1 - W_p ≥ ε) ≤ k * (uvPlaqDefectBound (|L| / |P|) β / ε)`.
     - `wilsonMeasure_block_large_field_continuum_trajectory` and
       `wilsonMeasure_2x2x2x2_block_large_field_continuum`:
       along the 4D `SU(2)` 1-loop continuum trajectory `β(a) = su2Beta1Loop Λ a`,
       for any local block `B` of size `k` (in particular a `2^4` block with
       `k = 24` plaquettes), the block large-field probability is bounded by
       `k * uvPlaqDefectBound R (su2Beta1Loop Λ a) / ε → 0` as `a → 0⁺`,
       uniformly in lattice volume.
  4. **Unconditional 4D Periodic Torus Realization (`Torus4D N`) & Exact
     Exponential-Moment / Chessboard Upgrade (`β ≥ 64`):**
     - Proves `su2HaarOnSU2_eq_su2Haar` (exact equality of the two Haar
       constructions on `SU2`) and embeds `TorusPlaq N` into `Plaq torusSrc torusDst`
       with exact ratio `|L| / |P| = 2 / 3`.
     - Proves unconditional translation AND coordinate-permutation symmetry of
       `torusWilsonExpect N β`, discharging the equal-expectation hypothesis
       unconditionally on `Torus4D N`!
     - `torus_individual_plaquette_uv_concentration_unconditional`:
       for ALL `N ≥ 1`, ALL `β ≥ 1`, and EVERY individual plaquette `p : TorusPlaq N`,
       `0 ≤ 1 - E_{N,β}[W_p] ≤ (Real.log β + 5) / β`.
     - `torus_block_large_field_markov_unconditional`:
       for ALL `N ≥ 1`, ALL `β ≥ 1`, ALL `ε > 0`, and EVERY block `B : Finset (TorusPlaq N)`,
       `P_{N,β}(∃ p ∈ B, 1 - W_p ≥ ε) ≤ B.card * ((Real.log β + 5) / (β * ε))`.
     - `torus_single_plaq_exp_moment_bound`:
       using 4D torus reflection-positivity chessboard (`torus_plaq_expect_reflect_cs`
       + `torus_chessboard_4d_indicator_rpow`) and `wilson_free_energy_uv_lower_bound`,
       proves for ALL `N ≥ 1`, ALL `β ≥ 1`, ALL `0 ≤ t ≤ β`, and EVERY `p : TorusPlaq N`:
       `E_{N,β}[exp(t * (1 - W_p))] ≤ Real.exp 30 * β ^ 6` (uniformly in `N`).
     - `torus_block_large_field_chernoff_exponential`:
       for ALL `N ≥ 1`, ALL `β ≥ 1`, ALL `ε > 0`, and EVERY block `B : Finset (TorusPlaq N)`,
       `P_{N,β}(∃ p ∈ B, 1 - W_p ≥ ε) ≤ B.card * (Real.exp 30 * β ^ 6 * Real.exp (-β * ε))`.
     - `torus_block_large_field_chessboard_beta_ge_64`:
       connects directly to `torus_weak_coupling_large_field_nonpercolation`:
       at the Balaban threshold `γ(β) = (124 + 9 * Real.log β) / β`, for ALL `N ≥ 1`
       and `β ≥ 64` (where `β ^ (-(1 / 6)) ≤ 1 / 2`), every cluster `Ω` satisfies
       `P_{N,β}(∀ p ∈ Ω, 1 - W_p ≥ γ(β)) ≤ (1 / 400)^|Ω| * (β ^ (-(1/6)))^|Ω| ≤ (1 / 800)^|Ω|`,
       and every local block `B` satisfies
       `P_{N,β}(∃ p ∈ B, 1 - W_p ≥ γ(β)) ≤ B.card * (1 / 400) * β ^ (-(1 / 6)) ≤ B.card / 800`,
       vanishing as `a → 0⁺` along `su2Beta1Loop Λ a`.
       Alignment note (lane L5a, 2026-12-03): since `1 - ½Tr U ≤ 2`, the large-field event has
       positive probability only when `γ(β) < 2`, i.e. `β > β* ≈ 81.82` (root of `124 + 9 log β = 2β`). On
       `64 ≤ β ≤ β*` the bound holds trivially (null event; at `β = 64`, `γ ≈ 2.52`).

  `what_it_does_not_establish`:
  - Establishes individual-plaquette UV concentration, Markov and Chernoff
    exponential-moment large-field tail bounds, local `k`-plaquette block
    small-field union localization (including `k = 24`), and chessboard
    non-percolation coupling at `β ≥ 64` on the actual 4D `SU(2)` Wilson measure,
    uniformly in lattice volume.
  - Does NOT establish multi-scale Balaban renormalization-group block-spin
    effective action control, axial/Coulomb gauge fixing on `k`-blocks,
    uniform-in-volume exponential clustering / positive mass gap at large `β`,
    or the existence of the 4D continuum `SU(2)` Yang–Mills quantum field theory
    (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDysonBridge
import MathIR.YM.SU24DTorusReflectionPositivityAndLargeField

set_option maxHeartbeats 800000

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology Set
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ContinuumTrajectoryAndLowerBound
open MathIR.YM.SU2WilsonPolynomialVarianceLowerBound
open MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDyson
open MathIR.YM.SU24DTorusReflectionPositivityAndLargeField
open MathIR.YM.TorusChessboardEstimate

namespace MathIR.YM.SU2LocalPlaquetteUVLocalization

-- ============================================================================
-- Section 1: General Finite-Lattice Individual-Plaquette UV Concentration
-- ============================================================================

section IndividualPlaquetteUVConcentration

variable {V L : Type*} {src dst : L → V}

/-- Plaquette action defect `1 - (1/2) Re Tr(U_p) ∈ [0, 2]` for a single plaquette `p`. -/
def plaqDefect (p : Plaq src dst) (U : L → SU2) : ℝ :=
  1 - SU2.halfTr (plaqHolonomy U p)

lemma plaqDefect_nonneg (p : Plaq src dst) (U : L → SU2) :
    0 ≤ plaqDefect p U := by
  unfold plaqDefect
  have h := (abs_le.mp (SU2.abs_halfTr_le_one (plaqHolonomy U p))).2
  linarith

lemma plaqDefect_le_two (p : Plaq src dst) (U : L → SU2) :
    plaqDefect p U ≤ 2 := by
  unfold plaqDefect
  have h := (abs_le.mp (SU2.abs_halfTr_le_one (plaqHolonomy U p))).1
  linarith

lemma measurable_plaqDefect (p : Plaq src dst) :
    Measurable (plaqDefect p) :=
  measurable_const.sub (SU2.measurable_halfTr.comp (measurable_plaqHolonomy p))

/-- Exact expectation identity `E_{β,P}[1 - W_p] = 1 - E_{β,P}[W_p]`. -/
theorem wilsonExpect_plaqDefect_eq (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) (p : Plaq src dst) :
    wilsonExpect μ₀ β P (plaqDefect p) =
      1 - wilsonExpect μ₀ β P (fun U => SU2.halfTr (plaqHolonomy U p)) := by
  unfold wilsonExpect plaqDefect
  have hint_w : Integrable (wilsonWeight β P) μ₀ := integrable_wilsonWeight μ₀ β P
  have hint_p : Integrable (fun U => SU2.halfTr (plaqHolonomy U p) * wilsonWeight β P U) μ₀ := by
    refine Integrable.of_bound
      ((SU2.measurable_halfTr.comp (measurable_plaqHolonomy p)).mul
        (measurable_wilsonWeight β P)).aestronglyMeasurable
      (Real.exp (|β| * (P.card : ℝ))) (Filter.Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonWeight_pos β P U)]
    exact (mul_le_mul_of_nonneg_right (SU2.abs_halfTr_le_one _) (wilsonWeight_pos β P U).le).trans
      (by simpa using (wilsonWeight_pos_and_bounded β P U).2)
  have hsub : (fun U => (1 - SU2.halfTr (plaqHolonomy U p)) * wilsonWeight β P U) =
      fun U => wilsonWeight β P U - SU2.halfTr (plaqHolonomy U p) * wilsonWeight β P U := by
    funext U; ring
  rw [hsub, integral_sub hint_w hint_p, mul_sub]
  have hZ : (wilsonZ μ₀ β P)⁻¹ * ∫ U, wilsonWeight β P U ∂μ₀ = 1 :=
    inv_mul_cancel₀ (wilsonZ_pos μ₀ β P).ne'
  rw [hZ]

/-- **Theorem 1 (`wilson_individual_plaquette_uv_concentration_of_equal_expect`):**
    On any finite lattice `(L, P)` (`P.Nonempty`) where all plaquettes in `P`
    have equal expectation under the actual 4D product-Haar `SU(2)` Wilson
    measure (e.g., translation/rotation-symmetric lattices), EVERY individual
    plaquette `p ∈ P` satisfies
      `0 ≤ 1 - E_{β,P}[W_p] ≤ (1 + (|L| / |P|) * ((3 / 2) * Real.log β + 6)) / β`
    for ALL `β ≥ 1`, uniformly in lattice volume. -/
theorem wilson_individual_plaquette_uv_concentration_of_equal_expect [Fintype L]
    {β : ℝ} (hβ : 1 ≤ β) (P : Finset (Plaq src dst)) (hP : P.Nonempty)
    (hSym : ∀ p ∈ P, ∀ q ∈ P,
      wilsonExpect (SU2ProductHaarWilsonAreaLaw.prodHaar L SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2)
        β P (fun U => SU2.halfTr (plaqHolonomy U p)) =
      wilsonExpect (SU2ProductHaarWilsonAreaLaw.prodHaar L SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2)
        β P (fun U => SU2.halfTr (plaqHolonomy U q)))
    {p : Plaq src dst} (hp : p ∈ P) :
    0 ≤ 1 - wilsonExpect
        (SU2ProductHaarWilsonAreaLaw.prodHaar L SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2)
        β P (fun U => SU2.halfTr (plaqHolonomy U p)) ∧
    1 - wilsonExpect
        (SU2ProductHaarWilsonAreaLaw.prodHaar L SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2)
        β P (fun U => SU2.halfTr (plaqHolonomy U p)) ≤
      uvPlaqDefectBound ((Fintype.card L : ℝ) / (P.card : ℝ)) β := by
  have hPpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  have havg :
      avgPlaqExpect
        (SU2ProductHaarWilsonAreaLaw.prodHaar L SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2) β P =
      wilsonExpect
        (SU2ProductHaarWilsonAreaLaw.prodHaar L SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2)
        β P (fun U => SU2.halfTr (plaqHolonomy U p)) := by
    unfold avgPlaqExpect
    have hsum :
        ∑ q ∈ P, wilsonExpect
          (SU2ProductHaarWilsonAreaLaw.prodHaar L SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2)
          β P (fun U => SU2.halfTr (plaqHolonomy U q)) =
        (P.card : ℝ) * wilsonExpect
          (SU2ProductHaarWilsonAreaLaw.prodHaar L SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2)
          β P (fun U => SU2.halfTr (plaqHolonomy U p)) := by
      calc ∑ q ∈ P, wilsonExpect
            (SU2ProductHaarWilsonAreaLaw.prodHaar L SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2)
            β P (fun U => SU2.halfTr (plaqHolonomy U q))
          = ∑ _q ∈ P, wilsonExpect
              (SU2ProductHaarWilsonAreaLaw.prodHaar L SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2)
              β P (fun U => SU2.halfTr (plaqHolonomy U p)) :=
            Finset.sum_congr rfl fun q hq => hSym q hq p hp
        _ = (P.card : ℝ) * wilsonExpect
              (SU2ProductHaarWilsonAreaLaw.prodHaar L SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2)
              β P (fun U => SU2.halfTr (plaqHolonomy U p)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    field_simp [hPpos.ne']
  have hconc := wilson_uv_plaquette_concentration_all_beta (L := L) hβ P hP
  rw [havg] at hconc
  exact hconc

end IndividualPlaquetteUVConcentration

-- ============================================================================
-- Section 2: Markov / Chebyshev Individual-Plaquette Large-Field Tail Bound
-- ============================================================================

section MarkovPlaquetteLargeFieldTail

variable {V L : Type*} {src dst : L → V}

/-- Single-plaquette large-field event `{U | 1 - (1/2) Re Tr(U_p) ≥ ε}`. -/
def plaqLargeFieldEvent (p : Plaq src dst) (ε : ℝ) : Set (L → SU2) :=
  { U : L → SU2 | ε ≤ plaqDefect p U }

lemma measurableSet_plaqLargeFieldEvent (p : Plaq src dst) (ε : ℝ) :
    MeasurableSet (plaqLargeFieldEvent p ε) :=
  measurableSet_le measurable_const (measurable_plaqDefect p)

/-- Exact identity expressing the `wilsonMeasure` probability of any measurable
    event `A` as the `wilsonExpect` of its `{0, 1}` indicator. -/
theorem wilsonMeasure_toReal_eq_wilsonExpect_indicator
    (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) {A : Set (L → SU2)} (hA : MeasurableSet A) :
    (wilsonMeasure μ₀ β P A).toReal =
      wilsonExpect μ₀ β P (A.indicator (fun _ => (1 : ℝ))) := by
  have hZpos : 0 < wilsonZ μ₀ β P := wilsonZ_pos μ₀ β P
  unfold wilsonMeasure wilsonExpect
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [withDensity_apply _ hA, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hZpos.le]
  congr 1
  have hint_on : IntegrableOn (wilsonWeight β P) A μ₀ :=
    (integrable_wilsonWeight μ₀ β P).integrableOn
  have hlint :
      ∫⁻ U in A, ENNReal.ofReal (wilsonWeight β P U) ∂μ₀ =
        ENNReal.ofReal (∫ U in A, wilsonWeight β P U ∂μ₀) :=
    (ofReal_integral_eq_lintegral_ofReal hint_on
      (Filter.Eventually.of_forall fun U => (wilsonWeight_pos β P U).le)).symm
  rw [hlint, ENNReal.toReal_ofReal
      (setIntegral_nonneg hA fun U _ => (wilsonWeight_pos β P U).le),
      ← integral_indicator hA]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  by_cases hU : U ∈ A <;> simp [hU]

/-- **Theorem 2A (`wilsonMeasure_plaq_large_field_markov`):**
    Markov / Chebyshev individual-plaquette large-field tail bound on `wilsonMeasure`:
    for ANY probability measure `μ₀`, ANY `β`, ANY `P`, ANY `p`, and ANY `ε > 0`,
      `P_{β,P}(1 - W_p ≥ ε) ≤ (1 - E_{β,P}[W_p]) / ε`. -/
theorem wilsonMeasure_plaq_large_field_markov
    (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) (p : Plaq src dst) {ε : ℝ} (hε : 0 < ε) :
    (wilsonMeasure μ₀ β P (plaqLargeFieldEvent p ε)).toReal ≤
      (1 - wilsonExpect μ₀ β P (fun U => SU2.halfTr (plaqHolonomy U p))) / ε := by
  have hZpos : 0 < wilsonZ μ₀ β P := wilsonZ_pos μ₀ β P
  have hA : MeasurableSet (plaqLargeFieldEvent p ε) := measurableSet_plaqLargeFieldEvent p ε
  rw [wilsonMeasure_toReal_eq_wilsonExpect_indicator μ₀ β P hA,
      ← wilsonExpect_plaqDefect_eq μ₀ β P p]
  have hpt : ∀ U : L → SU2,
      (ε * (plaqLargeFieldEvent p ε).indicator (fun _ => (1 : ℝ)) U) * wilsonWeight β P U ≤
        plaqDefect p U * wilsonWeight β P U := by
    intro U
    refine mul_le_mul_of_nonneg_right ?_ (wilsonWeight_pos β P U).le
    by_cases hU : U ∈ plaqLargeFieldEvent p ε
    · rw [Set.indicator_of_mem hU, mul_one]
      exact hU
    · rw [Set.indicator_of_notMem hU, mul_zero]
      exact plaqDefect_nonneg p U
  have hint_lhs :
      Integrable
        (fun U => (ε * (plaqLargeFieldEvent p ε).indicator (fun _ => (1 : ℝ)) U) *
          wilsonWeight β P U) μ₀ := by
    have heq :
        (fun U => (ε * (plaqLargeFieldEvent p ε).indicator (fun _ => (1 : ℝ)) U) *
          wilsonWeight β P U) =
        fun U => ε * (plaqLargeFieldEvent p ε).indicator (wilsonWeight β P) U := by
      funext U
      by_cases hU : U ∈ plaqLargeFieldEvent p ε <;> simp [hU]
    rw [heq]
    exact ((integrable_wilsonWeight μ₀ β P).indicator hA).const_mul ε
  have hint_rhs : Integrable (fun U => plaqDefect p U * wilsonWeight β P U) μ₀ := by
    refine Integrable.of_bound
      ((measurable_plaqDefect p).mul (measurable_wilsonWeight β P)).aestronglyMeasurable
      (2 * Real.exp (|β| * (P.card : ℝ))) (Filter.Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (plaqDefect_nonneg p U),
        abs_of_pos (wilsonWeight_pos β P U)]
    exact mul_le_mul (plaqDefect_le_two p U) (wilsonWeight_pos_and_bounded β P U).2
      (wilsonWeight_pos β P U).le (by norm_num)
  have hint_le := integral_mono hint_lhs hint_rhs hpt
  have hpull :
      ∫ U, (ε * (plaqLargeFieldEvent p ε).indicator (fun _ => (1 : ℝ)) U) *
          wilsonWeight β P U ∂μ₀ =
        ε * ∫ U, (plaqLargeFieldEvent p ε).indicator (fun _ => (1 : ℝ)) U *
          wilsonWeight β P U ∂μ₀ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    ring
  rw [hpull] at hint_le
  have hmul :
      ε * wilsonExpect μ₀ β P ((plaqLargeFieldEvent p ε).indicator (fun _ => (1 : ℝ))) ≤
        wilsonExpect μ₀ β P (plaqDefect p) := by
    unfold wilsonExpect
    have hZ := mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hZpos).le
    linarith
  exact (le_div_iff₀ hε).mpr (by linarith)

/-- `uvPlaqDefectBound R β / ε → 0` as `β → +∞` for every `R` and `ε > 0`. -/
theorem tendsto_uvPlaqDefectBound_div_eps_atTop (R : ℝ) {ε : ℝ} (_hε : 0 < ε) :
    Tendsto (fun β : ℝ => uvPlaqDefectBound R β / ε) atTop (𝓝 0) := by
  simpa using (tendsto_uvPlaqDefectBound_atTop R).div_const ε

/-- **Theorem 2B (`wilsonMeasure_individual_plaq_large_field_uv_bound`):**
    Individual-plaquette Markov UV large-field tail bound on the actual product-Haar
    `SU(2)` Wilson measure: under equal-expectation plaquettes, for ALL `β ≥ 1`,
    ALL `ε > 0`, and EVERY `p ∈ P`,
      `P_{β,P}(1 - W_p ≥ ε) ≤ uvPlaqDefectBound (|L| / |P|) β / ε`,
    uniformly in lattice volume (and `≤ uvPlaqDefectBound R β / ε → 0` as `β → +∞`
    whenever `|L| / |P| ≤ R`). -/
theorem wilsonMeasure_individual_plaq_large_field_uv_bound [Fintype L]
    {β ε : ℝ} (hβ : 1 ≤ β) (hε : 0 < ε)
    (P : Finset (Plaq src dst)) (hP : P.Nonempty)
    (hSym : ∀ p ∈ P, ∀ q ∈ P,
      wilsonExpect (SU2ProductHaarWilsonAreaLaw.prodHaar L SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2)
        β P (fun U => SU2.halfTr (plaqHolonomy U p)) =
      wilsonExpect (SU2ProductHaarWilsonAreaLaw.prodHaar L SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2)
        β P (fun U => SU2.halfTr (plaqHolonomy U q)))
    {p : Plaq src dst} (hp : p ∈ P) :
    (wilsonMeasure
        (SU2ProductHaarWilsonAreaLaw.prodHaar L SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2)
        β P (plaqLargeFieldEvent p ε)).toReal ≤
      uvPlaqDefectBound ((Fintype.card L : ℝ) / (P.card : ℝ)) β / ε := by
  have hmarkov := wilsonMeasure_plaq_large_field_markov
    (SU2ProductHaarWilsonAreaLaw.prodHaar L SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2) β P p hε
  have hconc := (wilson_individual_plaquette_uv_concentration_of_equal_expect hβ P hP hSym hp).2
  exact hmarkov.trans (div_le_div_of_nonneg_right hconc hε.le)

end MarkovPlaquetteLargeFieldTail

-- ============================================================================
-- Section 3: Local `k`-Plaquette Block Small-Field Union Localization
-- ============================================================================

section LocalBlockUnionLocalization

variable {V L : Type*} {src dst : L → V}

/-- Local `k`-plaquette block large-field event `{U | ∃ p ∈ B, 1 - W_p ≥ ε}`. -/
def blockLargeFieldEvent (B : Finset (Plaq src dst)) (ε : ℝ) : Set (L → SU2) :=
  { U : L → SU2 | ∃ p ∈ B, ε ≤ plaqDefect p U }

lemma blockLargeFieldEvent_eq_biUnion (B : Finset (Plaq src dst)) (ε : ℝ) :
    blockLargeFieldEvent B ε = ⋃ p ∈ B, plaqLargeFieldEvent p ε := by
  ext U
  simp [blockLargeFieldEvent, plaqLargeFieldEvent]

lemma measurableSet_blockLargeFieldEvent (B : Finset (Plaq src dst)) (ε : ℝ) :
    MeasurableSet (blockLargeFieldEvent B ε) := by
  rw [blockLargeFieldEvent_eq_biUnion]
  exact Finset.measurableSet_biUnion B fun p _ => measurableSet_plaqLargeFieldEvent p ε

/-- Finite union bound on `wilsonMeasure` for any local block `B`. -/
lemma wilsonMeasure_block_le_sum (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P B : Finset (Plaq src dst)) (ε : ℝ) :
    (wilsonMeasure μ₀ β P (blockLargeFieldEvent B ε)).toReal ≤
      ∑ p ∈ B, (wilsonMeasure μ₀ β P (plaqLargeFieldEvent p ε)).toReal := by
  haveI : IsProbabilityMeasure (wilsonMeasure μ₀ β P) :=
    isProbabilityMeasure_wilsonMeasure μ₀ β P
  rw [blockLargeFieldEvent_eq_biUnion]
  have hle :
      wilsonMeasure μ₀ β P (⋃ p ∈ B, plaqLargeFieldEvent p ε) ≤
        ∑ p ∈ B, wilsonMeasure μ₀ β P (plaqLargeFieldEvent p ε) :=
    measure_biUnion_finset_le B (fun p => plaqLargeFieldEvent p ε)
  have hne : ∑ p ∈ B, wilsonMeasure μ₀ β P (plaqLargeFieldEvent p ε) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun p _ => measure_ne_top _ _
  have hreal := ENNReal.toReal_mono hne hle
  rwa [ENNReal.toReal_sum (fun p _ => measure_ne_top _ _)] at hreal

/-- **Theorem 3A (`wilsonMeasure_block_large_field_union_bound`):**
    Local `k`-plaquette block small-field union localization on `wilsonMeasure`:
    under equal-expectation plaquettes on `prodHaar L su2HaarOnSU2`, for EVERY
    finite block `B ⊆ P` of `k = B.card` plaquettes, ALL `β ≥ 1`, and ALL `ε > 0`,
      `P_{β,P}(∃ p ∈ B, 1 - W_p ≥ ε) ≤ B.card * (uvPlaqDefectBound (|L| / |P|) β / ε)`. -/
theorem wilsonMeasure_block_large_field_union_bound [Fintype L]
    {β ε : ℝ} (hβ : 1 ≤ β) (hε : 0 < ε)
    (P B : Finset (Plaq src dst)) (hP : P.Nonempty) (hBP : B ⊆ P)
    (hSym : ∀ p ∈ P, ∀ q ∈ P,
      wilsonExpect (SU2ProductHaarWilsonAreaLaw.prodHaar L SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2)
        β P (fun U => SU2.halfTr (plaqHolonomy U p)) =
      wilsonExpect (SU2ProductHaarWilsonAreaLaw.prodHaar L SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2)
        β P (fun U => SU2.halfTr (plaqHolonomy U q))) :
    (wilsonMeasure
        (SU2ProductHaarWilsonAreaLaw.prodHaar L SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2)
        β P (blockLargeFieldEvent B ε)).toReal ≤
      (B.card : ℝ) * (uvPlaqDefectBound ((Fintype.card L : ℝ) / (P.card : ℝ)) β / ε) := by
  calc
    (wilsonMeasure
        (SU2ProductHaarWilsonAreaLaw.prodHaar L SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2)
        β P (blockLargeFieldEvent B ε)).toReal
      ≤ ∑ p ∈ B, (wilsonMeasure
          (SU2ProductHaarWilsonAreaLaw.prodHaar L SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2)
          β P (plaqLargeFieldEvent p ε)).toReal :=
        wilsonMeasure_block_le_sum _ β P B ε
    _ ≤ ∑ _p ∈ B, (uvPlaqDefectBound ((Fintype.card L : ℝ) / (P.card : ℝ)) β / ε) :=
        Finset.sum_le_sum fun p hp =>
          wilsonMeasure_individual_plaq_large_field_uv_bound hβ hε P hP hSym (hBP hp)
    _ = (B.card : ℝ) * (uvPlaqDefectBound ((Fintype.card L : ℝ) / (P.card : ℝ)) β / ε) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Explicit local-block UV tail upper bound `k * (uvPlaqDefectBound R β / ε)`. -/
noncomputable def blockUVTailBound (k : ℕ) (R ε β : ℝ) : ℝ :=
  (k : ℝ) * (uvPlaqDefectBound R β / ε)

/-- Along the 4D `SU(2)` 1-loop continuum trajectory `su2Beta1Loop Λ a`,
    `blockUVTailBound k R ε (su2Beta1Loop Λ a) → 0` as `a → 0⁺`. -/
theorem blockUVTailBound_tendsto_zero_continuum {Λ : ℝ} (hΛ : 0 < Λ)
    (k : ℕ) (R : ℝ) {ε : ℝ} (_hε : 0 < ε) :
    Tendsto (fun a : ℝ => blockUVTailBound k R ε (su2Beta1Loop Λ a)) (𝓝[>] 0) (𝓝 0) := by
  unfold blockUVTailBound
  simpa using ((uvPlaqDefectBound_tendsto_zero_continuum hΛ R).div_const ε).const_mul (k : ℝ)

/-- **Theorem 3B (`wilsonMeasure_block_large_field_continuum_trajectory`):**
    Uniform-in-volume local `k`-plaquette block small-field localization along
    the 4D `SU(2)` 1-loop continuum trajectory `β(a) = su2Beta1Loop Λ a`:
    for any `Λ > 0`, `ε > 0`, ratio bound `R`, block size `k`, lattice spacing
    `0 < a ≤ Λ⁻¹ * Real.exp (-(8 * su2B0)⁻¹)`, equal-expectation lattice `(L, P)`
    with `|L| / |P| ≤ R`, and local block `B ⊆ P` with `B.card ≤ k`:
      `P_{β(a), P}(∃ p ∈ B, 1 - W_p ≥ ε) ≤ blockUVTailBound k R ε (su2Beta1Loop Λ a) → 0`
    as `a → 0⁺`. -/
theorem wilsonMeasure_block_large_field_continuum_trajectory [Fintype L]
    {Λ a R ε : ℝ} (hΛ : 0 < Λ) (ha : 0 < a)
    (ha_le : a ≤ Λ⁻¹ * Real.exp (-(8 * su2B0)⁻¹)) (hε : 0 < ε)
    (k : ℕ) (P B : Finset (Plaq src dst)) (hP : P.Nonempty) (hBP : B ⊆ P)
    (hB_card : B.card ≤ k)
    (hR : (Fintype.card L : ℝ) / (P.card : ℝ) ≤ R)
    (hSym : ∀ p ∈ P, ∀ q ∈ P,
      wilsonExpect (SU2ProductHaarWilsonAreaLaw.prodHaar L SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2)
        (su2Beta1Loop Λ a) P (fun U => SU2.halfTr (plaqHolonomy U p)) =
      wilsonExpect (SU2ProductHaarWilsonAreaLaw.prodHaar L SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2)
        (su2Beta1Loop Λ a) P (fun U => SU2.halfTr (plaqHolonomy U q))) :
    (wilsonMeasure
        (SU2ProductHaarWilsonAreaLaw.prodHaar L SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2)
        (su2Beta1Loop Λ a) P (blockLargeFieldEvent B ε)).toReal ≤
      blockUVTailBound k R ε (su2Beta1Loop Λ a) := by
  have hβ : 1 ≤ su2Beta1Loop Λ a := one_le_su2Beta1Loop hΛ ha ha_le
  have hβpos : 0 < su2Beta1Loop Λ a := lt_of_lt_of_le zero_lt_one hβ
  have hlog_nn : 0 ≤ (3 / 2 : ℝ) * Real.log (su2Beta1Loop Λ a) + 6 := by
    linarith [Real.log_nonneg hβ]
  have hmono :
      uvPlaqDefectBound ((Fintype.card L : ℝ) / (P.card : ℝ)) (su2Beta1Loop Λ a) ≤
        uvPlaqDefectBound R (su2Beta1Loop Λ a) := by
    unfold uvPlaqDefectBound
    apply div_le_div_of_nonneg_right _ hβpos.le
    nlinarith
  have huv_nn : 0 ≤ uvPlaqDefectBound R (su2Beta1Loop Λ a) / ε := by
    apply div_nonneg _ hε.le
    unfold uvPlaqDefectBound
    apply div_nonneg _ hβpos.le
    have hR_nn : 0 ≤ R := (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hR
    nlinarith
  have hcard_le : (B.card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hB_card
  have hbase := wilsonMeasure_block_large_field_union_bound hβ hε P B hP hBP hSym
  unfold blockUVTailBound
  calc
    (wilsonMeasure
        (SU2ProductHaarWilsonAreaLaw.prodHaar L SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2)
        (su2Beta1Loop Λ a) P (blockLargeFieldEvent B ε)).toReal
      ≤ (B.card : ℝ) * (uvPlaqDefectBound ((Fintype.card L : ℝ) / (P.card : ℝ))
          (su2Beta1Loop Λ a) / ε) := hbase
    _ ≤ (B.card : ℝ) * (uvPlaqDefectBound R (su2Beta1Loop Λ a) / ε) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmono hε.le) (Nat.cast_nonneg _)
    _ ≤ (k : ℝ) * (uvPlaqDefectBound R (su2Beta1Loop Λ a) / ε) :=
        mul_le_mul_of_nonneg_right hcard_le huv_nn

/-- Concrete `2^4` block specialization (`k = 24` plaquettes):
    `P_{β(a), P}(∃ p ∈ B, 1 - W_p ≥ ε) ≤ 24 * (uvPlaqDefectBound R (su2Beta1Loop Λ a) / ε) → 0`. -/
theorem wilsonMeasure_2x2x2x2_block_large_field_continuum [Fintype L]
    {Λ a R ε : ℝ} (hΛ : 0 < Λ) (ha : 0 < a)
    (ha_le : a ≤ Λ⁻¹ * Real.exp (-(8 * su2B0)⁻¹)) (hε : 0 < ε)
    (P B : Finset (Plaq src dst)) (hP : P.Nonempty) (hBP : B ⊆ P)
    (hB_card : B.card = 24)
    (hR : (Fintype.card L : ℝ) / (P.card : ℝ) ≤ R)
    (hSym : ∀ p ∈ P, ∀ q ∈ P,
      wilsonExpect (SU2ProductHaarWilsonAreaLaw.prodHaar L SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2)
        (su2Beta1Loop Λ a) P (fun U => SU2.halfTr (plaqHolonomy U p)) =
      wilsonExpect (SU2ProductHaarWilsonAreaLaw.prodHaar L SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2)
        (su2Beta1Loop Λ a) P (fun U => SU2.halfTr (plaqHolonomy U q))) :
    (wilsonMeasure
        (SU2ProductHaarWilsonAreaLaw.prodHaar L SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2)
        (su2Beta1Loop Λ a) P (blockLargeFieldEvent B ε)).toReal ≤
      blockUVTailBound 24 R ε (su2Beta1Loop Λ a) :=
  wilsonMeasure_block_large_field_continuum_trajectory hΛ ha ha_le hε 24 P B hP hBP
    (le_of_eq hB_card) hR hSym

end LocalBlockUnionLocalization

-- ============================================================================
-- Section 4: Unconditional 4D Periodic Torus Realization (`Torus4D N`) &
--            Exact Exponential-Moment / Chessboard Upgrade (`β ≥ 64`)
-- ============================================================================

section TorusUnconditionalAndExponentialUpgrade

open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar

/-- Exact equality of the two normalized left-invariant Haar probability measures
    on `SU2` (`su2HaarOnSU2` from Weyl pushforward and `su2Haar` from Mathlib Haar). -/
theorem su2HaarOnSU2_eq_su2Haar :
    SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2 = su2Haar := by
  have hleft : Measure.IsMulLeftInvariant SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2 := by
    refine ⟨fun g => ?_⟩
    exact SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2_mul_left_invariant g
  exact eq_su2Haar_of_isProbabilityMeasure_isMulLeftInvariant
    SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2

/-- Exact equality of product-Haar measures on any finite link set `L`. -/
lemma prodHaar_su2HaarOnSU2_eq_prodHaar (L : Type*) [Fintype L] :
    SU2ProductHaarWilsonAreaLaw.prodHaar L SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2 =
      prodHaar L := by
  unfold SU2ProductHaarWilsonAreaLaw.prodHaar prodHaar
  rw [su2HaarOnSU2_eq_su2Haar]

/-- Commutativity of two orthogonal steps `torusStep (torusStep x μ) ν = torusStep (torusStep x ν) μ`. -/
private lemma torusStep_comm {N : ℕ} (x : Torus4D N) {μ ν : Fin 4} (h : μ ≠ ν) :
    torusStep (torusStep x μ) ν = torusStep (torusStep x ν) μ := by
  funext i
  unfold torusStep torusShift
  by_cases hiν : i = ν
  · subst hiν
    simp [Ne.symm h]
  · by_cases hiμ : i = μ
    · subst hiμ
      simp [h]
    · simp [hiν, hiμ]

/-- Embedding of an elementary 4D torus plaquette `p : TorusPlaq N` as a
    4-edge `Plaq torusSrc torusDst`. -/
def torusPlaqToPlaq {N : ℕ} (p : TorusPlaq N) :
    Plaq (torusSrc (N := N)) (torusDst (N := N)) where
  e1 := ⟨(p.1, p.2.1.1), true⟩
  e2 := ⟨(torusStep p.1 p.2.1.1, p.2.1.2), true⟩
  e3 := ⟨(torusStep p.1 p.2.1.2, p.2.1.1), false⟩
  e4 := ⟨(p.1, p.2.1.2), false⟩
  h12 := rfl
  h23 := by
    simp only [OrientedLink.endV, OrientedLink.startV, torusDst,
      ↓reduceIte, Bool.false_eq_true]
    exact torusStep_comm p.1 (ne_of_lt p.2.2)
  h34 := rfl
  h41 := rfl

lemma torusPlaqToPlaq_injective {N : ℕ} :
    Function.Injective (torusPlaqToPlaq (N := N)) := by
  intro ⟨x₁, ⟨⟨μ₁, ν₁⟩, h₁⟩⟩ ⟨x₂, ⟨⟨μ₂, ν₂⟩, h₂⟩⟩ heq
  have he1 : (x₁, μ₁) = (x₂, μ₂) := congrArg (fun q => q.e1.link) heq
  have he4 : (x₁, ν₁) = (x₂, ν₂) := congrArg (fun q => q.e4.link) heq
  rcases Prod.mk.inj he1 with ⟨hx, hμ⟩
  rcases Prod.mk.inj he4 with ⟨_, hν⟩
  subst hx; subst hμ; subst hν
  rfl

/-- Embedding `TorusPlaq N ↪ Plaq torusSrc torusDst` (requires no `DecidableEq`). -/
def torusPlaqEmb (N : ℕ) :
    TorusPlaq N ↪ Plaq (torusSrc (N := N)) (torusDst (N := N)) :=
  ⟨torusPlaqToPlaq, torusPlaqToPlaq_injective⟩

/-- Exact holonomy match: `plaqHolonomy U (torusPlaqToPlaq p) = torusPlaqHolonomy U p`. -/
lemma plaqHolonomy_torusPlaqToPlaq {N : ℕ} (U : TorusLink N → SU2) (p : TorusPlaq N) :
    plaqHolonomy U (torusPlaqToPlaq p) = torusPlaqHolonomy U p := by
  unfold plaqHolonomy torusPlaqToPlaq torusPlaqHolonomy OrientedLink.eval
  simp only [↓reduceIte, Bool.false_eq_true]
  change (U (p.1, p.2.1.1)) * ((U (torusStep p.1 p.2.1.1, p.2.1.2)) *
    ((U (torusStep p.1 p.2.1.2, p.2.1.1))⁻¹ * (U (p.1, p.2.1.2))⁻¹)) = _
  group

/-- The full finite set of all `6 * (2 * N)^4` elementary plaquettes on `Torus4D N`. -/
def torusPlaqFinset (N : ℕ) [NeZero (2 * N)] :
    Finset (Plaq (torusSrc (N := N)) (torusDst (N := N))) :=
  Finset.univ.map (torusPlaqEmb N)

lemma card_torusPlaqFinset (N : ℕ) [NeZero (2 * N)] :
    (torusPlaqFinset N).card = 6 * (2 * N) ^ 4 := by
  unfold torusPlaqFinset
  rw [Finset.card_map, Finset.card_univ, card_torusPlaq]

lemma torusPlaqFinset_nonempty (N : ℕ) [NeZero (2 * N)] :
    (torusPlaqFinset N).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have hc := card_torusPlaqFinset N
  rw [h, Finset.card_empty] at hc
  have hpos : 0 < 6 * (2 * N) ^ 4 := by
    have h2N : 0 < 2 * N := Nat.pos_of_ne_zero (NeZero.ne (2 * N))
    positivity
  omega

/-- Exact 4D torus link-to-plaquette ratio `|L| / |P| = 2 / 3`, independent of `N`. -/
lemma torus_link_plaq_ratio (N : ℕ) [NeZero (2 * N)] :
    (Fintype.card (TorusLink N) : ℝ) / ((torusPlaqFinset N).card : ℝ) = 2 / 3 := by
  rw [card_torusLink, card_torusPlaqFinset]
  have hN : (N : ℝ) ≠ 0 := by
    have h2N : 0 < 2 * N := Nat.pos_of_ne_zero (NeZero.ne (2 * N))
    exact Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hN]
  ring

/-- Normalized probability measure for the 4D periodic torus `SU(2)` Wilson model. -/
noncomputable def torusWilsonMeasure (N : ℕ) [NeZero (2 * N)] (β : ℝ) :
    Measure (TorusLink N → SU2) :=
  wilsonMeasure (prodHaar (TorusLink N)) β (torusPlaqFinset N)

instance isProbabilityMeasure_torusWilsonMeasure (N : ℕ) [NeZero (2 * N)] (β : ℝ) :
    IsProbabilityMeasure (torusWilsonMeasure N β) :=
  isProbabilityMeasure_wilsonMeasure (prodHaar (TorusLink N)) β (torusPlaqFinset N)

/-- Exact relation between `torusWilsonWeight` and `wilsonWeight` on `torusPlaqFinset N`. -/
lemma torusWilsonWeight_eq_exp_mul_wilsonWeight (N : ℕ) [NeZero (2 * N)]
    (β : ℝ) (U : TorusLink N → SU2) :
    torusWilsonWeight N β U =
      Real.exp (-β * ((torusPlaqFinset N).card : ℝ)) *
        wilsonWeight β (torusPlaqFinset N) U := by
  unfold torusWilsonWeight wilsonWeight wilsonAction torusPlaqFinset
  rw [Finset.sum_map, Finset.card_map, Finset.card_univ]
  simp only [torusPlaqEmb, Function.Embedding.coeFn_mk, plaqHolonomy_torusPlaqToPlaq]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Real.exp_add]
  congr 1
  ring

/-- Exact relation between `torusWilsonZ` and `wilsonZ` on `torusPlaqFinset N`. -/
lemma torusWilsonZ_eq_exp_mul_wilsonZ (N : ℕ) [NeZero (2 * N)] (β : ℝ) :
    torusWilsonZ N β =
      Real.exp (-β * ((torusPlaqFinset N).card : ℝ)) *
        wilsonZ (prodHaar (TorusLink N)) β (torusPlaqFinset N) := by
  unfold torusWilsonZ wilsonZ
  simp_rw [torusWilsonWeight_eq_exp_mul_wilsonWeight]
  rw [integral_const_mul]

/-- Exact equality `torusWilsonExpect N β F = wilsonExpect (prodHaar (TorusLink N)) β (torusPlaqFinset N) F`. -/
theorem torusWilsonExpect_eq_wilsonExpect (N : ℕ) [NeZero (2 * N)] (β : ℝ)
    (F : (TorusLink N → SU2) → ℝ) :
    torusWilsonExpect N β F =
      wilsonExpect (prodHaar (TorusLink N)) β (torusPlaqFinset N) F := by
  unfold torusWilsonExpect wilsonExpect
  rw [torusWilsonZ_eq_exp_mul_wilsonZ]
  have hnum :
      ∫ U, F U * torusWilsonWeight N β U ∂prodHaar (TorusLink N) =
        Real.exp (-β * ((torusPlaqFinset N).card : ℝ)) *
          ∫ U, F U * wilsonWeight β (torusPlaqFinset N) U ∂prodHaar (TorusLink N) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    rw [torusWilsonWeight_eq_exp_mul_wilsonWeight]
    ring
  rw [hnum]
  have hexp_ne : Real.exp (-β * ((torusPlaqFinset N).card : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
  have hZ_ne : wilsonZ (prodHaar (TorusLink N)) β (torusPlaqFinset N) ≠ 0 :=
    (wilsonZ_pos (prodHaar (TorusLink N)) β (torusPlaqFinset N)).ne'
  field_simp [hexp_ne, hZ_ne]

/-- Exact link between `torusWilsonMeasure` probability of a measurable set `A`
    and `torusWilsonExpect` of its indicator. -/
lemma torusWilsonMeasure_toReal_eq_torusWilsonExpect_indicator
    (N : ℕ) [NeZero (2 * N)] (β : ℝ) {A : Set (TorusLink N → SU2)} (hA : MeasurableSet A) :
    (torusWilsonMeasure N β A).toReal =
      torusWilsonExpect N β (A.indicator (fun _ => (1 : ℝ))) := by
  rw [torusWilsonExpect_eq_wilsonExpect]
  exact wilsonMeasure_toReal_eq_wilsonExpect_indicator (prodHaar (TorusLink N)) β
    (torusPlaqFinset N) hA

-- ----------------------------------------------------------------------------
-- 4A. Unconditional Translation & Coordinate-Permutation Symmetry on `Torus4D N`
-- ----------------------------------------------------------------------------

/-- Helper: reindexing `L → SU2` by any bijection `e : L ≃ L` preserves `prodHaar L`. -/
private lemma measurePreserving_prodHaar_precomp {L : Type*} [Fintype L] (e : L ≃ L) :
    MeasurePreserving (fun U : L → SU2 => U ∘ e) (prodHaar L) (prodHaar L) := by
  have hmeas : Measurable (fun U : L → SU2 => U ∘ e) :=
    measurable_pi_lambda _ fun l => measurable_pi_apply (e l)
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun t ht => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi ht)]
  have hpre : (fun U : L → SU2 => U ∘ e) ⁻¹' Set.univ.pi t =
      Set.univ.pi (fun l => t (e.symm l)) := by
    ext U
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Function.comp_apply]
    constructor
    · intro h l; simpa [e.apply_symm_apply] using h (e.symm l)
    · intro h l; simpa [e.symm_apply_apply] using h (e l)
  rw [hpre]
  unfold prodHaar
  rw [Measure.pi_pi]
  exact Fintype.prod_equiv e.symm _ _ fun _ => rfl

/-- Translation bijection on `TorusLink N` by `a : Torus4D N`. -/
private def torusTranslateLink {N : ℕ} (a : Torus4D N) : TorusLink N ≃ TorusLink N where
  toFun l := (fun i => l.1 i + a i, l.2)
  invFun l := (fun i => l.1 i - a i, l.2)
  left_inv l := by ext i <;> simp
  right_inv l := by ext i <;> simp

private lemma torusStep_translate {N : ℕ} (a x : Torus4D N) (μ : Fin 4) :
    (fun i => torusStep x μ i + a i) = torusStep (fun i => x i + a i) μ := by
  funext i
  unfold torusStep torusShift
  by_cases hi : i = μ
  · subst hi; simp [add_right_comm]
  · simp [hi]

private lemma torusPlaqHolonomy_translate {N : ℕ} (a : Torus4D N)
    (U : TorusLink N → SU2) (p : TorusPlaq N) :
    torusPlaqHolonomy (U ∘ torusTranslateLink a) p =
      torusPlaqHolonomy U (fun i => p.1 i + a i, p.2) := by
  unfold torusPlaqHolonomy torusTranslateLink
  simp only [Equiv.coe_fn_mk, Function.comp_apply, torusStep_translate]

private lemma torusWilsonWeight_translate (N : ℕ) [NeZero (2 * N)] (β : ℝ)
    (a : Torus4D N) (U : TorusLink N → SU2) :
    torusWilsonWeight N β (U ∘ torusTranslateLink a) = torusWilsonWeight N β U := by
  unfold torusWilsonWeight
  congr 2
  let eP : TorusPlaq N ≃ TorusPlaq N :=
    { toFun := fun p => (fun i => p.1 i + a i, p.2)
      invFun := fun p => (fun i => p.1 i - a i, p.2)
      left_inv := fun p => by ext i <;> simp
      right_inv := fun p => by ext i <;> simp }
  simp_rw [torusPlaqHolonomy_translate]
  exact Fintype.sum_equiv eP _ _ fun _ => rfl

/-- **Exact Translation Invariance of Plaquette Expectations on `Torus4D N`.** -/
theorem torus_plaq_expect_translation_invariant (N : ℕ) [NeZero (2 * N)] (β : ℝ)
    (x y : Torus4D N) (o : Orient4D) :
    torusWilsonExpect N β (fun U => SU2.halfTr (torusPlaqHolonomy U (x, o))) =
      torusWilsonExpect N β (fun U => SU2.halfTr (torusPlaqHolonomy U (y, o))) := by
  let a : Torus4D N := fun i => x i - y i
  have hyx : (fun i => y i + a i) = x := by funext i; simp [a]
  have hmp := measurePreserving_prodHaar_precomp (torusTranslateLink a)
  unfold torusWilsonExpect
  congr 1
  have hf_meas : Measurable (fun U : TorusLink N → SU2 =>
      SU2.halfTr (torusPlaqHolonomy U (y, o)) * torusWilsonWeight N β U) :=
    (SU2.measurable_halfTr.comp (measurable_torusPlaqHolonomy (y, o))).mul
      (measurable_torusWilsonWeight N β)
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable hf_meas.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  have hhol := torusPlaqHolonomy_translate a U (y, o)
  rw [hyx] at hhol
  rw [hhol, torusWilsonWeight_translate]

/-- Unordered orientation image under a coordinate permutation `σ : Equiv.Perm (Fin 4)`. -/
private def orientPerm (σ : Equiv.Perm (Fin 4)) (o : Orient4D) : Orient4D :=
  if h : σ o.1.1 < σ o.1.2 then ⟨(σ o.1.1, σ o.1.2), h⟩
  else ⟨(σ o.1.2, σ o.1.1), lt_of_le_of_ne (not_lt.mp h) (fun heq =>
    (ne_of_lt o.2) (σ.injective heq.symm))⟩

private lemma orientPerm_comp (σ τ : Equiv.Perm (Fin 4)) (o : Orient4D) :
    orientPerm σ (orientPerm τ o) = orientPerm (σ * τ) o := by
  ext1
  unfold orientPerm
  by_cases h1 : τ o.1.1 < τ o.1.2
  · simp only [h1, ↓reduceDIte, Equiv.Perm.mul_apply]
  · simp only [h1, ↓reduceDIte, Equiv.Perm.mul_apply]
    by_cases h2 : σ (τ o.1.2) < σ (τ o.1.1)
    · have hnot : ¬ (σ (τ o.1.1) < σ (τ o.1.2)) := not_lt.mpr (le_of_lt h2)
      simp [h2, hnot]
    · have hlt : σ (τ o.1.1) < σ (τ o.1.2) :=
        lt_of_le_of_ne (not_lt.mp h2) fun heq =>
          (ne_of_lt o.2) (τ.injective (σ.injective heq))
      simp [h2, hlt]

private lemma orientPerm_one (o : Orient4D) : orientPerm 1 o = o := by
  unfold orientPerm
  simp [o.2]

/-- Coordinate-permutation bijection on `TorusLink N`. -/
private def torusPermLink {N : ℕ} (σ : Equiv.Perm (Fin 4)) : TorusLink N ≃ TorusLink N where
  toFun l := (l.1 ∘ σ, σ.symm l.2)
  invFun l := (l.1 ∘ σ.symm, σ l.2)
  left_inv l := by ext i <;> simp
  right_inv l := by ext i <;> simp

/-- Coordinate-permutation bijection on `TorusPlaq N`. -/
private def torusPermPlaq {N : ℕ} (σ : Equiv.Perm (Fin 4)) : TorusPlaq N ≃ TorusPlaq N where
  toFun p := (p.1 ∘ σ, orientPerm σ.symm p.2)
  invFun p := (p.1 ∘ σ.symm, orientPerm σ p.2)
  left_inv p := by
    ext1
    · funext i; simp
    · dsimp only
      rw [orientPerm_comp, ← Equiv.Perm.inv_def, mul_inv_cancel, orientPerm_one]
  right_inv p := by
    ext1
    · funext i; simp
    · dsimp only
      rw [orientPerm_comp, ← Equiv.Perm.inv_def, inv_mul_cancel, orientPerm_one]

private lemma torusStep_perm {N : ℕ} (σ : Equiv.Perm (Fin 4)) (x : Torus4D N) (μ : Fin 4) :
    (torusStep x μ) ∘ σ = torusStep (x ∘ σ) (σ.symm μ) := by
  funext i
  unfold torusStep torusShift
  simp only [Function.comp_apply]
  by_cases hi : i = σ.symm μ
  · subst hi; simp
  · have hne : σ i ≠ μ := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    simp [hi, hne]

private lemma halfTr_torusPlaqHolonomy_perm {N : ℕ} (σ : Equiv.Perm (Fin 4))
    (U : TorusLink N → SU2) (p : TorusPlaq N) :
    SU2.halfTr (torusPlaqHolonomy (U ∘ torusPermLink σ) p) =
      SU2.halfTr (torusPlaqHolonomy U (torusPermPlaq σ p)) := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
  unfold torusPlaqHolonomy torusPermLink torusPermPlaq orientPerm
  simp only [Equiv.coe_fn_mk, Function.comp_apply, torusStep_perm]
  split_ifs with hlt
  · rfl
  · rw [← SU24DTorusReflectionPositivityAndLargeField.SU2.halfTr_inv]
    congr 1
    group

private lemma torusWilsonWeight_perm (N : ℕ) [NeZero (2 * N)] (β : ℝ)
    (σ : Equiv.Perm (Fin 4)) (U : TorusLink N → SU2) :
    torusWilsonWeight N β (U ∘ torusPermLink σ) = torusWilsonWeight N β U := by
  unfold torusWilsonWeight
  congr 2
  simp_rw [halfTr_torusPlaqHolonomy_perm]
  exact Fintype.sum_equiv (torusPermPlaq σ) _ _ fun _ => rfl

private lemma exists_perm_orient (o₁ o₂ : Orient4D) :
    ∃ σ : Equiv.Perm (Fin 4), orientPerm σ.symm o₂ = o₁ := by
  have hall : ∀ a b : Orient4D, ∃ σ : Equiv.Perm (Fin 4),
      σ.symm b.1.1 = a.1.1 ∧ σ.symm b.1.2 = a.1.2 := by decide
  rcases hall o₁ o₂ with ⟨σ, h1, h2⟩
  refine ⟨σ, ?_⟩
  unfold orientPerm
  have hlt : σ.symm o₂.1.1 < σ.symm o₂.1.2 := by rw [h1, h2]; exact o₁.2
  simp only [hlt, ↓reduceDIte]
  ext1
  exact Prod.ext h1 h2

/-- **Exact Orientation-Permutation Invariance of Plaquette Expectations on `Torus4D N`.** -/
theorem torus_plaq_expect_orient_invariant (N : ℕ) [NeZero (2 * N)] (β : ℝ)
    (o₁ o₂ : Orient4D) :
    torusWilsonExpect N β (fun U => SU2.halfTr (torusPlaqHolonomy U (0, o₁))) =
      torusWilsonExpect N β (fun U => SU2.halfTr (torusPlaqHolonomy U (0, o₂))) := by
  rcases exists_perm_orient o₁ o₂ with ⟨σ, hσ⟩
  have hmp := measurePreserving_prodHaar_precomp (torusPermLink (N := N) σ)
  unfold torusWilsonExpect
  congr 1
  have hf_meas : Measurable (fun U : TorusLink N → SU2 =>
      SU2.halfTr (torusPlaqHolonomy U (0, o₂)) * torusWilsonWeight N β U) :=
    (SU2.measurable_halfTr.comp (measurable_torusPlaqHolonomy (0, o₂))).mul
      (measurable_torusWilsonWeight N β)
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable hf_meas.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  have hhol := halfTr_torusPlaqHolonomy_perm σ U (0, o₂)
  have hperm0 : torusPermPlaq (N := N) σ (0, o₂) = (0, o₁) := by
    unfold torusPermPlaq
    simp only [Equiv.coe_fn_mk, hσ, Prod.mk.injEq, and_true]
    rfl
  rw [hperm0] at hhol
  rw [hhol, torusWilsonWeight_perm]

/-- **Unconditional Full Plaquette Symmetry on `Torus4D N`:**
    EVERY pair of elementary plaquettes `p₁, p₂ : TorusPlaq N` has the exact same
    Wilson expectation under `torusWilsonExpect N β`. -/
theorem torus_plaq_expect_all_equal (N : ℕ) [NeZero (2 * N)] (β : ℝ)
    (p₁ p₂ : TorusPlaq N) :
    torusWilsonExpect N β (fun U => SU2.halfTr (torusPlaqHolonomy U p₁)) =
      torusWilsonExpect N β (fun U => SU2.halfTr (torusPlaqHolonomy U p₂)) := by
  calc
    torusWilsonExpect N β (fun U => SU2.halfTr (torusPlaqHolonomy U p₁))
      = torusWilsonExpect N β (fun U => SU2.halfTr (torusPlaqHolonomy U (0, p₁.2))) :=
        torus_plaq_expect_translation_invariant N β p₁.1 0 p₁.2
    _ = torusWilsonExpect N β (fun U => SU2.halfTr (torusPlaqHolonomy U (0, p₂.2))) :=
        torus_plaq_expect_orient_invariant N β p₁.2 p₂.2
    _ = torusWilsonExpect N β (fun U => SU2.halfTr (torusPlaqHolonomy U p₂)) :=
        torus_plaq_expect_translation_invariant N β 0 p₂.1 p₂.2

/-- **Theorem 4A (`torus_individual_plaquette_uv_concentration_unconditional`):**
    UNCONDITIONAL, VOLUME-UNIFORM INDIVIDUAL-PLAQUETTE UV CONCENTRATION ON THE
    4D PERIODIC TORUS: for ALL `N ≥ 1` (`[NeZero (2 * N)]`), ALL `β ≥ 1`, and
    EVERY individual plaquette `p : TorusPlaq N`:
      `0 ≤ 1 - E_{N,β}[W_p] ∧ 1 - E_{N,β}[W_p] ≤ (Real.log β + 5) / β`. -/
theorem torus_individual_plaquette_uv_concentration_unconditional
    (N : ℕ) [NeZero (2 * N)] {β : ℝ} (hβ : 1 ≤ β) (p : TorusPlaq N) :
    0 ≤ 1 - torusWilsonExpect N β (fun U => SU2.halfTr (torusPlaqHolonomy U p)) ∧
    1 - torusWilsonExpect N β (fun U => SU2.halfTr (torusPlaqHolonomy U p)) ≤
      (Real.log β + 5) / β := by
  have hSym : ∀ q₁ ∈ torusPlaqFinset N, ∀ q₂ ∈ torusPlaqFinset N,
      wilsonExpect (SU2ProductHaarWilsonAreaLaw.prodHaar (TorusLink N)
          SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2)
        β (torusPlaqFinset N) (fun U => SU2.halfTr (plaqHolonomy U q₁)) =
      wilsonExpect (SU2ProductHaarWilsonAreaLaw.prodHaar (TorusLink N)
          SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2)
        β (torusPlaqFinset N) (fun U => SU2.halfTr (plaqHolonomy U q₂)) := by
    intro q₁ hq₁ q₂ hq₂
    rcases Finset.mem_map.mp hq₁ with ⟨p₁, _, rfl⟩
    rcases Finset.mem_map.mp hq₂ with ⟨p₂, _, rfl⟩
    rw [prodHaar_su2HaarOnSU2_eq_prodHaar]
    simp only [torusPlaqEmb, Function.Embedding.coeFn_mk]
    simp_rw [plaqHolonomy_torusPlaqToPlaq, ← torusWilsonExpect_eq_wilsonExpect]
    exact torus_plaq_expect_all_equal N β p₁ p₂
  have hp_mem : torusPlaqToPlaq p ∈ torusPlaqFinset N :=
    Finset.mem_map.mpr ⟨p, Finset.mem_univ p, rfl⟩
  have hconc := wilson_individual_plaquette_uv_concentration_of_equal_expect
    (L := TorusLink N) hβ (torusPlaqFinset N) (torusPlaqFinset_nonempty N) hSym hp_mem
  rw [prodHaar_su2HaarOnSU2_eq_prodHaar] at hconc
  simp_rw [plaqHolonomy_torusPlaqToPlaq, ← torusWilsonExpect_eq_wilsonExpect] at hconc
  rw [torus_link_plaq_ratio] at hconc
  have hbound_eq : uvPlaqDefectBound (2 / 3 : ℝ) β = (Real.log β + 5) / β := by
    unfold uvPlaqDefectBound
    ring
  rwa [hbound_eq] at hconc

/-- **Theorem 4B (`torus_block_large_field_markov_unconditional`):**
    UNCONDITIONAL, VOLUME-UNIFORM LOCAL `k`-PLAQUETTE BLOCK MARKOV UV LOCALIZATION
    ON `Torus4D N`: for ALL `N ≥ 1`, ALL `β ≥ 1`, ALL `ε > 0`, and EVERY local
    block `B : Finset (TorusPlaq N)`:
      `P_{N,β}(∃ p ∈ B, 1 - W_p ≥ ε) ≤ B.card * ((Real.log β + 5) / (β * ε))`. -/
theorem torus_block_large_field_markov_unconditional
    (N : ℕ) [NeZero (2 * N)] {β ε : ℝ} (hβ : 1 ≤ β) (hε : 0 < ε)
    (B : Finset (TorusPlaq N)) :
    (torusWilsonMeasure N β
        { U : TorusLink N → SU2 | ∃ p ∈ B, ε ≤ 1 - SU2.halfTr (torusPlaqHolonomy U p) }).toReal ≤
      (B.card : ℝ) * ((Real.log β + 5) / (β * ε)) := by
  let B' : Finset (Plaq (torusSrc (N := N)) (torusDst (N := N))) := B.map (torusPlaqEmb N)
  have hB'_sub : B' ⊆ torusPlaqFinset N := Finset.map_subset_map.mpr (Finset.subset_univ B)
  have hB'_card : B'.card = B.card := Finset.card_map (torusPlaqEmb N)
  have hevent :
      { U : TorusLink N → SU2 | ∃ p ∈ B, ε ≤ 1 - SU2.halfTr (torusPlaqHolonomy U p) } =
        blockLargeFieldEvent B' ε := by
    ext U
    simp only [Set.mem_setOf_eq, blockLargeFieldEvent, plaqDefect, B', Finset.mem_map,
      torusPlaqEmb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨p, hp, hdef⟩
      exact ⟨torusPlaqToPlaq p, ⟨p, hp, rfl⟩, by rwa [plaqHolonomy_torusPlaqToPlaq]⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, hdef⟩
      rw [plaqHolonomy_torusPlaqToPlaq] at hdef
      exact ⟨p, hp, hdef⟩
  have hSym : ∀ q₁ ∈ torusPlaqFinset N, ∀ q₂ ∈ torusPlaqFinset N,
      wilsonExpect (SU2ProductHaarWilsonAreaLaw.prodHaar (TorusLink N)
          SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2)
        β (torusPlaqFinset N) (fun U => SU2.halfTr (plaqHolonomy U q₁)) =
      wilsonExpect (SU2ProductHaarWilsonAreaLaw.prodHaar (TorusLink N)
          SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2)
        β (torusPlaqFinset N) (fun U => SU2.halfTr (plaqHolonomy U q₂)) := by
    intro q₁ hq₁ q₂ hq₂
    rcases Finset.mem_map.mp hq₁ with ⟨p₁, _, rfl⟩
    rcases Finset.mem_map.mp hq₂ with ⟨p₂, _, rfl⟩
    rw [prodHaar_su2HaarOnSU2_eq_prodHaar]
    simp only [torusPlaqEmb, Function.Embedding.coeFn_mk]
    simp_rw [plaqHolonomy_torusPlaqToPlaq, ← torusWilsonExpect_eq_wilsonExpect]
    exact torus_plaq_expect_all_equal N β p₁ p₂
  have hunion := wilsonMeasure_block_large_field_union_bound
    (L := TorusLink N) hβ hε (torusPlaqFinset N) B' (torusPlaqFinset_nonempty N) hB'_sub hSym
  rw [prodHaar_su2HaarOnSU2_eq_prodHaar, torus_link_plaq_ratio, hB'_card] at hunion
  have hbound_eq : uvPlaqDefectBound (2 / 3 : ℝ) β / ε = (Real.log β + 5) / (β * ε) := by
    unfold uvPlaqDefectBound
    ring
  rw [hevent]
  change (wilsonMeasure (prodHaar (TorusLink N)) β (torusPlaqFinset N)
      (blockLargeFieldEvent B' ε)).toReal ≤ _
  rwa [hbound_eq] at hunion

-- ----------------------------------------------------------------------------
-- 4B. Exact Exponential-Moment Bound & Chernoff Exponential Tail on `Torus4D N`
-- ----------------------------------------------------------------------------

/-- Sharp UV lower bound on `torusWilsonZ N β` from `wilson_free_energy_uv_lower_bound`:
    for all `N ≥ 1` and `β ≥ 1`,
      `(Real.exp (-30) * β ^ (-6 : ℝ)) ^ ((2 * N) ^ 4) ≤ torusWilsonZ N β`,
    equivalently `(torusWilsonZ N β)⁻¹ ≤ (Real.exp 30 * β ^ 6) ^ ((2 * N) ^ 4)`. -/
theorem torusWilsonZ_inv_le_uv_pow (N : ℕ) [NeZero (2 * N)] {β : ℝ} (hβ : 1 ≤ β) :
    (torusWilsonZ N β)⁻¹ ≤ (Real.exp 30 * β ^ (6 : ℕ)) ^ ((2 * N) ^ 4) := by
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hPpos : (0 : ℝ) < ((torusPlaqFinset N).card : ℝ) :=
    Nat.cast_pos.mpr (torusPlaqFinset_nonempty N).card_pos
  have hfree := wilson_free_energy_uv_lower_bound (L := TorusLink N) hβ
    (torusPlaqFinset N) (torusPlaqFinset_nonempty N)
  rw [prodHaar_su2HaarOnSU2_eq_prodHaar, torus_link_plaq_ratio] at hfree
  have hZ_log :
      -((torusPlaqFinset N).card : ℝ) * (Real.log β + 5) ≤ Real.log (torusWilsonZ N β) := by
    rw [torusWilsonZ_eq_exp_mul_wilsonZ,
        Real.log_mul (Real.exp_pos _).ne' (wilsonZ_pos _ _ _).ne', Real.log_exp]
    have hmul := mul_le_mul_of_nonneg_left hfree hPpos.le
    have hsimp :
        ((torusPlaqFinset N).card : ℝ) *
          (β - (1 / ((torusPlaqFinset N).card : ℝ)) *
            Real.log (wilsonZ (prodHaar (TorusLink N)) β (torusPlaqFinset N))) =
          β * ((torusPlaqFinset N).card : ℝ) -
            Real.log (wilsonZ (prodHaar (TorusLink N)) β (torusPlaqFinset N)) := by
      field_simp [hPpos.ne']
    linarith
  have hexp_le :
      Real.exp (-((torusPlaqFinset N).card : ℝ) * (Real.log β + 5)) ≤ torusWilsonZ N β := by
    have h := Real.exp_le_exp.mpr hZ_log
    rwa [Real.exp_log (torusWilsonZ_pos N β)] at h
  have hinv :
      (torusWilsonZ N β)⁻¹ ≤
        Real.exp (((torusPlaqFinset N).card : ℝ) * (Real.log β + 5)) := by
    have h1 := inv_anti₀ (Real.exp_pos _) hexp_le
    rwa [← Real.exp_neg, neg_mul, neg_neg] at h1
  refine hinv.trans_eq ?_
  rw [card_torusPlaqFinset]
  have hrew :
      ((6 * (2 * N) ^ 4 : ℕ) : ℝ) * (Real.log β + 5) =
        (((2 * N) ^ 4 : ℕ) : ℝ) * (30 + 6 * Real.log β) := by
    push_cast; ring
  rw [hrew, Real.exp_nat_mul]
  congr 1
  rw [Real.exp_add, mul_comm (6 : ℝ) (Real.log β), ← Real.rpow_def_of_pos hβpos,
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- **Theorem 4C (`torus_single_plaq_exp_moment_bound`):**
    EXACT VOLUME-UNIFORM EXPONENTIAL MOMENT BOUND FOR INDIVIDUAL PLAQUETTE DEFECTS:
    combining 4D torus reflection-positivity chessboard (`torus_plaq_expect_reflect_cs`
    + `torus_chessboard_4d_indicator_rpow`) with `wilson_free_energy_uv_lower_bound`,
    for ALL `N ≥ 1`, ALL `β ≥ 1`, ALL `0 ≤ t ≤ β`, and EVERY `p : TorusPlaq N`:
      `E_{N,β}[exp(t * (1 - W_p))] ≤ Real.exp 30 * β ^ 6`. -/
theorem torus_single_plaq_exp_moment_bound (N : ℕ) [NeZero (2 * N)]
    {β t : ℝ} (hβ : 1 ≤ β) (ht0 : 0 ≤ t) (htβ : t ≤ β) (p : TorusPlaq N) :
    torusWilsonExpect N β (fun U => Real.exp (t * (1 - SU2.halfTr (torusPlaqHolonomy U p)))) ≤
      Real.exp 30 * β ^ (6 : ℕ) := by
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  let f : SU2 → ℝ := fun u => Real.exp (t * (1 - SU2.halfTr u))
  have hf_meas : Measurable f :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_const.sub SU2.measurable_halfTr))
  have hf_nn : ∀ u : SU2, 0 ≤ f u := fun u => (Real.exp_pos _).le
  have hf_bdd : ∃ M : ℝ, ∀ u : SU2, |f u| ≤ M := by
    refine ⟨Real.exp (2 * t), fun u => ?_⟩
    rw [abs_of_nonneg (hf_nn u)]
    exact Real.exp_le_exp.mpr (by nlinarith [one_sub_halfTr_le_two u])
  have hf_inv : ∀ u : SU2, f u⁻¹ = f u := fun u => by
    simp [f, SU24DTorusReflectionPositivityAndLargeField.SU2.halfTr_inv]
  have hf_conj : ∀ g u : SU2, f (g * u * g⁻¹) = f u := fun g u => by
    simp [f, SU2.halfTr_conj_group]
  let o : Orient4D := p.2
  let E : (Torus4D N → Bool) → ℝ := torusPlaqExpect N β o f
  have hE_nn : ∀ φ, 0 ≤ E φ := fun φ => by
    unfold E torusPlaqExpect torusWilsonExpect
    refine div_nonneg (integral_nonneg fun U => ?_) (torusWilsonZ_pos N β).le
    refine mul_nonneg (Finset.prod_nonneg fun x _ => ?_) (torusWilsonWeight_pos N β U).le
    split_ifs
    · exact hf_nn _
    · norm_num
  have hE_CS : ∀ (α : Fin 4) (k : ZMod (2 * N)) (φ : Torus4D N → Bool),
      E φ ^ 2 ≤ E (reflectLeftCoord α k φ) * E (reflectRightCoord α k φ) := fun α k φ =>
    torus_plaq_expect_reflect_cs N hβpos.le o f hf_meas hf_bdd hf_inv hf_conj α k φ
  have hE_false : E (fun _ => false) ≤ 1 := by
    unfold E torusPlaqExpect torusWilsonExpect
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one, one_mul]
    change torusWilsonZ N β / torusWilsonZ N β ≤ 1
    rw [div_self (torusWilsonZ_pos N β).ne']
  -- Bound the disseminated expectation `E (fun _ => true) ≤ (torusWilsonZ N β)⁻¹`.
  have hE_true : E (fun _ => true) ≤ (Real.exp 30 * β ^ (6 : ℕ)) ^ ((2 * N) ^ 4) := by
    unfold E torusPlaqExpect torusWilsonExpect
    simp only [↓reduceIte]
    have hpt : ∀ U : TorusLink N → SU2,
        (∏ x : Torus4D N, f (torusPlaqHolonomy U (x, o))) * torusWilsonWeight N β U ≤ 1 := by
      intro U
      unfold f torusWilsonWeight
      rw [← Real.exp_sum, ← Real.exp_add]
      refine Real.exp_le_one_iff.mpr ?_
      rw [← Finset.mul_sum]
      have hsub : Finset.univ.image (fun x : Torus4D N => (x, o)) ⊆
          (Finset.univ : Finset (TorusPlaq N)) := Finset.subset_univ _
      have hsum_le :
          ∑ x : Torus4D N, (1 - SU2.halfTr (torusPlaqHolonomy U (x, o))) ≤
            ∑ q : TorusPlaq N, (1 - SU2.halfTr (torusPlaqHolonomy U q)) := by
        calc
          ∑ x : Torus4D N, (1 - SU2.halfTr (torusPlaqHolonomy U (x, o)))
            = ∑ q ∈ Finset.univ.image (fun x : Torus4D N => (x, o)),
                (1 - SU2.halfTr (torusPlaqHolonomy U q)) := by
              rw [Finset.sum_image (fun x₁ _ x₂ _ h => (Prod.mk.inj h).1)]
          _ ≤ ∑ q : TorusPlaq N, (1 - SU2.halfTr (torusPlaqHolonomy U q)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => one_sub_halfTr_nonneg _
      have hnn_sum : 0 ≤ ∑ x : Torus4D N, (1 - SU2.halfTr (torusPlaqHolonomy U (x, o))) :=
        Finset.sum_nonneg fun x _ => one_sub_halfTr_nonneg _
      nlinarith
    have hint_lhs : Integrable
        (fun U => (∏ x : Torus4D N, f (torusPlaqHolonomy U (x, o))) * torusWilsonWeight N β U)
        (prodHaar (TorusLink N)) := by
      refine Integrable.of_bound
        ((Finset.measurable_prod Finset.univ fun x _ =>
            hf_meas.comp (measurable_torusPlaqHolonomy (x, o))).mul
          (measurable_torusWilsonWeight N β)).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun U => ?_)
      have hnn : 0 ≤ (∏ x : Torus4D N, f (torusPlaqHolonomy U (x, o))) * torusWilsonWeight N β U :=
        mul_nonneg (Finset.prod_nonneg fun x _ => hf_nn _) (torusWilsonWeight_pos N β U).le
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hpt U
    have hnum_le :
        ∫ U, (∏ x : Torus4D N, f (torusPlaqHolonomy U (x, o))) * torusWilsonWeight N β U
          ∂prodHaar (TorusLink N) ≤ 1 := by
      calc
        ∫ U, (∏ x : Torus4D N, f (torusPlaqHolonomy U (x, o))) * torusWilsonWeight N β U
            ∂prodHaar (TorusLink N)
          ≤ ∫ _U, (1 : ℝ) ∂prodHaar (TorusLink N) :=
            integral_mono hint_lhs (integrable_const (1 : ℝ)) hpt
        _ = 1 := by simp
    calc
      (∫ U, (∏ x : Torus4D N, f (torusPlaqHolonomy U (x, o))) * torusWilsonWeight N β U
          ∂prodHaar (TorusLink N)) / torusWilsonZ N β
        ≤ 1 / torusWilsonZ N β := div_le_div_of_nonneg_right hnum_le (torusWilsonZ_pos N β).le
      _ = (torusWilsonZ N β)⁻¹ := one_div _
      _ ≤ (Real.exp 30 * β ^ (6 : ℕ)) ^ ((2 * N) ^ 4) := torusWilsonZ_inv_le_uv_pow N hβ
  have hchess := torus_chessboard_4d_indicator_rpow E hE_nn hE_CS true false hE_false {p.1}
  have hmatch :
      E (fun x => if x ∈ ({p.1} : Finset (Torus4D N)) then true else false) =
        torusWilsonExpect N β (fun U => f (torusPlaqHolonomy U p)) := by
    unfold E torusPlaqExpect
    congr 1; funext U
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    have hfilt :
        Finset.univ.filter (fun x : Torus4D N =>
          (if x ∈ ({p.1} : Finset (Torus4D N)) then true else false) = true) = {p.1} := by
      ext x; simp
    rw [hfilt, Finset.prod_singleton]
  rw [hmatch, Finset.card_singleton] at hchess
  set V : ℕ := (2 * N) ^ 4
  have hV_pos : (0 : ℝ) < (V : ℝ) :=
    Nat.cast_pos.mpr (pow_pos (Nat.pos_of_ne_zero (NeZero.ne (2 * N))) 4)
  set C : ℝ := Real.exp 30 * β ^ (6 : ℕ)
  have hC_nn : 0 ≤ C := by positivity
  calc
    torusWilsonExpect N β (fun U => f (torusPlaqHolonomy U p))
      ≤ E (fun _ => true) ^ ((1 : ℝ) / (V : ℝ)) := by simpa using hchess
    _ ≤ (C ^ V) ^ ((1 : ℝ) / (V : ℝ)) :=
        Real.rpow_le_rpow (hE_nn _) hE_true (by positivity)
    _ = C ^ ((V : ℝ) * ((1 : ℝ) / (V : ℝ))) := by
        rw [← Real.rpow_natCast C V, ← Real.rpow_mul hC_nn]
    _ = C := by
        have h1 : (V : ℝ) * ((1 : ℝ) / (V : ℝ)) = 1 := by field_simp [hV_pos.ne']
        rw [h1, Real.rpow_one]

/-- **Theorem 4D (`torus_single_plaq_large_field_chernoff`):**
    Chernoff exponential large-field tail bound for any individual plaquette on `Torus4D N`:
    for ALL `N ≥ 1`, ALL `β ≥ 1`, ALL `ε > 0`, and EVERY `p : TorusPlaq N`:
      `P_{N,β}(1 - W_p ≥ ε) ≤ Real.exp 30 * β ^ 6 * Real.exp (-β * ε)`. -/
theorem torus_single_plaq_large_field_chernoff (N : ℕ) [NeZero (2 * N)]
    {β ε : ℝ} (hβ : 1 ≤ β) (_hε : 0 < ε) (p : TorusPlaq N) :
    (torusWilsonMeasure N β
        { U : TorusLink N → SU2 | ε ≤ 1 - SU2.halfTr (torusPlaqHolonomy U p) }).toReal ≤
      Real.exp 30 * β ^ (6 : ℕ) * Real.exp (-β * ε) := by
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  let A : Set (TorusLink N → SU2) :=
    { U : TorusLink N → SU2 | ε ≤ 1 - SU2.halfTr (torusPlaqHolonomy U p) }
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const
      (measurable_const.sub (SU2.measurable_halfTr.comp (measurable_torusPlaqHolonomy p)))
  rw [torusWilsonMeasure_toReal_eq_torusWilsonExpect_indicator N β hA]
  have hpt : ∀ U : TorusLink N → SU2,
      A.indicator (fun _ => (1 : ℝ)) U * torusWilsonWeight N β U ≤
        (Real.exp (-β * ε) * Real.exp (β * (1 - SU2.halfTr (torusPlaqHolonomy U p)))) *
          torusWilsonWeight N β U := by
    intro U
    refine mul_le_mul_of_nonneg_right ?_ (torusWilsonWeight_pos N β U).le
    by_cases hU : U ∈ A
    · rw [Set.indicator_of_mem hU, ← Real.exp_add]
      refine Real.one_le_exp ?_
      have hge : ε ≤ 1 - SU2.halfTr (torusPlaqHolonomy U p) := hU
      nlinarith
    · rw [Set.indicator_of_notMem hU]
      positivity
  have hint_lhs : Integrable (fun U => A.indicator (fun _ => (1 : ℝ)) U * torusWilsonWeight N β U)
      (prodHaar (TorusLink N)) := by
    have heq : (fun U => A.indicator (fun _ => (1 : ℝ)) U * torusWilsonWeight N β U) =
        A.indicator (torusWilsonWeight N β) := by
      funext U; by_cases hU : U ∈ A <;> simp [hU]
    rw [heq]
    exact (integrable_torusWilsonWeight N β).indicator hA
  have hint_rhs :
      Integrable (fun U => (Real.exp (-β * ε) *
          Real.exp (β * (1 - SU2.halfTr (torusPlaqHolonomy U p)))) * torusWilsonWeight N β U)
        (prodHaar (TorusLink N)) := by
    refine Integrable.of_bound
      ((measurable_const.mul (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_const.sub
            (SU2.measurable_halfTr.comp (measurable_torusPlaqHolonomy p)))))).mul
        (measurable_torusWilsonWeight N β)).aestronglyMeasurable
      (Real.exp (-β * ε) * Real.exp (2 * β) *
        Real.exp (2 * |β| * (Fintype.card (TorusPlaq N) : ℝ)))
      (Filter.Eventually.of_forall fun U => ?_)
    have hnn : 0 ≤ (Real.exp (-β * ε) *
        Real.exp (β * (1 - SU2.halfTr (torusPlaqHolonomy U p)))) * torusWilsonWeight N β U :=
      mul_nonneg (by positivity) (torusWilsonWeight_pos N β U).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hexp_le : Real.exp (β * (1 - SU2.halfTr (torusPlaqHolonomy U p))) ≤ Real.exp (2 * β) :=
      Real.exp_le_exp.mpr (by nlinarith [one_sub_halfTr_le_two (torusPlaqHolonomy U p)])
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le)
      (torusWilsonWeight_upper_bound_global N β U)
      (torusWilsonWeight_pos N β U).le (by positivity)
  have hle :
      torusWilsonExpect N β (A.indicator (fun _ => (1 : ℝ))) ≤
        Real.exp (-β * ε) *
          torusWilsonExpect N β
            (fun U => Real.exp (β * (1 - SU2.halfTr (torusPlaqHolonomy U p)))) := by
    unfold torusWilsonExpect
    have hint := integral_mono hint_lhs hint_rhs hpt
    have hpull :
        ∫ U, (Real.exp (-β * ε) * Real.exp (β * (1 - SU2.halfTr (torusPlaqHolonomy U p)))) *
            torusWilsonWeight N β U ∂prodHaar (TorusLink N) =
          Real.exp (-β * ε) *
            ∫ U, Real.exp (β * (1 - SU2.halfTr (torusPlaqHolonomy U p))) *
              torusWilsonWeight N β U ∂prodHaar (TorusLink N) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      ring
    rw [hpull] at hint
    have hdiv := div_le_div_of_nonneg_right hint (torusWilsonZ_pos N β).le
    rwa [mul_div_assoc] at hdiv
  have hmom := torus_single_plaq_exp_moment_bound N hβ hβpos.le le_rfl p
  calc
    torusWilsonExpect N β (A.indicator (fun _ => (1 : ℝ)))
      ≤ Real.exp (-β * ε) *
          torusWilsonExpect N β
            (fun U => Real.exp (β * (1 - SU2.halfTr (torusPlaqHolonomy U p)))) := hle
    _ ≤ Real.exp (-β * ε) * (Real.exp 30 * β ^ (6 : ℕ)) :=
        mul_le_mul_of_nonneg_left hmom (Real.exp_pos _).le
    _ = Real.exp 30 * β ^ (6 : ℕ) * Real.exp (-β * ε) := by ring

/-- **Theorem 4E (`torus_block_large_field_chernoff_exponential`):**
    Exponential Chernoff local `k`-plaquette block localization on `Torus4D N`:
    for ALL `N ≥ 1`, ALL `β ≥ 1`, ALL `ε > 0`, and EVERY block `B : Finset (TorusPlaq N)`:
      `P_{N,β}(∃ p ∈ B, 1 - W_p ≥ ε) ≤ B.card * (Real.exp 30 * β ^ 6 * Real.exp (-β * ε))`. -/
theorem torus_block_large_field_chernoff_exponential (N : ℕ) [NeZero (2 * N)]
    {β ε : ℝ} (hβ : 1 ≤ β) (hε : 0 < ε) (B : Finset (TorusPlaq N)) :
    (torusWilsonMeasure N β
        { U : TorusLink N → SU2 | ∃ p ∈ B, ε ≤ 1 - SU2.halfTr (torusPlaqHolonomy U p) }).toReal ≤
      (B.card : ℝ) * (Real.exp 30 * β ^ (6 : ℕ) * Real.exp (-β * ε)) := by
  have heq :
      { U : TorusLink N → SU2 | ∃ p ∈ B, ε ≤ 1 - SU2.halfTr (torusPlaqHolonomy U p) } =
        ⋃ p ∈ B, { U : TorusLink N → SU2 | ε ≤ 1 - SU2.halfTr (torusPlaqHolonomy U p) } := by
    ext U; simp
  rw [heq]
  have hle :
      torusWilsonMeasure N β
        (⋃ p ∈ B, { U : TorusLink N → SU2 | ε ≤ 1 - SU2.halfTr (torusPlaqHolonomy U p) }) ≤
      ∑ p ∈ B, torusWilsonMeasure N β
        { U : TorusLink N → SU2 | ε ≤ 1 - SU2.halfTr (torusPlaqHolonomy U p) } :=
    measure_biUnion_finset_le B _
  have hne :
      ∑ p ∈ B, torusWilsonMeasure N β
        { U : TorusLink N → SU2 | ε ≤ 1 - SU2.halfTr (torusPlaqHolonomy U p) } ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun p _ => measure_ne_top _ _
  have hreal := ENNReal.toReal_mono hne hle
  rw [ENNReal.toReal_sum (fun p _ => measure_ne_top _ _)] at hreal
  calc
    (torusWilsonMeasure N β
        (⋃ p ∈ B, { U : TorusLink N → SU2 | ε ≤ 1 - SU2.halfTr (torusPlaqHolonomy U p) })).toReal
      ≤ ∑ p ∈ B, (torusWilsonMeasure N β
          { U : TorusLink N → SU2 | ε ≤ 1 - SU2.halfTr (torusPlaqHolonomy U p) }).toReal := hreal
    _ ≤ ∑ _p ∈ B, (Real.exp 30 * β ^ (6 : ℕ) * Real.exp (-β * ε)) :=
        Finset.sum_le_sum fun p _ => torus_single_plaq_large_field_chernoff N hβ hε p
    _ = (B.card : ℝ) * (Real.exp 30 * β ^ (6 : ℕ) * Real.exp (-β * ε)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

-- ----------------------------------------------------------------------------
-- 4C. Direct Chessboard Non-Percolation Upgrade at `β ≥ 64`
--     (connecting to `torus_weak_coupling_large_field_nonpercolation`)
-- ----------------------------------------------------------------------------

/-- Elementary bound: for `β ≥ 64`, `β ^ (-(1 / 6 : ℝ)) ≤ 1 / 2`. -/
lemma rpow_neg_one_sixth_le_half {β : ℝ} (hβ : 64 ≤ β) :
    β ^ (-(1 / 6 : ℝ)) ≤ 1 / 2 := by
  have hβpos : 0 < β := by linarith
  have h64 : (64 : ℝ) ^ (1 / 6 : ℝ) = 2 := by
    have hpow : (2 : ℝ) ^ (6 : ℝ) = 64 := by norm_num
    rw [← hpow, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hge : (2 : ℝ) ≤ β ^ (1 / 6 : ℝ) := by
    rw [← h64]
    exact Real.rpow_le_rpow (by norm_num) hβ (by norm_num)
  rw [Real.rpow_neg hβpos.le]
  simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hge

/-- Exact identification of `largeFieldInd N γ {p}` with the indicator of
    `{U | γ ≤ 1 - SU2.halfTr (torusPlaqHolonomy U p)}`. -/
private lemma largeFieldInd_singleton_eq_indicator (N : ℕ) (γ : ℝ) (p : TorusPlaq N) :
    largeFieldInd N γ {p} =
      ({ U : TorusLink N → SU2 | γ ≤ 1 - SU2.halfTr (torusPlaqHolonomy U p) }).indicator
        (fun _ => (1 : ℝ)) := by
  funext U
  unfold largeFieldInd singlePlaqLargeField
  rw [Finset.prod_singleton]
  by_cases h : γ ≤ 1 - SU2.halfTr (torusPlaqHolonomy U p)
  · simp [h]
  · simp [h]

/-- **Theorem 4F (`torus_block_large_field_chessboard_beta_ge_64`):**
    EXACT CHESSBOARD NON-PERCOLATION UPGRADE AT `β ≥ 64` (connecting directly to
    `torus_weak_coupling_large_field_nonpercolation`):
    at the Balaban weak-coupling threshold `γ(β) = (124 + 9 * Real.log β) / β`,
    for ALL `N ≥ 1` (`[NeZero (2 * N)]`) and ALL `β ≥ 64`:
    1. For EVERY plaquette cluster `Ω : Finset (TorusPlaq N)`:
       `E_{N,β}[largeFieldInd N γ(β) Ω] ≤ (1 / 400)^|Ω| * (β ^ (-(1/6)))^|Ω| ≤ (1 / 800)^|Ω|`.
    2. For EVERY local `k`-plaquette block `B : Finset (TorusPlaq N)`:
       `P_{N,β}(∃ p ∈ B, 1 - W_p ≥ γ(β)) ≤ B.card * (1 / 400) * β ^ (-(1 / 6)) ≤ B.card / 800`,
       which vanishes as `β → +∞` (and as `a → 0⁺` along `su2Beta1Loop Λ a`),
       uniformly in `N`! -/
theorem torus_block_large_field_chessboard_beta_ge_64 (N : ℕ) [NeZero (2 * N)]
    {β : ℝ} (hβ : 64 ≤ β) :
    let γ : ℝ := (124 + 9 * Real.log β) / β
    (∀ Ω : Finset (TorusPlaq N),
      torusWilsonExpect N β (largeFieldInd N γ Ω) ≤
        ((1 / 400 : ℝ) * β ^ (-(1 / 6 : ℝ))) ^ Ω.card ∧
      ((1 / 400 : ℝ) * β ^ (-(1 / 6 : ℝ))) ^ Ω.card ≤ (1 / 800 : ℝ) ^ Ω.card) ∧
    (∀ B : Finset (TorusPlaq N),
      (torusWilsonMeasure N β
          { U : TorusLink N → SU2 | ∃ p ∈ B, γ ≤ 1 - SU2.halfTr (torusPlaqHolonomy U p) }).toReal ≤
        (B.card : ℝ) * ((1 / 400 : ℝ) * β ^ (-(1 / 6 : ℝ))) ∧
      (B.card : ℝ) * ((1 / 400 : ℝ) * β ^ (-(1 / 6 : ℝ))) ≤ (B.card : ℝ) / 800) := by
  intro γ
  have hβ1 : 1 ≤ β := by linarith
  have hβpos : 0 < β := by linarith
  have hhalf : β ^ (-(1 / 6 : ℝ)) ≤ 1 / 2 := rpow_neg_one_sixth_le_half hβ
  have hcluster : ∀ Ω : Finset (TorusPlaq N),
      torusWilsonExpect N β (largeFieldInd N γ Ω) ≤
        ((1 / 400 : ℝ) * β ^ (-(1 / 6 : ℝ))) ^ Ω.card ∧
      ((1 / 400 : ℝ) * β ^ (-(1 / 6 : ℝ))) ^ Ω.card ≤ (1 / 800 : ℝ) ^ Ω.card := by
    intro Ω
    have hnp := torus_weak_coupling_large_field_nonpercolation N hβ1 Ω
    have h1 : torusWilsonExpect N β (largeFieldInd N γ Ω) ≤
        ((1 / 400 : ℝ) * β ^ (-(1 / 6 : ℝ))) ^ Ω.card := by
      have hpos400 : (0 : ℝ) < (400 : ℝ) ^ Ω.card := by positivity
      rw [mul_pow, one_div, inv_pow, ← div_eq_inv_mul]
      exact (le_div_iff₀' hpos400).mpr hnp
    have h2 : ((1 / 400 : ℝ) * β ^ (-(1 / 6 : ℝ))) ^ Ω.card ≤ (1 / 800 : ℝ) ^ Ω.card := by
      refine pow_le_pow_left₀ (by positivity) ?_ Ω.card
      linarith
    exact ⟨h1, h2⟩
  refine ⟨hcluster, ?_⟩
  intro B
  have hsingle : ∀ p : TorusPlaq N,
      (torusWilsonMeasure N β
          { U : TorusLink N → SU2 | γ ≤ 1 - SU2.halfTr (torusPlaqHolonomy U p) }).toReal ≤
        (1 / 400 : ℝ) * β ^ (-(1 / 6 : ℝ)) := by
    intro p
    have hA : MeasurableSet
        { U : TorusLink N → SU2 | γ ≤ 1 - SU2.halfTr (torusPlaqHolonomy U p) } :=
      measurableSet_le measurable_const
        (measurable_const.sub (SU2.measurable_halfTr.comp (measurable_torusPlaqHolonomy p)))
    rw [torusWilsonMeasure_toReal_eq_torusWilsonExpect_indicator N β hA,
        ← largeFieldInd_singleton_eq_indicator N γ p]
    simpa using (hcluster {p}).1
  have heq :
      { U : TorusLink N → SU2 | ∃ p ∈ B, γ ≤ 1 - SU2.halfTr (torusPlaqHolonomy U p) } =
        ⋃ p ∈ B, { U : TorusLink N → SU2 | γ ≤ 1 - SU2.halfTr (torusPlaqHolonomy U p) } := by
    ext U; simp
  have hunion :
      (torusWilsonMeasure N β
          { U : TorusLink N → SU2 | ∃ p ∈ B, γ ≤ 1 - SU2.halfTr (torusPlaqHolonomy U p) }).toReal ≤
        (B.card : ℝ) * ((1 / 400 : ℝ) * β ^ (-(1 / 6 : ℝ))) := by
    rw [heq]
    have hle :
        torusWilsonMeasure N β
          (⋃ p ∈ B, { U : TorusLink N → SU2 | γ ≤ 1 - SU2.halfTr (torusPlaqHolonomy U p) }) ≤
        ∑ p ∈ B, torusWilsonMeasure N β
          { U : TorusLink N → SU2 | γ ≤ 1 - SU2.halfTr (torusPlaqHolonomy U p) } :=
      measure_biUnion_finset_le B _
    have hne :
        ∑ p ∈ B, torusWilsonMeasure N β
          { U : TorusLink N → SU2 | γ ≤ 1 - SU2.halfTr (torusPlaqHolonomy U p) } ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun p _ => measure_ne_top _ _
    have hreal := ENNReal.toReal_mono hne hle
    rw [ENNReal.toReal_sum (fun p _ => measure_ne_top _ _)] at hreal
    calc
      (torusWilsonMeasure N β
          (⋃ p ∈ B, { U : TorusLink N → SU2 | γ ≤ 1 - SU2.halfTr (torusPlaqHolonomy U p) })).toReal
        ≤ ∑ p ∈ B, (torusWilsonMeasure N β
            { U : TorusLink N → SU2 | γ ≤ 1 - SU2.halfTr (torusPlaqHolonomy U p) }).toReal := hreal
      _ ≤ ∑ _p ∈ B, ((1 / 400 : ℝ) * β ^ (-(1 / 6 : ℝ))) :=
          Finset.sum_le_sum fun p _ => hsingle p
      _ = (B.card : ℝ) * ((1 / 400 : ℝ) * β ^ (-(1 / 6 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  refine ⟨hunion, ?_⟩
  have hstep : (1 / 400 : ℝ) * β ^ (-(1 / 6 : ℝ)) ≤ 1 / 800 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg B.card)
  linarith

/-- Along the continuum trajectory `su2Beta1Loop Λ a`, the chessboard block tail
    `(k : ℝ) * ((1 / 400) * (su2Beta1Loop Λ a) ^ (-(1 / 6 : ℝ)))` tends to `0` as `a → 0⁺`. -/
theorem chessboard_block_tail_tendsto_zero_continuum {Λ : ℝ} (hΛ : 0 < Λ) (k : ℕ) :
    Tendsto (fun a : ℝ => (k : ℝ) * ((1 / 400 : ℝ) * (su2Beta1Loop Λ a) ^ (-(1 / 6 : ℝ))))
      (𝓝[>] 0) (𝓝 0) := by
  have hrpow : Tendsto (fun β : ℝ => β ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)
  have hcomp := hrpow.comp (su2Beta1Loop_tendsto_atTop hΛ)
  simpa using (hcomp.const_mul (1 / 400 : ℝ)).const_mul (k : ℝ)

end TorusUnconditionalAndExponentialUpgrade

end MathIR.YM.SU2LocalPlaquetteUVLocalization

#print axioms MathIR.YM.SU2LocalPlaquetteUVLocalization.wilson_individual_plaquette_uv_concentration_of_equal_expect
#print axioms MathIR.YM.SU2LocalPlaquetteUVLocalization.wilsonMeasure_plaq_large_field_markov
#print axioms MathIR.YM.SU2LocalPlaquetteUVLocalization.wilsonMeasure_individual_plaq_large_field_uv_bound
#print axioms MathIR.YM.SU2LocalPlaquetteUVLocalization.wilsonMeasure_block_large_field_union_bound
#print axioms MathIR.YM.SU2LocalPlaquetteUVLocalization.wilsonMeasure_block_large_field_continuum_trajectory
#print axioms MathIR.YM.SU2LocalPlaquetteUVLocalization.torus_individual_plaquette_uv_concentration_unconditional
#print axioms MathIR.YM.SU2LocalPlaquetteUVLocalization.torus_block_large_field_markov_unconditional
#print axioms MathIR.YM.SU2LocalPlaquetteUVLocalization.torus_single_plaq_exp_moment_bound
#print axioms MathIR.YM.SU2LocalPlaquetteUVLocalization.torus_single_plaq_large_field_chernoff
#print axioms MathIR.YM.SU2LocalPlaquetteUVLocalization.torus_block_large_field_chernoff_exponential
#print axioms MathIR.YM.SU2LocalPlaquetteUVLocalization.torus_block_large_field_chessboard_beta_ge_64
#print axioms MathIR.YM.SU2LocalPlaquetteUVLocalization.chessboard_block_tail_tendsto_zero_continuum
