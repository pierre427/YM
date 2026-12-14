/-
  MathIR/YM/SU24DTorusReflectionPositivityAndLargeField.lean
  ----------------------------------------------------------
  Concrete 4D Periodic Torus `SU(2)` Wilson Lattice Gauge Measure, Exact
  Site-Hyperplane and Link-Bisecting Osterwalder–Seiler Reflection Positivity,
  Direct `OSHilbert` Instantiation, Volume-Uniform 4D Chessboard Large-Field
  Suppression, Weak-Coupling Non-Percolation, and Unconditional Discharge of
  the Single-Plaquette Chessboard Hypothesis `hchess` (`leanprover/lean4:v4.32.0`,
  Mathlib-backed, zero `sorry`, zero warnings, standard axioms only).

  What IS formally proved in this module:
    1. **Concrete 4D Periodic Torus `SU(2)` Wilson Lattice:**
       - `Torus4D N := Fin 4 → ZMod (2 * N)`, `TorusLink N := Torus4D N × Fin 4`,
         `Orient4D := { o : Fin 4 × Fin 4 // o.1 < o.2 }`, `TorusPlaq N := Torus4D N × Orient4D`.
       - Exact cardinalities `(2 * N)^4`, `4 * (2 * N)^4`, `6`, and `6 * (2 * N)^4`.
       - `torusPlaqHolonomy`, `torusWilsonWeight`, `torusWilsonZ`, `torusWilsonExpect`.
       - Unconditional `torusWilsonZ_pos` and exact per-site small-field lower bound
         `torusWilsonZ_lower_bound_per_site` via `su2Haar_su2Ball_ge` and `su2DistSq_plaq4_le`.
    2. **Exact 4D `SU(2)` Quaternion Trace & Half-Link Splitting Identities:**
       - `SU2.halfTr_mul_inv_eq_dot` and `SU2.halfTr_cut_plaquette_halfLink_split`.
       - Exact Haar measure preservation of half-link splitting `(v, w) ↦ v * w⁻¹`
         and `(v, w) ↦ w * v⁻¹` on `su2Haar.prod su2Haar` and on finite products
         `(prodHaar S).prod (prodHaar S)`.
    3. **Exact 4D `SU(2)` Torus Reflection Positivity (Both Types) & `OSHilbert`:**
       - Site-hyperplane reflection positivity (`torus_site_reflection_positive`)
         and Cauchy–Schwarz (`torus_site_reflection_cs`) for every direction `α : Fin 4`
         and shift `k : ZMod (2 * N)`.
       - Link-bisecting reflection positivity (`torus_link_bisecting_reflection_positive`)
         and Cauchy–Schwarz (`torus_link_bisecting_reflection_cs`) via half-link Haar
         splitting and `osterwalder_seiler_boltzmann_reflection_positive`.
       - Direct instantiation of `torus4DWilsonOSForm N β α k` and `OSHilbert` on the
         actual 4D `SU(2)` torus Wilson measure for all `β ≥ 0` and `N ≥ 1`.
       - Combined 4D plaquette reflection Cauchy–Schwarz (`torus_plaq_expect_reflect_cs`)
         across all 4 coordinate directions and all shifts `k : ZMod (2 * N)`.
    4. **Volume-Uniform Weak-Coupling Large-Field Suppression, 4D Non-Percolation
       & `hchess` Discharge:**
       - `torus_chessboard_large_field_same_orient`: `N`-independent bound for any
         subset `Ω : Finset (Torus4D N)` of fixed orientation `o`.
       - `torus_chessboard_large_field_arbitrary_set`: `N`-independent bound for any
         subset `Ω : Finset (TorusPlaq N)` across all 6 orientations.
       - `torus_weak_coupling_large_field_nonpercolation`: geometric decay in cluster
         size `k` with 4D animal entropy factor `400 ^ k`, vanishing as `β → ∞`,
         uniformly in `N ≥ 1`.
       - `torus_single_plaq_hchess_discharged` (and `γ = 1 / 12` specialization):
         explicit `N`-independent `β₀ ≥ 1` above which single-plaquette large-field
         probability is bounded by `exp (-(β * γ / 2))` (`exp (-(β / 24))` at `γ = 1 / 12`).

  `what_it_does_not_establish`:
    - Does not prove the thermodynamic limit (`N → ∞`), continuum limit (`a → 0`),
      or existence of a positive mass gap `m > 0` for 4D `SU(2)` Yang–Mills.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2ProductHaarWilsonMeasure
import MathIR.YM.BalabanSmallFieldHaarBallVolume
import MathIR.YM.OsterwalderSeilerReflectionPositivityBridge
import MathIR.YM.TorusChessboardEstimate

set_option maxHeartbeats 800000

open scoped BigOperators ENNReal RealInnerProductSpace
open MeasureTheory Finset
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.BalabanBackgroundFieldFluctuationRG
open MathIR.YM.BalabanSmallFieldHaarBallVolume
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.TorusChessboardEstimate

namespace MathIR.YM.SU24DTorusReflectionPositivityAndLargeField

-- ============================================================================
-- Section 1: Concrete 4D Periodic Torus `SU(2)` Wilson Lattice
-- ============================================================================

section TorusLattice

/-- 4D periodic torus `(ZMod (2 * N))^4`. -/
abbrev Torus4D (N : ℕ) := Fin 4 → ZMod (2 * N)

/-- Oriented links on `Torus4D N`: base site `x` and positive direction `μ : Fin 4`. -/
abbrev TorusLink (N : ℕ) := Torus4D N × Fin 4

/-- Shift coordinate `μ` of `x : Torus4D N` by `s : ZMod (2 * N)`. -/
def torusShift {N : ℕ} (x : Torus4D N) (μ : Fin 4) (s : ZMod (2 * N)) : Torus4D N :=
  Function.update x μ (x μ + s)

/-- Unit step `+e_μ` on `Torus4D N`. -/
def torusStep {N : ℕ} (x : Torus4D N) (μ : Fin 4) : Torus4D N :=
  torusShift x μ 1

/-- Source vertex of a torus link. -/
def torusSrc {N : ℕ} (l : TorusLink N) : Torus4D N := l.1

/-- Destination vertex of a torus link (`x + e_μ`). -/
def torusDst {N : ℕ} (l : TorusLink N) : Torus4D N := torusStep l.1 l.2

/-- The 6 plaquette orientations `{ (μ, ν) : Fin 4 × Fin 4 // μ < ν }`. -/
abbrev Orient4D := { o : Fin 4 × Fin 4 // o.1 < o.2 }

/-- Elementary 4D plaquettes on `Torus4D N`: base site `x` and orientation `o : Orient4D`. -/
abbrev TorusPlaq (N : ℕ) := Torus4D N × Orient4D

/-- Plaquette holonomy `U(x, μ) * U(x + e_μ, ν) * U(x + e_ν, μ)⁻¹ * U(x, ν)⁻¹`. -/
def torusPlaqHolonomy {N : ℕ} (U : TorusLink N → SU2) (p : TorusPlaq N) : SU2 :=
  let x := p.1
  let μ := p.2.1.1
  let ν := p.2.1.2
  U (x, μ) * U (torusStep x μ, ν) * (U (torusStep x ν, μ))⁻¹ * (U (x, ν))⁻¹

lemma card_orient4D : Fintype.card Orient4D = 6 := by decide

lemma card_torus4D (N : ℕ) [NeZero (2 * N)] :
    Fintype.card (Torus4D N) = (2 * N) ^ 4 := by
  simp [Torus4D, Fintype.card_pi, ZMod.card]

lemma card_torusLink (N : ℕ) [NeZero (2 * N)] :
    Fintype.card (TorusLink N) = 4 * (2 * N) ^ 4 := by
  simp [TorusLink, card_torus4D, mul_comm]

lemma card_torusPlaq (N : ℕ) [NeZero (2 * N)] :
    Fintype.card (TorusPlaq N) = 6 * (2 * N) ^ 4 := by
  simp [TorusPlaq, card_orient4D, mul_comm]

/-- Wilson Boltzmann weight `exp(-β * ∑_p (1 - halfTr(U_p)))` on `Torus4D N`. -/
noncomputable def torusWilsonWeight (N : ℕ) [NeZero (2 * N)] (β : ℝ) (U : TorusLink N → SU2) : ℝ :=
  Real.exp (-β * ∑ p : TorusPlaq N, (1 - SU2.halfTr (torusPlaqHolonomy U p)))

/-- Partition function `Z_{N, β}` on `Torus4D N` with respect to `prodHaar (TorusLink N)`. -/
noncomputable def torusWilsonZ (N : ℕ) [NeZero (2 * N)] (β : ℝ) : ℝ :=
  ∫ U, torusWilsonWeight N β U ∂prodHaar (TorusLink N)

/-- Normalized Wilson expectation `⟨F⟩_{N, β}` on `Torus4D N`. -/
noncomputable def torusWilsonExpect (N : ℕ) [NeZero (2 * N)] (β : ℝ)
    (F : (TorusLink N → SU2) → ℝ) : ℝ :=
  (∫ U, F U * torusWilsonWeight N β U ∂prodHaar (TorusLink N)) / torusWilsonZ N β

lemma measurable_torusPlaqHolonomy {N : ℕ} (p : TorusPlaq N) :
    Measurable (fun U : TorusLink N → SU2 => torusPlaqHolonomy U p) := by
  unfold torusPlaqHolonomy
  have h1 : Measurable (fun U : TorusLink N → SU2 => U (p.1, p.2.1.1)) := measurable_pi_apply _
  have h2 : Measurable (fun U : TorusLink N → SU2 => U (torusStep p.1 p.2.1.1, p.2.1.2)) :=
    measurable_pi_apply _
  have h3 : Measurable (fun U : TorusLink N → SU2 => (U (torusStep p.1 p.2.1.2, p.2.1.1))⁻¹) :=
    continuous_inv.measurable.comp (measurable_pi_apply _)
  have h4 : Measurable (fun U : TorusLink N → SU2 => (U (p.1, p.2.1.2))⁻¹) :=
    continuous_inv.measurable.comp (measurable_pi_apply _)
  exact ((continuous_mul.measurable.comp
    ((continuous_mul.measurable.comp
      ((continuous_mul.measurable.comp (h1.prodMk h2)).prodMk h3)).prodMk h4)))

lemma measurable_torusWilsonWeight (N : ℕ) [NeZero (2 * N)] (β : ℝ) :
    Measurable (torusWilsonWeight N β) := by
  unfold torusWilsonWeight
  refine Real.continuous_exp.measurable.comp (measurable_const.mul ?_)
  refine Finset.measurable_sum Finset.univ fun p _ => ?_
  exact measurable_const.sub (SU2.measurable_halfTr.comp (measurable_torusPlaqHolonomy p))

lemma one_sub_halfTr_nonneg (u : SU2) : 0 ≤ 1 - SU2.halfTr u := by
  have h := (abs_le.mp (SU2.abs_halfTr_le_one u)).2
  linarith

lemma one_sub_halfTr_le_two (u : SU2) : 1 - SU2.halfTr u ≤ 2 := by
  have h := (abs_le.mp (SU2.abs_halfTr_le_one u)).1
  linarith

lemma torusWilsonWeight_pos (N : ℕ) [NeZero (2 * N)] (β : ℝ) (U : TorusLink N → SU2) :
    0 < torusWilsonWeight N β U :=
  Real.exp_pos _

lemma torusWilsonWeight_le_one (N : ℕ) [NeZero (2 * N)] {β : ℝ} (hβ : 0 ≤ β)
    (U : TorusLink N → SU2) :
    torusWilsonWeight N β U ≤ 1 := by
  unfold torusWilsonWeight
  refine Real.exp_le_one_iff.mpr ?_
  have hsum : 0 ≤ ∑ p : TorusPlaq N, (1 - SU2.halfTr (torusPlaqHolonomy U p)) :=
    Finset.sum_nonneg fun p _ => one_sub_halfTr_nonneg _
  nlinarith

lemma torusWilsonWeight_lower_bound_global (N : ℕ) [NeZero (2 * N)] (β : ℝ)
    (U : TorusLink N → SU2) :
    Real.exp (-2 * |β| * (Fintype.card (TorusPlaq N) : ℝ)) ≤ torusWilsonWeight N β U := by
  unfold torusWilsonWeight
  refine Real.exp_le_exp.mpr ?_
  have hsum_nonneg : 0 ≤ ∑ p : TorusPlaq N, (1 - SU2.halfTr (torusPlaqHolonomy U p)) :=
    Finset.sum_nonneg fun p _ => one_sub_halfTr_nonneg _
  have hsum_le : ∑ p : TorusPlaq N, (1 - SU2.halfTr (torusPlaqHolonomy U p)) ≤
      2 * (Fintype.card (TorusPlaq N) : ℝ) := by
    calc ∑ p : TorusPlaq N, (1 - SU2.halfTr (torusPlaqHolonomy U p))
        ≤ ∑ _p : TorusPlaq N, (2 : ℝ) := Finset.sum_le_sum fun p _ => one_sub_halfTr_le_two _
      _ = 2 * (Fintype.card (TorusPlaq N) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hβ_le : -|β| ≤ -β := by linarith [neg_le_abs β, le_abs_self β]
  have h1 : -|β| * (∑ p : TorusPlaq N, (1 - SU2.halfTr (torusPlaqHolonomy U p))) ≤
      -β * (∑ p : TorusPlaq N, (1 - SU2.halfTr (torusPlaqHolonomy U p))) :=
    mul_le_mul_of_nonneg_right hβ_le hsum_nonneg
  have h2 : -2 * |β| * (Fintype.card (TorusPlaq N) : ℝ) ≤
      -|β| * (∑ p : TorusPlaq N, (1 - SU2.halfTr (torusPlaqHolonomy U p))) := by
    have : |β| * (∑ p : TorusPlaq N, (1 - SU2.halfTr (torusPlaqHolonomy U p))) ≤
        |β| * (2 * (Fintype.card (TorusPlaq N) : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum_le (abs_nonneg β)
    linarith
  linarith

lemma torusWilsonWeight_upper_bound_global (N : ℕ) [NeZero (2 * N)] (β : ℝ)
    (U : TorusLink N → SU2) :
    torusWilsonWeight N β U ≤ Real.exp (2 * |β| * (Fintype.card (TorusPlaq N) : ℝ)) := by
  unfold torusWilsonWeight
  refine Real.exp_le_exp.mpr ?_
  have hsum_nonneg : 0 ≤ ∑ p : TorusPlaq N, (1 - SU2.halfTr (torusPlaqHolonomy U p)) :=
    Finset.sum_nonneg fun p _ => one_sub_halfTr_nonneg _
  have hsum_le : ∑ p : TorusPlaq N, (1 - SU2.halfTr (torusPlaqHolonomy U p)) ≤
      2 * (Fintype.card (TorusPlaq N) : ℝ) := by
    calc ∑ p : TorusPlaq N, (1 - SU2.halfTr (torusPlaqHolonomy U p))
        ≤ ∑ _p : TorusPlaq N, (2 : ℝ) := Finset.sum_le_sum fun p _ => one_sub_halfTr_le_two _
      _ = 2 * (Fintype.card (TorusPlaq N) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h1 : -β * (∑ p : TorusPlaq N, (1 - SU2.halfTr (torusPlaqHolonomy U p))) ≤
      |β| * (∑ p : TorusPlaq N, (1 - SU2.halfTr (torusPlaqHolonomy U p))) :=
    mul_le_mul_of_nonneg_right (neg_le_abs β) hsum_nonneg
  have h2 : |β| * (∑ p : TorusPlaq N, (1 - SU2.halfTr (torusPlaqHolonomy U p))) ≤
      |β| * (2 * (Fintype.card (TorusPlaq N) : ℝ)) :=
    mul_le_mul_of_nonneg_left hsum_le (abs_nonneg β)
  linarith

lemma integrable_torusWilsonWeight (N : ℕ) [NeZero (2 * N)] (β : ℝ) :
    Integrable (torusWilsonWeight N β) (prodHaar (TorusLink N)) := by
  refine Integrable.of_bound (measurable_torusWilsonWeight N β).aestronglyMeasurable
    (Real.exp (2 * |β| * (Fintype.card (TorusPlaq N) : ℝ))) (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (torusWilsonWeight_pos N β U)]
  exact torusWilsonWeight_upper_bound_global N β U

/-- **Strict positivity of the 4D torus Wilson partition function for all `β : ℝ`.** -/
theorem torusWilsonZ_pos (N : ℕ) [NeZero (2 * N)] (β : ℝ) :
    0 < torusWilsonZ N β := by
  unfold torusWilsonZ
  have hle : Real.exp (-2 * |β| * (Fintype.card (TorusPlaq N) : ℝ)) ≤
      ∫ U, torusWilsonWeight N β U ∂prodHaar (TorusLink N) := by
    calc Real.exp (-2 * |β| * (Fintype.card (TorusPlaq N) : ℝ))
        = ∫ _U, Real.exp (-2 * |β| * (Fintype.card (TorusPlaq N) : ℝ)) ∂prodHaar (TorusLink N) := by
          simp
      _ ≤ ∫ U, torusWilsonWeight N β U ∂prodHaar (TorusLink N) :=
          integral_mono (integrable_const _) (integrable_torusWilsonWeight N β)
            (torusWilsonWeight_lower_bound_global N β)
  exact lt_of_lt_of_le (Real.exp_pos _) hle

/-- **Exact Per-Site Small-Field Lower Bound on `torusWilsonZ N β`:**
    for all `β > 0` and `δ > 0`,
    `((exp (-48 * β * δ ^ 2)) / ((Nat.ceil (4 / δ) + 1 : ℕ) : ℝ) ^ 16) ^ ((2 * N) ^ 4) ≤ torusWilsonZ N β`. -/
theorem torusWilsonZ_lower_bound_per_site (N : ℕ) [NeZero (2 * N)]
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    ((Real.exp (-48 * β * δ ^ 2)) / (((Nat.ceil (4 / δ) + 1 : ℕ) : ℝ) ^ 16)) ^ ((2 * N) ^ 4) ≤
      torusWilsonZ N β := by
  let S : Set (TorusLink N → SU2) := configBall (TorusLink N) δ
  have hS_meas : MeasurableSet S := measurableSet_configBall (TorusLink N) δ
  have hW_on_S : ∀ U ∈ S,
      Real.exp (-48 * β * δ ^ 2 * (((2 * N) ^ 4 : ℕ) : ℝ)) ≤ torusWilsonWeight N β U := by
    intro U hU
    rw [mem_configBall_iff] at hU
    unfold torusWilsonWeight
    refine Real.exp_le_exp.mpr ?_
    have hplaq : ∀ p : TorusPlaq N, 1 - SU2.halfTr (torusPlaqHolonomy U p) ≤ 8 * δ ^ 2 := by
      intro p
      have hdist : su2DistSq (torusPlaqHolonomy U p) 1 ≤ 16 * δ ^ 2 :=
        su2DistSq_plaq4_le (hU _) (hU _) (hU _) (hU _)
      have hid := one_sub_halfTr_eq_half_su2DistSq (torusPlaqHolonomy U p)
      linarith
    have hsum : ∑ p : TorusPlaq N, (1 - SU2.halfTr (torusPlaqHolonomy U p)) ≤
        48 * δ ^ 2 * (((2 * N) ^ 4 : ℕ) : ℝ) := by
      calc ∑ p : TorusPlaq N, (1 - SU2.halfTr (torusPlaqHolonomy U p))
          ≤ ∑ _p : TorusPlaq N, (8 * δ ^ 2) := Finset.sum_le_sum fun p _ => hplaq p
        _ = (Fintype.card (TorusPlaq N) : ℝ) * (8 * δ ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = 48 * δ ^ 2 * (((2 * N) ^ 4 : ℕ) : ℝ) := by
            rw [card_torusPlaq]; push_cast; ring
    nlinarith
  have hind_le : ∀ U, S.indicator (fun _ => Real.exp (-48 * β * δ ^ 2 * (((2 * N) ^ 4 : ℕ) : ℝ))) U ≤
      torusWilsonWeight N β U := by
    intro U
    by_cases hU : U ∈ S
    · rw [Set.indicator_of_mem hU]
      exact hW_on_S U hU
    · rw [Set.indicator_of_notMem hU]
      exact (torusWilsonWeight_pos N β U).le
  have hint_ind : Integrable
      (S.indicator (fun _ => Real.exp (-48 * β * δ ^ 2 * (((2 * N) ^ 4 : ℕ) : ℝ))))
      (prodHaar (TorusLink N)) :=
    (integrable_const _).indicator hS_meas
  have hZ_ge : (prodHaar (TorusLink N) S).toReal *
      Real.exp (-48 * β * δ ^ 2 * (((2 * N) ^ 4 : ℕ) : ℝ)) ≤ torusWilsonZ N β := by
    unfold torusWilsonZ
    calc (prodHaar (TorusLink N) S).toReal *
            Real.exp (-48 * β * δ ^ 2 * (((2 * N) ^ 4 : ℕ) : ℝ))
        = ∫ U, S.indicator (fun _ => Real.exp (-48 * β * δ ^ 2 * (((2 * N) ^ 4 : ℕ) : ℝ))) U
            ∂prodHaar (TorusLink N) := by
          rw [integral_indicator_const _ hS_meas, smul_eq_mul]
          rfl
      _ ≤ ∫ U, torusWilsonWeight N β U ∂prodHaar (TorusLink N) :=
          integral_mono hint_ind (integrable_torusWilsonWeight N β) hind_le
  have hvol : (1 / (((Nat.ceil (4 / δ) + 1 : ℕ) : ℝ) ^ 16)) ^ ((2 * N) ^ 4) ≤
      (prodHaar (TorusLink N) S).toReal := by
    have h1 := prodHaar_configBall_ge (TorusLink N) hδ
    rw [card_torusLink] at h1
    have hpow : (1 / ((Nat.ceil (4 / δ) + 1 : ℝ) ^ 4)) ^ (4 * (2 * N) ^ 4) =
        (1 / (((Nat.ceil (4 / δ) + 1 : ℕ) : ℝ) ^ 16)) ^ ((2 * N) ^ 4) := by
      rw [pow_mul, div_pow, one_pow, ← pow_mul]
      push_cast
      norm_num
    rw [← hpow]
    exact h1
  have hexp_pow : (Real.exp (-48 * β * δ ^ 2)) ^ ((2 * N) ^ 4) =
      Real.exp (-48 * β * δ ^ 2 * (((2 * N) ^ 4 : ℕ) : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  calc ((Real.exp (-48 * β * δ ^ 2)) / (((Nat.ceil (4 / δ) + 1 : ℕ) : ℝ) ^ 16)) ^ ((2 * N) ^ 4)
      = (1 / (((Nat.ceil (4 / δ) + 1 : ℕ) : ℝ) ^ 16)) ^ ((2 * N) ^ 4) *
          (Real.exp (-48 * β * δ ^ 2)) ^ ((2 * N) ^ 4) := by
        rw [← mul_pow]; congr 1; ring
    _ = (1 / (((Nat.ceil (4 / δ) + 1 : ℕ) : ℝ) ^ 16)) ^ ((2 * N) ^ 4) *
          Real.exp (-48 * β * δ ^ 2 * (((2 * N) ^ 4 : ℕ) : ℝ)) := by
        rw [hexp_pow]
    _ ≤ (prodHaar (TorusLink N) S).toReal *
          Real.exp (-48 * β * δ ^ 2 * (((2 * N) ^ 4 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hvol (Real.exp_pos _).le
    _ ≤ torusWilsonZ N β := hZ_ge

end TorusLattice

-- ============================================================================
-- Section 2: Exact 4D `SU(2)` Quaternion Trace & Half-Link Splitting Identities
-- ============================================================================

section QuaternionAndHaarSplitting

/-- **Exact `SU(2)` Quaternion Trace Inner-Product Identity:**
    `SU2.halfTr (u * v⁻¹) = u.a0 * v.a0 + u.a1 * v.a1 + u.a2 * v.a2 + u.a3 * v.a3`. -/
theorem SU2.halfTr_mul_inv_eq_dot (u v : SU2) :
    SU2.halfTr (u * v⁻¹) = u.a0 * v.a0 + u.a1 * v.a1 + u.a2 * v.a2 + u.a3 * v.a3 := by
  simp [SU2.halfTr, mul_def, inv_def, SU2.mul, SU2.inv]

/-- Sum-over-`Fin 4` form of `SU2.halfTr_mul_inv_eq_dot`. -/
lemma SU2.halfTr_mul_inv_eq_sum (u v : SU2) :
    SU2.halfTr (u * v⁻¹) = ∑ a : Fin 4, SU2.toVec4 u a * SU2.toVec4 v a := by
  rw [SU2.halfTr_mul_inv_eq_dot, Fin.sum_univ_four]
  rfl

/-- `SU2.halfTr` is invariant under inversion. -/
lemma SU2.halfTr_inv (u : SU2) : SU2.halfTr u⁻¹ = SU2.halfTr u := rfl

/-- `SU2.halfTr` is invariant under conjugation (`halfTr (g * u * g⁻¹) = halfTr u`). -/
lemma SU2.halfTr_conj_group (g u : SU2) : SU2.halfTr (g * u * g⁻¹) = SU2.halfTr u := by
  simpa [mul_def, inv_def] using SU2.halfTr_conj g u

/-- **Exact Cut-Plaquette Half-Link Splitting Identity:**
    `SU2.halfTr (u_p * (v2 * w2⁻¹) * u_m⁻¹ * (v1 * w1⁻¹)⁻¹) = SU2.halfTr ((v1⁻¹ * u_p * v2) * (w1⁻¹ * u_m * w2)⁻¹)`. -/
theorem SU2.halfTr_cut_plaquette_halfLink_split (u_p u_m v1 w1 v2 w2 : SU2) :
    SU2.halfTr (u_p * (v2 * w2⁻¹) * u_m⁻¹ * (v1 * w1⁻¹)⁻¹) =
      SU2.halfTr ((v1⁻¹ * u_p * v2) * (w1⁻¹ * u_m * w2)⁻¹) := by
  rw [← SU2.halfTr_conj_group v1⁻¹ (u_p * (v2 * w2⁻¹) * u_m⁻¹ * (v1 * w1⁻¹)⁻¹)]
  congr 1
  group

/-- **Haar Invariance of Half-Link Splitting `(v, w) ↦ v * w⁻¹`:**
    pushforward of `su2Haar.prod su2Haar` under `(v, w) ↦ v * w⁻¹` equals `su2Haar`. -/
theorem measurePreserving_mul_inv_prod :
    MeasurePreserving (fun p : SU2 × SU2 => p.1 * p.2⁻¹) (su2Haar.prod su2Haar) su2Haar := by
  have hmeas : Measurable (fun p : SU2 × SU2 => p.1 * p.2⁻¹) :=
    (continuous_mul.comp (continuous_fst.prodMk (continuous_inv.comp continuous_snd))).measurable
  refine ⟨hmeas, ?_⟩
  let ν : Measure SU2 := Measure.map (fun p : SU2 × SU2 => p.1 * p.2⁻¹) (su2Haar.prod su2Haar)
  have hprob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp [ν, Measure.map_apply hmeas MeasurableSet.univ]
  have hleft : Measure.IsMulLeftInvariant ν := by
    refine ⟨fun h => ?_⟩
    dsimp only [ν]
    rw [Measure.map_map (continuous_const_mul h).measurable hmeas]
    have hcomp : (fun x : SU2 => h * x) ∘ (fun p : SU2 × SU2 => p.1 * p.2⁻¹) =
        (fun p : SU2 × SU2 => p.1 * p.2⁻¹) ∘ (fun p : SU2 × SU2 => (h * p.1, p.2)) := by
      funext p; simp [mul_assoc]
    have hmp_prod : MeasurePreserving (fun p : SU2 × SU2 => (h * p.1, p.2))
        (su2Haar.prod su2Haar) (su2Haar.prod su2Haar) :=
      (measurePreserving_mul_left h).prod (MeasurePreserving.id su2Haar)
    rw [hcomp, ← Measure.map_map hmeas hmp_prod.measurable, hmp_prod.map_eq]
  exact eq_su2Haar_of_isProbabilityMeasure_isMulLeftInvariant ν

/-- **Haar Invariance of Swapped Half-Link Splitting `(v, w) ↦ w * v⁻¹`.** -/
theorem measurePreserving_swap_mul_inv_prod :
    MeasurePreserving (fun p : SU2 × SU2 => p.2 * p.1⁻¹) (su2Haar.prod su2Haar) su2Haar :=
  measurePreserving_mul_inv_prod.comp Measure.measurePreserving_swap

/-- **Product Half-Link Haar Splitting on any finite set `S`:**
    for any orientation choice `dir : S → Bool`, mapping `(V, W) : (S → SU2) × (S → SU2)` to
    `fun s => if dir s then V s * (W s)⁻¹ else W s * (V s)⁻¹` pushes
    `(prodHaar S).prod (prodHaar S)` forward to `prodHaar S`. -/
theorem measurePreserving_prodHaar_halfLink_split {S : Type*} [Fintype S] (dir : S → Bool) :
    MeasurePreserving
      (fun p : (S → SU2) × (S → SU2) => fun s : S =>
        if dir s then p.1 s * (p.2 s)⁻¹ else p.2 s * (p.1 s)⁻¹)
      ((prodHaar S).prod (prodHaar S)) (prodHaar S) := by
  let Φ : (S → SU2) × (S → SU2) → (S → SU2) :=
    fun p s => if dir s then p.1 s * (p.2 s)⁻¹ else p.2 s * (p.1 s)⁻¹
  have hmeas : Measurable Φ := by
    refine measurable_pi_lambda _ fun s => ?_
    cases hs : dir s with
    | true =>
      simp only [Φ, hs, ↓reduceIte]
      exact (continuous_mul.comp
        ((((continuous_apply s).comp continuous_fst).prodMk
          (continuous_inv.comp ((continuous_apply s).comp continuous_snd))))).measurable
    | false =>
      simp only [Φ, hs, Bool.false_eq_true, ↓reduceIte]
      exact (continuous_mul.comp
        ((((continuous_apply s).comp continuous_snd).prodMk
          (continuous_inv.comp ((continuous_apply s).comp continuous_fst))))).measurable
  refine ⟨hmeas, ?_⟩
  ext A hA
  rw [Measure.map_apply hmeas hA, Measure.prod_apply (hmeas hA)]
  have hslice : ∀ V : S → SU2,
      prodHaar S (Prod.mk V ⁻¹' (Φ ⁻¹' A)) = prodHaar S A := by
    intro V
    have hmp_V : MeasurePreserving (fun W : S → SU2 => Φ (V, W)) (prodHaar S) (prodHaar S) := by
      unfold prodHaar
      refine MeasureTheory.measurePreserving_pi
        (fun _ : S => su2Haar) (fun _ : S => su2Haar)
        (f := fun s w => if dir s then V s * w⁻¹ else w * (V s)⁻¹) (fun s => ?_)
      cases hs : dir s with
      | true =>
        simp only [↓reduceIte]
        exact (measurePreserving_mul_left (V s)).comp measurePreserving_inv
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact measurePreserving_mul_right (V s)⁻¹
    change prodHaar S ((fun W => Φ (V, W)) ⁻¹' A) = prodHaar S A
    rw [← Measure.map_apply hmp_V.measurable hA, hmp_V.map_eq]
  simp_rw [hslice]
  rw [lintegral_const, measure_univ, mul_one]

/-- Helper: splitting `prodHaar L` along a measurable equivalence `L ≃ L₁ ⊕ L₂`
    into `(prodHaar L₁).prod (prodHaar L₂)`. -/
lemma measurePreserving_prodHaar_sumEquiv {L L₁ L₂ : Type*} [Fintype L] [Fintype L₁] [Fintype L₂]
    (e : L ≃ L₁ ⊕ L₂) :
    MeasurePreserving
      (fun p : (L₁ → SU2) × (L₂ → SU2) => fun l : L => Sum.elim p.1 p.2 (e l))
      ((prodHaar L₁).prod (prodHaar L₂)) (prodHaar L) := by
  let ψ : (L₁ → SU2) × (L₂ → SU2) → (L → SU2) := fun p l => Sum.elim p.1 p.2 (e l)
  have hmeas : Measurable ψ := by
    refine measurable_pi_lambda _ fun l => ?_
    cases h : e l with
    | inl l₁ =>
      simp only [ψ, h, Sum.elim_inl]
      exact (measurable_pi_apply l₁).comp measurable_fst
    | inr l₂ =>
      simp only [ψ, h, Sum.elim_inr]
      exact (measurable_pi_apply l₂).comp measurable_snd
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun t ht => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi ht)]
  have hpre : ψ ⁻¹' Set.univ.pi t =
      (Set.univ.pi (fun l₁ : L₁ => t (e.symm (Sum.inl l₁)))) ×ˢ
      (Set.univ.pi (fun l₂ : L₂ => t (e.symm (Sum.inr l₂)))) := by
    ext ⟨U₁, U₂⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, ψ]
    constructor
    · intro h
      refine ⟨fun l₁ => ?_, fun l₂ => ?_⟩
      · simpa [e.apply_symm_apply] using h (e.symm (Sum.inl l₁))
      · simpa [e.apply_symm_apply] using h (e.symm (Sum.inr l₂))
    · rintro ⟨h₁, h₂⟩ l
      cases hl : e l with
      | inl l₁ =>
        have hsym : e.symm (Sum.inl l₁) = l := by rw [← hl, e.symm_apply_apply]
        simpa [Sum.elim_inl, hsym] using h₁ l₁
      | inr l₂ =>
        have hsym : e.symm (Sum.inr l₂) = l := by rw [← hl, e.symm_apply_apply]
        simpa [Sum.elim_inr, hsym] using h₂ l₂
  rw [hpre, Measure.prod_prod]
  unfold prodHaar
  rw [Measure.pi_pi, Measure.pi_pi]
  have hprod_sum : (∏ l₁ : L₁, su2Haar (t (e.symm (Sum.inl l₁)))) *
      (∏ l₂ : L₂, su2Haar (t (e.symm (Sum.inr l₂)))) =
      ∏ s : L₁ ⊕ L₂, su2Haar (t (e.symm s)) := by
    rw [Fintype.prod_sum_type]
  rw [hprod_sum]
  exact Fintype.prod_equiv e.symm _ _ fun _ => rfl

end QuaternionAndHaarSplitting

-- ============================================================================
-- Section 3: Exact 4D `SU(2)` Torus Reflection Positivity & `OSHilbert`
-- ============================================================================

section ReflectionPositivityGeneral

/-- Elementary Cauchy–Schwarz lemma for any symmetric positive semidefinite quadratic
    functional: if `a + 2 * t * b + t ^ 2 * c ≥ 0` for all `t : ℝ`, then `b ^ 2 ≤ a * c`. -/
lemma quadratic_nonneg_imp_sq_le {a b c : ℝ}
    (h : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c) :
    b ^ 2 ≤ a * c := by
  have ha : 0 ≤ a := by simpa using h 0
  have hc : 0 ≤ c := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < -c := by linarith
    -- For large t, t^2 * c dominates
    set t : ℝ := (|a| + 2 * |b| + 1) / (-c) + 1
    have ht_pos : 0 < t := by positivity
    have ht_ge1 : 1 ≤ t := by dsimp only [t]; linarith [div_nonneg (by positivity : 0 ≤ |a| + 2 * |b| + 1) hpos.le]
    have htc : |a| + 2 * |b| + 1 ≤ t * (-c) := by
      have h1 : (|a| + 2 * |b| + 1) / (-c) ≤ t := by dsimp only [t]; linarith
      have h2 := (div_le_iff₀ hpos).mp h1
      linarith
    have htc2 : t * (|a| + 2 * |b| + 1) ≤ t ^ 2 * (-c) := by
      have := mul_le_mul_of_nonneg_left htc ht_pos.le
      linarith
    have hab : a + 2 * t * b ≤ t * (|a| + 2 * |b|) := by
      have ha1 : a ≤ |a| := le_abs_self a
      have ha2 : |a| ≤ t * |a| := le_mul_of_one_le_left (abs_nonneg a) ht_ge1
      have hb1 : 2 * t * b ≤ 2 * t * |b| :=
        mul_le_mul_of_nonneg_left (le_abs_self b) (by positivity)
      linarith
    have hneg := h t
    nlinarith
  by_cases hc0 : c = 0
  · subst hc0
    have hb0 : b = 0 := by
      by_contra hne
      have h1 := h (-(a + 1) / (2 * b))
      have h2 : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by field_simp [hne]
      rw [h2] at h1
      linarith
    simp [hb0]
  · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have h1 := h (-b / c)
    have h2 : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = a - b ^ 2 / c := by
      field_simp [hc0]; ring
    rw [h2] at h1
    have h3 : b ^ 2 / c ≤ a := by linarith
    exact (div_le_iff₀ hc_pos).mp h3

end ReflectionPositivityGeneral

-- ----------------------------------------------------------------------------
-- 3A. Site-Hyperplane Reflection Positivity on `Torus4D N`
-- ----------------------------------------------------------------------------

section SiteHyperplaneReflection

variable {N : ℕ} [NeZero (2 * N)]

/-- 1D site-hyperplane reflection fixing `k` and `k + N`: `j ↦ 2 * k - j`. -/
def siteReflect1D (N : ℕ) (k j : ZMod (2 * N)) : ZMod (2 * N) :=
  2 * k - j

omit [NeZero (2 * N)] in
lemma siteReflect1D_involutive (k : ZMod (2 * N)) :
    Function.Involutive (siteReflect1D N k) := by
  intro j; unfold siteReflect1D; ring

omit [NeZero (2 * N)] in
lemma siteReflect1D_k (k : ZMod (2 * N)) : siteReflect1D N k k = k := by
  unfold siteReflect1D; ring

omit [NeZero (2 * N)] in
lemma siteReflect1D_k_add_N (k : ZMod (2 * N)) :
    siteReflect1D N k (k + (N : ZMod (2 * N))) = k + (N : ZMod (2 * N)) := by
  unfold siteReflect1D
  have h2N : (2 * N : ZMod (2 * N)) = 0 := by
    exact_mod_cast ZMod.natCast_self (2 * N)
  linear_combination -h2N

lemma k_mem_halfPos (k : ZMod (2 * N)) : k ∈ halfPos N k := by
  simp only [halfPos, Finset.mem_image, Finset.mem_range]
  have hN : 0 < N := by
    have h := two_mul_pos_of_neZero (N := N)
    omega
  exact ⟨0, hN, by simp⟩

lemma k_add_N_mem_halfNeg (k : ZMod (2 * N)) :
    k + (N : ZMod (2 * N)) ∈ halfNeg N k := by
  simp only [halfNeg, Finset.mem_image, Finset.mem_range]
  have hN : 0 < N := by
    have h := two_mul_pos_of_neZero (N := N)
    omega
  refine ⟨N - 1, by omega, ?_⟩
  have h1 : ((N - 1 : ℕ) : ZMod (2 * N)) = (N : ZMod (2 * N)) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h2N : (2 * N : ZMod (2 * N)) = 0 := by
    exact_mod_cast ZMod.natCast_self (2 * N)
  rw [h1]
  linear_combination -h2N

omit [NeZero (2 * N)] in
lemma siteReflect1D_mem_halfNeg_strict (k j : ZMod (2 * N))
    (hpos : j ∈ halfPos N k) (hne : j ≠ k) :
    siteReflect1D N k j ∈ halfNeg N k ∧ siteReflect1D N k j ≠ k + (N : ZMod (2 * N)) := by
  simp only [halfPos, Finset.mem_image, Finset.mem_range] at hpos
  rcases hpos with ⟨i, hi, rfl⟩
  have hi_pos : 0 < i := by
    by_contra h0
    have hi0 : i = 0 := by omega
    subst hi0
    exact hne (by simp)
  constructor
  · simp only [halfNeg, Finset.mem_image, Finset.mem_range]
    refine ⟨i - 1, by omega, ?_⟩
    have h1 : ((i - 1 : ℕ) : ZMod (2 * N)) = (i : ZMod (2 * N)) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [h1]; unfold siteReflect1D; ring
  · intro heq
    unfold siteReflect1D at heq
    have hsum : ((i + N : ℕ) : ZMod (2 * N)) = 0 := by
      push_cast
      linear_combination -heq
    have hlt : i + N < 2 * N := by omega
    have hval : (((i + N : ℕ) : ZMod (2 * N))).val = 0 := by rw [hsum, ZMod.val_zero]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hval
    omega

lemma siteReflect1D_mem_halfPos_strict (k j : ZMod (2 * N))
    (hneg : j ∈ halfNeg N k) (hne : j ≠ k + (N : ZMod (2 * N))) :
    siteReflect1D N k j ∈ halfPos N k ∧ siteReflect1D N k j ≠ k := by
  simp only [halfNeg, Finset.mem_image, Finset.mem_range] at hneg
  rcases hneg with ⟨i, hi, rfl⟩
  have hi_lt : i + 1 < N := by
    by_contra hge
    have hiN : i = N - 1 := by omega
    subst hiN
    apply hne
    have h1 : ((N - 1 : ℕ) : ZMod (2 * N)) = (N : ZMod (2 * N)) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h2N : (2 * N : ZMod (2 * N)) = 0 := by
      exact_mod_cast ZMod.natCast_self (2 * N)
    rw [h1]
    linear_combination -h2N
  constructor
  · simp only [halfPos, Finset.mem_image, Finset.mem_range]
    refine ⟨i + 1, hi_lt, ?_⟩
    unfold siteReflect1D; push_cast; ring
  · intro heq
    unfold siteReflect1D at heq
    have hsum : ((i + 1 : ℕ) : ZMod (2 * N)) = 0 := by
      push_cast
      linear_combination heq
    have hlt : i + 1 < 2 * N := by omega
    have hval : (((i + 1 : ℕ) : ZMod (2 * N))).val = 0 := by rw [hsum, ZMod.val_zero]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hval
    omega

/-- Site-hyperplane reflection of a vertex `x : Torus4D N` along direction `α` at shift `k`. -/
def siteReflectVertex (α : Fin 4) (k : ZMod (2 * N)) (x : Torus4D N) : Torus4D N :=
  Function.update x α (siteReflect1D N k (x α))

/-- Link-index reflection associated to site-hyperplane reflection `(α, k)`:
    parallel links (`ρ ≠ α`) reflect via `siteReflectVertex`;
    perpendicular links (`ρ = α`) reflect via `torusReflect` (and invert orientation). -/
def siteReflectLink (α : Fin 4) (k : ZMod (2 * N)) (l : TorusLink N) : TorusLink N :=
  if l.2 = α then
    (Function.update l.1 α (torusReflect N k (l.1 α)), α)
  else
    (siteReflectVertex α k l.1, l.2)

omit [NeZero (2 * N)] in
lemma siteReflectLink_involutive (α : Fin 4) (k : ZMod (2 * N)) :
    Function.Involutive (siteReflectLink (N := N) α k) := by
  intro ⟨x, ρ⟩
  unfold siteReflectLink siteReflectVertex
  by_cases h : ρ = α
  · subst h
    simp only [↓reduceIte, Prod.mk.injEq, and_true]
    funext i
    by_cases hi : i = ρ
    · subst hi; simp only [Function.update_self]; exact torusReflect_involutive N k (x i)
    · simp [hi]
  · simp only [h, ↓reduceIte, Prod.mk.injEq, and_true]
    funext i
    by_cases hi : i = α
    · subst hi; simp only [Function.update_self]; exact siteReflect1D_involutive k (x i)
    · simp [hi]

/-- Site-hyperplane reflection on gauge configurations `U : TorusLink N → SU2`. -/
def siteReflectConfig (α : Fin 4) (k : ZMod (2 * N)) (U : TorusLink N → SU2) :
    TorusLink N → SU2 :=
  fun l => if l.2 = α then (U (siteReflectLink α k l))⁻¹ else U (siteReflectLink α k l)

omit [NeZero (2 * N)] in
lemma siteReflectConfig_involutive (α : Fin 4) (k : ZMod (2 * N)) :
    Function.Involutive (siteReflectConfig (N := N) α k) := by
  intro U
  funext ⟨x, ρ⟩
  unfold siteReflectConfig
  by_cases h : ρ = α
  · subst h
    have h2 : (siteReflectLink (N := N) ρ k (x, ρ)).2 = ρ := by
      simp [siteReflectLink]
    simp only [↓reduceIte, h2, inv_inv]
    rw [siteReflectLink_involutive]
  · have h2 : (siteReflectLink (N := N) α k (x, ρ)).2 = ρ := by
      simp [siteReflectLink, h]
    simp only [h, h2, ↓reduceIte]
    rw [siteReflectLink_involutive]

/-- Links lying inside the two reflection hyperplanes `x α ∈ {k, k + N}` (fixed by `siteReflectConfig`). -/
def isSitePlaneLink (α : Fin 4) (k : ZMod (2 * N)) (l : TorusLink N) : Bool :=
  decide (l.2 ≠ α ∧ (l.1 α = k ∨ l.1 α = k + (N : ZMod (2 * N))))

/-- Links strictly on the positive side of the site-hyperplane cut. -/
def isSitePosLink (α : Fin 4) (k : ZMod (2 * N)) (l : TorusLink N) : Bool :=
  decide ((l.2 = α ∧ l.1 α ∈ halfPos N k) ∨ (l.2 ≠ α ∧ l.1 α ∈ halfPos N k ∧ l.1 α ≠ k))

/-- Links strictly on the negative side of the site-hyperplane cut. -/
def isSiteNegLink (α : Fin 4) (k : ZMod (2 * N)) (l : TorusLink N) : Bool :=
  decide ((l.2 = α ∧ l.1 α ∈ halfNeg N k) ∨
    (l.2 ≠ α ∧ l.1 α ∈ halfNeg N k ∧ l.1 α ≠ k + (N : ZMod (2 * N))))

/-- Subtypes for the three disjoint link sets `L_0`, `L_+`, `L_-`. -/
abbrev SiteLink0 (N : ℕ) (α : Fin 4) (k : ZMod (2 * N)) :=
  { l : TorusLink N // isSitePlaneLink α k l = true }

abbrev SiteLinkPos (N : ℕ) (α : Fin 4) (k : ZMod (2 * N)) :=
  { l : TorusLink N // isSitePosLink α k l = true }

abbrev SiteLinkNeg (N : ℕ) (α : Fin 4) (k : ZMod (2 * N)) :=
  { l : TorusLink N // isSiteNegLink α k l = true }

lemma siteReflectLink_fixes_L0 (α : Fin 4) (k : ZMod (2 * N)) (l : TorusLink N)
    (h0 : isSitePlaneLink α k l = true) :
    siteReflectLink α k l = l := by
  simp only [isSitePlaneLink, decide_eq_true_eq] at h0
  rcases h0 with ⟨hne, hk | hkN⟩
  · unfold siteReflectLink siteReflectVertex
    simp only [hne, ↓reduceIte]
    ext1
    · funext i
      by_cases hi : i = α
      · subst hi; simp [hk, siteReflect1D_k]
      · simp [hi]
    · rfl
  · unfold siteReflectLink siteReflectVertex
    simp only [hne, ↓reduceIte]
    ext1
    · funext i
      by_cases hi : i = α
      · subst hi; simp [hkN, siteReflect1D_k_add_N]
      · simp [hi]
    · rfl

lemma siteReflectLink_pos_iff_neg (α : Fin 4) (k : ZMod (2 * N)) (l : TorusLink N) :
    isSitePosLink α k (siteReflectLink α k l) = isSiteNegLink α k l := by
  apply Bool.eq_iff_iff.mpr
  simp only [isSitePosLink, isSiteNegLink, decide_eq_true_eq]
  unfold siteReflectLink siteReflectVertex
  by_cases h : l.2 = α
  · simp only [h, ↓reduceIte, true_and, ne_eq, not_true_eq_false, false_and, or_false,
      Function.update_self]
    exact torusReflect_mem_halfPos_iff N k (l.1 α)
  · simp only [h, ↓reduceIte, false_and, ne_eq, not_false_eq_true, true_and, false_or,
      Function.update_self]
    constructor
    · rintro ⟨hpos, hne⟩
      have hback := siteReflect1D_mem_halfNeg_strict k _ hpos hne
      rwa [siteReflect1D_involutive] at hback
    · rintro ⟨hneg, hne⟩
      exact siteReflect1D_mem_halfPos_strict k _ hneg hne

lemma siteReflectLink_neg_iff_pos (α : Fin 4) (k : ZMod (2 * N)) (l : TorusLink N) :
    isSiteNegLink α k (siteReflectLink α k l) = isSitePosLink α k l := by
  have h := siteReflectLink_pos_iff_neg α k (siteReflectLink α k l)
  rw [siteReflectLink_involutive] at h
  exact h.symm

/-- Bijection between `SiteLinkPos` and `SiteLinkNeg` given by `siteReflectLink`. -/
def sitePosNegEquiv (α : Fin 4) (k : ZMod (2 * N)) :
    SiteLinkPos N α k ≃ SiteLinkNeg N α k where
  toFun l := ⟨siteReflectLink α k l.1, by rw [siteReflectLink_neg_iff_pos]; exact l.2⟩
  invFun l := ⟨siteReflectLink α k l.1, by rw [siteReflectLink_pos_iff_neg]; exact l.2⟩
  left_inv l := by ext1; exact siteReflectLink_involutive α k l.1
  right_inv l := by ext1; exact siteReflectLink_involutive α k l.1

/-- Disjoint partition equivalence `TorusLink N ≃ SiteLink0 ⊕ (SiteLinkPos ⊕ SiteLinkPos)`
    where the second `SiteLinkPos` copy parametrizes `SiteLinkNeg` via `sitePosNegEquiv`. -/
def siteLinkSplitEquiv (α : Fin 4) (k : ZMod (2 * N)) :
    TorusLink N ≃ SiteLink0 N α k ⊕ (SiteLinkPos N α k ⊕ SiteLinkPos N α k) where
  toFun l :=
    if h0 : isSitePlaneLink α k l = true then
      Sum.inl ⟨l, h0⟩
    else if hp : isSitePosLink α k l = true then
      Sum.inr (Sum.inl ⟨l, hp⟩)
    else
      Sum.inr (Sum.inr ⟨siteReflectLink α k l, by
        rw [siteReflectLink_pos_iff_neg]
        simp only [isSitePlaneLink, isSitePosLink, isSiteNegLink, decide_eq_true_eq] at h0 hp ⊢
        by_cases h : l.2 = α
        · left; refine ⟨h, ?_⟩
          rw [mem_halfNeg_iff_not_mem_halfPos]
          intro hpos; exact hp (Or.inl ⟨h, hpos⟩)
        · right; refine ⟨h, ?_, ?_⟩
          · rw [mem_halfNeg_iff_not_mem_halfPos]
            intro hpos
            by_cases hk : l.1 α = k
            · exact h0 ⟨h, Or.inl hk⟩
            · exact hp (Or.inr ⟨h, hpos, hk⟩)
          · intro hkN; exact h0 ⟨h, Or.inr hkN⟩⟩)
  invFun s :=
    match s with
    | Sum.inl l0 => l0.1
    | Sum.inr (Sum.inl lp) => lp.1
    | Sum.inr (Sum.inr lp) => siteReflectLink α k lp.1
  left_inv l := by
    dsimp only
    by_cases h0 : isSitePlaneLink α k l = true
    · simp [h0]
    · by_cases hp : isSitePosLink α k l = true
      · simp [h0, hp]
      · simp only [h0, hp, ↓reduceDIte]
        exact siteReflectLink_involutive α k l
  right_inv s := by
    rcases s with ⟨l, h0⟩ | (⟨l, hp⟩ | ⟨l, hp⟩)
    · simp [h0]
    · have hnot0 : isSitePlaneLink α k l ≠ true := by
        intro h
        simp only [isSitePlaneLink, decide_eq_true_eq] at h
        simp only [isSitePosLink, decide_eq_true_eq] at hp
        rcases h with ⟨hne, hk | hkN⟩
        · rcases hp with ⟨h1, _⟩ | ⟨_, _, h2⟩
          · exact hne h1
          · exact h2 hk
        · rcases hp with ⟨h1, _⟩ | ⟨_, hpos, _⟩
          · exact hne h1
          · have hneg : l.1 α ∈ halfNeg N k := hkN ▸ k_add_N_mem_halfNeg (N := N) k
            exact Finset.disjoint_left.mp (halfPos_disjoint_halfNeg N k) hpos hneg
      simp [hnot0, hp]
    · have hneg : isSiteNegLink α k (siteReflectLink α k l) = true := by
        rw [siteReflectLink_neg_iff_pos]; exact hp
      have hnot0 : isSitePlaneLink α k (siteReflectLink α k l) ≠ true := by
        intro h
        simp only [isSitePlaneLink, decide_eq_true_eq] at h
        simp only [isSiteNegLink, decide_eq_true_eq] at hneg
        rcases h with ⟨hne, hk | hkN⟩
        · rcases hneg with ⟨h1, _⟩ | ⟨_, hneg', _⟩
          · exact hne h1
          · have hpos : (siteReflectLink α k l).1 α ∈ halfPos N k := by
              rw [hk]; exact k_mem_halfPos (N := N) k
            exact Finset.disjoint_left.mp (halfPos_disjoint_halfNeg N k) hpos hneg'
        · rcases hneg with ⟨h1, _⟩ | ⟨_, _, h2⟩
          · exact hne h1
          · exact h2 hkN
      have hnotp : isSitePosLink α k (siteReflectLink α k l) ≠ true := by
        intro h
        simp only [isSitePosLink, decide_eq_true_eq] at h
        simp only [isSiteNegLink, decide_eq_true_eq] at hneg
        rcases h with ⟨h1, hpos⟩ | ⟨_, hpos, _⟩
        · rcases hneg with ⟨_, hneg'⟩ | ⟨hne, _, _⟩
          · exact Finset.disjoint_left.mp (halfPos_disjoint_halfNeg N k) hpos hneg'
          · exact hne h1
        · rcases hneg with ⟨_, hneg'⟩ | ⟨_, hneg', _⟩
          · exact Finset.disjoint_left.mp (halfPos_disjoint_halfNeg N k) hpos hneg'
          · exact Finset.disjoint_left.mp (halfPos_disjoint_halfNeg N k) hpos hneg'
      simp only [hnot0, hnotp]
      exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (siteReflectLink_involutive α k l))

/-- Reconstruct a full gauge configuration from `(U0, Up, Um)` where `Um` is already
    reflected onto `SiteLinkPos` (with `α`-links inverted on the negative half). -/
def siteAssemble (α : Fin 4) (k : ZMod (2 * N))
    (U0 : SiteLink0 N α k → SU2)
    (Up Um : SiteLinkPos N α k → SU2) : TorusLink N → SU2 :=
  fun l =>
    match siteLinkSplitEquiv α k l with
    | Sum.inl l0 => U0 l0
    | Sum.inr (Sum.inl lp) => Up lp
    | Sum.inr (Sum.inr lp) => if lp.1.2 = α then (Um lp)⁻¹ else Um lp

/-- Reflecting `siteAssemble α k U0 Up Um` simply swaps `Up` and `Um`! -/
lemma siteReflectConfig_siteAssemble (α : Fin 4) (k : ZMod (2 * N))
    (U0 : SiteLink0 N α k → SU2) (Up Um : SiteLinkPos N α k → SU2) :
    siteReflectConfig α k (siteAssemble α k U0 Up Um) = siteAssemble α k U0 Um Up := by
  funext l
  unfold siteReflectConfig siteAssemble
  cases hs : siteLinkSplitEquiv α k l with
  | inl l0 =>
    have hl : l = l0.1 := by
      have := congrArg (siteLinkSplitEquiv α k).symm hs
      rw [Equiv.symm_apply_apply] at this
      exact this
    have hfix : siteReflectLink α k l = l := siteReflectLink_fixes_L0 α k l (hl ▸ l0.2)
    have hne : l.2 ≠ α := by
      have h0 := hl ▸ l0.2
      simp only [isSitePlaneLink, decide_eq_true_eq] at h0
      exact h0.1
    simp [hne, hfix, hs]
  | inr s =>
    cases s with
    | inl lp =>
      have hl : l = lp.1 := by
        have := congrArg (siteLinkSplitEquiv α k).symm hs
        rw [Equiv.symm_apply_apply] at this
        exact this
      have hrefl : siteLinkSplitEquiv α k (siteReflectLink α k l) = Sum.inr (Sum.inr lp) := by
        rw [hl]
        exact (siteLinkSplitEquiv α k).apply_symm_apply (Sum.inr (Sum.inr lp))
      rw [hrefl, hl]
      by_cases h : lp.1.2 = α
      · simp [h]
      · simp [h]
    | inr lp =>
      have hl : l = siteReflectLink α k lp.1 := by
        have := congrArg (siteLinkSplitEquiv α k).symm hs
        rw [Equiv.symm_apply_apply] at this
        exact this
      have hrefl : siteLinkSplitEquiv α k (siteReflectLink α k l) = Sum.inr (Sum.inl lp) := by
        rw [hl, siteReflectLink_involutive]
        exact (siteLinkSplitEquiv α k).apply_symm_apply (Sum.inr (Sum.inl lp))
      have hdir : l.2 = lp.1.2 := by
        rw [hl]; unfold siteReflectLink; split_ifs with h
        · exact h.symm
        · rfl
      rw [hrefl, hdir]

/-- `siteAssemble` pushes `prodHaar L₀ × (prodHaar L₊ × prodHaar L₊)` forward to `prodHaar (TorusLink N)`. -/
lemma measurePreserving_siteAssemble (α : Fin 4) (k : ZMod (2 * N)) :
    MeasurePreserving
      (fun p : (SiteLink0 N α k → SU2) × ((SiteLinkPos N α k → SU2) × (SiteLinkPos N α k → SU2)) =>
        siteAssemble α k p.1 p.2.1 p.2.2)
      ((prodHaar (SiteLink0 N α k)).prod ((prodHaar (SiteLinkPos N α k)).prod (prodHaar (SiteLinkPos N α k))))
      (prodHaar (TorusLink N)) := by
  let invNeg : (SiteLinkPos N α k → SU2) → (SiteLinkPos N α k → SU2) :=
    fun U lp => if lp.1.2 = α then (U lp)⁻¹ else U lp
  have hmp_invNeg : MeasurePreserving invNeg (prodHaar (SiteLinkPos N α k)) (prodHaar (SiteLinkPos N α k)) := by
    unfold prodHaar invNeg
    refine MeasureTheory.measurePreserving_pi _ _
      (f := fun (lp : SiteLinkPos N α k) (u : SU2) => if lp.1.2 = α then u⁻¹ else u) fun lp => ?_
    by_cases h : lp.1.2 = α
    · simp only [h, ↓reduceIte]; exact measurePreserving_inv
    · simp only [h, ↓reduceIte]; exact MeasurePreserving.id su2Haar
  have hmp1 := measurePreserving_prodHaar_sumEquiv (siteLinkSplitEquiv (N := N) α k)
  have hmp2 := measurePreserving_prodHaar_sumEquiv (Equiv.refl (SiteLinkPos N α k ⊕ SiteLinkPos N α k))
  have hmp_mid : MeasurePreserving
      (fun p : (SiteLink0 N α k → SU2) × ((SiteLinkPos N α k → SU2) × (SiteLinkPos N α k → SU2)) =>
        (p.1, fun s : SiteLinkPos N α k ⊕ SiteLinkPos N α k => Sum.elim p.2.1 (invNeg p.2.2) s))
      ((prodHaar (SiteLink0 N α k)).prod ((prodHaar (SiteLinkPos N α k)).prod (prodHaar (SiteLinkPos N α k))))
      ((prodHaar (SiteLink0 N α k)).prod (prodHaar (SiteLinkPos N α k ⊕ SiteLinkPos N α k))) :=
    (MeasurePreserving.id _).prod (hmp2.comp ((MeasurePreserving.id _).prod hmp_invNeg))
  have hcomp := hmp1.comp hmp_mid
  convert hcomp using 1
  funext ⟨U0, Up, Um⟩
  funext l
  unfold siteAssemble invNeg
  cases hs : siteLinkSplitEquiv α k l with
  | inl l0 => simp [hs]
  | inr s => cases s <;> simp [hs]

/-- Exact action of `siteReflectConfig` on plaquette holonomies!
    For `α ∈ {μ, ν}`, the reflected holonomy is conjugate to the inverse of the
    holonomy at `(update x α (torusReflect N k (x α)), (μ, ν))`;
    for `α ∉ {μ, ν}`, it equals the holonomy at `(siteReflectVertex α k x, (μ, ν))`. -/
lemma torusPlaqHolonomy_siteReflectConfig_classFun (α : Fin 4) (k : ZMod (2 * N))
    (f : SU2 → ℝ) (hinv : ∀ u, f u⁻¹ = f u) (hconj : ∀ g u, f (g * u * g⁻¹) = f u)
    (U : TorusLink N → SU2) (p : TorusPlaq N) :
    f (torusPlaqHolonomy (siteReflectConfig α k U) p) =
      if p.2.1.1 = α ∨ p.2.1.2 = α then
        f (torusPlaqHolonomy U (Function.update p.1 α (torusReflect N k (p.1 α)), p.2))
      else
        f (torusPlaqHolonomy U (siteReflectVertex α k p.1, p.2)) := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
  dsimp only
  have hμ_ne_ν : μ ≠ ν := ne_of_lt hμν
  have hconj' : ∀ g u, f (g⁻¹ * u * g) = f u := fun g u => by simpa using hconj g⁻¹ u
  by_cases hμα : μ = α
  · subst hμα
    simp only [true_or, ↓reduceIte]
    set x' : Torus4D N := Function.update x μ (torusReflect N k (x μ))
    have hstep_x' : torusStep x' μ = siteReflectVertex μ k x := by
      funext i
      unfold torusStep torusShift siteReflectVertex x'
      by_cases hi : i = μ
      · subst hi
        simp only [Function.update_self]
        unfold torusReflect siteReflect1D; ring
      · simp [hi]
    have hrefl_step_x : siteReflectVertex μ k (torusStep x μ) = x' := by
      funext i
      unfold torusStep torusShift siteReflectVertex x'
      by_cases hi : i = μ
      · subst hi
        simp only [Function.update_self]
        unfold torusReflect siteReflect1D; ring
      · simp [hi]
    have hstep_ν_comm : Function.update (torusStep x ν) μ (torusReflect N k (torusStep x ν μ)) =
        torusStep x' ν := by
      funext i
      unfold torusStep torusShift x'
      by_cases hiμ : i = μ
      · subst hiμ
        simp [hμ_ne_ν]
      · by_cases hiν : i = ν
        · subst hiν; simp [hiμ]
        · simp [hiμ, hiν]
    have h1 : siteReflectConfig μ k U (x, μ) = (U (x', μ))⁻¹ := by
      simp [siteReflectConfig, siteReflectLink, x']
    have h2 : siteReflectConfig μ k U (torusStep x μ, ν) = U (x', ν) := by
      simp [siteReflectConfig, siteReflectLink, hμ_ne_ν.symm, hrefl_step_x]
    have h3 : (siteReflectConfig μ k U (torusStep x ν, μ))⁻¹ = U (torusStep x' ν, μ) := by
      simp [siteReflectConfig, siteReflectLink, hstep_ν_comm]
    have h4 : (siteReflectConfig μ k U (x, ν))⁻¹ = (U (torusStep x' μ, ν))⁻¹ := by
      simp [siteReflectConfig, siteReflectLink, hμ_ne_ν.symm, hstep_x']
    unfold torusPlaqHolonomy
    dsimp only
    rw [h1, h2, h3, h4]
    have halg : (U (x', μ))⁻¹ * U (x', ν) * U (torusStep x' ν, μ) * (U (torusStep x' μ, ν))⁻¹ =
        (U (x', μ))⁻¹ * (U (x', μ) * U (torusStep x' μ, ν) * (U (torusStep x' ν, μ))⁻¹ * (U (x', ν))⁻¹)⁻¹ * U (x', μ) := by
      group
    rw [halg, hconj', hinv]
  · by_cases hνα : ν = α
    · subst hνα
      simp only [hμα, or_true, ↓reduceIte]
      set x' : Torus4D N := Function.update x ν (torusReflect N k (x ν))
      have hstep_x' : torusStep x' ν = siteReflectVertex ν k x := by
        funext i
        unfold torusStep torusShift siteReflectVertex x'
        by_cases hi : i = ν
        · subst hi
          simp only [Function.update_self]
          unfold torusReflect siteReflect1D; ring
        · simp [hi]
      have hrefl_step_x : siteReflectVertex ν k (torusStep x ν) = x' := by
        funext i
        unfold torusStep torusShift siteReflectVertex x'
        by_cases hi : i = ν
        · subst hi
          simp only [Function.update_self]
          unfold torusReflect siteReflect1D; ring
        · simp [hi]
      have hstep_μ_comm : Function.update (torusStep x μ) ν (torusReflect N k (torusStep x μ ν)) =
          torusStep x' μ := by
        funext i
        unfold torusStep torusShift x'
        by_cases hiν : i = ν
        · subst hiν
          simp [hμ_ne_ν.symm]
        · by_cases hiμ : i = μ
          · subst hiμ; simp [hiν]
          · simp [hiμ, hiν]
      have h1 : siteReflectConfig ν k U (x, μ) = U (torusStep x' ν, μ) := by
        simp [siteReflectConfig, siteReflectLink, hμα, hstep_x']
      have h2 : siteReflectConfig ν k U (torusStep x μ, ν) = (U (torusStep x' μ, ν))⁻¹ := by
        simp [siteReflectConfig, siteReflectLink, hstep_μ_comm]
      have h3 : (siteReflectConfig ν k U (torusStep x ν, μ))⁻¹ = (U (x', μ))⁻¹ := by
        simp [siteReflectConfig, siteReflectLink, hμα, hrefl_step_x]
      have h4 : (siteReflectConfig ν k U (x, ν))⁻¹ = U (x', ν) := by
        simp [siteReflectConfig, siteReflectLink, x']
      unfold torusPlaqHolonomy
      dsimp only
      rw [h1, h2, h3, h4]
      have halg : U (torusStep x' ν, μ) * (U (torusStep x' μ, ν))⁻¹ * (U (x', μ))⁻¹ * U (x', ν) =
          (U (x', ν))⁻¹ * (U (x', μ) * U (torusStep x' μ, ν) * (U (torusStep x' ν, μ))⁻¹ * (U (x', ν))⁻¹)⁻¹ * U (x', ν) := by
        group
      rw [halg, hconj', hinv]
    · simp only [hμα, hνα, or_self, ↓reduceIte]
      have hstep_μ : siteReflectVertex α k (torusStep x μ) = torusStep (siteReflectVertex α k x) μ := by
        funext i
        unfold siteReflectVertex torusStep torusShift
        by_cases hiα : i = α
        · subst hiα; simp [Ne.symm hμα]
        · by_cases hiμ : i = μ
          · subst hiμ; simp [hiα]
          · simp [hiα, hiμ]
      have hstep_ν : siteReflectVertex α k (torusStep x ν) = torusStep (siteReflectVertex α k x) ν := by
        funext i
        unfold siteReflectVertex torusStep torusShift
        by_cases hiα : i = α
        · subst hiα; simp [Ne.symm hνα]
        · by_cases hiν : i = ν
          · subst hiν; simp [hiα]
          · simp [hiα, hiν]
      unfold torusPlaqHolonomy
      dsimp only
      simp [siteReflectConfig, siteReflectLink, hμα, hνα, hstep_μ, hstep_ν]

/-- Partition of `TorusPlaq N` under site-hyperplane reflection `(α, k)`:
    - `P_0`: plaquettes lying inside the reflection hyperplanes `x α ∈ {k, k + N}` (`α ∉ {μ, ν}`).
    - `P_+`: plaquettes strictly on the positive side (touching only `L_+ ∪ L_0`).
    - `P_-`: plaquettes strictly on the negative side (touching only `L_- ∪ L_0`). -/
def isSitePlanePlaq (α : Fin 4) (k : ZMod (2 * N)) (p : TorusPlaq N) : Bool :=
  decide (p.2.1.1 ≠ α ∧ p.2.1.2 ≠ α ∧ (p.1 α = k ∨ p.1 α = k + (N : ZMod (2 * N))))

def isSitePosPlaq (α : Fin 4) (k : ZMod (2 * N)) (p : TorusPlaq N) : Bool :=
  decide (((p.2.1.1 = α ∨ p.2.1.2 = α) ∧ p.1 α ∈ halfPos N k) ∨
    (p.2.1.1 ≠ α ∧ p.2.1.2 ≠ α ∧ p.1 α ∈ halfPos N k ∧ p.1 α ≠ k))

def isSiteNegPlaq (α : Fin 4) (k : ZMod (2 * N)) (p : TorusPlaq N) : Bool :=
  decide (((p.2.1.1 = α ∨ p.2.1.2 = α) ∧ p.1 α ∈ halfNeg N k) ∨
    (p.2.1.1 ≠ α ∧ p.2.1.2 ≠ α ∧ p.1 α ∈ halfNeg N k ∧ p.1 α ≠ k + (N : ZMod (2 * N))))

def siteReflectPlaq (α : Fin 4) (k : ZMod (2 * N)) (p : TorusPlaq N) : TorusPlaq N :=
  if p.2.1.1 = α ∨ p.2.1.2 = α then
    (Function.update p.1 α (torusReflect N k (p.1 α)), p.2)
  else
    (siteReflectVertex α k p.1, p.2)

omit [NeZero (2 * N)] in
lemma siteReflectPlaq_involutive (α : Fin 4) (k : ZMod (2 * N)) :
    Function.Involutive (siteReflectPlaq (N := N) α k) := by
  intro ⟨x, o⟩
  unfold siteReflectPlaq siteReflectVertex
  split_ifs with h
  · simp only [Prod.mk.injEq, and_true]
    funext i
    by_cases hi : i = α
    · subst hi; simp only [Function.update_self]; exact torusReflect_involutive N k (x i)
    · simp [hi]
  · simp only [Prod.mk.injEq, and_true]
    funext i
    by_cases hi : i = α
    · subst hi; simp only [Function.update_self]; exact siteReflect1D_involutive k (x i)
    · simp [hi]

lemma siteReflectPlaq_pos_iff_neg (α : Fin 4) (k : ZMod (2 * N)) (p : TorusPlaq N) :
    isSitePosPlaq α k (siteReflectPlaq α k p) = isSiteNegPlaq α k p := by
  apply Bool.eq_iff_iff.mpr
  simp only [isSitePosPlaq, isSiteNegPlaq, decide_eq_true_eq]
  unfold siteReflectPlaq siteReflectVertex
  by_cases h : p.2.1.1 = α ∨ p.2.1.2 = α
  · simp only [h, ↓reduceIte, true_and, Function.update_self]
    have hnot : ¬(p.2.1.1 ≠ α ∧ p.2.1.2 ≠ α) := by tauto
    have hiff := torusReflect_mem_halfPos_iff N k (p.1 α)
    tauto
  · simp only [h, ↓reduceIte, false_and, false_or, Function.update_self]
    have hne : p.2.1.1 ≠ α ∧ p.2.1.2 ≠ α := by tauto
    simp only [hne.1, hne.2, ne_eq, not_false_eq_true, true_and]
    constructor
    · rintro ⟨hpos, hnek⟩
      have hback := siteReflect1D_mem_halfNeg_strict k _ hpos hnek
      rwa [siteReflect1D_involutive] at hback
    · rintro ⟨hneg, hnekN⟩
      exact siteReflect1D_mem_halfPos_strict k _ hneg hnekN

lemma siteReflectPlaq_neg_iff_pos (α : Fin 4) (k : ZMod (2 * N)) (p : TorusPlaq N) :
    isSiteNegPlaq α k (siteReflectPlaq α k p) = isSitePosPlaq α k p := by
  have h := siteReflectPlaq_pos_iff_neg α k (siteReflectPlaq α k p)
  rw [siteReflectPlaq_involutive] at h
  exact h.symm

/-- Every link of a plaquette in `P_0` lies in `L_0`, so `torusPlaqHolonomy` on `P_0`
    depends only on `U0`. -/
lemma torusPlaqHolonomy_siteAssemble_P0 (α : Fin 4) (k : ZMod (2 * N))
    (p : TorusPlaq N) (hp0 : isSitePlanePlaq α k p = true)
    (U0 : SiteLink0 N α k → SU2) (Up Um Up' Um' : SiteLinkPos N α k → SU2) :
    torusPlaqHolonomy (siteAssemble α k U0 Up Um) p =
      torusPlaqHolonomy (siteAssemble α k U0 Up' Um') p := by
  simp only [isSitePlanePlaq, decide_eq_true_eq] at hp0
  rcases hp0 with ⟨h1, h2, hα⟩
  have hlink : ∀ l : TorusLink N, isSitePlaneLink α k l = true →
      siteAssemble α k U0 Up Um l = siteAssemble α k U0 Up' Um' l := by
    intro l hl0
    unfold siteAssemble
    have hsp : siteLinkSplitEquiv α k l = Sum.inl ⟨l, hl0⟩ := by
      simp [siteLinkSplitEquiv, hl0]
    rw [hsp]
  unfold torusPlaqHolonomy
  dsimp only
  rw [hlink (p.1, p.2.1.1) (by simp [isSitePlaneLink, h1, hα]),
      hlink (torusStep p.1 p.2.1.1, p.2.1.2) (by simp [isSitePlaneLink, h2, torusStep, torusShift, Ne.symm h1, hα]),
      hlink (torusStep p.1 p.2.1.2, p.2.1.1) (by simp [isSitePlaneLink, h1, torusStep, torusShift, Ne.symm h2, hα]),
      hlink (p.1, p.2.1.2) (by simp [isSitePlaneLink, h2, hα])]

/-- Every link of a plaquette in `P_+` lies in `L_+ ∪ L_0`, so `torusPlaqHolonomy` on `P_+`
    is independent of `Um`! -/
lemma torusPlaqHolonomy_siteAssemble_Ppos (α : Fin 4) (k : ZMod (2 * N))
    (p : TorusPlaq N) (hpp : isSitePosPlaq α k p = true)
    (U0 : SiteLink0 N α k → SU2) (Up Um Um' : SiteLinkPos N α k → SU2) :
    torusPlaqHolonomy (siteAssemble α k U0 Up Um) p =
      torusPlaqHolonomy (siteAssemble α k U0 Up Um') p := by
  have hlink : ∀ l : TorusLink N,
      (isSitePlaneLink α k l = true ∨ isSitePosLink α k l = true) →
      siteAssemble α k U0 Up Um l = siteAssemble α k U0 Up Um' l := by
    intro l hl
    unfold siteAssemble
    by_cases h0 : isSitePlaneLink α k l = true
    · have hsp : siteLinkSplitEquiv α k l = Sum.inl ⟨l, h0⟩ := by simp [siteLinkSplitEquiv, h0]
      rw [hsp]
    · have hp : isSitePosLink α k l = true := hl.resolve_left h0
      have hsp : siteLinkSplitEquiv α k l = Sum.inr (Sum.inl ⟨l, hp⟩) := by
        simp [siteLinkSplitEquiv, h0, hp]
      rw [hsp]
  have hstep_in : ∀ j : ZMod (2 * N), j ∈ halfPos N k →
      j + 1 ∈ halfPos N k ∨ j + 1 = k + (N : ZMod (2 * N)) := by
    intro j hj
    simp only [halfPos, Finset.mem_image, Finset.mem_range] at hj ⊢
    rcases hj with ⟨i, hi, rfl⟩
    by_cases hi1 : i + 1 < N
    · left; exact ⟨i + 1, hi1, by push_cast; ring⟩
    · right
      have hiN : i + 1 = N := by omega
      have : ((i + 1 : ℕ) : ZMod (2 * N)) = (N : ZMod (2 * N)) := by rw [hiN]
      push_cast at this
      linear_combination this
  have hperp : ∀ y : Torus4D N, ∀ ρ : Fin 4, ρ ≠ α →
      (y α ∈ halfPos N k ∨ y α = k + (N : ZMod (2 * N))) →
      isSitePlaneLink α k (y, ρ) = true ∨ isSitePosLink α k (y, ρ) = true := by
    intro y ρ hne hy
    rcases hy with hpos | hkN
    · by_cases hk : y α = k
      · left; simp [isSitePlaneLink, hne, hk]
      · right; simp [isSitePosLink, hne, hpos, hk]
    · left; simp [isSitePlaneLink, hne, hkN]
  simp only [isSitePosPlaq, decide_eq_true_eq] at hpp
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
  have hμ_ne_ν : μ ≠ ν := ne_of_lt hμν
  unfold torusPlaqHolonomy
  dsimp only at hpp ⊢
  rcases hpp with ⟨hμα | hνα, hpos⟩ | ⟨hμne, hνne, hpos, _⟩
  · subst hμα
    congr 1; congr 1; congr 1
    · exact hlink _ (Or.inr (by simp [isSitePosLink, hpos]))
    · exact hlink _ (hperp _ ν hμ_ne_ν.symm (by
        simpa [torusStep, torusShift] using hstep_in (x μ) hpos))
    · congr 1; exact hlink _ (Or.inr (by simp [isSitePosLink, torusStep, torusShift, hμ_ne_ν, hpos]))
    · congr 1; exact hlink _ (hperp _ ν hμ_ne_ν.symm (Or.inl hpos))
  · subst hνα
    congr 1; congr 1; congr 1
    · exact hlink _ (hperp _ μ hμ_ne_ν (Or.inl hpos))
    · exact hlink _ (Or.inr (by simp [isSitePosLink, torusStep, torusShift, hμ_ne_ν.symm, hpos]))
    · congr 1; exact hlink _ (hperp _ μ hμ_ne_ν (by
        simpa [torusStep, torusShift] using hstep_in (x ν) hpos))
    · congr 1; exact hlink _ (Or.inr (by simp [isSitePosLink, hpos]))
  · congr 1; congr 1; congr 1
    · exact hlink _ (hperp _ μ hμne (Or.inl hpos))
    · exact hlink _ (hperp _ ν hνne (Or.inl (by simpa [torusStep, torusShift, Ne.symm hμne] using hpos)))
    · congr 1; exact hlink _ (hperp _ μ hμne (Or.inl (by simpa [torusStep, torusShift, Ne.symm hνne] using hpos)))
    · congr 1; exact hlink _ (hperp _ ν hνne (Or.inl hpos))

/-- Exact factorization of `torusWilsonWeight` across a site-hyperplane cut `(α, k)`:
    `W(U0, Up, Um) = W₀(U0) * W₊(U0, Up) * W₊(U0, Um)`. -/
lemma torusWilsonWeight_siteAssemble_factor (α : Fin 4) (k : ZMod (2 * N)) (β : ℝ)
    (U0 : SiteLink0 N α k → SU2) (Up Um : SiteLinkPos N α k → SU2) :
    torusWilsonWeight N β (siteAssemble α k U0 Up Um) =
      Real.exp (-β * ∑ p ∈ Finset.univ.filter (fun p => isSitePlanePlaq α k p = true),
        (1 - SU2.halfTr (torusPlaqHolonomy (siteAssemble α k U0 (fun _ => 1) (fun _ => 1)) p))) *
      Real.exp (-β * ∑ p ∈ Finset.univ.filter (fun p => isSitePosPlaq α k p = true),
        (1 - SU2.halfTr (torusPlaqHolonomy (siteAssemble α k U0 Up (fun _ => 1)) p))) *
      Real.exp (-β * ∑ p ∈ Finset.univ.filter (fun p => isSitePosPlaq α k p = true),
        (1 - SU2.halfTr (torusPlaqHolonomy (siteAssemble α k U0 Um (fun _ => 1)) p))) := by
  let P0 := Finset.univ.filter (fun p : TorusPlaq N => isSitePlanePlaq α k p = true)
  let Pp := Finset.univ.filter (fun p : TorusPlaq N => isSitePosPlaq α k p = true)
  let Pm := Finset.univ.filter (fun p : TorusPlaq N => isSiteNegPlaq α k p = true)
  have hdisj0p : Disjoint P0 Pp := by
    rw [Finset.disjoint_left]
    intro p hp0 hpp
    simp only [P0, Pp, Finset.mem_filter, Finset.mem_univ, true_and,
      isSitePlanePlaq, isSitePosPlaq, decide_eq_true_eq] at hp0 hpp
    rcases hp0 with ⟨h1, h2, hk | hkN⟩
    · rcases hpp with ⟨h12, _⟩ | ⟨_, _, _, hnek⟩
      · tauto
      · exact hnek hk
    · rcases hpp with ⟨h12, _⟩ | ⟨_, _, hpos, _⟩
      · tauto
      · have hneg : p.1 α ∈ halfNeg N k := hkN ▸ k_add_N_mem_halfNeg (N := N) k
        exact Finset.disjoint_left.mp (halfPos_disjoint_halfNeg N k) hpos hneg
  have hdisj0m : Disjoint P0 Pm := by
    rw [Finset.disjoint_left]
    intro p hp0 hpm
    simp only [P0, Pm, Finset.mem_filter, Finset.mem_univ, true_and,
      isSitePlanePlaq, isSiteNegPlaq, decide_eq_true_eq] at hp0 hpm
    rcases hp0 with ⟨h1, h2, hk | hkN⟩
    · rcases hpm with ⟨h12, _⟩ | ⟨_, _, hneg, _⟩
      · tauto
      · have hpos : p.1 α ∈ halfPos N k := hk ▸ k_mem_halfPos (N := N) k
        exact Finset.disjoint_left.mp (halfPos_disjoint_halfNeg N k) hpos hneg
    · rcases hpm with ⟨h12, _⟩ | ⟨_, _, _, hnekN⟩
      · tauto
      · exact hnekN hkN
  have hdisjpm : Disjoint Pp Pm := by
    rw [Finset.disjoint_left]
    intro p hpp hpm
    simp only [Pp, Pm, Finset.mem_filter, Finset.mem_univ, true_and,
      isSitePosPlaq, isSiteNegPlaq, decide_eq_true_eq] at hpp hpm
    rcases hpp with ⟨_, hpos⟩ | ⟨_, _, hpos, _⟩ <;>
      rcases hpm with ⟨_, hneg⟩ | ⟨_, _, hneg, _⟩ <;>
      exact Finset.disjoint_left.mp (halfPos_disjoint_halfNeg N k) hpos hneg
  have hunion : P0 ∪ (Pp ∪ Pm) = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, P0, Pp, Pm, Finset.mem_filter, true_and,
      isSitePlanePlaq, isSitePosPlaq, isSiteNegPlaq, decide_eq_true_eq]
    by_cases h : p.2.1.1 = α ∨ p.2.1.2 = α
    · by_cases hpos : p.1 α ∈ halfPos N k
      · right; left; left; exact ⟨h, hpos⟩
      · right; right; left; exact ⟨h, (mem_halfNeg_iff_not_mem_halfPos N k _).mpr hpos⟩
    · have hne : p.2.1.1 ≠ α ∧ p.2.1.2 ≠ α := by tauto
      by_cases hk : p.1 α = k
      · left; exact ⟨hne.1, hne.2, Or.inl hk⟩
      · by_cases hkN : p.1 α = k + (N : ZMod (2 * N))
        · left; exact ⟨hne.1, hne.2, Or.inr hkN⟩
        · by_cases hpos : p.1 α ∈ halfPos N k
          · right; left; right; exact ⟨hne.1, hne.2, hpos, hk⟩
          · right; right; right
            exact ⟨hne.1, hne.2, (mem_halfNeg_iff_not_mem_halfPos N k _).mpr hpos, hkN⟩
  have hS0 : ∑ p ∈ P0, (1 - SU2.halfTr (torusPlaqHolonomy (siteAssemble α k U0 Up Um) p)) =
      ∑ p ∈ P0, (1 - SU2.halfTr (torusPlaqHolonomy (siteAssemble α k U0 (fun _ => 1) (fun _ => 1)) p)) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [P0, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [torusPlaqHolonomy_siteAssemble_P0 α k p hp U0 Up Um (fun _ => 1) (fun _ => 1)]
  have hSp : ∑ p ∈ Pp, (1 - SU2.halfTr (torusPlaqHolonomy (siteAssemble α k U0 Up Um) p)) =
      ∑ p ∈ Pp, (1 - SU2.halfTr (torusPlaqHolonomy (siteAssemble α k U0 Up (fun _ => 1)) p)) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Pp, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [torusPlaqHolonomy_siteAssemble_Ppos α k p hp U0 Up Um (fun _ => 1)]
  have hSm : ∑ p ∈ Pm, (1 - SU2.halfTr (torusPlaqHolonomy (siteAssemble α k U0 Up Um) p)) =
      ∑ p ∈ Pp, (1 - SU2.halfTr (torusPlaqHolonomy (siteAssemble α k U0 Um (fun _ => 1)) p)) := by
    refine Finset.sum_bij (fun p _ => siteReflectPlaq α k p) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Pm, Pp, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [siteReflectPlaq_pos_iff_neg]; exact hp
    · intro p₁ _ p₂ _ heq
      exact (siteReflectPlaq_involutive α k).injective heq
    · intro p hp
      refine ⟨siteReflectPlaq α k p, ?_, siteReflectPlaq_involutive α k p⟩
      simp only [Pm, Pp, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [siteReflectPlaq_neg_iff_pos]; exact hp
    · intro p hp
      have hrefl := torusPlaqHolonomy_siteReflectConfig_classFun α k SU2.halfTr
        SU2.halfTr_inv SU2.halfTr_conj_group (siteAssemble α k U0 Up Um) p
      rw [siteReflectConfig_siteAssemble] at hrefl
      have hsp_eq : (if p.2.1.1 = α ∨ p.2.1.2 = α then
            SU2.halfTr (torusPlaqHolonomy (siteAssemble α k U0 Up Um)
              (Function.update p.1 α (torusReflect N k (p.1 α)), p.2))
          else
            SU2.halfTr (torusPlaqHolonomy (siteAssemble α k U0 Up Um)
              (siteReflectVertex α k p.1, p.2))) =
          SU2.halfTr (torusPlaqHolonomy (siteAssemble α k U0 Up Um) (siteReflectPlaq α k p)) := by
        unfold siteReflectPlaq; split_ifs <;> rfl
      -- Apply hrefl to `siteReflectPlaq α k p` instead
      have hrefl2 := torusPlaqHolonomy_siteReflectConfig_classFun α k SU2.halfTr
        SU2.halfTr_inv SU2.halfTr_conj_group (siteAssemble α k U0 Up Um) (siteReflectPlaq α k p)
      rw [siteReflectConfig_siteAssemble] at hrefl2
      have hsp2 : (if (siteReflectPlaq α k p).2.1.1 = α ∨ (siteReflectPlaq α k p).2.1.2 = α then
            SU2.halfTr (torusPlaqHolonomy (siteAssemble α k U0 Up Um)
              (Function.update (siteReflectPlaq α k p).1 α (torusReflect N k ((siteReflectPlaq α k p).1 α)),
                (siteReflectPlaq α k p).2))
          else
            SU2.halfTr (torusPlaqHolonomy (siteAssemble α k U0 Up Um)
              (siteReflectVertex α k (siteReflectPlaq α k p).1, (siteReflectPlaq α k p).2))) =
          SU2.halfTr (torusPlaqHolonomy (siteAssemble α k U0 Up Um) p) := by
        have : siteReflectPlaq α k (siteReflectPlaq α k p) = p := siteReflectPlaq_involutive α k p
        conv_rhs => rw [← this]
        unfold siteReflectPlaq; split_ifs <;> rfl
      rw [hsp2] at hrefl2
      simp only [Pm, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hpp_r : isSitePosPlaq α k (siteReflectPlaq α k p) = true := by
        rw [siteReflectPlaq_pos_iff_neg]; exact hp
      rw [← hrefl2, torusPlaqHolonomy_siteAssemble_Ppos α k (siteReflectPlaq α k p) hpp_r U0 Um Up (fun _ => 1)]
  unfold torusWilsonWeight
  conv_lhs => rw [← hunion]
  rw [Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj0p, hdisj0m⟩),
      Finset.sum_union hdisjpm, hS0, hSp, hSm]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  dsimp only [P0, Pp]
  ring

/-- **Site-Hyperplane Reflection Positivity on `Torus4D N`:**
    for every direction `α : Fin 4`, every shift `k : ZMod (2 * N)`, every `β : ℝ`,
    and every bounded measurable observable `F` depending only on `L_+ ∪ L_0`,
    `0 ≤ torusWilsonExpect N β (fun U => F U * F (siteReflectConfig α k U))`. -/
theorem torus_site_reflection_positive (N : ℕ) [NeZero (2 * N)] (β : ℝ)
    (α : Fin 4) (k : ZMod (2 * N))
    (F : (TorusLink N → SU2) → ℝ)
    (hF_meas : Measurable F)
    (hF_bdd : ∃ M : ℝ, ∀ U, |F U| ≤ M)
    (hF_dep : ∀ U0 Up Um Um',
      F (siteAssemble α k U0 Up Um) = F (siteAssemble α k U0 Up Um')) :
    0 ≤ torusWilsonExpect N β (fun U => F U * F (siteReflectConfig α k U)) := by
  unfold torusWilsonExpect
  refine div_nonneg ?_ (torusWilsonZ_pos N β).le
  let hmp := measurePreserving_siteAssemble (N := N) α k
  let W0 : (SiteLink0 N α k → SU2) → ℝ := fun U0 =>
    Real.exp (-β * ∑ p ∈ Finset.univ.filter (fun p => isSitePlanePlaq α k p = true),
      (1 - SU2.halfTr (torusPlaqHolonomy (siteAssemble α k U0 (fun _ => 1) (fun _ => 1)) p)))
  let Wp : (SiteLink0 N α k → SU2) → (SiteLinkPos N α k → SU2) → ℝ := fun U0 Up =>
    Real.exp (-β * ∑ p ∈ Finset.univ.filter (fun p => isSitePosPlaq α k p = true),
      (1 - SU2.halfTr (torusPlaqHolonomy (siteAssemble α k U0 Up (fun _ => 1)) p)))
  let Fp : (SiteLink0 N α k → SU2) → (SiteLinkPos N α k → SU2) → ℝ := fun U0 Up =>
    F (siteAssemble α k U0 Up (fun _ => 1))
  have hmeas_refl : Measurable (siteReflectConfig (N := N) α k) := by
    refine measurable_pi_lambda _ fun l => ?_
    unfold siteReflectConfig
    by_cases h : l.2 = α
    · simp only [h, ↓reduceIte]; exact continuous_inv.measurable.comp (measurable_pi_apply _)
    · simp only [h, ↓reduceIte]; exact measurable_pi_apply _
  have hmeas_int : Measurable (fun U => F U * F (siteReflectConfig α k U) * torusWilsonWeight N β U) :=
    (hF_meas.mul (hF_meas.comp hmeas_refl)).mul (measurable_torusWilsonWeight N β)
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas_int.aestronglyMeasurable]
  have hint_prod : Integrable
      (fun p : (SiteLink0 N α k → SU2) × ((SiteLinkPos N α k → SU2) × (SiteLinkPos N α k → SU2)) =>
        F (siteAssemble α k p.1 p.2.1 p.2.2) *
        F (siteReflectConfig α k (siteAssemble α k p.1 p.2.1 p.2.2)) *
        torusWilsonWeight N β (siteAssemble α k p.1 p.2.1 p.2.2))
      ((prodHaar (SiteLink0 N α k)).prod ((prodHaar (SiteLinkPos N α k)).prod (prodHaar (SiteLinkPos N α k)))) := by
    rcases hF_bdd with ⟨M, hM⟩
    set M' := max M 0
    have hM' : ∀ U, |F U| ≤ M' := fun U => (hM U).trans (le_max_left _ _)
    refine Integrable.of_bound (hmeas_int.comp hmp.measurable).aestronglyMeasurable
      (M' * M' * Real.exp (2 * |β| * (Fintype.card (TorusPlaq N) : ℝ)))
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (torusWilsonWeight_pos N β _)]
    exact mul_le_mul (mul_le_mul (hM' _) (hM' _) (abs_nonneg _) (le_max_right _ _))
      (torusWilsonWeight_upper_bound_global N β _) (torusWilsonWeight_pos N β _).le
      (mul_nonneg (le_max_right _ _) (le_max_right _ _))
  rw [integral_prod _ hint_prod]
  refine integral_nonneg fun U0 => ?_
  have hrew : (fun q : (SiteLinkPos N α k → SU2) × (SiteLinkPos N α k → SU2) =>
      F (siteAssemble α k U0 q.1 q.2) *
      F (siteReflectConfig α k (siteAssemble α k U0 q.1 q.2)) *
      torusWilsonWeight N β (siteAssemble α k U0 q.1 q.2)) =
      fun q => W0 U0 * ((Fp U0 q.1 * Wp U0 q.1) * (Fp U0 q.2 * Wp U0 q.2)) := by
    funext ⟨Up, Um⟩
    rw [siteReflectConfig_siteAssemble, torusWilsonWeight_siteAssemble_factor,
        hF_dep U0 Up Um (fun _ => 1), hF_dep U0 Um Up (fun _ => 1)]
    dsimp only [W0, Wp, Fp]
    ring
  rw [hrew, integral_const_mul]
  rw [integral_prod_mul (f := fun x => Fp U0 x * Wp U0 x) (g := fun y => Fp U0 y * Wp U0 y)]
  exact mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _)

/-- **Site-Hyperplane Reflection Cauchy–Schwarz on `Torus4D N`:**
    for bounded measurable `F, G` depending only on `L_+ ∪ L_0`,
    `⟨F * θG⟩² ≤ ⟨F * θF⟩ * ⟨G * θG⟩`. -/
theorem torus_site_reflection_cs (N : ℕ) [NeZero (2 * N)] (β : ℝ)
    (α : Fin 4) (k : ZMod (2 * N))
    (F G : (TorusLink N → SU2) → ℝ)
    (hF_meas : Measurable F) (hF_bdd : ∃ M : ℝ, ∀ U, |F U| ≤ M)
    (hF_dep : ∀ U0 Up Um Um', F (siteAssemble α k U0 Up Um) = F (siteAssemble α k U0 Up Um'))
    (hG_meas : Measurable G) (hG_bdd : ∃ M : ℝ, ∀ U, |G U| ≤ M)
    (hG_dep : ∀ U0 Up Um Um', G (siteAssemble α k U0 Up Um) = G (siteAssemble α k U0 Up Um')) :
    torusWilsonExpect N β (fun U => F U * G (siteReflectConfig α k U)) ^ 2 ≤
      torusWilsonExpect N β (fun U => F U * F (siteReflectConfig α k U)) *
        torusWilsonExpect N β (fun U => G U * G (siteReflectConfig α k U)) := by
  have hmeas_refl : Measurable (siteReflectConfig (N := N) α k) := by
    refine measurable_pi_lambda _ fun l => ?_
    unfold siteReflectConfig
    by_cases h : l.2 = α
    · simp only [h, ↓reduceIte]; exact continuous_inv.measurable.comp (measurable_pi_apply _)
    · simp only [h, ↓reduceIte]; exact measurable_pi_apply _
  have hint_pair : ∀ A B : (TorusLink N → SU2) → ℝ,
      Measurable A → (∃ M, ∀ U, |A U| ≤ M) → Measurable B → (∃ M, ∀ U, |B U| ≤ M) →
      Integrable (fun U => A U * B (siteReflectConfig α k U) * torusWilsonWeight N β U)
        (prodHaar (TorusLink N)) := by
    intro A B hAm ⟨MA, hMA⟩ hBm ⟨MB, hMB⟩
    set MA' := max MA 0
    set MB' := max MB 0
    refine Integrable.of_bound
      ((hAm.mul (hBm.comp hmeas_refl)).mul (measurable_torusWilsonWeight N β)).aestronglyMeasurable
      (MA' * MB' * Real.exp (2 * |β| * (Fintype.card (TorusPlaq N) : ℝ)))
      (Filter.Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (torusWilsonWeight_pos N β U)]
    exact mul_le_mul (mul_le_mul ((hMA U).trans (le_max_left _ _)) ((hMB _).trans (le_max_left _ _))
        (abs_nonneg _) (le_max_right _ _))
      (torusWilsonWeight_upper_bound_global N β U) (torusWilsonWeight_pos N β U).le
      (mul_nonneg (le_max_right _ _) (le_max_right _ _))
  -- Symmetry: `⟨G * θF⟩ = ⟨F * θG⟩` because `siteReflectConfig` preserves `prodHaar` and `torusWilsonWeight`
  have hmp_refl : MeasurePreserving (siteReflectConfig (N := N) α k)
      (prodHaar (TorusLink N)) (prodHaar (TorusLink N)) := by
    have h1 := measurePreserving_siteAssemble (N := N) α k
    have hswap : MeasurePreserving
        (fun p : (SiteLink0 N α k → SU2) × ((SiteLinkPos N α k → SU2) × (SiteLinkPos N α k → SU2)) =>
          (p.1, (p.2.2, p.2.1)))
        ((prodHaar (SiteLink0 N α k)).prod ((prodHaar (SiteLinkPos N α k)).prod (prodHaar (SiteLinkPos N α k))))
        ((prodHaar (SiteLink0 N α k)).prod ((prodHaar (SiteLinkPos N α k)).prod (prodHaar (SiteLinkPos N α k)))) :=
      (MeasurePreserving.id _).prod Measure.measurePreserving_swap
    refine ⟨hmeas_refl, ?_⟩
    rw [← h1.map_eq, Measure.map_map hmeas_refl h1.measurable]
    have hcomp : siteReflectConfig α k ∘
        (fun p : (SiteLink0 N α k → SU2) × ((SiteLinkPos N α k → SU2) × (SiteLinkPos N α k → SU2)) =>
          siteAssemble α k p.1 p.2.1 p.2.2) =
        (fun p : (SiteLink0 N α k → SU2) × ((SiteLinkPos N α k → SU2) × (SiteLinkPos N α k → SU2)) =>
          siteAssemble α k p.1 p.2.1 p.2.2) ∘ (fun p => (p.1, (p.2.2, p.2.1))) := by
      funext ⟨U0, Up, Um⟩
      exact siteReflectConfig_siteAssemble α k U0 Up Um
    rw [hcomp, ← Measure.map_map h1.measurable hswap.measurable, hswap.map_eq, h1.map_eq]
  have hW_refl : ∀ U, torusWilsonWeight N β (siteReflectConfig α k U) = torusWilsonWeight N β U := by
    intro U
    let p := (siteLinkSplitEquiv α k)
    -- Use `siteAssemble` surjectivity via `U = siteAssemble α k U0 Up Um`
    let U0 : SiteLink0 N α k → SU2 := fun l => U l.1
    let Up : SiteLinkPos N α k → SU2 := fun l => U l.1
    let Um : SiteLinkPos N α k → SU2 := fun l =>
      if l.1.2 = α then (U (siteReflectLink α k l.1))⁻¹ else U (siteReflectLink α k l.1)
    have hU : U = siteAssemble α k U0 Up Um := by
      funext l
      unfold siteAssemble
      cases hs : siteLinkSplitEquiv α k l with
      | inl l0 =>
        have hl : l = l0.1 := by
          have := congrArg (siteLinkSplitEquiv α k).symm hs
          rw [Equiv.symm_apply_apply] at this; exact this
        simp [U0, hl]
      | inr s =>
        cases s with
        | inl lp =>
          have hl : l = lp.1 := by
            have := congrArg (siteLinkSplitEquiv α k).symm hs
            rw [Equiv.symm_apply_apply] at this; exact this
          simp [Up, hl]
        | inr lp =>
          have hl : l = siteReflectLink α k lp.1 := by
            have := congrArg (siteLinkSplitEquiv α k).symm hs
            rw [Equiv.symm_apply_apply] at this; exact this
          dsimp only [Um]
          by_cases h : lp.1.2 = α
          · simp [h, hl]
          · simp [h, hl]
    rw [hU, siteReflectConfig_siteAssemble, torusWilsonWeight_siteAssemble_factor,
        torusWilsonWeight_siteAssemble_factor]
    ring
  have hsymm : torusWilsonExpect N β (fun U => G U * F (siteReflectConfig α k U)) =
      torusWilsonExpect N β (fun U => F U * G (siteReflectConfig α k U)) := by
    unfold torusWilsonExpect
    congr 1
    have hmeas_g : Measurable (fun U => G U * F (siteReflectConfig α k U) * torusWilsonWeight N β U) :=
      (hG_meas.mul (hF_meas.comp hmeas_refl)).mul (measurable_torusWilsonWeight N β)
    conv_lhs => rw [← hmp_refl.map_eq]
    rw [integral_map hmp_refl.measurable.aemeasurable hmeas_g.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    rw [siteReflectConfig_involutive, hW_refl]
    ring
  refine quadratic_nonneg_imp_sq_le fun t => ?_
  let H : (TorusLink N → SU2) → ℝ := fun U => F U + t * G U
  have hH_meas : Measurable H := hF_meas.add (measurable_const.mul hG_meas)
  have hH_bdd : ∃ M : ℝ, ∀ U, |H U| ≤ M := by
    rcases hF_bdd with ⟨MF, hMF⟩
    rcases hG_bdd with ⟨MG, hMG⟩
    refine ⟨MF + |t| * MG, fun U => ?_⟩
    exact (abs_add_le _ _).trans (add_le_add (hMF U) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hMG U) (abs_nonneg t)))
  have hH_dep : ∀ U0 Up Um Um', H (siteAssemble α k U0 Up Um) = H (siteAssemble α k U0 Up Um') := by
    intro U0 Up Um Um'
    dsimp only [H]
    rw [hF_dep U0 Up Um Um', hG_dep U0 Up Um Um']
  have hpos := torus_site_reflection_positive N β α k H hH_meas hH_bdd hH_dep
  have hexpand : torusWilsonExpect N β (fun U => H U * H (siteReflectConfig α k U)) =
      torusWilsonExpect N β (fun U => F U * F (siteReflectConfig α k U)) +
      2 * t * torusWilsonExpect N β (fun U => F U * G (siteReflectConfig α k U)) +
      t ^ 2 * torusWilsonExpect N β (fun U => G U * G (siteReflectConfig α k U)) := by
    rw [← hsymm]
    unfold torusWilsonExpect
    have hZ_ne : torusWilsonZ N β ≠ 0 := ne_of_gt (torusWilsonZ_pos N β)
    have hrew : (fun U => H U * H (siteReflectConfig α k U) * torusWilsonWeight N β U) =
        fun U =>
          (F U * F (siteReflectConfig α k U) * torusWilsonWeight N β U) +
          (t * (F U * G (siteReflectConfig α k U) * torusWilsonWeight N β U)) +
          (t * (G U * F (siteReflectConfig α k U) * torusWilsonWeight N β U)) +
          (t ^ 2 * (G U * G (siteReflectConfig α k U) * torusWilsonWeight N β U)) := by
      funext U; dsimp only [H]; ring
    have hiFF := hint_pair F F hF_meas hF_bdd hF_meas hF_bdd
    have hiFG := hint_pair F G hF_meas hF_bdd hG_meas hG_bdd
    have hiGF := hint_pair G F hG_meas hG_bdd hF_meas hF_bdd
    have hiGG := hint_pair G G hG_meas hG_bdd hG_meas hG_bdd
    have hadd_all :
        (∫ U, (F U * F (siteReflectConfig α k U) * torusWilsonWeight N β U +
              t * (F U * G (siteReflectConfig α k U) * torusWilsonWeight N β U) +
              t * (G U * F (siteReflectConfig α k U) * torusWilsonWeight N β U) +
              t ^ 2 * (G U * G (siteReflectConfig α k U) * torusWilsonWeight N β U))
          ∂prodHaar (TorusLink N)) =
        (∫ U, F U * F (siteReflectConfig α k U) * torusWilsonWeight N β U ∂prodHaar (TorusLink N)) +
        t * (∫ U, F U * G (siteReflectConfig α k U) * torusWilsonWeight N β U ∂prodHaar (TorusLink N)) +
        t * (∫ U, G U * F (siteReflectConfig α k U) * torusWilsonWeight N β U ∂prodHaar (TorusLink N)) +
        t ^ 2 * (∫ U, G U * G (siteReflectConfig α k U) * torusWilsonWeight N β U ∂prodHaar (TorusLink N)) := by
      have h1 := integral_add ((hiFF.add (hiFG.const_mul t)).add (hiGF.const_mul t)) (hiGG.const_mul (t ^ 2))
      have h2 := integral_add (hiFF.add (hiFG.const_mul t)) (hiGF.const_mul t)
      have h3 := integral_add hiFF (hiFG.const_mul t)
      dsimp only [Pi.add_apply] at h1 h2 h3
      rw [h1, h2, h3, integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hrew, hadd_all]
    have hFG_eq_GF : ∫ U, F U * G (siteReflectConfig α k U) * torusWilsonWeight N β U ∂prodHaar (TorusLink N) =
        ∫ U, G U * F (siteReflectConfig α k U) * torusWilsonWeight N β U ∂prodHaar (TorusLink N) := by
      have h := congrArg (· * torusWilsonZ N β) hsymm
      unfold torusWilsonExpect at h
      field_simp [hZ_ne] at h
      linarith
    rw [hFG_eq_GF]
    field_simp [hZ_ne]
    ring
  linarith

end SiteHyperplaneReflection

-- ----------------------------------------------------------------------------
-- 3B. Link-Bisecting Reflection Positivity & `OSHilbert` Instantiation
-- ----------------------------------------------------------------------------

section LinkBisectingReflection

variable {N : ℕ} [NeZero (2 * N)]

/-- Link-bisecting vertex reflection along direction `α` at shift `k`:
    swaps `halfPos N k` and `halfNeg N k` via `torusReflect N k`. -/
def linkReflectVertex (α : Fin 4) (k : ZMod (2 * N)) (x : Torus4D N) : Torus4D N :=
  Function.update x α (torusReflect N k (x α))

omit [NeZero (2 * N)] in
lemma linkReflectVertex_involutive (α : Fin 4) (k : ZMod (2 * N)) :
    Function.Involutive (linkReflectVertex (N := N) α k) := by
  intro x; funext i; unfold linkReflectVertex
  by_cases hi : i = α
  · subst hi; simp only [Function.update_self]; exact torusReflect_involutive N k (x i)
  · simp [hi]

/-- Crossing links: `α`-links connecting `halfPos` and `halfNeg` (at `x α = k - 1` or `x α = k + N - 1`). -/
def isCrossingLink (α : Fin 4) (k : ZMod (2 * N)) (l : TorusLink N) : Bool :=
  decide (l.2 = α ∧ (l.1 α = k - 1 ∨ l.1 α = k + (N : ZMod (2 * N)) - 1))

/-- Positive-half non-crossing links: both endpoints lie in `halfPos N k`. -/
def isLinkPosLink (α : Fin 4) (k : ZMod (2 * N)) (l : TorusLink N) : Bool :=
  decide ((l.2 ≠ α ∧ l.1 α ∈ halfPos N k) ∨
    (l.2 = α ∧ l.1 α ∈ halfPos N k ∧ l.1 α ≠ k + (N : ZMod (2 * N)) - 1))

/-- Negative-half non-crossing links: both endpoints lie in `halfNeg N k`. -/
def isLinkNegLink (α : Fin 4) (k : ZMod (2 * N)) (l : TorusLink N) : Bool :=
  decide ((l.2 ≠ α ∧ l.1 α ∈ halfNeg N k) ∨
    (l.2 = α ∧ l.1 α ∈ halfNeg N k ∧ l.1 α ≠ k - 1))

abbrev CrossLink (N : ℕ) (α : Fin 4) (k : ZMod (2 * N)) :=
  { l : TorusLink N // isCrossingLink α k l = true }

abbrev LinkHalfPos (N : ℕ) (α : Fin 4) (k : ZMod (2 * N)) :=
  { l : TorusLink N // isLinkPosLink α k l = true }

/-- Half-space configuration space `Ω_{α, k} = (LinkHalfPos → SU2) × (CrossLink → SU2)`
    for Osterwalder–Seiler link-bisecting reflection positivity. -/
abbrev HalfSpaceConfig (N : ℕ) (α : Fin 4) (k : ZMod (2 * N)) :=
  (LinkHalfPos N α k → SU2) × (CrossLink N α k → SU2)

/-- Product Haar probability measure on `HalfSpaceConfig N α k`. -/
noncomputable def halfSpaceHaar (N : ℕ) [NeZero (2 * N)] (α : Fin 4) (k : ZMod (2 * N)) :
    Measure (HalfSpaceConfig N α k) :=
  (prodHaar (LinkHalfPos N α k)).prod (prodHaar (CrossLink N α k))

instance isProbabilityMeasure_halfSpaceHaar (N : ℕ) [NeZero (2 * N)] (α : Fin 4) (k : ZMod (2 * N)) :
    IsProbabilityMeasure (halfSpaceHaar N α k) := by
  unfold halfSpaceHaar; infer_instance

/-- Link-bisecting link reflection:
    - for `ρ ≠ α`: `(x, ρ) ↦ (linkReflectVertex α k x, ρ)`
    - for `ρ = α` and crossing: fixed (`l ↦ l`)
    - for `ρ = α` and non-crossing: `(x, α) ↦ (update x α (2 * k - 2 - x α), α)`. -/
def linkReflectLink (α : Fin 4) (k : ZMod (2 * N)) (l : TorusLink N) : TorusLink N :=
  if l.2 ≠ α then
    (linkReflectVertex α k l.1, l.2)
  else if isCrossingLink α k l then
    l
  else
    (Function.update l.1 α (2 * k - 2 - l.1 α), α)

omit [NeZero (2 * N)] in
lemma linkReflectLink_involutive (α : Fin 4) (k : ZMod (2 * N)) :
    Function.Involutive (linkReflectLink (N := N) α k) := by
  intro ⟨x, ρ⟩
  by_cases h : ρ ≠ α
  · have h1 : linkReflectLink (N := N) α k (x, ρ) = (linkReflectVertex α k x, ρ) := by
      unfold linkReflectLink; simp [h]
    rw [h1]
    unfold linkReflectLink
    simp [h]
    exact linkReflectVertex_involutive α k x
  · push Not at h
    subst h
    by_cases hc : isCrossingLink ρ k (x, ρ) = true
    · have h1 : linkReflectLink (N := N) ρ k (x, ρ) = (x, ρ) := by
        unfold linkReflectLink; simp [hc]
      rw [h1, h1]
    · have h1 : linkReflectLink (N := N) ρ k (x, ρ) = (Function.update x ρ (2 * k - 2 - x ρ), ρ) := by
        unfold linkReflectLink; simp [hc]
      have hc' : isCrossingLink ρ k (Function.update x ρ (2 * k - 2 - x ρ), ρ) ≠ true := by
        intro hbad
        simp only [isCrossingLink, decide_eq_true_eq, Function.update_self] at hc hbad
        rcases hbad with ⟨_, h1' | h2'⟩
        · apply hc; refine ⟨trivial, Or.inl ?_⟩; linear_combination -h1'
        · apply hc; refine ⟨trivial, Or.inr ?_⟩
          have h2N : (2 * N : ZMod (2 * N)) = 0 := by exact_mod_cast ZMod.natCast_self (2 * N)
          linear_combination -h2' - h2N
      rw [h1]
      unfold linkReflectLink
      simp [hc']

/-- Link-bisecting reflection on gauge configurations `U : TorusLink N → SU2`. -/
def linkReflectConfig (α : Fin 4) (k : ZMod (2 * N)) (U : TorusLink N → SU2) :
    TorusLink N → SU2 :=
  fun l => if l.2 = α then (U (linkReflectLink α k l))⁻¹ else U (linkReflectLink α k l)

omit [NeZero (2 * N)] in
lemma linkReflectConfig_involutive (α : Fin 4) (k : ZMod (2 * N)) :
    Function.Involutive (linkReflectConfig (N := N) α k) := by
  intro U
  funext ⟨x, ρ⟩
  unfold linkReflectConfig
  by_cases h : ρ = α
  · subst h
    have h2 : (linkReflectLink (N := N) ρ k (x, ρ)).2 = ρ := by
      unfold linkReflectLink; split_ifs <;> rfl
    simp only [↓reduceIte, h2, inv_inv]
    rw [linkReflectLink_involutive]
  · have h2 : (linkReflectLink (N := N) α k (x, ρ)).2 = ρ := by
      unfold linkReflectLink; simp [h]
    simp only [h, h2, ↓reduceIte]
    rw [linkReflectLink_involutive]

lemma k_sub_one_mem_halfNeg (k : ZMod (2 * N)) : k - 1 ∈ halfNeg N k := by
  simp only [halfNeg, Finset.mem_image, Finset.mem_range]
  have hN : 0 < N := by have := two_mul_pos_of_neZero (N := N); omega
  exact ⟨0, hN, by simp⟩

lemma k_add_N_sub_one_mem_halfPos (k : ZMod (2 * N)) :
    k + (N : ZMod (2 * N)) - 1 ∈ halfPos N k := by
  simp only [halfPos, Finset.mem_image, Finset.mem_range]
  have hN : 0 < N := by have := two_mul_pos_of_neZero (N := N); omega
  refine ⟨N - 1, by omega, ?_⟩
  have h1 : ((N - 1 : ℕ) : ZMod (2 * N)) = (N : ZMod (2 * N)) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [h1]; ring

lemma linkReflect_alpha_pos_iff_neg (k j : ZMod (2 * N)) :
    (2 * k - 2 - j ∈ halfPos N k ∧ 2 * k - 2 - j ≠ k + (N : ZMod (2 * N)) - 1) ↔
      (j ∈ halfNeg N k ∧ j ≠ k - 1) := by
  constructor
  · rintro ⟨hpos, hne⟩
    simp only [halfPos, Finset.mem_image, Finset.mem_range] at hpos
    rcases hpos with ⟨i, hi, heq⟩
    have hi_lt : i + 1 < N := by
      by_contra hge
      have hiN : i = N - 1 := by omega
      subst hiN
      apply hne
      rw [← heq]
      have h1 : ((N - 1 : ℕ) : ZMod (2 * N)) = (N : ZMod (2 * N)) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [h1]; ring
    have hj : j = k - 1 - ((i + 1 : ℕ) : ZMod (2 * N)) := by
      push_cast; linear_combination heq
    constructor
    · simp only [halfNeg, Finset.mem_image, Finset.mem_range]
      exact ⟨i + 1, hi_lt, hj.symm⟩
    · intro hjeq
      rw [hjeq] at hj
      have hsum : ((i + 1 : ℕ) : ZMod (2 * N)) = 0 := by linear_combination hj
      have hlt : i + 1 < 2 * N := by omega
      have hval : (((i + 1 : ℕ) : ZMod (2 * N))).val = 0 := by rw [hsum, ZMod.val_zero]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hval
      omega
  · rintro ⟨hneg, hne⟩
    simp only [halfNeg, Finset.mem_image, Finset.mem_range] at hneg
    rcases hneg with ⟨i, hi, rfl⟩
    have hi_pos : 0 < i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      subst hi0
      exact hne (by simp)
    have heq : 2 * k - 2 - (k - 1 - (i : ZMod (2 * N))) = k + ((i - 1 : ℕ) : ZMod (2 * N)) := by
      have h1 : ((i - 1 : ℕ) : ZMod (2 * N)) = (i : ZMod (2 * N)) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [h1]; ring
    rw [heq]
    constructor
    · simp only [halfPos, Finset.mem_image, Finset.mem_range]
      exact ⟨i - 1, by omega, rfl⟩
    · intro hbad
      have h1 : ((i - 1 : ℕ) : ZMod (2 * N)) = (i : ZMod (2 * N)) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [h1] at hbad
      have hdiff : ((N - i : ℕ) : ZMod (2 * N)) = 0 := by
        rw [Nat.cast_sub (by omega)]
        linear_combination -hbad
      have hlt : N - i < 2 * N := by omega
      have hval : (((N - i : ℕ) : ZMod (2 * N))).val = 0 := by rw [hdiff, ZMod.val_zero]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hval
      omega

lemma linkReflectLink_pos_iff_neg (α : Fin 4) (k : ZMod (2 * N)) (l : TorusLink N) :
    isLinkPosLink α k (linkReflectLink α k l) = isLinkNegLink α k l := by
  apply Bool.eq_iff_iff.mpr
  simp only [isLinkPosLink, isLinkNegLink, decide_eq_true_eq]
  unfold linkReflectLink linkReflectVertex
  by_cases h : l.2 ≠ α
  · simp only [h, ↓reduceIte, not_false_eq_true, true_and, ne_eq, false_and, or_false,
      Function.update_self]
    exact torusReflect_mem_halfPos_iff N k (l.1 α)
  · push Not at h
    by_cases hc : isCrossingLink α k l = true
    · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, hc, false_and, true_and, false_or]
      simp only [isCrossingLink, decide_eq_true_eq] at hc
      rcases hc with ⟨_, h1 | h2⟩
      · have hnotpos : l.1 α ∉ halfPos N k := by
          rw [← mem_halfNeg_iff_not_mem_halfPos, h1]; exact k_sub_one_mem_halfNeg k
        exact iff_of_false (fun hbad => hnotpos hbad.1) (fun hbad => hbad.2 h1)
      · have hnotneg : l.1 α ∉ halfNeg N k := by
          rw [mem_halfNeg_iff_not_mem_halfPos, not_not, h2]; exact k_add_N_sub_one_mem_halfPos k
        exact iff_of_false (fun hbad => hbad.2 h2) (fun hbad => hnotneg hbad.1)
    · have hcf : isCrossingLink α k l = false := Bool.eq_false_iff.mpr hc
      simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, hcf, Bool.false_eq_true,
        false_and, true_and, false_or, Function.update_self]
      exact linkReflect_alpha_pos_iff_neg k (l.1 α)

lemma linkReflectLink_neg_iff_pos (α : Fin 4) (k : ZMod (2 * N)) (l : TorusLink N) :
    isLinkNegLink α k (linkReflectLink α k l) = isLinkPosLink α k l := by
  have h := linkReflectLink_pos_iff_neg α k (linkReflectLink α k l)
  rw [linkReflectLink_involutive] at h
  exact h.symm

/-- Disjoint partition equivalence `TorusLink N ≃ CrossLink ⊕ (LinkHalfPos ⊕ LinkHalfPos)`. -/
def linkSplitEquiv (α : Fin 4) (k : ZMod (2 * N)) :
    TorusLink N ≃ CrossLink N α k ⊕ (LinkHalfPos N α k ⊕ LinkHalfPos N α k) where
  toFun l :=
    if hc : isCrossingLink α k l = true then
      Sum.inl ⟨l, hc⟩
    else if hp : isLinkPosLink α k l = true then
      Sum.inr (Sum.inl ⟨l, hp⟩)
    else
      Sum.inr (Sum.inr ⟨linkReflectLink α k l, by
        rw [linkReflectLink_pos_iff_neg]
        simp only [isCrossingLink, isLinkPosLink, isLinkNegLink, decide_eq_true_eq] at hc hp ⊢
        by_cases h : l.2 ≠ α
        · left; refine ⟨h, ?_⟩
          rw [mem_halfNeg_iff_not_mem_halfPos]
          intro hpos; exact hp (Or.inl ⟨h, hpos⟩)
        · push Not at h
          right; refine ⟨h, ?_, ?_⟩
          · rw [mem_halfNeg_iff_not_mem_halfPos]
            intro hpos
            by_cases hkN : l.1 α = k + (N : ZMod (2 * N)) - 1
            · exact hc ⟨h, Or.inr hkN⟩
            · exact hp (Or.inr ⟨h, hpos, hkN⟩)
          · intro hk1; exact hc ⟨h, Or.inl hk1⟩⟩)
  invFun s :=
    match s with
    | Sum.inl lc => lc.1
    | Sum.inr (Sum.inl lp) => lp.1
    | Sum.inr (Sum.inr lp) => linkReflectLink α k lp.1
  left_inv l := by
    dsimp only
    by_cases hc : isCrossingLink α k l = true
    · simp [hc]
    · by_cases hp : isLinkPosLink α k l = true
      · simp [hc, hp]
      · simp only [hc, hp, ↓reduceDIte]
        exact linkReflectLink_involutive α k l
  right_inv s := by
    rcases s with ⟨l, hc⟩ | (⟨l, hp⟩ | ⟨l, hp⟩)
    · simp [hc]
    · have hnotc : isCrossingLink α k l ≠ true := by
        intro h
        simp only [isCrossingLink, decide_eq_true_eq] at h
        simp only [isLinkPosLink, decide_eq_true_eq] at hp
        rcases h with ⟨h1, h2 | h3⟩
        · rcases hp with ⟨hne, _⟩ | ⟨_, hpos, _⟩
          · exact hne h1
          · have hneg : l.1 α ∈ halfNeg N k := h2 ▸ k_sub_one_mem_halfNeg (N := N) k
            exact Finset.disjoint_left.mp (halfPos_disjoint_halfNeg N k) hpos hneg
        · rcases hp with ⟨hne, _⟩ | ⟨_, _, hneN⟩
          · exact hne h1
          · exact hneN h3
      simp [hnotc, hp]
    · have hneg : isLinkNegLink α k (linkReflectLink α k l) = true := by
        rw [linkReflectLink_neg_iff_pos]; exact hp
      have hnotc : isCrossingLink α k (linkReflectLink α k l) ≠ true := by
        intro h
        simp only [isCrossingLink, decide_eq_true_eq] at h
        simp only [isLinkNegLink, decide_eq_true_eq] at hneg
        rcases h with ⟨h1, h2 | h3⟩
        · rcases hneg with ⟨hne, _⟩ | ⟨_, _, hne1⟩
          · exact hne h1
          · exact hne1 h2
        · rcases hneg with ⟨hne, _⟩ | ⟨_, hneg', _⟩
          · exact hne h1
          · have hpos : (linkReflectLink α k l).1 α ∈ halfPos N k :=
              h3 ▸ k_add_N_sub_one_mem_halfPos (N := N) k
            exact Finset.disjoint_left.mp (halfPos_disjoint_halfNeg N k) hpos hneg'
      have hnotp : isLinkPosLink α k (linkReflectLink α k l) ≠ true := by
        intro h
        simp only [isLinkPosLink, decide_eq_true_eq] at h
        simp only [isLinkNegLink, decide_eq_true_eq] at hneg
        rcases h with ⟨_, hpos⟩ | ⟨_, hpos, _⟩ <;>
          rcases hneg with ⟨_, hneg'⟩ | ⟨_, hneg', _⟩ <;>
          exact Finset.disjoint_left.mp (halfPos_disjoint_halfNeg N k) hpos hneg'
      simp only [hnotc, hnotp]
      exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (linkReflectLink_involutive α k l))

/-- Direction convention for half-link splitting of crossing links:
    `true` if `l.1 α = k + N - 1` (crossing from `halfPos` to `halfNeg`, so `U_e = V_e * W_e⁻¹`),
    `false` if `l.1 α = k - 1` (crossing from `halfNeg` to `halfPos`, so `U_e = W_e * V_e⁻¹`). -/
def crossDir (α : Fin 4) (k : ZMod (2 * N)) (lc : CrossLink N α k) : Bool :=
  decide (lc.1.1 α = k + (N : ZMod (2 * N)) - 1)

/-- Assemble a full gauge configuration on `TorusLink N` from two half-space configurations
    `ωp = (Up, V)` and `ωm = (Um, W)` in `HalfSpaceConfig N α k`. -/
def linkAssemble (α : Fin 4) (k : ZMod (2 * N))
    (ωp ωm : HalfSpaceConfig N α k) : TorusLink N → SU2 :=
  fun l =>
    match linkSplitEquiv α k l with
    | Sum.inl lc =>
      if crossDir α k lc then ωp.2 lc * (ωm.2 lc)⁻¹ else ωm.2 lc * (ωp.2 lc)⁻¹
    | Sum.inr (Sum.inl lp) => ωp.1 lp
    | Sum.inr (Sum.inr lp) => if lp.1.2 = α then (ωm.1 lp)⁻¹ else ωm.1 lp

/-- Reflecting `linkAssemble α k ωp ωm` simply swaps `ωp` and `ωm`! -/
lemma linkReflectConfig_linkAssemble (α : Fin 4) (k : ZMod (2 * N))
    (ωp ωm : HalfSpaceConfig N α k) :
    linkReflectConfig α k (linkAssemble α k ωp ωm) = linkAssemble α k ωm ωp := by
  funext l
  unfold linkReflectConfig linkAssemble
  cases hs : linkSplitEquiv α k l with
  | inl lc =>
    have hl : l = lc.1 := by
      have := congrArg (linkSplitEquiv α k).symm hs
      rw [Equiv.symm_apply_apply] at this; exact this
    have hc : isCrossingLink α k l = true := hl ▸ lc.2
    have hα : l.2 = α := by
      simp only [isCrossingLink, decide_eq_true_eq] at hc; exact hc.1
    have hfix : linkReflectLink α k l = l := by
      unfold linkReflectLink; simp [hα, hc]
    rw [hfix, hs]
    simp only [hα, ↓reduceIte]
    split_ifs <;> group
  | inr s =>
    cases s with
    | inl lp =>
      have hl : l = lp.1 := by
        have := congrArg (linkSplitEquiv α k).symm hs
        rw [Equiv.symm_apply_apply] at this; exact this
      have hrefl : linkSplitEquiv α k (linkReflectLink α k l) = Sum.inr (Sum.inr lp) := by
        rw [hl]
        exact (linkSplitEquiv α k).apply_symm_apply (Sum.inr (Sum.inr lp))
      rw [hrefl, hl]
      by_cases h : lp.1.2 = α <;> simp [h]
    | inr lp =>
      have hl : l = linkReflectLink α k lp.1 := by
        have := congrArg (linkSplitEquiv α k).symm hs
        rw [Equiv.symm_apply_apply] at this; exact this
      have hrefl : linkSplitEquiv α k (linkReflectLink α k l) = Sum.inr (Sum.inl lp) := by
        rw [hl, linkReflectLink_involutive]
        exact (linkSplitEquiv α k).apply_symm_apply (Sum.inr (Sum.inl lp))
      have hdir : l.2 = lp.1.2 := by
        rw [hl]; unfold linkReflectLink
        split_ifs with h1 h2
        · rfl
        · rfl
        · push Not at h1; exact h1.symm
      rw [hrefl, hdir]

/-- `linkAssemble` pushes `(halfSpaceHaar N α k).prod (halfSpaceHaar N α k)` forward
    to `prodHaar (TorusLink N)`! -/
theorem measurePreserving_linkAssemble (α : Fin 4) (k : ZMod (2 * N)) :
    MeasurePreserving
      (fun p : HalfSpaceConfig N α k × HalfSpaceConfig N α k => linkAssemble α k p.1 p.2)
      ((halfSpaceHaar N α k).prod (halfSpaceHaar N α k))
      (prodHaar (TorusLink N)) := by
  -- Rearrange `((Up, V), (Um, W)) ↦ ((V, W), (Up, Um))`
  let rearr : HalfSpaceConfig N α k × HalfSpaceConfig N α k →
      ((CrossLink N α k → SU2) × (CrossLink N α k → SU2)) ×
      ((LinkHalfPos N α k → SU2) × (LinkHalfPos N α k → SU2)) :=
    fun p => ((p.1.2, p.2.2), (p.1.1, p.2.1))
  have hmp_rearr : MeasurePreserving rearr
      ((halfSpaceHaar N α k).prod (halfSpaceHaar N α k))
      (((prodHaar (CrossLink N α k)).prod (prodHaar (CrossLink N α k))).prod
       ((prodHaar (LinkHalfPos N α k)).prod (prodHaar (LinkHalfPos N α k)))) := by
    have hmeas_r : Measurable rearr :=
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
    refine ⟨hmeas_r, ?_⟩
    symm
    refine Measure.prod_eq fun s t hs ht => ?_
    rw [Measure.map_apply hmeas_r (hs.prod ht)]
    -- Wait: prove on product rectangles via `Measure.prod_eq` twice? No, just use `Measure.ext_of_generateFrom` or Fubini!
    rw [Measure.prod_apply (hmeas_r (hs.prod ht))]
    have h1 : ∀ ωp : HalfSpaceConfig N α k,
        halfSpaceHaar N α k (Prod.mk ωp ⁻¹' (rearr ⁻¹' (s ×ˢ t))) =
          (prodHaar (LinkHalfPos N α k)) (Prod.mk ωp.1 ⁻¹' t) *
          (prodHaar (CrossLink N α k)) (Prod.mk ωp.2 ⁻¹' s) := by
      intro ωp
      have hpre : Prod.mk ωp ⁻¹' (rearr ⁻¹' (s ×ˢ t)) =
          (Prod.mk ωp.1 ⁻¹' t) ×ˢ (Prod.mk ωp.2 ⁻¹' s) := by
        ext ⟨Um, W⟩; simp [rearr, and_comm]
      rw [hpre, halfSpaceHaar, Measure.prod_prod]
    simp_rw [h1]
    rw [halfSpaceHaar, lintegral_prod]
    · simp_rw [lintegral_const_mul _ (measurable_measure_prodMk_left hs)]
      rw [lintegral_mul_const _ (measurable_measure_prodMk_left ht)]
      rw [← Measure.prod_apply hs, ← Measure.prod_apply ht, mul_comm]
    · exact ((measurable_measure_prodMk_left ht).comp measurable_fst).mul
        ((measurable_measure_prodMk_left hs).comp measurable_snd)
        |>.aemeasurable
  let hmp_cross := measurePreserving_prodHaar_halfLink_split (crossDir (N := N) α k)
  let invNeg : (LinkHalfPos N α k → SU2) → (LinkHalfPos N α k → SU2) :=
    fun U lp => if lp.1.2 = α then (U lp)⁻¹ else U lp
  have hmp_invNeg : MeasurePreserving invNeg (prodHaar (LinkHalfPos N α k)) (prodHaar (LinkHalfPos N α k)) := by
    unfold prodHaar invNeg
    refine MeasureTheory.measurePreserving_pi _ _
      (f := fun (lp : LinkHalfPos N α k) (u : SU2) => if lp.1.2 = α then u⁻¹ else u) fun lp => ?_
    by_cases h : lp.1.2 = α
    · simp only [h, ↓reduceIte]; exact measurePreserving_inv
    · simp only [h, ↓reduceIte]; exact MeasurePreserving.id su2Haar
  have hmp_sum2 := measurePreserving_prodHaar_sumEquiv (Equiv.refl (LinkHalfPos N α k ⊕ LinkHalfPos N α k))
  have hmp_sum1 := measurePreserving_prodHaar_sumEquiv (linkSplitEquiv (N := N) α k)
  have hmp_all := (hmp_sum1.comp (hmp_cross.prod (hmp_sum2.comp ((MeasurePreserving.id _).prod hmp_invNeg)))).comp hmp_rearr
  convert hmp_all using 1
  funext ⟨ωp, ωm⟩
  funext l
  unfold linkAssemble rearr invNeg
  cases hs : linkSplitEquiv α k l with
  | inl lc => simp [hs]
  | inr s => cases s <;> simp [hs]

/-- Partition of `TorusPlaq N` under link-bisecting reflection `(α, k)`:
    - `P_×`: plaquettes crossing the cut (`α ∈ {μ, ν}` and `x α ∈ {k - 1, k + N - 1}`).
    - `P_+`: plaquettes strictly inside `halfPos N k`.
    - `P_-`: plaquettes strictly inside `halfNeg N k`. -/
def isCutPlaq (α : Fin 4) (k : ZMod (2 * N)) (p : TorusPlaq N) : Bool :=
  decide ((p.2.1.1 = α ∨ p.2.1.2 = α) ∧
    (p.1 α = k - 1 ∨ p.1 α = k + (N : ZMod (2 * N)) - 1))

def isLinkPosPlaq (α : Fin 4) (k : ZMod (2 * N)) (p : TorusPlaq N) : Bool :=
  decide ((p.2.1.1 ≠ α ∧ p.2.1.2 ≠ α ∧ p.1 α ∈ halfPos N k) ∨
    ((p.2.1.1 = α ∨ p.2.1.2 = α) ∧ p.1 α ∈ halfPos N k ∧
      p.1 α ≠ k + (N : ZMod (2 * N)) - 1))

def isLinkNegPlaq (α : Fin 4) (k : ZMod (2 * N)) (p : TorusPlaq N) : Bool :=
  decide ((p.2.1.1 ≠ α ∧ p.2.1.2 ≠ α ∧ p.1 α ∈ halfNeg N k) ∨
    ((p.2.1.1 = α ∨ p.2.1.2 = α) ∧ p.1 α ∈ halfNeg N k ∧
      p.1 α ≠ k - 1))

def linkReflectPlaq (α : Fin 4) (k : ZMod (2 * N)) (p : TorusPlaq N) : TorusPlaq N :=
  if p.2.1.1 ≠ α ∧ p.2.1.2 ≠ α then
    (linkReflectVertex α k p.1, p.2)
  else if isCutPlaq α k p then
    p
  else
    (Function.update p.1 α (2 * k - 2 - p.1 α), p.2)

omit [NeZero (2 * N)] in
lemma linkReflectPlaq_involutive (α : Fin 4) (k : ZMod (2 * N)) :
    Function.Involutive (linkReflectPlaq (N := N) α k) := by
  intro ⟨x, o⟩
  by_cases h : o.1.1 ≠ α ∧ o.1.2 ≠ α
  · have h1 : linkReflectPlaq (N := N) α k (x, o) = (linkReflectVertex α k x, o) := by
      unfold linkReflectPlaq; simp [h]
    rw [h1]
    unfold linkReflectPlaq
    simp [h]
    exact linkReflectVertex_involutive α k x
  · by_cases hc : isCutPlaq α k (x, o) = true
    · have h1 : linkReflectPlaq (N := N) α k (x, o) = (x, o) := by
        unfold linkReflectPlaq; simp [h, hc]
      rw [h1, h1]
    · have h1 : linkReflectPlaq (N := N) α k (x, o) = (Function.update x α (2 * k - 2 - x α), o) := by
        unfold linkReflectPlaq; simp [h, hc]
      have hc' : isCutPlaq α k (Function.update x α (2 * k - 2 - x α), o) ≠ true := by
        intro hbad
        simp only [isCutPlaq, decide_eq_true_eq, Function.update_self] at hc hbad
        rcases hbad with ⟨h12, h1' | h2'⟩
        · apply hc; refine ⟨h12, Or.inl ?_⟩; linear_combination -h1'
        · apply hc; refine ⟨h12, Or.inr ?_⟩
          have h2N : (2 * N : ZMod (2 * N)) = 0 := by exact_mod_cast ZMod.natCast_self (2 * N)
          linear_combination -h2' - h2N
      rw [h1]
      unfold linkReflectPlaq
      simp [h, hc']

lemma linkReflectPlaq_pos_iff_neg (α : Fin 4) (k : ZMod (2 * N)) (p : TorusPlaq N) :
    isLinkPosPlaq α k (linkReflectPlaq α k p) = isLinkNegPlaq α k p := by
  apply Bool.eq_iff_iff.mpr
  simp only [isLinkPosPlaq, isLinkNegPlaq, decide_eq_true_eq]
  by_cases h : p.2.1.1 ≠ α ∧ p.2.1.2 ≠ α
  · have h1 : linkReflectPlaq α k p = (linkReflectVertex α k p.1, p.2) := by
      unfold linkReflectPlaq; simp [h]
    rw [h1]
    have hnot : ¬(p.2.1.1 = α ∨ p.2.1.2 = α) := by tauto
    simp only [h.1, h.2, hnot, linkReflectVertex, Function.update_self, ne_eq, not_false_eq_true,
      true_and, false_and, or_false]
    exact torusReflect_mem_halfPos_iff N k (p.1 α)
  · have hor : p.2.1.1 = α ∨ p.2.1.2 = α := by tauto
    by_cases hc : isCutPlaq α k p = true
    · have h1 : linkReflectPlaq α k p = p := by unfold linkReflectPlaq; simp [h, hc]
      rw [h1]
      simp only [isCutPlaq, decide_eq_true_eq] at hc
      rcases hc with ⟨_, h1' | h2'⟩
      · have hnotpos : p.1 α ∉ halfPos N k := by
          rw [← mem_halfNeg_iff_not_mem_halfPos, h1']; exact k_sub_one_mem_halfNeg k
        tauto
      · have hnotneg : p.1 α ∉ halfNeg N k := by
          rw [mem_halfNeg_iff_not_mem_halfPos, not_not, h2']; exact k_add_N_sub_one_mem_halfPos k
        tauto
    · have h1 : linkReflectPlaq α k p = (Function.update p.1 α (2 * k - 2 - p.1 α), p.2) := by
        unfold linkReflectPlaq; simp [h, hc]
      rw [h1]
      simp only [Function.update_self]
      have hiff := linkReflect_alpha_pos_iff_neg k (p.1 α)
      tauto

lemma linkReflectPlaq_neg_iff_pos (α : Fin 4) (k : ZMod (2 * N)) (p : TorusPlaq N) :
    isLinkNegPlaq α k (linkReflectPlaq α k p) = isLinkPosPlaq α k p := by
  have h := linkReflectPlaq_pos_iff_neg α k (linkReflectPlaq α k p)
  rw [linkReflectPlaq_involutive] at h
  exact h.symm

/-- Every link of a plaquette in `P_+` lies in `LinkHalfPos`, so `torusPlaqHolonomy` on `P_+`
    depends only on `ωp.1`! -/
lemma torusPlaqHolonomy_linkAssemble_Ppos (α : Fin 4) (k : ZMod (2 * N))
    (p : TorusPlaq N) (hpp : isLinkPosPlaq α k p = true)
    (ωp ωm ωm' : HalfSpaceConfig N α k) (V' : CrossLink N α k → SU2) :
    torusPlaqHolonomy (linkAssemble α k ωp ωm) p =
      torusPlaqHolonomy (linkAssemble α k (ωp.1, V') ωm') p := by
  have hlink : ∀ l : TorusLink N, isLinkPosLink α k l = true →
      linkAssemble α k ωp ωm l = linkAssemble α k (ωp.1, V') ωm' l := by
    intro l hlp
    have hnotc : isCrossingLink α k l ≠ true := by
      intro h
      simp only [isCrossingLink, decide_eq_true_eq] at h
      simp only [isLinkPosLink, decide_eq_true_eq] at hlp
      rcases h with ⟨h1, h2 | h3⟩
      · rcases hlp with ⟨hne, _⟩ | ⟨_, hpos, _⟩
        · exact hne h1
        · have hneg : l.1 α ∈ halfNeg N k := h2 ▸ k_sub_one_mem_halfNeg (N := N) k
          exact Finset.disjoint_left.mp (halfPos_disjoint_halfNeg N k) hpos hneg
      · rcases hlp with ⟨hne, _⟩ | ⟨_, _, hneN⟩
        · exact hne h1
        · exact hneN h3
    unfold linkAssemble
    have hsp : linkSplitEquiv α k l = Sum.inr (Sum.inl ⟨l, hlp⟩) := by
      simp [linkSplitEquiv, hnotc, hlp]
    rw [hsp]
  have hstep_pos : ∀ j : ZMod (2 * N), j ∈ halfPos N k →
      j ≠ k + (N : ZMod (2 * N)) - 1 → j + 1 ∈ halfPos N k := by
    intro j hj hne
    simp only [halfPos, Finset.mem_image, Finset.mem_range] at hj ⊢
    rcases hj with ⟨i, hi, rfl⟩
    have hi1 : i + 1 < N := by
      by_contra hge
      have hiN : i = N - 1 := by omega
      subst hiN
      apply hne
      have h1 : ((N - 1 : ℕ) : ZMod (2 * N)) = (N : ZMod (2 * N)) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [h1]; ring
    exact ⟨i + 1, hi1, by push_cast; ring⟩
  simp only [isLinkPosPlaq, decide_eq_true_eq] at hpp
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
  have hμ_ne_ν : μ ≠ ν := ne_of_lt hμν
  unfold torusPlaqHolonomy
  dsimp only at hpp ⊢
  rcases hpp with ⟨hμne, hνne, hpos⟩ | ⟨hμα | hνα, hpos, hneN⟩
  · congr 1; congr 1; congr 1
    · exact hlink _ (by simp [isLinkPosLink, hμne, hpos])
    · exact hlink _ (by simp [isLinkPosLink, hνne, torusStep, torusShift, Ne.symm hμne, hpos])
    · congr 1; exact hlink _ (by simp [isLinkPosLink, hμne, torusStep, torusShift, Ne.symm hνne, hpos])
    · congr 1; exact hlink _ (by simp [isLinkPosLink, hνne, hpos])
  · subst hμα
    congr 1; congr 1; congr 1
    · exact hlink _ (by simp [isLinkPosLink, hpos, hneN])
    · exact hlink _ (by simp [isLinkPosLink, hμ_ne_ν.symm, torusStep, torusShift, hstep_pos _ hpos hneN])
    · congr 1; exact hlink _ (by simp [isLinkPosLink, torusStep, torusShift, hμ_ne_ν, hpos, hneN])
    · congr 1; exact hlink _ (by simp [isLinkPosLink, hμ_ne_ν.symm, hpos])
  · subst hνα
    congr 1; congr 1; congr 1
    · exact hlink _ (by simp [isLinkPosLink, hμ_ne_ν, hpos])
    · exact hlink _ (by simp [isLinkPosLink, torusStep, torusShift, hμ_ne_ν.symm, hpos, hneN])
    · congr 1; exact hlink _ (by simp [isLinkPosLink, hμ_ne_ν, torusStep, torusShift, hstep_pos _ hpos hneN])
    · congr 1; exact hlink _ (by simp [isLinkPosLink, hpos, hneN])

/-- Exact action of `linkReflectConfig` on non-cut plaquettes:
    `halfTr (torusPlaqHolonomy (linkReflectConfig α k U) p) = halfTr (torusPlaqHolonomy U (linkReflectPlaq α k p))`. -/
lemma halfTr_torusPlaqHolonomy_linkReflectConfig_nonCut (α : Fin 4) (k : ZMod (2 * N))
    (U : TorusLink N → SU2) (p : TorusPlaq N) (hnc : isCutPlaq α k p ≠ true) :
    SU2.halfTr (torusPlaqHolonomy (linkReflectConfig α k U) p) =
      SU2.halfTr (torusPlaqHolonomy U (linkReflectPlaq α k p)) := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
  have hμ_ne_ν : μ ≠ ν := ne_of_lt hμν
  by_cases h1 : μ ≠ α ∧ ν ≠ α
  · have hstep_μ : linkReflectVertex α k (torusStep x μ) = torusStep (linkReflectVertex α k x) μ := by
      funext i; unfold linkReflectVertex torusStep torusShift
      by_cases hiα : i = α
      · subst hiα; simp [Ne.symm h1.1]
      · by_cases hiμ : i = μ
        · subst hiμ; simp [hiα]
        · simp [hiα, hiμ]
    have hstep_ν : linkReflectVertex α k (torusStep x ν) = torusStep (linkReflectVertex α k x) ν := by
      funext i; unfold linkReflectVertex torusStep torusShift
      by_cases hiα : i = α
      · subst hiα; simp [Ne.symm h1.2]
      · by_cases hiν : i = ν
        · subst hiν; simp [hiα]
        · simp [hiα, hiν]
    unfold linkReflectPlaq torusPlaqHolonomy
    simp [h1.1, h1.2, linkReflectConfig, linkReflectLink, hstep_μ, hstep_ν]
  · have hor : μ = α ∨ ν = α := by tauto
    have hx_nc : ¬(x α = k - 1 ∨ x α = k + (N : ZMod (2 * N)) - 1) := by
      intro hbad
      apply hnc
      simp [isCutPlaq, hor, hbad]
    have hconj' : ∀ g u, SU2.halfTr (g⁻¹ * u * g) = SU2.halfTr u := fun g u => by
      simpa using SU2.halfTr_conj_group g⁻¹ u
    set x' : Torus4D N := Function.update x α (2 * k - 2 - x α)
    have hpl : linkReflectPlaq α k (x, ⟨(μ, ν), hμν⟩) = (x', ⟨(μ, ν), hμν⟩) := by
      unfold linkReflectPlaq
      have hcut_f : isCutPlaq α k (x, ⟨(μ, ν), hμν⟩) ≠ true := by
        simp [isCutPlaq, hor, hx_nc]
      simp [h1, hcut_f, x']
    rw [hpl]
    have hstep_x' : torusStep x' α = linkReflectVertex α k x := by
      funext i; unfold torusStep torusShift linkReflectVertex x'
      by_cases hi : i = α
      · subst hi; simp only [Function.update_self]; unfold torusReflect; ring
      · simp [hi]
    have hrefl_step_x : linkReflectVertex α k (torusStep x α) = x' := by
      funext i; unfold torusStep torusShift linkReflectVertex x'
      by_cases hi : i = α
      · subst hi; simp only [Function.update_self]; unfold torusReflect; ring
      · simp [hi]
    rcases hor with hμα | hνα
    · subst hμα
      have hnc1 : isCrossingLink μ k (x, μ) ≠ true := by simp [isCrossingLink, hx_nc]
      have hnc2 : isCrossingLink μ k (torusStep x ν, μ) ≠ true := by
        simp [isCrossingLink, torusStep, torusShift, hμ_ne_ν, hx_nc]
      have hstep_ν_comm : Function.update (torusStep x ν) μ (2 * k - 2 - torusStep x ν μ) =
          torusStep x' ν := by
        funext i; unfold torusStep torusShift x'
        by_cases hiμ : i = μ
        · subst hiμ; simp [hμ_ne_ν]
        · by_cases hiν : i = ν
          · subst hiν; simp [hiμ]
          · simp [hiμ, hiν]
      have hl1 : linkReflectConfig μ k U (x, μ) = (U (x', μ))⁻¹ := by
        simp [linkReflectConfig, linkReflectLink, hnc1, x']
      have hl2 : linkReflectConfig μ k U (torusStep x μ, ν) = U (x', ν) := by
        simp [linkReflectConfig, linkReflectLink, hμ_ne_ν.symm, hrefl_step_x]
      have hl3 : (linkReflectConfig μ k U (torusStep x ν, μ))⁻¹ = U (torusStep x' ν, μ) := by
        simp [linkReflectConfig, linkReflectLink, hnc2, hstep_ν_comm]
      have hl4 : (linkReflectConfig μ k U (x, ν))⁻¹ = (U (torusStep x' μ, ν))⁻¹ := by
        simp [linkReflectConfig, linkReflectLink, hμ_ne_ν.symm, hstep_x']
      unfold torusPlaqHolonomy; dsimp only
      rw [hl1, hl2, hl3, hl4]
      have halg : (U (x', μ))⁻¹ * U (x', ν) * U (torusStep x' ν, μ) * (U (torusStep x' μ, ν))⁻¹ =
          (U (x', μ))⁻¹ * (U (x', μ) * U (torusStep x' μ, ν) * (U (torusStep x' ν, μ))⁻¹ * (U (x', ν))⁻¹)⁻¹ * U (x', μ) := by
        group
      rw [halg, hconj', SU2.halfTr_inv]
    · subst hνα
      have hnc1 : isCrossingLink ν k (x, ν) ≠ true := by simp [isCrossingLink, hx_nc]
      have hnc2 : isCrossingLink ν k (torusStep x μ, ν) ≠ true := by
        simp [isCrossingLink, torusStep, torusShift, hμ_ne_ν.symm, hx_nc]
      have hstep_μ_comm : Function.update (torusStep x μ) ν (2 * k - 2 - torusStep x μ ν) =
          torusStep x' μ := by
        funext i; unfold torusStep torusShift x'
        by_cases hiν : i = ν
        · subst hiν; simp [hμ_ne_ν.symm]
        · by_cases hiμ : i = μ
          · subst hiμ; simp [hiν]
          · simp [hiμ, hiν]
      have hl1 : linkReflectConfig ν k U (x, μ) = U (torusStep x' ν, μ) := by
        simp [linkReflectConfig, linkReflectLink, hμ_ne_ν, hstep_x']
      have hl2 : linkReflectConfig ν k U (torusStep x μ, ν) = (U (torusStep x' μ, ν))⁻¹ := by
        simp [linkReflectConfig, linkReflectLink, hnc2, hstep_μ_comm]
      have hl3 : (linkReflectConfig ν k U (torusStep x ν, μ))⁻¹ = (U (x', μ))⁻¹ := by
        simp [linkReflectConfig, linkReflectLink, hμ_ne_ν, hrefl_step_x]
      have hl4 : (linkReflectConfig ν k U (x, ν))⁻¹ = U (x', ν) := by
        simp [linkReflectConfig, linkReflectLink, hnc1, x']
      unfold torusPlaqHolonomy; dsimp only
      rw [hl1, hl2, hl3, hl4]
      have halg : U (torusStep x' ν, μ) * (U (torusStep x' μ, ν))⁻¹ * (U (x', μ))⁻¹ * U (x', ν) =
          (U (x', ν))⁻¹ * (U (x', μ) * U (torusStep x' μ, ν) * (U (torusStep x' ν, μ))⁻¹ * (U (x', ν))⁻¹)⁻¹ * U (x', ν) := by
        group
      rw [halg, hconj', SU2.halfTr_inv]

/-- Subtype of cut plaquettes `P_×` for link-bisecting reflection `(α, k)`. -/
abbrev CutPlaq (N : ℕ) (α : Fin 4) (k : ZMod (2 * N)) :=
  { p : TorusPlaq N // isCutPlaq α k p = true }

/-- The half-plaquette `SU(2)` matrix `M_p(ω) = V₁⁻¹ * u_p * V₂` for a cut plaquette `p : CutPlaq N α k`,
    depending ONLY on a single half-space configuration `ω : HalfSpaceConfig N α k`! -/
def cutPlaqHalfMatrix (α : Fin 4) (k : ZMod (2 * N)) (p : CutPlaq N α k)
    (ω : HalfSpaceConfig N α k) : SU2 :=
  let x := p.1.1
  let ρ := if p.1.2.1.1 = α then p.1.2.1.2 else p.1.2.1.1
  let hρ : ρ ≠ α := by
    dsimp only [ρ]
    split_ifs with h
    · have hlt := p.1.2.2; rw [h] at hlt; exact (ne_of_lt hlt).symm
    · exact h
  have hcut : (p.1.2.1.1 = α ∨ p.1.2.1.2 = α) ∧
      (x α = k - 1 ∨ x α = k + (N : ZMod (2 * N)) - 1) := by
    have := p.2; simp only [isCutPlaq, decide_eq_true_eq] at this; exact this
  let lc1 : CrossLink N α k := ⟨(x, α), by simp [isCrossingLink, hcut.2]⟩
  let lc2 : CrossLink N α k := ⟨(torusStep x ρ, α), by
    simp [isCrossingLink, torusStep, torusShift, Ne.symm hρ, hcut.2]⟩
  let lp_pos : LinkHalfPos N α k :=
    if h1 : x α = k - 1 then
      ⟨(torusStep x α, ρ), by
        simp only [isLinkPosLink, decide_eq_true_eq]
        left; refine ⟨hρ, ?_⟩
        simp only [torusStep, torusShift, Function.update_self, h1]
        have : k - 1 + 1 = k := by ring
        rw [this]; exact k_mem_halfPos k⟩
    else
      ⟨(x, ρ), by
        simp only [isLinkPosLink, decide_eq_true_eq]
        left; refine ⟨hρ, ?_⟩
        have h2 : x α = k + (N : ZMod (2 * N)) - 1 := hcut.2.resolve_left h1
        rw [h2]; exact k_add_N_sub_one_mem_halfPos k⟩
  (ω.2 lc1)⁻¹ * ω.1 lp_pos * ω.2 lc2

lemma measurable_cutPlaqHalfMatrix (α : Fin 4) (k : ZMod (2 * N)) (p : CutPlaq N α k) :
    Measurable (cutPlaqHalfMatrix (N := N) α k p) := by
  have hc : Continuous (cutPlaqHalfMatrix (N := N) α k p) := by
    unfold cutPlaqHalfMatrix
    dsimp only
    fun_prop
  exact hc.measurable

/-- **Exact Cut-Plaquette Factorization on `Torus4D N`:**
    for every cut plaquette `p : CutPlaq N α k` and every `ωp, ωm : HalfSpaceConfig N α k`,
    `SU2.halfTr (torusPlaqHolonomy (linkAssemble α k ωp ωm) p.1) = ∑ a : Fin 4, toVec4 (M_p ωp) a * toVec4 (M_p ωm) a`. -/
theorem halfTr_cutPlaq_linkAssemble (α : Fin 4) (k : ZMod (2 * N)) (p : CutPlaq N α k)
    (ωp ωm : HalfSpaceConfig N α k) :
    SU2.halfTr (torusPlaqHolonomy (linkAssemble α k ωp ωm) p.1) =
      ∑ a : Fin 4, SU2.toVec4 (cutPlaqHalfMatrix α k p ωp) a *
        SU2.toVec4 (cutPlaqHalfMatrix α k p ωm) a := by
  rw [← SU2.halfTr_mul_inv_eq_sum]
  rcases p with ⟨⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩, hp⟩
  have hμ_ne_ν : μ ≠ ν := ne_of_lt hμν
  have hcut : (μ = α ∨ ν = α) ∧ (x α = k - 1 ∨ x α = k + (N : ZMod (2 * N)) - 1) := by
    simp only [isCutPlaq, decide_eq_true_eq] at hp; exact hp
  have h_cross : ∀ (lc : CrossLink N α k),
      linkAssemble α k ωp ωm lc.1 =
        if crossDir α k lc then ωp.2 lc * (ωm.2 lc)⁻¹ else ωm.2 lc * (ωp.2 lc)⁻¹ := by
    intro lc
    unfold linkAssemble
    have hsp : linkSplitEquiv α k lc.1 = Sum.inl lc := by simp [linkSplitEquiv, lc.2]
    rw [hsp]
  have h_pos : ∀ (lp : LinkHalfPos N α k), linkAssemble α k ωp ωm lp.1 = ωp.1 lp := by
    intro lp
    unfold linkAssemble
    have hsp : linkSplitEquiv α k lp.1 = Sum.inr (Sum.inl lp) :=
      (linkSplitEquiv α k).apply_symm_apply (Sum.inr (Sum.inl lp))
    rw [hsp]
  have h_neg : ∀ (lp : LinkHalfPos N α k), lp.1.2 ≠ α →
      linkAssemble α k ωp ωm (linkReflectVertex α k lp.1.1, lp.1.2) = ωm.1 lp := by
    intro lp hne
    have hrl : linkReflectLink α k lp.1 = (linkReflectVertex α k lp.1.1, lp.1.2) := by
      unfold linkReflectLink; simp [hne]
    unfold linkAssemble
    have hsp : linkSplitEquiv α k (linkReflectLink α k lp.1) = Sum.inr (Sum.inr lp) :=
      (linkSplitEquiv α k).apply_symm_apply (Sum.inr (Sum.inr lp))
    rw [← hrl, hsp]
    simp [hne]
  have h2N : (2 * N : ZMod (2 * N)) = 0 := by exact_mod_cast ZMod.natCast_self (2 * N)
  have h_k1_ne_kN1 : k - 1 ≠ k + (N : ZMod (2 * N)) - 1 := by
    intro heq
    have hN0 : (N : ZMod (2 * N)) = 0 := by linear_combination -heq
    have hN_pos : 0 < N := by have := two_mul_pos_of_neZero (N := N); omega
    have hlt : N < 2 * N := by omega
    have hval : ((N : ZMod (2 * N))).val = 0 := by rw [hN0, ZMod.val_zero]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hval
    omega
  rcases hcut.1 with hμα | hνα
  · subst hμα
    let lc1 : CrossLink N μ k := ⟨(x, μ), by simp [isCrossingLink, hcut.2]⟩
    let lc2 : CrossLink N μ k := ⟨(torusStep x ν, μ), by
      simp [isCrossingLink, torusStep, torusShift, hμ_ne_ν, hcut.2]⟩
    by_cases hk1 : x μ = k - 1
    · have hdir1 : crossDir μ k lc1 = false := by
        simp [crossDir, lc1, hk1, h_k1_ne_kN1]
      have hdir2 : crossDir μ k lc2 = false := by
        simp [crossDir, lc2, torusStep, torusShift, hμ_ne_ν, hk1, h_k1_ne_kN1]
      let lp_pos : LinkHalfPos N μ k := ⟨(torusStep x μ, ν), by
        simp only [isLinkPosLink, decide_eq_true_eq]
        left; refine ⟨hμ_ne_ν.symm, ?_⟩
        simp only [torusStep, torusShift, Function.update_self, hk1]
        have : k - 1 + 1 = k := by ring
        rw [this]; exact k_mem_halfPos k⟩
      have hrefl_x : linkReflectVertex μ k (torusStep x μ) = x := by
        funext i; unfold linkReflectVertex torusStep torusShift
        by_cases hi : i = μ
        · subst hi; simp only [Function.update_self, hk1]; unfold torusReflect; ring
        · simp [hi]
      have h1 := h_cross lc1; rw [hdir1] at h1
      have h2 := h_cross lc2; rw [hdir2] at h2
      have h3 := h_pos lp_pos
      have h4 := h_neg lp_pos hμ_ne_ν.symm
      dsimp only [lp_pos] at h3 h4
      rw [hrefl_x] at h4
      have hM : ∀ ω : HalfSpaceConfig N μ k,
          cutPlaqHalfMatrix μ k ⟨(x, ⟨(μ, ν), hμν⟩), hp⟩ ω =
            (ω.2 lc1)⁻¹ * ω.1 lp_pos * ω.2 lc2 := fun ω => by
        unfold cutPlaqHalfMatrix
        simp only [↓reduceIte, hk1, ↓reduceDIte]
        rfl
      rw [hM ωp, hM ωm]
      unfold torusPlaqHolonomy; dsimp only
      change SU2.halfTr (linkAssemble μ k ωp ωm lc1.1 * linkAssemble μ k ωp ωm (torusStep x μ, ν) *
        (linkAssemble μ k ωp ωm lc2.1)⁻¹ * (linkAssemble μ k ωp ωm (x, ν))⁻¹) = _
      rw [h1, h2, h3, h4]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← SU2.halfTr_conj_group (ωm.2 lc1)⁻¹]
      congr 1
      group; rfl
    · have hkN : x μ = k + (N : ZMod (2 * N)) - 1 := hcut.2.resolve_left hk1
      have hdir1 : crossDir μ k lc1 = true := by simp [crossDir, lc1, hkN]
      have hdir2 : crossDir μ k lc2 = true := by
        simp [crossDir, lc2, torusStep, torusShift, hμ_ne_ν, hkN]
      let lp_pos : LinkHalfPos N μ k := ⟨(x, ν), by
        simp only [isLinkPosLink, decide_eq_true_eq]
        left; refine ⟨hμ_ne_ν.symm, ?_⟩
        rw [hkN]; exact k_add_N_sub_one_mem_halfPos k⟩
      have hrefl_x : linkReflectVertex μ k x = torusStep x μ := by
        funext i; unfold linkReflectVertex torusStep torusShift
        by_cases hi : i = μ
        · subst hi; simp only [Function.update_self, hkN]; unfold torusReflect
          linear_combination -h2N
        · simp [hi]
      have h1 := h_cross lc1; rw [hdir1] at h1
      have h2 := h_cross lc2; rw [hdir2] at h2
      have h3 := h_pos lp_pos
      have h4 := h_neg lp_pos hμ_ne_ν.symm
      dsimp only [lp_pos] at h3 h4
      rw [hrefl_x] at h4
      have hM : ∀ ω : HalfSpaceConfig N μ k,
          cutPlaqHalfMatrix μ k ⟨(x, ⟨(μ, ν), hμν⟩), hp⟩ ω =
            (ω.2 lc1)⁻¹ * ω.1 lp_pos * ω.2 lc2 := fun ω => by
        unfold cutPlaqHalfMatrix
        simp only [↓reduceIte, hk1, ↓reduceDIte]
        rfl
      rw [hM ωp, hM ωm]
      unfold torusPlaqHolonomy; dsimp only
      change SU2.halfTr (linkAssemble μ k ωp ωm lc1.1 * linkAssemble μ k ωp ωm (torusStep x μ, ν) *
        (linkAssemble μ k ωp ωm lc2.1)⁻¹ * (linkAssemble μ k ωp ωm (x, ν))⁻¹) = _
      rw [h1, h2, h3, h4]
      simp only [↓reduceIte]
      rw [← SU2.halfTr_inv, ← SU2.halfTr_conj_group (ωp.2 lc1)⁻¹]
      congr 1
      group; rfl
  · subst hνα
    let lc1 : CrossLink N ν k := ⟨(x, ν), by simp [isCrossingLink, hcut.2]⟩
    let lc2 : CrossLink N ν k := ⟨(torusStep x μ, ν), by
      simp [isCrossingLink, torusStep, torusShift, hμ_ne_ν.symm, hcut.2]⟩
    by_cases hk1 : x ν = k - 1
    · have hdir1 : crossDir ν k lc1 = false := by simp [crossDir, lc1, hk1, h_k1_ne_kN1]
      have hdir2 : crossDir ν k lc2 = false := by
        simp [crossDir, lc2, torusStep, torusShift, hμ_ne_ν.symm, hk1, h_k1_ne_kN1]
      let lp_pos : LinkHalfPos N ν k := ⟨(torusStep x ν, μ), by
        simp only [isLinkPosLink, decide_eq_true_eq]
        left; refine ⟨hμ_ne_ν, ?_⟩
        simp only [torusStep, torusShift, Function.update_self, hk1]
        have : k - 1 + 1 = k := by ring
        rw [this]; exact k_mem_halfPos k⟩
      have hrefl_x : linkReflectVertex ν k (torusStep x ν) = x := by
        funext i; unfold linkReflectVertex torusStep torusShift
        by_cases hi : i = ν
        · subst hi; simp only [Function.update_self, hk1]; unfold torusReflect; ring
        · simp [hi]
      have h1 := h_cross lc1; rw [hdir1] at h1
      have h2 := h_cross lc2; rw [hdir2] at h2
      have h3 := h_pos lp_pos
      have h4 := h_neg lp_pos hμ_ne_ν
      dsimp only [lp_pos] at h3 h4
      rw [hrefl_x] at h4
      have hM : ∀ ω : HalfSpaceConfig N ν k,
          cutPlaqHalfMatrix ν k ⟨(x, ⟨(μ, ν), hμν⟩), hp⟩ ω =
            (ω.2 lc1)⁻¹ * ω.1 lp_pos * ω.2 lc2 := fun ω => by
        unfold cutPlaqHalfMatrix
        simp only [hμ_ne_ν, ↓reduceIte, hk1, ↓reduceDIte]
        rfl
      rw [hM ωp, hM ωm]
      unfold torusPlaqHolonomy; dsimp only
      change SU2.halfTr (linkAssemble ν k ωp ωm (x, μ) * linkAssemble ν k ωp ωm lc2.1 *
        (linkAssemble ν k ωp ωm (torusStep x ν, μ))⁻¹ * (linkAssemble ν k ωp ωm lc1.1)⁻¹) = _
      rw [h1, h2, h3, h4]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← SU2.halfTr_inv, ← SU2.halfTr_conj_group (ωm.2 lc1)⁻¹]
      congr 1
      group; rfl
    · have hkN : x ν = k + (N : ZMod (2 * N)) - 1 := hcut.2.resolve_left hk1
      have hdir1 : crossDir ν k lc1 = true := by simp [crossDir, lc1, hkN]
      have hdir2 : crossDir ν k lc2 = true := by
        simp [crossDir, lc2, torusStep, torusShift, hμ_ne_ν.symm, hkN]
      let lp_pos : LinkHalfPos N ν k := ⟨(x, μ), by
        simp only [isLinkPosLink, decide_eq_true_eq]
        left; refine ⟨hμ_ne_ν, ?_⟩
        rw [hkN]; exact k_add_N_sub_one_mem_halfPos k⟩
      have hrefl_x : linkReflectVertex ν k x = torusStep x ν := by
        funext i; unfold linkReflectVertex torusStep torusShift
        by_cases hi : i = ν
        · subst hi; simp only [Function.update_self, hkN]; unfold torusReflect
          linear_combination -h2N
        · simp [hi]
      have h1 := h_cross lc1; rw [hdir1] at h1
      have h2 := h_cross lc2; rw [hdir2] at h2
      have h3 := h_pos lp_pos
      have h4 := h_neg lp_pos hμ_ne_ν
      dsimp only [lp_pos] at h3 h4
      rw [hrefl_x] at h4
      have hM : ∀ ω : HalfSpaceConfig N ν k,
          cutPlaqHalfMatrix ν k ⟨(x, ⟨(μ, ν), hμν⟩), hp⟩ ω =
            (ω.2 lc1)⁻¹ * ω.1 lp_pos * ω.2 lc2 := fun ω => by
        unfold cutPlaqHalfMatrix
        simp only [hμ_ne_ν, ↓reduceIte, hk1, ↓reduceDIte]
        rfl
      rw [hM ωp, hM ωm]
      unfold torusPlaqHolonomy; dsimp only
      change SU2.halfTr (linkAssemble ν k ωp ωm (x, μ) * linkAssemble ν k ωp ωm lc2.1 *
        (linkAssemble ν k ωp ωm (torusStep x ν, μ))⁻¹ * (linkAssemble ν k ωp ωm lc1.1)⁻¹) = _
      rw [h1, h2, h3, h4]
      simp only [↓reduceIte]
      rw [← SU2.halfTr_conj_group (ωp.2 lc1)⁻¹]
      congr 1
      group; rfl

/-- Half-space Wilson action `S_plus(ω)` (sum over positive-half non-cut plaquettes)
    packaged as a `BoundedMeasurableObs (HalfSpaceConfig N α k)`. -/
noncomputable def torusHalfSpaceAction (N : ℕ) [NeZero (2 * N)] (β : ℝ)
    (α : Fin 4) (k : ZMod (2 * N)) : BoundedMeasurableObs (HalfSpaceConfig N α k) where
  toFun ω :=
    β * ∑ p ∈ Finset.univ.filter (fun p : TorusPlaq N => isLinkPosPlaq α k p = true),
      (1 - SU2.halfTr (torusPlaqHolonomy (linkAssemble α k ω (fun _ => 1, fun _ => 1)) p))
  measurable' := by
    have hmeas_ass : Measurable (fun ω : HalfSpaceConfig N α k =>
        linkAssemble α k ω (fun _ => 1, fun _ => 1)) :=
      (measurePreserving_linkAssemble α k).measurable.comp (measurable_id.prodMk measurable_const)
    refine measurable_const.mul (Finset.measurable_sum _ fun p _ => ?_)
    exact measurable_const.sub (SU2.measurable_halfTr.comp ((measurable_torusPlaqHolonomy p).comp hmeas_ass))
  bounded' := by
    refine ⟨|β| * (2 * (Fintype.card (TorusPlaq N) : ℝ)), fun ω => ?_⟩
    rw [abs_mul]
    have hsum_nonneg : 0 ≤ ∑ p ∈ Finset.univ.filter (fun p : TorusPlaq N => isLinkPosPlaq α k p = true),
        (1 - SU2.halfTr (torusPlaqHolonomy (linkAssemble α k ω (fun _ => 1, fun _ => 1)) p)) :=
      Finset.sum_nonneg fun p _ => one_sub_halfTr_nonneg _
    rw [abs_of_nonneg hsum_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
    calc ∑ p ∈ Finset.univ.filter (fun p : TorusPlaq N => isLinkPosPlaq α k p = true),
            (1 - SU2.halfTr (torusPlaqHolonomy (linkAssemble α k ω (fun _ => 1, fun _ => 1)) p))
        ≤ ∑ _p ∈ Finset.univ.filter (fun p : TorusPlaq N => isLinkPosPlaq α k p = true), (2 : ℝ) :=
          Finset.sum_le_sum fun p _ => one_sub_halfTr_le_two _
      _ ≤ ∑ _p : TorusPlaq N, (2 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by norm_num)
      _ = 2 * (Fintype.card (TorusPlaq N) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Cross-coupling channels `(p, a) ∈ CutPlaq N α k × Fin 4` indexed by `Fin (Fintype.card (CutPlaq N α k × Fin 4))`. -/
noncomputable def cutChannelEquiv (N : ℕ) [NeZero (2 * N)] (α : Fin 4) (k : ZMod (2 * N)) :
    Fin (Fintype.card (CutPlaq N α k × Fin 4)) ≃ CutPlaq N α k × Fin 4 :=
  (Fintype.equivFin (CutPlaq N α k × Fin 4)).symm

/-- Bounded measurable cross-coupling observables `A_i(ω) = toVec4 (M_p(ω)) a` on `HalfSpaceConfig N α k`. -/
noncomputable def torusCutChannelObs (N : ℕ) [NeZero (2 * N)] (α : Fin 4) (k : ZMod (2 * N))
    (i : Fin (Fintype.card (CutPlaq N α k × Fin 4))) :
    BoundedMeasurableObs (HalfSpaceConfig N α k) where
  toFun ω :=
    let pa := cutChannelEquiv N α k i
    SU2.toVec4 (cutPlaqHalfMatrix α k pa.1 ω) pa.2
  measurable' :=
    ((measurable_pi_apply _).comp SU2.measurable_toVec4).comp (measurable_cutPlaqHalfMatrix α k _)
  bounded' := ⟨1, fun _ => abs_toVec4_le_one _ _⟩

/-- Exact Boltzmann kernel factorization of `torusWilsonWeight` across a link-bisecting cut `(α, k)`:
    `torusWilsonWeight N β (linkAssemble α k ωp ωm) = exp (-β * |P_×|) * boltzmannKernel S_plus (fun _ => β) A ωp ωm`. -/
theorem torusWilsonWeight_linkAssemble_eq_boltzmannKernel (N : ℕ) [NeZero (2 * N)] (β : ℝ)
    (α : Fin 4) (k : ZMod (2 * N)) (ωp ωm : HalfSpaceConfig N α k) :
    torusWilsonWeight N β (linkAssemble α k ωp ωm) =
      Real.exp (-β * (Fintype.card (CutPlaq N α k) : ℝ)) *
        boltzmannKernel (torusHalfSpaceAction N β α k)
          (fun _ : Fin (Fintype.card (CutPlaq N α k × Fin 4)) => β)
          (fun i => torusCutChannelObs N α k i) ωp ωm := by
  let Pc := Finset.univ.filter (fun p : TorusPlaq N => isCutPlaq α k p = true)
  let Pp := Finset.univ.filter (fun p : TorusPlaq N => isLinkPosPlaq α k p = true)
  let Pm := Finset.univ.filter (fun p : TorusPlaq N => isLinkNegPlaq α k p = true)
  have hdisjcp : Disjoint Pc Pp := by
    rw [Finset.disjoint_left]
    intro p hpc hpp
    simp only [Pc, Pp, Finset.mem_filter, Finset.mem_univ, true_and,
      isCutPlaq, isLinkPosPlaq, decide_eq_true_eq] at hpc hpp
    rcases hpc with ⟨h12, h1 | h2⟩
    · rcases hpp with ⟨hne1, hne2, _⟩ | ⟨_, hpos, _⟩
      · tauto
      · have hneg := k_sub_one_mem_halfNeg (N := N) k
        rw [← h1] at hneg
        exact Finset.disjoint_left.mp (halfPos_disjoint_halfNeg N k) hpos hneg
    · rcases hpp with ⟨hne1, hne2, _⟩ | ⟨_, _, hneN⟩
      · tauto
      · exact hneN h2
  have hdisjcm : Disjoint Pc Pm := by
    rw [Finset.disjoint_left]
    intro p hpc hpm
    simp only [Pc, Pm, Finset.mem_filter, Finset.mem_univ, true_and,
      isCutPlaq, isLinkNegPlaq, decide_eq_true_eq] at hpc hpm
    rcases hpc with ⟨h12, h1 | h2⟩
    · rcases hpm with ⟨hne1, hne2, _⟩ | ⟨_, _, hne1⟩
      · tauto
      · exact hne1 h1
    · rcases hpm with ⟨hne1, hne2, _⟩ | ⟨_, hneg, _⟩
      · tauto
      · have hpos := k_add_N_sub_one_mem_halfPos (N := N) k
        rw [← h2] at hpos
        exact Finset.disjoint_left.mp (halfPos_disjoint_halfNeg N k) hpos hneg
  have hdisjpm : Disjoint Pp Pm := by
    rw [Finset.disjoint_left]
    intro p hpp hpm
    simp only [Pp, Pm, Finset.mem_filter, Finset.mem_univ, true_and,
      isLinkPosPlaq, isLinkNegPlaq, decide_eq_true_eq] at hpp hpm
    rcases hpp with ⟨_, _, hpos⟩ | ⟨_, hpos, _⟩ <;>
      rcases hpm with ⟨_, _, hneg⟩ | ⟨_, hneg, _⟩ <;>
      exact Finset.disjoint_left.mp (halfPos_disjoint_halfNeg N k) hpos hneg
  have hunion : Pc ∪ (Pp ∪ Pm) = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, Pc, Pp, Pm, Finset.mem_filter, true_and,
      isCutPlaq, isLinkPosPlaq, isLinkNegPlaq, decide_eq_true_eq]
    by_cases h : p.2.1.1 = α ∨ p.2.1.2 = α
    · by_cases hk1 : p.1 α = k - 1
      · left; exact ⟨h, Or.inl hk1⟩
      · by_cases hkN : p.1 α = k + (N : ZMod (2 * N)) - 1
        · left; exact ⟨h, Or.inr hkN⟩
        · by_cases hpos : p.1 α ∈ halfPos N k
          · right; left; right; exact ⟨h, hpos, hkN⟩
          · right; right; right
            exact ⟨h, (mem_halfNeg_iff_not_mem_halfPos N k _).mpr hpos, hk1⟩
    · have hne : p.2.1.1 ≠ α ∧ p.2.1.2 ≠ α := by tauto
      by_cases hpos : p.1 α ∈ halfPos N k
      · right; left; left; exact ⟨hne.1, hne.2, hpos⟩
      · right; right; left
        exact ⟨hne.1, hne.2, (mem_halfNeg_iff_not_mem_halfPos N k _).mpr hpos⟩
  have hSp : ∑ p ∈ Pp, (1 - SU2.halfTr (torusPlaqHolonomy (linkAssemble α k ωp ωm) p)) =
      ∑ p ∈ Pp, (1 - SU2.halfTr (torusPlaqHolonomy (linkAssemble α k ωp (fun _ => 1, fun _ => 1)) p)) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Pp, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [torusPlaqHolonomy_linkAssemble_Ppos α k p hp ωp ωm (fun _ => 1, fun _ => 1) ωp.2]
  have hSm : ∑ p ∈ Pm, (1 - SU2.halfTr (torusPlaqHolonomy (linkAssemble α k ωp ωm) p)) =
      ∑ p ∈ Pp, (1 - SU2.halfTr (torusPlaqHolonomy (linkAssemble α k ωm (fun _ => 1, fun _ => 1)) p)) := by
    refine Finset.sum_bij (fun p _ => linkReflectPlaq α k p) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Pm, Pp, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [linkReflectPlaq_pos_iff_neg]; exact hp
    · intro p₁ _ p₂ _ heq; exact (linkReflectPlaq_involutive α k).injective heq
    · intro p hp
      refine ⟨linkReflectPlaq α k p, ?_, linkReflectPlaq_involutive α k p⟩
      simp only [Pm, Pp, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [linkReflectPlaq_neg_iff_pos]; exact hp
    · intro p hp
      have hpp_r : isLinkPosPlaq α k (linkReflectPlaq α k p) = true := by
        simp only [Pm, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [linkReflectPlaq_pos_iff_neg]; exact hp
      have hnc_r : isCutPlaq α k (linkReflectPlaq α k p) ≠ true := by
        intro hc
        have hmem_c : linkReflectPlaq α k p ∈ Pc := by simp [Pc, hc]
        have hmem_p : linkReflectPlaq α k p ∈ Pp := by simp [Pp, hpp_r]
        exact Finset.disjoint_left.mp hdisjcp hmem_c hmem_p
      have hrefl := halfTr_torusPlaqHolonomy_linkReflectConfig_nonCut α k
        (linkAssemble α k ωp ωm) (linkReflectPlaq α k p) hnc_r
      rw [linkReflectConfig_linkAssemble, linkReflectPlaq_involutive] at hrefl
      rw [← hrefl, torusPlaqHolonomy_linkAssemble_Ppos α k (linkReflectPlaq α k p) hpp_r
        ωm ωp (fun _ => 1, fun _ => 1) ωm.2]
  have hSc : ∑ p ∈ Pc, (1 - SU2.halfTr (torusPlaqHolonomy (linkAssemble α k ωp ωm) p)) =
      (Fintype.card (CutPlaq N α k) : ℝ) -
        ∑ i : Fin (Fintype.card (CutPlaq N α k × Fin 4)),
          (torusCutChannelObs N α k i ωp) * (torusCutChannelObs N α k i ωm) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Pc.card : ℝ) = (Fintype.card (CutPlaq N α k) : ℝ) := by
      rw [Fintype.card_subtype]
    rw [hcard]
    congr 1
    have hsum_sub : ∑ p ∈ Pc, SU2.halfTr (torusPlaqHolonomy (linkAssemble α k ωp ωm) p) =
        ∑ p : CutPlaq N α k, SU2.halfTr (torusPlaqHolonomy (linkAssemble α k ωp ωm) p.1) := by
      exact Finset.sum_subtype Pc (fun p => by simp [Pc])
        (fun p => SU2.halfTr (torusPlaqHolonomy (linkAssemble α k ωp ωm) p))
    rw [hsum_sub]
    simp_rw [halfTr_cutPlaq_linkAssemble α k _ ωp ωm]
    rw [← Fintype.sum_prod_type']
    symm
    refine Fintype.sum_equiv (cutChannelEquiv N α k) _ _ fun i => rfl
  unfold torusWilsonWeight boltzmannKernel
  dsimp only
  conv_lhs => rw [← hunion]
  rw [Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisjcp, hdisjcm⟩),
      Finset.sum_union hdisjpm, hSc, hSp, hSm]
  rw [← Real.exp_add]
  congr 1
  have hmul_sum : β * ∑ i : Fin (Fintype.card (CutPlaq N α k × Fin 4)),
      torusCutChannelObs N α k i ωp * torusCutChannelObs N α k i ωm =
      ∑ i : Fin (Fintype.card (CutPlaq N α k × Fin 4)),
        β * torusCutChannelObs N α k i ωp * torusCutChannelObs N α k i ωm := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hS_eval : ∀ ω : HalfSpaceConfig N α k,
      torusHalfSpaceAction N β α k ω =
        β * ∑ p ∈ Pp, (1 - SU2.halfTr (torusPlaqHolonomy (linkAssemble α k ω (fun _ => 1, fun _ => 1)) p)) :=
    fun _ => rfl
  rw [hS_eval ωp, hS_eval ωm]
  linarith [hmul_sum]

/-- **Direct Instantiation of `OSHilbertCompletion.OSForm` on the Actual 4D `SU(2)` Torus Wilson Measure:**
    for every `N ≥ 1`, `β ≥ 0`, direction `α : Fin 4`, and shift `k : ZMod (2 * N)`,
    gives a verified `OSForm (BoundedMeasurableObs (HalfSpaceConfig N α k))` whose completed
    Hilbert space `OSHilbert (torus4DWilsonOSForm N β hβ α k)` is a genuine Mathlib
    `CompleteSpace` and `InnerProductSpace ℝ`. -/
noncomputable def torus4DWilsonOSForm (N : ℕ) [NeZero (2 * N)] {β : ℝ} (hβ : 0 ≤ β)
    (α : Fin 4) (k : ZMod (2 * N)) :
    OSForm (BoundedMeasurableObs (HalfSpaceConfig N α k)) :=
  osterwalderSeilerOSForm (halfSpaceHaar N α k)
    (torusHalfSpaceAction N β α k)
    (fun _ => β) (fun _ => hβ)
    (torusCutChannelObs N α k)

/-- The completed OS Hilbert space `OSHilbert (torus4DWilsonOSForm ...)` is a Mathlib `CompleteSpace`. -/
noncomputable example (N : ℕ) [NeZero (2 * N)] {β : ℝ} (hβ : 0 ≤ β)
    (α : Fin 4) (k : ZMod (2 * N)) :
    CompleteSpace (OSHilbert (torus4DWilsonOSForm N hβ α k)) :=
  inferInstance

/-- The completed OS Hilbert space `OSHilbert (torus4DWilsonOSForm ...)` is a Mathlib `InnerProductSpace ℝ`. -/
noncomputable example (N : ℕ) [NeZero (2 * N)] {β : ℝ} (hβ : 0 ≤ β)
    (α : Fin 4) (k : ZMod (2 * N)) :
    InnerProductSpace ℝ (OSHilbert (torus4DWilsonOSForm N hβ α k)) :=
  inferInstance

/-- **Exact Bridge Between 4D Torus Wilson Expectation and Osterwalder–Seiler Kernel Pairing:**
    for bounded measurable `F, G` depending only on `ωp` (i.e. `F (linkAssemble α k ωp ωm) = f ωp`),
    `torusWilsonExpect N β (fun U => F U * G (linkReflectConfig α k U)) =
      (exp (-β * |P_×|) / torusWilsonZ N β) * osKernelPairing (halfSpaceHaar N α k) K f g`. -/
lemma torusWilsonExpect_linkReflect_eq_osKernelPairing (N : ℕ) [NeZero (2 * N)] (β : ℝ)
    (α : Fin 4) (k : ZMod (2 * N))
    (F G : (TorusLink N → SU2) → ℝ)
    (hF_meas : Measurable F) (hF_bdd : ∃ M : ℝ, ∀ U, |F U| ≤ M)
    (hG_meas : Measurable G) (hG_bdd : ∃ M : ℝ, ∀ U, |G U| ≤ M)
    (f g : BoundedMeasurableObs (HalfSpaceConfig N α k))
    (hf : ∀ ωp ωm, F (linkAssemble α k ωp ωm) = f ωp)
    (hg : ∀ ωp ωm, G (linkAssemble α k ωp ωm) = g ωp) :
    torusWilsonExpect N β (fun U => F U * G (linkReflectConfig α k U)) =
      (Real.exp (-β * (Fintype.card (CutPlaq N α k) : ℝ)) / torusWilsonZ N β) *
        osKernelPairing (halfSpaceHaar N α k)
          (boltzmannKernel (torusHalfSpaceAction N β α k)
            (fun _ : Fin (Fintype.card (CutPlaq N α k × Fin 4)) => β)
            (fun i => torusCutChannelObs N α k i))
          f g := by
  unfold torusWilsonExpect osKernelPairing
  have hmeas_refl : Measurable (linkReflectConfig (N := N) α k) := by
    refine measurable_pi_lambda _ fun l => ?_
    unfold linkReflectConfig
    by_cases h : l.2 = α
    · simp only [h, ↓reduceIte]; exact continuous_inv.measurable.comp (measurable_pi_apply _)
    · simp only [h, ↓reduceIte]; exact measurable_pi_apply _
  have hmeas_int : Measurable (fun U => F U * G (linkReflectConfig α k U) * torusWilsonWeight N β U) :=
    (hF_meas.mul (hG_meas.comp hmeas_refl)).mul (measurable_torusWilsonWeight N β)
  have hmp := measurePreserving_linkAssemble (N := N) α k
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas_int.aestronglyMeasurable]
  have hint_prod : Integrable
      (fun p : HalfSpaceConfig N α k × HalfSpaceConfig N α k =>
        F (linkAssemble α k p.1 p.2) *
        G (linkReflectConfig α k (linkAssemble α k p.1 p.2)) *
        torusWilsonWeight N β (linkAssemble α k p.1 p.2))
      ((halfSpaceHaar N α k).prod (halfSpaceHaar N α k)) := by
    rcases hF_bdd with ⟨MF, hMF⟩
    rcases hG_bdd with ⟨MG, hMG⟩
    set MF' := max MF 0
    set MG' := max MG 0
    refine Integrable.of_bound (hmeas_int.comp hmp.measurable).aestronglyMeasurable
      (MF' * MG' * Real.exp (2 * |β| * (Fintype.card (TorusPlaq N) : ℝ)))
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (torusWilsonWeight_pos N β _)]
    exact mul_le_mul (mul_le_mul ((hMF _).trans (le_max_left _ _)) ((hMG _).trans (le_max_left _ _))
        (abs_nonneg _) (le_max_right _ _))
      (torusWilsonWeight_upper_bound_global N β _) (torusWilsonWeight_pos N β _).le
      (mul_nonneg (le_max_right _ _) (le_max_right _ _))
  rw [integral_prod _ hint_prod]
  have hrew : ∀ ωp : HalfSpaceConfig N α k,
      (∫ ωm, F (linkAssemble α k ωp ωm) *
        G (linkReflectConfig α k (linkAssemble α k ωp ωm)) *
        torusWilsonWeight N β (linkAssemble α k ωp ωm) ∂halfSpaceHaar N α k) =
      Real.exp (-β * (Fintype.card (CutPlaq N α k) : ℝ)) *
        ∫ ωm, f ωp * g ωm *
          boltzmannKernel (torusHalfSpaceAction N β α k)
            (fun _ : Fin (Fintype.card (CutPlaq N α k × Fin 4)) => β)
            (fun i => torusCutChannelObs N α k i) ωp ωm ∂halfSpaceHaar N α k := by
    intro ωp
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ωm => ?_)
    dsimp only
    rw [linkReflectConfig_linkAssemble, hf, hg, torusWilsonWeight_linkAssemble_eq_boltzmannKernel]
    ring
  simp_rw [hrew]
  rw [integral_const_mul]
  ring

/-- **Link-Bisecting Reflection Positivity on `Torus4D N`:**
    for every `N ≥ 1`, `β ≥ 0`, direction `α : Fin 4`, shift `k : ZMod (2 * N)`, and every
    bounded measurable observable `F` depending only on `LinkHalfPos N α k`,
    `0 ≤ torusWilsonExpect N β (fun U => F U * F (linkReflectConfig α k U))`. -/
theorem torus_link_bisecting_reflection_positive (N : ℕ) [NeZero (2 * N)] {β : ℝ} (hβ : 0 ≤ β)
    (α : Fin 4) (k : ZMod (2 * N))
    (F : (TorusLink N → SU2) → ℝ)
    (hF_meas : Measurable F)
    (hF_bdd : ∃ M : ℝ, ∀ U, |F U| ≤ M)
    (hF_dep : ∀ ωp ωm ωm', F (linkAssemble α k ωp ωm) = F (linkAssemble α k ωp ωm')) :
    0 ≤ torusWilsonExpect N β (fun U => F U * F (linkReflectConfig α k U)) := by
  let f : BoundedMeasurableObs (HalfSpaceConfig N α k) :=
    { toFun := fun ωp => F (linkAssemble α k ωp (fun _ => 1, fun _ => 1))
      measurable' := hF_meas.comp ((measurePreserving_linkAssemble α k).measurable.comp
        (measurable_id.prodMk measurable_const))
      bounded' := by rcases hF_bdd with ⟨M, hM⟩; exact ⟨M, fun ωp => hM _⟩ }
  rw [torusWilsonExpect_linkReflect_eq_osKernelPairing N β α k F F hF_meas hF_bdd hF_meas hF_bdd f f
    (fun ωp ωm => hF_dep ωp ωm _) (fun ωp ωm => hF_dep ωp ωm _)]
  refine mul_nonneg (div_nonneg (Real.exp_pos _).le (torusWilsonZ_pos N β).le) ?_
  exact osterwalder_seiler_boltzmann_reflection_positive (halfSpaceHaar N α k)
    (torusHalfSpaceAction N β α k) (fun _ => β) (fun _ => hβ) (torusCutChannelObs N α k) f

/-- **Link-Bisecting Reflection Cauchy–Schwarz on `Torus4D N`:**
    for every `N ≥ 1`, `β ≥ 0`, direction `α : Fin 4`, shift `k : ZMod (2 * N)`, and bounded
    measurable `F, G` depending only on `LinkHalfPos N α k`,
    `⟨F * θG⟩² ≤ ⟨F * θF⟩ * ⟨G * θG⟩`. -/
theorem torus_link_bisecting_reflection_cs (N : ℕ) [NeZero (2 * N)] {β : ℝ} (hβ : 0 ≤ β)
    (α : Fin 4) (k : ZMod (2 * N))
    (F G : (TorusLink N → SU2) → ℝ)
    (hF_meas : Measurable F) (hF_bdd : ∃ M : ℝ, ∀ U, |F U| ≤ M)
    (hF_dep : ∀ ωp ωm ωm', F (linkAssemble α k ωp ωm) = F (linkAssemble α k ωp ωm'))
    (hG_meas : Measurable G) (hG_bdd : ∃ M : ℝ, ∀ U, |G U| ≤ M)
    (hG_dep : ∀ ωp ωm ωm', G (linkAssemble α k ωp ωm) = G (linkAssemble α k ωp ωm')) :
    torusWilsonExpect N β (fun U => F U * G (linkReflectConfig α k U)) ^ 2 ≤
      torusWilsonExpect N β (fun U => F U * F (linkReflectConfig α k U)) *
        torusWilsonExpect N β (fun U => G U * G (linkReflectConfig α k U)) := by
  let f : BoundedMeasurableObs (HalfSpaceConfig N α k) :=
    { toFun := fun ωp => F (linkAssemble α k ωp (fun _ => 1, fun _ => 1))
      measurable' := hF_meas.comp ((measurePreserving_linkAssemble α k).measurable.comp
        (measurable_id.prodMk measurable_const))
      bounded' := by rcases hF_bdd with ⟨M, hM⟩; exact ⟨M, fun ωp => hM _⟩ }
  let g : BoundedMeasurableObs (HalfSpaceConfig N α k) :=
    { toFun := fun ωp => G (linkAssemble α k ωp (fun _ => 1, fun _ => 1))
      measurable' := hG_meas.comp ((measurePreserving_linkAssemble α k).measurable.comp
        (measurable_id.prodMk measurable_const))
      bounded' := by rcases hG_bdd with ⟨M, hM⟩; exact ⟨M, fun ωp => hM _⟩ }
  rw [torusWilsonExpect_linkReflect_eq_osKernelPairing N β α k F G hF_meas hF_bdd hG_meas hG_bdd f g
        (fun ωp ωm => hF_dep ωp ωm _) (fun ωp ωm => hG_dep ωp ωm _),
      torusWilsonExpect_linkReflect_eq_osKernelPairing N β α k F F hF_meas hF_bdd hF_meas hF_bdd f f
        (fun ωp ωm => hF_dep ωp ωm _) (fun ωp ωm => hF_dep ωp ωm _),
      torusWilsonExpect_linkReflect_eq_osKernelPairing N β α k G G hG_meas hG_bdd hG_meas hG_bdd g g
        (fun ωp ωm => hG_dep ωp ωm _) (fun ωp ωm => hG_dep ωp ωm _)]
  set c : ℝ := Real.exp (-β * (Fintype.card (CutPlaq N α k) : ℝ)) / torusWilsonZ N β
  have hc_nonneg : 0 ≤ c := div_nonneg (Real.exp_pos _).le (torusWilsonZ_pos N β).le
  set K := boltzmannKernelBM (torusHalfSpaceAction N β α k)
    (fun _ : Fin (Fintype.card (CutPlaq N α k × Fin 4)) => β)
    (torusCutChannelObs N α k)
  have hcs_K : osKernelPairing (halfSpaceHaar N α k) K f g ^ 2 ≤
      osKernelPairing (halfSpaceHaar N α k) K f f * osKernelPairing (halfSpaceHaar N α k) K g g := by
    let form := torus4DWilsonOSForm N hβ α k
    refine quadratic_nonneg_imp_sq_le fun t => ?_
    have hpos : 0 ≤ form.B (f + t • g) (f + t • g) := form.nonneg (f + t • g)
    have hsymm : form.B g f = form.B f g := form.symm g f
    have hexp : form.B (f + t • g) (f + t • g) =
        form.B f f + 2 * t * form.B f g + t ^ 2 * form.B g g := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hsymm]
      ring
    change 0 ≤ form.B f f + 2 * t * form.B f g + t ^ 2 * form.B g g
    linarith
  calc (c * osKernelPairing (halfSpaceHaar N α k) K f g) ^ 2
      = c ^ 2 * osKernelPairing (halfSpaceHaar N α k) K f g ^ 2 := by ring
    _ ≤ c ^ 2 * (osKernelPairing (halfSpaceHaar N α k) K f f *
          osKernelPairing (halfSpaceHaar N α k) K g g) :=
        mul_le_mul_of_nonneg_left hcs_K (sq_nonneg c)
    _ = (c * osKernelPairing (halfSpaceHaar N α k) K f f) *
          (c * osKernelPairing (halfSpaceHaar N α k) K g g) := by ring

end LinkBisectingReflection

-- ----------------------------------------------------------------------------
-- 3C. Combined 4D Plaquette Reflection Cauchy–Schwarz (All 4 Directions)
-- ----------------------------------------------------------------------------

section CombinedPlaquetteCS

variable {N : ℕ} [NeZero (2 * N)]

/-- Product plaquette observable functional `E_o(φ)` for fixed orientation `o : Orient4D`
    and plaquette observable `f : SU2 → ℝ`. -/
noncomputable def torusPlaqExpect (N : ℕ) [NeZero (2 * N)] (β : ℝ) (o : Orient4D)
    (f : SU2 → ℝ) (φ : Torus4D N → Bool) : ℝ :=
  torusWilsonExpect N β (fun U => ∏ x : Torus4D N, if φ x then f (torusPlaqHolonomy U (x, o)) else 1)

/-- **Combined 4D Plaquette Reflection Cauchy–Schwarz:**
    for ANY `N ≥ 1`, `β ≥ 0`, fixed orientation `o : Orient4D`, reflection-invariant bounded
    measurable plaquette observable `f : SU2 → ℝ`, direction `α : Fin 4`, shift `k : ZMod (2 * N)`,
    and configuration `φ : Torus4D N → Bool`:
      `E_o φ ^ 2 ≤ E_o (reflectLeftCoord α k φ) * E_o (reflectRightCoord α k φ)`.
    Uses site-hyperplane reflection when `α ∈ {μ, ν}` and link-bisecting reflection when `α ∉ {μ, ν}`. -/
theorem torus_plaq_expect_reflect_cs (N : ℕ) [NeZero (2 * N)] {β : ℝ} (hβ : 0 ≤ β)
    (o : Orient4D) (f : SU2 → ℝ)
    (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, ∀ u, |f u| ≤ M)
    (hf_inv : ∀ u, f u⁻¹ = f u)
    (hf_conj : ∀ g u, f (g * u * g⁻¹) = f u)
    (α : Fin 4) (k : ZMod (2 * N)) (φ : Torus4D N → Bool) :
    torusPlaqExpect N β o f φ ^ 2 ≤
      torusPlaqExpect N β o f (reflectLeftCoord α k φ) *
        torusPlaqExpect N β o f (reflectRightCoord α k φ) := by
  let Spos : Finset (Torus4D N) := Finset.univ.filter (fun x : Torus4D N => x α ∈ halfPos N k)
  let Sneg : Finset (Torus4D N) := Finset.univ.filter (fun x : Torus4D N => x α ∈ halfNeg N k)
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    exact Finset.disjoint_left.mp (halfPos_disjoint_halfNeg N k) hx1 hx2
  have hunion : Spos ∪ Sneg = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, Spos, Sneg, Finset.mem_filter, true_and]
    by_cases h : x α ∈ halfPos N k
    · exact Or.inl h
    · exact Or.inr ((mem_halfNeg_iff_not_mem_halfPos N k (x α)).mpr h)
  let Fp : (TorusLink N → SU2) → ℝ := fun U =>
    ∏ x ∈ Spos, if φ x then f (torusPlaqHolonomy U (x, o)) else 1
  let Fm : (TorusLink N → SU2) → ℝ := fun U =>
    ∏ x ∈ Spos, if φ (linkReflectVertex α k x) then f (torusPlaqHolonomy U (x, o)) else 1
  have hmeas_prod : ∀ ψ : Torus4D N → Bool,
      Measurable (fun U : TorusLink N → SU2 =>
        ∏ x ∈ Spos, if ψ x then f (torusPlaqHolonomy U (x, o)) else 1) := by
    intro ψ
    refine Finset.measurable_prod Spos fun x _ => ?_
    by_cases h : ψ x = true
    · simp only [h, ↓reduceIte]; exact hf_meas.comp (measurable_torusPlaqHolonomy (x, o))
    · simp only [h, ↓reduceIte]; exact measurable_const
  have hbdd_prod : ∀ ψ : Torus4D N → Bool,
      ∃ M : ℝ, ∀ U : TorusLink N → SU2,
        |∏ x ∈ Spos, if ψ x then f (torusPlaqHolonomy U (x, o)) else 1| ≤ M := by
    intro ψ
    rcases hf_bdd with ⟨M, hM⟩
    set M' := max M 1
    refine ⟨M' ^ Spos.card, fun U => ?_⟩
    rw [Finset.abs_prod]
    calc ∏ x ∈ Spos, |if ψ x then f (torusPlaqHolonomy U (x, o)) else 1|
        ≤ ∏ _x ∈ Spos, M' := by
          refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun x _ => ?_
          split_ifs
          · exact (hM _).trans (le_max_left _ _)
          · simp [M']
      _ = M' ^ Spos.card := Finset.prod_const M'
  -- Helper: if `reflU` acts on `f (hol U (x, o))` by `x ↦ linkReflectVertex α k x` for `x ∈ Spos`,
  -- then the three products `Fp * refl Fm`, `Fp * refl Fp`, `Fm * refl Fm` reproduce
  -- `φ`, `reflectRightCoord α k φ`, and `reflectLeftCoord α k φ`!
  have hprod_identities : ∀ (reflU : (TorusLink N → SU2) → (TorusLink N → SU2)),
      (∀ U x, x ∈ Spos → f (torusPlaqHolonomy (reflU U) (x, o)) =
        f (torusPlaqHolonomy U (linkReflectVertex α k x, o))) →
      (∀ U, Fp U * Fm (reflU U) =
          ∏ x : Torus4D N, if φ x then f (torusPlaqHolonomy U (x, o)) else 1) ∧
      (∀ U, Fp U * Fp (reflU U) =
          ∏ x : Torus4D N, if reflectRightCoord α k φ x then f (torusPlaqHolonomy U (x, o)) else 1) ∧
      (∀ U, Fm U * Fm (reflU U) =
          ∏ x : Torus4D N, if reflectLeftCoord α k φ x then f (torusPlaqHolonomy U (x, o)) else 1) := by
    intro reflU hrefl
    have hbij : ∀ (ψ : Torus4D N → Bool) (U : TorusLink N → SU2),
        (∏ x ∈ Spos, if ψ x then f (torusPlaqHolonomy (reflU U) (x, o)) else 1) =
        ∏ x ∈ Sneg, if ψ (linkReflectVertex α k x) then f (torusPlaqHolonomy U (x, o)) else 1 := by
      intro ψ U
      refine Finset.prod_bij (fun x _ => linkReflectVertex α k x) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        simp only [linkReflectVertex, Function.update_self]
        exact (torusReflect_mem_halfNeg_iff N k (x α)).mpr hx
      · intro x₁ _ x₂ _ heq; exact (linkReflectVertex_involutive α k).injective heq
      · intro x hx
        refine ⟨linkReflectVertex α k x, ?_, linkReflectVertex_involutive α k x⟩
        simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        simp only [linkReflectVertex, Function.update_self]
        exact (torusReflect_mem_halfPos_iff N k (x α)).mpr hx
      · intro x hx
        rw [linkReflectVertex_involutive, hrefl U x hx]
    refine ⟨fun U => ?_, fun U => ?_, fun U => ?_⟩
    · dsimp only [Fp, Fm]
      rw [hbij (fun x => φ (linkReflectVertex α k x)) U]
      have hinv : ∀ x, linkReflectVertex α k (linkReflectVertex α k x) = x :=
        linkReflectVertex_involutive α k
      simp_rw [hinv]
      rw [← Finset.prod_union hdisj, hunion]
    · dsimp only [Fp]
      rw [hbij φ U]
      have h1 : (∏ x ∈ Spos, if φ x then f (torusPlaqHolonomy U (x, o)) else 1) =
          ∏ x ∈ Spos, if reflectRightCoord α k φ x then f (torusPlaqHolonomy U (x, o)) else 1 := by
        refine Finset.prod_congr rfl fun x hx => ?_
        simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        unfold reflectRightCoord
        simp [hx]
      have h2 : (∏ x ∈ Sneg, if φ (linkReflectVertex α k x) then f (torusPlaqHolonomy U (x, o)) else 1) =
          ∏ x ∈ Sneg, if reflectRightCoord α k φ x then f (torusPlaqHolonomy U (x, o)) else 1 := by
        refine Finset.prod_congr rfl fun x hx => ?_
        simp only [Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hnotpos : x α ∉ halfPos N k := Finset.disjoint_right.mp (halfPos_disjoint_halfNeg N k) hx
        simp [reflectRightCoord, linkReflectVertex, hnotpos]
      rw [h1, h2, ← Finset.prod_union hdisj, hunion]
    · dsimp only [Fm]
      rw [hbij (fun x => φ (linkReflectVertex α k x)) U]
      have hinv : ∀ x, linkReflectVertex α k (linkReflectVertex α k x) = x :=
        linkReflectVertex_involutive α k
      simp_rw [hinv]
      have h1 : (∏ x ∈ Spos, if φ (linkReflectVertex α k x) then f (torusPlaqHolonomy U (x, o)) else 1) =
          ∏ x ∈ Spos, if reflectLeftCoord α k φ x then f (torusPlaqHolonomy U (x, o)) else 1 := by
        refine Finset.prod_congr rfl fun x hx => ?_
        simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hnotneg : x α ∉ halfNeg N k := Finset.disjoint_left.mp (halfPos_disjoint_halfNeg N k) hx
        simp [reflectLeftCoord, linkReflectVertex, hnotneg]
      have h2 : (∏ x ∈ Sneg, if φ x then f (torusPlaqHolonomy U (x, o)) else 1) =
          ∏ x ∈ Sneg, if reflectLeftCoord α k φ x then f (torusPlaqHolonomy U (x, o)) else 1 := by
        refine Finset.prod_congr rfl fun x hx => ?_
        simp only [Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        unfold reflectLeftCoord
        simp [hx]
      rw [h1, h2, ← Finset.prod_union hdisj, hunion]
  by_cases hor : o.1.1 = α ∨ o.1.2 = α
  · -- Case 1: `α ∈ {μ, ν}` → use site-hyperplane reflection!
    have hrefl_site : ∀ U x, x ∈ Spos →
        f (torusPlaqHolonomy (siteReflectConfig α k U) (x, o)) =
          f (torusPlaqHolonomy U (linkReflectVertex α k x, o)) := by
      intro U x _
      have h := torusPlaqHolonomy_siteReflectConfig_classFun α k f hf_inv hf_conj U (x, o)
      simpa [hor, linkReflectVertex] using h
    rcases hprod_identities (siteReflectConfig α k) hrefl_site with ⟨hφ, hR, hL⟩
    have hdep : ∀ (ψ : Torus4D N → Bool) U0 Up Um Um',
        (∏ x ∈ Spos, if ψ x then f (torusPlaqHolonomy (siteAssemble α k U0 Up Um) (x, o)) else 1) =
        (∏ x ∈ Spos, if ψ x then f (torusPlaqHolonomy (siteAssemble α k U0 Up Um') (x, o)) else 1) := by
      intro ψ U0 Up Um Um'
      refine Finset.prod_congr rfl fun x hx => ?_
      simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hpp : isSitePosPlaq α k (x, o) = true := by simp [isSitePosPlaq, hor, hx]
      rw [torusPlaqHolonomy_siteAssemble_Ppos α k (x, o) hpp U0 Up Um Um']
    have hcs := torus_site_reflection_cs N β α k Fp Fm
      (hmeas_prod φ) (hbdd_prod φ) (hdep φ)
      (hmeas_prod _) (hbdd_prod _) (hdep _)
    unfold torusPlaqExpect
    have h1 : (fun U => Fp U * Fm (siteReflectConfig α k U)) =
        fun U => ∏ x : Torus4D N, if φ x then f (torusPlaqHolonomy U (x, o)) else 1 := funext hφ
    have h2 : (fun U => Fp U * Fp (siteReflectConfig α k U)) =
        fun U => ∏ x : Torus4D N, if reflectRightCoord α k φ x then f (torusPlaqHolonomy U (x, o)) else 1 := funext hR
    have h3 : (fun U => Fm U * Fm (siteReflectConfig α k U)) =
        fun U => ∏ x : Torus4D N, if reflectLeftCoord α k φ x then f (torusPlaqHolonomy U (x, o)) else 1 := funext hL
    rw [h1, h2, h3] at hcs
    linarith
  · -- Case 2: `α ∉ {μ, ν}` → use link-bisecting reflection!
    have hne : o.1.1 ≠ α ∧ o.1.2 ≠ α := by tauto
    have hrefl_link : ∀ U x, x ∈ Spos →
        f (torusPlaqHolonomy (linkReflectConfig α k U) (x, o)) =
          f (torusPlaqHolonomy U (linkReflectVertex α k x, o)) := by
      intro U x _
      rcases o with ⟨⟨μ, ν⟩, hμν⟩
      dsimp only at hne ⊢
      have hstep_μ : linkReflectVertex α k (torusStep x μ) = torusStep (linkReflectVertex α k x) μ := by
        funext i; unfold linkReflectVertex torusStep torusShift
        by_cases hiα : i = α
        · subst hiα; simp [Ne.symm hne.1]
        · by_cases hiμ : i = μ
          · subst hiμ; simp [hiα]
          · simp [hiα, hiμ]
      have hstep_ν : linkReflectVertex α k (torusStep x ν) = torusStep (linkReflectVertex α k x) ν := by
        funext i; unfold linkReflectVertex torusStep torusShift
        by_cases hiα : i = α
        · subst hiα; simp [Ne.symm hne.2]
        · by_cases hiν : i = ν
          · subst hiν; simp [hiα]
          · simp [hiα, hiν]
      congr 1
      unfold torusPlaqHolonomy
      simp [linkReflectConfig, linkReflectLink, hne.1, hne.2, hstep_μ, hstep_ν]
    rcases hprod_identities (linkReflectConfig α k) hrefl_link with ⟨hφ, hR, hL⟩
    have hdep : ∀ (ψ : Torus4D N → Bool) ωp ωm ωm',
        (∏ x ∈ Spos, if ψ x then f (torusPlaqHolonomy (linkAssemble α k ωp ωm) (x, o)) else 1) =
        (∏ x ∈ Spos, if ψ x then f (torusPlaqHolonomy (linkAssemble α k ωp ωm') (x, o)) else 1) := by
      intro ψ ωp ωm ωm'
      refine Finset.prod_congr rfl fun x hx => ?_
      simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hpp : isLinkPosPlaq α k (x, o) = true := by simp [isLinkPosPlaq, hne.1, hne.2, hx]
      rw [torusPlaqHolonomy_linkAssemble_Ppos α k (x, o) hpp ωp ωm ωm' ωp.2]
    have hcs := torus_link_bisecting_reflection_cs N hβ α k Fp Fm
      (hmeas_prod φ) (hbdd_prod φ) (hdep φ)
      (hmeas_prod _) (hbdd_prod _) (hdep _)
    unfold torusPlaqExpect
    have h1 : (fun U => Fp U * Fm (linkReflectConfig α k U)) =
        fun U => ∏ x : Torus4D N, if φ x then f (torusPlaqHolonomy U (x, o)) else 1 := funext hφ
    have h2 : (fun U => Fp U * Fp (linkReflectConfig α k U)) =
        fun U => ∏ x : Torus4D N, if reflectRightCoord α k φ x then f (torusPlaqHolonomy U (x, o)) else 1 := funext hR
    have h3 : (fun U => Fm U * Fm (linkReflectConfig α k U)) =
        fun U => ∏ x : Torus4D N, if reflectLeftCoord α k φ x then f (torusPlaqHolonomy U (x, o)) else 1 := funext hL
    rw [h1, h2, h3] at hcs
    linarith

end CombinedPlaquetteCS

-- ============================================================================
-- Section 4: Volume-Uniform Weak-Coupling Large-Field Suppression,
--            4D Non-Percolation & `hchess` Discharge
-- ============================================================================

section VolumeUniformLargeField

variable {N : ℕ} [NeZero (2 * N)]

/-- Single-plaquette large-field indicator `1_{1 - halfTr(u) ≥ γ}` on `SU2`. -/
noncomputable def singlePlaqLargeField (γ : ℝ) (u : SU2) : ℝ :=
  if 1 - SU2.halfTr u ≥ γ then 1 else 0

lemma measurable_singlePlaqLargeField (γ : ℝ) : Measurable (singlePlaqLargeField γ) := by
  unfold singlePlaqLargeField
  exact Measurable.ite (measurableSet_le measurable_const (measurable_const.sub SU2.measurable_halfTr))
    measurable_const measurable_const

lemma singlePlaqLargeField_nonneg (γ : ℝ) (u : SU2) : 0 ≤ singlePlaqLargeField γ u := by
  unfold singlePlaqLargeField; split_ifs <;> norm_num

lemma singlePlaqLargeField_le_one (γ : ℝ) (u : SU2) : singlePlaqLargeField γ u ≤ 1 := by
  unfold singlePlaqLargeField; split_ifs <;> norm_num

lemma singlePlaqLargeField_inv (γ : ℝ) (u : SU2) :
    singlePlaqLargeField γ u⁻¹ = singlePlaqLargeField γ u := by
  unfold singlePlaqLargeField; rw [SU2.halfTr_inv]

lemma singlePlaqLargeField_conj (γ : ℝ) (g u : SU2) :
    singlePlaqLargeField γ (g * u * g⁻¹) = singlePlaqLargeField γ u := by
  unfold singlePlaqLargeField; rw [SU2.halfTr_conj_group]

/-- Large-field indicator on a set `Ω : Finset (Torus4D N)` of plaquettes with fixed orientation `o`. -/
noncomputable def largeFieldIndSameOrient (N : ℕ) [NeZero (2 * N)] (o : Orient4D) (γ : ℝ)
    (Ω : Finset (Torus4D N)) (U : TorusLink N → SU2) : ℝ :=
  ∏ x : Torus4D N, if x ∈ Ω then singlePlaqLargeField γ (torusPlaqHolonomy U (x, o)) else 1

/-- Large-field indicator on an arbitrary set `Ω : Finset (TorusPlaq N)` across all 6 orientations. -/
noncomputable def largeFieldInd (N : ℕ) (γ : ℝ) (Ω : Finset (TorusPlaq N))
    (U : TorusLink N → SU2) : ℝ :=
  ∏ p ∈ Ω, singlePlaqLargeField γ (torusPlaqHolonomy U p)

lemma largeFieldIndSameOrient_nonneg (o : Orient4D) (γ : ℝ) (Ω : Finset (Torus4D N))
    (U : TorusLink N → SU2) :
    0 ≤ largeFieldIndSameOrient N o γ Ω U :=
  Finset.prod_nonneg fun x _ => by split_ifs; exact singlePlaqLargeField_nonneg _ _; norm_num

lemma largeFieldInd_nonneg (γ : ℝ) (Ω : Finset (TorusPlaq N)) (U : TorusLink N → SU2) :
    0 ≤ largeFieldInd N γ Ω U :=
  Finset.prod_nonneg fun p _ => singlePlaqLargeField_nonneg _ _

lemma measurable_largeFieldInd (γ : ℝ) (Ω : Finset (TorusPlaq N)) :
    Measurable (largeFieldInd N γ Ω) :=
  Finset.measurable_prod Ω fun p _ => (measurable_singlePlaqLargeField γ).comp (measurable_torusPlaqHolonomy p)

lemma largeFieldInd_le_one (γ : ℝ) (Ω : Finset (TorusPlaq N)) (U : TorusLink N → SU2) :
    largeFieldInd N γ Ω U ≤ 1 :=
  Finset.prod_le_one (fun p _ => singlePlaqLargeField_nonneg _ _) (fun p _ => singlePlaqLargeField_le_one _ _)

/-- **Volume-Uniform 4D Chessboard Large-Field Suppression (Fixed Orientation `o`):**
    for ANY `N ≥ 1`, `β > 0`, `γ > 0`, `δ > 0`, `o : Orient4D`, and `Ω : Finset (Torus4D N)`:
    `torusWilsonExpect N β (largeFieldIndSameOrient N o γ Ω) ≤ (((Nat.ceil (4 / δ) + 1 : ℕ) : ℝ) ^ 16 * Real.exp (48 * β * δ ^ 2 - β * γ)) ^ Ω.card`.
    **COMPLETELY INDEPENDENT OF `N`!** -/
theorem torus_chessboard_large_field_same_orient (N : ℕ) [NeZero (2 * N)]
    {β γ δ : ℝ} (hβ : 0 < β) (_hγ : 0 < γ) (hδ : 0 < δ)
    (o : Orient4D) (Ω : Finset (Torus4D N)) :
    torusWilsonExpect N β (largeFieldIndSameOrient N o γ Ω) ≤
      ((((Nat.ceil (4 / δ) + 1 : ℕ) : ℝ) ^ 16) * Real.exp (48 * β * δ ^ 2 - β * γ)) ^ Ω.card := by
  let E : (Torus4D N → Bool) → ℝ := torusPlaqExpect N β o (singlePlaqLargeField γ)
  have hE_nonneg : ∀ φ, 0 ≤ E φ := fun φ => by
    unfold E torusPlaqExpect torusWilsonExpect
    refine div_nonneg (integral_nonneg fun U => ?_) (torusWilsonZ_pos N β).le
    refine mul_nonneg (Finset.prod_nonneg fun x _ => ?_) (torusWilsonWeight_pos N β U).le
    split_ifs; exact singlePlaqLargeField_nonneg _ _; norm_num
  have hE_CS : ∀ (α : Fin 4) (k : ZMod (2 * N)) (φ : Torus4D N → Bool),
      E φ ^ 2 ≤ E (reflectLeftCoord α k φ) * E (reflectRightCoord α k φ) := fun α k φ =>
    torus_plaq_expect_reflect_cs N hβ.le o (singlePlaqLargeField γ)
      (measurable_singlePlaqLargeField γ)
      ⟨1, fun u => by rw [abs_of_nonneg (singlePlaqLargeField_nonneg γ u)]; exact singlePlaqLargeField_le_one γ u⟩
      (singlePlaqLargeField_inv γ) (singlePlaqLargeField_conj γ) α k φ
  have hE_false : E (fun _ => false) ≤ 1 := by
    unfold E torusPlaqExpect torusWilsonExpect
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one, one_mul]
    change torusWilsonZ N β / torusWilsonZ N β ≤ 1
    rw [div_self (ne_of_gt (torusWilsonZ_pos N β))]
  -- Bound the disseminated expectation `E (fun _ => true)`
  set B : ℝ := (((Nat.ceil (4 / δ) + 1 : ℕ) : ℝ) ^ 16) * Real.exp (48 * β * δ ^ 2 - β * γ)
  have hB_nonneg : 0 ≤ B := by positivity
  have hE_true : E (fun _ => true) ≤ B ^ ((2 * N) ^ 4) := by
    unfold E torusPlaqExpect torusWilsonExpect
    have hnum_le : ∫ U, (∏ x : Torus4D N, singlePlaqLargeField γ (torusPlaqHolonomy U (x, o))) *
          torusWilsonWeight N β U ∂prodHaar (TorusLink N) ≤
        Real.exp (-β * γ * (((2 * N) ^ 4 : ℕ) : ℝ)) := by
      have hpt : ∀ U : TorusLink N → SU2,
          (∏ x : Torus4D N, singlePlaqLargeField γ (torusPlaqHolonomy U (x, o))) *
            torusWilsonWeight N β U ≤
          Real.exp (-β * γ * (((2 * N) ^ 4 : ℕ) : ℝ)) := by
        intro U
        by_cases hall : ∀ x : Torus4D N, 1 - SU2.halfTr (torusPlaqHolonomy U (x, o)) ≥ γ
        · have hprod1 : (∏ x : Torus4D N, singlePlaqLargeField γ (torusPlaqHolonomy U (x, o))) = 1 :=
            Finset.prod_eq_one fun x _ => by simp [singlePlaqLargeField, hall x]
          rw [hprod1, one_mul]
          unfold torusWilsonWeight
          refine Real.exp_le_exp.mpr ?_
          have hsub : Finset.univ.image (fun x : Torus4D N => (x, o)) ⊆ (Finset.univ : Finset (TorusPlaq N)) :=
            Finset.subset_univ _
          have hsum_ge : ∑ p : TorusPlaq N, (1 - SU2.halfTr (torusPlaqHolonomy U p)) ≥
              γ * (((2 * N) ^ 4 : ℕ) : ℝ) := by
            calc ∑ p : TorusPlaq N, (1 - SU2.halfTr (torusPlaqHolonomy U p))
                ≥ ∑ p ∈ Finset.univ.image (fun x : Torus4D N => (x, o)),
                    (1 - SU2.halfTr (torusPlaqHolonomy U p)) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => one_sub_halfTr_nonneg _
              _ = ∑ x : Torus4D N, (1 - SU2.halfTr (torusPlaqHolonomy U (x, o))) := by
                  rw [Finset.sum_image (fun x₁ _ x₂ _ h => (Prod.mk.inj h).1)]
              _ ≥ ∑ _x : Torus4D N, γ := Finset.sum_le_sum fun x _ => hall x
              _ = γ * (((2 * N) ^ 4 : ℕ) : ℝ) := by
                  rw [Finset.sum_const, Finset.card_univ, card_torus4D, nsmul_eq_mul]; ring
          nlinarith
        · push Not at hall
          rcases hall with ⟨x₀, hx₀⟩
          have hzero : singlePlaqLargeField γ (torusPlaqHolonomy U (x₀, o)) = 0 := by
            unfold singlePlaqLargeField; simp [not_le.mpr hx₀]
          have hprod0 : (∏ x : Torus4D N, singlePlaqLargeField γ (torusPlaqHolonomy U (x, o))) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ x₀) hzero
          rw [hprod0, zero_mul]
          exact (Real.exp_pos _).le
      have hint_lhs : Integrable
          (fun U => (∏ x : Torus4D N, singlePlaqLargeField γ (torusPlaqHolonomy U (x, o))) *
            torusWilsonWeight N β U) (prodHaar (TorusLink N)) := by
        refine Integrable.of_bound
          ((Finset.measurable_prod Finset.univ fun x _ =>
            (measurable_singlePlaqLargeField γ).comp (measurable_torusPlaqHolonomy (x, o))).mul
            (measurable_torusWilsonWeight N β)).aestronglyMeasurable
          (Real.exp (2 * |β| * (Fintype.card (TorusPlaq N) : ℝ)))
          (Filter.Eventually.of_forall fun U => ?_)
        have hprod_nn : 0 ≤ ∏ x : Torus4D N, singlePlaqLargeField γ (torusPlaqHolonomy U (x, o)) :=
          Finset.prod_nonneg fun x _ => singlePlaqLargeField_nonneg _ _
        have hprod_le : ∏ x : Torus4D N, singlePlaqLargeField γ (torusPlaqHolonomy U (x, o)) ≤ 1 :=
          Finset.prod_le_one (fun x _ => singlePlaqLargeField_nonneg _ _) (fun x _ => singlePlaqLargeField_le_one _ _)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hprod_nn (torusWilsonWeight_pos N β U).le)]
        calc (∏ x : Torus4D N, singlePlaqLargeField γ (torusPlaqHolonomy U (x, o))) *
                torusWilsonWeight N β U
            ≤ 1 * torusWilsonWeight N β U :=
              mul_le_mul_of_nonneg_right hprod_le (torusWilsonWeight_pos N β U).le
          _ = torusWilsonWeight N β U := one_mul _
          _ ≤ Real.exp (2 * |β| * (Fintype.card (TorusPlaq N) : ℝ)) :=
              torusWilsonWeight_upper_bound_global N β U
      calc ∫ U, (∏ x : Torus4D N, singlePlaqLargeField γ (torusPlaqHolonomy U (x, o))) *
              torusWilsonWeight N β U ∂prodHaar (TorusLink N)
          ≤ ∫ _U, Real.exp (-β * γ * (((2 * N) ^ 4 : ℕ) : ℝ)) ∂prodHaar (TorusLink N) :=
            integral_mono hint_lhs (integrable_const _) hpt
        _ = Real.exp (-β * γ * (((2 * N) ^ 4 : ℕ) : ℝ)) := by simp
    have hZ_lb := torusWilsonZ_lower_bound_per_site N hβ hδ
    have hlb_pos : 0 < ((Real.exp (-48 * β * δ ^ 2)) / (((Nat.ceil (4 / δ) + 1 : ℕ) : ℝ) ^ 16)) ^ ((2 * N) ^ 4) := by
      positivity
    have hnum_eq : Real.exp (-β * γ * (((2 * N) ^ 4 : ℕ) : ℝ)) =
        (Real.exp (-β * γ)) ^ ((2 * N) ^ 4) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hdiv_eq : (Real.exp (-β * γ)) ^ ((2 * N) ^ 4) /
        ((Real.exp (-48 * β * δ ^ 2)) / (((Nat.ceil (4 / δ) + 1 : ℕ) : ℝ) ^ 16)) ^ ((2 * N) ^ 4) =
        B ^ ((2 * N) ^ 4) := by
      rw [← div_pow]
      congr 1
      dsimp only [B]
      rw [div_div_eq_mul_div, mul_div_right_comm, ← Real.exp_sub]
      have : -β * γ - -48 * β * δ ^ 2 = 48 * β * δ ^ 2 - β * γ := by ring
      rw [this]; ring
    simp only [↓reduceIte]
    calc (∫ U, (∏ x : Torus4D N, singlePlaqLargeField γ (torusPlaqHolonomy U (x, o))) *
            torusWilsonWeight N β U ∂prodHaar (TorusLink N)) / torusWilsonZ N β
        ≤ Real.exp (-β * γ * (((2 * N) ^ 4 : ℕ) : ℝ)) / torusWilsonZ N β :=
          div_le_div_of_nonneg_right hnum_le (torusWilsonZ_pos N β).le
      _ ≤ Real.exp (-β * γ * (((2 * N) ^ 4 : ℕ) : ℝ)) /
            ((Real.exp (-48 * β * δ ^ 2)) / (((Nat.ceil (4 / δ) + 1 : ℕ) : ℝ) ^ 16)) ^ ((2 * N) ^ 4) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le hlb_pos hZ_lb
      _ = B ^ ((2 * N) ^ 4) := by rw [hnum_eq, hdiv_eq]
  have hchess := torus_chessboard_4d_indicator_rpow E hE_nonneg hE_CS true false hE_false Ω
  have hmatch : E (fun p => if p ∈ Ω then true else false) =
      torusWilsonExpect N β (largeFieldIndSameOrient N o γ Ω) := by
    unfold E torusPlaqExpect largeFieldIndSameOrient
    congr 1; funext U
    refine Finset.prod_congr rfl fun x _ => ?_
    by_cases hx : x ∈ Ω <;> simp [hx]
  rw [hmatch] at hchess
  set V : ℕ := (2 * N) ^ 4
  have hV_pos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr (pow_pos two_mul_pos_of_neZero 4)
  calc torusWilsonExpect N β (largeFieldIndSameOrient N o γ Ω)
      ≤ E (fun _ => true) ^ ((Ω.card : ℝ) / (V : ℝ)) := hchess
    _ ≤ (B ^ V) ^ ((Ω.card : ℝ) / (V : ℝ)) :=
        Real.rpow_le_rpow (hE_nonneg _) hE_true (div_nonneg (Nat.cast_nonneg _) hV_pos.le)
    _ = B ^ ((V : ℝ) * ((Ω.card : ℝ) / (V : ℝ))) := by
        rw [← Real.rpow_natCast B V, ← Real.rpow_mul hB_nonneg]
    _ = B ^ (Ω.card : ℝ) := by
        congr 1; field_simp [ne_of_gt hV_pos]
    _ = B ^ Ω.card := Real.rpow_natCast B Ω.card

/-- **Volume-Uniform 4D Chessboard Large-Field Suppression (Arbitrary Plaquette Set `Ω`):**
    for ANY `N ≥ 1`, `β > 0`, `γ > 0`, `δ > 0`, and ANY `Ω : Finset (TorusPlaq N)` across all 6 orientations:
    `torusWilsonExpect N β (largeFieldInd N γ Ω) ≤ (((Nat.ceil (4 / δ) + 1 : ℕ) : ℝ) ^ 16 * Real.exp (48 * β * δ ^ 2 - β * γ)) ^ ((Ω.card : ℝ) / 6)`.
    **COMPLETELY INDEPENDENT OF `N`!** -/
theorem torus_chessboard_large_field_arbitrary_set (N : ℕ) [NeZero (2 * N)]
    {β γ δ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (Ω : Finset (TorusPlaq N)) :
    torusWilsonExpect N β (largeFieldInd N γ Ω) ≤
      ((((Nat.ceil (4 / δ) + 1 : ℕ) : ℝ) ^ 16) * Real.exp (48 * β * δ ^ 2 - β * γ)) ^
        ((Ω.card : ℝ) / 6) := by
  set B : ℝ := (((Nat.ceil (4 / δ) + 1 : ℕ) : ℝ) ^ 16) * Real.exp (48 * β * δ ^ 2 - β * γ)
  have hB_nonneg : 0 ≤ B := by positivity
  have hP_nonneg : 0 ≤ torusWilsonExpect N β (largeFieldInd N γ Ω) := by
    unfold torusWilsonExpect
    exact div_nonneg (integral_nonneg fun U =>
      mul_nonneg (largeFieldInd_nonneg γ Ω U) (torusWilsonWeight_pos N β U).le)
      (torusWilsonZ_pos N β).le
  let slice (o : Orient4D) : Finset (Torus4D N) := (Ω.filter (fun p => p.2 = o)).image Prod.fst
  have hslice_bound : ∀ o : Orient4D,
      torusWilsonExpect N β (largeFieldInd N γ Ω) ≤ B ^ ((slice o).card : ℝ) := by
    intro o
    have hpt : ∀ U : TorusLink N → SU2,
        largeFieldInd N γ Ω U ≤ largeFieldIndSameOrient N o γ (slice o) U := by
      intro U
      have hsame_eq : largeFieldIndSameOrient N o γ (slice o) U =
          ∏ p ∈ Ω.filter (fun p => p.2 = o), singlePlaqLargeField γ (torusPlaqHolonomy U p) := by
        unfold largeFieldIndSameOrient
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        have hfilt : Finset.univ.filter (fun x : Torus4D N => x ∈ slice o) = slice o := by
          ext x; simp
        rw [hfilt]
        refine Finset.prod_bij (fun x _ => (x, o)) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [slice, Finset.mem_image, Finset.mem_filter] at hx
          rcases hx with ⟨⟨x', o'⟩, ⟨hmem, ho'⟩, rfl⟩
          subst ho'
          exact Finset.mem_filter.mpr ⟨hmem, rfl⟩
        · intro x₁ _ x₂ _ h; exact (Prod.mk.inj h).1
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hmem, ho⟩
          refine ⟨p.1, ?_, by cases p; simp only at ho; subst ho; rfl⟩
          exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hmem, ho⟩, rfl⟩
        · intro x _; rfl
      rw [hsame_eq]
      unfold largeFieldInd
      have hsplit : Ω = Ω.filter (fun p => p.2 = o) ∪ Ω.filter (fun p => p.2 ≠ o) := by
        ext p; simp; tauto
      have hdisj_f : Disjoint (Ω.filter (fun p => p.2 = o)) (Ω.filter (fun p => p.2 ≠ o)) := by
        rw [Finset.disjoint_left]; intro p h1 h2; simp at h1 h2; exact h2.2 h1.2
      conv_lhs => rw [hsplit, Finset.prod_union hdisj_f]
      have hrest_le : ∏ p ∈ Ω.filter (fun p => p.2 ≠ o), singlePlaqLargeField γ (torusPlaqHolonomy U p) ≤ 1 :=
        Finset.prod_le_one (fun p _ => singlePlaqLargeField_nonneg _ _) (fun p _ => singlePlaqLargeField_le_one _ _)
      have hkeep_nn : 0 ≤ ∏ p ∈ Ω.filter (fun p => p.2 = o), singlePlaqLargeField γ (torusPlaqHolonomy U p) :=
        Finset.prod_nonneg fun p _ => singlePlaqLargeField_nonneg _ _
      calc (∏ p ∈ Ω.filter (fun p => p.2 = o), singlePlaqLargeField γ (torusPlaqHolonomy U p)) *
              (∏ p ∈ Ω.filter (fun p => p.2 ≠ o), singlePlaqLargeField γ (torusPlaqHolonomy U p))
          ≤ (∏ p ∈ Ω.filter (fun p => p.2 = o), singlePlaqLargeField γ (torusPlaqHolonomy U p)) * 1 :=
            mul_le_mul_of_nonneg_left hrest_le hkeep_nn
        _ = ∏ p ∈ Ω.filter (fun p => p.2 = o), singlePlaqLargeField γ (torusPlaqHolonomy U p) := mul_one _
    have hmon : torusWilsonExpect N β (largeFieldInd N γ Ω) ≤
        torusWilsonExpect N β (largeFieldIndSameOrient N o γ (slice o)) := by
      unfold torusWilsonExpect
      refine div_le_div_of_nonneg_right ?_ (torusWilsonZ_pos N β).le
      have hint1 : Integrable (fun U => largeFieldInd N γ Ω U * torusWilsonWeight N β U) (prodHaar (TorusLink N)) := by
        refine Integrable.of_bound ((measurable_largeFieldInd γ Ω).mul (measurable_torusWilsonWeight N β)).aestronglyMeasurable
          (Real.exp (2 * |β| * (Fintype.card (TorusPlaq N) : ℝ))) (Filter.Eventually.of_forall fun U => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (largeFieldInd_nonneg _ _ _) (torusWilsonWeight_pos N β U).le)]
        calc largeFieldInd N γ Ω U * torusWilsonWeight N β U
            ≤ 1 * torusWilsonWeight N β U := mul_le_mul_of_nonneg_right (largeFieldInd_le_one _ _ _) (torusWilsonWeight_pos N β U).le
          _ = torusWilsonWeight N β U := one_mul _
          _ ≤ Real.exp (2 * |β| * (Fintype.card (TorusPlaq N) : ℝ)) := torusWilsonWeight_upper_bound_global N β U
      have hint2 : Integrable (fun U => largeFieldIndSameOrient N o γ (slice o) U * torusWilsonWeight N β U)
          (prodHaar (TorusLink N)) := by
        have hmeas2 : Measurable (largeFieldIndSameOrient N o γ (slice o)) := by
          unfold largeFieldIndSameOrient
          refine Finset.measurable_prod Finset.univ fun x _ => ?_
          by_cases hx : x ∈ slice o
          · simp only [hx, ↓reduceIte]; exact (measurable_singlePlaqLargeField γ).comp (measurable_torusPlaqHolonomy (x, o))
          · simp only [hx, ↓reduceIte]; exact measurable_const
        refine Integrable.of_bound (hmeas2.mul (measurable_torusWilsonWeight N β)).aestronglyMeasurable
          (Real.exp (2 * |β| * (Fintype.card (TorusPlaq N) : ℝ))) (Filter.Eventually.of_forall fun U => ?_)
        have hle1 : largeFieldIndSameOrient N o γ (slice o) U ≤ 1 :=
          Finset.prod_le_one (fun x _ => by split_ifs; exact singlePlaqLargeField_nonneg _ _; norm_num)
            (fun x _ => by split_ifs; exact singlePlaqLargeField_le_one _ _; norm_num)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (largeFieldIndSameOrient_nonneg _ _ _ _) (torusWilsonWeight_pos N β U).le)]
        calc largeFieldIndSameOrient N o γ (slice o) U * torusWilsonWeight N β U
            ≤ 1 * torusWilsonWeight N β U := mul_le_mul_of_nonneg_right hle1 (torusWilsonWeight_pos N β U).le
          _ = torusWilsonWeight N β U := one_mul _
          _ ≤ Real.exp (2 * |β| * (Fintype.card (TorusPlaq N) : ℝ)) := torusWilsonWeight_upper_bound_global N β U
      exact integral_mono hint1 hint2 fun U => mul_le_mul_of_nonneg_right (hpt U) (torusWilsonWeight_pos N β U).le
    calc torusWilsonExpect N β (largeFieldInd N γ Ω)
        ≤ torusWilsonExpect N β (largeFieldIndSameOrient N o γ (slice o)) := hmon
      _ ≤ B ^ (slice o).card := torus_chessboard_large_field_same_orient N hβ hγ hδ o (slice o)
      _ = B ^ ((slice o).card : ℝ) := (Real.rpow_natCast B _).symm
  let e : Fin 6 ≃ Orient4D := (Fintype.equivFinOfCardEq card_orient4D).symm
  have hsum_cards : (∑ i : Fin 6, ((slice (e i)).card : ℝ)) = (Ω.card : ℝ) := by
    have hnat : (∑ i : Fin 6, (slice (e i)).card) = Ω.card := by
      rw [Fintype.sum_equiv e _ (fun o => (slice o).card) (fun _ => rfl)]
      have hcard_eq : ∀ o : Orient4D, (slice o).card = (Ω.filter (fun p => p.2 = o)).card := by
        intro o
        dsimp only [slice]
        refine Finset.card_image_of_injOn ?_
        intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_filter.mp hp₁ with ⟨_, h1⟩
        rcases Finset.mem_filter.mp hp₂ with ⟨_, h2⟩
        exact Prod.ext heq (h1.trans h2.symm)
      simp_rw [hcard_eq]
      rw [← Finset.card_biUnion]
      · congr 1
        ext p; simp
      · intro o₁ _ o₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
    exact_mod_cast hnat
  have hmulti := multi_orient_chessboard_bound (m := 6) (by norm_num) hP_nonneg hB_nonneg
    (fun i : Fin 6 => ((slice (e i)).card : ℝ)) (fun i => hslice_bound (e i))
  simpa [hsum_cards] using hmulti

/-- Helper: at `δ = 1 / Real.sqrt (8 * β)` for `β ≥ 1`,
    `((Nat.ceil (4 / δ) + 1 : ℕ) : ℝ) ^ 16 ≤ 14 ^ 16 * β ^ 8` and `48 * β * δ ^ 2 = 6`. -/
lemma weak_coupling_delta_bounds {β : ℝ} (hβ : 1 ≤ β) :
    let δ : ℝ := 1 / Real.sqrt (8 * β)
    0 < δ ∧
    48 * β * δ ^ 2 = 6 ∧
    (((Nat.ceil (4 / δ) + 1 : ℕ) : ℝ) ^ 16) ≤ (14 : ℝ) ^ 16 * β ^ 8 := by
  intro δ
  have hβ_pos : 0 < β := by linarith
  have hsq_pos : 0 < Real.sqrt (8 * β) := Real.sqrt_pos.mpr (by linarith)
  have hδ_pos : 0 < δ := by positivity
  refine ⟨hδ_pos, ?_, ?_⟩
  · dsimp only [δ]
    rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
    field_simp [ne_of_gt hβ_pos]
    ring
  · have h4div : 4 / δ = 4 * Real.sqrt (8 * β) := by
      dsimp only [δ]; rw [one_div, div_inv_eq_mul]
    have hsqrt_le : Real.sqrt (8 * β) ≤ 3 * Real.sqrt β := by
      have h1 : Real.sqrt (8 * β) = Real.sqrt 8 * Real.sqrt β :=
        Real.sqrt_mul (by norm_num) β
      have h2 : Real.sqrt 8 ≤ 3 := by
        rw [Real.sqrt_le_iff]; norm_num
      rw [h1]
      exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg β)
    have hsqrt_ge1 : 1 ≤ Real.sqrt β := by
      rw [Real.le_sqrt (by norm_num) hβ_pos.le]; linarith
    have hceil_lt : (Nat.ceil (4 / δ) : ℝ) < 4 / δ + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hbase : ((Nat.ceil (4 / δ) + 1 : ℕ) : ℝ) ≤ 14 * Real.sqrt β := by
      push_cast
      linarith
    calc (((Nat.ceil (4 / δ) + 1 : ℕ) : ℝ) ^ 16)
        ≤ (14 * Real.sqrt β) ^ 16 := pow_le_pow_left₀ (by positivity) hbase 16
      _ = (14 : ℝ) ^ 16 * (Real.sqrt β ^ 2) ^ 8 := by rw [mul_pow, ← pow_mul]
      _ = (14 : ℝ) ^ 16 * β ^ 8 := by rw [Real.sq_sqrt hβ_pos.le]

/-- **Volume-Uniform 4D Weak-Coupling Large-Field Non-Percolation:**
    with explicit Balaban threshold `γ = (124 + 9 * Real.log β) / β`, for ALL `N ≥ 1`,
    ALL `β ≥ 1`, and ALL plaquette clusters `Ω : Finset (TorusPlaq N)` of size `k = Ω.card`:
      `(400 : ℝ) ^ Ω.card * torusWilsonExpect N β (largeFieldInd N ((124 + 9 * Real.log β) / β) Ω) ≤
        ((β : ℝ) ^ (-(1 / 6 : ℝ))) ^ Ω.card`.
    Decays geometrically in cluster size `k` AND vanishes as `β → ∞`, **uniformly in `N`**! -/
theorem torus_weak_coupling_large_field_nonpercolation (N : ℕ) [NeZero (2 * N)]
    {β : ℝ} (hβ : 1 ≤ β) (Ω : Finset (TorusPlaq N)) :
    (400 : ℝ) ^ Ω.card *
        torusWilsonExpect N β (largeFieldInd N ((124 + 9 * Real.log β) / β) Ω) ≤
      (β ^ (-(1 / 6 : ℝ))) ^ Ω.card := by
  have hβ_pos : 0 < β := by linarith
  have hlog_nn : 0 ≤ Real.log β := Real.log_nonneg hβ
  set γ : ℝ := (124 + 9 * Real.log β) / β
  have hγ_pos : 0 < γ := by positivity
  set δ : ℝ := 1 / Real.sqrt (8 * β)
  rcases weak_coupling_delta_bounds hβ with ⟨hδ_pos, h48, hceil16⟩
  have harb := torus_chessboard_large_field_arbitrary_set N hβ_pos hγ_pos hδ_pos Ω
  set B : ℝ := (((Nat.ceil (4 / δ) + 1 : ℕ) : ℝ) ^ 16) * Real.exp (48 * β * δ ^ 2 - β * γ)
  have hB_nonneg : 0 ≤ B := by positivity
  -- Show `B ≤ (1 / 400) ^ 6 * β ^ (-1 : ℝ)`
  have hβγ : β * γ = 124 + 9 * Real.log β := by
    dsimp only [γ]; field_simp [ne_of_gt hβ_pos]
  have hexp_split : Real.exp (48 * β * δ ^ 2 - β * γ) = Real.exp (-118) * β ^ (-9 : ℝ) := by
    rw [h48, hβγ]
    have hsub : (6 : ℝ) - (124 + 9 * Real.log β) = -118 + Real.log β * (-9 : ℝ) := by ring
    rw [hsub, Real.exp_add, ← Real.rpow_def_of_pos hβ_pos]
  have hconst_le : (400 : ℝ) ^ 6 * (14 : ℝ) ^ 16 ≤ Real.exp 118 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have h2pow : (2 : ℝ) ^ 118 ≤ Real.exp 118 := by
      calc (2 : ℝ) ^ 118 ≤ (Real.exp 1) ^ 118 := pow_le_pow_left₀ (by norm_num) h2e 118
        _ = Real.exp 118 := by rw [← Real.exp_nat_mul]; norm_num
    have hnum : (400 : ℝ) ^ 6 * (14 : ℝ) ^ 16 ≤ (2 : ℝ) ^ 118 := by norm_num
    exact hnum.trans h2pow
  have h14_le : (14 : ℝ) ^ 16 * Real.exp (-118) ≤ (1 / 400 : ℝ) ^ 6 := by
    have hpos : (0 : ℝ) < Real.exp 118 := Real.exp_pos 118
    rw [Real.exp_neg, div_pow, one_pow]
    have h1 : (14 : ℝ) ^ 16 * (Real.exp 118)⁻¹ = (14 : ℝ) ^ 16 / Real.exp 118 := by ring
    rw [h1, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < (400 : ℝ) ^ 6)]
    linarith
  have hB_le : B ≤ (1 / 400 : ℝ) ^ 6 * β ^ (-1 : ℝ) := by
    calc B = (((Nat.ceil (4 / δ) + 1 : ℕ) : ℝ) ^ 16) * (Real.exp (-118) * β ^ (-9 : ℝ)) := by
            dsimp only [B]; rw [hexp_split]
      _ ≤ ((14 : ℝ) ^ 16 * β ^ 8) * (Real.exp (-118) * β ^ (-9 : ℝ)) :=
            mul_le_mul_of_nonneg_right hceil16 (by positivity)
      _ = ((14 : ℝ) ^ 16 * Real.exp (-118)) * (β ^ (8 : ℝ) * β ^ (-9 : ℝ)) := by
            rw [← Real.rpow_natCast β 8]; ring
      _ = ((14 : ℝ) ^ 16 * Real.exp (-118)) * β ^ (-1 : ℝ) := by
            rw [← Real.rpow_add hβ_pos]; norm_num
      _ ≤ (1 / 400 : ℝ) ^ 6 * β ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_right h14_le (Real.rpow_nonneg hβ_pos.le _)
  have hrpow : B ^ ((Ω.card : ℝ) / 6) ≤
      ((1 / 400 : ℝ) ^ Ω.card) * (β ^ (-(1 / 6 : ℝ))) ^ Ω.card := by
    calc B ^ ((Ω.card : ℝ) / 6)
        ≤ ((1 / 400 : ℝ) ^ 6 * β ^ (-1 : ℝ)) ^ ((Ω.card : ℝ) / 6) :=
          Real.rpow_le_rpow hB_nonneg hB_le (by positivity)
      _ = ((1 / 400 : ℝ) ^ 6) ^ ((Ω.card : ℝ) / 6) * (β ^ (-1 : ℝ)) ^ ((Ω.card : ℝ) / 6) :=
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hβ_pos.le _)
      _ = ((1 / 400 : ℝ) ^ Ω.card) * (β ^ (-(1 / 6 : ℝ))) ^ Ω.card := by
          congr 1
          · rw [← Real.rpow_natCast (1 / 400 : ℝ) 6, ← Real.rpow_mul (by norm_num)]
            have h6 : ((6 : ℕ) : ℝ) * ((Ω.card : ℝ) / 6) = (Ω.card : ℝ) := by push_cast; ring
            rw [h6, Real.rpow_natCast]
          · rw [← Real.rpow_mul hβ_pos.le, ← Real.rpow_natCast (β ^ (-(1 / 6 : ℝ))) Ω.card,
                ← Real.rpow_mul hβ_pos.le]
            congr 1; ring
  calc (400 : ℝ) ^ Ω.card * torusWilsonExpect N β (largeFieldInd N γ Ω)
      ≤ (400 : ℝ) ^ Ω.card * B ^ ((Ω.card : ℝ) / 6) :=
        mul_le_mul_of_nonneg_left harb (by positivity)
    _ ≤ (400 : ℝ) ^ Ω.card * (((1 / 400 : ℝ) ^ Ω.card) * (β ^ (-(1 / 6 : ℝ))) ^ Ω.card) :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = ((400 : ℝ) * (1 / 400 : ℝ)) ^ Ω.card * (β ^ (-(1 / 6 : ℝ))) ^ Ω.card := by
        rw [← mul_assoc, ← mul_pow]
    _ = (β ^ (-(1 / 6 : ℝ))) ^ Ω.card := by norm_num

/-- **Unconditional Discharge of the Single-Plaquette Chessboard Hypothesis `hchess`:**
    for ANY fixed `γ > 0`, there exists an explicit `N`-independent `β₀ ≥ 1` such that
    for ALL `N ≥ 1`, ALL `β ≥ β₀`, and ALL single plaquettes `p : TorusPlaq N`:
      `torusWilsonExpect N β (largeFieldInd N γ {p}) ≤ Real.exp (-(β * γ / 2))`. -/
theorem torus_single_plaq_hchess_discharged {γ : ℝ} (hγ : 0 < γ) :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∀ (N : ℕ) [NeZero (2 * N)] (β : ℝ), β₀ ≤ β →
      ∀ p : TorusPlaq N,
        torusWilsonExpect N β (largeFieldInd N γ {p}) ≤ Real.exp (-(β * γ / 2)) := by
  let C : ℝ := (14 : ℝ) ^ 16 * (32 / γ) ^ 8
  have hC_pos : 0 < C := by positivity
  refine ⟨max 1 ((4 / γ) * (Real.log C + 6)), le_max_left _ _, ?_⟩
  intro N _ β hβ p
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hβ_pos : 0 < β := by linarith
  have hβ_log : (4 / γ) * (Real.log C + 6) ≤ β := (le_max_right _ _).trans hβ
  set δ : ℝ := 1 / Real.sqrt (8 * β)
  rcases weak_coupling_delta_bounds hβ1 with ⟨hδ_pos, h48, hceil16⟩
  -- Rewrite `largeFieldInd N γ {p}` as `largeFieldIndSameOrient N p.2 γ {p.1}`
  have heq_ind : largeFieldInd N γ {p} = largeFieldIndSameOrient N p.2 γ {p.1} := by
    funext U
    unfold largeFieldInd largeFieldIndSameOrient
    rw [Finset.prod_singleton, Finset.prod_ite, Finset.prod_const_one, mul_one]
    have hfilt : Finset.univ.filter (fun x : Torus4D N => x ∈ ({p.1} : Finset (Torus4D N))) = {p.1} := by
      ext x; simp
    rw [hfilt, Finset.prod_singleton]
  rw [heq_ind]
  have hsame := torus_chessboard_large_field_same_orient N hβ_pos hγ hδ_pos p.2 {p.1}
  simp only [Finset.card_singleton, pow_one] at hsame
  -- Bound `β ^ 8 ≤ (32 / γ) ^ 8 * Real.exp (β * γ / 4)` via `x ≤ exp x`
  have hβ8_le : β ^ 8 ≤ (32 / γ) ^ 8 * Real.exp (β * γ / 4) := by
    have h1 : β * γ / 32 ≤ Real.exp (β * γ / 32) := by
      linarith [Real.add_one_le_exp (β * γ / 32)]
    have h8 : (β * γ / 32) ^ 8 ≤ Real.exp (β * γ / 4) := by
      calc (β * γ / 32) ^ 8 ≤ (Real.exp (β * γ / 32)) ^ 8 :=
            pow_le_pow_left₀ (by positivity) h1 8
        _ = Real.exp (β * γ / 4) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hrew : β ^ 8 = (32 / γ) ^ 8 * (β * γ / 32) ^ 8 := by
      rw [← mul_pow]; congr 1; field_simp [ne_of_gt hγ]
    rw [hrew]
    exact mul_le_mul_of_nonneg_left h8 (by positivity)
  -- Bound `C * Real.exp 6 ≤ Real.exp (β * γ / 4)`
  have hC_exp : C * Real.exp 6 ≤ Real.exp (β * γ / 4) := by
    have harg : Real.log C + 6 ≤ β * γ / 4 := by
      have := mul_le_mul_of_nonneg_left hβ_log hγ.le
      have hmul : γ * ((4 / γ) * (Real.log C + 6)) = 4 * (Real.log C + 6) := by
        field_simp [ne_of_gt hγ]
      linarith
    calc C * Real.exp 6 = Real.exp (Real.log C) * Real.exp 6 := by rw [Real.exp_log hC_pos]
      _ = Real.exp (Real.log C + 6) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (β * γ / 4) := Real.exp_le_exp.mpr harg
  calc torusWilsonExpect N β (largeFieldIndSameOrient N p.2 γ {p.1})
      ≤ (((Nat.ceil (4 / δ) + 1 : ℕ) : ℝ) ^ 16) * Real.exp (48 * β * δ ^ 2 - β * γ) := hsame
    _ ≤ ((14 : ℝ) ^ 16 * β ^ 8) * Real.exp (6 - β * γ) := by
        rw [h48]; exact mul_le_mul_of_nonneg_right hceil16 (Real.exp_pos _).le
    _ ≤ ((14 : ℝ) ^ 16 * ((32 / γ) ^ 8 * Real.exp (β * γ / 4))) * Real.exp (6 - β * γ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ8_le (by positivity))
          (Real.exp_pos _).le
    _ = (C * Real.exp 6) * (Real.exp (β * γ / 4) * Real.exp (-β * γ)) := by
        dsimp only [C]
        have : Real.exp (6 - β * γ) = Real.exp 6 * Real.exp (-β * γ) := by
          have hsub : 6 - β * γ = 6 + (-β * γ) := by ring
          rw [hsub, Real.exp_add]
        rw [this]; ring
    _ ≤ Real.exp (β * γ / 4) * (Real.exp (β * γ / 4) * Real.exp (-β * γ)) :=
        mul_le_mul_of_nonneg_right hC_exp (by positivity)
    _ = Real.exp (-(β * γ / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- **Explicit `γ = 1 / 12` Specialization of `hchess` Discharge:**
    there exists an `N`-independent `β₀ ≥ 1` such that for all `N ≥ 1`, `β ≥ β₀`, and `p : TorusPlaq N`,
    `torusWilsonExpect N β (largeFieldInd N (1 / 12) {p}) ≤ Real.exp (-(β / 24))`. -/
theorem torus_single_plaq_hchess_discharged_one_twelfth :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∀ (N : ℕ) [NeZero (2 * N)] (β : ℝ), β₀ ≤ β →
      ∀ p : TorusPlaq N,
        torusWilsonExpect N β (largeFieldInd N (1 / 12) {p}) ≤ Real.exp (-(β / 24)) := by
  rcases torus_single_plaq_hchess_discharged (γ := 1 / 12) (by norm_num) with ⟨β₀, hβ₀, hbound⟩
  refine ⟨β₀, hβ₀, fun N _ β hβ p => ?_⟩
  have h := hbound N β hβ p
  have heq : -(β * (1 / 12 : ℝ) / 2) = -(β / 24) := by ring
  rwa [heq] at h

end VolumeUniformLargeField

end MathIR.YM.SU24DTorusReflectionPositivityAndLargeField

#print axioms MathIR.YM.SU24DTorusReflectionPositivityAndLargeField.torusWilsonZ_pos
#print axioms MathIR.YM.SU24DTorusReflectionPositivityAndLargeField.torusWilsonZ_lower_bound_per_site
#print axioms MathIR.YM.SU24DTorusReflectionPositivityAndLargeField.SU2.halfTr_mul_inv_eq_dot
#print axioms MathIR.YM.SU24DTorusReflectionPositivityAndLargeField.SU2.halfTr_cut_plaquette_halfLink_split
#print axioms MathIR.YM.SU24DTorusReflectionPositivityAndLargeField.measurePreserving_mul_inv_prod
#print axioms MathIR.YM.SU24DTorusReflectionPositivityAndLargeField.measurePreserving_swap_mul_inv_prod
#print axioms MathIR.YM.SU24DTorusReflectionPositivityAndLargeField.measurePreserving_prodHaar_halfLink_split
#print axioms MathIR.YM.SU24DTorusReflectionPositivityAndLargeField.torus_site_reflection_positive
#print axioms MathIR.YM.SU24DTorusReflectionPositivityAndLargeField.torus_site_reflection_cs
#print axioms MathIR.YM.SU24DTorusReflectionPositivityAndLargeField.torus4DWilsonOSForm
#print axioms MathIR.YM.SU24DTorusReflectionPositivityAndLargeField.torus_link_bisecting_reflection_positive
#print axioms MathIR.YM.SU24DTorusReflectionPositivityAndLargeField.torus_link_bisecting_reflection_cs
#print axioms MathIR.YM.SU24DTorusReflectionPositivityAndLargeField.torus_plaq_expect_reflect_cs
#print axioms MathIR.YM.SU24DTorusReflectionPositivityAndLargeField.torus_chessboard_large_field_same_orient
#print axioms MathIR.YM.SU24DTorusReflectionPositivityAndLargeField.torus_chessboard_large_field_arbitrary_set
#print axioms MathIR.YM.SU24DTorusReflectionPositivityAndLargeField.torus_weak_coupling_large_field_nonpercolation
#print axioms MathIR.YM.SU24DTorusReflectionPositivityAndLargeField.torus_single_plaq_hchess_discharged
#print axioms MathIR.YM.SU24DTorusReflectionPositivityAndLargeField.torus_single_plaq_hchess_discharged_one_twelfth
