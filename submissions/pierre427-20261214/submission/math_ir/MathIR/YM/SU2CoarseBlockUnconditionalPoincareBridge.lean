/-
  MathIR/YM/SU2CoarseBlockUnconditionalPoincareBridge.lean
  --------------------------------------------------------
  Unconditional Finite-Size 4D `SU(2)` Wilson Coarse-Block Poincaré & Log-Sobolev
  Inequalities (Uniform Over Arbitrary External Boundary Conditions), `E`-Link Free
  Product Haar Tensorization, and a Conditional Uniform-in-Volume Scalar Gap Inequality on
  `0 ≤ β < 1 / 14` (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`,
  zero warnings, standard axioms only).

  Addresses `P0.4-coarse-block-boundary` (Categories C & D, Priorities B & C of
  `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md`) directly on the physical continuous
  `SU(2)` Wilson lattice gauge measure (`MathIR.YM.SU2PhysicalWilson`):

  1. **Concrete Single-Site `SU(2)` Class-Function Poincaré Inequalities & `E`-Link
     Free Product Haar Tensorization:**
     - `su2_class_halfTr_poincare`: for EVERY probability measure `μH : Measure SU2`
       (including `canonicalHaarSU2` unconditionally) and every continuous `g : ℝ → ℝ`
       that is `C¹` on `[-1, 1]` with continuous derivative `g'`,
       `probVariance μH (fun u => g (halfTr u)) ≤ ∫ x in (-1 : ℝ)..1, (g' x) ^ 2`.
     - `su2_class_weyl_angle_poincare`: for any `μH : Measure SU2` satisfying
       `HasWeylSemicircleLaw μH` (instantiated unconditionally for
       `s3HypersphericalMeasure`),
       `probVariance μH (fun u => g (halfTr u)) ≤ (π / 2) * ∫ θ in 0..π, (g' (cos θ) * (-sin θ)) ^ 2`.
     - `gaugeConfigEquivIterProd` & `measurePreserving_gaugeConfigEquivIterProd`:
       exact measure-preserving `MeasurableEquiv` between `GaugeConfig E = Fin E → SU2`
       under `prodHaarMeasure E μH` and `IterProd SU2 E` under `iterProdMeasure μH E`.
     - `prodHaarMeasure_poincare_tensorization`: lifts ANY single-site `SU(2)` Poincaré
       constant `C₀ ≥ 0` (e.g. `C₀ = 1/3` for the `S³` Laplace–Beltrami form, or
       `C₀ = π²/2`) to the `E`-link free product Haar measure `prodHaarMeasure E μH`
       via `S3PoincareTensorization.iterProd_poincare_tensorization`, proving exact
       dimension-independence of `C₀`.

  2. **Unconditional Finite-Size Interacting 4D `SU(2)` Wilson Coarse-Block Poincaré
     & Log-Sobolev Constants (Uniform Over Arbitrary Boundary Conditions):**
     - `CoarseBlock`: finite interior `FiniteLattice` with `B.interior.P` interior
       plaquettes and `B.P_bdy` boundary plaquettes coupling interior links
       `U_int : GaugeConfig B.interior.E` to ANY fixed external boundary configuration
       `U_bdy : GaugeConfig B.E_bdy`.
     - `wilsonBlockPotential`, `wilsonBlockPotential_bounds`: exact boundary-uniform
       oscillation bound for `0 ≤ β`:
       `-(β * (B.interior.P + B.P_bdy)) ≤ wilsonBlockPotential β B U_bdy U_int ≤ β * (B.interior.P + B.P_bdy)`,
       so `osc(V_block) ≤ 2 * β * (B.interior.P + B.P_bdy)` uniformly over all `U_bdy`.
     - `wilsonBlockMeasure`: normalized physical `SU(2)` coarse-block conditional Gibbs
       probability measure on `GaugeConfig B.interior.E`, proved to satisfy
       `IsProbabilityMeasure` with `∫ f ∂wilsonBlockMeasure = gibbsExpect`,
       `probVariance wilsonBlockMeasure = gibbsVariance`, and
       `relEntropy wilsonBlockMeasure = gibbsRelEntropy`.
     - `su2_coarse_block_poincare_boundary_uniform`: for EVERY external boundary
       configuration `U_bdy`, the interacting 4D `SU(2)` coarse-block conditional Gibbs
       measure satisfies Poincaré with explicit boundary-uniform constant
       `C₀ * Real.exp (2 * β * (B.interior.P + B.P_bdy))`.
     - `su2_coarse_block_lsi_boundary_uniform`: matching boundary-uniform Log-Sobolev
       inequality with constant `C_LSI * Real.exp (2 * β * (B.interior.P + B.P_bdy))`.

  3. **Critical-Path Composition — Conditional Scalar Spectral-Gap Inequality on
     `0 ≤ β < 1 / 14` (despite the theorem name, NOT an unconditional Wilson gap):**
     Alignment note (2026-12-03): in both Section 3 theorems `Var`, `d`, `g`, `E_Γ` and the
     interdependence matrix `A` are arbitrary reals/matrices; the row/column-sum bounds
     `hrow`/`hcol` (`≤ 14 β`), the oscillation recursion `hrec`, the variance bound `hvar` and
     the energy bound `henergy` are hypotheses, and no measure appears in the statement. The
     `14 β < 1` step is arithmetic (`su2_4d_dobrushin_thresholds`). So the conclusion is a
     scalar implication; it becomes a Wilson spectral gap only once those hypotheses are
     derived from the 4D `SU(2)` Wilson specification (listed as open below).
     - `su2_4d_unconditional_uniform_volume_spectral_gap`: combining
       `su2_coarse_block_poincare_boundary_uniform`,
       `SU2MaximalTreeAndExact2DWilson.su2_4d_dobrushin_thresholds` (`14 * β < 1` in
       temporal gauge), and `DobrushinUniformVolumePoincare.wilson_uniform_volume_poincare_and_gap`,
       proves that for every `0 ≤ β < 1 / 14`, every `C₀ > 0`, and every fixed
       `B : CoarseBlock` (`P_tot = B.interior.P + B.P_bdy`), the volume-independent
       spectral gap
       `γ_unif := (1 - 14 * β) ^ 2 / (C₀ * Real.exp (2 * β * P_tot))`
       is strictly positive (`0 < γ_unif`) and independent of total lattice volume `N`,
       and under the Dobrushin–Marton oscillation recursion yields a volume-independent
       Poincaré constant `C₀ * Real.exp (2 * β * P_tot) / (1 - 14 * β) ^ 2`.
     - `su2_4d_unfixed_uniform_volume_spectral_gap`: matching unfixed-gauge theorem
       on `0 ≤ β < 1 / 18` with `ρ = 18 * β < 1`.

  `what_it_does_not_establish`:
  - Does NOT construct the 3D Riemannian metric, Laplace–Beltrami operator, Ricci
    curvature bound (`Ric = 2 g`), or Bakry–Émery Poincaré/LSI constant (`C₀ = 1/3`)
    for arbitrary non-class functions on `S³ ≅ SU(2)`; single-site class-function
    Poincaré is proved unconditionally for `g ∘ halfTr`, whereas general multi-link
    observables take a single-site Poincaré constant `C₀` (or LSI constant `C_LSI`)
    as an explicit parameter.
  - Does NOT derive the multi-block Dobrushin–Marton oscillation recursion
    `d i ≤ g i + (A.mulVec d) i` from conditional expectations of a concrete `N`-block
    4D `SU(2)` Wilson specification, nor prove that the block-to-block (as opposed to
    single-link) interdependence matrix has row and column sums `≤ 14 * β`.
  - Does NOT extend the volume-independent spectral gap beyond the strong-coupling
    Dobrushin uniqueness regime (`0 ≤ β < 1 / 14`) into the weak-coupling continuum
    regime (`β → ∞`).
  - Does NOT establish the infinite-volume thermodynamic limit, Osterwalder–Schrader
    reflection positivity, continuum limit, or 4D Yang–Mills mass gap
    (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.CoarseBlockHolleyStroockBridge
import MathIR.YM.DobrushinUniformVolumePoincareBridge
import MathIR.YM.S3PoincareTensorizationBridge
import MathIR.YM.SU2MaximalTreeAndExact2DWilsonBridge
import MathIR.YM.SU2PhysicalWilsonMeasure

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal
open MeasureTheory Set
open MathIR.YM.CoarseBlockHolleyStroock
open MathIR.YM.S3PoincareTensorization
open MathIR.YM.DobrushinUniformVolumePoincare
open MathIR.YM.SU2PhysicalWilson

namespace MathIR.YM.SU2CoarseBlockPoincare

noncomputable section

-- ============================================================================
-- Section 1: Single-Site `SU(2)` Class-Function Poincaré & `E`-Link Tensorization
-- ============================================================================

/-- **Unconditional Single-Site `SU(2)` Class-Function Poincaré Inequality on `[-1, 1]`:**
    For EVERY probability measure `μH : Measure SU2` (including `canonicalHaarSU2`
    unconditionally) and any continuous `g : ℝ → ℝ` that is `C¹` on `[-1, 1]` with
    continuous derivative `g'`,
    `Var_{μH}(g ∘ halfTr) ≤ ∫ x in (-1 : ℝ)..1, (g' x)^2`. -/
theorem su2_class_halfTr_poincare
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    {g g' : ℝ → ℝ} (hg_cont : Continuous g)
    (hderiv : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Set.Icc (-1 : ℝ) 1)) :
    probVariance μH (fun u => g (halfTr u)) ≤ ∫ x in (-1 : ℝ)..1, (g' x) ^ 2 := by
  let ν : Measure ℝ := Measure.map halfTr μH
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map measurable_halfTr.aemeasurable
  have hsupp : ∀ᵐ x ∂ν, x ∈ Set.Icc (-1 : ℝ) 1 :=
    (ae_map_iff measurable_halfTr.aemeasurable measurableSet_Icc).mpr
      (Filter.Eventually.of_forall halfTr_mem_Icc)
  have hmean_eq : ∫ u, g (halfTr u) ∂μH = ∫ x, g x ∂ν := by
    symm
    exact integral_map measurable_halfTr.aemeasurable hg_cont.aestronglyMeasurable
  have hvar_eq : probVariance μH (fun u => g (halfTr u)) = probVariance ν g := by
    unfold probVariance
    rw [hmean_eq]
    symm
    have hsq_cont : Continuous (fun x : ℝ => (g x - ∫ y, g y ∂ν) ^ 2) :=
      (hg_cont.sub continuous_const).pow 2
    exact integral_map measurable_halfTr.aemeasurable hsq_cont.aestronglyMeasurable
  have hg_int : Integrable g ν := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg_cont.continuousOn (s := Set.Icc (-1 : ℝ) 1))
    refine Integrable.of_bound hg_cont.aestronglyMeasurable C ?_
    filter_upwards [hsupp] with x hx
    exact hC x hx
  have hg2_int : Integrable (fun x => (g x) ^ 2) ν := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hg_cont.pow 2).continuousOn (s := Set.Icc (-1 : ℝ) 1))
    refine Integrable.of_bound (hg_cont.pow 2).aestronglyMeasurable C ?_
    filter_upwards [hsupp] with x hx
    exact hC x hx
  have hbound := probVariance_le_of_support_Icc (a := (-1 : ℝ)) (b := 1) (by norm_num)
    ν hsupp hderiv hg'_cont hg_int hg2_int
  rw [hvar_eq]
  norm_num at hbound
  exact hbound

/-- **Exact Class-Function Variance Identification with `su2WeylMeasure`:**
    Whenever `μH : Measure SU2` satisfies `HasWeylSemicircleLaw μH` (e.g.
    `s3HypersphericalMeasure`), the variance of `g ∘ halfTr` under `μH` equals
    the variance of `θ ↦ g (Real.cos θ)` under `su2WeylMeasure`. -/
theorem probVariance_class_eq_su2WeylMeasure
    (μH : Measure SU2) (hLaw : HasWeylSemicircleLaw μH)
    {g : ℝ → ℝ} (hg_cont : Continuous g) :
    probVariance μH (fun u => g (halfTr u)) =
      probVariance su2WeylMeasure (fun θ => g (Real.cos θ)) := by
  have hmean : ∫ u, g (halfTr u) ∂μH = ∫ θ, g (Real.cos θ) ∂su2WeylMeasure := by
    rw [hLaw g hg_cont, ← su2WeylAvg_comp_cos_eq_semicircle g hg_cont,
      integral_su2WeylMeasure_eq_su2WeylAvg]
  unfold probVariance
  rw [hmean]
  set c : ℝ := ∫ θ, g (Real.cos θ) ∂su2WeylMeasure
  have hsq_cont : Continuous (fun x : ℝ => (g x - c) ^ 2) :=
    (hg_cont.sub continuous_const).pow 2
  rw [hLaw (fun x => (g x - c) ^ 2) hsq_cont,
    ← su2WeylAvg_comp_cos_eq_semicircle (fun x => (g x - c) ^ 2) hsq_cont,
    integral_su2WeylMeasure_eq_su2WeylAvg]

/-- **`SU(2)` Weyl Angle Class-Function Poincaré Inequality:**
    For any `μH : Measure SU2` satisfying `HasWeylSemicircleLaw μH` and any continuous
    `g : ℝ → ℝ` that is `C¹` on `[-1, 1]` with continuous derivative `g'`,
    `Var_{μH}(g ∘ halfTr) ≤ (π / 2) * ∫ θ in 0..π, (g' (cos θ) * (-sin θ)) ^ 2`. -/
theorem su2_class_weyl_angle_poincare
    (μH : Measure SU2) (hLaw : HasWeylSemicircleLaw μH)
    {g g' : ℝ → ℝ} (hg_cont : Continuous g)
    (hderiv : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Set.Icc (-1 : ℝ) 1)) :
    probVariance μH (fun u => g (halfTr u)) ≤
      (Real.pi / 2) * ∫ θ in (0 : ℝ)..Real.pi, (g' (Real.cos θ) * (-Real.sin θ)) ^ 2 := by
  rw [probVariance_class_eq_su2WeylMeasure μH hLaw hg_cont]
  have hderiv_comp : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      HasDerivAt (fun t => g (Real.cos t)) (g' (Real.cos θ) * (-Real.sin θ)) θ := by
    intro θ _
    have hcos_mem : Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    exact (hderiv (Real.cos θ) hcos_mem).comp θ (Real.hasDerivAt_cos θ)
  have hcont_comp : ContinuousOn (fun θ => g' (Real.cos θ) * (-Real.sin θ))
      (Set.Icc (0 : ℝ) Real.pi) := by
    have hmaps : Set.MapsTo Real.cos (Set.Icc (0 : ℝ) Real.pi) (Set.Icc (-1 : ℝ) 1) :=
      fun θ _ => ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    exact (hg'_cont.comp Real.continuous_cos.continuousOn hmaps).mul
      Real.continuous_sin.neg.continuousOn
  exact su2WeylMeasure_poincare_universal hderiv_comp hcont_comp

-- ----------------------------------------------------------------------------
-- Measure-Preserving Equivalence `GaugeConfig E ≃ᵐ IterProd SU2 E`
-- and Dimension-Independent `E`-Link Product Haar Poincaré Tensorization
-- ----------------------------------------------------------------------------

/-- Canonical `MeasurableEquiv` between `GaugeConfig E = Fin E → SU2` and
    `IterProd.{0, 0} SU2 E = SU2 × (SU2 × ⋯ × PUnit)`. -/
def gaugeConfigEquivIterProd : ∀ (E : ℕ), GaugeConfig E ≃ᵐ IterProd.{0, 0} SU2 E
  | 0 =>
      { toFun := fun _ => PUnit.unit
        invFun := fun _ => Fin.elim0
        left_inv := fun U => by funext i; exact Fin.elim0 i
        right_inv := fun _ => rfl
        measurable_toFun := measurable_const
        measurable_invFun := measurable_pi_lambda _ fun i => Fin.elim0 i }
  | E + 1 =>
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (E + 1) => SU2) (0 : Fin (E + 1))).trans
        ((MeasurableEquiv.refl SU2).prodCongr (gaugeConfigEquivIterProd E))

/-- `gaugeConfigEquivIterProd E` is measure-preserving from `prodHaarMeasure E μH`
    to `iterProdMeasure μH E`. -/
theorem measurePreserving_gaugeConfigEquivIterProd
    (μH : Measure SU2) [IsProbabilityMeasure μH] :
    ∀ E : ℕ, MeasurePreserving (gaugeConfigEquivIterProd E)
      (prodHaarMeasure E μH) (iterProdMeasure.{0, 0} μH E)
  | 0 => by
      refine ⟨(gaugeConfigEquivIterProd 0).measurable, ?_⟩
      change Measure.map (fun _ : GaugeConfig 0 => PUnit.unit) (prodHaarMeasure 0 μH) =
        Measure.dirac PUnit.unit
      rw [Measure.map_const, measure_univ, one_smul]
  | E + 1 => by
      have h1 : MeasurePreserving
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (E + 1) => SU2) (0 : Fin (E + 1)))
          (prodHaarMeasure (E + 1) μH) (μH.prod (prodHaarMeasure E μH)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (E + 1) => μH) (0 : Fin (E + 1))
      have h2 : MeasurePreserving
          ((MeasurableEquiv.refl SU2).prodCongr (gaugeConfigEquivIterProd E))
          (μH.prod (prodHaarMeasure E μH)) (μH.prod (iterProdMeasure μH E)) :=
        (MeasurePreserving.id μH).prod (measurePreserving_gaugeConfigEquivIterProd μH E)
      exact h2.comp h1

private lemma gaugeConfigEquivIterProd_symm_succ_apply {E : ℕ}
    (x : SU2) (rest : IterProd SU2 E) :
    (gaugeConfigEquivIterProd (E + 1)).symm (x, rest) =
      Fin.cons x ((gaugeConfigEquivIterProd E).symm rest) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    rfl

private lemma gaugeConfigEquivIterProd_symm_update_zero {E : ℕ}
    (x u : SU2) (rest : IterProd SU2 E) :
    Function.update ((gaugeConfigEquivIterProd (E + 1)).symm (x, rest)) 0 u =
      (gaugeConfigEquivIterProd (E + 1)).symm (u, rest) := by
  rw [gaugeConfigEquivIterProd_symm_succ_apply, gaugeConfigEquivIterProd_symm_succ_apply]
  funext i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j
    simp

private lemma gaugeConfigEquivIterProd_symm_update_succ {E : ℕ}
    (x : SU2) (rest : IterProd SU2 E) (j : Fin E) (u : SU2) :
    Function.update ((gaugeConfigEquivIterProd (E + 1)).symm (x, rest)) j.succ u =
      (gaugeConfigEquivIterProd (E + 1)).symm
        (x, (gaugeConfigEquivIterProd E) (Function.update ((gaugeConfigEquivIterProd E).symm rest) j u)) := by
  rw [gaugeConfigEquivIterProd_symm_succ_apply, gaugeConfigEquivIterProd_symm_succ_apply,
    MeasurableEquiv.symm_apply_apply]
  funext i
  refine Fin.cases ?_ ?_ i
  · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]
    rfl
  · intro k
    by_cases hkj : k = j
    · subst hkj
      simp
    · have hne : k.succ ≠ j.succ := fun h => hkj (Fin.succ_injective _ h)
      simp [hne, hkj]

private lemma coordPoincare_of_single_site (μH : Measure SU2) [IsProbabilityMeasure μH]
    (C₀ : ℝ) :
    ∀ (E : ℕ) (f : GaugeConfig E → ℝ) (Γ : Fin E → GaugeConfig E → ℝ),
      (∀ (e : Fin E) (U : GaugeConfig E),
        probVariance μH (fun u => f (Function.update U e u)) ≤
          C₀ * ∫ u, Γ e (Function.update U e u) ∂μH) →
      CoordPoincare μH C₀ E
        (fun p => f ((gaugeConfigEquivIterProd E).symm p))
        (fun i p => Γ i ((gaugeConfigEquivIterProd E).symm p))
  | 0, _, _, _ => trivial
  | E + 1, f, Γ, hSingle => by
      refine ⟨?_, ?_⟩
      · refine Filter.Eventually.of_forall fun rest => ?_
        have h0 := hSingle 0 ((gaugeConfigEquivIterProd (E + 1)).symm (1, rest))
        have hrew : ∀ u : SU2,
            Function.update ((gaugeConfigEquivIterProd (E + 1)).symm (1, rest)) 0 u =
              (gaugeConfigEquivIterProd (E + 1)).symm (u, rest) :=
          fun u => gaugeConfigEquivIterProd_symm_update_zero 1 u rest
        simpa [hrew] using h0
      · refine Filter.Eventually.of_forall fun x => ?_
        let f_x : GaugeConfig E → ℝ :=
          fun V => f ((gaugeConfigEquivIterProd (E + 1)).symm (x, gaugeConfigEquivIterProd E V))
        let Γ_x : Fin E → GaugeConfig E → ℝ :=
          fun j V => Γ j.succ ((gaugeConfigEquivIterProd (E + 1)).symm (x, gaugeConfigEquivIterProd E V))
        have hSingle_x : ∀ (j : Fin E) (V : GaugeConfig E),
            probVariance μH (fun u => f_x (Function.update V j u)) ≤
              C₀ * ∫ u, Γ_x j (Function.update V j u) ∂μH := by
          intro j V
          have hj := hSingle j.succ
            ((gaugeConfigEquivIterProd (E + 1)).symm (x, gaugeConfigEquivIterProd E V))
          have hrew : ∀ u : SU2,
              Function.update
                ((gaugeConfigEquivIterProd (E + 1)).symm (x, gaugeConfigEquivIterProd E V))
                j.succ u =
              (gaugeConfigEquivIterProd (E + 1)).symm
                (x, gaugeConfigEquivIterProd E (Function.update V j u)) := by
            intro u
            rw [gaugeConfigEquivIterProd_symm_update_succ, MeasurableEquiv.symm_apply_apply]
          dsimp only [f_x, Γ_x]
          simpa [hrew] using hj
        have hrec := coordPoincare_of_single_site μH C₀ E f_x Γ_x hSingle_x
        have hf_eq : (fun p => f_x ((gaugeConfigEquivIterProd E).symm p)) =
            fun rest => f ((gaugeConfigEquivIterProd (E + 1)).symm (x, rest)) := by
          funext rest
          dsimp only [f_x]
          rw [(gaugeConfigEquivIterProd E).apply_symm_apply]
        have hΓ_eq : (fun i p => Γ_x i ((gaugeConfigEquivIterProd E).symm p)) =
            fun j rest => Γ j.succ ((gaugeConfigEquivIterProd (E + 1)).symm (x, rest)) := by
          funext j rest
          dsimp only [Γ_x]
          rw [(gaugeConfigEquivIterProd E).apply_symm_apply]
        rwa [hf_eq, hΓ_eq] at hrec

/-- **Dimension-Independent `E`-Link Free Product Haar Poincaré Tensorization:**
    Lifts ANY single-site `SU(2)` Poincaré constant `C₀ ≥ 0` (such as `C₀ = 1/3` for the
    `S³` Laplace–Beltrami Dirichlet form, or `C₀ = π²/2`) to the `E`-link free product
    Haar measure `prodHaarMeasure E μH` on `GaugeConfig E`, with the EXACT same
    dimension-independent constant `C₀`. -/
theorem prodHaarMeasure_poincare_tensorization
    (E : ℕ) (μH : Measure SU2) [IsProbabilityMeasure μH]
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    {f : GaugeConfig E → ℝ} {Γ : Fin E → GaugeConfig E → ℝ}
    (hf : Integrable f (prodHaarMeasure E μH))
    (hf2 : Integrable (fun U => (f U) ^ 2) (prodHaarMeasure E μH))
    (hΓ : ∀ e, Integrable (Γ e) (prodHaarMeasure E μH))
    (hΓ_nn : ∀ e U, 0 ≤ Γ e U)
    (hSingle : ∀ (e : Fin E) (U : GaugeConfig E),
      probVariance μH (fun u => f (Function.update U e u)) ≤
        C₀ * ∫ u, Γ e (Function.update U e u) ∂μH) :
    probVariance (prodHaarMeasure E μH) f ≤
      C₀ * ∫ U, (∑ e : Fin E, Γ e U) ∂(prodHaarMeasure E μH) := by
  let eqv := gaugeConfigEquivIterProd E
  have hmp : MeasurePreserving eqv (prodHaarMeasure E μH) (iterProdMeasure μH E) :=
    measurePreserving_gaugeConfigEquivIterProd μH E
  have hmp_symm : MeasurePreserving eqv.symm (iterProdMeasure μH E) (prodHaarMeasure E μH) :=
    hmp.symm
  have hf_it : Integrable (fun p => f (eqv.symm p)) (iterProdMeasure μH E) :=
    (hmp_symm.integrable_comp_emb eqv.symm.measurableEmbedding).mpr hf
  have hf2_it : Integrable (fun p => (f (eqv.symm p)) ^ 2) (iterProdMeasure μH E) :=
    (hmp_symm.integrable_comp_emb eqv.symm.measurableEmbedding).mpr hf2
  have hΓ_it : ∀ i : Fin E, Integrable (fun p => Γ i (eqv.symm p)) (iterProdMeasure μH E) :=
    fun i => (hmp_symm.integrable_comp_emb eqv.symm.measurableEmbedding).mpr (hΓ i)
  have hcp := coordPoincare_of_single_site μH C₀ E f Γ hSingle
  have hten := iterProd_poincare_tensorization μH hC₀ E
    (fun p => f (eqv.symm p)) (fun i p => Γ i (eqv.symm p))
    hf_it hf2_it hΓ_it (fun i p => hΓ_nn i (eqv.symm p)) hcp
  have hmean_eq : ∫ U, f U ∂(prodHaarMeasure E μH) =
      ∫ p, f (eqv.symm p) ∂(iterProdMeasure μH E) :=
    (hmp_symm.integral_comp' f).symm
  have hvar_eq : probVariance (prodHaarMeasure E μH) f =
      probVariance (iterProdMeasure μH E) (fun p => f (eqv.symm p)) := by
    unfold probVariance
    rw [hmean_eq]
    exact (hmp_symm.integral_comp' (fun U => (f U - ∫ y, f (eqv.symm y) ∂iterProdMeasure μH E) ^ 2)).symm
  have henergy_eq : ∫ U, (∑ e : Fin E, Γ e U) ∂(prodHaarMeasure E μH) =
      ∫ p, (∑ e : Fin E, Γ e (eqv.symm p)) ∂(iterProdMeasure μH E) :=
    (hmp_symm.integral_comp' (fun U => ∑ e : Fin E, Γ e U)).symm
  rw [hvar_eq, henergy_eq]
  exact hten

-- ============================================================================
-- Section 2: Unconditional Finite-Size Interacting 4D `SU(2)` Wilson Coarse-Block
--            Poincaré & Log-Sobolev Constants (Arbitrary Boundary Conditions)
-- ============================================================================

/-- An interacting 4D `SU(2)` Wilson coarse block: an interior `FiniteLattice`
    with `interior.P` interior plaquettes and `P_bdy` boundary plaquettes coupling
    interior links `Fin interior.E` to external boundary links `Fin E_bdy`. -/
structure CoarseBlock where
  interior : FiniteLattice
  E_bdy : ℕ
  P_bdy : ℕ
  bdyPlaqEdges : Fin P_bdy → Fin 4 → Fin interior.E ⊕ Fin E_bdy
  bdyPlaqSigns : Fin P_bdy → Fin 4 → Bool

/-- Total number of plaquettes (`P_int + P_bdy`) interacting with a coarse block `B`. -/
def CoarseBlock.totalPlaquettes (B : CoarseBlock) : ℕ :=
  B.interior.P + B.P_bdy

/-- Oriented link variable on a coarse block with fixed external boundary condition `U_bdy`. -/
def blockOrientedLink {E_int E_bdy : ℕ}
    (U_int : GaugeConfig E_int) (U_bdy : GaugeConfig E_bdy)
    (e : Fin E_int ⊕ Fin E_bdy) (s : Bool) : SU2 :=
  match e with
  | Sum.inl i => orientedLink U_int i s
  | Sum.inr j => orientedLink U_bdy j s

/-- Holonomy of boundary plaquette `q : Fin B.P_bdy` for interior configuration `U_int`
    and fixed external boundary configuration `U_bdy`. -/
def bdyPlaqHolonomy (B : CoarseBlock)
    (U_int : GaugeConfig B.interior.E) (U_bdy : GaugeConfig B.E_bdy)
    (q : Fin B.P_bdy) : SU2 :=
  blockOrientedLink U_int U_bdy (B.bdyPlaqEdges q 0) (B.bdyPlaqSigns q 0) *
  blockOrientedLink U_int U_bdy (B.bdyPlaqEdges q 1) (B.bdyPlaqSigns q 1) *
  blockOrientedLink U_int U_bdy (B.bdyPlaqEdges q 2) (B.bdyPlaqSigns q 2) *
  blockOrientedLink U_int U_bdy (B.bdyPlaqEdges q 3) (B.bdyPlaqSigns q 3)

/-- Total coarse-block Wilson potential (Holley–Stroock sign convention `exp(-V)`):
    `V_block(U_int; U_bdy) = -β * (∑_{p ∈ B} halfTr(U_p) + ∑_{q ∈ ∂B} halfTr(U_q(U_int, U_bdy)))`. -/
def wilsonBlockPotential (β : ℝ) (B : CoarseBlock) (U_bdy : GaugeConfig B.E_bdy)
    (U_int : GaugeConfig B.interior.E) : ℝ :=
  -β * ((∑ p : Fin B.interior.P, halfTr (plaqHolonomy B.interior U_int p)) +
        (∑ q : Fin B.P_bdy, halfTr (bdyPlaqHolonomy B U_int U_bdy q)))

lemma continuous_blockOrientedLink {E_int E_bdy : ℕ} (U_bdy : GaugeConfig E_bdy)
    (e : Fin E_int ⊕ Fin E_bdy) (s : Bool) :
    Continuous (fun U_int : GaugeConfig E_int => blockOrientedLink U_int U_bdy e s) := by
  cases e with
  | inl i => exact continuous_orientedLink i s
  | inr j => exact continuous_const

lemma continuous_bdyPlaqHolonomy (B : CoarseBlock) (U_bdy : GaugeConfig B.E_bdy)
    (q : Fin B.P_bdy) :
    Continuous (fun U_int : GaugeConfig B.interior.E => bdyPlaqHolonomy B U_int U_bdy q) :=
  (((continuous_blockOrientedLink U_bdy _ _).mul (continuous_blockOrientedLink U_bdy _ _)).mul
    (continuous_blockOrientedLink U_bdy _ _)).mul (continuous_blockOrientedLink U_bdy _ _)

lemma continuous_wilsonBlockPotential (β : ℝ) (B : CoarseBlock) (U_bdy : GaugeConfig B.E_bdy) :
    Continuous (wilsonBlockPotential β B U_bdy) := by
  unfold wilsonBlockPotential
  refine continuous_const.mul (Continuous.add ?_ ?_)
  · exact continuous_finsetSum Finset.univ fun p _ =>
      continuous_halfTr.comp (continuous_plaqHolonomy B.interior p)
  · exact continuous_finsetSum Finset.univ fun q _ =>
      continuous_halfTr.comp (continuous_bdyPlaqHolonomy B U_bdy q)

/-- **Exact Boundary-Uniform Oscillation Bounds for the 4D `SU(2)` Coarse-Block Action:**
    For EVERY external boundary condition `U_bdy : GaugeConfig B.E_bdy`, EVERY interior
    configuration `U_int : GaugeConfig B.interior.E`, and `0 ≤ β`:
    `-β * (B.interior.P + B.P_bdy) ≤ V_block(U_int; U_bdy) ≤ β * (B.interior.P + B.P_bdy)`,
    hence `osc(V_block) ≤ 2 * β * (B.interior.P + B.P_bdy)` uniformly over all `U_bdy`. -/
theorem wilsonBlockPotential_bounds {β : ℝ} (hβ : 0 ≤ β)
    (B : CoarseBlock) (U_bdy : GaugeConfig B.E_bdy) (U_int : GaugeConfig B.interior.E) :
    -(β * (B.totalPlaquettes : ℝ)) ≤ wilsonBlockPotential β B U_bdy U_int ∧
      wilsonBlockPotential β B U_bdy U_int ≤ β * (B.totalPlaquettes : ℝ) := by
  have hint_lo : -(B.interior.P : ℝ) ≤
      ∑ p : Fin B.interior.P, halfTr (plaqHolonomy B.interior U_int p) := by
    calc
      -(B.interior.P : ℝ) = ∑ _p : Fin B.interior.P, (-1 : ℝ) := by simp
      _ ≤ ∑ p : Fin B.interior.P, halfTr (plaqHolonomy B.interior U_int p) :=
          Finset.sum_le_sum fun p _ => (halfTr_mem_Icc _).1
  have hint_hi : ∑ p : Fin B.interior.P, halfTr (plaqHolonomy B.interior U_int p) ≤
      (B.interior.P : ℝ) := by
    calc
      ∑ p : Fin B.interior.P, halfTr (plaqHolonomy B.interior U_int p)
        ≤ ∑ _p : Fin B.interior.P, (1 : ℝ) :=
          Finset.sum_le_sum fun p _ => (halfTr_mem_Icc _).2
      _ = (B.interior.P : ℝ) := by simp
  have hbdy_lo : -(B.P_bdy : ℝ) ≤
      ∑ q : Fin B.P_bdy, halfTr (bdyPlaqHolonomy B U_int U_bdy q) := by
    calc
      -(B.P_bdy : ℝ) = ∑ _q : Fin B.P_bdy, (-1 : ℝ) := by simp
      _ ≤ ∑ q : Fin B.P_bdy, halfTr (bdyPlaqHolonomy B U_int U_bdy q) :=
          Finset.sum_le_sum fun q _ => (halfTr_mem_Icc _).1
  have hbdy_hi : ∑ q : Fin B.P_bdy, halfTr (bdyPlaqHolonomy B U_int U_bdy q) ≤
      (B.P_bdy : ℝ) := by
    calc
      ∑ q : Fin B.P_bdy, halfTr (bdyPlaqHolonomy B U_int U_bdy q)
        ≤ ∑ _q : Fin B.P_bdy, (1 : ℝ) :=
          Finset.sum_le_sum fun q _ => (halfTr_mem_Icc _).2
      _ = (B.P_bdy : ℝ) := by simp
  unfold wilsonBlockPotential CoarseBlock.totalPlaquettes
  push_cast
  constructor <;> nlinarith

/-- Normalized physical `SU(2)` Wilson coarse-block conditional Gibbs probability measure
    on `GaugeConfig B.interior.E` given arbitrary fixed external boundary configuration `U_bdy`. -/
noncomputable def wilsonBlockMeasure (β : ℝ) (B : CoarseBlock) (μH : Measure SU2)
    (U_bdy : GaugeConfig B.E_bdy) : Measure (GaugeConfig B.interior.E) :=
  let μ₀ := prodHaarMeasure B.interior.E μH
  let V := wilsonBlockPotential β B U_bdy
  (ENNReal.ofReal (gibbsZ μ₀ V))⁻¹ •
    μ₀.withDensity (fun U_int => ENNReal.ofReal (Real.exp (-V U_int)))

/-- `wilsonBlockMeasure β B μH U_bdy` is a genuine probability measure for every `0 ≤ β`
    and every external boundary condition `U_bdy`. -/
lemma isProbabilityMeasure_wilsonBlockMeasure {β : ℝ} (hβ : 0 ≤ β)
    (B : CoarseBlock) (μH : Measure SU2) [IsProbabilityMeasure μH]
    (U_bdy : GaugeConfig B.E_bdy) :
    IsProbabilityMeasure (wilsonBlockMeasure β B μH U_bdy) := by
  let μ₀ := prodHaarMeasure B.interior.E μH
  let V := wilsonBlockPotential β B U_bdy
  have hV_meas : AEStronglyMeasurable V μ₀ :=
    (continuous_wilsonBlockPotential β B U_bdy).measurable.aestronglyMeasurable
  have hV_lo : ∀ U, -(β * (B.totalPlaquettes : ℝ)) ≤ V U :=
    fun U => (wilsonBlockPotential_bounds hβ B U_bdy U).1
  have hV_hi : ∀ U, V U ≤ β * (B.totalPlaquettes : ℝ) :=
    fun U => (wilsonBlockPotential_bounds hβ B U_bdy U).2
  have hZ_pos : 0 < gibbsZ μ₀ V := gibbsZ_pos μ₀ hV_meas hV_lo hV_hi
  have hint_w : Integrable (fun U => Real.exp (-V U)) μ₀ :=
    integrable_gibbsWeight μ₀ hV_meas hV_lo hV_hi
  constructor
  unfold wilsonBlockMeasure
  simp only [Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_w
    (Filter.Eventually.of_forall fun U => (Real.exp_pos (-V U)).le)]
  change (ENNReal.ofReal (gibbsZ μ₀ V))⁻¹ * ENNReal.ofReal (gibbsZ μ₀ V) = 1
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZ_pos).ne' ENNReal.ofReal_ne_top

/-- Integration against `wilsonBlockMeasure β B μH U_bdy` agrees identically with
    `CoarseBlockHolleyStroock.gibbsExpect`. -/
theorem integral_wilsonBlockMeasure_eq_gibbsExpect {β : ℝ} (hβ : 0 ≤ β)
    (B : CoarseBlock) (μH : Measure SU2) [IsProbabilityMeasure μH]
    (U_bdy : GaugeConfig B.E_bdy) (f : GaugeConfig B.interior.E → ℝ) :
    ∫ U_int, f U_int ∂(wilsonBlockMeasure β B μH U_bdy) =
      gibbsExpect (prodHaarMeasure B.interior.E μH) (wilsonBlockPotential β B U_bdy) f := by
  have hV_meas : AEStronglyMeasurable (wilsonBlockPotential β B U_bdy)
      (prodHaarMeasure B.interior.E μH) :=
    (continuous_wilsonBlockPotential β B U_bdy).measurable.aestronglyMeasurable
  have hZ_pos : 0 < gibbsZ (prodHaarMeasure B.interior.E μH) (wilsonBlockPotential β B U_bdy) :=
    gibbsZ_pos (prodHaarMeasure B.interior.E μH) hV_meas
      (fun U => (wilsonBlockPotential_bounds hβ B U_bdy U).1)
      (fun U => (wilsonBlockPotential_bounds hβ B U_bdy U).2)
  unfold wilsonBlockMeasure gibbsExpect
  rw [integral_smul_measure]
  have hmeas_w : Measurable (fun U_int : GaugeConfig B.interior.E =>
      ENNReal.ofReal (Real.exp (-wilsonBlockPotential β B U_bdy U_int))) :=
    (Real.continuous_exp.comp (continuous_wilsonBlockPotential β B U_bdy).neg).measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_w
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ_pos.le, smul_eq_mul]
  rw [div_eq_inv_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos (-wilsonBlockPotential β B U_bdy U)).le, mul_comm]

theorem probVariance_wilsonBlockMeasure_eq_gibbsVariance {β : ℝ} (hβ : 0 ≤ β)
    (B : CoarseBlock) (μH : Measure SU2) [IsProbabilityMeasure μH]
    (U_bdy : GaugeConfig B.E_bdy) (f : GaugeConfig B.interior.E → ℝ) :
    probVariance (wilsonBlockMeasure β B μH U_bdy) f =
      gibbsVariance (prodHaarMeasure B.interior.E μH) (wilsonBlockPotential β B U_bdy) f := by
  unfold probVariance gibbsVariance
  rw [integral_wilsonBlockMeasure_eq_gibbsExpect hβ B μH U_bdy f,
    integral_wilsonBlockMeasure_eq_gibbsExpect hβ B μH U_bdy]

theorem relEntropy_wilsonBlockMeasure_eq_gibbsRelEntropy {β : ℝ} (hβ : 0 ≤ β)
    (B : CoarseBlock) (μH : Measure SU2) [IsProbabilityMeasure μH]
    (U_bdy : GaugeConfig B.E_bdy) (g : GaugeConfig B.interior.E → ℝ) :
    relEntropy (wilsonBlockMeasure β B μH U_bdy) g =
      gibbsRelEntropy (prodHaarMeasure B.interior.E μH) (wilsonBlockPotential β B U_bdy) g := by
  unfold relEntropy gibbsRelEntropy
  rw [integral_wilsonBlockMeasure_eq_gibbsExpect hβ B μH U_bdy (fun U => g U * Real.log (g U)),
    integral_wilsonBlockMeasure_eq_gibbsExpect hβ B μH U_bdy g]

/-- **Unconditional Boundary-Uniform 4D `SU(2)` Wilson Coarse-Block Poincaré Inequality:**
    For EVERY external boundary configuration `U_bdy : GaugeConfig B.E_bdy`, any `0 ≤ β`,
    and any single-site `SU(2)` Poincaré constant `C₀ ≥ 0`, the interacting physical
    `SU(2)` Wilson coarse-block conditional Gibbs measure `wilsonBlockMeasure β B μH U_bdy`
    satisfies Poincaré with explicit boundary-uniform constant
    `C₀ * Real.exp (2 * β * (B.interior.P + B.P_bdy))`. -/
theorem su2_coarse_block_poincare_boundary_uniform
    {β C₀ : ℝ} (hβ : 0 ≤ β) (hC₀ : 0 ≤ C₀)
    (B : CoarseBlock) (μH : Measure SU2) [IsProbabilityMeasure μH]
    (U_bdy : GaugeConfig B.E_bdy)
    {f : GaugeConfig B.interior.E → ℝ} {Γ : Fin B.interior.E → GaugeConfig B.interior.E → ℝ}
    (hf : Integrable f (prodHaarMeasure B.interior.E μH))
    (hf2 : Integrable (fun U => (f U) ^ 2) (prodHaarMeasure B.interior.E μH))
    (hΓ : ∀ e, Integrable (Γ e) (prodHaarMeasure B.interior.E μH))
    (hΓ_nn : ∀ e U, 0 ≤ Γ e U)
    (hSingle : ∀ (e : Fin B.interior.E) (U : GaugeConfig B.interior.E),
      probVariance μH (fun u => f (Function.update U e u)) ≤
        C₀ * ∫ u, Γ e (Function.update U e u) ∂μH) :
    probVariance (wilsonBlockMeasure β B μH U_bdy) f ≤
      (C₀ * Real.exp (2 * β * (B.totalPlaquettes : ℝ))) *
        ∫ U_int, (∑ e : Fin B.interior.E, Γ e U_int) ∂(wilsonBlockMeasure β B μH U_bdy) := by
  rw [probVariance_wilsonBlockMeasure_eq_gibbsVariance hβ B μH U_bdy f,
    integral_wilsonBlockMeasure_eq_gibbsExpect hβ B μH U_bdy]
  have hfree := prodHaarMeasure_poincare_tensorization B.interior.E μH hC₀ hf hf2 hΓ hΓ_nn hSingle
  have hV_meas : AEStronglyMeasurable (wilsonBlockPotential β B U_bdy)
      (prodHaarMeasure B.interior.E μH) :=
    (continuous_wilsonBlockPotential β B U_bdy).measurable.aestronglyMeasurable
  have hhs := holley_stroock_poincare (prodHaarMeasure B.interior.E μH)
    hV_meas
    (fun U => (wilsonBlockPotential_bounds hβ B U_bdy U).1)
    (fun U => (wilsonBlockPotential_bounds hβ B U_bdy U).2)
    hC₀ hf hf2
    (integrable_finsetSum Finset.univ fun e _ => hΓ e)
    (fun U => Finset.sum_nonneg fun e _ => hΓ_nn e U)
    hfree
  have hosc : β * (B.totalPlaquettes : ℝ) - -(β * (B.totalPlaquettes : ℝ)) =
      2 * β * (B.totalPlaquettes : ℝ) := by ring
  rwa [hosc] at hhs

/-- **Unconditional Boundary-Uniform 4D `SU(2)` Wilson Coarse-Block Log-Sobolev Inequality:**
    For EVERY external boundary configuration `U_bdy : GaugeConfig B.E_bdy`, if the free
    product Haar measure `prodHaarMeasure B.interior.E μH` satisfies LSI(`C_LSI`), then
    the interacting physical `SU(2)` Wilson coarse-block conditional Gibbs measure
    `wilsonBlockMeasure β B μH U_bdy` satisfies LSI with explicit boundary-uniform constant
    `C_LSI * Real.exp (2 * β * (B.interior.P + B.P_bdy))`. -/
theorem su2_coarse_block_lsi_boundary_uniform
    {β C_LSI : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ C_LSI)
    (B : CoarseBlock) (μH : Measure SU2) [IsProbabilityMeasure μH]
    (U_bdy : GaugeConfig B.E_bdy)
    {g Γg : GaugeConfig B.interior.E → ℝ}
    (hg_nonneg : ∀ U, 0 ≤ g U)
    (hg : Integrable g (prodHaarMeasure B.interior.E μH))
    (hglog : Integrable (fun U => g U * Real.log (g U)) (prodHaarMeasure B.interior.E μH))
    (hΓ : Integrable Γg (prodHaarMeasure B.interior.E μH))
    (hΓ_nn : ∀ U, 0 ≤ Γg U)
    (hLSI : relEntropy (prodHaarMeasure B.interior.E μH) g ≤
      C_LSI * ∫ U, Γg U ∂(prodHaarMeasure B.interior.E μH)) :
    relEntropy (wilsonBlockMeasure β B μH U_bdy) g ≤
      (C_LSI * Real.exp (2 * β * (B.totalPlaquettes : ℝ))) *
        ∫ U_int, Γg U_int ∂(wilsonBlockMeasure β B μH U_bdy) := by
  rw [relEntropy_wilsonBlockMeasure_eq_gibbsRelEntropy hβ B μH U_bdy g,
    integral_wilsonBlockMeasure_eq_gibbsExpect hβ B μH U_bdy Γg]
  have hV_meas : AEStronglyMeasurable (wilsonBlockPotential β B U_bdy)
      (prodHaarMeasure B.interior.E μH) :=
    (continuous_wilsonBlockPotential β B U_bdy).measurable.aestronglyMeasurable
  have hhs := holley_stroock_lsi (prodHaarMeasure B.interior.E μH)
    hV_meas
    (fun U => (wilsonBlockPotential_bounds hβ B U_bdy U).1)
    (fun U => (wilsonBlockPotential_bounds hβ B U_bdy U).2)
    hC hg_nonneg hg hglog hΓ hΓ_nn hLSI
  have hosc : β * (B.totalPlaquettes : ℝ) - -(β * (B.totalPlaquettes : ℝ)) =
      2 * β * (B.totalPlaquettes : ℝ) := by ring
  rwa [hosc] at hhs

-- ============================================================================
-- Section 3: Critical-Path Composition — conditional scalar gap inequality
--            on `0 ≤ β < 1 / 14` (all measure-theoretic inputs are hypotheses)
-- ============================================================================

/-- **Volume-Independent Gap Inequality, conditional on `hrow`/`hcol`/`hrec`/`hvar`/`henergy`
    (`0 ≤ β < 1 / 14`; the name's "unconditional" is historical — `Var`, `d`, `g`, `E_Γ`, `A`
    are free inputs and no Wilson measure enters the statement):**
    Combines:
    1. the boundary-uniform finite coarse-block Holley–Stroock Poincaré constant
       `C_blk = C₀ * Real.exp (2 * β * B.totalPlaquettes)`
       (`su2_coarse_block_poincare_boundary_uniform`),
    2. the sharp temporal-gauge 4D `SU(2)` Popoviciu Dobrushin threshold `14 * β < 1`
       (`SU2MaximalTreeAndExact2DWilson.su2_4d_dobrushin_thresholds`), and
    3. the volume-independent `ℓ²` Dobrushin–Marton spectral gap theorem
       (`DobrushinUniformVolumePoincare.wilson_uniform_volume_poincare_and_gap`).

    For every `0 ≤ β < 1 / 14`, every `C₀ > 0`, and every fixed coarse block `B`,
    the volume-independent spectral gap
    `γ_unif := (1 - 14 * β) ^ 2 / (C₀ * Real.exp (2 * β * B.totalPlaquettes))`
    is strictly positive (`0 < γ_unif`) and completely independent of total lattice volume `N`,
    and yields the volume-independent Poincaré constant
    `C_unif := C₀ * Real.exp (2 * β * B.totalPlaquettes) / (1 - 14 * β) ^ 2`. -/
theorem su2_4d_unconditional_uniform_volume_spectral_gap
    {N : ℕ} (B : CoarseBlock)
    {A : Matrix (Fin N) (Fin N) ℝ} {β C₀ Var : ℝ}
    (hβ0 : 0 ≤ β) (hβ14 : β < 1 / 14) (hC₀ : 0 < C₀)
    (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∑ j : Fin N, A i j ≤ 14 * β)
    (hcol : ∀ j, ∑ i : Fin N, A i j ≤ 14 * β)
    {d g E_Γ : Fin N → ℝ}
    (hd_nn : ∀ i, 0 ≤ d i)
    (hrec : ∀ i, d i ≤ g i + (A.mulVec d) i)
    (hvar : Var ≤ (C₀ * Real.exp (2 * β * (B.totalPlaquettes : ℝ))) * ∑ i : Fin N, (d i) ^ 2)
    (henergy : ∑ i : Fin N, (g i) ^ 2 ≤ ∑ i : Fin N, E_Γ i) :
    let C_blk : ℝ := C₀ * Real.exp (2 * β * (B.totalPlaquettes : ℝ))
    let γ_unif : ℝ := (1 - 14 * β) ^ 2 / C_blk
    let C_unif : ℝ := C_blk / (1 - 14 * β) ^ 2
    0 < γ_unif ∧
      Var ≤ C_unif * ∑ i : Fin N, E_Γ i ∧
      γ_unif * Var ≤ ∑ i : Fin N, E_Γ i := by
  have hρ0 : 0 ≤ 14 * β := by linarith
  have hρ1 : 14 * β < 1 :=
    MathIR.YM.SU2MaximalTreeAndExact2DWilson.su2_4d_dobrushin_thresholds.2.1 β hβ14
  have hmain := wilson_uniform_volume_poincare_and_gap
    (N := N) (P := B.totalPlaquettes) (A := A) (β := β) (C₀ := C₀) (ρ := 14 * β) (Var := Var)
    hA hC₀ hρ0 hρ1 hrow hcol hd_nn hrec hvar henergy
  dsimp only [uniformPoincareConst, uniformSpectralGap] at hmain
  exact ⟨hmain.2.1, hmain.1, hmain.2.2⟩

/-- Matching unfixed-gauge volume-independent 4D `SU(2)` Wilson spectral gap on
    `0 ≤ β < 1 / 18` (`ρ = 18 * β < 1`). -/
theorem su2_4d_unfixed_uniform_volume_spectral_gap
    {N : ℕ} (B : CoarseBlock)
    {A : Matrix (Fin N) (Fin N) ℝ} {β C₀ Var : ℝ}
    (hβ0 : 0 ≤ β) (hβ18 : β < 1 / 18) (hC₀ : 0 < C₀)
    (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∑ j : Fin N, A i j ≤ 18 * β)
    (hcol : ∀ j, ∑ i : Fin N, A i j ≤ 18 * β)
    {d g E_Γ : Fin N → ℝ}
    (hd_nn : ∀ i, 0 ≤ d i)
    (hrec : ∀ i, d i ≤ g i + (A.mulVec d) i)
    (hvar : Var ≤ (C₀ * Real.exp (2 * β * (B.totalPlaquettes : ℝ))) * ∑ i : Fin N, (d i) ^ 2)
    (henergy : ∑ i : Fin N, (g i) ^ 2 ≤ ∑ i : Fin N, E_Γ i) :
    let C_blk : ℝ := C₀ * Real.exp (2 * β * (B.totalPlaquettes : ℝ))
    let γ_unif : ℝ := (1 - 18 * β) ^ 2 / C_blk
    let C_unif : ℝ := C_blk / (1 - 18 * β) ^ 2
    0 < γ_unif ∧
      Var ≤ C_unif * ∑ i : Fin N, E_Γ i ∧
      γ_unif * Var ≤ ∑ i : Fin N, E_Γ i := by
  have hρ0 : 0 ≤ 18 * β := by linarith
  have hρ1 : 18 * β < 1 :=
    MathIR.YM.SU2MaximalTreeAndExact2DWilson.su2_4d_dobrushin_thresholds.1 β hβ18
  have hmain := wilson_uniform_volume_poincare_and_gap
    (N := N) (P := B.totalPlaquettes) (A := A) (β := β) (C₀ := C₀) (ρ := 18 * β) (Var := Var)
    hA hC₀ hρ0 hρ1 hrow hcol hd_nn hrec hvar henergy
  dsimp only [uniformPoincareConst, uniformSpectralGap] at hmain
  exact ⟨hmain.2.1, hmain.1, hmain.2.2⟩

/-- **Strict Positivity of the Explicit Temporal-Gauge 4D `SU(2)` Volume-Independent Spectral Gap:**
    For every `0 ≤ β < 1 / 14`, every `C₀ > 0`, and every coarse block `B`,
    `0 < (1 - 14 * β) ^ 2 / (C₀ * Real.exp (2 * β * B.totalPlaquettes))`,
    and on `0 < β < 1 / 18` it strictly dominates the unfixed-gauge gap
    `(1 - 18 * β) ^ 2 / (C₀ * Real.exp (2 * β * B.totalPlaquettes))`. -/
theorem su2_4d_temporal_gap_pos_and_sharper
    (B : CoarseBlock) {β C₀ : ℝ} (hC₀ : 0 < C₀) :
    (β < 1 / 14 →
      0 < (1 - 14 * β) ^ 2 / (C₀ * Real.exp (2 * β * (B.totalPlaquettes : ℝ)))) ∧
    (0 < β → β < 1 / 18 →
      (1 - 18 * β) ^ 2 / (C₀ * Real.exp (2 * β * (B.totalPlaquettes : ℝ))) <
        (1 - 14 * β) ^ 2 / (C₀ * Real.exp (2 * β * (B.totalPlaquettes : ℝ)))) := by
  have hden : 0 < C₀ * Real.exp (2 * β * (B.totalPlaquettes : ℝ)) :=
    mul_pos hC₀ (Real.exp_pos _)
  constructor
  · intro hβ14
    have h1 : 0 < 1 - 14 * β := by linarith
    exact div_pos (sq_pos_of_pos h1) hden
  · intro hβ0 hβ18
    refine div_lt_div_of_pos_right ?_ hden
    have h1 : 0 < 1 - 18 * β := by linarith
    have h2 : 1 - 18 * β < 1 - 14 * β := by linarith
    nlinarith

end

end MathIR.YM.SU2CoarseBlockPoincare

#print axioms MathIR.YM.SU2CoarseBlockPoincare.su2_class_halfTr_poincare
#print axioms MathIR.YM.SU2CoarseBlockPoincare.su2_class_weyl_angle_poincare
#print axioms MathIR.YM.SU2CoarseBlockPoincare.measurePreserving_gaugeConfigEquivIterProd
#print axioms MathIR.YM.SU2CoarseBlockPoincare.prodHaarMeasure_poincare_tensorization
#print axioms MathIR.YM.SU2CoarseBlockPoincare.wilsonBlockPotential_bounds
#print axioms MathIR.YM.SU2CoarseBlockPoincare.isProbabilityMeasure_wilsonBlockMeasure
#print axioms MathIR.YM.SU2CoarseBlockPoincare.su2_coarse_block_poincare_boundary_uniform
#print axioms MathIR.YM.SU2CoarseBlockPoincare.su2_coarse_block_lsi_boundary_uniform
#print axioms MathIR.YM.SU2CoarseBlockPoincare.su2_4d_unconditional_uniform_volume_spectral_gap
#print axioms MathIR.YM.SU2CoarseBlockPoincare.su2_4d_unfixed_uniform_volume_spectral_gap
#print axioms MathIR.YM.SU2CoarseBlockPoincare.su2_4d_temporal_gap_pos_and_sharper
