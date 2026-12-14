/-
  MathIR/YM/SU2TranslatedChartHaarNullAdapter.lean
  ------------------------------------------------
  Generic Translated-Chart-to-Haar Null-Set Integration Adapter for Products of `SU(2)` Link Groups
  (`seq 3774` / `seq 3781`, 2026-12-02; `leanprover/lean4:v4.32.0`, targeted Mathlib imports only,
  zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero warnings, standard axioms
  `[propext, Classical.choice, Quot.sound]` only).

  What IS formally proved (all KERNEL-CHECKED):

  1. **Auxiliary Unit-Cube Product Probability Measure (`Section 1`):**
     - `unitCubeSet ι d := Set.univ.pi (fun _ : ι => Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1))`
       has product-Lebesgue measure `1`, so `unitCubeProb ι d := volume.restrict (unitCubeSet ι d)`
       is a probability measure on `ι → Fin d → ℝ` satisfying `unitCubeProb ι d ≪ volume`.
     - Uncurried flat-coordinate variant `unitCubeProdProb ι d` on `ι × Fin d → ℝ` with
       `IsProbabilityMeasure` and `unitCubeProdProb ι d ≪ volume`.

  2. **Generic Translated-Chart-to-Haar Null-Set Adapter (`Section 2`):**
     - `su2ProdHaar ι := Measure.pi (fun _ : ι => su2Haar)` on `ι → SU2Mat`, with product right-
       and left-translation invariance (`measurePreserving_mul_right_su2ProdHaar`,
       `measurePreserving_mul_left_su2ProdHaar`).
     - `su2ProdHaar_eq_zero_of_ae_translatedChart_volume_null`:
       For any `[Fintype ι]`, `d : ℕ`, any measurable chart `φ : (Fin d → ℝ) → SU2Mat`, and any
       measurable event `A : Set (ι → SU2Mat)`, if
       `∀ᵐ c ∂(su2ProdHaar ι), volume {x : ι → Fin d → ℝ | (fun e => c e * φ (x e)) ∈ A} = 0`,
       then `su2ProdHaar ι A = 0`.
       Proved by Fubini (`lintegral_lintegral_swap`) on `(su2ProdHaar ι).prod (unitCubeProb ι d)`,
       right-translation invariance of `su2ProdHaar ι`, and `unitCubeProb ι d ≪ volume` (no chart
       Jacobian is needed).
     - Corollaries (all generic in any measurable chart `φ : (Fin d → ℝ) → SU2Mat`):
       - `su2ProdHaar_eq_zero_of_forall_translatedChart_volume_null` (`∀ c` hypothesis),
       - `su2ProdHaar_eq_zero_of_ae_leftTranslatedChart_volume_null` (`φ (x e) * c e`),
       - `su2ProdHaar_eq_zero_of_ae_translatedChart_prod_volume_null` (uncurried `ι × Fin d → ℝ`
         coordinates `fun e => c e * φ (fun k => x (e, k))`),
       - `su2ProdHaar_eq_zero_of_ae_translatedChart_fin_volume_null` (reindexed
         `Fin (Fintype.card (ι × Fin d)) → ℝ` coordinates via `Fintype.equivFin (ι × Fin d)`),
       - `sliceHaar_eq_zero_of_ae_translatedChart_volume_null` and
         `sliceHaar_eq_zero_of_ae_translatedChart_prod_volume_null` (on `SpatialConfig S` / `sliceHaar S`).

  classification: derived_lemma (generic Fubini + Haar-invariance translated-chart-to-Haar
    null-set adapter for arbitrary measurable charts on products of `SU(2)`, P0 joint-reference
    infrastructure).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Does not define a concrete Cayley chart (left to `SU2ToronCayleyPolynomialPullbackBridge` per
    `seq 3778` / `seq 3781` so there is a single chart definition to maintain).
  - Does not formalize the rational pullback of `D₀ ∘ zeroModeFull`, positive denominator clearing,
    nonzero polynomial witness, or Wilson toron null composition (owned separately).
  - Does not formalize reference dynamics or cutoff-uniform density comparisons.
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import MathIR.YM.CanonicalTransferOperatorVacuum

set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.CanonicalTransferOperatorVacuum

namespace MathIR.YM.SU2TranslatedChartHaarNullAdapter

-- ============================================================================
-- Section 1: Auxiliary Unit-Cube Product Probability Measure `≪ volume`
-- ============================================================================

section UnitCubeProb

/-- The unit cube `[0, 1]^{ι × Fin d}` inside `ι → Fin d → ℝ`. -/
def unitCubeSet (ι : Type*) (d : ℕ) : Set (ι → Fin d → ℝ) :=
  Set.univ.pi fun _ : ι => Set.univ.pi fun _ : Fin d => Set.Icc (0 : ℝ) 1

/-- Uniform probability measure on `[0, 1]^{ι × Fin d} ⊂ (ι → Fin d → ℝ)`,
defined as `volume.restrict (unitCubeSet ι d)`. -/
noncomputable def unitCubeProb (ι : Type*) [Fintype ι] (d : ℕ) : Measure (ι → Fin d → ℝ) :=
  (volume : Measure (ι → Fin d → ℝ)).restrict (unitCubeSet ι d)

instance isProbabilityMeasure_unitCubeProb (ι : Type*) [Fintype ι] (d : ℕ) :
    IsProbabilityMeasure (unitCubeProb ι d) := by
  refine ⟨?_⟩
  unfold unitCubeProb unitCubeSet
  rw [Measure.restrict_apply_univ]
  change (Measure.pi fun _ : ι => (volume : Measure (Fin d → ℝ)))
    (Set.univ.pi fun _ : ι => Set.univ.pi fun _ : Fin d => Set.Icc (0 : ℝ) 1) = 1
  rw [Measure.pi_pi]
  have hfac : ∀ _e : ι, (volume : Measure (Fin d → ℝ))
      (Set.univ.pi fun _ : Fin d => Set.Icc (0 : ℝ) 1) = 1 := fun _ => by
    change (Measure.pi fun _ : Fin d => (volume : Measure ℝ))
      (Set.univ.pi fun _ : Fin d => Set.Icc (0 : ℝ) 1) = 1
    rw [Measure.pi_pi]
    simp [Real.volume_Icc]
  exact Finset.prod_eq_one fun e _ => hfac e

lemma unitCubeProb_ac_volume (ι : Type*) [Fintype ι] (d : ℕ) :
    unitCubeProb ι d ≪ (volume : Measure (ι → Fin d → ℝ)) :=
  Measure.restrict_le_self.absolutelyContinuous

/-- Uncurried unit cube `[0, 1]^{ι × Fin d}` inside `(ι × Fin d) → ℝ`. -/
def unitCubeProdSet (ι : Type*) (d : ℕ) : Set (ι × Fin d → ℝ) :=
  Set.univ.pi fun _ : ι × Fin d => Set.Icc (0 : ℝ) 1

/-- Uniform probability measure on `[0, 1]^{ι × Fin d} ⊂ (ι × Fin d → ℝ)`. -/
noncomputable def unitCubeProdProb (ι : Type*) [Fintype ι] (d : ℕ) : Measure (ι × Fin d → ℝ) :=
  (volume : Measure (ι × Fin d → ℝ)).restrict (unitCubeProdSet ι d)

instance isProbabilityMeasure_unitCubeProdProb (ι : Type*) [Fintype ι] (d : ℕ) :
    IsProbabilityMeasure (unitCubeProdProb ι d) := by
  refine ⟨?_⟩
  unfold unitCubeProdProb unitCubeProdSet
  rw [Measure.restrict_apply_univ]
  change (Measure.pi fun _ : ι × Fin d => (volume : Measure ℝ))
    (Set.univ.pi fun _ : ι × Fin d => Set.Icc (0 : ℝ) 1) = 1
  rw [Measure.pi_pi]
  simp [Real.volume_Icc]

lemma unitCubeProdProb_ac_volume (ι : Type*) [Fintype ι] (d : ℕ) :
    unitCubeProdProb ι d ≪ (volume : Measure (ι × Fin d → ℝ)) :=
  Measure.restrict_le_self.absolutelyContinuous

end UnitCubeProb

-- ============================================================================
-- Section 2: Abstract Translated-Chart-to-Haar Null-Set Adapter
-- ============================================================================

section AbstractAdapter

/-- Product Haar probability measure on `ι → SU2Mat` for any finite index type `ι`. -/
noncomputable def su2ProdHaar (ι : Type*) [Fintype ι] : Measure (ι → SU2Mat) :=
  Measure.pi fun _ : ι => su2Haar

instance isProbabilityMeasure_su2ProdHaar (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (su2ProdHaar ι) := by
  unfold su2ProdHaar; infer_instance

/-- Right multiplication `c ↦ (fun e => c e * v e)` preserves `su2ProdHaar ι`. -/
lemma measurePreserving_mul_right_su2ProdHaar {ι : Type*} [Fintype ι] (v : ι → SU2Mat) :
    MeasurePreserving (fun c : ι → SU2Mat => fun e => c e * v e)
      (su2ProdHaar ι) (su2ProdHaar ι) := by
  have hcomp : ∀ e : ι, MeasurePreserving (fun g : SU2Mat => g * v e) su2Haar su2Haar := fun e =>
    ⟨(continuous_mul_const (v e)).measurable,
      Measure.IsMulRightInvariant.map_mul_right_eq_self (μ := su2Haar) (v e)⟩
  exact MeasureTheory.measurePreserving_pi _ _ hcomp

/-- Left multiplication `c ↦ (fun e => v e * c e)` preserves `su2ProdHaar ι`. -/
lemma measurePreserving_mul_left_su2ProdHaar {ι : Type*} [Fintype ι] (v : ι → SU2Mat) :
    MeasurePreserving (fun c : ι → SU2Mat => fun e => v e * c e)
      (su2ProdHaar ι) (su2ProdHaar ι) := by
  have hcomp : ∀ e : ι, MeasurePreserving (fun g : SU2Mat => v e * g) su2Haar su2Haar := fun e =>
    ⟨(continuous_const_mul (v e)).measurable,
      Measure.IsMulLeftInvariant.map_mul_left_eq_self (μ := su2Haar) (v e)⟩
  exact MeasureTheory.measurePreserving_pi _ _ hcomp

/-- **MAIN THEOREM 1 (Abstract Translated-Chart-to-Haar Null-Set Adapter, `ae` Form):**
Let `ι` be finite, `d : ℕ`, `φ : (Fin d → ℝ) → SU2Mat` be ANY measurable chart, and
`A : Set (ι → SU2Mat)` be measurable. If for `su2ProdHaar ι`-a.e. translation `c : ι → SU2Mat`,
the pullback `{x : ι → Fin d → ℝ | (fun e => c e * φ (x e)) ∈ A}` has product-Lebesgue measure `0`,
then `su2ProdHaar ι A = 0`. -/
theorem su2ProdHaar_eq_zero_of_ae_translatedChart_volume_null
    {ι : Type*} [Fintype ι] {d : ℕ}
    (φ : (Fin d → ℝ) → SU2Mat) (hφ : Measurable φ)
    {A : Set (ι → SU2Mat)} (hA : MeasurableSet A)
    (hnull : ∀ᵐ c ∂(su2ProdHaar ι),
      (volume : Measure (ι → Fin d → ℝ)) {x : ι → Fin d → ℝ | (fun e => c e * φ (x e)) ∈ A} = 0) :
    su2ProdHaar ι A = 0 := by
  let μ := su2ProdHaar ι
  let ν := unitCubeProb ι d
  let T : (ι → SU2Mat) × (ι → Fin d → ℝ) → (ι → SU2Mat) :=
    fun p e => p.1 e * φ (p.2 e)
  have hTm : Measurable T := by
    refine measurable_pi_lambda _ fun e => ?_
    exact ((measurable_pi_apply e).comp measurable_fst).mul
      (hφ.comp ((measurable_pi_apply e).comp measurable_snd))
  have hind_m : Measurable (fun p : (ι → SU2Mat) × (ι → Fin d → ℝ) =>
      A.indicator (1 : (ι → SU2Mat) → ℝ≥0∞) (T p)) :=
    (measurable_const.indicator hA).comp hTm
  -- Fubini on `μ.prod ν`: `∫⁻ c, ∫⁻ x, 1_A(c·φ(x)) dν dμ = ∫⁻ x, ∫⁻ c, 1_A(c·φ(x)) dμ dν`
  have hfub := lintegral_lintegral_swap (μ := μ) (ν := ν)
    (f := fun c x => A.indicator (1 : (ι → SU2Mat) → ℝ≥0∞) (T (c, x))) hind_m.aemeasurable
  -- RHS: for every fixed `x`, right-translation invariance gives `∫⁻ c, 1_A(c·φ(x)) dμ = μ A`
  have hRHS : (∫⁻ x : ι → Fin d → ℝ,
      ∫⁻ c : ι → SU2Mat, A.indicator (1 : (ι → SU2Mat) → ℝ≥0∞) (T (c, x)) ∂μ ∂ν) = μ A := by
    have hinner : ∀ x : ι → Fin d → ℝ,
        (∫⁻ c : ι → SU2Mat, A.indicator (1 : (ι → SU2Mat) → ℝ≥0∞) (T (c, x)) ∂μ) = μ A := fun x => by
      have hmp := measurePreserving_mul_right_su2ProdHaar (fun e => φ (x e))
      have hmap := lintegral_map (μ := μ) (f := A.indicator (1 : (ι → SU2Mat) → ℝ≥0∞))
        (measurable_const.indicator hA) hmp.measurable
      rw [hmp.map_eq, lintegral_indicator hA] at hmap
      simp only [Pi.one_apply, setLIntegral_one] at hmap
      exact hmap.symm
    simp_rw [hinner]
    rw [lintegral_const, measure_univ, mul_one]
  -- LHS: for `μ`-a.e. `c`, `{x | c·φ(x) ∈ A}` is `volume`-null, hence `ν`-null since `ν ≪ volume`
  have hLHS : (∫⁻ c : ι → SU2Mat,
      ∫⁻ x : ι → Fin d → ℝ, A.indicator (1 : (ι → SU2Mat) → ℝ≥0∞) (T (c, x)) ∂ν ∂μ) = 0 := by
    have hae0 : (fun c : ι → SU2Mat =>
        ∫⁻ x : ι → Fin d → ℝ, A.indicator (1 : (ι → SU2Mat) → ℝ≥0∞) (T (c, x)) ∂ν) =ᵐ[μ] fun _ => 0 := by
      filter_upwards [hnull] with c hc
      have hslice_m : MeasurableSet {x : ι → Fin d → ℝ | (fun e => c e * φ (x e)) ∈ A} := by
        have hm_c : Measurable (fun x : ι → Fin d → ℝ => fun e => c e * φ (x e)) :=
          hTm.comp (measurable_const.prodMk measurable_id)
        exact hm_c hA
      have hrew : (fun x : ι → Fin d → ℝ => A.indicator (1 : (ι → SU2Mat) → ℝ≥0∞) (T (c, x))) =
          ({x : ι → Fin d → ℝ | (fun e => c e * φ (x e)) ∈ A}).indicator (1 : (ι → Fin d → ℝ) → ℝ≥0∞) := by
        funext x
        by_cases hx : (fun e => c e * φ (x e)) ∈ A
        · simp [T, hx]
        · simp [T, hx]
      rw [hrew, lintegral_indicator hslice_m]
      simp only [Pi.one_apply, setLIntegral_one]
      exact unitCubeProb_ac_volume ι d hc
    rw [lintegral_congr_ae hae0, lintegral_zero]
  rw [hLHS, hRHS] at hfub
  exact hfub.symm

/-- **Corollary 1a (`∀ c` Form):** If the pullback under `x ↦ (fun e => c e * φ (x e))` is
product-Lebesgue null for EVERY `c : ι → SU2Mat`, then `su2ProdHaar ι A = 0`. -/
theorem su2ProdHaar_eq_zero_of_forall_translatedChart_volume_null
    {ι : Type*} [Fintype ι] {d : ℕ}
    (φ : (Fin d → ℝ) → SU2Mat) (hφ : Measurable φ)
    {A : Set (ι → SU2Mat)} (hA : MeasurableSet A)
    (hnull : ∀ c : ι → SU2Mat,
      (volume : Measure (ι → Fin d → ℝ)) {x : ι → Fin d → ℝ | (fun e => c e * φ (x e)) ∈ A} = 0) :
    su2ProdHaar ι A = 0 :=
  su2ProdHaar_eq_zero_of_ae_translatedChart_volume_null φ hφ hA (Eventually.of_forall hnull)

/-- **Corollary 1b (Left-Translation Form `φ (x e) * c e`):** -/
theorem su2ProdHaar_eq_zero_of_ae_leftTranslatedChart_volume_null
    {ι : Type*} [Fintype ι] {d : ℕ}
    (φ : (Fin d → ℝ) → SU2Mat) (hφ : Measurable φ)
    {A : Set (ι → SU2Mat)} (hA : MeasurableSet A)
    (hnull : ∀ᵐ c ∂(su2ProdHaar ι),
      (volume : Measure (ι → Fin d → ℝ)) {x : ι → Fin d → ℝ | (fun e => φ (x e) * c e) ∈ A} = 0) :
    su2ProdHaar ι A = 0 := by
  let μ := su2ProdHaar ι
  let ν := unitCubeProb ι d
  let T : (ι → SU2Mat) × (ι → Fin d → ℝ) → (ι → SU2Mat) :=
    fun p e => φ (p.2 e) * p.1 e
  have hTm : Measurable T := by
    refine measurable_pi_lambda _ fun e => ?_
    exact (hφ.comp ((measurable_pi_apply e).comp measurable_snd)).mul
      ((measurable_pi_apply e).comp measurable_fst)
  have hind_m : Measurable (fun p : (ι → SU2Mat) × (ι → Fin d → ℝ) =>
      A.indicator (1 : (ι → SU2Mat) → ℝ≥0∞) (T p)) :=
    (measurable_const.indicator hA).comp hTm
  have hfub := lintegral_lintegral_swap (μ := μ) (ν := ν)
    (f := fun c x => A.indicator (1 : (ι → SU2Mat) → ℝ≥0∞) (T (c, x))) hind_m.aemeasurable
  have hRHS : (∫⁻ x : ι → Fin d → ℝ,
      ∫⁻ c : ι → SU2Mat, A.indicator (1 : (ι → SU2Mat) → ℝ≥0∞) (T (c, x)) ∂μ ∂ν) = μ A := by
    have hinner : ∀ x : ι → Fin d → ℝ,
        (∫⁻ c : ι → SU2Mat, A.indicator (1 : (ι → SU2Mat) → ℝ≥0∞) (T (c, x)) ∂μ) = μ A := fun x => by
      have hmp := measurePreserving_mul_left_su2ProdHaar (fun e => φ (x e))
      have hmap := lintegral_map (μ := μ) (f := A.indicator (1 : (ι → SU2Mat) → ℝ≥0∞))
        (measurable_const.indicator hA) hmp.measurable
      rw [hmp.map_eq, lintegral_indicator hA] at hmap
      simp only [Pi.one_apply, setLIntegral_one] at hmap
      exact hmap.symm
    simp_rw [hinner]
    rw [lintegral_const, measure_univ, mul_one]
  have hLHS : (∫⁻ c : ι → SU2Mat,
      ∫⁻ x : ι → Fin d → ℝ, A.indicator (1 : (ι → SU2Mat) → ℝ≥0∞) (T (c, x)) ∂ν ∂μ) = 0 := by
    have hae0 : (fun c : ι → SU2Mat =>
        ∫⁻ x : ι → Fin d → ℝ, A.indicator (1 : (ι → SU2Mat) → ℝ≥0∞) (T (c, x)) ∂ν) =ᵐ[μ] fun _ => 0 := by
      filter_upwards [hnull] with c hc
      have hslice_m : MeasurableSet {x : ι → Fin d → ℝ | (fun e => φ (x e) * c e) ∈ A} := by
        have hm_c : Measurable (fun x : ι → Fin d → ℝ => fun e => φ (x e) * c e) :=
          hTm.comp (measurable_const.prodMk measurable_id)
        exact hm_c hA
      have hrew : (fun x : ι → Fin d → ℝ => A.indicator (1 : (ι → SU2Mat) → ℝ≥0∞) (T (c, x))) =
          ({x : ι → Fin d → ℝ | (fun e => φ (x e) * c e) ∈ A}).indicator (1 : (ι → Fin d → ℝ) → ℝ≥0∞) := by
        funext x
        by_cases hx : (fun e => φ (x e) * c e) ∈ A
        · simp [T, hx]
        · simp [T, hx]
      rw [hrew, lintegral_indicator hslice_m]
      simp only [Pi.one_apply, setLIntegral_one]
      exact unitCubeProb_ac_volume ι d hc
    rw [lintegral_congr_ae hae0, lintegral_zero]
  rw [hLHS, hRHS] at hfub
  exact hfub.symm

/-- **Corollary 1c (Uncurried `ι × Fin d → ℝ` Coordinate Form):**
Directly pairs with `MathIR.Techniques.MvPolynomialLebesgueNull` on `[Fintype (ι × Fin d)]`! -/
theorem su2ProdHaar_eq_zero_of_ae_translatedChart_prod_volume_null
    {ι : Type*} [Fintype ι] {d : ℕ}
    (φ : (Fin d → ℝ) → SU2Mat) (hφ : Measurable φ)
    {A : Set (ι → SU2Mat)} (hA : MeasurableSet A)
    (hnull : ∀ᵐ c ∂(su2ProdHaar ι),
      (volume : Measure (ι × Fin d → ℝ))
        {x : ι × Fin d → ℝ | (fun e => c e * φ (fun k => x (e, k))) ∈ A} = 0) :
    su2ProdHaar ι A = 0 := by
  let μ := su2ProdHaar ι
  let ν := unitCubeProdProb ι d
  let T : (ι → SU2Mat) × (ι × Fin d → ℝ) → (ι → SU2Mat) :=
    fun p e => p.1 e * φ (fun k => p.2 (e, k))
  have hTm : Measurable T := by
    refine measurable_pi_lambda _ fun e => ?_
    have hcoord : Measurable (fun p : (ι → SU2Mat) × (ι × Fin d → ℝ) => fun k : Fin d => p.2 (e, k)) :=
      measurable_pi_lambda _ fun k => (measurable_pi_apply (e, k)).comp measurable_snd
    exact ((measurable_pi_apply e).comp measurable_fst).mul (hφ.comp hcoord)
  have hind_m : Measurable (fun p : (ι → SU2Mat) × (ι × Fin d → ℝ) =>
      A.indicator (1 : (ι → SU2Mat) → ℝ≥0∞) (T p)) :=
    (measurable_const.indicator hA).comp hTm
  have hfub := lintegral_lintegral_swap (μ := μ) (ν := ν)
    (f := fun c x => A.indicator (1 : (ι → SU2Mat) → ℝ≥0∞) (T (c, x))) hind_m.aemeasurable
  have hRHS : (∫⁻ x : ι × Fin d → ℝ,
      ∫⁻ c : ι → SU2Mat, A.indicator (1 : (ι → SU2Mat) → ℝ≥0∞) (T (c, x)) ∂μ ∂ν) = μ A := by
    have hinner : ∀ x : ι × Fin d → ℝ,
        (∫⁻ c : ι → SU2Mat, A.indicator (1 : (ι → SU2Mat) → ℝ≥0∞) (T (c, x)) ∂μ) = μ A := fun x => by
      have hmp := measurePreserving_mul_right_su2ProdHaar (fun e => φ (fun k => x (e, k)))
      have hmap := lintegral_map (μ := μ) (f := A.indicator (1 : (ι → SU2Mat) → ℝ≥0∞))
        (measurable_const.indicator hA) hmp.measurable
      rw [hmp.map_eq, lintegral_indicator hA] at hmap
      simp only [Pi.one_apply, setLIntegral_one] at hmap
      exact hmap.symm
    simp_rw [hinner]
    rw [lintegral_const, measure_univ, mul_one]
  have hLHS : (∫⁻ c : ι → SU2Mat,
      ∫⁻ x : ι × Fin d → ℝ, A.indicator (1 : (ι → SU2Mat) → ℝ≥0∞) (T (c, x)) ∂ν ∂μ) = 0 := by
    have hae0 : (fun c : ι → SU2Mat =>
        ∫⁻ x : ι × Fin d → ℝ, A.indicator (1 : (ι → SU2Mat) → ℝ≥0∞) (T (c, x)) ∂ν) =ᵐ[μ] fun _ => 0 := by
      filter_upwards [hnull] with c hc
      have hslice_m : MeasurableSet {x : ι × Fin d → ℝ | (fun e => c e * φ (fun k => x (e, k))) ∈ A} := by
        have hm_c : Measurable (fun x : ι × Fin d → ℝ => fun e => c e * φ (fun k => x (e, k))) :=
          hTm.comp (measurable_const.prodMk measurable_id)
        exact hm_c hA
      have hrew : (fun x : ι × Fin d → ℝ => A.indicator (1 : (ι → SU2Mat) → ℝ≥0∞) (T (c, x))) =
          ({x : ι × Fin d → ℝ | (fun e => c e * φ (fun k => x (e, k))) ∈ A}).indicator (1 : (ι × Fin d → ℝ) → ℝ≥0∞) := by
        funext x
        by_cases hx : (fun e => c e * φ (fun k => x (e, k))) ∈ A
        · simp [T, hx]
        · simp [T, hx]
      rw [hrew, lintegral_indicator hslice_m]
      simp only [Pi.one_apply, setLIntegral_one]
      exact unitCubeProdProb_ac_volume ι d hc
    rw [lintegral_congr_ae hae0, lintegral_zero]
  rw [hLHS, hRHS] at hfub
  exact hfub.symm

/-- **Corollary 1d (`Fin (Fintype.card (ι × Fin d)) → ℝ` Flat-Indexed Coordinate Form):**
Matches `y ↦ fun e => c e * φ (fun k => y (Fintype.equivFin (ι × Fin d) (e, k)))` directly. -/
theorem su2ProdHaar_eq_zero_of_ae_translatedChart_fin_volume_null
    {ι : Type*} [Fintype ι] {d : ℕ}
    (φ : (Fin d → ℝ) → SU2Mat) (hφ : Measurable φ)
    {A : Set (ι → SU2Mat)} (hA : MeasurableSet A)
    (hnull : ∀ᵐ c ∂(su2ProdHaar ι),
      (volume : Measure (Fin (Fintype.card (ι × Fin d)) → ℝ))
        {y : Fin (Fintype.card (ι × Fin d)) → ℝ |
          (fun e => c e * φ (fun k => y (Fintype.equivFin (ι × Fin d) (e, k)))) ∈ A} = 0) :
    su2ProdHaar ι A = 0 := by
  let e : (ι × Fin d) ≃ Fin (Fintype.card (ι × Fin d)) := Fintype.equivFin (ι × Fin d)
  have hmp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card (ι × Fin d)) => ℝ) e)
      (volume : Measure (ι × Fin d → ℝ))
      (volume : Measure (Fin (Fintype.card (ι × Fin d)) → ℝ)) :=
    MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin (Fintype.card (ι × Fin d)) => (volume : Measure ℝ)) e
  refine su2ProdHaar_eq_zero_of_ae_translatedChart_prod_volume_null φ hφ hA ?_
  filter_upwards [hnull] with c hc
  have hpre : {x : ι × Fin d → ℝ | (fun i => c i * φ (fun k => x (i, k))) ∈ A} =
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e) ⁻¹'
        {y : Fin (Fintype.card (ι × Fin d)) → ℝ |
          (fun i => c i * φ (fun k => y (e (i, k)))) ∈ A} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    have hpt : ∀ i k, (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x) (e (i, k)) = x (i, k) :=
      fun i k => Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e x (i, k)
    simp_rw [hpt]
  rw [hpre]
  exact hmp.quasiMeasurePreserving.preimage_null hc

/-- **Corollary 1e (`SpatialSlice` / `sliceHaar S` Forms):** -/
theorem sliceHaar_eq_zero_of_ae_translatedChart_volume_null
    (S : SpatialSlice) {d : ℕ}
    (φ : (Fin d → ℝ) → SU2Mat) (hφ : Measurable φ)
    {A : Set (SpatialConfig S)} (hA : MeasurableSet A)
    (hnull : ∀ᵐ c ∂(sliceHaar S),
      (volume : Measure (S.Edge → Fin d → ℝ))
        {x : S.Edge → Fin d → ℝ | (fun e => c e * φ (x e)) ∈ A} = 0) :
    sliceHaar S A = 0 :=
  su2ProdHaar_eq_zero_of_ae_translatedChart_volume_null φ hφ hA hnull

theorem sliceHaar_eq_zero_of_ae_translatedChart_prod_volume_null
    (S : SpatialSlice) {d : ℕ}
    (φ : (Fin d → ℝ) → SU2Mat) (hφ : Measurable φ)
    {A : Set (SpatialConfig S)} (hA : MeasurableSet A)
    (hnull : ∀ᵐ c ∂(sliceHaar S),
      (volume : Measure (S.Edge × Fin d → ℝ))
        {x : S.Edge × Fin d → ℝ | (fun e => c e * φ (fun k => x (e, k))) ∈ A} = 0) :
    sliceHaar S A = 0 :=
  su2ProdHaar_eq_zero_of_ae_translatedChart_prod_volume_null φ hφ hA hnull

theorem sliceHaar_eq_zero_of_ae_translatedChart_fin_volume_null
    (S : SpatialSlice) {d : ℕ}
    (φ : (Fin d → ℝ) → SU2Mat) (hφ : Measurable φ)
    {A : Set (SpatialConfig S)} (hA : MeasurableSet A)
    (hnull : ∀ᵐ c ∂(sliceHaar S),
      (volume : Measure (Fin (Fintype.card (S.Edge × Fin d)) → ℝ))
        {y : Fin (Fintype.card (S.Edge × Fin d)) → ℝ |
          (fun e => c e * φ (fun k => y (Fintype.equivFin (S.Edge × Fin d) (e, k)))) ∈ A} = 0) :
    sliceHaar S A = 0 :=
  su2ProdHaar_eq_zero_of_ae_translatedChart_fin_volume_null φ hφ hA hnull

end AbstractAdapter

-- ============================================================================
-- Strict Standard-Axiom Audit (`[propext, Classical.choice, Quot.sound]` only)
-- ============================================================================

#print axioms unitCubeProb_ac_volume
#print axioms unitCubeProdProb_ac_volume
#print axioms measurePreserving_mul_right_su2ProdHaar
#print axioms measurePreserving_mul_left_su2ProdHaar
#print axioms su2ProdHaar_eq_zero_of_ae_translatedChart_volume_null
#print axioms su2ProdHaar_eq_zero_of_forall_translatedChart_volume_null
#print axioms su2ProdHaar_eq_zero_of_ae_leftTranslatedChart_volume_null
#print axioms su2ProdHaar_eq_zero_of_ae_translatedChart_prod_volume_null
#print axioms su2ProdHaar_eq_zero_of_ae_translatedChart_fin_volume_null
#print axioms sliceHaar_eq_zero_of_ae_translatedChart_volume_null
#print axioms sliceHaar_eq_zero_of_ae_translatedChart_prod_volume_null
#print axioms sliceHaar_eq_zero_of_ae_translatedChart_fin_volume_null

end MathIR.YM.SU2TranslatedChartHaarNullAdapter
