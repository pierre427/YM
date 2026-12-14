/-
  MathIR/YM/SU2WilsonToronNullSetBridge.lean
  ------------------------------------------
  Exact P0 Wilson Toron Null-Set Composition:
  Composes:
  1. `MathIR.Techniques.MvPolynomialLebesgueNull` (`mvPolynomial_fin_volume_zeroLocus_eq_zero`),
  2. `MathIR.YM.SU2TranslatedChartHaarNullAdapter` (`sliceHaar_eq_zero_of_ae_translatedChart_fin_volume_null`),
  3. `MathIR.YM.SU2ToronCayleyPolynomialPullbackBridge` (`preimage_toronVariety_subset_mvPolynomial_zeroLocus`),
  to prove that on every finite 3D torus `spatialTorus3D L` (`L ≥ 1`, `[NeZero L]`), smearing depth
  `n : ℕ`, smearing parameter `α ∈ [0, 1]`, and coupling `β : ℝ`:
  - `sliceHaar (spatialTorus3D L) ((zeroModeFull n α) ⁻¹' toronVariety) = 0`,
  - `groundStateMeasure E ((zeroModeFull n α) ⁻¹' toronVariety) = 0` for every Wilson principal
    eigenpair `E : PrincipalEigenpair (spatialTorus3D L) β`,
  - `(groundStateMeasure E).map (zeroModeFull n α) toronVariety = 0` (pushforward null event),
  - `(groundStateMeasure E).map (zeroModeFull n α) toronVarietyᶜ = 1`,
  - No reference measure assigning positive mass to `toronVariety` can be bounded above by a finite
    multiple of `(groundStateMeasure E).map (zeroModeFull n α)` (`seq 3755` / `seq 3792`,
    2026-12-02; `leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`, zero
    `admit`, zero `axiom`, zero `native_decide`, zero warnings, standard axioms
    `[propext, Classical.choice, Quot.sound]` only).

  classification: derived_lemma (P0 joint-reference composition proving exact Haar-nullity and
    Wilson ground-state pushforward nullity of the exact toron variety `toronVariety`).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Does not construct the spatial-Gibbs pushforward / independent-refresh joint reference or
    prove cutoff-uniform noncollapse / two-time Dirichlet comparisons (owned separately per `seq 3793`).
  - Does not establish a continuum limit or 4D YM mass gap.
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.MeasureTheory.Measure.WithDensity
import MathIR.Techniques.MvPolynomialLebesgueNull
import MathIR.YM.SU2ToronCayleyPolynomialPullbackBridge
import MathIR.YM.SU2TranslatedChartHaarNullAdapter

set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory Filter Topology
open MathIR.Techniques.MvPolynomialLebesgueNull
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.R2ZeroModeCoordinate
open MathIR.YM.R2ZeroModeH2ToronNonDominationBridge
open MathIR.YM.SU2TranslatedChartHaarNullAdapter
open MathIR.YM.SU2ToronCayleyPolynomialPullback

namespace MathIR.YM.SU2WilsonToronNullSet

-- ============================================================================
-- Section 1: Closedness, Measurability, and Nondegenerate Geometry
-- ============================================================================

section GeometryAndMeasurability

/-- `toronVariety` is closed in `(Fin 3 → ℝ) × (Fin 3 → ℝ)` as the finite intersection of
the zero loci of the continuous functions `toronDefect j` (`j : Fin 3`). -/
lemma isClosed_toronVariety : IsClosed toronVariety :=
  MathIR.YM.R2ZeroModeH2ToronNonDominationBridge.isClosed_toronVariety

/-- `toronVariety` is Borel measurable. -/
lemma measurableSet_toronVariety : MeasurableSet toronVariety :=
  isClosed_toronVariety.measurableSet

/-- The preimage `(zeroModeFull n α) ⁻¹' toronVariety` is closed in `SpatialConfig (spatialTorus3D L)`. -/
lemma isClosed_preimage_toronVariety {L : ℕ} [NeZero L] (n : ℕ) (α : ℝ) :
    IsClosed ((zeroModeFull (L := L) n α) ⁻¹' toronVariety) :=
  isClosed_toronVariety.preimage (continuous_zeroModeFull (L := L) n α)

/-- The preimage `(zeroModeFull n α) ⁻¹' toronVariety` is measurable. -/
lemma measurableSet_preimage_toronVariety {L : ℕ} [NeZero L] (n : ℕ) (α : ℝ) :
    MeasurableSet ((zeroModeFull (L := L) n α) ⁻¹' toronVariety) :=
  (isClosed_preimage_toronVariety (L := L) n α).measurableSet

/-- Nondegenerate geometry: for every `L ≥ 1`, `n : ℕ`, `α ∈ [0, 1]`, the complement of
`(zeroModeFull n α) ⁻¹' toronVariety` is nonempty and open (witnessed by `nonAbelianSlice L`). -/
lemma isOpen_and_nonempty_preimage_toronVariety_compl {L : ℕ} [NeZero L]
    (n : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsOpen ((zeroModeFull (L := L) n α) ⁻¹' toronVariety)ᶜ ∧
    ((zeroModeFull (L := L) n α) ⁻¹' toronVariety)ᶜ.Nonempty := by
  refine ⟨(isClosed_preimage_toronVariety (L := L) n α).isOpen_compl, ⟨nonAbelianSlice L, ?_⟩⟩
  intro hmem
  have h0 : toronDefect 0 (zeroModeFull (L := L) n α (nonAbelianSlice L)) = 0 := hmem 0
  have hneg : toronDefect 0 (zeroModeFull (L := L) n α (nonAbelianSlice L)) < 0 :=
    toronDefect_nonAbelianSlice_neg (L := L) n hα
  exact lt_irrefl (0 : ℝ) (h0 ▸ hneg)

end GeometryAndMeasurability

-- ============================================================================
-- Section 2: Exact Haar-Nullity on `sliceHaar (spatialTorus3D L)`
-- ============================================================================

section HaarNull

/-- **MAIN THEOREM 1 (Exact Haar-Nullity of the Toron Preimage):**
For every `L ≥ 1` (`[NeZero L]`), `n : ℕ`, and `α ∈ [0, 1]`,
`sliceHaar (spatialTorus3D L) ((zeroModeFull n α) ⁻¹' toronVariety) = 0`. -/
theorem sliceHaar_preimage_toronVariety_eq_zero {L : ℕ} [NeZero L]
    (n : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    sliceHaar (spatialTorus3D L) ((zeroModeFull (L := L) n α) ⁻¹' toronVariety) = 0 := by
  refine sliceHaar_eq_zero_of_ae_translatedChart_fin_volume_null (spatialTorus3D L)
    cayleySU2Mat measurable_cayleySU2Mat (measurableSet_preimage_toronVariety (L := L) n α) ?_
  refine Eventually.of_forall fun c => ?_
  obtain ⟨P, hP_ne, hsub⟩ := preimage_toronVariety_subset_mvPolynomial_zeroLocus (L := L) n hα c
  exact measure_mono_null hsub (mvPolynomial_fin_volume_zeroLocus_eq_zero P hP_ne)

/-- The zero set of the single transverse defect used by the band test is
already Haar-null. The chart numerator for that component is nonzero. -/
theorem sliceHaar_transverseDefect_zero_eq_zero {L : ℕ} [NeZero L]
    (n : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    sliceHaar (spatialTorus3D L) {U | toronDefect 0 (zeroModeFull (L := L) n α U) = 0} = 0 := by
  have hMeas : MeasurableSet {U | toronDefect 0 (zeroModeFull (L := L) n α U) = 0} :=
    (isClosed_eq ((continuous_toronDefect 0).comp (continuous_zeroModeFull n α))
      continuous_const).measurableSet
  refine sliceHaar_eq_zero_of_ae_translatedChart_fin_volume_null (spatialTorus3D L)
    cayleySU2Mat measurable_cayleySU2Mat hMeas ?_
  refine Eventually.of_forall fun c => ?_
  obtain ⟨P, _, hP, _, _, hZero⟩ :=
    toronDefect_zeroModeFull_translatedCayleyFin_rat_nonzero (L := L) n hα c
  exact measure_mono_null (fun x hx => (hZero x).mp hx)
    (mvPolynomial_fin_volume_zeroLocus_eq_zero P hP)

/-- Pushforward of `sliceHaar (spatialTorus3D L)` under `zeroModeFull n α` assigns mass `0` to
`toronVariety`. -/
theorem sliceHaar_map_zeroModeFull_toronVariety_eq_zero {L : ℕ} [NeZero L]
    (n : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (sliceHaar (spatialTorus3D L)).map (zeroModeFull (L := L) n α) toronVariety = 0 := by
  rw [Measure.map_apply (measurable_zeroModeFull (L := L) n α) measurableSet_toronVariety]
  exact sliceHaar_preimage_toronVariety_eq_zero (L := L) n hα

end HaarNull

-- ============================================================================
-- Section 3: Lift to the Actual Wilson Slice Law `groundStateMeasure E`
-- ============================================================================

section WilsonNull

/-- Absolute continuity of the Wilson ground-state slice law `groundStateMeasure E` with respect
to `sliceHaar S` (directly from `groundStateMeasure E = (sliceHaar S).withDensity ...`). -/
lemma groundStateMeasure_absolutelyContinuous_sliceHaar {S : SpatialSlice} {β : ℝ}
    (E : PrincipalEigenpair S β) :
    groundStateMeasure E ≪ sliceHaar S :=
  withDensity_absolutelyContinuous (sliceHaar S) _

/-- **MAIN THEOREM 2 (Exact Wilson Slice-Law Nullity of the Toron Preimage):**
For every `L ≥ 1` (`[NeZero L]`), coupling `β : ℝ`, Wilson principal eigenpair
`E : PrincipalEigenpair (spatialTorus3D L) β`, `n : ℕ`, and `α ∈ [0, 1]`,
`groundStateMeasure E ((zeroModeFull n α) ⁻¹' toronVariety) = 0`. -/
theorem groundStateMeasure_preimage_toronVariety_eq_zero {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    groundStateMeasure E ((zeroModeFull (L := L) n α) ⁻¹' toronVariety) = 0 :=
  groundStateMeasure_absolutelyContinuous_sliceHaar E
    (sliceHaar_preimage_toronVariety_eq_zero (L := L) n hα)

/-- **MAIN THEOREM 3 (Exact Wilson Pushforward Null Event):**
The pushforward of the actual Wilson slice law `groundStateMeasure E` under `zeroModeFull n α`
assigns mass `0` to `toronVariety`. -/
theorem groundStateMeasure_map_zeroModeFull_toronVariety_eq_zero {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (groundStateMeasure E).map (zeroModeFull (L := L) n α) toronVariety = 0 := by
  rw [Measure.map_apply (measurable_zeroModeFull (L := L) n α) measurableSet_toronVariety]
  exact groundStateMeasure_preimage_toronVariety_eq_zero E n hα

/-- Equivalent complement-full-mass statement:
`(groundStateMeasure E).map (zeroModeFull n α) toronVarietyᶜ = 1`. -/
theorem groundStateMeasure_map_zeroModeFull_toronVariety_compl_eq_one {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (groundStateMeasure E).map (zeroModeFull (L := L) n α) toronVarietyᶜ = 1 := by
  haveI : IsProbabilityMeasure ((groundStateMeasure E).map (zeroModeFull (L := L) n α)) :=
    Measure.isProbabilityMeasure_map (measurable_zeroModeFull (L := L) n α).aemeasurable
  rw [prob_compl_eq_one_sub measurableSet_toronVariety,
    groundStateMeasure_map_zeroModeFull_toronVariety_eq_zero E n hα, tsub_zero]

/-- Almost-everywhere formulation: for `groundStateMeasure E`-a.e. `U`,
`zeroModeFull n α U ∉ toronVariety`. -/
theorem groundStateMeasure_ae_not_mem_toronVariety {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ U ∂(groundStateMeasure E), zeroModeFull (L := L) n α U ∉ toronVariety := by
  rw [ae_iff]
  simp only [not_not]
  exact groundStateMeasure_preimage_toronVariety_eq_zero E n hα

/-- **Consequence for Reference Measures (`seq 3755`):**
No measure `ν` on `(Fin 3 → ℝ) × (Fin 3 → ℝ)` assigning strictly positive mass to `toronVariety`
can be dominated by any `C : ℝ≥0∞` multiple of the Wilson pushforward
`(groundStateMeasure E).map (zeroModeFull n α)`. -/
theorem not_le_smul_wilson_pushforward_of_pos_toronVariety_mass {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (ν : Measure ((Fin 3 → ℝ) × (Fin 3 → ℝ))) (hpos : 0 < ν toronVariety)
    (C : ℝ≥0∞) :
    ¬ (ν ≤ C • (groundStateMeasure E).map (zeroModeFull (L := L) n α)) := by
  intro hle
  have h1 := hle toronVariety
  rw [Measure.smul_apply, smul_eq_mul,
    groundStateMeasure_map_zeroModeFull_toronVariety_eq_zero E n hα, mul_zero] at h1
  exact not_lt_of_ge h1 hpos

end WilsonNull

-- ============================================================================
-- Strict Standard-Axiom Audit (`[propext, Classical.choice, Quot.sound]` only)
-- ============================================================================

#print axioms isClosed_toronVariety
#print axioms measurableSet_toronVariety
#print axioms isClosed_preimage_toronVariety
#print axioms measurableSet_preimage_toronVariety
#print axioms isOpen_and_nonempty_preimage_toronVariety_compl
#print axioms sliceHaar_preimage_toronVariety_eq_zero
#print axioms sliceHaar_map_zeroModeFull_toronVariety_eq_zero
#print axioms groundStateMeasure_absolutelyContinuous_sliceHaar
#print axioms groundStateMeasure_preimage_toronVariety_eq_zero
#print axioms groundStateMeasure_map_zeroModeFull_toronVariety_eq_zero
#print axioms groundStateMeasure_map_zeroModeFull_toronVariety_compl_eq_one
#print axioms groundStateMeasure_ae_not_mem_toronVariety
#print axioms not_le_smul_wilson_pushforward_of_pos_toronVariety_mass

end MathIR.YM.SU2WilsonToronNullSet
