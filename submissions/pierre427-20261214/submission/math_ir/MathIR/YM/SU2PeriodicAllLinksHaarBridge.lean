/-
  MathIR/YM/SU2PeriodicAllLinksHaarBridge.lean
  --------------------------------------------
  CONSTRUCTIVE P1 CANONICAL HAAR BRIDGE (dispatch `seq 3540` / `seq 3543`, 2026-12-02):
  Exact Haar-Preserving Equivalence Between the All-Links Periodic `PerLink S R → SU2`
  (`su2HaarOnSU2`) Polymer Expansion and `full4DPeriodicWilsonPartition` /
  `seamGaugeProjectedCyclicKernelIntegral` (`SU2Mat` / `su2Haar`) (`leanprover/lean4:v4.32.0`,
  targeted Mathlib imports only, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`,
  zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).

  Companion report: `proofs/reports/YM_PERIODIC_ALL_LINKS_HAAR_BRIDGE_2026_12_02.md`.

  Closes P1 from `seq 3537` / `seq 3540` unconditionally for every `S : SpatialSlice` with
  injective `S.p0` (in particular `spatialTorus3D L` for every `L ≥ 1`), every coupling `β : ℝ`,
  and every temporal period `R ≥ 1` (`[NeZero R]`, including `R = 1`):

  1. **Single-Link & Product-Haar Transport (`SU2Mat` → `SU2` on `PerLink S R`):**
     - Reuses `SU2ProductHaarWilsonAreaLaw.su2MatToSU2` (for which `su2HaarOnSU2 := Measure.map
       su2MatToSU2 su2Haar`, so `measurePreserving_su2MatToSU2` holds directly), `su2MatToSU2_mul`,
       `su2MatToSU2_inv`, and `halfTr_su2MatToSU2`.
     - `full4DToPerLink S R : (Fin R → SpatialConfig S) × PeriodicTemporalConfig S R → (PerLink S R → SU2)`.
     - `measurePreserving_full4DToPerLink`: exact `MeasurePreserving` from `full4DPeriodicHaar S R`
       to `prodHaar (PerLink S R) su2HaarOnSU2` (via currying `Fin R × S.Edge`, `Fin R × S.Site`,
       `measurePreserving_piEquivPiSubtypeProd`, `measurePreserving_piCongrLeft`, and
       `Measure.pi_map_pi`).

  2. **Exact All-Plaquette Action & Boltzmann Weight Transport (`allPerPlaqs S R`):**
     - `allPerPlaqs S R := Finset.univ.image (perPlaqToPlaq S R)` (`allPerPlaqs_card`:
       `(allPerPlaqs S R).card = R * (Fintype.card S.Plaq + Fintype.card S.Edge)`).
     - `wilsonAction_full4DToPerLink` & `wilsonWeight_full4DToPerLink`: pointwise exact equality
       `wilsonWeight β (allPerPlaqs S R) (full4DToPerLink S R p) =
          Real.exp (β * full4DPeriodicWilsonAction S R p.1 p.2)`.

  3. **Exact Partition Function & All-Representation Polymer Expansion Identities:**
     - `wilsonZ_perLink_eq_full4DPeriodicWilsonPartition`:
       `wilsonZ (prodHaar (PerLink S R) su2HaarOnSU2) β (allPerPlaqs S R) =
          full4DPeriodicWilsonPartition S β R`.
     - `full4DPeriodicWilsonPartition_div_c0_pow_eq_sum_powerset`:
       `full4DPeriodicWilsonPartition S β R /
          (wilsonCharCoeff β 0) ^ (R * (Fintype.card S.Plaq + Fintype.card S.Edge)) =
          ∑ Γ ∈ (allPerPlaqs S R).powerset, nonAbelianPolymerWeight β Γ`.
     - `seamGaugeProjectedCyclicKernelIntegral_div_c0_pow_eq_sum_powerset`:
       composes with `full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral`
       (and `seamGaugeProjectedCyclicTraceIntegral_eq_kernelIntegral`).
     - `spatialTorus3D_seamGauge_div_c0_pow_eq_sum_powerset`: concrete unconditional instantiation
       on `spatialTorus3D L` for every `L ≥ 1`, `R ≥ 1`, `β : ℝ`.

  classification: derived_lemma (exact canonical Haar bridge equating the `PerLink → SU2`
    all-representation polymer partition function with `full4DPeriodicWilsonPartition` and
    `seamGaugeProjectedCyclicKernelIntegral` on `SU2Mat`).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Exact finite-volume partition-function and powerset-expansion bridge only; does NOT yet prove
    the periodic Ursell free-energy bound (`log Z`), `f_inf = log λ₀`, weak-coupling estimates,
    or the 4D continuum Yang–Mills mass gap.
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import MathIR.YM.SlabTransferChainBridge
import MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforwardBridge
import MathIR.YM.SU2PeriodicCylinderClusterLiftBridge

set_option maxHeartbeats 600000
set_option autoImplicit false

noncomputable section

namespace MathIR.YM.SU2PeriodicAllLinksHaarBridge

open scoped BigOperators
open MeasureTheory
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonAreaLaw
open MathIR.YM.SU2MultiPlaquetteHaarPolymer
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PeriodicTemporalWindingClusterTrace
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward
open MathIR.YM.SU2PeriodicCylinderClusterLift
open MathIR.YM.SlabTransferChainBridge

-- ============================================================================
-- Section 1: Single-Link & Product-Haar Transport (`SU2Mat` → `SU2`)
-- ============================================================================

/-- Single-link Haar transport `SU2Mat → SU2` (literally by definition of `su2HaarOnSU2`). -/
lemma measurePreserving_su2MatToSU2 :
    MeasurePreserving su2MatToSU2 su2Haar su2HaarOnSU2 :=
  ⟨measurable_su2MatToSU2, rfl⟩

/-- `su2MatToSU2` preserves group identity and inverses. -/
lemma su2MatToSU2_one : su2MatToSU2 (1 : SU2Mat) = SU2.one := by
  have h1 : SU2.mul (su2MatToSU2 (1 : SU2Mat)) (su2MatToSU2 (1 : SU2Mat)) =
      su2MatToSU2 (1 : SU2Mat) := by
    rw [← su2MatToSU2_mul, one_mul]
  have h2 := congrArg (fun x => SU2.mul x (SU2.inv (su2MatToSU2 (1 : SU2Mat)))) h1
  simpa [SU2.mul_assoc, SU2.mul_inv_cancel, SU2.mul_one] using h2

lemma su2MatToSU2_inv (U : SU2Mat) : su2MatToSU2 (U⁻¹) = SU2.inv (su2MatToSU2 U) := by
  have h : SU2.mul (su2MatToSU2 U) (su2MatToSU2 (U⁻¹)) = SU2.one := by
    rw [← su2MatToSU2_mul, mul_inv_cancel, su2MatToSU2_one]
  have h2 := congrArg (fun x => SU2.mul (SU2.inv (su2MatToSU2 U)) x) h
  rw [← SU2.mul_assoc, SU2.inv_mul_cancel, SU2.one_mul, SU2.mul_one] at h2
  exact h2

/-- Transport map from `(Fin R → SpatialConfig S) × PeriodicTemporalConfig S R` (`SU2Mat`)
to `PerLink S R → SU2`. -/
def full4DToPerLink (S : SpatialSlice) (R : ℕ)
    (p : (Fin R → SpatialConfig S) × PeriodicTemporalConfig S R) : PerLink S R → SU2
  | .spatial t e => su2MatToSU2 (p.1 t e)
  | .temporal t x => su2MatToSU2 (p.2 t x)

/-- Predicate identifying spatial links in `PerLink S R`. -/
def isSpatialPerLink {S : SpatialSlice} {R : ℕ} : PerLink S R → Prop
  | .spatial _ _ => True
  | .temporal _ _ => False

instance (S : SpatialSlice) (R : ℕ) : DecidablePred (@isSpatialPerLink S R) := fun ℓ => by
  cases ℓ <;> simp [isSpatialPerLink] <;> infer_instance

/-- **MAIN THEOREM 1 (Exact Product-Haar Pushforward `full4DPeriodicHaar` → `prodHaar PerLink`):**
Valid for every finite spatial slice `S` and every `R : ℕ`. -/
theorem measurePreserving_full4DToPerLink (S : SpatialSlice) (R : ℕ) :
    MeasurePreserving (full4DToPerLink S R)
      (full4DPeriodicHaar S R)
      (prodHaar (PerLink S R) su2HaarOnSU2) := by
  classical
  -- Step 1: Uncurry `(Fin R → S.Edge → SU2Mat)` to `(Fin R × S.Edge → SU2Mat)` and similarly `S.Site`
  have hU_uncurry : MeasurePreserving (MeasurableEquiv.curry (Fin R) S.Edge SU2Mat).symm
      (periodicSliceHaar S R) (Measure.pi fun _ : Fin R × S.Edge => su2Haar) := by
    simpa [periodicSliceHaar, sliceHaar] using
      (measurePreserving_curry_pi (ι := Fin R) (κ := S.Edge) su2Haar).symm
  have hV_uncurry : MeasurePreserving (MeasurableEquiv.curry (Fin R) S.Site SU2Mat).symm
      (periodicTemporalHaar S R) (Measure.pi fun _ : Fin R × S.Site => su2Haar) := by
    simpa [periodicTemporalHaar, seamGaugeHaar] using
      (measurePreserving_curry_pi (ι := Fin R) (κ := S.Site) su2Haar).symm
  have h1 : MeasurePreserving
      (Prod.map (MeasurableEquiv.curry (Fin R) S.Edge SU2Mat).symm
                (MeasurableEquiv.curry (Fin R) S.Site SU2Mat).symm)
      (full4DPeriodicHaar S R)
      ((Measure.pi fun _ : Fin R × S.Edge => su2Haar).prod
       (Measure.pi fun _ : Fin R × S.Site => su2Haar)) :=
    hU_uncurry.prod hV_uncurry
  -- Step 2: Reindex `Fin R × S.Edge ≃ {ℓ // isSpatialPerLink ℓ}` and `Fin R × S.Site ≃ {ℓ // ¬ isSpatialPerLink ℓ}`
  let eSp : Fin R × S.Edge ≃ {ℓ : PerLink S R // isSpatialPerLink ℓ} :=
    { toFun := fun ⟨t, e⟩ => ⟨.spatial t e, trivial⟩
      invFun := fun ⟨ℓ, hℓ⟩ => match ℓ, hℓ with | .spatial t e, _ => (t, e)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨ℓ, hℓ⟩ => by cases ℓ with | spatial _ _ => rfl | temporal _ _ => cases hℓ }
  let eTm : Fin R × S.Site ≃ {ℓ : PerLink S R // ¬ isSpatialPerLink ℓ} :=
    { toFun := fun ⟨t, x⟩ => ⟨.temporal t x, by simp [isSpatialPerLink]⟩
      invFun := fun ⟨ℓ, hℓ⟩ => match ℓ, hℓ with
        | .spatial _ _, h => absurd trivial h
        | .temporal t x, _ => (t, x)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨ℓ, hℓ⟩ => by cases ℓ with | spatial _ _ => exact absurd trivial hℓ | temporal _ _ => rfl }
  letI : Fintype {ℓ : PerLink S R // isSpatialPerLink ℓ} := Subtype.fintype isSpatialPerLink
  letI : Fintype {ℓ : PerLink S R // ¬ isSpatialPerLink ℓ} := Subtype.fintype (fun ℓ => ¬ isSpatialPerLink ℓ)
  have hSp_reidx : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => SU2Mat) eSp)
      (Measure.pi fun _ : Fin R × S.Edge => su2Haar)
      (Measure.pi fun _ : {ℓ : PerLink S R // isSpatialPerLink ℓ} => su2Haar) :=
    measurePreserving_piCongrLeft (fun _ => su2Haar) eSp
  have hTm_reidx : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => SU2Mat) eTm)
      (Measure.pi fun _ : Fin R × S.Site => su2Haar)
      (Measure.pi fun _ : {ℓ : PerLink S R // ¬ isSpatialPerLink ℓ} => su2Haar) :=
    measurePreserving_piCongrLeft (fun _ => su2Haar) eTm
  have h2 := hSp_reidx.prod hTm_reidx
  -- Step 3: Recombine subtypes into `PerLink S R → SU2Mat`
  have h3 := (measurePreserving_piEquivPiSubtypeProd
    (fun _ : PerLink S R => su2Haar) (@isSpatialPerLink S R)).symm
  -- Step 4: Map `SU2Mat → SU2` componentwise on `PerLink S R`
  have h4 : MeasurePreserving (fun (f : PerLink S R → SU2Mat) (ℓ : PerLink S R) => su2MatToSU2 (f ℓ))
      (Measure.pi fun _ : PerLink S R => su2Haar)
      (prodHaar (PerLink S R) su2HaarOnSU2) := by
    unfold prodHaar
    refine ⟨measurable_pi_lambda _ fun ℓ =>
      measurable_su2MatToSU2.comp (measurable_pi_apply ℓ), ?_⟩
    exact (Measure.pi_map_pi (fun _ => measurable_su2MatToSU2.aemeasurable)).trans
      (by congr 1)
  have htot := h4.comp (h3.comp (h2.comp h1))
  have hfun : (fun (f : PerLink S R → SU2Mat) (ℓ : PerLink S R) => su2MatToSU2 (f ℓ)) ∘
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : PerLink S R => SU2Mat) isSpatialPerLink).symm ∘
      Prod.map (MeasurableEquiv.piCongrLeft (fun _ => SU2Mat) eSp)
               (MeasurableEquiv.piCongrLeft (fun _ => SU2Mat) eTm) ∘
      Prod.map (MeasurableEquiv.curry (Fin R) S.Edge SU2Mat).symm
               (MeasurableEquiv.curry (Fin R) S.Site SU2Mat).symm =
      full4DToPerLink S R := by
    funext ⟨U, V⟩ ℓ
    cases ℓ with
    | spatial t e =>
      simp only [Function.comp_apply, Prod.map_apply, full4DToPerLink]
      congr 1
    | temporal t x =>
      simp only [Function.comp_apply, Prod.map_apply, full4DToPerLink]
      congr 1
  rwa [hfun] at htot

-- ============================================================================
-- Section 2: Exact All-Plaquette Action & Partition Function Transport
-- ============================================================================

/-- Complete finite set of all periodic plaquettes (both spatial and temporal) embedded in
`SU2WilsonMeasureAndGauge.Plaq (perSrc S R) (perDst S R)`. -/
def allPerPlaqs (S : SpatialSlice) (R : ℕ) [NeZero R] :
    Finset (Plaq (perSrc S R) (perDst S R)) := by
  classical
  exact Finset.univ.image (perPlaqToPlaq S R)

lemma allPerPlaqs_card (S : SpatialSlice) (R : ℕ) [NeZero R] (hp0 : Function.Injective S.p0) :
    (allPerPlaqs S R).card = R * (Fintype.card S.Plaq + Fintype.card S.Edge) := by
  classical
  unfold allPerPlaqs
  rw [Finset.card_image_of_injective _ (perPlaqToPlaq_injective S R hp0), Finset.card_univ]
  rw [Fintype.card_congr (perPlaqEquivSum S R), Fintype.card_sum, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin]
  ring

/-- Pointwise plaquette trace equality for spatial plaquettes. -/
lemma halfTr_perPlaq_spatial (S : SpatialSlice) (R : ℕ) [NeZero R]
    (p : (Fin R → SpatialConfig S) × PeriodicTemporalConfig S R) (t : Fin R) (q : S.Plaq) :
    SU2.halfTr (SU2WilsonMeasureAndGauge.plaqHolonomy (full4DToPerLink S R p)
      (perPlaqToPlaq S R (.spatial t q))) =
    halfReTr (CanonicalTransferOperatorVacuum.plaqHolonomy S (p.1 t) q) := by
  unfold SU2WilsonMeasureAndGauge.plaqHolonomy CanonicalTransferOperatorVacuum.plaqHolonomy
    perPlaqToPlaq OrientedLink.eval full4DToPerLink
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [← su2MatToSU2_inv, ← su2MatToSU2_inv, ← su2MatToSU2_mul, ← su2MatToSU2_mul,
      ← su2MatToSU2_mul, halfTr_su2MatToSU2]
  congr 1; group

/-- Pointwise plaquette trace equality for temporal plaquettes. -/
lemma halfTr_perPlaq_temporal (S : SpatialSlice) (R : ℕ) [NeZero R]
    (p : (Fin R → SpatialConfig S) × PeriodicTemporalConfig S R) (t : Fin R) (e : S.Edge) :
    SU2.halfTr (SU2WilsonMeasureAndGauge.plaqHolonomy (full4DToPerLink S R p)
      (perPlaqToPlaq S R (.temporal t e))) =
    halfReTr (temporalPlaqHolonomy S R p.1 p.2 t e) := by
  unfold SU2WilsonMeasureAndGauge.plaqHolonomy temporalPlaqHolonomy
    perPlaqToPlaq OrientedLink.eval full4DToPerLink
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [← su2MatToSU2_inv, ← su2MatToSU2_inv, ← su2MatToSU2_mul, ← su2MatToSU2_mul,
      ← su2MatToSU2_mul, halfTr_su2MatToSU2]
  congr 1; group

/-- **Exact Pointwise All-Links Wilson Action Equality:**
`wilsonAction (allPerPlaqs S R) (full4DToPerLink S R p) = full4DPeriodicWilsonAction S R p.1 p.2`. -/
theorem wilsonAction_full4DToPerLink (S : SpatialSlice) (R : ℕ) [NeZero R]
    (hp0 : Function.Injective S.p0)
    (p : (Fin R → SpatialConfig S) × PeriodicTemporalConfig S R) :
    SU2WilsonMeasureAndGauge.wilsonAction (allPerPlaqs S R) (full4DToPerLink S R p) =
      full4DPeriodicWilsonAction S R p.1 p.2 := by
  classical
  unfold SU2WilsonMeasureAndGauge.wilsonAction allPerPlaqs
  rw [Finset.sum_image (fun x _ y _ h => perPlaqToPlaq_injective S R hp0 h)]
  rw [Fintype.sum_equiv (perPlaqEquivSum S R) _
    (fun s => match s with
      | Sum.inl (t, q) => SU2.halfTr (SU2WilsonMeasureAndGauge.plaqHolonomy (full4DToPerLink S R p)
          (perPlaqToPlaq S R (.spatial t q)))
      | Sum.inr (t, e) => SU2.halfTr (SU2WilsonMeasureAndGauge.plaqHolonomy (full4DToPerLink S R p)
          (perPlaqToPlaq S R (.temporal t e))))
    (fun x => by cases x <;> rfl)]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [halfTr_perPlaq_spatial, halfTr_perPlaq_temporal]
  rw [← Finset.sum_add_distrib]
  rfl

/-- Exact pointwise Boltzmann weight equality. -/
theorem wilsonWeight_full4DToPerLink (S : SpatialSlice) (R : ℕ) [NeZero R]
    (hp0 : Function.Injective S.p0) (β : ℝ)
    (p : (Fin R → SpatialConfig S) × PeriodicTemporalConfig S R) :
    wilsonWeight β (allPerPlaqs S R) (full4DToPerLink S R p) =
      Real.exp (β * full4DPeriodicWilsonAction S R p.1 p.2) := by
  unfold wilsonWeight
  rw [wilsonAction_full4DToPerLink S R hp0 p]

/-- **MAIN THEOREM 2 (Exact Partition Function Equality — Closes P1 Unconditionally):**
For every `S : SpatialSlice` with injective `S.p0`, every `β : ℝ`, and every `R ≥ 1` (`[NeZero R]`):
  `wilsonZ (prodHaar (PerLink S R) su2HaarOnSU2) β (allPerPlaqs S R) =
     full4DPeriodicWilsonPartition S β R`. -/
theorem wilsonZ_perLink_eq_full4DPeriodicWilsonPartition (S : SpatialSlice) (R : ℕ) [NeZero R]
    (hp0 : Function.Injective S.p0) (β : ℝ) :
    wilsonZ (prodHaar (PerLink S R) su2HaarOnSU2) β (allPerPlaqs S R) =
      full4DPeriodicWilsonPartition S β R := by
  unfold wilsonZ full4DPeriodicWilsonPartition
  have hmp := measurePreserving_full4DToPerLink S R
  have hrew : (fun p => Real.exp (β * full4DPeriodicWilsonAction S R p.1 p.2)) =
      fun p => wilsonWeight β (allPerPlaqs S R) (full4DToPerLink S R p) := by
    funext p
    exact (wilsonWeight_full4DToPerLink S R hp0 β p).symm
  rw [hrew, ← hmp.map_eq]
  exact integral_map hmp.measurable.aemeasurable
    (by
      rw [hmp.map_eq]
      exact (measurable_wilsonWeight β (allPerPlaqs S R)).aestronglyMeasurable)

/-- **MAIN THEOREM 3 (Exact All-Representation Polymer Expansion of `full4DPeriodicWilsonPartition`):** -/
theorem full4DPeriodicWilsonPartition_div_c0_pow_eq_sum_powerset (S : SpatialSlice)
    (R : ℕ) [NeZero R] (hp0 : Function.Injective S.p0) (β : ℝ)
    [DecidableEq (Plaq (perSrc S R) (perDst S R))] :
    full4DPeriodicWilsonPartition S β R /
        (wilsonCharCoeff β 0) ^ (R * (Fintype.card S.Plaq + Fintype.card S.Edge)) =
      ∑ Γ ∈ (allPerPlaqs S R).powerset, nonAbelianPolymerWeight β Γ := by
  rw [← wilsonZ_perLink_eq_full4DPeriodicWilsonPartition S R hp0 β,
      ← allPerPlaqs_card S R hp0]
  exact wilsonZ_div_c0_pow_eq_sum_powerset β (allPerPlaqs S R)

/-- **MAIN THEOREM 4 (Exact All-Representation Polymer Expansion of the Seam-Gauge Cyclic Kernel Integral):**
Composes directly with `full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral`. -/
theorem seamGaugeProjectedCyclicKernelIntegral_div_c0_pow_eq_sum_powerset (S : SpatialSlice)
    (R : ℕ) [NeZero R] (hp0 : Function.Injective S.p0) (β : ℝ)
    [DecidableEq (Plaq (perSrc S R) (perDst S R))] :
    seamGaugeProjectedCyclicKernelIntegral S β R /
        (wilsonCharCoeff β 0) ^ (R * (Fintype.card S.Plaq + Fintype.card S.Edge)) =
      ∑ Γ ∈ (allPerPlaqs S R).powerset, nonAbelianPolymerWeight β Γ := by
  rw [← full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral]
  exact full4DPeriodicWilsonPartition_div_c0_pow_eq_sum_powerset S R hp0 β

/-- **Concrete Unconditional Instantiation on `spatialTorus3D L` (`L ≥ 1`, `R ≥ 1`, all `β : ℝ`):** -/
theorem spatialTorus3D_seamGauge_div_c0_pow_eq_sum_powerset (L R : ℕ) [NeZero L] [NeZero R]
    (β : ℝ) [DecidableEq (Plaq (perSrc (spatialTorus3D L) R) (perDst (spatialTorus3D L) R))] :
    seamGaugeProjectedCyclicKernelIntegral (spatialTorus3D L) β R /
        (wilsonCharCoeff β 0) ^ (6 * R * L ^ 3) =
      ∑ Γ ∈ (allPerPlaqs (spatialTorus3D L) R).powerset, nonAbelianPolymerWeight β Γ := by
  have hcnt := torus3D_plaq_and_edge_counts L
  have hmul : R * (Fintype.card (spatialTorus3D L).Plaq + Fintype.card (spatialTorus3D L).Edge) =
      6 * R * L ^ 3 := by
    rw [hcnt.2.2]; ring
  rw [← hmul]
  exact seamGaugeProjectedCyclicKernelIntegral_div_c0_pow_eq_sum_powerset
    (spatialTorus3D L) R (spatialTorus3D_p0_injective L) β

end MathIR.YM.SU2PeriodicAllLinksHaarBridge

#print axioms MathIR.YM.SU2PeriodicAllLinksHaarBridge.measurePreserving_su2MatToSU2
#print axioms MathIR.YM.SU2PeriodicAllLinksHaarBridge.su2MatToSU2_one
#print axioms MathIR.YM.SU2PeriodicAllLinksHaarBridge.su2MatToSU2_inv
#print axioms MathIR.YM.SU2PeriodicAllLinksHaarBridge.measurePreserving_full4DToPerLink
#print axioms MathIR.YM.SU2PeriodicAllLinksHaarBridge.allPerPlaqs_card
#print axioms MathIR.YM.SU2PeriodicAllLinksHaarBridge.wilsonAction_full4DToPerLink
#print axioms MathIR.YM.SU2PeriodicAllLinksHaarBridge.wilsonWeight_full4DToPerLink
#print axioms MathIR.YM.SU2PeriodicAllLinksHaarBridge.wilsonZ_perLink_eq_full4DPeriodicWilsonPartition
#print axioms MathIR.YM.SU2PeriodicAllLinksHaarBridge.full4DPeriodicWilsonPartition_div_c0_pow_eq_sum_powerset
#print axioms MathIR.YM.SU2PeriodicAllLinksHaarBridge.seamGaugeProjectedCyclicKernelIntegral_div_c0_pow_eq_sum_powerset
#print axioms MathIR.YM.SU2PeriodicAllLinksHaarBridge.spatialTorus3D_seamGauge_div_c0_pow_eq_sum_powerset
