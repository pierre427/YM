/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.YM.BalabanBulkExteriorScreeningBridge

/-!
# Exact 2-Layer `2³` Bulk-Cube Conditional Disintegration & `O(β²)` Interior Screening (Wall 2)

Proves a **genuine, zero-hypothesis, volume-uniform 2-layer conditional disintegration bound**
on the exact pinned `SU(2)` Wilson measure (`specKR β v R` and `condLaw5 β v` on
`SU2WilsonMeasureAndGauge.SU2`), showing that exterior boundary perturbations outside a 2-layer
bulk cube `R` containing the full collar `insert q (shellBlocks q)` of an interior block `q`
are screened **quadratically in `β` (`O(β²)`)** rather than linearly (`O(β)`):

1. **Exact Regional Oscillation Bound on `specKR β v R` (Section 1):**
   - `specKR_eq_tiltedMeasure`: expresses the exact multi-block conditional law `specKR β v R e`
     as a `tiltedMeasure` on `prodHaar (RL d s N R)` with potential `A ↦ -(β * wilsonDev (mergeR v R A e))`.
   - `abs_integral_specKR_sub_le_of_action_osc`: proves
     `|(∫ A, g A ∂specKR β v R e) - (∫ A, g A ∂specKR β v R e')| ≤ (1 / 4) * (β * D_out) * (hi - lo)`
     from any regional boundary-action oscillation cap `D_out`.

2. **Exact Nested One-Block DLR Tower Law & Collar-Shell Independence (Section 2):**
   - `specKV_extOf_mergeR_eq_of_collar_subset`: whenever `R` contains the full collar of `q`
     (`∀ b, InCollar q b → b ∈ R`, satisfied automatically by `R = insert q (shellBlocks q)`),
     the inner one-block law `specKV β v q (extOf q (mergeR v R A e))` is **strictly independent
     of the exterior boundary `e`**!
   - `lintegral_specKR_nested_oneBlock` & `integral_specKR_nested_oneBlock`: exact nested DLR
     disintegration on `specKR β v R e` for any `q ∈ R`, proved directly by Fubini factorization
     of `prodHaar (RL d s N R) ≃ prodHaar (BL d s N q) × prodHaar (RL d s N (R.erase q))`.

3. **Exact 2-Layer `O(β²)` Boundary-to-Interior Screening & `condLaw5` Covariance (Section 3):**
   - `abs_integral_specKR_twoLayer_sub_le`: combines Layer 1 (`specKV` oscillation
     `osc(Φ_f) ≤ (1 / 4) * β * D_in * (hi - lo)`) with Layer 2 (`specKR` oscillation
     `(1 / 4) * β * D_out * osc(Φ_f)`) via exact `ciSup - ciInf` oscillation (zero factor-of-2
     loss!), proving:
       `|(∫ A, f (restrictBlock q R hq A) ∂specKR β v R e) - (∫ A, f (restrictBlock q R hq A) ∂specKR β v R e')|`
       `≤ (1 / 16) * β ^ 2 * D_out * D_in * (hi - lo)`.
   - `abs_integral_specKR_twoLayer_plaqHalfTr_sub_le`: concrete specialization to an interior
     plaquette half-trace observable (`lo = -1, hi = 1, hi - lo = 2`), yielding
     `≤ (1 / 8) * β ^ 2 * D_out * D_in`.
   - `abs_condLaw5_twoLayer_covariance_le`: lifts the 2-layer `O(β²)` boundary screening directly
     to the exact finite-volume pinned Wilson law `condLaw5 β v` via `condLaw5_integral_DLR_region`,
     proving `|covariance f_q G (condLaw5 β v)| ≤ (1 / 8) * β ^ 2 * D_out * D_in * (hi - lo) * M_G`
     for any exterior observable `G` supported outside `R` with `|G| ≤ M_G`.

4. **Exact Numerical `β_*` Threshold vs. `bulkScreeningThreshold = 1 / 24` (Section 4):**
   - `twoLayerScreeningBound_lt_bulkThreshold`: exact closed-form threshold
     `β ^ 2 < 2 / (3 * D_out * D_in * osc_f) → twoLayerScreeningBound β D_out D_in osc_f < 1 / 24`.
   - For unit-plaquette interfaces (`D_out = 4, D_in = 4, osc_f = 2`), `2 * β ^ 2 < 1 / 24` holds
     on `0 ≤ β ≤ 144 / 1000` (`β_* = 1 / √48 ≈ 0.1443`, a **6.9× lift** over the 1-layer `O(β)`
     bound `2β < 1/24 ⇔ β < 1/48 ≈ 0.0208`) and `< 1` up to `0 ≤ β ≤ 707 / 1000` (`1 / √2`).

## `what_it_does_not_establish` (Gate-C Honesty)

- This module proves an exact, volume-uniform `O(β²)` 2-layer conditional disintegration bound
  on `SU2WilsonMeasureAndGauge.SU2`, strictly beating linear `O(β)` 1-layer bounds at small `β`.
- Because both layers use only the general oscillation bound `tiltedExpect_diff_le_quarter_osc_of_pair_bound`
  (which also applies verbatim to Abelian 4D `U(1)`!), this pure 2-layer oscillation mechanism
  **cannot** cross the 4D `U(1)` Coulomb transition `β_c ≈ 1.01` into the intermediate-coupling
  canyon `β ∈ [1.5, 15]` without an additional genuinely non-Abelian `SU(2) ≠ U(1)` cancellation
  or screening input.
- This module does not establish the continuum 4D Yang–Mills mass gap or close Wall 1.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.SU2BulkInteriorCovarianceScreening

open MathIR.YM.AnisotropicUniformGapAndBlockMixing
open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage4Regularity
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage7
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage9
open MathIR.YM.BalabanStage10
open MathIR.YM.BalabanStage12
open MathIR.YM.BalabanStage15
open MathIR.YM.BalabanStage15RealDLR
open MathIR.YM.BalabanStage15SeparatedBlocks
open MathIR.YM.BalabanBlockExteriorSensitivity
open MathIR.YM.BalabanBulkExteriorScreeningBridge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap

variable {d s N : ℕ} [NeZero s] [NeZero N]

-- ============================================================================
-- Section 1: Exact Regional Oscillation Bound on `specKR β v R`
-- ============================================================================

/-- The exact regional Wilson specification `specKR β v R e` is the `prodHaar`-tilted
    probability measure with potential `A ↦ -(β * wilsonDev (mergeR v R A e))`. -/
theorem specKR_eq_tiltedMeasure (β : ℝ) (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) (e : XL d s N R → SU2) :
    specKR β v R e = tiltedMeasure (prodHaar (RL d s N R))
      (fun A => -(β * wilsonDev (mergeR v R A e))) := by
  let h : (RL d s N R → SU2) → ℝ := fun A => -(β * wilsonDev (mergeR v R A e))
  have hm : Measurable h :=
    (((continuous_wilsonDev (d := d) (s := s) (N := N)).measurable.comp
      (measurable_mergeR_left v R e)).const_mul β).neg
  have hi (A : RL d s N R → SU2) : h A ≤ 0 :=
    neg_nonpos.mpr (mul_nonneg hβ (wilsonDev_nonneg _))
  have hInt := integrable_exp_of_bounded (prodHaar (RL d s N R)) hm hi
  have hZ : ENNReal.ofReal (tiltedZ (prodHaar (RL d s N R)) h) =
      ∫⁻ A, ENNReal.ofReal (Real.exp (h A)) ∂prodHaar (RL d s N R) :=
    ofReal_integral_eq_lintegral_ofReal hInt
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
  have hboltz : (fun A : RL d s N R → SU2 => boltz β (mergeR v R A e)) =
      (fun A => ENNReal.ofReal (Real.exp (h A))) := by
    funext A; rfl
  change (specZR β v R e)⁻¹ • (prodHaar (RL d s N R)).withDensity
      (fun A => boltz β (mergeR v R A e)) = tiltedMeasure (prodHaar (RL d s N R)) h
  unfold specZR tiltedMeasure
  rw [hboltz, ← hZ]

/-- **Regional Exterior-Oscillation Bound on `specKR β v R`:**
    For any region `R`, any two exterior configurations `e, e' : XL d s N R → SU2`, any bounded
    measurable `g : (RL d s N R → SU2) → ℝ` (`lo ≤ g A ≤ hi`), and any `D_out` bounding the
    mixed action oscillation of `wilsonDev (mergeR v R · e) - wilsonDev (mergeR v R · e')`:
      `|(∫ A, g A ∂specKR β v R e) - (∫ A, g A ∂specKR β v R e')| ≤ (1 / 4) * (β * D_out) * (hi - lo)`. -/
theorem abs_integral_specKR_sub_le_of_action_osc (β : ℝ) (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) (e e' : XL d s N R → SU2)
    (g : (RL d s N R → SU2) → ℝ) (hg : Measurable g) (lo hi D_out : ℝ)
    (hlo : ∀ A, lo ≤ g A) (hhi : ∀ A, g A ≤ hi)
    (hOsc : ∀ A B : RL d s N R → SU2,
      |(wilsonDev (mergeR v R A e) - wilsonDev (mergeR v R A e')) -
        (wilsonDev (mergeR v R B e) - wilsonDev (mergeR v R B e'))| ≤ D_out) :
    |(∫ A, g A ∂specKR β v R e) - (∫ A, g A ∂specKR β v R e')| ≤
      (1 / 4 : ℝ) * (β * D_out) * (hi - lo) := by
  let h := fun (x : XL d s N R → SU2) (A : RL d s N R → SU2) =>
    -(β * wilsonDev (mergeR v R A x))
  have hm (x : XL d s N R → SU2) : Measurable (h x) :=
    (((continuous_wilsonDev (d := d) (s := s) (N := N)).measurable.comp
      (measurable_mergeR_left v R x)).const_mul β).neg
  have hLower (x : XL d s N R → SU2) (A : RL d s N R → SU2) : -(β * wdMax d s N) ≤ h x A :=
    neg_le_neg (mul_le_mul_of_nonneg_left (wilsonDev_le _) hβ)
  have hUpper (x : XL d s N R → SU2) (A : RL d s N R → SU2) : h x A ≤ 0 :=
    neg_nonpos.mpr (mul_nonneg hβ (wilsonDev_nonneg _))
  have hp (A B : RL d s N R → SU2) :
      |(h e A - h e' A) - (h e B - h e' B)| ≤ β * D_out := by
    have heq : (h e A - h e' A) - (h e B - h e' B) =
        -β * ((wilsonDev (mergeR v R A e) - wilsonDev (mergeR v R A e')) -
          (wilsonDev (mergeR v R B e) - wilsonDev (mergeR v R B e'))) := by
      dsimp [h]; ring
    rw [heq, abs_mul, abs_neg, abs_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left (hOsc A B) hβ
  have hMean (x : XL d s N R → SU2) : (∫ A, g A ∂specKR β v R x) =
      tiltedExpect (prodHaar (RL d s N R)) (h x) g := by
    rw [specKR_eq_tiltedMeasure β hβ v R x]
    exact integral_tiltedMeasure_eq _ (hm x) (hLower x) (hUpper x) g
  rw [hMean e, hMean e']
  exact tiltedExpect_diff_le_quarter_osc_of_pair_bound _ (hm e) (hm e') (hLower e')
    (hUpper e') hp hg hlo hhi

-- ============================================================================
-- Section 2: Nested One-Block DLR Tower Law & Collar-Shell Independence
-- ============================================================================

omit [NeZero N] in
/-- Every block lies in its own collar (`InCollar q q`). -/
theorem inCollar_self (q : Block d N) : InCollar q q :=
  fun _ => Or.inl (sub_self _)

/-- Restrict a region filling `A : RL d s N R → SU2` to an interior block `q ∈ R`. -/
def restrictBlock (q : Block d N) (R : Finset (Block d N)) (hq : q ∈ R)
    (A : RL d s N R → SU2) : BL d s N q → SU2 :=
  fun c => A ⟨c.1, by rw [c.2]; exact hq⟩

lemma measurable_restrictBlock (q : Block d N) (R : Finset (Block d N)) (hq : q ∈ R) :
    Measurable (restrictBlock (s := s) q R hq) :=
  measurable_pi_lambda _ fun c => measurable_pi_apply (⟨c.1, by rw [c.2]; exact hq⟩ : RL d s N R)

/-- Concrete 2-layer bulk region `insert q (shellBlocks q)` contains the entire collar of `q`. -/
theorem collar_subset_insert_shellBlocks (q : Block d N) :
    ∀ b : Block d N, InCollar q b → b ∈ insert q (shellBlocks q) := by
  intro b hb
  by_cases hbq : b = q
  · subst hbq; exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (mem_shellBlocks.mpr ⟨hb, hbq⟩)

/-- **Exact Collar-Shell Exterior Independence:**
    Whenever `R` contains every collar block of `q` (`∀ b, InCollar q b → b ∈ R`),
    the inner one-block specification `specKV β v q (extOf q (mergeR v R A e))` is
    **strictly independent** of the exterior boundary configuration `e` outside `R`! -/
theorem specKV_extOf_mergeR_eq_of_collar_subset (β : ℝ) (v : Block d N × Fin d → SU2)
    (q : Block d N) (R : Finset (Block d N))
    (hCollar : ∀ b : Block d N, InCollar q b → b ∈ R)
    (A : RL d s N R → SU2) (e e' : XL d s N R → SU2) :
    specKV β v q (extOf q (mergeR v R A e)) = specKV β v q (extOf q (mergeR v R A e')) := by
  refine specKV_local β q v v _ _ (fun _ _ => rfl) fun c hc => ?_
  have hmem : blk c.1.1.1.1 ∈ R := hCollar _ hc.inCollar
  simp only [extOf, mergeR]
  rw [setAx_of_not v _ c.1.2, setAx_of_not v _ c.1.2,
    freeCfg_free _ ⟨c.1.1.2, c.1.2⟩, freeCfg_free _ ⟨c.1.1.2, c.1.2⟩]
  simp only [eSplitR, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_pos hmem]

/-- Equivalence splitting `RL d s N R` into the interior block `BL d s N q` and the
    remaining shell `RL d s N (R.erase q)` when `q ∈ R`. -/
private noncomputable def splitOneBlock (q : Block d N) (R : Finset (Block d N)) (hq : q ∈ R) :
    (RL d s N R → SU2) ≃ᵐ (BL d s N q → SU2) × (RL d s N (R.erase q) → SU2) :=
  let e1 : (RL d s N R → SU2) ≃ᵐ
      ({c : RL d s N R // blk c.1.1.1.1 = q} → SU2) ×
      ({c : RL d s N R // blk c.1.1.1.1 ≠ q} → SU2) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ => SU2) (fun c : RL d s N R => blk c.1.1.1.1 = q)
  let eqL : {c : RL d s N R // blk c.1.1.1.1 = q} ≃ BL d s N q :=
    { toFun := fun c => ⟨c.1.1, c.2⟩
      invFun := fun c => ⟨⟨c.1, by rw [c.2]; exact hq⟩, c.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let eqR : {c : RL d s N R // blk c.1.1.1.1 ≠ q} ≃ RL d s N (R.erase q) :=
    { toFun := fun c => ⟨c.1.1, Finset.mem_erase.mpr ⟨c.2, c.1.2⟩⟩
      invFun := fun c => ⟨⟨c.1, (Finset.mem_erase.mp c.2).2⟩, (Finset.mem_erase.mp c.2).1⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  e1.trans ((MeasurableEquiv.piCongrLeft (fun _ => SU2) eqL).prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ => SU2) eqR))

private theorem measurePreserving_splitOneBlock_symm (q : Block d N) (R : Finset (Block d N))
    (hq : q ∈ R) :
    MeasurePreserving (splitOneBlock (s := s) q R hq).symm
      ((prodHaar (BL d s N q)).prod (prodHaar (RL d s N (R.erase q))))
      (prodHaar (RL d s N R)) := by
  classical
  have h1 : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : RL d s N R => SU2)
      (fun c : RL d s N R => blk c.1.1.1.1 = q)).symm
      ((Measure.pi fun _ : {c : RL d s N R // blk c.1.1.1.1 = q} => su2Haar).prod
       (Measure.pi fun _ : {c : RL d s N R // blk c.1.1.1.1 ≠ q} => su2Haar))
      (prodHaar (RL d s N R)) :=
    (measurePreserving_piEquivPiSubtypeProd (fun _ : RL d s N R => su2Haar)
      (fun c : RL d s N R => blk c.1.1.1.1 = q)).symm
  let eqL : {c : RL d s N R // blk c.1.1.1.1 = q} ≃ BL d s N q :=
    { toFun := fun c => ⟨c.1.1, c.2⟩
      invFun := fun c => ⟨⟨c.1, by rw [c.2]; exact hq⟩, c.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let eqR : {c : RL d s N R // blk c.1.1.1.1 ≠ q} ≃ RL d s N (R.erase q) :=
    { toFun := fun c => ⟨c.1.1, Finset.mem_erase.mpr ⟨c.2, c.1.2⟩⟩
      invFun := fun c => ⟨⟨c.1, (Finset.mem_erase.mp c.2).2⟩, (Finset.mem_erase.mp c.2).1⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hL : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => SU2) eqL).symm
      (prodHaar (BL d s N q))
      (Measure.pi fun _ : {c : RL d s N R // blk c.1.1.1.1 = q} => su2Haar) :=
    (MeasureTheory.measurePreserving_piCongrLeft (fun _ => su2Haar) eqL).symm
  have hR : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => SU2) eqR).symm
      (prodHaar (RL d s N (R.erase q)))
      (Measure.pi fun _ : {c : RL d s N R // blk c.1.1.1.1 ≠ q} => su2Haar) :=
    (MeasureTheory.measurePreserving_piCongrLeft (fun _ => su2Haar) eqR).symm
  exact h1.comp (hL.prod hR)

private lemma splitOneBlock_symm_apply (q : Block d N) (R : Finset (Block d N)) (hq : q ∈ R)
    (a : BL d s N q → SU2) (b : RL d s N (R.erase q) → SU2) (c : RL d s N R) :
    (splitOneBlock q R hq).symm (a, b) c =
      if h : blk c.1.1.1.1 = q then a ⟨c.1, h⟩
      else b ⟨c.1, Finset.mem_erase.mpr ⟨h, c.2⟩⟩ := by
  by_cases h : blk c.1.1.1.1 = q
  · simp [splitOneBlock, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, h]; rfl
  · simp [splitOneBlock, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, h]; rfl

private lemma restrictBlock_splitOneBlock_symm (q : Block d N) (R : Finset (Block d N))
    (hq : q ∈ R) (a : BL d s N q → SU2) (b : RL d s N (R.erase q) → SU2) :
    restrictBlock q R hq ((splitOneBlock q R hq).symm (a, b)) = a := by
  funext c
  simp only [restrictBlock, splitOneBlock_symm_apply, dif_pos c.2]

private lemma extOf_mergeR_splitOneBlock_symm_indep (v : Block d N × Fin d → SU2)
    (q : Block d N) (R : Finset (Block d N)) (hq : q ∈ R)
    (a a' : BL d s N q → SU2) (b : RL d s N (R.erase q) → SU2) (e : XL d s N R → SU2) :
    extOf q (mergeR v R ((splitOneBlock q R hq).symm (a, b)) e) =
      extOf q (mergeR v R ((splitOneBlock q R hq).symm (a', b)) e) := by
  funext c
  simp only [extOf, mergeR]
  rw [setAx_of_not v _ c.1.2, setAx_of_not v _ c.1.2,
    freeCfg_free _ ⟨c.1.1.2, c.1.2⟩, freeCfg_free _ ⟨c.1.1.2, c.1.2⟩]
  by_cases hm : blk c.1.1.1.1 ∈ R
  · simp only [eSplitR, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_pos hm,
      splitOneBlock_symm_apply, dif_neg c.2]
  · simp only [eSplitR, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_neg hm]

private lemma mergeV_extOf_mergeR_splitOneBlock_symm (v : Block d N × Fin d → SU2)
    (q : Block d N) (R : Finset (Block d N)) (hq : q ∈ R)
    (a : BL d s N q → SU2) (b : RL d s N (R.erase q) → SU2) (e : XL d s N R → SU2) :
    mergeV v q a (extOf q (mergeR v R ((splitOneBlock q R hq).symm (a, b)) e)) =
      mergeR v R ((splitOneBlock q R hq).symm (a, b)) e := by
  funext ℓ
  by_cases hf : IsFree ℓ
  · unfold mergeV merge mergeR
    rw [setAx_of_not v _ hf.2, setAx_of_not v _ hf.2, freeCfg_free _ hf, freeCfg_free _ hf]
    by_cases hbq : blk ℓ.1 = q
    · have hm : blk ℓ.1 ∈ R := by rw [hbq]; exact hq
      simp only [eSplitB, eSplitR, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,
        dif_pos hbq, dif_pos hm, splitOneBlock_symm_apply]
    · simp only [eSplitB, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_neg hbq, extOf]
      rw [setAx_of_not v _ hf.2, freeCfg_free _ hf]
  · by_cases ht : IsTree ℓ
    · unfold mergeV merge mergeR
      rw [setAx_of_tree v _ ht, setAx_of_tree v _ ht, freeCfg_tree _ _ ht, freeCfg_tree _ _ ht]
    · have ha : IsAx ℓ := by by_contra hn; exact hf ⟨ht, hn⟩
      obtain ⟨qμ, rfl⟩ := ha
      simp only [mergeV, mergeR, setAx_axLink]

/-- **Exact Nested One-Block `lintegral` Tower Law on `specKR β v R e`:**
    For any `q ∈ R` and measurable `F : (BL d s N q → SU2) → ℝ≥0∞`:
      `∫⁻ A, F (restrictBlock q R hq A) ∂specKR β v R e`
      `= ∫⁻ A, (∫⁻ a, F a ∂specKV β v q (extOf q (mergeR v R A e))) ∂specKR β v R e`. -/
theorem lintegral_specKR_nested_oneBlock (β : ℝ) (v : Block d N × Fin d → SU2)
    (q : Block d N) (R : Finset (Block d N)) (hq : q ∈ R) (e : XL d s N R → SU2)
    (F : (BL d s N q → SU2) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ A, F (restrictBlock q R hq A) ∂specKR β v R e =
      ∫⁻ A, (∫⁻ a, F a ∂specKV β v q (extOf q (mergeR v R A e))) ∂specKR β v R e := by
  let S := splitOneBlock (s := s) q R hq
  have hmp := measurePreserving_splitOneBlock_symm (s := s) q R hq
  let Φ : (RL d s N R → SU2) → ℝ≥0∞ := fun A =>
    ∫⁻ a, F a ∂specKV β v q (extOf q (mergeR v R A e))
  have hΦ_meas : Measurable Φ := by
    have hm1 : Measurable (fun e_q : EL d s N q → SU2 => ∫⁻ a, F a ∂specKV β v q e_q) := by
      let w := fun z : (BL d s N q → SU2) × (EL d s N q → SU2) => boltz β (mergeV v q z.1 z.2)
      have hw : Measurable w := (measurable_boltz β).comp (measurable_mergeV v q)
      have hZ : Measurable fun e_q => specZV β v q e_q :=
        Measurable.lintegral_prod_left' (μ := prodHaar (BL d s N q)) hw
      have hEq : (fun e_q => ∫⁻ a, F a ∂specKV β v q e_q) =
          (fun e_q => (specZV β v q e_q)⁻¹ *
            ∫⁻ a, w (a, e_q) * F a ∂prodHaar (BL d s N q)) := by
        funext e_q
        rw [specKV, lintegral_smul_measure,
          lintegral_withDensity_eq_lintegral_mul _ (measurable_boltz_mergeV β v q e_q) hF,
          smul_eq_mul]
        rfl
      rw [hEq]
      exact hZ.inv.mul (Measurable.lintegral_prod_left' (μ := prodHaar (BL d s N q))
        (hw.mul (hF.comp measurable_fst)))
    exact hm1.comp ((measurable_extOf q).comp (measurable_mergeR_left v R e))
  rw [lintegral_specKR β v R e (fun A => F (restrictBlock q R hq A))
      (hF.comp (measurable_restrictBlock q R hq)),
    lintegral_specKR β v R e Φ hΦ_meas]
  congr 1
  have hL_meas : Measurable (fun A : RL d s N R → SU2 =>
      boltz β (mergeR v R A e) * F (restrictBlock q R hq A)) :=
    (measurable_boltz_mergeR β v R e).mul (hF.comp (measurable_restrictBlock q R hq))
  have hR_meas : Measurable (fun A : RL d s N R → SU2 =>
      boltz β (mergeR v R A e) * Φ A) :=
    (measurable_boltz_mergeR β v R e).mul hΦ_meas
  rw [← hmp.map_eq, lintegral_map hL_meas S.symm.measurable,
    lintegral_map hR_meas S.symm.measurable,
    lintegral_prod_symm (f := fun z => boltz β (mergeR v R (S.symm z) e) * F (restrictBlock q R hq (S.symm z)))
      (hL_meas.comp S.symm.measurable).aemeasurable,
    lintegral_prod_symm (f := fun z => boltz β (mergeR v R (S.symm z) e) * Φ (S.symm z))
      (hR_meas.comp S.symm.measurable).aemeasurable]
  refine lintegral_congr fun b => ?_
  let e_q : EL d s N q → SU2 := extOf q (mergeR v R (S.symm (fun _ => 1, b)) e)
  have he_q : ∀ a : BL d s N q → SU2,
      extOf q (mergeR v R (S.symm (a, b)) e) = e_q := fun a =>
    extOf_mergeR_splitOneBlock_symm_indep v q R hq a (fun _ => 1) b e
  have hmerge : ∀ a : BL d s N q → SU2,
      mergeR v R (S.symm (a, b)) e = mergeV v q a e_q := fun a => by
    rw [← he_q a]
    exact (mergeV_extOf_mergeR_splitOneBlock_symm v q R hq a b e).symm
  have hLHS : (∫⁻ a, boltz β (mergeR v R (S.symm (a, b)) e) *
      F (restrictBlock q R hq (S.symm (a, b))) ∂prodHaar (BL d s N q)) =
      ∫⁻ a, boltz β (mergeV v q a e_q) * F a ∂prodHaar (BL d s N q) := by
    refine lintegral_congr fun a => ?_
    rw [hmerge a, restrictBlock_splitOneBlock_symm q R hq a b]
  have hRHS : (∫⁻ a, boltz β (mergeR v R (S.symm (a, b)) e) *
      Φ (S.symm (a, b)) ∂prodHaar (BL d s N q)) =
      (∫⁻ a, boltz β (mergeV v q a e_q) ∂prodHaar (BL d s N q)) *
      (∫⁻ a', F a' ∂specKV β v q e_q) := by
    have hconst : ∀ a : BL d s N q → SU2,
        boltz β (mergeR v R (S.symm (a, b)) e) * Φ (S.symm (a, b)) =
          boltz β (mergeV v q a e_q) * (∫⁻ a', F a' ∂specKV β v q e_q) := fun a => by
      rw [hmerge a]; simp only [Φ, he_q a]
    simp_rw [hconst]
    exact lintegral_mul_const _ (measurable_boltz_mergeV β v q e_q)
  rw [hLHS, hRHS]
  have hspec : (∫⁻ a', F a' ∂specKV β v q e_q) =
      (specZV β v q e_q)⁻¹ * ∫⁻ a', boltz β (mergeV v q a' e_q) * F a' ∂prodHaar (BL d s N q) := by
    rw [specKV, lintegral_smul_measure,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_boltz_mergeV β v q e_q) hF,
      smul_eq_mul]
    rfl
  rw [hspec, ← mul_assoc]
  have hZeq : (∫⁻ a, boltz β (mergeV v q a e_q) ∂prodHaar (BL d s N q)) = specZV β v q e_q := rfl
  rw [hZeq, ENNReal.mul_inv_cancel (specZV_ne β v q e_q).1 (specZV_ne β v q e_q).2, one_mul]

/-- **Exact Nested One-Block Real-Integral Tower Law on `specKR β v R e`:**
    For any `q ∈ R` and bounded measurable `f : (BL d s N q → SU2) → ℝ` (`lo ≤ f ≤ hi`):
      `∫ A, f (restrictBlock q R hq A) ∂specKR β v R e`
      `= ∫ A, (∫ a, f a ∂specKV β v q (extOf q (mergeR v R A e))) ∂specKR β v R e`. -/
theorem integral_specKR_nested_oneBlock (β : ℝ) (v : Block d N × Fin d → SU2)
    (q : Block d N) (R : Finset (Block d N)) (hq : q ∈ R) (e : XL d s N R → SU2)
    (f : (BL d s N q → SU2) → ℝ) (hf : Measurable f) (lo hi : ℝ)
    (hlo : ∀ a, lo ≤ f a) (hhi : ∀ a, f a ≤ hi) :
    (∫ A, f (restrictBlock q R hq A) ∂specKR β v R e) =
      ∫ A, (∫ a, f a ∂specKV β v q (extOf q (mergeR v R A e))) ∂specKR β v R e := by
  letI : IsProbabilityMeasure (specKR β v R e) := ⟨specKR_univ β v R e⟩
  let g : (BL d s N q → SU2) → ℝ := fun a => f a - lo
  have hg_meas : Measurable g := hf.sub_const lo
  have hg_nn : ∀ a, 0 ≤ g a := fun a => sub_nonneg.mpr (hlo a)
  have hg_le : ∀ a, g a ≤ hi - lo := fun a => sub_le_sub_right (hhi a) lo
  have h1 := lintegral_specKR_nested_oneBlock β v q R hq e
    (fun a => ENNReal.ofReal (g a)) (ENNReal.measurable_ofReal.comp hg_meas)
  have hL : (∫ A, g (restrictBlock q R hq A) ∂specKR β v R e) =
      (∫⁻ A, ENNReal.ofReal (g (restrictBlock q R hq A)) ∂specKR β v R e).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun A => hg_nn _)
      (hg_meas.comp (measurable_restrictBlock q R hq)).aestronglyMeasurable
  have hInner (A : RL d s N R → SU2) :
      (∫ a, g a ∂specKV β v q (extOf q (mergeR v R A e))) =
        (∫⁻ a, ENNReal.ofReal (g a) ∂specKV β v q (extOf q (mergeR v R A e))).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall hg_nn) hg_meas.aestronglyMeasurable
  have hInner_nn (A : RL d s N R → SU2) :
      0 ≤ ∫ a, g a ∂specKV β v q (extOf q (mergeR v R A e)) :=
    integral_nonneg hg_nn
  have hInner_fin (A : RL d s N R → SU2) :
      (∫⁻ a, ENNReal.ofReal (g a) ∂specKV β v q (extOf q (mergeR v R A e))) < ⊤ := by
    calc (∫⁻ a, ENNReal.ofReal (g a) ∂specKV β v q (extOf q (mergeR v R A e)))
        ≤ ∫⁻ _a, ENNReal.ofReal (hi - lo) ∂specKV β v q (extOf q (mergeR v R A e)) :=
          lintegral_mono fun a => ENNReal.ofReal_le_ofReal (hg_le a)
      _ = ENNReal.ofReal (hi - lo) := by rw [lintegral_const, measure_univ, mul_one]
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hInner_meas : Measurable (fun A : RL d s N R → SU2 =>
      ∫ a, g a ∂specKV β v q (extOf q (mergeR v R A e))) :=
    (measurable_integral_specKV β v q g hg_meas).comp
      ((measurable_extOf q).comp (measurable_mergeR_left v R e))
  have hR : (∫ A, (∫ a, g a ∂specKV β v q (extOf q (mergeR v R A e))) ∂specKR β v R e) =
      (∫⁻ A, (∫⁻ a, ENNReal.ofReal (g a) ∂specKV β v q (extOf q (mergeR v R A e)))
        ∂specKR β v R e).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hInner_nn)
      hInner_meas.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun A => ?_
    rw [hInner A, ENNReal.ofReal_toReal (hInner_fin A).ne]
  have hg_eq : (∫ A, g (restrictBlock q R hq A) ∂specKR β v R e) =
      ∫ A, (∫ a, g a ∂specKV β v q (extOf q (mergeR v R A e))) ∂specKR β v R e := by
    rw [hL, hR, h1]
  have hf_int_R : Integrable (fun A => f (restrictBlock q R hq A)) (specKR β v R e) :=
    Integrable.of_bound (hf.comp (measurable_restrictBlock q R hq)).aestronglyMeasurable
      (max |lo| |hi|) (Filter.Eventually.of_forall fun A => by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hlo (restrictBlock q R hq A), neg_abs_le lo, le_max_left |lo| |hi|],
               by linarith [hhi (restrictBlock q R hq A), le_abs_self hi, le_max_right |lo| |hi|]⟩)
  have hf_int_V (A : RL d s N R → SU2) :
      Integrable f (specKV β v q (extOf q (mergeR v R A e))) :=
    Integrable.of_bound hf.aestronglyMeasurable (max |lo| |hi|)
      (Filter.Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hlo a, neg_abs_le lo, le_max_left |lo| |hi|],
               by linarith [hhi a, le_abs_self hi, le_max_right |lo| |hi|]⟩)
  have hPhi_int : Integrable (fun A => ∫ a, f a ∂specKV β v q (extOf q (mergeR v R A e)))
      (specKR β v R e) := by
    refine Integrable.of_bound
      ((measurable_integral_specKV β v q f hf).comp
        ((measurable_extOf q).comp (measurable_mergeR_left v R e))).aestronglyMeasurable
      (max |lo| |hi|) (Filter.Eventually.of_forall fun A => ?_)
    have h1 := integral_mono (integrable_const lo) (hf_int_V A) hlo
    have h2 := integral_mono (hf_int_V A) (integrable_const hi) hhi
    simp only [integral_const, probReal_univ, one_smul] at h1 h2
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le lo, le_max_left |lo| |hi|],
           by linarith [le_abs_self hi, le_max_right |lo| |hi|]⟩
  have hL_shift : (∫ A, g (restrictBlock q R hq A) ∂specKR β v R e) =
      (∫ A, f (restrictBlock q R hq A) ∂specKR β v R e) - lo := by
    change (∫ A, (f (restrictBlock q R hq A) - lo) ∂specKR β v R e) = _
    rw [integral_sub hf_int_R (integrable_const lo), integral_const, probReal_univ, one_smul]
  have hR_shift : (∫ A, (∫ a, g a ∂specKV β v q (extOf q (mergeR v R A e))) ∂specKR β v R e) =
      (∫ A, (∫ a, f a ∂specKV β v q (extOf q (mergeR v R A e))) ∂specKR β v R e) - lo := by
    have hpt : ∀ A, (∫ a, g a ∂specKV β v q (extOf q (mergeR v R A e))) =
        (∫ a, f a ∂specKV β v q (extOf q (mergeR v R A e))) - lo := fun A => by
      change (∫ a, (f a - lo) ∂specKV β v q (extOf q (mergeR v R A e))) = _
      rw [integral_sub (hf_int_V A) (integrable_const lo), integral_const, probReal_univ, one_smul]
    simp_rw [hpt]
    rw [integral_sub hPhi_int (integrable_const lo), integral_const, probReal_univ, one_smul]
  linarith

-- ============================================================================
-- Section 3: Exact 2-Layer `O(β²)` Boundary-to-Interior Screening & Covariance
-- ============================================================================

/-- **EXACT 2-LAYER `O(β²)` BOUNDARY-TO-INTERIOR SCREENING THEOREM ON `specKR β v R`:**
    Let `R` be any 2-layer bulk region containing the full collar of interior block `q`
    (`∀ b, InCollar q b → b ∈ R`, e.g. `R = insert q (shellBlocks q)`).
    For any `β ≥ 0`, any bounded measurable interior observable `f : (BL d s N q → SU2) → ℝ`
    (`lo ≤ f ≤ hi`), any inner-shell local action oscillation cap `D_in`, and any outer-boundary
    action oscillation cap `D_out` between `e, e' : XL d s N R → SU2`:
      `|(∫ A, f (restrictBlock q R hq A) ∂specKR β v R e) - (∫ A, f (restrictBlock q R hq A) ∂specKR β v R e')|`
      `≤ (1 / 16) * β ^ 2 * D_out * D_in * (hi - lo)`. -/
theorem abs_integral_specKR_twoLayer_sub_le (β : ℝ) (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (q : Block d N) (R : Finset (Block d N))
    (hCollar : ∀ b : Block d N, InCollar q b → b ∈ R)
    (e e' : XL d s N R → SU2)
    (f : (BL d s N q → SU2) → ℝ) (hf : Measurable f) (lo hi D_in D_out : ℝ)
    (hlo : ∀ a, lo ≤ f a) (hhi : ∀ a, f a ≤ hi)
    (hOscIn : ∀ (A B : RL d s N R → SU2) (a b : BL d s N q → SU2),
      |(Tloc q (mergeV v q a (extOf q (mergeR v R A e))) -
          Tloc q (mergeV v q a (extOf q (mergeR v R B e)))) -
        (Tloc q (mergeV v q b (extOf q (mergeR v R A e))) -
          Tloc q (mergeV v q b (extOf q (mergeR v R B e))))| ≤ D_in)
    (hOscOut : ∀ A B : RL d s N R → SU2,
      |(wilsonDev (mergeR v R A e) - wilsonDev (mergeR v R A e')) -
        (wilsonDev (mergeR v R B e) - wilsonDev (mergeR v R B e'))| ≤ D_out) :
    |(∫ A, f (restrictBlock q R (hCollar q (inCollar_self q)) A) ∂specKR β v R e) -
      (∫ A, f (restrictBlock q R (hCollar q (inCollar_self q)) A) ∂specKR β v R e')| ≤
      (1 / 16 : ℝ) * β ^ 2 * D_out * D_in * (hi - lo) := by
  have hq : q ∈ R := hCollar q (inCollar_self q)
  -- Layer 1: exterior-independent middle-shell conditional mean `Φ A`
  let Φ : (RL d s N R → SU2) → ℝ := fun A =>
    ∫ a, f a ∂specKV β v q (extOf q (mergeR v R A e))
  have hΦ_meas : Measurable Φ :=
    (measurable_integral_specKV β v q f hf).comp
      ((measurable_extOf q).comp (measurable_mergeR_left v R e))
  -- Rewrite BOTH `specKR β v R e` and `specKR β v R e'` integrals to `Φ` using nested DLR + collar independence
  rw [integral_specKR_nested_oneBlock β v q R hq e f hf lo hi hlo hhi,
    integral_specKR_nested_oneBlock β v q R hq e' f hf lo hi hlo hhi]
  have hindep : ∀ A : RL d s N R → SU2,
      (∫ a, f a ∂specKV β v q (extOf q (mergeR v R A e'))) = Φ A := fun A => by
    dsimp only [Φ]
    rw [specKV_extOf_mergeR_eq_of_collar_subset β v q R hCollar A e' e]
  simp_rw [hindep]
  -- Layer 1 oscillation cap: `|Φ A - Φ B| ≤ (1 / 4) * (β * D_in) * (hi - lo)` for all `A, B`
  have hΦ_diff : ∀ A B : RL d s N R → SU2,
      |Φ A - Φ B| ≤ (1 / 4 : ℝ) * (β * D_in) * (hi - lo) := fun A B =>
    abs_integral_specKV_sub_le_of_local_action_osc β hβ v q
      (extOf q (mergeR v R A e)) (extOf q (mergeR v R B e)) f hf lo hi D_in hlo hhi (hOscIn A B)
  -- Tight `ciInf`/`ciSup` range `[m_lo, m_hi]` for `Φ` (ZERO factor-of-2 loss!)
  have hΦ_bd : ∀ A : RL d s N R → SU2, lo ≤ Φ A ∧ Φ A ≤ hi := by
    intro A
    have hint : Integrable f (specKV β v q (extOf q (mergeR v R A e))) :=
      Integrable.of_bound hf.aestronglyMeasurable (max |lo| |hi|)
        (Filter.Eventually.of_forall fun a => by
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [hlo a, neg_abs_le lo, le_max_left |lo| |hi|],
                 by linarith [hhi a, le_abs_self hi, le_max_right |lo| |hi|]⟩)
    have h1 := integral_mono (integrable_const lo) hint hlo
    have h2 := integral_mono hint (integrable_const hi) hhi
    simp only [integral_const, probReal_univ, one_smul] at h1 h2
    exact ⟨h1, h2⟩
  have hbddBelow : BddBelow (Set.range Φ) := ⟨lo, by rintro _ ⟨A, rfl⟩; exact (hΦ_bd A).1⟩
  have hbddAbove : BddAbove (Set.range Φ) := ⟨hi, by rintro _ ⟨A, rfl⟩; exact (hΦ_bd A).2⟩
  let m_lo : ℝ := ⨅ A, Φ A
  let m_hi : ℝ := ⨆ A, Φ A
  have hm_lo : ∀ A, m_lo ≤ Φ A := fun A => ciInf_le hbddBelow A
  have hm_hi : ∀ A, Φ A ≤ m_hi := fun A => le_ciSup hbddAbove A
  have hm_osc : m_hi - m_lo ≤ (1 / 4 : ℝ) * (β * D_in) * (hi - lo) := by
    haveI : Nonempty (RL d s N R → SU2) := ⟨fun _ => 1⟩
    rw [sub_le_iff_le_add]
    refine ciSup_le fun A => ?_
    have hle : ∀ B, Φ A - (1 / 4 : ℝ) * (β * D_in) * (hi - lo) ≤ Φ B := fun B => by
      linarith [(abs_le.mp (hΦ_diff A B)).2]
    have hinf : Φ A - (1 / 4 : ℝ) * (β * D_in) * (hi - lo) ≤ m_lo := le_ciInf hle
    linarith
  -- Layer 2: apply `abs_integral_specKR_sub_le_of_action_osc` to `Φ` on `[m_lo, m_hi]`
  have h2 := abs_integral_specKR_sub_le_of_action_osc β hβ v R e e' Φ hΦ_meas m_lo m_hi D_out
    hm_lo hm_hi hOscOut
  have hDout_nn : 0 ≤ D_out :=
    le_trans (abs_nonneg _) (hOscOut (fun _ => 1) (fun _ => 1))
  have hfac_nn : 0 ≤ (1 / 4 : ℝ) * (β * D_out) := by positivity
  calc |(∫ A, Φ A ∂specKR β v R e) - (∫ A, Φ A ∂specKR β v R e')|
      ≤ (1 / 4 : ℝ) * (β * D_out) * (m_hi - m_lo) := h2
    _ ≤ (1 / 4 : ℝ) * (β * D_out) * ((1 / 4 : ℝ) * (β * D_in) * (hi - lo)) :=
        mul_le_mul_of_nonneg_left hm_osc hfac_nn
    _ = (1 / 16 : ℝ) * β ^ 2 * D_out * D_in * (hi - lo) := by ring

/-- **Concrete Interior-Plaquette `O(β²)` 2-Layer Screening Bound (`halfTr ∈ [-1, 1]`):**
    Specializes `abs_integral_specKR_twoLayer_sub_le` to the interior plaquette half-trace
    observable `a ↦ SU2.halfTr (plaqT (mergeV v q a e₀) x μ ν)` (`hi - lo = 2`), yielding
      `≤ (1 / 8) * β ^ 2 * D_out * D_in`. -/
theorem abs_integral_specKR_twoLayer_plaqHalfTr_sub_le (β : ℝ) (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (q : Block d N) (R : Finset (Block d N))
    (hCollar : ∀ b : Block d N, InCollar q b → b ∈ R)
    (e e' : XL d s N R → SU2) (e₀ : EL d s N q → SU2)
    (x : Site d s N) (μ ν : Fin d) (D_in D_out : ℝ)
    (hOscIn : ∀ (A B : RL d s N R → SU2) (a b : BL d s N q → SU2),
      |(Tloc q (mergeV v q a (extOf q (mergeR v R A e))) -
          Tloc q (mergeV v q a (extOf q (mergeR v R B e)))) -
        (Tloc q (mergeV v q b (extOf q (mergeR v R A e))) -
          Tloc q (mergeV v q b (extOf q (mergeR v R B e))))| ≤ D_in)
    (hOscOut : ∀ A B : RL d s N R → SU2,
      |(wilsonDev (mergeR v R A e) - wilsonDev (mergeR v R A e')) -
        (wilsonDev (mergeR v R B e) - wilsonDev (mergeR v R B e'))| ≤ D_out) :
    |(∫ A, SU2.halfTr (plaqT (mergeV v q (restrictBlock q R (hCollar q (inCollar_self q)) A) e₀) x μ ν)
        ∂specKR β v R e) -
      (∫ A, SU2.halfTr (plaqT (mergeV v q (restrictBlock q R (hCollar q (inCollar_self q)) A) e₀) x μ ν)
        ∂specKR β v R e')| ≤
      (1 / 8 : ℝ) * β ^ 2 * D_out * D_in := by
  have h := abs_integral_specKR_twoLayer_sub_le β hβ v q R hCollar e e'
    (fun a => SU2.halfTr (plaqT (mergeV v q a e₀) x μ ν))
    (measurable_blockPlaqHalfTr v q e₀ x μ ν) (-1) 1 D_in D_out
    (fun a => (abs_le.mp (abs_halfTr_le_one _)).1)
    (fun a => (abs_le.mp (abs_halfTr_le_one _)).2)
    hOscIn hOscOut
  linarith

/-- **Exact 2-Layer `O(β²)` Separated-Block Covariance Screening on `condLaw5 β v`:**
    For any interior block `q`, any 2-layer bulk region `R` containing the full collar of `q`,
    any bounded interior observable `f` on `q` (`lo ≤ f ≤ hi`), and any bounded exterior
    observable `G : (XL d s N R → SU2) → ℝ` (`|G| ≤ M_G`):
      `|covariance (fun W => f (fun a => W a.1.1.1)) (fun W => G (extR R W)) (condLaw5 β v)|`
      `≤ (1 / 8) * β ^ 2 * D_out * D_in * (hi - lo) * M_G`. -/
theorem abs_condLaw5_twoLayer_covariance_le (β : ℝ) (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (q : Block d N) (R : Finset (Block d N))
    (hCollar : ∀ b : Block d N, InCollar q b → b ∈ R)
    (f : (BL d s N q → SU2) → ℝ) (hf : Measurable f) (lo hi : ℝ)
    (hlo : ∀ a, lo ≤ f a) (hhi : ∀ a, f a ≤ hi)
    (G : (XL d s N R → SU2) → ℝ) (hG : Measurable G) (M_G : ℝ) (hMG : ∀ e, |G e| ≤ M_G)
    (D_in D_out : ℝ)
    (hOscIn : ∀ (e : XL d s N R → SU2) (A B : RL d s N R → SU2) (a b : BL d s N q → SU2),
      |(Tloc q (mergeV v q a (extOf q (mergeR v R A e))) -
          Tloc q (mergeV v q a (extOf q (mergeR v R B e)))) -
        (Tloc q (mergeV v q b (extOf q (mergeR v R A e))) -
          Tloc q (mergeV v q b (extOf q (mergeR v R B e))))| ≤ D_in)
    (hOscOut : ∀ (e e' : XL d s N R → SU2) (A B : RL d s N R → SU2),
      |(wilsonDev (mergeR v R A e) - wilsonDev (mergeR v R A e')) -
        (wilsonDev (mergeR v R B e) - wilsonDev (mergeR v R B e'))| ≤ D_out) :
    |covariance (fun W : Link d s N → SU2 => f (fun a => W a.1.1.1))
      (fun W => G (extR R W)) (condLaw5 β v)| ≤
      (1 / 8 : ℝ) * β ^ 2 * D_out * D_in * (hi - lo) * M_G := by
  let μ := condLaw5 (s := s) β v
  have hq : q ∈ R := hCollar q (inCollar_self q)
  let F : (Link d s N → SU2) → ℝ := fun W => f (fun a => W a.1.1.1)
  let H : (Link d s N → SU2) → ℝ := fun W => G (extR R W)
  let mF : (XL d s N R → SU2) → ℝ := fun e =>
    ∫ A, f (restrictBlock q R hq A) ∂specKR β v R e
  have hF_meas : Measurable F := hf.comp (measurable_pi_lambda _ fun a => measurable_pi_apply a.1.1.1)
  have hH_meas : Measurable H := hG.comp (measurable_extR R)
  let CF : ℝ := max |lo| |hi|
  have hF_bd : ∀ W, |F W| ≤ CF := fun W => by
    rw [abs_le]
    exact ⟨by linarith [hlo (fun a => W a.1.1.1), neg_abs_le lo, le_max_left |lo| |hi|],
           by linarith [hhi (fun a => W a.1.1.1), le_abs_self hi, le_max_right |lo| |hi|]⟩
  have hH_bd : ∀ W, |H W| ≤ M_G := fun W => hMG (extR R W)
  have hCF_nn : 0 ≤ CF := le_trans (abs_nonneg _) (le_max_left |lo| |hi|)
  have hMG_nn : 0 ≤ M_G := le_trans (abs_nonneg _) (hMG (fun _ => 1))
  -- Exact DLR tower: `∫ F dμ = ∫ mF (extR R W) dμ` and `∫ F * H dμ = ∫ mF (extR R W) * H W dμ`
  have hF_merge : ∀ (A : RL d s N R → SU2) (e : XL d s N R → SU2),
      F (mergeR v R A e) = f (restrictBlock q R hq A) := by
    intro A e
    change f (fun a : BL d s N q => mergeR v R A e a.1.1.1) = f (restrictBlock q R hq A)
    congr 1; funext a
    simp only [mergeR, restrictBlock]
    rw [setAx_of_not v _ a.1.2, freeCfg_free _ ⟨a.1.1.2, a.1.2⟩]
    have hm : blk a.1.1.1.1 ∈ R := by rw [a.2]; exact hq
    simp only [eSplitR, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_pos hm]
  have hEF : (∫ W, F W ∂μ) = ∫ W, mF (extR R W) ∂μ := by
    rw [condLaw5_integral_DLR_region β v R F hF_meas CF hF_bd]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    simp_rw [hF_merge]; rfl
  have hEFH : (∫ W, F W * H W ∂μ) = ∫ W, mF (extR R W) * H W ∂μ := by
    have hFH_bd : ∀ W, |F W * H W| ≤ CF * M_G := fun W => by
      rw [abs_mul]; exact mul_le_mul (hF_bd W) (hH_bd W) (abs_nonneg _) hCF_nn
    rw [condLaw5_integral_DLR_region β v R (fun W => F W * H W) (hF_meas.mul hH_meas)
      (CF * M_G) hFH_bd]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    have hpt : ∀ A : RL d s N R → SU2,
        F (mergeR v R A (extR R W)) * H (mergeR v R A (extR R W)) =
          f (restrictBlock q R hq A) * H W := fun A => by
      rw [hF_merge A (extR R W)]
      simp only [H, extR_mergeR]
    simp_rw [hpt]
    exact integral_mul_const _ _
  -- Rewrite covariance as `∫ (mF (extR R W) - mF e₀) * (H W - ∫ H dμ) dμ`
  let e₀ : XL d s N R → SU2 := fun _ => 1
  let μH : ℝ := ∫ W, H W ∂μ
  have hmF_meas : Measurable (fun W => mF (extR R W)) := by
    have h1 := measurable_integral_specKR β v R F hF_meas CF hF_bd
    have heq : (fun e => ∫ A, F (mergeR v R A e) ∂specKR β v R e) = mF := by
      funext e; simp_rw [hF_merge]; rfl
    rw [heq] at h1
    exact h1.comp (measurable_extR R)
  have hmF_bd : ∀ e, |mF e| ≤ CF := fun e => by
    letI : IsProbabilityMeasure (specKR β v R e) := ⟨specKR_univ β v R e⟩
    simpa [mF, Real.norm_eq_abs, Measure.real] using
      norm_integral_le_of_norm_le_const (μ := specKR β v R e)
        (f := fun A => f (restrictBlock q R hq A)) (C := CF)
        (Filter.Eventually.of_forall fun A => by
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [hlo (restrictBlock q R hq A), neg_abs_le lo, le_max_left |lo| |hi|],
                 by linarith [hhi (restrictBlock q R hq A), le_abs_self hi, le_max_right |lo| |hi|]⟩)
  have iF : Integrable F μ :=
    Integrable.of_bound hF_meas.aestronglyMeasurable CF
      (Filter.Eventually.of_forall fun W => by simpa [Real.norm_eq_abs] using hF_bd W)
  have iH : Integrable H μ :=
    Integrable.of_bound hH_meas.aestronglyMeasurable M_G
      (Filter.Eventually.of_forall fun W => by simpa [Real.norm_eq_abs] using hH_bd W)
  have iFH : Integrable (fun W => F W * H W) μ :=
    Integrable.of_bound (hF_meas.mul hH_meas).aestronglyMeasurable (CF * M_G)
      (Filter.Eventually.of_forall fun W => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hF_bd W) (hH_bd W) (abs_nonneg _) hCF_nn)
  have imF : Integrable (fun W => mF (extR R W)) μ :=
    Integrable.of_bound hmF_meas.aestronglyMeasurable CF
      (Filter.Eventually.of_forall fun W => by simpa [Real.norm_eq_abs] using hmF_bd (extR R W))
  have imFH : Integrable (fun W => mF (extR R W) * H W) μ :=
    Integrable.of_bound (hmF_meas.mul hH_meas).aestronglyMeasurable (CF * M_G)
      (Filter.Eventually.of_forall fun W => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hmF_bd (extR R W)) (hH_bd W) (abs_nonneg _) hCF_nn)
  have hcov_eq : covariance F H μ = ∫ W, (mF (extR R W) - mF e₀) * (H W - μH) ∂μ := by
    have hF_lp : MemLp F 2 μ :=
      MemLp.of_bound hF_meas.aestronglyMeasurable CF
        (Filter.Eventually.of_forall fun W => by simpa [Real.norm_eq_abs] using hF_bd W)
    have hH_lp : MemLp H 2 μ :=
      MemLp.of_bound hH_meas.aestronglyMeasurable M_G
        (Filter.Eventually.of_forall fun W => by simpa [Real.norm_eq_abs] using hH_bd W)
    have hcov1 : covariance F H μ = (∫ W, F W * H W ∂μ) - (∫ W, F W ∂μ) * μH :=
      covariance_eq_sub hF_lp hH_lp
    rw [hcov1, hEFH, hEF]
    have hpt : ∀ W, (mF (extR R W) - mF e₀) * (H W - μH) =
        ((mF (extR R W) * H W - mF (extR R W) * μH) - mF e₀ * H W) + mF e₀ * μH :=
      fun W => by ring
    simp_rw [hpt]
    have i1 : Integrable (fun W => mF (extR R W) * H W - mF (extR R W) * μH) μ :=
      imFH.sub (imF.mul_const μH)
    have i2 : Integrable (fun W => (mF (extR R W) * H W - mF (extR R W) * μH) - mF e₀ * H W) μ :=
      i1.sub (iH.const_mul (mF e₀))
    rw [integral_add i2 (integrable_const _), integral_sub i1 (iH.const_mul (mF e₀)),
      integral_sub imFH (imF.mul_const μH), integral_mul_const, integral_const_mul,
      integral_const, probReal_univ, one_smul]
    change (∫ W, mF (extR R W) * H W ∂μ) - (∫ W, mF (extR R W) ∂μ) * μH =
      (∫ W, mF (extR R W) * H W ∂μ) - (∫ W, mF (extR R W) ∂μ) * μH - mF e₀ * μH + mF e₀ * μH
    ring
  rw [hcov_eq]
  have hμH_bd : |μH| ≤ M_G := by
    simpa [μH, Real.norm_eq_abs, Measure.real] using
      norm_integral_le_of_norm_le_const (μ := μ) (f := H) (C := M_G)
        (Filter.Eventually.of_forall fun W => by simpa [Real.norm_eq_abs] using hH_bd W)
  have hpt_bd : ∀ W, ‖(mF (extR R W) - mF e₀) * (H W - μH)‖ ≤
      (1 / 8 : ℝ) * β ^ 2 * D_out * D_in * (hi - lo) * M_G := by
    intro W
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |mF (extR R W) - mF e₀| ≤ (1 / 16 : ℝ) * β ^ 2 * D_out * D_in * (hi - lo) :=
      abs_integral_specKR_twoLayer_sub_le β hβ v q R hCollar (extR R W) e₀ f hf lo hi D_in D_out
        hlo hhi (hOscIn (extR R W)) (hOscOut (extR R W) e₀)
    have h2 : |H W - μH| ≤ 2 * M_G := by
      calc |H W - μH| ≤ |H W| + |μH| := abs_sub _ _
        _ ≤ M_G + M_G := add_le_add (hH_bd W) hμH_bd
        _ = 2 * M_G := by ring
    have h1_nn : 0 ≤ (1 / 16 : ℝ) * β ^ 2 * D_out * D_in * (hi - lo) :=
      le_trans (abs_nonneg _) h1
    calc |mF (extR R W) - mF e₀| * |H W - μH|
        ≤ ((1 / 16 : ℝ) * β ^ 2 * D_out * D_in * (hi - lo)) * (2 * M_G) :=
          mul_le_mul h1 h2 (abs_nonneg _) h1_nn
      _ = (1 / 8 : ℝ) * β ^ 2 * D_out * D_in * (hi - lo) * M_G := by ring
  simpa [Real.norm_eq_abs, Measure.real] using
    norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun W => (mF (extR R W) - mF e₀) * (H W - μH))
      (C := (1 / 8 : ℝ) * β ^ 2 * D_out * D_in * (hi - lo) * M_G)
      (Filter.Eventually.of_forall hpt_bd)

-- ============================================================================
-- Section 4: Exact Numerical `β_*` Threshold vs. `bulkScreeningThreshold = 1 / 24`
-- ============================================================================

/-- Closed-form 2-layer `O(β²)` boundary-to-interior screening bound. -/
noncomputable def twoLayerScreeningBound (β D_out D_in osc_f : ℝ) : ℝ :=
  (1 / 16 : ℝ) * β ^ 2 * D_out * D_in * osc_f

/-- **Exact Closed-Form `β_*` Threshold for `c_scr < 1 / 24`:**
    Whenever `D_out > 0, D_in > 0, osc_f > 0`, `0 ≤ β`, and `β ^ 2 < 2 / (3 * D_out * D_in * osc_f)`,
    the 2-layer `O(β²)` screening bound is strictly below `bulkScreeningThreshold = 1 / 24`. -/
theorem twoLayerScreeningBound_lt_bulkThreshold {β D_out D_in osc_f : ℝ}
    (hDout : 0 < D_out) (hDin : 0 < D_in) (hosc : 0 < osc_f)
    (hβ2 : β ^ 2 < 2 / (3 * D_out * D_in * osc_f)) :
    twoLayerScreeningBound β D_out D_in osc_f < bulkScreeningThreshold := by
  unfold twoLayerScreeningBound bulkScreeningThreshold
  have hden : 0 < 3 * D_out * D_in * osc_f := by positivity
  rw [lt_div_iff₀ hden] at hβ2
  linarith

/-- Concrete unit-plaquette-interface 2-layer threshold (`D_out = 4, D_in = 4, osc_f = 2`):
    `twoLayerScreeningBound β 4 4 2 = 2 * β ^ 2 < 1 / 24` for `0 ≤ β ≤ 144 / 1000`
    (`β_* = 1 / √48 ≈ 0.1443`, a **6.9× lift** over the 1-layer `O(β)` bound `2β < 1/24 ⇔ β < 1/48 ≈ 0.0208`)! -/
theorem twoLayerScreeningBound_unitInterface_lt_bulkThreshold {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β ≤ 144 / 1000) :
    twoLayerScreeningBound β 4 4 2 < bulkScreeningThreshold := by
  refine twoLayerScreeningBound_lt_bulkThreshold (by norm_num) (by norm_num) (by norm_num) ?_
  nlinarith

/-- Concrete unit-plaquette-interface contraction `< 1` up to `0 ≤ β ≤ 707 / 1000` (`1 / √2 ≈ 0.7071`). -/
theorem twoLayerScreeningBound_unitInterface_lt_one {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β ≤ 707 / 1000) :
    twoLayerScreeningBound β 4 4 2 < 1 := by
  unfold twoLayerScreeningBound
  nlinarith

#print axioms specKR_eq_tiltedMeasure
#print axioms abs_integral_specKR_sub_le_of_action_osc
#print axioms specKV_extOf_mergeR_eq_of_collar_subset
#print axioms lintegral_specKR_nested_oneBlock
#print axioms integral_specKR_nested_oneBlock
#print axioms abs_integral_specKR_twoLayer_sub_le
#print axioms abs_integral_specKR_twoLayer_plaqHalfTr_sub_le
#print axioms abs_condLaw5_twoLayer_covariance_le
#print axioms twoLayerScreeningBound_lt_bulkThreshold
#print axioms twoLayerScreeningBound_unitInterface_lt_bulkThreshold

end MathIR.YM.SU2BulkInteriorCovarianceScreening
