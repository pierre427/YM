/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.YM.SU2BulkInteriorCovarianceScreening

/-!
# Inductive `k`-Shell Nested DLR `O(β^k)` Exponential Bulk Screening (Wall 2, Wave 4)

Generalizes the audited 2-layer nested DLR tower law (`SU2BulkInteriorCovarianceScreening`) by
**finite induction on `k : ℕ` concentric collar-nested regions `R₀ ⊆ R₁ ⊆ ... ⊆ R_k`** on the
exact pinned `SU(2)` Wilson measure (`specKR β v R` and `condLaw5 β v`), proving an **exact,
zero-hypothesis, volume-uniform `O(β^(k+1))` exponential boundary-to-interior screening bound**:

1. **Exact Sub-Region Nested DLR Tower Law (Section 1):**
   - `restrictRegion`: restricts a region filling `A : RL d s N R₂ → SU2` to any sub-region `R₁ ⊆ R₂`.
   - `lintegral_specKR_nested_region` & `integral_specKR_nested_region`: proves the exact
     sub-region DLR tower law on `specKR β v R₂ e` for ANY nested regions `R₁ ⊆ R₂`:
       `∫ A, f (restrictRegion R₁ R₂ hsub A) ∂specKR β v R₂ e`
       `= ∫ A, (∫ a, f a ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e))) ∂specKR β v R₂ e`.

2. **Collar-Separation Exterior Independence & One-Step Oscillation Contraction (Section 2):**
   - `wilsonDev_rectangle_of_collar_subset`: whenever `R₂` contains the collar of every block in
     `R₁` (`∀ b ∈ R₁, ∀ b', InCollar b b' → b' ∈ R₂`), the mixed action difference between `R₁`
     and the exterior `e` of `R₂` vanishes identically!
   - `integral_specKR_extR_mergeR_eq_of_collar_subset`: deduces in 3 lines (via
     `abs_integral_specKR_sub_le_of_action_osc` with `D_out = 0`) that the inner expectation
     `∫ a, f a ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e))` is **strictly independent of `e`**!
   - `abs_integral_specKR_step_sub_le`: one-step oscillation contraction: if `specKR β v R₁` has
     boundary oscillation `≤ δ`, then `specKR β v R₂` has boundary oscillation
     `≤ (1 / 4) * β * D₂ * δ`.

3. **Inductive `k`-Shell Nested DLR `O(β^(k+1))` Screening & `condLaw5` Covariance (Section 3):**
   - `CollarNestedChain d N k`: a chain `R : Fin (k + 1) → Finset (Block d N)` where each
     `R i.succ` contains the collar of every block in `R i.castSucc` (automatically implying
     `R 0 ⊆ R 1 ⊆ ... ⊆ R k` via `inCollar_self`).
   - `abs_integral_specKR_kShell_sub_le`: by induction on `k : ℕ`, proves:
       `|(∫ A, f (restrictRegion (R 0) (R (Fin.last k)) _ A) ∂specKR β v (R (Fin.last k)) e) -`
       ` (∫ A, f (restrictRegion (R 0) (R (Fin.last k)) _ A) ∂specKR β v (R (Fin.last k)) e')|`
       `≤ ((1 / 4) * β * D) ^ (k + 1) * (hi - lo)`.
   - `abs_condLaw5_kShell_covariance_le`: lifts the `k`-shell `O(β^(k+1))` screening bound directly
     to `condLaw5 β v` via `condLaw5_integral_DLR_region`:
       `|covariance f₀ G (condLaw5 β v)| ≤ 2 * ((1 / 4) * β * D) ^ (k + 1) * (hi - lo) * M_G`.

4. **Explicit Crossing of `bulkScreeningThreshold = 1 / 24` for Every `0 ≤ β < 4 / D` (Section 4):**
   - `kShellScreeningBound_eventually_lt_bulkThreshold`: for any `D > 0`, `osc_f > 0`, and ANY
     `0 ≤ β < 4 / D`, there exists `k : ℕ` such that
     `((1 / 4) * β * D) ^ (k + 1) * osc_f < bulkScreeningThreshold` (`1 / 24`).
   - `kShellScreeningBound_D16_eventually_lt_bulkThreshold`: for `D = 16, osc_f = 2`, crosses
     `< 1 / 24` for **every `0 ≤ β < 1 / 4 = 0.25`** (lifting zero-hypothesis `< 1 / 24`
     screening strictly past `0.1443` and `0.237` all the way to `0.25`!).
   - `kShellScreeningBound_unitInterface_eventually_lt_bulkThreshold`: for unit-plaquette
     interface `D = 4, osc_f = 2`, crosses `< 1 / 24` for **every `0 ≤ β < 1`** (with concrete
     rational witnesses at `β ≤ 1/4` [`k = 2`, 3 layers], `β ≤ 1/2` [`k = 5`, 6 layers], and
     `β ≤ 3/4` [`k = 13`, 14 layers]).

## `what_it_does_not_establish` (Gate-C Honesty)

- In `abs_integral_specKR_kShell_sub_le`, `D` is a uniform upper bound on the shell boundary
  action oscillation across the `k + 1` shells `R 0, ..., R k`. On growing concentric 4D cubes
  of radius `r`, the shell surface area `|∂R_r|` grows as `O(r^3)`, so a uniform `D` independent
  of `k` does not hold automatically on 4D cubes without a local/block-wise decomposition of the
  oscillation across boundary links.
- Furthermore, because every shell contraction step uses only the general oscillation bound
  `abs_integral_specKR_sub_le_of_action_osc` (which applies verbatim to Abelian 4D `U(1)`), this
  Abelian-blind mechanism **cannot** cross the 4D `U(1)` Coulomb transition `β_c ≈ 1.01` into the
  intermediate-coupling canyon `β ∈ [1.5, 15]` without genuinely non-Abelian `SU(2) ≠ U(1)` input.
- This module does not establish the continuum 4D Yang–Mills mass gap or close Wall 1.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Topology

namespace MathIR.YM.SU2MultiShellNestedDLRScreeningBridge

open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage7
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage10
open MathIR.YM.BalabanStage12
open MathIR.YM.BalabanStage15
open MathIR.YM.BalabanStage15RealDLR
open MathIR.YM.BalabanStage15SeparatedBlocks
open MathIR.YM.BalabanBulkExteriorScreeningBridge
open MathIR.YM.SU2BulkInteriorCovarianceScreening
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU2WilsonMeasureAndGauge

variable {d s N : ℕ} [NeZero s] [NeZero N]

-- ============================================================================
-- Section 1: Exact Sub-Region Nested DLR Tower Law (`R₁ ⊆ R₂`)
-- ============================================================================

/-- Restrict a region filling `A : RL d s N R₂ → SU2` to a sub-region `R₁ ⊆ R₂`. -/
def restrictRegion (R₁ R₂ : Finset (Block d N)) (hsub : R₁ ⊆ R₂)
    (A : RL d s N R₂ → SU2) : RL d s N R₁ → SU2 :=
  fun c => A ⟨c.1, hsub c.2⟩

theorem measurable_restrictRegion (R₁ R₂ : Finset (Block d N)) (hsub : R₁ ⊆ R₂) :
    Measurable (restrictRegion (d := d) (s := s) (N := N) R₁ R₂ hsub) :=
  measurable_pi_lambda _ fun c => measurable_pi_apply (⟨c.1, hsub c.2⟩ : RL d s N R₂)

theorem restrictRegion_comp (R₁ R₂ R₃ : Finset (Block d N))
    (h12 : R₁ ⊆ R₂) (h23 : R₂ ⊆ R₃) (A : RL d s N R₃ → SU2) :
    restrictRegion R₁ R₂ h12 (restrictRegion R₂ R₃ h23 A) =
      restrictRegion R₁ R₃ (h12.trans h23) A :=
  rfl

/-- Measurable equivalence splitting `RL d s N R₂` into `RL d s N R₁` and `RL d s N (R₂ \ R₁)`
    whenever `R₁ ⊆ R₂`. -/
private noncomputable def splitSubRegion (R₁ R₂ : Finset (Block d N)) (hsub : R₁ ⊆ R₂) :
    (RL d s N R₂ → SU2) ≃ᵐ (RL d s N R₁ → SU2) × (RL d s N (R₂ \ R₁) → SU2) := by
  classical
  let e1 : (RL d s N R₂ → SU2) ≃ᵐ
      ({c : RL d s N R₂ // blk c.1.1.1.1 ∈ R₁} → SU2) ×
      ({c : RL d s N R₂ // blk c.1.1.1.1 ∉ R₁} → SU2) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ => SU2) (fun c : RL d s N R₂ => blk c.1.1.1.1 ∈ R₁)
  let eqL : {c : RL d s N R₂ // blk c.1.1.1.1 ∈ R₁} ≃ RL d s N R₁ :=
    { toFun := fun c => ⟨c.1.1, c.2⟩
      invFun := fun c => ⟨⟨c.1, hsub c.2⟩, c.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let eqR : {c : RL d s N R₂ // blk c.1.1.1.1 ∉ R₁} ≃ RL d s N (R₂ \ R₁) :=
    { toFun := fun c => ⟨c.1.1, Finset.mem_sdiff.mpr ⟨c.1.2, c.2⟩⟩
      invFun := fun c => ⟨⟨c.1, (Finset.mem_sdiff.mp c.2).1⟩, (Finset.mem_sdiff.mp c.2).2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  exact e1.trans ((MeasurableEquiv.piCongrLeft (fun _ => SU2) eqL).prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ => SU2) eqR))

private theorem measurePreserving_splitSubRegion_symm (R₁ R₂ : Finset (Block d N))
    (hsub : R₁ ⊆ R₂) :
    MeasurePreserving (splitSubRegion (s := s) R₁ R₂ hsub).symm
      ((prodHaar (RL d s N R₁)).prod (prodHaar (RL d s N (R₂ \ R₁))))
      (prodHaar (RL d s N R₂)) := by
  classical
  have h1 : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : RL d s N R₂ => SU2)
      (fun c : RL d s N R₂ => blk c.1.1.1.1 ∈ R₁)).symm
      ((Measure.pi fun _ : {c : RL d s N R₂ // blk c.1.1.1.1 ∈ R₁} => su2Haar).prod
       (Measure.pi fun _ : {c : RL d s N R₂ // blk c.1.1.1.1 ∉ R₁} => su2Haar))
      (prodHaar (RL d s N R₂)) :=
    (measurePreserving_piEquivPiSubtypeProd (fun _ : RL d s N R₂ => su2Haar)
      (fun c : RL d s N R₂ => blk c.1.1.1.1 ∈ R₁)).symm
  let eqL : {c : RL d s N R₂ // blk c.1.1.1.1 ∈ R₁} ≃ RL d s N R₁ :=
    { toFun := fun c => ⟨c.1.1, c.2⟩
      invFun := fun c => ⟨⟨c.1, hsub c.2⟩, c.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let eqR : {c : RL d s N R₂ // blk c.1.1.1.1 ∉ R₁} ≃ RL d s N (R₂ \ R₁) :=
    { toFun := fun c => ⟨c.1.1, Finset.mem_sdiff.mpr ⟨c.1.2, c.2⟩⟩
      invFun := fun c => ⟨⟨c.1, (Finset.mem_sdiff.mp c.2).1⟩, (Finset.mem_sdiff.mp c.2).2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hL : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => SU2) eqL).symm
      (prodHaar (RL d s N R₁))
      (Measure.pi fun _ : {c : RL d s N R₂ // blk c.1.1.1.1 ∈ R₁} => su2Haar) :=
    (MeasureTheory.measurePreserving_piCongrLeft (fun _ => su2Haar) eqL).symm
  have hR : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => SU2) eqR).symm
      (prodHaar (RL d s N (R₂ \ R₁)))
      (Measure.pi fun _ : {c : RL d s N R₂ // blk c.1.1.1.1 ∉ R₁} => su2Haar) :=
    (MeasureTheory.measurePreserving_piCongrLeft (fun _ => su2Haar) eqR).symm
  exact h1.comp (hL.prod hR)

private lemma splitSubRegion_symm_apply (R₁ R₂ : Finset (Block d N)) (hsub : R₁ ⊆ R₂)
    (a : RL d s N R₁ → SU2) (b : RL d s N (R₂ \ R₁) → SU2) (c : RL d s N R₂) :
    (splitSubRegion R₁ R₂ hsub).symm (a, b) c =
      if h : blk c.1.1.1.1 ∈ R₁ then a ⟨c.1, h⟩
      else b ⟨c.1, Finset.mem_sdiff.mpr ⟨c.2, h⟩⟩ := by
  classical
  by_cases h : blk c.1.1.1.1 ∈ R₁
  · simp [splitSubRegion, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, h]; rfl
  · simp [splitSubRegion, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, h]; rfl

private lemma restrictRegion_splitSubRegion_symm (R₁ R₂ : Finset (Block d N)) (hsub : R₁ ⊆ R₂)
    (a : RL d s N R₁ → SU2) (b : RL d s N (R₂ \ R₁) → SU2) :
    restrictRegion R₁ R₂ hsub ((splitSubRegion R₁ R₂ hsub).symm (a, b)) = a := by
  funext c
  simp only [restrictRegion, splitSubRegion_symm_apply, dif_pos c.2]

private lemma extR_mergeR_splitSubRegion_symm_indep (v : Block d N × Fin d → SU2)
    (R₁ R₂ : Finset (Block d N)) (hsub : R₁ ⊆ R₂)
    (a a' : RL d s N R₁ → SU2) (b : RL d s N (R₂ \ R₁) → SU2) (e : XL d s N R₂ → SU2) :
    extR R₁ (mergeR v R₂ ((splitSubRegion R₁ R₂ hsub).symm (a, b)) e) =
      extR R₁ (mergeR v R₂ ((splitSubRegion R₁ R₂ hsub).symm (a', b)) e) := by
  funext c
  simp only [extR, mergeR]
  rw [setAx_of_not v _ c.1.2, setAx_of_not v _ c.1.2,
    freeCfg_free _ ⟨c.1.1.2, c.1.2⟩, freeCfg_free _ ⟨c.1.1.2, c.1.2⟩]
  by_cases hm : blk c.1.1.1.1 ∈ R₂
  · simp only [eSplitR, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_pos hm,
      splitSubRegion_symm_apply, dif_neg c.2]
  · simp only [eSplitR, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_neg hm]

private lemma mergeR_extR_mergeR_splitSubRegion_symm (v : Block d N × Fin d → SU2)
    (R₁ R₂ : Finset (Block d N)) (hsub : R₁ ⊆ R₂)
    (a : RL d s N R₁ → SU2) (b : RL d s N (R₂ \ R₁) → SU2) (e : XL d s N R₂ → SU2) :
    mergeR v R₁ a (extR R₁ (mergeR v R₂ ((splitSubRegion R₁ R₂ hsub).symm (a, b)) e)) =
      mergeR v R₂ ((splitSubRegion R₁ R₂ hsub).symm (a, b)) e := by
  funext ℓ
  by_cases hf : IsFree ℓ
  · unfold mergeR
    rw [setAx_of_not v _ hf.2, setAx_of_not v _ hf.2, freeCfg_free _ hf, freeCfg_free _ hf]
    by_cases hm1 : blk ℓ.1 ∈ R₁
    · have hm2 : blk ℓ.1 ∈ R₂ := hsub hm1
      simp only [eSplitR, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,
        dif_pos hm1, dif_pos hm2, splitSubRegion_symm_apply]
    · simp only [eSplitR, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_neg hm1, extR]
      rw [setAx_of_not v _ hf.2, freeCfg_free _ hf]
  · by_cases ht : IsTree ℓ
    · unfold mergeR
      rw [setAx_of_tree v _ ht, setAx_of_tree v _ ht, freeCfg_tree _ _ ht, freeCfg_tree _ _ ht]
    · have ha : IsAx ℓ := by by_contra hn; exact hf ⟨ht, hn⟩
      obtain ⟨qμ, rfl⟩ := ha
      simp only [mergeR, setAx_axLink]

/-- **Exact Sub-Region Nested `lintegral` DLR Tower Law on `specKR β v R₂ e`:**
    For any nested regions `R₁ ⊆ R₂` and measurable `F : (RL d s N R₁ → SU2) → ℝ≥0∞`:
      `∫⁻ A, F (restrictRegion R₁ R₂ hsub A) ∂specKR β v R₂ e`
      `= ∫⁻ A, (∫⁻ a, F a ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e))) ∂specKR β v R₂ e`. -/
theorem lintegral_specKR_nested_region (β : ℝ) (v : Block d N × Fin d → SU2)
    (R₁ R₂ : Finset (Block d N)) (hsub : R₁ ⊆ R₂) (e : XL d s N R₂ → SU2)
    (F : (RL d s N R₁ → SU2) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ A, F (restrictRegion R₁ R₂ hsub A) ∂specKR β v R₂ e =
      ∫⁻ A, (∫⁻ a, F a ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e))) ∂specKR β v R₂ e := by
  let S := splitSubRegion (s := s) R₁ R₂ hsub
  have hmp := measurePreserving_splitSubRegion_symm (s := s) R₁ R₂ hsub
  let Φ : (RL d s N R₂ → SU2) → ℝ≥0∞ := fun A =>
    ∫⁻ a, F a ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e))
  have hΦ_meas : Measurable Φ :=
    (measurable_lintegral_specKR β v R₁ (fun z => F z.1) (hF.comp measurable_fst)).comp
      ((measurable_extR R₁).comp (measurable_mergeR_left v R₂ e))
  rw [lintegral_specKR β v R₂ e (fun A => F (restrictRegion R₁ R₂ hsub A))
      (hF.comp (measurable_restrictRegion R₁ R₂ hsub)),
    lintegral_specKR β v R₂ e Φ hΦ_meas]
  congr 1
  have hL_meas : Measurable (fun A : RL d s N R₂ → SU2 =>
      boltz β (mergeR v R₂ A e) * F (restrictRegion R₁ R₂ hsub A)) :=
    (measurable_boltz_mergeR β v R₂ e).mul (hF.comp (measurable_restrictRegion R₁ R₂ hsub))
  have hR_meas : Measurable (fun A : RL d s N R₂ → SU2 =>
      boltz β (mergeR v R₂ A e) * Φ A) :=
    (measurable_boltz_mergeR β v R₂ e).mul hΦ_meas
  rw [← hmp.map_eq, lintegral_map hL_meas S.symm.measurable,
    lintegral_map hR_meas S.symm.measurable,
    lintegral_prod_symm
      (f := fun z => boltz β (mergeR v R₂ (S.symm z) e) * F (restrictRegion R₁ R₂ hsub (S.symm z)))
      (hL_meas.comp S.symm.measurable).aemeasurable,
    lintegral_prod_symm
      (f := fun z => boltz β (mergeR v R₂ (S.symm z) e) * Φ (S.symm z))
      (hR_meas.comp S.symm.measurable).aemeasurable]
  refine lintegral_congr fun b => ?_
  let e₁ : XL d s N R₁ → SU2 := extR R₁ (mergeR v R₂ (S.symm (fun _ => 1, b)) e)
  have he₁ : ∀ a : RL d s N R₁ → SU2,
      extR R₁ (mergeR v R₂ (S.symm (a, b)) e) = e₁ := fun a =>
    extR_mergeR_splitSubRegion_symm_indep v R₁ R₂ hsub a (fun _ => 1) b e
  have hmerge : ∀ a : RL d s N R₁ → SU2,
      mergeR v R₂ (S.symm (a, b)) e = mergeR v R₁ a e₁ := fun a => by
    rw [← he₁ a]
    exact (mergeR_extR_mergeR_splitSubRegion_symm v R₁ R₂ hsub a b e).symm
  have hLHS : (∫⁻ a, boltz β (mergeR v R₂ (S.symm (a, b)) e) *
      F (restrictRegion R₁ R₂ hsub (S.symm (a, b))) ∂prodHaar (RL d s N R₁)) =
      ∫⁻ a, boltz β (mergeR v R₁ a e₁) * F a ∂prodHaar (RL d s N R₁) := by
    refine lintegral_congr fun a => ?_
    rw [hmerge a, restrictRegion_splitSubRegion_symm R₁ R₂ hsub a b]
  have hRHS : (∫⁻ a, boltz β (mergeR v R₂ (S.symm (a, b)) e) *
      Φ (S.symm (a, b)) ∂prodHaar (RL d s N R₁)) =
      (∫⁻ a, boltz β (mergeR v R₁ a e₁) ∂prodHaar (RL d s N R₁)) *
      (∫⁻ a', F a' ∂specKR β v R₁ e₁) := by
    have hconst : ∀ a : RL d s N R₁ → SU2,
        boltz β (mergeR v R₂ (S.symm (a, b)) e) * Φ (S.symm (a, b)) =
          boltz β (mergeR v R₁ a e₁) * (∫⁻ a', F a' ∂specKR β v R₁ e₁) := fun a => by
      rw [hmerge a]; simp only [Φ, he₁ a]
    simp_rw [hconst]
    exact lintegral_mul_const _ (measurable_boltz_mergeR β v R₁ e₁)
  rw [hLHS, hRHS, lintegral_specKR β v R₁ e₁ F hF, ← mul_assoc]
  have hZeq : (∫⁻ a, boltz β (mergeR v R₁ a e₁) ∂prodHaar (RL d s N R₁)) = specZR β v R₁ e₁ := rfl
  rw [hZeq, ENNReal.mul_inv_cancel (specZR_ne β v R₁ e₁).1 (specZR_ne β v R₁ e₁).2, one_mul]

/-- Measurability of `e ↦ ∫ a, f a ∂specKR β v R e` for bounded measurable `f` on `RL d s N R`. -/
private theorem measurable_integral_specKR_inner (β : ℝ) (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (f : (RL d s N R → SU2) → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ a, |f a| ≤ C) :
    Measurable fun e : XL d s N R → SU2 => ∫ a, f a ∂specKR β v R e := by
  have hF : Measurable fun W : Link d s N → SU2 => f (fun a : RL d s N R => W a.1.1.1) :=
    hf.comp (measurable_pi_lambda _ fun a => measurable_pi_apply a.1.1.1)
  have hEq : (fun e : XL d s N R → SU2 => ∫ a, f a ∂specKR β v R e) =
      fun e => ∫ a, f (fun c : RL d s N R => mergeR v R a e c.1.1.1) ∂specKR β v R e := by
    funext e; refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    congr 1; funext c; simp only [mergeR]
    rw [setAx_of_not v _ c.1.2, freeCfg_free _ ⟨c.1.1.2, c.1.2⟩]
    simp only [eSplitR, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_pos c.2]
  rw [hEq]
  exact measurable_integral_specKR β v R _ hF C (fun W => hC _)

/-- **Exact Sub-Region Nested Real-Integral DLR Tower Law on `specKR β v R₂ e`:**
    For any nested regions `R₁ ⊆ R₂` and bounded measurable `f : (RL d s N R₁ → SU2) → ℝ`
    (`lo ≤ f ≤ hi`):
      `∫ A, f (restrictRegion R₁ R₂ hsub A) ∂specKR β v R₂ e`
      `= ∫ A, (∫ a, f a ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e))) ∂specKR β v R₂ e`. -/
theorem integral_specKR_nested_region (β : ℝ) (v : Block d N × Fin d → SU2)
    (R₁ R₂ : Finset (Block d N)) (hsub : R₁ ⊆ R₂) (e : XL d s N R₂ → SU2)
    (f : (RL d s N R₁ → SU2) → ℝ) (hf : Measurable f) (lo hi : ℝ)
    (hlo : ∀ a, lo ≤ f a) (hhi : ∀ a, f a ≤ hi) :
    (∫ A, f (restrictRegion R₁ R₂ hsub A) ∂specKR β v R₂ e) =
      ∫ A, (∫ a, f a ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e))) ∂specKR β v R₂ e := by
  letI : IsProbabilityMeasure (specKR β v R₂ e) := ⟨specKR_univ β v R₂ e⟩
  let g : (RL d s N R₁ → SU2) → ℝ := fun a => f a - lo
  have hg_meas : Measurable g := hf.sub_const lo
  have hg_nn : ∀ a, 0 ≤ g a := fun a => sub_nonneg.mpr (hlo a)
  have hg_le : ∀ a, g a ≤ hi - lo := fun a => sub_le_sub_right (hhi a) lo
  have h1 := lintegral_specKR_nested_region β v R₁ R₂ hsub e
    (fun a => ENNReal.ofReal (g a)) (ENNReal.measurable_ofReal.comp hg_meas)
  have hL : (∫ A, g (restrictRegion R₁ R₂ hsub A) ∂specKR β v R₂ e) =
      (∫⁻ A, ENNReal.ofReal (g (restrictRegion R₁ R₂ hsub A)) ∂specKR β v R₂ e).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun A => hg_nn _)
      (hg_meas.comp (measurable_restrictRegion R₁ R₂ hsub)).aestronglyMeasurable
  have hInner (A : RL d s N R₂ → SU2) :
      (∫ a, g a ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e))) =
        (∫⁻ a, ENNReal.ofReal (g a) ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e))).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall hg_nn) hg_meas.aestronglyMeasurable
  have hInner_nn (A : RL d s N R₂ → SU2) :
      0 ≤ ∫ a, g a ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e)) :=
    integral_nonneg hg_nn
  have hInner_fin (A : RL d s N R₂ → SU2) :
      (∫⁻ a, ENNReal.ofReal (g a) ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e))) ≠ ⊤ := by
    letI : IsProbabilityMeasure (specKR β v R₁ (extR R₁ (mergeR v R₂ A e))) :=
      ⟨specKR_univ β v R₁ _⟩
    exact ne_of_lt <| calc
      ∫⁻ a, ENNReal.ofReal (g a) ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e))
        ≤ ∫⁻ _, ENNReal.ofReal (hi - lo) ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e)) :=
          lintegral_mono fun a => ENNReal.ofReal_le_ofReal (hg_le a)
      _ = ENNReal.ofReal (hi - lo) := by rw [lintegral_const, measure_univ, mul_one]
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hInner_meas : Measurable fun A : RL d s N R₂ → SU2 =>
      ∫ a, g a ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e)) :=
    (measurable_integral_specKR_inner β v R₁ g hg_meas (hi - lo) fun a => by
      rw [abs_of_nonneg (hg_nn a)]; exact hg_le a).comp
      ((measurable_extR R₁).comp (measurable_mergeR_left v R₂ e))
  have hR : (∫ A, (∫ a, g a ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e))) ∂specKR β v R₂ e) =
      (∫⁻ A, (∫⁻ a, ENNReal.ofReal (g a) ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e)))
        ∂specKR β v R₂ e).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall hInner_nn) hInner_meas.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun A => ?_
    rw [hInner A, ENNReal.ofReal_toReal (hInner_fin A)]
  have hg_eq : (∫ A, g (restrictRegion R₁ R₂ hsub A) ∂specKR β v R₂ e) =
      ∫ A, (∫ a, g a ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e))) ∂specKR β v R₂ e := by
    rw [hL, hR, h1]
  have hf_int : Integrable (fun A => f (restrictRegion R₁ R₂ hsub A)) (specKR β v R₂ e) :=
    Integrable.of_bound (hf.comp (measurable_restrictRegion R₁ R₂ hsub)).aestronglyMeasurable
      (max |lo| |hi|) (Filter.Eventually.of_forall fun A => by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hlo (restrictRegion R₁ R₂ hsub A), neg_abs_le lo, le_max_left |lo| |hi|],
               by linarith [hhi (restrictRegion R₁ R₂ hsub A), le_abs_self hi, le_max_right |lo| |hi|]⟩)
  have hInner_f_eq (A : RL d s N R₂ → SU2) :
      (∫ a, g a ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e))) =
        (∫ a, f a ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e))) - lo := by
    letI : IsProbabilityMeasure (specKR β v R₁ (extR R₁ (mergeR v R₂ A e))) :=
      ⟨specKR_univ β v R₁ _⟩
    have hfi : Integrable f (specKR β v R₁ (extR R₁ (mergeR v R₂ A e))) :=
      Integrable.of_bound hf.aestronglyMeasurable (max |lo| |hi|)
        (Filter.Eventually.of_forall fun a => by
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [hlo a, neg_abs_le lo, le_max_left |lo| |hi|],
                 by linarith [hhi a, le_abs_self hi, le_max_right |lo| |hi|]⟩)
    rw [integral_sub hfi (integrable_const lo), integral_const, probReal_univ, one_smul]
  have hInner_f_int : Integrable (fun A => ∫ a, f a ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e)))
      (specKR β v R₂ e) := by
    have hm : Measurable (fun A => ∫ a, f a ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e))) :=
      (measurable_integral_specKR_inner β v R₁ f hf (max |lo| |hi|) fun a => by
        rw [abs_le]
        exact ⟨by linarith [hlo a, neg_abs_le lo, le_max_left |lo| |hi|],
               by linarith [hhi a, le_abs_self hi, le_max_right |lo| |hi|]⟩).comp
        ((measurable_extR R₁).comp (measurable_mergeR_left v R₂ e))
    refine Integrable.of_bound hm.aestronglyMeasurable (max |lo| |hi|)
      (Filter.Eventually.of_forall fun A => ?_)
    letI : IsProbabilityMeasure (specKR β v R₁ (extR R₁ (mergeR v R₂ A e))) :=
      ⟨specKR_univ β v R₁ _⟩
    simpa [Real.norm_eq_abs, Measure.real] using
      norm_integral_le_of_norm_le_const (μ := specKR β v R₁ (extR R₁ (mergeR v R₂ A e)))
        (f := f) (C := max |lo| |hi|)
        (Filter.Eventually.of_forall fun a => by
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [hlo a, neg_abs_le lo, le_max_left |lo| |hi|],
                 by linarith [hhi a, le_abs_self hi, le_max_right |lo| |hi|]⟩)
  have hLsub : (∫ A, g (restrictRegion R₁ R₂ hsub A) ∂specKR β v R₂ e) =
      (∫ A, f (restrictRegion R₁ R₂ hsub A) ∂specKR β v R₂ e) - lo := by
    rw [integral_sub hf_int (integrable_const lo), integral_const, probReal_univ, one_smul]
  have hRsub : (∫ A, (∫ a, g a ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e))) ∂specKR β v R₂ e) =
      (∫ A, (∫ a, f a ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e))) ∂specKR β v R₂ e) - lo := by
    simp_rw [hInner_f_eq]
    rw [integral_sub hInner_f_int (integrable_const lo), integral_const, probReal_univ, one_smul]
  linarith

-- ============================================================================
-- Section 2: Collar-Separation Exterior Independence & One-Step Contraction
-- ============================================================================

omit [NeZero N] in
/-- If `R₂` contains the collar of every block in `R₁`, then `R₁ ⊆ R₂`. -/
theorem subset_of_collar_subset {R₁ R₂ : Finset (Block d N)}
    (hCollar : ∀ b ∈ R₁, ∀ b' : Block d N, InCollar b b' → b' ∈ R₂) :
    R₁ ⊆ R₂ :=
  fun b hb => hCollar b hb b (inCollar_self b)

/-- **Exact Mixed-Action Vanishing Across a Collar Buffer:**
    Whenever `R₂` contains the collar of every block in `R₁`, changing the inner filling
    `a ↦ a'` on `R₁` and changing the outer boundary `e ↦ e'` outside `R₂` have **zero mixed
    action difference** in `wilsonDev`. -/
theorem wilsonDev_rectangle_of_collar_subset (v : Block d N × Fin d → SU2)
    (R₁ R₂ : Finset (Block d N))
    (hCollar : ∀ b ∈ R₁, ∀ b' : Block d N, InCollar b b' → b' ∈ R₂)
    (A : RL d s N R₂ → SU2) (e e' : XL d s N R₂ → SU2) (a a' : RL d s N R₁ → SU2) :
    let e₁ := extR R₁ (mergeR v R₂ A e)
    let e₁' := extR R₁ (mergeR v R₂ A e')
    wilsonDev (mergeR v R₁ a e₁) + wilsonDev (mergeR v R₁ a' e₁') =
      wilsonDev (mergeR v R₁ a e₁') + wilsonDev (mergeR v R₁ a' e₁) := by
  classical
  intro e₁ e₁'
  have hagree_R2 : ∀ (x : RL d s N R₁ → SU2) (ℓ : Link d s N), blk ℓ.1 ∈ R₂ →
      mergeR v R₁ x e₁ ℓ = mergeR v R₁ x e₁' ℓ := by
    intro x ℓ hℓ2
    by_cases hf : IsFree ℓ
    · unfold mergeR
      rw [setAx_of_not v _ hf.2, setAx_of_not v _ hf.2, freeCfg_free _ hf, freeCfg_free _ hf]
      by_cases hℓ1 : blk ℓ.1 ∈ R₁
      · simp only [eSplitR, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_pos hℓ1]
      · simp only [eSplitR, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_neg hℓ1,
          e₁, e₁', extR, mergeR]
        rw [setAx_of_not v _ hf.2, setAx_of_not v _ hf.2, freeCfg_free _ hf, freeCfg_free _ hf]
        simp only [dif_pos hℓ2]
    · by_cases ht : IsTree ℓ
      · unfold mergeR
        rw [setAx_of_tree v _ ht, setAx_of_tree v _ ht, freeCfg_tree _ _ ht, freeCfg_tree _ _ ht]
      · have ha : IsAx ℓ := by by_contra hn; exact hf ⟨ht, hn⟩
        obtain ⟨qμ, rfl⟩ := ha
        simp only [mergeR, setAx_axLink]
  have hagree_notR1 : ∀ (y : XL d s N R₁ → SU2) (ℓ : Link d s N), blk ℓ.1 ∉ R₁ →
      mergeR v R₁ a y ℓ = mergeR v R₁ a' y ℓ := by
    intro y ℓ hℓ1
    by_cases hf : IsFree ℓ
    · unfold mergeR
      rw [setAx_of_not v _ hf.2, setAx_of_not v _ hf.2, freeCfg_free _ hf, freeCfg_free _ hf]
      simp only [eSplitR, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_neg hℓ1]
    · by_cases ht : IsTree ℓ
      · unfold mergeR
        rw [setAx_of_tree v _ ht, setAx_of_tree v _ ht, freeCfg_tree _ _ ht, freeCfg_tree _ _ ht]
      · have ha : IsAx ℓ := by by_contra hn; exact hf ⟨ht, hn⟩
        obtain ⟨qμ, rfl⟩ := ha
        simp only [mergeR, setAx_axLink]
  simp only [wilsonDev, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ =>
    Finset.sum_congr rfl fun ν _ => ?_
  by_cases hhit : ∃ t : Fin 4, blk (linkPos x μ ν t).1 ∈ R₁
  · obtain ⟨t, ht⟩ := hhit
    have hmem2 (u : Fin 4) : blk (linkPos x μ ν u).1 ∈ R₂ :=
      hCollar _ ht _ (collar_of_plaq (blk (linkPos x μ ν t).1) x μ ν t u rfl)
    have h1 := plaqT_congr (mergeR v R₁ a e₁) (mergeR v R₁ a e₁') x μ ν fun u =>
      hagree_R2 a _ (hmem2 u)
    have h2 := plaqT_congr (mergeR v R₁ a' e₁') (mergeR v R₁ a' e₁) x μ ν fun u =>
      (hagree_R2 a' _ (hmem2 u)).symm
    rw [h1, h2]
  · have hnot1 (u : Fin 4) : blk (linkPos x μ ν u).1 ∉ R₁ := fun h => hhit ⟨u, h⟩
    have h1 := plaqT_congr (mergeR v R₁ a e₁) (mergeR v R₁ a' e₁) x μ ν fun u =>
      hagree_notR1 e₁ _ (hnot1 u)
    have h2 := plaqT_congr (mergeR v R₁ a' e₁') (mergeR v R₁ a e₁') x μ ν fun u =>
      (hagree_notR1 e₁' _ (hnot1 u)).symm
    rw [h1, h2, add_comm]

/-- **Exact Collar-Buffer Exterior Independence of Inner Region Expectations:**
    Whenever `R₂` contains the collar of every block in `R₁`, the inner `specKR β v R₁`
    expectation of any bounded measurable `f` is **strictly independent** of the exterior
    boundary `e` outside `R₂`. -/
theorem integral_specKR_extR_mergeR_eq_of_collar_subset (β : ℝ) (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (R₁ R₂ : Finset (Block d N))
    (hCollar : ∀ b ∈ R₁, ∀ b' : Block d N, InCollar b b' → b' ∈ R₂)
    (A : RL d s N R₂ → SU2) (e e' : XL d s N R₂ → SU2)
    (f : (RL d s N R₁ → SU2) → ℝ) (hf : Measurable f) (lo hi : ℝ)
    (hlo : ∀ a, lo ≤ f a) (hhi : ∀ a, f a ≤ hi) :
    (∫ a, f a ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e))) =
      ∫ a, f a ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e')) := by
  have h := abs_integral_specKR_sub_le_of_action_osc β hβ v R₁
    (extR R₁ (mergeR v R₂ A e)) (extR R₁ (mergeR v R₂ A e')) f hf lo hi 0 hlo hhi
    (fun a b => by
      have hrect := wilsonDev_rectangle_of_collar_subset v R₁ R₂ hCollar A e e' a b
      have hzero : (wilsonDev (mergeR v R₁ a (extR R₁ (mergeR v R₂ A e))) -
          wilsonDev (mergeR v R₁ a (extR R₁ (mergeR v R₂ A e')))) -
        (wilsonDev (mergeR v R₁ b (extR R₁ (mergeR v R₂ A e))) -
          wilsonDev (mergeR v R₁ b (extR R₁ (mergeR v R₂ A e')))) = 0 := by linarith
      rw [hzero, abs_zero])
  have hle : |(∫ a, f a ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e))) -
      (∫ a, f a ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e')))| ≤ 0 := by
    simpa only [mul_zero, zero_mul] using h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- **One-Step Nested-Region Oscillation Contraction:**
    If `R₂` contains the collar of every block in `R₁`, `specKR β v R₁` has boundary oscillation
    at most `δ` on `f`, and `R₂` has boundary-action oscillation cap `D₂`, then `specKR β v R₂`
    has boundary oscillation at most `(1 / 4) * β * D₂ * δ` on `f ∘ restrictRegion R₁ R₂ hsub`. -/
theorem abs_integral_specKR_step_sub_le (β : ℝ) (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (R₁ R₂ : Finset (Block d N))
    (hCollar : ∀ b ∈ R₁, ∀ b' : Block d N, InCollar b b' → b' ∈ R₂)
    (f : (RL d s N R₁ → SU2) → ℝ) (hf : Measurable f) (lo hi δ D₂ : ℝ)
    (hlo : ∀ a, lo ≤ f a) (hhi : ∀ a, f a ≤ hi)
    (hInnerOsc : ∀ e₁ e₁' : XL d s N R₁ → SU2,
      |(∫ a, f a ∂specKR β v R₁ e₁) - (∫ a, f a ∂specKR β v R₁ e₁')| ≤ δ)
    (e e' : XL d s N R₂ → SU2)
    (hOscOut : ∀ A B : RL d s N R₂ → SU2,
      |(wilsonDev (mergeR v R₂ A e) - wilsonDev (mergeR v R₂ A e')) -
        (wilsonDev (mergeR v R₂ B e) - wilsonDev (mergeR v R₂ B e'))| ≤ D₂) :
    |(∫ A, f (restrictRegion R₁ R₂ (subset_of_collar_subset hCollar) A) ∂specKR β v R₂ e) -
      (∫ A, f (restrictRegion R₁ R₂ (subset_of_collar_subset hCollar) A) ∂specKR β v R₂ e')| ≤
      (1 / 4 : ℝ) * (β * D₂) * δ := by
  have hsub : R₁ ⊆ R₂ := subset_of_collar_subset hCollar
  let e₀ : XL d s N R₂ → SU2 := fun _ => 1
  let Φ : (RL d s N R₂ → SU2) → ℝ := fun A =>
    ∫ a, f a ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e₀))
  have hΦ_meas : Measurable Φ :=
    (measurable_integral_specKR_inner β v R₁ f hf (max |lo| |hi|) fun a => by
      rw [abs_le]
      exact ⟨by linarith [hlo a, neg_abs_le lo, le_max_left |lo| |hi|],
             by linarith [hhi a, le_abs_self hi, le_max_right |lo| |hi|]⟩).comp
      ((measurable_extR R₁).comp (measurable_mergeR_left v R₂ e₀))
  have hTower (x : XL d s N R₂ → SU2) :
      (∫ A, f (restrictRegion R₁ R₂ hsub A) ∂specKR β v R₂ x) =
        ∫ A, Φ A ∂specKR β v R₂ x := by
    rw [integral_specKR_nested_region β v R₁ R₂ hsub x f hf lo hi hlo hhi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
    exact integral_specKR_extR_mergeR_eq_of_collar_subset β hβ v R₁ R₂ hCollar A x e₀ f hf
      lo hi hlo hhi
  rw [hTower e, hTower e']
  have hΦ_lo : ∀ A, lo ≤ Φ A := fun A => by
    letI : IsProbabilityMeasure (specKR β v R₁ (extR R₁ (mergeR v R₂ A e₀))) :=
      ⟨specKR_univ β v R₁ _⟩
    have hfi : Integrable f (specKR β v R₁ (extR R₁ (mergeR v R₂ A e₀))) :=
      Integrable.of_bound hf.aestronglyMeasurable (max |lo| |hi|)
        (Filter.Eventually.of_forall fun a => by
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [hlo a, neg_abs_le lo, le_max_left |lo| |hi|],
                 by linarith [hhi a, le_abs_self hi, le_max_right |lo| |hi|]⟩)
    calc lo = ∫ _a, lo ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e₀)) := by
          rw [integral_const, probReal_univ, one_smul]
      _ ≤ Φ A := integral_mono (integrable_const lo) hfi hlo
  have hΦ_hi : ∀ A, Φ A ≤ hi := fun A => by
    letI : IsProbabilityMeasure (specKR β v R₁ (extR R₁ (mergeR v R₂ A e₀))) :=
      ⟨specKR_univ β v R₁ _⟩
    have hfi : Integrable f (specKR β v R₁ (extR R₁ (mergeR v R₂ A e₀))) :=
      Integrable.of_bound hf.aestronglyMeasurable (max |lo| |hi|)
        (Filter.Eventually.of_forall fun a => by
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [hlo a, neg_abs_le lo, le_max_left |lo| |hi|],
                 by linarith [hhi a, le_abs_self hi, le_max_right |lo| |hi|]⟩)
    calc Φ A ≤ ∫ _a, hi ∂specKR β v R₁ (extR R₁ (mergeR v R₂ A e₀)) :=
          integral_mono hfi (integrable_const hi) hhi
      _ = hi := by rw [integral_const, probReal_univ, one_smul]
  have hBddA : BddAbove (Set.range Φ) := ⟨hi, by rintro _ ⟨A, rfl⟩; exact hΦ_hi A⟩
  have hBddB : BddBelow (Set.range Φ) := ⟨lo, by rintro _ ⟨A, rfl⟩; exact hΦ_lo A⟩
  let m := sInf (Set.range Φ)
  let M := sSup (Set.range Φ)
  have hm : ∀ A, m ≤ Φ A := fun A => csInf_le hBddB ⟨A, rfl⟩
  have hM : ∀ A, Φ A ≤ M := fun A => le_csSup hBddA ⟨A, rfl⟩
  have hOscΦ : M - m ≤ δ := by
    have hne : (Set.range Φ).Nonempty := ⟨Φ (fun _ => 1), fun _ => 1, rfl⟩
    have hle_m : ∀ A, Φ A ≤ m + δ := fun A => by
      have h1 : ∀ B, Φ A - δ ≤ Φ B := fun B => by
        have hdiff := hInnerOsc (extR R₁ (mergeR v R₂ A e₀)) (extR R₁ (mergeR v R₂ B e₀))
        linarith [(abs_le.mp hdiff).2]
      have h2 : Φ A - δ ≤ m := le_csInf hne (by rintro _ ⟨B, rfl⟩; exact h1 B)
      linarith
    have hMle : M ≤ m + δ := csSup_le hne (by rintro _ ⟨A, rfl⟩; exact hle_m A)
    linarith
  have hStep := abs_integral_specKR_sub_le_of_action_osc β hβ v R₂ e e' Φ hΦ_meas m M D₂
    hm hM hOscOut
  have hD₂_nn : 0 ≤ D₂ := le_trans (abs_nonneg _) (hOscOut (fun _ => 1) (fun _ => 1))
  have hfac_nn : 0 ≤ (1 / 4 : ℝ) * (β * D₂) := by positivity
  exact hStep.trans (mul_le_mul_of_nonneg_left hOscΦ hfac_nn)

-- ============================================================================
-- Section 3: Inductive `k`-Shell `O(β^(k+1))` Screening & `condLaw5` Covariance
-- ============================================================================

/-- A concentric chain of `k + 1` nested regions `R 0 ⊆ R 1 ⊆ ... ⊆ R k` where each shell
    `R i.succ` contains the collar of every block in `R i.castSucc`. -/
structure CollarNestedChain (d N k : ℕ) where
  R : Fin (k + 1) → Finset (Block d N)
  collar_step : ∀ i : Fin k, ∀ b ∈ R i.castSucc, ∀ b' : Block d N, InCollar b b' → b' ∈ R i.succ

omit [NeZero N] in
/-- Every `CollarNestedChain` is nested: `R 0 ⊆ R (Fin.last k)`. -/
theorem CollarNestedChain.zero_subset_last {k : ℕ} (C : CollarNestedChain d N k) :
    C.R 0 ⊆ C.R (Fin.last k) := by
  induction k with
  | zero => exact Finset.Subset.refl _
  | succ k ih =>
    let C' : CollarNestedChain d N k :=
      { R := fun i => C.R i.castSucc
        collar_step := fun i => C.collar_step i.castSucc }
    have h1 : C.R 0 ⊆ C.R (Fin.last k).castSucc := ih C'
    have h2 : C.R (Fin.last k).castSucc ⊆ C.R (Fin.last (k + 1)) :=
      subset_of_collar_subset (C.collar_step (Fin.last k))
    exact h1.trans h2

/-- **Inductive `k`-Shell Nested DLR `O(β^(k+1))` Screening Bound on `specKR`:**
    Given a `CollarNestedChain d N k` with uniform per-shell boundary-action oscillation cap `D`,
    any bounded measurable interior observable `f : (RL d s N (C.R 0) → SU2) → ℝ` (`lo ≤ f ≤ hi`)
    has boundary oscillation across the outer region `C.R (Fin.last k)` bounded by
    `((1 / 4) * β * D) ^ (k + 1) * (hi - lo)`. -/
theorem abs_integral_specKR_kShell_sub_le (β : ℝ) (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) :
    ∀ (k : ℕ) (C : CollarNestedChain d N k)
      (f : (RL d s N (C.R 0) → SU2) → ℝ), Measurable f → ∀ (lo hi D : ℝ),
      (∀ a, lo ≤ f a) → (∀ a, f a ≤ hi) →
      (∀ i : Fin (k + 1), ∀ e e' : XL d s N (C.R i) → SU2, ∀ A B : RL d s N (C.R i) → SU2,
        |(wilsonDev (mergeR v (C.R i) A e) - wilsonDev (mergeR v (C.R i) A e')) -
          (wilsonDev (mergeR v (C.R i) B e) - wilsonDev (mergeR v (C.R i) B e'))| ≤ D) →
      ∀ (e e' : XL d s N (C.R (Fin.last k)) → SU2),
      |(∫ A, f (restrictRegion (C.R 0) (C.R (Fin.last k)) C.zero_subset_last A)
          ∂specKR β v (C.R (Fin.last k)) e) -
        (∫ A, f (restrictRegion (C.R 0) (C.R (Fin.last k)) C.zero_subset_last A)
          ∂specKR β v (C.R (Fin.last k)) e')| ≤
        ((1 / 4 : ℝ) * β * D) ^ (k + 1) * (hi - lo) := by
  intro k
  induction k with
  | zero =>
    intro C f hf lo hi D hlo hhi hOsc e e'
    have h0 := abs_integral_specKR_sub_le_of_action_osc β hβ v (C.R 0) e e' f hf lo hi D
      hlo hhi (hOsc 0 e e')
    have hEq : (fun A : RL d s N (C.R 0) → SU2 =>
        f (restrictRegion (C.R 0) (C.R (Fin.last 0)) C.zero_subset_last A)) = f := rfl
    change |(∫ A, f (restrictRegion (C.R 0) (C.R (Fin.last 0)) C.zero_subset_last A)
        ∂specKR β v (C.R 0) e) -
      (∫ A, f (restrictRegion (C.R 0) (C.R (Fin.last 0)) C.zero_subset_last A)
        ∂specKR β v (C.R 0) e')| ≤ ((1 / 4 : ℝ) * β * D) ^ 1 * (hi - lo)
    rw [hEq]
    exact h0.trans (le_of_eq (by ring))
  | succ k ih =>
    intro C f hf lo hi D hlo hhi hOsc e e'
    let C' : CollarNestedChain d N k :=
      { R := fun i => C.R i.castSucc
        collar_step := fun i => C.collar_step i.castSucc }
    let R₁ := C.R (Fin.last k).castSucc
    let R₂ := C.R (Fin.last (k + 1))
    have hsub01 : C.R 0 ⊆ R₁ := C'.zero_subset_last
    have hCollar : ∀ b ∈ R₁, ∀ b' : Block d N, InCollar b b' → b' ∈ R₂ :=
      C.collar_step (Fin.last k)
    let f₁ : (RL d s N R₁ → SU2) → ℝ := fun A => f (restrictRegion (C.R 0) R₁ hsub01 A)
    have hf₁ : Measurable f₁ := hf.comp (measurable_restrictRegion (C.R 0) R₁ hsub01)
    have hlo₁ : ∀ A, lo ≤ f₁ A := fun A => hlo _
    have hhi₁ : ∀ A, f₁ A ≤ hi := fun A => hhi _
    have hInnerOsc : ∀ e₁ e₁' : XL d s N R₁ → SU2,
        |(∫ A, f₁ A ∂specKR β v R₁ e₁) - (∫ A, f₁ A ∂specKR β v R₁ e₁')| ≤
          ((1 / 4 : ℝ) * β * D) ^ (k + 1) * (hi - lo) :=
      fun e₁ e₁' => ih C' f hf lo hi D hlo hhi (fun i => hOsc i.castSucc) e₁ e₁'
    have hStep := abs_integral_specKR_step_sub_le β hβ v R₁ R₂ hCollar f₁ hf₁ lo hi
      (((1 / 4 : ℝ) * β * D) ^ (k + 1) * (hi - lo)) D hlo₁ hhi₁ hInnerOsc e e'
      (hOsc (Fin.last (k + 1)) e e')
    have hEq : (fun A => f₁ (restrictRegion R₁ R₂ (subset_of_collar_subset hCollar) A)) =
        (fun A => f (restrictRegion (C.R 0) R₂ C.zero_subset_last A)) := rfl
    rw [hEq] at hStep
    calc |(∫ A, f (restrictRegion (C.R 0) R₂ C.zero_subset_last A) ∂specKR β v R₂ e) -
            (∫ A, f (restrictRegion (C.R 0) R₂ C.zero_subset_last A) ∂specKR β v R₂ e')|
        ≤ (1 / 4 : ℝ) * (β * D) * (((1 / 4 : ℝ) * β * D) ^ (k + 1) * (hi - lo)) := hStep
      _ = ((1 / 4 : ℝ) * β * D) ^ (k + 2) * (hi - lo) := by ring

/-- **Inductive `k`-Shell `O(β^(k+1))` Separated Covariance Bound on `condLaw5 β v`:**
    Lifts `abs_integral_specKR_kShell_sub_le` directly to `condLaw5 β v` via
    `condLaw5_integral_DLR_region`, proving:
      `|covariance f₀ G (condLaw5 β v)| ≤ 2 * ((1 / 4) * β * D) ^ (k + 1) * (hi - lo) * M_G`
    for any bounded observable `f` on the core `C.R 0` and any bounded exterior observable `G`
    supported outside the outer shell `C.R (Fin.last k)`. -/
theorem abs_condLaw5_kShell_covariance_le (β : ℝ) (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (k : ℕ) (C : CollarNestedChain d N k)
    (f : (RL d s N (C.R 0) → SU2) → ℝ) (hf : Measurable f) (lo hi D : ℝ)
    (hlo : ∀ a, lo ≤ f a) (hhi : ∀ a, f a ≤ hi)
    (G : (XL d s N (C.R (Fin.last k)) → SU2) → ℝ) (hG : Measurable G)
    (M_G : ℝ) (hMG : ∀ e, |G e| ≤ M_G)
    (hOsc : ∀ i : Fin (k + 1), ∀ e e' : XL d s N (C.R i) → SU2, ∀ A B : RL d s N (C.R i) → SU2,
      |(wilsonDev (mergeR v (C.R i) A e) - wilsonDev (mergeR v (C.R i) A e')) -
        (wilsonDev (mergeR v (C.R i) B e) - wilsonDev (mergeR v (C.R i) B e'))| ≤ D) :
    |covariance (fun W : Link d s N → SU2 => f (fun a => W a.1.1.1))
      (fun W => G (extR (C.R (Fin.last k)) W)) (condLaw5 β v)| ≤
      2 * ((1 / 4 : ℝ) * β * D) ^ (k + 1) * (hi - lo) * M_G := by
  let R := C.R (Fin.last k)
  let hsub : C.R 0 ⊆ R := C.zero_subset_last
  let μ := condLaw5 (s := s) β v
  let F : (Link d s N → SU2) → ℝ := fun W => f (fun a => W a.1.1.1)
  let H : (Link d s N → SU2) → ℝ := fun W => G (extR R W)
  let mF : (XL d s N R → SU2) → ℝ := fun e =>
    ∫ A, f (restrictRegion (C.R 0) R hsub A) ∂specKR β v R e
  have hF_meas : Measurable F := hf.comp (measurable_pi_lambda _ fun a => measurable_pi_apply a.1.1.1)
  have hH_meas : Measurable H := hG.comp (measurable_extR R)
  let CF : ℝ := max |lo| |hi|
  have hF_bd : ∀ W, |F W| ≤ CF := fun W => by
    rw [abs_le]
    exact ⟨by linarith [hlo (fun a => W a.1.1.1), neg_abs_le lo, le_max_left |lo| |hi|],
           by linarith [hhi (fun a => W a.1.1.1), le_abs_self hi, le_max_right |lo| |hi|]⟩
  have hH_bd : ∀ W, |H W| ≤ M_G := fun W => hMG (extR R W)
  have hCF_nn : 0 ≤ CF := le_trans (abs_nonneg _) (le_max_left |lo| |hi|)
  have hF_merge : ∀ (A : RL d s N R → SU2) (e : XL d s N R → SU2),
      F (mergeR v R A e) = f (restrictRegion (C.R 0) R hsub A) := by
    intro A e
    change f (fun a : RL d s N (C.R 0) => mergeR v R A e a.1.1.1) =
      f (restrictRegion (C.R 0) R hsub A)
    congr 1; funext a
    simp only [mergeR, restrictRegion]
    rw [setAx_of_not v _ a.1.2, freeCfg_free _ ⟨a.1.1.2, a.1.2⟩]
    have hm : blk a.1.1.1.1 ∈ R := hsub a.2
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
    have hH_merge : ∀ A : RL d s N R → SU2, H (mergeR v R A (extR R W)) = H W := fun A => by
      change G (extR R (mergeR v R A (extR R W))) = G (extR R W)
      congr 1; funext c
      simp only [extR, mergeR]
      rw [setAx_of_not v _ c.1.2, freeCfg_free _ ⟨c.1.1.2, c.1.2⟩]
      simp only [eSplitR, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_neg c.2]
      rfl
    simp_rw [hF_merge, hH_merge]
    rw [integral_mul_const]
  let e₀ : XL d s N R → SU2 := fun _ => 1
  let μH : ℝ := ∫ W, H W ∂μ
  have hmF_meas : Measurable (fun W => mF (extR R W)) :=
    (measurable_integral_specKR_inner β v R _
      (hf.comp (measurable_restrictRegion (C.R 0) R hsub)) CF fun A => by
        simp only [Function.comp_apply, CF, abs_le]
        exact ⟨by linarith [hlo (restrictRegion (C.R 0) R hsub A), neg_abs_le lo, le_max_left |lo| |hi|],
               by linarith [hhi (restrictRegion (C.R 0) R hsub A), le_abs_self hi, le_max_right |lo| |hi|]⟩).comp
      (measurable_extR R)
  have hmF_bd : ∀ e, |mF e| ≤ CF := fun e => by
    letI : IsProbabilityMeasure (specKR β v R e) := ⟨specKR_univ β v R e⟩
    simpa [mF, Real.norm_eq_abs, Measure.real] using
      norm_integral_le_of_norm_le_const (μ := specKR β v R e)
        (f := fun A => f (restrictRegion (C.R 0) R hsub A)) (C := CF)
        (Filter.Eventually.of_forall fun A => by
          simp only [Real.norm_eq_abs, CF, abs_le]
          exact ⟨by linarith [hlo (restrictRegion (C.R 0) R hsub A), neg_abs_le lo, le_max_left |lo| |hi|],
                 by linarith [hhi (restrictRegion (C.R 0) R hsub A), le_abs_self hi, le_max_right |lo| |hi|]⟩)
  have imF : Integrable (fun W => mF (extR R W)) μ :=
    Integrable.of_bound hmF_meas.aestronglyMeasurable CF
      (Filter.Eventually.of_forall fun W => by
        rw [Real.norm_eq_abs]; exact hmF_bd (extR R W))
  have iH : Integrable H μ :=
    Integrable.of_bound hH_meas.aestronglyMeasurable M_G
      (Filter.Eventually.of_forall fun W => by rw [Real.norm_eq_abs]; exact hH_bd W)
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
      2 * ((1 / 4 : ℝ) * β * D) ^ (k + 1) * (hi - lo) * M_G := by
    intro W
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := abs_integral_specKR_kShell_sub_le β hβ v k C f hf lo hi D hlo hhi hOsc
      (extR R W) e₀
    have h2 : |H W - μH| ≤ 2 * M_G := by
      calc |H W - μH| ≤ |H W| + |μH| := abs_sub _ _
        _ ≤ M_G + M_G := add_le_add (hH_bd W) hμH_bd
        _ = 2 * M_G := by ring
    have h1_nn : 0 ≤ ((1 / 4 : ℝ) * β * D) ^ (k + 1) * (hi - lo) :=
      le_trans (abs_nonneg _) h1
    calc |mF (extR R W) - mF e₀| * |H W - μH|
        ≤ (((1 / 4 : ℝ) * β * D) ^ (k + 1) * (hi - lo)) * (2 * M_G) :=
          mul_le_mul h1 h2 (abs_nonneg _) h1_nn
      _ = 2 * ((1 / 4 : ℝ) * β * D) ^ (k + 1) * (hi - lo) * M_G := by ring
  simpa [Real.norm_eq_abs, Measure.real] using
    norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun W => (mF (extR R W) - mF e₀) * (H W - μH))
      (C := 2 * ((1 / 4 : ℝ) * β * D) ^ (k + 1) * (hi - lo) * M_G)
      (Filter.Eventually.of_forall hpt_bd)

-- ============================================================================
-- Section 4: Explicit Crossing of `bulkScreeningThreshold = 1 / 24` for `β < 4 / D`
-- ============================================================================

/-- Closed-form `(k + 1)`-layer `O(β^(k+1))` nested-DLR boundary-to-interior screening bound. -/
noncomputable def kShellScreeningBound (k : ℕ) (β D osc_f : ℝ) : ℝ :=
  ((1 / 4 : ℝ) * β * D) ^ (k + 1) * osc_f

/-- At `k = 1` (2 layers), `kShellScreeningBound 1 β D osc_f = twoLayerScreeningBound β D D osc_f`. -/
theorem kShellScreeningBound_one_eq_twoLayer (β D osc_f : ℝ) :
    kShellScreeningBound 1 β D osc_f = twoLayerScreeningBound β D D osc_f := by
  unfold kShellScreeningBound twoLayerScreeningBound
  ring

/-- **Exponential Crossing of `bulkScreeningThreshold = 1 / 24` for ALL `0 ≤ β < 4 / D`:**
    Whenever `D > 0`, `osc_f > 0`, and `0 ≤ β < 4 / D` (so the per-shell contraction ratio
    `r = (1 / 4) * β * D` satisfies `0 ≤ r < 1`), there exists a finite shell depth `k : ℕ`
    such that `kShellScreeningBound k β D osc_f < bulkScreeningThreshold`. -/
theorem kShellScreeningBound_eventually_lt_bulkThreshold {β D osc_f : ℝ}
    (hβ0 : 0 ≤ β) (hD : 0 < D) (_hosc : 0 < osc_f) (hβlt : β < 4 / D) :
    ∃ k : ℕ, kShellScreeningBound k β D osc_f < bulkScreeningThreshold := by
  set r : ℝ := (1 / 4 : ℝ) * β * D
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    have hmul : β * D < 4 := (lt_div_iff₀ hD).mp hβlt
    dsimp [r]; linarith
  have htend : Tendsto (fun k : ℕ => r ^ (k + 1) * osc_f) atTop (𝓝 (0 * osc_f)) := by
    have hpow : Tendsto (fun k : ℕ => r ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    exact (hpow.comp (tendsto_add_atTop_nat 1)).mul_const osc_f
  rw [zero_mul] at htend
  have hev := (tendsto_order.mp htend).2 bulkScreeningThreshold bulkScreeningThreshold_pos
  obtain ⟨k, hk⟩ := eventually_atTop.mp hev
  exact ⟨k, hk k le_rfl⟩

/-- **4-Plaquette Collar Interface (`D = 16, osc_f = 2`):**
    Crosses strictly below `bulkScreeningThreshold = 1 / 24` for **every `0 ≤ β < 1 / 4 = 0.25`**
    (strictly lifting the 2-layer threshold `0.1443` and `0.237` all the way to `0.25`). -/
theorem kShellScreeningBound_D16_eventually_lt_bulkThreshold {β : ℝ}
    (hβ0 : 0 ≤ β) (hβlt : β < 1 / 4) :
    ∃ k : ℕ, kShellScreeningBound k β 16 2 < bulkScreeningThreshold :=
  kShellScreeningBound_eventually_lt_bulkThreshold hβ0 (by norm_num) (by norm_num) (by linarith)

/-- **Unit-Plaquette Interface (`D = 4, osc_f = 2`):**
    Crosses strictly below `bulkScreeningThreshold = 1 / 24` for **every `0 ≤ β < 1`**. -/
theorem kShellScreeningBound_unitInterface_eventually_lt_bulkThreshold {β : ℝ}
    (hβ0 : 0 ≤ β) (hβlt : β < 1) :
    ∃ k : ℕ, kShellScreeningBound k β 4 2 < bulkScreeningThreshold :=
  kShellScreeningBound_eventually_lt_bulkThreshold hβ0 (by norm_num) (by norm_num) (by linarith)

/-- Concrete rational multi-shell witnesses for unit-plaquette interface (`D = 4, osc_f = 2`):
    - `β ≤ 1/4` crosses `< 1/24` at `k = 2` (3 layers: `2 * (1/4)^3 = 1/32 < 1/24`),
    - `β ≤ 1/2` crosses `< 1/24` at `k = 5` (6 layers: `2 * (1/2)^6 = 1/32 < 1/24`),
    - `β ≤ 3/4` crosses `< 1/24` at `k = 13` (14 layers: `2 * (3/4)^14 < 1/24`). -/
theorem kShellScreeningBound_unitInterface_concrete_witnesses :
    (∀ β : ℝ, 0 ≤ β → β ≤ 1 / 4 → kShellScreeningBound 2 β 4 2 < bulkScreeningThreshold) ∧
    (∀ β : ℝ, 0 ≤ β → β ≤ 1 / 2 → kShellScreeningBound 5 β 4 2 < bulkScreeningThreshold) ∧
    (∀ β : ℝ, 0 ≤ β → β ≤ 3 / 4 → kShellScreeningBound 13 β 4 2 < bulkScreeningThreshold) := by
  refine ⟨fun β h0 h1 => ?_, fun β h0 h1 => ?_, fun β h0 h1 => ?_⟩
  · unfold kShellScreeningBound bulkScreeningThreshold
    have hpow : β ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ h0 h1 3
    have hrw : ((1 / 4 : ℝ) * β * 4) ^ 3 * 2 = 2 * β ^ 3 := by ring
    rw [hrw]; linarith [show (2 : ℝ) * (1 / 4 : ℝ) ^ 3 < 1 / 24 by norm_num]
  · unfold kShellScreeningBound bulkScreeningThreshold
    have hpow : β ^ 6 ≤ (1 / 2 : ℝ) ^ 6 := pow_le_pow_left₀ h0 h1 6
    have hrw : ((1 / 4 : ℝ) * β * 4) ^ 6 * 2 = 2 * β ^ 6 := by ring
    rw [hrw]; linarith [show (2 : ℝ) * (1 / 2 : ℝ) ^ 6 < 1 / 24 by norm_num]
  · unfold kShellScreeningBound bulkScreeningThreshold
    have hpow : β ^ 14 ≤ (3 / 4 : ℝ) ^ 14 := pow_le_pow_left₀ h0 h1 14
    have hrw : ((1 / 4 : ℝ) * β * 4) ^ 14 * 2 = 2 * β ^ 14 := by ring
    rw [hrw]; linarith [show (2 : ℝ) * (3 / 4 : ℝ) ^ 14 < 1 / 24 by norm_num]

#print axioms restrictRegion
#print axioms lintegral_specKR_nested_region
#print axioms integral_specKR_nested_region
#print axioms wilsonDev_rectangle_of_collar_subset
#print axioms integral_specKR_extR_mergeR_eq_of_collar_subset
#print axioms abs_integral_specKR_step_sub_le
#print axioms CollarNestedChain.zero_subset_last
#print axioms abs_integral_specKR_kShell_sub_le
#print axioms abs_condLaw5_kShell_covariance_le
#print axioms kShellScreeningBound_one_eq_twoLayer
#print axioms kShellScreeningBound_eventually_lt_bulkThreshold
#print axioms kShellScreeningBound_D16_eventually_lt_bulkThreshold
#print axioms kShellScreeningBound_unitInterface_eventually_lt_bulkThreshold
#print axioms kShellScreeningBound_unitInterface_concrete_witnesses

end MathIR.YM.SU2MultiShellNestedDLRScreeningBridge
