/-
  MathIR/YM/BalabanSmallFieldHaarBallVolume.lean
  ----------------------------------------------
  Unconditional Polynomial-in-`δ` Lower Bound on the Haar Volume of Small-Field
  Balls in `SU(2) ≅ S³` and Product-Haar Configuration Balls in `L → SU2`,
  Exact 4-Link Plaquette Chordal Triangle Inequality, and Complete Discharge
  of the Small-Field Ball Hypotheses (`hBall`, `hMeas`, `hv_pos`) in the
  Physical Partition-Function Lower Bound and Balaban Large-Field Peierls
  Suppression (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorry`,
  zero warnings, standard axioms only).

  Constructive Yang–Mills Wave (Categories C & D, Priorities A & D):
  Discharges the remaining unproved small-field ball volume and action
  hypotheses of `MathIR.YM.BalabanMultiscaleSmallLargeFieldPartition` directly
  on the canonical compact Lie group `SU2`, normalized bi-invariant Haar
  probability measure `su2Haar`, and product Haar measure `prodHaar L`
  imported from `MathIR.YM.SU2WilsonMeasureAndGaugeBridge`,
  `MathIR.YM.SU2ProductHaarWilsonMeasure`, and
  `MathIR.YM.BalabanBackgroundFieldFluctuationRG`:

  1. **Explicit `δ`-Net Covering of `SU(2) ≅ S³` & Unconditional Polynomial-in-`δ`
     Haar Ball Volume Lower Bound:**
     - Defines `su2Ball δ := {u : SU2 | su2DistSq u 1 ≤ δ ^ 2}` and proves
       closedness (`isClosed_su2Ball`) and measurability (`measurableSet_su2Ball`).
     - Covers `SU(2) ⊂ [-1, 1]⁴` by an explicit finite coordinate grid of
       `(Nat.ceil (4 / δ) + 1) ^ 4` cells, selects one group representative per
       occupied cell, embeds each cell into a left-translate of `su2Ball δ` via
       `su2DistSq_biinvariant`, and applies finite subadditivity plus
       `isMulLeftInvariant_su2Haar` to prove unconditionally for all `0 < δ`:
       `1 / ((Nat.ceil (4 / δ) + 1 : ℝ) ^ 4) ≤ (su2Haar (su2Ball δ)).toReal`
       and `0 < (su2Haar (su2Ball δ)).toReal`.
  2. **Product-Haar Small-Field Configuration Ball & 4-Link Plaquette Action Bound:**
     - Defines `configBall L δ := Set.univ.pi (fun _ : L => su2Ball δ)` for
       `[Fintype L]`, proves `measurableSet_configBall`, and computes its exact
       product-Haar volume via `Measure.pi_pi`:
       `(prodHaar L (configBall L δ)).toReal = ((su2Haar (su2Ball δ)).toReal) ^ Fintype.card L`,
       yielding the unconditional lower bound
       `(1 / ((Nat.ceil (4 / δ) + 1 : ℝ) ^ 4)) ^ Fintype.card L ≤ (prodHaar L (configBall L δ)).toReal`
       and `0 < (prodHaar L (configBall L δ)).toReal`.
     - Proves the sharp 4-link chordal triangle inequality
       (`su2DistSq_plaq4_le`, `one_sub_halfTr_plaqHolonomy_le_of_mem_configBall`):
       for `u₁, u₂, u₃, u₄ ∈ su2Ball δ`, `su2DistSq (u₁ * u₂ * u₃⁻¹ * u₄⁻¹) 1 ≤ 16 * δ ^ 2`,
       and for every `U ∈ configBall L δ` and plaquette `p`,
       `1 - SU2.halfTr (plaqHolonomy U p) ≤ 8 * δ ^ 2`, hence
       `(P.card : ℝ) - (8 * δ ^ 2) * (P.card : ℝ) ≤ wilsonAction P U`.
  3. **Unconditional Discharged Partition-Function Lower Bound & Sharp Large-Field
     Peierls Suppression:**
     - Plugs `configBall L δ` directly into `wilsonZ_ge_of_smallFieldBall`,
       `wilsonExpect_regionInd_peierls_sharp`, and
       `wilsonExpect_single_large_plaq_peierls_sharp`, completely discharging
       `S_ball`, `hS_meas`, `hS_act`, and `hv_pos`:
       - `wilsonZ_prodHaar_explicit_lower_bound`: for all `β ≥ 0` and `0 < δ`,
         `((Nat.ceil (4 / δ) + 1 : ℝ) ^ 4)⁻¹ ^ Fintype.card L * Real.exp (β * (1 - 8 * δ ^ 2) * P.card) ≤ wilsonZ (prodHaar L) β P`.
       - `wilsonExpect_regionInd_peierls_discharged`: for all `β ≥ 0`, `0 < δ`,
         `ε : ℝ`, and `Λ_L ⊆ P`,
         `wilsonExpect (prodHaar L) β P (regionInd ε P Λ_L) ≤ ((Nat.ceil (4 / δ) + 1 : ℝ) ^ 4) ^ Fintype.card L * Real.exp (β * (8 * δ ^ 2) * P.card - β * ε ^ 2 * Λ_L.card)`.

  `what_it_does_not_establish`:
  - The explicit grid-covering lower bound `((Nat.ceil (4 / δ) + 1) ^ 4)⁻¹` has
    exponent `4` (from the ambient `[-1, 1]⁴` cube) rather than the sharp
    intrinsic `S³` dimension exponent `3` (`~ c * δ ^ 3`), and produces a
    volume-dependent prefactor `C(δ) ^ |L|` in `wilsonExpect_regionInd_peierls_discharged`.
  - Removing the global volume factor `C(δ) ^ |L| * exp(β * 8 δ² * |P|)` to
    obtain volume-uniform large-field suppression requires localizing the
    small-field normalization to the support of `Λ_L` (via Balaban gauge-fixed
    Gaussian covariance determinants and polymer/cluster expansion), which is
    not proved here.
  - Does not establish reflection positivity, uniform-in-volume exponential
    clustering, a positive lattice transfer-matrix mass gap, or the continuum
    limit of 4D `SU(2)` Yang–Mills (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2WilsonMeasureAndGaugeBridge
import MathIR.YM.SU2ProductHaarWilsonMeasure
import MathIR.YM.BalabanBackgroundFieldFluctuationRG
import MathIR.YM.BalabanMultiscaleSmallLargeFieldPartition

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal
open MeasureTheory
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.BalabanBackgroundFieldFluctuationRG
open MathIR.YM.BalabanMultiscaleSmallLargeFieldPartition

namespace MathIR.YM.BalabanSmallFieldHaarBallVolume

-- ============================================================================
-- Section 1: Explicit `δ`-Net Covering of `SU(2) ≅ S³` & Haar Ball Volume Bound
-- ============================================================================

/-- Small-field chordal ball of radius `δ` around `1 ∈ SU(2)`:
    `su2Ball δ = {u : SU2 | su2DistSq u 1 ≤ δ ^ 2}`. -/
def su2Ball (δ : ℝ) : Set SU2 :=
  {u : SU2 | su2DistSq u 1 ≤ δ ^ 2}

lemma mem_su2Ball_iff (δ : ℝ) (u : SU2) :
    u ∈ su2Ball δ ↔ su2DistSq u 1 ≤ δ ^ 2 := Iff.rfl

lemma continuous_su2DistSq_one : Continuous (fun u : SU2 => su2DistSq u 1) := by
  have hfun : (fun u : SU2 => su2DistSq u 1) = fun u : SU2 => 2 * (1 - u.a0) := by
    funext u
    have h := one_sub_halfTr_eq_half_su2DistSq u
    unfold SU2.halfTr at h
    linarith
  rw [hfun]
  exact continuous_const.mul (continuous_const.sub continuous_a0)

/-- `su2Ball δ` is closed in the compact topology on `SU(2)`. -/
theorem isClosed_su2Ball (δ : ℝ) : IsClosed (su2Ball δ) :=
  isClosed_le continuous_su2DistSq_one continuous_const

/-- `su2Ball δ` is Borel measurable in `SU(2)`. -/
theorem measurableSet_su2Ball (δ : ℝ) : MeasurableSet (su2Ball δ) :=
  (isClosed_su2Ball δ).measurableSet

/-- Every coordinate of `SU2.toVec4 u` lies in `[-1, 1]`. -/
lemma abs_toVec4_le_one (u : SU2) (i : Fin 4) : |SU2.toVec4 u i| ≤ 1 := by
  have hsq : SU2.toVec4 u i ^ 2 ≤ 1 := by
    have h := u.norm_sq
    match i with
    | 0 => change u.a0 ^ 2 ≤ 1; nlinarith [sq_nonneg u.a1, sq_nonneg u.a2, sq_nonneg u.a3]
    | 1 => change u.a1 ^ 2 ≤ 1; nlinarith [sq_nonneg u.a0, sq_nonneg u.a2, sq_nonneg u.a3]
    | 2 => change u.a2 ^ 2 ≤ 1; nlinarith [sq_nonneg u.a0, sq_nonneg u.a1, sq_nonneg u.a3]
    | 3 => change u.a3 ^ 2 ≤ 1; nlinarith [sq_nonneg u.a0, sq_nonneg u.a1, sq_nonneg u.a2]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Grid cell index in `Fin 4 → Fin (Nat.ceil (4 / δ) + 1)` for `u ∈ SU(2) ⊂ [-1, 1]⁴`. -/
noncomputable def su2GridCell (δ : ℝ) (u : SU2) : Fin 4 → Fin (Nat.ceil (4 / δ) + 1) :=
  fun i =>
    ⟨Nat.floor (((SU2.toVec4 u i + 1) / 2) * (Nat.ceil (4 / δ) : ℝ)), by
      have hi : SU2.toVec4 u i ≤ 1 := (abs_le.mp (abs_toVec4_le_one u i)).2
      have hle : ((SU2.toVec4 u i + 1) / 2) * (Nat.ceil (4 / δ) : ℝ) ≤ (Nat.ceil (4 / δ) : ℝ) := by
        have hM : (0 : ℝ) ≤ (Nat.ceil (4 / δ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      exact Nat.lt_succ_of_le (Nat.floor_le_of_le hle)⟩

/-- Two elements `u, v ∈ SU(2)` in the same `δ`-grid cell satisfy `su2DistSq u v ≤ δ ^ 2`. -/
lemma su2DistSq_le_of_su2GridCell_eq {δ : ℝ} (hδ : 0 < δ) {u v : SU2}
    (hcell : su2GridCell δ u = su2GridCell δ v) :
    su2DistSq u v ≤ δ ^ 2 := by
  set M : ℕ := Nat.ceil (4 / δ)
  have hM_ge : 4 / δ ≤ (M : ℝ) := Nat.le_ceil (4 / δ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_ge
  have hcoord : ∀ i : Fin 4, (SU2.toVec4 u i - SU2.toVec4 v i) ^ 2 ≤ δ ^ 2 / 4 := by
    intro i
    have hu_lo : -1 ≤ SU2.toVec4 u i := (abs_le.mp (abs_toVec4_le_one u i)).1
    have hv_lo : -1 ≤ SU2.toVec4 v i := (abs_le.mp (abs_toVec4_le_one v i)).1
    set tu : ℝ := ((SU2.toVec4 u i + 1) / 2) * (M : ℝ)
    set tv : ℝ := ((SU2.toVec4 v i + 1) / 2) * (M : ℝ)
    have htu_nonneg : 0 ≤ tu := by
      dsimp only [tu]
      nlinarith
    have htv_nonneg : 0 ≤ tv := by
      dsimp only [tv]
      nlinarith
    have hfloor_eq : Nat.floor tu = Nat.floor tv := by
      have hi := congrFun hcell i
      exact congrArg Fin.val hi
    have hu1 : (Nat.floor tu : ℝ) ≤ tu := Nat.floor_le htu_nonneg
    have hu2 : tu < (Nat.floor tu : ℝ) + 1 := Nat.lt_floor_add_one tu
    have hv1 : (Nat.floor tu : ℝ) ≤ tv := by
      rw [hfloor_eq]
      exact Nat.floor_le htv_nonneg
    have hv2 : tv < (Nat.floor tu : ℝ) + 1 := by
      rw [hfloor_eq]
      exact Nat.lt_floor_add_one tv
    have hdiff_le : |tu - tv| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have htu_sub_tv : tu - tv = ((SU2.toVec4 u i - SU2.toVec4 v i) / 2) * (M : ℝ) := by
      dsimp only [tu, tv]
      ring
    rw [htu_sub_tv, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hM_pos] at hdiff_le
    have h4le : 4 ≤ δ * (M : ℝ) := by
      have := (div_le_iff₀ hδ).mp hM_ge
      linarith
    have habs_mul : |SU2.toVec4 u i - SU2.toVec4 v i| * (M : ℝ) ≤ 2 := by linarith
    have habs_le : |SU2.toVec4 u i - SU2.toVec4 v i| ≤ δ / 2 := by
      have h1 : |SU2.toVec4 u i - SU2.toVec4 v i| * 4 ≤
          |SU2.toVec4 u i - SU2.toVec4 v i| * (δ * (M : ℝ)) :=
        mul_le_mul_of_nonneg_left h4le (abs_nonneg _)
      have h2 : |SU2.toVec4 u i - SU2.toVec4 v i| * (δ * (M : ℝ)) ≤ 2 * δ := by
        calc
          |SU2.toVec4 u i - SU2.toVec4 v i| * (δ * (M : ℝ))
            = δ * (|SU2.toVec4 u i - SU2.toVec4 v i| * (M : ℝ)) := by ring
          _ ≤ δ * 2 := mul_le_mul_of_nonneg_left habs_mul hδ.le
          _ = 2 * δ := by ring
      linarith
    rcases abs_le.mp habs_le with ⟨hl, hr⟩
    nlinarith
  unfold su2DistSq
  calc
    ∑ i : Fin 4, (SU2.toVec4 u i - SU2.toVec4 v i) ^ 2
      ≤ ∑ _i : Fin 4, (δ ^ 2 / 4) := Finset.sum_le_sum fun i _ => hcoord i
    _ = δ ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Left-translated ball cover associated to a single grid cell `c`:
    if `c` is occupied by some representative `g_c ∈ SU(2)`, covers it by
    `(fun u => g_c⁻¹ * u) ⁻¹' su2Ball δ`; otherwise `∅`. -/
noncomputable def su2CellCover (δ : ℝ) (c : Fin 4 → Fin (Nat.ceil (4 / δ) + 1)) : Set SU2 := by
  classical
  exact if h : ∃ g : SU2, su2GridCell δ g = c then
    (fun u : SU2 => (Classical.choose h)⁻¹ * u) ⁻¹' su2Ball δ
  else
    ∅

/-- Every `su2CellCover δ c` has Haar measure at most `su2Haar (su2Ball δ)`. -/
lemma su2Haar_cellCover_le (δ : ℝ) (c : Fin 4 → Fin (Nat.ceil (4 / δ) + 1)) :
    su2Haar (su2CellCover δ c) ≤ su2Haar (su2Ball δ) := by
  unfold su2CellCover
  split_ifs with h
  · set g : SU2 := Classical.choose h
    have hmap : Measure.map (fun u : SU2 => g⁻¹ * u) su2Haar = su2Haar :=
      map_mul_left_eq_self su2Haar g⁻¹
    have heq : su2Haar ((fun u : SU2 => g⁻¹ * u) ⁻¹' su2Ball δ) = su2Haar (su2Ball δ) := by
      rw [← Measure.map_apply (continuous_const_mul g⁻¹).measurable (measurableSet_su2Ball δ), hmap]
    exact heq.le
  · simp

/-- The finite family `{su2CellCover δ c}` covers all of `SU(2)`. -/
lemma univ_subset_iUnion_su2CellCover {δ : ℝ} (hδ : 0 < δ) :
    (Set.univ : Set SU2) ⊆ ⋃ c : Fin 4 → Fin (Nat.ceil (4 / δ) + 1), su2CellCover δ c := by
  intro u _
  refine Set.mem_iUnion.mpr ⟨su2GridCell δ u, ?_⟩
  have hex : ∃ g : SU2, su2GridCell δ g = su2GridCell δ u := ⟨u, rfl⟩
  unfold su2CellCover
  rw [dif_pos hex]
  set g : SU2 := Classical.choose hex
  have hg : su2GridCell δ g = su2GridCell δ u := Classical.choose_spec hex
  change su2DistSq (g⁻¹ * u) 1 ≤ δ ^ 2
  have hinv : su2DistSq (g⁻¹ * u) 1 = su2DistSq u g := by
    have hbi := su2DistSq_biinvariant g 1 (g⁻¹ * u) 1
    have hl : g * (g⁻¹ * u) * 1 = u := by group
    have hr : g * 1 * 1 = g := by group
    rw [hl, hr] at hbi
    exact hbi.symm
  rw [hinv]
  exact su2DistSq_le_of_su2GridCell_eq hδ hg.symm

/-- **Unconditional Polynomial-in-`δ` Haar Ball Volume Lower Bound on `SU(2) ≅ S³`:**
    for every `0 < δ`,
    `1 / ((Nat.ceil (4 / δ) + 1 : ℝ) ^ 4) ≤ (su2Haar (su2Ball δ)).toReal`. -/
theorem su2Haar_su2Ball_ge {δ : ℝ} (hδ : 0 < δ) :
    1 / ((Nat.ceil (4 / δ) + 1 : ℝ) ^ 4) ≤ (su2Haar (su2Ball δ)).toReal := by
  have hcov : (1 : ℝ≥0∞) ≤
      (((Nat.ceil (4 / δ) + 1) ^ 4 : ℕ) : ℝ≥0∞) * su2Haar (su2Ball δ) := by
    calc
      (1 : ℝ≥0∞) = su2Haar Set.univ := measure_univ.symm
      _ ≤ su2Haar (⋃ c : Fin 4 → Fin (Nat.ceil (4 / δ) + 1), su2CellCover δ c) :=
          measure_mono (univ_subset_iUnion_su2CellCover hδ)
      _ ≤ ∑ c : Fin 4 → Fin (Nat.ceil (4 / δ) + 1), su2Haar (su2CellCover δ c) :=
          measure_iUnion_fintype_le su2Haar (su2CellCover δ)
      _ ≤ ∑ _c : Fin 4 → Fin (Nat.ceil (4 / δ) + 1), su2Haar (su2Ball δ) :=
          Finset.sum_le_sum fun c _ => su2Haar_cellCover_le δ c
      _ = (Fintype.card (Fin 4 → Fin (Nat.ceil (4 / δ) + 1)) : ℝ≥0∞) * su2Haar (su2Ball δ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (((Nat.ceil (4 / δ) + 1) ^ 4 : ℕ) : ℝ≥0∞) * su2Haar (su2Ball δ) := by
          simp [Fintype.card_pi]
  have hne_top :
      (((Nat.ceil (4 / δ) + 1) ^ 4 : ℕ) : ℝ≥0∞) * su2Haar (su2Ball δ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top su2Haar _)
  have hreal : (1 : ℝ) ≤
      ((Nat.ceil (4 / δ) + 1 : ℝ) ^ 4) * (su2Haar (su2Ball δ)).toReal := by
    have hto := ENNReal.toReal_mono hne_top hcov
    rw [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hto
    simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hto
  have hden_pos : (0 : ℝ) < (Nat.ceil (4 / δ) + 1 : ℝ) ^ 4 := by positivity
  rw [div_le_iff₀ hden_pos]
  linarith

/-- **Unconditional Strict Positivity of `su2Haar (su2Ball δ)` for all `0 < δ`.** -/
theorem su2Haar_su2Ball_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < (su2Haar (su2Ball δ)).toReal :=
  lt_of_lt_of_le (by positivity) (su2Haar_su2Ball_ge hδ)

-- ============================================================================
-- Section 2: Product-Haar Small-Field Ball & 4-Link Plaquette Action Lower Bound
-- ============================================================================

/-- Product small-field configuration ball on `L → SU2`:
    every link `U l` lies in `su2Ball δ`. -/
def configBall (L : Type*) (δ : ℝ) : Set (L → SU2) :=
  Set.univ.pi (fun _ : L => su2Ball δ)

lemma mem_configBall_iff {L : Type*} (δ : ℝ) (U : L → SU2) :
    U ∈ configBall L δ ↔ ∀ l : L, U l ∈ su2Ball δ := by
  simp [configBall]

/-- `configBall L δ` is measurable in the product σ-algebra on `L → SU2`. -/
theorem measurableSet_configBall (L : Type*) [Fintype L] (δ : ℝ) :
    MeasurableSet (configBall L δ) :=
  MeasurableSet.univ_pi fun _ => measurableSet_su2Ball δ

/-- Exact product-Haar volume of `configBall L δ` via `Measure.pi_pi`:
    `(prodHaar L (configBall L δ)).toReal = ((su2Haar (su2Ball δ)).toReal) ^ Fintype.card L`. -/
theorem prodHaar_configBall_toReal (L : Type*) [Fintype L] (δ : ℝ) :
    (prodHaar L (configBall L δ)).toReal =
      ((su2Haar (su2Ball δ)).toReal) ^ Fintype.card L := by
  unfold prodHaar configBall
  rw [Measure.pi_pi, ENNReal.toReal_prod]
  simp [Finset.prod_const, Finset.card_univ]

/-- **Unconditional Polynomial-in-`δ` Product-Haar Volume Lower Bound:**
    `(1 / ((Nat.ceil (4 / δ) + 1 : ℝ) ^ 4)) ^ Fintype.card L ≤ (prodHaar L (configBall L δ)).toReal`. -/
theorem prodHaar_configBall_ge (L : Type*) [Fintype L] {δ : ℝ} (hδ : 0 < δ) :
    (1 / ((Nat.ceil (4 / δ) + 1 : ℝ) ^ 4)) ^ Fintype.card L ≤
      (prodHaar L (configBall L δ)).toReal := by
  rw [prodHaar_configBall_toReal]
  exact pow_le_pow_left₀ (by positivity) (su2Haar_su2Ball_ge hδ) _

/-- **Unconditional Strict Positivity of `(prodHaar L (configBall L δ)).toReal`:**
    discharges `hv_pos` for every finite link set `L` and every `0 < δ`. -/
theorem prodHaar_configBall_pos (L : Type*) [Fintype L] {δ : ℝ} (hδ : 0 < δ) :
    0 < (prodHaar L (configBall L δ)).toReal := by
  rw [prodHaar_configBall_toReal]
  exact pow_pos (su2Haar_su2Ball_pos hδ) _

/-- Squared chordal triangle inequality on `SU(2)`:
    `su2DistSq u w ≤ 2 * (su2DistSq u v + su2DistSq v w)`. -/
lemma su2DistSq_triangle_sq (u v w : SU2) :
    su2DistSq u w ≤ 2 * (su2DistSq u v + su2DistSq v w) := by
  unfold su2DistSq
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h :
      2 * ((SU2.toVec4 u i - SU2.toVec4 v i) ^ 2 + (SU2.toVec4 v i - SU2.toVec4 w i) ^ 2) -
        (SU2.toVec4 u i - SU2.toVec4 w i) ^ 2 =
      ((SU2.toVec4 u i - SU2.toVec4 v i) - (SU2.toVec4 v i - SU2.toVec4 w i)) ^ 2 := by
    ring
  nlinarith [sq_nonneg ((SU2.toVec4 u i - SU2.toVec4 v i) - (SU2.toVec4 v i - SU2.toVec4 w i))]

/-- Inversion preserves chordal distance from `1 ∈ SU(2)`. -/
lemma su2DistSq_inv_one (u : SU2) : su2DistSq u⁻¹ 1 = su2DistSq u 1 := by
  have hbi := su2DistSq_biinvariant u 1 u⁻¹ 1
  have hl : u * u⁻¹ * 1 = (1 : SU2) := by group
  have hr : u * 1 * 1 = u := by group
  rw [hl, hr] at hbi
  rw [← hbi, su2DistSq_symm]

/-- Two-factor chordal distance bound:
    `su2DistSq (u * v) 1 ≤ 2 * (su2DistSq u 1 + su2DistSq v 1)`. -/
lemma su2DistSq_mul_one_le (u v : SU2) :
    su2DistSq (u * v) 1 ≤ 2 * (su2DistSq u 1 + su2DistSq v 1) := by
  have htri := su2DistSq_triangle_sq (u * v) u 1
  have hbi : su2DistSq (u * v) u = su2DistSq v 1 := by
    have h := su2DistSq_biinvariant u 1 v 1
    simpa [mul_one] using h
  rw [hbi] at htri
  linarith

/-- Four-factor chordal distance bound:
    `su2DistSq (u₁ * (u₂ * (u₃ * u₄))) 1 ≤ 4 * (su2DistSq u₁ 1 + su2DistSq u₂ 1 + su2DistSq u₃ 1 + su2DistSq u₄ 1)`. -/
lemma su2DistSq_mul4_one_le (u₁ u₂ u₃ u₄ : SU2) :
    su2DistSq (u₁ * (u₂ * (u₃ * u₄))) 1 ≤
      4 * (su2DistSq u₁ 1 + su2DistSq u₂ 1 + su2DistSq u₃ 1 + su2DistSq u₄ 1) := by
  have hassoc : u₁ * (u₂ * (u₃ * u₄)) = (u₁ * u₂) * (u₃ * u₄) := by group
  rw [hassoc]
  have h12 := su2DistSq_mul_one_le u₁ u₂
  have h34 := su2DistSq_mul_one_le u₃ u₄
  have hall := su2DistSq_mul_one_le (u₁ * u₂) (u₃ * u₄)
  linarith

/-- **4-Link Plaquette Chordal Triangle Inequality (`u₁ * u₂ * u₃⁻¹ * u₄⁻¹`):**
    if `u₁, u₂, u₃, u₄ ∈ su2Ball δ`, then `su2DistSq (u₁ * u₂ * u₃⁻¹ * u₄⁻¹) 1 ≤ 16 * δ ^ 2`. -/
theorem su2DistSq_plaq4_le {δ : ℝ} {u₁ u₂ u₃ u₄ : SU2}
    (h1 : u₁ ∈ su2Ball δ) (h2 : u₂ ∈ su2Ball δ)
    (h3 : u₃ ∈ su2Ball δ) (h4 : u₄ ∈ su2Ball δ) :
    su2DistSq (u₁ * u₂ * u₃⁻¹ * u₄⁻¹) 1 ≤ 16 * δ ^ 2 := by
  have hassoc : u₁ * u₂ * u₃⁻¹ * u₄⁻¹ = u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹)) := by group
  rw [hassoc]
  have h4b := su2DistSq_mul4_one_le u₁ u₂ u₃⁻¹ u₄⁻¹
  rw [su2DistSq_inv_one u₃, su2DistSq_inv_one u₄] at h4b
  rw [mem_su2Ball_iff] at h1 h2 h3 h4
  linarith

section PlaquetteBounds

variable {V L : Type*} {src dst : L → V}

/-- Every oriented link evaluation of `U ∈ configBall L δ` stays in `su2Ball δ`. -/
lemma orientedLink_eval_mem_su2Ball {δ : ℝ} {U : L → SU2}
    (hU : U ∈ configBall L δ) (e : OrientedLink src dst) :
    e.eval U ∈ su2Ball δ := by
  rw [mem_configBall_iff] at hU
  unfold OrientedLink.eval
  cases e.dir
  · simp only [Bool.false_eq_true, ↓reduceIte, mem_su2Ball_iff]
    change su2DistSq (U e.link)⁻¹ 1 ≤ δ ^ 2
    rw [su2DistSq_inv_one]
    exact hU e.link
  · simp only [↓reduceIte]
    exact hU e.link

/-- **Exact Plaquette Curvature Bound on `configBall L δ`:**
    for every `U ∈ configBall L δ` and plaquette `p`,
    `su2DistSq (plaqHolonomy U p) 1 ≤ 16 * δ ^ 2` and
    `1 - SU2.halfTr (plaqHolonomy U p) ≤ 8 * δ ^ 2`. -/
theorem one_sub_halfTr_plaqHolonomy_le_of_mem_configBall {δ : ℝ} {U : L → SU2}
    (hU : U ∈ configBall L δ) (p : Plaq src dst) :
    1 - SU2.halfTr (plaqHolonomy U p) ≤ 8 * δ ^ 2 := by
  have h1 := orientedLink_eval_mem_su2Ball hU p.e1
  have h2 := orientedLink_eval_mem_su2Ball hU p.e2
  have h3 := orientedLink_eval_mem_su2Ball hU p.e3
  have h4 := orientedLink_eval_mem_su2Ball hU p.e4
  rw [mem_su2Ball_iff] at h1 h2 h3 h4
  have hdist : su2DistSq (plaqHolonomy U p) 1 ≤ 16 * δ ^ 2 := by
    have h4b := su2DistSq_mul4_one_le (p.e1.eval U) (p.e2.eval U) (p.e3.eval U) (p.e4.eval U)
    change su2DistSq (p.e1.eval U * (p.e2.eval U * (p.e3.eval U * p.e4.eval U))) 1 ≤ 16 * δ ^ 2
    linarith
  have hid := one_sub_halfTr_eq_half_su2DistSq (plaqHolonomy U p)
  linarith

/-- **Exact Small-Field Wilson Action Lower Bound on `configBall L δ`:**
    discharges `hS_act` directly for every finite plaquette set `P`:
    `(P.card : ℝ) - (8 * δ ^ 2) * (P.card : ℝ) ≤ wilsonAction P U`. -/
theorem wilsonAction_ge_of_mem_configBall {δ : ℝ} (P : Finset (Plaq src dst))
    {U : L → SU2} (hU : U ∈ configBall L δ) :
    (P.card : ℝ) - (8 * δ ^ 2) * (P.card : ℝ) ≤ wilsonAction P U := by
  unfold wilsonAction
  have hsum :
      ∑ _p ∈ P, (1 - 8 * δ ^ 2) ≤ ∑ p ∈ P, SU2.halfTr (plaqHolonomy U p) := by
    refine Finset.sum_le_sum fun p _ => ?_
    linarith [one_sub_halfTr_plaqHolonomy_le_of_mem_configBall hU p]
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

-- ============================================================================
-- Section 3: Unconditional Discharged Partition-Function & Peierls Bounds
-- ============================================================================

/-- **Unconditional Discharged Partition-Function Lower Bound on `prodHaar L`:**
    plugs `configBall L δ` into `wilsonZ_ge_of_smallFieldBall`, discharging
    `S_ball`, `hS_meas`, and `hS_act` completely for all `β ≥ 0` and `0 < δ`:
    `((Nat.ceil (4 / δ) + 1 : ℝ) ^ 4)⁻¹ ^ Fintype.card L * Real.exp (β * (1 - 8 * δ ^ 2) * P.card) ≤ wilsonZ (prodHaar L) β P`. -/
theorem wilsonZ_prodHaar_explicit_lower_bound [Fintype L]
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) (P : Finset (Plaq src dst)) :
    ((Nat.ceil (4 / δ) + 1 : ℝ) ^ 4)⁻¹ ^ Fintype.card L *
        Real.exp (β * (1 - 8 * δ ^ 2) * (P.card : ℝ)) ≤
      wilsonZ (prodHaar L) β P := by
  have hsq8 : (Real.sqrt 8 * δ) ^ 2 = 8 * δ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
  have hact : ∀ U ∈ configBall L δ,
      (P.card : ℝ) - (Real.sqrt 8 * δ) ^ 2 * (P.card : ℝ) ≤ wilsonAction P U := by
    intro U hU
    rw [hsq8]
    exact wilsonAction_ge_of_mem_configBall P hU
  have hZ := wilsonZ_ge_of_smallFieldBall hβ (Real.sqrt 8 * δ) P
    (configBall L δ) (measurableSet_configBall L δ) hact
  rw [hsq8] at hZ
  have hvol : ((Nat.ceil (4 / δ) + 1 : ℝ) ^ 4)⁻¹ ^ Fintype.card L ≤
      (prodHaar L (configBall L δ)).toReal := by
    simpa [one_div] using prodHaar_configBall_ge L hδ
  calc
    ((Nat.ceil (4 / δ) + 1 : ℝ) ^ 4)⁻¹ ^ Fintype.card L *
        Real.exp (β * (1 - 8 * δ ^ 2) * (P.card : ℝ))
      ≤ (prodHaar L (configBall L δ)).toReal *
          Real.exp (β * (1 - 8 * δ ^ 2) * (P.card : ℝ)) :=
        mul_le_mul_of_nonneg_right hvol (Real.exp_pos _).le
    _ ≤ wilsonZ (prodHaar L) β P := hZ

/-- **Unconditional Discharged Sharp Large-Field Peierls Suppression:**
    plugs `configBall L δ` into `wilsonExpect_regionInd_peierls_sharp`,
    completely discharging `S_ball`, `hS_meas`, `hS_act`, and `hv_pos` for all
    `β ≥ 0`, `0 < δ`, `ε : ℝ`, and `Λ_L ⊆ P`:
    `wilsonExpect (prodHaar L) β P (regionInd ε P Λ_L) ≤ ((Nat.ceil (4 / δ) + 1 : ℝ) ^ 4) ^ Fintype.card L * Real.exp (β * (8 * δ ^ 2) * P.card - β * ε ^ 2 * Λ_L.card)`. -/
theorem wilsonExpect_regionInd_peierls_discharged [Fintype L] [DecidableEq (Plaq src dst)]
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) (ε : ℝ)
    {P Λ_L : Finset (Plaq src dst)} (hsub : Λ_L ⊆ P) :
    wilsonExpect (prodHaar L) β P (regionInd ε P Λ_L) ≤
      ((Nat.ceil (4 / δ) + 1 : ℝ) ^ 4) ^ Fintype.card L *
        Real.exp (β * (8 * δ ^ 2) * (P.card : ℝ) - β * ε ^ 2 * (Λ_L.card : ℝ)) := by
  have hsq8 : (Real.sqrt 8 * δ) ^ 2 = 8 * δ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
  have hact : ∀ U ∈ configBall L δ,
      (P.card : ℝ) - (Real.sqrt 8 * δ) ^ 2 * (P.card : ℝ) ≤ wilsonAction P U := by
    intro U hU
    rw [hsq8]
    exact wilsonAction_ge_of_mem_configBall P hU
  have hsharp := wilsonExpect_regionInd_peierls_sharp hβ ε (Real.sqrt 8 * δ) hsub
    (configBall L δ) (measurableSet_configBall L δ) hact (prodHaar_configBall_pos L hδ)
  rw [hsq8] at hsharp
  have hvol_pos : (0 : ℝ) < ((Nat.ceil (4 / δ) + 1 : ℝ) ^ 4)⁻¹ ^ Fintype.card L := by
    positivity
  have hvol : ((Nat.ceil (4 / δ) + 1 : ℝ) ^ 4)⁻¹ ^ Fintype.card L ≤
      (prodHaar L (configBall L δ)).toReal := by
    simpa [one_div] using prodHaar_configBall_ge L hδ
  have hinv : ((prodHaar L (configBall L δ)).toReal)⁻¹ ≤
      ((Nat.ceil (4 / δ) + 1 : ℝ) ^ 4) ^ Fintype.card L := by
    have h := inv_anti₀ hvol_pos hvol
    rwa [← inv_pow, inv_inv] at h
  calc
    wilsonExpect (prodHaar L) β P (regionInd ε P Λ_L)
      ≤ ((prodHaar L (configBall L δ)).toReal)⁻¹ *
          Real.exp (β * (8 * δ ^ 2) * (P.card : ℝ) - β * ε ^ 2 * (Λ_L.card : ℝ)) := hsharp
    _ ≤ ((Nat.ceil (4 / δ) + 1 : ℝ) ^ 4) ^ Fintype.card L *
          Real.exp (β * (8 * δ ^ 2) * (P.card : ℝ) - β * ε ^ 2 * (Λ_L.card : ℝ)) :=
        mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le

/-- **Unconditional Discharged Single-Plaquette Large-Field Peierls Suppression:**
    specialization of `wilsonExpect_regionInd_peierls_discharged` to `{p} ⊆ P`. -/
theorem wilsonExpect_single_large_plaq_peierls_discharged [Fintype L] [DecidableEq (Plaq src dst)]
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) (ε : ℝ)
    {P : Finset (Plaq src dst)} {p : Plaq src dst} (hp : p ∈ P) :
    wilsonExpect (prodHaar L) β P (regionInd ε P {p}) ≤
      ((Nat.ceil (4 / δ) + 1 : ℝ) ^ 4) ^ Fintype.card L *
        Real.exp (β * (8 * δ ^ 2) * (P.card : ℝ) - β * ε ^ 2) := by
  have h := wilsonExpect_regionInd_peierls_discharged hβ hδ ε
    (Finset.singleton_subset_iff.mpr hp)
  simpa using h

end PlaquetteBounds

end MathIR.YM.BalabanSmallFieldHaarBallVolume

#print axioms MathIR.YM.BalabanSmallFieldHaarBallVolume.measurableSet_su2Ball
#print axioms MathIR.YM.BalabanSmallFieldHaarBallVolume.su2Haar_su2Ball_ge
#print axioms MathIR.YM.BalabanSmallFieldHaarBallVolume.su2Haar_su2Ball_pos
#print axioms MathIR.YM.BalabanSmallFieldHaarBallVolume.measurableSet_configBall
#print axioms MathIR.YM.BalabanSmallFieldHaarBallVolume.prodHaar_configBall_toReal
#print axioms MathIR.YM.BalabanSmallFieldHaarBallVolume.prodHaar_configBall_ge
#print axioms MathIR.YM.BalabanSmallFieldHaarBallVolume.prodHaar_configBall_pos
#print axioms MathIR.YM.BalabanSmallFieldHaarBallVolume.su2DistSq_plaq4_le
#print axioms MathIR.YM.BalabanSmallFieldHaarBallVolume.one_sub_halfTr_plaqHolonomy_le_of_mem_configBall
#print axioms MathIR.YM.BalabanSmallFieldHaarBallVolume.wilsonAction_ge_of_mem_configBall
#print axioms MathIR.YM.BalabanSmallFieldHaarBallVolume.wilsonZ_prodHaar_explicit_lower_bound
#print axioms MathIR.YM.BalabanSmallFieldHaarBallVolume.wilsonExpect_regionInd_peierls_discharged
#print axioms MathIR.YM.BalabanSmallFieldHaarBallVolume.wilsonExpect_single_large_plaq_peierls_discharged
