/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MathIR.LQG.BFTheoryAndPonzanoReggeBridge
import MathIR.LQG.KinematicalHilbertAndSpinNetworks

/-!
# Tier 1 Cross-Domain Bridge: `MathIR/LQG` Exact `SU(2)` Non-Abelian Commutator Suppression, 3-Valent Spin-Network Gluing & `L²` Edge-Subdivision Refinement

Snaps the exact `SU(2)` Haar representation-theoretic and kinematical `L²` machinery of
`MathIR.LQG.BFTheoryAndPonzanoReggeBridge` and `MathIR.LQG.KinematicalHilbertAndSpinNetworks`
(both built directly on `MathIR.YM`'s `SU2Mat`, `su2Haar`, `SpatialSlice`, and `sliceHaar`)
into the Yang–Mills `MathIR/YM/` namespace.

### Main Results
1. **Gate-C `SU(2) ≠ U(1)` Non-Abelian Commutator-Suppression Contrast (Zero Hypotheses):**
   - `abelian_commutator_chiJ_one` & `abelian_commutator_wilsonDefect_zero`: for ANY commuting pair
     `a, b : SU2Mat` (`a * b = b * a`, e.g., any Cartan `U(1)` torus elements),
     `chiJ 1 (a * b * a⁻¹ * b⁻¹) = 2` and the Wilson commutator defect
     `1 - halfReTr (a * b * a⁻¹ * b⁻¹) = 0`.
   - `su2Haar_commutator_halfReTr_eq_quarter` & `su2Haar_commutator_wilsonDefect_eq_three_quarters`:
     on the real non-Abelian `SU(2)` Haar probability measure `su2Haar`,
       `∫ a, ∫ b, chiJ 1 (a * b * a⁻¹ * b⁻¹) ∂su2Haar ∂su2Haar = 1 / 2` (exact **`4×` suppression**
       relative to Abelian `2`),
       `∫ a, ∫ b, halfReTr (a * b * a⁻¹ * b⁻¹) ∂su2Haar ∂su2Haar = 1 / 4`, and
       `∫ a, ∫ b, (1 - halfReTr (a * b * a⁻¹ * b⁻¹)) ∂su2Haar ∂su2Haar = 3 / 4 > 0`.
   - `gateC_su2_vs_abelian_commutator_suppression`: packages the exact `4×` Haar ratio and
     strict `3 / 4 > 0` Wilson commutator defect gap against every commuting (Abelian) pair.
2. **Exact 3-Valent Clebsch–Gordan Spin-Network Gluing (`MathIR.LQG.BFTheoryAndPonzanoRegge`):**
   - `su2Haar_triple_fund_fund_adj`: `∫ g, chiJ 1 g * chiJ 1 g * chiJ 2 g ∂su2Haar = 1`
     (`j = 1/2 ⊗ 1/2 → 1` adjoint coupling).
   - `su2Haar_triple_fund_cubed_zero`: `∫ g, chiJ 1 g * chiJ 1 g * chiJ 1 g ∂su2Haar = 0`
     (exact `ℤ₂` center parity selection rule).
   - `su2Haar_triple_adj_cubed_one`: `∫ g, chiJ 2 g * chiJ 2 g * chiJ 2 g ∂su2Haar = 1`
     (non-Abelian 3-gluon `j = 1 ⊗ 1 → 1` self-coupling, absent in Abelian `U(1)`).
   - `ym_bfFaceWeight_triple_gluing`: direct YM-namespace bridge to `bfFaceWeight_triple_gluing`
     and `chiJ_mul`.
3. **Exact `L²` Isometric Edge-Subdivision Refinement on `SpatialSlice` (`Wall 1`):**
   - `orthonormal_subdivideEdgePullback_wilsonLoopL2`: for any simple closed loop `γ` with a
     uniquely traversed edge `e₁` and any subdivided edge `e₀`, the pulled-back spin-`j`
     Wilson-loop states `fun n => subdivideEdgePullbackL2 S e₀ (wilsonLoopL2 S γ n)` form an
     **exact orthonormal family** in `Lp ℝ 2 (refinedSliceHaar S)`.
   - `lqg_ym_master_commutator_gluing_subdivision_bridge`: unified single-entry bridge packaging
     (1) Gate-C commutator suppression, (2) 3-valent Clebsch–Gordan gluing, and (3) `L²`
     isometric edge-subdivision refinement.

### `what_it_does_not_establish` (Honest Gate-C Scope Boundary)
- The exact commutator suppression `∫∫ χ_{1/2}([a, b]) = 1/2` (defect `3/4 > 0`) is proved at
  `β = 0` Haar measure for `j = 0, 1/2` (and `bfPartitionFunction_torusOneFaceSlice_one` at cutoff
  `N = 1`). It is a rigorous Gate-C non-Abelian vs. Abelian structural discriminator, and does
  **not** by itself prove weak-coupling / intermediate-coupling screening (`c_scr < 1/24` in
  `β ∈ [1.5, 15]`) or close the 4D continuum Yang–Mills mass gap.
-/

namespace MathIR.YM.SU2LQGNonAbelianCommutatorAndSubdivisionBridge

open scoped BigOperators RealInnerProductSpace
open MeasureTheory
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.LQG.BFTheoryAndPonzanoRegge

abbrev LQGClosedLoop := MathIR.LQG.KinematicalHilbertAndSpinNetworks.ClosedLoop
abbrev LQGHasUniqueEdge := MathIR.LQG.KinematicalHilbertAndSpinNetworks.HasUniqueEdge
noncomputable abbrev LQGSubdivideEdgePullbackL2 := MathIR.LQG.KinematicalHilbertAndSpinNetworks.subdivideEdgePullbackL2
noncomputable abbrev LQGWilsonLoopL2 := MathIR.LQG.KinematicalHilbertAndSpinNetworks.wilsonLoopL2
abbrev LQGKinematicHilbert := MathIR.LQG.KinematicalHilbertAndSpinNetworks.LQGKinematicHilbert

/-! ## Section 1: Gate-C `SU(2) ≠ U(1)` Non-Abelian Commutator Suppression -/

/-- For any commuting pair `a, b : SU2Mat` (e.g., any Cartan `U(1)` subgroup elements),
    the commutator is trivial: `a * b * a⁻¹ * b⁻¹ = 1`. -/
theorem commutator_eq_one_of_comm {a b : SU2Mat} (hcomm : a * b = b * a) :
    a * b * a⁻¹ * b⁻¹ = 1 := by
  rw [hcomm]; group

/-- For any commuting pair `a, b : SU2Mat` (Abelian `U(1)` benchmark),
    `chiJ 1 (a * b * a⁻¹ * b⁻¹) = 2`. -/
theorem abelian_commutator_chiJ_one {a b : SU2Mat} (hcomm : a * b = b * a) :
    chiJ 1 (a * b * a⁻¹ * b⁻¹) = 2 := by
  rw [commutator_eq_one_of_comm hcomm, chiJ_one 1]
  norm_num

/-- For any commuting pair `a, b : SU2Mat` (Abelian `U(1)` benchmark),
    the Wilson commutator action defect vanishes identically:
    `1 - halfReTr (a * b * a⁻¹ * b⁻¹) = 0`. -/
theorem abelian_commutator_wilsonDefect_zero {a b : SU2Mat} (hcomm : a * b = b * a) :
    1 - halfReTr (a * b * a⁻¹ * b⁻¹) = 0 := by
  have h2 := abelian_commutator_chiJ_one hcomm
  rw [chiJ_one_apply] at h2
  linarith

/-- **Exact `SU(2)` Haar Commutator `halfReTr` Integral:**
    `∫ a, ∫ b, halfReTr (a * b * a⁻¹ * b⁻¹) ∂su2Haar ∂su2Haar = 1 / 4`. -/
theorem su2Haar_commutator_halfReTr_eq_quarter :
    ∫ a, (∫ b, halfReTr (a * b * a⁻¹ * b⁻¹) ∂su2Haar) ∂su2Haar = 1 / 4 := by
  have h1 := su2Haar_integral_chiJ_one_commutator
  have hrew : (fun a : SU2Mat => ∫ b, chiJ 1 (a * b * a⁻¹ * b⁻¹) ∂su2Haar) =
      fun a : SU2Mat => 2 * ∫ b, halfReTr (a * b * a⁻¹ * b⁻¹) ∂su2Haar := by
    funext a
    simp_rw [chiJ_one_apply]
    exact integral_const_mul 2 (fun b => halfReTr (a * b * a⁻¹ * b⁻¹))
  rw [hrew, integral_const_mul] at h1
  linarith

/-- **Exact `SU(2)` Haar Non-Abelian Wilson Commutator Defect (`3 / 4 > 0`):**
    `∫ a, ∫ b, (1 - halfReTr (a * b * a⁻¹ * b⁻¹)) ∂su2Haar ∂su2Haar = 3 / 4`. -/
theorem su2Haar_commutator_wilsonDefect_eq_three_quarters :
    ∫ a, (∫ b, (1 - halfReTr (a * b * a⁻¹ * b⁻¹)) ∂su2Haar) ∂su2Haar = 3 / 4 := by
  have hinner : ∀ a : SU2Mat,
      ∫ b, (1 - halfReTr (a * b * a⁻¹ * b⁻¹)) ∂su2Haar = 1 - (halfReTr a) ^ 2 := by
    intro a
    have hcont : Continuous (fun b : SU2Mat => halfReTr (a * b * a⁻¹ * b⁻¹)) :=
      continuous_halfReTr.comp
        (((continuous_const.mul continuous_id).mul continuous_const).mul continuous_inv)
    have hint : Integrable (fun b : SU2Mat => halfReTr (a * b * a⁻¹ * b⁻¹)) su2Haar :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, one_smul,
      su2Haar_integral_halfReTr_commutator_inner]
  simp_rw [hinner]
  have hint_sq : Integrable (fun a : SU2Mat => (halfReTr a) ^ 2) su2Haar :=
    (continuous_halfReTr.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsq_int : ∫ a, (halfReTr a) ^ 2 ∂su2Haar = 1 / 4 := by
    have h := su2Haar_commutator_halfReTr_eq_quarter
    simp_rw [su2Haar_integral_halfReTr_commutator_inner] at h
    exact h
  rw [integral_sub (integrable_const 1) hint_sq, integral_const, probReal_univ, one_smul, hsq_int]
  norm_num

/-- **Gate-C `SU(2) ≠ U(1)` Non-Abelian Commutator-Suppression Contrast Theorem:**
    Packages the exact `4×` Haar character suppression (`1 / 2` on `SU(2)` vs `2` for every
    commuting/Abelian pair) and strict `3 / 4 > 0` Wilson commutator defect (vs `0` for every
    commuting/Abelian pair). -/
theorem gateC_su2_vs_abelian_commutator_suppression :
    (∫ a, (∫ b, chiJ 1 (a * b * a⁻¹ * b⁻¹) ∂su2Haar) ∂su2Haar = 1 / 2) ∧
    (∫ a, (∫ b, (1 - halfReTr (a * b * a⁻¹ * b⁻¹)) ∂su2Haar) ∂su2Haar = 3 / 4) ∧
    (∀ a b : SU2Mat, a * b = b * a →
      chiJ 1 (a * b * a⁻¹ * b⁻¹) = 2 ∧
      (∫ x, (∫ y, chiJ 1 (x * y * x⁻¹ * y⁻¹) ∂su2Haar) ∂su2Haar) * 4 =
        chiJ 1 (a * b * a⁻¹ * b⁻¹) ∧
      1 - halfReTr (a * b * a⁻¹ * b⁻¹) = 0) := by
  refine ⟨su2Haar_integral_chiJ_one_commutator,
    su2Haar_commutator_wilsonDefect_eq_three_quarters, fun a b hcomm => ?_⟩
  refine ⟨abelian_commutator_chiJ_one hcomm, ?_, abelian_commutator_wilsonDefect_zero hcomm⟩
  rw [su2Haar_integral_chiJ_one_commutator, abelian_commutator_chiJ_one hcomm]
  norm_num

/-! ## Section 2: Exact 3-Valent Clebsch–Gordan Spin-Network Gluing -/

/-- Exact fundamental–fundamental–adjoint (`j = 1/2 ⊗ 1/2 → 1`) Haar intertwiner integral `= 1`. -/
theorem su2Haar_triple_fund_fund_adj :
    ∫ g, chiJ 1 g * chiJ 1 g * chiJ 2 g ∂su2Haar = 1 := by
  rw [su2Haar_integral_triple_character]
  have hadm : SpinAdmissible 1 1 2 := ⟨by omega, by omega, by omega, ⟨2, by omega⟩⟩
  simp [hadm]

/-- Exact `ℤ₂` center parity selection rule: three fundamental links cannot glue (`= 0`). -/
theorem su2Haar_triple_fund_cubed_zero :
    ∫ g, chiJ 1 g * chiJ 1 g * chiJ 1 g ∂su2Haar = 0 := by
  rw [su2Haar_integral_triple_character]
  have hnot : ¬ SpinAdmissible 1 1 1 := by
    rintro ⟨_, _, _, ⟨k, hk⟩⟩
    omega
  simp [hnot]

/-- Exact non-Abelian 3-gluon adjoint vertex (`j = 1 ⊗ 1 → 1`) Haar intertwiner integral `= 1`. -/
theorem su2Haar_triple_adj_cubed_one :
    ∫ g, chiJ 2 g * chiJ 2 g * chiJ 2 g ∂su2Haar = 1 := by
  rw [su2Haar_integral_triple_character]
  have hadm : SpinAdmissible 2 2 2 := ⟨by omega, by omega, by omega, ⟨3, by omega⟩⟩
  simp [hadm]

/-- Direct YM-namespace packaging of Clebsch–Gordan product (`chiJ_mul`), triple intertwiner
    dimension (`su2Haar_integral_triple_character`), and 3-valent BF face gluing
    (`bfFaceWeight_triple_gluing`). -/
theorem ym_clebschGordan_and_bfFaceWeight_triple_gluing (t₁ t₂ t₃ : ℝ) (N : ℕ) :
    (∀ n₁ n₂ g, chiJ n₁ g * chiJ n₂ g =
      ∑ k ∈ Finset.range (min n₁ n₂ + 1), chiJ (n₁ + n₂ - 2 * k) g) ∧
    (∀ n₁ n₂ n₃, ∫ g, chiJ n₁ g * chiJ n₂ g * chiJ n₃ g ∂su2Haar =
      if SpinAdmissible n₁ n₂ n₃ then 1 else 0) ∧
    (∫ g, bfFaceWeight t₁ N g * bfFaceWeight t₂ N g * bfFaceWeight t₃ N g ∂su2Haar =
      ∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1), ∑ n₃ ∈ Finset.range (N + 1),
        if SpinAdmissible n₁ n₂ n₃ then
          ((n₁ : ℝ) + 1) * ((n₂ : ℝ) + 1) * ((n₃ : ℝ) + 1) *
            Real.exp (-(t₁ * su2Casimir n₁ + t₂ * su2Casimir n₂ + t₃ * su2Casimir n₃))
        else 0) :=
  ⟨chiJ_mul, su2Haar_integral_triple_character, bfFaceWeight_triple_gluing t₁ t₂ t₃ N⟩

/-! ## Section 3: Exact `L²` Isometric Edge-Subdivision Refinement on `SpatialSlice` -/

/-- **Isometric Preservation of Orthonormal Wilson-Loop States Under Edge Subdivision:**
    For any finite oriented cell complex `S : SpatialSlice`, any simple closed loop `γ` with a
    uniquely traversed edge `e₁`, and any subdivided edge `e₀`, the pulled-back spin-`j`
    Wilson-loop family `{subdivideEdgePullbackL2 S e₀ (wilsonLoopL2 S γ n)}_{n : ℕ}` is
    **strictly orthonormal** in `Lp ℝ 2 (refinedSliceHaar S)`. -/
theorem orthonormal_subdivideEdgePullback_wilsonLoopL2 (S : SpatialSlice)
    (e₀ : S.Edge) (γ : LQGClosedLoop S) {e₁ : S.Edge} (huniq : LQGHasUniqueEdge S γ e₁) :
    Orthonormal ℝ (fun n : ℕ => LQGSubdivideEdgePullbackL2 S e₀ (LQGWilsonLoopL2 S γ n)) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [MathIR.LQG.KinematicalHilbertAndSpinNetworks.subdivideEdgePullbackL2_inner]
  exact MathIR.LQG.KinematicalHilbertAndSpinNetworks.wilsonLoopL2_inner_of_hasUniqueEdge S γ huniq m n

/-- **Master Tier-1 `LQG → YM` Bridge (`lqg_ym_master_commutator_gluing_subdivision_bridge`):**
    Single entry-point theorem simultaneously delivering:
    1. Exact Gate-C `SU(2) ≠ U(1)` `4×` commutator suppression (`1/2` vs `2`) and `3/4 > 0` defect,
    2. Exact 3-valent Clebsch–Gordan selection rules (`1⊗1→2 = 1`, `1⊗1→1 = 0`, `2⊗2→2 = 1`) and
       `bfFaceWeight_triple_gluing`,
    3. Exact `L²` isometric edge-subdivision refinement preserving norms, inner products, and
       orthonormality of all spin-`j` Wilson-loop states on `SpatialSlice`. -/
theorem lqg_ym_master_commutator_gluing_subdivision_bridge
    (S : SpatialSlice) (e₀ : S.Edge) (γ : LQGClosedLoop S) {e₁ : S.Edge}
    (huniq : LQGHasUniqueEdge S γ e₁) (t₁ t₂ t₃ : ℝ) (N : ℕ) :
    (∫ a, (∫ b, chiJ 1 (a * b * a⁻¹ * b⁻¹) ∂su2Haar) ∂su2Haar = 1 / 2) ∧
    (∫ a, (∫ b, (1 - halfReTr (a * b * a⁻¹ * b⁻¹)) ∂su2Haar) ∂su2Haar = 3 / 4) ∧
    (∫ g, chiJ 1 g * chiJ 1 g * chiJ 2 g ∂su2Haar = 1) ∧
    (∫ g, chiJ 1 g * chiJ 1 g * chiJ 1 g ∂su2Haar = 0) ∧
    (∫ g, chiJ 2 g * chiJ 2 g * chiJ 2 g ∂su2Haar = 1) ∧
    (∫ g, bfFaceWeight t₁ N g * bfFaceWeight t₂ N g * bfFaceWeight t₃ N g ∂su2Haar =
      ∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1), ∑ n₃ ∈ Finset.range (N + 1),
        if SpinAdmissible n₁ n₂ n₃ then
          ((n₁ : ℝ) + 1) * ((n₂ : ℝ) + 1) * ((n₃ : ℝ) + 1) *
            Real.exp (-(t₁ * su2Casimir n₁ + t₂ * su2Casimir n₂ + t₃ * su2Casimir n₃))
        else 0) ∧
    Orthonormal ℝ (fun n : ℕ => LQGSubdivideEdgePullbackL2 S e₀ (LQGWilsonLoopL2 S γ n)) ∧
    (∀ f g : LQGKinematicHilbert S,
      ⟪LQGSubdivideEdgePullbackL2 S e₀ f, LQGSubdivideEdgePullbackL2 S e₀ g⟫ = ⟪f, g⟫) :=
  ⟨su2Haar_integral_chiJ_one_commutator,
   su2Haar_commutator_wilsonDefect_eq_three_quarters,
   su2Haar_triple_fund_fund_adj,
   su2Haar_triple_fund_cubed_zero,
   su2Haar_triple_adj_cubed_one,
   bfFaceWeight_triple_gluing t₁ t₂ t₃ N,
   orthonormal_subdivideEdgePullback_wilsonLoopL2 S e₀ γ huniq,
   MathIR.LQG.KinematicalHilbertAndSpinNetworks.subdivideEdgePullbackL2_inner S e₀⟩

#print axioms MathIR.YM.SU2LQGNonAbelianCommutatorAndSubdivisionBridge.gateC_su2_vs_abelian_commutator_suppression
#print axioms MathIR.YM.SU2LQGNonAbelianCommutatorAndSubdivisionBridge.ym_clebschGordan_and_bfFaceWeight_triple_gluing
#print axioms MathIR.YM.SU2LQGNonAbelianCommutatorAndSubdivisionBridge.orthonormal_subdivideEdgePullback_wilsonLoopL2
#print axioms MathIR.YM.SU2LQGNonAbelianCommutatorAndSubdivisionBridge.lqg_ym_master_commutator_gluing_subdivision_bridge

end MathIR.YM.SU2LQGNonAbelianCommutatorAndSubdivisionBridge
