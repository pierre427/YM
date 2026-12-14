/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2VsU1StringTensionSeparationBridge

/-!
# Wave 16 (Wall 2): Exact Exponential `A`-Plaquette `SU(2)` vs `U(1)` Wilson-Loop Area-Law Ratio Suppression

Builds directly on Wave 12's `MathIR.YM.SU2VsU1StringTensionSeparationBridge` to prove **100%
unconditional** exact `A`-plaquette Wilson-loop ratio identities, certified exponential suppression
envelopes at `β = 3, 4, 6`, asymptotic decay to `0` as `A → ∞`, and explicit finite-area `< 1/1000`
collapse thresholds comparing non-Abelian `SU(2)` (`S³`) against Abelian `U(1)` (`S¹`).

## What this module establishes (100% Unconditional, Zero Abstract Hypotheses)

1. **Exact `A`-Plaquette Wilson-Loop Ratio Identity & Monotonicity (Section 1):**
   - `wilsonLoopAreaRatio_eq_exp`: for every `β > 0` and area `A : ℕ`:
       `W_{SU(2)}(A, β) / W_{U(1)}(A, β) = Real.exp (-(σ_{SU(2)}(β) - σ_{U(1)}(β)) * (A : ℝ))`.
   - `wilsonLoopAreaRatio_pos`: `0 < W_{SU(2)}(A, β) / W_{U(1)}(A, β)` for all `β > 0`, `A : ℕ`.
   - `wilsonLoopAreaRatio_strictAnti`: whenever `σ_{U(1)}(β) < σ_{SU(2)}(β)`, the ratio is
     strictly decreasing in the area `A : ℕ`.
   - `wilsonLoopAreaRatio_tendsto_zero`: whenever `0 < σ_{SU(2)}(β) - σ_{U(1)}(β)`,
     `Tendsto (fun A : ℕ => W_{SU(2)}(A, β) / W_{U(1)}(A, β)) atTop (𝓝 0)`.

2. **Certified Exponential Area-Law Suppression at `β = 3, 4, 6` (Section 2):**
   - Exact certified string-tension margins directly from Wave 12's enclosures:
     - `β = 3`: `353 / 1000 < σ_{SU(2)}(3) - σ_{U(1)}(3)` ⇒
       `W_{SU(2)}(A, 3) / W_{U(1)}(A, 3) ≤ Real.exp (-(353 / 1000) * A)`
     - `β = 4`: `271 / 1000 < σ_{SU(2)}(4) - σ_{U(1)}(4)` ⇒
       `W_{SU(2)}(A, 4) / W_{U(1)}(A, 4) ≤ Real.exp (-(271 / 1000) * A)`
     - `β = 6`: `178 / 1000 < σ_{SU(2)}(6) - σ_{U(1)}(6)` ⇒
       `W_{SU(2)}(A, 6) / W_{U(1)}(A, 6) ≤ Real.exp (-(178 / 1000) * A)`
   - `wilsonLoopAreaRatio_tendsto_zero_z3_z4_z6`: `Tendsto ... atTop (𝓝 0)` for all `β ∈ {3, 4, 6}`.

3. **Explicit Finite-Area Collapse Milestones `< 1 / 1000` (Section 3):**
   - `wilsonLoopAreaRatio_lt_one_div_thousand_z3`: for all `A ≥ 20`, `W_{SU(2)}(A, 3) / W_{U(1)}(A, 3) < 1 / 1000`.
   - `wilsonLoopAreaRatio_lt_one_div_thousand_z4`: for all `A ≥ 26`, `W_{SU(2)}(A, 4) / W_{U(1)}(A, 4) < 1 / 1000`.
   - `wilsonLoopAreaRatio_lt_one_div_thousand_z6`: for all `A ≥ 40`, `W_{SU(2)}(A, 6) / W_{U(1)}(A, 6) < 1 / 1000`.
   - `unconditional_su2_vs_u1_multiplaq_area_ratio_master`: unified zero-hypothesis master package.

## `what_it_does_not_establish` (Gate-C Honesty)

- This module uses the exact 2D axial-gauge plaquette factorization `W_G(A, β) = (u_G(β))^A`
  proved in `SU2VsU1StringTensionSeparationBridge` on the exact `S³` (`SU(2)`) and `S¹` (`U(1)`)
  single-plaquette heat-bath measures.
- It does **NOT** establish 4D `SU(2)` area-law vs 4D `U(1)` perimeter-law separation across the
  intermediate-coupling canyon `β ∈ [1.5, 15]`, nor does it prove the 4D continuum Yang–Mills mass gap.
-/

namespace MathIR.YM.SU2VsU1MultiPlaquetteAreaLawRatioBridge

open Filter Topology
open MathIR.YM.SU2ContinuousS3BesselPutinarHawkinsSimonBridge
open MathIR.YM.SU2ContinuousS3SusceptibilityAndStiffnessBridge
open MathIR.YM.SU2VsU1ContinuousSingleLinkVarianceSeparationBridge
open MathIR.YM.SU2VsU1StringTensionSeparationBridge

/-! ## Section 1. Exact `A`-Plaquette Wilson-Loop Ratio Identity & Monotonicity -/

/-- Exact 2D `SU(2)` rectangular Wilson loop of plaquette area `A` at coupling `β`. -/
noncomputable def su2WilsonLoop2D (β : ℝ) (A : ℕ) : ℝ :=
  (s3HeatBathMean β) ^ A

/-- Exact 2D `U(1)` rectangular Wilson loop of plaquette area `A` at coupling `β`. -/
noncomputable def u1WilsonLoop2D (β : ℝ) (A : ℕ) : ℝ :=
  (s1HeatBathMean β) ^ A

/-- Ratio `W_{SU(2)}(A, β) / W_{U(1)}(A, β)` of 2D rectangular Wilson loops of area `A`. -/
noncomputable def wilsonLoopAreaRatio (β : ℝ) (A : ℕ) : ℝ :=
  su2WilsonLoop2D β A / u1WilsonLoop2D β A

/-- String-tension excess `Δσ(β) = σ_{SU(2)}(β) - σ_{U(1)}(β)`. -/
noncomputable def stringTensionGap (β : ℝ) : ℝ :=
  su2StringTension β - u1StringTension β

/-- **Exact `A`-Plaquette Wilson-Loop Ratio Identity:**
    For every `β > 0` and every area `A : ℕ`:
      **`W_{SU(2)}(A, β) / W_{U(1)}(A, β) = Real.exp (-(σ_{SU(2)}(β) - σ_{U(1)}(β)) * (A : ℝ))`**. -/
theorem wilsonLoopAreaRatio_eq_exp {β : ℝ} (hβ : 0 < β) (A : ℕ) :
    wilsonLoopAreaRatio β A = Real.exp (-stringTensionGap β * (A : ℝ)) := by
  unfold wilsonLoopAreaRatio su2WilsonLoop2D u1WilsonLoop2D stringTensionGap
  rw [su2_wilson_area_law hβ A, u1_wilson_area_law hβ A, ← Real.exp_sub]
  congr 1
  ring

/-- The Wilson-loop ratio `W_{SU(2)}(A, β) / W_{U(1)}(A, β)` is strictly positive for all `β > 0`. -/
theorem wilsonLoopAreaRatio_pos {β : ℝ} (hβ : 0 < β) (A : ℕ) :
    0 < wilsonLoopAreaRatio β A := by
  rw [wilsonLoopAreaRatio_eq_exp hβ A]
  exact Real.exp_pos _

/-- Whenever `σ_{U(1)}(β) < σ_{SU(2)}(β)`, the Wilson-loop ratio `A ↦ W_{SU(2)}(A, β) / W_{U(1)}(A, β)`
    is strictly decreasing in the area `A : ℕ`. -/
theorem wilsonLoopAreaRatio_strictAnti {β : ℝ} (hβ : 0 < β)
    (hgap : u1StringTension β < su2StringTension β) :
    StrictAnti (wilsonLoopAreaRatio β) := by
  intro A₁ A₂ hA
  rw [wilsonLoopAreaRatio_eq_exp hβ A₁, wilsonLoopAreaRatio_eq_exp hβ A₂]
  apply Real.exp_lt_exp.mpr
  have hpos : 0 < stringTensionGap β := sub_pos.mpr hgap
  have hcast : (A₁ : ℝ) < (A₂ : ℝ) := Nat.cast_lt.mpr hA
  nlinarith

/-- Any lower bound `c ≤ σ_{SU(2)}(β) - σ_{U(1)}(β)` yields the exponential area-law suppression
    envelope `W_{SU(2)}(A, β) / W_{U(1)}(A, β) ≤ Real.exp (-c * A)` for every `A : ℕ`. -/
theorem wilsonLoopAreaRatio_le_exp_of_gap_ge {β c : ℝ} (hβ : 0 < β)
    (hc : c ≤ stringTensionGap β) (A : ℕ) :
    wilsonLoopAreaRatio β A ≤ Real.exp (-c * (A : ℝ)) := by
  rw [wilsonLoopAreaRatio_eq_exp hβ A]
  apply Real.exp_le_exp.mpr
  have hA : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
  nlinarith

/-- Whenever `0 < σ_{SU(2)}(β) - σ_{U(1)}(β)`, the Wilson-loop area ratio vanishes exponentially
    as `A → ∞`: `Tendsto (wilsonLoopAreaRatio β) atTop (𝓝 0)`. -/
theorem wilsonLoopAreaRatio_tendsto_zero {β : ℝ} (hβ : 0 < β)
    (hgap : 0 < stringTensionGap β) :
    Tendsto (wilsonLoopAreaRatio β) atTop (𝓝 0) := by
  have heq : wilsonLoopAreaRatio β = fun A : ℕ => Real.exp (-stringTensionGap β * (A : ℝ)) :=
    funext (wilsonLoopAreaRatio_eq_exp hβ)
  rw [heq]
  have hlin : Tendsto (fun A : ℕ => -stringTensionGap β * (A : ℝ)) atTop atBot := by
    have hnat : Tendsto (fun A : ℕ => (A : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hneg : Tendsto (fun x : ℝ => (-stringTensionGap β) * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    exact hneg.comp hnat
  exact Real.tendsto_exp_atBot.comp hlin

/-! ## Section 2. Certified Exponential Area-Law Suppression at `β = 3, 4, 6` -/

/-- Certified string-tension gap at `β = 3`: `353 / 1000 < σ_{SU(2)}(3) - σ_{U(1)}(3)`. -/
theorem stringTensionGap_gt_z3 : (353 / 1000 : ℝ) < stringTensionGap 3 := by
  unfold stringTensionGap
  have h := su2_vs_u1_stringTension_separation_z3
  linarith [h.1, h.2.1]

/-- Certified string-tension gap at `β = 4`: `271 / 1000 < σ_{SU(2)}(4) - σ_{U(1)}(4)`. -/
theorem stringTensionGap_gt_z4 : (271 / 1000 : ℝ) < stringTensionGap 4 := by
  unfold stringTensionGap
  have h := su2_vs_u1_stringTension_separation_z4
  linarith [h.1, h.2.1]

/-- Certified string-tension gap at `β = 6`: `178 / 1000 < σ_{SU(2)}(6) - σ_{U(1)}(6)`. -/
theorem stringTensionGap_gt_z6 : (178 / 1000 : ℝ) < stringTensionGap 6 := by
  unfold stringTensionGap
  have h := su2_vs_u1_stringTension_separation_z6
  linarith [h.1, h.2.1]

/-- Certified exponential area-law suppression at `β = 3` for every area `A : ℕ`. -/
theorem wilsonLoopAreaRatio_le_exp_z3 (A : ℕ) :
    wilsonLoopAreaRatio 3 A ≤ Real.exp (-(353 / 1000 : ℝ) * (A : ℝ)) :=
  wilsonLoopAreaRatio_le_exp_of_gap_ge (by norm_num) stringTensionGap_gt_z3.le A

/-- Certified exponential area-law suppression at `β = 4` for every area `A : ℕ`. -/
theorem wilsonLoopAreaRatio_le_exp_z4 (A : ℕ) :
    wilsonLoopAreaRatio 4 A ≤ Real.exp (-(271 / 1000 : ℝ) * (A : ℝ)) :=
  wilsonLoopAreaRatio_le_exp_of_gap_ge (by norm_num) stringTensionGap_gt_z4.le A

/-- Certified exponential area-law suppression at `β = 6` for every area `A : ℕ`. -/
theorem wilsonLoopAreaRatio_le_exp_z6 (A : ℕ) :
    wilsonLoopAreaRatio 6 A ≤ Real.exp (-(178 / 1000 : ℝ) * (A : ℝ)) :=
  wilsonLoopAreaRatio_le_exp_of_gap_ge (by norm_num) stringTensionGap_gt_z6.le A

/-- Asymptotic collapse to `0` as `A → ∞` at all three intermediate couplings `β = 3, 4, 6`. -/
theorem wilsonLoopAreaRatio_tendsto_zero_z3_z4_z6 :
    Tendsto (wilsonLoopAreaRatio 3) atTop (𝓝 0) ∧
    Tendsto (wilsonLoopAreaRatio 4) atTop (𝓝 0) ∧
    Tendsto (wilsonLoopAreaRatio 6) atTop (𝓝 0) :=
  ⟨wilsonLoopAreaRatio_tendsto_zero (by norm_num) (lt_trans (by norm_num) stringTensionGap_gt_z3),
   wilsonLoopAreaRatio_tendsto_zero (by norm_num) (lt_trans (by norm_num) stringTensionGap_gt_z4),
   wilsonLoopAreaRatio_tendsto_zero (by norm_num) (lt_trans (by norm_num) stringTensionGap_gt_z6)⟩

/-! ## Section 3. Explicit Finite-Area Collapse Milestones (`< 1 / 1000`) & Master Package -/

/-- Certified elementary bound `Real.exp (-7) < 1 / 1000` (since `e > 2.718 ⇒ e^7 > 1000`). -/
theorem exp_neg_seven_lt_one_div_thousand :
    Real.exp (-7 : ℝ) < (1 / 1000 : ℝ) := by
  have he : (2718 / 1000 : ℝ) < Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    linarith
  have hpow : (1000 : ℝ) < Real.exp 7 := by
    have h1 : (1000 : ℝ) < (2718 / 1000 : ℝ) ^ (7 : ℕ) := by norm_num
    have h2 : (2718 / 1000 : ℝ) ^ (7 : ℕ) < (Real.exp 1) ^ (7 : ℕ) :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    have h3 : (Real.exp 1) ^ (7 : ℕ) = Real.exp 7 := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith
  rw [Real.exp_neg, inv_eq_one_div]
  exact div_lt_div_of_pos_left (by norm_num) (by norm_num) hpow

/-- **Finite-Area Collapse Milestone at `β = 3`:**
    For every area `A ≥ 20`, `W_{SU(2)}(A, 3) / W_{U(1)}(A, 3) < 1 / 1000`. -/
theorem wilsonLoopAreaRatio_lt_one_div_thousand_z3 {A : ℕ} (hA : 20 ≤ A) :
    wilsonLoopAreaRatio 3 A < (1 / 1000 : ℝ) := by
  have hA' : (20 : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr hA
  have h1 := wilsonLoopAreaRatio_le_exp_z3 A
  have h2 : Real.exp (-(353 / 1000 : ℝ) * (A : ℝ)) ≤ Real.exp (-7 : ℝ) :=
    Real.exp_le_exp.mpr (by linarith)
  exact lt_of_le_of_lt (h1.trans h2) exp_neg_seven_lt_one_div_thousand

/-- **Finite-Area Collapse Milestone at `β = 4`:**
    For every area `A ≥ 26`, `W_{SU(2)}(A, 4) / W_{U(1)}(A, 4) < 1 / 1000`. -/
theorem wilsonLoopAreaRatio_lt_one_div_thousand_z4 {A : ℕ} (hA : 26 ≤ A) :
    wilsonLoopAreaRatio 4 A < (1 / 1000 : ℝ) := by
  have hA' : (26 : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr hA
  have h1 := wilsonLoopAreaRatio_le_exp_z4 A
  have h2 : Real.exp (-(271 / 1000 : ℝ) * (A : ℝ)) ≤ Real.exp (-7 : ℝ) :=
    Real.exp_le_exp.mpr (by linarith)
  exact lt_of_le_of_lt (h1.trans h2) exp_neg_seven_lt_one_div_thousand

/-- **Finite-Area Collapse Milestone at `β = 6`:**
    For every area `A ≥ 40`, `W_{SU(2)}(A, 6) / W_{U(1)}(A, 6) < 1 / 1000`. -/
theorem wilsonLoopAreaRatio_lt_one_div_thousand_z6 {A : ℕ} (hA : 40 ≤ A) :
    wilsonLoopAreaRatio 6 A < (1 / 1000 : ℝ) := by
  have hA' : (40 : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr hA
  have h1 := wilsonLoopAreaRatio_le_exp_z6 A
  have h2 : Real.exp (-(178 / 1000 : ℝ) * (A : ℝ)) ≤ Real.exp (-7 : ℝ) :=
    Real.exp_le_exp.mpr (by linarith)
  exact lt_of_le_of_lt (h1.trans h2) exp_neg_seven_lt_one_div_thousand

/-- **UNCONDITIONAL MASTER THEOREM — Exponential `A`-Plaquette `SU(2)` vs `U(1)` Area-Law Ratio Collapse:**
    Packages with **ZERO abstract hypotheses**:
    1. Certified exponential area-law suppression for all `A : ℕ` at `β = 3, 4, 6`,
    2. Asymptotic vanishing `Tendsto (wilsonLoopAreaRatio β) atTop (𝓝 0)` at `β = 3, 4, 6`, and
    3. Concrete `< 1 / 1000` collapse thresholds (`A ≥ 20` at `β = 3`, `A ≥ 26` at `β = 4`, `A ≥ 40` at `β = 6`)! -/
theorem unconditional_su2_vs_u1_multiplaq_area_ratio_master :
    (∀ A : ℕ,
      wilsonLoopAreaRatio 3 A ≤ Real.exp (-(353 / 1000 : ℝ) * (A : ℝ)) ∧
      wilsonLoopAreaRatio 4 A ≤ Real.exp (-(271 / 1000 : ℝ) * (A : ℝ)) ∧
      wilsonLoopAreaRatio 6 A ≤ Real.exp (-(178 / 1000 : ℝ) * (A : ℝ))) ∧
    (Tendsto (wilsonLoopAreaRatio 3) atTop (𝓝 0) ∧
      Tendsto (wilsonLoopAreaRatio 4) atTop (𝓝 0) ∧
      Tendsto (wilsonLoopAreaRatio 6) atTop (𝓝 0)) ∧
    ((∀ A : ℕ, 20 ≤ A → wilsonLoopAreaRatio 3 A < (1 / 1000 : ℝ)) ∧
      (∀ A : ℕ, 26 ≤ A → wilsonLoopAreaRatio 4 A < (1 / 1000 : ℝ)) ∧
      (∀ A : ℕ, 40 ≤ A → wilsonLoopAreaRatio 6 A < (1 / 1000 : ℝ))) :=
  ⟨fun A => ⟨wilsonLoopAreaRatio_le_exp_z3 A,
             wilsonLoopAreaRatio_le_exp_z4 A,
             wilsonLoopAreaRatio_le_exp_z6 A⟩,
   wilsonLoopAreaRatio_tendsto_zero_z3_z4_z6,
   ⟨fun _ hA => wilsonLoopAreaRatio_lt_one_div_thousand_z3 hA,
    fun _ hA => wilsonLoopAreaRatio_lt_one_div_thousand_z4 hA,
    fun _ hA => wilsonLoopAreaRatio_lt_one_div_thousand_z6 hA⟩⟩

#print axioms wilsonLoopAreaRatio_eq_exp
#print axioms wilsonLoopAreaRatio_pos
#print axioms wilsonLoopAreaRatio_strictAnti
#print axioms wilsonLoopAreaRatio_le_exp_of_gap_ge
#print axioms wilsonLoopAreaRatio_tendsto_zero
#print axioms stringTensionGap_gt_z3
#print axioms stringTensionGap_gt_z4
#print axioms stringTensionGap_gt_z6
#print axioms wilsonLoopAreaRatio_le_exp_z3
#print axioms wilsonLoopAreaRatio_le_exp_z4
#print axioms wilsonLoopAreaRatio_le_exp_z6
#print axioms wilsonLoopAreaRatio_tendsto_zero_z3_z4_z6
#print axioms exp_neg_seven_lt_one_div_thousand
#print axioms wilsonLoopAreaRatio_lt_one_div_thousand_z3
#print axioms wilsonLoopAreaRatio_lt_one_div_thousand_z4
#print axioms wilsonLoopAreaRatio_lt_one_div_thousand_z6
#print axioms unconditional_su2_vs_u1_multiplaq_area_ratio_master

end MathIR.YM.SU2VsU1MultiPlaquetteAreaLawRatioBridge
