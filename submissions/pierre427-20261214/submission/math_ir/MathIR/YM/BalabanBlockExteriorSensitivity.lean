/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.YM.BalabanStage12Bootstrap
import MathIR.YM.AnisotropicUniformGapAndBlockMixingBridge
import MathIR.YM.CanonicalSU2WilsonTrunkBridge
import MathIR.YM.SU2GaugeCovariantRGBlocking

/-! # Oscillation bound for the exact one-block Wilson expectation -/

set_option autoImplicit false

open scoped BigOperators ENNReal
open MeasureTheory

namespace MathIR.YM.BalabanBlockExteriorSensitivity

open MathIR.YM.AnisotropicUniformGapAndBlockMixing
open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage4Regularity
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage7
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage9
open MathIR.YM.BalabanStage10
open MathIR.YM.BalabanStage11
open MathIR.YM.BalabanStage12
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap
open MathIR.YM.CanonicalSU2WilsonTrunkBridge
open MathIR.YM.SU2GaugeCovariantRG

variable {d s N : ℕ} [NeZero s] [NeZero N]

/-- The exact block specification is the product-Haar tilt by the local Wilson action. -/
theorem specKV_eq_tiltedMeasure (β : ℝ) (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (q : Block d N) (e : EL d s N q → SU2) :
    specKV β v q e = tiltedMeasure (prodHaar (BL d s N q))
      (fun a => -(β * Tloc q (mergeV v q a e))) := by
  let h := fun a : BL d s N q → SU2 => -(β * Tloc q (mergeV v q a e))
  have hm : Measurable h :=
    (((continuous_Tloc q).measurable.comp (measurable_mergeV_left v q e)).const_mul β).neg
  have hi (a : BL d s N q → SU2) : h a ≤ 0 :=
    neg_nonpos.mpr (mul_nonneg hβ (Tloc_nonneg q _))
  have hInt := integrable_exp_of_bounded (prodHaar (BL d s N q)) hm hi
  have hZ : ENNReal.ofReal (tiltedZ (prodHaar (BL d s N q)) h) =
      ∫⁻ a, ENNReal.ofReal (Real.exp (h a)) ∂prodHaar (BL d s N q) :=
    ofReal_integral_eq_lintegral_ofReal hInt
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
  change specKV β v q e = tiltedMeasure (prodHaar (BL d s N q)) h
  rw [specKV_eq_Tloc, tiltedMeasure, hZ]

/-- The variation of a bounded one-block test is controlled by the
oscillation in the filling of the exterior-induced local action change. -/
theorem abs_integral_specKV_sub_le_of_local_action_osc (β : ℝ) (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (q : Block d N) (e e' : EL d s N q → SU2)
    (f : (BL d s N q → SU2) → ℝ) (hf : Measurable f) (lo hi D : ℝ)
    (hlo : ∀ a, lo ≤ f a) (hhi : ∀ a, f a ≤ hi)
    (hOsc : ∀ a b : BL d s N q → SU2,
      |(Tloc q (mergeV v q a e) - Tloc q (mergeV v q a e')) -
        (Tloc q (mergeV v q b e) - Tloc q (mergeV v q b e'))| ≤ D) :
    |(∫ a, f a ∂specKV β v q e) - (∫ a, f a ∂specKV β v q e')| ≤
      (1 / 4 : ℝ) * (β * D) * (hi - lo) := by
  let h := fun e : EL d s N q → SU2 => fun a : BL d s N q → SU2 =>
    -(β * Tloc q (mergeV v q a e))
  have hm (x : EL d s N q → SU2) : Measurable (h x) :=
    (((continuous_Tloc q).measurable.comp (measurable_mergeV_left v q x)).const_mul β).neg
  have hLower (x : EL d s N q → SU2) (a : BL d s N q → SU2) : -(β * wdMax d s N) ≤ h x a :=
    neg_le_neg (mul_le_mul_of_nonneg_left (Tloc_le_wdMax q _) hβ)
  have hUpper (x : EL d s N q → SU2) (a : BL d s N q → SU2) : h x a ≤ 0 :=
    neg_nonpos.mpr (mul_nonneg hβ (Tloc_nonneg q _))
  have hp (a b : BL d s N q → SU2) :
      |(h e a - h e' a) - (h e b - h e' b)| ≤ β * D := by
    have heq : (h e a - h e' a) - (h e b - h e' b) =
        -β * ((Tloc q (mergeV v q a e) - Tloc q (mergeV v q a e')) -
          (Tloc q (mergeV v q b e) - Tloc q (mergeV v q b e'))) := by
      dsimp [h]
      ring
    rw [heq, abs_mul, abs_neg, abs_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left (hOsc a b) hβ
  have hMean (x : EL d s N q → SU2) : (∫ a, f a ∂specKV β v q x) =
      tiltedExpect (prodHaar (BL d s N q)) (h x) f := by
    rw [specKV_eq_tiltedMeasure β hβ v q x]
    exact integral_tiltedMeasure_eq _ (hm x) (hLower x) (hUpper x) f
  rw [hMean e, hMean e']
  exact tiltedExpect_diff_le_quarter_osc_of_pair_bound _ (hm e) (hm e') (hLower e')
    (hUpper e') hp hf hlo hhi

/-- The unit-quaternion representation preserves the native chordal distance. -/
theorem norm_gaugeToPhys_sub (p q : SU2) :
    ‖(gaugeToPhys p).val - (gaugeToPhys q).val‖ = qd p q := by
  rw [quaternion_norm_eq_sqrt_normSq, Quaternion.normSq_def', ← Real.sqrt_sq (qd_nonneg p q), qd_sq]
  congr 1
  simp only [gaugeToPhys, Quaternion.re_sub, Quaternion.imI_sub,
    Quaternion.imJ_sub, Quaternion.imK_sub]
  ring

/-- In a Wilson half trace, the mixed difference from varying two factors
is bounded by the product of their chordal displacements. Fixed factors
between and around them may be arbitrary unit quaternions. -/
theorem abs_halfTr_rectangle_le_qd_mul
    (a b c x x' y y' : SU2) :
    |SU2.halfTr (a * x * b * y * c) - SU2.halfTr (a * x * b * y' * c) -
      (SU2.halfTr (a * x' * b * y * c) - SU2.halfTr (a * x' * b * y' * c))| ≤
      qd x x' * qd y y' := by
  let Q := fun u : SU2 => (gaugeToPhys u).val
  have htr (u : SU2) : SU2.halfTr u = (Q u).re := rfl
  have hmul (u v : SU2) : Q (u * v) = Q u * Q v := by
    change (gaugeToPhys (u * v)).val = _
    rw [gaugeToPhys_mul]
    rfl
  have hnorm (u : SU2) : ‖Q u‖ = 1 := MathIR.YM.SU2PhysicalWilson.SU2.norm_val _
  have hFact :
      Q a * Q x * Q b * Q y * Q c - Q a * Q x * Q b * Q y' * Q c -
        (Q a * Q x' * Q b * Q y * Q c - Q a * Q x' * Q b * Q y' * Q c) =
      Q a * (Q x - Q x') * Q b * (Q y - Q y') * Q c := by noncomm_ring
  simp only [htr, hmul, ← Quaternion.re_sub, hFact]
  refine (abs_re_le_sqrt_normSq _).trans_eq ?_
  simp only [← quaternion_norm_eq_sqrt_normSq, norm_mul, hnorm, one_mul, mul_one,
    show ‖Q x - Q x'‖ = qd x x' from norm_gaugeToPhys_sub _ _,
    show ‖Q y - Q y'‖ = qd y y' from norm_gaugeToPhys_sub _ _]

/-- Evaluates an ordered product whose factors depend on one variation each. -/
def orderedFactors (L : List (Sum (Bool → SU2) (Bool → SU2))) (i j : Bool) : SU2 :=
  (L.map (Sum.elim (fun A => A i) (fun B => B j))).prod

/-- Total chordal displacement of occurrences assigned to the first variation. -/
noncomputable def firstFactorVariation (L : List (Sum (Bool → SU2) (Bool → SU2))) : ℝ :=
  (L.map (Sum.elim (fun A => qd (A true) (A false)) (fun _ => 0))).sum

/-- Total chordal displacement of occurrences assigned to the second variation. -/
noncomputable def secondFactorVariation (L : List (Sum (Bool → SU2) (Bool → SU2))) : ℝ :=
  (L.map (Sum.elim (fun _ => 0) (fun B => qd (B true) (B false)))).sum

private theorem orderedFactors_first_variation (L : List (Sum (Bool → SU2) (Bool → SU2))) (j : Bool) :
    qd (orderedFactors L true j) (orderedFactors L false j) ≤ firstFactorVariation L := by
  induction L with
  | nil => simp [orderedFactors, firstFactorVariation, qd_self]
  | cons head tail ih =>
    cases head with
    | inl A =>
      exact (qd_mul_le (A true) (A false) (orderedFactors tail true j) (orderedFactors tail false j)).trans
        (add_le_add_right ih _)
    | inr B =>
      simpa only [orderedFactors, List.map_cons, List.prod_cons, Sum.elim_inr,
        ← BalabanStage4Regularity.mul_def, qd_mul_left, firstFactorVariation, List.sum_cons, zero_add] using ih

private theorem orderedFactors_second_variation (L : List (Sum (Bool → SU2) (Bool → SU2))) (i : Bool) :
    qd (orderedFactors L i true) (orderedFactors L i false) ≤ secondFactorVariation L := by
  induction L with
  | nil => simp [orderedFactors, secondFactorVariation, qd_self]
  | cons head tail ih =>
    cases head with
    | inl A =>
      simpa only [orderedFactors, List.map_cons, List.prod_cons, Sum.elim_inl,
        ← BalabanStage4Regularity.mul_def, qd_mul_left, secondFactorVariation, List.sum_cons, zero_add] using ih
    | inr B =>
      exact (qd_mul_le (B true) (B false) (orderedFactors tail i true) (orderedFactors tail i false)).trans
        (add_le_add_right ih _)

private theorem orderedFactors_mixed_norm (L : List (Sum (Bool → SU2) (Bool → SU2))) :
    let Q := fun i j => (gaugeToPhys (orderedFactors L i j)).val
    ‖Q true true - Q true false - (Q false true - Q false false)‖ ≤
      firstFactorVariation L * secondFactorVariation L := by
  induction L with
  | nil => simp [orderedFactors, firstFactorVariation, secondFactorVariation]
  | cons head tail ih =>
    let Q := fun i j => (gaugeToPhys (orderedFactors tail i j)).val
    let M := Q true true - Q true false - (Q false true - Q false false)
    change ‖M‖ ≤ _ at ih
    have hQ (i j : Bool) :
        (gaugeToPhys (orderedFactors (head :: tail) i j)).val =
          (gaugeToPhys (head.elim (fun A => A i) (fun B => B j))).val * Q i j := by
      change (gaugeToPhys (_ * _)).val = _
      rw [gaugeToPhys_mul]
      rfl
    dsimp only
    simp only [hQ]
    cases head with
    | inl A =>
      let a := (gaugeToPhys (A true)).val
      let a' := (gaugeToPhys (A false)).val
      change ‖a * Q true true - a * Q true false - (a' * Q false true - a' * Q false false)‖ ≤ _
      have heq :
          a * Q true true - a * Q true false - (a' * Q false true - a' * Q false false) =
            a * M + (a - a') * (Q false true - Q false false) := by
        dsimp only [M]
        noncomm_ring
      rw [heq]
      calc
        _ ≤ ‖a * M‖ + ‖(a - a') * (Q false true - Q false false)‖ := norm_add_le _ _
        _ ≤ firstFactorVariation tail * secondFactorVariation tail +
            qd (A true) (A false) * secondFactorVariation tail := by
          rw [norm_mul, norm_mul, MathIR.YM.SU2PhysicalWilson.SU2.norm_val (gaugeToPhys (A true)), one_mul]
          rw [show ‖a - a'‖ = qd (A true) (A false) from norm_gaugeToPhys_sub _ _]
          refine add_le_add ih (mul_le_mul_of_nonneg_left ?_ (qd_nonneg _ _))
          rw [show ‖Q false true - Q false false‖ = _ from norm_gaugeToPhys_sub _ _]
          exact orderedFactors_second_variation tail false
        _ = _ := by
          simp only [firstFactorVariation, secondFactorVariation, List.map_cons, List.sum_cons,
            Sum.elim_inl, zero_add]
          ring
    | inr B =>
      let b := (gaugeToPhys (B true)).val
      let b' := (gaugeToPhys (B false)).val
      change ‖b * Q true true - b' * Q true false - (b * Q false true - b' * Q false false)‖ ≤ _
      have heq :
          b * Q true true - b' * Q true false - (b * Q false true - b' * Q false false) =
            b * M + (b - b') * (Q true false - Q false false) := by
        dsimp only [M]
        noncomm_ring
      rw [heq]
      calc
        _ ≤ ‖b * M‖ + ‖(b - b') * (Q true false - Q false false)‖ := norm_add_le _ _
        _ ≤ firstFactorVariation tail * secondFactorVariation tail +
            qd (B true) (B false) * firstFactorVariation tail := by
          rw [norm_mul, norm_mul, MathIR.YM.SU2PhysicalWilson.SU2.norm_val (gaugeToPhys (B true)), one_mul]
          rw [show ‖b - b'‖ = qd (B true) (B false) from norm_gaugeToPhys_sub _ _]
          refine add_le_add ih (mul_le_mul_of_nonneg_left ?_ (qd_nonneg _ _))
          rw [show ‖Q true false - Q false false‖ = _ from norm_gaugeToPhys_sub _ _]
          exact orderedFactors_first_variation tail false
        _ = _ := by
          simp only [firstFactorVariation, secondFactorVariation, List.map_cons, List.sum_cons,
            Sum.elim_inr, zero_add]
          ring

/-- The mixed half-trace difference of an ordered product is bounded by
the product of the two sums of chordal displacements. Each occurrence
depends on only one of the two variations. -/
theorem abs_orderedFactors_mixed_halfTr_le (L : List (Sum (Bool → SU2) (Bool → SU2))) :
    |SU2.halfTr (orderedFactors L true true) - SU2.halfTr (orderedFactors L true false) -
      (SU2.halfTr (orderedFactors L false true) - SU2.halfTr (orderedFactors L false false))| ≤
      firstFactorVariation L * secondFactorVariation L := by
  let Q := fun i j => (gaugeToPhys (orderedFactors L i j)).val
  change |(Q true true).re - (Q true false).re - ((Q false true).re - (Q false false).re)| ≤ _
  simp only [← Quaternion.re_sub]
  exact ((abs_re_le_sqrt_normSq _).trans_eq (quaternion_norm_eq_sqrt_normSq _).symm).trans
    (orderedFactors_mixed_norm L)

private theorem mergeV_eq_on_block (v : Block d N × Fin d → SU2) (q : Block d N)
    (a : BL d s N q → SU2) (e e' : EL d s N q → SU2)
    (ℓ : Link d s N) (h : blk ℓ.1 = q) : mergeV v q a e ℓ = mergeV v q a e' ℓ := by
  by_cases hx : IsAx ℓ
  · obtain ⟨qμ, rfl⟩ := hx
    rw [mergeV_axLink, mergeV_axLink]
  by_cases ht : IsTree ℓ
  · rw [mergeV_tree v q a e ht, mergeV_tree v q a e' ht]
  rw [mergeV_block v q a e ⟨⟨⟨ℓ, ht⟩, hx⟩, h⟩, mergeV_block v q a e' ⟨⟨⟨ℓ, ht⟩, hx⟩, h⟩]

/-- The four oriented occurrences in the actual plaquette, with each
assigned to its interior or exterior variation by the base block of its link. -/
noncomputable def blockPlaquetteFactors (v : Block d N × Fin d → SU2) (q : Block d N)
    (a : Bool → BL d s N q → SU2) (e : Bool → EL d s N q → SU2)
    (x : Site d s N) (μ ν : Fin d) : List (Sum (Bool → SU2) (Bool → SU2)) := by
  classical
  let factor := fun (ℓ : Link d s N) (negative : Bool) (i j : Bool) =>
    if negative then (mergeV v q (a i) (e j) ℓ)⁻¹ else mergeV v q (a i) (e j) ℓ
  let split := fun ℓ negative =>
    if blk ℓ.1 = q then Sum.inl (fun i => factor ℓ negative i false)
    else Sum.inr (fun j => factor ℓ negative false j)
  exact [split (x, μ) false, split (x + unitVec μ, ν) false,
    split (x + unitVec ν, μ) true, split (x, ν) true]

private theorem orderedFactors_blockPlaquetteFactors (v : Block d N × Fin d → SU2) (q : Block d N)
    (a : Bool → BL d s N q → SU2) (e : Bool → EL d s N q → SU2)
    (x : Site d s N) (μ ν : Fin d) (i j : Bool) :
    orderedFactors (blockPlaquetteFactors v q a e x μ ν) i j = plaqT (mergeV v q (a i) (e j)) x μ ν := by
  classical
  let factor := fun (ℓ : Link d s N) (negative : Bool) (i j : Bool) =>
    if negative then (mergeV v q (a i) (e j) ℓ)⁻¹ else mergeV v q (a i) (e j) ℓ
  let split := fun ℓ negative =>
    if blk ℓ.1 = q then Sum.inl (fun i => factor ℓ negative i false)
    else Sum.inr (fun j => factor ℓ negative false j)
  have hApply (ℓ : Link d s N) (negative : Bool) :
      (split ℓ negative).elim (fun A => A i) (fun B => B j) = factor ℓ negative i j := by
    by_cases h : blk ℓ.1 = q
    · simp only [split, if_pos h, Sum.elim_inl, factor,
        mergeV_eq_on_block v q (a i) (e false) (e j) ℓ h]
    · have hℓ : ℓ ∉ Bset d s N q := fun hm => h ((Finset.mem_filter.mp hm).2.2)
      simp only [split, if_neg h, Sum.elim_inr, factor, mergeV_off v q (a false) (a i) (e j) ℓ hℓ]
  change orderedFactors [split (x, μ) false, split (x + unitVec μ, ν) false,
    split (x + unitVec ν, μ) true, split (x, ν) true] i j = _
  simp only [orderedFactors, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hApply,
    factor, Bool.false_eq_true, if_true, if_false, plaqT,
    BalabanStage4Regularity.mul_def, BalabanStage4Regularity.inv_def, mul_assoc]

/-- Mixed half-trace bound on the actual torus plaquette for simultaneous
block and exterior changes, counting signed occurrences with multiplicity. -/
theorem abs_plaqT_block_exterior_mixed_le (v : Block d N × Fin d → SU2) (q : Block d N)
    (a : Bool → BL d s N q → SU2) (e : Bool → EL d s N q → SU2)
    (x : Site d s N) (μ ν : Fin d) :
    let T := fun i j => SU2.halfTr (plaqT (mergeV v q (a i) (e j)) x μ ν)
    let L := blockPlaquetteFactors v q a e x μ ν
    |T true true - T true false - (T false true - T false false)| ≤
      firstFactorVariation L * secondFactorVariation L := by
  simpa only [orderedFactors_blockPlaquetteFactors] using
    abs_orderedFactors_mixed_halfTr_le (blockPlaquetteFactors v q a e x μ ν)

/-- The mixed local Wilson action is bounded by the sum of the two
occurrence-variation products over precisely its touching plaquettes. -/
theorem abs_Tloc_block_exterior_mixed_le (v : Block d N × Fin d → SU2) (q : Block d N)
    (a : Bool → BL d s N q → SU2) (e : Bool → EL d s N q → SU2) :
    let S := fun i j => Tloc q (mergeV v q (a i) (e j))
    |S true true - S true false - (S false true - S false false)| ≤
      ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d,
        if Tch q x μ ν then
          if μ < ν then
            let L := blockPlaquetteFactors v q a e x μ ν
            firstFactorVariation L * secondFactorVariation L
          else 0
        else 0 := by
  dsimp only
  simp only [Tloc, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
  by_cases ht : Tch q x μ ν
  · by_cases hμν : μ < ν
    · let T := fun i j => SU2.halfTr (plaqT (mergeV v q (a i) (e j)) x μ ν)
      simp only [if_pos ht, if_pos hμν]
      change |1 - T true true - (1 - T true false) - (1 - T false true - (1 - T false false))| ≤ _
      rw [show 1 - T true true - (1 - T true false) - (1 - T false true - (1 - T false false)) =
        -(T true true - T true false - (T false true - T false false)) by ring, abs_neg]
      exact abs_plaqT_block_exterior_mixed_le v q a e x μ ν
    · simp only [if_pos ht, if_neg hμν, sub_self, abs_zero, le_refl]
  · simp only [if_neg ht, sub_self, abs_zero, le_refl]

private theorem blockPlaquetteFactors_variation_bounds
    (v : Block d N × Fin d → SU2) (q : Block d N)
    (a : Bool → BL d s N q → SU2) (e : Bool → EL d s N q → SU2)
    (x : Site d s N) (μ ν : Fin d) (E : Finset (Link d s N))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hInside : ∀ ℓ, qd (mergeV v q (a true) (e false) ℓ) (mergeV v q (a false) (e false) ℓ) ≤ A)
    (hOutside : ∀ ℓ, qd (mergeV v q (a false) (e true) ℓ) (mergeV v q (a false) (e false) ℓ) ≤ B)
    (hUnchanged : ∀ ℓ ∉ E, mergeV v q (a false) (e true) ℓ = mergeV v q (a false) (e false) ℓ) :
    let L := blockPlaquetteFactors v q a e x μ ν
    (0 ≤ firstFactorVariation L ∧ firstFactorVariation L ≤ 4 * A) ∧
    (0 ≤ secondFactorVariation L ∧ secondFactorVariation L ≤ 4 * B) ∧
    ((∀ k, linkPos x μ ν k ∉ E) → secondFactorVariation L = 0) := by
  classical
  let factor := fun (ℓ : Link d s N) (negative : Bool) (i j : Bool) =>
    if negative then (mergeV v q (a i) (e j) ℓ)⁻¹ else mergeV v q (a i) (e j) ℓ
  let slot := fun ℓ negative =>
    if blk ℓ.1 = q then Sum.inl (fun i => factor ℓ negative i false)
    else Sum.inr (fun j => factor ℓ negative false j)
  let l₁ : Link d s N := (x, μ)
  let l₂ : Link d s N := (x + unitVec μ, ν)
  let l₃ : Link d s N := (x + unitVec ν, μ)
  let l₄ : Link d s N := (x, ν)
  let first := fun z : Sum (Bool → SU2) (Bool → SU2) =>
    z.elim (fun F => qd (F true) (F false)) (fun _ => 0)
  let second := fun z : Sum (Bool → SU2) (Bool → SU2) =>
    z.elim (fun _ => 0) (fun F => qd (F true) (F false))
  have hf (ℓ : Link d s N) (sgn : Bool) : 0 ≤ first (slot ℓ sgn) ∧ first (slot ℓ sgn) ≤ A := by
    by_cases h : blk ℓ.1 = q
    · cases sgn <;> simpa [first, slot, factor, h, MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar.inv_def, qd_inv, qd_nonneg] using hInside ℓ
    · simpa [first, slot, h] using hA
  have hs (ℓ : Link d s N) (sgn : Bool) : 0 ≤ second (slot ℓ sgn) ∧ second (slot ℓ sgn) ≤ B := by
    by_cases h : blk ℓ.1 = q
    · simpa [second, slot, h] using hB
    · cases sgn <;> simpa [second, slot, factor, h, MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar.inv_def, qd_inv, qd_nonneg] using hOutside ℓ
  have hz (ℓ : Link d s N) (sgn : Bool) (hℓ : ℓ ∉ E) : second (slot ℓ sgn) = 0 := by
    by_cases h : blk ℓ.1 = q
    · simp [second, slot, h]
    · cases sgn <;> simp [second, slot, factor, h, hUnchanged ℓ hℓ, qd_self]
  let L := [slot l₁ false, slot l₂ false, slot l₃ true, slot l₄ true]
  have hfs : firstFactorVariation L =
      first (slot l₁ false) + first (slot l₂ false) + first (slot l₃ true) + first (slot l₄ true) := by
    simp only [firstFactorVariation, L, first, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring
  have hss : secondFactorVariation L =
      second (slot l₁ false) + second (slot l₂ false) + second (slot l₃ true) + second (slot l₄ true) := by
    simp only [secondFactorVariation, L, second, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring
  change (0 ≤ firstFactorVariation L ∧ firstFactorVariation L ≤ 4 * A) ∧
    (0 ≤ secondFactorVariation L ∧ secondFactorVariation L ≤ 4 * B) ∧
    ((∀ k, linkPos x μ ν k ∉ E) → secondFactorVariation L = 0)
  rw [hfs, hss]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · linarith [(hf l₁ false).1, (hf l₂ false).1, (hf l₃ true).1, (hf l₄ true).1]
  · linarith [(hf l₁ false).2, (hf l₂ false).2, (hf l₃ true).2, (hf l₄ true).2]
  · linarith [(hs l₁ false).1, (hs l₂ false).1, (hs l₃ true).1, (hs l₄ true).1]
  · linarith [(hs l₁ false).2, (hs l₂ false).2, (hs l₃ true).2, (hs l₄ true).2]
  · intro h
    rw [hz l₁ false (h 0), hz l₂ false (h 1), hz l₃ true (h 2), hz l₄ true (h 3)]
    norm_num

/-- A mixed local-action bound proportional to both displacements and to
the number of links on which the exterior is allowed to change. -/
theorem abs_Tloc_block_exterior_mixed_le_of_link_changes
    (v : Block d N × Fin d → SU2) (q : Block d N)
    (a : Bool → BL d s N q → SU2) (e : Bool → EL d s N q → SU2)
    (E : Finset (Link d s N)) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hInside : ∀ ℓ, qd (mergeV v q (a true) (e false) ℓ) (mergeV v q (a false) (e false) ℓ) ≤ A)
    (hOutside : ∀ ℓ, qd (mergeV v q (a false) (e true) ℓ) (mergeV v q (a false) (e false) ℓ) ≤ B)
    (hUnchanged : ∀ ℓ ∉ E, mergeV v q (a false) (e true) ℓ = mergeV v q (a false) (e false) ℓ) :
    let S := fun i j => Tloc q (mergeV v q (a i) (e j))
    |S true true - S true false - (S false true - S false false)| ≤ 64 * A * B * d * E.card := by
  let g := fun x μ ν =>
    if Tch q x μ ν then
      if μ < ν then
        let L := blockPlaquetteFactors v q a e x μ ν
        firstFactorVariation L * secondFactorVariation L
      else 0
    else 0
  have hg (x : Site d s N) (μ ν : Fin d) : g x μ ν ≤ (4 * A) * (4 * B) := by
    have h := blockPlaquetteFactors_variation_bounds v q a e x μ ν E hA hB hInside hOutside hUnchanged
    by_cases ht : Tch q x μ ν
    · by_cases hμν : μ < ν
      · simpa only [g, if_pos ht, if_pos hμν] using mul_le_mul h.1.2 h.2.1.2 h.2.1.1 (by positivity)
      · simp only [g, if_pos ht, if_neg hμν]; positivity
    · simp only [g, if_neg ht]; positivity
  have hzero (x : Site d s N) (μ ν : Fin d) (h : ∀ k, linkPos x μ ν k ∉ E) : g x μ ν = 0 := by
    have hz := (blockPlaquetteFactors_variation_bounds v q a e x μ ν E hA hB hInside hOutside hUnchanged).2.2 h
    simp [g, hz]
  calc
    _ ≤ ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d, g x μ ν := abs_Tloc_block_exterior_mixed_le v q a e
    _ ≤ ((4 * A) * (4 * B)) * (4 * d * E.card) := sum_touch_le E g (by positivity) hg hzero
    _ = _ := by ring

#print axioms abs_Tloc_block_exterior_mixed_le_of_link_changes

#print axioms abs_Tloc_block_exterior_mixed_le

#print axioms abs_plaqT_block_exterior_mixed_le

#print axioms abs_orderedFactors_mixed_halfTr_le

omit [NeZero s] [NeZero N] in
/-- For the two outgoing factors in the torus plaquette product, the
mixed half-trace difference is bilinear in the two link displacements.
The two returning factors are shared by all four corners. -/
theorem abs_plaqT_rectangle_first_two_le (W : Bool → Bool → Link d s N → SU2)
    (x : Site d s N) (μ ν : Fin d)
    (A B : Bool → SU2)
    (hA : ∀ i j, W i j (x, μ) = A i)
    (hB : ∀ i j, W i j (x + unitVec μ, ν) = B j)
    (hC : ∀ i j, W i j (x + unitVec ν, μ) = W false false (x + unitVec ν, μ))
    (hD : ∀ i j, W i j (x, ν) = W false false (x, ν)) :
    |SU2.halfTr (plaqT (W true true) x μ ν) - SU2.halfTr (plaqT (W true false) x μ ν) -
      (SU2.halfTr (plaqT (W false true) x μ ν) - SU2.halfTr (plaqT (W false false) x μ ν))| ≤
      qd (A true) (A false) * qd (B true) (B false) := by
  let C := (W false false (x + unitVec ν, μ))⁻¹ * (W false false (x, ν))⁻¹
  have hP (i j : Bool) : plaqT (W i j) x μ ν = A i * B j * C := by
    simp only [plaqT, BalabanStage4Regularity.mul_def, BalabanStage4Regularity.inv_def, hA, hB, hC i j, hD i j, C, mul_assoc]
  simp only [hP]
  simpa only [one_mul, mul_one] using
    abs_halfTr_rectangle_le_qd_mul 1 1 C (A true) (A false) (B true) (B false)

#print axioms abs_plaqT_rectangle_first_two_le

#print axioms abs_halfTr_rectangle_le_qd_mul

private theorem Tloc_sub_le_of_link_changes (q : Block d N) (E : Finset (Link d s N))
    (U U' : Link d s N → SU2) {κ : ℝ} (hκ : 0 ≤ κ)
    (hOff : ∀ ℓ ∉ E, U ℓ = U' ℓ) (hClose : ∀ ℓ, qd (U ℓ) (U' ℓ) ≤ κ) :
    Tloc q U - Tloc q U' ≤ (4 * κ) * (4 * d * E.card) := by
  let P := fun (W : Link d s N → SU2) x μ ν =>
    if Tch q x μ ν then (if μ < ν then 1 - SU2.halfTr (plaqT W x μ ν) else 0) else 0
  have hP (x : Site d s N) (μ ν : Fin d) : P U x μ ν - P U' x μ ν ≤ 4 * κ := by
    by_cases hT : Tch q x μ ν <;> by_cases hμν : μ < ν
    · simp only [P, if_pos hT, if_pos hμν, SU2.halfTr]
      have hTr := (abs_le.mp (abs_a0_sub_le (plaqT U' x μ ν) (plaqT U x μ ν))).2
      rw [qd_comm] at hTr
      linarith [qd_plaqT_le U U' hClose x μ ν]
    · simpa [P, hT, hμν] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hκ
    · simpa [P, hT] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hκ
    · simpa [P, hT] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hκ
  have h0 (x : Site d s N) (μ ν : Fin d) (hn : ∀ k, linkPos x μ ν k ∉ E) :
      P U x μ ν - P U' x μ ν = 0 := by
    simp only [P, plaqT_congr U U' x μ ν (fun k => hOff _ (hn k)), sub_self]
  simp only [Tloc, ← Finset.sum_sub_distrib]
  exact sum_touch_le E (fun x μ ν => P U x μ ν - P U' x μ ν) (by positivity) hP h0

private theorem mergeV_eq_or_ext (v : Block d N × Fin d → SU2) (q : Block d N)
    (a : BL d s N q → SU2) (e e' : EL d s N q → SU2) (ℓ : Link d s N) :
    mergeV v q a e ℓ = mergeV v q a e' ℓ ∨
      ∃ c : EL d s N q, c.1.1.1 = ℓ ∧ mergeV v q a e ℓ = e c ∧ mergeV v q a e' ℓ = e' c := by
  by_cases hx : IsAx ℓ
  · obtain ⟨qμ, rfl⟩ := hx
    exact Or.inl ((mergeV_axLink v q a e qμ).trans (mergeV_axLink v q a e' qμ).symm)
  by_cases ht : IsTree ℓ
  · exact Or.inl ((mergeV_tree v q a e ht).trans (mergeV_tree v q a e' ht).symm)
  let c : FL d s N := ⟨⟨ℓ, ht⟩, hx⟩
  by_cases hq : blk ℓ.1 = q
  · exact Or.inl ((mergeV_block v q a e ⟨c, hq⟩).trans (mergeV_block v q a e' ⟨c, hq⟩).symm)
  · exact Or.inr ⟨⟨c, hq⟩, rfl, mergeV_ext v q a e ⟨c, hq⟩, mergeV_ext v q a e' ⟨c, hq⟩⟩

private theorem mergeV_exterior_change_bounds
    (v : Block d N × Fin d → SU2) (q : Block d N)
    (a : BL d s N q → SU2) (e e' : EL d s N q → SU2)
    (E : Finset (Link d s N)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hOff : ∀ c : EL d s N q, c.1.1.1 ∉ E → e c = e' c)
    (hClose : ∀ c : EL d s N q, qd (e c) (e' c) ≤ κ) :
    (∀ ℓ ∉ E, mergeV v q a e ℓ = mergeV v q a e' ℓ) ∧
      (∀ ℓ, qd (mergeV v q a e ℓ) (mergeV v q a e' ℓ) ≤ κ) := by
  constructor
  · intro ℓ hℓ
    rcases mergeV_eq_or_ext v q a e e' ℓ with h | ⟨c, rfl, he, he'⟩
    · exact h
    · exact he.trans ((hOff c hℓ).trans he'.symm)
  · intro ℓ
    rcases mergeV_eq_or_ext v q a e e' ℓ with h | ⟨c, _, he, he'⟩
    · rw [h, qd_self]; exact hκ
    · rw [he, he']; exact hClose c

/-- The local mixed action has an ambient-volume-independent bound in the
native chordal displacements of the block fillings and exterior free links. -/
theorem abs_Tloc_mixed_le_of_block_and_exterior_changes
    (v : Block d N × Fin d → SU2) (q : Block d N)
    (a : Bool → BL d s N q → SU2) (e : Bool → EL d s N q → SU2)
    (E : Finset (Link d s N)) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hInside : ∀ c, qd (a true c) (a false c) ≤ A)
    (hOutside : ∀ c, qd (e true c) (e false c) ≤ B)
    (hUnchanged : ∀ c : EL d s N q, c.1.1.1 ∉ E → e true c = e false c) :
    let S := fun i j => Tloc q (mergeV v q (a i) (e j))
    |S true true - S true false - (S false true - S false false)| ≤ 64 * A * B * d * E.card := by
  have hInside' (ℓ : Link d s N) :
      qd (mergeV v q (a true) (e false) ℓ) (mergeV v q (a false) (e false) ℓ) ≤ A := by
    by_cases h : ℓ ∈ Bset d s N q
    · obtain ⟨_, hf, hq⟩ := Finset.mem_filter.mp h
      let c : BL d s N q := ⟨⟨⟨ℓ, hf.1⟩, hf.2⟩, hq⟩
      exact (show qd (mergeV v q (a true) (e false) c.1.1.1)
          (mergeV v q (a false) (e false) c.1.1.1) ≤ A by rw [mergeV_block, mergeV_block]; exact hInside c)
    · rw [mergeV_off v q (a true) (a false) (e false) ℓ h, qd_self]
      exact hA
  obtain ⟨hOff, hClose⟩ :=
    mergeV_exterior_change_bounds v q (a false) (e true) (e false) E hB hUnchanged hOutside
  exact abs_Tloc_block_exterior_mixed_le_of_link_changes v q a e E hA hB hInside' hClose hOff

#print axioms abs_Tloc_mixed_le_of_block_and_exterior_changes

/-- Changing finitely many exterior links changes an exact one-block mean
by at most a bound proportional to the number of changed links. -/
theorem abs_integral_specKV_sub_le_of_exterior_link_changes (β : ℝ) (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (q : Block d N) (e e' : EL d s N q → SU2)
    (E : Finset (Link d s N)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hOff : ∀ c : EL d s N q, c.1.1.1 ∉ E → e c = e' c)
    (hClose : ∀ c : EL d s N q, qd (e c) (e' c) ≤ κ)
    (f : (BL d s N q → SU2) → ℝ) (hf : Measurable f) (lo hi : ℝ)
    (hlo : ∀ a, lo ≤ f a) (hhi : ∀ a, f a ≤ hi) :
    |(∫ a, f a ∂specKV β v q e) - (∫ a, f a ∂specKV β v q e')| ≤
      8 * β * κ * d * E.card * (hi - lo) := by
  have hChange (a : BL d s N q → SU2) :=
    mergeV_exterior_change_bounds v q a e e' E hκ hOff hClose
  have hΔ (a : BL d s N q → SU2) :
      |Tloc q (mergeV v q a e) - Tloc q (mergeV v q a e')| ≤ (4 * κ) * (4 * d * E.card) := by
    refine abs_le.mpr ⟨?_, Tloc_sub_le_of_link_changes q E _ _ hκ (hChange a).1 (hChange a).2⟩
    have hRev := Tloc_sub_le_of_link_changes q E (mergeV v q a e') (mergeV v q a e) hκ
      (fun ℓ hℓ => ((hChange a).1 ℓ hℓ).symm) (fun ℓ => by simpa only [qd_comm] using (hChange a).2 ℓ)
    linarith
  have hOsc (a b : BL d s N q → SU2) :
      |(Tloc q (mergeV v q a e) - Tloc q (mergeV v q a e')) -
        (Tloc q (mergeV v q b e) - Tloc q (mergeV v q b e'))| ≤ 2 * ((4 * κ) * (4 * d * E.card)) := by
    refine (abs_sub _ _).trans ?_
    linarith [hΔ a, hΔ b]
  convert abs_integral_specKV_sub_le_of_local_action_osc β hβ v q e e' f hf lo hi _ hlo hhi hOsc using 1
  ring

/-- Only the changed exterior links on plaquettes touching the block
need to be counted or controlled in the expectation bound. -/
theorem abs_integral_specKV_sub_le_of_touching_link_changes (β : ℝ) (hβ : 0 ≤ β)
    (v : Block d N × Fin d → SU2) (q : Block d N) (e e' : EL d s N q → SU2)
    (E : Finset (Link d s N)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hOff : ∀ c : EL d s N q, TouchLink q c.1.1.1 → c.1.1.1 ∉ E → e c = e' c)
    (hClose : ∀ c : EL d s N q, TouchLink q c.1.1.1 → qd (e c) (e' c) ≤ κ)
    (f : (BL d s N q → SU2) → ℝ) (hf : Measurable f) (lo hi : ℝ)
    (hlo : ∀ a, lo ≤ f a) (hhi : ∀ a, f a ≤ hi) :
    |(∫ a, f a ∂specKV β v q e) - (∫ a, f a ∂specKV β v q e')| ≤
      8 * β * κ * d * E.card * (hi - lo) := by
  classical
  let e₀ := fun c : EL d s N q => if TouchLink q c.1.1.1 then e' c else e c
  have hKernel : specKV β v q e₀ = specKV β v q e' :=
    specKV_local β q v v e₀ e' (fun _ _ => rfl) (fun c hc => if_pos hc)
  have hOff₀ (c : EL d s N q) (hc : c.1.1.1 ∉ E) : e c = e₀ c := by
    by_cases h : TouchLink q c.1.1.1
    · simpa only [e₀, if_pos h] using hOff c h hc
    · simp only [e₀, if_neg h]
  have hClose₀ (c : EL d s N q) : qd (e c) (e₀ c) ≤ κ := by
    by_cases h : TouchLink q c.1.1.1
    · simpa only [e₀, if_pos h] using hClose c h
    · simpa only [e₀, if_neg h, qd_self] using hκ
  rw [← hKernel]
  exact abs_integral_specKV_sub_le_of_exterior_link_changes β hβ v q e e₀ E hκ
    hOff₀ hClose₀ f hf lo hi hlo hhi

#print axioms abs_integral_specKV_sub_le_of_touching_link_changes

#print axioms abs_integral_specKV_sub_le_of_exterior_link_changes

#print axioms abs_integral_specKV_sub_le_of_local_action_osc

end MathIR.YM.BalabanBlockExteriorSensitivity
