/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.YM.BalabanStage8LocalBridge

/-!
# Decay of the restricted Stage 8 precision inverse

The block precision is a principal submatrix of the axial precision. Its
hopping sum inherits the axial bound by termwise positivity, and the
Combes–Thomas theorem applies to the restricted precision itself.
-/

set_option autoImplicit false

open scoped Matrix

namespace MathIR.YM.BalabanStage8RestrictedPrecisionDecay

open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage2MultiscalePropagator
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage6
open MathIR.YM.BalabanStage8

/-- The Combes–Thomas rate capped to stay in the quadratic range of the hopping estimate. -/
noncomputable def blockCTRate (d s : ℕ) : ℝ := min (s / 2 : ℝ) (ctRate d s)

theorem blockCTRate_pos {d s : ℕ} (hs : 2 ≤ s) (hd : 2 ≤ d) :
    0 < blockCTRate d s := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  exact lt_min (by positivity) (Real.sqrt_pos.2 (div_pos (coercLoc_pos hs hd) (by positivity)))

variable {d s N : ℕ} [NeZero s] [NeZero N]

/-- The axial precision restricted to the chosen active coordinates. -/
noncomputable def axialKPrincipal (p : FreeIdx d s N → Prop) : Matrix (Subtype p) (Subtype p) ℝ :=
  (axialK (d := d) (s := s) (N := N)).submatrix Subtype.val Subtype.val

private theorem sum_dite_freeIdx (p : FreeIdx d s N → Prop) [DecidablePred p]
    (f : Subtype p → ℝ) :
    ∑ i : FreeIdx d s N, (if h : p i then f ⟨i, h⟩ else 0) = ∑ j, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  have h0 : ∑ i : {i : FreeIdx d s N // ¬ p i},
      (if h : p i.1 then f ⟨i.1, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [i.2]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [i.2]

theorem axialKPrincipal_coercive (p : FreeIdx d s N → Prop) [DecidablePred p]
    (y : Subtype p → ℝ) :
    coercLoc d s * ∑ i, y i ^ 2 ≤ y ⬝ᵥ (axialKPrincipal p *ᵥ y) := by
  let z (i : FreeIdx d s N) := if h : p i then y ⟨i, h⟩ else 0
  have hnorm : ∑ i, z i ^ 2 = ∑ i, y i ^ 2 := by
    rw [← sum_dite_freeIdx p (fun i => y i ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [z]
    split_ifs <;> simp
  have hmul (i : FreeIdx d s N) :
      (axialK *ᵥ z) i = ∑ j : Subtype p, axialK i j.1 * y j := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← sum_dite_freeIdx p (fun j => axialK i j.1 * y j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [z]
    split_ifs <;> simp
  have hquad : z ⬝ᵥ (axialK *ᵥ z) = y ⬝ᵥ (axialKPrincipal p *ᵥ y) := by
    simp only [dotProduct, hmul]
    change (∑ i, z i * ∑ j : Subtype p, axialK i j.1 * y j) =
      ∑ i : Subtype p, y i * ∑ j : Subtype p, axialK i.1 j.1 * y j
    rw [← sum_dite_freeIdx p (fun i => y i * ∑ j : Subtype p, axialK i.1 j.1 * y j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [z]
    split_ifs <;> simp
  simpa only [hnorm, hquad] using axialK_coercive_loc z

/-- The inverse decay rate is uniform in the selected active coordinates and torus size. -/
theorem axialK_principal_inv_decay (hs : 2 ≤ s) (hd : 2 ≤ d)
    (p : FreeIdx d s N → Prop) [DecidablePred p] (i j : Subtype p) :
    |((axialKPrincipal p)⁻¹) i j| ≤
      (2 / coercLoc d s) *
        Real.exp (-(blockCTRate d s * (tdist i.1.1.1.1 j.1.1.1.1 / s))) := by
  let η := blockCTRate d s
  have hη : 0 ≤ η := (blockCTRate_pos hs hd).le
  have hc := coercLoc_pos hs hd
  have hsR : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hSmall : |2 * η / s| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one hsR]
    have hCap : η ≤ (s / 2 : ℝ) := min_le_left _ _
    linarith
  have hηsq : η ^ 2 ≤ coercLoc d s / (128 * d) := calc
    _ ≤ ctRate d s ^ 2 := pow_le_pow_left₀ hη (min_le_right _ _) 2
    _ = _ := Real.sq_sqrt (by positivity)
  have hBound : 16 * d * (s : ℝ) ^ 2 * (Real.cosh (2 * η / s) - 1) ≤ coercLoc d s / 2 := calc
    _ ≤ 16 * d * (s : ℝ) ^ 2 * (2 * η / s) ^ 2 :=
      mul_le_mul_of_nonneg_left (cosh_sub_one_le_sq hSmall) (by positivity)
    _ = 64 * d * η ^ 2 := by field_simp; ring
    _ ≤ 64 * d * (coercLoc d s / (128 * d)) := mul_le_mul_of_nonneg_left hηsq (by positivity)
    _ = _ := by field_simp; ring
  have hhop (x : Subtype p) :
      ∑ y, |axialKPrincipal p x y| *
        (Real.cosh (η * (tdist x.1.1.1.1 y.1.1.1.1 / s)) - 1) ≤ coercLoc d s / 2 := by
    let w (y : FreeIdx d s N) := |axialK x.1 y| *
      (Real.cosh (η * (tdist x.1.1.1.1 y.1.1.1 / s)) - 1)
    change ∑ y : Subtype p, w y.1 ≤ _
    calc
      _ = ∑ y : FreeIdx d s N, if h : p y then w y else 0 :=
        (sum_dite_freeIdx p (fun y => w y.1)).symm
      _ ≤ ∑ y : FreeIdx d s N, w y := by
        refine Finset.sum_le_sum fun y _ => ?_
        split
        · exact le_rfl
        · exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (Real.one_le_cosh _))
      _ ≤ _ := (axialK_hop hη x.1).trans hBound
  have hsymm (x y : Subtype p) : axialKPrincipal p x y = axialKPrincipal p y x :=
    axialK_posDef.isHermitian.apply y.1 x.1
  have hcoer (f : Subtype p → ℝ) : coercLoc d s * ∑ x, f x ^ 2 ≤
      ∑ x, f x * (axialKPrincipal p).mulVec f x := axialKPrincipal_coercive p f
  have h := sym_combes_thomas (axialKPrincipal p) (fun x y => tdist x.1.1.1.1 y.1.1.1.1 / s)
    (m := coercLoc d s) (δ := coercLoc d s / 2) hη hsymm hcoer
    (fun x => by simp [tdist_self])
    (fun x y z => by
      rw [← sub_div, abs_div, abs_of_pos hsR]
      exact div_le_div_of_nonneg_right (abs_tdist_sub_le _ _ _) hsR.le)
    hhop (by linarith)
  refine (h.2 i j).trans (le_of_eq ?_)
  have hhalf : coercLoc d s - coercLoc d s / 2 = coercLoc d s / 2 := by ring
  rw [hhalf]
  dsimp only [η]
  field_simp

/-- Decay for the inverse of the block precision on its native index set. -/
theorem Kq_inv_decay (hs : 2 ≤ s) (hd : 2 ≤ d) (q : Block d N) (i j : FreeIdxB d s N q) :
    |((Kq d s N q)⁻¹) i j| ≤
      (2 / coercLoc d s) *
        Real.exp (-(blockCTRate d s * (tdist i.1.1.1.1 j.1.1.1.1 / s))) :=
  axialK_principal_inv_decay hs hd (fun k : FreeIdx d s N => blk k.1.1.1 = q) i j

#print axioms axialK_principal_inv_decay

#print axioms Kq_inv_decay

end MathIR.YM.BalabanStage8RestrictedPrecisionDecay
