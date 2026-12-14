/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.YM.BalabanStage8RestrictedPrecisionDecay
import MathIR.YM.BalabanStage9ExteriorBridge

/-!
# Exterior response of the Stage 9 reference mean

The reference mean responds linearly to the exterior chart field. The
response is a product of the inverse restricted precision with a finite-range
axial precision column. This gives a volume-uniform pointwise sensitivity
bound at fixed block parameters.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.BalabanStage9ExteriorResponse

open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage4Regularity
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage6
open MathIR.YM.BalabanStage7
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage8RestrictedPrecisionDecay
open MathIR.YM.BalabanStage9
open MathIR.YM.SU2WilsonMeasureAndGauge

variable {d s N : ℕ} [NeZero s] [NeZero N]

/-- Coefficient of an exterior chart coordinate in the block reference mean. -/
noncomputable def exteriorResponse (q : Block d N)
    (i : FreeIdxB d s N q) (j : FreeIdx d s N) : ℝ :=
  -(∑ k : FreeIdxB d s N q, ((Kq d s N q)⁻¹) i k * axialK k.1 j)

theorem mE_eq_sum_exteriorResponse (β : ℝ) (q : Block d N) (e : EL d s N q → SU2)
    (i : FreeIdxB d s N q) :
    mE β q e i = ∑ j : FreeIdx d s N, exteriorResponse q i j * extU β q e j := by
  simp only [mE, hE, Matrix.mulVec, dotProduct, exteriorResponse, mul_neg, neg_mul,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem axialK_range_two (i j : FreeIdx d s N) (h : axialK i j ≠ 0) :
    tdist i.1.1.1 j.1.1.1 ≤ 2 := by
  by_contra! hd
  apply h
  rw [axialK_apply]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun P _ => ?_)
  by_contra hp
  have hi := tdist_of_curlMat_ne P i.1 (left_ne_zero_of_mul hp)
  have hj := tdist_of_curlMat_ne P j.1 (right_ne_zero_of_mul hp)
  have ht := tdist_triangle i.1.1.1 P.1.1 j.1.1.1
  rw [tdist_comm i.1.1.1 P.1.1] at ht
  linarith

private theorem axialK_abs_row_sum_le (i : FreeIdx d s N) :
    (∑ j : FreeIdx d s N, |axialK i j|) ≤ 16 * d * (s : ℝ) ^ 2 := by
  let a := fun (P : (Site d s N × Fin d × Fin d) × Fin 3) (x : AdjForm d s N) =>
    |curlMat P x|
  have hentry (j : FreeIdx d s N) : |axialK i j| ≤
      (s : ℝ) ^ 2 * ∑ P, a P i.1 * a P j.1 := by
    rw [axialK_apply, abs_mul, abs_of_nonneg (sq_nonneg (s : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa only [a, abs_mul] using
      Finset.abs_sum_le_sum_abs (fun P => curlMat P i.1 * curlMat P j.1) Finset.univ
  have hcol (P : (Site d s N × Fin d × Fin d) × Fin 3) :
      (∑ j : FreeIdx d s N, a P j.1) ≤ 4 := by
    refine le_trans ?_ (sum_abs_curlMat_col P)
    rw [← Fintype.sum_subtype_add_sum_subtype (fun p : AdjForm d s N => IsFree p.1)
      (fun x => |curlMat P x|)]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  calc
    _ ≤ ∑ j : FreeIdx d s N, (s : ℝ) ^ 2 * ∑ P, a P i.1 * a P j.1 :=
      Finset.sum_le_sum fun j _ => hentry j
    _ = (s : ℝ) ^ 2 * ∑ j : FreeIdx d s N, ∑ P, a P i.1 * a P j.1 :=
      (Finset.mul_sum _ _ _).symm
    _ = (s : ℝ) ^ 2 * ∑ P, a P i.1 * ∑ j : FreeIdx d s N, a P j.1 := by
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun P _ => (Finset.mul_sum _ _ _).symm
    _ ≤ (s : ℝ) ^ 2 * ∑ P, a P i.1 * 4 :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_left (hcol P) (abs_nonneg _))
        (by positivity)
    _ = (s : ℝ) ^ 2 * ((∑ P, a P i.1) * 4) := by rw [Finset.sum_mul]
    _ ≤ (s : ℝ) ^ 2 * ((4 * d) * 4) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (sum_abs_curlMat_row i.1) (by norm_num)) (by positivity)
    _ = _ := by ring

/-- The axial row-sum bound controls an individual precision entry of the
product against a field with a free-coordinate cap. -/
theorem abs_axialK_mulVec_le_of_cap (y : FreeIdx d s N → ℝ)
    (j : FreeIdx d s N) {p : ℝ} (hp : 0 ≤ p) (hy : ∀ k, |y k| ≤ p) :
    |(axialK *ᵥ y) j| ≤ (16 * d * (s : ℝ) ^ 2) * p := by
  rw [Matrix.mulVec, dotProduct]
  calc
    _ ≤ ∑ k, |axialK j k * y k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |axialK j k| * p := by
      simp_rw [abs_mul]
      exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hy k) (abs_nonneg _)
    _ = (∑ k, |axialK j k|) * p := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (axialK_abs_row_sum_le j) hp

#print axioms abs_axialK_mulVec_le_of_cap

/-- The response of the regional Gaussian mean to one free exterior coordinate. -/
noncomputable def axialPrincipalResponse (p : FreeIdx d s N → Prop) [DecidablePred p]
    (i : Subtype p) (j : FreeIdx d s N) : ℝ :=
  -(∑ k : Subtype p, ((axialKPrincipal p)⁻¹) i k * axialK k.1 j)

private theorem restricted_axialK_abs_col_sum_le (p : FreeIdx d s N → Prop) [DecidablePred p] (j : FreeIdx d s N) :
    (∑ k : Subtype p, |axialK k.1 j|) ≤ 16 * d * (s : ℝ) ^ 2 := by
  have hs (k : Subtype p) : axialK k.1 j = axialK j k.1 :=
    axialK_posDef.isHermitian.apply j k.1
  simp_rw [hs]
  have hComplement :
      0 ≤ ∑ k : {k : FreeIdx d s N // ¬ p k}, |axialK j k.1| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc
    _ ≤ (∑ k : Subtype p, |axialK j k.1|) +
        ∑ k : {k : FreeIdx d s N // ¬ p k}, |axialK j k.1| :=
      le_add_of_nonneg_right hComplement
    _ = ∑ k : FreeIdx d s N, |axialK j k| :=
      Fintype.sum_subtype_add_sum_subtype p (fun k => |axialK j k|)
    _ ≤ _ := axialK_abs_row_sum_le j

/-- Volume-uniform exponential bound on each exterior response coefficient.
The shift by two links accounts for the axial precision's hopping range. -/
theorem axialPrincipalResponse_abs_le (hs : 2 ≤ s) (hd : 2 ≤ d) (p : FreeIdx d s N → Prop) [DecidablePred p]
    (i : Subtype p) (j : FreeIdx d s N) :
    |axialPrincipalResponse p i j| ≤
      (2 / coercLoc d s) * (16 * d * (s : ℝ) ^ 2) *
        Real.exp (-(blockCTRate d s * ((tdist i.1.1.1.1 j.1.1.1 - 2) / s))) := by
  let η := blockCTRate d s
  let A := 2 / coercLoc d s
  let R := Real.exp (-(η * ((tdist i.1.1.1.1 j.1.1.1 - 2) / s)))
  have hA : 0 ≤ A := (div_pos (by norm_num) (coercLoc_pos hs hd)).le
  have hη : 0 ≤ η := (blockCTRate_pos hs hd).le
  have hsR : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  unfold axialPrincipalResponse
  rw [abs_neg]
  calc
    _ ≤ ∑ k : Subtype p, |((axialKPrincipal p)⁻¹) i k * axialK k.1 j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Subtype p, (A * R) * |axialK k.1 j| := by
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk : axialK k.1 j = 0
      · simp only [hk, mul_zero, abs_zero, le_refl]
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ((axialK_principal_inv_decay hs hd p i k).trans ?_) (abs_nonneg _)
      apply mul_le_mul_of_nonneg_left _ hA
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      apply mul_le_mul_of_nonneg_left _ hη
      refine div_le_div_of_nonneg_right ?_ hsR.le
      have htri := tdist_triangle i.1.1.1.1 k.1.1.1.1 j.1.1.1
      have hnear := axialK_range_two k.1 j hk
      linarith
    _ = (A * R) * ∑ k : Subtype p, |axialK k.1 j| := by rw [Finset.mul_sum]
    _ ≤ (A * R) * (16 * d * (s : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (restricted_axialK_abs_col_sum_le p j)
        (mul_nonneg hA (Real.exp_pos _).le)
    _ = _ := by dsimp only [A, R, η]; ring

/-- Volume-uniform exponential bound on each exterior response coefficient.
The shift by two links accounts for the axial precision's hopping range. -/
theorem exteriorResponse_abs_le (hs : 2 ≤ s) (hd : 2 ≤ d) (q : Block d N)
    (i : FreeIdxB d s N q) (j : FreeIdx d s N) :
    |exteriorResponse q i j| ≤
      (2 / coercLoc d s) * (16 * d * (s : ℝ) ^ 2) *
        Real.exp (-(blockCTRate d s * ((tdist i.1.1.1.1 j.1.1.1 - 2) / s))) :=
  axialPrincipalResponse_abs_le hs hd (fun k : FreeIdx d s N => blk k.1.1.1 = q) i j

/-- The exterior response coefficient vanishes if the source coordinate is
farther than the axial hopping range from every block coordinate. -/
theorem exteriorResponse_eq_zero_of_two_lt (q : Block d N) (i : FreeIdxB d s N q)
    (j : FreeIdx d s N) (h : ∀ k : FreeIdxB d s N q, 2 < tdist k.1.1.1.1 j.1.1.1) :
    exteriorResponse q i j = 0 := by
  unfold exteriorResponse
  rw [Finset.sum_eq_zero, neg_zero]
  intro k _
  have hk : axialK k.1 j = 0 :=
    by_contra fun hn => (not_lt_of_ge (axialK_range_two k.1 j hn)) (h k)
  rw [hk, mul_zero]

/-- If two exterior chart fields differ at only one free coordinate, the
reference mean changes by exactly that coordinate difference times the
response coefficient. -/
theorem mE_sub_eq_single_exteriorResponse (β : ℝ) (q : Block d N)
    (e e' : EL d s N q → SU2) (i : FreeIdxB d s N q) (j : FreeIdx d s N)
    (h : ∀ k, k ≠ j → extU β q e k = extU β q e' k) :
    mE β q e i - mE β q e' i =
      exteriorResponse q i j * (extU β q e j - extU β q e' j) := by
  classical
  rw [mE_eq_sum_exteriorResponse β q e i, mE_eq_sum_exteriorResponse β q e' i,
    ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  apply Finset.sum_eq_single j
  · intro k _ hk
    rw [h k hk, sub_self, mul_zero]
  · simp

/-- Exponential sensitivity of the Stage 9 mean to a change of one exterior
chart coordinate. -/
theorem mE_sub_abs_le_single_exteriorResponse (hs : 2 ≤ s) (hd : 2 ≤ d)
    (β : ℝ) (q : Block d N) (e e' : EL d s N q → SU2)
    (i : FreeIdxB d s N q) (j : FreeIdx d s N)
    (h : ∀ k, k ≠ j → extU β q e k = extU β q e' k) :
    |mE β q e i - mE β q e' i| ≤
      (2 / coercLoc d s) * (16 * d * (s : ℝ) ^ 2) *
        Real.exp (-(blockCTRate d s * ((tdist i.1.1.1.1 j.1.1.1 - 2) / s))) *
        |extU β q e j - extU β q e' j| := by
  rw [mE_sub_eq_single_exteriorResponse β q e e' i j h, abs_mul]
  exact mul_le_mul_of_nonneg_right (exteriorResponse_abs_le hs hd q i j) (abs_nonneg _)

/-- A common volume-independent row sum for the exterior response. -/
noncomputable def exteriorResponseRowBound (d s : ℕ) : ℝ :=
  (2 / coercLoc d s) * (3 * (d : ℝ) * (s : ℝ) ^ d) * (16 * d * (s : ℝ) ^ 2)

theorem exteriorResponseRowBound_nonneg {d s : ℕ} (hs : 2 ≤ s) (hd : 2 ≤ d) :
    0 ≤ exteriorResponseRowBound d s := by
  have := coercLoc_pos hs hd
  unfold exteriorResponseRowBound
  positivity

theorem sum_abs_exteriorResponse_le (hs : 2 ≤ s) (hd : 2 ≤ d)
    (q : Block d N) (i : FreeIdxB d s N q) :
    (∑ j : FreeIdx d s N, |exteriorResponse q i j|) ≤ exteriorResponseRowBound d s := by
  let A := 2 / coercLoc d s
  let B := 16 * (d : ℝ) * (s : ℝ) ^ 2
  have hc := coercLoc_pos hs hd
  have hA : 0 ≤ A := (div_pos (by norm_num) hc).le
  have hInv (k : FreeIdxB d s N q) : |((Kq d s N q)⁻¹) i k| ≤ A := by
    refine (Kq_inv_decay hs hd q i k).trans ?_
    have hη := (blockCTRate_pos hs hd).le
    have hdistance := tdist_nonneg i.1.1.1.1 k.1.1.1.1
    have hexp : Real.exp (-(blockCTRate d s * (tdist i.1.1.1.1 k.1.1.1.1 / s))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    exact (mul_le_mul_of_nonneg_left hexp hA).trans_eq (mul_one _)
  have hCard : (Fintype.card (FreeIdxB d s N q) : ℝ) ≤ 3 * (d : ℝ) * (s : ℝ) ^ d := by
    rw [card_FreeIdxB q, Nat.cast_mul, Nat.cast_ofNat, mul_comm _ (3 : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (card_BL_le q) (by norm_num)
  calc
    _ ≤ ∑ j : FreeIdx d s N, ∑ k : FreeIdxB d s N q,
        |((Kq d s N q)⁻¹) i k| * |axialK k.1 j| := by
      refine Finset.sum_le_sum fun j _ => ?_
      simpa only [exteriorResponse, abs_neg, abs_mul] using
        Finset.abs_sum_le_sum_abs
          (fun k : FreeIdxB d s N q => ((Kq d s N q)⁻¹) i k * axialK k.1 j) Finset.univ
    _ = ∑ k : FreeIdxB d s N q, |((Kq d s N q)⁻¹) i k| * ∑ j : FreeIdx d s N, |axialK k.1 j| := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ _k : FreeIdxB d s N q, A * B :=
      Finset.sum_le_sum fun k _ => mul_le_mul (hInv k) (axialK_abs_row_sum_le k.1)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _) hA
    _ = (Fintype.card (FreeIdxB d s N q) : ℝ) * (A * B) := by simp
    _ ≤ (3 * (d : ℝ) * (s : ℝ) ^ d) * (A * B) :=
      mul_le_mul_of_nonneg_right hCard (mul_nonneg hA (by dsimp [B]; positivity))
    _ = _ := by dsimp [exteriorResponseRowBound, A, B]; ring

/-- Extension of the active quadratic coordinates by zero on the frozen coordinates. -/
noncomputable def axialPrincipalZeroExtend (p : FreeIdx d s N → Prop) [DecidablePred p]
    (y : Subtype p → ℝ) : FreeIdx d s N → ℝ :=
  fun j => if h : p j then y ⟨j, h⟩ else 0

private theorem axialPrincipalZeroExtend_dot (p : FreeIdx d s N → Prop) [DecidablePred p]
    (y : Subtype p → ℝ) (u : FreeIdx d s N → ℝ) :
    axialPrincipalZeroExtend p y ⬝ᵥ u = ∑ j : Subtype p, y j * u j.1 := by
  unfold dotProduct
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  simp [axialPrincipalZeroExtend, Subtype.prop]
  exact Finset.sum_eq_zero fun j _ => by simp [j.2]

private theorem axialPrincipalZeroExtend_quad (p : FreeIdx d s N → Prop) [DecidablePred p]
    (y : Subtype p → ℝ) :
    axialPrincipalZeroExtend p y ⬝ᵥ (axialK *ᵥ axialPrincipalZeroExtend p y) =
      y ⬝ᵥ (axialKPrincipal p *ᵥ y) := by
  rw [axialPrincipalZeroExtend_dot]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  change (fun j => axialK i.1 j) ⬝ᵥ axialPrincipalZeroExtend p y =
    ∑ j : Subtype p, axialK i.1 j.1 * y j
  rw [dotProduct_comm, axialPrincipalZeroExtend_dot]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Mean of the axial principal Gaussian in the presence of frozen coordinates
represented by the ambient vector `e`, with zero values on active coordinates. -/
noncomputable def axialPrincipalMean (p : FreeIdx d s N → Prop) [DecidablePred p]
    (e : FreeIdx d s N → ℝ) : Subtype p → ℝ :=
  ((axialKPrincipal p)⁻¹) *ᵥ (fun i => -(axialK *ᵥ e) i.1)

theorem axialKPrincipal_posDef (p : FreeIdx d s N → Prop) [DecidablePred p] :
    (axialKPrincipal p).PosDef :=
  axialK_posDef.submatrix Subtype.val_injective

private theorem axialKPrincipal_mul_mean (p : FreeIdx d s N → Prop) [DecidablePred p]
    (e : FreeIdx d s N → ℝ) :
    axialKPrincipal p *ᵥ axialPrincipalMean p e = fun i => -(axialK *ᵥ e) i.1 := by
  rw [axialPrincipalMean, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (axialKPrincipal_posDef p).det_pos.ne'.isUnit, Matrix.one_mulVec]

/-- Completing the exact axial square for any active subset leaves the
same frozen vector and shifts the principal Gaussian by `axialPrincipalMean`. -/
theorem axialPrincipal_complete_square (p : FreeIdx d s N → Prop) [DecidablePred p]
    (y : Subtype p → ℝ) (e : FreeIdx d s N → ℝ) :
    let Y := axialPrincipalZeroExtend p y + e
    let M := axialKPrincipal p
    let m := axialPrincipalMean p e
    (1 / 2 : ℝ) * (Y ⬝ᵥ (axialK *ᵥ Y)) - (1 / 2 : ℝ) * (e ⬝ᵥ (axialK *ᵥ e)) =
      (1 / 2 : ℝ) * ((y - m) ⬝ᵥ (M *ᵥ (y - m))) - (1 / 2 : ℝ) * (m ⬝ᵥ (M *ᵥ m)) := by
  dsimp only
  have hSymm : (axialKPrincipal p).transpose = axialKPrincipal p := by
    simp [axialKPrincipal, Matrix.transpose_submatrix, axialK_transpose]
  rw [quad_add _ axialK_transpose, axialPrincipalZeroExtend_quad, axialPrincipalZeroExtend_dot,
    quad_sub _ hSymm, axialKPrincipal_mul_mean]
  have hCross : y ⬝ᵥ (fun i => -(axialK *ᵥ e) i.1) = -∑ i : Subtype p, y i * (axialK *ᵥ e) i.1 := by
    simp only [dotProduct, mul_neg, Finset.sum_neg_distrib]
  rw [hCross]
  ring

theorem axialPrincipalMean_eq_sum_exterior (p : FreeIdx d s N → Prop) [DecidablePred p]
    (e : FreeIdx d s N → ℝ) (i : Subtype p) :
    axialPrincipalMean p e i = ∑ j : FreeIdx d s N, axialPrincipalResponse p i j * e j := by
  simp only [axialPrincipalMean, Matrix.mulVec, dotProduct, axialPrincipalResponse, mul_neg, neg_mul,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Exact shift under one changed exterior coordinate in the arbitrary principal Gaussian. -/
theorem axialPrincipalMean_sub_eq_single_exterior (p : FreeIdx d s N → Prop) [DecidablePred p]
    (e e' : FreeIdx d s N → ℝ) (i : Subtype p) (j : FreeIdx d s N)
    (h : ∀ k, k ≠ j → e k = e' k) :
    axialPrincipalMean p e i - axialPrincipalMean p e' i =
      axialPrincipalResponse p i j * (e j - e' j) := by
  classical
  rw [axialPrincipalMean_eq_sum_exterior, axialPrincipalMean_eq_sum_exterior,
    ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  apply Finset.sum_eq_single j
  · intro k _ hk
    rw [h k hk, sub_self, mul_zero]
  · simp

/-- The normalized principal Gaussian for a frozen exterior vector. -/
noncomputable def axialPrincipalGaussian (p : FreeIdx d s N → Prop) [DecidablePred p]
    (e : FreeIdx d s N → ℝ) : Measure (EuclideanSpace ℝ (Subtype p)) :=
  multivariateGaussian (WithLp.toLp 2 (axialPrincipalMean p e)) (axialKPrincipal p)⁻¹

/-- The exact Lebesgue density of the shifted principal Gaussian. -/
theorem axialPrincipalGaussian_eq_withDensity (p : FreeIdx d s N → Prop) [DecidablePred p]
    (e : FreeIdx d s N → ℝ) :
    axialPrincipalGaussian p e = volume.withDensity fun y =>
      ENNReal.ofReal (gaussPDFMat ((axialKPrincipal p)⁻¹) (y - WithLp.toLp 2 (axialPrincipalMean p e))) := by
  rw [axialPrincipalGaussian, multivariateGaussian_shift,
    multivariateGaussian_eq_withDensity (axialKPrincipal_posDef p).inv]
  exact withDensity_map_add _ _ (ENNReal.measurable_ofReal.comp (measurable_gaussPDFMat _))

/-- The two shifted principal Gaussian laws differ by translation by the
difference of their exact means. -/
theorem map_add_axialPrincipalGaussian_eq (p : FreeIdx d s N → Prop) [DecidablePred p]
    (e e' : FreeIdx d s N → ℝ) :
    (axialPrincipalGaussian p e).map
      (fun y => y + (WithLp.toLp 2 (axialPrincipalMean p e') -
        WithLp.toLp 2 (axialPrincipalMean p e))) = axialPrincipalGaussian p e' := by
  let m := WithLp.toLp 2 (axialPrincipalMean p e)
  let m' := WithLp.toLp 2 (axialPrincipalMean p e')
  unfold axialPrincipalGaussian
  rw [multivariateGaussian_shift m, multivariateGaussian_shift m']
  have hm : Measurable (fun y : EuclideanSpace ℝ (Subtype p) => y + (m' - m)) :=
    measurable_id.add_const _
  change Measure.map (fun y => y + (m' - m))
    (Measure.map (fun z => m + z) (multivariateGaussian 0 (axialKPrincipal p)⁻¹)) = _
  rw [Measure.map_map hm (measurable_const_add m)]
  congr 1
  funext y
  change m + y + (m' - m) = m' + y
  abel

/-- The real log density of the normalized principal Gaussian in its active chart. -/
noncomputable def axialPrincipalGaussianLogDensity (p : FreeIdx d s N → Prop) [DecidablePred p]
    (e : FreeIdx d s N → ℝ) (y : Subtype p → ℝ) : ℝ :=
  Real.log (gaussPDFMat ((axialKPrincipal p)⁻¹)
    (WithLp.toLp 2 (y - axialPrincipalMean p e)))

private theorem axialPrincipalGaussianLogDensity_eq (p : FreeIdx d s N → Prop) [DecidablePred p]
    (e : FreeIdx d s N → ℝ) (y : Subtype p → ℝ) :
    let M := axialKPrincipal p
    let m := axialPrincipalMean p e
    axialPrincipalGaussianLogDensity p e y =
      Real.log ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card (Subtype p) *
        (Real.sqrt M⁻¹.det)⁻¹) -
      (1 / 2 : ℝ) * ((y - m) ⬝ᵥ (M *ᵥ (y - m))) := by
  dsimp only [axialPrincipalGaussianLogDensity, gaussPDFMat]
  have hP : 0 < ((axialKPrincipal p)⁻¹).det := (axialKPrincipal_posDef p).inv.det_pos
  have hInv : ((axialKPrincipal p)⁻¹)⁻¹ = axialKPrincipal p :=
    Matrix.nonsing_inv_nonsing_inv _ (axialKPrincipal_posDef p).det_pos.ne'.isUnit
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, hInv]
  ring

/-- The exact ratio of two principal Gaussian densities is the axial
energy difference with the same fixed exterior added to both fillings. -/
theorem axialPrincipalGaussianLogDensity_sub_eq_axial_energy (p : FreeIdx d s N → Prop) [DecidablePred p]
    (e : FreeIdx d s N → ℝ) (y z : Subtype p → ℝ) :
    let Y := axialPrincipalZeroExtend p y + e
    let Z := axialPrincipalZeroExtend p z + e
    axialPrincipalGaussianLogDensity p e y - axialPrincipalGaussianLogDensity p e z =
      -((1 / 2 : ℝ) * (Y ⬝ᵥ (axialK *ᵥ Y)) - (1 / 2 : ℝ) * (Z ⬝ᵥ (axialK *ᵥ Z))) := by
  dsimp only
  rw [axialPrincipalGaussianLogDensity_eq, axialPrincipalGaussianLogDensity_eq]
  linarith only [axialPrincipal_complete_square p y e, axialPrincipal_complete_square p z e]

/-- The second difference of Gaussian log densities is constant on the
active chart for an affine change of one frozen exterior coordinate. -/
theorem axialPrincipalGaussianLogDensity_secondDifference
    (q : FreeIdx d s N → Prop) [DecidablePred q]
    (e : FreeIdx d s N → ℝ) (j : FreeIdx d s N) (u v : ℝ) (y : Subtype q → ℝ) :
    let G (t : ℝ) := axialPrincipalGaussianLogDensity q (Function.update e j t) y
    let b := axialPrincipalMean q (Function.update e j u) - axialPrincipalMean q (Function.update e j v)
    2 * G u - G v - G (2 * u - v) = b ⬝ᵥ (axialKPrincipal q *ᵥ b) := by
  let P := axialKPrincipal q
  let m (t : ℝ) := axialPrincipalMean q (Function.update e j t)
  let b := m u - m v
  let z := y - m v
  have hAffine (t : ℝ) (k : Subtype q) :
      (m t - m v) k = axialPrincipalResponse q k j * (t - v) := by
    simpa only [m, Pi.sub_apply, Function.update_self] using
      axialPrincipalMean_sub_eq_single_exterior q (Function.update e j t) (Function.update e j v)
        k j (fun i hi => by rw [Function.update_of_ne hi, Function.update_of_ne hi])
  have h₂ : m (2 * u - v) - m v = b + b := by
    funext k
    rw [hAffine]
    change _ = (m u - m v) k + (m u - m v) k
    rw [hAffine]
    ring
  have hu : y - m u = z - b := by dsimp [z, b]; abel
  have h₂u : y - m (2 * u - v) = z - (b + b) := by
    rw [← h₂]
    dsimp [z]
    abel
  dsimp only
  rw [axialPrincipalGaussianLogDensity_eq, axialPrincipalGaussianLogDensity_eq,
    axialPrincipalGaussianLogDensity_eq]
  change 2 * (_ - 1 / 2 * ((y - m u) ⬝ᵥ (P *ᵥ (y - m u)))) -
    (_ - 1 / 2 * (z ⬝ᵥ (P *ᵥ z))) -
    (_ - 1 / 2 * ((y - m (2 * u - v)) ⬝ᵥ (P *ᵥ (y - m (2 * u - v))))) = b ⬝ᵥ (P *ᵥ b)
  rw [hu, h₂u]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_add, dotProduct_sub, sub_dotProduct,
    dotProduct_add, add_dotProduct]
  ring

#print axioms axialPrincipalGaussianLogDensity_secondDifference

/-- A single exterior change has an exact normalized likelihood. Its
centered second moment is controlled by the precision energy of the
difference in principal means. -/
theorem axialPrincipalGaussian_likelihood_secondMoment
    (q : FreeIdx d s N → Prop) [DecidablePred q]
    (e : FreeIdx d s N → ℝ) (j : FreeIdx d s N) (u v : ℝ) :
    let X := EuclideanSpace ℝ (Subtype q)
    let Q (t : ℝ) := axialPrincipalGaussian q (Function.update e j t)
    let G (t : ℝ) (y : X) := axialPrincipalGaussianLogDensity q (Function.update e j t) y.ofLp
    let b := axialPrincipalMean q (Function.update e j u) - axialPrincipalMean q (Function.update e j v)
    let w (y : X) := Real.exp (G u y - G v y)
    Q u = (Q v).withDensity (fun y => ENNReal.ofReal (w y)) ∧
      Integrable w (Q v) ∧ Integrable (fun y => (w y - 1) ^ 2) (Q v) ∧
      (∫ y, (w y - 1) ^ 2 ∂(Q v)) = Real.exp (b ⬝ᵥ (axialKPrincipal q *ᵥ b)) - 1 := by
  let X := EuclideanSpace ℝ (Subtype q)
  let Q (t : ℝ) := axialPrincipalGaussian q (Function.update e j t)
  let G (t : ℝ) (y : X) := axialPrincipalGaussianLogDensity q (Function.update e j t) y.ofLp
  let b := axialPrincipalMean q (Function.update e j u) - axialPrincipalMean q (Function.update e j v)
  let B := b ⬝ᵥ (axialKPrincipal q *ᵥ b)
  let w (y : X) := Real.exp (G u y - G v y)
  letI (t : ℝ) : IsProbabilityMeasure (Q t) := by unfold Q axialPrincipalGaussian; infer_instance
  have hQ (t : ℝ) : Q t = volume.withDensity (fun y => ENNReal.ofReal (Real.exp (G t y))) := by
    unfold Q
    rw [axialPrincipalGaussian_eq_withDensity]
    congr 1
    funext y
    unfold G axialPrincipalGaussianLogDensity
    rw [Real.exp_log (gaussPDFMat_pos _ (axialKPrincipal_posDef _).inv _)]
    rfl
  have hG (t : ℝ) : Measurable (G t) := by
    change Measurable (fun y : X => Real.log (gaussPDFMat _ (y -
      WithLp.toLp 2 (axialPrincipalMean q (Function.update e j t)))))
    exact Real.measurable_log.comp ((measurable_gaussPDFMat _).comp (measurable_id.sub_const _))
  have hw : Measurable w := Real.measurable_exp.comp ((hG u).sub (hG v))
  have hW1 : (Q v).withDensity (fun y => ENNReal.ofReal (w y)) = Q u := by
    rw [hQ v, hQ u, ← withDensity_mul (f := fun y => ENNReal.ofReal (Real.exp (G v y)))
      (g := fun y => ENNReal.ofReal (w y)) volume (Real.measurable_exp.comp (hG v)).ennreal_ofReal
      hw.ennreal_ofReal]
    congr 1
    funext y
    change ENNReal.ofReal (Real.exp (G v y)) * ENNReal.ofReal (w y) =
      ENNReal.ofReal (Real.exp (G u y))
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    dsimp only [w]
    rw [← Real.exp_add, add_sub_cancel]
  have hW2 : (Q v).withDensity (fun y => ENNReal.ofReal (w y ^ 2)) =
      ENNReal.ofReal (Real.exp B) • Q (2 * u - v) := by
    rw [hQ v, hQ (2 * u - v), ← withDensity_mul (f := fun y => ENNReal.ofReal (Real.exp (G v y)))
      (g := fun y => ENNReal.ofReal (w y ^ 2)) volume (Real.measurable_exp.comp (hG v)).ennreal_ofReal
      (hw.pow_const 2).ennreal_ofReal, ← withDensity_smul _
      (f := fun y => ENNReal.ofReal (Real.exp (G (2 * u - v) y)))
      (Real.measurable_exp.comp (hG (2 * u - v))).ennreal_ofReal]
    congr 1
    funext y
    change ENNReal.ofReal (Real.exp (G v y)) * ENNReal.ofReal (w y ^ 2) =
      ENNReal.ofReal (Real.exp B) * ENNReal.ofReal (Real.exp (G (2 * u - v) y))
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    dsimp only [w]
    rw [pow_two, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    have h := axialPrincipalGaussianLogDensity_secondDifference q e j u v y.ofLp
    change 2 * G u y - G v y - G (2 * u - v) y = B at h
    congr 2
    linarith only [h]
  have hMom {f : X → ℝ} (hf : Measurable f) (hf₀ : ∀ y, 0 ≤ f y) {c : ℝ} (hc : 0 ≤ c)
      (h : (Q v).withDensity (fun y => ENNReal.ofReal (f y)) Set.univ = ENNReal.ofReal c) :
      Integrable f (Q v) ∧ (∫ y, f y ∂(Q v)) = c := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h
    have hi : Integrable f (Q v) := ⟨hf.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf₀)).mpr (h ▸ ENNReal.ofReal_lt_top)⟩
    have hEq := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf₀)
    exact ⟨hi, by
      rw [h] at hEq
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf₀) hc).mp hEq⟩
  have hwI := hMom hw (fun _ => Real.exp_nonneg _) zero_le_one (by rw [hW1, measure_univ, ENNReal.ofReal_one])
  have hwII := hMom (hw.pow_const 2) (fun _ => sq_nonneg _) (Real.exp_nonneg B) (by
    rw [hW2, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one])
  have hPow : (fun y => (w y - 1) ^ 2) =
      fun y => w y ^ 2 - 2 * w y + 1 := by
    funext y
    ring
  have h2 : Integrable (fun y => 2 * w y) (Q v) := hwI.1.const_mul 2
  refine ⟨hW1.symm, hwI.1, hPow ▸ ?_, ?_⟩
  · exact (hwII.1.sub h2).add (integrable_const 1)
  · have hPlus : (∫ y, w y ^ 2 - 2 * w y + 1 ∂(Q v)) =
        (∫ y, w y ^ 2 - 2 * w y ∂(Q v)) + ∫ _ : X, (1 : ℝ) ∂(Q v) :=
      integral_add (hwII.1.sub h2) (integrable_const 1)
    have hMinus : (∫ y, w y ^ 2 - 2 * w y ∂(Q v)) =
        (∫ y, w y ^ 2 ∂(Q v)) - ∫ y, 2 * w y ∂(Q v) := integral_sub hwII.1 h2
    change (∫ y, (w y - 1) ^ 2 ∂(Q v)) = Real.exp B - 1
    rw [hPow, hPlus, hMinus, integral_const_mul, hwI.2, hwII.2,
      integral_const, probReal_univ, one_smul]
    ring

#print axioms axialPrincipalGaussian_likelihood_secondMoment


/-- The energy of the exterior-induced principal mean shift is bounded by
the energy of the changed axial coordinate. The bound is independent of
the active set and total torus size. -/
theorem axialPrincipalMean_exterior_step_energy_le
    (q : FreeIdx d s N → Prop) [DecidablePred q]
    (e : FreeIdx d s N → ℝ) (j : FreeIdx d s N) (u v : ℝ) :
    let b := axialPrincipalMean q (Function.update e j u) - axialPrincipalMean q (Function.update e j v)
    0 ≤ b ⬝ᵥ (axialKPrincipal q *ᵥ b) ∧
      b ⬝ᵥ (axialKPrincipal q *ᵥ b) ≤ (16 * d * (s : ℝ) ^ 2) * (u - v) ^ 2 := by
  let b := axialPrincipalMean q (Function.update e j u) - axialPrincipalMean q (Function.update e j v)
  let ξ : FreeIdx d s N → ℝ := fun i => if i = j then u - v else 0
  have h0 : axialPrincipalMean q (0 : FreeIdx d s N → ℝ) = 0 := by
    unfold axialPrincipalMean
    rw [Matrix.mulVec_zero]
    have hz : (fun i : Subtype q => -(0 : FreeIdx d s N → ℝ) i.1) = 0 := by
      funext i
      simp
    rw [hz, Matrix.mulVec_zero]
  have hb : b = axialPrincipalMean q ξ := by
    funext i
    have h := axialPrincipalMean_sub_eq_single_exterior q (Function.update e j u)
      (Function.update e j v) i j (fun k hk => by rw [Function.update_of_ne hk, Function.update_of_ne hk])
    have hξ := axialPrincipalMean_sub_eq_single_exterior q ξ 0 i j
      (fun k hk => by simp only [ξ, if_neg hk, Pi.zero_apply])
    change axialPrincipalMean q (Function.update e j u) i -
      axialPrincipalMean q (Function.update e j v) i = _
    rw [h, Function.update_self, Function.update_self]
    simpa only [h0, Pi.zero_apply, sub_zero, ξ, if_pos rfl] using hξ.symm
  have hξmul (i : FreeIdx d s N) : (axialK *ᵥ ξ) i = axialK i j * (u - v) := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · simp [ξ]
    · intro k _ hk
      simp [ξ, hk]
    · simp
  have hξq : ξ ⬝ᵥ (axialK *ᵥ ξ) = axialK j j * (u - v) ^ 2 := by
    rw [dotProduct, Finset.sum_eq_single j]
    · rw [hξmul]
      simp only [ξ, if_pos rfl]
      ring
    · intro k _ hk
      simp [ξ, hk]
    · simp
  have hj : axialK j j ≤ 16 * d * (s : ℝ) ^ 2 := by
    refine (le_abs_self _).trans ?_
    exact (Finset.single_le_sum (fun i _ => abs_nonneg (axialK j i)) (Finset.mem_univ j)).trans
      (axialK_abs_row_sum_le j)
  have hNonneg : 0 ≤ b ⬝ᵥ (axialKPrincipal q *ᵥ b) :=
    (axialKPrincipal_posDef q).posSemidef.dotProduct_mulVec_nonneg b
  have hTot :
      0 ≤ (axialPrincipalZeroExtend q b + ξ) ⬝ᵥ (axialK *ᵥ (axialPrincipalZeroExtend q b + ξ)) :=
    axialK_posDef.posSemidef.dotProduct_mulVec_nonneg _
  have hComplete := axialPrincipal_complete_square q b ξ
  change (1 / 2 : ℝ) *
      ((axialPrincipalZeroExtend q b + ξ) ⬝ᵥ (axialK *ᵥ (axialPrincipalZeroExtend q b + ξ))) -
      (1 / 2 : ℝ) * (ξ ⬝ᵥ (axialK *ᵥ ξ)) =
    (1 / 2 : ℝ) * ((b - axialPrincipalMean q ξ) ⬝ᵥ (axialKPrincipal q *ᵥ (b - axialPrincipalMean q ξ))) -
      (1 / 2 : ℝ) * (axialPrincipalMean q ξ ⬝ᵥ (axialKPrincipal q *ᵥ axialPrincipalMean q ξ)) at hComplete
  rw [← hb, sub_self, Matrix.mulVec_zero, dotProduct_zero] at hComplete
  refine ⟨hNonneg, ?_⟩
  calc
    _ ≤ ξ ⬝ᵥ (axialK *ᵥ ξ) := by linarith only [hComplete, hTot]
    _ = axialK j j * (u - v) ^ 2 := hξq
    _ ≤ _ := mul_le_mul_of_nonneg_right hj (sq_nonneg (u - v))

#print axioms axialPrincipalMean_exterior_step_energy_le
/-- The unconditioned principal Gaussian increment for a coordinatewise
Lipschitz test is the weighted response of its translated mean. -/
theorem abs_integral_axialPrincipalGaussian_step_le
    (q : FreeIdx d s N → Prop) [DecidablePred q]
    (e : FreeIdx d s N → ℝ) (j : FreeIdx d s N) (u v : ℝ)
    (F : EuclideanSpace ℝ (Subtype q) → ℝ) (hF : Measurable F)
    {B : ℝ} (hB : ∀ y, |F y| ≤ B) (L : Subtype q → ℝ)
    (hLip : ∀ y z : EuclideanSpace ℝ (Subtype q),
      |F y - F z| ≤ ∑ k, L k * |y.ofLp k - z.ofLp k|) :
    let Q (t : ℝ) := axialPrincipalGaussian q (Function.update e j t)
    |(∫ y, F y ∂(Q u)) - ∫ y, F y ∂(Q v)| ≤
      (∑ k, L k * |axialPrincipalResponse q k j|) * |u - v| := by
  let X := EuclideanSpace ℝ (Subtype q)
  let Q (t : ℝ) := axialPrincipalGaussian q (Function.update e j t)
  let b : X := WithLp.toLp 2 (axialPrincipalMean q (Function.update e j u)) -
    WithLp.toLp 2 (axialPrincipalMean q (Function.update e j v))
  letI : IsProbabilityMeasure (Q v) := by unfold Q axialPrincipalGaussian; infer_instance
  have hb (k : Subtype q) : b.ofLp k = axialPrincipalResponse q k j * (u - v) := by
    change axialPrincipalMean q (Function.update e j u) k -
      axialPrincipalMean q (Function.update e j v) k = _
    simpa only [Function.update_self] using axialPrincipalMean_sub_eq_single_exterior q
      (Function.update e j u) (Function.update e j v) k j
      (fun i hi => by rw [Function.update_of_ne hi, Function.update_of_ne hi])
  have hm : (Q v).map (fun y => y + b) = Q u := map_add_axialPrincipalGaussian_eq q _ _
  have hTest (x : X) : |F (x + b) - F x| ≤ (∑ k, L k * |axialPrincipalResponse q k j|) * |u - v| := by
    refine (hLip (x + b) x).trans_eq ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hh : (x + b).ofLp k - x.ofLp k = b.ofLp k := by
      change x.ofLp k + b.ofLp k - x.ofLp k = _
      ring
    rw [hh, hb, abs_mul, mul_assoc]
  have hMeas : Measurable (fun x : X => x + b) := measurable_id.add_const b
  have hG : Integrable (fun x => F (x + b)) (Q v) :=
    Integrable.of_bound (hF.comp hMeas).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hB (x + b))
  have hBase : Integrable F (Q v) :=
    Integrable.of_bound hF.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hB x)
  change |(∫ y, F y ∂(Q u)) - ∫ y, F y ∂(Q v)| ≤ _
  rw [← hm, integral_map hMeas.aemeasurable hF.aestronglyMeasurable, ← integral_sub hG hBase]
  refine abs_integral_le_integral_abs.trans ?_
  have h := integral_mono (hG.sub hBase).abs (integrable_const _) hTest
  simpa only [Pi.sub_apply, integral_const, probReal_univ, one_smul] using h

#print axioms abs_integral_axialPrincipalGaussian_step_le

/-- The full one-coordinate principal Gaussian response of a
coordinatewise Lipschitz test decays with the distance of its coordinates
from the perturbed exterior coordinate. -/
theorem abs_integral_axialPrincipalGaussian_step_le_exponential
    (hs : 2 ≤ s) (hd : 2 ≤ d)
    (q : FreeIdx d s N → Prop) [DecidablePred q]
    (e : FreeIdx d s N → ℝ) (j : FreeIdx d s N) (u v : ℝ)
    (F : EuclideanSpace ℝ (Subtype q) → ℝ) (hF : Measurable F)
    {B : ℝ} (hB : ∀ y, |F y| ≤ B) (L : Subtype q → ℝ) (hL : ∀ k, 0 ≤ L k)
    (hLip : ∀ y z : EuclideanSpace ℝ (Subtype q),
      |F y - F z| ≤ ∑ k, L k * |y.ofLp k - z.ofLp k|) :
    let Q (t : ℝ) := axialPrincipalGaussian q (Function.update e j t)
    |(∫ y, F y ∂(Q u)) - ∫ y, F y ∂(Q v)| ≤
      ((2 / coercLoc d s) * (16 * d * (s : ℝ) ^ 2) *
        ∑ k, L k * Real.exp (-(blockCTRate d s * ((tdist k.1.1.1.1 j.1.1.1 - 2) / s)))) * |u - v| := by
  refine (abs_integral_axialPrincipalGaussian_step_le q e j u v F hF hB L hLip).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  exact (mul_le_mul_of_nonneg_left (axialPrincipalResponse_abs_le hs hd q k j) (hL k)).trans_eq
    (by ring)

/-- The square-root likelihood second moment is linear in the exterior
displacement, with a size-free multiplier from the axial energy. -/
theorem sqrt_axialPrincipalGaussian_likelihood_variance_le
    (q : FreeIdx d s N → Prop) [DecidablePred q]
    (e : FreeIdx d s N → ℝ) (j : FreeIdx d s N) (u v : ℝ) :
    let b := axialPrincipalMean q (Function.update e j u) - axialPrincipalMean q (Function.update e j v)
    let J := b ⬝ᵥ (axialKPrincipal q *ᵥ b)
    let C := (16 * d * (s : ℝ) ^ 2)
    Real.sqrt (Real.exp J - 1) ≤ |u - v| * Real.sqrt (C * Real.exp (C * (u - v) ^ 2)) := by
  let b := axialPrincipalMean q (Function.update e j u) - axialPrincipalMean q (Function.update e j v)
  let J := b ⬝ᵥ (axialKPrincipal q *ᵥ b)
  let C := (16 * d * (s : ℝ) ^ 2)
  let T := C * (u - v) ^ 2
  have hJ : J ≤ T := (axialPrincipalMean_exterior_step_energy_le q e j u v).2
  have hExp : Real.exp T - 1 ≤ T * Real.exp T := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-T)) (Real.exp_nonneg T)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith only [h]
  change Real.sqrt (Real.exp J - 1) ≤ |u - v| * Real.sqrt (C * Real.exp T)
  calc
    _ ≤ Real.sqrt (T * Real.exp T) := Real.sqrt_le_sqrt
      ((sub_le_sub_right (Real.exp_le_exp.mpr hJ) 1).trans hExp)
    _ = _ := by
      rw [show T * Real.exp T = (u - v) ^ 2 * (C * Real.exp T) by dsimp only [T]; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

#print axioms abs_integral_axialPrincipalGaussian_step_le_exponential
#print axioms sqrt_axialPrincipalGaussian_likelihood_variance_le


theorem axialKPrincipal_inv_diag_le (hs : 2 ≤ s) (hd : 2 ≤ d)
    (p : FreeIdx d s N → Prop) [DecidablePred p] (i : Subtype p) :
    ((axialKPrincipal p)⁻¹) i i ≤ 1 / coercLoc d s :=
  inv_diag_le_of_coercive _ (axialKPrincipal_posDef p).det_pos.ne'.isUnit
    (coercLoc_pos hs hd) (axialKPrincipal_coercive p) i

theorem axialPrincipalGaussian_map_centered_coord (p : FreeIdx d s N → Prop) [DecidablePred p]
    (e : FreeIdx d s N → ℝ) (i : Subtype p) :
    (axialPrincipalGaussian p e).map
      (fun y : EuclideanSpace ℝ (Subtype p) => y.ofLp i - axialPrincipalMean p e i) =
      gaussianReal 0 (((axialKPrincipal p)⁻¹) i i).toNNReal := by
  have h := measurePreserving_eval_multivariateGaussian
    (μ := WithLp.toLp 2 (axialPrincipalMean p e)) (axialKPrincipal_posDef p).inv.posSemidef (i := i)
  have hMap := h.map_eq
  change (axialPrincipalGaussian p e).map (fun y : EuclideanSpace ℝ (Subtype p) => y.ofLp i) =
    gaussianReal (axialPrincipalMean p e i) (((axialKPrincipal p)⁻¹) i i).toNNReal at hMap
  have hEval : Measurable (fun y : EuclideanSpace ℝ (Subtype p) => y.ofLp i) :=
    (EuclideanSpace.proj i).continuous.measurable
  have hSub : Measurable (fun x : ℝ => x - axialPrincipalMean p e i) := measurable_id.sub_const _
  rw [show (fun y : EuclideanSpace ℝ (Subtype p) => y.ofLp i - axialPrincipalMean p e i) =
      (· - axialPrincipalMean p e i) ∘ (fun y => y.ofLp i) from rfl,
    ← Measure.map_map hSub hEval, hMap, gaussianReal_map_sub_const, sub_self]

private theorem gaussianReal_abs_tail_le_of_variance_le (v : ℝ≥0) {c r : ℝ}
    (hc : 0 < c) (hr : 0 ≤ r) (hVar : (v : ℝ) ≤ 1 / c) :
    gaussianReal 0 v {x | r < |x|} ≤ ENNReal.ofReal (2 * Real.exp (-(c * r ^ 2 / 2))) := by
  let μ := gaussianReal 0 v
  let t := c * r
  let C := Real.exp (-(c * r ^ 2 / 2))
  have ht : 0 ≤ t := mul_nonneg hc.le hr
  have hVarMul : (v : ℝ) * c ≤ 1 := (le_div_iff₀ hc).mp hVar
  have hExponent : -(t * r) + (v : ℝ) * t ^ 2 / 2 ≤ -(c * r ^ 2 / 2) := by
    have hm := mul_le_mul_of_nonneg_right hVarMul (mul_nonneg hc.le (sq_nonneg r))
    dsimp only [t]
    nlinarith only [hm]
  have hP := measure_ge_le_exp_mul_mgf (μ := μ) (X := id) r ht (integrable_exp_mul_gaussianReal t)
  have hM := measure_le_le_exp_mul_mgf (μ := μ) (X := id) (-r) (neg_nonpos.mpr ht)
    (integrable_exp_mul_gaussianReal (-t))
  have hPlus : μ.real {x | r ≤ x} ≤ C := by
    rw [show C = Real.exp (-(c * r ^ 2 / 2)) from rfl]
    have h : μ.real {x | r ≤ x} ≤ Real.exp (-(t * r) + (v : ℝ) * t ^ 2 / 2) := by
      simpa [μ, mgf_id_gaussianReal, ← Real.exp_add, neg_mul] using hP
    exact h.trans (Real.exp_le_exp.mpr hExponent)
  have hMinus : μ.real {x | x ≤ -r} ≤ C := by
    have h : μ.real {x | x ≤ -r} ≤ Real.exp (-(t * r) + (v : ℝ) * t ^ 2 / 2) := by
      simpa [μ, mgf_id_gaussianReal, ← Real.exp_add, neg_mul] using hM
    exact h.trans (Real.exp_le_exp.mpr hExponent)
  have hu : {x : ℝ | r < |x|} ⊆ {x | r ≤ x} ∪ {x | x ≤ -r} := by
    intro x hx
    by_contra! hn
    change ¬ (r ≤ x ∨ x ≤ -r) at hn
    exact (not_lt_of_ge (abs_le.mpr ⟨le_of_lt (lt_of_not_ge (fun h => hn (Or.inr h))),
      le_of_lt (lt_of_not_ge (fun h => hn (Or.inl h)))⟩)) hx
  have hLift (D : Set ℝ) (h : μ.real D ≤ C) : μ D ≤ ENNReal.ofReal C := by
    have h' := ENNReal.ofReal_le_ofReal h
    rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ D)] at h'
  calc
    _ ≤ μ {x | r ≤ x} + μ {x | x ≤ -r} := (measure_mono hu).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal C + ENNReal.ofReal C := add_le_add (hLift _ hPlus) (hLift _ hMinus)
    _ = _ := by rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1; ring

/-- The shifted principal Gaussian has a volume-independent exponential
coordinate tail, and a union bound controls the full Euclidean chart box. -/
theorem axialPrincipalGaussian_compl_box_le (hs : 2 ≤ s) (hd : 2 ≤ d)
    (p : FreeIdx d s N → Prop) [DecidablePred p] (e : FreeIdx d s N → ℝ)
    {a r : ℝ} (hr : 0 ≤ r) (hMean : ∀ i, |axialPrincipalMean p e i| + r ≤ a) :
    axialPrincipalGaussian p e {y | ¬ ∀ i, |y.ofLp i| ≤ a} ≤
      (Fintype.card (Subtype p) : ℝ≥0∞) *
        ENNReal.ofReal (2 * Real.exp (-(coercLoc d s * r ^ 2 / 2))) := by
  classical
  let μ := axialPrincipalGaussian p e
  let B (i : Subtype p) : Set (EuclideanSpace ℝ (Subtype p)) :=
    {y | r < |y.ofLp i - axialPrincipalMean p e i|}
  have hSub : {y : EuclideanSpace ℝ (Subtype p) | ¬ ∀ i, |y.ofLp i| ≤ a} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Subtype p)), B i := by
    intro y hy
    obtain ⟨i, hi⟩ := not_forall.mp hy
    refine Set.mem_biUnion (Finset.mem_univ i) ?_
    change r < |y.ofLp i - axialPrincipalMean p e i|
    have h := abs_add_le (y.ofLp i - axialPrincipalMean p e i) (axialPrincipalMean p e i)
    rw [sub_add_cancel] at h
    linarith only [lt_of_not_ge hi, h, hMean i]
  have hB (i : Subtype p) : μ (B i) ≤ ENNReal.ofReal (2 * Real.exp (-(coercLoc d s * r ^ 2 / 2))) := by
    let F (y : EuclideanSpace ℝ (Subtype p)) := y.ofLp i - axialPrincipalMean p e i
    have hF : Measurable F := (EuclideanSpace.proj i).continuous.measurable.sub_const _
    have hD : MeasurableSet {x : ℝ | r < |x|} := measurableSet_lt measurable_const measurable_id.abs
    change μ (F ⁻¹' {x | r < |x|}) ≤ _
    rw [← Measure.map_apply hF hD, axialPrincipalGaussian_map_centered_coord]
    have hi : 0 ≤ ((axialKPrincipal p)⁻¹) i i :=
      (axialKPrincipal_posDef p).inv.posSemidef.diag_nonneg (i := i)
    refine gaussianReal_abs_tail_le_of_variance_le _ (coercLoc_pos hs hd) hr ?_
    rw [Real.coe_toNNReal _ hi]
    exact axialKPrincipal_inv_diag_le hs hd p i
  refine ((measure_mono hSub).trans (measure_biUnion_finset_le _ _)).trans ?_
  calc
    _ ≤ ∑ _i : Subtype p, ENNReal.ofReal (2 * Real.exp (-(coercLoc d s * r ^ 2 / 2))) :=
      Finset.sum_le_sum fun i _ => hB i
    _ = _ := by simp [nsmul_eq_mul]

theorem measurable_coordinate_box {I : Type*} [Fintype I] (p : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ I | ∀ i, |x.ofLp i| ≤ p} := by
  have hEq : {x : EuclideanSpace ℝ I | ∀ i, |x.ofLp i| ≤ p} =
      ⋂ i : I, {x : EuclideanSpace ℝ I | |x.ofLp i| ≤ p} := by
    ext x
    simp
  rw [hEq]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le (EuclideanSpace.proj i).continuous.measurable.abs measurable_const

theorem volume_coordinate_box_pos {I : Type*} [Fintype I] {p : ℝ} (hp : 0 < p) :
    0 < volume {x : EuclideanSpace ℝ I | ∀ i, |x.ofLp i| ≤ p} := by
  classical
  refine (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ I) hp).trans_le (measure_mono ?_)
  intro x hx i
  have hn : ‖x‖ < p := by simpa only [Metric.mem_ball, dist_zero_right] using hx
  refine (show |x.ofLp i| ≤ ‖x‖ from ?_).trans hn.le
  rw [← Real.sqrt_sq_eq_abs, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  have h := Finset.single_le_sum (fun k : I => fun _ => sq_nonneg ‖x.ofLp k‖) (Finset.mem_univ i)
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-- The principal Gaussian cap and its complementary tail share the same
real-valued probability bound. -/
theorem axialPrincipalGaussian_real_coordinate_box_bounds
    (hs : 2 ≤ s) (hd : 2 ≤ d)
    (q : FreeIdx d s N → Prop) [DecidablePred q] (e : FreeIdx d s N → ℝ)
    {p r : ℝ} (hr : 0 ≤ r) (hMean : ∀ k, |axialPrincipalMean q e k| + r ≤ p) :
    let S := {y : EuclideanSpace ℝ (Subtype q) | ∀ k, |y.ofLp k| ≤ p}
    let Q := axialPrincipalGaussian q e
    let ε := (Fintype.card (Subtype q) : ℝ) * (2 * Real.exp (-(coercLoc d s * r ^ 2 / 2)))
    Q.real Sᶜ ≤ ε ∧ 1 - ε ≤ Q.real S := by
  let S := {y : EuclideanSpace ℝ (Subtype q) | ∀ k, |y.ofLp k| ≤ p}
  let Q := axialPrincipalGaussian q e
  let M := 2 * Real.exp (-(coercLoc d s * r ^ 2 / 2))
  letI : IsProbabilityMeasure Q := by unfold Q axialPrincipalGaussian; infer_instance
  have hTail : Q Sᶜ ≤ (Fintype.card (Subtype q) : ℝ≥0∞) * ENNReal.ofReal M :=
    axialPrincipalGaussian_compl_box_le hs hd q e hr hMean
  have hTop : (Fintype.card (Subtype q) : ℝ≥0∞) * ENNReal.ofReal M ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hR := ENNReal.toReal_mono hTop hTail
  have hP : Q.real Sᶜ ≤ (Fintype.card (Subtype q) : ℝ) * M := by
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ M)] using hR
  refine ⟨hP, ?_⟩
  rw [probReal_compl_eq_one_sub (measurable_coordinate_box p)] at hP
  linarith only [hP]

#print axioms axialPrincipalGaussian_real_coordinate_box_bounds
#print axioms measurable_coordinate_box
#print axioms volume_coordinate_box_pos

/-- An endpoint cap on the exact principal means persists along the
one-coordinate exterior segment. -/
theorem axialPrincipalMean_abs_add_le_on_exterior_interval
    (q : FreeIdx d s N → Prop) [DecidablePred q] (e : FreeIdx d s N → ℝ)
    (j : FreeIdx d s N) {a b t p r : ℝ} (ht : t ∈ Set.Icc a b)
    (i : Subtype q)
    (ha : |axialPrincipalMean q (Function.update e j a) i| + r ≤ p)
    (hb : |axialPrincipalMean q (Function.update e j b) i| + r ≤ p) :
    |axialPrincipalMean q (Function.update e j t) i| + r ≤ p := by
  let m (x : ℝ) := axialPrincipalMean q (Function.update e j x) i
  by_cases hab : a = b
  · have h : t = a := le_antisymm (ht.2.trans_eq hab.symm) ht.1
    simpa only [h] using ha
  have hab' : a < b := lt_of_le_of_ne (ht.1.trans ht.2) hab
  let θ := (t - a) / (b - a)
  have hθ₀ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hab'.le)
  have hθ₁ : θ ≤ 1 := (div_le_one (sub_pos.mpr hab')).mpr (sub_le_sub_right ht.2 a)
  have hθ : θ * (b - a) = t - a := div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hab'))
  have hAff (x : ℝ) : m x - m a = axialPrincipalResponse q i j * (x - a) := by
    simpa only [m, Function.update_self] using axialPrincipalMean_sub_eq_single_exterior q
      (Function.update e j x) (Function.update e j a) i j
      (fun k hk => by rw [Function.update_of_ne hk, Function.update_of_ne hk])
  have hM : m t = (1 - θ) * m a + θ * m b := by
    have h := congrArg (fun x : ℝ => θ * x) (hAff b)
    change θ * (m b - m a) = θ * (axialPrincipalResponse q i j * (b - a)) at h
    rw [show θ * (axialPrincipalResponse q i j * (b - a)) =
      axialPrincipalResponse q i j * (θ * (b - a)) by ring, hθ] at h
    linarith only [h, hAff t]
  change |m t| + r ≤ p
  rw [hM]
  have h := abs_add_le ((1 - θ) * m a) (θ * m b)
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ₁), abs_of_nonneg hθ₀] at h
  have h₁ := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hθ₁)
  have h₂ := mul_le_mul_of_nonneg_left hb hθ₀
  linarith only [h, h₁, h₂]

#print axioms axialPrincipalMean_abs_add_le_on_exterior_interval

/-- A coordinatewise exterior envelope gives a weighted bound on the exact
principal mean change, with the native exterior response coefficients. -/
theorem abs_axialPrincipalMean_sub_le_exterior_envelope
    (q : FreeIdx d s N → Prop) [DecidablePred q]
    (e e' r : FreeIdx d s N → ℝ) (i : Subtype q)
    (h : ∀ j, |e' j - e j| ≤ r j) :
    |axialPrincipalMean q e' i - axialPrincipalMean q e i| ≤
      ∑ j, |axialPrincipalResponse q i j| * r j := by
  rw [axialPrincipalMean_eq_sum_exterior, axialPrincipalMean_eq_sum_exterior,
    ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _))

/-- One endpoint plus a weighted exterior envelope certifies the Gaussian
mean margin at every hybrid exterior contained in that envelope. -/
theorem axialPrincipalMean_margin_of_exterior_envelope
    (q : FreeIdx d s N → Prop) [DecidablePred q]
    (e e' r : FreeIdx d s N → ℝ) (i : Subtype q) {p a : ℝ}
    (h : ∀ j, |e' j - e j| ≤ r j)
    (hMargin : |axialPrincipalMean q e i| + (∑ j, |axialPrincipalResponse q i j| * r j) + a ≤ p) :
    |axialPrincipalMean q e' i| + a ≤ p := by
  have hResponse := abs_axialPrincipalMean_sub_le_exterior_envelope q e e' r i h
  have hAbs := abs_add_le (axialPrincipalMean q e' i - axialPrincipalMean q e i) (axialPrincipalMean q e i)
  rw [sub_add_cancel] at hAbs
  linarith only [hAbs, hResponse, hMargin]

#print axioms abs_axialPrincipalMean_sub_le_exterior_envelope
#print axioms axialPrincipalMean_margin_of_exterior_envelope

/-- At fixed active region size, the exact shifted Gaussian mean is uniformly
bounded by the frozen exterior size, independently of the ambient volume. -/
theorem abs_axialPrincipalMean_le_of_exterior_cap
    (hs : 2 ≤ s) (hd : 2 ≤ d) (p : FreeIdx d s N → Prop) [DecidablePred p]
    (e : FreeIdx d s N → ℝ) (i : Subtype p) {r : ℝ}
    (hr : 0 ≤ r) (he : ∀ j, |e j| ≤ r) :
    |axialPrincipalMean p e i| ≤ (Fintype.card (Subtype p) : ℝ) *
      ((2 / coercLoc d s) * (16 * d * (s : ℝ) ^ 2 * r)) := by
  let C := 2 / coercLoc d s
  let B := 16 * (d : ℝ) * (s : ℝ) ^ 2 * r
  have hC : 0 ≤ C := (div_pos (by norm_num) (coercLoc_pos hs hd)).le
  have hPrec (k : Subtype p) : |(axialKPrincipal p)⁻¹ i k| ≤ C := by
    refine (axialK_principal_inv_decay hs hd p i k).trans ?_
    have hRate := (blockCTRate_pos hs hd).le
    have hDist := tdist_nonneg i.1.1.1.1 k.1.1.1.1
    have hExp : Real.exp (-(blockCTRate d s * (tdist i.1.1.1.1 k.1.1.1.1 / s))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    exact (mul_le_mul_of_nonneg_left hExp hC).trans_eq (mul_one _)
  have hForce (k : Subtype p) : |(axialK *ᵥ e) k.1| ≤ B := by
    simp only [Matrix.mulVec, dotProduct]
    calc
      _ ≤ ∑ j : FreeIdx d s N, |axialK k.1 j * e j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : FreeIdx d s N, |axialK k.1 j| * r := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (he j) (abs_nonneg _)
      _ = (∑ j : FreeIdx d s N, |axialK k.1 j|) * r := (Finset.sum_mul _ _ _).symm
      _ ≤ B := mul_le_mul_of_nonneg_right (axialK_abs_row_sum_le k.1) hr
  unfold axialPrincipalMean
  simp only [Matrix.mulVec, dotProduct]
  calc
    _ ≤ ∑ k : Subtype p, |(axialKPrincipal p)⁻¹ i k * -(axialK *ᵥ e) k.1| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Subtype p, C * B := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul, abs_neg]
      exact mul_le_mul (hPrec k) (hForce k) (abs_nonneg _) hC
    _ = _ := by simp [nsmul_eq_mul, C, B]

#print axioms abs_axialPrincipalMean_le_of_exterior_cap
#print axioms axialPrincipalGaussian_compl_box_le
#print axioms axialPrincipal_complete_square
#print axioms axialPrincipalGaussian_eq_withDensity
#print axioms map_add_axialPrincipalGaussian_eq
#print axioms axialPrincipalGaussianLogDensity_sub_eq_axial_energy

#print axioms axialPrincipalResponse_abs_le

#print axioms sum_abs_exteriorResponse_le

#print axioms mE_sub_abs_le_single_exteriorResponse

#print axioms mE_eq_sum_exteriorResponse
#print axioms exteriorResponse_abs_le

/-- A bounded Lipschitz test of one active coordinate inherits the exact
Gaussian mean's sensitivity to a single frozen exterior coordinate. -/
theorem abs_axialPrincipalGaussian_coord_integral_sub_le
    (p : FreeIdx d s N → Prop) [DecidablePred p]
    (e e' : FreeIdx d s N → ℝ) (i : Subtype p) (j : FreeIdx d s N)
    (hExt : ∀ k, k ≠ j → e k = e' k)
    (F : ℝ → ℝ) (hF : Measurable F) {M K : ℝ}
    (hBound : ∀ x, |F x| ≤ M) (hLip : ∀ x y, |F x - F y| ≤ K * |x - y|) :
    |(∫ x : EuclideanSpace ℝ (Subtype p), F (x.ofLp i) ∂axialPrincipalGaussian p e) -
      (∫ x : EuclideanSpace ℝ (Subtype p), F (x.ofLp i) ∂axialPrincipalGaussian p e')| ≤
      K * (|axialPrincipalResponse p i j| * |e j - e' j|) := by
  let X := EuclideanSpace ℝ (Subtype p)
  let μ := axialPrincipalGaussian p e
  let ν := axialPrincipalGaussian p e'
  let D := WithLp.toLp 2 (axialPrincipalMean p e') - WithLp.toLp 2 (axialPrincipalMean p e)
  let T (x : X) := x + D
  let G (x : X) := F (x.ofLp i)
  have hT : Measurable T := measurable_id.add_const _
  have hG : Measurable G := hF.comp (EuclideanSpace.proj i).continuous.measurable
  letI : IsProbabilityMeasure μ := by unfold μ axialPrincipalGaussian; infer_instance
  have hI : Integrable G μ := Integrable.of_bound hG.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x => by simpa [G, Real.norm_eq_abs] using hBound (x.ofLp i))
  have hIT : Integrable (G ∘ T) μ := Integrable.of_bound (hG.comp hT).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x => by simpa [G, Real.norm_eq_abs] using hBound ((T x).ofLp i))
  have hν : μ.map T = ν := map_add_axialPrincipalGaussian_eq p e e'
  change |(∫ x, G x ∂μ) - (∫ x, G x ∂ν)| ≤ _
  rw [← hν, integral_map hT.aemeasurable hG.aestronglyMeasurable]
  change |(∫ x, G x ∂μ) - (∫ x, (G ∘ T) x ∂μ)| ≤ _
  rw [← integral_sub hI hIT]
  have hCoord : ∀ x, x.ofLp i - (T x).ofLp i =
      axialPrincipalMean p e i - axialPrincipalMean p e' i := by
    intro x
    change x.ofLp i - (x.ofLp i + (axialPrincipalMean p e' i - axialPrincipalMean p e i)) = _
    ring
  have hPoint (x : X) : |G x - (G ∘ T) x| ≤
      K * (|axialPrincipalResponse p i j| * |e j - e' j|) := by
    have h := hLip (x.ofLp i) ((T x).ofLp i)
    rw [hCoord x, axialPrincipalMean_sub_eq_single_exterior p e e' i j hExt, abs_mul] at h
    exact h
  calc
    _ ≤ ∫ x, |G x - (G ∘ T) x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _x : X, K * (|axialPrincipalResponse p i j| * |e j - e' j|) ∂μ :=
      integral_mono (hI.sub hIT).abs (integrable_const _) hPoint
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

#print axioms abs_axialPrincipalGaussian_coord_integral_sub_le

/-- The difference of Gaussian coordinate expectations decays with the axial
lattice distance from the changed exterior coordinate. -/
theorem abs_axialPrincipalGaussian_coord_integral_sub_le_exp
    (hs : 2 ≤ s) (hd : 2 ≤ d)
    (p : FreeIdx d s N → Prop) [DecidablePred p]
    (e e' : FreeIdx d s N → ℝ) (i : Subtype p) (j : FreeIdx d s N)
    (hExt : ∀ k, k ≠ j → e k = e' k)
    (F : ℝ → ℝ) (hF : Measurable F) {M K : ℝ}
    (hK : 0 ≤ K) (hBound : ∀ x, |F x| ≤ M)
    (hLip : ∀ x y, |F x - F y| ≤ K * |x - y|) :
    |(∫ x : EuclideanSpace ℝ (Subtype p), F (x.ofLp i) ∂axialPrincipalGaussian p e) -
      (∫ x : EuclideanSpace ℝ (Subtype p), F (x.ofLp i) ∂axialPrincipalGaussian p e')| ≤
      K * (((2 / coercLoc d s) * (16 * d * (s : ℝ)^2) *
        Real.exp (-(blockCTRate d s * ((tdist i.1.1.1.1 j.1.1.1 - 2) / s)))) *
        |e j - e' j|) := by
  refine (abs_axialPrincipalGaussian_coord_integral_sub_le p e e' i j hExt F hF hBound hLip).trans ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (axialPrincipalResponse_abs_le hs hd p i j) (abs_nonneg _)) hK

#print axioms abs_axialPrincipalGaussian_coord_integral_sub_le_exp

end MathIR.YM.BalabanStage9ExteriorResponse
