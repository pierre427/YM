/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# SU(2) Toron Defect Pullback Along Translated Cayley Charts

Lean 4.32.0 / MathIR (`scope: exploratory_research`).

## What This Module Establishes

For every 3D spatial torus `spatialTorus3D L` (`L ≥ 1`), every smearing depth `n : ℕ`,
every smearing weight `α ∈ [0, 1]`, and every basepoint configuration
`c : SpatialConfig (spatialTorus3D L)`:

1. **Translated stereographic / Cayley chart on `SU(2)^|E|`:**
   `cayleySU2Mat : (Fin 3 → ℝ) → SU2Mat` maps `v ∈ ℝ³` to the unitary determinant-1
   matrix with Cayley–Klein coordinates
   `((1 - ‖v‖²) / (1 + ‖v‖²), 2 v₀ / (1 + ‖v‖²), 2 v₁ / (1 + ‖v‖²), 2 v₂ / (1 + ‖v‖²))`,
   whose image is `SU(2) \ {-I}` and is dense in `SU(2)` (`denseRange_cayleySU2Mat`).
   Consequently, for every `c : SpatialConfig (spatialTorus3D L)`, the coordinatewise
   left-translated chart
   `translatedCayleyChart c : ((spatialTorus3D L).Edge × Fin 3 → ℝ) → SpatialConfig (spatialTorus3D L)`
   (and its `Fin (Fintype.card ((spatialTorus3D L).Edge × Fin 3))`-indexed reindexing
   `translatedCayleyChartFin c`) has dense range in `SpatialConfig (spatialTorus3D L)`.

2. **Exact positive-denominator multivariate rational pullback:**
   Using an explicit closure predicate `IsPosDenomRat` / `IsPosDenomRatMat2` closed
   under constants, coordinates, ring operations, conjugation, matrix multiplication,
   finite sums/products, and `halfRe`, we prove by induction on `n` that the pullback
   `x ↦ toronDefect 0 (zeroModeFull n α (translatedCayleyChart c x))`
   equals `MvPolynomial.eval x P / MvPolynomial.eval x Q` for explicit multivariate
   polynomials `P, Q : MvPolynomial ((spatialTorus3D L).Edge × Fin 3) ℝ` with
   `∀ x, 0 < MvPolynomial.eval x Q`.

3. **Non-vanishing numerator on EVERY translated chart `c`:**
   Combining `toronDefect_nonAbelianSlice_neg` (from `R2ZeroModeH2ToronNonDominationBridge`)
   with continuity of `toronDefect 0 ∘ zeroModeFull n α` and density of
   `translatedCayleyChart c`, we prove `P ≠ 0` (the proof exhibits `x` with `MvPolynomial.eval x P < 0`;
   that sign statement is not exported)
   for EVERY basepoint `c`, and export both the `(Edge × Fin 3)`-indexed and
   `Fin (Fintype.card ((spatialTorus3D L).Edge × Fin 3))`-indexed theorems together with
   the exact zero-locus equivalence
   `toronDefect 0 (zeroModeFull n α (translatedCayleyChartFin c x)) = 0 ↔ MvPolynomial.eval x P = 0`.

## What This Module Does NOT Establish

- It does NOT prove Lebesgue nullity of the zero locus of a nonzero `MvPolynomial (Fin k) ℝ`
  (that general real-algebraic lemma belongs to a separate technique module).
- It does NOT integrate over Haar measure on `SU(2)^|E|`, construct reference dynamics,
  or perform Stage 13/14 probability composition.
- It does NOT verify any `mlx2` runtime code.
-/

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import MathIR.YM.R2ZeroModeH2ToronNonDominationBridge

set_option autoImplicit false

namespace MathIR.YM.SU2ToronCayleyPolynomialPullback

open Filter Topology
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.BridgeOneSoftModes
open MathIR.YM.R2ZeroModeCoordinate
open MathIR.YM.R2ZeroModeH2ToronNonDominationBridge
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.Bridge.CompactGroupOSInstantiation

noncomputable section

local notation "Mat2" => Matrix (Fin 2) (Fin 2) ℂ

-- ============================================================================
-- Section 1: Positive-Denominator Multivariate Rational Closure
-- ============================================================================

section PosDenomRat

variable {ι : Type*}

/-- A real-valued function on `ι → ℝ` is a positive-denominator multivariate rational function
    if it equals `eval x P / eval x Q` for polynomials `P, Q : MvPolynomial ι ℝ` with
    `eval x Q > 0` everywhere. -/
def IsPosDenomRat (f : (ι → ℝ) → ℝ) : Prop :=
  ∃ P Q : MvPolynomial ι ℝ,
    (∀ x, 0 < MvPolynomial.eval x Q) ∧
    ∀ x, f x = MvPolynomial.eval x P / MvPolynomial.eval x Q

lemma isPosDenomRat_const (a : ℝ) : IsPosDenomRat (fun _ : ι → ℝ => a) :=
  ⟨MvPolynomial.C a, 1, fun _ => by simp, fun _ => by simp⟩

lemma isPosDenomRat_coord (i : ι) : IsPosDenomRat (fun x : ι → ℝ => x i) :=
  ⟨MvPolynomial.X i, 1, fun _ => by simp, fun _ => by simp⟩

lemma isPosDenomRat_neg {f : (ι → ℝ) → ℝ} (hf : IsPosDenomRat f) :
    IsPosDenomRat (fun x => -f x) := by
  rcases hf with ⟨P, Q, hQ, heq⟩
  refine ⟨-P, Q, hQ, fun x => ?_⟩
  dsimp only
  rw [heq x, map_neg, neg_div]

lemma isPosDenomRat_add {f g : (ι → ℝ) → ℝ}
    (hf : IsPosDenomRat f) (hg : IsPosDenomRat g) :
    IsPosDenomRat (fun x => f x + g x) := by
  rcases hf with ⟨P₁, Q₁, hQ₁, heq₁⟩
  rcases hg with ⟨P₂, Q₂, hQ₂, heq₂⟩
  refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, fun x => by
    rw [map_mul]; exact mul_pos (hQ₁ x) (hQ₂ x), fun x => ?_⟩
  dsimp only
  rw [heq₁ x, heq₂ x, map_add, map_mul, map_mul, map_mul]
  have h1 : MvPolynomial.eval x Q₁ ≠ 0 := (hQ₁ x).ne'
  have h2 : MvPolynomial.eval x Q₂ ≠ 0 := (hQ₂ x).ne'
  field_simp [h1, h2]

lemma isPosDenomRat_sub {f g : (ι → ℝ) → ℝ}
    (hf : IsPosDenomRat f) (hg : IsPosDenomRat g) :
    IsPosDenomRat (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using isPosDenomRat_add hf (isPosDenomRat_neg hg)

lemma isPosDenomRat_mul {f g : (ι → ℝ) → ℝ}
    (hf : IsPosDenomRat f) (hg : IsPosDenomRat g) :
    IsPosDenomRat (fun x => f x * g x) := by
  rcases hf with ⟨P₁, Q₁, hQ₁, heq₁⟩
  rcases hg with ⟨P₂, Q₂, hQ₂, heq₂⟩
  refine ⟨P₁ * P₂, Q₁ * Q₂, fun x => by
    rw [map_mul]; exact mul_pos (hQ₁ x) (hQ₂ x), fun x => ?_⟩
  dsimp only
  rw [heq₁ x, heq₂ x, map_mul, map_mul, div_mul_div_comm]

lemma isPosDenomRat_const_mul (a : ℝ) {f : (ι → ℝ) → ℝ} (hf : IsPosDenomRat f) :
    IsPosDenomRat (fun x => a * f x) :=
  isPosDenomRat_mul (isPosDenomRat_const a) hf

lemma isPosDenomRat_div_const {f : (ι → ℝ) → ℝ} (hf : IsPosDenomRat f) (a : ℝ) :
    IsPosDenomRat (fun x => f x / a) := by
  simpa [div_eq_mul_inv] using isPosDenomRat_mul hf (isPosDenomRat_const a⁻¹)

lemma isPosDenomRat_pow {f : (ι → ℝ) → ℝ} (hf : IsPosDenomRat f) (k : ℕ) :
    IsPosDenomRat (fun x => f x ^ k) := by
  induction k with
  | zero => simpa using isPosDenomRat_const (ι := ι) 1
  | succ k ih =>
    simpa [pow_succ] using isPosDenomRat_mul ih hf

lemma isPosDenomRat_finset_sum {α : Type*} (s : Finset α) (f : α → (ι → ℝ) → ℝ)
    (hf : ∀ a ∈ s, IsPosDenomRat (f a)) :
    IsPosDenomRat (fun x => ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPosDenomRat_const (ι := ι) 0
  | @insert a s ha ih =>
    have h1 : IsPosDenomRat (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : IsPosDenomRat (fun x => ∑ b ∈ s, f b x) :=
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    simpa [Finset.sum_insert ha] using isPosDenomRat_add h1 h2

lemma isPosDenomRat_comp_equiv {κ : Type*} (e : ι ≃ κ) {f : (ι → ℝ) → ℝ}
    (hf : IsPosDenomRat f) :
    IsPosDenomRat (fun y : κ → ℝ => f (y ∘ e)) := by
  rcases hf with ⟨P, Q, hQ, heq⟩
  refine ⟨MvPolynomial.rename e P, MvPolynomial.rename e Q, fun y => ?_, fun y => ?_⟩
  · rw [MvPolynomial.eval_rename]
    exact hQ (y ∘ e)
  · rw [MvPolynomial.eval_rename, MvPolynomial.eval_rename]
    exact heq (y ∘ e)

/-- A `2 × 2` complex matrix-valued function on `ι → ℝ` is positive-denominator rational
    if the real and imaginary parts of all four entries are `IsPosDenomRat`. -/
def IsPosDenomRatMat2 (M : (ι → ℝ) → Mat2) : Prop :=
  ∀ i j : Fin 2,
    IsPosDenomRat (fun x => (M x i j).re) ∧
    IsPosDenomRat (fun x => (M x i j).im)

lemma isPosDenomRatMat2_const (A : Mat2) :
    IsPosDenomRatMat2 (fun _ : ι → ℝ => A) :=
  fun _ _ => ⟨isPosDenomRat_const _, isPosDenomRat_const _⟩

lemma isPosDenomRatMat2_add {M N : (ι → ℝ) → Mat2}
    (hM : IsPosDenomRatMat2 M) (hN : IsPosDenomRatMat2 N) :
    IsPosDenomRatMat2 (fun x => M x + N x) := by
  intro i j
  constructor
  · simpa [Matrix.add_apply, Complex.add_re] using isPosDenomRat_add (hM i j).1 (hN i j).1
  · simpa [Matrix.add_apply, Complex.add_im] using isPosDenomRat_add (hM i j).2 (hN i j).2

lemma isPosDenomRatMat2_smul_real (a : ℝ) {M : (ι → ℝ) → Mat2}
    (hM : IsPosDenomRatMat2 M) :
    IsPosDenomRatMat2 (fun x => a • M x) := by
  intro i j
  constructor
  · simpa [Matrix.smul_apply, Complex.real_smul, Complex.mul_re] using
      isPosDenomRat_const_mul a (hM i j).1
  · simpa [Matrix.smul_apply, Complex.real_smul, Complex.mul_im] using
      isPosDenomRat_const_mul a (hM i j).2

lemma isPosDenomRatMat2_star {M : (ι → ℝ) → Mat2} (hM : IsPosDenomRatMat2 M) :
    IsPosDenomRatMat2 (fun x => star (M x)) := by
  intro i j
  constructor
  · simpa [Matrix.star_apply, Complex.conj_re] using (hM j i).1
  · simpa [Matrix.star_apply, Complex.conj_im] using isPosDenomRat_neg (hM j i).2

lemma isPosDenomRatMat2_mul {M N : (ι → ℝ) → Mat2}
    (hM : IsPosDenomRatMat2 M) (hN : IsPosDenomRatMat2 N) :
    IsPosDenomRatMat2 (fun x => M x * N x) := by
  intro i j
  have hre : ∀ x, ((M x * N x) i j).re =
      ∑ k : Fin 2, ((M x i k).re * (N x k j).re - (M x i k).im * (N x k j).im) := by
    intro x
    simp [Matrix.mul_apply, Complex.mul_re, Fin.sum_univ_two]
    ring
  have him : ∀ x, ((M x * N x) i j).im =
      ∑ k : Fin 2, ((M x i k).re * (N x k j).im + (M x i k).im * (N x k j).re) := by
    intro x
    simp [Matrix.mul_apply, Complex.mul_im, Fin.sum_univ_two]
  constructor
  · simp_rw [hre]
    refine isPosDenomRat_finset_sum Finset.univ _ fun k _ => ?_
    exact isPosDenomRat_sub
      (isPosDenomRat_mul (hM i k).1 (hN k j).1)
      (isPosDenomRat_mul (hM i k).2 (hN k j).2)
  · simp_rw [him]
    refine isPosDenomRat_finset_sum Finset.univ _ fun k _ => ?_
    exact isPosDenomRat_add
      (isPosDenomRat_mul (hM i k).1 (hN k j).2)
      (isPosDenomRat_mul (hM i k).2 (hN k j).1)

lemma isPosDenomRatMat2_finset_sum {α : Type*} (s : Finset α) (M : α → (ι → ℝ) → Mat2)
    (hM : ∀ a ∈ s, IsPosDenomRatMat2 (M a)) :
    IsPosDenomRatMat2 (fun x => ∑ a ∈ s, M a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPosDenomRatMat2_const (ι := ι) 0
  | @insert a s ha ih =>
    have h1 := hM a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb => hM b (Finset.mem_insert_of_mem hb)
    simpa [Finset.sum_insert ha] using isPosDenomRatMat2_add h1 h2

lemma isPosDenomRatMat2_list_prod {α : Type*} (l : List α) (M : α → (ι → ℝ) → Mat2)
    (hM : ∀ a ∈ l, IsPosDenomRatMat2 (M a)) :
    IsPosDenomRatMat2 (fun x => (l.map fun a => M a x).prod) := by
  induction l with
  | nil => simpa using isPosDenomRatMat2_const (ι := ι) 1
  | cons a t ih =>
    have h1 := hM a (List.mem_cons_self)
    have h2 := ih fun b hb => hM b (List.mem_cons_of_mem a hb)
    simpa [List.map_cons, List.prod_cons] using isPosDenomRatMat2_mul h1 h2

lemma isPosDenomRat_halfRe {M : (ι → ℝ) → Mat2} (hM : IsPosDenomRatMat2 M) :
    IsPosDenomRat (fun x => halfRe (M x)) := by
  have heq : (fun x => halfRe (M x)) = fun x => ((M x 0 0).re + (M x 1 1).re) / 2 := by
    funext x
    unfold halfRe
    simp [Matrix.trace, Fin.sum_univ_two]
  rw [heq]
  exact isPosDenomRat_div_const (isPosDenomRat_add (hM 0 0).1 (hM 1 1).1) 2

end PosDenomRat

-- ============================================================================
-- Section 2: SU(2) Stereographic / Cayley Chart and Density
-- ============================================================================

section CayleyChart

/-- Raw `2 × 2` matrix of the stereographic / Cayley chart `ℝ³ → SU(2)`. -/
def cayleySU2Raw (v : Fin 3 → ℝ) : Mat2 :=
  let r2 : ℝ := (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2
  let d : ℝ := 1 + r2
  let a0 : ℝ := (1 - r2) / d
  let a1 : ℝ := 2 * v 0 / d
  let a2 : ℝ := 2 * v 1 / d
  let a3 : ℝ := 2 * v 2 / d
  ![![⟨a0, a3⟩, ⟨a2, a1⟩], ![⟨-a2, a1⟩, ⟨a0, -a3⟩]]

private lemma cayley_denom_pos (v : Fin 3 → ℝ) :
    0 < 1 + ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) := by
  positivity

private lemma cayley_norm_sq (v : Fin 3 → ℝ) :
    let r2 : ℝ := (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2
    let d : ℝ := 1 + r2
    ((1 - r2) / d) ^ 2 + (2 * v 0 / d) ^ 2 + (2 * v 1 / d) ^ 2 + (2 * v 2 / d) ^ 2 = 1 := by
  intro r2 d
  have hd : d ≠ 0 := (cayley_denom_pos v).ne'
  field_simp [hd]
  dsimp only [r2, d]
  ring

/-- The stereographic / Cayley chart `ℝ³ → SU(2)`, covering `SU(2) \ {-I}`. -/
def cayleySU2Mat (v : Fin 3 → ℝ) : SU2Mat where
  val := cayleySU2Raw v
  unitary_right := by
    have hnorm := cayley_norm_sq v
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp only [cayleySU2Raw, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
        Matrix.one_apply]
      apply Complex.ext <;> simp <;> linarith
  unitary_left := by
    have hnorm := cayley_norm_sq v
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp only [cayleySU2Raw, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
        Matrix.one_apply]
      apply Complex.ext <;> simp <;> linarith
  det_eq_one := by
    have hnorm := cayley_norm_sq v
    simp only [cayleySU2Raw, Matrix.det_fin_two]
    apply Complex.ext <;> simp <;> linarith

/-- Every `U ∈ SU(2)` with `(U.val 0 0).re ≠ -1` lies in the range of `cayleySU2Mat`. -/
lemma mem_range_cayleySU2Mat_of_re_ne_neg_one (U : SU2Mat) (h : 1 + (U.val 0 0).re ≠ 0) :
    U ∈ Set.range cayleySU2Mat := by
  obtain ⟨h11, h10, hnorm⟩ := su2Mat_entries U
  set a0 : ℝ := (U.val 0 0).re
  set a3 : ℝ := (U.val 0 0).im
  set a2 : ℝ := (U.val 0 1).re
  set a1 : ℝ := (U.val 0 1).im
  set s : ℝ := 1 + a0
  have hs : s ≠ 0 := h
  refine ⟨![a1 / s, a2 / s, a3 / s], ?_⟩
  have hr2 : (a1 / s) ^ 2 + (a2 / s) ^ 2 + (a3 / s) ^ 2 = (1 - a0) / s := by
    have hsq : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1 - a0 ^ 2 := by linarith
    field_simp [hs]
    nlinarith [hsq]
  have hd : 1 + ((a1 / s) ^ 2 + (a2 / s) ^ 2 + (a3 / s) ^ 2) = 2 / s := by
    rw [hr2]
    field_simp [hs]
    dsimp only [s]
    ring
  have ha0 : (1 - ((a1 / s) ^ 2 + (a2 / s) ^ 2 + (a3 / s) ^ 2)) /
      (1 + ((a1 / s) ^ 2 + (a2 / s) ^ 2 + (a3 / s) ^ 2)) = a0 := by
    rw [hd, hr2]
    field_simp [hs]
    dsimp only [s]
    ring
  have ha1 : 2 * (a1 / s) / (1 + ((a1 / s) ^ 2 + (a2 / s) ^ 2 + (a3 / s) ^ 2)) = a1 := by
    rw [hd]; field_simp [hs]
  have ha2 : 2 * (a2 / s) / (1 + ((a1 / s) ^ 2 + (a2 / s) ^ 2 + (a3 / s) ^ 2)) = a2 := by
    rw [hd]; field_simp [hs]
  have ha3 : 2 * (a3 / s) / (1 + ((a1 / s) ^ 2 + (a2 / s) ^ 2 + (a3 / s) ^ 2)) = a3 := by
    rw [hd]; field_simp [hs]
  have hv0 : (![a1 / s, a2 / s, a3 / s] : Fin 3 → ℝ) 0 = a1 / s := rfl
  have hv1 : (![a1 / s, a2 / s, a3 / s] : Fin 3 → ℝ) 1 = a2 / s := rfl
  have hv2 : (![a1 / s, a2 / s, a3 / s] : Fin 3 → ℝ) 2 = a3 / s := rfl
  apply SU2Mat.ext
  ext i j
  fin_cases i <;> fin_cases j
  · change (cayleySU2Raw ![a1 / s, a2 / s, a3 / s] 0 0) = U.val 0 0
    simp only [cayleySU2Raw, hv0, hv1, hv2, Matrix.cons_val_zero]
    apply Complex.ext
    · simpa [a0] using ha0
    · simpa [a3] using ha3
  · change (cayleySU2Raw ![a1 / s, a2 / s, a3 / s] 0 1) = U.val 0 1
    simp only [cayleySU2Raw, hv0, hv1, hv2, Matrix.cons_val_zero, Matrix.cons_val_one]
    apply Complex.ext
    · simpa [a2] using ha2
    · simpa [a1] using ha1
  · change (cayleySU2Raw ![a1 / s, a2 / s, a3 / s] 1 0) = U.val 1 0
    rw [h10]
    simp only [cayleySU2Raw, hv0, hv1, hv2, Matrix.cons_val_zero, Matrix.cons_val_one]
    apply Complex.ext
    · simp only [Complex.neg_re, Complex.star_def, Complex.conj_re]
      linarith [ha2]
    · simp only [Complex.neg_im, Complex.star_def, Complex.conj_im, neg_neg]
      exact ha1
  · change (cayleySU2Raw ![a1 / s, a2 / s, a3 / s] 1 1) = U.val 1 1
    rw [h11]
    simp only [cayleySU2Raw, hv0, hv1, hv2, Matrix.cons_val_zero, Matrix.cons_val_one]
    apply Complex.ext
    · simp only [Complex.star_def, Complex.conj_re]
      exact ha0
    · simp only [Complex.star_def, Complex.conj_im]
      linarith [ha3]

/-- The single omitted point `-I ∈ SU(2)` lies in the closure of `Set.range cayleySU2Mat`,
    approached by `cayleySU2Mat ![n, 0, 0]` as `n → ∞`. -/
lemma denseRange_cayleySU2Mat : DenseRange cayleySU2Mat := by
  intro U
  by_cases h : 1 + (U.val 0 0).re ≠ 0
  · exact subset_closure (mem_range_cayleySU2Mat_of_re_ne_neg_one U h)
  · push Not at h
    obtain ⟨h11, h10, hnorm⟩ := su2Mat_entries U
    have ha0 : (U.val 0 0).re = -1 := by linarith
    have hzero : (U.val 0 0).im ^ 2 + (U.val 0 1).re ^ 2 + (U.val 0 1).im ^ 2 = 0 := by
      nlinarith [hnorm, ha0]
    have ha3 : (U.val 0 0).im = 0 := by nlinarith [sq_nonneg (U.val 0 0).im, sq_nonneg (U.val 0 1).re, sq_nonneg (U.val 0 1).im]
    have ha2 : (U.val 0 1).re = 0 := by nlinarith [sq_nonneg (U.val 0 0).im, sq_nonneg (U.val 0 1).re, sq_nonneg (U.val 0 1).im]
    have ha1 : (U.val 0 1).im = 0 := by nlinarith [sq_nonneg (U.val 0 0).im, sq_nonneg (U.val 0 1).re, sq_nonneg (U.val 0 1).im]
    have hU00 : U.val 0 0 = (-1 : ℂ) := by apply Complex.ext <;> simp [ha0, ha3]
    have hU01 : U.val 0 1 = 0 := by apply Complex.ext <;> simp [ha2, ha1]
    have hU10 : U.val 1 0 = 0 := by rw [h10, hU01]; simp
    have hU11 : U.val 1 1 = (-1 : ℂ) := by rw [h11, hU00]; simp
    -- Approach `-I` along `n ↦ cayleySU2Mat ![(n : ℝ), 0, 0]`.
    have hseq : Tendsto (fun n : ℕ => cayleySU2Mat ![(n : ℝ), 0, 0]) atTop (𝓝 U) := by
      rw [isInducing_su2Mat_val.tendsto_nhds_iff]
      refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
      -- Auxiliary real limits: `(1 - n²) / (1 + n²) → -1` and `2n / (1 + n²) → 0`.
      have h_inv_sq : Tendsto (fun n : ℕ => (1 : ℝ) / (1 + (n : ℝ) ^ 2)) atTop (𝓝 0) := by
        refine squeeze_zero (fun n => by positivity) (fun n => ?_)
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hle : (n : ℝ) + 1 ≤ 1 + (n : ℝ) ^ 2 := by
          have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
            rcases n with _ | n
            · norm_num
            · have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
              nlinarith
          linarith
        exact one_div_le_one_div_of_le (by positivity) hle
      have h_a0 : Tendsto (fun n : ℕ => (1 - (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2)) atTop (𝓝 (-1 : ℝ)) := by
        have heq : (fun n : ℕ => (1 - (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2)) =
            fun n : ℕ => -1 + 2 * (1 / (1 + (n : ℝ) ^ 2)) := by
          funext n
          have hd : (1 : ℝ) + (n : ℝ) ^ 2 ≠ 0 := by positivity
          field_simp [hd]
          ring
        rw [heq]
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h_inv_sq)
      have h_a1 : Tendsto (fun n : ℕ => 2 * (n : ℝ) / (1 + (n : ℝ) ^ 2)) atTop (𝓝 (0 : ℝ)) := by
        have h4 : Tendsto (fun n : ℕ => (4 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
          simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        refine squeeze_zero (fun n => by positivity) (fun n => ?_) h4
        have hd : (0 : ℝ) < 1 + (n : ℝ) ^ 2 := by positivity
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [mul_one_div, div_le_div_iff₀ hd hn1]
        nlinarith [sq_nonneg ((n : ℝ) - 1)]
      have hv0 : ∀ n : ℕ, (![(n : ℝ), 0, 0] : Fin 3 → ℝ) 0 = (n : ℝ) := fun _ => rfl
      have hv1 : ∀ n : ℕ, (![(n : ℝ), 0, 0] : Fin 3 → ℝ) 1 = 0 := fun _ => rfl
      have hv2 : ∀ n : ℕ, (![(n : ℝ), 0, 0] : Fin 3 → ℝ) 2 = 0 := fun _ => rfl
      fin_cases i <;> fin_cases j
      · change Tendsto (fun n : ℕ => (cayleySU2Mat ![(n : ℝ), 0, 0]).val 0 0) atTop (𝓝 (U.val 0 0))
        rw [hU00]
        have hcomp : (fun n : ℕ => (cayleySU2Mat ![(n : ℝ), 0, 0]).val 0 0) =
            fun n : ℕ => Complex.ofReal ((1 - (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2)) := by
          funext n
          apply Complex.ext
          · simp only [cayleySU2Mat, cayleySU2Raw, hv0, hv1, hv2, Complex.ofReal_re,
              Matrix.cons_val_zero]
            ring_nf
          · simp only [cayleySU2Mat, cayleySU2Raw, hv0, hv1, hv2, Complex.ofReal_im,
              Matrix.cons_val_zero]
            norm_num
        rw [hcomp]
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (-1 : ℝ)).comp h_a0
      · change Tendsto (fun n : ℕ => (cayleySU2Mat ![(n : ℝ), 0, 0]).val 0 1) atTop (𝓝 (U.val 0 1))
        rw [hU01]
        have hcomp : (fun n : ℕ => (cayleySU2Mat ![(n : ℝ), 0, 0]).val 0 1) =
            fun n : ℕ => Complex.ofReal (2 * (n : ℝ) / (1 + (n : ℝ) ^ 2)) * Complex.I := by
          funext n
          apply Complex.ext
          · simp only [cayleySU2Mat, cayleySU2Raw, hv0, hv1, hv2, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
              Matrix.cons_val_zero, Matrix.cons_val_one]
            norm_num
          · simp only [cayleySU2Mat, cayleySU2Raw, hv0, hv1, hv2, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
              Matrix.cons_val_zero, Matrix.cons_val_one]
            ring_nf
        rw [hcomp]
        simpa [Function.comp_def] using
          ((Complex.continuous_ofReal.tendsto 0).comp h_a1).mul tendsto_const_nhds
      · change Tendsto (fun n : ℕ => (cayleySU2Mat ![(n : ℝ), 0, 0]).val 1 0) atTop (𝓝 (U.val 1 0))
        rw [hU10]
        have hcomp : (fun n : ℕ => (cayleySU2Mat ![(n : ℝ), 0, 0]).val 1 0) =
            fun n : ℕ => Complex.ofReal (2 * (n : ℝ) / (1 + (n : ℝ) ^ 2)) * Complex.I := by
          funext n
          apply Complex.ext
          · simp only [cayleySU2Mat, cayleySU2Raw, hv0, hv1, hv2, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
              Matrix.cons_val_zero, Matrix.cons_val_one]
            norm_num
          · simp only [cayleySU2Mat, cayleySU2Raw, hv0, hv1, hv2, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
              Matrix.cons_val_zero, Matrix.cons_val_one]
            ring_nf
        rw [hcomp]
        simpa [Function.comp_def] using
          ((Complex.continuous_ofReal.tendsto 0).comp h_a1).mul tendsto_const_nhds
      · change Tendsto (fun n : ℕ => (cayleySU2Mat ![(n : ℝ), 0, 0]).val 1 1) atTop (𝓝 (U.val 1 1))
        rw [hU11]
        have hcomp : (fun n : ℕ => (cayleySU2Mat ![(n : ℝ), 0, 0]).val 1 1) =
            fun n : ℕ => Complex.ofReal ((1 - (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2)) := by
          funext n
          apply Complex.ext
          · simp only [cayleySU2Mat, cayleySU2Raw, hv0, hv1, hv2, Complex.ofReal_re,
              Matrix.cons_val_zero, Matrix.cons_val_one]
            ring_nf
          · simp only [cayleySU2Mat, cayleySU2Raw, hv0, hv1, hv2, Complex.ofReal_im,
              Matrix.cons_val_zero, Matrix.cons_val_one]
            norm_num
        rw [hcomp]
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (-1 : ℝ)).comp h_a0
    exact mem_closure_of_tendsto hseq (Eventually.of_forall fun n => ⟨![(n : ℝ), 0, 0], rfl⟩)

private lemma continuous_complex_mk {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => (⟨f x, g x⟩ : ℂ)) := by
  have h : Continuous (fun x => Complex.ofReal (f x) + Complex.ofReal (g x) * Complex.I) :=
    (Complex.continuous_ofReal.comp hf).add
      ((Complex.continuous_ofReal.comp hg).mul (continuous_const (y := Complex.I)))
  refine h.congr fun x => ?_
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring

/-- `cayleySU2Mat` is continuous (hence Borel measurable). -/
lemma continuous_cayleySU2Mat : Continuous cayleySU2Mat := by
  rw [isInducing_su2Mat_val.continuous_iff]
  change Continuous (fun v : Fin 3 → ℝ => (cayleySU2Raw v : Fin 2 → Fin 2 → ℂ))
  have hr2 : Continuous (fun v : Fin 3 → ℝ => (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) :=
    (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).add ((continuous_apply 2).pow 2)
  have hd : Continuous (fun v : Fin 3 → ℝ => 1 + ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2)) :=
    continuous_const.add hr2
  have hd_ne : ∀ v : Fin 3 → ℝ, 1 + ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) ≠ 0 :=
    fun v => (cayley_denom_pos v).ne'
  have ha0 : Continuous (fun v : Fin 3 → ℝ =>
      (1 - ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2)) / (1 + ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2))) :=
    (continuous_const.sub hr2).div hd hd_ne
  have hak : ∀ k : Fin 3, Continuous (fun v : Fin 3 → ℝ =>
      2 * v k / (1 + ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2))) := fun k =>
    (continuous_const.mul (continuous_apply k)).div hd hd_ne
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j
  · exact continuous_complex_mk ha0 (hak 2)
  · exact continuous_complex_mk (hak 1) (hak 0)
  · exact continuous_complex_mk (hak 1).neg (hak 0)
  · exact continuous_complex_mk ha0 (hak 2).neg

lemma measurable_cayleySU2Mat : Measurable cayleySU2Mat :=
  continuous_cayleySU2Mat.measurable

/-- Coordinatewise left-translated Cayley chart on `SpatialConfig S`, indexed by `S.Edge × Fin 3`. -/
def translatedCayleyChart {S : SpatialSlice} (c : SpatialConfig S)
    (x : (S.Edge × Fin 3) → ℝ) : SpatialConfig S :=
  fun e => c e * cayleySU2Mat (fun k => x (e, k))

/-- `Fin k`-indexed version of `translatedCayleyChart` via `Fintype.equivFin (S.Edge × Fin 3)`. -/
def translatedCayleyChartFin {S : SpatialSlice} (c : SpatialConfig S)
    (y : Fin (Fintype.card (S.Edge × Fin 3)) → ℝ) : SpatialConfig S :=
  translatedCayleyChart c (y ∘ Fintype.equivFin (S.Edge × Fin 3))

/-- For every basepoint `c : SpatialConfig S`, `translatedCayleyChart c` has dense range in
    `SpatialConfig S`. -/
theorem denseRange_translatedCayleyChart {S : SpatialSlice} (c : SpatialConfig S) :
    DenseRange (translatedCayleyChart c) := by
  have h1 : DenseRange (fun f : S.Edge → (Fin 3 → ℝ) =>
      fun e => c e * cayleySU2Mat (f e)) := by
    have hcomp : (fun f : S.Edge → (Fin 3 → ℝ) => fun e => c e * cayleySU2Mat (f e)) =
        Pi.map (fun e => fun v : Fin 3 → ℝ => c e * cayleySU2Mat v) := rfl
    rw [hcomp]
    refine DenseRange.piMap fun e => ?_
    exact (Homeomorph.mulLeft (c e)).surjective.denseRange.comp
      denseRange_cayleySU2Mat (Homeomorph.mulLeft (c e)).continuous
  have heq : Set.range (translatedCayleyChart c) =
      Set.range (fun f : S.Edge → (Fin 3 → ℝ) => fun e => c e * cayleySU2Mat (f e)) := by
    ext U
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨fun e k => x (e, k), rfl⟩
    · rintro ⟨f, rfl⟩
      exact ⟨fun ek => f ek.1 ek.2, rfl⟩
  unfold DenseRange
  rw [heq]
  exact h1

theorem denseRange_translatedCayleyChartFin {S : SpatialSlice} (c : SpatialConfig S) :
    DenseRange (translatedCayleyChartFin c) := by
  have heq : Set.range (translatedCayleyChartFin c) = Set.range (translatedCayleyChart c) := by
    ext U
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y ∘ Fintype.equivFin (S.Edge × Fin 3), rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨x ∘ (Fintype.equivFin (S.Edge × Fin 3)).symm, ?_⟩
      unfold translatedCayleyChartFin
      congr 1
      funext ek
      simp
  unfold DenseRange
  rw [heq]
  exact denseRange_translatedCayleyChart c

/-- Each edge matrix `(c e * cayleySU2Mat (x(e, ·))).val` is positive-denominator rational
    in `x : (S.Edge × Fin 3) → ℝ`. -/
lemma isPosDenomRatMat2_translatedCayleyChart {S : SpatialSlice}
    (c : SpatialConfig S) (e : S.Edge) :
    IsPosDenomRatMat2 (fun x : (S.Edge × Fin 3) → ℝ => (translatedCayleyChart c x e).val) := by
  change IsPosDenomRatMat2 (fun x : (S.Edge × Fin 3) → ℝ =>
    (c e).val * (cayleySU2Mat (fun k => x (e, k))).val)
  refine isPosDenomRatMat2_mul (isPosDenomRatMat2_const (c e).val) ?_
  set Q : MvPolynomial (S.Edge × Fin 3) ℝ :=
    1 + MvPolynomial.X (e, 0) ^ 2 + MvPolynomial.X (e, 1) ^ 2 + MvPolynomial.X (e, 2) ^ 2
  have hQ_eval : ∀ x : (S.Edge × Fin 3) → ℝ,
      MvPolynomial.eval x Q = 1 + (x (e, 0) ^ 2 + x (e, 1) ^ 2 + x (e, 2) ^ 2) := by
    intro x
    simp [Q]
    ring
  have hQ_pos : ∀ x : (S.Edge × Fin 3) → ℝ, 0 < MvPolynomial.eval x Q := by
    intro x
    rw [hQ_eval x]
    positivity
  have h_a0 : IsPosDenomRat (fun x : (S.Edge × Fin 3) → ℝ =>
      (1 - (x (e, 0) ^ 2 + x (e, 1) ^ 2 + x (e, 2) ^ 2)) /
      (1 + (x (e, 0) ^ 2 + x (e, 1) ^ 2 + x (e, 2) ^ 2))) := by
    refine ⟨1 - (MvPolynomial.X (e, 0) ^ 2 + MvPolynomial.X (e, 1) ^ 2 + MvPolynomial.X (e, 2) ^ 2),
      Q, hQ_pos, fun x => ?_⟩
    rw [hQ_eval x]
    simp
  have h_ak : ∀ k : Fin 3, IsPosDenomRat (fun x : (S.Edge × Fin 3) → ℝ =>
      2 * x (e, k) / (1 + (x (e, 0) ^ 2 + x (e, 1) ^ 2 + x (e, 2) ^ 2))) := by
    intro k
    refine ⟨MvPolynomial.C 2 * MvPolynomial.X (e, k), Q, hQ_pos, fun x => ?_⟩
    rw [hQ_eval x]
    simp
  intro i j
  fin_cases i <;> fin_cases j
  · constructor
    · simpa [cayleySU2Mat, cayleySU2Raw] using h_a0
    · simpa [cayleySU2Mat, cayleySU2Raw] using h_ak 2
  · constructor
    · simpa [cayleySU2Mat, cayleySU2Raw] using h_ak 1
    · simpa [cayleySU2Mat, cayleySU2Raw] using h_ak 0
  · constructor
    · simpa [cayleySU2Mat, cayleySU2Raw] using isPosDenomRat_neg (h_ak 1)
    · simpa [cayleySU2Mat, cayleySU2Raw] using h_ak 0
  · constructor
    · simpa [cayleySU2Mat, cayleySU2Raw] using h_a0
    · simpa [cayleySU2Mat, cayleySU2Raw] using isPosDenomRat_neg (h_ak 2)

end CayleyChart

-- ============================================================================
-- Section 3: Rational Pullback of Smearing, `zeroModeFull`, and `toronDefect`
-- ============================================================================

section Pullback

variable {L : ℕ} [NeZero L]

private lemma isPosDenomRatMat2_stapleSum {S : SpatialSlice} {ι : Type*}
    {M : (ι → ℝ) → MatField S} (hM : ∀ e, IsPosDenomRatMat2 (fun x => M x e)) (e : S.Edge) :
    IsPosDenomRatMat2 (fun x => stapleSum (M x) e) := by
  unfold stapleSum
  refine isPosDenomRatMat2_add (isPosDenomRatMat2_add (isPosDenomRatMat2_add ?_ ?_) ?_) ?_
  · refine isPosDenomRatMat2_finset_sum _ _ fun p _ => ?_
    unfold staple0
    exact isPosDenomRatMat2_mul (isPosDenomRatMat2_mul (hM _) (hM _))
      (isPosDenomRatMat2_star (hM _))
  · refine isPosDenomRatMat2_finset_sum _ _ fun p _ => ?_
    unfold staple1
    exact isPosDenomRatMat2_mul (isPosDenomRatMat2_mul (isPosDenomRatMat2_star (hM _)) (hM _))
      (hM _)
  · refine isPosDenomRatMat2_finset_sum _ _ fun p _ => ?_
    unfold staple2
    exact isPosDenomRatMat2_mul (isPosDenomRatMat2_mul (isPosDenomRatMat2_star (hM _)) (hM _))
      (hM _)
  · refine isPosDenomRatMat2_finset_sum _ _ fun p _ => ?_
    unfold staple3
    exact isPosDenomRatMat2_mul (isPosDenomRatMat2_mul (hM _) (hM _))
      (isPosDenomRatMat2_star (hM _))

lemma isPosDenomRatMat2_smearN {S : SpatialSlice} {ι : Type*} (n : ℕ) (α : ℝ)
    {M : (ι → ℝ) → MatField S} (hM : ∀ e, IsPosDenomRatMat2 (fun x => M x e)) :
    ∀ e, IsPosDenomRatMat2 (fun x => smearN n α (M x) e) := by
  induction n with
  | zero => exact hM
  | succ n ih =>
    intro e
    have hstep : (fun x => smearN (n + 1) α (M x) e) =
        fun x => (1 - α) • smearN n α (M x) e +
          (α / nInc e) • stapleSum (smearN n α (M x)) e := by
      funext x
      simp [smearN, Function.iterate_succ_apply', smearStep]
    rw [hstep]
    exact isPosDenomRatMat2_add
      (isPosDenomRatMat2_smul_real (1 - α) (ih e))
      (isPosDenomRatMat2_smul_real (α / nInc e) (isPosDenomRatMat2_stapleSum ih e))

lemma isPosDenomRat_lineVal {ι : Type*} (n : ℕ) (α : ℝ) (d : Fin 3) (u v : Fin L)
    {U : (ι → ℝ) → SpatialConfig (spatialTorus3D L)}
    (hU : ∀ e, IsPosDenomRatMat2 (fun x => (U x e).val)) :
    IsPosDenomRat (fun x => lineVal n α d u v (U x)) := by
  have hsm : ∀ e, IsPosDenomRatMat2 (fun x => smearN n α (linkField (U x)) e) :=
    isPosDenomRatMat2_smearN n α hU
  unfold lineVal lineProd
  exact isPosDenomRat_halfRe (isPosDenomRatMat2_list_prod _ _ fun k _ => hsm _)

lemma isPosDenomRat_zeroModeZ {ι : Type*} (n : ℕ) (α : ℝ) (d : Fin 3)
    {U : (ι → ℝ) → SpatialConfig (spatialTorus3D L)}
    (hU : ∀ e, IsPosDenomRatMat2 (fun x => (U x e).val)) :
    IsPosDenomRat (fun x => zeroModeZ n α (U x) d) := by
  unfold zeroModeZ
  exact isPosDenomRat_const_mul _ (isPosDenomRat_finset_sum Finset.univ _ fun uv _ =>
    isPosDenomRat_pow (isPosDenomRat_lineVal n α d uv.1 uv.2 hU) 2)

lemma isPosDenomRat_crossVal {ι : Type*} (n : ℕ) (α : ℝ) (d e : Fin 3)
    (pt : Fin L × Fin L × Fin L)
    {U : (ι → ℝ) → SpatialConfig (spatialTorus3D L)}
    (hU : ∀ ed, IsPosDenomRatMat2 (fun x => (U x ed).val)) :
    IsPosDenomRat (fun x => crossVal n α d e pt (U x)) := by
  have hsm : ∀ ed, IsPosDenomRatMat2 (fun x => smearN n α (linkField (U x)) ed) :=
    isPosDenomRatMat2_smearN n α hU
  have hd : IsPosDenomRatMat2 (fun x => lineAt d pt (smearN n α (linkField (U x)))) := by
    unfold lineAt lineProdOff
    exact isPosDenomRatMat2_list_prod _ _ fun k _ => hsm _
  have he : IsPosDenomRatMat2 (fun x => lineAt e pt (smearN n α (linkField (U x)))) := by
    unfold lineAt lineProdOff
    exact isPosDenomRatMat2_list_prod _ _ fun k _ => hsm _
  unfold crossVal
  exact isPosDenomRat_mul
    (isPosDenomRat_mul (isPosDenomRat_halfRe hd) (isPosDenomRat_halfRe he))
    (isPosDenomRat_halfRe (isPosDenomRatMat2_mul hd he))

lemma isPosDenomRat_zeroModeY {ι : Type*} (n : ℕ) (α : ℝ) (j : Fin 3)
    {U : (ι → ℝ) → SpatialConfig (spatialTorus3D L)}
    (hU : ∀ ed, IsPosDenomRatMat2 (fun x => (U x ed).val)) :
    IsPosDenomRat (fun x => zeroModeY n α (U x) j) := by
  unfold zeroModeY
  exact isPosDenomRat_const_mul _ (isPosDenomRat_finset_sum Finset.univ _ fun pt _ =>
    isPosDenomRat_crossVal n α (j + 1) (j + 2) pt hU)

lemma isPosDenomRat_toronDefect_zeroModeFull {ι : Type*} (n : ℕ) (α : ℝ) (j : Fin 3)
    {U : (ι → ℝ) → SpatialConfig (spatialTorus3D L)}
    (hU : ∀ ed, IsPosDenomRatMat2 (fun x => (U x ed).val)) :
    IsPosDenomRat (fun x => toronDefect j (zeroModeFull n α (U x))) := by
  have hZ1 := isPosDenomRat_zeroModeZ (L := L) n α (j + 1) hU
  have hZ2 := isPosDenomRat_zeroModeZ (L := L) n α (j + 2) hU
  have hYj := isPosDenomRat_zeroModeY (L := L) n α j hU
  unfold toronDefect zeroModeFull
  dsimp only
  exact isPosDenomRat_sub
    (isPosDenomRat_pow (isPosDenomRat_sub hYj (isPosDenomRat_mul hZ1 hZ2)) 2)
    (isPosDenomRat_mul
      (isPosDenomRat_mul
        (isPosDenomRat_mul hZ1 (isPosDenomRat_sub (isPosDenomRat_const 1) hZ1))
        hZ2)
      (isPosDenomRat_sub (isPosDenomRat_const 1) hZ2))

/-- **Headline Theorem 1 (Edge × Fin 3 coordinates):**
    For every `L ≥ 1`, `n : ℕ`, `α ∈ [0, 1]`, and basepoint `c : SpatialConfig (spatialTorus3D L)`,
    the pullback of `toronDefect 0 ∘ zeroModeFull n α` along `translatedCayleyChart c` is a
    multivariate rational function `P / Q` with strictly positive denominator `Q(x) > 0`
    everywhere and **nonzero** numerator polynomial `P ≠ 0`. -/
theorem toronDefect_zeroModeFull_translatedCayley_rat_nonzero
    (n : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (c : SpatialConfig (spatialTorus3D L)) :
    ∃ P Q : MvPolynomial ((spatialTorus3D L).Edge × Fin 3) ℝ,
      P ≠ 0 ∧
      (∀ x, 0 < MvPolynomial.eval x Q) ∧
      (∀ x, toronDefect 0 (zeroModeFull n α (translatedCayleyChart c x)) =
        MvPolynomial.eval x P / MvPolynomial.eval x Q) ∧
      (∀ x, toronDefect 0 (zeroModeFull n α (translatedCayleyChart c x)) = 0 ↔
        MvPolynomial.eval x P = 0) := by
  obtain ⟨P, Q, hQ_pos, hrat⟩ :=
    isPosDenomRat_toronDefect_zeroModeFull (L := L) n α 0
      (isPosDenomRatMat2_translatedCayleyChart c)
  dsimp only at hrat
  have hcont : Continuous (fun U : SpatialConfig (spatialTorus3D L) =>
      toronDefect 0 (zeroModeFull n α U)) :=
    (continuous_toronDefect 0).comp (continuous_zeroModeFull n α)
  have hopen : IsOpen {U : SpatialConfig (spatialTorus3D L) |
      toronDefect 0 (zeroModeFull n α U) < 0} :=
    isOpen_lt hcont continuous_const
  have hne : {U : SpatialConfig (spatialTorus3D L) |
      toronDefect 0 (zeroModeFull n α U) < 0}.Nonempty :=
    ⟨nonAbelianSlice L, toronDefect_nonAbelianSlice_neg (L := L) n hα⟩
  obtain ⟨x₀, hx₀⟩ := (denseRange_translatedCayleyChart c).exists_mem_open hopen hne
  have hP_ne : P ≠ 0 := by
    intro hP0
    have h0 : toronDefect 0 (zeroModeFull n α (translatedCayleyChart c x₀)) = 0 := by
      rw [hrat x₀, hP0, map_zero, zero_div]
    exact lt_irrefl (0 : ℝ) (h0 ▸ hx₀)
  refine ⟨P, Q, hP_ne, hQ_pos, hrat, fun x => ?_⟩
  rw [hrat x, div_eq_zero_iff]
  exact ⟨fun h => h.resolve_right (hQ_pos x).ne', Or.inl⟩

/-- **Headline Theorem 2 (`Fin k` coordinates, Wave 7 interface):**
    Same pullback reindexed to `Fin (Fintype.card ((spatialTorus3D L).Edge × Fin 3))`,
    ready to compose directly with general `MvPolynomial (Fin k) ℝ` Lebesgue nullity. -/
theorem toronDefect_zeroModeFull_translatedCayleyFin_rat_nonzero
    (n : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (c : SpatialConfig (spatialTorus3D L)) :
    ∃ P Q : MvPolynomial (Fin (Fintype.card ((spatialTorus3D L).Edge × Fin 3))) ℝ,
      P ≠ 0 ∧
      (∀ y, 0 < MvPolynomial.eval y Q) ∧
      (∀ y, toronDefect 0 (zeroModeFull n α (translatedCayleyChartFin c y)) =
        MvPolynomial.eval y P / MvPolynomial.eval y Q) ∧
      (∀ y, toronDefect 0 (zeroModeFull n α (translatedCayleyChartFin c y)) = 0 ↔
        MvPolynomial.eval y P = 0) := by
  obtain ⟨P₀, Q₀, hP₀_ne, hQ₀_pos, hrat₀, _⟩ :=
    toronDefect_zeroModeFull_translatedCayley_rat_nonzero (L := L) n hα c
  let e := Fintype.equivFin ((spatialTorus3D L).Edge × Fin 3)
  let P := MvPolynomial.rename e P₀
  let Q := MvPolynomial.rename e Q₀
  have hP_ne : P ≠ 0 := by
    intro hP0
    apply hP₀_ne
    have hinj := MvPolynomial.rename_injective (R := ℝ) e e.injective
    exact hinj (by simpa [P] using hP0)
  have hQ_pos : ∀ y, 0 < MvPolynomial.eval y Q := by
    intro y
    change 0 < MvPolynomial.eval y (MvPolynomial.rename e Q₀)
    rw [MvPolynomial.eval_rename]
    exact hQ₀_pos (y ∘ e)
  have hrat : ∀ y, toronDefect 0 (zeroModeFull n α (translatedCayleyChartFin c y)) =
      MvPolynomial.eval y P / MvPolynomial.eval y Q := by
    intro y
    change toronDefect 0 (zeroModeFull n α (translatedCayleyChart c (y ∘ e))) =
      MvPolynomial.eval y (MvPolynomial.rename e P₀) /
      MvPolynomial.eval y (MvPolynomial.rename e Q₀)
    rw [MvPolynomial.eval_rename, MvPolynomial.eval_rename]
    exact hrat₀ (y ∘ e)
  refine ⟨P, Q, hP_ne, hQ_pos, hrat, fun y => ?_⟩
  rw [hrat y, div_eq_zero_iff]
  exact ⟨fun h => h.resolve_right (hQ_pos y).ne', Or.inl⟩

/-- Corollary: on every translated Cayley chart `c`, the preimage of `toronVariety` is
    contained in the zero locus of a nonzero `MvPolynomial (Fin k) ℝ`. -/
theorem preimage_toronVariety_subset_mvPolynomial_zeroLocus
    (n : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (c : SpatialConfig (spatialTorus3D L)) :
    ∃ P : MvPolynomial (Fin (Fintype.card ((spatialTorus3D L).Edge × Fin 3))) ℝ,
      P ≠ 0 ∧
      (translatedCayleyChartFin c) ⁻¹' ((zeroModeFull n α) ⁻¹' toronVariety) ⊆
        {y | MvPolynomial.eval y P = 0} := by
  obtain ⟨P, _, hP_ne, _, _, hiff⟩ :=
    toronDefect_zeroModeFull_translatedCayleyFin_rat_nonzero (L := L) n hα c
  refine ⟨P, hP_ne, fun y hy => ?_⟩
  exact (hiff y).mp (hy 0)

end Pullback

-- ============================================================================
-- Axiom Audits
-- ============================================================================

#print axioms denseRange_cayleySU2Mat
#print axioms denseRange_translatedCayleyChart
#print axioms toronDefect_zeroModeFull_translatedCayley_rat_nonzero
#print axioms toronDefect_zeroModeFull_translatedCayleyFin_rat_nonzero
#print axioms preimage_toronVariety_subset_mvPolynomial_zeroLocus

end

end MathIR.YM.SU2ToronCayleyPolynomialPullback
