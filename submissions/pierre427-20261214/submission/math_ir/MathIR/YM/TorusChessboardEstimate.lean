/-
  MathIR/YM/TorusChessboardEstimate.lean
  --------------------------------------
  General 1D and `d`-Dimensional Periodic Torus Chessboard Estimate
  (Fröhlich–Israel–Lieb–Simon / Osterwalder–Seiler) via an Elementary
  Finite-Set Maximizer Proof (`leanprover/lean4:v4.32.0`, Mathlib-backed,
  zero `sorry`, zero warnings, standard axioms only).

  What IS formally proved in this module:
    1. **1D Periodic Torus Reflection Geometry on `ZMod (2 * N)` (`NeZero (2 * N)`):**
       - Reflection `torusReflect N k j := 2 * k - 1 - j` across the boundary between
         `k - 1` and `k` (and opposite boundary `k + N - 1` and `k + N`), proved to be
         an involution (`torusReflect_involutive`) that bijectively swaps the two
         disjoint `N`-element halves `halfNeg N k` and `halfPos N k`.
       - Half-reflection operators `reflectLeft N k` and `reflectRight N k` on
         configurations `ZMod (2 * N) → α`, with exact product-squaring identity
         `(∏ j, f (reflectLeft N k y j)) * (∏ j, f (reflectRight N k y j)) = (∏ j, f (y j)) ^ 2`.
    2. **Unconditional 1D Torus Chessboard Estimate (`torus_chessboard_1d`):**
       - For ANY nonnegative functional `E : (ZMod (2 * N) → α) → ℝ` satisfying the
         reflection Cauchy–Schwarz inequality
         `E x ^ 2 ≤ E (reflectLeft N k x) * E (reflectRight N k x)` for every shift `k`,
         and ANY configuration `x : ZMod (2 * N) → α` (with NO positivity assumption
         on the disseminated expectations `E (fun _ => x j)`):
           `E x ^ (2 * N) ≤ ∏ j : ZMod (2 * N), E (fun _ => x j)`.
       - Proved via the elementary finite-set maximizer argument on `ZMod (2 * N) → ZMod (2 * N)`
         with `ε`-regularized denominator `E (fun _ => x i) + ε` and `ε → 0+` continuity.
    3. **Iterated `d`-Dimensional Torus Chessboard Estimate (`torus_chessboard_nd` &
       `torus_chessboard_4d`):**
       - For ANY nonnegative functional `E : ((Fin d → ZMod (2 * N)) → α) → ℝ` satisfying
         reflection Cauchy–Schwarz in each coordinate direction `μ : Fin d`:
           `E x ^ ((2 * N) ^ d) ≤ ∏ p : Fin d → ZMod (2 * N), E (fun _ => x p)`.
       - Indicator specialization (`torus_chessboard_4d_indicator` and
         `torus_chessboard_4d_indicator_rpow`): for any subset
         `Ω : Finset (Fin 4 → ZMod (2 * N))` and values `a, b : α` with `E (fun _ => b) ≤ 1`:
           `E (fun p => if p ∈ Ω then a else b) ≤ E (fun _ => a) ^ ((Ω.card : ℝ) / ((2 * N) ^ 4 : ℝ))`.
    4. **Multi-Orientation Geometric-Mean Combination (`multi_orient_chessboard_bound`):**
       - If `0 ≤ P` and `P ≤ B ^ (c i)` for each orientation `i : Fin m`
         (`m ≥ 1`, `0 ≤ B`), then `P ≤ B ^ ((∑ i, c i) / m)`.

  `what_it_does_not_establish`:
    - This module proves the abstract finite-torus chessboard estimate from the reflection
      Cauchy–Schwarz hypothesis; the concrete 4D `SU(2)` Wilson reflection positivity
      instantiation (site-hyperplane and link-bisecting) is established in
      `MathIR.YM.SU24DTorusReflectionPositivityAndLargeField`.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

open scoped BigOperators
open Finset Filter Topology

namespace MathIR.YM.TorusChessboardEstimate

section OneDimGeometry

variable (N : ℕ) [NeZero (2 * N)]

/-- Reflection on `ZMod (2 * N)` across the boundary between `k - 1` and `k`
    (and the opposite boundary between `k + N - 1` and `k + N`). -/
def torusReflect (k j : ZMod (2 * N)) : ZMod (2 * N) :=
  2 * k - 1 - j

omit [NeZero (2 * N)] in
lemma torusReflect_involutive (k : ZMod (2 * N)) :
    Function.Involutive (torusReflect N k) := by
  intro j
  unfold torusReflect
  ring

omit [NeZero (2 * N)] in
lemma torusReflect_bijective (k : ZMod (2 * N)) :
    Function.Bijective (torusReflect N k) :=
  (torusReflect_involutive N k).bijective

/-- The "positive" half `{k, k + 1, ..., k + N - 1}` of `ZMod (2 * N)`. -/
def halfPos (k : ZMod (2 * N)) : Finset (ZMod (2 * N)) :=
  (Finset.range N).image (fun i : ℕ => k + (i : ZMod (2 * N)))

/-- The "negative" half `{k - 1, k - 2, ..., k - N}` of `ZMod (2 * N)`. -/
def halfNeg (k : ZMod (2 * N)) : Finset (ZMod (2 * N)) :=
  (Finset.range N).image (fun i : ℕ => k - 1 - (i : ZMod (2 * N)))

omit [NeZero (2 * N)] in
lemma torusReflect_mem_halfPos_iff (k j : ZMod (2 * N)) :
    torusReflect N k j ∈ halfPos N k ↔ j ∈ halfNeg N k := by
  simp only [halfPos, halfNeg, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, heq⟩
    refine ⟨i, hi, ?_⟩
    have h1 : torusReflect N k (torusReflect N k j) = torusReflect N k (k + (i : ZMod (2 * N))) :=
      congrArg (torusReflect N k) heq.symm
    rw [torusReflect_involutive] at h1
    rw [h1]
    unfold torusReflect
    ring
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, hi, ?_⟩
    unfold torusReflect
    ring

omit [NeZero (2 * N)] in
lemma torusReflect_mem_halfNeg_iff (k j : ZMod (2 * N)) :
    torusReflect N k j ∈ halfNeg N k ↔ j ∈ halfPos N k := by
  rw [← torusReflect_mem_halfPos_iff, torusReflect_involutive]

omit [NeZero (2 * N)] in
lemma halfPos_disjoint_halfNeg (k : ZMod (2 * N)) :
    Disjoint (halfPos N k) (halfNeg N k) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  simp only [halfPos, halfNeg, Finset.mem_image, Finset.mem_range] at hz1 hz2
  rcases hz1 with ⟨i, hi, rfl⟩
  rcases hz2 with ⟨j, hj, heq⟩
  have hsum : ((i + j + 1 : ℕ) : ZMod (2 * N)) = 0 := by
    push_cast
    linear_combination -heq
  have hlt : i + j + 1 < 2 * N := by omega
  have hval : (((i + j + 1 : ℕ) : ZMod (2 * N))).val = 0 := by
    rw [hsum, ZMod.val_zero]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hval
  omega

lemma halfPos_union_halfNeg (k : ZMod (2 * N)) :
    halfPos N k ∪ halfNeg N k = Finset.univ := by
  ext z
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  set d : ℕ := (z - k).val
  have hd : d < 2 * N := ZMod.val_lt (z - k)
  have hz : z = k + (d : ZMod (2 * N)) := by
    have : (d : ZMod (2 * N)) = z - k := ZMod.natCast_zmod_val (z - k)
    linear_combination -this
  by_cases hlt : d < N
  · left
    simp only [halfPos, Finset.mem_image, Finset.mem_range]
    exact ⟨d, hlt, hz.symm⟩
  · right
    simp only [halfNeg, Finset.mem_image, Finset.mem_range]
    refine ⟨2 * N - 1 - d, by omega, ?_⟩
    have hcast : ((2 * N - 1 - d : ℕ) : ZMod (2 * N)) = -(1 : ZMod (2 * N)) - (d : ZMod (2 * N)) := by
      have h1 : (2 * N - 1 - d) + (1 + d) = 2 * N := by omega
      have h2 : (((2 * N - 1 - d) + (1 + d) : ℕ) : ZMod (2 * N)) = 0 := by
        rw [h1]; exact ZMod.natCast_self (2 * N)
      push_cast at h2
      linear_combination h2
    rw [hz, hcast]
    ring

lemma mem_halfNeg_iff_not_mem_halfPos (k j : ZMod (2 * N)) :
    j ∈ halfNeg N k ↔ j ∉ halfPos N k := by
  constructor
  · intro hj hpos
    exact Finset.disjoint_left.mp (halfPos_disjoint_halfNeg N k) hpos hj
  · intro hnot
    have hmem : j ∈ halfPos N k ∪ halfNeg N k := by
      rw [halfPos_union_halfNeg N k]; exact Finset.mem_univ j
    exact (Finset.mem_union.mp hmem).resolve_left hnot

/-- Left-half reflection of a configuration `x : ZMod (2 * N) → α`: keeps `halfNeg N k`
    and reflects it into `halfPos N k`. -/
def reflectLeft {α : Type*} (k : ZMod (2 * N)) (x : ZMod (2 * N) → α) :
    ZMod (2 * N) → α :=
  fun j => if j ∈ halfNeg N k then x j else x (torusReflect N k j)

/-- Right-half reflection of a configuration `x : ZMod (2 * N) → α`: keeps `halfPos N k`
    and reflects it into `halfNeg N k`. -/
def reflectRight {α : Type*} (k : ZMod (2 * N)) (x : ZMod (2 * N) → α) :
    ZMod (2 * N) → α :=
  fun j => if j ∈ halfPos N k then x j else x (torusReflect N k j)

omit [NeZero (2 * N)] in
lemma reflectLeft_comp {α β : Type*} (k : ZMod (2 * N)) (f : α → β) (x : ZMod (2 * N) → α) :
    f ∘ reflectLeft N k x = reflectLeft N k (f ∘ x) := by
  funext j
  simp only [Function.comp, reflectLeft]
  split_ifs <;> rfl

omit [NeZero (2 * N)] in
lemma reflectRight_comp {α β : Type*} (k : ZMod (2 * N)) (f : α → β) (x : ZMod (2 * N) → α) :
    f ∘ reflectRight N k x = reflectRight N k (f ∘ x) := by
  funext j
  simp only [Function.comp, reflectRight]
  split_ifs <;> rfl

/-- Exact product-squaring identity for `reflectLeft` and `reflectRight`. -/
lemma prod_reflectLeft_mul_reflectRight {α : Type*} (k : ZMod (2 * N))
    (f : α → ℝ) (x : ZMod (2 * N) → α) :
    (∏ j : ZMod (2 * N), f (reflectLeft N k x j)) *
      (∏ j : ZMod (2 * N), f (reflectRight N k x j)) =
    (∏ j : ZMod (2 * N), f (x j)) ^ 2 := by
  have hdisj := halfPos_disjoint_halfNeg N k
  have hunion := halfPos_union_halfNeg N k
  have hL : ∏ j : ZMod (2 * N), f (reflectLeft N k x j) =
      (∏ j ∈ halfNeg N k, f (x j)) ^ 2 := by
    rw [← hunion, Finset.prod_union hdisj]
    have h1 : ∏ j ∈ halfPos N k, f (reflectLeft N k x j) =
        ∏ j ∈ halfNeg N k, f (x j) := by
      refine Finset.prod_bij (fun j _ => torusReflect N k j) ?_ ?_ ?_ ?_
      · intro j hj; exact (torusReflect_mem_halfNeg_iff N k j).mpr hj
      · intro j₁ _ j₂ _ heq; exact (torusReflect_bijective N k).1 heq
      · intro j hj
        refine ⟨torusReflect N k j, (torusReflect_mem_halfPos_iff N k j).mpr hj,
          torusReflect_involutive N k j⟩
      · intro j hj
        have hnot : j ∉ halfNeg N k :=
          Finset.disjoint_left.mp hdisj hj
        simp [reflectLeft, hnot]
    have h2 : ∏ j ∈ halfNeg N k, f (reflectLeft N k x j) =
        ∏ j ∈ halfNeg N k, f (x j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [reflectLeft, hj]
    rw [h1, h2, sq]
  have hR : ∏ j : ZMod (2 * N), f (reflectRight N k x j) =
      (∏ j ∈ halfPos N k, f (x j)) ^ 2 := by
    rw [← hunion, Finset.prod_union hdisj]
    have h1 : ∏ j ∈ halfPos N k, f (reflectRight N k x j) =
        ∏ j ∈ halfPos N k, f (x j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [reflectRight, hj]
    have h2 : ∏ j ∈ halfNeg N k, f (reflectRight N k x j) =
        ∏ j ∈ halfPos N k, f (x j) := by
      refine Finset.prod_bij (fun j _ => torusReflect N k j) ?_ ?_ ?_ ?_
      · intro j hj; exact (torusReflect_mem_halfPos_iff N k j).mpr hj
      · intro j₁ _ j₂ _ heq; exact (torusReflect_bijective N k).1 heq
      · intro j hj
        refine ⟨torusReflect N k j, (torusReflect_mem_halfNeg_iff N k j).mpr hj,
          torusReflect_involutive N k j⟩
      · intro j hj
        have hnot : j ∉ halfPos N k :=
          Finset.disjoint_right.mp hdisj hj
        simp [reflectRight, hnot]
    rw [h1, h2, sq]
  rw [hL, hR, ← mul_pow, mul_comm, ← Finset.prod_union hdisj, hunion]

end OneDimGeometry

section RunLengthAndChessboard1D

variable {N : ℕ} [NeZero (2 * N)]

lemma two_mul_pos_of_neZero : 0 < 2 * N :=
  Nat.pos_of_ne_zero (NeZero.ne (2 * N))

/-- Predicate: configuration `y : ZMod (2 * N) → β` has a constant block of length `r`
    ending at `k - 1`, i.e., `y (k - 1 - i) = y (k - 1)` for all `i < r`. -/
def HasRunEndingAt {β : Type*} (y : ZMod (2 * N) → β) (k : ZMod (2 * N)) (r : ℕ) : Prop :=
  ∀ i : ℕ, i < r → y (k - 1 - (i : ZMod (2 * N))) = y (k - 1)

/-- If `y` has a run of length `2 * N` ending at `k - 1`, then `y` is constant. -/
lemma eq_const_of_hasRunEndingAt_full {β : Type*}
    {y : ZMod (2 * N) → β} {k : ZMod (2 * N)} (h : HasRunEndingAt y k (2 * N)) :
    ∀ j : ZMod (2 * N), y j = y (k - 1) := by
  intro j
  set d : ℕ := (k - 1 - j).val
  have hd : d < 2 * N := ZMod.val_lt (k - 1 - j)
  have hj : k - 1 - (d : ZMod (2 * N)) = j := by
    have : (d : ZMod (2 * N)) = k - 1 - j := ZMod.natCast_zmod_val (k - 1 - j)
    linear_combination -this
  rw [← hj]
  exact h d hd

/-- Reflecting `y` across `k` doubles a run of length `r ≤ N` ending at `k - 1`
    into a run of length `2 * r` ending at `k + r - 1`, and turns a run of length `r > N`
    into a constant configuration (run length `2 * N`). -/
lemma reflectLeft_increases_run {β : Type*}
    {y : ZMod (2 * N) → β} {k : ZMod (2 * N)} {r : ℕ}
    (hr_pos : 1 ≤ r)
    (hrun : HasRunEndingAt y k r) :
    ∃ k' : ZMod (2 * N), HasRunEndingAt (reflectLeft N k y) k' (min (2 * r) (2 * N)) := by
  have hmem_neg : ∀ i : ℕ, i < N → k - 1 - (i : ZMod (2 * N)) ∈ halfNeg N k := fun i hi => by
    simp only [halfNeg, Finset.mem_image, Finset.mem_range]
    exact ⟨i, hi, rfl⟩
  have hnot_neg : ∀ i : ℕ, i < N → k + (i : ZMod (2 * N)) ∉ halfNeg N k := fun i hi => by
    rw [mem_halfNeg_iff_not_mem_halfPos N k, not_not]
    simp only [halfPos, Finset.mem_image, Finset.mem_range]
    exact ⟨i, hi, rfl⟩
  by_cases hle : r ≤ N
  · have hmin : min (2 * r) (2 * N) = 2 * r := min_eq_left (by omega)
    rw [hmin]
    refine ⟨k + (r : ZMod (2 * N)), ?_⟩
    have hval_base : reflectLeft N k y (k + (r : ZMod (2 * N)) - 1) = y (k - 1) := by
      have hidx : k + (r : ZMod (2 * N)) - 1 = k + ((r - 1 : ℕ) : ZMod (2 * N)) := by
        have : ((r - 1 : ℕ) : ZMod (2 * N)) = (r : ZMod (2 * N)) - 1 := by
          rw [Nat.cast_sub hr_pos, Nat.cast_one]
        rw [this]; ring
      rw [hidx]
      have hnot : k + ((r - 1 : ℕ) : ZMod (2 * N)) ∉ halfNeg N k :=
        hnot_neg (r - 1) (by omega)
      simp only [reflectLeft, hnot, ↓reduceIte]
      have hrefl : torusReflect N k (k + ((r - 1 : ℕ) : ZMod (2 * N))) =
          k - 1 - ((r - 1 : ℕ) : ZMod (2 * N)) := by
        unfold torusReflect; ring
      rw [hrefl]
      exact hrun (r - 1) (by omega)
    intro i hi
    rw [hval_base]
    by_cases hir : i < r
    · have hidx : k + (r : ZMod (2 * N)) - 1 - (i : ZMod (2 * N)) =
          k + ((r - 1 - i : ℕ) : ZMod (2 * N)) := by
        have h1 : ((r - 1 - i : ℕ) : ZMod (2 * N)) = (r : ZMod (2 * N)) - 1 - (i : ZMod (2 * N)) := by
          have : r - 1 - i + (1 + i) = r := by omega
          have h2 : ((r - 1 - i + (1 + i) : ℕ) : ZMod (2 * N)) = (r : ZMod (2 * N)) := by rw [this]
          push_cast at h2
          linear_combination h2
        rw [h1]; ring
      rw [hidx]
      have hnot : k + ((r - 1 - i : ℕ) : ZMod (2 * N)) ∉ halfNeg N k :=
        hnot_neg (r - 1 - i) (by omega)
      simp only [reflectLeft, hnot, ↓reduceIte]
      have hrefl : torusReflect N k (k + ((r - 1 - i : ℕ) : ZMod (2 * N))) =
          k - 1 - ((r - 1 - i : ℕ) : ZMod (2 * N)) := by
        unfold torusReflect; ring
      rw [hrefl]
      exact hrun (r - 1 - i) (by omega)
    · have hidx : k + (r : ZMod (2 * N)) - 1 - (i : ZMod (2 * N)) =
          k - 1 - ((i - r : ℕ) : ZMod (2 * N)) := by
        have h1 : ((i - r : ℕ) : ZMod (2 * N)) = (i : ZMod (2 * N)) - (r : ZMod (2 * N)) := by
          rw [Nat.cast_sub (by omega)]
        rw [h1]; ring
      rw [hidx]
      have hmem : k - 1 - ((i - r : ℕ) : ZMod (2 * N)) ∈ halfNeg N k :=
        hmem_neg (i - r) (by omega)
      simp only [reflectLeft, hmem, ↓reduceIte]
      exact hrun (i - r) (by omega)
  · have hmin : min (2 * r) (2 * N) = 2 * N := min_eq_right (by omega)
    rw [hmin]
    refine ⟨k, ?_⟩
    have hconst : ∀ j : ZMod (2 * N), reflectLeft N k y j = y (k - 1) := by
      intro j
      unfold reflectLeft
      by_cases hj : j ∈ halfNeg N k
      · simp only [hj, ↓reduceIte]
        simp only [halfNeg, Finset.mem_image, Finset.mem_range] at hj
        rcases hj with ⟨i, hi, rfl⟩
        exact hrun i (by omega)
      · simp only [hj, ↓reduceIte]
        have hrefl_mem : torusReflect N k j ∈ halfNeg N k := by
          rw [torusReflect_mem_halfNeg_iff]
          exact not_not.mp ((mem_halfNeg_iff_not_mem_halfPos N k j).not.mp hj)
        simp only [halfNeg, Finset.mem_image, Finset.mem_range] at hrefl_mem
        rcases hrefl_mem with ⟨i, hi, heq⟩
        rw [← heq]
        exact hrun i (by omega)
    intro i _
    rw [hconst, hconst]

/-- **Unconditional 1D Periodic Torus Chessboard Estimate:**
    For ANY `N ≥ 1` (`[NeZero (2 * N)]`), ANY nonnegative functional
    `E : (ZMod (2 * N) → α) → ℝ` satisfying reflection Cauchy–Schwarz across every
    shift `k : ZMod (2 * N)`, and ANY configuration `x : ZMod (2 * N) → α`
    (with NO positivity assumption on the disseminated expectations):
      `E x ^ (2 * N) ≤ ∏ j : ZMod (2 * N), E (fun _ => x j)`. -/
theorem torus_chessboard_1d {α : Type*}
    (E : (ZMod (2 * N) → α) → ℝ)
    (hnonneg : ∀ y, 0 ≤ E y)
    (hCS : ∀ (k : ZMod (2 * N)) (y : ZMod (2 * N) → α),
      E y ^ 2 ≤ E (reflectLeft N k y) * E (reflectRight N k y))
    (x : ZMod (2 * N) → α) :
    E x ^ (2 * N) ≤ ∏ j : ZMod (2 * N), E (fun _ => x j) := by
  have h2N_pos : 0 < 2 * N := two_mul_pos_of_neZero
  -- Step 1: Prove the ε-regularized inequality for every ε > 0.
  have h_eps : ∀ ε : ℝ, 0 < ε →
      E x ^ (2 * N) ≤ ∏ j : ZMod (2 * N), (E (fun _ => x j) + ε) := by
    intro ε hε
    let D : ZMod (2 * N) → ℝ := fun i => E (fun _ => x i) + ε
    have hD_pos : ∀ i, 0 < D i := fun i => add_pos_of_nonneg_of_pos (hnonneg _) hε
    let R : (ZMod (2 * N) → ZMod (2 * N)) → ℝ :=
      fun y => E (x ∘ y) ^ (2 * N) / ∏ j : ZMod (2 * N), D (y j)
    have hR_nonneg : ∀ y, 0 ≤ R y := fun y =>
      div_nonneg (pow_nonneg (hnonneg _) _)
        (Finset.prod_nonneg fun j _ => le_of_lt (hD_pos (y j)))
    have hR_CS : ∀ (k : ZMod (2 * N)) (y : ZMod (2 * N) → ZMod (2 * N)),
        R y ^ 2 ≤ R (reflectLeft N k y) * R (reflectRight N k y) := by
      intro k y
      dsimp only [R]
      rw [div_pow, div_mul_div_comm, prod_reflectLeft_mul_reflectRight N k D y]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      rw [← mul_pow, ← pow_mul, mul_comm (2 * N) 2, pow_mul]
      refine pow_le_pow_left₀ (sq_nonneg _) ?_ (2 * N)
      rw [reflectLeft_comp, reflectRight_comp]
      exact hCS k (x ∘ y)
    have huniv_ne : (Finset.univ : Finset (ZMod (2 * N) → ZMod (2 * N))).Nonempty :=
      ⟨id, Finset.mem_univ id⟩
    rcases Finset.exists_max_image Finset.univ R huniv_ne with ⟨y₀, _, hy₀_max⟩
    set M := R y₀
    have hM_ge : ∀ y, R y ≤ M := fun y => hy₀_max y (Finset.mem_univ y)
    have hM_le_one : M ≤ 1 := by
      by_cases hM0 : M ≤ 0
      · linarith
      · push Not at hM0
        have hex_run : ∃ r : ℕ, r ≤ 2 * N ∧
            (∃ (y : ZMod (2 * N) → ZMod (2 * N)) (k : ZMod (2 * N)),
              R y = M ∧ HasRunEndingAt y k r) ∧
            ∀ r' : ℕ, r' ≤ 2 * N →
              (∃ (y : ZMod (2 * N) → ZMod (2 * N)) (k : ZMod (2 * N)),
                R y = M ∧ HasRunEndingAt y k r') → r' ≤ r := by
          classical
          let S : Finset ℕ := (Finset.range (2 * N + 1)).filter fun r =>
            ∃ (y : ZMod (2 * N) → ZMod (2 * N)) (k : ZMod (2 * N)),
              R y = M ∧ HasRunEndingAt y k r
          have h1_mem : 1 ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_range]
            refine ⟨by omega, y₀, 0, rfl, fun i hi => ?_⟩
            have hi0 : i = 0 := by omega
            subst hi0
            simp
          rcases Finset.exists_max_image S id ⟨1, h1_mem⟩ with ⟨r, hr_mem, hr_max⟩
          simp only [S, Finset.mem_filter, Finset.mem_range] at hr_mem
          refine ⟨r, by omega, hr_mem.2, fun r' hr' hex' => ?_⟩
          have hr'_mem : r' ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, hex'⟩
          exact hr_max r' hr'_mem
        rcases hex_run with ⟨r, hr_le, ⟨y, k, hy_max, hrun⟩, hr_maximal⟩
        have hr_ge_one : 1 ≤ r := by
          refine hr_maximal 1 (by omega) ⟨y₀, 0, rfl, fun i hi => ?_⟩
          have hi0 : i = 0 := by omega
          subst hi0
          simp
        have hr_eq : r = 2 * N := by
          by_contra hne
          have hr_lt : r < 2 * N := by omega
          have hL_max : R (reflectLeft N k y) = M := by
            have h1 := hR_CS k y
            rw [hy_max] at h1
            have hL_le := hM_ge (reflectLeft N k y)
            have hR_le := hM_ge (reflectRight N k y)
            by_contra hneL
            have hL_lt : R (reflectLeft N k y) < M := lt_of_le_of_ne hL_le hneL
            have hprod_lt : R (reflectLeft N k y) * R (reflectRight N k y) < M * M := by
              calc R (reflectLeft N k y) * R (reflectRight N k y)
                  ≤ R (reflectLeft N k y) * M :=
                    mul_le_mul_of_nonneg_left hR_le (hR_nonneg _)
                _ < M * M := mul_lt_mul_of_pos_right hL_lt hM0
            rw [sq] at h1
            linarith
          rcases reflectLeft_increases_run hr_ge_one hrun with ⟨k', hrun'⟩
          have hle_r := hr_maximal (min (2 * r) (2 * N)) (min_le_right _ _)
            ⟨reflectLeft N k y, k', hL_max, hrun'⟩
          have hgt : r < min (2 * r) (2 * N) := lt_min (by omega) hr_lt
          omega
        rw [hr_eq] at hrun
        have hy_const : ∀ j : ZMod (2 * N), y j = y (k - 1) :=
          eq_const_of_hasRunEndingAt_full hrun
        set i₀ := y (k - 1)
        have hcomp_const : x ∘ y = fun _ => x i₀ := by
          funext j; simp [Function.comp, hy_const j, i₀]
        have hden_const : ∏ j : ZMod (2 * N), D (y j) = D i₀ ^ (2 * N) := by
          have : ∀ j : ZMod (2 * N), D (y j) = D i₀ := fun j => by rw [hy_const j]
          simp [this, Finset.prod_const, ZMod.card]
        rw [← hy_max]
        dsimp only [R]
        rw [hcomp_const, hden_const]
        have hnum_le : E (fun _ => x i₀) ^ (2 * N) ≤ D i₀ ^ (2 * N) := by
          refine pow_le_pow_left₀ (hnonneg _) ?_ (2 * N)
          dsimp only [D]; linarith
        exact (div_le_one (pow_pos (hD_pos i₀) _)).mpr hnum_le
    have hid : R id ≤ 1 := (hM_ge id).trans hM_le_one
    dsimp only [R] at hid
    have hden_pos : 0 < ∏ j : ZMod (2 * N), D j := Finset.prod_pos fun j _ => hD_pos j
    have h1 := (div_le_one hden_pos).mp hid
    simpa [Function.comp, id, D] using h1
  -- Step 2: Let `ε → 0+` using continuity of `fun ε => ∏ j, (E (fun _ => x j) + ε)`.
  have htend : Tendsto (fun ε : ℝ => ∏ j : ZMod (2 * N), (E (fun _ => x j) + ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∏ j : ZMod (2 * N), E (fun _ => x j))) := by
    have h1 : ∀ j : ZMod (2 * N), Tendsto (fun ε : ℝ => E (fun _ => x j) + ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (E (fun _ => x j))) := fun j => by
      have h0 : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (tendsto_const_nhds (x := E (fun _ => x j))).add h0
    exact tendsto_finsetProd Finset.univ fun j _ => h1 j
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε => h_eps ε hε)

end RunLengthAndChessboard1D

section MultiDimChessboard

variable {N : ℕ} [NeZero (2 * N)]

/-- Reflection of a `d`-dimensional torus configuration `x : (Fin d → ZMod (2 * N)) → α`
    along coordinate `μ : Fin d` across shift `k`, keeping the `halfNeg` side. -/
def reflectLeftCoord {d : ℕ} {α : Type*} (μ : Fin d) (k : ZMod (2 * N))
    (x : (Fin d → ZMod (2 * N)) → α) : (Fin d → ZMod (2 * N)) → α :=
  fun p => if p μ ∈ halfNeg N k then x p else x (Function.update p μ (torusReflect N k (p μ)))

/-- Reflection of a `d`-dimensional torus configuration `x : (Fin d → ZMod (2 * N)) → α`
    along coordinate `μ : Fin d` across shift `k`, keeping the `halfPos` side. -/
def reflectRightCoord {d : ℕ} {α : Type*} (μ : Fin d) (k : ZMod (2 * N))
    (x : (Fin d → ZMod (2 * N)) → α) : (Fin d → ZMod (2 * N)) → α :=
  fun p => if p μ ∈ halfPos N k then x p else x (Function.update p μ (torusReflect N k (p μ)))

/-- **Iterated `d`-Dimensional Torus Chessboard Estimate:**
    For any `d : ℕ`, `N ≥ 1`, and nonnegative functional `E : ((Fin d → ZMod (2 * N)) → α) → ℝ`
    satisfying reflection Cauchy–Schwarz in each coordinate `μ : Fin d`:
      `E x ^ ((2 * N) ^ d) ≤ ∏ p : Fin d → ZMod (2 * N), E (fun _ => x p)`. -/
theorem torus_chessboard_nd {α : Type*} :
    ∀ (d : ℕ) (E : ((Fin d → ZMod (2 * N)) → α) → ℝ),
      (∀ y, 0 ≤ E y) →
      (∀ (μ : Fin d) (k : ZMod (2 * N)) (y : (Fin d → ZMod (2 * N)) → α),
        E y ^ 2 ≤ E (reflectLeftCoord μ k y) * E (reflectRightCoord μ k y)) →
      ∀ (x : (Fin d → ZMod (2 * N)) → α),
        E x ^ ((2 * N) ^ d) ≤ ∏ p : Fin d → ZMod (2 * N), E (fun _ => x p) := by
  intro d
  induction d with
  | zero =>
    intro E _ _ x
    simp only [pow_zero, pow_one]
    rw [Fintype.prod_unique]
    refine le_of_eq (congrArg E ?_)
    funext p; congr 1; funext i; exact Fin.elim0 i
  | succ d ih =>
    intro E hnonneg hCS x
    let sliceE : (ZMod (2 * N) → ((Fin d → ZMod (2 * N)) → α)) → ℝ :=
      fun f => E (fun p => f (p 0) (Fin.tail p))
    have hslice_nonneg : ∀ f, 0 ≤ sliceE f := fun f => hnonneg _
    have hslice_CS : ∀ (k : ZMod (2 * N)) (f : ZMod (2 * N) → ((Fin d → ZMod (2 * N)) → α)),
        sliceE f ^ 2 ≤ sliceE (reflectLeft N k f) * sliceE (reflectRight N k f) := by
      intro k f
      have hL : (fun p : Fin (d + 1) → ZMod (2 * N) => reflectLeft N k f (p 0) (Fin.tail p)) =
          reflectLeftCoord (0 : Fin (d + 1)) k (fun p => f (p 0) (Fin.tail p)) := by
        funext p
        unfold reflectLeft reflectLeftCoord
        split_ifs with h
        · rfl
        · simp
      have hR : (fun p : Fin (d + 1) → ZMod (2 * N) => reflectRight N k f (p 0) (Fin.tail p)) =
          reflectRightCoord (0 : Fin (d + 1)) k (fun p => f (p 0) (Fin.tail p)) := by
        funext p
        unfold reflectRight reflectRightCoord
        split_ifs with h
        · rfl
        · simp
      dsimp only [sliceE]
      rw [hL, hR]
      exact hCS 0 k (fun p => f (p 0) (Fin.tail p))
    let f₀ : ZMod (2 * N) → ((Fin d → ZMod (2 * N)) → α) :=
      fun j q => x (Fin.cons j q)
    have hx_eq : (fun p : Fin (d + 1) → ZMod (2 * N) => f₀ (p 0) (Fin.tail p)) = x := by
      funext p; dsimp only [f₀]; rw [Fin.cons_self_tail]
    have hstep0 : E x ^ (2 * N) ≤
        ∏ j : ZMod (2 * N), E (fun p => x (Fin.cons j (Fin.tail p))) := by
      have h1 := torus_chessboard_1d sliceE hslice_nonneg hslice_CS f₀
      simpa [sliceE, hx_eq, f₀] using h1
    let E_tail : ((Fin d → ZMod (2 * N)) → α) → ℝ :=
      fun g => E (fun p => g (Fin.tail p))
    have hE_tail_nonneg : ∀ g, 0 ≤ E_tail g := fun g => hnonneg _
    have hE_tail_CS : ∀ (μ : Fin d) (k : ZMod (2 * N)) (g : (Fin d → ZMod (2 * N)) → α),
        E_tail g ^ 2 ≤ E_tail (reflectLeftCoord μ k g) * E_tail (reflectRightCoord μ k g) := by
      intro μ k g
      have hL : (fun p : Fin (d + 1) → ZMod (2 * N) => reflectLeftCoord μ k g (Fin.tail p)) =
          reflectLeftCoord μ.succ k (fun p => g (Fin.tail p)) := by
        funext p
        unfold reflectLeftCoord
        have htail : Fin.tail p μ = p μ.succ := rfl
        rw [htail]
        split_ifs with h
        · rfl
        · congr 1
          funext i
          simp only [Fin.tail, Function.update]
          by_cases hi : i = μ
          · subst hi; simp
          · have his : i.succ ≠ μ.succ := fun h' => hi (Fin.succ_injective _ h')
            simp [hi, his]
      have hR : (fun p : Fin (d + 1) → ZMod (2 * N) => reflectRightCoord μ k g (Fin.tail p)) =
          reflectRightCoord μ.succ k (fun p => g (Fin.tail p)) := by
        funext p
        unfold reflectRightCoord
        have htail : Fin.tail p μ = p μ.succ := rfl
        rw [htail]
        split_ifs with h
        · rfl
        · congr 1
          funext i
          simp only [Fin.tail, Function.update]
          by_cases hi : i = μ
          · subst hi; simp
          · have his : i.succ ≠ μ.succ := fun h' => hi (Fin.succ_injective _ h')
            simp [hi, his]
      dsimp only [E_tail]
      rw [hL, hR]
      exact hCS μ.succ k (fun p => g (Fin.tail p))
    calc E x ^ ((2 * N) ^ (d + 1))
        = (E x ^ (2 * N)) ^ ((2 * N) ^ d) := by
          rw [← pow_mul, pow_succ']
      _ ≤ (∏ j : ZMod (2 * N), E_tail (f₀ j)) ^ ((2 * N) ^ d) := by
          exact pow_le_pow_left₀ (pow_nonneg (hnonneg _) _) hstep0 _
      _ = ∏ j : ZMod (2 * N), E_tail (f₀ j) ^ ((2 * N) ^ d) := by
          rw [Finset.prod_pow]
      _ ≤ ∏ j : ZMod (2 * N), ∏ q : Fin d → ZMod (2 * N), E (fun _ => x (Fin.cons j q)) := by
          refine Finset.prod_le_prod (fun j _ => pow_nonneg (hE_tail_nonneg _) _) fun j _ => ?_
          exact ih E_tail hE_tail_nonneg hE_tail_CS (f₀ j)
      _ = ∏ p : Fin (d + 1) → ZMod (2 * N), E (fun _ => x p) := by
          rw [← Fintype.prod_prod_type']
          refine Fintype.prod_equiv (Fin.consEquiv (fun _ => ZMod (2 * N))) _ _ ?_
          intro jq
          rfl

/-- **4D Periodic Torus Chessboard Estimate.** -/
theorem torus_chessboard_4d {α : Type*}
    (E : ((Fin 4 → ZMod (2 * N)) → α) → ℝ)
    (hnonneg : ∀ y, 0 ≤ E y)
    (hCS : ∀ (μ : Fin 4) (k : ZMod (2 * N)) (y : (Fin 4 → ZMod (2 * N)) → α),
      E y ^ 2 ≤ E (reflectLeftCoord μ k y) * E (reflectRightCoord μ k y))
    (x : (Fin 4 → ZMod (2 * N)) → α) :
    E x ^ ((2 * N) ^ 4) ≤ ∏ p : Fin 4 → ZMod (2 * N), E (fun _ => x p) :=
  torus_chessboard_nd 4 E hnonneg hCS x

/-- **4D Torus Indicator Chessboard Estimate (Integer Power Form):**
    For any subset `Ω` of `(ZMod (2 * N))^4` and values `a, b` with `E (fun _ => b) ≤ 1`:
      `E (fun p => if p ∈ Ω then a else b) ^ ((2 * N) ^ 4) ≤ E (fun _ => a) ^ Ω.card`. -/
theorem torus_chessboard_4d_indicator {α : Type*}
    (E : ((Fin 4 → ZMod (2 * N)) → α) → ℝ)
    (hnonneg : ∀ y, 0 ≤ E y)
    (hCS : ∀ (μ : Fin 4) (k : ZMod (2 * N)) (y : (Fin 4 → ZMod (2 * N)) → α),
      E y ^ 2 ≤ E (reflectLeftCoord μ k y) * E (reflectRightCoord μ k y))
    (a b : α) (hb : E (fun _ => b) ≤ 1)
    (Ω : Finset (Fin 4 → ZMod (2 * N))) :
    E (fun p => if p ∈ Ω then a else b) ^ ((2 * N) ^ 4) ≤ E (fun _ => a) ^ Ω.card := by
  calc E (fun p => if p ∈ Ω then a else b) ^ ((2 * N) ^ 4)
      ≤ ∏ p : Fin 4 → ZMod (2 * N), E (fun _ => if p ∈ Ω then a else b) :=
        torus_chessboard_4d E hnonneg hCS _
    _ = ∏ p : Fin 4 → ZMod (2 * N), (if p ∈ Ω then E (fun _ => a) else E (fun _ => b)) := by
        refine Finset.prod_congr rfl fun p _ => ?_
        split_ifs <;> rfl
    _ ≤ ∏ p : Fin 4 → ZMod (2 * N), (if p ∈ Ω then E (fun _ => a) else 1) := by
        refine Finset.prod_le_prod (fun p _ => by split_ifs <;> exact hnonneg _) fun p _ => ?_
        split_ifs
        · exact le_rfl
        · exact hb
    _ = E (fun _ => a) ^ Ω.card := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        congr 1
        simp

/-- **4D Torus Indicator Chessboard Estimate (Real Power Form):**
    `E (fun p => if p ∈ Ω then a else b) ≤ E (fun _ => a) ^ ((Ω.card : ℝ) / (((2 * N) ^ 4 : ℕ) : ℝ))`. -/
theorem torus_chessboard_4d_indicator_rpow {α : Type*}
    (E : ((Fin 4 → ZMod (2 * N)) → α) → ℝ)
    (hnonneg : ∀ y, 0 ≤ E y)
    (hCS : ∀ (μ : Fin 4) (k : ZMod (2 * N)) (y : (Fin 4 → ZMod (2 * N)) → α),
      E y ^ 2 ≤ E (reflectLeftCoord μ k y) * E (reflectRightCoord μ k y))
    (a b : α) (hb : E (fun _ => b) ≤ 1)
    (Ω : Finset (Fin 4 → ZMod (2 * N))) :
    E (fun p => if p ∈ Ω then a else b) ≤
      E (fun _ => a) ^ ((Ω.card : ℝ) / (((2 * N) ^ 4 : ℕ) : ℝ)) := by
  have h1 := torus_chessboard_4d_indicator E hnonneg hCS a b hb Ω
  set V : ℕ := (2 * N) ^ 4
  have hV_pos : (0 : ℝ) < (V : ℝ) := by
    have : 0 < V := pow_pos two_mul_pos_of_neZero 4
    exact Nat.cast_pos.mpr this
  have hLHS_nonneg : 0 ≤ E (fun p => if p ∈ Ω then a else b) := hnonneg _
  have ha_nonneg : 0 ≤ E (fun _ => a) := hnonneg _
  have hpow : (E (fun p => if p ∈ Ω then a else b) ^ V) ^ ((V : ℝ)⁻¹) ≤
      (E (fun _ => a) ^ Ω.card) ^ ((V : ℝ)⁻¹) :=
    Real.rpow_le_rpow (pow_nonneg hLHS_nonneg V) h1 (inv_nonneg.mpr (le_of_lt hV_pos))
  rw [← Real.rpow_natCast (E (fun p => if p ∈ Ω then a else b)) V,
      ← Real.rpow_mul hLHS_nonneg, mul_inv_cancel₀ (ne_of_gt hV_pos), Real.rpow_one] at hpow
  rw [← Real.rpow_natCast (E (fun _ => a)) Ω.card,
      ← Real.rpow_mul ha_nonneg, ← div_eq_mul_inv] at hpow
  exact hpow

/-- **Multi-Orientation Geometric-Mean Combination:**
    If `0 ≤ P` and `P ≤ B ^ (c i)` for each orientation `i : Fin m` (`m ≥ 1`, `0 ≤ B`),
    then `P ≤ B ^ ((∑ i, c i) / (m : ℝ))`. -/
theorem multi_orient_chessboard_bound {m : ℕ} (hm : 0 < m)
    {P B : ℝ} (hP : 0 ≤ P) (hB : 0 ≤ B)
    (c : Fin m → ℝ) (hbound : ∀ i : Fin m, P ≤ B ^ (c i)) :
    P ≤ B ^ ((∑ i : Fin m, c i) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  by_cases hB0 : B = 0
  · subst hB0
    by_cases hsum : (∑ i : Fin m, c i) = 0
    · rw [hsum, zero_div, Real.rpow_zero]
      have h0 := hbound ⟨0, hm⟩
      by_cases hc0 : c ⟨0, hm⟩ = 0
      · rw [hc0, Real.rpow_zero] at h0; exact h0
      · rw [Real.zero_rpow hc0] at h0; linarith
    · have hex : ∃ i : Fin m, c i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hsum (Finset.sum_eq_zero fun i _ => hall i)
      rcases hex with ⟨i, hi⟩
      have h0 := hbound i
      rw [Real.zero_rpow hi] at h0
      have hP0 : P = 0 := le_antisymm h0 hP
      rw [hP0, Real.zero_rpow (div_ne_zero hsum (ne_of_gt hm_pos))]
  · have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    have hprod : P ^ m ≤ ∏ i : Fin m, B ^ (c i) := by
      calc P ^ m = ∏ _i : Fin m, P := by simp [Finset.prod_const]
        _ ≤ ∏ i : Fin m, B ^ (c i) :=
          Finset.prod_le_prod (fun _ _ => hP) (fun i _ => hbound i)
    have hprod_eq : ∏ i : Fin m, B ^ (c i) = B ^ (∑ i : Fin m, c i) := by
      rw [← Real.rpow_sum_of_pos hB_pos]
    rw [hprod_eq] at hprod
    have hrpow := Real.rpow_le_rpow (pow_nonneg hP m) hprod (inv_nonneg.mpr (le_of_lt hm_pos))
    rw [← Real.rpow_natCast P m, ← Real.rpow_mul hP, mul_inv_cancel₀ (ne_of_gt hm_pos),
        Real.rpow_one] at hrpow
    rw [← Real.rpow_mul hB, ← div_eq_mul_inv] at hrpow
    exact hrpow

end MultiDimChessboard

end MathIR.YM.TorusChessboardEstimate

#print axioms MathIR.YM.TorusChessboardEstimate.torus_chessboard_1d
#print axioms MathIR.YM.TorusChessboardEstimate.torus_chessboard_nd
#print axioms MathIR.YM.TorusChessboardEstimate.torus_chessboard_4d
#print axioms MathIR.YM.TorusChessboardEstimate.torus_chessboard_4d_indicator
#print axioms MathIR.YM.TorusChessboardEstimate.torus_chessboard_4d_indicator_rpow
#print axioms MathIR.YM.TorusChessboardEstimate.multi_orient_chessboard_bound
