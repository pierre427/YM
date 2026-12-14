/-
  MathIR/YM/SU2PeriodicReverseClusterLiftBridge.lean
  --------------------------------------------------
  CONSTRUCTIVE REVERSE LIFTING OF PERIODIC PLAQUETTE CLUSTERS (dispatch `seq 3531`, 2026-12-02):
  Exact Periodic-to-Cylinder Reverse Lift of Rooted Connected Periodic Plaquette Sets of Size
  `≤ R - 2`, Preservation of Every Link-Adjacency, Path-Independence via Simple Fundamental
  Cycles, and Degenerate `R ≤ 2` Analysis (`leanprover/lean4:v4.32.0`, targeted Mathlib imports
  only, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero warnings, standard
  axioms `[propext, Classical.choice, Quot.sound]` only).

  Companion report: `proofs/reports/YM_PERIODIC_REVERSE_CLUSTER_LIFT_2026_12_02.md`.

  Layers cleanly on `SU2PeriodicCylinderClusterLiftBridge` (preserving `4b106282d` untouched on its
  own branch) and establishes the reverse direction (periodic `T_R` → cylinder `C`) separately from
  the Haar activity theorem:

  1. **Local Displacement Convention & Degenerate `R ≤ 2` Analysis:**
     - `perPlaqBaseTime p : Fin R`: base time `t` for both `PerPlaq.spatial t _` and
       `PerPlaq.temporal t _`.
     - `finStep R a b : ℤ` (`∈ {-1, 0, 1}`): unique integer increment for `R ≥ 3` whenever
       `b = a ∨ b = a + 1 ∨ a = b + 1` (`finStep_antisymm`, `abs_finStep_le_one`,
       `timeMod_add_finStep`).
     - Degenerate cases explicitly recorded:
       - `fin_one_eq_neg_one_R2`: at `R = 2`, `(1 : Fin 2) = -(1 : Fin 2)`, so `{-1, 0, 1}` is
         ambiguous;
       - `size_le_sub_two_vacuous_of_R_le_two`: for `R ≤ 2`, no nonempty `Γ` satisfies
         `Γ.card + 2 ≤ R` (so `Γ.Nonempty` + `Γ.card + 2 ≤ R` automatically forces `R ≥ 3`).
     - `perShareLink_baseTime_step`: if two periodic plaquettes `p, q : PerPlaq S R` share a
       periodic link, then `perPlaqBaseTime q ∈ {perPlaqBaseTime p, perPlaqBaseTime p + 1,
       perPlaqBaseTime p - 1}`.

  2. **Walk Displacements and Path Independence (`|Γ| < R`, `R ≥ 3`):**
     - `PerWalkIn S R Γ w`: valid link-adjacent walk in `Γ`.
     - `walkDisp S R w : ℤ`: sum of local `{-1, 0, 1}` increments along `w`.
     - `closedWalk_disp_eq_zero`: by strong induction on `w.length`, decomposing any non-simple
       closed walk at a repeated vertex into two strictly shorter closed walks and bounding every
       simple cycle of length `k ≤ Γ.card < R` by `|walkDisp| ≤ k < R` (forcing `0 mod R` to
       `= 0`), proves `walkDisp S R w = 0` for EVERY closed walk `w` in `Γ` whenever `Γ.card < R`
       and `R ≥ 3`.

  3. **Exact Reverse Lift, Full Adjacency Preservation, & Diameter Bound (`|Γ| + 2 ≤ R`):**
     - `reverseLiftPlaq` & `reverseLiftCluster`: given nonempty link-connected `Γ : Finset (PerPlaq S R)`
       with `Γ.card < R` (`R ≥ 3`), root `r ∈ Γ`, and root lift time `t₀ : ℤ` with
       `timeMod R t₀ = perPlaqBaseTime r`, constructs the lifted cylinder cluster `Γ̃ : Finset (CylPlaq S)`.
     - `reverseLiftPlaq_proj` & `reverseLiftCluster_image_proj`: `projPlaq S R` projects `Γ̃` back
       bijectively onto `Γ` (`Γ̃.image (projPlaq S R) = Γ`, `Γ̃.card = Γ.card`).
     - `reverseLift_preserves_adj_iff`: for ALL `p, q ∈ Γ`, `p` and `q` share a periodic link in
       `T_R` IF AND ONLY IF `lift p` and `lift q` share a cylinder link in `C` (preserving every
       adjacency in `Γ`).
     - `reverseLift_cylLinkConnected`: `Γ̃` is cylinder link-connected (`CylLinkConnected S Γ̃`).
     - `reverseLift_complete_of_card_le_sub_two`: when `Γ.card + 2 ≤ R` (i.e. `|Γ| ≤ R - 2`),
       `cylTemporalDiam Γ̃ + 1 < R` (matching the exact wrapped-alias separation threshold of
       `SU2PeriodicCylinderClusterLiftBridge`).
     - `reverseLiftTime_unique_of_root`: any time assignment anchored at `t₀` and satisfying
       the exact step equation on every adjacency agrees with `reverseLiftTime` on `Γ`.

  classification: derived_lemma (constructive periodic-to-cylinder reverse lift of connected
    plaquette clusters of size `≤ R - 2` with full adjacency preservation).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - **Single connected plaquette set only (no Ursell compatible-family lift):** proves reverse
    lifting and full adjacency preservation for ONE rooted connected periodic plaquette set
    `Γ` of size `≤ R - 2`. Does NOT prove pair compatibility for multi-polymer Ursell families
    (disjoint cylinder polymers can still alias to overlapping periodic images).
  - **Uniqueness up to period shifts:** a bijection between small cylinder clusters modulo
    period shifts and small periodic clusters requires further lemmas. The anchored uniqueness
    theorem assumes a time assignment satisfying the local step equation.
  - **Ursell free energy:** `SU2PeriodicAllLinksHaarBridge` separately proves the Haar
    transport to `full4DPeriodicWilsonPartition`. The periodic Ursell free-energy bound,
    `f_inf = log λ₀`, weak-coupling estimates, and the continuum mass gap remain open.
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import MathIR.YM.SU2PeriodicCylinderClusterLiftBridge

set_option maxHeartbeats 600000
set_option autoImplicit false

noncomputable section

namespace MathIR.YM.SU2PeriodicReverseClusterLift

open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PeriodicCylinderClusterLift

-- ============================================================================
-- Section 1: Base Time, Local `{-1, 0, 1}` Displacement & Degenerate `R ≤ 2`
-- ============================================================================

/-- Base time `t : Fin R` of a periodic plaquette (`spatial t _` and `temporal t _` both have `t`). -/
def perPlaqBaseTime {S : SpatialSlice} {R : ℕ} : PerPlaq S R → Fin R
  | .spatial t _ => t
  | .temporal t _ => t

/-- Base time `t : ℤ` of a cylinder plaquette. -/
def cylPlaqBaseTime {S : SpatialSlice} : CylPlaq S → ℤ
  | .spatial t _ => t
  | .temporal t _ => t

/-- Lift a periodic plaquette `p` to the cylinder at integer base time `t : ℤ`. -/
def mkCylPlaqAt {S : SpatialSlice} {R : ℕ} : PerPlaq S R → ℤ → CylPlaq S
  | .spatial _ q, t => .spatial t q
  | .temporal _ e, t => .temporal t e

lemma cylPlaqBaseTime_mkCylPlaqAt {S : SpatialSlice} {R : ℕ} (p : PerPlaq S R) (t : ℤ) :
    cylPlaqBaseTime (mkCylPlaqAt p t) = t := by
  cases p <;> rfl

lemma projPlaq_mkCylPlaqAt {S : SpatialSlice} {R : ℕ} [NeZero R] (p : PerPlaq S R) (t : ℤ)
    (ht : timeMod R t = perPlaqBaseTime p) :
    projPlaq S R (mkCylPlaqAt p t) = p := by
  cases p with
  | spatial t₀ q =>
    simp only [perPlaqBaseTime] at ht
    simp [mkCylPlaqAt, projPlaq, ht]
  | temporal t₀ e =>
    simp only [perPlaqBaseTime] at ht
    simp [mkCylPlaqAt, projPlaq, ht]

/-- Canonical local integer increment in `{-1, 0, 1}` between `a, b : Fin R`.
Uniquely determined for `R ≥ 3` whenever `b ∈ {a, a + 1, a - 1}`. -/
def finStep (R : ℕ) [NeZero R] (a b : Fin R) : ℤ :=
  if b = a then 0
  else if b = a + 1 then 1
  else if a = b + 1 then -1
  else 0

/-- Degenerate `R = 2` remark: in `Fin 2`, `1 = -1` (i.e. `a + 1 = a - 1`), so `{+1, -1}`
displacements collide at `R = 2`. -/
theorem fin_one_eq_neg_one_R2 : (1 : Fin 2) = -(1 : Fin 2) := by decide

/-- Degenerate `R ≤ 2` check: no nonempty `Γ` satisfies `Γ.card + 2 ≤ R` when `R ≤ 2`. -/
theorem size_le_sub_two_vacuous_of_R_le_two {α : Type*} {R : ℕ} (hR : R ≤ 2)
    {Γ : Finset α} (hΓ : Γ.Nonempty) : ¬ (Γ.card + 2 ≤ R) := by
  have h1 : 1 ≤ Γ.card := Finset.one_le_card.mpr hΓ
  omega

/-- Helper: for `R ≥ 3`, `a + 1 ≠ a` and `a + 1 + 1 ≠ a` in `Fin R`. -/
lemma fin_add_one_ne_self {R : ℕ} [NeZero R] (hR : 3 ≤ R) (a : Fin R) : a + 1 ≠ a := by
  intro h
  have h1 : (1 : Fin R).val = 1 := Nat.mod_eq_of_lt (show 1 < R by omega)
  have hval := congrArg Fin.val h
  change (a.val + (1 : Fin R).val) % R = a.val at hval
  rw [h1] at hval
  have ha := a.isLt
  by_cases hlt : a.val + 1 < R
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have heq : a.val + 1 = R := by omega
    rw [heq, Nat.mod_self] at hval; omega

lemma fin_add_two_ne_self {R : ℕ} [NeZero R] (hR : 3 ≤ R) (a : Fin R) : a + 1 + 1 ≠ a := by
  intro h
  have h1 : (1 : Fin R).val = 1 := Nat.mod_eq_of_lt (show 1 < R by omega)
  have hval := congrArg Fin.val h
  change ((a.val + (1 : Fin R).val) % R + (1 : Fin R).val) % R = a.val at hval
  rw [h1] at hval
  have ha := a.isLt
  by_cases h1lt : a.val + 1 < R
  · rw [Nat.mod_eq_of_lt h1lt] at hval
    by_cases h2lt : a.val + 1 + 1 < R
    · rw [Nat.mod_eq_of_lt h2lt] at hval; omega
    · have heq : a.val + 1 + 1 = R := by omega
      rw [heq, Nat.mod_self] at hval; omega
  · have heq : a.val + 1 = R := by omega
    rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hval; omega

lemma finStep_self (R : ℕ) [NeZero R] (a : Fin R) : finStep R a a = 0 := by
  simp [finStep]

lemma finStep_add_one {R : ℕ} [NeZero R] (hR : 3 ≤ R) (a : Fin R) :
    finStep R a (a + 1) = 1 := by
  unfold finStep
  rw [if_neg (fin_add_one_ne_self hR a), if_pos rfl]

lemma finStep_sub_one {R : ℕ} [NeZero R] (hR : 3 ≤ R) (b : Fin R) :
    finStep R (b + 1) b = -1 := by
  unfold finStep
  have h1 : b ≠ b + 1 := (fin_add_one_ne_self hR b).symm
  have h2 : b ≠ b + 1 + 1 := (fin_add_two_ne_self hR b).symm
  rw [if_neg h1, if_neg h2, if_pos rfl]

lemma abs_finStep_le_one (R : ℕ) [NeZero R] (a b : Fin R) : |finStep R a b| ≤ 1 := by
  unfold finStep
  split_ifs <;> norm_num

lemma finStep_antisymm {R : ℕ} [NeZero R] (hR : 3 ≤ R) (a b : Fin R) :
    finStep R b a = -finStep R a b := by
  by_cases h1 : b = a
  · subst h1; simp [finStep]
  · by_cases h2 : b = a + 1
    · subst h2; rw [finStep_add_one hR, finStep_sub_one hR]
    · by_cases h3 : a = b + 1
      · subst h3; rw [finStep_sub_one hR, finStep_add_one hR]; norm_num
      · unfold finStep
        have h1' : a ≠ b := Ne.symm h1
        rw [if_neg h1', if_neg h3, if_neg h2, if_neg h1, if_neg h2, if_neg h3]; norm_num

lemma timeMod_sub_one (R : ℕ) [NeZero R] (t : ℤ) :
    timeMod R (t - 1) + 1 = timeMod R t := by
  have h := timeMod_add_one R (t - 1)
  have hsub : t - 1 + 1 = t := by ring
  rw [hsub] at h
  exact h.symm

/-- Exact lift compatibility of `finStep`: whenever `b ∈ {a, a + 1, a - 1}` and `timeMod R t = a`,
we have `timeMod R (t + finStep R a b) = b`. -/
lemma timeMod_add_finStep {R : ℕ} [NeZero R] (hR : 3 ≤ R) {a b : Fin R}
    (hstep : b = a ∨ b = a + 1 ∨ a = b + 1) {t : ℤ} (ht : timeMod R t = a) :
    timeMod R (t + finStep R a b) = b := by
  rcases hstep with rfl | rfl | rfl
  · rw [finStep_self, add_zero, ht]
  · rw [finStep_add_one hR, timeMod_add_one, ht]
  · rw [finStep_sub_one hR]
    have h1 := timeMod_sub_one R t
    rw [ht] at h1
    have hadd : t + (-1 : ℤ) = t - 1 := by ring
    rw [hadd]
    exact add_right_cancel h1

/-- Periodic link-adjacency relation on `PerPlaq S R`. -/
def PerShareLink (S : SpatialSlice) (R : ℕ) [NeZero R] (p q : PerPlaq S R) : Prop :=
  ¬ Disjoint (perPlaqLinks S R p) (perPlaqLinks S R q)

lemma perShareLink_symm {S : SpatialSlice} {R : ℕ} [NeZero R] {p q : PerPlaq S R}
    (h : PerShareLink S R p q) : PerShareLink S R q p :=
  fun hd => h hd.symm

/-- Local base-time displacement between two periodic plaquettes. -/
def perAdjStep {S : SpatialSlice} (R : ℕ) [NeZero R] (p q : PerPlaq S R) : ℤ :=
  finStep R (perPlaqBaseTime p) (perPlaqBaseTime q)

/-- **Exact base-time step of link-adjacent periodic plaquettes:**
if `PerShareLink S R p q`, then `perPlaqBaseTime q ∈ {perPlaqBaseTime p, +1, -1}`. -/
lemma perShareLink_baseTime_step {S : SpatialSlice} {R : ℕ} [NeZero R] {p q : PerPlaq S R}
    (h : PerShareLink S R p q) :
    perPlaqBaseTime q = perPlaqBaseTime p ∨
    perPlaqBaseTime q = perPlaqBaseTime p + 1 ∨
    perPlaqBaseTime p = perPlaqBaseTime q + 1 := by
  rw [PerShareLink, Finset.not_disjoint_iff] at h
  rcases h with ⟨ℓ, hℓp, hℓq⟩
  cases p with
  | spatial t₁ p₁ =>
    cases q with
    | spatial t₂ p₂ =>
      simp only [perPlaqLinks, Finset.mem_insert, Finset.mem_singleton] at hℓp hℓq
      rcases hℓp with rfl | rfl | rfl | rfl <;>
        rcases hℓq with h | h | h | h <;>
        (injection h with ht _; left; exact ht.symm)
    | temporal t₂ e₂ =>
      simp only [perPlaqLinks, Finset.mem_insert, Finset.mem_singleton] at hℓp hℓq
      rcases hℓp with rfl | rfl | rfl | rfl <;>
        rcases hℓq with h | h | h | h
      all_goals
        first
        | (injection h with ht _; left; exact ht.symm)
        | (injection h with ht _; right; right; exact ht)
        | cases h
  | temporal t₁ e₁ =>
    cases q with
    | spatial t₂ p₂ =>
      simp only [perPlaqLinks, Finset.mem_insert, Finset.mem_singleton] at hℓp hℓq
      rcases hℓp with rfl | rfl | rfl | rfl <;>
        rcases hℓq with h | h | h | h
      all_goals
        first
        | (injection h with ht _; left; exact ht.symm)
        | (injection h with ht _; right; left; exact ht.symm)
        | cases h
    | temporal t₂ e₂ =>
      simp only [perPlaqLinks, Finset.mem_insert, Finset.mem_singleton] at hℓp hℓq
      rcases hℓp with rfl | rfl | rfl | rfl <;>
        rcases hℓq with h | h | h | h
      all_goals
        first
        | (injection h with ht _; left; exact ht.symm)
        | (injection h with ht _; right; left; exact ht.symm)
        | (injection h with ht _; right; right; exact ht)
        | (injection h with ht _; left; exact (add_right_cancel ht).symm)
        | cases h

-- ============================================================================
-- Section 2: Walks, Displacements & Simple Fundamental-Cycle Path Independence
-- ============================================================================

/-- A link-adjacent walk in `Γ : Finset (PerPlaq S R)` encoded as a list of vertices. -/
def PerWalkIn (S : SpatialSlice) (R : ℕ) [NeZero R] (Γ : Finset (PerPlaq S R)) :
    List (PerPlaq S R) → Prop
  | [] => True
  | [v] => v ∈ Γ
  | u :: v :: rest => u ∈ Γ ∧ PerShareLink S R u v ∧ PerWalkIn S R Γ (v :: rest)

/-- Total integer time displacement along a walk `w`. -/
def walkDisp {S : SpatialSlice} (R : ℕ) [NeZero R] : List (PerPlaq S R) → ℤ
  | [] => 0
  | [_] => 0
  | u :: v :: rest => perAdjStep R u v + walkDisp R (v :: rest)

lemma perWalkIn_mem {S : SpatialSlice} {R : ℕ} [NeZero R] {Γ : Finset (PerPlaq S R)}
    {w : List (PerPlaq S R)} (hw : PerWalkIn S R Γ w) : ∀ x ∈ w, x ∈ Γ := by
  induction w with
  | nil => intro x hx; simp at hx
  | cons u rest ih =>
    cases rest with
    | nil =>
      intro x hx; simp at hx; subst hx; exact hw
    | cons v rest' =>
      intro x hx
      rcases hw with ⟨hu, _, hrest⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hu
      · exact ih hrest x (List.mem_cons.mpr hx')

lemma abs_walkDisp_le {S : SpatialSlice} (R : ℕ) [NeZero R] :
    ∀ w : List (PerPlaq S R), |walkDisp R w| ≤ (w.length - 1 : ℕ)
  | [] => by simp [walkDisp]
  | [_] => by simp [walkDisp]
  | u :: v :: rest => by
    have ih := abs_walkDisp_le R (v :: rest)
    have h1 : |perAdjStep R u v| ≤ 1 := abs_finStep_le_one R _ _
    have htri := abs_add_le (perAdjStep R u v) (walkDisp R (v :: rest))
    have hlen : ((u :: v :: rest).length - 1 : ℕ) = 1 + ((v :: rest).length - 1 : ℕ) := by
      simp; omega
    simp only [walkDisp]
    have hcast : (((u :: v :: rest).length - 1 : ℕ) : ℤ) =
        1 + (((v :: rest).length - 1 : ℕ) : ℤ) := by exact_mod_cast hlen
    linarith

/-- Exact endpoint-time congruence of any walk in `Γ`. -/
lemma timeMod_walkDisp {S : SpatialSlice} {R : ℕ} [NeZero R] (hR : 3 ≤ R)
    {Γ : Finset (PerPlaq S R)} :
    ∀ (w : List (PerPlaq S R)), PerWalkIn S R Γ w → ∀ (hne : w ≠ []) (t : ℤ),
      timeMod R t = perPlaqBaseTime (w.head hne) →
      timeMod R (t + walkDisp R w) = perPlaqBaseTime (w.getLast hne)
  | [], _, hne, _, _ => absurd rfl hne
  | [_], _, _, t, ht => by simpa [walkDisp] using ht
  | u :: v :: rest, hw, _, t, ht => by
    rcases hw with ⟨_, hadj, hrest⟩
    have hstep := perShareLink_baseTime_step hadj
    have ht' : timeMod R (t + perAdjStep R u v) = perPlaqBaseTime v :=
      timeMod_add_finStep hR hstep ht
    have ih := timeMod_walkDisp hR (v :: rest) hrest (List.cons_ne_nil _ _)
      (t + perAdjStep R u v) ht'
    simpa [walkDisp, add_assoc] using ih

/-- Concatenation of two walks sharing their joining vertex `x`. -/
lemma perWalkIn_append {S : SpatialSlice} {R : ℕ} [NeZero R] {Γ : Finset (PerPlaq S R)} :
    ∀ (w₁ : List (PerPlaq S R)) (x : PerPlaq S R) (w₂ : List (PerPlaq S R)),
      PerWalkIn S R Γ (w₁ ++ [x]) → PerWalkIn S R Γ (x :: w₂) →
      PerWalkIn S R Γ (w₁ ++ x :: w₂)
  | [], x, w₂, _, h2 => h2
  | [u], x, w₂, h1, h2 => by
    rcases h1 with ⟨hu, hadj, _⟩
    exact ⟨hu, hadj, h2⟩
  | u :: v :: rest, x, w₂, h1, h2 => by
    rcases h1 with ⟨hu, hadj, hrest⟩
    exact ⟨hu, hadj, perWalkIn_append (v :: rest) x w₂ hrest h2⟩

lemma walkDisp_append {S : SpatialSlice} (R : ℕ) [NeZero R] :
    ∀ (w₁ : List (PerPlaq S R)) (x : PerPlaq S R) (w₂ : List (PerPlaq S R)),
      walkDisp R (w₁ ++ x :: w₂) = walkDisp R (w₁ ++ [x]) + walkDisp R (x :: w₂)
  | [], x, w₂ => by simp [walkDisp]
  | [u], x, w₂ => by simp [walkDisp]
  | u :: v :: rest, x, w₂ => by
    have ih := walkDisp_append R (v :: rest) x w₂
    change perAdjStep R u v + walkDisp R ((v :: rest) ++ x :: w₂) =
      (perAdjStep R u v + walkDisp R ((v :: rest) ++ [x])) + walkDisp R (x :: w₂)
    rw [ih]; ring

lemma perWalkIn_split {S : SpatialSlice} {R : ℕ} [NeZero R] {Γ : Finset (PerPlaq S R)} :
    ∀ (w₁ : List (PerPlaq S R)) (x : PerPlaq S R) (w₂ : List (PerPlaq S R)),
      PerWalkIn S R Γ (w₁ ++ x :: w₂) →
      PerWalkIn S R Γ (w₁ ++ [x]) ∧ PerWalkIn S R Γ (x :: w₂)
  | [], x, w₂, h => by
    refine ⟨?_, h⟩
    exact perWalkIn_mem h x (by simp)
  | [u], x, w₂, h => by
    rcases h with ⟨hu, hadj, h2⟩
    exact ⟨⟨hu, hadj, perWalkIn_mem h2 x (by simp)⟩, h2⟩
  | u :: v :: rest, x, w₂, h => by
    rcases h with ⟨hu, hadj, hrest⟩
    obtain ⟨h1, h2⟩ := perWalkIn_split (v :: rest) x w₂ hrest
    exact ⟨⟨hu, hadj, h1⟩, h2⟩

/-- Reversal of a walk preserves `PerWalkIn` and negates `walkDisp` (for `R ≥ 3`). -/
lemma perWalkIn_reverse {S : SpatialSlice} {R : ℕ} [NeZero R] {Γ : Finset (PerPlaq S R)} :
    ∀ (w : List (PerPlaq S R)), PerWalkIn S R Γ w → PerWalkIn S R Γ w.reverse
  | [] => fun _ => trivial
  | [v] => fun h => h
  | u :: v :: rest => fun ⟨hu, hadj, hrest⟩ => by
    have ih := perWalkIn_reverse (v :: rest) hrest
    have hrev : (u :: v :: rest).reverse = rest.reverse ++ v :: [u] := by simp
    rw [hrev]
    refine perWalkIn_append rest.reverse v [u] ?_ ⟨perWalkIn_mem hrest v (by simp), perShareLink_symm hadj, hu⟩
    simpa using ih

lemma walkDisp_reverse {S : SpatialSlice} {R : ℕ} [NeZero R] (hR : 3 ≤ R) :
    ∀ (w : List (PerPlaq S R)), walkDisp R w.reverse = -walkDisp R w
  | [] => by simp [walkDisp]
  | [v] => by simp [walkDisp]
  | u :: v :: rest => by
    have ih := walkDisp_reverse hR (v :: rest)
    have hrev : (u :: v :: rest).reverse = rest.reverse ++ v :: [u] := by simp
    rw [hrev, walkDisp_append]
    have h1 : rest.reverse ++ [v] = (v :: rest).reverse := by simp
    rw [h1, ih]
    simp only [walkDisp, add_zero, perAdjStep]
    rw [finStep_antisymm hR (perPlaqBaseTime u) (perPlaqBaseTime v)]
    ring

/-- Any non-nodup list decomposes as `pre ++ x :: mid ++ x :: suf`. -/
lemma exists_dup_split {α : Type*} :
    ∀ {l : List α}, ¬ l.Nodup → ∃ pre x mid suf, l = pre ++ x :: (mid ++ x :: suf)
  | [], h => absurd List.nodup_nil h
  | a :: t, h => by
    rw [List.nodup_cons] at h
    by_cases ha : a ∈ t
    · rcases List.append_of_mem ha with ⟨mid, suf, rfl⟩
      exact ⟨[], a, mid, suf, rfl⟩
    · have hnt : ¬ t.Nodup := fun ht => h ⟨ha, ht⟩
      rcases exists_dup_split hnt with ⟨pre, x, mid, suf, rfl⟩
      exact ⟨a :: pre, x, mid, suf, rfl⟩

/-- **MAIN THEOREM 1 (Closed-Walk Path Independence via Simple Fundamental Cycles):**
For every `R ≥ 3` and every finite `Γ : Finset (PerPlaq S R)` with `Γ.card < R`, EVERY closed
walk `w` in `Γ` (head = last) has exact integer displacement `walkDisp R w = 0`. -/
theorem closedWalk_disp_eq_zero {S : SpatialSlice} {R : ℕ} [NeZero R] (hR : 3 ≤ R)
    {Γ : Finset (PerPlaq S R)} (hcard : Γ.card < R) :
    ∀ (n : ℕ) (w : List (PerPlaq S R)), w.length = n →
      PerWalkIn S R Γ w → ∀ (hne : w ≠ []), w.head hne = w.getLast hne →
      walkDisp R w = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen hw hne hclosed
    cases w with
    | nil => exact absurd rfl hne
    | cons v₀ rest =>
      cases rest with
      | nil => rfl
      | cons v₁ rest' =>
        let rlist := v₁ :: rest'
        by_cases hnd : rlist.Nodup
        · -- Simple cycle: `rlist` has `rlist.length ≤ Γ.card < R` distinct vertices in `Γ`
          have hsub : rlist.toFinset ⊆ Γ := by
            intro x hx
            exact perWalkIn_mem hw x (List.mem_cons_of_mem v₀ (List.mem_toFinset.mp hx))
          have hlen_le : rlist.length ≤ Γ.card := by
            rw [← List.toFinset_card_of_nodup hnd]
            exact Finset.card_le_card hsub
          have habs : |walkDisp R (v₀ :: rlist)| < (R : ℤ) := by
            have h1 := abs_walkDisp_le R (v₀ :: rlist)
            have h2 : ((v₀ :: rlist).length - 1 : ℕ) = rlist.length := by simp
            rw [h2] at h1
            have h3 : (rlist.length : ℤ) < (R : ℤ) := by exact_mod_cast lt_of_le_of_lt hlen_le hcard
            linarith
          have hmod0 : timeMod R (walkDisp R (v₀ :: rlist)) = timeMod R 0 := by
            have h0 : timeMod R (0 : ℤ) = timeMod R (0 : ℤ) := rfl
            -- Start at `t = (perPlaqBaseTime v₀).val`
            let t₀ : ℤ := ((perPlaqBaseTime v₀).val : ℤ)
            have ht₀ : timeMod R t₀ = perPlaqBaseTime v₀ := by
              apply Fin.ext
              change ((t₀ % (R : ℤ)).toNat) = (perPlaqBaseTime v₀).val
              have hlt : t₀ < (R : ℤ) := Int.ofNat_lt.mpr (perPlaqBaseTime v₀).isLt
              have hnn : 0 ≤ t₀ := Int.natCast_nonneg _
              rw [Int.emod_eq_of_lt hnn hlt]; simp [t₀]
            have hend := timeMod_walkDisp hR (v₀ :: rlist) hw hne t₀ ht₀
            rw [← hclosed] at hend
            simp only [List.head_cons] at hend
            have heq_t : timeMod R (t₀ + walkDisp R (v₀ :: rlist)) = timeMod R t₀ := by
              rw [hend, ht₀]
            -- Subtract `t₀` modulo `R`
            have hRpos : (0 : ℤ) < (R : ℤ) := Int.natCast_pos.mpr (NeZero.pos R)
            have hval : ((t₀ + walkDisp R (v₀ :: rlist)) % (R : ℤ)).toNat = (t₀ % (R : ℤ)).toNat :=
              congrArg Fin.val heq_t
            have hmod_eq : (t₀ + walkDisp R (v₀ :: rlist)) % (R : ℤ) = t₀ % (R : ℤ) := by
              have h1 := Int.emod_nonneg (t₀ + walkDisp R (v₀ :: rlist)) hRpos.ne'
              have h2 := Int.emod_nonneg t₀ hRpos.ne'
              omega
            have hdvd : (R : ℤ) ∣ walkDisp R (v₀ :: rlist) := by
              refine ⟨(t₀ + walkDisp R (v₀ :: rlist)) / (R : ℤ) - t₀ / (R : ℤ), ?_⟩
              have h1 := Int.mul_ediv_add_emod (t₀ + walkDisp R (v₀ :: rlist)) (R : ℤ)
              have h2 := Int.mul_ediv_add_emod t₀ (R : ℤ)
              linarith
            rcases hdvd with ⟨k, hk⟩
            apply Fin.ext
            change ((walkDisp R (v₀ :: rlist) % (R : ℤ)).toNat) = ((0 : ℤ) % (R : ℤ)).toNat
            rw [hk, Int.mul_emod_right, Int.zero_emod]
          exact timeMod_injective_of_abs_sub_lt (by simpa using habs) hmod0
        · -- Non-simple closed walk: peel off a strictly shorter closed sub-walk at a repeated vertex
          rcases exists_dup_split hnd with ⟨pre, x, mid, suf, hr_eq⟩
          have hw_eq : v₀ :: rlist = (v₀ :: pre) ++ x :: (mid ++ x :: suf) := by
            simp [hr_eq]
          rw [hw_eq] at hw
          obtain ⟨hw1, hw23⟩ := perWalkIn_split (v₀ :: pre) x (mid ++ x :: suf) hw
          have hw23_eq : x :: (mid ++ x :: suf) = (x :: mid) ++ x :: suf := rfl
          rw [hw23_eq] at hw23
          obtain ⟨hw2, hw3⟩ := perWalkIn_split (x :: mid) x suf hw23
          -- Cycle `c := (x :: mid) ++ [x]` is strictly shorter than `v₀ :: rlist`
          have hc_len : ((x :: mid) ++ [x]).length < n := by
            rw [← hlen, hw_eq]; simp; omega
          have hc_closed : ((x :: mid) ++ [x]).head (List.cons_ne_nil _ _) =
              ((x :: mid) ++ [x]).getLast (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) := by
            simp
          have hc_disp : walkDisp R ((x :: mid) ++ [x]) = 0 :=
            ih _ hc_len _ rfl hw2 _ hc_closed
          -- Shortcut closed walk `w' := (v₀ :: pre) ++ x :: suf` is strictly shorter than `v₀ :: rlist`
          have hw'_walk : PerWalkIn S R Γ ((v₀ :: pre) ++ x :: suf) :=
            perWalkIn_append (v₀ :: pre) x suf hw1 hw3
          have hw'_len : ((v₀ :: pre) ++ x :: suf).length < n := by
            rw [← hlen, hw_eq]; simp
          have hlast_eq : ∀ (a b : List (PerPlaq S R)) (hb : b ≠ []),
              (a ++ b).getLast (List.append_ne_nil_of_right_ne_nil a hb) = b.getLast hb :=
            fun a b hb => List.getLast_append_of_ne_nil (l := a) (l' := b) _ hb
          have hw'_closed : ((v₀ :: pre) ++ x :: suf).head (List.cons_ne_nil _ _) =
              ((v₀ :: pre) ++ x :: suf).getLast (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) := by
            have h1 : (v₀ :: rlist).getLast hne =
                (((v₀ :: pre) ++ x :: mid) ++ x :: suf).getLast
                  (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) := by
              congr 1; rw [hw_eq]; simp [List.append_assoc]
            rw [hlast_eq (v₀ :: pre) (x :: suf) (List.cons_ne_nil _ _),
                ← hlast_eq ((v₀ :: pre) ++ x :: mid) (x :: suf) (List.cons_ne_nil _ _),
                ← h1, ← hclosed]
            rfl
          have hw'_disp : walkDisp R ((v₀ :: pre) ++ x :: suf) = 0 :=
            ih _ hw'_len _ rfl hw'_walk _ hw'_closed
          -- Combine displacements
          have hcomb1 : walkDisp R (v₀ :: rlist) =
              walkDisp R ((v₀ :: pre) ++ [x]) + walkDisp R ((x :: mid) ++ [x]) + walkDisp R (x :: suf) := by
            rw [hw_eq, walkDisp_append R (v₀ :: pre) x (mid ++ x :: suf),
                hw23_eq, walkDisp_append R (x :: mid) x suf]
            ring
          have hcomb2 : walkDisp R ((v₀ :: pre) ++ x :: suf) =
              walkDisp R ((v₀ :: pre) ++ [x]) + walkDisp R (x :: suf) :=
            walkDisp_append R (v₀ :: pre) x suf
          linarith

-- ============================================================================
-- Section 3: Exact Reverse Lift, Adjacency Preservation & Diameter Bound
-- ============================================================================

/-- Link-connectedness on the periodic lattice `T_R`: every nonempty proper subset of `Γ`
shares a periodic link with its complement in `Γ`. -/
def PerLinkConnected (S : SpatialSlice) (R : ℕ) [NeZero R] (Γ : Finset (PerPlaq S R)) : Prop :=
  ∀ A ⊆ Γ, A.Nonempty → (Γ \ A).Nonempty →
    ¬ Disjoint (perSupportLinks S R A) (perSupportLinks S R (Γ \ A))

/-- Helper: replacing the last element of a nonempty list `w` with `x :: tail` preserves `head`. -/
lemma head_dropLast_append_cons {α : Type*} (w : List α) (hne : w ≠ [])
    (x : α) (hx : w.getLast hne = x) (tail : List α) :
    (w.dropLast ++ x :: tail).head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) =
      w.head hne := by
  cases w with
  | nil => exact absurd rfl hne
  | cons a rest =>
    cases rest with
    | nil =>
      simp only [List.getLast_singleton] at hx
      simp [hx]
    | cons b rest' =>
      simp

/-- Reachability by a walk in `Γ` from `r` to `p` follows from `PerLinkConnected S R Γ`. -/
lemma exists_perWalkIn_of_connected {S : SpatialSlice} {R : ℕ} [NeZero R]
    {Γ : Finset (PerPlaq S R)} (hconn : PerLinkConnected S R Γ)
    {r p : PerPlaq S R} (hr : r ∈ Γ) (hp : p ∈ Γ) :
    ∃ w : List (PerPlaq S R), PerWalkIn S R Γ w ∧
      ∃ hne : w ≠ [], w.head hne = r ∧ w.getLast hne = p := by
  classical
  let Reach : Finset (PerPlaq S R) :=
    Γ.filter fun q => ∃ w : List (PerPlaq S R), PerWalkIn S R Γ w ∧
      ∃ hne : w ≠ [], w.head hne = r ∧ w.getLast hne = q
  by_contra hnot
  have hr_mem : r ∈ Reach :=
    Finset.mem_filter.mpr ⟨hr, [r], hr, List.cons_ne_nil _ _, rfl, rfl⟩
  have hp_not : p ∉ Reach := fun h => hnot (Finset.mem_filter.mp h).2
  have hB_ne : (Γ \ Reach).Nonempty := ⟨p, Finset.mem_sdiff.mpr ⟨hp, hp_not⟩⟩
  have hshare := hconn Reach (Finset.filter_subset _ _) ⟨r, hr_mem⟩ hB_ne
  rw [Finset.not_disjoint_iff] at hshare
  rcases hshare with ⟨ℓ, hℓA, hℓB⟩
  rcases Finset.mem_biUnion.mp hℓA with ⟨u, huA, hℓu⟩
  rcases Finset.mem_biUnion.mp hℓB with ⟨v, hvB, hℓv⟩
  have hadj : PerShareLink S R u v :=
    Finset.not_disjoint_iff.mpr ⟨ℓ, hℓu, hℓv⟩
  have hvΓ : v ∈ Γ := (Finset.mem_sdiff.mp hvB).1
  have hvNot : v ∉ Reach := (Finset.mem_sdiff.mp hvB).2
  rcases (Finset.mem_filter.mp huA).2 with ⟨w, hw, hne, hhead, hlast⟩
  have hw_split : w = w.dropLast ++ [u] := by
    rw [← hlast]; exact (List.dropLast_append_getLast hne).symm
  have hw_ext : PerWalkIn S R Γ (w.dropLast ++ u :: [v]) :=
    perWalkIn_append w.dropLast u [v] (by rwa [← hw_split]) ⟨(Finset.mem_filter.mp huA).1, hadj, hvΓ⟩
  have hv_mem : v ∈ Reach :=
    Finset.mem_filter.mpr ⟨hvΓ, w.dropLast ++ u :: [v], hw_ext,
      List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
      (head_dropLast_append_cons w hne u hlast [v]).trans hhead, by simp⟩
  exact hvNot hv_mem

/-- Any two walks in `Γ` with the same endpoints have the exact same `walkDisp` (when `|Γ| < R`, `R ≥ 3`). -/
lemma walkDisp_eq_of_same_endpoints {S : SpatialSlice} {R : ℕ} [NeZero R] (hR : 3 ≤ R)
    {Γ : Finset (PerPlaq S R)} (hcard : Γ.card < R)
    {w₁ w₂ : List (PerPlaq S R)} (hw₁ : PerWalkIn S R Γ w₁) (hw₂ : PerWalkIn S R Γ w₂)
    {hne₁ : w₁ ≠ []} {hne₂ : w₂ ≠ []}
    (hhead : w₁.head hne₁ = w₂.head hne₂) (hlast : w₁.getLast hne₁ = w₂.getLast hne₂) :
    walkDisp R w₁ = walkDisp R w₂ := by
  let x := w₁.getLast hne₁
  have hw1_split : w₁ = w₁.dropLast ++ [x] := (List.dropLast_append_getLast hne₁).symm
  have hw2_rev : PerWalkIn S R Γ w₂.reverse := perWalkIn_reverse w₂ hw₂
  have hw2_rev_ne : w₂.reverse ≠ [] := by simp [hne₂]
  have hw2_rev_head : w₂.reverse.head hw2_rev_ne = x := by
    rw [List.head_reverse, ← hlast]
  have hw2_split : w₂.reverse = x :: w₂.reverse.tail := by
    rw [← hw2_rev_head]; exact (List.cons_head_tail hw2_rev_ne).symm
  have hclosed_walk : PerWalkIn S R Γ (w₁.dropLast ++ x :: w₂.reverse.tail) :=
    perWalkIn_append w₁.dropLast x w₂.reverse.tail (by rwa [← hw1_split]) (by rwa [← hw2_split])
  have hclosed_ne : w₁.dropLast ++ x :: w₂.reverse.tail ≠ [] :=
    List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hclosed_eq : (w₁.dropLast ++ x :: w₂.reverse.tail).head hclosed_ne =
      (w₁.dropLast ++ x :: w₂.reverse.tail).getLast hclosed_ne := by
    have hL : (w₁.dropLast ++ x :: w₂.reverse.tail).head hclosed_ne = w₁.head hne₁ :=
      head_dropLast_append_cons w₁ hne₁ x rfl w₂.reverse.tail
    have hR' : (w₁.dropLast ++ x :: w₂.reverse.tail).getLast hclosed_ne = w₂.head hne₂ := by
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      have h1 : (x :: w₂.reverse.tail).getLast (List.cons_ne_nil _ _) =
          w₂.reverse.getLast hw2_rev_ne := by
        congr 1; exact hw2_split.symm
      rw [h1, List.getLast_reverse]
    rw [hL, hR', hhead]
  have hzero := closedWalk_disp_eq_zero hR hcard _ _ rfl hclosed_walk hclosed_ne hclosed_eq
  rw [walkDisp_append, ← hw1_split, ← hw2_split, walkDisp_reverse hR w₂] at hzero
  linarith

/-- **Rooted Reverse-Lift Time Assignment:** for `p ∈ Γ`, `reverseLiftTime` adds the unique
walk displacement from root `r` to `p` to `t₀`. -/
def reverseLiftTime (S : SpatialSlice) (R : ℕ) [NeZero R]
    (Γ : Finset (PerPlaq S R)) (hconn : PerLinkConnected S R Γ)
    (r : PerPlaq S R) (hr : r ∈ Γ) (t₀ : ℤ) (p : PerPlaq S R) (hp : p ∈ Γ) : ℤ :=
  t₀ + walkDisp R (Classical.choose (exists_perWalkIn_of_connected hconn hr hp))

lemma reverseLiftTime_eq_of_walk {S : SpatialSlice} {R : ℕ} [NeZero R] (hR : 3 ≤ R)
    {Γ : Finset (PerPlaq S R)} (hconn : PerLinkConnected S R Γ) (hcard : Γ.card < R)
    {r p : PerPlaq S R} (hr : r ∈ Γ) (hp : p ∈ Γ) (t₀ : ℤ)
    {w : List (PerPlaq S R)} (hw : PerWalkIn S R Γ w) {hne : w ≠ []}
    (hhead : w.head hne = r) (hlast : w.getLast hne = p) :
    reverseLiftTime S R Γ hconn r hr t₀ p hp = t₀ + walkDisp R w := by
  unfold reverseLiftTime
  have hspec := Classical.choose_spec (exists_perWalkIn_of_connected hconn hr hp)
  rcases hspec with ⟨hw₀, hne₀, hh₀, hl₀⟩
  congr 1
  exact walkDisp_eq_of_same_endpoints hR hcard hw₀ hw (hh₀.trans hhead.symm) (hl₀.trans hlast.symm)

lemma reverseLiftTime_root {S : SpatialSlice} {R : ℕ} [NeZero R] (hR : 3 ≤ R)
    {Γ : Finset (PerPlaq S R)} (hconn : PerLinkConnected S R Γ) (hcard : Γ.card < R)
    {r : PerPlaq S R} (hr : r ∈ Γ) (t₀ : ℤ) :
    reverseLiftTime S R Γ hconn r hr t₀ r hr = t₀ := by
  have h := reverseLiftTime_eq_of_walk hR hconn hcard hr hr t₀ (w := [r]) hr (hne := List.cons_ne_nil _ _) rfl rfl
  simpa [walkDisp] using h

lemma timeMod_reverseLiftTime {S : SpatialSlice} {R : ℕ} [NeZero R] (hR : 3 ≤ R)
    {Γ : Finset (PerPlaq S R)} (hconn : PerLinkConnected S R Γ)
    {r p : PerPlaq S R} (hr : r ∈ Γ) (hp : p ∈ Γ) {t₀ : ℤ}
    (ht₀ : timeMod R t₀ = perPlaqBaseTime r) :
    timeMod R (reverseLiftTime S R Γ hconn r hr t₀ p hp) = perPlaqBaseTime p := by
  unfold reverseLiftTime
  rcases Classical.choose_spec (exists_perWalkIn_of_connected hconn hr hp) with ⟨hw, hne, hhead, hlast⟩
  exact (timeMod_walkDisp hR _ hw hne t₀ (by rw [hhead, ht₀])).trans
    (congrArg perPlaqBaseTime hlast)

/-- **Exact Local Step Preservation on EVERY Edge (Tree & Chord):**
For ALL `p, q ∈ Γ` with `PerShareLink S R p q`:
  `reverseLiftTime q - reverseLiftTime p = perAdjStep R p q`. -/
theorem reverseLiftTime_step_of_adj {S : SpatialSlice} {R : ℕ} [NeZero R] (hR : 3 ≤ R)
    {Γ : Finset (PerPlaq S R)} (hconn : PerLinkConnected S R Γ) (hcard : Γ.card < R)
    {r p q : PerPlaq S R} (hr : r ∈ Γ) (hp : p ∈ Γ) (hq : q ∈ Γ) (t₀ : ℤ)
    (hadj : PerShareLink S R p q) :
    reverseLiftTime S R Γ hconn r hr t₀ q hq =
      reverseLiftTime S R Γ hconn r hr t₀ p hp + perAdjStep R p q := by
  rcases exists_perWalkIn_of_connected hconn hr hp with ⟨w, hw, hne, hhead, hlast⟩
  have hp_eq := reverseLiftTime_eq_of_walk hR hconn hcard hr hp t₀ hw hhead hlast
  have hw_split : w = w.dropLast ++ [p] := by
    rw [← hlast]; exact (List.dropLast_append_getLast hne).symm
  have hw_ext : PerWalkIn S R Γ (w.dropLast ++ p :: [q]) :=
    perWalkIn_append w.dropLast p [q] (by rwa [← hw_split]) ⟨hp, hadj, hq⟩
  have hext_ne : w.dropLast ++ p :: [q] ≠ [] :=
    List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hext_head : (w.dropLast ++ p :: [q]).head hext_ne = r :=
    (head_dropLast_append_cons w hne p hlast [q]).trans hhead
  have hq_eq := reverseLiftTime_eq_of_walk hR hconn hcard hr hq t₀ hw_ext hext_head (by simp)
  rw [hq_eq, hp_eq, walkDisp_append, ← hw_split]
  simp only [walkDisp, add_zero]
  ring

/-- Lifted cylinder plaquette for `p ∈ Γ`. -/
def reverseLiftPlaq (S : SpatialSlice) (R : ℕ) [NeZero R]
    (Γ : Finset (PerPlaq S R)) (hconn : PerLinkConnected S R Γ)
    (r : PerPlaq S R) (hr : r ∈ Γ) (t₀ : ℤ) (p : PerPlaq S R) (hp : p ∈ Γ) : CylPlaq S :=
  mkCylPlaqAt p (reverseLiftTime S R Γ hconn r hr t₀ p hp)

/-- Lifted cylinder cluster `Γ̃ : Finset (CylPlaq S)`. -/
def reverseLiftCluster (S : SpatialSlice) (R : ℕ) [NeZero R]
    (Γ : Finset (PerPlaq S R)) (hconn : PerLinkConnected S R Γ)
    (r : PerPlaq S R) (hr : r ∈ Γ) (t₀ : ℤ) : Finset (CylPlaq S) :=
  Γ.attach.image fun p => reverseLiftPlaq S R Γ hconn r hr t₀ p.1 p.2

theorem reverseLiftPlaq_proj {S : SpatialSlice} {R : ℕ} [NeZero R] (hR : 3 ≤ R)
    {Γ : Finset (PerPlaq S R)} (hconn : PerLinkConnected S R Γ)
    {r p : PerPlaq S R} (hr : r ∈ Γ) (hp : p ∈ Γ) {t₀ : ℤ}
    (ht₀ : timeMod R t₀ = perPlaqBaseTime r) :
    projPlaq S R (reverseLiftPlaq S R Γ hconn r hr t₀ p hp) = p :=
  projPlaq_mkCylPlaqAt p _ (timeMod_reverseLiftTime hR hconn hr hp ht₀)

theorem reverseLiftCluster_image_proj {S : SpatialSlice} {R : ℕ} [NeZero R] (hR : 3 ≤ R)
    {Γ : Finset (PerPlaq S R)} (hconn : PerLinkConnected S R Γ)
    {r : PerPlaq S R} (hr : r ∈ Γ) {t₀ : ℤ} (ht₀ : timeMod R t₀ = perPlaqBaseTime r) :
    (reverseLiftCluster S R Γ hconn r hr t₀).image (projPlaq S R) = Γ := by
  ext p
  simp only [reverseLiftCluster, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rwa [reverseLiftPlaq_proj hR hconn hr hq ht₀]
  · intro hp
    exact ⟨reverseLiftPlaq S R Γ hconn r hr t₀ p hp, ⟨p, hp, rfl⟩,
      reverseLiftPlaq_proj hR hconn hr hp ht₀⟩

theorem reverseLiftCluster_card {S : SpatialSlice} {R : ℕ} [NeZero R] (hR : 3 ≤ R)
    {Γ : Finset (PerPlaq S R)} (hconn : PerLinkConnected S R Γ)
    {r : PerPlaq S R} (hr : r ∈ Γ) {t₀ : ℤ} (ht₀ : timeMod R t₀ = perPlaqBaseTime r) :
    (reverseLiftCluster S R Γ hconn r hr t₀).card = Γ.card := by
  unfold reverseLiftCluster
  rw [Finset.card_image_of_injective, Finset.card_attach]
  intro p₁ p₂ h
  apply Subtype.ext
  have := congrArg (projPlaq S R) h
  rwa [reverseLiftPlaq_proj hR hconn hr p₁.2 ht₀, reverseLiftPlaq_proj hR hconn hr p₂.2 ht₀] at this

/-- **MAIN THEOREM 2 (Full Adjacency Preservation in Both Directions):**
For ALL `p, q ∈ Γ`, `p` and `q` share a periodic link in `T_R` IF AND ONLY IF their reverse lifts
`reverseLiftPlaq p` and `reverseLiftPlaq q` share a cylinder link in `C`. -/
theorem reverseLift_preserves_adj_iff {S : SpatialSlice} {R : ℕ} [NeZero R] (hR : 3 ≤ R)
    {Γ : Finset (PerPlaq S R)} (hconn : PerLinkConnected S R Γ) (hcard : Γ.card < R)
    {r p q : PerPlaq S R} (hr : r ∈ Γ) (hp : p ∈ Γ) (hq : q ∈ Γ) {t₀ : ℤ}
    (ht₀ : timeMod R t₀ = perPlaqBaseTime r) :
    PerShareLink S R p q ↔
      ¬ Disjoint (cylPlaqLinks S (reverseLiftPlaq S R Γ hconn r hr t₀ p hp))
                 (cylPlaqLinks S (reverseLiftPlaq S R Γ hconn r hr t₀ q hq)) := by
  constructor
  · intro hadj
    have hstep := reverseLiftTime_step_of_adj hR hconn hcard hr hp hq t₀ hadj
    have hstep_abs : |perAdjStep R p q| ≤ 1 := abs_finStep_le_one R _ _
    rw [PerShareLink, Finset.not_disjoint_iff] at hadj
    rcases hadj with ⟨ℓ, hℓp, hℓq⟩
    rw [← reverseLiftPlaq_proj hR hconn hr hp ht₀, perPlaqLinks_projPlaq, Finset.mem_image] at hℓp
    rw [← reverseLiftPlaq_proj hR hconn hr hq ht₀, perPlaqLinks_projPlaq, Finset.mem_image] at hℓq
    rcases hℓp with ⟨ℓ₁, hℓ₁, hproj₁⟩
    rcases hℓq with ⟨ℓ₂, hℓ₂, hproj₂⟩
    -- Every link of `mkCylPlaqAt p t` has `cylLinkTime ∈ {t, t + 1}`
    have hlink_bounds : ∀ (u : PerPlaq S R) (tu : ℤ) (ℓu : CylLink S),
        ℓu ∈ cylPlaqLinks S (mkCylPlaqAt u tu) → tu ≤ cylLinkTime ℓu ∧ cylLinkTime ℓu ≤ tu + 1 := by
      intro u tu ℓu hmem
      cases u with
      | spatial _ _ =>
        simp only [mkCylPlaqAt, cylPlaqLinks, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl <;> simp [cylLinkTime]
      | temporal _ _ =>
        simp only [mkCylPlaqAt, cylPlaqLinks, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl <;> simp [cylLinkTime]
    have hb₁ := hlink_bounds p (reverseLiftTime S R Γ hconn r hr t₀ p hp) ℓ₁ hℓ₁
    have hb₂ := hlink_bounds q (reverseLiftTime S R Γ hconn r hr t₀ q hq) ℓ₂ hℓ₂
    have habs : |cylLinkTime ℓ₁ - cylLinkTime ℓ₂| < (R : ℤ) := by
      rw [abs_lt]; rw [abs_le] at hstep_abs; constructor <;> omega
    have hproj_eq : projLink S R ℓ₁ = projLink S R ℓ₂ := hproj₁.trans hproj₂.symm
    have hℓ_eq : ℓ₁ = ℓ₂ := by
      cases ℓ₁ with
      | spatial t₁ e₁ =>
        cases ℓ₂ with
        | spatial t₂ e₂ =>
          simp only [projLink] at hproj_eq
          injection hproj_eq with ht he
          exact congrArg₂ CylLink.spatial (timeMod_injective_of_abs_sub_lt habs ht) he
        | temporal t₂ x₂ => simp [projLink] at hproj_eq
      | temporal t₁ x₁ =>
        cases ℓ₂ with
        | spatial t₂ e₂ => simp [projLink] at hproj_eq
        | temporal t₂ x₂ =>
          simp only [projLink] at hproj_eq
          injection hproj_eq with ht hx
          exact congrArg₂ CylLink.temporal (timeMod_injective_of_abs_sub_lt habs ht) hx
    subst hℓ_eq
    exact Finset.not_disjoint_iff.mpr ⟨ℓ₁, hℓ₁, hℓ₂⟩
  · intro hcyl
    rw [Finset.not_disjoint_iff] at hcyl
    rcases hcyl with ⟨ℓ, hℓp, hℓq⟩
    rw [PerShareLink, Finset.not_disjoint_iff]
    refine ⟨projLink S R ℓ, ?_, ?_⟩
    · rw [← reverseLiftPlaq_proj hR hconn hr hp ht₀, perPlaqLinks_projPlaq]
      exact Finset.mem_image.mpr ⟨ℓ, hℓp, rfl⟩
    · rw [← reverseLiftPlaq_proj hR hconn hr hq ht₀, perPlaqLinks_projPlaq]
      exact Finset.mem_image.mpr ⟨ℓ, hℓq, rfl⟩

/-- **Cylinder Link-Connectedness of the Reverse Lift:** `reverseLiftCluster` is
`CylLinkConnected S`. -/
theorem reverseLift_cylLinkConnected {S : SpatialSlice} {R : ℕ} [NeZero R] (hR : 3 ≤ R)
    {Γ : Finset (PerPlaq S R)} (hconn : PerLinkConnected S R Γ) (hcard : Γ.card < R)
    {r : PerPlaq S R} (hr : r ∈ Γ) {t₀ : ℤ} (ht₀ : timeMod R t₀ = perPlaqBaseTime r) :
    CylLinkConnected S (reverseLiftCluster S R Γ hconn r hr t₀) := by
  intro A hAsub hAne hBne
  let A_per : Finset (PerPlaq S R) := A.image (projPlaq S R)
  have hA_per_sub : A_per ⊆ Γ := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨p', hp', rfl⟩
    have hmem := hAsub hp'
    simp only [reverseLiftCluster, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hmem
    rcases hmem with ⟨q, hq, rfl⟩
    rwa [reverseLiftPlaq_proj hR hconn hr hq ht₀]
  have hA_per_ne : A_per.Nonempty := hAne.image _
  have hB_per_ne : (Γ \ A_per).Nonempty := by
    rcases hBne with ⟨q', hq'⟩
    rcases Finset.mem_sdiff.mp hq' with ⟨hq'Γ, hq'notA⟩
    simp only [reverseLiftCluster, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hq'Γ
    rcases hq'Γ with ⟨q, hq, rfl⟩
    refine ⟨q, Finset.mem_sdiff.mpr ⟨hq, fun hqA => hq'notA ?_⟩⟩
    rcases Finset.mem_image.mp hqA with ⟨p', hp'A, hproj⟩
    have hp'Γ := hAsub hp'A
    simp only [reverseLiftCluster, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hp'Γ
    rcases hp'Γ with ⟨p, hp, rfl⟩
    rw [reverseLiftPlaq_proj hR hconn hr hp ht₀] at hproj
    subst hproj
    exact hp'A
  have hshare := hconn A_per hA_per_sub hA_per_ne hB_per_ne
  rw [Finset.not_disjoint_iff] at hshare
  rcases hshare with ⟨ℓ, hℓA, hℓB⟩
  rcases Finset.mem_biUnion.mp hℓA with ⟨p, hpA, hℓp⟩
  rcases Finset.mem_biUnion.mp hℓB with ⟨q, hqB, hℓq⟩
  have hpΓ : p ∈ Γ := hA_per_sub hpA
  have hqΓ : q ∈ Γ := (Finset.mem_sdiff.mp hqB).1
  have hqNotA : q ∉ A_per := (Finset.mem_sdiff.mp hqB).2
  have hadj : PerShareLink S R p q := Finset.not_disjoint_iff.mpr ⟨ℓ, hℓp, hℓq⟩
  have hcyl_adj := (reverseLift_preserves_adj_iff hR hconn hcard hr hpΓ hqΓ ht₀).mp hadj
  rw [Finset.not_disjoint_iff] at hcyl_adj ⊢
  rcases hcyl_adj with ⟨ℓ', hℓ'p, hℓ'q⟩
  -- `reverseLiftPlaq p ∈ A` and `reverseLiftPlaq q ∈ reverseLiftCluster \ A`
  have hp'_mem : reverseLiftPlaq S R Γ hconn r hr t₀ p hpΓ ∈ A := by
    rcases Finset.mem_image.mp hpA with ⟨p', hp'A, hproj⟩
    have hp'Γ := hAsub hp'A
    simp only [reverseLiftCluster, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hp'Γ
    rcases hp'Γ with ⟨p₀, hp₀, rfl⟩
    rw [reverseLiftPlaq_proj hR hconn hr hp₀ ht₀] at hproj
    subst hproj
    exact hp'A
  have hq'_mem : reverseLiftPlaq S R Γ hconn r hr t₀ q hqΓ ∈
      reverseLiftCluster S R Γ hconn r hr t₀ \ A := by
    refine Finset.mem_sdiff.mpr ⟨?_, fun hq'A => hqNotA ?_⟩
    · exact Finset.mem_image.mpr ⟨⟨q, hqΓ⟩, Finset.mem_attach _ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨_, hq'A, reverseLiftPlaq_proj hR hconn hr hqΓ ht₀⟩
  exact ⟨ℓ', Finset.mem_biUnion.mpr ⟨_, hp'_mem, hℓ'p⟩,
    Finset.mem_biUnion.mpr ⟨_, hq'_mem, hℓ'q⟩⟩

/-- **MAIN THEOREM 3 (Complete Reverse Lift for `|Γ| ≤ R - 2`):**
For EVERY `S : SpatialSlice`, EVERY `R : ℕ` (`[NeZero R]`), EVERY nonempty link-connected
periodic plaquette set `Γ : Finset (PerPlaq S R)` with `Γ.card + 2 ≤ R` (automatically forcing
`R ≥ 3`), every root `r ∈ Γ`, and every integer `t₀` with `timeMod R t₀ = perPlaqBaseTime r`:
  1. `Γ̃ := reverseLiftCluster S R Γ hconn r hr t₀` is nonempty and cylinder link-connected;
  2. `Γ̃.image (projPlaq S R) = Γ` and `Γ̃.card = Γ.card`;
  3. `cylTemporalDiam Γ̃ hΓ̃ + 1 < R` (strictly below `R`, so wrapped aliases are strictly separated);
  4. EVERY periodic link-adjacency in `Γ` is preserved in `Γ̃` in both directions. -/
theorem reverseLift_complete_of_card_le_sub_two {S : SpatialSlice} {R : ℕ} [NeZero R]
    {Γ : Finset (PerPlaq S R)} (hΓ : Γ.Nonempty) (hconn : PerLinkConnected S R Γ)
    (hsize : Γ.card + 2 ≤ R) {r : PerPlaq S R} (hr : r ∈ Γ)
    {t₀ : ℤ} (ht₀ : timeMod R t₀ = perPlaqBaseTime r) :
    let Γlift := reverseLiftCluster S R Γ hconn r hr t₀
    ∃ hΓlift : Γlift.Nonempty,
      CylLinkConnected S Γlift ∧
      Γlift.image (projPlaq S R) = Γ ∧
      Γlift.card = Γ.card ∧
      cylTemporalDiam Γlift hΓlift + 1 < R ∧
      ∀ (p : PerPlaq S R) (hp : p ∈ Γ) (q : PerPlaq S R) (hq : q ∈ Γ),
        (PerShareLink S R p q ↔
          ¬ Disjoint (cylPlaqLinks S (reverseLiftPlaq S R Γ hconn r hr t₀ p hp))
                     (cylPlaqLinks S (reverseLiftPlaq S R Γ hconn r hr t₀ q hq))) := by
  have h1 : 1 ≤ Γ.card := Finset.one_le_card.mpr hΓ
  have hR : 3 ≤ R := by omega
  have hcard : Γ.card < R := by omega
  dsimp only
  have hΓlift : (reverseLiftCluster S R Γ hconn r hr t₀).Nonempty :=
    ⟨reverseLiftPlaq S R Γ hconn r hr t₀ r hr,
      Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hcyl_conn := reverseLift_cylLinkConnected hR hconn hcard hr ht₀
  have hproj := reverseLiftCluster_image_proj hR hconn hr ht₀
  have hcard_eq := reverseLiftCluster_card hR hconn hr ht₀
  have hdiam_le : cylTemporalDiam (reverseLiftCluster S R Γ hconn r hr t₀) hΓlift ≤
      (reverseLiftCluster S R Γ hconn r hr t₀).card :=
    cylTemporalDiam_le_card S hΓlift hcyl_conn
  have hdiam_lt : cylTemporalDiam (reverseLiftCluster S R Γ hconn r hr t₀) hΓlift + 1 < R := by
    omega
  exact ⟨hΓlift, hcyl_conn, hproj, hcard_eq, hdiam_lt,
    fun p hp q hq => reverseLift_preserves_adj_iff hR hconn hcard hr hp hq ht₀⟩

/-- **Uniqueness of the Reverse Lift Fixed at the Root:**
Any time assignment `τ : ∀ p ∈ Γ, ℤ` with `τ r hr = t₀` satisfying the local step equation
`τ q hq = τ p hp + perAdjStep R p q` on every periodic adjacency agrees identically with
`reverseLiftTime` on `Γ`. -/
theorem reverseLiftTime_unique_of_root {S : SpatialSlice} {R : ℕ} [NeZero R] (hR : 3 ≤ R)
    {Γ : Finset (PerPlaq S R)} (hconn : PerLinkConnected S R Γ) (hcard : Γ.card < R)
    {r : PerPlaq S R} (hr : r ∈ Γ) (t₀ : ℤ)
    (τ : ∀ p, p ∈ Γ → ℤ) (hroot : τ r hr = t₀)
    (hstep : ∀ p hp q hq, PerShareLink S R p q → τ q hq = τ p hp + perAdjStep R p q)
    (p : PerPlaq S R) (hp : p ∈ Γ) :
    τ p hp = reverseLiftTime S R Γ hconn r hr t₀ p hp := by
  rcases exists_perWalkIn_of_connected hconn hr hp with ⟨w, hw, hne, hhead, hlast⟩
  rw [reverseLiftTime_eq_of_walk hR hconn hcard hr hp t₀ hw hhead hlast]
  have hwalk : ∀ (l : List (PerPlaq S R)) (hl : PerWalkIn S R Γ l) (hnel : l ≠ []),
      τ (l.getLast hnel) (perWalkIn_mem hl _ (List.getLast_mem hnel)) =
        τ (l.head hnel) (perWalkIn_mem hl _ (List.head_mem hnel)) + walkDisp R l := by
    intro l
    induction l with
    | nil => intro _ hnel; exact absurd rfl hnel
    | cons u rest ih =>
      cases rest with
      | nil => intro _ _; simp [walkDisp]
      | cons v rest' =>
        intro hl _
        rcases hl with ⟨hu, hadj, hrest⟩
        have ih' := ih hrest (List.cons_ne_nil _ _)
        have hv : v ∈ Γ := perWalkIn_mem hrest v (by simp)
        have hstep_uv := hstep u hu v hv hadj
        simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil _ _), walkDisp] at ih' ⊢
        linarith
  have h := hwalk w hw hne
  have h1 : τ (w.getLast hne) (perWalkIn_mem hw _ (List.getLast_mem hne)) = τ p hp := by
    congr 1
  have h2 : τ (w.head hne) (perWalkIn_mem hw _ (List.head_mem hne)) = t₀ := by
    rw [← hroot]; congr 1
  linarith

end MathIR.YM.SU2PeriodicReverseClusterLift

#print axioms MathIR.YM.SU2PeriodicReverseClusterLift.fin_one_eq_neg_one_R2
#print axioms MathIR.YM.SU2PeriodicReverseClusterLift.size_le_sub_two_vacuous_of_R_le_two
#print axioms MathIR.YM.SU2PeriodicReverseClusterLift.perShareLink_baseTime_step
#print axioms MathIR.YM.SU2PeriodicReverseClusterLift.closedWalk_disp_eq_zero
#print axioms MathIR.YM.SU2PeriodicReverseClusterLift.reverseLiftTime_step_of_adj
#print axioms MathIR.YM.SU2PeriodicReverseClusterLift.reverseLiftPlaq_proj
#print axioms MathIR.YM.SU2PeriodicReverseClusterLift.reverseLiftCluster_image_proj
#print axioms MathIR.YM.SU2PeriodicReverseClusterLift.reverseLiftCluster_card
#print axioms MathIR.YM.SU2PeriodicReverseClusterLift.reverseLift_preserves_adj_iff
#print axioms MathIR.YM.SU2PeriodicReverseClusterLift.reverseLift_cylLinkConnected
#print axioms MathIR.YM.SU2PeriodicReverseClusterLift.reverseLift_complete_of_card_le_sub_two
#print axioms MathIR.YM.SU2PeriodicReverseClusterLift.reverseLiftTime_unique_of_root
