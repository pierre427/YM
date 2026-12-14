/-
  MathIR/YM/KoteckyPreissPolymerConvergenceBridge.lean
  ----------------------------------------------------
  Kotecký–Preiss (1986) Inductive Partition-Function Zero-Freeness & Ratio-Bound
  Theorem on Finite Polymer Systems in Mathlib `ℝ`, plus 4D Hypercubic Lattice
  Plaquette Incidence (`6` plaquettes/link, `20` neighbors/plaquette, sharp minimal
  closed `ℤ₂`-surface area `A ≥ 6`).

  Mathematical scope (what IS proved in Lean 4.32.0 + Mathlib):
    1. Kotecký–Preiss (1986) / Dobrushin / Scott–Sokal Inductive Theorem on Finite
       Polymer Systems (`P : Type*`, `[DecidableEq P]`, reflexive symmetric
       `incompat : P → P → Prop`, arbitrary real activity `w : P → ℝ`, weight `a : P → ℝ`):
       - `polymerZ incompat w Λ`: exact finite-volume polymer partition function
         `∑ S ∈ Λ.powerset.filter (IsCompatibleSet incompat), ∏ γ ∈ S, w γ`.
       - `polymerZ_recursion`: exact fundamental recursion
         `Z(Λ) = Z(Λ \ {γ}) + w(γ) * Z(Λ \ N_Λ(γ))` for `γ ∈ Λ`.
       - `kp_inductive_ratio_bound`: under the Kotecký–Preiss condition
         `∀ γ ∈ Λ, ∑ γ' ∈ incompatNbhd incompat Λ γ, |w γ'| * exp (a γ') ≤ a γ`,
         proves by strong induction on `Λ.card` that:
           (a) `0 < polymerZ incompat w Λ` (strict positivity / zero-freeness),
           (b) `exp (-b γ) ≤ Z(Λ) / Z(Λ.erase γ) ≤ exp (b γ)` where `b γ = |w γ| * exp (a γ)`,
           (c) `Z(Λ.erase γ) / Z(Λ) ≤ exp (b γ)` for every `γ ∈ Λ`.
       - `kp_subset_deletion_ratio_bound`: for every `S ⊆ Λ`,
         `Z(Λ \ S) / Z(Λ) ≤ exp (∑ γ ∈ S, |w γ| * exp (a γ))`.
       - `kp_nbhd_deletion_ratio_bound`: for every `γ ∈ Λ`,
         `Z(Λ \ N_Λ(γ)) / Z(Λ) ≤ exp (a γ)`.
       - `kp_pinned_polymer_bound`: for every `γ ∈ Λ`,
         `|w γ * Z(Λ \ N_Λ(γ)) / Z(Λ)| ≤ |w γ| * exp (a γ)`.
       - `kp_abs_log_partition_bound`:
         `|Real.log (polymerZ incompat w Λ)| ≤ ∑ γ ∈ Λ, |w γ| * exp (a γ)`.
    2. 4D Hypercubic Lattice Plaquette Geometry (`ℤ^4`):
       - `Site4D := Fin 4 → ℤ`, `Link4D`, `Plane4D`, `Plaquette4D`, `plaquetteBoundary`,
         `linkStar`, `plaquetteNeighbors`.
       - `plaquette_boundary_card_eq_four`: every 4D plaquette has exactly `4` boundary links.
       - `link_plaquette_degree_eq_six`: every link in `ℤ^4` belongs to exactly `6` plaquettes.
       - `plaquette_share_at_most_one_link`: two distinct 4D plaquettes share at most `1` link.
       - `plaquette_neighbor_count_eq_twenty`: every 4D plaquette shares a boundary link
         with exactly `20` distinct other plaquettes.
       - `closed_surface_plane_card_even`: for any finite `ℤ₂`-closed surface `S` of 4D
         plaquettes, the number of plaquettes of `S` in every coordinate plane `π` is even.
       - `closed_surface_4d_card_ge_six`: every nonempty finite `ℤ₂`-closed surface `S`
         of 4D plaquettes has area `6 ≤ S.card`.
       - `unitCube3D_isClosedSurface` and `unitCube3D_card_eq_six`: the unit 3-cube
         boundary in `ℤ^4` attains the lower bound `6`, proving sharpness.
    3. Direct Bridge to 4D Plaquette Polymer Systems:
       - `plaquetteIncompat`: reflexive symmetric link-sharing incompatibility on `Plaquette4D`
         with neighborhood size `≤ 21` (`plaquetteIncompat_nbhd_card_le_21`).
       - `plaquette_kp_zero_free_and_log_bound`: discharges `KPCondition`, strict positivity
         `0 < polymerZ`, and `|Real.log (polymerZ ...)| ≤ Λ.card * (ρ * exp a)` whenever
         `21 * ρ * exp a ≤ a`.

  what_it_does_not_establish:
    - Does NOT prove the infinite-volume (`Λ ↑ ℤ^4`) convergence of the Ursell-function
      cluster expansion series `log Z(Λ) = ∑_C φ^T(C) ∏_{γ ∈ C} w(γ)` or compute connected
      correlation functions in the thermodynamic limit.
    - Does NOT prove the 4D lattice closed-surface animal-counting entropy bound
      `N_inc(A) ≤ c_inc * (1 / μ) * μ^A` for general connected closed surfaces of area `A`.
    - Does NOT construct the full 4D lattice SU(2) Wilson Haar-integral partition function
      or establish the continuum limit (`β → ∞`) or the 4D continuum Yang–Mills mass gap.
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace MathIR.YM.KoteckyPreissPolymerConvergence

-- ============================================================================
-- Section 1: Kotecký–Preiss (1986) Inductive Theorem on Finite Polymer Systems
-- ============================================================================

section PolymerSystem

variable {P : Type*} [DecidableEq P]

/-- A finite set of polymers is compatible if no two distinct elements are incompatible. -/
def IsCompatibleSet (incompat : P → P → Prop) (S : Finset P) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ incompat x y

instance instDecidablePredIsCompatibleSet (incompat : P → P → Prop) [DecidableRel incompat] :
    DecidablePred (IsCompatibleSet incompat) := by
  intro S
  unfold IsCompatibleSet
  infer_instance

/-- Finite-volume polymer partition function:
    `Z(Λ) = ∑_{S ⊆ Λ compatible} ∏_{γ ∈ S} w(γ)`. -/
def polymerZ (incompat : P → P → Prop) [DecidableRel incompat]
    (w : P → ℝ) (Λ : Finset P) : ℝ :=
  ∑ S ∈ Λ.powerset.filter (IsCompatibleSet incompat), ∏ γ ∈ S, w γ

/-- Incompatible neighborhood of `γ` inside `Λ`: `N_Λ(γ) = {γ' ∈ Λ | incompat γ γ'}`. -/
def incompatNbhd (incompat : P → P → Prop) [DecidableRel incompat]
    (Λ : Finset P) (γ : P) : Finset P :=
  Λ.filter (incompat γ)

/-- Kotecký–Preiss exponential weight `b(γ) = |w(γ)| * exp(a(γ))`. -/
noncomputable def kpWeight (w a : P → ℝ) (γ : P) : ℝ :=
  |w γ| * Real.exp (a γ)

omit [DecidableEq P] in
lemma kpWeight_nonneg (w a : P → ℝ) (γ : P) : 0 ≤ kpWeight w a γ :=
  mul_nonneg (abs_nonneg _) (Real.exp_pos _).le

/-- The Kotecký–Preiss (1986) convergence condition on a finite polymer set `Λ`:
    `∀ γ ∈ Λ, ∑ γ' ∈ N_Λ(γ), |w γ'| * exp (a γ') ≤ a γ`. -/
def KPCondition (incompat : P → P → Prop) [DecidableRel incompat]
    (w a : P → ℝ) (Λ : Finset P) : Prop :=
  ∀ γ ∈ Λ, ∑ γ' ∈ incompatNbhd incompat Λ γ, kpWeight w a γ' ≤ a γ

omit [DecidableEq P] in
/-- The Kotecký–Preiss condition is hereditary under passing to subsets `Λ' ⊆ Λ`. -/
lemma KPCondition.subset {incompat : P → P → Prop} [DecidableRel incompat]
    {w a : P → ℝ} {Λ Λ' : Finset P}
    (hkp : KPCondition incompat w a Λ) (hsub : Λ' ⊆ Λ) :
    KPCondition incompat w a Λ' := by
  intro γ hγ
  have hnbhd : incompatNbhd incompat Λ' γ ⊆ incompatNbhd incompat Λ γ := by
    intro x hx
    simp only [incompatNbhd, Finset.mem_filter] at hx ⊢
    exact ⟨hsub hx.1, hx.2⟩
  calc
    ∑ γ' ∈ incompatNbhd incompat Λ' γ, kpWeight w a γ'
        ≤ ∑ γ' ∈ incompatNbhd incompat Λ γ, kpWeight w a γ' :=
          Finset.sum_le_sum_of_subset_of_nonneg hnbhd (fun x _ _ => kpWeight_nonneg w a x)
    _ ≤ a γ := hkp γ (hsub hγ)

omit [DecidableEq P] in
lemma isCompatibleSet_empty (incompat : P → P → Prop) :
    IsCompatibleSet incompat (∅ : Finset P) := by
  intro x hx
  exact absurd hx (Finset.notMem_empty x)

omit [DecidableEq P] in
lemma isCompatibleSet_subset {incompat : P → P → Prop} {S T : Finset P}
    (hS : IsCompatibleSet incompat S) (hTS : T ⊆ S) :
    IsCompatibleSet incompat T := by
  intro x hx y hy hxy
  exact hS x (hTS hx) y (hTS hy) hxy

/-- The partition function on the empty polymer set is `1`. -/
theorem polymerZ_empty (incompat : P → P → Prop) [DecidableRel incompat] (w : P → ℝ) :
    polymerZ incompat w ∅ = 1 := by
  unfold polymerZ
  have hfilt : (∅ : Finset P).powerset.filter (IsCompatibleSet incompat) = {∅} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ isCompatibleSet_empty incompat⟩⟩
  rw [hfilt, Finset.sum_singleton, Finset.prod_empty]

/-- **Fundamental Recursion for Polymer Partition Functions:**
    For any reflexive symmetric incompatibility relation and any `γ ∈ Λ`,
    `Z(Λ) = Z(Λ.erase γ) + w γ * Z(Λ \ N_Λ(γ))`. -/
theorem polymerZ_recursion {incompat : P → P → Prop} [DecidableRel incompat]
    (h_refl : ∀ γ, incompat γ γ)
    (h_symm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (w : P → ℝ) {Λ : Finset P} {γ : P} (hγ : γ ∈ Λ) :
    polymerZ incompat w Λ =
      polymerZ incompat w (Λ.erase γ) +
        w γ * polymerZ incompat w (Λ \ incompatNbhd incompat Λ γ) := by
  unfold polymerZ
  set F := Λ.powerset.filter (IsCompatibleSet incompat)
  rw [← Finset.sum_filter_add_sum_filter_not F (fun S => γ ∈ S), add_comm]
  congr 1
  · -- Compatible sets not containing `γ` are exactly those in `Λ.erase γ`
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext S
    simp only [F, Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
    tauto
  · -- Bijection `T ↦ insert γ T` between compatible subsets of `Λ \ N_Λ(γ)` and
    -- compatible subsets of `Λ` containing `γ`
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_nbij (fun T => insert γ T) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      simp only [F, Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, true_or, and_true]
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact hγ
        · exact (Finset.mem_sdiff.mp (hT.1 hxT)).1
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hxT <;>
        rcases Finset.mem_insert.mp hy with rfl | hyT
        · exact absurd rfl hxy
        · have hy' := Finset.mem_sdiff.mp (hT.1 hyT)
          simp only [incompatNbhd, Finset.mem_filter, not_and] at hy'
          exact hy'.2 hy'.1
        · have hx' := Finset.mem_sdiff.mp (hT.1 hxT)
          simp only [incompatNbhd, Finset.mem_filter, not_and] at hx'
          exact fun h => hx'.2 hx'.1 (h_symm x y h)
        · exact hT.2 x hxT y hyT hxy
    · intro T₁ hT₁ T₂ hT₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hT₁ hT₂
      have hγ_not1 : γ ∉ T₁ := by
        intro hmem
        have h1 := Finset.mem_sdiff.mp (hT₁.1 hmem)
        exact h1.2 (Finset.mem_filter.mpr ⟨hγ, h_refl γ⟩)
      have hγ_not2 : γ ∉ T₂ := by
        intro hmem
        have h2 := Finset.mem_sdiff.mp (hT₂.1 hmem)
        exact h2.2 (Finset.mem_filter.mpr ⟨hγ, h_refl γ⟩)
      have := congrArg (fun S => S.erase γ) heq
      simpa [Finset.erase_insert hγ_not1, Finset.erase_insert hγ_not2] using this
    · intro S hS
      simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS
      refine ⟨S.erase γ, ?_, Finset.insert_erase hS.2⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, isCompatibleSet_subset hS.1.2 (Finset.erase_subset γ S)⟩
      intro x hx
      have hx' := Finset.mem_erase.mp hx
      refine Finset.mem_sdiff.mpr ⟨hS.1.1 hx'.2, ?_⟩
      simp only [incompatNbhd, Finset.mem_filter, not_and]
      intro _
      exact hS.1.2 γ hS.2 x hx'.2 hx'.1.symm
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      have hγ_not : γ ∉ T := by
        intro hmem
        have h1 := Finset.mem_sdiff.mp (hT.1 hmem)
        exact h1.2 (Finset.mem_filter.mpr ⟨hγ, h_refl γ⟩)
      rw [Finset.prod_insert hγ_not]

/-- Elementary exponential inequality: for every real `x`, `exp(-x) ≤ 1 - x * exp(-x)`.
    Equivalent to `1 + x ≤ exp(x)` (`Real.add_one_le_exp x`). -/
lemma exp_neg_le_one_sub_mul_exp_neg (x : ℝ) :
    Real.exp (-x) ≤ 1 - x * Real.exp (-x) := by
  have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  have h2 : (x + 1) * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x)).le
  have h3 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [h3] at h2
  linarith

/-- Elementary exponential upper bound: for `0 ≤ x`, `1 + x * exp(-x) ≤ exp(x)`. -/
lemma one_add_mul_exp_neg_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x * Real.exp (-x) ≤ Real.exp x := by
  have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : x * Real.exp (-x) ≤ x := by
    calc
      x * Real.exp (-x) ≤ x * 1 := mul_le_mul_of_nonneg_left h1 hx
      _ = x := mul_one x
  have h3 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  linarith

/-- Telescoping deletion ratio bound: if every subset `Λ₁ ⊆ Λ` satisfies `0 < Z(Λ₁)` and
    single-polymer ratio bound `Z(Λ₁.erase x) / Z(Λ₁) ≤ exp (b x)`, then deleting any
    subset `S ⊆ Λ` satisfies `Z(Λ \ S) / Z(Λ) ≤ exp (∑ x ∈ S, b x)`. -/
lemma polymerZ_sdiff_ratio_le_exp_sum {incompat : P → P → Prop} [DecidableRel incompat]
    {w b : P → ℝ} {Λ : Finset P}
    (hpos : ∀ Λ₁ ⊆ Λ, 0 < polymerZ incompat w Λ₁)
    (hratio : ∀ Λ₁ ⊆ Λ, ∀ x ∈ Λ₁,
      polymerZ incompat w (Λ₁.erase x) / polymerZ incompat w Λ₁ ≤ Real.exp (b x)) :
    ∀ S ⊆ Λ,
      polymerZ incompat w (Λ \ S) / polymerZ incompat w Λ ≤ Real.exp (∑ x ∈ S, b x) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sdiff_empty, Finset.sum_empty, Real.exp_zero]
    rw [div_self (hpos Λ (Finset.Subset.refl Λ)).ne']
  | @insert x S hx ih =>
    intro hsub
    have hS_sub : S ⊆ Λ := Finset.Subset.trans (Finset.subset_insert x S) hsub
    have hx_mem : x ∈ Λ := hsub (Finset.mem_insert_self x S)
    set Λ₁ := Λ \ S
    have hΛ₁_sub : Λ₁ ⊆ Λ := Finset.sdiff_subset
    have hx_Λ₁ : x ∈ Λ₁ := Finset.mem_sdiff.mpr ⟨hx_mem, hx⟩
    have hsdiff_eq : Λ \ insert x S = Λ₁.erase x := by
      ext y
      simp only [Λ₁, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    have hZ_Λ₁_pos : 0 < polymerZ incompat w Λ₁ := hpos Λ₁ hΛ₁_sub
    have hZ_Λ_pos : 0 < polymerZ incompat w Λ := hpos Λ (Finset.Subset.refl Λ)
    have hZ_er_pos : 0 < polymerZ incompat w (Λ₁.erase x) :=
      hpos (Λ₁.erase x) (Finset.Subset.trans (Finset.erase_subset x Λ₁) hΛ₁_sub)
    have hstep1 : polymerZ incompat w (Λ₁.erase x) / polymerZ incompat w Λ₁ ≤ Real.exp (b x) :=
      hratio Λ₁ hΛ₁_sub x hx_Λ₁
    have hstep2 : polymerZ incompat w Λ₁ / polymerZ incompat w Λ ≤ Real.exp (∑ y ∈ S, b y) :=
      ih hS_sub
    rw [hsdiff_eq, Finset.sum_insert hx, Real.exp_add]
    have hmul_eq :
        polymerZ incompat w (Λ₁.erase x) / polymerZ incompat w Λ =
          (polymerZ incompat w (Λ₁.erase x) / polymerZ incompat w Λ₁) *
            (polymerZ incompat w Λ₁ / polymerZ incompat w Λ) := by
      field_simp [hZ_Λ₁_pos.ne', hZ_Λ_pos.ne']
    rw [hmul_eq]
    exact mul_le_mul hstep1 hstep2 (div_nonneg hZ_Λ₁_pos.le hZ_Λ_pos.le) (Real.exp_pos _).le

/-- **The Kotecký–Preiss (1986) / Dobrushin / Scott–Sokal Inductive Theorem:**
    Let `incompat` be reflexive and symmetric, `w : P → ℝ` arbitrary real polymer activities,
    and `a : P → ℝ` decay weights. For EVERY finite `Λ : Finset P` satisfying the
    Kotecký–Preiss condition `∀ γ ∈ Λ, ∑ γ' ∈ N_Λ(γ), |w γ'| * exp (a γ') ≤ a γ`:
      1. `0 < polymerZ incompat w Λ` (strict positivity / zero-freeness of `Z(Λ)`),
      2. For every `γ ∈ Λ`,
         `exp (-b γ) ≤ polymerZ incompat w Λ / polymerZ incompat w (Λ.erase γ) ≤ exp (b γ)`,
      3. For every `γ ∈ Λ`,
         `polymerZ incompat w (Λ.erase γ) / polymerZ incompat w Λ ≤ exp (b γ)`,
    where `b γ = |w γ| * exp (a γ)`. -/
theorem kp_inductive_ratio_bound {incompat : P → P → Prop} [DecidableRel incompat]
    (h_refl : ∀ γ, incompat γ γ)
    (h_symm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {w a : P → ℝ} :
    ∀ (Λ : Finset P), KPCondition incompat w a Λ →
      0 < polymerZ incompat w Λ ∧
      ∀ γ ∈ Λ,
        Real.exp (-kpWeight w a γ) ≤
          polymerZ incompat w Λ / polymerZ incompat w (Λ.erase γ) ∧
        polymerZ incompat w Λ / polymerZ incompat w (Λ.erase γ) ≤
          Real.exp (kpWeight w a γ) ∧
        polymerZ incompat w (Λ.erase γ) / polymerZ incompat w Λ ≤
          Real.exp (kpWeight w a γ) := by
  intro Λ
  induction hcard : Λ.card using Nat.strong_induction_on generalizing Λ with
  | _ n ih =>
    intro hkp
    by_cases hne : Λ.Nonempty
    · -- Nonempty case: establish the ratio bounds for every `γ ∈ Λ`, then deduce `0 < Z(Λ)`
      have hratios :
          ∀ γ ∈ Λ,
            0 < polymerZ incompat w Λ ∧
            Real.exp (-kpWeight w a γ) ≤
              polymerZ incompat w Λ / polymerZ incompat w (Λ.erase γ) ∧
            polymerZ incompat w Λ / polymerZ incompat w (Λ.erase γ) ≤
              Real.exp (kpWeight w a γ) ∧
            polymerZ incompat w (Λ.erase γ) / polymerZ incompat w Λ ≤
              Real.exp (kpWeight w a γ) := by
        intro γ hγ
        set Λ' := Λ.erase γ
        have hΛ'_sub : Λ' ⊆ Λ := Finset.erase_subset γ Λ
        have hΛ'_card : Λ'.card < n := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem hγ
        have hIH_sub : ∀ Λ₁ ⊆ Λ',
            0 < polymerZ incompat w Λ₁ ∧
            ∀ x ∈ Λ₁,
              polymerZ incompat w (Λ₁.erase x) / polymerZ incompat w Λ₁ ≤
                Real.exp (kpWeight w a x) := by
          intro Λ₁ hΛ₁
          have hcard₁ : Λ₁.card < n :=
            lt_of_le_of_lt (Finset.card_le_card hΛ₁) hΛ'_card
          have hres := ih Λ₁.card hcard₁ Λ₁ rfl (hkp.subset (Finset.Subset.trans hΛ₁ hΛ'_sub))
          exact ⟨hres.1, fun x hx => (hres.2 x hx).2.2⟩
        have hZ'_pos : 0 < polymerZ incompat w Λ' := (hIH_sub Λ' (Finset.Subset.refl Λ')).1
        -- Rewrite `Λ \ N_Λ(γ)` as `Λ' \ U` where `U = (N_Λ(γ)).erase γ ⊆ Λ'`
        set U := (incompatNbhd incompat Λ γ).erase γ
        have hU_sub : U ⊆ Λ' := by
          intro x hx
          simp only [U, Λ', incompatNbhd, Finset.mem_erase, Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.1⟩
        have hsdiff_eq : Λ \ incompatNbhd incompat Λ γ = Λ' \ U := by
          ext x
          simp only [Λ', U, incompatNbhd, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter]
          constructor
          · intro ⟨hxΛ, hnot⟩
            have hxne : x ≠ γ := by
              intro hxeq
              subst hxeq
              exact hnot ⟨hxΛ, h_refl x⟩
            exact ⟨⟨hxne, hxΛ⟩, fun h => hnot h.2⟩
          · intro ⟨⟨hxne, hxΛ⟩, hnot⟩
            exact ⟨hxΛ, fun h => hnot ⟨hxne, h⟩⟩
        -- Apply telescoping ratio bound on `U ⊆ Λ'`
        have htele :
            polymerZ incompat w (Λ' \ U) / polymerZ incompat w Λ' ≤
              Real.exp (∑ x ∈ U, kpWeight w a x) :=
          polymerZ_sdiff_ratio_le_exp_sum
            (fun Λ₁ hΛ₁ => (hIH_sub Λ₁ hΛ₁).1)
            (fun Λ₁ hΛ₁ => (hIH_sub Λ₁ hΛ₁).2)
            U hU_sub
        have hZ_sdiff_pos : 0 < polymerZ incompat w (Λ' \ U) :=
          (hIH_sub (Λ' \ U) Finset.sdiff_subset).1
        -- Use KP condition at `γ ∈ Λ`: `b γ + ∑_{x ∈ U} b x = ∑_{x ∈ N_Λ(γ)} b x ≤ a γ`
        have hγ_nbhd : γ ∈ incompatNbhd incompat Λ γ :=
          Finset.mem_filter.mpr ⟨hγ, h_refl γ⟩
        have hsum_split :
            kpWeight w a γ + ∑ x ∈ U, kpWeight w a x =
              ∑ x ∈ incompatNbhd incompat Λ γ, kpWeight w a x :=
          Finset.add_sum_erase (incompatNbhd incompat Λ γ) (kpWeight w a) hγ_nbhd
        have hsum_U_le : ∑ x ∈ U, kpWeight w a x ≤ a γ - kpWeight w a γ := by
          have hkpγ := hkp γ hγ
          linarith
        -- Bound `|w γ| * (Z(Λ' \ U) / Z(Λ')) ≤ b γ * exp(-b γ)`
        have hterm_bound :
            |w γ| * (polymerZ incompat w (Λ' \ U) / polymerZ incompat w Λ') ≤
              kpWeight w a γ * Real.exp (-kpWeight w a γ) := by
          calc
            |w γ| * (polymerZ incompat w (Λ' \ U) / polymerZ incompat w Λ')
                ≤ |w γ| * Real.exp (∑ x ∈ U, kpWeight w a x) :=
                  mul_le_mul_of_nonneg_left htele (abs_nonneg _)
            _ ≤ |w γ| * Real.exp (a γ - kpWeight w a γ) :=
                  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_U_le) (abs_nonneg _)
            _ = kpWeight w a γ * Real.exp (-kpWeight w a γ) := by
                  unfold kpWeight
                  rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
        -- Fundamental recursion divided by `Z(Λ') > 0`
        have hrec := polymerZ_recursion h_refl h_symm w hγ
        rw [hsdiff_eq] at hrec
        have hratio_eq :
            polymerZ incompat w Λ / polymerZ incompat w Λ' =
              1 + w γ * (polymerZ incompat w (Λ' \ U) / polymerZ incompat w Λ') := by
          rw [hrec, add_div, div_self hZ'_pos.ne', mul_div_assoc]
        have hratio_pos_sdiff : 0 < polymerZ incompat w (Λ' \ U) / polymerZ incompat w Λ' :=
          div_pos hZ_sdiff_pos hZ'_pos
        have habs_w :
            |w γ * (polymerZ incompat w (Λ' \ U) / polymerZ incompat w Λ')| =
              |w γ| * (polymerZ incompat w (Λ' \ U) / polymerZ incompat w Λ') := by
          rw [abs_mul, abs_of_pos hratio_pos_sdiff]
        have hlower_w :
            -(kpWeight w a γ * Real.exp (-kpWeight w a γ)) ≤
              w γ * (polymerZ incompat w (Λ' \ U) / polymerZ incompat w Λ') := by
          have := neg_abs_le (w γ * (polymerZ incompat w (Λ' \ U) / polymerZ incompat w Λ'))
          linarith
        have hupper_w :
            w γ * (polymerZ incompat w (Λ' \ U) / polymerZ incompat w Λ') ≤
              kpWeight w a γ * Real.exp (-kpWeight w a γ) := by
          have := le_abs_self (w γ * (polymerZ incompat w (Λ' \ U) / polymerZ incompat w Λ'))
          linarith
        -- Lower bound: `exp(-b γ) ≤ 1 - b γ * exp(-b γ) ≤ Z(Λ) / Z(Λ')`
        have hlo :
            Real.exp (-kpWeight w a γ) ≤ polymerZ incompat w Λ / polymerZ incompat w Λ' := by
          rw [hratio_eq]
          linarith [exp_neg_le_one_sub_mul_exp_neg (kpWeight w a γ)]
        -- Upper bound: `Z(Λ) / Z(Λ') ≤ 1 + b γ * exp(-b γ) ≤ exp(b γ)`
        have hhi :
            polymerZ incompat w Λ / polymerZ incompat w Λ' ≤ Real.exp (kpWeight w a γ) := by
          rw [hratio_eq]
          linarith [one_add_mul_exp_neg_le_exp (kpWeight_nonneg w a γ)]
        -- Deduce strict positivity `0 < Z(Λ)`
        have hZ_pos : 0 < polymerZ incompat w Λ := by
          have hdiv_pos : 0 < polymerZ incompat w Λ / polymerZ incompat w Λ' :=
            lt_of_lt_of_le (Real.exp_pos _) hlo
          exact (div_pos_iff_of_pos_right hZ'_pos).mp hdiv_pos
        -- Deduce deletion ratio `Z(Λ') / Z(Λ) ≤ exp(b γ)`
        have hdel :
            polymerZ incompat w Λ' / polymerZ incompat w Λ ≤ Real.exp (kpWeight w a γ) := by
          rw [div_le_iff₀ hZ_pos]
          have hlo' : Real.exp (-kpWeight w a γ) * polymerZ incompat w Λ' ≤ polymerZ incompat w Λ :=
            (le_div_iff₀ hZ'_pos).mp hlo
          have hmul := mul_le_mul_of_nonneg_left hlo' (Real.exp_pos (kpWeight w a γ)).le
          have hcancel :
              Real.exp (kpWeight w a γ) * (Real.exp (-kpWeight w a γ) * polymerZ incompat w Λ') =
                polymerZ incompat w Λ' := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
          rw [hcancel] at hmul
          linarith
        exact ⟨hZ_pos, hlo, hhi, hdel⟩
      obtain ⟨γ₀, hγ₀⟩ := hne
      exact ⟨(hratios γ₀ hγ₀).1, fun γ hγ => (hratios γ hγ).2⟩
    · -- Empty case: `Z(∅) = 1 > 0`
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine ⟨?_, fun γ hγ => absurd hγ (Finset.notMem_empty γ)⟩
      rw [polymerZ_empty]
      norm_num

/-- **Strict Positivity / Zero-Freeness of the Polymer Partition Function:**
    Under the Kotecký–Preiss condition, `0 < polymerZ incompat w Λ`. -/
theorem kp_partition_pos {incompat : P → P → Prop} [DecidableRel incompat]
    (h_refl : ∀ γ, incompat γ γ)
    (h_symm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {w a : P → ℝ} {Λ : Finset P}
    (hkp : KPCondition incompat w a Λ) :
    0 < polymerZ incompat w Λ :=
  (kp_inductive_ratio_bound h_refl h_symm Λ hkp).1

/-- **Subset Deletion Ratio Bound:**
    Under the Kotecký–Preiss condition on `Λ`, for EVERY subset `S ⊆ Λ`:
    `Z(Λ \ S) / Z(Λ) ≤ exp (∑ γ ∈ S, |w γ| * exp (a γ))`. -/
theorem kp_subset_deletion_ratio_bound {incompat : P → P → Prop} [DecidableRel incompat]
    (h_refl : ∀ γ, incompat γ γ)
    (h_symm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {w a : P → ℝ} {Λ S : Finset P}
    (hkp : KPCondition incompat w a Λ) (hS : S ⊆ Λ) :
    polymerZ incompat w (Λ \ S) / polymerZ incompat w Λ ≤
      Real.exp (∑ γ ∈ S, kpWeight w a γ) :=
  polymerZ_sdiff_ratio_le_exp_sum
    (fun Λ₁ hΛ₁ => (kp_inductive_ratio_bound h_refl h_symm Λ₁ (hkp.subset hΛ₁)).1)
    (fun Λ₁ hΛ₁ γ hγ => ((kp_inductive_ratio_bound h_refl h_symm Λ₁ (hkp.subset hΛ₁)).2 γ hγ).2.2)
    S hS

/-- **Incompatible-Neighborhood Deletion Ratio Bound:**
    Under the Kotecký–Preiss condition on `Λ`, for every `γ ∈ Λ`:
    `Z(Λ \ N_Λ(γ)) / Z(Λ) ≤ exp (a γ)`. -/
theorem kp_nbhd_deletion_ratio_bound {incompat : P → P → Prop} [DecidableRel incompat]
    (h_refl : ∀ γ, incompat γ γ)
    (h_symm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {w a : P → ℝ} {Λ : Finset P}
    (hkp : KPCondition incompat w a Λ) {γ : P} (hγ : γ ∈ Λ) :
    polymerZ incompat w (Λ \ incompatNbhd incompat Λ γ) / polymerZ incompat w Λ ≤
      Real.exp (a γ) := by
  have hsub : incompatNbhd incompat Λ γ ⊆ Λ := Finset.filter_subset _ _
  calc
    polymerZ incompat w (Λ \ incompatNbhd incompat Λ γ) / polymerZ incompat w Λ
        ≤ Real.exp (∑ γ' ∈ incompatNbhd incompat Λ γ, kpWeight w a γ') :=
          kp_subset_deletion_ratio_bound h_refl h_symm hkp hsub
    _ ≤ Real.exp (a γ) := Real.exp_le_exp.mpr (hkp γ hγ)

/-- **Pinned 1-Polymer Expectation Bound:**
    Under the Kotecký–Preiss condition on `Λ`, for every `γ ∈ Λ`:
    `|w γ * Z(Λ \ N_Λ(γ)) / Z(Λ)| ≤ |w γ| * exp (a γ)`. -/
theorem kp_pinned_polymer_bound {incompat : P → P → Prop} [DecidableRel incompat]
    (h_refl : ∀ γ, incompat γ γ)
    (h_symm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {w a : P → ℝ} {Λ : Finset P}
    (hkp : KPCondition incompat w a Λ) {γ : P} (hγ : γ ∈ Λ) :
    |w γ * polymerZ incompat w (Λ \ incompatNbhd incompat Λ γ) / polymerZ incompat w Λ| ≤
      kpWeight w a γ := by
  have hZ_pos : 0 < polymerZ incompat w Λ := kp_partition_pos h_refl h_symm hkp
  have hZ_sdiff_pos : 0 < polymerZ incompat w (Λ \ incompatNbhd incompat Λ γ) :=
    kp_partition_pos h_refl h_symm (hkp.subset Finset.sdiff_subset)
  rw [mul_div_assoc, abs_mul, abs_of_pos (div_pos hZ_sdiff_pos hZ_pos)]
  exact mul_le_mul_of_nonneg_left (kp_nbhd_deletion_ratio_bound h_refl h_symm hkp hγ) (abs_nonneg _)

/-- **Logarithmic Partition Function (Free Energy) Bound:**
    Under the Kotecký–Preiss condition on `Λ`:
    `|Real.log (polymerZ incompat w Λ)| ≤ ∑ γ ∈ Λ, |w γ| * exp (a γ)`. -/
theorem kp_abs_log_partition_bound {incompat : P → P → Prop} [DecidableRel incompat]
    (h_refl : ∀ γ, incompat γ γ)
    (h_symm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {w a : P → ℝ} :
    ∀ (Λ : Finset P), KPCondition incompat w a Λ →
      |Real.log (polymerZ incompat w Λ)| ≤ ∑ γ ∈ Λ, kpWeight w a γ := by
  intro Λ
  induction Λ using Finset.induction_on with
  | empty =>
    intro _
    simp [polymerZ_empty]
  | @insert γ Λ hγ ih =>
    intro hkp
    have hsub : Λ ⊆ insert γ Λ := Finset.subset_insert γ Λ
    have hkp_Λ : KPCondition incompat w a Λ := hkp.subset hsub
    have hres := kp_inductive_ratio_bound h_refl h_symm (insert γ Λ) hkp
    have hZ_ins_pos : 0 < polymerZ incompat w (insert γ Λ) := hres.1
    have hZ_Λ_pos : 0 < polymerZ incompat w Λ := kp_partition_pos h_refl h_symm hkp_Λ
    have hγ_res := hres.2 γ (Finset.mem_insert_self γ Λ)
    rw [Finset.erase_insert hγ] at hγ_res
    have hlog_div :
        Real.log (polymerZ incompat w (insert γ Λ)) - Real.log (polymerZ incompat w Λ) =
          Real.log (polymerZ incompat w (insert γ Λ) / polymerZ incompat w Λ) :=
      (Real.log_div hZ_ins_pos.ne' hZ_Λ_pos.ne').symm
    have hlog_lo :
        -kpWeight w a γ ≤
          Real.log (polymerZ incompat w (insert γ Λ) / polymerZ incompat w Λ) := by
      have := Real.log_le_log (Real.exp_pos _) hγ_res.1
      rwa [Real.log_exp] at this
    have hlog_hi :
        Real.log (polymerZ incompat w (insert γ Λ) / polymerZ incompat w Λ) ≤
          kpWeight w a γ := by
      have := Real.log_le_log (div_pos hZ_ins_pos hZ_Λ_pos) hγ_res.2.1
      rwa [Real.log_exp] at this
    have hstep_abs :
        |Real.log (polymerZ incompat w (insert γ Λ)) - Real.log (polymerZ incompat w Λ)| ≤
          kpWeight w a γ := by
      rw [hlog_div, abs_le]
      exact ⟨hlog_lo, hlog_hi⟩
    have htri :
        |Real.log (polymerZ incompat w (insert γ Λ))| ≤
          |Real.log (polymerZ incompat w (insert γ Λ)) - Real.log (polymerZ incompat w Λ)| +
            |Real.log (polymerZ incompat w Λ)| := by
      have hsplit :
          Real.log (polymerZ incompat w (insert γ Λ)) =
            (Real.log (polymerZ incompat w (insert γ Λ)) - Real.log (polymerZ incompat w Λ)) +
              Real.log (polymerZ incompat w Λ) := by ring
      calc
        |Real.log (polymerZ incompat w (insert γ Λ))|
            = |(Real.log (polymerZ incompat w (insert γ Λ)) - Real.log (polymerZ incompat w Λ)) +
                Real.log (polymerZ incompat w Λ)| := by rw [← hsplit]
        _ ≤ _ := abs_add_le _ _
    rw [Finset.sum_insert hγ]
    linarith [ih hkp_Λ]

end PolymerSystem

-- ============================================================================
-- Section 2: 4D Hypercubic Lattice Plaquette Geometry (`ℤ^4`)
-- ============================================================================

section Lattice4D

/-- A lattice site in the 4D hypercubic lattice `ℤ^4`. -/
abbrev Site4D := Fin 4 → ℤ

/-- Forward unit step `+e_μ` on `ℤ^4`. -/
def step4D (x : Site4D) (μ : Fin 4) : Site4D :=
  Function.update x μ (x μ + 1)

/-- Backward unit step `-e_μ` on `ℤ^4`. -/
def back4D (x : Site4D) (μ : Fin 4) : Site4D :=
  Function.update x μ (x μ - 1)

@[simp] lemma step4D_apply_same (x : Site4D) (μ : Fin 4) :
    step4D x μ μ = x μ + 1 := by
  simp [step4D]

lemma step4D_apply_ne (x : Site4D) {μ ν : Fin 4} (h : ν ≠ μ) :
    step4D x μ ν = x ν := by
  simp [step4D, h]

@[simp] lemma back4D_apply_same (x : Site4D) (μ : Fin 4) :
    back4D x μ μ = x μ - 1 := by
  simp [back4D]

lemma back4D_apply_ne (x : Site4D) {μ ν : Fin 4} (h : ν ≠ μ) :
    back4D x μ ν = x ν := by
  simp [back4D, h]

@[simp] lemma step4D_back4D (x : Site4D) (μ : Fin 4) :
    step4D (back4D x μ) μ = x := by
  funext ν
  by_cases h : ν = μ
  · subst h; simp [step4D, back4D]
  · simp [step4D, back4D, h]

@[simp] lemma back4D_step4D (x : Site4D) (μ : Fin 4) :
    back4D (step4D x μ) μ = x := by
  funext ν
  by_cases h : ν = μ
  · subst h; simp [step4D, back4D]
  · simp [step4D, back4D, h]

lemma step4D_ne_self (x : Site4D) (μ : Fin 4) : step4D x μ ≠ x := by
  intro h
  have := congrFun h μ
  simp at this

lemma back4D_ne_self (x : Site4D) (μ : Fin 4) : back4D x μ ≠ x := by
  intro h
  have := congrFun h μ
  simp at this

lemma step4D_inj (μ : Fin 4) {x y : Site4D} (h : step4D x μ = step4D y μ) : x = y := by
  have := congrArg (fun z => back4D z μ) h
  simpa using this

lemma back4D_inj (μ : Fin 4) {x y : Site4D} (h : back4D x μ = back4D y μ) : x = y := by
  have := congrArg (fun z => step4D z μ) h
  simpa using this

lemma step4D_ne_step4D_of_ne (x : Site4D) {μ ν : Fin 4} (h : μ ≠ ν) :
    step4D x μ ≠ step4D x ν := by
  intro heq
  have := congrFun heq μ
  rw [step4D_apply_same, step4D_apply_ne x h] at this
  omega

lemma step4D_ne_back4D (x : Site4D) (μ ν : Fin 4) :
    step4D x μ ≠ back4D x ν := by
  intro heq
  have := congrFun heq μ
  by_cases h : μ = ν
  · subst h
    rw [step4D_apply_same, back4D_apply_same] at this
    omega
  · rw [step4D_apply_same, back4D_apply_ne x h] at this
    omega

/-- An unoriented link `{x, x + e_μ}` in `ℤ^4`, represented by its base site `x` and
    direction `μ : Fin 4`. -/
@[ext]
structure Link4D where
  base : Site4D
  dir : Fin 4
  deriving DecidableEq

/-- A coordinate 2-plane `(μ, ν)` in `ℤ^4` with `μ < ν`. -/
abbrev Plane4D := { p : Fin 4 × Fin 4 // p.1 < p.2 }

/-- Construct the canonical ordered `Plane4D` spanned by two distinct directions `μ ≠ ν`. -/
def mkPlane4D {μ ν : Fin 4} (h : μ ≠ ν) : Plane4D :=
  if hlt : μ < ν then ⟨(μ, ν), hlt⟩
  else ⟨(ν, μ), lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩

lemma mkPlane4D_symm {μ ν : Fin 4} (h : μ ≠ ν) :
    mkPlane4D h = mkPlane4D h.symm := by
  unfold mkPlane4D
  by_cases h1 : μ < ν <;> by_cases h2 : ν < μ
  · exact absurd (lt_trans h1 h2) (lt_irrefl _)
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (le_antisymm (not_lt.mp h2) (not_lt.mp h1)) h

lemma mkPlane4D_inj_right {μ ν₁ ν₂ : Fin 4} (h₁ : μ ≠ ν₁) (h₂ : μ ≠ ν₂)
    (heq : mkPlane4D h₁ = mkPlane4D h₂) : ν₁ = ν₂ := by
  unfold mkPlane4D at heq
  by_cases hlt1 : μ < ν₁ <;> by_cases hlt2 : μ < ν₂
  · simp only [dif_pos hlt1, dif_pos hlt2] at heq
    exact congrArg (fun p => p.1.2) heq
  · simp only [dif_pos hlt1, dif_neg hlt2] at heq
    have : μ = ν₂ := congrArg (fun p => p.1.1) heq
    exact absurd this h₂
  · simp only [dif_neg hlt1, dif_pos hlt2] at heq
    have : μ = ν₂ := congrArg (fun p => p.1.2) heq
    exact absurd this h₂
  · simp only [dif_neg hlt1, dif_neg hlt2] at heq
    exact congrArg (fun p => p.1.1) heq

/-- An elementary plaquette in `ℤ^4`, anchored at `base` in coordinate plane `plane`. -/
@[ext]
structure Plaquette4D where
  base : Site4D
  plane : Plane4D
  deriving DecidableEq

/-- The 4 boundary links of a plaquette `p = ⟨x, (μ, ν)⟩`. -/
def plaquetteBoundary (p : Plaquette4D) : Finset Link4D :=
  let x := p.base
  let μ := p.plane.1.1
  let ν := p.plane.1.2
  { ⟨x, μ⟩, ⟨step4D x ν, μ⟩, ⟨x, ν⟩, ⟨step4D x μ, ν⟩ }

/-- Every 4D plaquette has exactly **4** distinct boundary links. -/
theorem plaquette_boundary_card_eq_four (p : Plaquette4D) :
    (plaquetteBoundary p).card = 4 := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩
  have hne : μ ≠ ν := ne_of_lt hlt
  unfold plaquetteBoundary
  dsimp only
  have h12 : (⟨x, μ⟩ : Link4D) ≠ ⟨step4D x ν, μ⟩ := by
    intro h; exact step4D_ne_self x ν (congrArg Link4D.base h).symm
  have h13 : (⟨x, μ⟩ : Link4D) ≠ ⟨x, ν⟩ := by
    intro h; exact hne (congrArg Link4D.dir h)
  have h14 : (⟨x, μ⟩ : Link4D) ≠ ⟨step4D x μ, ν⟩ := by
    intro h; exact hne (congrArg Link4D.dir h)
  have h23 : (⟨step4D x ν, μ⟩ : Link4D) ≠ ⟨x, ν⟩ := by
    intro h; exact hne (congrArg Link4D.dir h)
  have h24 : (⟨step4D x ν, μ⟩ : Link4D) ≠ ⟨step4D x μ, ν⟩ := by
    intro h; exact hne (congrArg Link4D.dir h)
  have h34 : (⟨x, ν⟩ : Link4D) ≠ ⟨step4D x μ, ν⟩ := by
    intro h; exact step4D_ne_self x μ (congrArg Link4D.base h).symm
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h34]
  · simp [h23, h24]
  · simp [h12, h13, h14]

/-- The coboundary (star) of a link `ℓ = ⟨x, μ⟩`: the 6 plaquettes in `ℤ^4` containing `ℓ`,
    indexed by the 3 orthogonal directions `ν ≠ μ` and sign `b ∈ {false, true}`. -/
def linkStar (ℓ : Link4D) : Finset Plaquette4D :=
  ((Finset.univ.erase ℓ.dir).attach ×ˢ ({false, true} : Finset Bool)).image
    (fun ⟨⟨ν, hν⟩, neg⟩ =>
      let hne : ℓ.dir ≠ ν := (Finset.mem_erase.mp hν).1.symm
      ⟨if neg then back4D ℓ.base ν else ℓ.base, mkPlane4D hne⟩)

/-- Exact characterization: `p ∈ linkStar ℓ ↔ ℓ ∈ plaquetteBoundary p`. -/
theorem mem_linkStar_iff (ℓ : Link4D) (p : Plaquette4D) :
    p ∈ linkStar ℓ ↔ ℓ ∈ plaquetteBoundary p := by
  rcases ℓ with ⟨x, μ⟩
  rcases p with ⟨y, ⟨⟨α, β⟩, hαβ⟩⟩
  constructor
  · intro hp
    simp only [linkStar, Finset.mem_image, Finset.mem_product, Finset.mem_attach,
      Finset.mem_insert, Finset.mem_singleton, true_and, Prod.exists, Subtype.exists] at hp
    rcases hp with ⟨ν, hν, neg, _, heq⟩
    have hne : μ ≠ ν := (Finset.mem_erase.mp hν).1.symm
    have hbase : (if neg then back4D x ν else x) = y := congrArg Plaquette4D.base heq
    have hplane : mkPlane4D hne = ⟨(α, β), hαβ⟩ := congrArg Plaquette4D.plane heq
    unfold mkPlane4D at hplane
    unfold plaquetteBoundary
    simp only [Finset.mem_insert, Finset.mem_singleton]
    split_ifs at hplane with hlt
    · have hα : α = μ := (congrArg (fun q => q.1.1) hplane).symm
      have hβ : β = ν := (congrArg (fun q => q.1.2) hplane).symm
      subst hα; subst hβ
      cases neg
      · left; exact Link4D.ext hbase rfl
      · right; left; exact Link4D.ext (by rw [← hbase]; simp) rfl
    · have hα : α = ν := (congrArg (fun q => q.1.1) hplane).symm
      have hβ : β = μ := (congrArg (fun q => q.1.2) hplane).symm
      subst hα; subst hβ
      cases neg
      · right; right; left; exact Link4D.ext hbase rfl
      · right; right; right; exact Link4D.ext (by rw [← hbase]; simp) rfl
  · intro hmem
    unfold plaquetteBoundary at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    simp only [linkStar, Finset.mem_image, Finset.mem_product, Finset.mem_attach,
      Finset.mem_insert, Finset.mem_singleton, true_and, Prod.exists, Subtype.exists]
    rcases hmem with h1 | h2 | h3 | h4
    · have hx : x = y := congrArg Link4D.base h1
      have hμ : μ = α := congrArg Link4D.dir h1
      subst hx; subst hμ
      refine ⟨β, Finset.mem_erase.mpr ⟨(ne_of_lt hαβ).symm, Finset.mem_univ _⟩, false, Or.inl rfl, ?_⟩
      apply Plaquette4D.ext
      · rfl
      · simp [mkPlane4D, hαβ]
    · have hx : x = step4D y β := congrArg Link4D.base h2
      have hμ : μ = α := congrArg Link4D.dir h2
      subst hx; subst hμ
      refine ⟨β, Finset.mem_erase.mpr ⟨(ne_of_lt hαβ).symm, Finset.mem_univ _⟩, true, Or.inr rfl, ?_⟩
      apply Plaquette4D.ext
      · simp
      · simp [mkPlane4D, hαβ]
    · have hx : x = y := congrArg Link4D.base h3
      have hμ : μ = β := congrArg Link4D.dir h3
      subst hx; subst hμ
      refine ⟨α, Finset.mem_erase.mpr ⟨ne_of_lt hαβ, Finset.mem_univ _⟩, false, Or.inl rfl, ?_⟩
      apply Plaquette4D.ext
      · rfl
      · simp [mkPlane4D, not_lt.mpr hαβ.le]
    · have hx : x = step4D y α := congrArg Link4D.base h4
      have hμ : μ = β := congrArg Link4D.dir h4
      subst hx; subst hμ
      refine ⟨α, Finset.mem_erase.mpr ⟨ne_of_lt hαβ, Finset.mem_univ _⟩, true, Or.inr rfl, ?_⟩
      apply Plaquette4D.ext
      · simp
      · simp [mkPlane4D, not_lt.mpr hαβ.le]

/-- **4D Link–Plaquette Incidence (`6` plaquettes per link):**
    Every link in `ℤ^4` belongs to exactly `6` plaquettes. -/
theorem link_plaquette_degree_eq_six (ℓ : Link4D) :
    (linkStar ℓ).card = 6 := by
  unfold linkStar
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_attach, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    decide
  · intro a _ b _ hab
    rcases a with ⟨⟨ν₁, hν₁⟩, neg₁⟩
    rcases b with ⟨⟨ν₂, hν₂⟩, neg₂⟩
    have hplane := congrArg Plaquette4D.plane hab
    have hνeq : ν₁ = ν₂ :=
      mkPlane4D_inj_right (Finset.mem_erase.mp hν₁).1.symm (Finset.mem_erase.mp hν₂).1.symm hplane
    subst hνeq
    have hbase := congrArg Plaquette4D.base hab
    have hnegeq : neg₁ = neg₂ := by
      cases neg₁ <;> cases neg₂
      · rfl
      · exact absurd hbase.symm (back4D_ne_self ℓ.base ν₁)
      · exact absurd hbase (back4D_ne_self ℓ.base ν₁)
      · rfl
    subst hnegeq
    rfl

/-- Any two distinct boundary links of a plaquette `p` uniquely recover `p.base`
    coordinatewise as `min (ℓ₁.base i) (ℓ₂.base i)`. -/
lemma plaquette_base_eq_min {p : Plaquette4D} {ℓ₁ ℓ₂ : Link4D}
    (h1 : ℓ₁ ∈ plaquetteBoundary p) (h2 : ℓ₂ ∈ plaquetteBoundary p) (h12 : ℓ₁ ≠ ℓ₂) :
    ∀ i : Fin 4, p.base i = min (ℓ₁.base i) (ℓ₂.base i) := by
  intro i
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
  have hne : μ ≠ ν := ne_of_lt hμν
  unfold plaquetteBoundary at h1 h2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl <;>
  rcases h2 with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl h12
    | (by_cases hμ : i = μ <;> by_cases hν : i = ν <;>
        simp [step4D, hμ, hν, hne, hne.symm])

/-- Two distinct plaquettes in `ℤ^4` share at most one boundary link. -/
theorem plaquette_share_at_most_one_link {p q : Plaquette4D} {ℓ₁ ℓ₂ : Link4D}
    (h1p : ℓ₁ ∈ plaquetteBoundary p) (h1q : ℓ₁ ∈ plaquetteBoundary q)
    (h2p : ℓ₂ ∈ plaquetteBoundary p) (h2q : ℓ₂ ∈ plaquetteBoundary q)
    (h12 : ℓ₁ ≠ ℓ₂) : p = q := by
  have hbase : p.base = q.base := by
    funext i
    rw [plaquette_base_eq_min h1p h2p h12 i, plaquette_base_eq_min h1q h2q h12 i]
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
  rcases q with ⟨y, ⟨⟨α, β⟩, hαβ⟩⟩
  dsimp only at hbase
  subst hbase
  have hplane : (⟨(μ, ν), hμν⟩ : Plane4D) = ⟨(α, β), hαβ⟩ := by
    by_cases hdir : ℓ₁.dir = ℓ₂.dir
    · -- Parallel links: `ℓ₁, ℓ₂` share direction `d`; their non-base endpoint determines the
      -- orthogonal direction uniquely.
      have horth : ∀ (π : Plane4D),
          ℓ₁ ∈ plaquetteBoundary ⟨x, π⟩ → ℓ₂ ∈ plaquetteBoundary ⟨x, π⟩ →
          ∃ k : Fin 4, ∃ hdk : ℓ₁.dir ≠ k,
            π = mkPlane4D hdk ∧
            (ℓ₁.base = step4D x k ∨ ℓ₂.base = step4D x k) := by
        intro ⟨⟨a, b⟩, hab⟩ ha1 ha2
        have hab_ne : a ≠ b := ne_of_lt hab
        unfold plaquetteBoundary at ha1 ha2
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 ha2
        rcases ha1 with h1 | h1 | h1 | h1 <;> rcases ha2 with h2 | h2 | h2 | h2
        all_goals first
          | exact absurd (h1.trans h2.symm) h12
          | (exfalso; have := (congrArg Link4D.dir h1).symm.trans (hdir.trans (congrArg Link4D.dir h2));
             exact hab_ne this)
          | (exfalso; have := (congrArg Link4D.dir h1).symm.trans (hdir.trans (congrArg Link4D.dir h2));
             exact hab_ne this.symm)
          | (have hd : ℓ₁.dir = a := congrArg Link4D.dir h1;
             refine ⟨b, hd.symm ▸ hab_ne, ?_, ?_⟩
             · subst hd; simp [mkPlane4D, hab]
             · first | exact Or.inl (congrArg Link4D.base h1) | exact Or.inr (congrArg Link4D.base h2))
          | (have hd : ℓ₁.dir = b := congrArg Link4D.dir h1;
             refine ⟨a, hd.symm ▸ hab_ne.symm, ?_, ?_⟩
             · subst hd; simp [mkPlane4D, not_lt.mpr hab.le]
             · first | exact Or.inl (congrArg Link4D.base h1) | exact Or.inr (congrArg Link4D.base h2))
      obtain ⟨kp, hdkp, hp_eq, hp_step⟩ := horth ⟨(μ, ν), hμν⟩ h1p h2p
      obtain ⟨kq, hdkq, hq_eq, hq_step⟩ := horth ⟨(α, β), hαβ⟩ h1q h2q
      have hkpq : kp = kq := by
        by_contra hne
        -- In all cases where `ℓ₁.base` or `ℓ₂.base` equals `step4D x kp` and `step4D x kq`,
        -- notice one of `ℓ₁.base, ℓ₂.base` must be `x` (since `min = x` and `ℓ₁ ≠ ℓ₂` with same dir).
        have h1_or_2_eq_x : ℓ₁.base = x ∨ ℓ₂.base = x := by
          unfold plaquetteBoundary at h1p h2p
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1p h2p
          rcases h1p with h1 | h1 | h1 | h1 <;> rcases h2p with h2 | h2 | h2 | h2
          all_goals first
            | exact Or.inl (congrArg Link4D.base h1)
            | exact Or.inr (congrArg Link4D.base h2)
            | exact absurd (h1.trans h2.symm) h12
            | (exfalso; have := (congrArg Link4D.dir h1).symm.trans (hdir.trans (congrArg Link4D.dir h2));
               exact (ne_of_lt hμν) this)
            | (exfalso; have := (congrArg Link4D.dir h1).symm.trans (hdir.trans (congrArg Link4D.dir h2));
               exact (ne_of_lt hμν) this.symm)
        rcases h1_or_2_eq_x with hx1 | hx2
        · rcases hp_step with h | h
          · exact step4D_ne_self x kp (h.symm.trans hx1)
          · rcases hq_step with h' | h'
            · exact step4D_ne_self x kq (h'.symm.trans hx1)
            · exact step4D_ne_step4D_of_ne x hne (h.symm.trans h')
        · rcases hp_step with h | h
          · rcases hq_step with h' | h'
            · exact step4D_ne_step4D_of_ne x hne (h.symm.trans h')
            · exact step4D_ne_self x kq (h'.symm.trans hx2)
          · exact step4D_ne_self x kp (h.symm.trans hx2)
      subst hkpq
      exact hp_eq.trans hq_eq.symm
    · -- Perpendicular links: the two distinct directions `ℓ₁.dir ≠ ℓ₂.dir` uniquely determine the plane.
      have hperp : ∀ (π : Plane4D),
          ℓ₁ ∈ plaquetteBoundary ⟨x, π⟩ → ℓ₂ ∈ plaquetteBoundary ⟨x, π⟩ →
          π = mkPlane4D hdir := by
        intro ⟨⟨a, b⟩, hab⟩ ha1 ha2
        unfold plaquetteBoundary at ha1 ha2
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 ha2
        have h1d : ℓ₁.dir = a ∨ ℓ₁.dir = b := by
          rcases ha1 with h | h | h | h
          · exact Or.inl (congrArg Link4D.dir h)
          · exact Or.inl (congrArg Link4D.dir h)
          · exact Or.inr (congrArg Link4D.dir h)
          · exact Or.inr (congrArg Link4D.dir h)
        have h2d : ℓ₂.dir = a ∨ ℓ₂.dir = b := by
          rcases ha2 with h | h | h | h
          · exact Or.inl (congrArg Link4D.dir h)
          · exact Or.inl (congrArg Link4D.dir h)
          · exact Or.inr (congrArg Link4D.dir h)
          · exact Or.inr (congrArg Link4D.dir h)
        rcases h1d with h1 | h1 <;> rcases h2d with h2 | h2
        · exact absurd (h1.trans h2.symm) hdir
        · unfold mkPlane4D
          rw [dif_pos (h1.symm ▸ h2.symm ▸ hab)]
          exact Subtype.ext (Prod.ext h1.symm h2.symm)
        · unfold mkPlane4D
          rw [dif_neg (not_lt.mpr (h1.symm ▸ h2.symm ▸ hab.le))]
          exact Subtype.ext (Prod.ext h2.symm h1.symm)
        · exact absurd (h1.trans h2.symm) hdir
      exact (hperp ⟨(μ, ν), hμν⟩ h1p h2p).trans (hperp ⟨(α, β), hαβ⟩ h1q h2q).symm
  exact Plaquette4D.ext rfl hplane

/-- The set of plaquettes `q ≠ p` sharing at least one boundary link with `p`. -/
def plaquetteNeighbors (p : Plaquette4D) : Finset Plaquette4D :=
  (plaquetteBoundary p).biUnion (fun ℓ => (linkStar ℓ).erase p)

lemma mem_plaquetteNeighbors_iff (p q : Plaquette4D) :
    q ∈ plaquetteNeighbors p ↔
      q ≠ p ∧ ∃ ℓ : Link4D, ℓ ∈ plaquetteBoundary p ∧ ℓ ∈ plaquetteBoundary q := by
  unfold plaquetteNeighbors
  simp only [Finset.mem_biUnion, Finset.mem_erase, mem_linkStar_iff]
  constructor
  · rintro ⟨ℓ, hℓp, hne, hℓq⟩
    exact ⟨hne, ℓ, hℓp, hℓq⟩
  · rintro ⟨hne, ℓ, hℓp, hℓq⟩
    exact ⟨ℓ, hℓp, hne, hℓq⟩

/-- **4D Plaquette Neighbor Count (`20` neighbors per plaquette):**
    Every plaquette in `ℤ^4` shares a boundary link with exactly `20` distinct
    other plaquettes (`4` boundary links × `5` other plaquettes per link, pairwise disjoint). -/
theorem plaquette_neighbor_count_eq_twenty (p : Plaquette4D) :
    (plaquetteNeighbors p).card = 20 := by
  unfold plaquetteNeighbors
  rw [Finset.card_biUnion]
  · have hconst : ∀ ℓ ∈ plaquetteBoundary p, ((linkStar ℓ).erase p).card = 5 := by
      intro ℓ hℓ
      have hp_mem : p ∈ linkStar ℓ := (mem_linkStar_iff ℓ p).mpr hℓ
      rw [Finset.card_erase_of_mem hp_mem, link_plaquette_degree_eq_six]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, plaquette_boundary_card_eq_four]
    rfl
  · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [Finset.mem_erase, mem_linkStar_iff] at hq1 hq2
    exact hq1.1 (plaquette_share_at_most_one_link hℓ₁ hq1.2 hℓ₂ hq2.2 hne).symm

-- ============================================================================
-- Section 3: Minimal Closed `ℤ₂` Surface Area in 4D (`A ≥ 6`, Sharp on 3-Cube)
-- ============================================================================

/-- A finite set `S` of 4D plaquettes is a `ℤ₂`-closed surface if every link in `ℤ^4`
    lies in an even number of plaquettes of `S`. -/
def IsClosedSurface4D (S : Finset Plaquette4D) : Prop :=
  ∀ ℓ : Link4D, Even (S.filter (fun p => ℓ ∈ plaquetteBoundary p)).card

/-- Parity of the sum of `ν`-coordinates of `μ`-links in a single plaquette's boundary:
    - Equals `2 * p.base ν + 1` (odd) if `p.plane = (μ, ν)`,
    - Even otherwise. -/
lemma plaquette_dir_coord_sum (p : Plaquette4D) (π : Plane4D) :
    let μ := π.1.1
    let ν := π.1.2
    let f := ∑ ℓ ∈ (plaquetteBoundary p).filter (fun ℓ => ℓ.dir = μ), ℓ.base ν
    (p.plane = π → f = 2 * p.base ν + 1) ∧
    (p.plane ≠ π → Even f) := by
  rcases p with ⟨x, ⟨⟨α, β⟩, hαβ⟩⟩
  rcases π with ⟨⟨μ, ν⟩, hμν⟩
  dsimp only
  have hαne : α ≠ β := ne_of_lt hαβ
  have hμne : μ ≠ ν := ne_of_lt hμν
  -- Compute the filtered boundary links by cases on `α = μ` and `β = μ`
  have hfilt_eq :
      (plaquetteBoundary ⟨x, ⟨(α, β), hαβ⟩⟩).filter (fun ℓ => ℓ.dir = μ) =
        if α = μ then {⟨x, α⟩, ⟨step4D x β, α⟩}
        else if β = μ then {⟨x, β⟩, ⟨step4D x α, β⟩}
        else ∅ := by
    ext ℓ
    unfold plaquetteBoundary
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    split_ifs with h1 h2
    · subst h1
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hdir⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hdir hαne.symm
        · exact absurd hdir hαne.symm
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, rfl⟩
        · exact ⟨Or.inr (Or.inl rfl), rfl⟩
    · subst h2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hdir⟩
        · exact absurd hdir h1
        · exact absurd hdir h1
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), rfl⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl | rfl | rfl) hdir
      · exact h1 hdir
      · exact h1 hdir
      · exact h2 hdir
      · exact h2 hdir
  rw [hfilt_eq]
  constructor
  · intro heq
    have hα : α = μ := congrArg (fun q => q.1.1) heq
    have hβ : β = ν := congrArg (fun q => q.1.2) heq
    subst hα; subst hβ
    rw [if_pos rfl]
    have hpair : (⟨x, α⟩ : Link4D) ≠ ⟨step4D x β, α⟩ := by
      intro h; exact step4D_ne_self x β (congrArg Link4D.base h).symm
    rw [Finset.sum_pair hpair]
    simp only [step4D_apply_same]
    ring
  · intro hne
    split_ifs with h1 h2
    · subst h1
      have hβν : β ≠ ν := by
        intro hβ; subst hβ; exact hne rfl
      have hpair : (⟨x, α⟩ : Link4D) ≠ ⟨step4D x β, α⟩ := by
        intro h; exact step4D_ne_self x β (congrArg Link4D.base h).symm
      rw [Finset.sum_pair hpair]
      simp only [step4D_apply_ne x hβν.symm]
      exact ⟨x ν, by ring⟩
    · subst h2
      have hαν : α ≠ ν := ne_of_lt (lt_trans hαβ hμν)
      have hpair : (⟨x, β⟩ : Link4D) ≠ ⟨step4D x α, β⟩ := by
        intro h; exact step4D_ne_self x α (congrArg Link4D.base h).symm
      rw [Finset.sum_pair hpair]
      simp only [step4D_apply_ne x hαν.symm]
      exact ⟨x ν, by ring⟩
    · simp

lemma even_sum_of_forall {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℤ}
    (h : ∀ x ∈ s, Even (f x)) : Even (∑ x ∈ s, f x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

/-- **Even Plane-Multiplicity Theorem for 4D Closed `ℤ₂`-Surfaces:**
    For every finite `ℤ₂`-closed surface `S` of 4D plaquettes and every coordinate plane `π`,
    the number of plaquettes in `S` parallel to `π` is EVEN. -/
theorem closed_surface_plane_card_even {S : Finset Plaquette4D}
    (hS : IsClosedSurface4D S) (π : Plane4D) :
    Even (S.filter (fun p => p.plane = π)).card := by
  set μ := π.1.1
  set ν := π.1.2
  set L := (S.biUnion plaquetteBoundary).filter (fun ℓ => ℓ.dir = μ)
  -- Double sum `M = ∑_{p ∈ S} ∑_{ℓ ∈ ∂p, dir ℓ = μ} ℓ.base ν`
  set M : ℤ := ∑ p ∈ S, ∑ ℓ ∈ (plaquetteBoundary p).filter (fun ℓ => ℓ.dir = μ), ℓ.base ν
  -- Way 1: Swap the order of summation to show `Even M` from `IsClosedSurface4D S`
  have hM_swap :
      M = ∑ ℓ ∈ L, ((S.filter (fun p => ℓ ∈ plaquetteBoundary p)).card : ℤ) * ℓ.base ν := by
    have hstep1 :
        M = ∑ p ∈ S, ∑ ℓ ∈ L, if ℓ ∈ plaquetteBoundary p then ℓ.base ν else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext ℓ
      simp only [L, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · intro ⟨hℓp, hdir⟩
        exact ⟨⟨⟨p, hp, hℓp⟩, hdir⟩, hℓp⟩
      · intro ⟨⟨_, hdir⟩, hℓp⟩
        exact ⟨hℓp, hdir⟩
    rw [hstep1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ℓ _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hM_even : Even M := by
    rw [hM_swap]
    refine even_sum_of_forall (fun ℓ _ => ?_)
    rcases hS ℓ with ⟨k, hk⟩
    refine ⟨(k : ℤ) * ℓ.base ν, ?_⟩
    rw [hk]
    push_cast
    ring
  -- Way 2: Split `M` into `p.plane = π` (each odd: `2 * p.base ν + 1`) and `p.plane ≠ π` (each even)
  have hM_split :
      M = (∑ p ∈ S.filter (fun p => p.plane = π), (2 * p.base ν + 1)) +
          (∑ p ∈ S.filter (fun p => p.plane ≠ π),
            ∑ ℓ ∈ (plaquetteBoundary p).filter (fun ℓ => ℓ.dir = μ), ℓ.base ν) := by
    dsimp only [M]
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p.plane = π)]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    exact (plaquette_dir_coord_sum p π).1 (Finset.mem_filter.mp hp).2
  have hrest_even :
      Even (∑ p ∈ S.filter (fun p => p.plane ≠ π),
        ∑ ℓ ∈ (plaquetteBoundary p).filter (fun ℓ => ℓ.dir = μ), ℓ.base ν) :=
    even_sum_of_forall (fun p hp => (plaquette_dir_coord_sum p π).2 (Finset.mem_filter.mp hp).2)
  have hπ_sum :
      (∑ p ∈ S.filter (fun p => p.plane = π), (2 * p.base ν + 1)) =
        2 * (∑ p ∈ S.filter (fun p => p.plane = π), p.base ν) +
          ((S.filter (fun p => p.plane = π)).card : ℤ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hπ_sum] at hM_split
  -- Combine parities in `ℤ` to conclude `Even card` in `ℕ`
  rcases hM_even with ⟨m, hm⟩
  rcases hrest_even with ⟨r, hr⟩
  set c := (S.filter (fun p => p.plane = π)).card
  set s := ∑ p ∈ S.filter (fun p => p.plane = π), p.base ν
  have hc_int : (c : ℤ) = 2 * (m - s - r) := by linarith
  refine ⟨(m - s - r).toNat, ?_⟩
  omega

/-- **Minimal 4D Closed-Surface Area Theorem (`A ≥ 6`):**
    Every nonempty finite `ℤ₂`-closed surface `S` of 4D plaquettes has at least `6` plaquettes. -/
theorem closed_surface_4d_card_ge_six {S : Finset Plaquette4D}
    (hne : S.Nonempty) (hS : IsClosedSurface4D S) :
    6 ≤ S.card := by
  obtain ⟨p₀, hp₀⟩ := hne
  set π₀ := p₀.plane
  set μ := π₀.1.1
  set ν := π₀.1.2
  have hμν : μ < ν := π₀.2
  set S₀ := S.filter (fun p => p.plane = π₀)
  have hS₀_ne : S₀.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, rfl⟩⟩
  -- Step 1: Take `p₁ ∈ S₀` maximizing `p.base ν`; its top `μ`-link forces a plane `π₁ ≠ π₀`
  -- containing `μ` (hence not containing `ν`).
  obtain ⟨p₁, hp₁_mem, hp₁_max⟩ := Finset.exists_max_image S₀ (fun p => p.base ν) hS₀_ne
  have hp₁_S : p₁ ∈ S := (Finset.mem_filter.mp hp₁_mem).1
  have hp₁_plane : p₁.plane = π₀ := (Finset.mem_filter.mp hp₁_mem).2
  set ℓ₁ : Link4D := ⟨step4D p₁.base ν, μ⟩
  have hℓ₁_p₁ : ℓ₁ ∈ plaquetteBoundary p₁ := by
    unfold plaquetteBoundary
    rw [hp₁_plane]
    simp [ℓ₁, μ, ν]
  have hq₁_exists : ∃ q₁ ∈ S, q₁ ≠ p₁ ∧ ℓ₁ ∈ plaquetteBoundary q₁ := by
    set F₁ := S.filter (fun p => ℓ₁ ∈ plaquetteBoundary p)
    have hp₁_F₁ : p₁ ∈ F₁ := Finset.mem_filter.mpr ⟨hp₁_S, hℓ₁_p₁⟩
    have hF₁_even : Even F₁.card := hS ℓ₁
    have hF₁_pos : 0 < F₁.card := Finset.card_pos.mpr ⟨p₁, hp₁_F₁⟩
    have hF₁_ge2 : 2 ≤ F₁.card := by
      rcases hF₁_even with ⟨k, hk⟩
      omega
    have h1_lt : 1 < F₁.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1_lt
    by_cases hap : a = p₁
    · subst hap
      have hb' := Finset.mem_filter.mp hb
      exact ⟨b, hb'.1, hab.symm, hb'.2⟩
    · have ha' := Finset.mem_filter.mp ha
      exact ⟨a, ha'.1, hap, ha'.2⟩
  obtain ⟨q₁, hq₁_S, hq₁_ne, hℓ₁_q₁⟩ := hq₁_exists
  set π₁ := q₁.plane
  have hπ₁_ne_π₀ : π₁ ≠ π₀ := by
    intro hpi
    dsimp only [π₁] at hpi
    unfold plaquetteBoundary at hℓ₁_q₁
    rw [hpi] at hℓ₁_q₁
    simp only [ℓ₁, Finset.mem_insert, Finset.mem_singleton] at hℓ₁_q₁
    rcases hℓ₁_q₁ with h | h | h | h
    · have hbase : step4D p₁.base ν = q₁.base := congrArg Link4D.base h
      have hq₁_S₀ : q₁ ∈ S₀ := Finset.mem_filter.mpr ⟨hq₁_S, hpi⟩
      have hle := hp₁_max q₁ hq₁_S₀
      have hcoord := congrFun hbase ν
      simp only [step4D_apply_same] at hcoord
      omega
    · have hbase : step4D p₁.base ν = step4D q₁.base ν := congrArg Link4D.base h
      have hxy : p₁.base = q₁.base := step4D_inj ν hbase
      exact hq₁_ne (Plaquette4D.ext hxy.symm (hpi.trans hp₁_plane.symm))
    · exact (ne_of_lt hμν) (congrArg Link4D.dir h)
    · exact (ne_of_lt hμν) (congrArg Link4D.dir h)
  have hμ_in_π₁ : π₁.1.1 = μ ∨ π₁.1.2 = μ := by
    unfold plaquetteBoundary at hℓ₁_q₁
    simp only [ℓ₁, Finset.mem_insert, Finset.mem_singleton] at hℓ₁_q₁
    rcases hℓ₁_q₁ with h | h | h | h
    · exact Or.inl (congrArg Link4D.dir h).symm
    · exact Or.inl (congrArg Link4D.dir h).symm
    · exact Or.inr (congrArg Link4D.dir h).symm
    · exact Or.inr (congrArg Link4D.dir h).symm
  -- Step 2: Take `p₂ ∈ S₀` maximizing `p.base μ`; its right `ν`-link forces a plane `π₂ ≠ π₀`
  -- containing `ν`.
  obtain ⟨p₂, hp₂_mem, hp₂_max⟩ := Finset.exists_max_image S₀ (fun p => p.base μ) hS₀_ne
  have hp₂_S : p₂ ∈ S := (Finset.mem_filter.mp hp₂_mem).1
  have hp₂_plane : p₂.plane = π₀ := (Finset.mem_filter.mp hp₂_mem).2
  set ℓ₂ : Link4D := ⟨step4D p₂.base μ, ν⟩
  have hℓ₂_p₂ : ℓ₂ ∈ plaquetteBoundary p₂ := by
    unfold plaquetteBoundary
    rw [hp₂_plane]
    simp [ℓ₂, μ, ν]
  have hq₂_exists : ∃ q₂ ∈ S, q₂ ≠ p₂ ∧ ℓ₂ ∈ plaquetteBoundary q₂ := by
    set F₂ := S.filter (fun p => ℓ₂ ∈ plaquetteBoundary p)
    have hp₂_F₂ : p₂ ∈ F₂ := Finset.mem_filter.mpr ⟨hp₂_S, hℓ₂_p₂⟩
    have hF₂_even : Even F₂.card := hS ℓ₂
    have hF₂_pos : 0 < F₂.card := Finset.card_pos.mpr ⟨p₂, hp₂_F₂⟩
    have h1_lt : 1 < F₂.card := by
      rcases hF₂_even with ⟨k, hk⟩
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1_lt
    by_cases hap : a = p₂
    · subst hap
      have hb' := Finset.mem_filter.mp hb
      exact ⟨b, hb'.1, hab.symm, hb'.2⟩
    · have ha' := Finset.mem_filter.mp ha
      exact ⟨a, ha'.1, hap, ha'.2⟩
  obtain ⟨q₂, hq₂_S, hq₂_ne, hℓ₂_q₂⟩ := hq₂_exists
  set π₂ := q₂.plane
  have hπ₂_ne_π₀ : π₂ ≠ π₀ := by
    intro hpi
    dsimp only [π₂] at hpi
    unfold plaquetteBoundary at hℓ₂_q₂
    rw [hpi] at hℓ₂_q₂
    simp only [ℓ₂, Finset.mem_insert, Finset.mem_singleton] at hℓ₂_q₂
    rcases hℓ₂_q₂ with h | h | h | h
    · exact (ne_of_lt hμν).symm (congrArg Link4D.dir h)
    · exact (ne_of_lt hμν).symm (congrArg Link4D.dir h)
    · have hbase : step4D p₂.base μ = q₂.base := congrArg Link4D.base h
      have hq₂_S₀ : q₂ ∈ S₀ := Finset.mem_filter.mpr ⟨hq₂_S, hpi⟩
      have hle := hp₂_max q₂ hq₂_S₀
      have hcoord := congrFun hbase μ
      simp only [step4D_apply_same] at hcoord
      omega
    · have hbase : step4D p₂.base μ = step4D q₂.base μ := congrArg Link4D.base h
      have hxy : p₂.base = q₂.base := step4D_inj μ hbase
      exact hq₂_ne (Plaquette4D.ext hxy.symm (hpi.trans hp₂_plane.symm))
  have hν_in_π₂ : π₂.1.1 = ν ∨ π₂.1.2 = ν := by
    unfold plaquetteBoundary at hℓ₂_q₂
    simp only [ℓ₂, Finset.mem_insert, Finset.mem_singleton] at hℓ₂_q₂
    rcases hℓ₂_q₂ with h | h | h | h
    · exact Or.inl (congrArg Link4D.dir h).symm
    · exact Or.inl (congrArg Link4D.dir h).symm
    · exact Or.inr (congrArg Link4D.dir h).symm
    · exact Or.inr (congrArg Link4D.dir h).symm
  -- Step 3: `π₁ ≠ π₂` (otherwise `π₁` would contain both `μ` and `ν`, forcing `π₁ = π₀`)
  have hπ₁_ne_π₂ : π₁ ≠ π₂ := by
    intro heq
    rw [← heq] at hν_in_π₂
    rcases hμ_in_π₁ with h1 | h1 <;> rcases hν_in_π₂ with h2 | h2
    · exact (ne_of_lt hμν) (h1.symm.trans h2)
    · apply hπ₁_ne_π₀
      exact Subtype.ext (Prod.ext h1 h2)
    · have hlt := π₁.2
      rw [h1, h2] at hlt
      exact absurd (lt_trans hμν hlt) (lt_irrefl _)
    · exact (ne_of_lt hμν) (h1.symm.trans h2)
  -- Step 4: Each of the three pairwise disjoint plane fibers has even positive cardinality ≥ 2
  set S₁ := S.filter (fun p => p.plane = π₁)
  set S₂ := S.filter (fun p => p.plane = π₂)
  have hcard_ge2 : ∀ π : Plane4D, (S.filter (fun p => p.plane = π)).Nonempty →
      2 ≤ (S.filter (fun p => p.plane = π)).card := by
    intro π hπne
    have hpos : 0 < (S.filter (fun p => p.plane = π)).card := Finset.card_pos.mpr hπne
    rcases closed_surface_plane_card_even hS π with ⟨k, hk⟩
    omega
  have hc₀ : 2 ≤ S₀.card := hcard_ge2 π₀ hS₀_ne
  have hc₁ : 2 ≤ S₁.card := hcard_ge2 π₁ ⟨q₁, Finset.mem_filter.mpr ⟨hq₁_S, rfl⟩⟩
  have hc₂ : 2 ≤ S₂.card := hcard_ge2 π₂ ⟨q₂, Finset.mem_filter.mpr ⟨hq₂_S, rfl⟩⟩
  have hdisj01 : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro p hp0 hp1
    exact hπ₁_ne_π₀ ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp0).2)
  have hdisj02 : Disjoint S₀ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp0 hp2
    exact hπ₂_ne_π₀ ((Finset.mem_filter.mp hp2).2.symm.trans (Finset.mem_filter.mp hp0).2)
  have hdisj12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact hπ₁_ne_π₂ ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  have hunion_sub : S₀ ∪ (S₁ ∪ S₂) ⊆ S := by
    intro p hp
    simp only [S₀, S₁, S₂, Finset.mem_union, Finset.mem_filter] at hp
    rcases hp with h | h | h <;> exact h.1
  have hcard_union : (S₀ ∪ (S₁ ∪ S₂)).card = S₀.card + S₁.card + S₂.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj01, hdisj02⟩),
        Finset.card_union_of_disjoint hdisj12, add_assoc]
  have hle : (S₀ ∪ (S₁ ∪ S₂)).card ≤ S.card := Finset.card_le_card hunion_sub
  omega

/-- Origin site `0 ∈ ℤ^4`. -/
def origin4D : Site4D := fun _ => 0

/-- The 6 boundary plaquettes of the unit 3-cube `[0, 1]^3 × {0}` inside `ℤ^4`. -/
def unitCube3D : Finset Plaquette4D :=
  let p01 : Plane4D := ⟨(0, 1), by decide⟩
  let p02 : Plane4D := ⟨(0, 2), by decide⟩
  let p12 : Plane4D := ⟨(1, 2), by decide⟩
  { ⟨origin4D, p01⟩, ⟨step4D origin4D 2, p01⟩,
    ⟨origin4D, p02⟩, ⟨step4D origin4D 1, p02⟩,
    ⟨origin4D, p12⟩, ⟨step4D origin4D 0, p12⟩ }

/-- Sharpness witness: `unitCube3D` has cardinality exactly `6`. -/
theorem unitCube3D_card_eq_six : unitCube3D.card = 6 := by
  unfold unitCube3D
  decide

/-- Helper: site equality on `Fin 4 → ℤ` reduced to the 4 coordinates. -/
lemma site4D_eq_iff (x y : Site4D) :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 ∧ x 3 = y 3 := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2, h3⟩
    funext i
    fin_cases i <;> assumption

/-- Sharpness witness: `unitCube3D` is a `ℤ₂`-closed surface in `ℤ^4`. -/
theorem unitCube3D_isClosedSurface : IsClosedSurface4D unitCube3D := by
  let p01 : Plane4D := ⟨(0, 1), by decide⟩
  let p02 : Plane4D := ⟨(0, 2), by decide⟩
  let p12 : Plane4D := ⟨(1, 2), by decide⟩
  let f1 : Plaquette4D := ⟨origin4D, p01⟩
  let f2 : Plaquette4D := ⟨step4D origin4D 2, p01⟩
  let f3 : Plaquette4D := ⟨origin4D, p02⟩
  let f4 : Plaquette4D := ⟨step4D origin4D 1, p02⟩
  let f5 : Plaquette4D := ⟨origin4D, p12⟩
  let f6 : Plaquette4D := ⟨step4D origin4D 0, p12⟩
  have hsum_card : ∀ ℓ : Link4D,
      (unitCube3D.filter (fun p => ℓ ∈ plaquetteBoundary p)).card =
        (if ℓ ∈ plaquetteBoundary f1 then 1 else 0) +
        (if ℓ ∈ plaquetteBoundary f2 then 1 else 0) +
        (if ℓ ∈ plaquetteBoundary f3 then 1 else 0) +
        (if ℓ ∈ plaquetteBoundary f4 then 1 else 0) +
        (if ℓ ∈ plaquetteBoundary f5 then 1 else 0) +
        (if ℓ ∈ plaquetteBoundary f6 then 1 else 0) := by
    intro ℓ
    rw [Finset.card_filter]
    have hcube : unitCube3D = {f1, f2, f3, f4, f5, f6} := rfl
    rw [hcube]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
    omega
  have hmem_iff : ∀ (x : Site4D) (μ : Fin 4),
      ((⟨x, μ⟩ ∈ plaquetteBoundary f1 ↔
          (μ = 0 ∧ x 0 = 0 ∧ (x 1 = 0 ∨ x 1 = 1) ∧ x 2 = 0 ∧ x 3 = 0) ∨
          (μ = 1 ∧ (x 0 = 0 ∨ x 0 = 1) ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0)) ∧
       (⟨x, μ⟩ ∈ plaquetteBoundary f2 ↔
          (μ = 0 ∧ x 0 = 0 ∧ (x 1 = 0 ∨ x 1 = 1) ∧ x 2 = 1 ∧ x 3 = 0) ∨
          (μ = 1 ∧ (x 0 = 0 ∨ x 0 = 1) ∧ x 1 = 0 ∧ x 2 = 1 ∧ x 3 = 0)) ∧
       (⟨x, μ⟩ ∈ plaquetteBoundary f3 ↔
          (μ = 0 ∧ x 0 = 0 ∧ x 1 = 0 ∧ (x 2 = 0 ∨ x 2 = 1) ∧ x 3 = 0) ∨
          (μ = 2 ∧ (x 0 = 0 ∨ x 0 = 1) ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0)) ∧
       (⟨x, μ⟩ ∈ plaquetteBoundary f4 ↔
          (μ = 0 ∧ x 0 = 0 ∧ x 1 = 1 ∧ (x 2 = 0 ∨ x 2 = 1) ∧ x 3 = 0) ∨
          (μ = 2 ∧ (x 0 = 0 ∨ x 0 = 1) ∧ x 1 = 1 ∧ x 2 = 0 ∧ x 3 = 0)) ∧
       (⟨x, μ⟩ ∈ plaquetteBoundary f5 ↔
          (μ = 1 ∧ x 0 = 0 ∧ x 1 = 0 ∧ (x 2 = 0 ∨ x 2 = 1) ∧ x 3 = 0) ∨
          (μ = 2 ∧ x 0 = 0 ∧ (x 1 = 0 ∨ x 1 = 1) ∧ x 2 = 0 ∧ x 3 = 0)) ∧
       (⟨x, μ⟩ ∈ plaquetteBoundary f6 ↔
          (μ = 1 ∧ x 0 = 1 ∧ x 1 = 0 ∧ (x 2 = 0 ∨ x 2 = 1) ∧ x 3 = 0) ∨
          (μ = 2 ∧ x 0 = 1 ∧ (x 1 = 0 ∨ x 1 = 1) ∧ x 2 = 0 ∧ x 3 = 0))) := by
    intro x μ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [f1, f2, f3, f4, f5, f6, p01, p02, p12, plaquetteBoundary,
         Finset.mem_insert, Finset.mem_singleton, Link4D.ext_iff, site4D_eq_iff,
         step4D, origin4D, Function.update, Fin.reduceEq, zero_add];
       tauto)
  intro ⟨x, μ⟩
  rw [hsum_card, Nat.even_iff]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hmem_iff x μ
  simp only [h1, h2, h3, h4, h5, h6]
  fin_cases μ <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
       false_and, or_false, false_or, true_and, ite_false];
     try (split_ifs <;> omega))

end Lattice4D

-- ============================================================================
-- Section 4: Direct Bridge — KP Zero-Freeness on 4D Plaquette Polymer Systems
-- ============================================================================

section PlaquetteKPBridge

/-- Link-sharing incompatibility relation on 4D plaquettes: two plaquettes are
    incompatible iff they are equal or share at least one boundary link. -/
def plaquetteIncompat (p q : Plaquette4D) : Prop :=
  p = q ∨ q ∈ plaquetteNeighbors p

instance instDecidableRelPlaquetteIncompat : DecidableRel plaquetteIncompat := by
  intro p q
  unfold plaquetteIncompat
  infer_instance

lemma plaquetteIncompat_refl (p : Plaquette4D) : plaquetteIncompat p p :=
  Or.inl rfl

lemma plaquetteIncompat_symm (p q : Plaquette4D) :
    plaquetteIncompat p q → plaquetteIncompat q p := by
  rintro (rfl | h)
  · exact Or.inl rfl
  · right
    rw [mem_plaquetteNeighbors_iff] at h ⊢
    rcases h with ⟨hne, ℓ, hℓp, hℓq⟩
    exact ⟨hne.symm, ℓ, hℓq, hℓp⟩

/-- Every 4D plaquette has at most `21` incompatible plaquettes (`1` self + `20` neighbors)
    inside any finite lattice region `Λ`. -/
theorem plaquetteIncompat_nbhd_card_le_21 (Λ : Finset Plaquette4D) (p : Plaquette4D) :
    (incompatNbhd plaquetteIncompat Λ p).card ≤ 21 := by
  have hsub : incompatNbhd plaquetteIncompat Λ p ⊆ insert p (plaquetteNeighbors p) := by
    intro q hq
    simp only [incompatNbhd, plaquetteIncompat, Finset.mem_filter, Finset.mem_insert] at hq ⊢
    rcases hq.2 with rfl | h
    · exact Or.inl rfl
    · exact Or.inr h
  have hp_not_mem : p ∉ plaquetteNeighbors p := by
    rw [mem_plaquetteNeighbors_iff]
    intro h
    exact h.1 rfl
  calc
    (incompatNbhd plaquetteIncompat Λ p).card
        ≤ (insert p (plaquetteNeighbors p)).card := Finset.card_le_card hsub
    _ = (plaquetteNeighbors p).card + 1 := Finset.card_insert_of_notMem hp_not_mem
    _ = 21 := by rw [plaquette_neighbor_count_eq_twenty]

/-- **4D Plaquette Polymer KP Zero-Freeness & Free-Energy Bound:**
    On ANY finite 4D plaquette region `Λ : Finset Plaquette4D`, if the real plaquette
    activities satisfy `|w p| ≤ ρ` and the uniform KP criterion `21 * ρ * exp a ≤ a`,
    then:
      1. `KPCondition plaquetteIncompat w (fun _ => a) Λ` holds,
      2. `0 < polymerZ plaquetteIncompat w Λ` (zero-freeness),
      3. `|Real.log (polymerZ plaquetteIncompat w Λ)| ≤ Λ.card * (ρ * Real.exp a)`. -/
theorem plaquette_kp_zero_free_and_log_bound (Λ : Finset Plaquette4D)
    {w : Plaquette4D → ℝ} {ρ a : ℝ}
    (hρ : 0 ≤ ρ)
    (hw : ∀ p ∈ Λ, |w p| ≤ ρ)
    (hkp21 : 21 * ρ * Real.exp a ≤ a) :
    KPCondition plaquetteIncompat w (fun _ => a) Λ ∧
    0 < polymerZ plaquetteIncompat w Λ ∧
    |Real.log (polymerZ plaquetteIncompat w Λ)| ≤ (Λ.card : ℝ) * (ρ * Real.exp a) := by
  have hkp : KPCondition plaquetteIncompat w (fun _ => a) Λ := by
    intro p hp
    have hterm : ∀ q ∈ incompatNbhd plaquetteIncompat Λ p,
        kpWeight w (fun _ => a) q ≤ ρ * Real.exp a := by
      intro q hq
      have hqΛ : q ∈ Λ := (Finset.mem_filter.mp hq).1
      exact mul_le_mul_of_nonneg_right (hw q hqΛ) (Real.exp_pos a).le
    have hcard : ((incompatNbhd plaquetteIncompat Λ p).card : ℝ) ≤ 21 := by
      exact_mod_cast plaquetteIncompat_nbhd_card_le_21 Λ p
    calc
      ∑ q ∈ incompatNbhd plaquetteIncompat Λ p, kpWeight w (fun _ => a) q
          ≤ ∑ _q ∈ incompatNbhd plaquetteIncompat Λ p, (ρ * Real.exp a) :=
            Finset.sum_le_sum hterm
      _ = ((incompatNbhd plaquetteIncompat Λ p).card : ℝ) * (ρ * Real.exp a) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 21 * (ρ * Real.exp a) :=
            mul_le_mul_of_nonneg_right hcard (mul_nonneg hρ (Real.exp_pos a).le)
      _ = 21 * ρ * Real.exp a := by ring
      _ ≤ a := hkp21
  have hpos : 0 < polymerZ plaquetteIncompat w Λ :=
    kp_partition_pos plaquetteIncompat_refl plaquetteIncompat_symm hkp
  have hlog : |Real.log (polymerZ plaquetteIncompat w Λ)| ≤ (Λ.card : ℝ) * (ρ * Real.exp a) := by
    calc
      |Real.log (polymerZ plaquetteIncompat w Λ)|
          ≤ ∑ p ∈ Λ, kpWeight w (fun _ => a) p :=
            kp_abs_log_partition_bound plaquetteIncompat_refl plaquetteIncompat_symm Λ hkp
      _ ≤ ∑ _p ∈ Λ, (ρ * Real.exp a) :=
            Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_right (hw p hp) (Real.exp_pos a).le)
      _ = (Λ.card : ℝ) * (ρ * Real.exp a) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  exact ⟨hkp, hpos, hlog⟩

end PlaquetteKPBridge

end MathIR.YM.KoteckyPreissPolymerConvergence

-- Axiom audit for headline theorems (standard Lean axioms only):
#print axioms MathIR.YM.KoteckyPreissPolymerConvergence.polymerZ_recursion
#print axioms MathIR.YM.KoteckyPreissPolymerConvergence.kp_inductive_ratio_bound
#print axioms MathIR.YM.KoteckyPreissPolymerConvergence.kp_partition_pos
#print axioms MathIR.YM.KoteckyPreissPolymerConvergence.kp_subset_deletion_ratio_bound
#print axioms MathIR.YM.KoteckyPreissPolymerConvergence.kp_nbhd_deletion_ratio_bound
#print axioms MathIR.YM.KoteckyPreissPolymerConvergence.kp_pinned_polymer_bound
#print axioms MathIR.YM.KoteckyPreissPolymerConvergence.kp_abs_log_partition_bound
#print axioms MathIR.YM.KoteckyPreissPolymerConvergence.plaquette_boundary_card_eq_four
#print axioms MathIR.YM.KoteckyPreissPolymerConvergence.link_plaquette_degree_eq_six
#print axioms MathIR.YM.KoteckyPreissPolymerConvergence.plaquette_neighbor_count_eq_twenty
#print axioms MathIR.YM.KoteckyPreissPolymerConvergence.closed_surface_plane_card_even
#print axioms MathIR.YM.KoteckyPreissPolymerConvergence.closed_surface_4d_card_ge_six
#print axioms MathIR.YM.KoteckyPreissPolymerConvergence.unitCube3D_isClosedSurface
#print axioms MathIR.YM.KoteckyPreissPolymerConvergence.plaquette_kp_zero_free_and_log_bound
