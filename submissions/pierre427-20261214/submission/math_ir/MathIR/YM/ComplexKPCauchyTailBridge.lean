/-
  MathIR/YM/ComplexKPCauchyTailBridge.lean

  Complex Activity-Scaled Kotecký–Preiss Zero-Freeness, Explicit Holomorphic `log Z(z)`,
  and Cauchy Coefficient Total-Size Tail Bound (`leanprover/lean4:v4.32.0`,
  targeted Mathlib imports only, zero `sorry`, zero `admit`, zero `axiom`,
  zero `native_decide`, zero warnings, standard axioms
  `[propext, Classical.choice, Quot.sound]`).

  Proves the total-size tail bound for finite polymer systems satisfying the complex KP
  condition. The periodic Wilson specialization assumes that condition on `PerPlaq S R`.
  1. Complex Kotecký–Preiss inductive ratio bound and uniform zero-freeness of
     `complexPolymerZ incompat w sz Λ z` on `Metric.closedBall 0 r`.
  2. Automatic `‖δ_γ(z)‖ ≤ b γ * exp (-b γ) ≤ 1 / 2` bound (requiring NO extra
     smallness hypothesis beyond the standard KP condition at radius `r`), placing
     every telescoping factor `1 + δ_γ(z)` inside `Complex.slitPlane`.
  3. Explicit holomorphic logarithm `g : ℂ → ℂ` on `Metric.closedBall 0 r` with
     `Complex.exp (g z) = complexPolymerZ incompat w sz Λ z`, `g 0 = 0`,
     `g 1 = (Real.log (polymerZ incompat w Λ) : ℂ)` (for real weights cast to `ℂ`),
     and uniform bound `‖g z‖ ≤ (3 / 2) * ∑ γ ∈ Λ, r^(sz γ) * ‖w γ‖ * exp (a γ)`.
  4. Cauchy coefficient estimate (`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`
     + `DifferentiableOn.hasFPowerSeriesOnBall`) yielding the concrete exponential
     total-size tail bound for every cutoff `N : ℕ` and every `r > 1`:
       `‖g 1 - ∑ n ∈ Finset.range (N + 1), taylorCoeff g n‖ ≤ M / (r ^ N * (r - 1))`.
  5. Conditional specialization to the periodic 4D SU(2) Wilson polymer system `PerPlaq S R`
     at cutoff `N = R - 2`, with the periodic KP hypothesis `hkp` still required.

  Explicit scope boundary:
  - This module proves the general complex KP zero-freeness, holomorphic `log Z(z)`,
    and Cauchy coefficient tail bound beyond total polymer size `N` (in particular
    `N = R - 2` on `PerPlaq S R`), given the finite-volume complex KP condition at
    radius `r > 1`.
  - Verifying the specific periodic `PerPlaq S R` KP condition at a concrete `r > 1`
    and `β ≤ β₀(r)` remains open. The coefficient formula expressing `c n` as an Ursell sum
    of total size `n` and the subsequent cylinder coefficient match are separate steps.
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import MathIR.YM.SU2PeriodicPolymerPartitionBridge

noncomputable section

namespace MathIR.YM.ComplexKPCauchyTail

open scoped BigOperators NNReal
open Metric
open MathIR.YM.KoteckyPreissPolymerConvergence
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.SU2ProductHaarWilsonAreaLaw
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PeriodicCylinderClusterLift
open MathIR.YM.SU2PeriodicPolymerPartition

-- ============================================================================
-- Section 1: Elementary Real Inequalities & Complex Polymer Recursion
-- ============================================================================

/-- Elementary bound: for every `x : ℝ`, `x * exp (-x) ≤ 1 / 2` (in fact `≤ exp (-1) < 1 / 2`). -/
lemma mul_exp_neg_le_half (x : ℝ) : x * Real.exp (-x) ≤ 1 / 2 := by
  have h1 : x ≤ Real.exp (x - 1) := by
    have := Real.add_one_le_exp (x - 1)
    linarith
  have h2 : x * Real.exp (-x) ≤ Real.exp (-1) := by
    calc
      x * Real.exp (-x) ≤ Real.exp (x - 1) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
  have h3 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h4 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    rw [one_div, inv_le_inv₀ hpos (by norm_num : (0 : ℝ) < 2)]
    exact h3
  exact le_trans h2 h4

/-- If `‖u‖ ≤ 1 / 2`, then `1 + u ∈ Complex.slitPlane` (since `0 < (1 + u).re`). -/
lemma one_add_mem_slitPlane_of_norm_le_half {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    1 + u ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : |u.re| ≤ ‖u‖ := Complex.abs_re_le_norm u
  have hre_ge : -(1 / 2 : ℝ) ≤ u.re := by
    have := (abs_le.mp (le_trans hre hu)).1
    linarith
  simp only [Complex.add_re, Complex.one_re]
  linarith

/-- Complex Kotecký–Preiss weight at radius `r ≥ 0`: `r ^ (sz γ) * ‖w γ‖ * exp (a γ)`. -/
def complexKPWeight {P : Type*} (w : P → ℂ) (sz : P → ℕ) (a : P → ℝ) (r : ℝ) (γ : P) : ℝ :=
  r ^ sz γ * ‖w γ‖ * Real.exp (a γ)

lemma complexKPWeight_nonneg {P : Type*} (w : P → ℂ) (sz : P → ℕ) (a : P → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (γ : P) :
    0 ≤ complexKPWeight w sz a r γ :=
  mul_nonneg (mul_nonneg (pow_nonneg hr _) (norm_nonneg _)) (Real.exp_pos _).le

/-- Complex Kotecký–Preiss condition on `Λ : Finset P` at radius `r`:
for every `γ ∈ Λ`, `∑ γ' ∈ incompatNbhd incompat Λ γ, r^(sz γ') * ‖w γ'‖ * exp (a γ') ≤ a γ`. -/
def ComplexKPCondition {P : Type*} [DecidableEq P]
    (incompat : P → P → Prop) [DecidableRel incompat]
    (w : P → ℂ) (sz : P → ℕ) (a : P → ℝ) (r : ℝ) (Λ : Finset P) : Prop :=
  ∀ γ ∈ Λ, ∑ γ' ∈ incompatNbhd incompat Λ γ, complexKPWeight w sz a r γ' ≤ a γ

lemma ComplexKPCondition.subset {P : Type*} [DecidableEq P]
    {incompat : P → P → Prop} [DecidableRel incompat]
    {w : P → ℂ} {sz : P → ℕ} {a : P → ℝ} {r : ℝ} (hr : 0 ≤ r)
    {Λ Λ' : Finset P} (hkp : ComplexKPCondition incompat w sz a r Λ) (hsub : Λ' ⊆ Λ) :
    ComplexKPCondition incompat w sz a r Λ' := by
  intro γ hγ
  have hnbhd : incompatNbhd incompat Λ' γ ⊆ incompatNbhd incompat Λ γ := by
    intro x hx
    simp only [incompatNbhd, Finset.mem_filter] at hx ⊢
    exact ⟨hsub hx.1, hx.2⟩
  exact le_trans
    (Finset.sum_le_sum_of_subset_of_nonneg hnbhd fun x _ _ => complexKPWeight_nonneg w sz a hr x)
    (hkp γ (hsub hγ))

/-- Empty complex polymer partition function equals `1`. -/
theorem complexPolymerZ_empty {P : Type*} [DecidableEq P]
    (incompat : P → P → Prop) [DecidableRel incompat]
    (w : P → ℂ) (sz : P → ℕ) (z : ℂ) :
    complexPolymerZ incompat w sz ∅ z = 1 := by
  unfold complexPolymerZ
  have hfilt : (∅ : Finset P).powerset.filter (IsCompatibleSet incompat) = {∅} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ isCompatibleSet_empty incompat⟩⟩
  rw [hfilt, Finset.sum_singleton, Finset.prod_empty]

/-- Exact fundamental recursion for `complexPolymerZ`:
for `γ ∈ Λ` with `incompat γ γ`, `Z(Λ; z) = Z(Λ.erase γ; z) + z^(sz γ) * w γ * Z(Λ \ incompatNbhd Λ γ; z)`. -/
theorem complexPolymerZ_recursion {P : Type*} [DecidableEq P]
    {incompat : P → P → Prop} [DecidableRel incompat]
    (h_symm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (w : P → ℂ) (sz : P → ℕ) {Λ : Finset P} {γ : P}
    (hγ : γ ∈ Λ) (h_refl_γ : incompat γ γ) (z : ℂ) :
    complexPolymerZ incompat w sz Λ z =
      complexPolymerZ incompat w sz (Λ.erase γ) z +
      (z ^ sz γ * w γ) * complexPolymerZ incompat w sz (Λ \ incompatNbhd incompat Λ γ) z := by
  classical
  unfold complexPolymerZ
  let 𝒞 := Λ.powerset.filter (IsCompatibleSet incompat)
  let 𝒞₀ := 𝒞.filter (fun S => γ ∉ S)
  let 𝒞₁ := 𝒞.filter (fun S => γ ∈ S)
  have hsplit :
      (∑ S ∈ 𝒞, ∏ x ∈ S, (z ^ sz x * w x)) =
      (∑ S ∈ 𝒞₀, ∏ x ∈ S, (z ^ sz x * w x)) + (∑ S ∈ 𝒞₁, ∏ x ∈ S, (z ^ sz x * w x)) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not 𝒞 (fun S => γ ∈ S) _).symm
  have h𝒞₀_eq : 𝒞₀ = (Λ.erase γ).powerset.filter (IsCompatibleSet incompat) := by
    ext S
    simp only [𝒞₀, 𝒞, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hSsub, hScomp⟩, hγnot⟩
      exact ⟨fun x hx => Finset.mem_erase.mpr ⟨fun heq => hγnot (heq ▸ hx), hSsub hx⟩, hScomp⟩
    · rintro ⟨hSsub, hScomp⟩
      exact ⟨⟨Finset.Subset.trans hSsub (Finset.erase_subset γ Λ), hScomp⟩,
        fun hγS => (Finset.mem_erase.mp (hSsub hγS)).1 rfl⟩
  have hγ_nbhd : γ ∈ incompatNbhd incompat Λ γ :=
    Finset.mem_filter.mpr ⟨hγ, h_refl_γ⟩
  have h𝒞₁_sum :
      (∑ S ∈ 𝒞₁, ∏ x ∈ S, (z ^ sz x * w x)) =
      (z ^ sz γ * w γ) *
        ∑ T ∈ (Λ \ incompatNbhd incompat Λ γ).powerset.filter (IsCompatibleSet incompat),
          ∏ x ∈ T, (z ^ sz x * w x) := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_nbij (fun T => insert γ T) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      rcases hT with ⟨hTsub, hTcomp⟩
      simp only [𝒞₁, 𝒞, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self γ T⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact hγ
        · exact (Finset.mem_sdiff.mp (hTsub hxT)).1
      · intro x hx y hy hne hinc
        rcases Finset.mem_insert.mp hx with rfl | hxT <;>
        rcases Finset.mem_insert.mp hy with rfl | hyT
        · exact hne rfl
        · have hy' := Finset.mem_sdiff.mp (hTsub hyT)
          exact hy'.2 (Finset.mem_filter.mpr ⟨hy'.1, hinc⟩)
        · have hx' := Finset.mem_sdiff.mp (hTsub hxT)
          exact hx'.2 (Finset.mem_filter.mpr ⟨hx'.1, h_symm _ _ hinc⟩)
        · exact hTcomp x hxT y hyT hne hinc
    · intro T₁ hT₁ T₂ hT₂ h
      dsimp only at h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hT₁ hT₂
      have hγ₁ : γ ∉ T₁ := fun hm => (Finset.mem_sdiff.mp (hT₁.1 hm)).2 hγ_nbhd
      have hγ₂ : γ ∉ T₂ := fun hm => (Finset.mem_sdiff.mp (hT₂.1 hm)).2 hγ_nbhd
      ext x
      have hx : x ∈ insert γ T₁ ↔ x ∈ insert γ T₂ := by rw [h]
      simp only [Finset.mem_insert] at hx
      by_cases hxeq : x = γ
      · subst hxeq; exact ⟨fun h1 => absurd h1 hγ₁, fun h2 => absurd h2 hγ₂⟩
      · simpa [hxeq] using hx
    · intro S hS
      rw [Finset.mem_coe] at hS
      simp only [𝒞₁, 𝒞, Finset.mem_filter, Finset.mem_powerset] at hS
      rcases hS with ⟨⟨hSsub, hScomp⟩, hγS⟩
      refine ⟨S.erase γ, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
        isCompatibleSet_subset hScomp (Finset.erase_subset γ S)⟩), Finset.insert_erase hγS⟩
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hxne, hxS⟩
      refine Finset.mem_sdiff.mpr ⟨hSsub hxS, fun hnb => ?_⟩
      exact hScomp x hxS γ hγS hxne (h_symm _ _ (Finset.mem_filter.mp hnb).2)
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      have hγT : γ ∉ T := fun hm => (Finset.mem_sdiff.mp (hT.1 hm)).2 hγ_nbhd
      rw [Finset.prod_insert hγT]
  rw [hsplit, h𝒞₀_eq, h𝒞₁_sum]

-- ============================================================================
-- Section 2: Complex Kotecký–Preiss Inductive Ratio Bound & Zero-Freeness
-- ============================================================================

/-- Telescoping complex ratio bound over a deleted subset `U ⊆ Λ`. -/
lemma complexPolymerZ_sdiff_ratio_le_exp_sum {P : Type*} [DecidableEq P]
    {incompat : P → P → Prop} [DecidableRel incompat]
    {w : P → ℂ} {sz : P → ℕ} {b : P → ℝ} {Λ : Finset P} {z : ℂ}
    (hZ_ne : ∀ Λ₁ ⊆ Λ, complexPolymerZ incompat w sz Λ₁ z ≠ 0)
    (hratio : ∀ Λ₁ ⊆ Λ, ∀ x ∈ Λ₁,
      ‖complexPolymerZ incompat w sz (Λ₁.erase x) z /
        complexPolymerZ incompat w sz Λ₁ z‖ ≤ Real.exp (b x)) :
    ∀ U ⊆ Λ,
      ‖complexPolymerZ incompat w sz (Λ \ U) z /
        complexPolymerZ incompat w sz Λ z‖ ≤ Real.exp (∑ x ∈ U, b x) := by
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sdiff_empty, Finset.sum_empty, Real.exp_zero]
    rw [div_self (hZ_ne Λ (Finset.Subset.refl Λ)), norm_one]
  | @insert x U' hx ih =>
    intro hU_sub
    have hxΛ : x ∈ Λ := hU_sub (Finset.mem_insert_self x U')
    have hU'_sub : U' ⊆ Λ := Finset.Subset.trans (Finset.subset_insert x U') hU_sub
    have h1 := ih hU'_sub
    have hsub_sdiff : Λ \ U' ⊆ Λ := Finset.sdiff_subset
    have hx_in : x ∈ Λ \ U' := Finset.mem_sdiff.mpr ⟨hxΛ, hx⟩
    have herase_eq : (Λ \ U').erase x = Λ \ insert x U' := by
      ext y
      simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
      tauto
    have h2 : ‖complexPolymerZ incompat w sz (Λ \ insert x U') z /
        complexPolymerZ incompat w sz (Λ \ U') z‖ ≤ Real.exp (b x) := by
      rw [← herase_eq]
      exact hratio (Λ \ U') hsub_sdiff x hx_in
    have hZ_mid_ne : complexPolymerZ incompat w sz (Λ \ U') z ≠ 0 := hZ_ne _ hsub_sdiff
    have hprod_eq :
        complexPolymerZ incompat w sz (Λ \ insert x U') z / complexPolymerZ incompat w sz Λ z =
        (complexPolymerZ incompat w sz (Λ \ insert x U') z /
          complexPolymerZ incompat w sz (Λ \ U') z) *
        (complexPolymerZ incompat w sz (Λ \ U') z / complexPolymerZ incompat w sz Λ z) := by
      field_simp [hZ_mid_ne]
    rw [hprod_eq, norm_mul, Finset.sum_insert hx, Real.exp_add]
    exact mul_le_mul h2 h1 (norm_nonneg _) (Real.exp_pos _).le

/-- **MAIN THEOREM 1 (Complex Kotecký–Preiss Zero-Freeness & Ratio Bound on `closedBall 0 r`):**
Under `ComplexKPCondition incompat w sz a r Λ` (with `0 ≤ r`, `incompat` symmetric, and
reflexive on `Λ`), for EVERY `z ∈ closedBall 0 r`:
1. `complexPolymerZ incompat w sz Λ z ≠ 0` (uniform zero-freeness on the closed disk);
2. For every `γ ∈ Λ`, `‖Z(Λ.erase γ; z) / Z(Λ; z)‖ ≤ exp (b γ)`;
3. For every `γ ∈ Λ`, the telescoping perturbation
   `δ_γ(z) := (z ^ sz γ * w γ) * (Z(Λ \ N_Λ(γ); z) / Z(Λ.erase γ; z))`
   satisfies `‖δ_γ(z)‖ ≤ b γ * exp (-b γ) ≤ 1 / 2`, where `b γ = complexKPWeight w sz a r γ`. -/
theorem complex_kp_inductive_ratio_bound {P : Type*} [DecidableEq P]
    {incompat : P → P → Prop} [DecidableRel incompat]
    (h_symm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {w : P → ℂ} {sz : P → ℕ} {a : P → ℝ} {r : ℝ} (hr : 0 ≤ r)
    {z : ℂ} (hz : z ∈ closedBall 0 r) :
    ∀ (Λ : Finset P),
      (∀ γ ∈ Λ, incompat γ γ) →
      ComplexKPCondition incompat w sz a r Λ →
      complexPolymerZ incompat w sz Λ z ≠ 0 ∧
      ∀ γ ∈ Λ,
        ‖complexPolymerZ incompat w sz (Λ.erase γ) z /
          complexPolymerZ incompat w sz Λ z‖ ≤ Real.exp (complexKPWeight w sz a r γ) ∧
        ‖(z ^ sz γ * w γ) *
          (complexPolymerZ incompat w sz (Λ \ incompatNbhd incompat Λ γ) z /
            complexPolymerZ incompat w sz (Λ.erase γ) z)‖ ≤
          complexKPWeight w sz a r γ * Real.exp (-complexKPWeight w sz a r γ) := by
  have hz_norm : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  intro Λ
  induction hcard : Λ.card using Nat.strong_induction_on generalizing Λ with
  | _ n ih =>
    intro hrefl hkp
    by_cases hne : Λ.Nonempty
    · have hper : ∀ γ ∈ Λ,
          complexPolymerZ incompat w sz Λ z ≠ 0 ∧
          ‖complexPolymerZ incompat w sz (Λ.erase γ) z /
            complexPolymerZ incompat w sz Λ z‖ ≤ Real.exp (complexKPWeight w sz a r γ) ∧
          ‖(z ^ sz γ * w γ) *
            (complexPolymerZ incompat w sz (Λ \ incompatNbhd incompat Λ γ) z /
              complexPolymerZ incompat w sz (Λ.erase γ) z)‖ ≤
            complexKPWeight w sz a r γ * Real.exp (-complexKPWeight w sz a r γ) := by
        intro γ hγ
        set Λ' := Λ.erase γ
        have hΛ'_sub : Λ' ⊆ Λ := Finset.erase_subset γ Λ
        have hΛ'_card : Λ'.card < n := by
          rw [← hcard]; exact Finset.card_erase_lt_of_mem hγ
        have hIH_sub : ∀ Λ₁ ⊆ Λ',
            complexPolymerZ incompat w sz Λ₁ z ≠ 0 ∧
            ∀ x ∈ Λ₁,
              ‖complexPolymerZ incompat w sz (Λ₁.erase x) z /
                complexPolymerZ incompat w sz Λ₁ z‖ ≤ Real.exp (complexKPWeight w sz a r x) := by
          intro Λ₁ hΛ₁
          have hcard₁ : Λ₁.card < n := lt_of_le_of_lt (Finset.card_le_card hΛ₁) hΛ'_card
          have hsubΛ : Λ₁ ⊆ Λ := Finset.Subset.trans hΛ₁ hΛ'_sub
          have hres := ih Λ₁.card hcard₁ Λ₁ rfl (fun x hx => hrefl x (hsubΛ hx)) (hkp.subset hr hsubΛ)
          exact ⟨hres.1, fun x hx => (hres.2 x hx).1⟩
        have hZ'_ne : complexPolymerZ incompat w sz Λ' z ≠ 0 := (hIH_sub Λ' (Finset.Subset.refl Λ')).1
        set U := (incompatNbhd incompat Λ γ).erase γ
        have hU_sub : U ⊆ Λ' := by
          intro x hx
          simp only [U, Λ', incompatNbhd, Finset.mem_erase, Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.1⟩
        have hsdiff_eq : Λ \ incompatNbhd incompat Λ γ = Λ' \ U := by
          ext x
          simp only [Λ', U, incompatNbhd, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter]
          constructor
          · rintro ⟨hxΛ, hnot⟩
            have hxne : x ≠ γ := fun heq => hnot ⟨hxΛ, heq ▸ hrefl γ hγ⟩
            exact ⟨⟨hxne, hxΛ⟩, fun h => hnot h.2⟩
          · rintro ⟨⟨hxne, hxΛ⟩, hnot⟩
            exact ⟨hxΛ, fun h => hnot ⟨hxne, h⟩⟩
        have htele :
            ‖complexPolymerZ incompat w sz (Λ' \ U) z / complexPolymerZ incompat w sz Λ' z‖ ≤
              Real.exp (∑ x ∈ U, complexKPWeight w sz a r x) :=
          complexPolymerZ_sdiff_ratio_le_exp_sum
            (fun Λ₁ hΛ₁ => (hIH_sub Λ₁ hΛ₁).1)
            (fun Λ₁ hΛ₁ => (hIH_sub Λ₁ hΛ₁).2)
            U hU_sub
        have hγ_nbhd : γ ∈ incompatNbhd incompat Λ γ :=
          Finset.mem_filter.mpr ⟨hγ, hrefl γ hγ⟩
        have hsum_split :
            complexKPWeight w sz a r γ + ∑ x ∈ U, complexKPWeight w sz a r x =
              ∑ x ∈ incompatNbhd incompat Λ γ, complexKPWeight w sz a r x :=
          Finset.add_sum_erase (incompatNbhd incompat Λ γ) (complexKPWeight w sz a r) hγ_nbhd
        have hsum_U_le : ∑ x ∈ U, complexKPWeight w sz a r x ≤
            a γ - complexKPWeight w sz a r γ := by
          have hkpγ := hkp γ hγ
          linarith
        have hδ_bound :
            ‖(z ^ sz γ * w γ) *
              (complexPolymerZ incompat w sz (Λ \ incompatNbhd incompat Λ γ) z /
                complexPolymerZ incompat w sz Λ' z)‖ ≤
              complexKPWeight w sz a r γ * Real.exp (-complexKPWeight w sz a r γ) := by
          rw [hsdiff_eq, norm_mul, norm_mul, norm_pow]
          have hpow : ‖z‖ ^ sz γ ≤ r ^ sz γ := pow_le_pow_left₀ (norm_nonneg z) hz_norm _
          have hzw : ‖z‖ ^ sz γ * ‖w γ‖ ≤ r ^ sz γ * ‖w γ‖ :=
            mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
          calc
            ‖z‖ ^ sz γ * ‖w γ‖ *
                ‖complexPolymerZ incompat w sz (Λ' \ U) z / complexPolymerZ incompat w sz Λ' z‖
              ≤ (r ^ sz γ * ‖w γ‖) * Real.exp (∑ x ∈ U, complexKPWeight w sz a r x) :=
                mul_le_mul hzw htele (norm_nonneg _) (mul_nonneg (pow_nonneg hr _) (norm_nonneg _))
            _ ≤ (r ^ sz γ * ‖w γ‖) * Real.exp (a γ - complexKPWeight w sz a r γ) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_U_le)
                  (mul_nonneg (pow_nonneg hr _) (norm_nonneg _))
            _ = complexKPWeight w sz a r γ * Real.exp (-complexKPWeight w sz a r γ) := by
                unfold complexKPWeight
                rw [sub_eq_add_neg, Real.exp_add]
                ring
        -- By `complexPolymerZ_recursion`, `Z(Λ) / Z(Λ') = 1 + δ`
        set δ : ℂ := (z ^ sz γ * w γ) *
          (complexPolymerZ incompat w sz (Λ \ incompatNbhd incompat Λ γ) z /
            complexPolymerZ incompat w sz Λ' z)
        have hdiv_eq : complexPolymerZ incompat w sz Λ z / complexPolymerZ incompat w sz Λ' z =
            1 + δ := by
          rw [complexPolymerZ_recursion h_symm w sz hγ (hrefl γ hγ) z]
          dsimp only [δ, Λ']
          have hne' : complexPolymerZ incompat w sz (Λ.erase γ) z ≠ 0 := hZ'_ne
          field_simp [hne']
        have hlow : Real.exp (-complexKPWeight w sz a r γ) ≤ ‖1 + δ‖ := by
          have hexp_le : Real.exp (-complexKPWeight w sz a r γ) ≤
              1 - complexKPWeight w sz a r γ * Real.exp (-complexKPWeight w sz a r γ) :=
            exp_neg_le_one_sub_mul_exp_neg (complexKPWeight w sz a r γ)
          have htri : (1 : ℝ) - ‖δ‖ ≤ ‖1 + δ‖ := by
            have h1 := norm_sub_norm_le (1 : ℂ) (-δ)
            simp only [sub_neg_eq_add, norm_one, norm_neg] at h1
            exact h1
          linarith
        have hpos_low : 0 < ‖1 + δ‖ := lt_of_lt_of_le (Real.exp_pos _) hlow
        have h1δ_ne : 1 + δ ≠ 0 := norm_ne_zero_iff.mp hpos_low.ne'
        have hZ_ne : complexPolymerZ incompat w sz Λ z ≠ 0 := by
          intro hzero
          rw [hzero, zero_div] at hdiv_eq
          exact h1δ_ne hdiv_eq.symm
        have hinv_ratio : ‖complexPolymerZ incompat w sz Λ' z /
            complexPolymerZ incompat w sz Λ z‖ ≤ Real.exp (complexKPWeight w sz a r γ) := by
          have hinv : complexPolymerZ incompat w sz Λ' z / complexPolymerZ incompat w sz Λ z =
              (1 + δ)⁻¹ := by
            rw [← hdiv_eq, inv_div]
          rw [hinv, norm_inv]
          have h1 : ‖1 + δ‖⁻¹ ≤ (Real.exp (-complexKPWeight w sz a r γ))⁻¹ :=
            inv_anti₀ (Real.exp_pos _) hlow
          rwa [← Real.exp_neg, neg_neg] at h1
        exact ⟨hZ_ne, hinv_ratio, hδ_bound⟩
      rcases hne with ⟨γ₀, hγ₀⟩
      exact ⟨(hper γ₀ hγ₀).1, fun γ hγ => ⟨(hper γ hγ).2.1, (hper γ hγ).2.2⟩⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      rw [complexPolymerZ_empty]
      exact ⟨one_ne_zero, fun γ hγ => absurd hγ (Finset.notMem_empty γ)⟩

-- ============================================================================
-- Section 3: Explicit Holomorphic Logarithm on `closedBall 0 r`
-- ============================================================================

/-- **MAIN THEOREM 2 (Explicit Holomorphic `log Z(z)` with Uniform Bound on `closedBall 0 r`):**
Under `ComplexKPCondition incompat w sz a r Λ` (with `0 ≤ r`, `∀ γ ∈ Λ, 1 ≤ sz γ`,
`incompat` symmetric and reflexive on `Λ`), there exists a holomorphic function
`g : ℂ → ℂ` on `closedBall 0 r` such that:
1. `DifferentiableOn ℂ g (closedBall 0 r)`;
2. `∀ z ∈ closedBall 0 r, Complex.exp (g z) = complexPolymerZ incompat w sz Λ z`;
3. `g 0 = 0`;
4. `∀ z ∈ closedBall 0 r, ‖g z‖ ≤ (3 / 2) * ∑ γ ∈ Λ, complexKPWeight w sz a r γ`.

Moreover, when `w = fun γ => (wR γ : ℂ)` is real-valued, `g x = (Real.log (polymerZ ... x) : ℂ)`
for every real `x` with `|x| ≤ r` (in particular at `x = 1` whenever `1 ≤ r`). -/
theorem exists_holomorphic_log_complexPolymerZ_ofReal {P : Type*} [DecidableEq P]
    {incompat : P → P → Prop} [DecidableRel incompat]
    (h_symm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (wR : P → ℝ) (sz : P → ℕ) (a : P → ℝ) {r : ℝ} (hr : 0 ≤ r) (Λ : Finset P)
    (hrefl : ∀ γ ∈ Λ, incompat γ γ)
    (hsz : ∀ γ ∈ Λ, 1 ≤ sz γ)
    (hkp : ComplexKPCondition incompat (fun γ => (wR γ : ℂ)) sz a r Λ) :
    ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (closedBall 0 r) ∧
      (∀ z ∈ closedBall 0 r,
        Complex.exp (g z) = complexPolymerZ incompat (fun γ => (wR γ : ℂ)) sz Λ z) ∧
      g 0 = 0 ∧
      (∀ z ∈ closedBall 0 r,
        ‖g z‖ ≤ (3 / 2 : ℝ) * ∑ γ ∈ Λ, complexKPWeight (fun γ => (wR γ : ℂ)) sz a r γ) ∧
      (∀ x : ℝ, |x| ≤ r →
        0 < polymerZ incompat (fun γ => x ^ sz γ * wR γ) Λ ∧
        g (x : ℂ) = (Real.log (polymerZ incompat (fun γ => x ^ sz γ * wR γ) Λ) : ℂ)) := by
  let w : P → ℂ := fun γ => (wR γ : ℂ)
  have hreal_Z : ∀ (S : Finset P) (x : ℝ),
      complexPolymerZ incompat w sz S (x : ℂ) =
        (polymerZ incompat (fun γ => x ^ sz γ * wR γ) S : ℂ) := by
    intro S x
    unfold complexPolymerZ polymerZ
    push_cast
    rfl
  induction Λ using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, differentiableOn_const 0, fun z _ => ?_, rfl, fun z _ => by simp,
      fun x _ => ?_⟩
    · rw [Complex.exp_zero, complexPolymerZ_empty]
    · rw [polymerZ_empty]
      exact ⟨one_pos, by simp⟩
  | @insert γ Λ' hγ ih =>
    have hΛ'_sub : Λ' ⊆ insert γ Λ' := Finset.subset_insert γ Λ'
    have hγ_mem : γ ∈ insert γ Λ' := Finset.mem_insert_self γ Λ'
    have herase : (insert γ Λ').erase γ = Λ' := Finset.erase_insert hγ
    rcases ih (fun x hx => hrefl x (hΛ'_sub hx)) (fun x hx => hsz x (hΛ'_sub hx))
      (hkp.subset hr hΛ'_sub) with ⟨g', hg'_diff, hg'_exp, hg'_zero, hg'_bound, hg'_real⟩
    let U_rem := (insert γ Λ') \ incompatNbhd incompat (insert γ Λ') γ
    let δ : ℂ → ℂ := fun z =>
      (z ^ sz γ * w γ) *
        (complexPolymerZ incompat w sz U_rem z / complexPolymerZ incompat w sz Λ' z)
    have hZ'_ne : ∀ z ∈ closedBall 0 r, complexPolymerZ incompat w sz Λ' z ≠ 0 := fun z hz =>
      (complex_kp_inductive_ratio_bound h_symm hr hz Λ'
        (fun x hx => hrefl x (hΛ'_sub hx)) (hkp.subset hr hΛ'_sub)).1
    have hδ_bound : ∀ z ∈ closedBall 0 r,
        ‖δ z‖ ≤ complexKPWeight w sz a r γ * Real.exp (-complexKPWeight w sz a r γ) := by
      intro z hz
      have hres := (complex_kp_inductive_ratio_bound h_symm hr hz (insert γ Λ') hrefl hkp).2 γ hγ_mem
      rw [herase] at hres
      exact hres.2
    have hδ_half : ∀ z ∈ closedBall 0 r, ‖δ z‖ ≤ 1 / 2 := fun z hz =>
      le_trans (hδ_bound z hz) (mul_exp_neg_le_half _)
    have hδ_le_b : ∀ z ∈ closedBall 0 r, ‖δ z‖ ≤ complexKPWeight w sz a r γ := fun z hz => by
      have hb0 : 0 ≤ complexKPWeight w sz a r γ := complexKPWeight_nonneg w sz a hr γ
      have hexp_le : Real.exp (-complexKPWeight w sz a r γ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      exact le_trans (hδ_bound z hz) (mul_le_of_le_one_right hb0 hexp_le)
    have hδ_diff : DifferentiableOn ℂ δ (closedBall 0 r) := by
      have h1 : DifferentiableOn ℂ (fun z : ℂ => z ^ sz γ * w γ) (closedBall 0 r) :=
        ((differentiable_id.pow (sz γ)).mul (differentiable_const (w γ))).differentiableOn
      have h2 : DifferentiableOn ℂ (complexPolymerZ incompat w sz U_rem) (closedBall 0 r) :=
        (differentiable_complexPolymerZ incompat w sz U_rem).differentiableOn
      have h3 : DifferentiableOn ℂ (complexPolymerZ incompat w sz Λ') (closedBall 0 r) :=
        (differentiable_complexPolymerZ incompat w sz Λ').differentiableOn
      exact h1.mul (h2.div h3 hZ'_ne)
    let g : ℂ → ℂ := fun z => g' z + Complex.log (1 + δ z)
    refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
    · -- 1. `DifferentiableOn ℂ g (closedBall 0 r)`
      refine hg'_diff.add ?_
      intro z hz
      have h1δ_diff : DifferentiableWithinAt ℂ (fun u => 1 + δ u) (closedBall 0 r) z :=
        (differentiableWithinAt_const 1).add (hδ_diff z hz)
      have hlog_diff : DifferentiableAt ℂ Complex.log (1 + δ z) :=
        Complex.differentiableAt_log (one_add_mem_slitPlane_of_norm_le_half (hδ_half z hz))
      exact hlog_diff.comp_differentiableWithinAt z h1δ_diff
    · -- 2. `Complex.exp (g z) = Z(insert γ Λ'; z)`
      intro z hz
      dsimp only [g]
      rw [Complex.exp_add, hg'_exp z hz]
      have h1δ_ne : 1 + δ z ≠ 0 :=
        Complex.slitPlane_ne_zero (one_add_mem_slitPlane_of_norm_le_half (hδ_half z hz))
      rw [Complex.exp_log h1δ_ne]
      have hrec := complexPolymerZ_recursion h_symm w sz hγ_mem (hrefl γ hγ_mem) z
      rw [herase] at hrec
      rw [hrec]
      dsimp only [δ, U_rem, w]
      have hne' : complexPolymerZ incompat (fun γ => (wR γ : ℂ)) sz Λ' z ≠ 0 := hZ'_ne z hz
      field_simp [hne']
    · -- 3. `g 0 = 0`
      dsimp only [g, δ]
      have hszγ : sz γ ≠ 0 := Nat.ne_of_gt (hsz γ hγ_mem)
      simp [hg'_zero, zero_pow hszγ]
    · -- 4. Uniform bound `‖g z‖ ≤ (3 / 2) * ∑_{x ∈ insert γ Λ'} b x`
      intro z hz
      dsimp only [g]
      have hlog_le : ‖Complex.log (1 + δ z)‖ ≤ (3 / 2 : ℝ) * complexKPWeight w sz a r γ :=
        le_trans (Complex.norm_log_one_add_half_le_self (hδ_half z hz))
          (mul_le_mul_of_nonneg_left (hδ_le_b z hz) (by norm_num))
      rw [Finset.sum_insert hγ, mul_add]
      calc
        ‖g' z + Complex.log (1 + δ z)‖ ≤ ‖g' z‖ + ‖Complex.log (1 + δ z)‖ := norm_add_le _ _
        _ ≤ (3 / 2 : ℝ) * ∑ x ∈ Λ', complexKPWeight w sz a r x +
            (3 / 2 : ℝ) * complexKPWeight w sz a r γ := add_le_add (hg'_bound z hz) hlog_le
        _ = (3 / 2 : ℝ) * complexKPWeight w sz a r γ +
            (3 / 2 : ℝ) * ∑ x ∈ Λ', complexKPWeight w sz a r x := add_comm _ _
    · -- 5. Real-axis value `g x = Real.log Z_R(x)` for `|x| ≤ r`
      intro x hx
      have hx_ball : (x : ℂ) ∈ closedBall 0 r := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      rcases hg'_real x hx with ⟨hZ'_pos, hg'_eq⟩
      let δR : ℝ := (x ^ sz γ * wR γ) *
        (polymerZ incompat (fun u => x ^ sz u * wR u) U_rem /
          polymerZ incompat (fun u => x ^ sz u * wR u) Λ')
      have hδ_eq_ofReal : δ (x : ℂ) = (δR : ℂ) := by
        dsimp only [δ, δR, w]
        rw [hreal_Z U_rem x, hreal_Z Λ' x]
        push_cast
        rfl
      have hδR_abs : |δR| ≤ 1 / 2 := by
        have := hδ_half (x : ℂ) hx_ball
        rw [hδ_eq_ofReal, Complex.norm_real, Real.norm_eq_abs] at this
        exact this
      have h1δR_pos : 0 < 1 + δR := by
        have := (abs_le.mp hδR_abs).1
        linarith
      have hZ_eq_mul : polymerZ incompat (fun u => x ^ sz u * wR u) (insert γ Λ') =
          polymerZ incompat (fun u => x ^ sz u * wR u) Λ' * (1 + δR) := by
        have hrecC := complexPolymerZ_recursion h_symm w sz hγ_mem (hrefl γ hγ_mem) (x : ℂ)
        rw [herase, hreal_Z (insert γ Λ') x, hreal_Z Λ' x, hreal_Z U_rem x] at hrecC
        have hrecR : polymerZ incompat (fun u => x ^ sz u * wR u) (insert γ Λ') =
            polymerZ incompat (fun u => x ^ sz u * wR u) Λ' +
            (x ^ sz γ * wR γ) * polymerZ incompat (fun u => x ^ sz u * wR u) U_rem := by
          dsimp only [w] at hrecC
          exact_mod_cast hrecC
        rw [hrecR]
        dsimp only [δR]
        field_simp [hZ'_pos.ne']
      refine ⟨hZ_eq_mul ▸ mul_pos hZ'_pos h1δR_pos, ?_⟩
      dsimp only [g]
      rw [hg'_eq, hδ_eq_ofReal]
      have h1δ_cast : (1 : ℂ) + (δR : ℂ) = ((1 + δR : ℝ) : ℂ) := by push_cast; rfl
      rw [h1δ_cast, ← Complex.ofReal_log h1δR_pos.le, ← Complex.ofReal_add,
        ← Real.log_mul hZ'_pos.ne' h1δR_pos.ne', ← hZ_eq_mul]

-- ============================================================================
-- Section 4: Cauchy Coefficient Estimate & Exponential Total-Size Tail Bound
-- ============================================================================

/-- `n`-th Taylor coefficient of `g : ℂ → ℂ` at `0`: `c_n = (n!)⁻¹ * iteratedDeriv n g 0`. -/
def taylorCoeff (g : ℂ → ℂ) (n : ℕ) : ℂ :=
  ((n.factorial : ℂ)⁻¹) * iteratedDeriv n g 0

/-- **Cauchy's Coefficient Inequality at `0`:**
If `g` is holomorphic on `closedBall 0 r` (`r > 0`) and `‖g z‖ ≤ M` on `closedBall 0 r`,
then `‖taylorCoeff g n‖ ≤ M / r ^ n` for every `n : ℕ`. -/
theorem norm_taylorCoeff_le {g : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (closedBall 0 r))
    (hM : ∀ z ∈ closedBall 0 r, ‖g z‖ ≤ M) (n : ℕ) :
    ‖taylorCoeff g n‖ ≤ M / r ^ n := by
  have hdiff : DiffContOnCl ℂ g (ball 0 r) :=
    (hg.mono closure_ball_subset_closedBall).diffContOnCl
  have hderiv : ‖iteratedDeriv n g 0‖ ≤ (n.factorial : ℝ) * M / r ^ n :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hdiff
      (fun z hz => hM z (sphere_subset_closedBall hz))
  unfold taylorCoeff
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  calc
    (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n g 0‖
      ≤ (n.factorial : ℝ)⁻¹ * ((n.factorial : ℝ) * M / r ^ n) :=
        mul_le_mul_of_nonneg_left hderiv (inv_nonneg.mpr hfac_pos.le)
    _ = M / r ^ n := by field_simp [hfac_pos.ne']

/-- **Power Series Convergence at `z ∈ ball 0 r`:**
`HasSum (fun n => taylorCoeff g n * z ^ n) (g z)` whenever `g` is holomorphic on `closedBall 0 r`. -/
theorem hasSum_taylorCoeff {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (closedBall 0 r)) {z : ℂ} (hz : z ∈ ball 0 r) :
    HasSum (fun n => taylorCoeff g n * z ^ n) (g z) := by
  let rNN : ℝ≥0 := ⟨r, hr.le⟩
  have hrNN : (0 : ℝ≥0) < rNN := hr
  have hps : HasFPowerSeriesOnBall g (cauchyPowerSeries g 0 rNN) 0 rNN :=
    hg.hasFPowerSeriesOnBall hrNN
  have hz' : z ∈ Metric.eball (0 : ℂ) (rNN : ENNReal) := by
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_eball, edist_zero_right, enorm_lt_coe]
    exact hz
  have hsum := hps.hasSum hz'
  simp only [zero_add] at hsum
  refine hsum.congr_fun fun n => ?_
  have hfac := hps.factorial_smul (1 : ℂ) n
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul] at hfac
  have hterm : cauchyPowerSeries g 0 rNN n (fun _ => z) =
      z ^ n • cauchyPowerSeries g 0 rNN n (fun _ => (1 : ℂ)) := by
    have hsmul := (cauchyPowerSeries g 0 rNN n).map_smul_univ (fun _ : Fin n => z) (fun _ => (1 : ℂ))
    simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_fin] at hsmul
    exact hsmul
  rw [hterm, smul_eq_mul, mul_comm]
  unfold taylorCoeff
  rw [← hfac, nsmul_eq_mul]
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfac_ne]

/-- **MAIN THEOREM 3 (Cauchy Exponential Total-Size Tail Bound):**
If `g : ℂ → ℂ` is holomorphic on `closedBall 0 r` with `1 < r`, `0 ≤ M`, and
`∀ z ∈ closedBall 0 r, ‖g z‖ ≤ M`, then for EVERY cutoff `N : ℕ`:
  `‖g 1 - ∑ n ∈ Finset.range (N + 1), taylorCoeff g n‖ ≤ M / (r ^ N * (r - 1))`. -/
theorem cauchy_taylor_tail_bound {g : ℂ → ℂ} {r M : ℝ} (hr : 1 < r) (_hM0 : 0 ≤ M)
    (hg : DifferentiableOn ℂ g (closedBall 0 r))
    (hM : ∀ z ∈ closedBall 0 r, ‖g z‖ ≤ M) (N : ℕ) :
    ‖g 1 - ∑ n ∈ Finset.range (N + 1), taylorCoeff g n‖ ≤ M / (r ^ N * (r - 1)) := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have h1_ball : (1 : ℂ) ∈ ball 0 r := by
    simpa [Metric.mem_ball, dist_zero_right] using hr
  have hsum1 : HasSum (taylorCoeff g) (g 1) := by
    simpa using hasSum_taylorCoeff hr0 hg h1_ball
  have htail : HasSum (fun k => taylorCoeff g (k + (N + 1)))
      (g 1 - ∑ n ∈ Finset.range (N + 1), taylorCoeff g n) :=
    (hasSum_nat_add_iff (N + 1)).mpr (by simpa [sub_add_cancel] using hsum1)
  have hr_inv_lt : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hr_inv_nonneg : 0 ≤ r⁻¹ := inv_nonneg.mpr hr0.le
  have hgeom : HasSum (fun k : ℕ => (M / r ^ (N + 1)) * (r⁻¹) ^ k)
      ((M / r ^ (N + 1)) * (1 - r⁻¹)⁻¹) :=
    (hasSum_geometric_of_lt_one hr_inv_nonneg hr_inv_lt).mul_left _
  have hterm_le : ∀ k : ℕ, ‖taylorCoeff g (k + (N + 1))‖ ≤ (M / r ^ (N + 1)) * (r⁻¹) ^ k := by
    intro k
    have h1 := norm_taylorCoeff_le hr0 hg hM (k + (N + 1))
    have h2 : M / r ^ (k + (N + 1)) = (M / r ^ (N + 1)) * (r⁻¹) ^ k := by
      rw [pow_add, inv_pow]
      field_simp [hr0.ne']
    rwa [h2] at h1
  have hsum_norm : Summable (fun k => ‖taylorCoeff g (k + (N + 1))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeom.summable
  have hle : ‖g 1 - ∑ n ∈ Finset.range (N + 1), taylorCoeff g n‖ ≤
      (M / r ^ (N + 1)) * (1 - r⁻¹)⁻¹ := by
    rw [← htail.tsum_eq]
    calc
      ‖∑' k, taylorCoeff g (k + (N + 1))‖ ≤ ∑' k, ‖taylorCoeff g (k + (N + 1))‖ :=
        norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' k, (M / r ^ (N + 1)) * (r⁻¹) ^ k :=
        hsum_norm.tsum_le_tsum hterm_le hgeom.summable
      _ = (M / r ^ (N + 1)) * (1 - r⁻¹)⁻¹ := hgeom.tsum_eq
  have hr_sub_pos : 0 < r - 1 := sub_pos.mpr hr
  have halg : (M / r ^ (N + 1)) * (1 - r⁻¹)⁻¹ = M / (r ^ N * (r - 1)) := by
    have h1r : (1 : ℝ) - r⁻¹ = (r - 1) / r := by field_simp [hr0.ne']
    rw [h1r, inv_div, pow_succ]
    field_simp [hr0.ne', hr_sub_pos.ne']
  rwa [halg] at hle

-- ============================================================================
-- Section 5: Composed Complex KP + Cauchy Tail Bound (General & `PerPlaq S R`)
-- ============================================================================

/-- **MAIN THEOREM 4 (General Complex KP Holomorphic `log Z` & Exponential Total-Size Tail):**
For ANY finite polymer system `(incompat, wR, sz, Λ)` satisfying `ComplexKPCondition` at
radius `1 < r`, with `incompat` symmetric, reflexive on `Λ`, and `1 ≤ sz γ` on `Λ`:
- `polymerZ incompat wR Λ > 0`, and
- There exists a holomorphic `g : ℂ → ℂ` on `closedBall 0 r` with
  `Complex.exp (g z) = complexPolymerZ incompat (fun γ => (wR γ : ℂ)) sz Λ z`, `g 0 = 0`,
  `g 1 = (Real.log (polymerZ incompat wR Λ) : ℂ)`, and for EVERY cutoff `N : ℕ`:
    `|Real.log (polymerZ incompat wR Λ) - (∑ n ∈ Finset.range (N + 1), taylorCoeff g n).re|`
    `  ≤ ((3 / 2) * ∑ γ ∈ Λ, r ^ (sz γ) * |wR γ| * exp (a γ)) / (r ^ N * (r - 1))`. -/
theorem complex_kp_holomorphic_log_and_cauchy_tail {P : Type*} [DecidableEq P]
    {incompat : P → P → Prop} [DecidableRel incompat]
    (h_symm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (wR : P → ℝ) (sz : P → ℕ) (a : P → ℝ) {r : ℝ} (hr : 1 < r) (Λ : Finset P)
    (hrefl : ∀ γ ∈ Λ, incompat γ γ)
    (hsz : ∀ γ ∈ Λ, 1 ≤ sz γ)
    (hkp : ComplexKPCondition incompat (fun γ => (wR γ : ℂ)) sz a r Λ) :
    0 < polymerZ incompat wR Λ ∧
    ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (closedBall 0 r) ∧
      (∀ z ∈ closedBall 0 r,
        Complex.exp (g z) = complexPolymerZ incompat (fun γ => (wR γ : ℂ)) sz Λ z) ∧
      g 0 = 0 ∧
      g 1 = (Real.log (polymerZ incompat wR Λ) : ℂ) ∧
      ∀ N : ℕ,
        |Real.log (polymerZ incompat wR Λ) -
          (∑ n ∈ Finset.range (N + 1), taylorCoeff g n).re| ≤
          ((3 / 2 : ℝ) * ∑ γ ∈ Λ, r ^ sz γ * |wR γ| * Real.exp (a γ)) /
            (r ^ N * (r - 1)) := by
  have hr0 : 0 ≤ r := (lt_trans zero_lt_one hr).le
  rcases exists_holomorphic_log_complexPolymerZ_ofReal h_symm wR sz a hr0 Λ hrefl hsz hkp with
    ⟨g, hg_diff, hg_exp, hg_zero, hg_bound, hg_real⟩
  have h1_le : |(1 : ℝ)| ≤ r := by simpa using hr.le
  rcases hg_real 1 h1_le with ⟨hZ_pos, hg1⟩
  have hZ_eq : polymerZ incompat (fun γ => (1 : ℝ) ^ sz γ * wR γ) Λ = polymerZ incompat wR Λ := by
    simp only [one_pow, one_mul]
  rw [hZ_eq] at hZ_pos hg1
  have hM_eq :
      ((3 / 2 : ℝ) * ∑ γ ∈ Λ, complexKPWeight (fun γ => (wR γ : ℂ)) sz a r γ) =
      (3 / 2 : ℝ) * ∑ γ ∈ Λ, r ^ sz γ * |wR γ| * Real.exp (a γ) := by
    congr 1
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp [complexKPWeight, Complex.norm_real, Real.norm_eq_abs]
  have hM0 : 0 ≤ (3 / 2 : ℝ) * ∑ γ ∈ Λ, r ^ sz γ * |wR γ| * Real.exp (a γ) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun γ _ =>
      mul_nonneg (mul_nonneg (pow_nonneg hr0 _) (abs_nonneg _)) (Real.exp_pos _).le)
  refine ⟨hZ_pos, g, hg_diff, hg_exp, hg_zero, by simpa using hg1, fun N => ?_⟩
  have htail := cauchy_taylor_tail_bound hr hM0 hg_diff (fun z hz => hM_eq ▸ hg_bound z hz) N
  have hre_eq : Real.log (polymerZ incompat wR Λ) -
      (∑ n ∈ Finset.range (N + 1), taylorCoeff g n).re =
      (g 1 - ∑ n ∈ Finset.range (N + 1), taylorCoeff g n).re := by
    have h1 : (g 1).re = Real.log (polymerZ incompat wR Λ) := by
      have hg1' : g 1 = (Real.log (polymerZ incompat wR Λ) : ℂ) := by simpa using hg1
      rw [hg1', Complex.ofReal_re]
    simp [h1]
  rw [hre_eq]
  exact le_trans (Complex.abs_re_le_norm _) htail

/-- **MAIN THEOREM 5 (Periodic 4D `SU(2)` Wilson `log(Z_per / c₀^|Λ|)` Cauchy Tail Beyond `R - 2`):**
Composes `SU2PeriodicPolymerPartition.perWilsonZ_div_c0_pow_eq_polymerZ` with
`complex_kp_holomorphic_log_and_cauchy_tail` at cutoff `N = R - 2`, assuming
the periodic condition `hkp` at a radius `r > 1`. -/
theorem perWilsonZ_log_cauchy_tail_bound (S : SpatialSlice) (R : ℕ) [NeZero R]
    [DecidableEq (Plaq (perSrc S R) (perDst S R))]
    [DecidableRel (perPolymerIncompat S R)]
    (hp0 : Function.Injective S.p0) (Λ : Finset (PerPlaq S R)) (β : ℝ)
    (a : Finset (PerPlaq S R) → ℝ) {r : ℝ} (hr : 1 < r)
    (hkp : ComplexKPCondition (perPolymerIncompat S R)
      (fun Γ => (perPolymerWeight S R β Γ : ℂ)) Finset.card a r (perPolymers S R Λ)) :
    0 < wilsonZ (prodHaar (PerLink S R) su2HaarOnSU2) β (Λ.image (perPlaqToPlaq S R)) /
        (wilsonCharCoeff β 0) ^ Λ.card ∧
    ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (closedBall 0 r) ∧
      (∀ z ∈ closedBall 0 r, Complex.exp (g z) = perComplexPolymerZ S R β Λ z) ∧
      g 0 = 0 ∧
      g 1 = (Real.log (wilsonZ (prodHaar (PerLink S R) su2HaarOnSU2) β
          (Λ.image (perPlaqToPlaq S R)) / (wilsonCharCoeff β 0) ^ Λ.card) : ℂ) ∧
      |Real.log (wilsonZ (prodHaar (PerLink S R) su2HaarOnSU2) β
          (Λ.image (perPlaqToPlaq S R)) / (wilsonCharCoeff β 0) ^ Λ.card) -
        (∑ n ∈ Finset.range ((R - 2) + 1), taylorCoeff g n).re| ≤
        ((3 / 2 : ℝ) * ∑ Γ ∈ perPolymers S R Λ,
          r ^ Γ.card * |perPolymerWeight S R β Γ| * Real.exp (a Γ)) /
          (r ^ (R - 2) * (r - 1)) := by
  have hrefl : ∀ Γ ∈ perPolymers S R Λ, perPolymerIncompat S R Γ Γ := by
    intro Γ hΓ
    have hne := ((mem_perPolymers_iff S R Λ Γ).mp hΓ).2.2
    rcases perSupportLinks_nonempty hne with ⟨ℓ, hℓ⟩
    exact Finset.not_disjoint_iff.mpr ⟨ℓ, hℓ, hℓ⟩
  have hsz : ∀ Γ ∈ perPolymers S R Λ, 1 ≤ Γ.card := fun Γ hΓ =>
    Finset.one_le_card.mpr ((mem_perPolymers_iff S R Λ Γ).mp hΓ).2.2
  rcases complex_kp_holomorphic_log_and_cauchy_tail (incompat := perPolymerIncompat S R)
      (fun _ _ h => perPolymerIncompat_symm S R h)
      (perPolymerWeight S R β) Finset.card a hr (perPolymers S R Λ) hrefl hsz hkp with
    ⟨hZ_pos, g, hg_diff, hg_exp, hg_zero, hg1, htail⟩
  have hZ_eq := perWilsonZ_div_c0_pow_eq_polymerZ S R hp0 Λ β
  rw [← hZ_eq] at hZ_pos hg1 htail
  exact ⟨hZ_pos, g, hg_diff, hg_exp, hg_zero, hg1, htail (R - 2)⟩

end MathIR.YM.ComplexKPCauchyTail

#print axioms MathIR.YM.ComplexKPCauchyTail.complexPolymerZ_recursion
#print axioms MathIR.YM.ComplexKPCauchyTail.complex_kp_inductive_ratio_bound
#print axioms MathIR.YM.ComplexKPCauchyTail.exists_holomorphic_log_complexPolymerZ_ofReal
#print axioms MathIR.YM.ComplexKPCauchyTail.norm_taylorCoeff_le
#print axioms MathIR.YM.ComplexKPCauchyTail.hasSum_taylorCoeff
#print axioms MathIR.YM.ComplexKPCauchyTail.cauchy_taylor_tail_bound
#print axioms MathIR.YM.ComplexKPCauchyTail.complex_kp_holomorphic_log_and_cauchy_tail
#print axioms MathIR.YM.ComplexKPCauchyTail.perWilsonZ_log_cauchy_tail_bound
