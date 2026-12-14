/-
  MathIR/YM/SU2PeriodicKPWideWindowBridge.lean
  --------------------------------------------
  Wider strong-coupling window for the periodic complex Kotecký–Preiss condition (crossover memo
  C, fix I1; radio scope seq 3735).  (`leanprover/lean4:v4.32.0`, Mathlib.)

  `SU2PeriodicKPInstantiation.perKPBeta0 r = 1/(3200 r e⁶)` loses a factor `e⁵` in the estimate
  `exp(5β)·e ≤ e⁶` (valid for `β ≤ 1`, while the window itself forces `β ≤ 10⁻⁶`) and a factor
  `≈ 2` in the geometric-series margin `q ≤ 1/2`.  Here the SAME proof (same rooted-cluster count
  `400^{k−1}`, same activity bound `ρ(β) ≤ 4β e^{5β}`) is run with `β ≤ 1/5` and `q ≤ 9/10`.

  Results (KERNEL-CHECKED):
  * `perKPBeta1 r = 9/(16000 r e²)` (≈ 7.6·10⁻⁵ at `r = 1`), `perKPBeta1_pos`,
    `perKPBeta0_le_perKPBeta1` (the old window is contained in the new one; ratio `1.8 e⁴ ≈ 98`).
  * `sum_rooted_perComplexKPWeight_le_wide`: rooted KP sum `≤ 9/400` on the new window.
  * `per_complex_kp_condition_wide`: the periodic complex KP condition on the new window, for any
    slice with injective `p0` and degree bounds `(6, 4)` (in particular `spatialTorus3D L`).

  classification: derived_lemma.  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - The downstream modules (pressure error, strong-coupling DF assembly) still use `perKPBeta0`;
    re-instantiating them on `perKPBeta1` (with the volume constant `9/400` in place of `1/200`)
    is not done here.
  - A sharper rooted-cluster count (`(eD)^k` instead of `(D²)^{k−1}`) would gain a further ≈ 7×;
    not done.  Using `β ≤ perKPBeta1 r` itself instead of `β ≤ 1/5` in the `e^{5β+1}` estimate
    would gain a further ≈ e (about 2.7×); not done.  Nothing here concerns the crossover regime; the window is still deep strong
    coupling (`β ≲ 10⁻⁴`).
-/
import MathIR.YM.SU2PeriodicKPInstantiationBridge

set_option autoImplicit false

open scoped BigOperators
open Metric
open MathIR.YM.KoteckyPreissPolymerConvergence
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.SU2ProductHaarWilsonAreaLaw
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2MultiPlaquetteHaarPolymer
open MathIR.YM.SU2MultiBlockChessboardLargeFieldPolymer
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PeriodicCylinderClusterLift
open MathIR.YM.SU2PeriodicReverseClusterLift
open MathIR.YM.SU2PeriodicPolymerPartition
open MathIR.YM.ComplexKPCauchyTail
open MathIR.YM.SU2PeriodicKPInstantiation

namespace MathIR.YM.SU2PeriodicKPWideWindow

/-- Wider strong-coupling threshold `β₁(r) = 9 / (16000 r e²)`. -/
noncomputable def perKPBeta1 (r : ℝ) : ℝ := 9 / (16000 * r * Real.exp 2)

theorem perKPBeta1_pos {r : ℝ} (hr : 0 < r) : 0 < perKPBeta1 r := by
  unfold perKPBeta1; positivity

/-- The old window is contained in the new one. -/
theorem perKPBeta0_le_perKPBeta1 {r : ℝ} (hr : 0 < r) : perKPBeta0 r ≤ perKPBeta1 r := by
  unfold perKPBeta0 perKPBeta1
  have he2 : 0 < Real.exp 2 := Real.exp_pos 2
  have he : Real.exp 2 ≤ Real.exp 6 := Real.exp_le_exp.mpr (by norm_num)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ 16000 * r)]

lemma perKPBeta1_le_fifth {r : ℝ} (hr : 1 ≤ r) : perKPBeta1 r ≤ 1 / 5 := by
  unfold perKPBeta1
  have he : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

lemma four_hundred_mul_r_rho_exp_le_nine_tenths {r β : ℝ} (hr : 1 ≤ r)
    (hβ0 : 0 ≤ β) (hβle : β ≤ perKPBeta1 r) :
    400 * r * su2SpinSummedRho β * Real.exp 1 ≤ 9 / 10 := by
  have hβ5 : β ≤ 1 / 5 := le_trans hβle (perKPBeta1_le_fifth hr)
  have hrho : su2SpinSummedRho β ≤ 4 * β * Real.exp (5 * β) := su2SpinSummedRho_le_linear hβ0
  have hexp : Real.exp (5 * β) * Real.exp 1 ≤ Real.exp 2 := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  calc
    400 * r * su2SpinSummedRho β * Real.exp 1
      ≤ 400 * r * (4 * β * Real.exp (5 * β)) * Real.exp 1 := by
        have h1 := mul_le_mul_of_nonneg_left hrho (by positivity : 0 ≤ 400 * r)
        exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos 1).le
    _ = 1600 * r * β * (Real.exp (5 * β) * Real.exp 1) := by ring
    _ ≤ 1600 * r * β * Real.exp 2 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ 1600 * r * perKPBeta1 r * Real.exp 2 := by
        have h1 := mul_le_mul_of_nonneg_left hβle (by positivity : 0 ≤ 1600 * r)
        exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos 2).le
    _ = 9 / 10 := by
        unfold perKPBeta1
        field_simp [hr0.ne', (Real.exp_pos 2).ne']
        norm_num

lemma geom_sum_le_ten {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 9 / 10) (N : ℕ) :
    ∑ j ∈ Finset.range N, q ^ j ≤ 10 := by
  have hq1 : q ≠ 1 := by intro h; rw [h] at hq; norm_num at hq
  rw [geom_sum_eq hq1]
  have hden : 0 < 1 - q := by linarith
  have hqN : 0 ≤ q ^ N := pow_nonneg hq0 N
  rw [show (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) by
    rw [← neg_sub, ← neg_sub (1 : ℝ) q, neg_div_neg_eq]]
  rw [div_le_iff₀ hden]
  nlinarith

/-- Rooted periodic complex KP sum bound: for every root `p₀`, `1 ≤ r`, and `0 ≤ β ≤ perKPBeta1 r`,
`∑ Γ ∈ (perPolymers S R Λ).filter (p₀ ∈ ·), r^|Γ| * |K(β, Γ)| * exp |Γ| ≤ 9 / 400`. -/
theorem sum_rooted_perComplexKPWeight_le_wide {S : SpatialSlice} {R : ℕ} [NeZero R]
    (hp0 : Function.Injective S.p0)
    (hsite : ∀ v : S.Site, (sliceSiteEdges S v).card ≤ 6)
    (hedge : ∀ e : S.Edge, (sliceEdgePlaqs S e).card ≤ 4)
    (Λ : Finset (PerPlaq S R)) (p₀ : PerPlaq S R) {r β : ℝ}
    (hr : 1 ≤ r) (hβ0 : 0 ≤ β) (hβle : β ≤ perKPBeta1 r) :
    ∑ Γ ∈ (perPolymers S R Λ).filter (fun Γ => p₀ ∈ Γ),
        complexKPWeight (fun Δ => (perPolymerWeight S R β Δ : ℂ)) Finset.card
          (fun Δ => (Δ.card : ℝ)) r Γ ≤ 9 / 400 := by
  classical
  let q : ℝ := 400 * r * su2SpinSummedRho β * Real.exp 1
  have hr0 : 0 ≤ r := le_trans zero_le_one hr
  have hq0 : 0 ≤ q := by
    dsimp only [q]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr0) (su2SpinSummedRho_nonneg β))
      (Real.exp_pos 1).le
  have hqle : q ≤ 9 / 10 := four_hundred_mul_r_rho_exp_le_nine_tenths hr hβ0 hβle
  -- Partition rooted polymers by size `k ∈ Finset.Icc 1 Λ.card`
  let F := (perPolymers S R Λ).filter (fun Γ => p₀ ∈ Γ)
  have hF_eq : F = (Finset.Icc 1 Λ.card).biUnion
      (fun k => (perPolymers S R Λ).filter (fun Γ => p₀ ∈ Γ ∧ Γ.card = k)) := by
    ext Γ
    simp only [F, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨hΓ, hp₀⟩
      have hsub := ((mem_perPolymers_iff S R Λ Γ).mp hΓ).1
      have hne := ((mem_perPolymers_iff S R Λ Γ).mp hΓ).2.2
      exact ⟨Γ.card, ⟨Finset.one_le_card.mpr hne, Finset.card_le_card hsub⟩, hΓ, hp₀, rfl⟩
    · rintro ⟨k, _, hΓ, hp₀, _⟩
      exact ⟨hΓ, hp₀⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 Λ.card : Set ℕ)
      (fun k => (perPolymers S R Λ).filter (fun Γ => p₀ ∈ Γ ∧ Γ.card = k)) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro Γ h₁ h₂
    simp only [Finset.mem_filter] at h₁ h₂
    exact hne (h₁.2.2.symm.trans h₂.2.2)
  rw [show ((perPolymers S R Λ).filter fun Γ => p₀ ∈ Γ) = F from rfl, hF_eq,
    Finset.sum_biUnion hdisj]
  -- Bound each size-`k` slice by `(1 / 400) * q ^ k`
  have hslice : ∀ k ∈ Finset.Icc 1 Λ.card,
      ∑ Γ ∈ (perPolymers S R Λ).filter (fun Γ => p₀ ∈ Γ ∧ Γ.card = k),
          complexKPWeight (fun Δ => (perPolymerWeight S R β Δ : ℂ)) Finset.card
            (fun Δ => (Δ.card : ℝ)) r Γ ≤ (1 / 400 : ℝ) * q ^ k := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hterm : ∀ Γ ∈ (perPolymers S R Λ).filter (fun Γ => p₀ ∈ Γ ∧ Γ.card = k),
        complexKPWeight (fun Δ => (perPolymerWeight S R β Δ : ℂ)) Finset.card
          (fun Δ => (Δ.card : ℝ)) r Γ ≤ (r * su2SpinSummedRho β * Real.exp 1) ^ k := by
      intro Γ hΓ
      have hcard : Γ.card = k := (Finset.mem_filter.mp hΓ).2.2
      unfold complexKPWeight
      dsimp only
      rw [Complex.norm_real, Real.norm_eq_abs, hcard]
      have hact := abs_perPolymerWeight_le S R hp0 β Γ
      rw [hcard] at hact
      have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
        rw [← Real.exp_nat_mul]; ring_nf
      rw [hexp, mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hact (pow_nonneg hr0 k)) (pow_nonneg (Real.exp_pos 1).le k)
    have hcnt : (((perPolymers S R Λ).filter (fun Γ => p₀ ∈ Γ ∧ Γ.card = k)).card : ℝ) ≤
        (400 : ℝ) ^ (k - 1) := by
      exact_mod_cast per_rooted_clusters_card_le hsite hedge Λ p₀ hk1
    calc
      ∑ Γ ∈ (perPolymers S R Λ).filter (fun Γ => p₀ ∈ Γ ∧ Γ.card = k),
          complexKPWeight (fun Δ => (perPolymerWeight S R β Δ : ℂ)) Finset.card
            (fun Δ => (Δ.card : ℝ)) r Γ
        ≤ ∑ _Γ ∈ (perPolymers S R Λ).filter (fun Γ => p₀ ∈ Γ ∧ Γ.card = k),
            (r * su2SpinSummedRho β * Real.exp 1) ^ k := Finset.sum_le_sum hterm
      _ = (((perPolymers S R Λ).filter (fun Γ => p₀ ∈ Γ ∧ Γ.card = k)).card : ℝ) *
            (r * su2SpinSummedRho β * Real.exp 1) ^ k := by simp
      _ ≤ (400 : ℝ) ^ (k - 1) * (r * su2SpinSummedRho β * Real.exp 1) ^ k :=
          mul_le_mul_of_nonneg_right hcnt
            (pow_nonneg (mul_nonneg (mul_nonneg hr0 (su2SpinSummedRho_nonneg β))
              (Real.exp_pos 1).le) k)
      _ = (1 / 400 : ℝ) * q ^ k := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk1
          dsimp only [q]
          rw [show 1 + m - 1 = m by omega, show 1 + m = m + 1 by omega]
          rw [pow_succ, mul_pow, mul_pow, mul_pow]
          ring
  -- Sum the geometric series `∑_{k=1}^{|Λ|} (1 / 400) * q ^ k ≤ (1 / 400) * (q * 10) ≤ 9 / 400`
  have hgeom_sum : ∑ k ∈ Finset.Icc 1 Λ.card, (1 / 400 : ℝ) * q ^ k ≤ 9 / 400 := by
    rw [← Finset.mul_sum]
    have hshift : ∑ k ∈ Finset.Icc 1 Λ.card, q ^ k = q * ∑ j ∈ Finset.range Λ.card, q ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun k => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ h
        dsimp only at h
        rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk.1
        rw [show 1 + m - 1 = m by omega, show 1 + m = m + 1 by omega, pow_succ, mul_comm]
    rw [hshift]
    have h2 : ∑ j ∈ Finset.range Λ.card, q ^ j ≤ 10 := geom_sum_le_ten hq0 hqle Λ.card
    have hS0 : 0 ≤ ∑ j ∈ Finset.range Λ.card, q ^ j := Finset.sum_nonneg fun j _ => pow_nonneg hq0 j
    nlinarith
  exact le_trans (Finset.sum_le_sum hslice) hgeom_sum

/-- **MAIN THEOREM 1 (Unconditional Periodic Complex KP Verification):**
For ANY spatial slice `S` with injective `S.p0` and degree bounds `(6, 4)` (in particular
`spatialTorus3D L` for every `L ≥ 1`), EVERY `R ≥ 1`, EVERY `Λ : Finset (PerPlaq S R)`,
EVERY `r ≥ 1`, and EVERY `0 ≤ β ≤ perKPBeta1 r`:
  `ComplexKPCondition (perPolymerIncompat S R) (perPolymerWeight S R β · : ℂ) Finset.card (·.card : ℝ) r (perPolymers S R Λ)`. -/
theorem per_complex_kp_condition_wide {S : SpatialSlice} {R : ℕ} [NeZero R]
    [DecidableRel (perPolymerIncompat S R)]
    (hp0 : Function.Injective S.p0)
    (hsite : ∀ v : S.Site, (sliceSiteEdges S v).card ≤ 6)
    (hedge : ∀ e : S.Edge, (sliceEdgePlaqs S e).card ≤ 4)
    (Λ : Finset (PerPlaq S R)) {r β : ℝ}
    (hr : 1 ≤ r) (hβ0 : 0 ≤ β) (hβle : β ≤ perKPBeta1 r) :
    ComplexKPCondition (perPolymerIncompat S R)
      (fun Γ => (perPolymerWeight S R β Γ : ℂ)) Finset.card
      (fun Γ => (Γ.card : ℝ)) r (perPolymers S R Λ) := by
  classical
  have hr0 : 0 ≤ r := le_trans zero_le_one hr
  intro Γ _
  -- Every `Γ' ∈ incompatNbhd (perPolymerIncompat S R) (perPolymers S R Λ) Γ` contains some
  -- `q ∈ Γ.biUnion (fun p => insert p (perPlaqNbrs S R p))`.
  let roots : Finset (PerPlaq S R) := Γ.biUnion fun p => insert p (perPlaqNbrs S R p)
  have hnbhd_sub : incompatNbhd (perPolymerIncompat S R) (perPolymers S R Λ) Γ ⊆
      roots.biUnion fun q => (perPolymers S R Λ).filter (fun Γ' => q ∈ Γ') := by
    intro Γ' hΓ'
    simp only [incompatNbhd, perPolymerIncompat, Finset.mem_filter, Finset.not_disjoint_iff] at hΓ'
    rcases hΓ' with ⟨hΓ'poly, ℓ, hℓΓ, hℓΓ'⟩
    rcases Finset.mem_biUnion.mp hℓΓ with ⟨p, hpΓ, hℓp⟩
    rcases Finset.mem_biUnion.mp hℓΓ' with ⟨q, hqΓ', hℓq⟩
    refine Finset.mem_biUnion.mpr ⟨q, ?_, Finset.mem_filter.mpr ⟨hΓ'poly, hqΓ'⟩⟩
    refine Finset.mem_biUnion.mpr ⟨p, hpΓ, ?_⟩
    by_cases hqp : q = p
    · subst hqp; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem ((mem_perPlaqNbrs_iff S R p q).mpr
        ⟨hqp, Finset.not_disjoint_iff.mpr ⟨ℓ, hℓp, hℓq⟩⟩)
  have hroots_card : roots.card ≤ 21 * Γ.card := by
    calc
      roots.card ≤ ∑ p ∈ Γ, (insert p (perPlaqNbrs S R p)).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Γ, 21 := by
          refine Finset.sum_le_sum fun p _ => ?_
          have h20 := perPlaqNbrs_card_le_twenty hsite hedge p
          exact le_trans (Finset.card_insert_le _ _) (by omega)
      _ = 21 * Γ.card := by simp [mul_comm]
  have hsum_biU := sum_biUnion_le roots
    (fun q => (perPolymers S R Λ).filter (fun Γ' => q ∈ Γ'))
    (fun Δ => complexKPWeight_nonneg (fun Δ => (perPolymerWeight S R β Δ : ℂ)) Finset.card
      (fun Δ => (Δ.card : ℝ)) hr0 Δ)
  calc
    ∑ Γ' ∈ incompatNbhd (perPolymerIncompat S R) (perPolymers S R Λ) Γ,
        complexKPWeight (fun Δ => (perPolymerWeight S R β Δ : ℂ)) Finset.card
          (fun Δ => (Δ.card : ℝ)) r Γ'
      ≤ ∑ Γ' ∈ roots.biUnion (fun q => (perPolymers S R Λ).filter (fun Δ => q ∈ Δ)),
          complexKPWeight (fun Δ => (perPolymerWeight S R β Δ : ℂ)) Finset.card
            (fun Δ => (Δ.card : ℝ)) r Γ' :=
        Finset.sum_le_sum_of_subset_of_nonneg hnbhd_sub
          fun Δ _ _ => complexKPWeight_nonneg _ _ _ hr0 Δ
    _ ≤ ∑ q ∈ roots, ∑ Γ' ∈ (perPolymers S R Λ).filter (fun Δ => q ∈ Δ),
          complexKPWeight (fun Δ => (perPolymerWeight S R β Δ : ℂ)) Finset.card
            (fun Δ => (Δ.card : ℝ)) r Γ' := hsum_biU
    _ ≤ ∑ _q ∈ roots, (9 / 400 : ℝ) :=
        Finset.sum_le_sum fun q _ => sum_rooted_perComplexKPWeight_le_wide hp0 hsite hedge Λ q hr hβ0 hβle
    _ = (roots.card : ℝ) * (9 / 400 : ℝ) := by simp
    _ ≤ (21 * (Γ.card : ℝ)) * (9 / 400 : ℝ) := by
        have hrc : (roots.card : ℝ) ≤ 21 * (Γ.card : ℝ) := by exact_mod_cast hroots_card
        exact mul_le_mul_of_nonneg_right hrc (by norm_num)
    _ ≤ (Γ.card : ℝ) := by
        have : (0 : ℝ) ≤ (Γ.card : ℝ) := Nat.cast_nonneg _
        linarith


/-- The total wide-window KP weight scales linearly in the number of plaquettes. -/
theorem sum_perComplexKPWeight_le_volume_wide {S : SpatialSlice} {R : ℕ} [NeZero R]
    (hp0 : Function.Injective S.p0)
    (hsite : ∀ v : S.Site, (sliceSiteEdges S v).card ≤ 6)
    (hedge : ∀ e : S.Edge, (sliceEdgePlaqs S e).card ≤ 4)
    (Λ : Finset (PerPlaq S R)) {r β : ℝ}
    (hr : 1 ≤ r) (hβ0 : 0 ≤ β) (hβle : β ≤ perKPBeta1 r) :
    ∑ Γ ∈ perPolymers S R Λ,
        r ^ Γ.card * |perPolymerWeight S R β Γ| * Real.exp (Γ.card : ℝ) ≤
      (Λ.card : ℝ) * (9 / 400) := by
  classical
  have hr0 : 0 ≤ r := le_trans zero_le_one hr
  have hsub : perPolymers S R Λ ⊆
      Λ.biUnion fun p => (perPolymers S R Λ).filter (fun Γ => p ∈ Γ) := by
    intro Γ hΓ
    rcases ((mem_perPolymers_iff S R Λ Γ).mp hΓ).2.2 with ⟨p, hpΓ⟩
    exact Finset.mem_biUnion.mpr
      ⟨p, ((mem_perPolymers_iff S R Λ Γ).mp hΓ).1 hpΓ, Finset.mem_filter.mpr ⟨hΓ, hpΓ⟩⟩
  have hrewrite : ∀ Γ : Finset (PerPlaq S R),
      r ^ Γ.card * |perPolymerWeight S R β Γ| * Real.exp (Γ.card : ℝ) =
        complexKPWeight (fun Δ => (perPolymerWeight S R β Δ : ℂ)) Finset.card
          (fun Δ => (Δ.card : ℝ)) r Γ := fun Γ => by
    simp [complexKPWeight, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [hrewrite]
  have hsum_biU := sum_biUnion_le Λ
    (fun p => (perPolymers S R Λ).filter (fun Γ => p ∈ Γ))
    (fun Δ => complexKPWeight_nonneg (fun Δ => (perPolymerWeight S R β Δ : ℂ)) Finset.card
      (fun Δ => (Δ.card : ℝ)) hr0 Δ)
  calc
    ∑ Γ ∈ perPolymers S R Λ,
        complexKPWeight (fun Δ => (perPolymerWeight S R β Δ : ℂ)) Finset.card
          (fun Δ => (Δ.card : ℝ)) r Γ
      ≤ ∑ Γ ∈ Λ.biUnion (fun p => (perPolymers S R Λ).filter (fun Δ => p ∈ Δ)),
          complexKPWeight (fun Δ => (perPolymerWeight S R β Δ : ℂ)) Finset.card
            (fun Δ => (Δ.card : ℝ)) r Γ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun Δ _ _ => complexKPWeight_nonneg _ _ _ hr0 Δ
    _ ≤ ∑ p ∈ Λ, ∑ Γ ∈ (perPolymers S R Λ).filter (fun Δ => p ∈ Δ),
          complexKPWeight (fun Δ => (perPolymerWeight S R β Δ : ℂ)) Finset.card
            (fun Δ => (Δ.card : ℝ)) r Γ := hsum_biU
    _ ≤ ∑ _p ∈ Λ, (9 / 400 : ℝ) :=
        Finset.sum_le_sum fun p _ => sum_rooted_perComplexKPWeight_le_wide hp0 hsite hedge Λ p hr hβ0 hβle
    _ = (Λ.card : ℝ) * (9 / 400) := by simp [div_eq_mul_inv]

end MathIR.YM.SU2PeriodicKPWideWindow

#print axioms MathIR.YM.SU2PeriodicKPWideWindow.perKPBeta0_le_perKPBeta1
#print axioms MathIR.YM.SU2PeriodicKPWideWindow.sum_rooted_perComplexKPWeight_le_wide
#print axioms MathIR.YM.SU2PeriodicKPWideWindow.per_complex_kp_condition_wide
#print axioms MathIR.YM.SU2PeriodicKPWideWindow.sum_perComplexKPWeight_le_volume_wide
