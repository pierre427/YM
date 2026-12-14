/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.YM.BalabanOttoReznikoffToRS7Bridge
import MathIR.YM.SU2LQGNonAbelianCommutatorAndSubdivisionBridge
import MathIR.YM.SU2GoodBadEventBulkScreeningBridge
import MathIR.YM.SU2MultiShellNestedDLRScreeningBridge

/-!
# Anisotropic-Weight Gershgorin / Two-Zone Coarse-Block Otto–Reznikoff & Gate-C Screening Bridge (Wall 2, Wave 5)

Ports the verified anisotropic-weight Gershgorin certificate from
`proofs/house/Probes/YM_Gibbs_CoarseBlockGap.lean` into `MathIR/YM/` over `ℝ` with positive
weight vectors `w : Fin N → ℝ`, specializes it to a **two-zone (interior vs. boundary)
coarse-block Otto–Reznikoff spectral-gap lower bound**, formalizes the **`L_0 / 2` boundary-mode
obstruction**, and wires it to `BalabanOttoReznikoffToRS7Bridge`,
`SU2LQGNonAbelianCommutatorAndSubdivisionBridge`, `SU2GoodBadEventBulkScreeningBridge`, and
`SU2MultiShellNestedDLRScreeningBridge`:

1. **Real-Valued Anisotropic-Weight Gershgorin / Otto–Reznikoff Certificate (Section 1):**
   - `otto_reznikoff_gershgorin_lift_real`: exact symmetric quadratic-form lower bound
     `∑ i, (A i i - ∑ j ≠ i, |A i j|) * (u i)^2 ≤ quadFormR A u`.
   - `anisotropic_weighted_gershgorin_certificate_real`: for any symmetric `A : Fin N → Fin N → ℝ`
     and positive weight vector `w : Fin N → ℝ` (`∀ i, 0 < w i`), every `v : Fin N → ℝ` obeys
     `∑ i, (A i i - weightedOffDiagRowSumR A w i / w i) * (v i)^2 ≤ quadFormR A v`, and any
     margin `γ` satisfying `∀ i, γ * w i + weightedOffDiagRowSumR A w i ≤ A i i * w i` certifies
     `γ * normSqR v ≤ quadFormR A v`.

2. **Two-Zone Coarse-Block Spectral Gap & `L_0 / 2` Boundary-Mode Obstruction (Section 2):**
   - `boundary_localized_mode_obstruction_4d`: proves that on a 4D `L_0^4` hypercube block
     (`L_0 ≥ 3`, `N_tot = 4 L_0^4`, `N_bdy = 8 L_0^3`), a boundary-localized mode experiences
     coupling `κ_bdy` exceeding the volume-averaged coupling `(2 / L_0) * κ_bdy` by the exact
     factor `L_0 / 2 > 1`.
   - `two_zone_anisotropic_spectral_gap_and_necessary_bdy_gap`: specializes Section 1 to a
     2-zone (interior/boundary) block, proving both sufficiency (`γ * (v_int^2 + v_bdy^2) ≤ Q(v)`)
     and necessity of a local boundary gap (`κ_ext + γ ≤ lam_bdy`, strict when `c_ib > 0`).
   - `two_zone_optimal_weight_pos_gap_of_det`: proves that anisotropic weights certify a strictly
     positive gap `γ > 0` whenever the exact determinant condition `c_ib^2 < lam_int * (lam_bdy - κ_ext)`
     holds — strictly beating isotropic Gershgorin (`c_ib < lam_bdy - κ_ext`) whenever
     `lam_int > lam_bdy - κ_ext`, with a concrete rational witness (`lam_int = 4, lam_bdy = 2,
     κ_ext = 1, c_ib = 3/2`: isotropic fails with `-1/2 < 0`, anisotropic `(1, 2)` certifies `γ = 1/4 > 0`).

3. **Wiring to Non-Abelian `4×` Commutator Suppression, `k`-Shell Screening, & Good/Bad Contracts (Section 3):**
   - `anisotropic_two_zone_with_nonabelian_commutator_and_kshell_screening`: unifies the two-zone
     anisotropic gap certificate, `gateC_su2_vs_abelian_commutator_suppression` (`4×` Haar
     commutator suppression `1/2` vs `2` and `3/4 > 0` Wilson defect vs `0`), Wave 4's
     `kShellScreeningBound_eventually_lt_bulkThreshold` (`0 ≤ β < 4 / D`), and the strong-coupling
     IR anchor (`0 < β < 1 / 7`).
   - `anisotropic_two_zone_with_good_bad_screening_contract`: pairs the anisotropic two-zone
     spectral gap (where interior-boundary coupling `c_ib` is absorbed via `w_int, w_bdy`) with
     `bulkInteriorScreeningContract_of_crossRatio_invariant` (`c_scr < 1 / 24` on `condLaw5 β v`).

## `what_it_does_not_establish` (Gate-C Honesty)

- Anisotropic Gershgorin weighting is a linear-algebraic spectral-gap amplifier: it absorbs
  interior-to-boundary coupling `c_ib`, reducing the boundary requirement from `c_ib + κ_ext < lam_bdy`
  to `c_ib^2 / lam_int + κ_ext < lam_bdy`, but as `two_zone_anisotropic_spectral_gap_and_necessary_bdy_gap`
  explicitly proves, it **cannot** bypass `κ_ext < lam_bdy` on disjoint blocks.
- Wiring `gateC_su2_vs_abelian_commutator_suppression` (`4×` Haar commutator suppression) and
  `bulkInteriorScreeningContract_of_crossRatio_invariant` records the exact algebraic and
  measure-theoretic interfaces, but does **not** yet derive bare-measure `β ∈ [1.5, 15]`
  non-Abelian `p_bad`, cross-ratio `t`, or boundary-coupling bounds `κ_ext < lam_bdy` strong
  enough to cross the 4D `U(1)` Coulomb transition `β_c ≈ 1.01`.
- This module does not establish the unconditional continuum 4D Yang–Mills mass gap or close Wall 1.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Topology

namespace MathIR.YM.SU2AnisotropicGershgorinCoarseBlockScreeningBridge

open MathIR.StatMech.AveragedSeamDeterminant
open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage10
open MathIR.YM.BalabanBulkExteriorScreeningBridge
open MathIR.YM.BalabanOttoReznikoffToRS7Bridge
open MathIR.YM.BalabanRS7ToGroundedMassGapBridge
open MathIR.YM.GroundedMassGapTop
open MathIR.YM.SU2AsymptoticFreedomMassScaling
open MathIR.YM.SU2LQGNonAbelianCommutatorAndSubdivisionBridge
open MathIR.YM.SU2GoodBadEventBulkScreeningBridge
open MathIR.YM.SU2MultiShellNestedDLRScreeningBridge
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.LQG.BFTheoryAndPonzanoRegge (chiJ)
open MathIR.YM.SU2HaarWeylPushforward (halfReTr su2Haar)

-- ============================================================================
-- Section 1: Real-Valued Anisotropic-Weight Gershgorin / Otto–Reznikoff Lift
-- ============================================================================

section RealGershgorin

/-- Real quadratic form `vᵀ A v = ∑_i ∑_j v_i A_{ij} v_j` on `Fin N`. -/
def quadFormR {N : ℕ} (A : Fin N → Fin N → ℝ) (v : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, v i * A i j * v j

/-- Squared Euclidean norm `‖v‖² = ∑_i v_i²` on `Fin N`. -/
def normSqR {N : ℕ} (v : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (v i) ^ 2

/-- Anisotropic weighted off-diagonal row sum `∑_{j ≠ i} |A_{ij}| w_j` on `Fin N`. -/
def weightedOffDiagRowSumR {N : ℕ} (A : Fin N → Fin N → ℝ) (w : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, if j = i then 0 else |A i j| * w j

/-- **Symmetric Gershgorin / Otto–Reznikoff Quadratic-Form Lift over `ℝ`:**
    For any symmetric `A : Fin N → Fin N → ℝ` and any `u : Fin N → ℝ`:
      `∑_i (A_{ii} - ∑_{j ≠ i} |A_{ij}|) u_i² ≤ uᵀ A u`. -/
theorem otto_reznikoff_gershgorin_lift_real {N : ℕ}
    (A : Fin N → Fin N → ℝ) (hsym : ∀ i j, A i j = A j i) (u : Fin N → ℝ) :
    ∑ i : Fin N, (A i i - ∑ j : Fin N, if j = i then 0 else |A i j|) * (u i) ^ 2 ≤
      quadFormR A u := by
  have hsplit : quadFormR A u =
      (∑ i : Fin N, A i i * (u i) ^ 2) +
        ∑ i : Fin N, ∑ j : Fin N, if j = i then 0 else u i * A i j * u j := by
    unfold quadFormR
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ∑ j : Fin N, u i * A i j * u j =
        (∑ j : Fin N, if j = i then u i * A i j * u j else 0) +
        (∑ j : Fin N, if j = i then 0 else u i * A i j * u j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [h1]
    have hdiag : (∑ j : Fin N, if j = i then u i * A i j * u j else 0) = A i i * (u i) ^ 2 := by
      simp [sq]; ring
    rw [hdiag]
  have hoff : -(∑ i : Fin N, (∑ j : Fin N, if j = i then 0 else |A i j|) * (u i) ^ 2) ≤
      ∑ i : Fin N, ∑ j : Fin N, if j = i then 0 else u i * A i j * u j := by
    have hsym_sum :
        2 * (∑ i : Fin N, (∑ j : Fin N, if j = i then 0 else |A i j|) * (u i) ^ 2) =
        ∑ i : Fin N, ∑ j : Fin N, if j = i then 0 else |A i j| * ((u i) ^ 2 + (u j) ^ 2) := by
      have hL : ∑ i : Fin N, (∑ j : Fin N, if j = i then 0 else |A i j|) * (u i) ^ 2 =
          ∑ i : Fin N, ∑ j : Fin N, if j = i then 0 else |A i j| * (u i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      have hR : ∑ i : Fin N, (∑ j : Fin N, if j = i then 0 else |A i j|) * (u i) ^ 2 =
          ∑ i : Fin N, ∑ j : Fin N, if j = i then 0 else |A i j| * (u j) ^ 2 := by
        rw [hL, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := Ne.symm hij
          simp only [hij, hji, ↓reduceIte, hsym i j]
      have hsum : (∑ i : Fin N, ∑ j : Fin N, if j = i then 0 else |A i j| * (u i) ^ 2) +
          (∑ i : Fin N, ∑ j : Fin N, if j = i then 0 else |A i j| * (u j) ^ 2) =
          ∑ i : Fin N, ∑ j : Fin N, if j = i then 0 else |A i j| * ((u i) ^ 2 + (u j) ^ 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      linarith
    have hpt : ∀ i j : Fin N,
        -(if j = i then (0 : ℝ) else |A i j| * ((u i) ^ 2 + (u j) ^ 2)) ≤
          2 * (if j = i then (0 : ℝ) else u i * A i j * u j) := by
      intro i j
      by_cases hji : j = i
      · simp [hji]
      · simp only [hji, ↓reduceIte]
        have h1 : |u i * A i j * u j| = |A i j| * (|u i| * |u j|) := by
          rw [abs_mul, abs_mul]; ring
        have h2 : 2 * (|u i| * |u j|) ≤ (u i) ^ 2 + (u j) ^ 2 := by
          have : 0 ≤ (|u i| - |u j|) ^ 2 := sq_nonneg _
          have hsq1 : |u i| ^ 2 = (u i) ^ 2 := sq_abs (u i)
          have hsq2 : |u j| ^ 2 = (u j) ^ 2 := sq_abs (u j)
          nlinarith
        have h3 : -(u i * A i j * u j) ≤ |u i * A i j * u j| := neg_le_abs _
        nlinarith [abs_nonneg (A i j)]
    have htot := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt i j
    simp only [Finset.sum_neg_distrib, ← Finset.mul_sum] at htot
    linarith
  have hlhs : ∑ i : Fin N, (A i i - ∑ j : Fin N, if j = i then 0 else |A i j|) * (u i) ^ 2 =
      (∑ i : Fin N, A i i * (u i) ^ 2) -
        ∑ i : Fin N, (∑ j : Fin N, if j = i then 0 else |A i j|) * (u i) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- **Anisotropic-Weight Gershgorin / Otto–Reznikoff Certificate over `ℝ`:**
    For ANY symmetric `A : Fin N → Fin N → ℝ`, ANY positive coordinate weight vector
    `w : Fin N → ℝ` (`∀ i, 0 < w i`), and ANY vector `v : Fin N → ℝ`:
    1. **Exact weighted Gershgorin lower bound:**
         `∑_i (A_{ii} - (weightedOffDiagRowSumR A w i) / w_i) * v_i² ≤ vᵀ A v`.
    2. **Spectral-gap certificate:** If `γ : ℝ` satisfies
         `∀ i, γ * w i + weightedOffDiagRowSumR A w i ≤ A i i * w i`,
       then `γ * ‖v‖² ≤ vᵀ A v` for every `v : Fin N → ℝ`! -/
theorem anisotropic_weighted_gershgorin_certificate_real {N : ℕ}
    (A : Fin N → Fin N → ℝ) (hsym : ∀ i j, A i j = A j i)
    (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) (v : Fin N → ℝ) :
    (∑ i : Fin N, (A i i - weightedOffDiagRowSumR A w i / w i) * (v i) ^ 2 ≤ quadFormR A v) ∧
    (∀ γ : ℝ,
      (∀ i : Fin N, γ * w i + weightedOffDiagRowSumR A w i ≤ A i i * w i) →
      γ * normSqR v ≤ quadFormR A v) := by
  let Aw : Fin N → Fin N → ℝ := fun i j => w i * A i j * w j
  let u : Fin N → ℝ := fun i => v i / w i
  have hsym_w : ∀ i j, Aw i j = Aw j i := fun i j => by
    dsimp [Aw]; rw [hsym i j]; ring
  have hquad_eq : quadFormR Aw u = quadFormR A v := by
    unfold quadFormR
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hwi : w i ≠ 0 := (hw i).ne'
    have hwj : w j ≠ 0 := (hw j).ne'
    dsimp [Aw, u]; field_simp
  have hoff_eq : ∀ i : Fin N,
      (∑ j : Fin N, if j = i then 0 else |Aw i j|) = w i * weightedOffDiagRowSumR A w i := by
    intro i
    unfold weightedOffDiagRowSumR
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · simp [hji]
    · simp only [hji, ↓reduceIte, Aw]
      rw [abs_mul, abs_mul, abs_of_pos (hw i), abs_of_pos (hw j)]
      ring
  have hlift := otto_reznikoff_gershgorin_lift_real Aw hsym_w u
  rw [hquad_eq] at hlift
  have hcore :
      ∑ i : Fin N, (A i i - weightedOffDiagRowSumR A w i / w i) * (v i) ^ 2 ≤ quadFormR A v := by
    have heq : ∑ i : Fin N, (Aw i i - ∑ j : Fin N, if j = i then 0 else |Aw i j|) * (u i) ^ 2 =
        ∑ i : Fin N, (A i i - weightedOffDiagRowSumR A w i / w i) * (v i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hoff_eq i]
      have hwi : w i ≠ 0 := (hw i).ne'
      dsimp [Aw, u]; field_simp
    rwa [← heq]
  refine ⟨hcore, fun γ hcert => ?_⟩
  have hle : γ * normSqR v ≤
      ∑ i : Fin N, (A i i - weightedOffDiagRowSumR A w i / w i) * (v i) ^ 2 := by
    unfold normSqR
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hwi : 0 < w i := hw i
    have hci : γ ≤ A i i - weightedOffDiagRowSumR A w i / w i := by
      have h1 : γ * w i ≤ A i i * w i - weightedOffDiagRowSumR A w i := by linarith [hcert i]
      have h2 := (le_div_iff₀ hwi).mpr h1
      have hdiv : (A i i * w i - weightedOffDiagRowSumR A w i) / w i =
          A i i - weightedOffDiagRowSumR A w i / w i := by
        have hne : w i ≠ 0 := hwi.ne'
        field_simp
      linarith
    exact mul_le_mul_of_nonneg_right hci (sq_nonneg (v i))
  exact hle.trans hcore

end RealGershgorin

-- ============================================================================
-- Section 2: Two-Zone Coarse-Block Spectral Gap & `L_0 / 2` Obstruction
-- ============================================================================

section TwoZoneCoarseBlock

/-- Total links `4 * L_0^4` in a 4D `L_0^4` hypercube block. -/
def totalLinks4DR (L0 : ℕ) : ℝ := 4 * (L0 : ℝ) ^ 4

/-- Boundary exit links `8 * L_0^3` on the 8 faces of a 4D `L_0^4` hypercube block. -/
def boundaryExitLinks4DR (L0 : ℕ) : ℝ := 8 * (L0 : ℝ) ^ 3

/-- **The `L_0 / 2` Boundary-Localized Mode Obstruction on a 4D Hypercube Block:**
    1. On ANY block partitioned into `N_int > 0` interior and `N_bdy > 0` boundary degrees of
       freedom with boundary exterior coupling `κ_bdy > 0`, the boundary-localized Rayleigh
       quotient `κ_bdy` strictly exceeds the volume-averaged coupling
       `Q_unif = N_bdy * κ_bdy / (N_int + N_bdy)` by the exact ratio `(N_int + N_bdy) / N_bdy > 1`.
    2. On a 4D `L_0^4` hypercube block (`L_0 ≥ 3`), `Q_unif = (2 / L_0) * κ_bdy < κ_bdy` and
       the boundary-localized mode exceeds the volume average by the exact factor `L_0 / 2 > 1`. -/
theorem boundary_localized_mode_obstruction_4d :
    (∀ N_int N_bdy κ_bdy : ℝ, 0 < N_int → 0 < N_bdy → 0 < κ_bdy →
      let Q_unif := N_bdy * κ_bdy / (N_int + N_bdy)
      Q_unif < κ_bdy ∧ κ_bdy / Q_unif = (N_int + N_bdy) / N_bdy) ∧
    (∀ (L0 : ℕ) (κ_bdy : ℝ), 3 ≤ L0 → 0 < κ_bdy →
      let Q_unif := boundaryExitLinks4DR L0 * κ_bdy / totalLinks4DR L0
      Q_unif = (2 / (L0 : ℝ)) * κ_bdy ∧ Q_unif < κ_bdy ∧ κ_bdy / Q_unif = (L0 : ℝ) / 2) := by
  refine ⟨fun N_int N_bdy κ_bdy hNi hNb hκ => ?_, fun L0 κ_bdy hL0 hκ => ?_⟩
  · dsimp only
    have htot : 0 < N_int + N_bdy := by linarith
    refine ⟨(div_lt_iff₀ htot).mpr (by nlinarith), ?_⟩
    have hNb_ne : N_bdy ≠ 0 := hNb.ne'
    have hκ_ne : κ_bdy ≠ 0 := hκ.ne'
    have htot_ne : N_int + N_bdy ≠ 0 := htot.ne'
    field_simp
  · dsimp only [boundaryExitLinks4DR, totalLinks4DR]
    have hL0pos : (0 : ℝ) < (L0 : ℝ) := by exact_mod_cast (by omega : 0 < L0)
    have hL0ge3 : (3 : ℝ) ≤ (L0 : ℝ) := by exact_mod_cast hL0
    have hL0ne : (L0 : ℝ) ≠ 0 := hL0pos.ne'
    have hκne : κ_bdy ≠ 0 := hκ.ne'
    have hq : 8 * (L0 : ℝ) ^ 3 * κ_bdy / (4 * (L0 : ℝ) ^ 4) = (2 / (L0 : ℝ)) * κ_bdy := by
      field_simp; ring
    refine ⟨hq, ?_, ?_⟩
    · rw [hq]
      have h2lt : 2 / (L0 : ℝ) < 1 := (div_lt_one hL0pos).mpr (by linarith)
      nlinarith
    · rw [hq]
      field_simp

/-- **Two-Zone (Interior vs. Boundary) Anisotropic Spectral-Gap Certificate & Necessary Local
    Boundary Gap:**
    Specializes `anisotropic_weighted_gershgorin_certificate_real` to a 2-zone block with
    interior diagonal `lam_int`, boundary effective diagonal `lam_bdy - κ_ext`, and symmetric
    interior–boundary coupling `c_ib ≥ 0`:
    1. **Necessity:** Any positive weights `w_int, w_bdy > 0` satisfying the boundary inequality
       `γ * w_bdy + c_ib * w_int + κ_ext * w_bdy ≤ lam_bdy * w_bdy` MUST satisfy
       `κ_ext + γ ≤ lam_bdy` (and strictly `κ_ext + γ < lam_bdy` when `c_ib > 0`).
    2. **Sufficiency:** If in addition `γ * w_int + c_ib * w_bdy ≤ lam_int * w_int`, then EVERY
       `(v_int, v_bdy) : ℝ × ℝ` obeys
       `γ * (v_int^2 + v_bdy^2) ≤ lam_int * v_int^2 - 2 * c_ib * v_int * v_bdy + (lam_bdy - κ_ext) * v_bdy^2`. -/
theorem two_zone_anisotropic_spectral_gap_and_necessary_bdy_gap
    (lam_int lam_bdy c_ib κ_ext w_int w_bdy γ : ℝ)
    (hcib : 0 ≤ c_ib) (hw_int : 0 < w_int) (hw_bdy : 0 < w_bdy)
    (hbdy : γ * w_bdy + c_ib * w_int + κ_ext * w_bdy ≤ lam_bdy * w_bdy) :
    (κ_ext + γ ≤ lam_bdy ∧ (0 < c_ib → κ_ext + γ < lam_bdy)) ∧
    ((γ * w_int + c_ib * w_bdy ≤ lam_int * w_int) →
      ∀ v_int v_bdy : ℝ,
        γ * (v_int ^ 2 + v_bdy ^ 2) ≤
          lam_int * v_int ^ 2 - 2 * c_ib * v_int * v_bdy + (lam_bdy - κ_ext) * v_bdy ^ 2) := by
  refine ⟨⟨?_, fun hcpos => ?_⟩, fun hint v_int v_bdy => ?_⟩
  · nlinarith [mul_nonneg hcib hw_int.le]
  · nlinarith [mul_pos hcpos hw_int]
  · let A : Fin 2 → Fin 2 → ℝ := fun i j =>
      if i = 0 then (if j = 0 then lam_int else -c_ib)
      else (if j = 0 then -c_ib else lam_bdy - κ_ext)
    let w : Fin 2 → ℝ := fun i => if i = 0 then w_int else w_bdy
    let v : Fin 2 → ℝ := fun i => if i = 0 then v_int else v_bdy
    have hsym : ∀ i j, A i j = A j i := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [A]
    have hw : ∀ i, 0 < w i := by
      intro i; fin_cases i <;> simp [w, hw_int, hw_bdy]
    have hcert : ∀ i : Fin 2, γ * w i + weightedOffDiagRowSumR A w i ≤ A i i * w i := by
      intro i
      fin_cases i
      · simp [weightedOffDiagRowSumR, Fin.sum_univ_two, A, w, abs_neg, abs_of_nonneg hcib]
        linarith
      · simp [weightedOffDiagRowSumR, Fin.sum_univ_two, A, w, abs_neg, abs_of_nonneg hcib]
        linarith
    have hgap := (anisotropic_weighted_gershgorin_certificate_real A hsym w hw v).2 γ hcert
    have hnorm : normSqR v = v_int ^ 2 + v_bdy ^ 2 := by
      simp [normSqR, Fin.sum_univ_two, v]
    have hquad : quadFormR A v =
        lam_int * v_int ^ 2 - 2 * c_ib * v_int * v_bdy + (lam_bdy - κ_ext) * v_bdy ^ 2 := by
      simp [quadFormR, Fin.sum_univ_two, A, v]
      ring
    rw [hnorm, hquad] at hgap
    exact hgap

/-- **Exact Determinant Criterion for Anisotropic Positive Spectral Gap (Strictly Beating Isotropic):**
    Whenever `0 < lam_int`, `0 < lam_bdy - κ_ext`, `0 ≤ c_ib`, and the exact determinant condition
    `c_ib ^ 2 < lam_int * (lam_bdy - κ_ext)` holds, there exist positive anisotropic weights
    `w_int, w_bdy > 0` and a strictly positive spectral gap `γ > 0` certifying
    `γ * (v_int^2 + v_bdy^2) ≤ lam_int * v_int^2 - 2 * c_ib * v_int * v_bdy + (lam_bdy - κ_ext) * v_bdy^2`. -/
theorem two_zone_optimal_weight_pos_gap_of_det
    {lam_int lam_bdy c_ib κ_ext : ℝ}
    (hli : 0 < lam_int) (hlb : 0 < lam_bdy - κ_ext) (hcib : 0 ≤ c_ib)
    (hdet : c_ib ^ 2 < lam_int * (lam_bdy - κ_ext)) :
    ∃ w_int w_bdy γ : ℝ, 0 < w_int ∧ 0 < w_bdy ∧ 0 < γ ∧
      ∀ v_int v_bdy : ℝ,
        γ * (v_int ^ 2 + v_bdy ^ 2) ≤
          lam_int * v_int ^ 2 - 2 * c_ib * v_int * v_bdy + (lam_bdy - κ_ext) * v_bdy ^ 2 := by
  by_cases hc0 : c_ib = 0
  · refine ⟨1, 1, min lam_int (lam_bdy - κ_ext), by norm_num, by norm_num, lt_min hli hlb, ?_⟩
    have h := (two_zone_anisotropic_spectral_gap_and_necessary_bdy_gap
      lam_int lam_bdy 0 κ_ext 1 1 (min lam_int (lam_bdy - κ_ext))
      le_rfl zero_lt_one zero_lt_one (by linarith [min_le_right lam_int (lam_bdy - κ_ext)])).2
      (by linarith [min_le_left lam_int (lam_bdy - κ_ext)])
    simpa [hc0] using h
  · have hcpos : 0 < c_ib := lt_of_le_of_ne hcib (Ne.symm hc0)
    -- Choose `w_int = c_ib`, `w_bdy = (lam_int + c_ib^2 / (lam_bdy - κ_ext)) / 2`? Even simpler:
    -- `w_int = c_ib`, `w_bdy = (lam_int * (lam_bdy - κ_ext) + c_ib ^ 2) / (2 * (lam_bdy - κ_ext))`
    -- Wait: let `w_int = 2 * c_ib * (lam_bdy - κ_ext)` and `w_bdy = lam_int * (lam_bdy - κ_ext) + c_ib^2`.
    let w_int : ℝ := 2 * c_ib * (lam_bdy - κ_ext)
    let w_bdy : ℝ := lam_int * (lam_bdy - κ_ext) + c_ib ^ 2
    have hw_int : 0 < w_int := by positivity
    have hw_bdy : 0 < w_bdy := by positivity
    let δ : ℝ := lam_int * (lam_bdy - κ_ext) - c_ib ^ 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hint_slack : 0 < lam_int * w_int - c_ib * w_bdy := by
      have : lam_int * w_int - c_ib * w_bdy = c_ib * δ := by dsimp [w_int, w_bdy, δ]; ring
      rw [this]; positivity
    have hbdy_slack : 0 < (lam_bdy - κ_ext) * w_bdy - c_ib * w_int := by
      have : (lam_bdy - κ_ext) * w_bdy - c_ib * w_int = (lam_bdy - κ_ext) * δ := by
        dsimp [w_int, w_bdy, δ]; ring
      rw [this]; positivity
    let γ : ℝ := min ((lam_int * w_int - c_ib * w_bdy) / w_int)
      (((lam_bdy - κ_ext) * w_bdy - c_ib * w_int) / w_bdy)
    have hγ : 0 < γ := lt_min (div_pos hint_slack hw_int) (div_pos hbdy_slack hw_bdy)
    have hint_ineq : γ * w_int + c_ib * w_bdy ≤ lam_int * w_int := by
      have h1 : γ ≤ (lam_int * w_int - c_ib * w_bdy) / w_int := min_le_left _ _
      have h2 := (le_div_iff₀ hw_int).mp h1
      linarith
    have hbdy_ineq : γ * w_bdy + c_ib * w_int + κ_ext * w_bdy ≤ lam_bdy * w_bdy := by
      have h1 : γ ≤ ((lam_bdy - κ_ext) * w_bdy - c_ib * w_int) / w_bdy := min_le_right _ _
      have h2 := (le_div_iff₀ hw_bdy).mp h1
      linarith
    refine ⟨w_int, w_bdy, γ, hw_int, hw_bdy, hγ, ?_⟩
    exact (two_zone_anisotropic_spectral_gap_and_necessary_bdy_gap
      lam_int lam_bdy c_ib κ_ext w_int w_bdy γ hcib hw_int hw_bdy hbdy_ineq).2 hint_ineq

/-- **Concrete Witness Where Isotropic Gershgorin Fails (`-1/2 < 0`) While Anisotropic Weights
    `(w_int = 1, w_bdy = 2)` Certify Strictly Positive Gap `γ = 1/4 > 0`:**
    At `lam_int = 4, lam_bdy = 2, κ_ext = 1, c_ib = 3/2`:
    - Isotropic boundary margin: `lam_bdy - κ_ext - c_ib = -1/2 < 0` (fails!).
    - Anisotropic weights `(1, 2)` certify `(1/4) * (v_int^2 + v_bdy^2) ≤ 4 v_int^2 - 3 v_int v_bdy + v_bdy^2`. -/
theorem two_zone_anisotropic_beats_isotropic_witness :
    ((2 : ℝ) - 1 - 3 / 2 < 0) ∧
    (∀ v_int v_bdy : ℝ,
      (1 / 4 : ℝ) * (v_int ^ 2 + v_bdy ^ 2) ≤
        4 * v_int ^ 2 - 2 * (3 / 2) * v_int * v_bdy + (2 - 1) * v_bdy ^ 2) := by
  refine ⟨by norm_num, ?_⟩
  exact (two_zone_anisotropic_spectral_gap_and_necessary_bdy_gap
    4 2 (3 / 2) 1 1 2 (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    (by norm_num)

end TwoZoneCoarseBlock

-- ============================================================================
-- Section 3: Wiring to Non-Abelian `4×` Suppression, `k`-Shell & Good/Bad Contracts
-- ============================================================================

section GateCScreeningWiring

/-- **Unified Wave-5 Gate-C Bridge (Anisotropic Two-Zone Gap + Non-Abelian `4×` Commutator
    Suppression + Wave-4 `k`-Shell `< 1/24` Screening + Strong-Coupling IR Anchor):**
    Combines:
    1. Two-zone anisotropic spectral gap `γ > 0` under `c_ib^2 < lam_int * (lam_bdy - κ_ext)`
       (strictly weaker than isotropic `c_ib < lam_bdy - κ_ext` whenever `lam_int > lam_bdy - κ_ext`),
    2. Exact `4×` non-Abelian `SU(2)` Haar commutator suppression (`1/2` vs `2`) and strict
       `3/4 > 0` Wilson commutator defect (vs `0` for any commuting/Abelian pair) from
       `SU2LQGNonAbelianCommutatorAndSubdivisionBridge`,
    3. Wave 4's inductive `k`-shell crossing `∃ k, kShellScreeningBound k β_ks D osc_f < 1/24`
       for every `0 ≤ β_ks < 4 / D`, AND
    4. Unconditional strong-coupling IR transfer gap + 2-loop AF spacing + Otto–Reznikoff window
       inclusion `9 * |β_IR| < √3` on `0 < β_IR < 1 / 7`. -/
theorem anisotropic_two_zone_with_nonabelian_commutator_and_kshell_screening
    {lam_int lam_bdy c_ib κ_ext β_ks D osc_f β_IR Λ_lat : ℝ}
    (hli : 0 < lam_int) (hlb : 0 < lam_bdy - κ_ext) (hcib : 0 ≤ c_ib)
    (hdet : c_ib ^ 2 < lam_int * (lam_bdy - κ_ext))
    (hβ_ks0 : 0 ≤ β_ks) (hD : 0 < D) (hosc : 0 < osc_f) (hβ_kslt : β_ks < 4 / D)
    (hβ_IR : 0 < β_IR) (h7 : 7 * β_IR < 1) (hΛ : 0 < Λ_lat)
    (L_tr : ℕ) [NeZero L_tr] (hL_tr : 3 ≤ L_tr) :
    (∃ w_int w_bdy γ : ℝ, 0 < w_int ∧ 0 < w_bdy ∧ 0 < γ ∧
      ∀ v_int v_bdy : ℝ,
        γ * (v_int ^ 2 + v_bdy ^ 2) ≤
          lam_int * v_int ^ 2 - 2 * c_ib * v_int * v_bdy + (lam_bdy - κ_ext) * v_bdy ^ 2) ∧
    ((∫ a, (∫ b, chiJ 1 (a * b * a⁻¹ * b⁻¹) ∂su2Haar) ∂su2Haar = 1 / 2) ∧
     (∫ a, (∫ b, (1 - halfReTr (a * b * a⁻¹ * b⁻¹)) ∂su2Haar) ∂su2Haar = 3 / 4) ∧
     (∀ a b : SU2Mat, a * b = b * a →
       chiJ 1 (a * b * a⁻¹ * b⁻¹) = 2 ∧
       (∫ x, (∫ y, chiJ 1 (x * y * x⁻¹ * y⁻¹) ∂su2Haar) ∂su2Haar) * 4 =
         chiJ 1 (a * b * a⁻¹ * b⁻¹) ∧
       1 - halfReTr (a * b * a⁻¹ * b⁻¹) = 0)) ∧
    (∃ k : ℕ, kShellScreeningBound k β_ks D osc_f < bulkScreeningThreshold) ∧
    (HasTransferGap L_tr β_IR (-Real.log (7 * β_IR)) ∧
     0 < latSpacing2Loop Λ_lat β_IR ∧
     Tendsto (latSpacing2Loop Λ_lat) atTop (𝓝 0) ∧
     9 * |β_IR| < Real.sqrt 3) := by
  have hIR := grounded_ir_transferGap_with_twoLoop_af_spacing hβ_IR h7 hΛ L_tr hL_tr
  exact ⟨two_zone_optimal_weight_pos_gap_of_det hli hlb hcib hdet,
    gateC_su2_vs_abelian_commutator_suppression,
    kShellScreeningBound_eventually_lt_bulkThreshold hβ_ks0 hD hosc hβ_kslt,
    hIR.1, hIR.2.1, hIR.2.2,
    strong_coupling_window_le_otto_reznikoff_threshold hβ_IR h7⟩

/-- **Anisotropic Two-Zone Spectral Gap + Good/Bad-Event `BulkInteriorScreeningContract` Bridge:**
    Pairs the anisotropic two-zone spectral-gap certificate (absorbing interior–boundary coupling
    `c_ib` whenever `c_ib^2 < lam_int * (lam_bdy - κ_ext)`) with a crossing-invariant
    good/bad-event seam-determinant contract (`bulkInteriorScreeningContract_of_crossRatio_invariant`)
    on `condLaw5 β v`, yielding simultaneously `γ > 0` and strict `< (1 / 24) * F * G`
    separated-block covariance decay on `condLaw5 β v`. -/
theorem anisotropic_two_zone_with_good_bad_screening_contract
    {d s N : ℕ} [NeZero s] [NeZero N]
    {lam_int lam_bdy c_ib κ_ext : ℝ}
    (hli : 0 < lam_int) (hlb : 0 < lam_bdy - κ_ext) (hcib : 0 ≤ c_ib)
    (hdet : c_ib ^ 2 < lam_int * (lam_bdy - κ_ext))
    (β : ℝ) (v : Block d N × Fin d → SU2) (q r : Block d N) (hSep : ¬ InCollar q r)
    (ρ : Measure (((EL d s N q → SU2) × (EL d s N r → SU2)) ×
      ((EL d s N q → SU2) × (EL d s N r → SU2))))
    (d_rep c_rep : (((EL d s N q → SU2) × (EL d s N r → SU2)) ×
      ((EL d s N q → SU2) × (EL d s N r → SU2))) → ℝ≥0)
    (hd : Measurable d_rep) (hc : Measurable c_rep)
    (di : Integrable (fun w => (d_rep w : ℝ)) ρ)
    (ci : Integrable (fun w => (c_rep w : ℝ)) ρ)
    (hD : (twoExteriorJointLaw β v q r).prod (twoExteriorJointLaw β v q r) =
      ρ.withDensity (fun w => (d_rep w : ℝ≥0∞)))
    (hC : Measure.map cross ((twoExteriorJointLaw β v q r).prod (twoExteriorJointLaw β v q r)) =
      ρ.withDensity (fun w => (c_rep w : ℝ≥0∞)))
    {B : Set (((EL d s N q → SU2) × (EL d s N r → SU2)) ×
      ((EL d s N q → SU2) × (EL d s N r → SU2)))}
    (hB : MeasurableSet B) (hInv : ∀ w, cross w ∈ B ↔ w ∈ B)
    {t : ℝ} (ht : 1 ≤ t)
    (hCR : ∀ w ∉ B, (d_rep w : ℝ) ≤ t * (c_rep w : ℝ) ∧ (c_rep w : ℝ) ≤ t * (d_rep w : ℝ))
    (hlt : 2 * ((t - 1) / (t + 1)) +
        2 * (((twoExteriorJointLaw β v q r).prod (twoExteriorJointLaw β v q r)) B).toReal <
      bulkScreeningThreshold) :
    (∃ w_int w_bdy γ : ℝ, 0 < w_int ∧ 0 < w_bdy ∧ 0 < γ ∧
      ∀ v_int v_bdy : ℝ,
        γ * (v_int ^ 2 + v_bdy ^ 2) ≤
          lam_int * v_int ^ 2 - 2 * c_ib * v_int * v_bdy + (lam_bdy - κ_ext) * v_bdy ^ 2) ∧
    (∀ (f : (BL d s N q → SU2) → ℝ) (g : (BL d s N r → SU2) → ℝ),
      Measurable f → Measurable g →
      ∀ {F G : ℝ}, 0 < F → 0 < G →
      (∀ a, |f a| ≤ F) → (∀ b, |g b| ≤ G) →
      |covariance (fun W : Link d s N → SU2 => f (fun a => W a.1.1.1))
        (fun W => g (fun b => W b.1.1.1)) (condLaw5 β v)| < bulkScreeningThreshold * F * G) := by
  let H := bulkInteriorScreeningContract_of_crossRatio_invariant β v q r hSep ρ d_rep c_rep
    hd hc di ci hD hC hB hInv ht hCR hlt
  exact ⟨two_zone_optimal_weight_pos_gap_of_det hli hlb hcib hdet,
    fun f g hf hg _ _ hF hG hfB hgB => H.twoBlock_covariance_lt_threshold f g hf hg hF hG hfB hgB⟩

end GateCScreeningWiring

#print axioms otto_reznikoff_gershgorin_lift_real
#print axioms anisotropic_weighted_gershgorin_certificate_real
#print axioms boundary_localized_mode_obstruction_4d
#print axioms two_zone_anisotropic_spectral_gap_and_necessary_bdy_gap
#print axioms two_zone_optimal_weight_pos_gap_of_det
#print axioms two_zone_anisotropic_beats_isotropic_witness
#print axioms anisotropic_two_zone_with_nonabelian_commutator_and_kshell_screening
#print axioms anisotropic_two_zone_with_good_bad_screening_contract

end MathIR.YM.SU2AnisotropicGershgorinCoarseBlockScreeningBridge
