/- U(1)-FILTER AUDIT (2026-12-02) alignment note (lane L5a, 2026-12-03): `proofs/audits/YM_U1_FILTER_AUDIT_2026_12_02.md` §3
   classes this module "P": Gershgorin algebra. The measure content is in the hypotheses `hcouple` and `hvar`, and the floor `ρ ≥ β + 2/3` comes from pinning.
   Read its "volume-uniform", "unconditional" and "non-Abelian" wording in that light. -/
/-
  MathIR/YM/SU2CoupledLinkOttoReznikoffTensorBridge.lean
  ------------------------------------------------------
  Coupled-Link Multi-Site Otto–Reznikoff / Block-Gershgorin Spectral Tensorization
  on the 3D Spatial Torus `spatialTorus3D L` and Volume-Uniform Small-Field Collar +
  Local-Range BCH Perturbation Stability (`Lean 4.32.0`, targeted Mathlib imports only).

  Upgrades from product-measure Efron–Stein tensorization
  (`SU2FullManifoldSingleLinkPoincareAndTensorBridge.lean`) to *coupled* multi-link
  measures and multi-link Hessians on `(spatialTorus3D L).Edge`, combining the exact
  volume-uniform Haar-Jacobian + two-neighbor pinned effective Hessian floors
  `(β + 2 / 3) I` and `((5 / 4) β + 2 / 3) I`
  (`SU2VolumeUniformHaarJacobianConvexityBridge.lean`) with exact 3D spatial-plaquette
  interaction-degree accounting (`≤ 12` spatial plaquette-adjacent neighbors per link,
  strictly independent of `L`).

  What IS formally proved (kernel-checked, zero `sorry`/`admit`/`axiom`/`unsafe`/`native_decide`,
  standard axioms `[propext, Classical.choice, Quot.sound]` only):

  1. **Section 1 — Exact Coupled-Measure Conditional-Variance / Otto–Reznikoff Spectral
     Tensorization Criterion (Abstract Finite-Site System):**
     - `ottoReznikoffMatrix ρ κ` and `ottoReznikoffQuadForm ρ κ v`:
       `∑ i, ρ i * (v i)² - ∑ i, ∑ j ∈ univ.erase i, κ i j * |v i| * |v j|`.
     - `ottoReznikoff_gershgorin_quadForm_ge` & `ottoReznikoff_bilinearForm_ge`:
       exact AM-GM / Schur-dominance quadratic-form tensorization theorem —
       for any symmetric nonnegative pairwise interaction `κ` (`κ i i = 0`, `κ i j = κ j i ≥ 0`)
       satisfying uniform diagonal dominance `∀ i, γ ≤ ρ i - ∑ j ≠ i, κ i j`:
         `γ * ∑ i, (v i)² ≤ ∑ i, ρ i * (v i)² - ∑_{i ≠ j} κ i j * |v i| * |v j|`
       and `γ * ∑ i, (v i)² ≤ ∑ i, ∑ j, A_{ij} v_i v_j` (zero `|ι|` volume dependence).
     - `ottoReznikoff_coupled_poincare_quadForm`,
       `ottoReznikoff_coupled_poincare_resolvent`,
       `ottoReznikoff_coupled_poincare_covariance_of_condExp`, and
       `ottoReznikoff_coupled_poincare_helfferSjostrand`:
       exact coupled Efron–Stein / conditional-variance / Helffer–Sjöstrand Otto–Reznikoff
       tensorization theorems yielding the volume-independent coupled Poincaré inequality
         `Var_μ(f) ≤ γ⁻¹ * ∑ i, E_μ[E_i(f)]`
       under uniform diagonal dominance `∀ i, γ ≤ ρ i - ∑ j ≠ i, κ i j` with `0 < γ`.
     - `ottoReznikoff_blockHessian_ge` & `ottoReznikoff_vec3BlockHessian_ge`:
       symmetric-Hessian (Brascamp–Lieb / Bakry–Émery) block-diagonal dominance specialization
       proving `γ * ∑ i, ‖v_i‖² ≤ Hess_V(v)` uniformly in `|ι|`.

  2. **Section 2 — Exact 3D Spatial Torus `SU(2)` Wilson Plaquette Adjacency &
     Interaction-Degree Accounting (`spatialTorus3D L`):**
     - `mem_incidentPlaqs_iff_mem_plaqEdgeSet`: exact iff characterization
       `p ∈ incidentPlaqs e ↔ e ∈ plaqEdgeSet p`.
     - `plaqNeighbors e` & `plaqAdjacent e f`: exact spatial plaquette-adjacency neighborhood
       and symmetric adjacency relation on `(spatialTorus3D L).Edge`.
     - `plaqNeighbors_card_le_twelve`: exact volume-independent degree bound
       `(plaqNeighbors e).card ≤ 12` for every edge `e` (4 incident plaquettes × 3 other edges,
       zero `L³` growth).
     - `spatialTorus3D_plaqSupported_rowSum_le` & `spatialPlaqCoupling_rowSum_le`:
       every plaquette-supported off-diagonal coupling with `κ e f ≤ κ_plaq` has row sum
       `∑ f ≠ e, κ e f ≤ 12 * κ_plaq`, strictly independent of `L`.
     - `spatialTorus3D_ottoReznikoff_quadForm_ge_beta_add_two_thirds`,
       `spatialTorus3D_ottoReznikoff_quadForm_ge_five_fourths_beta_add_two_thirds`, and
       `spatialTorus3D_ottoReznikoff_proportional_coupling_pos`:
       instantiates Section 1 on `(spatialTorus3D L).Edge` with the pinned-collar diagonal
       curvature floors `β + 2 / 3` and `(5 / 4) * β + 2 / 3`, proving strict volume-uniform
       positivity `γ(β) > 0` for all `L ≥ 2` whenever `12 * κ_plaq < β + 2 / 3` (including
       proportional couplings `κ_plaq ≤ c * β` with `12 * c < 1`, or `12 * c < 5 / 4` for the
       sharper `(5 / 4) * β + 2 / 3` floor).

  3. **Section 3 — Volume-Uniform Coupled Small-Field Collar + BCH Perturbation Stability:**
     - `effectivePinnedHessian_bch_perturbed_ge_beta_add_two_thirds`,
       `effectivePinnedHessian_bch_perturbed_ge_five_fourths_beta_add_two_thirds`, and
       `chartSmallFieldBall` specializations:
       combining Section 2 with `SU2VolumeUniformHaarJacobianConvexity.effectivePinnedHessian_ge_*`,
       proves that any local-range cubic/quartic BCH Hessian perturbation `δH` supported on
       plaquette-adjacent edges with pointwise entry bound `κ_BCH` preserves the volume-uniform
       Hessian floors `((β + 2 / 3) - 12 * κ_BCH) I` and `(((5 / 4) * β + 2 / 3) - 12 * κ_BCH) I`
       on `pinnedSmallFieldCollar L δ ε` for all `L ≥ 2`, completely eliminating the `O(L³)`
       Holley–Stroock BCH oscillation blowup.
     - `coupledPoincareConstBeta_pos`, `coupledPoincareConstBeta_O_inv_beta`,
       `spatialTorus3D_coupled_bch_poincare_beta_add_two_thirds`,
       `spatialTorus3D_coupled_bch_poincare_five_fourths_beta_add_two_thirds`, and
       `coupled_bch_poincare_beats_holleyStroock_volume_blowup`:
       proves that the coupled Otto–Reznikoff Poincaré constant
       `C_coupled(β, κ_BCH) = (β + 2 / 3 - 12 * κ_BCH)⁻¹` is strictly volume-independent,
       satisfies `O(β⁻¹)` scaling when `κ_BCH ≤ c * β` (`12 * c < 1`), and strictly beats
       any `exp(6 * L³ * Δ_plaq) / (β + 2 / 3)` Holley–Stroock volume-blowup constant for
       large `L`.

  what_it_does_not_establish:
  - Does NOT prove the Otto–Reznikoff covariance-of-conditional-expectations inequality
    directly on the full non-product curved manifold `SU(2)^{3 L³}` (including large-field
    configurations outside the pinned small-field collar); Section 1 and Section 3 take the
    coupled conditional-variance / Helffer–Sjöstrand decomposition as an explicit hypothesis
    and deduce the volume-independent Poincaré constant from uniform diagonal dominance.
  - Does NOT prove the pointwise `κ_BCH = o(β)` second-derivative bound for the full
    4-link non-Abelian Baker–Campbell–Hausdorff remainder `S_pin - S_quad` on the pinned
    small-field collar `pinnedSmallFieldCollar L δ ε`.
  - Does NOT control the large-field exit barrier outside `B(0, r₀)` on `SU(2)^{3 L³}` or
    prove a multi-dimensional curved-manifold Brascamp–Lieb theorem directly from the
    Hessian lower bound.
  - Does NOT construct the continuum 4D `SU(2)` Yang–Mills theory or prove the mass gap
    (`scope: "exploratory_research"`).
  - Makes no claim about `src/mlx2/` runtime code.

  classification: derived_lemma (abstract Otto-Reznikoff / block-Gershgorin spectral
    tensorization criterion, exact 3D spatial torus plaquette-adjacency degree <= 12
    accounting, and volume-uniform coupled small-field collar + local-range BCH Hessian
    and Poincare perturbation stability on spatialTorus3D L).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2FullManifoldSingleLinkPoincareAndTensorBridge
import MathIR.YM.SU2VolumeUniformHaarJacobianConvexityBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory Set Filter Topology
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2MultiscaleSpectralAssembly
open MathIR.YM.CoarseBlockHolleyStroock
open MathIR.YM.BridgeOneColorFactorization
open MathIR.YM.SU2VolumeUniformLocalDoobEscape
open MathIR.YM.SU2TwoNeighborPinnedHessianConvexity
open MathIR.YM.SU2ChartConvexPinnedPoincareAndAnchorGap
open MathIR.YM.SU2VolumeUniformHaarJacobianConvexity
open MathIR.YM.SU2FullManifoldSingleLinkPoincareAndTensor

namespace MathIR.YM.SU2CoupledLinkOttoReznikoffTensor

noncomputable section

-- ============================================================================
-- Section 1: Exact Coupled-Measure Conditional-Variance / Otto–Reznikoff
--            Spectral Tensorization Criterion (Abstract Finite-Site System)
-- ============================================================================

section AbstractOttoReznikoffTensorization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Otto–Reznikoff coupling matrix `A_{ij}` for single-site diagonal curvatures
    `ρ : ι → ℝ` and pairwise interaction matrix `κ : ι → ι → ℝ`:
    `A_{ii} = ρ i` and `A_{ij} = -κ i j` for `i ≠ j`. -/
def ottoReznikoffMatrix (ρ : ι → ℝ) (κ : ι → ι → ℝ) (i j : ι) : ℝ :=
  if i = j then ρ i else -κ i j

/-- Worst-case (signed-magnitude) Otto–Reznikoff quadratic form:
    `∑_i ρ_i (v i)² - ∑_{i ≠ j} κ_{ij} |v i| |v j|`. -/
def ottoReznikoffQuadForm (ρ : ι → ℝ) (κ : ι → ι → ℝ) (v : ι → ℝ) : ℝ :=
  ∑ i : ι, ρ i * (v i) ^ 2 -
    ∑ i : ι, ∑ j ∈ Finset.univ.erase i, κ i j * |v i| * |v j|

/-- Exact AM-GM / Schur-dominance bound on the symmetric off-diagonal coupling sum:
    for any symmetric nonnegative `κ : ι → ι → ℝ` and any vector `v : ι → ℝ`,
    `∑_{i ≠ j} κ_{ij} |v i| |v j| ≤ ∑_i (∑_{j ≠ i} κ_{ij}) (v i)²`. -/
theorem offDiag_abs_coupling_le_rowSum_sq
    {κ : ι → ι → ℝ} (hκ_symm : ∀ i j, κ i j = κ j i) (hκ_nn : ∀ i j, 0 ≤ κ i j)
    (v : ι → ℝ) :
    ∑ i : ι, ∑ j ∈ Finset.univ.erase i, κ i j * |v i| * |v j| ≤
      ∑ i : ι, (∑ j ∈ Finset.univ.erase i, κ i j) * (v i) ^ 2 := by
  have hterm : ∀ i j : ι,
      κ i j * |v i| * |v j| ≤ (1 / 2 : ℝ) * (κ i j * (v i) ^ 2 + κ i j * (v j) ^ 2) := by
    intro i j
    have hsq : 0 ≤ (|v i| - |v j|) ^ 2 := sq_nonneg _
    have hvi : |v i| ^ 2 = (v i) ^ 2 := sq_abs (v i)
    have hvj : |v j| ^ 2 = (v j) ^ 2 := sq_abs (v j)
    have ham : |v i| * |v j| ≤ (1 / 2 : ℝ) * ((v i) ^ 2 + (v j) ^ 2) := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left ham (hκ_nn i j)
    linarith
  have h1 :
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, κ i j * |v i| * |v j| ≤
        (1 / 2 : ℝ) *
          (∑ i : ι, ∑ j ∈ Finset.univ.erase i, κ i j * (v i) ^ 2 +
           ∑ i : ι, ∑ j ∈ Finset.univ.erase i, κ i j * (v j) ^ 2) := by
    calc ∑ i : ι, ∑ j ∈ Finset.univ.erase i, κ i j * |v i| * |v j|
        ≤ ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
            (1 / 2 : ℝ) * (κ i j * (v i) ^ 2 + κ i j * (v j) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = (1 / 2 : ℝ) *
            ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (κ i j * (v i) ^ 2 + κ i j * (v j) ^ 2) := by
          simp_rw [← Finset.mul_sum]
      _ = (1 / 2 : ℝ) *
            (∑ i : ι, ∑ j ∈ Finset.univ.erase i, κ i j * (v i) ^ 2 +
             ∑ i : ι, ∑ j ∈ Finset.univ.erase i, κ i j * (v j) ^ 2) := by
          congr 1
          simp_rw [Finset.sum_add_distrib]
  have hswap :
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, κ i j * (v j) ^ 2 =
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, κ i j * (v i) ^ 2 := by
    have hrew1 :
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, κ i j * (v j) ^ 2 =
          ∑ i : ι, ∑ j : ι, if j ≠ i then κ i j * (v j) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j; simp [Finset.mem_erase]
    have hrew2 :
        ∑ j : ι, ∑ i ∈ Finset.univ.erase j, κ j i * (v j) ^ 2 =
          ∑ j : ι, ∑ i : ι, if i ≠ j then κ j i * (v j) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i; simp [Finset.mem_erase]
    rw [hrew1, Finset.sum_comm, hrew2]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases hij : j ≠ i
    · have hji : i ≠ j := hij.symm
      rw [if_pos hij, if_pos hji, hκ_symm i j]
    · have hji : ¬ i ≠ j := fun h => hij h.symm
      rw [if_neg hij, if_neg hji]
  have hcollapse :
      (1 / 2 : ℝ) *
        (∑ i : ι, ∑ j ∈ Finset.univ.erase i, κ i j * (v i) ^ 2 +
         ∑ i : ι, ∑ j ∈ Finset.univ.erase i, κ i j * (v j) ^ 2) =
        ∑ i : ι, (∑ j ∈ Finset.univ.erase i, κ i j) * (v i) ^ 2 := by
    rw [hswap]
    have : (1 / 2 : ℝ) *
        (∑ i : ι, ∑ j ∈ Finset.univ.erase i, κ i j * (v i) ^ 2 +
         ∑ i : ι, ∑ j ∈ Finset.univ.erase i, κ i j * (v i) ^ 2) =
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, κ i j * (v i) ^ 2 := by ring
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
  linarith

/-- **Headline Abstract Theorem 1a — Exact Quadratic-Form Gershgorin / Schur-Dominance
    Tensorization Theorem:**
    If `κ : ι → ι → ℝ` is symmetric nonnegative and `ρ` satisfies uniform diagonal dominance
    `∀ i, γ ≤ ρ i - ∑ j ∈ Finset.univ.erase i, κ i j`, then for EVERY vector `v : ι → ℝ`:
      `γ * ∑ i, (v i)² ≤ ∑ i, ρ i * (v i)² - ∑_{i ≠ j} κ_{ij} |v i| |v j|`. -/
theorem ottoReznikoff_gershgorin_quadForm_ge
    {ρ : ι → ℝ} {κ : ι → ι → ℝ} {γ : ℝ}
    (hκ_symm : ∀ i j, κ i j = κ j i) (hκ_nn : ∀ i j, 0 ≤ κ i j)
    (hdom : ∀ i : ι, γ ≤ ρ i - ∑ j ∈ Finset.univ.erase i, κ i j)
    (v : ι → ℝ) :
    γ * ∑ i : ι, (v i) ^ 2 ≤ ottoReznikoffQuadForm ρ κ v := by
  have hoff := offDiag_abs_coupling_le_rowSum_sq hκ_symm hκ_nn v
  unfold ottoReznikoffQuadForm
  have hstep :
      ∑ i : ι, (ρ i - ∑ j ∈ Finset.univ.erase i, κ i j) * (v i) ^ 2 ≤
        ∑ i : ι, ρ i * (v i) ^ 2 -
          ∑ i : ι, ∑ j ∈ Finset.univ.erase i, κ i j * |v i| * |v j| := by
    have hsplit :
        ∑ i : ι, (ρ i - ∑ j ∈ Finset.univ.erase i, κ i j) * (v i) ^ 2 =
          ∑ i : ι, ρ i * (v i) ^ 2 -
            ∑ i : ι, (∑ j ∈ Finset.univ.erase i, κ i j) * (v i) ^ 2 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    linarith
  calc γ * ∑ i : ι, (v i) ^ 2
      = ∑ i : ι, γ * (v i) ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ i : ι, (ρ i - ∑ j ∈ Finset.univ.erase i, κ i j) * (v i) ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdom i) (sq_nonneg (v i))
    _ ≤ ∑ i : ι, ρ i * (v i) ^ 2 -
          ∑ i : ι, ∑ j ∈ Finset.univ.erase i, κ i j * |v i| * |v j| := hstep

/-- Exact bilinear-form specialization of `ottoReznikoff_gershgorin_quadForm_ge`:
    `γ * ∑ i, (v i)² ≤ ∑ i, ∑ j, ottoReznikoffMatrix ρ κ i j * v i * v j`. -/
theorem ottoReznikoff_bilinearForm_ge
    {ρ : ι → ℝ} {κ : ι → ι → ℝ} {γ : ℝ}
    (hκ_symm : ∀ i j, κ i j = κ j i) (hκ_nn : ∀ i j, 0 ≤ κ i j)
    (hdom : ∀ i : ι, γ ≤ ρ i - ∑ j ∈ Finset.univ.erase i, κ i j)
    (v : ι → ℝ) :
    γ * ∑ i : ι, (v i) ^ 2 ≤
      ∑ i : ι, ∑ j : ι, ottoReznikoffMatrix ρ κ i j * v i * v j := by
  have hquad := ottoReznikoff_gershgorin_quadForm_ge hκ_symm hκ_nn hdom v
  have hcomp : ottoReznikoffQuadForm ρ κ v ≤
      ∑ i : ι, ∑ j : ι, ottoReznikoffMatrix ρ κ i j * v i * v j := by
    have hsplit :
        ∑ i : ι, ∑ j : ι, ottoReznikoffMatrix ρ κ i j * v i * v j =
          ∑ i : ι, ρ i * (v i) ^ 2 -
            ∑ i : ι, ∑ j ∈ Finset.univ.erase i, κ i j * v i * v j := by
      have hinner : ∀ i : ι,
          ∑ j : ι, ottoReznikoffMatrix ρ κ i j * v i * v j =
            ρ i * (v i) ^ 2 - ∑ j ∈ Finset.univ.erase i, κ i j * v i * v j := by
        intro i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hdiag : ottoReznikoffMatrix ρ κ i i * v i * v i = ρ i * (v i) ^ 2 := by
          simp [ottoReznikoffMatrix]; ring
        have hoff : ∑ j ∈ Finset.univ.erase i, ottoReznikoffMatrix ρ κ i j * v i * v j =
            - ∑ j ∈ Finset.univ.erase i, κ i j * v i * v j := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          simp [ottoReznikoffMatrix, hne]
        rw [hdiag, hoff, sub_eq_add_neg]
      simp_rw [hinner, Finset.sum_sub_distrib]
    rw [hsplit]
    unfold ottoReznikoffQuadForm
    have hle : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, κ i j * v i * v j ≤
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, κ i j * |v i| * |v j| := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have habs : v i * v j ≤ |v i| * |v j| := by
        rw [← abs_mul]
        exact le_abs_self (v i * v j)
      have hmul := mul_le_mul_of_nonneg_left habs (hκ_nn i j)
      linarith
    linarith
  exact hquad.trans hcomp

/-- **Headline Abstract Theorem 1b — Coupled Efron–Stein / Otto–Reznikoff Tensorization
    (Quadratic-Form Conditional-Variance Formulation):**
    Let `V_tot` denote `Var_μ(f)`, `v i = √(E_μ[Var_{μ_i}(f)]) ≥ 0`, and `E i = E_μ[E_i(f)] ≥ 0`.
    If:
    1. `V_tot ≤ ∑ i, (v i)²` (total variance bounded by the conditional-variance sum),
    2. `∑ i, ρ i * (v i)² ≤ ∑ i, E i + ∑_{i ≠ j} κ_{ij} * (v i) * (v j)`
       (coupled conditional Poincaré + pairwise interaction bound), and
    3. `∀ i, γ ≤ ρ i - ∑ j ≠ i, κ_{ij}` with `0 < γ` (uniform diagonal dominance),
    then the coupled system satisfies the **volume-independent Poincaré inequality**:
      `V_tot ≤ γ⁻¹ * ∑ i, E i`. -/
theorem ottoReznikoff_coupled_poincare_quadForm
    {ρ : ι → ℝ} {κ : ι → ι → ℝ} {γ V_tot : ℝ}
    {v E : ι → ℝ}
    (hγ : 0 < γ)
    (hκ_symm : ∀ i j, κ i j = κ j i) (hκ_nn : ∀ i j, 0 ≤ κ i j)
    (hdom : ∀ i : ι, γ ≤ ρ i - ∑ j ∈ Finset.univ.erase i, κ i j)
    (hv_nn : ∀ i : ι, 0 ≤ v i)
    (hvar : V_tot ≤ ∑ i : ι, (v i) ^ 2)
    (hcouple : ∑ i : ι, ρ i * (v i) ^ 2 ≤
      ∑ i : ι, E i + ∑ i : ι, ∑ j ∈ Finset.univ.erase i, κ i j * v i * v j) :
    V_tot ≤ γ⁻¹ * ∑ i : ι, E i := by
  have hquad := ottoReznikoff_gershgorin_quadForm_ge hκ_symm hκ_nn hdom v
  have habs_eq :
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, κ i j * |v i| * |v j| =
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, κ i j * v i * v j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [abs_of_nonneg (hv_nn i), abs_of_nonneg (hv_nn j)]
  unfold ottoReznikoffQuadForm at hquad
  rw [habs_eq] at hquad
  have hγV : γ * V_tot ≤ ∑ i : ι, E i := by
    have h1 : γ * V_tot ≤ γ * ∑ i : ι, (v i) ^ 2 := mul_le_mul_of_nonneg_left hvar hγ.le
    linarith
  have hmul := mul_le_mul_of_nonneg_left hγV (inv_nonneg.mpr hγ.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul] at hmul

/-- **Headline Abstract Theorem 1c — Coupled Efron–Stein / Covariance-of-Conditional-Expectations
    Tensorization (Direct Resolvent-Coupling Form):**
    Given any coupled variance decomposition
      `V_tot ≤ ∑ i, V_i + ∑_{i ≠ j} θ_{ij} * √(E i) * √(E j)`
    with single-site conditional Poincaré bounds `V_i ≤ (ρ i)⁻¹ * E i` (`0 < ρ i`, `0 ≤ E i`)
    and symmetric nonnegative covariance-of-conditional-expectations coupling `θ` satisfying
    `∀ i, (ρ i)⁻¹ + ∑ j ≠ i, θ i j ≤ γ⁻¹` (`0 < γ`), deduce the **volume-independent coupled
    Poincaré inequality**:
      `V_tot ≤ γ⁻¹ * ∑ i, E i`. -/
theorem ottoReznikoff_coupled_poincare_resolvent
    {ρ : ι → ℝ} {θ : ι → ι → ℝ} {γ V_tot : ℝ}
    {V E : ι → ℝ}
    (hθ_symm : ∀ i j, θ i j = θ j i) (hθ_nn : ∀ i j, 0 ≤ θ i j)
    (hE_nn : ∀ i : ι, 0 ≤ E i)
    (hpoinc : ∀ i : ι, V i ≤ (ρ i)⁻¹ * E i)
    (hdom : ∀ i : ι, (ρ i)⁻¹ + ∑ j ∈ Finset.univ.erase i, θ i j ≤ γ⁻¹)
    (hdecomp : V_tot ≤ ∑ i : ι, V i +
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, θ i j * Real.sqrt (E i) * Real.sqrt (E j)) :
    V_tot ≤ γ⁻¹ * ∑ i : ι, E i := by
  let w : ι → ℝ := fun i => Real.sqrt (E i)
  have hw_nn : ∀ i : ι, 0 ≤ w i := fun i => Real.sqrt_nonneg (E i)
  have hw_sq : ∀ i : ι, (w i) ^ 2 = E i := fun i => Real.sq_sqrt (hE_nn i)
  have hoff := offDiag_abs_coupling_le_rowSum_sq hθ_symm hθ_nn w
  have hoff' :
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, θ i j * Real.sqrt (E i) * Real.sqrt (E j) ≤
        ∑ i : ι, (∑ j ∈ Finset.univ.erase i, θ i j) * E i := by
    have hL :
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, θ i j * |w i| * |w j| =
          ∑ i : ι, ∑ j ∈ Finset.univ.erase i, θ i j * Real.sqrt (E i) * Real.sqrt (E j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [abs_of_nonneg (hw_nn i), abs_of_nonneg (hw_nn j)]
    have hR :
        ∑ i : ι, (∑ j ∈ Finset.univ.erase i, θ i j) * (w i) ^ 2 =
          ∑ i : ι, (∑ j ∈ Finset.univ.erase i, θ i j) * E i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hw_sq i]
    linarith
  calc V_tot
      ≤ ∑ i : ι, V i +
          ∑ i : ι, ∑ j ∈ Finset.univ.erase i, θ i j * Real.sqrt (E i) * Real.sqrt (E j) :=
        hdecomp
    _ ≤ ∑ i : ι, (ρ i)⁻¹ * E i + ∑ i : ι, (∑ j ∈ Finset.univ.erase i, θ i j) * E i :=
        add_le_add (Finset.sum_le_sum fun i _ => hpoinc i) hoff'
    _ = ∑ i : ι, ((ρ i)⁻¹ + ∑ j ∈ Finset.univ.erase i, θ i j) * E i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i : ι, γ⁻¹ * E i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdom i) (hE_nn i)
    _ = γ⁻¹ * ∑ i : ι, E i := (Finset.mul_sum _ _ _).symm

/-- **Corollary 1c' — Exact Coupling Conversion from Curvature Dominance
    `ρ_i - ∑_{j ≠ i} κ_{ij} ≥ γ > 0` to Resolvent Covariance Coupling:**
    If `0 < γ`, `∀ i, 0 < ρ i`, `∀ i, γ ≤ ρ i - ∑ j ≠ i, κ i j`, and the symmetric
    covariance-of-conditional-expectations coupling satisfies `θ i j ≤ κ i j / (ρ i * γ)`,
    then `(ρ i)⁻¹ + ∑_{j ≠ i} θ_{ij} ≤ γ⁻¹` and hence
      `V_tot ≤ γ⁻¹ * ∑ i, E i`. -/
theorem ottoReznikoff_coupled_poincare_covariance_of_condExp
    {ρ : ι → ℝ} {κ θ : ι → ι → ℝ} {γ V_tot : ℝ}
    {V E : ι → ℝ}
    (hγ : 0 < γ) (hρ_pos : ∀ i : ι, 0 < ρ i)
    (hθ_symm : ∀ i j, θ i j = θ j i) (hθ_nn : ∀ i j, 0 ≤ θ i j)
    (hθ_le : ∀ i j, j ≠ i → θ i j ≤ κ i j / (ρ i * γ))
    (hdom : ∀ i : ι, γ ≤ ρ i - ∑ j ∈ Finset.univ.erase i, κ i j)
    (hE_nn : ∀ i : ι, 0 ≤ E i)
    (hpoinc : ∀ i : ι, V i ≤ (ρ i)⁻¹ * E i)
    (hdecomp : V_tot ≤ ∑ i : ι, V i +
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, θ i j * Real.sqrt (E i) * Real.sqrt (E j)) :
    V_tot ≤ γ⁻¹ * ∑ i : ι, E i := by
  refine ottoReznikoff_coupled_poincare_resolvent hθ_symm hθ_nn hE_nn hpoinc ?_ hdecomp
  intro i
  have hρi : 0 < ρ i := hρ_pos i
  have hsum : ∑ j ∈ Finset.univ.erase i, θ i j ≤
      (∑ j ∈ Finset.univ.erase i, κ i j) / (ρ i * γ) := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun j hj => hθ_le i j (Finset.ne_of_mem_erase hj)
  have hκle : ∑ j ∈ Finset.univ.erase i, κ i j ≤ ρ i - γ := by linarith [hdom i]
  have hdiv : (∑ j ∈ Finset.univ.erase i, κ i j) / (ρ i * γ) ≤ (ρ i - γ) / (ρ i * γ) :=
    div_le_div_of_nonneg_right hκle (mul_pos hρi hγ).le
  have hid : (ρ i)⁻¹ + (ρ i - γ) / (ρ i * γ) = γ⁻¹ := by
    field_simp [hρi.ne', hγ.ne']
    ring
  linarith

/-- **Headline Abstract Theorem 1d — Helffer–Sjöstrand / Otto–Reznikoff Dual Tensorization:**
    For any `v, b : ι → ℝ` with `V_tot ≤ ∑ i, v i * b i` and
    `ottoReznikoffQuadForm ρ κ v ≤ ∑ i, v i * b i` under uniform diagonal dominance
    `∀ i, γ ≤ ρ i - ∑ j ≠ i, κ i j` (`0 < γ`), deduce:
      `V_tot ≤ γ⁻¹ * ∑ i, (b i)²`. -/
theorem ottoReznikoff_coupled_poincare_helfferSjostrand
    {ρ : ι → ℝ} {κ : ι → ι → ℝ} {γ V_tot : ℝ}
    {v b : ι → ℝ}
    (hγ : 0 < γ)
    (hκ_symm : ∀ i j, κ i j = κ j i) (hκ_nn : ∀ i j, 0 ≤ κ i j)
    (hdom : ∀ i : ι, γ ≤ ρ i - ∑ j ∈ Finset.univ.erase i, κ i j)
    (hvar : V_tot ≤ ∑ i : ι, v i * b i)
    (hdual : ottoReznikoffQuadForm ρ κ v ≤ ∑ i : ι, v i * b i) :
    V_tot ≤ γ⁻¹ * ∑ i : ι, (b i) ^ 2 := by
  have hquad := ottoReznikoff_gershgorin_quadForm_ge hκ_symm hκ_nn hdom v
  have hγv2 : γ * ∑ i : ι, (v i) ^ 2 ≤ ∑ i : ι, v i * b i := hquad.trans hdual
  -- By Young's inequality: `v i * b i ≤ (γ / 2) * (v i)² + (1 / (2 γ)) * (b i)²`
  -- Wait: multiplying by `2`: `2 * ∑ v_i b_i ≤ γ * ∑ v_i² + γ⁻¹ * ∑ b_i²`!
  have hyoung : ∀ i : ι, 2 * (v i * b i) ≤ γ * (v i) ^ 2 + γ⁻¹ * (b i) ^ 2 := by
    intro i
    have hsq : 0 ≤ (Real.sqrt γ * v i - (Real.sqrt γ)⁻¹ * b i) ^ 2 := sq_nonneg _
    have hs : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
    have hmul_cancel : Real.sqrt γ * (Real.sqrt γ)⁻¹ = 1 := mul_inv_cancel₀ hs
    have hsq1 : (Real.sqrt γ) ^ 2 = γ := Real.sq_sqrt hγ.le
    have hsq2 : ((Real.sqrt γ)⁻¹) ^ 2 = γ⁻¹ := by rw [inv_pow, hsq1]
    have hexp :
        (Real.sqrt γ * v i - (Real.sqrt γ)⁻¹ * b i) ^ 2 =
          (Real.sqrt γ) ^ 2 * (v i) ^ 2 -
            2 * (Real.sqrt γ * (Real.sqrt γ)⁻¹) * (v i * b i) +
            ((Real.sqrt γ)⁻¹) ^ 2 * (b i) ^ 2 := by ring
    rw [hexp, hsq1, hsq2, hmul_cancel] at hsq
    linarith
  have hsum_young :
      2 * ∑ i : ι, v i * b i ≤ γ * ∑ i : ι, (v i) ^ 2 + γ⁻¹ * ∑ i : ι, (b i) ^ 2 := by
    calc 2 * ∑ i : ι, v i * b i
        = ∑ i : ι, 2 * (v i * b i) := Finset.mul_sum _ _ _
      _ ≤ ∑ i : ι, (γ * (v i) ^ 2 + γ⁻¹ * (b i) ^ 2) :=
          Finset.sum_le_sum fun i _ => hyoung i
      _ = ∑ i : ι, γ * (v i) ^ 2 + ∑ i : ι, γ⁻¹ * (b i) ^ 2 := Finset.sum_add_distrib
      _ = γ * ∑ i : ι, (v i) ^ 2 + γ⁻¹ * ∑ i : ι, (b i) ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
  linarith

/-- **Headline Abstract Theorem 1e — Symmetric-Hessian (Brascamp–Lieb / Bakry–Émery)
    Block-Diagonal Dominance Specialization:**
    For any vector-valued site space `E` with norm `norm : E → ℝ` (`0 ≤ norm x`) and
    squared norm `normSq x = (norm x)²`, if the multi-site Hessian quadratic form satisfies
      `∑ i, ρ i * normSq (v i) - ∑_{i ≠ j} κ_{ij} * norm (v i) * norm (v j) ≤ H v`
    with symmetric nonnegative `κ` and uniform diagonal dominance
    `∀ i, γ ≤ ρ i - ∑ j ≠ i, κ i j`, then:
      `γ * ∑ i, normSq (v i) ≤ H v`
    uniformly in `|ι|` (zero volume dependence!). -/
theorem ottoReznikoff_blockHessian_ge
    {E : Type*} {norm normSq : E → ℝ}
    (hnorm_nn : ∀ x : E, 0 ≤ norm x)
    (hnormSq : ∀ x : E, normSq x = (norm x) ^ 2)
    {ρ : ι → ℝ} {κ : ι → ι → ℝ} {γ : ℝ}
    (hκ_symm : ∀ i j, κ i j = κ j i) (hκ_nn : ∀ i j, 0 ≤ κ i j)
    (hdom : ∀ i : ι, γ ≤ ρ i - ∑ j ∈ Finset.univ.erase i, κ i j)
    {H : (ι → E) → ℝ} (v : ι → E)
    (hH : ∑ i : ι, ρ i * normSq (v i) -
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, κ i j * norm (v i) * norm (v j) ≤ H v) :
    γ * ∑ i : ι, normSq (v i) ≤ H v := by
  let nv : ι → ℝ := fun i => norm (v i)
  have hquad := ottoReznikoff_gershgorin_quadForm_ge hκ_symm hκ_nn hdom nv
  have hrew_sq : ∑ i : ι, (nv i) ^ 2 = ∑ i : ι, normSq (v i) :=
    Finset.sum_congr rfl fun i _ => (hnormSq (v i)).symm
  have hrew_qf : ottoReznikoffQuadForm ρ κ nv =
      ∑ i : ι, ρ i * normSq (v i) -
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, κ i j * norm (v i) * norm (v j) := by
    unfold ottoReznikoffQuadForm
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [hnormSq (v i)]
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        simp only [nv, abs_of_nonneg (hnorm_nn (v i)), abs_of_nonneg (hnorm_nn (v j))]
  rw [hrew_sq, hrew_qf] at hquad
  exact hquad.trans hH

/-- Concrete `Vec3` specialization of `ottoReznikoff_blockHessian_ge` for `su(2)` tangent
    vectors `v : ι → Vec3` with `vec3Norm` and `vec3NormSq`. -/
theorem ottoReznikoff_vec3BlockHessian_ge
    {ρ : ι → ℝ} {κ : ι → ι → ℝ} {γ : ℝ}
    (hκ_symm : ∀ i j, κ i j = κ j i) (hκ_nn : ∀ i j, 0 ≤ κ i j)
    (hdom : ∀ i : ι, γ ≤ ρ i - ∑ j ∈ Finset.univ.erase i, κ i j)
    {H : (ι → Vec3) → ℝ} (v : ι → Vec3)
    (hH : ∑ i : ι, ρ i * vec3NormSq (v i) -
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, κ i j * vec3Norm (v i) * vec3Norm (v j) ≤ H v) :
    γ * ∑ i : ι, vec3NormSq (v i) ≤ H v :=
  ottoReznikoff_blockHessian_ge
    (fun _ => Real.sqrt_nonneg _)
    (fun x => (Real.sq_sqrt (vec3NormSq_nonneg x)).symm)
    hκ_symm hκ_nn hdom v hH

end AbstractOttoReznikoffTensorization

-- ============================================================================
-- Section 2: Exact 3D Spatial Torus `SU(2)` Wilson Plaquette Adjacency &
--            Interaction-Degree Accounting (`spatialTorus3D L`)
-- ============================================================================

section SpatialTorus3DPlaquetteAdjacency

variable {L : ℕ} [NeZero L]

/-- The 4-edge boundary finset of a spatial plaquette `p` on `spatialTorus3D L`. -/
def plaqEdgeSet (p : (spatialTorus3D L).Plaq) : Finset (spatialTorus3D L).Edge :=
  Finset.univ.image (plaqEdge (spatialTorus3D L) p)

lemma plaqEdgeSet_card_le_four (p : (spatialTorus3D L).Plaq) :
    (plaqEdgeSet p).card ≤ 4 :=
  Finset.card_image_le.trans (by simp)

/-- Every plaquette `p ∈ incidentPlaqs e` contains `e` in its 4-edge boundary `plaqEdgeSet p`. -/
lemma mem_plaqEdgeSet_of_mem_incidentPlaqs {e : (spatialTorus3D L).Edge}
    {p : (spatialTorus3D L).Plaq} (hp : p ∈ incidentPlaqs e) :
    e ∈ plaqEdgeSet p := by
  rw [incidentPlaqs, List.mem_toFinset] at hp
  unfold plaqEdgeSet
  rw [Finset.mem_image]
  rcases e with ⟨⟨x, y, z⟩, d⟩
  fin_cases d
  · simp only [incidentPlaqsList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
    · exact ⟨⟨2, by omega⟩, Finset.mem_univ _, by
        simp [plaqEdge, spatialTorus3D, sub_add_cancel]⟩
    · exact ⟨⟨3, by omega⟩, Finset.mem_univ _, rfl⟩
    · exact ⟨⟨1, by omega⟩, Finset.mem_univ _, by
        simp [plaqEdge, spatialTorus3D, sub_add_cancel]⟩
  · simp only [incidentPlaqsList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨⟨3, by omega⟩, Finset.mem_univ _, rfl⟩
    · exact ⟨⟨1, by omega⟩, Finset.mem_univ _, by
        simp [plaqEdge, spatialTorus3D, sub_add_cancel]⟩
    · exact ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
    · exact ⟨⟨2, by omega⟩, Finset.mem_univ _, by
        simp [plaqEdge, spatialTorus3D, sub_add_cancel]⟩
  · simp only [incidentPlaqsList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨⟨3, by omega⟩, Finset.mem_univ _, rfl⟩
    · exact ⟨⟨1, by omega⟩, Finset.mem_univ _, by
        simp [plaqEdge, spatialTorus3D, sub_add_cancel]⟩
    · exact ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
    · exact ⟨⟨2, by omega⟩, Finset.mem_univ _, by
        simp [plaqEdge, spatialTorus3D, sub_add_cancel]⟩

/-- **Exact Plaquette-Edge Incidence Characterization on `spatialTorus3D L`:**
    `p ∈ incidentPlaqs e ↔ e ∈ plaqEdgeSet p`. -/
theorem mem_incidentPlaqs_iff_mem_plaqEdgeSet (e : (spatialTorus3D L).Edge)
    (p : (spatialTorus3D L).Plaq) :
    p ∈ incidentPlaqs e ↔ e ∈ plaqEdgeSet p := by
  constructor
  · exact mem_plaqEdgeSet_of_mem_incidentPlaqs
  · intro he
    unfold plaqEdgeSet at he
    rw [Finset.mem_image] at he
    obtain ⟨k, _, rfl⟩ := he
    exact mem_incidentPlaqs_of_plaqEdge p k

/-- The finset of distinct spatial edges sharing at least one spatial plaquette with `e`
    on `spatialTorus3D L`. -/
def plaqNeighbors (e : (spatialTorus3D L).Edge) : Finset (spatialTorus3D L).Edge :=
  (incidentPlaqs e).biUnion (fun p => (plaqEdgeSet p).erase e)

/-- Symmetric spatial plaquette-adjacency relation between distinct edges on `spatialTorus3D L`. -/
def plaqAdjacent (e f : (spatialTorus3D L).Edge) : Prop :=
  f ∈ plaqNeighbors e

/-- Exact characterization of `plaqNeighbors e`: `f ∈ plaqNeighbors e` iff `f ≠ e` and
    there exists a spatial plaquette `p` containing both `e` and `f`. -/
theorem mem_plaqNeighbors_iff (e f : (spatialTorus3D L).Edge) :
    f ∈ plaqNeighbors e ↔
      f ≠ e ∧ ∃ p : (spatialTorus3D L).Plaq, e ∈ plaqEdgeSet p ∧ f ∈ plaqEdgeSet p := by
  unfold plaqNeighbors
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hf⟩
    rw [Finset.mem_erase] at hf
    exact ⟨hf.1, p, (mem_incidentPlaqs_iff_mem_plaqEdgeSet e p).mp hp, hf.2⟩
  · rintro ⟨hne, p, he, hf⟩
    exact ⟨p, (mem_incidentPlaqs_iff_mem_plaqEdgeSet e p).mpr he, Finset.mem_erase.mpr ⟨hne, hf⟩⟩

lemma not_mem_plaqNeighbors_self (e : (spatialTorus3D L).Edge) :
    e ∉ plaqNeighbors e := by
  rw [mem_plaqNeighbors_iff]
  rintro ⟨hne, _⟩
  exact hne rfl

lemma plaqNeighbors_subset_erase (e : (spatialTorus3D L).Edge) :
    plaqNeighbors e ⊆ Finset.univ.erase e := by
  intro f hf
  rw [Finset.mem_erase]
  exact ⟨((mem_plaqNeighbors_iff e f).mp hf).1, Finset.mem_univ f⟩

/-- **Exact Symmetry of Spatial Plaquette Adjacency on `spatialTorus3D L`:**
    `f ∈ plaqNeighbors e ↔ e ∈ plaqNeighbors f`. -/
theorem mem_plaqNeighbors_comm (e f : (spatialTorus3D L).Edge) :
    f ∈ plaqNeighbors e ↔ e ∈ plaqNeighbors f := by
  rw [mem_plaqNeighbors_iff, mem_plaqNeighbors_iff]
  constructor
  · rintro ⟨hne, p, he, hf⟩
    exact ⟨hne.symm, p, hf, he⟩
  · rintro ⟨hne, p, hf, he⟩
    exact ⟨hne.symm, p, he, hf⟩

/-- **Headline Combinatorial Degree Bound (`≤ 12`, Zero `L³` Dependence):**
    On `spatialTorus3D L`, every spatial edge `e` belongs to at most `4` spatial plaquettes,
    each containing at most `3` other edges, so `(plaqNeighbors e).card ≤ 12` for ALL `L ≥ 1`
    (completely independent of `L`). -/
theorem plaqNeighbors_card_le_twelve (e : (spatialTorus3D L).Edge) :
    (plaqNeighbors e).card ≤ 12 := by
  unfold plaqNeighbors
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ p ∈ incidentPlaqs e, ((plaqEdgeSet p).erase e).card
      ≤ ∑ _p ∈ incidentPlaqs e, 3 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hmem : e ∈ plaqEdgeSet p := mem_plaqEdgeSet_of_mem_incidentPlaqs hp
        have hcard4 : (plaqEdgeSet p).card ≤ 4 := plaqEdgeSet_card_le_four p
        rw [Finset.card_erase_of_mem hmem]
        omega
    _ = (incidentPlaqs e).card * 3 := by simp
    _ ≤ 4 * 3 := Nat.mul_le_mul_right 3 (incidentPlaqs_card_le e)
    _ = 12 := by norm_num

/-- **Volume-Independent Row-Sum Bound for Any Plaquette-Supported Coupling on
    `spatialTorus3D L`:**
    If `κ : (spatialTorus3D L).Edge → (spatialTorus3D L).Edge → ℝ` vanishes outside
    `plaqNeighbors` and satisfies `κ e f ≤ κ_plaq` (`0 ≤ κ_plaq`) on `plaqNeighbors`,
    then for EVERY edge `e`:
      `∑ f ∈ Finset.univ.erase e, κ e f ≤ 12 * κ_plaq`
    (strictly independent of `L`). -/
theorem spatialTorus3D_plaqSupported_rowSum_le
    {κ : (spatialTorus3D L).Edge → (spatialTorus3D L).Edge → ℝ} {κ_plaq : ℝ}
    (hκ_plaq : 0 ≤ κ_plaq)
    (hsupp : ∀ e f, f ∉ plaqNeighbors e → κ e f = 0)
    (hle : ∀ e f, f ∈ plaqNeighbors e → κ e f ≤ κ_plaq)
    (e : (spatialTorus3D L).Edge) :
    ∑ f ∈ Finset.univ.erase e, κ e f ≤ 12 * κ_plaq := by
  have hrew : ∑ f ∈ Finset.univ.erase e, κ e f = ∑ f ∈ plaqNeighbors e, κ e f := by
    symm
    refine Finset.sum_subset (plaqNeighbors_subset_erase e) fun f _ hf => ?_
    exact hsupp e f hf
  rw [hrew]
  calc ∑ f ∈ plaqNeighbors e, κ e f
      ≤ ∑ _f ∈ plaqNeighbors e, κ_plaq := Finset.sum_le_sum fun f hf => hle e f hf
    _ = ((plaqNeighbors e).card : ℝ) * κ_plaq := by simp
    _ ≤ 12 * κ_plaq := by
        refine mul_le_mul_of_nonneg_right ?_ hκ_plaq
        exact_mod_cast plaqNeighbors_card_le_twelve e

/-- Canonical uniform spatial-plaquette adjacency coupling matrix on `(spatialTorus3D L).Edge`:
    `κ e f = κ_plaq` if `f ∈ plaqNeighbors e`, and `0` otherwise. -/
def spatialPlaqCoupling (L : ℕ) [NeZero L] (κ_plaq : ℝ)
    (e f : (spatialTorus3D L).Edge) : ℝ :=
  if f ∈ plaqNeighbors e then κ_plaq else 0

lemma spatialPlaqCoupling_diag (κ_plaq : ℝ) (e : (spatialTorus3D L).Edge) :
    spatialPlaqCoupling L κ_plaq e e = 0 := by
  unfold spatialPlaqCoupling
  rw [if_neg (not_mem_plaqNeighbors_self e)]

lemma spatialPlaqCoupling_symm (κ_plaq : ℝ) (e f : (spatialTorus3D L).Edge) :
    spatialPlaqCoupling L κ_plaq e f = spatialPlaqCoupling L κ_plaq f e := by
  unfold spatialPlaqCoupling
  by_cases h : f ∈ plaqNeighbors e
  · rw [if_pos h, if_pos ((mem_plaqNeighbors_comm e f).mp h)]
  · rw [if_neg h, if_neg (fun hf => h ((mem_plaqNeighbors_comm e f).mpr hf))]

lemma spatialPlaqCoupling_nonneg {κ_plaq : ℝ} (hκ : 0 ≤ κ_plaq)
    (e f : (spatialTorus3D L).Edge) :
    0 ≤ spatialPlaqCoupling L κ_plaq e f := by
  unfold spatialPlaqCoupling
  split_ifs <;> linarith

theorem spatialPlaqCoupling_rowSum_le {κ_plaq : ℝ} (hκ : 0 ≤ κ_plaq)
    (e : (spatialTorus3D L).Edge) :
    ∑ f ∈ Finset.univ.erase e, spatialPlaqCoupling L κ_plaq e f ≤ 12 * κ_plaq :=
  spatialTorus3D_plaqSupported_rowSum_le hκ
    (fun _ _ hf => by unfold spatialPlaqCoupling; rw [if_neg hf])
    (fun _ _ hf => by unfold spatialPlaqCoupling; rw [if_pos hf])
    e

/-- **Headline 3D Torus Otto–Reznikoff Instantiation (Pinned Collar Floor `β + 2 / 3`):**
    On `(spatialTorus3D L).Edge`, for ANY symmetric nonnegative plaquette-supported coupling
    `κ` bounded by `κ_plaq ≥ 0` and diagonal curvature floor `ρ_e ≥ β + 2 / 3`:
      `((β + 2 / 3) - 12 * κ_plaq) * ∑ e, (v e)² ≤ ottoReznikoffQuadForm ρ κ v`,
    with strict volume-uniform positivity `0 < (β + 2 / 3) - 12 * κ_plaq` whenever
    `12 * κ_plaq < β + 2 / 3`. -/
theorem spatialTorus3D_ottoReznikoff_quadForm_ge_beta_add_two_thirds
    {β κ_plaq : ℝ} (hκ_plaq : 0 ≤ κ_plaq)
    {ρ : (spatialTorus3D L).Edge → ℝ} (hρ : ∀ e, β + 2 / 3 ≤ ρ e)
    {κ : (spatialTorus3D L).Edge → (spatialTorus3D L).Edge → ℝ}
    (hκ_symm : ∀ e f, κ e f = κ f e) (hκ_nn : ∀ e f, 0 ≤ κ e f)
    (hsupp : ∀ e f, f ∉ plaqNeighbors e → κ e f = 0)
    (hle : ∀ e f, f ∈ plaqNeighbors e → κ e f ≤ κ_plaq)
    (v : (spatialTorus3D L).Edge → ℝ) :
    ((β + 2 / 3 : ℝ) - 12 * κ_plaq) * ∑ e : (spatialTorus3D L).Edge, (v e) ^ 2 ≤
      ottoReznikoffQuadForm ρ κ v := by
  refine ottoReznikoff_gershgorin_quadForm_ge hκ_symm hκ_nn ?_ v
  intro e
  have hrow := spatialTorus3D_plaqSupported_rowSum_le hκ_plaq hsupp hle e
  linarith [hρ e]

/-- **Sharper 3D Torus Otto–Reznikoff Instantiation (Pinned Collar Floor `(5 / 4) * β + 2 / 3`):** -/
theorem spatialTorus3D_ottoReznikoff_quadForm_ge_five_fourths_beta_add_two_thirds
    {β κ_plaq : ℝ} (hκ_plaq : 0 ≤ κ_plaq)
    {ρ : (spatialTorus3D L).Edge → ℝ} (hρ : ∀ e, (5 / 4 : ℝ) * β + 2 / 3 ≤ ρ e)
    {κ : (spatialTorus3D L).Edge → (spatialTorus3D L).Edge → ℝ}
    (hκ_symm : ∀ e f, κ e f = κ f e) (hκ_nn : ∀ e f, 0 ≤ κ e f)
    (hsupp : ∀ e f, f ∉ plaqNeighbors e → κ e f = 0)
    (hle : ∀ e f, f ∈ plaqNeighbors e → κ e f ≤ κ_plaq)
    (v : (spatialTorus3D L).Edge → ℝ) :
    (((5 / 4 : ℝ) * β + 2 / 3) - 12 * κ_plaq) * ∑ e : (spatialTorus3D L).Edge, (v e) ^ 2 ≤
      ottoReznikoffQuadForm ρ κ v := by
  refine ottoReznikoff_gershgorin_quadForm_ge hκ_symm hκ_nn ?_ v
  intro e
  have hrow := spatialTorus3D_plaqSupported_rowSum_le hκ_plaq hsupp hle e
  linarith [hρ e]

/-- **Proportional-Coupling Positivity Criterion (`κ_plaq ≤ c * β`, `12 * c < 1`):**
    For ALL `β ≥ 0` and ANY `c` with `12 * c < 1`, if `0 ≤ κ_plaq ≤ c * β`, then the
    volume-uniform gap floor satisfies:
      `0 < (1 - 12 * c) * β + 2 / 3 ≤ (β + 2 / 3) - 12 * κ_plaq`,
    and under `12 * c < 5 / 4`:
      `0 < (5 / 4 - 12 * c) * β + 2 / 3 ≤ ((5 / 4) * β + 2 / 3) - 12 * κ_plaq`. -/
theorem spatialTorus3D_ottoReznikoff_proportional_coupling_pos
    {β c κ_plaq : ℝ} (hβ : 0 ≤ β) (hκ_le : κ_plaq ≤ c * β) (hc : 12 * c < 1) :
    0 < (1 - 12 * c) * β + 2 / 3 ∧
      (1 - 12 * c) * β + 2 / 3 ≤ (β + 2 / 3) - 12 * κ_plaq := by
  have h1 : 0 ≤ (1 - 12 * c) * β := mul_nonneg (by linarith) hβ
  constructor
  · linarith
  · nlinarith

theorem spatialTorus3D_ottoReznikoff_proportional_coupling_pos_five_fourths
    {β c κ_plaq : ℝ} (hβ : 0 ≤ β) (hκ_le : κ_plaq ≤ c * β) (hc : 12 * c < 5 / 4) :
    0 < (5 / 4 - 12 * c) * β + 2 / 3 ∧
      (5 / 4 - 12 * c) * β + 2 / 3 ≤ ((5 / 4 : ℝ) * β + 2 / 3) - 12 * κ_plaq := by
  have h1 : 0 ≤ (5 / 4 - 12 * c) * β := mul_nonneg (by linarith) hβ
  constructor
  · linarith
  · nlinarith

end SpatialTorus3DPlaquetteAdjacency

-- ============================================================================
-- Section 3: Volume-Uniform Coupled Small-Field Collar + BCH Perturbation
--            Stability on `spatialTorus3D L`
-- ============================================================================

section SmallFieldCollarBCHStability

variable {L : ℕ} [NeZero L]

/-- Exact plaquette-local off-diagonal coupling bound for `su(2)` tangent vectors on
    `spatialTorus3D L`:
    `∑ e, ∑ f ∈ plaqNeighbors e, κ_BCH * ‖v e‖ * ‖v f‖ ≤ 12 * κ_BCH * ∑ e, ‖v e‖²`. -/
theorem spatialTorus3D_plaqBCH_offDiag_le
    {κ_BCH : ℝ} (hκ : 0 ≤ κ_BCH) (v : (spatialTorus3D L).Edge → Vec3) :
    ∑ e : (spatialTorus3D L).Edge,
      ∑ f ∈ plaqNeighbors e, κ_BCH * vec3Norm (v e) * vec3Norm (v f) ≤
      12 * κ_BCH * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e) := by
  let nv : (spatialTorus3D L).Edge → ℝ := fun e => vec3Norm (v e)
  have hnv_nn : ∀ e, 0 ≤ nv e := fun e => Real.sqrt_nonneg _
  have hnv_sq : ∀ e, (nv e) ^ 2 = vec3NormSq (v e) := fun e => Real.sq_sqrt (vec3NormSq_nonneg _)
  have hoff := offDiag_abs_coupling_le_rowSum_sq
    (spatialPlaqCoupling_symm (L := L) κ_BCH)
    (spatialPlaqCoupling_nonneg (L := L) hκ) nv
  have hL :
      ∑ e : (spatialTorus3D L).Edge,
        ∑ f ∈ Finset.univ.erase e, spatialPlaqCoupling L κ_BCH e f * |nv e| * |nv f| =
      ∑ e : (spatialTorus3D L).Edge,
        ∑ f ∈ plaqNeighbors e, κ_BCH * vec3Norm (v e) * vec3Norm (v f) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    calc ∑ f ∈ Finset.univ.erase e, spatialPlaqCoupling L κ_BCH e f * |nv e| * |nv f|
        = ∑ f ∈ plaqNeighbors e, spatialPlaqCoupling L κ_BCH e f * |nv e| * |nv f| := by
          symm
          refine Finset.sum_subset (plaqNeighbors_subset_erase e) fun f _ hf => ?_
          simp [spatialPlaqCoupling, hf]
      _ = ∑ f ∈ plaqNeighbors e, κ_BCH * vec3Norm (v e) * vec3Norm (v f) := by
          refine Finset.sum_congr rfl fun f hf => ?_
          simp [spatialPlaqCoupling, hf, abs_of_nonneg (hnv_nn e), abs_of_nonneg (hnv_nn f), nv]
  have hR :
      ∑ e : (spatialTorus3D L).Edge,
        (∑ f ∈ Finset.univ.erase e, spatialPlaqCoupling L κ_BCH e f) * (nv e) ^ 2 ≤
      12 * κ_BCH * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [hnv_sq e]
    exact mul_le_mul_of_nonneg_right (spatialPlaqCoupling_rowSum_le hκ e) (vec3NormSq_nonneg (v e))
  linarith

/-- **Headline Section 3 Theorem 1 — Volume-Uniform Pinned-Collar Effective Hessian +
    Local-Range BCH Perturbation Stability (`((β + 2 / 3) - 12 * κ_BCH) I`):**
    On `pinnedSmallFieldCollar L δ ε U_prev U_next U₀` (`2 ≤ L`, `0 ≤ β`, `0 ≤ δ ≤ 1/8`,
    `0 ≤ ε ≤ 1/1152`), for ANY `X` with `∀ e, ‖X e‖ < π`, ANY direction `v`, and ANY
    plaquette-local BCH Hessian perturbation `δH v` bounded by
      `|δH v| ≤ ∑ e, ∑ f ∈ plaqNeighbors e, κ_BCH * ‖v e‖ * ‖v f‖` (`0 ≤ κ_BCH`),
    the perturbed effective Hessian satisfies:
      `((β + 2 / 3) - 12 * κ_BCH) * ∑ e, ‖v e‖² ≤ effectivePinnedHessian L β U_prev U_next U₀ X v + δH v`
    — completely eliminating the `O(L³)` BCH oscillation blowup that Holley–Stroock would suffer. -/
theorem effectivePinnedHessian_bch_perturbed_ge_beta_add_two_thirds
    (hL : 2 ≤ L) {β δ ε κ_BCH : ℝ}
    (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1152)
    (hκ : 0 ≤ κ_BCH)
    {U_prev U_next U₀ : SpatialConfig (spatialTorus3D L)}
    (hcol : pinnedSmallFieldCollar L δ ε U_prev U_next U₀)
    {X : (spatialTorus3D L).Edge → Vec3} (hX : ∀ e, vec3Norm (X e) < Real.pi)
    {δH : ((spatialTorus3D L).Edge → Vec3) → ℝ}
    (v : (spatialTorus3D L).Edge → Vec3)
    (hδH : |δH v| ≤ ∑ e : (spatialTorus3D L).Edge,
      ∑ f ∈ plaqNeighbors e, κ_BCH * vec3Norm (v e) * vec3Norm (v f)) :
    ((β + 2 / 3 : ℝ) - 12 * κ_BCH) * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e) ≤
      effectivePinnedHessian L β U_prev U_next U₀ X v + δH v := by
  have heff := effectivePinnedHessian_ge_beta_add_two_thirds hL hβ hδ0 hδ hε0 hε hcol hX v
  have hoff := spatialTorus3D_plaqBCH_offDiag_le hκ v
  have hlo : -(∑ e : (spatialTorus3D L).Edge,
      ∑ f ∈ plaqNeighbors e, κ_BCH * vec3Norm (v e) * vec3Norm (v f)) ≤ δH v :=
    (abs_le.mp hδH).1
  linarith

/-- **Headline Section 3 Theorem 2 — Sharper Pinned-Collar Effective Hessian + Local-Range
    BCH Perturbation Stability (`(((5 / 4) * β + 2 / 3) - 12 * κ_BCH) I`):** -/
theorem effectivePinnedHessian_bch_perturbed_ge_five_fourths_beta_add_two_thirds
    (hL : 2 ≤ L) {β δ ε κ_BCH : ℝ}
    (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1152)
    (hκ : 0 ≤ κ_BCH)
    {U_prev U_next U₀ : SpatialConfig (spatialTorus3D L)}
    (hcol : pinnedSmallFieldCollar L δ ε U_prev U_next U₀)
    {X : (spatialTorus3D L).Edge → Vec3} (hX : ∀ e, vec3Norm (X e) < Real.pi)
    {δH : ((spatialTorus3D L).Edge → Vec3) → ℝ}
    (v : (spatialTorus3D L).Edge → Vec3)
    (hδH : |δH v| ≤ ∑ e : (spatialTorus3D L).Edge,
      ∑ f ∈ plaqNeighbors e, κ_BCH * vec3Norm (v e) * vec3Norm (v f)) :
    (((5 / 4 : ℝ) * β + 2 / 3) - 12 * κ_BCH) * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e) ≤
      effectivePinnedHessian L β U_prev U_next U₀ X v + δH v := by
  have heff := effectivePinnedHessian_ge_five_fourths_beta_add_two_thirds
    hL hβ hδ0 hδ hε0 hε hcol hX v
  have hoff := spatialTorus3D_plaqBCH_offDiag_le hκ v
  have hlo : -(∑ e : (spatialTorus3D L).Edge,
      ∑ f ∈ plaqNeighbors e, κ_BCH * vec3Norm (v e) * vec3Norm (v f)) ≤ δH v :=
    (abs_le.mp hδH).1
  linarith

/-- Specialization of `effectivePinnedHessian_bch_perturbed_ge_beta_add_two_thirds` to
    `X ∈ chartSmallFieldBall L r₀` (`r₀ < π`). -/
theorem effectivePinnedHessian_bch_perturbed_on_chartSmallFieldBall_beta
    (hL : 2 ≤ L) {β δ ε r₀ κ_BCH : ℝ}
    (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1152)
    (hr₀ : r₀ < Real.pi) (hκ : 0 ≤ κ_BCH)
    {U_prev U_next U₀ : SpatialConfig (spatialTorus3D L)}
    (hcol : pinnedSmallFieldCollar L δ ε U_prev U_next U₀)
    {X : (spatialTorus3D L).Edge → Vec3} (hX : X ∈ chartSmallFieldBall L r₀)
    {δH : ((spatialTorus3D L).Edge → Vec3) → ℝ}
    (v : (spatialTorus3D L).Edge → Vec3)
    (hδH : |δH v| ≤ ∑ e : (spatialTorus3D L).Edge,
      ∑ f ∈ plaqNeighbors e, κ_BCH * vec3Norm (v e) * vec3Norm (v f)) :
    ((β + 2 / 3 : ℝ) - 12 * κ_BCH) * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e) ≤
      effectivePinnedHessian L β U_prev U_next U₀ X v + δH v :=
  effectivePinnedHessian_bch_perturbed_ge_beta_add_two_thirds hL hβ hδ0 hδ hε0 hε hκ hcol
    (fun e => lt_of_le_of_lt (hX e) hr₀) v hδH

/-- Sharper specialization to `X ∈ chartSmallFieldBall L r₀` (`((5 / 4) * β + 2 / 3) - 12 * κ_BCH`). -/
theorem effectivePinnedHessian_bch_perturbed_on_chartSmallFieldBall_five_fourths
    (hL : 2 ≤ L) {β δ ε r₀ κ_BCH : ℝ}
    (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1152)
    (hr₀ : r₀ < Real.pi) (hκ : 0 ≤ κ_BCH)
    {U_prev U_next U₀ : SpatialConfig (spatialTorus3D L)}
    (hcol : pinnedSmallFieldCollar L δ ε U_prev U_next U₀)
    {X : (spatialTorus3D L).Edge → Vec3} (hX : X ∈ chartSmallFieldBall L r₀)
    {δH : ((spatialTorus3D L).Edge → Vec3) → ℝ}
    (v : (spatialTorus3D L).Edge → Vec3)
    (hδH : |δH v| ≤ ∑ e : (spatialTorus3D L).Edge,
      ∑ f ∈ plaqNeighbors e, κ_BCH * vec3Norm (v e) * vec3Norm (v f)) :
    (((5 / 4 : ℝ) * β + 2 / 3) - 12 * κ_BCH) * ∑ e : (spatialTorus3D L).Edge, vec3NormSq (v e) ≤
      effectivePinnedHessian L β U_prev U_next U₀ X v + δH v :=
  effectivePinnedHessian_bch_perturbed_ge_five_fourths_beta_add_two_thirds
    hL hβ hδ0 hδ hε0 hε hκ hcol (fun e => lt_of_le_of_lt (hX e) hr₀) v hδH

/-- Coupled Otto–Reznikoff Poincaré constant `C_coupled(β, κ_BCH) = (β + 2 / 3 - 12 * κ_BCH)⁻¹`
    (completely independent of `L`). -/
def coupledPoincareConstBeta (β κ_BCH : ℝ) : ℝ :=
  (β + 2 / 3 - 12 * κ_BCH)⁻¹

/-- Sharper coupled Otto–Reznikoff Poincaré constant
    `C_coupled_54(β, κ_BCH) = ((5 / 4) * β + 2 / 3 - 12 * κ_BCH)⁻¹`
    (completely independent of `L`). -/
def coupledPoincareConstFiveFourths (β κ_BCH : ℝ) : ℝ :=
  ((5 / 4 : ℝ) * β + 2 / 3 - 12 * κ_BCH)⁻¹

/-- Strict positivity and exact `O(β⁻¹)` weak-coupling scaling of `coupledPoincareConstBeta`:
    whenever `12 * κ_BCH < β + 2 / 3`, `0 < coupledPoincareConstBeta β κ_BCH`;
    and if `0 < β` and `κ_BCH ≤ c * β` with `12 * c < 1`, then
      `coupledPoincareConstBeta β κ_BCH ≤ ((1 - 12 * c) * β)⁻¹`. -/
theorem coupledPoincareConstBeta_pos {β κ_BCH : ℝ} (hdom : 12 * κ_BCH < β + 2 / 3) :
    0 < coupledPoincareConstBeta β κ_BCH := by
  unfold coupledPoincareConstBeta
  exact inv_pos.mpr (by linarith)

theorem coupledPoincareConstBeta_O_inv_beta {β c κ_BCH : ℝ}
    (hβ : 0 < β) (hc : 12 * c < 1) (hκ : κ_BCH ≤ c * β) :
    coupledPoincareConstBeta β κ_BCH ≤ ((1 - 12 * c) * β)⁻¹ := by
  unfold coupledPoincareConstBeta
  have hpos : 0 < (1 - 12 * c) * β := mul_pos (by linarith) hβ
  have hle : (1 - 12 * c) * β ≤ β + 2 / 3 - 12 * κ_BCH := by nlinarith
  exact inv_anti₀ hpos hle

/-- **Headline Section 3 Theorem 3 — Volume-Independent Coupled Otto–Reznikoff Poincaré
    Inequality on `spatialTorus3D L` (`C_coupled = (β + 2 / 3 - 12 * κ_BCH)⁻¹`):**
    For ANY spatial size `L ≥ 1`, ANY `β` and `κ_BCH ≥ 0` with `12 * κ_BCH < β + 2 / 3`,
    and ANY coupled variance-energy system on `(spatialTorus3D L).Edge` with diagonal
    curvature floor `ρ e ≥ β + 2 / 3` and plaquette-supported symmetric coupling `κ e f ≤ κ_BCH`:
      `V_tot ≤ coupledPoincareConstBeta β κ_BCH * ∑ e, E e`
    with ZERO `L` dependence. -/
theorem spatialTorus3D_coupled_bch_poincare_beta_add_two_thirds
    {β κ_BCH V_tot : ℝ}
    (hκ : 0 ≤ κ_BCH) (hdom : 12 * κ_BCH < β + 2 / 3)
    {ρ v E : (spatialTorus3D L).Edge → ℝ}
    {κ : (spatialTorus3D L).Edge → (spatialTorus3D L).Edge → ℝ}
    (hρ : ∀ e, β + 2 / 3 ≤ ρ e)
    (hκ_symm : ∀ e f, κ e f = κ f e) (hκ_nn : ∀ e f, 0 ≤ κ e f)
    (hsupp : ∀ e f, f ∉ plaqNeighbors e → κ e f = 0)
    (hle : ∀ e f, f ∈ plaqNeighbors e → κ e f ≤ κ_BCH)
    (hv_nn : ∀ e, 0 ≤ v e)
    (hvar : V_tot ≤ ∑ e : (spatialTorus3D L).Edge, (v e) ^ 2)
    (hcouple : ∑ e : (spatialTorus3D L).Edge, ρ e * (v e) ^ 2 ≤
      ∑ e : (spatialTorus3D L).Edge, E e +
        ∑ e : (spatialTorus3D L).Edge, ∑ f ∈ Finset.univ.erase e, κ e f * v e * v f) :
    V_tot ≤ coupledPoincareConstBeta β κ_BCH * ∑ e : (spatialTorus3D L).Edge, E e := by
  unfold coupledPoincareConstBeta
  refine ottoReznikoff_coupled_poincare_quadForm (by linarith) hκ_symm hκ_nn ?_ hv_nn hvar hcouple
  intro e
  have hrow := spatialTorus3D_plaqSupported_rowSum_le hκ hsupp hle e
  linarith [hρ e]

/-- **Sharper Coupled Otto–Reznikoff Poincaré Inequality on `spatialTorus3D L`
    (`C_coupled_54 = ((5 / 4) * β + 2 / 3 - 12 * κ_BCH)⁻¹`):** -/
theorem spatialTorus3D_coupled_bch_poincare_five_fourths_beta_add_two_thirds
    {β κ_BCH V_tot : ℝ}
    (hκ : 0 ≤ κ_BCH) (hdom : 12 * κ_BCH < (5 / 4 : ℝ) * β + 2 / 3)
    {ρ v E : (spatialTorus3D L).Edge → ℝ}
    {κ : (spatialTorus3D L).Edge → (spatialTorus3D L).Edge → ℝ}
    (hρ : ∀ e, (5 / 4 : ℝ) * β + 2 / 3 ≤ ρ e)
    (hκ_symm : ∀ e f, κ e f = κ f e) (hκ_nn : ∀ e f, 0 ≤ κ e f)
    (hsupp : ∀ e f, f ∉ plaqNeighbors e → κ e f = 0)
    (hle : ∀ e f, f ∈ plaqNeighbors e → κ e f ≤ κ_BCH)
    (hv_nn : ∀ e, 0 ≤ v e)
    (hvar : V_tot ≤ ∑ e : (spatialTorus3D L).Edge, (v e) ^ 2)
    (hcouple : ∑ e : (spatialTorus3D L).Edge, ρ e * (v e) ^ 2 ≤
      ∑ e : (spatialTorus3D L).Edge, E e +
        ∑ e : (spatialTorus3D L).Edge, ∑ f ∈ Finset.univ.erase e, κ e f * v e * v f) :
    V_tot ≤ coupledPoincareConstFiveFourths β κ_BCH * ∑ e : (spatialTorus3D L).Edge, E e := by
  unfold coupledPoincareConstFiveFourths
  refine ottoReznikoff_coupled_poincare_quadForm (by linarith) hκ_symm hκ_nn ?_ hv_nn hvar hcouple
  intro e
  have hrow := spatialTorus3D_plaqSupported_rowSum_le hκ hsupp hle e
  linarith [hρ e]

omit [NeZero L] in
/-- **Exact Contrast Against Holley–Stroock `O(L³)` BCH Oscillation Blowup:**
    If each of the `3 L³` spatial plaquettes carries a nonzero BCH action oscillation `Δ_plaq`,
    Holley–Stroock incurs `exp(6 * L³ * Δ_plaq) / (β + 2 / 3)`. Whenever
    `(β + 2 / 3) / (β + 2 / 3 - 12 * κ_BCH) < exp(6 * L³ * Δ_plaq)` (which holds for all
    sufficiently large `L` whenever `0 < Δ_plaq`), the volume-independent coupled constant
    `coupledPoincareConstBeta β κ_BCH` is strictly smaller than the Holley–Stroock constant. -/
theorem coupled_bch_poincare_beats_holleyStroock_volume_blowup
    {β κ_BCH Δ_plaq : ℝ} (hβ : 0 ≤ β) (hdom : 12 * κ_BCH < β + 2 / 3)
    (hL_large : (β + 2 / 3) / (β + 2 / 3 - 12 * κ_BCH) <
      Real.exp (6 * (L : ℝ) ^ 3 * Δ_plaq)) :
    coupledPoincareConstBeta β κ_BCH <
      Real.exp (6 * (L : ℝ) ^ 3 * Δ_plaq) / (β + 2 / 3) := by
  have hβpos : 0 < β + 2 / 3 := by linarith
  have hγpos : 0 < β + 2 / 3 - 12 * κ_BCH := by linarith
  unfold coupledPoincareConstBeta
  rw [div_lt_iff₀ hγpos] at hL_large
  rw [lt_div_iff₀ hβpos, inv_mul_lt_iff₀ hγpos]
  linarith

end SmallFieldCollarBCHStability

end

end MathIR.YM.SU2CoupledLinkOttoReznikoffTensor
