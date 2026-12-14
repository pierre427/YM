/-
  MathIR/YM/SU2UnconditionalW1DobrushinWindowBridge.lean
  ------------------------------------------------------
  Unconditional Single-Link `S³` `W₁`-Dobrushin Inputs, Site-Lipschitz `W₁`
  Heat-Bath Oscillation Recursion, and Expanded 4D Temporal-Gauge `SU(2)`
  Mass-Gap & Exponential Clustering Windows:
    - `0 < |β| < √2 / 7 ≈ 0.20203` (`C_var = 1/2`, +41.4% over `1/7`), and
    - `0 < |β| < √3 / 7 ≈ 0.24744` (`C_var = 1/3`, +73.2% over `1/7`).
  Both expanded windows are conditional: their headline corollaries take
  `hpoin : SatisfiesTiltedLipPoincare (1/2) β` resp. `(1/3) β` as a hypothesis. Only
  `C_var = 1` (`satisfiesTiltedLipPoincare_one`, Popoviciu), i.e. `|β| < 1/7`, is
  discharged here. "Mass gap" below means volume-uniform exponential decay of spatial
  covariances of the finite-volume `Slab4D` Wilson measure at rate `su2W1WindowMass`.

  Toolchain: Lean 4.32.0 (MathIR quarantined Mathlib package, targeted
  `import Mathlib.<Submodule>` only, zero `sorry`/`admit`/`axiom`/`native_decide`,
  zero compiler warnings, standard axioms `[propext, Classical.choice, Quot.sound]`
  only).
  Scope: `exploratory_research` (makes no claim about `src/mlx2/` runtime code).

  Constructive Yang–Mills Wave 7 (Path 2 — Categories C & D):
  1. **Part 1 — Exact `SU(2)` Chordal Metric, 1-Lipschitz Plaquettes, Factor-1
     Staple Perturbation, and Discharged Single-Link `S³` `W₁`-Sensitivity:**
     - Defines `su2ChordDist u v := vec4Norm (fun k => SU2.toVec4 u k - SU2.toVec4 v k)`
       on `SU2WilsonMeasureAndGauge.SU2` and proves exact bi-invariance
       (`su2ChordDist_mul_left`, `su2ChordDist_mul_right`), inversion invariance
       (`su2ChordDist_inv`), diameter bound `su2ChordDist u v ≤ 2`, and triangle
       inequality (`su2ChordDist_triangle`).
     - Proves every simple elementary plaquette `SU2.halfTr (plaqHolonomy U p)` and
       every temporal pair `SU2.halfTr (SU2.mul (U q.1) (SU2.inv (U q.2)))` is
       **1-Lipschitz** in every link variable in `su2ChordDist`
       (`abs_halfTr_plaqHolonomy_sub_le_su2ChordDist`,
       `abs_halfTr_tempPair_sub_le_su2ChordDist`).
     - Proves the sharp **factor-1** staple-shift bound (eliminating the factor-2
       triangle-inequality loss of `SU2TuranBesselCovarianceAndDoubledMassGapBridge`
       and `SU2TemporalGaugeDobrushinMassGapWindowBridge`):
       `vec4Norm_subVec4_stapleSum_le` (`≤ |sharedPlaqs P i j| * su2ChordDist (U' j) (U j)`)
       and `vec4Norm_subVec4_tempStapleSum_le`
       (`≤ sharedTempPlaqCount C i j * su2ChordDist (U' j) (U j)`).
     - Discharges the single-link `W₁`-sensitivity bound on `su2TiltedExpect β S f`
       directly from `hasDerivAt_su2TiltedExpect_interp` + `sq_su2TiltedCov_le` +
       `su2TiltedVar_inner4_le_quarter`:
       for any bounded measurable `f : SU2 → ℝ` with conditional variance
       `su2TiltedVar β (interpVec4 S₀ S₁ t) f ≤ C_var * L²` along the segment,
       `|su2TiltedExpect β S₁ f - su2TiltedExpect β S₀ f| ≤ (√C_var / 2) * |β| * L * ‖S₁ - S₀‖`
       (`abs_su2TiltedExpect_sub_le_of_var_bound`), with explicit instantiations for
       `C_var = 1/2` (`(1 / (2 √2)) * |β| * L * ‖S₁ - S₀‖`) and `C_var = 1/3`
       (`(1 / (2 √3)) * |β| * L * ‖S₁ - S₀‖`).
     - Directly discharges ALL measure-theoretic, differentiation, and covariance-cap
       hypotheses (`hcont`, `hderiv`, `hf2`, `hg2`, `hfg`, `hcov_cap`) of
       `SU2WassersteinDobrushinWindowExpansion.su2_w1_single_link_dobrushin_entry`
       on the concrete `su2TiltedMeasure` pushed forward to `Quat4`/`SU2`
       (`su2_w1_single_link_dobrushin_entry_discharged`).
     - Bridges `SU2TiltedS3AllCouplingSpectralGap.su2_tilted_s3_full_nonradial_poincare`
       to the `C_var = 1/2` Lipschitz variance bound on polar `[-1, 1] × Ω₂`
       (`s3_full_nonradial_lip_var_le_half`), and proves `SatisfiesTiltedLipPoincare 1 β`
       unconditionally via Popoviciu.
  2. **Part 2 — Site-Lipschitz `W₁`-Dobrushin Oscillation Recursion & Exponential
     Covariance Decay on `Slab4D Lx Ly Lz Lt`:**
     - Defines `HasSiteLipOsc F lip` (`|F (update U i u) - F (update U i v)| ≤ lip i * su2ChordDist u v`),
       proves `hasSiteOsc_of_hasSiteLipOsc` (`HasSiteOsc F (fun i => 2 * lip i)`),
       and proves the exact `W₁`-Dobrushin heat-bath recursion
       `hasSiteLipOsc_tempHeatBathOp_su2W1Dobrushin`:
       `HasSiteLipOsc (tempHeatBathOp β C i F) (oscUpdate (su2W1Dobrushin C_var β C) i lip)`.
     - Proves the 4D temporal-gauge row-sum bounds:
       * general `∑ j, su2W1Dobrushin C_var β C i j ≤ 7 * √C_var * |β|`,
       * `C_var = 1/2`: `∑ j, su2W1Dobrushin (1/2) β C i j ≤ (7 / √2) * |β|`,
       * `C_var = 1/3`: `∑ j, su2W1Dobrushin (1/3) β C i j ≤ (7 / √3) * |β|`.
     - Proves the `W₁`-Neumann exponential covariance decay on
       `tempWilsonMeasure (prodHaar (Fin N)) β C`
       (`wilson_4d_su2_w1_temporal_gauge_covariance_exp_decay`) and transfers it via
       `wilsonExpect_full4D_eq_temporalGauge` directly to gauge-invariant Lipschitz
       observables (including all plaquettes and simple Wilson loops) on the full 4D
       `Slab4D Lx Ly Lz Lt` Wilson measure
       (`wilson_4d_slab_full_gauge_invariant_w1_covariance_exp_decay`), with explicit
       instantiations:
       * `m_W1_half β := -Real.log ((7 / Real.sqrt 2) * |β|) > 0` for `0 < |β| < √2 / 7`,
       * `m_W1_third β := -Real.log ((7 / Real.sqrt 3) * |β|) > 0` for `0 < |β| < √3 / 7`.
     - Proves strict window improvements `1 / 7 < √2 / 7 < √3 / 7` and concrete newly
       unlocked coupling witnesses `β = 1 / 5 = 0.20 < √2 / 7` and
       `β = 6 / 25 = 0.24 < √3 / 7`.

  `what_it_does_not_establish`:
  - The multi-link `W₁`-Dobrushin recursion for `C_var = 1/2` and `C_var = 1/3`
    takes `SatisfiesTiltedLipPoincare C_var β` (that every bounded measurable
    `L`-Lipschitz observable `f : SU2 → ℝ` satisfies `su2TiltedVar β S f ≤ C_var * L²`)
    as an explicit single-link Poincaré input (while `C_var = 1` is discharged
    unconditionally via Popoviciu, and the `C_var = 1/2` polar-slice `C¹` bound is
    discharged directly from `su2_tilted_s3_full_nonradial_poincare`).
  - Does not extend the mixing window to intermediate/weak coupling (`β ≥ 1`) or
    establish the 4D continuum limit `a → 0`.
-/

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2TemporalGaugeDobrushinMassGapWindowBridge
import MathIR.YM.SU2TiltedS3AllCouplingSpectralGap
import MathIR.YM.SU2WassersteinDobrushinWindowExpansion

set_option maxHeartbeats 800000

open scoped BigOperators ENNReal RealInnerProductSpace Topology
open MeasureTheory Filter Set Classical

namespace MathIR.YM.SU2UnconditionalW1DobrushinWindow

noncomputable section

open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap
open MathIR.YM.WilsonDobrushinCovarianceAndUniqueness
open MathIR.YM.SU2WilsonGlauberHeatBathUniformGap
open MathIR.YM.SU2TuranBesselCovarianceAndDoubledMassGap
open MathIR.YM.SU2TemporalGaugeDobrushinMassGapWindow
open MathIR.YM.SU2InfiniteVolumeLimitAndExpDecay

-- ============================================================================
-- Part 1A: Exact `SU(2)` Chordal Metric, Bi-Invariance, 1-Lipschitz Plaquettes,
--          and Factor-1 Staple Perturbation Bounds
-- ============================================================================

section SU2ChordalMetric

/-- Ambient Euclidean chordal distance `‖u - v‖_ℝ⁴` on `SU(2) ≅ S³ ⊂ ℝ⁴`. -/
def su2ChordDist (u v : SU2) : ℝ :=
  vec4Norm (fun k => SU2.toVec4 u k - SU2.toVec4 v k)

/-- Explicit 4-coordinate square-root formula for `su2ChordDist`. -/
lemma su2ChordDist_eq_sqrt (u v : SU2) :
    su2ChordDist u v =
      Real.sqrt ((u.a0 - v.a0) ^ 2 + (u.a1 - v.a1) ^ 2 +
        (u.a2 - v.a2) ^ 2 + (u.a3 - v.a3) ^ 2) := by
  unfold su2ChordDist vec4Norm
  rw [Fin.sum_univ_four]
  simp [SU2.toVec4]

lemma su2ChordDist_nonneg (u v : SU2) : 0 ≤ su2ChordDist u v :=
  Real.sqrt_nonneg _

lemma su2ChordDist_self (u : SU2) : su2ChordDist u u = 0 := by
  rw [su2ChordDist_eq_sqrt]
  simp

lemma su2ChordDist_symm (u v : SU2) : su2ChordDist u v = su2ChordDist v u := by
  rw [su2ChordDist_eq_sqrt, su2ChordDist_eq_sqrt]
  congr 1
  ring

/-- Diameter bound on `S³ ⊂ ℝ⁴`: `su2ChordDist u v ≤ 2`. -/
lemma su2ChordDist_le_two (u v : SU2) : su2ChordDist u v ≤ 2 := by
  unfold su2ChordDist
  have hsub : (fun k => SU2.toVec4 u k - SU2.toVec4 v k) =
      fun k => SU2.toVec4 u k + (-SU2.toVec4 v k) := by
    funext k; ring
  rw [hsub]
  calc
    vec4Norm (fun k => SU2.toVec4 u k + (-SU2.toVec4 v k))
        ≤ vec4Norm (SU2.toVec4 u) + vec4Norm (fun k => -SU2.toVec4 v k) :=
          vec4Norm_add_le _ _
    _ = vec4Norm (SU2.toVec4 u) + vec4Norm (SU2.toVec4 v) := by
          rw [vec4Norm_neg]
    _ = 1 + 1 := by rw [vec4Norm_toVec4, vec4Norm_toVec4]
    _ = 2 := by norm_num

/-- Triangle inequality for `su2ChordDist`. -/
lemma su2ChordDist_triangle (u v w : SU2) :
    su2ChordDist u w ≤ su2ChordDist u v + su2ChordDist v w := by
  unfold su2ChordDist
  have hrew : (fun k => SU2.toVec4 u k - SU2.toVec4 w k) =
      fun k => (SU2.toVec4 u k - SU2.toVec4 v k) + (SU2.toVec4 v k - SU2.toVec4 w k) := by
    funext k; ring
  rw [hrew]
  exact vec4Norm_add_le _ _

/-- Group inversion `u ↦ u⁻¹` is an exact chordal isometry on `SU(2) ≅ S³`. -/
theorem su2ChordDist_inv (u v : SU2) :
    su2ChordDist (SU2.inv u) (SU2.inv v) = su2ChordDist u v := by
  rw [su2ChordDist_eq_sqrt, su2ChordDist_eq_sqrt]
  simp only [SU2.inv]
  congr 1
  ring

/-- **Exact Left-Multiplication Invariance of `su2ChordDist`:**
    `su2ChordDist (a * u) (a * v) = su2ChordDist u v` for all `a, u, v ∈ SU(2)`. -/
theorem su2ChordDist_mul_left (a u v : SU2) :
    su2ChordDist (SU2.mul a u) (SU2.mul a v) = su2ChordDist u v := by
  rw [su2ChordDist_eq_sqrt, su2ChordDist_eq_sqrt]
  congr 1
  have heuler :
      ((SU2.mul a u).a0 - (SU2.mul a v).a0) ^ 2 +
      ((SU2.mul a u).a1 - (SU2.mul a v).a1) ^ 2 +
      ((SU2.mul a u).a2 - (SU2.mul a v).a2) ^ 2 +
      ((SU2.mul a u).a3 - (SU2.mul a v).a3) ^ 2 =
      (a.a0 ^ 2 + a.a1 ^ 2 + a.a2 ^ 2 + a.a3 ^ 2) *
      ((u.a0 - v.a0) ^ 2 + (u.a1 - v.a1) ^ 2 + (u.a2 - v.a2) ^ 2 + (u.a3 - v.a3) ^ 2) := by
    simp only [SU2.mul]
    ring
  rw [heuler, a.norm_sq, one_mul]

/-- **Exact Right-Multiplication Invariance of `su2ChordDist`:**
    `su2ChordDist (u * a) (v * a) = su2ChordDist u v` for all `a, u, v ∈ SU(2)`. -/
theorem su2ChordDist_mul_right (a u v : SU2) :
    su2ChordDist (SU2.mul u a) (SU2.mul v a) = su2ChordDist u v := by
  rw [su2ChordDist_eq_sqrt, su2ChordDist_eq_sqrt]
  congr 1
  have heuler :
      ((SU2.mul u a).a0 - (SU2.mul v a).a0) ^ 2 +
      ((SU2.mul u a).a1 - (SU2.mul v a).a1) ^ 2 +
      ((SU2.mul u a).a2 - (SU2.mul v a).a2) ^ 2 +
      ((SU2.mul u a).a3 - (SU2.mul v a).a3) ^ 2 =
      (a.a0 ^ 2 + a.a1 ^ 2 + a.a2 ^ 2 + a.a3 ^ 2) *
      ((u.a0 - v.a0) ^ 2 + (u.a1 - v.a1) ^ 2 + (u.a2 - v.a2) ^ 2 + (u.a3 - v.a3) ^ 2) := by
    simp only [SU2.mul]
    ring
  rw [heuler, a.norm_sq, one_mul]

/-- Antipodal element `-1 ∈ SU(2)`, witnessing `su2ChordDist SU2.one negOneSU2 = 2`. -/
def negOneSU2 : SU2 := ⟨-1, 0, 0, 0, by norm_num⟩

lemma su2ChordDist_one_negOne : su2ChordDist SU2.one negOneSU2 = 2 := by
  rw [su2ChordDist_eq_sqrt]
  simp only [SU2.one, negOneSU2]
  have h4 : (1 - (-1 : ℝ)) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2 := by norm_num
  rw [h4, Real.sqrt_sq (by norm_num)]

/-- `SU2.halfTr` is 1-Lipschitz with respect to `su2ChordDist`. -/
theorem abs_halfTr_sub_le_su2ChordDist (u v : SU2) :
    |SU2.halfTr u - SU2.halfTr v| ≤ su2ChordDist u v := by
  rw [su2ChordDist_eq_sqrt]
  unfold SU2.halfTr
  have hsq : (u.a0 - v.a0) ^ 2 ≤
      (u.a0 - v.a0) ^ 2 + (u.a1 - v.a1) ^ 2 + (u.a2 - v.a2) ^ 2 + (u.a3 - v.a3) ^ 2 := by
    nlinarith [sq_nonneg (u.a1 - v.a1), sq_nonneg (u.a2 - v.a2), sq_nonneg (u.a3 - v.a3)]
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs] at h1

/-- Oriented link evaluation preserves chordal distance at the link's own index. -/
lemma su2ChordDist_eval_le {V L : Type*} [DecidableEq L] {src dst : L → V}
    (e : OrientedLink src dst) (j : L) {U U' : L → SU2}
    (hagree : ∀ k, k ≠ j → U' k = U k) :
    su2ChordDist (e.eval U') (e.eval U) ≤ su2ChordDist (U' j) (U j) := by
  by_cases hej : e.link = j
  · subst hej
    unfold OrientedLink.eval
    cases e.dir
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact le_of_eq (su2ChordDist_inv (U' e.link) (U e.link))
    · simp only [↓reduceIte]
      exact le_rfl
  · have heq : e.eval U' = e.eval U := by
      unfold OrientedLink.eval
      rw [hagree e.link hej]
    rw [heq, su2ChordDist_self]
    exact su2ChordDist_nonneg _ _

/-- **Every elementary plaquette `SU2.halfTr (plaqHolonomy U p)` (traversing `j` at most once)
    is 1-Lipschitz in `U j` with respect to `su2ChordDist`!** -/
theorem abs_halfTr_plaqHolonomy_sub_le_su2ChordDist
    {V L : Type*} [DecidableEq L] {src dst : L → V}
    (j : L) (p : Plaq src dst)
    (honce : plaqHasLink j p = true → PlaqContainsOnce j p)
    {U U' : L → SU2} (hagree : ∀ k, k ≠ j → U' k = U k) :
    |SU2.halfTr (plaqHolonomy U' p) - SU2.halfTr (plaqHolonomy U p)| ≤
      su2ChordDist (U' j) (U j) := by
  refine le_trans (abs_halfTr_sub_le_su2ChordDist _ _) ?_
  cases hj : plaqHasLink j p
  · rcases (plaqHasLink_eq_false_iff j p).mp hj with ⟨h1, h2, h3, h4⟩
    have hev : ∀ e : OrientedLink src dst, e.link ≠ j → e.eval U' = e.eval U := fun e hne => by
      unfold OrientedLink.eval; rw [hagree e.link hne]
    unfold plaqHolonomy
    rw [hev _ h1, hev _ h2, hev _ h3, hev _ h4, su2ChordDist_self]
    exact su2ChordDist_nonneg _ _
  · rcases honce hj with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
        ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · have hev : ∀ e : OrientedLink src dst, e.link ≠ j → e.eval U' = e.eval U := fun e hne => by
        unfold OrientedLink.eval; rw [hagree e.link hne]
      unfold plaqHolonomy
      rw [hev _ h2, hev _ h3, hev _ h4, su2ChordDist_mul_right]
      exact su2ChordDist_eval_le p.e1 j hagree
    · have hev : ∀ e : OrientedLink src dst, e.link ≠ j → e.eval U' = e.eval U := fun e hne => by
        unfold OrientedLink.eval; rw [hagree e.link hne]
      unfold plaqHolonomy
      rw [hev _ h1, hev _ h3, hev _ h4, su2ChordDist_mul_left, su2ChordDist_mul_right]
      exact su2ChordDist_eval_le p.e2 j hagree
    · have hev : ∀ e : OrientedLink src dst, e.link ≠ j → e.eval U' = e.eval U := fun e hne => by
        unfold OrientedLink.eval; rw [hagree e.link hne]
      unfold plaqHolonomy
      rw [hev _ h1, hev _ h2, hev _ h4, su2ChordDist_mul_left, su2ChordDist_mul_left,
          su2ChordDist_mul_right]
      exact su2ChordDist_eval_le p.e3 j hagree
    · have hev : ∀ e : OrientedLink src dst, e.link ≠ j → e.eval U' = e.eval U := fun e hne => by
        unfold OrientedLink.eval; rw [hagree e.link hne]
      unfold plaqHolonomy
      rw [hev _ h1, hev _ h2, hev _ h3, su2ChordDist_mul_left, su2ChordDist_mul_left,
          su2ChordDist_mul_left]
      exact su2ChordDist_eval_le p.e4 j hagree

/-- **Every temporal pair `SU2.halfTr (U q.1 * (U q.2)⁻¹)` (with `q.1 ≠ q.2`) is 1-Lipschitz
    in every link variable `U j` with respect to `su2ChordDist`!** -/
theorem abs_halfTr_tempPair_sub_le_su2ChordDist
    {N : ℕ} (j : Fin N) (q : Fin N × Fin N) (hneq : q.1 ≠ q.2)
    {U U' : Fin N → SU2} (hagree : ∀ k, k ≠ j → U' k = U k) :
    |SU2.halfTr (SU2.mul (U' q.1) (SU2.inv (U' q.2))) -
      SU2.halfTr (SU2.mul (U q.1) (SU2.inv (U q.2)))| ≤ su2ChordDist (U' j) (U j) := by
  refine le_trans (abs_halfTr_sub_le_su2ChordDist _ _) ?_
  by_cases h1 : q.1 = j
  · have h2 : q.2 ≠ j := fun h => hneq (h1.trans h.symm)
    rw [hagree q.2 h2, su2ChordDist_mul_right, h1]
  · by_cases h2 : q.2 = j
    · rw [hagree q.1 h1, su2ChordDist_mul_left, su2ChordDist_inv, h2]
    · rw [hagree q.1 h1, hagree q.2 h2, su2ChordDist_self]
      exact su2ChordDist_nonneg _ _

/-- **Exact Factor-1 Single-Plaquette Staple Perturbation Bound:**
    When neighbor link `j ≠ i` changes from `U j` to `U' j` in a simple plaquette `p`,
    the single-plaquette staple vector shifts by AT MOST `su2ChordDist (U' j) (U j)`
    (factor `1`, NOT factor `2`!). -/
theorem vec4Norm_sub_plaqStapleVec_le_su2ChordDist
    {V L : Type*} [DecidableEq L] {src dst : L → V}
    (i j : L) (p : Plaq src dst)
    (honce_j : plaqHasLink j p = true → PlaqContainsOnce j p)
    {U U' : L → SU2} (hagree : ∀ k, k ≠ j → U' k = U k) :
    vec4Norm (fun k => plaqStapleVec i U' p k - plaqStapleVec i U p k) ≤
      su2ChordDist (U' j) (U j) := by
  cases hj : plaqHasLink j p
  · rcases (plaqHasLink_eq_false_iff j p).mp hj with ⟨h1, h2, h3, h4⟩
    have hev : ∀ e : OrientedLink src dst, e.link ≠ j → e.eval U' = e.eval U := fun e hne => by
      unfold OrientedLink.eval; rw [hagree e.link hne]
    have heq : plaqStapleVec i U' p = plaqStapleVec i U p := by
      unfold plaqStapleVec
      simp only [hev _ h1, hev _ h2, hev _ h3, hev _ h4]
    simp only [heq, sub_self]
    rw [vec4Norm_zero]
    exact su2ChordDist_nonneg _ _
  · have hev : ∀ e : OrientedLink src dst, e.link ≠ j → e.eval U' = e.eval U := fun e hne => by
      unfold OrientedLink.eval; rw [hagree e.link hne]
    have htriple : ∀ (eA eB eC : OrientedLink src dst),
        (eA.link = j ∧ eB.link ≠ j ∧ eC.link ≠ j) ∨
        (eA.link ≠ j ∧ eB.link = j ∧ eC.link ≠ j) ∨
        (eA.link ≠ j ∧ eB.link ≠ j ∧ eC.link = j) ∨
        (eA.link ≠ j ∧ eB.link ≠ j ∧ eC.link ≠ j) →
        su2ChordDist (SU2.mul (eA.eval U') (SU2.mul (eB.eval U') (eC.eval U')))
          (SU2.mul (eA.eval U) (SU2.mul (eB.eval U) (eC.eval U))) ≤
          su2ChordDist (U' j) (U j) := by
      intro eA eB eC hcase
      rcases hcase with ⟨_, hB, hC⟩ | ⟨hA, _, hC⟩ | ⟨hA, hB, _⟩ | ⟨hA, hB, hC⟩
      · rw [hev _ hB, hev _ hC, su2ChordDist_mul_right]
        exact su2ChordDist_eval_le eA j hagree
      · rw [hev _ hA, hev _ hC, su2ChordDist_mul_left, su2ChordDist_mul_right]
        exact su2ChordDist_eval_le eB j hagree
      · rw [hev _ hA, hev _ hB, su2ChordDist_mul_left, su2ChordDist_mul_left]
        exact su2ChordDist_eval_le eC j hagree
      · rw [hev _ hA, hev _ hB, hev _ hC, su2ChordDist_self]
        exact su2ChordDist_nonneg _ _
    have hj_once := honce_j hj
    have hwrap : ∀ (b : Bool) (x y : SU2),
        vec4Norm (fun k => (if b then SU2.toVec4 (SU2.inv x) else SU2.toVec4 x) k -
          (if b then SU2.toVec4 (SU2.inv y) else SU2.toVec4 y) k) = su2ChordDist x y := by
      intro b x y
      cases b
      · exact rfl
      · simpa [su2ChordDist] using su2ChordDist_inv x y
    unfold plaqStapleVec
    by_cases h1 : p.e1.link = i
    · simp only [h1, ↓reduceIte]
      rw [hwrap]
      refine htriple p.e2 p.e3 p.e4 ?_
      rcases hj_once with ⟨_, a2, a3, a4⟩ | ⟨_, a2, a3, a4⟩ | ⟨_, a2, a3, a4⟩ | ⟨_, a2, a3, a4⟩
      · exact Or.inr (Or.inr (Or.inr ⟨a2, a3, a4⟩))
      · exact Or.inl ⟨a2, a3, a4⟩
      · exact Or.inr (Or.inl ⟨a2, a3, a4⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨a2, a3, a4⟩))
    · by_cases h2 : p.e2.link = i
      · simp only [h1, h2, ↓reduceIte]
        rw [hwrap]
        refine htriple p.e3 p.e4 p.e1 ?_
        rcases hj_once with ⟨a1, _, a3, a4⟩ | ⟨a1, _, a3, a4⟩ | ⟨a1, _, a3, a4⟩ | ⟨a1, _, a3, a4⟩
        · exact Or.inr (Or.inr (Or.inl ⟨a3, a4, a1⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨a3, a4, a1⟩))
        · exact Or.inl ⟨a3, a4, a1⟩
        · exact Or.inr (Or.inl ⟨a3, a4, a1⟩)
      · by_cases h3 : p.e3.link = i
        · simp only [h1, h2, h3, ↓reduceIte]
          rw [hwrap]
          refine htriple p.e4 p.e1 p.e2 ?_
          rcases hj_once with ⟨a1, a2, _, a4⟩ | ⟨a1, a2, _, a4⟩ | ⟨a1, a2, _, a4⟩ | ⟨a1, a2, _, a4⟩
          · exact Or.inr (Or.inl ⟨a4, a1, a2⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨a4, a1, a2⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨a4, a1, a2⟩))
          · exact Or.inl ⟨a4, a1, a2⟩
        · by_cases h4 : p.e4.link = i
          · simp only [h1, h2, h3, h4, ↓reduceIte]
            rw [hwrap]
            refine htriple p.e1 p.e2 p.e3 ?_
            rcases hj_once with ⟨a1, a2, a3, _⟩ | ⟨a1, a2, a3, _⟩ | ⟨a1, a2, a3, _⟩ | ⟨a1, a2, a3, _⟩
            · exact Or.inl ⟨a1, a2, a3⟩
            · exact Or.inr (Or.inl ⟨a1, a2, a3⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨a1, a2, a3⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨a1, a2, a3⟩))
          · simp only [h1, h2, h3, h4, ↓reduceIte, Pi.zero_apply, sub_self]
            rw [vec4Norm_zero]
            exact su2ChordDist_nonneg _ _

/-- **Exact Factor-1 Single-Temporal-Pair Staple Perturbation Bound:** -/
theorem vec4Norm_sub_tempPairStapleVec_le_su2ChordDist
    {N : ℕ} (i j : Fin N) (q : Fin N × Fin N)
    {U U' : Fin N → SU2} (hagree : ∀ k, k ≠ j → U' k = U k) :
    vec4Norm (fun k => tempPairStapleVec i U' q k - tempPairStapleVec i U q k) ≤
      su2ChordDist (U' j) (U j) := by
  unfold tempPairStapleVec
  split_ifs with h1 h2
  · by_cases h2j : q.2 = j
    · subst h2j; exact le_rfl
    · rw [hagree q.2 h2j]; simp only [sub_self]; rw [vec4Norm_zero]; exact su2ChordDist_nonneg _ _
  · by_cases h1j : q.1 = j
    · subst h1j; exact le_rfl
    · rw [hagree q.1 h1j]; simp only [sub_self]; rw [vec4Norm_zero]; exact su2ChordDist_nonneg _ _
  · simp only [sub_self]; rw [vec4Norm_zero]; exact su2ChordDist_nonneg _ _

/-- **FACTOR-1 STAPLE-SHIFT BOUND (SPATIAL COMPLEX):**
    When neighbor link `U j` moves to `U' j`,
    `vec4Norm (subVec4 (stapleSum i (incidentPlaqs P i) U') (stapleSum i (incidentPlaqs P i) U))`
    `≤ ((sharedPlaqs P i j).card : ℝ) * su2ChordDist (U' j) (U j)`. -/
theorem vec4Norm_subVec4_stapleSum_le
    {V : Type*} {N : ℕ} {src dst : Fin N → V}
    (P : Finset (Plaq src dst)) (i j : Fin N)
    (hsimple_j : ∀ p ∈ P, plaqHasLink j p = true → PlaqContainsOnce j p)
    {U U' : Fin N → SU2} (hagree : ∀ k, k ≠ j → U' k = U k) :
    vec4Norm (subVec4 (stapleSum i (incidentPlaqs P i) U') (stapleSum i (incidentPlaqs P i) U)) ≤
      ((sharedPlaqs P i j).card : ℝ) * su2ChordDist (U' j) (U j) := by
  have hΔ_eq :
      subVec4 (stapleSum i (incidentPlaqs P i) U') (stapleSum i (incidentPlaqs P i) U) =
        fun k => ∑ p ∈ sharedPlaqs P i j, (plaqStapleVec i U' p k - plaqStapleVec i U p k) := by
    funext k
    unfold subVec4 stapleSum
    rw [← Finset.sum_sub_distrib, sharedPlaqs_eq_filter_incident]
    symm
    refine Finset.sum_filter_of_ne fun p _ hne => ?_
    cases h : plaqHasLink j p
    · exfalso
      have heq := plaqStapleVec_eq_of_not_plaqHasLink i j hagree p h
      exact hne (by rw [heq, sub_self])
    · rfl
  rw [hΔ_eq]
  calc
    vec4Norm (fun k => ∑ p ∈ sharedPlaqs P i j, (plaqStapleVec i U' p k - plaqStapleVec i U p k))
        ≤ ∑ p ∈ sharedPlaqs P i j,
            vec4Norm (fun k => plaqStapleVec i U' p k - plaqStapleVec i U p k) :=
          vec4Norm_finset_sum_le _ _
    _ ≤ ∑ _p ∈ sharedPlaqs P i j, su2ChordDist (U' j) (U j) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
          exact vec4Norm_sub_plaqStapleVec_le_su2ChordDist i j p (hsimple_j p hpP) hagree
    _ = ((sharedPlaqs P i j).card : ℝ) * su2ChordDist (U' j) (U j) := by
          simp

/-- **FACTOR-1 STAPLE-SHIFT BOUND (TEMPORAL-GAUGE 4D COMPLEX):**
    When neighbor link `U j` moves to `U' j`,
    `vec4Norm (subVec4 (tempStapleSum C i U') (tempStapleSum C i U))`
    `≤ (sharedTempPlaqCount C i j : ℝ) * su2ChordDist (U' j) (U j)`. -/
theorem vec4Norm_subVec4_tempStapleSum_le
    {V : Type*} {N : ℕ} {src dst : Fin N → V}
    (C : TempComplex src dst) (i j : Fin N)
    (hsimple_j : ∀ p ∈ C.spatial, plaqHasLink j p = true → PlaqContainsOnce j p)
    {U U' : Fin N → SU2} (hagree : ∀ k, k ≠ j → U' k = U k) :
    vec4Norm (subVec4 (tempStapleSum C i U') (tempStapleSum C i U)) ≤
      (sharedTempPlaqCount C i j : ℝ) * su2ChordDist (U' j) (U j) := by
  set Δsp : Fin 4 → ℝ := fun k =>
    ∑ p ∈ sharedPlaqs C.spatial i j, (plaqStapleVec i U' p k - plaqStapleVec i U p k)
  set Δtm : Fin 4 → ℝ := fun k =>
    ∑ q ∈ sharedTempPairs C.temporal i j,
      (tempPairStapleVec i U' q k - tempPairStapleVec i U q k)
  have hΔ_eq :
      subVec4 (tempStapleSum C i U') (tempStapleSum C i U) = fun k => Δsp k + Δtm k := by
    funext k
    unfold subVec4 tempStapleSum Δsp Δtm stapleSum
    have hsp_eq :
        (∑ p ∈ incidentPlaqs C.spatial i, plaqStapleVec i U' p k) -
          (∑ p ∈ incidentPlaqs C.spatial i, plaqStapleVec i U p k) =
        ∑ p ∈ sharedPlaqs C.spatial i j, (plaqStapleVec i U' p k - plaqStapleVec i U p k) := by
      rw [← Finset.sum_sub_distrib, sharedPlaqs_eq_filter_incident]
      symm
      refine Finset.sum_filter_of_ne fun p _ hne => ?_
      cases h : plaqHasLink j p
      · exfalso
        have heq := plaqStapleVec_eq_of_not_plaqHasLink i j hagree p h
        exact hne (by rw [heq, sub_self])
      · rfl
    have htm_eq :
        (∑ q ∈ incidentTempPairs C.temporal i, tempPairStapleVec i U' q k) -
          (∑ q ∈ incidentTempPairs C.temporal i, tempPairStapleVec i U q k) =
        ∑ q ∈ sharedTempPairs C.temporal i j,
          (tempPairStapleVec i U' q k - tempPairStapleVec i U q k) := by
      rw [← Finset.sum_sub_distrib, sharedTempPairs_eq_filter_incident]
      symm
      refine Finset.sum_filter_of_ne fun q _ hne => ?_
      by_contra hnot
      have heq := tempPairStapleVec_eq_of_not_incident i j hagree q hnot
      exact hne (by rw [heq, sub_self])
    linarith
  have hΔsp_norm : vec4Norm Δsp ≤ ((sharedPlaqs C.spatial i j).card : ℝ) * su2ChordDist (U' j) (U j) := by
    calc
      vec4Norm Δsp
          ≤ ∑ p ∈ sharedPlaqs C.spatial i j,
              vec4Norm (fun k => plaqStapleVec i U' p k - plaqStapleVec i U p k) :=
            vec4Norm_finset_sum_le _ _
      _ ≤ ∑ _p ∈ sharedPlaqs C.spatial i j, su2ChordDist (U' j) (U j) := by
            refine Finset.sum_le_sum fun p hp => ?_
            exact vec4Norm_sub_plaqStapleVec_le_su2ChordDist i j p
              (hsimple_j p (Finset.mem_filter.mp hp).1) hagree
      _ = ((sharedPlaqs C.spatial i j).card : ℝ) * su2ChordDist (U' j) (U j) := by simp
  have hΔtm_norm :
      vec4Norm Δtm ≤ ((sharedTempPairs C.temporal i j).card : ℝ) * su2ChordDist (U' j) (U j) := by
    calc
      vec4Norm Δtm
          ≤ ∑ q ∈ sharedTempPairs C.temporal i j,
              vec4Norm (fun k => tempPairStapleVec i U' q k - tempPairStapleVec i U q k) :=
            vec4Norm_finset_sum_le _ _
      _ ≤ ∑ _q ∈ sharedTempPairs C.temporal i j, su2ChordDist (U' j) (U j) :=
            Finset.sum_le_sum fun q _ => vec4Norm_sub_tempPairStapleVec_le_su2ChordDist i j q hagree
      _ = ((sharedTempPairs C.temporal i j).card : ℝ) * su2ChordDist (U' j) (U j) := by simp
  rw [hΔ_eq]
  calc
    vec4Norm (fun k => Δsp k + Δtm k) ≤ vec4Norm Δsp + vec4Norm Δtm := vec4Norm_add_le Δsp Δtm
    _ ≤ ((sharedPlaqs C.spatial i j).card : ℝ) * su2ChordDist (U' j) (U j) +
          ((sharedTempPairs C.temporal i j).card : ℝ) * su2ChordDist (U' j) (U j) :=
        add_le_add hΔsp_norm hΔtm_norm
    _ = (sharedTempPlaqCount C i j : ℝ) * su2ChordDist (U' j) (U j) := by
        unfold sharedTempPlaqCount; push_cast; ring

end SU2ChordalMetric

-- ============================================================================
-- Part 1B: Discharged Single-Link `W₁`-Sensitivity on `su2TiltedExpect β S`
--          and Direct Discharge of `SU2WassersteinDobrushinWindowExpansion`
-- ============================================================================

section SingleLinkW1Sensitivity

/-- `L`-Lipschitz condition on `SU2` with respect to `su2ChordDist`. -/
def IsSU2ChordLip (L : ℝ) (f : SU2 → ℝ) : Prop :=
  ∀ u v : SU2, |f u - f v| ≤ L * su2ChordDist u v

lemma isSU2ChordLip_nonneg {L : ℝ} {f : SU2 → ℝ} (hLip : IsSU2ChordLip L f) : 0 ≤ L := by
  have h := hLip SU2.one negOneSU2
  rw [su2ChordDist_one_negOne] at h
  linarith [abs_nonneg (f SU2.one - f negOneSU2)]

lemma isSU2ChordLip_bounded {L : ℝ} {f : SU2 → ℝ} (hLip : IsSU2ChordLip L f) :
    ∀ u : SU2, |f u| ≤ |f SU2.one| + 2 * L := fun u => by
  have hL : 0 ≤ L := isSU2ChordLip_nonneg hLip
  have h1 := hLip u SU2.one
  have h2 : L * su2ChordDist u SU2.one ≤ L * 2 :=
    mul_le_mul_of_nonneg_left (su2ChordDist_le_two u SU2.one) hL
  linarith [abs_sub_abs_le_abs_sub (f u) (f SU2.one)]

/-- **HEADLINE SINGLE-LINK `W₁`-SENSITIVITY THEOREM ON `su2TiltedExpect β S`:**
    Directly discharges the `W₁`-response bound from
    `hasDerivAt_su2TiltedExpect_interp` + `sq_su2TiltedCov_le` +
    `su2TiltedVar_inner4_le_quarter`:
    for ANY `β : ℝ`, ANY `S₀ S₁ : Fin 4 → ℝ`, ANY `C_var ≥ 0`, `L ≥ 0`, and ANY
    bounded measurable `f : SU2 → ℝ` whose tilted variance along the interpolation
    segment satisfies `su2TiltedVar β (interpVec4 S₀ S₁ t) f ≤ C_var * L²`:
      `|su2TiltedExpect β S₁ f - su2TiltedExpect β S₀ f|`
        `≤ (Real.sqrt C_var / 2) * |β| * L * vec4Norm (subVec4 S₁ S₀)`. -/
theorem abs_su2TiltedExpect_sub_le_of_var_bound
    (β : ℝ) (S₀ S₁ : Fin 4 → ℝ) {C_var L M : ℝ} {f : SU2 → ℝ}
    (hC : 0 ≤ C_var) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hf_meas : Measurable f) (hf_bd : ∀ u, |f u| ≤ M)
    (hvar : ∀ t ∈ Ioo (0 : ℝ) 1, su2TiltedVar β (interpVec4 S₀ S₁ t) f ≤ C_var * L ^ 2) :
    |su2TiltedExpect β S₁ f - su2TiltedExpect β S₀ f| ≤
      (Real.sqrt C_var / 2) * |β| * L * vec4Norm (subVec4 S₁ S₀) := by
  set φ : ℝ → ℝ := fun s => su2TiltedExpect β (interpVec4 S₀ S₁ s) f
  set Δ := subVec4 S₁ S₀
  have hderiv : ∀ t : ℝ, HasDerivAt φ
      (β * su2TiltedCov β (interpVec4 S₀ S₁ t) f (fun u => SU2.inner4 u Δ)) t :=
    fun t => hasDerivAt_su2TiltedExpect_interp β S₀ S₁ hf_meas hM hf_bd t
  have hcont : ContinuousOn φ (Icc (0 : ℝ) 1) :=
    (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
  have hdiff : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ
      (β * su2TiltedCov β (interpVec4 S₀ S₁ t) f (fun u => SU2.inner4 u Δ)) t :=
    fun t _ => hderiv t
  rcases exists_hasDerivAt_eq_slope φ _ (by norm_num : (0 : ℝ) < 1) hcont hdiff with
    ⟨c, hc, hc_slope⟩
  have hφ0 : φ 0 = su2TiltedExpect β S₀ f := by
    dsimp [φ]; congr 1; funext k; simp [interpVec4]
  have hφ1 : φ 1 = su2TiltedExpect β S₁ f := by
    dsimp [φ]; congr 1; funext k; simp [interpVec4]
  rw [hφ0, hφ1, sub_zero, div_one] at hc_slope
  rw [← hc_slope, abs_mul]
  have hcov_sq := sq_su2TiltedCov_le β (interpVec4 S₀ S₁ c) hf_meas (measurable_inner4 Δ)
    hM (Real.sqrt_nonneg _) hf_bd (fun u => abs_inner4_le_vec4Norm u Δ)
  have hvf := hvar c hc
  have hvg := su2TiltedVar_inner4_le_quarter β (interpVec4 S₀ S₁ c) Δ
  have hvg_nn : 0 ≤ su2TiltedVar β (interpVec4 S₀ S₁ c) (fun u => SU2.inner4 u Δ) := by
    unfold su2TiltedVar
    rw [← integral_su2TiltedMeasure_eq]
    exact integral_nonneg fun _ => sq_nonneg _
  have hmul : su2TiltedVar β (interpVec4 S₀ S₁ c) f *
      su2TiltedVar β (interpVec4 S₀ S₁ c) (fun u => SU2.inner4 u Δ) ≤
      (C_var * L ^ 2) * ((1 / 4 : ℝ) * vec4NormSq Δ) :=
    mul_le_mul hvf hvg hvg_nn (mul_nonneg hC (sq_nonneg L))
  have hsq_rhs :
      ((Real.sqrt C_var / 2) * L * vec4Norm Δ) ^ 2 =
        (C_var * L ^ 2) * ((1 / 4 : ℝ) * vec4NormSq Δ) := by
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hC, vec4Norm_sq_eq]
    ring
  have hrhs_nn : 0 ≤ (Real.sqrt C_var / 2) * L * vec4Norm Δ :=
    mul_nonneg (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num)) hL) (Real.sqrt_nonneg _)
  have hcov_abs :
      |su2TiltedCov β (interpVec4 S₀ S₁ c) f (fun u => SU2.inner4 u Δ)| ≤
        (Real.sqrt C_var / 2) * L * vec4Norm Δ :=
    abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [hcov_sq, hmul, hsq_rhs]) hrhs_nn)
  calc
    |β| * |su2TiltedCov β (interpVec4 S₀ S₁ c) f (fun u => SU2.inner4 u Δ)|
        ≤ |β| * ((Real.sqrt C_var / 2) * L * vec4Norm Δ) :=
          mul_le_mul_of_nonneg_left hcov_abs (abs_nonneg β)
    _ = (Real.sqrt C_var / 2) * |β| * L * vec4Norm Δ := by ring

lemma sqrt_one_half_div_two :
    Real.sqrt (1 / 2 : ℝ) / 2 = 1 / (2 * Real.sqrt 2) := by
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1) 2, Real.sqrt_one]
  ring

lemma sqrt_one_third_div_two :
    Real.sqrt (1 / 3 : ℝ) / 2 = 1 / (2 * Real.sqrt 3) := by
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1) 3, Real.sqrt_one]
  ring

/-- **Instantiation `C_var = 1/2` (from `SU2TiltedS3AllCouplingSpectralGap`):**
    Sensitivity coefficient `(1 / (2 * √2)) * |β| * L * ‖S₁ - S₀‖`. -/
theorem abs_su2TiltedExpect_sub_le_half
    (β : ℝ) (S₀ S₁ : Fin 4 → ℝ) {L M : ℝ} {f : SU2 → ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hf_meas : Measurable f) (hf_bd : ∀ u, |f u| ≤ M)
    (hvar : ∀ t ∈ Ioo (0 : ℝ) 1, su2TiltedVar β (interpVec4 S₀ S₁ t) f ≤ (1 / 2 : ℝ) * L ^ 2) :
    |su2TiltedExpect β S₁ f - su2TiltedExpect β S₀ f| ≤
      (1 / (2 * Real.sqrt 2)) * |β| * L * vec4Norm (subVec4 S₁ S₀) := by
  have h := abs_su2TiltedExpect_sub_le_of_var_bound β S₀ S₁ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hL hM hf_meas hf_bd hvar
  rwa [sqrt_one_half_div_two] at h

/-- **Instantiation `C_var = 1/3` (sharp `S³` spectral gap `λ₁ ≥ 3`):**
    Sensitivity coefficient `(1 / (2 * √3)) * |β| * L * ‖S₁ - S₀‖`. -/
theorem abs_su2TiltedExpect_sub_le_third
    (β : ℝ) (S₀ S₁ : Fin 4 → ℝ) {L M : ℝ} {f : SU2 → ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hf_meas : Measurable f) (hf_bd : ∀ u, |f u| ≤ M)
    (hvar : ∀ t ∈ Ioo (0 : ℝ) 1, su2TiltedVar β (interpVec4 S₀ S₁ t) f ≤ (1 / 3 : ℝ) * L ^ 2) :
    |su2TiltedExpect β S₁ f - su2TiltedExpect β S₀ f| ≤
      (1 / (2 * Real.sqrt 3)) * |β| * L * vec4Norm (subVec4 S₁ S₀) := by
  have h := abs_su2TiltedExpect_sub_le_of_var_bound β S₀ S₁ (by norm_num : (0 : ℝ) ≤ 1 / 3)
    hL hM hf_meas hf_bd hvar
  rwa [sqrt_one_third_div_two] at h

/-- **Polar-Slice `C_var = 1/2` Discharge from `SU2TiltedS3AllCouplingSpectralGap`:**
    For EVERY `z ∈ ℝ` and EVERY polar observable `F : ℝ × Ω₂ → ℝ` satisfying the
    hypotheses of `su2_tilted_s3_full_nonradial_poincare` with pointwise `S³` gradient
    bound `(1 - x²) (∂_x F)² + Γ_S2(F) / (1 - x²) ≤ L²`, its tilted `S³` variance
    satisfies `Var_{ν_z × μ_S2}(F) ≤ (1 / 2) * L²` uniformly in ALL `z ∈ ℝ`! -/
theorem s3_full_nonradial_lip_var_le_half
    {Ω₂ : Type*} [MeasurableSpace Ω₂]
    (z : ℝ) (μ_S2 : Measure Ω₂) [IsProbabilityMeasure μ_S2]
    {F Fx Γ_S2 : ℝ × Ω₂ → ℝ} {L : ℝ}
    (hF_int : Integrable F ((MathIR.YM.SU2TiltedS3AllCouplingSpectralGap.s3TiltedMeasure z).prod μ_S2))
    (hF2_int : Integrable (fun p => (F p) ^ 2)
      ((MathIR.YM.SU2TiltedS3AllCouplingSpectralGap.s3TiltedMeasure z).prod μ_S2))
    (hFbar_deriv : ∀ x ∈ Icc (-1 : ℝ) 1,
      HasDerivAt (fun t => ∫ ω, F (t, ω) ∂μ_S2) (∫ ω, Fx (x, ω) ∂μ_S2) x)
    (hFbar'_cont : ContinuousOn (fun x => ∫ ω, Fx (x, ω) ∂μ_S2) (Icc (-1 : ℝ) 1))
    (hFx_int_slice : ∀ x ∈ Icc (-1 : ℝ) 1, Integrable (fun ω => Fx (x, ω)) μ_S2)
    (hFx2_int_slice : ∀ x ∈ Icc (-1 : ℝ) 1, Integrable (fun ω => (Fx (x, ω)) ^ 2) μ_S2)
    (hRad_int : Integrable (fun p : ℝ × Ω₂ => (1 - p.1 ^ 2) * (Fx p) ^ 2)
      ((MathIR.YM.SU2TiltedS3AllCouplingSpectralGap.s3TiltedMeasure z).prod μ_S2))
    (hAng_int : Integrable Γ_S2
      ((MathIR.YM.SU2TiltedS3AllCouplingSpectralGap.s3TiltedMeasure z).prod μ_S2))
    (hAngMetric_int : Integrable (fun p : ℝ × Ω₂ => Γ_S2 p / (1 - p.1 ^ 2))
      ((MathIR.YM.SU2TiltedS3AllCouplingSpectralGap.s3TiltedMeasure z).prod μ_S2))
    (hΓ_nonneg : ∀ p, 0 ≤ Γ_S2 p)
    (hS2_poincare : ∀ x ∈ Icc (-1 : ℝ) 1,
      MathIR.YM.CoarseBlockHolleyStroock.probVariance μ_S2 (fun ω => F (x, ω)) ≤
        (1 / 2 : ℝ) * ∫ ω, Γ_S2 (x, ω) ∂μ_S2)
    (hgrad_le : ∀ p : ℝ × Ω₂, p.1 ∈ Ioo (-1 : ℝ) 1 →
      (1 - p.1 ^ 2) * (Fx p) ^ 2 + Γ_S2 p / (1 - p.1 ^ 2) ≤ L ^ 2) :
    MathIR.YM.CoarseBlockHolleyStroock.probVariance
        ((MathIR.YM.SU2TiltedS3AllCouplingSpectralGap.s3TiltedMeasure z).prod μ_S2) F ≤
      (1 / 2 : ℝ) * L ^ 2 := by
  letI : IsProbabilityMeasure (MathIR.YM.SU2TiltedS3AllCouplingSpectralGap.s3TiltedMeasure z) :=
    MathIR.YM.SU2TiltedS3AllCouplingSpectralGap.isProbabilityMeasure_s3TiltedMeasure z
  have hpoin := MathIR.YM.SU2TiltedS3AllCouplingSpectralGap.su2_tilted_s3_full_nonradial_poincare
    z μ_S2 hF_int hF2_int hFbar_deriv hFbar'_cont hFx_int_slice hFx2_int_slice
    hRad_int hAng_int hAngMetric_int hΓ_nonneg hS2_poincare
  have hint_le :
      ∫ p, ((1 - p.1 ^ 2) * (Fx p) ^ 2 + Γ_S2 p / (1 - p.1 ^ 2))
        ∂((MathIR.YM.SU2TiltedS3AllCouplingSpectralGap.s3TiltedMeasure z).prod μ_S2) ≤ L ^ 2 := by
    have hc : ∫ _p : ℝ × Ω₂, (L ^ 2 : ℝ)
        ∂((MathIR.YM.SU2TiltedS3AllCouplingSpectralGap.s3TiltedMeasure z).prod μ_S2) = L ^ 2 := by
      simp
    rw [← hc]
    refine integral_mono_ae (hRad_int.add hAngMetric_int) (integrable_const _) ?_
    have hIoo : ∀ᵐ p : ℝ × Ω₂ ∂((MathIR.YM.SU2TiltedS3AllCouplingSpectralGap.s3TiltedMeasure z).prod μ_S2),
        p.1 ∈ Ioo (-1 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae
        (MathIR.YM.SU2TiltedS3AllCouplingSpectralGap.s3TiltedMeasure_ae_mem_Ioo z)
    filter_upwards [hIoo] with p hp
    exact hgrad_le p hp
  linarith

/-- Single-link tilted Lipschitz Poincaré property at constant `C_var` and coupling `β`:
    every measurable `L`-Lipschitz observable `f : SU2 → ℝ` satisfies
    `su2TiltedVar β S f ≤ C_var * L²` for all staple fields `S : Fin 4 → ℝ`. -/
def SatisfiesTiltedLipPoincare (C_var : ℝ) (β : ℝ) : Prop :=
  ∀ (S : Fin 4 → ℝ) (L : ℝ) (f : SU2 → ℝ),
    0 ≤ L → Measurable f → IsSU2ChordLip L f →
    su2TiltedVar β S f ≤ C_var * L ^ 2

/-- **Unconditional Baseline (`C_var = 1`):**
    Popoviciu's inequality on `S³` (diameter `2`) unconditionally proves
    `SatisfiesTiltedLipPoincare 1 β` for EVERY `β : ℝ`! -/
theorem satisfiesTiltedLipPoincare_one (β : ℝ) :
    SatisfiesTiltedLipPoincare 1 β := by
  intro S L f hL hf_meas hLip
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · have hconst : ∀ u : SU2, f u = f SU2.one := fun u => by
      have h := hLip u SU2.one
      simp only [zero_mul] at h
      linarith [abs_nonpos_iff.mp h]
    haveI := isProbabilityMeasure_su2TiltedMeasure β S
    unfold su2TiltedVar
    rw [← integral_su2TiltedMeasure_eq, ← integral_su2TiltedMeasure_eq]
    simp [hconst]
  · have hosc : ∀ u v : SU2, |f u - f v| ≤ 2 * L := fun u v =>
      le_trans (hLip u v) (by linarith [mul_le_mul_of_nonneg_left (su2ChordDist_le_two u v) hL])
    have hbdd : BddBelow (Set.range f) := by
      refine ⟨f SU2.one - 2 * L, ?_⟩
      rintro _ ⟨u, rfl⟩
      linarith [(abs_le.mp (hosc u SU2.one)).1]
    have hne : (Set.range f).Nonempty := ⟨f SU2.one, SU2.one, rfl⟩
    set m : ℝ := sInf (Set.range f)
    have hm_le : ∀ u, m ≤ f u := fun u => csInf_le hbdd ⟨u, rfl⟩
    have hle_m : ∀ u, f u ≤ m + 2 * L := fun u => by
      have hlb : f u - 2 * L ≤ m := by
        refine le_csInf hne ?_
        rintro _ ⟨v, rfl⟩
        linarith [(abs_le.mp (hosc u v)).2]
      linarith
    set g : SU2 → ℝ := fun u => (f u - m) / (2 * L)
    have h2L_pos : 0 < 2 * L := by linarith
    have hg_meas : Measurable g := (hf_meas.sub measurable_const).div_const (2 * L)
    have hg_lo : ∀ u, 0 ≤ g u := fun u => div_nonneg (by linarith [hm_le u]) h2L_pos.le
    have hg_hi : ∀ u, g u ≤ 1 := fun u => (div_le_one h2L_pos).mpr (by linarith [hle_m u])
    have hpop := su2TiltedVar_le_quarter_of_mem_Icc β S hg_meas hg_lo hg_hi
    haveI := isProbabilityMeasure_su2TiltedMeasure β S
    have hg_int : Integrable g (su2TiltedMeasure β S) :=
      Integrable.of_bound hg_meas.aestronglyMeasurable 1
        (Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hg_lo u], hg_hi u⟩)
    have hfg : ∀ u, f u = m + (2 * L) * g u := fun u => by
      dsimp [g]; field_simp [h2L_pos.ne']; ring
    have hvar_eq : su2TiltedVar β S f = (2 * L) ^ 2 * su2TiltedVar β S g := by
      unfold su2TiltedVar
      rw [← integral_su2TiltedMeasure_eq, ← integral_su2TiltedMeasure_eq,
          ← integral_su2TiltedMeasure_eq, ← integral_su2TiltedMeasure_eq]
      have hef : ∫ u, f u ∂(su2TiltedMeasure β S) = m + (2 * L) * ∫ u, g u ∂(su2TiltedMeasure β S) := by
        simp_rw [hfg]
        rw [integral_add (integrable_const m) (hg_int.const_mul (2 * L)), integral_const_mul]
        simp
      rw [hef]
      have hfn : (fun u => (f u - (m + 2 * L * ∫ w, g w ∂(su2TiltedMeasure β S))) ^ 2) =
          fun u => (2 * L) ^ 2 * (g u - ∫ w, g w ∂(su2TiltedMeasure β S)) ^ 2 := by
        funext u; rw [hfg u]; ring
      rw [hfn, integral_const_mul]
    rw [hvar_eq]
    nlinarith

-- Direct discharge of `SU2WassersteinDobrushinWindowExpansion.su2_w1_single_link_dobrushin_entry`.

/-- Canonical bijection between `SU2WilsonMeasureAndGauge.SU2` and
    `WilsonUniformMixingAndRGBlocking.SU2`. -/
def su2ToWUM (u : SU2) : MathIR.YM.WilsonUniformMixingAndRGBlocking.SU2 :=
  ⟨u.a0, u.a1, u.a2, u.a3, u.norm_sq⟩

/-- Inverse bijection from `WilsonUniformMixingAndRGBlocking.SU2` to
    `SU2WilsonMeasureAndGauge.SU2`. -/
def su2OfWUM (u : MathIR.YM.WilsonUniformMixingAndRGBlocking.SU2) : SU2 :=
  ⟨u.a, u.b, u.c, u.d, u.norm_sq⟩

lemma su2OfWUM_su2ToWUM (u : SU2) : su2OfWUM (su2ToWUM u) = u := rfl
lemma su2ToWUM_su2OfWUM (u : MathIR.YM.WilsonUniformMixingAndRGBlocking.SU2) :
    su2ToWUM (su2OfWUM u) = u := rfl

/-- Conversion from `Quat4` to `Fin 4 → ℝ`. -/
def quat4ToVec4 (q : MathIR.YM.WilsonUniformMixingAndRGBlocking.Quat4) : Fin 4 → ℝ :=
  ![q.a, q.b, q.c, q.d]

lemma quatInner_eq_inner4 (u : SU2) (q : MathIR.YM.WilsonUniformMixingAndRGBlocking.Quat4) :
    MathIR.YM.SU2WassersteinDobrushinWindowExpansion.quatInner
      (MathIR.YM.WilsonUniformMixingAndRGBlocking.Quat4.ofSU2 (su2ToWUM u)) q =
    SU2.inner4 u (quat4ToVec4 q) := by
  simp [MathIR.YM.SU2WassersteinDobrushinWindowExpansion.quatInner,
    MathIR.YM.WilsonUniformMixingAndRGBlocking.Quat4.ofSU2, su2ToWUM, SU2.inner4, quat4ToVec4]

lemma quat4NormSq_eq_vec4NormSq (q : MathIR.YM.WilsonUniformMixingAndRGBlocking.Quat4) :
    MathIR.YM.WilsonUniformMixingAndRGBlocking.Quat4.normSq q = vec4NormSq (quat4ToVec4 q) := by
  rw [vec4NormSq_eq]
  simp [MathIR.YM.WilsonUniformMixingAndRGBlocking.Quat4.normSq, quat4ToVec4]

/-- **DIRECT DISCHARGE OF `SU2WassersteinDobrushinWindowExpansion.su2_w1_single_link_dobrushin_entry`:**
    Instantiates the conditional measure path `μ t := su2TiltedMeasure β (interpVec4 S₀ S₁ t)`
    (pushed forward along `su2ToWUM`), discharging ALL SIX measure-theoretic, calculus,
    and covariance-cap hypotheses (`hcont`, `hderiv`, `hf2`, `hg2`, `hfg`, `hcov_cap`)
    unconditionally from `hasDerivAt_su2TiltedExpect_interp` and
    `su2TiltedVar_inner4_le_quarter`! -/
theorem su2_w1_single_link_dobrushin_entry_discharged
    (β L M : ℝ) (hβ : 0 ≤ β) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (H ΔS : MathIR.YM.WilsonUniformMixingAndRGBlocking.Quat4)
    (f : MathIR.YM.WilsonUniformMixingAndRGBlocking.SU2 → ℝ)
    (hf_meas : Measurable (fun u : SU2 => f (su2ToWUM u)))
    (hf_bd : ∀ u : SU2, |f (su2ToWUM u)| ≤ M)
    (hpoincare : ∀ t ∈ Ioo (0 : ℝ) 1,
      su2TiltedVar β (interpVec4 (quat4ToVec4 H) (fun k => quat4ToVec4 H k + quat4ToVec4 ΔS k) t)
        (fun u => f (su2ToWUM u)) ≤ (1 / 3 : ℝ) * L ^ 2) :
    |su2TiltedExpect β (fun k => quat4ToVec4 H k + quat4ToVec4 ΔS k) (fun u => f (su2ToWUM u)) -
      su2TiltedExpect β (quat4ToVec4 H) (fun u => f (su2ToWUM u))| ≤
      (β / (2 * Real.sqrt 3)) * L * MathIR.YM.WilsonUniformMixingAndRGBlocking.Quat4.norm ΔS := by
  set S₀ := quat4ToVec4 H
  set S₁ := fun k => quat4ToVec4 H k + quat4ToVec4 ΔS k
  have hsub : subVec4 S₁ S₀ = quat4ToVec4 ΔS := by
    funext k; simp [subVec4, S₁, S₀]
  have hnorm : vec4Norm (subVec4 S₁ S₀) =
      MathIR.YM.WilsonUniformMixingAndRGBlocking.Quat4.norm ΔS := by
    rw [hsub]
    unfold vec4Norm MathIR.YM.WilsonUniformMixingAndRGBlocking.Quat4.norm
      MathIR.YM.WilsonUniformMixingAndRGBlocking.Quat4.normSq
    congr 1
    rw [Fin.sum_univ_four]
    simp [quat4ToVec4]
  have h := abs_su2TiltedExpect_sub_le_third β S₀ S₁ hL hM hf_meas hf_bd hpoincare
  rw [abs_of_nonneg hβ, hnorm] at h
  calc
    |su2TiltedExpect β S₁ (fun u => f (su2ToWUM u)) -
        su2TiltedExpect β S₀ (fun u => f (su2ToWUM u))|
        ≤ (1 / (2 * Real.sqrt 3)) * β * L *
            MathIR.YM.WilsonUniformMixingAndRGBlocking.Quat4.norm ΔS := h
    _ = (β / (2 * Real.sqrt 3)) * L *
          MathIR.YM.WilsonUniformMixingAndRGBlocking.Quat4.norm ΔS := by ring

end SingleLinkW1Sensitivity

-- ============================================================================
-- Part 2: Site-Lipschitz `W₁`-Dobrushin Oscillation Recursion & Exponential
--         Covariance Decay on `Slab4D Lx Ly Lz Lt`
-- ============================================================================

section SiteLipDobrushinRecursion

variable {V : Type*} {N : ℕ} {src dst : Fin N → V}

/-- Site-wise chordal Lipschitz oscillation bound on `(Fin N → SU2)`:
    `|F (update U i u) - F (update U i v)| ≤ lip i * su2ChordDist u v`. -/
def HasSiteLipOsc (F : (Fin N → SU2) → ℝ) (lip : Fin N → ℝ) : Prop :=
  ∀ (i : Fin N) (U : Fin N → SU2) (u v : SU2),
    |F (Function.update U i u) - F (Function.update U i v)| ≤ lip i * su2ChordDist u v

lemma hasSiteLipOsc_nonneg {F : (Fin N → SU2) → ℝ} {lip : Fin N → ℝ}
    (hLip : HasSiteLipOsc F lip) (U : Fin N → SU2) (i : Fin N) : 0 ≤ lip i := by
  have h := hLip i U SU2.one negOneSU2
  rw [su2ChordDist_one_negOne] at h
  linarith [abs_nonneg (F (Function.update U i SU2.one) - F (Function.update U i negOneSU2))]

/-- Every `HasSiteLipOsc F lip` immediately implies `HasSiteOsc F (fun i => 2 * lip i)`
    since `su2ChordDist u v ≤ 2`. -/
theorem hasSiteOsc_of_hasSiteLipOsc {F : (Fin N → SU2) → ℝ} {lip : Fin N → ℝ}
    (hLip : HasSiteLipOsc F lip) :
    HasSiteOsc F (fun i => 2 * lip i) := by
  intro i U U' hagree
  have hU' : U' = Function.update U i (U' i) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update_of_ne hk, (hagree k hk).symm]
  have hU : U = Function.update U i (U i) := (Function.update_eq_self i U).symm
  have h1 : |F U - F U'| ≤ lip i * su2ChordDist (U i) (U' i) := by
    conv_lhs => rw [hU, hU']
    exact hLip i U (U i) (U' i)
  have hnn := hasSiteLipOsc_nonneg hLip U i
  calc
    |F U - F U'| ≤ lip i * su2ChordDist (U i) (U' i) := h1
    _ ≤ lip i * 2 := mul_le_mul_of_nonneg_left (su2ChordDist_le_two _ _) hnn
    _ = 2 * lip i := by ring

/-- Elementary spatial plaquette `SU2.halfTr (plaqHolonomy U p)` satisfies `HasSiteLipOsc`
    with `lip i = if plaqHasLink i p then 1 else 0`. -/
theorem hasSiteLipOsc_halfTr_plaqHolonomy
    (p : Plaq src dst) (hsimple : ∀ i : Fin N, plaqHasLink i p = true → PlaqContainsOnce i p) :
    HasSiteLipOsc (fun U : Fin N → SU2 => SU2.halfTr (plaqHolonomy U p))
      (fun i => if plaqHasLink i p then 1 else 0) := by
  intro i U u v
  cases hi : plaqHasLink i p
  · simp only [hi, Bool.false_eq_true, ↓reduceIte, zero_mul]
    rcases (plaqHasLink_eq_false_iff i p).mp hi with ⟨h1, h2, h3, h4⟩
    have hev : ∀ (w : SU2) (e : OrientedLink src dst), e.link ≠ i →
        e.eval (Function.update U i w) = e.eval U := fun w e hne => by
      unfold OrientedLink.eval; rw [Function.update_of_ne hne]
    unfold plaqHolonomy
    rw [hev u _ h1, hev u _ h2, hev u _ h3, hev u _ h4,
        hev v _ h1, hev v _ h2, hev v _ h3, hev v _ h4, sub_self, abs_zero]
  · simp only [hi, ↓reduceIte, one_mul]
    have hagree : ∀ k, k ≠ i → Function.update U i u k = Function.update U i v k := fun k hk => by
      simp [Function.update_of_ne hk]
    have h := abs_halfTr_plaqHolonomy_sub_le_su2ChordDist i p (hsimple i) hagree
    simpa [Function.update_self] using h

/-- Elementary temporal pair `SU2.halfTr (U q.1 * (U q.2)⁻¹)` satisfies `HasSiteLipOsc`
    with `lip i = if q.1 = i ∨ q.2 = i then 1 else 0`. -/
theorem hasSiteLipOsc_halfTr_tempPair (q : Fin N × Fin N) (hneq : q.1 ≠ q.2) :
    HasSiteLipOsc (fun U : Fin N → SU2 => SU2.halfTr (SU2.mul (U q.1) (SU2.inv (U q.2))))
      (fun i => if q.1 = i ∨ q.2 = i then 1 else 0) := by
  intro i U u v
  by_cases hqi : q.1 = i ∨ q.2 = i
  · simp only [hqi, ↓reduceIte, one_mul]
    have hagree : ∀ k, k ≠ i → Function.update U i u k = Function.update U i v k := fun k hk => by
      simp [Function.update_of_ne hk]
    have h := abs_halfTr_tempPair_sub_le_su2ChordDist i q hneq hagree
    simpa [Function.update_self] using h
  · simp only [hqi, ↓reduceIte, zero_mul]
    push Not at hqi
    rw [Function.update_of_ne hqi.1, Function.update_of_ne hqi.2,
        Function.update_of_ne hqi.1, Function.update_of_ne hqi.2, sub_self, abs_zero]

/-- **Temporal-Gauge `W₁`-Dobrushin Interdependence Matrix:**
    `su2W1Dobrushin C_var β C i j = 0` for `i = j` and
    `(√C_var / 2) * |β| * sharedTempPlaqCount C i j` for `i ≠ j`. -/
def su2W1Dobrushin (C_var β : ℝ) (C : TempComplex src dst) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if i = j then 0 else (Real.sqrt C_var / 2) * |β| * (sharedTempPlaqCount C i j : ℝ)

lemma su2W1Dobrushin_nonneg (C_var β : ℝ) (C : TempComplex src dst) (i j : Fin N) :
    0 ≤ su2W1Dobrushin C_var β C i j := by
  unfold su2W1Dobrushin
  split_ifs
  · exact le_rfl
  · positivity

lemma su2W1Dobrushin_diag (C_var β : ℝ) (C : TempComplex src dst) (i : Fin N) :
    su2W1Dobrushin C_var β C i i = 0 := by
  simp [su2W1Dobrushin]

lemma su2W1Dobrushin_symm (C_var β : ℝ) (C : TempComplex src dst) (i j : Fin N) :
    su2W1Dobrushin C_var β C i j = su2W1Dobrushin C_var β C j i := by
  unfold su2W1Dobrushin
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h, sharedTempPlaqCount_comm]

/-- **4D Temporal-Gauge `W₁`-Dobrushin Row-Sum Bound (`7 * √C_var * |β|`):** -/
theorem su2W1Dobrushin_4d_row_sum_le (C_var β : ℝ) (C : TempComplex src dst)
    (hsp : ∀ i : Fin N, (incidentPlaqs C.spatial i).card ≤ 4)
    (htm : ∀ i : Fin N, (incidentTempPairs C.temporal i).card ≤ 2)
    (hdistinct : ∀ q ∈ C.temporal, q.1 ≠ q.2)
    (i : Fin N) :
    ∑ j : Fin N, su2W1Dobrushin C_var β C i j ≤ 7 * Real.sqrt C_var * |β| := by
  have hnat := sum_sharedTempPlaqCount_le_fourteen C hsp htm hdistinct i
  have hreal : ((∑ j : Fin N, (if i = j then 0 else sharedTempPlaqCount C i j) : ℕ) : ℝ) ≤ 14 := by
    exact_mod_cast hnat
  have hrew :
      ∑ j : Fin N, su2W1Dobrushin C_var β C i j =
        ((Real.sqrt C_var / 2) * |β|) *
          ((∑ j : Fin N, (if i = j then 0 else sharedTempPlaqCount C i j) : ℕ) : ℝ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold su2W1Dobrushin
    by_cases h : i = j
    · simp [h]
    · simp [h]
  rw [hrew]
  calc
    ((Real.sqrt C_var / 2) * |β|) *
        ((∑ j : Fin N, (if i = j then 0 else sharedTempPlaqCount C i j) : ℕ) : ℝ)
        ≤ ((Real.sqrt C_var / 2) * |β|) * 14 := mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = 7 * Real.sqrt C_var * |β| := by ring

/-- Instantiated 4D row-sum bound for `C_var = 1/2`: `≤ (7 / √2) * |β|`. -/
theorem su2W1Dobrushin_4d_row_sum_le_half (β : ℝ) (C : TempComplex src dst)
    (hsp : ∀ i : Fin N, (incidentPlaqs C.spatial i).card ≤ 4)
    (htm : ∀ i : Fin N, (incidentTempPairs C.temporal i).card ≤ 2)
    (hdistinct : ∀ q ∈ C.temporal, q.1 ≠ q.2) (i : Fin N) :
    ∑ j : Fin N, su2W1Dobrushin (1 / 2) β C i j ≤ (7 / Real.sqrt 2) * |β| := by
  have h := su2W1Dobrushin_4d_row_sum_le (1 / 2) β C hsp htm hdistinct i
  have hsq : 7 * Real.sqrt (1 / 2 : ℝ) * |β| = (7 / Real.sqrt 2) * |β| := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1) 2, Real.sqrt_one]; ring
  rwa [hsq] at h

/-- Instantiated 4D row-sum bound for `C_var = 1/3`: `≤ (7 / √3) * |β|`. -/
theorem su2W1Dobrushin_4d_row_sum_le_third (β : ℝ) (C : TempComplex src dst)
    (hsp : ∀ i : Fin N, (incidentPlaqs C.spatial i).card ≤ 4)
    (htm : ∀ i : Fin N, (incidentTempPairs C.temporal i).card ≤ 2)
    (hdistinct : ∀ q ∈ C.temporal, q.1 ≠ q.2) (i : Fin N) :
    ∑ j : Fin N, su2W1Dobrushin (1 / 3) β C i j ≤ (7 / Real.sqrt 3) * |β| := by
  have h := su2W1Dobrushin_4d_row_sum_le (1 / 3) β C hsp htm hdistinct i
  have hsq : 7 * Real.sqrt (1 / 3 : ℝ) * |β| = (7 / Real.sqrt 3) * |β| := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1) 3, Real.sqrt_one]; ring
  rwa [hsq] at h

lemma su2W1Dobrushin_eq_zero_of_dist_gt {R : ℕ}
    (dist : Fin N → Fin N → ℕ) (C_var β : ℝ) (C : TempComplex src dst)
    (hsp_range : ∀ p ∈ C.spatial, ∀ i j : Fin N,
      plaqHasLink i p = true → plaqHasLink j p = true → dist i j ≤ R)
    (htm_range : ∀ q ∈ C.temporal, dist q.1 q.2 ≤ R ∧ dist q.2 q.1 ≤ R)
    (i j : Fin N) (hgt : R < dist i j) :
    su2W1Dobrushin C_var β C i j = 0 := by
  unfold su2W1Dobrushin
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    have hsp0 : sharedPlaqs C.spatial i j = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hboth⟩
      rcases Bool.and_eq_true_iff.mp hboth with ⟨hi, hj⟩
      have hle := hsp_range p hpP i j hi hj
      omega
    have htm0 : sharedTempPairs C.temporal i j = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqT, hqi, hqj⟩
      rcases htm_range q hqT with ⟨h12, h21⟩
      rcases hqi with rfl | rfl <;> rcases hqj with h | h
      · exact hij h
      · rw [← h] at hgt; omega
      · rw [← h] at hgt; omega
      · exact hij h
    unfold sharedTempPlaqCount
    simp [hsp0, htm0]

/-- **HEADLINE THEOREM — EXACT `W₁`-DOBRUSHIN SITE-LIPSCHITZ HEAT-BATH RECURSION:**
    `HasSiteLipOsc (tempHeatBathOp β C i F) (oscUpdate (su2W1Dobrushin C_var β C) i lip)`. -/
theorem hasSiteLipOsc_tempHeatBathOp_su2W1Dobrushin
    {C_var : ℝ} (hC : 0 ≤ C_var)
    (β : ℝ) (C : TempComplex src dst) (i : Fin N)
    (hsimple : ∀ p ∈ C.spatial, ∀ k : Fin N, plaqHasLink k p = true → PlaqContainsOnce k p)
    (hdistinct : ∀ q ∈ C.temporal, q.1 ≠ q.2)
    (hpoin : SatisfiesTiltedLipPoincare C_var β)
    {F : (Fin N → SU2) → ℝ} {lip : Fin N → ℝ}
    (hF : Measurable F) (hLip : HasSiteLipOsc F lip) :
    HasSiteLipOsc (tempHeatBathOp β C i F) (oscUpdate (su2W1Dobrushin C_var β C) i lip) := by
  intro j U u v
  unfold oscUpdate
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte, zero_mul]
    rw [tempHeatBathOp_update_self, tempHeatBathOp_update_self, sub_self, abs_zero]
  · simp only [hji, ↓reduceIte]
    have hij : i ≠ j := Ne.symm hji
    set U₁ : Fin N → SU2 := Function.update U j u
    set U₂ : Fin N → SU2 := Function.update U j v
    set g₁ : SU2 → ℝ := fun w => F (Function.update U₁ i w)
    set g₂ : SU2 → ℝ := fun w => F (Function.update U₂ i w)
    have hsplit :
        tempHeatBathOp β C i F U₁ - tempHeatBathOp β C i F U₂ =
          (tempCondExpect β C i U₂ g₁ - tempCondExpect β C i U₂ g₂) +
          (tempCondExpect β C i U₁ g₁ - tempCondExpect β C i U₂ g₁) := by
      unfold tempHeatBathOp; ring
    have hg₁_meas : Measurable g₁ := hF.comp (measurable_update_link i U₁)
    have hg₂_meas : Measurable g₂ := hF.comp (measurable_update_link i U₂)
    have hlip_i_nn : 0 ≤ lip i := hasSiteLipOsc_nonneg hLip U i
    have hg₁_lip : IsSU2ChordLip (lip i) g₁ := fun w₁ w₂ => by
      dsimp [g₁]
      exact hLip i U₁ w₁ w₂
    have hg₂_lip : IsSU2ChordLip (lip i) g₂ := fun w₁ w₂ => by
      dsimp [g₂]
      exact hLip i U₂ w₁ w₂
    have hg₁_bd : ∀ w, |g₁ w| ≤ |g₁ SU2.one| + 2 * lip i := isSU2ChordLip_bounded hg₁_lip
    have hg₂_bd : ∀ w, |g₂ w| ≤ |g₂ SU2.one| + 2 * lip i := isSU2ChordLip_bounded hg₂_lip
    -- Term 1: `|E_{U₂}[g₁ - g₂]| ≤ lip j * su2ChordDist u v`.
    have hterm1 :
        |tempCondExpect β C i U₂ g₁ - tempCondExpect β C i U₂ g₂| ≤
          lip j * su2ChordDist u v := by
      rw [tempCondExpect_eq_su2TiltedExpect β C i (fun p hp hpi => hsimple p hp i hpi) hdistinct U₂ g₁,
          tempCondExpect_eq_su2TiltedExpect β C i (fun p hp hpi => hsimple p hp i hpi) hdistinct U₂ g₂]
      set S₂ := tempStapleSum C i U₂
      haveI := isProbabilityMeasure_su2TiltedMeasure β S₂
      rw [← integral_su2TiltedMeasure_eq, ← integral_su2TiltedMeasure_eq]
      have hi1 : Integrable g₁ (su2TiltedMeasure β S₂) :=
        Integrable.of_bound hg₁_meas.aestronglyMeasurable (|g₁ SU2.one| + 2 * lip i)
          (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hg₁_bd w)
      have hi2 : Integrable g₂ (su2TiltedMeasure β S₂) :=
        Integrable.of_bound hg₂_meas.aestronglyMeasurable (|g₂ SU2.one| + 2 * lip i)
          (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hg₂_bd w)
      rw [← integral_sub hi1 hi2]
      calc
        |∫ w, (g₁ w - g₂ w) ∂(su2TiltedMeasure β S₂)|
            ≤ ∫ w, |g₁ w - g₂ w| ∂(su2TiltedMeasure β S₂) := abs_integral_le_integral_abs
        _ ≤ ∫ _w, (lip j * su2ChordDist u v) ∂(su2TiltedMeasure β S₂) := by
              refine integral_mono (hi1.sub hi2).abs (integrable_const _) fun w => ?_
              have hcomm1 : Function.update U₁ i w = Function.update (Function.update U i w) j u :=
                Function.update_comm hji u w U
              have hcomm2 : Function.update U₂ i w = Function.update (Function.update U i w) j v :=
                Function.update_comm hji v w U
              dsimp [g₁, g₂]
              rw [hcomm1, hcomm2]
              exact hLip j (Function.update U i w) u v
        _ = lip j * su2ChordDist u v := by simp
    -- Term 2: `|E_{U₁}[g₁] - E_{U₂}[g₁]| ≤ su2W1Dobrushin C_var β C i j * lip i * su2ChordDist u v`.
    have hterm2 :
        |tempCondExpect β C i U₁ g₁ - tempCondExpect β C i U₂ g₁| ≤
          (su2W1Dobrushin C_var β C i j * lip i) * su2ChordDist u v := by
      rw [tempCondExpect_eq_su2TiltedExpect β C i (fun p hp hpi => hsimple p hp i hpi) hdistinct U₁ g₁,
          tempCondExpect_eq_su2TiltedExpect β C i (fun p hp hpi => hsimple p hp i hpi) hdistinct U₂ g₁]
      set S₁ := tempStapleSum C i U₁
      set S₂ := tempStapleSum C i U₂
      have hM_nn : 0 ≤ |g₁ SU2.one| + 2 * lip i := by linarith [abs_nonneg (g₁ SU2.one)]
      have hbase := abs_su2TiltedExpect_sub_le_of_var_bound β S₂ S₁ hC hlip_i_nn hM_nn
        hg₁_meas hg₁_bd (fun t _ => hpoin (interpVec4 S₂ S₁ t) (lip i) g₁ hlip_i_nn hg₁_meas hg₁_lip)
      have hagree : ∀ k, k ≠ j → U₁ k = U₂ k := fun k hk => by
        simp [U₁, U₂, Function.update_of_ne hk]
      have hshift := vec4Norm_subVec4_tempStapleSum_le C i j
        (fun p hp hpj => hsimple p hp j hpj) hagree
      simp only [U₁, U₂, Function.update_self] at hshift
      have hC_eq : su2W1Dobrushin C_var β C i j =
          (Real.sqrt C_var / 2) * |β| * (sharedTempPlaqCount C i j : ℝ) := by
        unfold su2W1Dobrushin; simp [hij]
      rw [hC_eq]
      calc
        |su2TiltedExpect β S₁ g₁ - su2TiltedExpect β S₂ g₁|
            ≤ (Real.sqrt C_var / 2) * |β| * lip i * vec4Norm (subVec4 S₁ S₂) := hbase
        _ ≤ (Real.sqrt C_var / 2) * |β| * lip i *
              ((sharedTempPlaqCount C i j : ℝ) * su2ChordDist u v) :=
            mul_le_mul_of_nonneg_left hshift (by positivity)
        _ = ((Real.sqrt C_var / 2) * |β| * (sharedTempPlaqCount C i j : ℝ) * lip i) *
              su2ChordDist u v := by ring
    calc
      |tempHeatBathOp β C i F U₁ - tempHeatBathOp β C i F U₂|
          = |(tempCondExpect β C i U₂ g₁ - tempCondExpect β C i U₂ g₂) +
              (tempCondExpect β C i U₁ g₁ - tempCondExpect β C i U₂ g₁)| := by rw [hsplit]
      _ ≤ |tempCondExpect β C i U₂ g₁ - tempCondExpect β C i U₂ g₂| +
            |tempCondExpect β C i U₁ g₁ - tempCondExpect β C i U₂ g₁| := abs_add_le _ _
      _ ≤ lip j * su2ChordDist u v +
            (su2W1Dobrushin C_var β C i j * lip i) * su2ChordDist u v := add_le_add hterm1 hterm2
      _ = (lip j + su2W1Dobrushin C_var β C i j * lip i) * su2ChordDist u v := by ring

-- Multi-step sweep recursion for `HasSiteLipOsc`.

private lemma measurable_tempHeatBathPrefixOff_w1 (β : ℝ) (C : TempComplex src dst)
    (S : Finset (Fin N)) {F : (Fin N → SU2) → ℝ} (hF : Measurable F) :
    ∀ k, Measurable (tempHeatBathPrefixOff β C S k F)
  | 0 => hF
  | k + 1 => by
      dsimp [tempHeatBathPrefixOff, tempHeatBathStepOff]
      split_ifs
      · exact measurable_tempHeatBathPrefixOff_w1 β C S hF k
      · exact measurable_tempHeatBathOp β C _ (measurable_tempHeatBathPrefixOff_w1 β C S hF k)
      · exact measurable_tempHeatBathPrefixOff_w1 β C S hF k

private lemma abs_tempHeatBathPrefixOff_w1_le (β : ℝ) (C : TempComplex src dst)
    (S : Finset (Fin N)) {F : (Fin N → SU2) → ℝ} {M : ℝ}
    (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M) :
    ∀ k U, |tempHeatBathPrefixOff β C S k F U| ≤ M
  | 0, U => hF_bd U
  | k + 1, U => by
      dsimp [tempHeatBathPrefixOff, tempHeatBathStepOff]
      split_ifs
      · exact abs_tempHeatBathPrefixOff_w1_le β C S hF hF_bd k U
      · exact abs_tempHeatBathOp_le β C _
          (measurable_tempHeatBathPrefixOff_w1 β C S hF k)
          (abs_tempHeatBathPrefixOff_w1_le β C S hF hF_bd k) U
      · exact abs_tempHeatBathPrefixOff_w1_le β C S hF hF_bd k U

private lemma hasSiteLipOsc_tempHeatBathPrefixOff
    {C_var : ℝ} (hC : 0 ≤ C_var)
    (β : ℝ) (C : TempComplex src dst) (S : Finset (Fin N))
    (hsimple : ∀ p ∈ C.spatial, ∀ k : Fin N, plaqHasLink k p = true → PlaqContainsOnce k p)
    (hdistinct : ∀ q ∈ C.temporal, q.1 ≠ q.2)
    (hpoin : SatisfiesTiltedLipPoincare C_var β)
    {F : (Fin N → SU2) → ℝ} {lip : Fin N → ℝ}
    (hF : Measurable F) (hLip : HasSiteLipOsc F lip) :
    ∀ k, HasSiteLipOsc (tempHeatBathPrefixOff β C S k F)
      (oscPrefixOff (su2W1Dobrushin C_var β C) S k lip)
  | 0 => hLip
  | k + 1 => by
      dsimp [tempHeatBathPrefixOff, tempHeatBathStepOff, oscPrefixOff, oscStepOff]
      split_ifs
      · exact hasSiteLipOsc_tempHeatBathPrefixOff hC β C S hsimple hdistinct hpoin hF hLip k
      · exact hasSiteLipOsc_tempHeatBathOp_su2W1Dobrushin hC β C _ hsimple hdistinct hpoin
          (measurable_tempHeatBathPrefixOff_w1 β C S hF k)
          (hasSiteLipOsc_tempHeatBathPrefixOff hC β C S hsimple hdistinct hpoin hF hLip k)
      · exact hasSiteLipOsc_tempHeatBathPrefixOff hC β C S hsimple hdistinct hpoin hF hLip k

private lemma cov_tempHeatBathPrefixOff_w1_eq (β : ℝ) (C : TempComplex src dst)
    (S : Finset (Fin N)) {F G : (Fin N → SU2) → ℝ} {MF MG : ℝ}
    (hF : Measurable F) (hG : Measurable G)
    (hF_bd : ∀ U, |F U| ≤ MF) (hG_bd : ∀ U, |G U| ≤ MG)
    (hG_supp : ∀ i : Fin N, i ∉ S → ∀ U u, G (Function.update U i u) = G U) :
    ∀ k, cov (tempWilsonMeasure (prodHaar (Fin N)) β C) (tempHeatBathPrefixOff β C S k F) G =
      cov (tempWilsonMeasure (prodHaar (Fin N)) β C) F G
  | 0 => rfl
  | k + 1 => by
      dsimp [tempHeatBathPrefixOff, tempHeatBathStepOff]
      split_ifs with hlt hmem
      · exact cov_tempHeatBathPrefixOff_w1_eq β C S hF hG hF_bd hG_bd hG_supp k
      · rw [cov_tempWilsonMeasure_tempHeatBathOp_eq β C ⟨k, hlt⟩
              (measurable_tempHeatBathPrefixOff_w1 β C S hF k) hG
              (abs_tempHeatBathPrefixOff_w1_le β C S hF hF_bd k) hG_bd
              (hG_supp ⟨k, hlt⟩ hmem)]
        exact cov_tempHeatBathPrefixOff_w1_eq β C S hF hG hF_bd hG_bd hG_supp k
      · exact cov_tempHeatBathPrefixOff_w1_eq β C S hF hG hF_bd hG_bd hG_supp k

private lemma iter_tempHeatBathSweepOff_w1_props
    {C_var : ℝ} (hC : 0 ≤ C_var)
    (β : ℝ) (C : TempComplex src dst) (S : Finset (Fin N))
    (hsimple : ∀ p ∈ C.spatial, ∀ k : Fin N, plaqHasLink k p = true → PlaqContainsOnce k p)
    (hdistinct : ∀ q ∈ C.temporal, q.1 ≠ q.2)
    (hpoin : SatisfiesTiltedLipPoincare C_var β)
    {F : (Fin N → SU2) → ℝ} {lip : Fin N → ℝ} {MF : ℝ}
    (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ MF) (hLip : HasSiteLipOsc F lip) :
    ∀ m : ℕ,
      Measurable ((tempHeatBathSweepOff β C S)^[m] F) ∧
      (∀ U, |((tempHeatBathSweepOff β C S)^[m] F) U| ≤ MF) ∧
      HasSiteLipOsc ((tempHeatBathSweepOff β C S)^[m] F)
        ((oscSweepOff (su2W1Dobrushin C_var β C) S)^[m] lip)
  | 0 => ⟨hF, hF_bd, hLip⟩
  | m + 1 => by
      rcases iter_tempHeatBathSweepOff_w1_props hC β C S hsimple hdistinct hpoin hF hF_bd hLip m with
        ⟨hm, hbd, hlip⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨measurable_tempHeatBathPrefixOff_w1 β C S hm N,
        abs_tempHeatBathPrefixOff_w1_le β C S hm hbd N,
        hasSiteLipOsc_tempHeatBathPrefixOff hC β C S hsimple hdistinct hpoin hm hlip N⟩

private lemma cov_iter_tempHeatBathSweepOff_w1_eq
    {C_var : ℝ} (hC : 0 ≤ C_var)
    (β : ℝ) (C : TempComplex src dst) (S : Finset (Fin N))
    (hsimple : ∀ p ∈ C.spatial, ∀ k : Fin N, plaqHasLink k p = true → PlaqContainsOnce k p)
    (hdistinct : ∀ q ∈ C.temporal, q.1 ≠ q.2)
    (hpoin : SatisfiesTiltedLipPoincare C_var β)
    {F G : (Fin N → SU2) → ℝ} {lip : Fin N → ℝ} {MF MG : ℝ}
    (hF : Measurable F) (hG : Measurable G)
    (hF_bd : ∀ U, |F U| ≤ MF) (hG_bd : ∀ U, |G U| ≤ MG)
    (hLip : HasSiteLipOsc F lip)
    (hG_supp : ∀ i : Fin N, i ∉ S → ∀ U u, G (Function.update U i u) = G U) :
    ∀ m : ℕ,
      cov (tempWilsonMeasure (prodHaar (Fin N)) β C)
          ((tempHeatBathSweepOff β C S)^[m] F) G =
        cov (tempWilsonMeasure (prodHaar (Fin N)) β C) F G
  | 0 => rfl
  | m + 1 => by
      rcases iter_tempHeatBathSweepOff_w1_props hC β C S hsimple hdistinct hpoin hF hF_bd hLip m with
        ⟨hm, hbd, _⟩
      rw [Function.iterate_succ_apply']
      change cov (tempWilsonMeasure (prodHaar (Fin N)) β C)
          (tempHeatBathPrefixOff β C S N ((tempHeatBathSweepOff β C S)^[m] F)) G = _
      rw [cov_tempHeatBathPrefixOff_w1_eq β C S hm hG hbd hG_bd hG_supp N]
      exact cov_iter_tempHeatBathSweepOff_w1_eq hC β C S hsimple hdistinct hpoin
        hF hG hF_bd hG_bd hLip hG_supp m

end SiteLipDobrushinRecursion

-- ============================================================================
-- Part 2B: `W₁`-Neumann Exponential Covariance Decay & Expanded Mass Gaps
--          `m_W1_half(β)` (`|β| < √2/7`) and `m_W1_third(β)` (`|β| < √3/7`)
-- ============================================================================

section W1MassGapWindows

/-- General `W₁`-Dobrushin 4D temporal-gauge lattice mass:
    `su2W1WindowMass C_var β := -Real.log (7 * √C_var * |β|)`. -/
def su2W1WindowMass (C_var β : ℝ) : ℝ :=
  -Real.log (7 * Real.sqrt C_var * |β|)

/-- `C_var = 1/2` (`SU2TiltedS3AllCouplingSpectralGap`) 4D temporal-gauge mass gap:
    `m_W1_half β := -Real.log ((7 / √2) * |β|)`.
    Strictly positive for all `0 < |β| < √2 / 7 ≈ 0.20203`. -/
def m_W1_half (β : ℝ) : ℝ :=
  -Real.log ((7 / Real.sqrt 2) * |β|)

/-- `C_var = 1/3` (sharp `S³` spectral gap `λ₁ ≥ 3`) 4D temporal-gauge mass gap:
    `m_W1_third β := -Real.log ((7 / √3) * |β|)`.
    Strictly positive for all `0 < |β| < √3 / 7 ≈ 0.24744`. -/
def m_W1_third (β : ℝ) : ℝ :=
  -Real.log ((7 / Real.sqrt 3) * |β|)

lemma su2W1WindowMass_half_eq (β : ℝ) : su2W1WindowMass (1 / 2) β = m_W1_half β := by
  unfold su2W1WindowMass m_W1_half
  congr 2
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1) 2, Real.sqrt_one]
  ring

lemma su2W1WindowMass_third_eq (β : ℝ) : su2W1WindowMass (1 / 3) β = m_W1_third β := by
  unfold su2W1WindowMass m_W1_third
  congr 2
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1) 3, Real.sqrt_one]
  ring

theorem su2W1WindowMass_pos {C_var β : ℝ} (hC : 0 < C_var) (hβ0 : β ≠ 0)
    (hβ_lt : 7 * Real.sqrt C_var * |β| < 1) :
    0 < su2W1WindowMass C_var β := by
  unfold su2W1WindowMass
  have hpos : 0 < 7 * Real.sqrt C_var * |β| :=
    mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hC)) (abs_pos.mpr hβ0)
  exact neg_pos.mpr (Real.log_neg hpos hβ_lt)

theorem m_W1_half_pos {β : ℝ} (hβ0 : β ≠ 0) (hβ_lt : |β| < Real.sqrt 2 / 7) :
    0 < m_W1_half β := by
  rw [← su2W1WindowMass_half_eq]
  refine su2W1WindowMass_pos (by norm_num) hβ0 ?_
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrew : 7 * Real.sqrt (1 / 2 : ℝ) * |β| = (7 / Real.sqrt 2) * |β| := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1) 2, Real.sqrt_one]; ring
  rw [hrew]
  have hmul := mul_lt_mul_of_pos_left hβ_lt (div_pos (by norm_num : (0 : ℝ) < 7) hsq2)
  have hcancel : (7 / Real.sqrt 2) * (Real.sqrt 2 / 7) = 1 := by
    field_simp [hsq2.ne']
  linarith

theorem m_W1_third_pos {β : ℝ} (hβ0 : β ≠ 0) (hβ_lt : |β| < Real.sqrt 3 / 7) :
    0 < m_W1_third β := by
  rw [← su2W1WindowMass_third_eq]
  refine su2W1WindowMass_pos (by norm_num) hβ0 ?_
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hrew : 7 * Real.sqrt (1 / 3 : ℝ) * |β| = (7 / Real.sqrt 3) * |β| := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1) 3, Real.sqrt_one]; ring
  rw [hrew]
  have hmul := mul_lt_mul_of_pos_left hβ_lt (div_pos (by norm_num : (0 : ℝ) < 7) hsq3)
  have hcancel : (7 / Real.sqrt 3) * (Real.sqrt 3 / 7) = 1 := by
    field_simp [hsq3.ne']
  linarith

/-- **Strict Window Hierarchy:** `1 / 7 < √2 / 7 < √3 / 7`. -/
theorem one_seventh_lt_sqrt_two_div_seven : (1 / 7 : ℝ) < Real.sqrt 2 / 7 := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem sqrt_two_div_seven_lt_sqrt_three_div_seven :
    Real.sqrt 2 / 7 < Real.sqrt 3 / 7 := by
  have h1 : Real.sqrt 2 < Real.sqrt 3 :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- **Strict Mass-Gap Hierarchy for all `β ≠ 0`:**
    `su2TempWindowMass β < m_W1_half β < m_W1_third β`. -/
theorem su2TempWindowMass_lt_m_W1_half {β : ℝ} (hβ0 : β ≠ 0) :
    su2TempWindowMass β < m_W1_half β := by
  unfold su2TempWindowMass m_W1_half
  have hsq2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < (7 / Real.sqrt 2) * |β| :=
    mul_pos (div_pos (by norm_num) (by linarith)) (abs_pos.mpr hβ0)
  have hlt : (7 / Real.sqrt 2) * |β| < 7 * |β| := by
    have h7 : 7 / Real.sqrt 2 < 7 := by
      rw [div_lt_iff₀ (by linarith : (0 : ℝ) < Real.sqrt 2)]
      linarith
    exact mul_lt_mul_of_pos_right h7 (abs_pos.mpr hβ0)
  linarith [Real.log_lt_log hpos hlt]

theorem m_W1_half_lt_m_W1_third {β : ℝ} (hβ0 : β ≠ 0) :
    m_W1_half β < m_W1_third β := by
  unfold m_W1_half m_W1_third
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h23 : Real.sqrt 2 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < (7 / Real.sqrt 3) * |β| :=
    mul_pos (div_pos (by norm_num) hsq3) (abs_pos.mpr hβ0)
  have hlt : (7 / Real.sqrt 3) * |β| < (7 / Real.sqrt 2) * |β| := by
    have hdiv : 7 / Real.sqrt 3 < 7 / Real.sqrt 2 :=
      div_lt_div_of_pos_left (by norm_num) hsq2 h23
    exact mul_lt_mul_of_pos_right hdiv (abs_pos.mpr hβ0)
  linarith [Real.log_lt_log hpos hlt]

/-- **Concrete Newly Unlocked Witness 1 (`β = 1 / 5 = 0.20`):**
    Strictly outside `|β| < 1 / 7` (`1 / 7 < 1 / 5`) and strictly inside
    `|β| < √2 / 7` (`1 / 5 < √2 / 7`), with `0 < m_W1_half (1 / 5)`. -/
theorem beta_one_fifth_strictly_new_w1_half :
    (1 / 7 : ℝ) < 1 / 5 ∧ (1 / 5 : ℝ) < Real.sqrt 2 / 7 ∧ 0 < m_W1_half (1 / 5) := by
  have hlt : (1 / 5 : ℝ) < Real.sqrt 2 / 7 := by
    have hsq : (7 / 5 : ℝ) < Real.sqrt 2 := by
      rw [show (7 / 5 : ℝ) = Real.sqrt ((7 / 5) ^ 2) by
        rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hpos : 0 < m_W1_half (1 / 5) :=
    m_W1_half_pos (by norm_num) (by simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)] using hlt)
  exact ⟨by norm_num, hlt, hpos⟩

/-- **Concrete Newly Unlocked Witness 2 (`β = 6 / 25 = 0.24`):**
    Strictly outside `|β| < √2 / 7` (`√2 / 7 < 6 / 25`) and strictly inside
    `|β| < √3 / 7` (`6 / 25 < √3 / 7`), with `0 < m_W1_third (6 / 25)`. -/
theorem beta_six_twentyfifths_strictly_new_w1_third :
    Real.sqrt 2 / 7 < 6 / 25 ∧ (6 / 25 : ℝ) < Real.sqrt 3 / 7 ∧ 0 < m_W1_third (6 / 25) := by
  have hlo : Real.sqrt 2 / 7 < 6 / 25 := by
    have hsq : Real.sqrt 2 < 42 / 25 := by
      rw [show (42 / 25 : ℝ) = Real.sqrt ((42 / 25) ^ 2) by
        rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hhi : (6 / 25 : ℝ) < Real.sqrt 3 / 7 := by
    have hsq : (42 / 25 : ℝ) < Real.sqrt 3 := by
      rw [show (42 / 25 : ℝ) = Real.sqrt ((42 / 25) ^ 2) by
        rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hpos : 0 < m_W1_third (6 / 25) :=
    m_W1_third_pos (by norm_num) (by simpa [abs_of_pos (by norm_num : (0 : ℝ) < 6 / 25)] using hhi)
  exact ⟨hlo, hhi, hpos⟩

section W1CovarianceDecay

variable {V : Type*} {N : ℕ} {src dst : Fin N → V}

/-- **HEADLINE THEOREM — `W₁`-NEUMANN EXPONENTIAL COVARIANCE DECAY ON THE 4D
    TEMPORAL-GAUGE `SU(2)` WILSON MEASURE:**
    For ANY `C_var > 0`, ANY `β ≠ 0` with `7 * √C_var * |β| < 1`, and ANY
    Lipschitz observable `F` (`HasSiteLipOsc F lip`) separated by distance `D`
    from the support `S_G` of bounded measurable `G`:
      `0 < su2W1WindowMass C_var β` and
      `|cov (tempWilsonMeasure (prodHaar (Fin N)) β C) F G|`
        `≤ 2 * M_G * (∑ i, lip i) * Real.exp (-su2W1WindowMass C_var β * D)`. -/
theorem wilson_4d_su2_w1_temporal_gauge_covariance_exp_decay
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    {C_var β M_G : ℝ} {D : ℕ}
    (hC : 0 < C_var) (hβ0 : β ≠ 0) (hβ_lt : 7 * Real.sqrt C_var * |β| < 1)
    (C : TempComplex src dst)
    (hsimple : ∀ p ∈ C.spatial, ∀ i : Fin N, plaqHasLink i p = true → PlaqContainsOnce i p)
    (hsp : ∀ i : Fin N, (incidentPlaqs C.spatial i).card ≤ 4)
    (htm : ∀ i : Fin N, (incidentTempPairs C.temporal i).card ≤ 2)
    (hdistinct : ∀ q ∈ C.temporal, q.1 ≠ q.2)
    (hsp_range : ∀ p ∈ C.spatial, ∀ i j : Fin N,
      plaqHasLink i p = true → plaqHasLink j p = true → dist i j ≤ 1)
    (htm_range : ∀ q ∈ C.temporal, dist q.1 q.2 ≤ 1 ∧ dist q.2 q.1 ≤ 1)
    (hpoin : SatisfiesTiltedLipPoincare C_var β)
    {F G : (Fin N → SU2) → ℝ} {lip : Fin N → ℝ} {S_G : Finset (Fin N)}
    (hF : Measurable F) (hG : Measurable G)
    (hLip : HasSiteLipOsc F lip)
    (hG_bd : ∀ U, |G U| ≤ M_G)
    (hG_supp : ∀ i : Fin N, i ∉ S_G → ∀ U u, G (Function.update U i u) = G U)
    (hsep : ∀ i : Fin N, lip i ≠ 0 → D ≤ distSet dist i S_G) :
    0 < su2W1WindowMass C_var β ∧
    |cov (tempWilsonMeasure (prodHaar (Fin N)) β C) F G| ≤
      2 * M_G * (∑ i : Fin N, lip i) * Real.exp (-su2W1WindowMass C_var β * (D : ℝ)) := by
  set ρ : ℝ := 7 * Real.sqrt C_var * |β|
  have hρ_pos : 0 < ρ :=
    mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hC)) (abs_pos.mpr hβ0)
  have hρ1 : ρ < 1 := hβ_lt
  have hexp : Real.exp (-su2W1WindowMass C_var β * (D : ℝ)) = ρ ^ D := by
    unfold su2W1WindowMass
    rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hρ_pos]
  refine ⟨su2W1WindowMass_pos hC hβ0 hβ_lt, ?_⟩
  rw [hexp]
  set μ_W : Measure (Fin N → SU2) := tempWilsonMeasure (prodHaar (Fin N)) β C
  haveI : IsProbabilityMeasure μ_W := isProbabilityMeasure_tempWilsonMeasure _ β C
  have hMG_nn : 0 ≤ M_G := le_trans (abs_nonneg _) (hG_bd (fun _ => SU2.one))
  have hlip_nn : ∀ i, 0 ≤ lip i := fun i => hasSiteLipOsc_nonneg hLip (fun _ => SU2.one) i
  have hsum_lip_nn : 0 ≤ ∑ i : Fin N, lip i := Finset.sum_nonneg fun i _ => hlip_nn i
  have hrow := su2W1Dobrushin_4d_row_sum_le C_var β C hsp htm hdistinct
  have hrange := su2W1Dobrushin_eq_zero_of_dist_gt dist C_var β C hsp_range htm_range
  have hOsc : HasSiteOsc F (fun i => 2 * lip i) := hasSiteOsc_of_hasSiteLipOsc hLip
  by_cases hSG : S_G.Nonempty
  · set U₀ : Fin N → SU2 := fun _ => SU2.one
    set MF : ℝ := |F U₀| + ∑ i : Fin N, 2 * lip i
    have hF_bd : ∀ W, |F W| ≤ MF := fun W => by
      have hdiff := le_trans (telescoping_diff_le_sum_osc hOsc W U₀).1
        (telescoping_diff_le_sum_osc hOsc W U₀).2
      linarith [abs_sub_abs_le_abs_sub (F W) (F U₀)]
    have hMF_nn : 0 ≤ MF := le_trans (abs_nonneg _) (hF_bd U₀)
    have hbound_m : ∀ m : ℕ,
        |cov μ_W F G| ≤ 2 * M_G * (∑ i : Fin N, lip i) * (ρ ^ D + ρ ^ m) := by
      intro m
      set F_m := (tempHeatBathSweepOff β C S_G)^[m] F
      set lip_m := (oscSweepOff (su2W1Dobrushin C_var β C) S_G)^[m] lip
      rcases iter_tempHeatBathSweepOff_w1_props hC.le β C S_G hsimple hdistinct hpoin
          hF hF_bd hLip m with ⟨hFm_meas, hFm_bd, hFm_lip⟩
      have hFm_osc : HasSiteOsc F_m (fun i => 2 * lip_m i) :=
        hasSiteOsc_of_hasSiteLipOsc hFm_lip
      have hcov_eq : cov μ_W F G = cov μ_W F_m G :=
        (cov_iter_tempHeatBathSweepOff_w1_eq hC.le β C S_G hsimple hdistinct hpoin
          hF hG hF_bd hG_bd hLip hG_supp m).symm
      have hSG_lip : ∑ j ∈ S_G, lip_m j ≤ (∑ i : Fin N, lip i) * ρ ^ D := by
        have hlip_m_nn : ∀ j, 0 ≤ lip_m j :=
          (sum_iter_oscSweepOff_compl_le (su2W1Dobrushin_nonneg C_var β C)
            hρ_pos.le hρ1.le hrow S_G hlip_nn m).1
        have hmon := weighted_sum_iter_oscSweepOff_le dist hdist_tri
          (su2W1Dobrushin_nonneg C_var β C) (su2W1Dobrushin_diag C_var β C)
          hρ_pos hρ1.le hrow hrange hSG hlip_nn m
        have hdist_zero : ∀ j ∈ S_G, distSet dist j S_G = 0 := fun j hj =>
          Nat.eq_zero_of_le_zero (by
            have hle := distSet_le_of_mem (dist := dist) (e := j) hj
            rwa [hdist_self j] at hle)
        calc
          ∑ j ∈ S_G, lip_m j
              = ∑ j ∈ S_G, ρ ^ (distSet dist j S_G) * lip_m j :=
                Finset.sum_congr rfl fun j hj => by rw [hdist_zero j hj, pow_zero, one_mul]
          _ ≤ ∑ j : Fin N, ρ ^ (distSet dist j S_G) * lip_m j :=
                Finset.sum_le_univ_sum_of_nonneg fun j =>
                  mul_nonneg (pow_nonneg hρ_pos.le _) (hlip_m_nn j)
          _ ≤ ∑ i : Fin N, ρ ^ (distSet dist i S_G) * lip i := hmon
          _ ≤ ∑ i : Fin N, ρ ^ D * lip i := by
                refine Finset.sum_le_sum fun i _ => ?_
                by_cases h0 : lip i = 0
                · simp [h0]
                · exact mul_le_mul_of_nonneg_right
                    (pow_le_pow_of_le_one hρ_pos.le hρ1.le (hsep i h0)) (hlip_nn i)
          _ = (∑ i : Fin N, lip i) * ρ ^ D := by rw [← Finset.mul_sum]; ring
      have hcompl_lip : ∑ j ∈ S_Gᶜ, lip_m j ≤ (∑ i : Fin N, lip i) * ρ ^ m := by
        have hc := (sum_iter_oscSweepOff_compl_le (su2W1Dobrushin_nonneg C_var β C)
          hρ_pos.le hρ1.le hrow S_G hlip_nn m).2
        have hle : ∑ j ∈ S_Gᶜ, lip j ≤ ∑ i : Fin N, lip i :=
          Finset.sum_le_univ_sum_of_nonneg hlip_nn
        calc
          ∑ j ∈ S_Gᶜ, lip_m j ≤ ρ ^ m * ∑ j ∈ S_Gᶜ, lip j := hc
          _ ≤ ρ ^ m * ∑ i : Fin N, lip i := mul_le_mul_of_nonneg_left hle (pow_nonneg hρ_pos.le m)
          _ = (∑ i : Fin N, lip i) * ρ ^ m := by ring
      have htot_osc : ∑ i : Fin N, 2 * lip_m i ≤ 2 * (∑ i : Fin N, lip i) * (ρ ^ D + ρ ^ m) := by
        rw [← Finset.mul_sum, (Finset.sum_add_sum_compl S_G lip_m).symm]
        linarith
      have hFm_int : Integrable F_m μ_W :=
        Integrable.of_bound hFm_meas.aestronglyMeasurable MF
          (Eventually.of_forall fun W => by rw [Real.norm_eq_abs]; exact hFm_bd W)
      have hG_int : Integrable G μ_W :=
        Integrable.of_bound hG.aestronglyMeasurable M_G
          (Eventually.of_forall fun W => by rw [Real.norm_eq_abs]; exact hG_bd W)
      have hFmG_int : Integrable (fun W => F_m W * G W) μ_W :=
        Integrable.of_bound (hFm_meas.mul hG).aestronglyMeasurable (MF * M_G)
          (Eventually.of_forall fun W => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hFm_bd W) (hG_bd W) (abs_nonneg _) hMF_nn)
      rw [hcov_eq, cov_eq_half_symmetrized μ_W hFm_int hG_int hFmG_int,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hprod_int : Integrable
          (fun p : (Fin N → SU2) × (Fin N → SU2) => (F_m p.1 - F_m p.2) * (G p.1 - G p.2))
          (μ_W.prod μ_W) := by
        have hm1 := (hFm_meas.comp measurable_fst).sub (hFm_meas.comp measurable_snd)
        have hm2 := (hG.comp measurable_fst).sub (hG.comp measurable_snd)
        refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable ((2 * MF) * (2 * M_G))
          (Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul
          (by linarith [abs_sub (F_m p.1) (F_m p.2), hFm_bd p.1, hFm_bd p.2])
          (by linarith [abs_sub (G p.1) (G p.2), hG_bd p.1, hG_bd p.2])
          (abs_nonneg _) (by linarith)
      have hint_le :
          |∫ p : (Fin N → SU2) × (Fin N → SU2),
              (F_m p.1 - F_m p.2) * (G p.1 - G p.2) ∂(μ_W.prod μ_W)| ≤
            (2 * (∑ i : Fin N, lip i) * (ρ ^ D + ρ ^ m)) * (2 * M_G) := by
        calc
          |∫ p, (F_m p.1 - F_m p.2) * (G p.1 - G p.2) ∂(μ_W.prod μ_W)|
              ≤ ∫ p, |(F_m p.1 - F_m p.2) * (G p.1 - G p.2)| ∂(μ_W.prod μ_W) :=
                abs_integral_le_integral_abs
          _ ≤ ∫ _p, ((2 * (∑ i : Fin N, lip i) * (ρ ^ D + ρ ^ m)) * (2 * M_G))
                ∂(μ_W.prod μ_W) := by
                refine integral_mono hprod_int.abs (integrable_const _) fun p => ?_
                rw [abs_mul]
                exact mul_le_mul
                  (le_trans (le_trans (telescoping_diff_le_sum_osc hFm_osc p.1 p.2).1
                    (telescoping_diff_le_sum_osc hFm_osc p.1 p.2).2) htot_osc)
                  (by linarith [abs_sub (G p.1) (G p.2), hG_bd p.1, hG_bd p.2])
                  (abs_nonneg _)
                  (mul_nonneg (mul_nonneg (by norm_num) hsum_lip_nn)
                    (add_nonneg (pow_nonneg hρ_pos.le D) (pow_nonneg hρ_pos.le m)))
          _ = (2 * (∑ i : Fin N, lip i) * (ρ ^ D + ρ ^ m)) * (2 * M_G) := by simp
      linarith
    have htend : Tendsto (fun m : ℕ => 2 * M_G * (∑ i : Fin N, lip i) * (ρ ^ D + ρ ^ m))
        atTop (𝓝 (2 * M_G * (∑ i : Fin N, lip i) * ρ ^ D)) := by
      simpa using (tendsto_const_nhds.add
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ1)).const_mul
          (2 * M_G * ∑ i : Fin N, lip i)
    exact ge_of_tendsto htend (Eventually.of_forall hbound_m)
  · have hemp : S_G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSG
    have hG_osc : HasSiteOsc G (fun _ => 0) := by
      intro i U U' hagree
      have hU' : U' = Function.update U i (U' i) := by
        funext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [Function.update_of_ne hk, (hagree k hk).symm]
      rw [hU', hG_supp i (by simp [hemp]) U (U' i), sub_self, abs_zero]
    have hG_const : ∀ U, G U = G (fun _ => SU2.one) := fun U => by
      have h := le_trans (telescoping_diff_le_sum_osc hG_osc U (fun _ => SU2.one)).1
        (telescoping_diff_le_sum_osc hG_osc U (fun _ => SU2.one)).2
      simp only [Finset.sum_const_zero] at h
      linarith [abs_nonpos_iff.mp h]
    have hcov0 : cov μ_W F G = 0 := by
      unfold cov expect
      have hfun : (fun U => (F U - ∫ W, F W ∂μ_W) * G U) =
          fun U => (F U - ∫ W, F W ∂μ_W) * G (fun _ => SU2.one) := by
        funext U; rw [hG_const U]
      rw [hfun, integral_mul_const]
      set U₀ : Fin N → SU2 := fun _ => SU2.one
      have hF_bd : ∀ W, |F W| ≤ |F U₀| + ∑ i : Fin N, 2 * lip i := fun W => by
        have hdiff := le_trans (telescoping_diff_le_sum_osc hOsc W U₀).1
          (telescoping_diff_le_sum_osc hOsc W U₀).2
        linarith [abs_sub_abs_le_abs_sub (F W) (F U₀)]
      have hF_int : Integrable F μ_W :=
        Integrable.of_bound hF.aestronglyMeasurable (|F U₀| + ∑ i : Fin N, 2 * lip i)
          (Eventually.of_forall fun W => by rw [Real.norm_eq_abs]; exact hF_bd W)
      rw [integral_sub hF_int (integrable_const _)]
      simp
    rw [hcov0, abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMG_nn) hsum_lip_nn)
      (pow_nonneg hρ_pos.le D)

end W1CovarianceDecay

/-- **HEADLINE THEOREM — FULL 4D `Slab4D Lx Ly Lz Lt` GAUGE-INVARIANT `W₁` EXPONENTIAL
    COVARIANCE DECAY (GENERAL `C_var`):**
    Transfers `wilson_4d_su2_w1_temporal_gauge_covariance_exp_decay` via
    `wilsonExpect_full4D_eq_temporalGauge` directly to gauge-invariant Lipschitz
    observables on the full 4D `Slab4D Lx Ly Lz Lt` Wilson measure! -/
theorem wilson_4d_slab_full_gauge_invariant_w1_covariance_exp_decay
    {Lx Ly Lz Lt : ℕ} (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    {C_var β M_F M_G : ℝ} {D : ℕ}
    (hC : 0 < C_var) (hβ0 : β ≠ 0) (hβ_lt : 7 * Real.sqrt C_var * |β| < 1)
    (hpoin : SatisfiesTiltedLipPoincare C_var β)
    {F G : (Slab4DLink Lx Ly Lz Lt → SU2) → ℝ}
    (hF_meas : Measurable F) (hG_meas : Measurable G)
    (hF_bd : ∀ U, |F U| ≤ M_F) (hG_bd : ∀ U, |G U| ≤ M_G)
    (hF_inv : ∀ g U, F (gaugeTransform (slab4DSrc Lx Ly Lz Lt) (slab4DDst Lx Ly Lz Lt) g U) = F U)
    (hG_inv : ∀ g U, G (gaugeTransform (slab4DSrc Lx Ly Lz Lt) (slab4DDst Lx Ly Lz Lt) g U) = G U)
    (dist : Fin (slab4DSpatialCard Lx Ly Lz Lt) → Fin (slab4DSpatialCard Lx Ly Lz Lt) → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    (hsp_range : ∀ p ∈ (slab4DTempComplex Lx Ly Lz Lt).spatial, ∀ i j,
      plaqHasLink i p = true → plaqHasLink j p = true → dist i j ≤ 1)
    (htm_range : ∀ q ∈ (slab4DTempComplex Lx Ly Lz Lt).temporal,
      dist q.1 q.2 ≤ 1 ∧ dist q.2 q.1 ≤ 1)
    {lip : Fin (slab4DSpatialCard Lx Ly Lz Lt) → ℝ}
    {S_G : Finset (Fin (slab4DSpatialCard Lx Ly Lz Lt))}
    (hLip : HasSiteLipOsc
      (fun U : Fin (slab4DSpatialCard Lx Ly Lz Lt) → SU2 =>
        F (Sum.elim (U ∘ slab4DSpatialEquiv Lx Ly Lz Lt) (fun _ => SU2.one))) lip)
    (hG_supp : ∀ i, i ∉ S_G → ∀ U u,
      G (Sum.elim ((Function.update U i u) ∘ slab4DSpatialEquiv Lx Ly Lz Lt) (fun _ => SU2.one)) =
        G (Sum.elim (U ∘ slab4DSpatialEquiv Lx Ly Lz Lt) (fun _ => SU2.one)))
    (hsep : ∀ i, lip i ≠ 0 → D ≤ distSet dist i S_G) :
    let E_full := wilsonExpect (prodHaar (Slab4DLink Lx Ly Lz Lt)) β (slab4DPlaqs Lx Ly Lz Lt)
    0 < su2W1WindowMass C_var β ∧
    |E_full (fun U => F U * G U) - E_full F * E_full G| ≤
      2 * M_G * (∑ i, lip i) * Real.exp (-su2W1WindowMass C_var β * (D : ℝ)) := by
  intro E_full
  have hMF : 0 ≤ M_F := le_trans (abs_nonneg _) (hF_bd (fun _ => SU2.one))
  have hFG_bd : ∀ U, |F U * G U| ≤ M_F * M_G := fun U => by
    rw [abs_mul]; exact mul_le_mul (hF_bd U) (hG_bd U) (abs_nonneg _) hMF
  have hFG_inv : ∀ g U,
      (F (gaugeTransform (slab4DSrc Lx Ly Lz Lt) (slab4DDst Lx Ly Lz Lt) g U) *
        G (gaugeTransform (slab4DSrc Lx Ly Lz Lt) (slab4DDst Lx Ly Lz Lt) g U)) =
      F U * G U := fun g U => by rw [hF_inv g U, hG_inv g U]
  set fT : (Fin (slab4DSpatialCard Lx Ly Lz Lt) → SU2) → ℝ :=
    fun U => F (Sum.elim (U ∘ slab4DSpatialEquiv Lx Ly Lz Lt) (fun _ => SU2.one))
  set gT : (Fin (slab4DSpatialCard Lx Ly Lz Lt) → SU2) → ℝ :=
    fun U => G (Sum.elim (U ∘ slab4DSpatialEquiv Lx Ly Lz Lt) (fun _ => SU2.one))
  have hmap_meas : Measurable (fun U : Fin (slab4DSpatialCard Lx Ly Lz Lt) → SU2 =>
      Sum.elim (U ∘ slab4DSpatialEquiv Lx Ly Lz Lt) (fun _ : TimeLink Lx Ly Lz Lt => SU2.one)) := by
    refine measurable_pi_lambda _ fun x => ?_
    cases x with
    | inl e => exact measurable_pi_apply (slab4DSpatialEquiv Lx Ly Lz Lt e)
    | inr _ => exact measurable_const
  have hfT_meas : Measurable fT := hF_meas.comp hmap_meas
  have hgT_meas : Measurable gT := hG_meas.comp hmap_meas
  have hEF : E_full F = tempExpect (prodHaar (Fin (slab4DSpatialCard Lx Ly Lz Lt))) β
      (slab4DTempComplex Lx Ly Lz Lt) fT := by
    dsimp [E_full]
    rw [wilsonExpect_full4D_eq_temporalGauge β hF_meas hF_bd hF_inv,
        tempGaugeExpect_eq_slab4DTempExpect]
  have hEG : E_full G = tempExpect (prodHaar (Fin (slab4DSpatialCard Lx Ly Lz Lt))) β
      (slab4DTempComplex Lx Ly Lz Lt) gT := by
    dsimp [E_full]
    rw [wilsonExpect_full4D_eq_temporalGauge β hG_meas hG_bd hG_inv,
        tempGaugeExpect_eq_slab4DTempExpect]
  have hEFG : E_full (fun U => F U * G U) =
      tempExpect (prodHaar (Fin (slab4DSpatialCard Lx Ly Lz Lt))) β
        (slab4DTempComplex Lx Ly Lz Lt) (fun U => fT U * gT U) := by
    dsimp [E_full]
    have h1 := wilsonExpect_full4D_eq_temporalGauge (f := fun U => F U * G U) β
      (hF_meas.mul hG_meas) hFG_bd hFG_inv
    have h2 := tempGaugeExpect_eq_slab4DTempExpect Lx Ly Lz Lt β
      (fun Us => F (Sum.elim Us (fun _ => SU2.one)) * G (Sum.elim Us (fun _ => SU2.one)))
    exact h1.trans h2
  set μ_T := tempWilsonMeasure (prodHaar (Fin (slab4DSpatialCard Lx Ly Lz Lt))) β
    (slab4DTempComplex Lx Ly Lz Lt)
  haveI : IsProbabilityMeasure μ_T := isProbabilityMeasure_tempWilsonMeasure _ β _
  have hcov_eq : E_full (fun U => F U * G U) - E_full F * E_full G = cov μ_T fT gT := by
    rw [hEFG, hEF, hEG]
    have hgT_int : Integrable gT μ_T :=
      Integrable.of_bound hgT_meas.aestronglyMeasurable M_G
        (Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hG_bd _)
    have hfgT_int : Integrable (fun U => fT U * gT U) μ_T :=
      Integrable.of_bound (hfT_meas.mul hgT_meas).aestronglyMeasurable (M_F * M_G)
        (Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hFG_bd _)
    rw [cov_eq_expect_mul_sub μ_T hfgT_int hgT_int]
    unfold expect
    rw [integral_tempWilsonMeasure_eq_tempExpect, integral_tempWilsonMeasure_eq_tempExpect,
        integral_tempWilsonMeasure_eq_tempExpect]
  rw [hcov_eq]
  exact wilson_4d_su2_w1_temporal_gauge_covariance_exp_decay dist hdist_self hdist_tri
    hC hβ0 hβ_lt (slab4DTempComplex Lx Ly Lz Lt)
    (slab4DTempComplex_spatial_simple hLx hLy hLz)
    (slab4DTempComplex_spatial_degree_le_four Lx Ly Lz Lt)
    (slab4DTempComplex_temporal_degree_le_two Lx Ly Lz Lt)
    (slab4DTempComplex_temporal_distinct Lx Ly Lz Lt)
    hsp_range htm_range hpoin hfT_meas hgT_meas hLip (fun U => hG_bd _) hG_supp hsep

/-- **HEADLINE COROLLARY 1 (`C_var = 1/2`, `0 < |β| < √2 / 7 ≈ 0.20203`):**
    Volume-uniform exponential covariance decay on the full 4D `Slab4D Lx Ly Lz Lt`
    Wilson measure at strictly positive mass `m_W1_half β = -Real.log ((7 / √2) * |β|)`. -/
theorem wilson_4d_slab_full_gauge_invariant_w1_half_exp_decay
    {Lx Ly Lz Lt : ℕ} (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    {β M_F M_G : ℝ} {D : ℕ}
    (hβ0 : β ≠ 0) (hβ_lt : |β| < Real.sqrt 2 / 7)
    (hpoin : SatisfiesTiltedLipPoincare (1 / 2) β)
    {F G : (Slab4DLink Lx Ly Lz Lt → SU2) → ℝ}
    (hF_meas : Measurable F) (hG_meas : Measurable G)
    (hF_bd : ∀ U, |F U| ≤ M_F) (hG_bd : ∀ U, |G U| ≤ M_G)
    (hF_inv : ∀ g U, F (gaugeTransform (slab4DSrc Lx Ly Lz Lt) (slab4DDst Lx Ly Lz Lt) g U) = F U)
    (hG_inv : ∀ g U, G (gaugeTransform (slab4DSrc Lx Ly Lz Lt) (slab4DDst Lx Ly Lz Lt) g U) = G U)
    (dist : Fin (slab4DSpatialCard Lx Ly Lz Lt) → Fin (slab4DSpatialCard Lx Ly Lz Lt) → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    (hsp_range : ∀ p ∈ (slab4DTempComplex Lx Ly Lz Lt).spatial, ∀ i j,
      plaqHasLink i p = true → plaqHasLink j p = true → dist i j ≤ 1)
    (htm_range : ∀ q ∈ (slab4DTempComplex Lx Ly Lz Lt).temporal,
      dist q.1 q.2 ≤ 1 ∧ dist q.2 q.1 ≤ 1)
    {lip : Fin (slab4DSpatialCard Lx Ly Lz Lt) → ℝ}
    {S_G : Finset (Fin (slab4DSpatialCard Lx Ly Lz Lt))}
    (hLip : HasSiteLipOsc
      (fun U : Fin (slab4DSpatialCard Lx Ly Lz Lt) → SU2 =>
        F (Sum.elim (U ∘ slab4DSpatialEquiv Lx Ly Lz Lt) (fun _ => SU2.one))) lip)
    (hG_supp : ∀ i, i ∉ S_G → ∀ U u,
      G (Sum.elim ((Function.update U i u) ∘ slab4DSpatialEquiv Lx Ly Lz Lt) (fun _ => SU2.one)) =
        G (Sum.elim (U ∘ slab4DSpatialEquiv Lx Ly Lz Lt) (fun _ => SU2.one)))
    (hsep : ∀ i, lip i ≠ 0 → D ≤ distSet dist i S_G) :
    let E_full := wilsonExpect (prodHaar (Slab4DLink Lx Ly Lz Lt)) β (slab4DPlaqs Lx Ly Lz Lt)
    0 < m_W1_half β ∧
    |E_full (fun U => F U * G U) - E_full F * E_full G| ≤
      2 * M_G * (∑ i, lip i) * Real.exp (-m_W1_half β * (D : ℝ)) := by
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : 7 * Real.sqrt (1 / 2 : ℝ) * |β| < 1 := by
    have hrew : 7 * Real.sqrt (1 / 2 : ℝ) * |β| = (7 / Real.sqrt 2) * |β| := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1) 2, Real.sqrt_one]; ring
    rw [hrew]
    have hmul := mul_lt_mul_of_pos_left hβ_lt (div_pos (by norm_num : (0 : ℝ) < 7) hsq2)
    have hcancel : (7 / Real.sqrt 2) * (Real.sqrt 2 / 7) = 1 := by field_simp [hsq2.ne']
    linarith
  have hmain := wilson_4d_slab_full_gauge_invariant_w1_covariance_exp_decay hLx hLy hLz
    (by norm_num : (0 : ℝ) < 1 / 2) hβ0 hlt hpoin
    hF_meas hG_meas hF_bd hG_bd hF_inv hG_inv dist hdist_self hdist_tri
    hsp_range htm_range hLip hG_supp hsep
  rw [su2W1WindowMass_half_eq] at hmain
  exact hmain

/-- **HEADLINE COROLLARY 2 (`C_var = 1/3`, `0 < |β| < √3 / 7 ≈ 0.24744`):**
    Volume-uniform exponential covariance decay on the full 4D `Slab4D Lx Ly Lz Lt`
    Wilson measure at strictly positive mass `m_W1_third β = -Real.log ((7 / √3) * |β|)`. -/
theorem wilson_4d_slab_full_gauge_invariant_w1_third_exp_decay
    {Lx Ly Lz Lt : ℕ} (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    {β M_F M_G : ℝ} {D : ℕ}
    (hβ0 : β ≠ 0) (hβ_lt : |β| < Real.sqrt 3 / 7)
    (hpoin : SatisfiesTiltedLipPoincare (1 / 3) β)
    {F G : (Slab4DLink Lx Ly Lz Lt → SU2) → ℝ}
    (hF_meas : Measurable F) (hG_meas : Measurable G)
    (hF_bd : ∀ U, |F U| ≤ M_F) (hG_bd : ∀ U, |G U| ≤ M_G)
    (hF_inv : ∀ g U, F (gaugeTransform (slab4DSrc Lx Ly Lz Lt) (slab4DDst Lx Ly Lz Lt) g U) = F U)
    (hG_inv : ∀ g U, G (gaugeTransform (slab4DSrc Lx Ly Lz Lt) (slab4DDst Lx Ly Lz Lt) g U) = G U)
    (dist : Fin (slab4DSpatialCard Lx Ly Lz Lt) → Fin (slab4DSpatialCard Lx Ly Lz Lt) → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    (hsp_range : ∀ p ∈ (slab4DTempComplex Lx Ly Lz Lt).spatial, ∀ i j,
      plaqHasLink i p = true → plaqHasLink j p = true → dist i j ≤ 1)
    (htm_range : ∀ q ∈ (slab4DTempComplex Lx Ly Lz Lt).temporal,
      dist q.1 q.2 ≤ 1 ∧ dist q.2 q.1 ≤ 1)
    {lip : Fin (slab4DSpatialCard Lx Ly Lz Lt) → ℝ}
    {S_G : Finset (Fin (slab4DSpatialCard Lx Ly Lz Lt))}
    (hLip : HasSiteLipOsc
      (fun U : Fin (slab4DSpatialCard Lx Ly Lz Lt) → SU2 =>
        F (Sum.elim (U ∘ slab4DSpatialEquiv Lx Ly Lz Lt) (fun _ => SU2.one))) lip)
    (hG_supp : ∀ i, i ∉ S_G → ∀ U u,
      G (Sum.elim ((Function.update U i u) ∘ slab4DSpatialEquiv Lx Ly Lz Lt) (fun _ => SU2.one)) =
        G (Sum.elim (U ∘ slab4DSpatialEquiv Lx Ly Lz Lt) (fun _ => SU2.one)))
    (hsep : ∀ i, lip i ≠ 0 → D ≤ distSet dist i S_G) :
    let E_full := wilsonExpect (prodHaar (Slab4DLink Lx Ly Lz Lt)) β (slab4DPlaqs Lx Ly Lz Lt)
    0 < m_W1_third β ∧
    |E_full (fun U => F U * G U) - E_full F * E_full G| ≤
      2 * M_G * (∑ i, lip i) * Real.exp (-m_W1_third β * (D : ℝ)) := by
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : 7 * Real.sqrt (1 / 3 : ℝ) * |β| < 1 := by
    have hrew : 7 * Real.sqrt (1 / 3 : ℝ) * |β| = (7 / Real.sqrt 3) * |β| := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1) 3, Real.sqrt_one]; ring
    rw [hrew]
    have hmul := mul_lt_mul_of_pos_left hβ_lt (div_pos (by norm_num : (0 : ℝ) < 7) hsq3)
    have hcancel : (7 / Real.sqrt 3) * (Real.sqrt 3 / 7) = 1 := by field_simp [hsq3.ne']
    linarith
  have hmain := wilson_4d_slab_full_gauge_invariant_w1_covariance_exp_decay hLx hLy hLz
    (by norm_num : (0 : ℝ) < 1 / 3) hβ0 hlt hpoin
    hF_meas hG_meas hF_bd hG_bd hF_inv hG_inv dist hdist_self hdist_tri
    hsp_range htm_range hLip hG_supp hsep
  rw [su2W1WindowMass_third_eq] at hmain
  exact hmain

end W1MassGapWindows

end

-- ============================================================================
-- Kernel Axiom Audits (Standard Lean Axioms Only)
-- ============================================================================

#print axioms su2ChordDist_inv
#print axioms su2ChordDist_mul_left
#print axioms su2ChordDist_mul_right
#print axioms abs_halfTr_plaqHolonomy_sub_le_su2ChordDist
#print axioms abs_halfTr_tempPair_sub_le_su2ChordDist
#print axioms vec4Norm_subVec4_stapleSum_le
#print axioms vec4Norm_subVec4_tempStapleSum_le
#print axioms abs_su2TiltedExpect_sub_le_of_var_bound
#print axioms abs_su2TiltedExpect_sub_le_half
#print axioms abs_su2TiltedExpect_sub_le_third
#print axioms s3_full_nonradial_lip_var_le_half
#print axioms satisfiesTiltedLipPoincare_one
#print axioms su2_w1_single_link_dobrushin_entry_discharged
#print axioms hasSiteOsc_of_hasSiteLipOsc
#print axioms hasSiteLipOsc_halfTr_plaqHolonomy
#print axioms hasSiteLipOsc_halfTr_tempPair
#print axioms su2W1Dobrushin_4d_row_sum_le
#print axioms su2W1Dobrushin_4d_row_sum_le_half
#print axioms su2W1Dobrushin_4d_row_sum_le_third
#print axioms hasSiteLipOsc_tempHeatBathOp_su2W1Dobrushin
#print axioms wilson_4d_su2_w1_temporal_gauge_covariance_exp_decay
#print axioms wilson_4d_slab_full_gauge_invariant_w1_covariance_exp_decay
#print axioms wilson_4d_slab_full_gauge_invariant_w1_half_exp_decay
#print axioms wilson_4d_slab_full_gauge_invariant_w1_third_exp_decay
#print axioms one_seventh_lt_sqrt_two_div_seven
#print axioms sqrt_two_div_seven_lt_sqrt_three_div_seven
#print axioms su2TempWindowMass_lt_m_W1_half
#print axioms m_W1_half_lt_m_W1_third
#print axioms beta_one_fifth_strictly_new_w1_half
#print axioms beta_six_twentyfifths_strictly_new_w1_third

end MathIR.YM.SU2UnconditionalW1DobrushinWindow
