/-
  MathIR/YM/R2ZeroModeH2OddWitnessVarianceBridge.lean
  ---------------------------------------------------
  Bridge round 2, P1 H2 genuinely `refl1Cfg`-odd bounded orientation witness, exact `SU(2)` trace
  identities, actual Wilson-law variance and physical-time covariance estimates, and quantitative
  failure of fixed-slice positivity witnesses, 2026-12-02.
  `leanprover/lean4:v4.32.0`, Mathlib.

  Continues `R2ZeroModeH2OrientRayleighBridge` and `R2ZeroModeH2ChangeOfMeasureBridge` on the actual
  canonical 4D `SU(2)` Wilson transfer operator `transferOpNorm E`, its Doob `h`-transformed Markov
  operator `doobMarkovOp E`, ground-state measure `groundStateMeasure E`, and smeared zero-mode
  coordinate `zeroModeCoordFull L n α`:

  1. **Exact `SU(2)` Trace Identity & `refl1Cfg` Action on `zeroModeY`:**
     * `su2Mat_add_star` and `halfRe_mul_add_mul_star`:
       `halfRe (A.val * B.val) + halfRe (A.val * star B.val) = 2 * halfRe A.val * halfRe B.val`
       for all `A B : SU2Mat`.
     * `lineAt_refl1Field_dir0` and `lineAt_refl1Field_dir1`: exact action of `refl1Field` on
       `lineAt 0 x M` and `lineAt 1 x M` for every `L ≥ 1` and every `M : MatField (spatialTorus3D L)`.
     * `zeroModeY_zero_add_refl1Cfg`: at `n = 0`,
       `zeroModeY 0 α U 2 + zeroModeY 0 α (refl1Cfg U) 2 =
         (2 / (L : ℝ) ^ 3) * ∑ x, halfRe (lineAt 0 x (linkField U)) ^ 2 *
           halfRe (lineAt 1 x (linkField U)) ^ 2`.
     * `not_refl1Odd_coordY2Obs`: explicit disproof that `compObs (zeroModeCoordFull L n α) coordY2Obs`
       is `refl1Cfg`-odd (witnessed by `orientPlus`, where `Y_2(orientPlus) = 0` and
       `Y_2(orientMinus) = 1 / 2`).
     * `abs_zeroModeY_zero_le_one`: at `n = 0`, `|zeroModeY 0 α U j| ≤ 1` unconditionally
       (so clamping in `coordY2Obs` is a no-op at `n = 0`).
     * `zeroModeY_zero_sub_Z0Z1_cov_identity` and `zeroModeY_zero_sub_Z0Z1_refl1Odd_of_L_eq_one`:
       at `n = 0, L = 1`, `Y_2 - Z_0 Z_1` is pointwise `refl1Cfg`-odd on every configuration, whereas
       for `L ≥ 2` the sum `Y_2 + Y_2 ∘ refl1 - 2 Z_0 Z_1` equals the spatial layer covariance
       `2 * (L⁻³ ∑_x h_0(x)² h_1(x)² - Z_0 Z_1)`.

  2. **Genuinely Reflection-Odd Bounded Witness `oddY2Obs`:**
     * `oddY2Obs n α := refl1OddPart (compObs (zeroModeCoordFull L n α) coordY2Obs)` and
       `oddY2SoftVec E n α := E.ψ0 * oddY2Obs n α` (which equals
       `refl1OddPart (softObs E (zeroModeCoordFull L n α) coordY2Obs)`).
     * Exact symmetry `refl1Obs (oddY2Obs n α) = -oddY2Obs n α`, uniform bound `|oddY2Obs n α U| ≤ 1`,
       membership in `centreSector E` and `hardSpaceZ E n α`, exact ground-state mean zero
       `∫ U, oddY2Obs n α U ∂(groundStateMeasure E) = 0`, exact toron evaluations
       `oddY2Obs_orientPlus = -(1 / 4)` and `oddY2Obs_orientMinus = 1 / 4`, and strict positivity
       `0 < l2NormSq (groundStateMeasure E) (oddY2Obs n α)` for every `L ≥ 1, β : ℝ, n : ℕ, α : ℝ`.

  3. **Actual Wilson-Law Variance & Physical-Time Covariance Estimates for `oddY2Obs`:**
     * `oddY2TimeCov E n α t := l2Inner (groundStateMeasure E) (oddY2Obs n α) ((doobMarkovOp E)^[t] (oddY2Obs n α))`,
       proved identically equal to
       `l2Inner (sliceHaar (spatialTorus3D L)) (oddY2SoftVec E n α) ((transferOpNorm E)^[t] (oddY2SoftVec E n α))`.
     * `oddY2TimeCov_zero`, `oddY2TimeCov_two`, and `oddY2_oneStep_dirichlet_eq_cov_drop`.
     * `oddY2TimeCov_beta_zero`: at `β = 0`, `doobMarkovOp E (oddY2Obs n α) = 0`,
       `transferOpNorm E (oddY2SoftVec E n α) = 0`, `oddY2TimeCov E n α (t + 1) = 0` for all `t`, and
       the one-step Dirichlet drop equals the full variance `l2NormSq (groundStateMeasure E) (oddY2Obs n α)`.
     * `oddY2TimeCov_strongCoupling_exp_decay` (both conjuncts below are this one theorem):
       unconditional volume-uniform exponential decay for `L ≥ 3` and `0 < β < √3 / 7`,
       `|oddY2TimeCov E n α t| ≤ ((7 / Real.sqrt 3) * β) ^ t * l2NormSq (groundStateMeasure E) (oddY2Obs n α)`
       and one-step Dirichlet lower bound
       `(1 - ((7 / Real.sqrt 3) * β) ^ 2) * Var ≤ Var - ‖P φ‖²`.

  4. **Quantitative Failure of Fixed-Slice Positivity Witnesses & Stage 9 Interface:**
     * `haar_var_oddY2_zero_le_inv_cube`: at `n = 0`, exact Haar orthogonality of distinct sites via
       measure-preserving single-line inversion involutions yields
       `∫ U, ((oddY2Obs 0 α) U) ^ 2 ∂(sliceHaar (spatialTorus3D L)) ≤ 1 / (L : ℝ) ^ 3`.
     * `groundStateMeasure_density_ratio_sandwich`: from `wilsonTransferKernel_bounds_abs` and
       `E.norm_sq_eq_one`, proves `exp(-24 |β| L³) ≤ (E.ψ0 U)² ≤ exp(24 |β| L³)` and the
       corresponding two-sided Wilson-to-Haar `L²` sandwich for every bounded measurable `f`, giving
       `l2NormSq (groundStateMeasure E) (oddY2Obs 0 α) ≤ Real.exp (24 * |β| * (L : ℝ) ^ 3) / (L : ℝ) ^ 3`.
     * `fixedSlice_variance_cannot_certify_ratio`: for any `γ > 0` and any `ε ∈ [0, 1]` with
       `1 - (1 - ε)^2 < γ`, the convex-combination Markov operator `lazyMixOp E ε := (1 - ε) • I + ε • P_0`
       on the exact same ground-state measure `groundStateMeasure E` is unital, positivity-preserving,
       stationary, and self-adjoint, preserves `Var_π(φ)` identically, and satisfies
       `D_1^{P_ε}(φ) / Var_π(φ) = 1 - (1 - ε)^2 < γ`. Thus fixed-slice variance positivity alone
       cannot certify any positive continuum ratio lower bound without inter-slice `T_norm` covariance
       control. The counterexample uses a different stationary operator on the same measure.

  classification: derived_lemma; exact symmetry witness, strong-coupling lattice-time covariance
  bounds for the Wilson transfer, Haar `O(1/L³)` variance decay, Wilson-to-Haar
  `exp(±24 |β| L³)` sandwich, and a structural same-measure counterexample.
  Classical.  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - Does NOT establish cutoff-uniform variance non-collapse `v₀ ≤ Var_π(oddY2Obs (n a) (α a))` or
    cutoff-uniform `O(a)` one-step Dirichlet bounds at weak coupling `β(a) → ∞`.
  - Section 3's exponential decay bound is restricted to strong coupling `0 < β < √3 / 7` (`L ≥ 3`);
    it does NOT extend to weak coupling `β → ∞`.
  - Section 4's density-ratio bound carries `exp(±24 |β| L³)`. Those constants do not provide
    useful uniform control along the weak-coupling trajectory. A bound on the actual
    inter-slice covariance relative to the witness variance remains open.
  - Does NOT prove or refute `ZeroModeH2` at weak coupling, does NOT construct a continuum limit,
    and does NOT prove a 4D `SU(2)` Yang–Mills mass gap.
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.R2ZeroModeH2OrientRayleighBridge
import MathIR.YM.R2ZeroModeH2ChangeOfMeasureBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

namespace MathIR.YM.R2ZeroModeH2OddWitnessVarianceBridge

open MeasureTheory Filter Topology
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.BridgeOneSoftModes
open MathIR.YM.BridgeOneCentreEvenInvariance
open MathIR.YM.R2ZeroModeCoordinate
open MathIR.YM.R2ZeroModeH2
open MathIR.YM.R2Assembly
open MathIR.YM.R2ZeroModeSplitDischarge
open MathIR.YM.R2ZeroModeH2CoarseTransitionBridge
open MathIR.YM.R2ZeroModeH2CompressedOperatorBridge
open MathIR.YM.R2ZeroModeH2ChangeOfMeasureBridge
open MathIR.YM.R2ZeroModeH2ToronNonDominationBridge
open MathIR.YM.R2ZeroModeH2TransverseBandBridge
open MathIR.YM.R2ZeroModeH2OrientRayleighBridge
open MathIR.Bridge.CompactGroupOSInstantiation

noncomputable section

local notation "Mat2" => Matrix (Fin 2) (Fin 2) ℂ

-- ============================================================================
-- Section 1: Exact `SU(2)` Trace Identity & `refl1Cfg` Action on `zeroModeY`
-- ============================================================================

section SU2TraceAndRefl1Action

variable {L : ℕ} [NeZero L]

local notation "Cfg" => SpatialConfig (spatialTorus3D L)

/-- Every `B : SU2Mat` satisfies `B.val + star B.val = (2 * halfRe B.val) • 1`. -/
lemma su2Mat_add_star (B : SU2Mat) :
    B.val + star B.val = (2 * halfRe B.val : ℝ) • (1 : Mat2) := by
  obtain ⟨h11, h10, _⟩ := su2Mat_entries B
  have htr : halfRe B.val = (B.val 0 0).re := by
    unfold halfRe
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, h11, Complex.add_re,
      Complex.star_def, Complex.conj_re]
    ring
  ext i j
  fin_cases i <;> fin_cases j
  · change B.val 0 0 + star (B.val 0 0) = (2 * halfRe B.val : ℝ) • (1 : Mat2) 0 0
    simp only [Matrix.one_apply_eq, Complex.real_smul, mul_one, htr, Complex.star_def]
    apply Complex.ext
    · simp; ring
    · simp
  · change B.val 0 1 + star (B.val 1 0) = (2 * halfRe B.val : ℝ) • (1 : Mat2) 0 1
    rw [h10, star_neg, star_star, add_neg_cancel, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      smul_zero]
  · change B.val 1 0 + star (B.val 0 1) = (2 * halfRe B.val : ℝ) • (1 : Mat2) 1 0
    rw [h10, neg_add_cancel, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_zero]
  · change B.val 1 1 + star (B.val 1 1) = (2 * halfRe B.val : ℝ) • (1 : Mat2) 1 1
    rw [h11, star_star]
    simp only [Matrix.one_apply_eq, Complex.real_smul, mul_one, htr, Complex.star_def]
    apply Complex.ext
    · simp; ring
    · simp

private lemma halfRe_add (X Y : Mat2) : halfRe (X + Y) = halfRe X + halfRe Y := by
  unfold halfRe
  rw [Matrix.trace_add, Complex.add_re]
  ring

private lemma halfRe_smul_real (r : ℝ) (X : Mat2) : halfRe (r • X) = r * halfRe X := by
  unfold halfRe
  rw [Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

private lemma halfRe_star' (X : Mat2) : halfRe (star X) = halfRe X := by
  unfold halfRe
  have htr : Matrix.trace (star X) = star (Matrix.trace X) := by
    simp [Matrix.trace, Matrix.star_apply]
  rw [htr, RCLike.star_def, Complex.conj_re]

private lemma halfRe_mul_comm (X Y : Mat2) : halfRe (X * Y) = halfRe (Y * X) := by
  unfold halfRe
  rw [Matrix.trace_mul_comm]

/-- **Exact `SU(2)` Trace Identity:** for all `A B : SU2Mat`,
    `halfRe (A.val * B.val) + halfRe (A.val * star B.val) = 2 * halfRe A.val * halfRe B.val`. -/
theorem halfRe_mul_add_mul_star (A B : SU2Mat) :
    halfRe (A.val * B.val) + halfRe (A.val * star B.val) =
      2 * halfRe A.val * halfRe B.val := by
  rw [← halfRe_add, ← Matrix.mul_add, su2Mat_add_star B, Matrix.mul_smul, Matrix.mul_one,
    halfRe_smul_real]
  ring

/-- Axis-1 spatial reflection on sites `(x0, x1, x2) ↦ (x0, -x1, x2)`. -/
def refl1Site (x : Fin L × Fin L × Fin L) : Fin L × Fin L × Fin L :=
  (x.1, -x.2.1, x.2.2)

omit [NeZero L] in
lemma refl1Site_involutive : Function.Involutive (refl1Site (L := L)) := by
  intro ⟨x0, x1, x2⟩
  simp [refl1Site]

/-- Equivalence on sites induced by `refl1Site`. -/
def refl1SiteEquiv : (Fin L × Fin L × Fin L) ≃ (Fin L × Fin L × Fin L) where
  toFun := refl1Site
  invFun := refl1Site
  left_inv := refl1Site_involutive
  right_inv := refl1Site_involutive

private lemma list_prod_star_reverse' (l : List Mat2) :
    (l.reverse.map star).prod = star l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, Matrix.mul_one, ih, star_mul]

/-- Exact action of `refl1Field` on `lineAt 0 x M` for every `L ≥ 1`. -/
theorem lineAt_refl1Field_dir0 (x : Fin L × Fin L × Fin L) (M : MatField (spatialTorus3D L)) :
    lineAt 0 x (refl1Field M) = lineAt 0 (refl1Site x) M := rfl

/-- Exact action of `refl1Field` on `lineAt 1 x M` for every `L ≥ 1`:
    `lineAt 1 x (refl1Field M) = star (lineAt 1 (refl1Site x) M)`. -/
theorem lineAt_refl1Field_dir1 (x : Fin L × Fin L × Fin L) (M : MatField (spatialTorus3D L)) :
    lineAt 1 x (refl1Field M) = star (lineAt 1 (refl1Site x) M) := by
  open Fin.NatCast in
  unfold lineAt lineProdOff
  rw [← list_prod_star_reverse']
  congr 1
  rw [List.map_reverse, List.map_map]
  have hlen : ((List.range L).map fun k =>
        refl1Field M (lineEdge 1 ((coord x 1).val + k) (transU 1 x) (transV 1 x))).length =
      ((List.range L).map (star ∘ fun k =>
        M (lineEdge 1 ((coord (refl1Site x) 1).val + k) (transU 1 (refl1Site x))
          (transV 1 (refl1Site x))))).reverse.length := by
    simp
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have hiL : i < L := by simpa using hi₁
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_map,
    List.length_range, Function.comp_apply]
  unfold refl1Field refl1Edge refl1Site lineEdge linePt coord transU transV
  dsimp only
  congr 3
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  have hLsub : (((L - 1 - i : ℕ) : Fin L)) = -((i : ℕ) : Fin L) - 1 := by
    have h1 : (L - 1 - i) + i + 1 = L := by omega
    have hsum : (((L - 1 - i : ℕ) : Fin L)) + ((i : ℕ) : Fin L) + 1 = 0 := by
      have : (((L - 1 - i : ℕ) : Fin L)) + ((i : ℕ) : Fin L) + 1 =
          (((L - 1 - i + i + 1 : ℕ) : Fin L)) := by push_cast; rfl
      rw [this, h1]
      simp
    have h2 := eq_sub_of_add_eq hsum
    have h3 := eq_sub_of_add_eq h2
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h3
  rw [Nat.cast_add, Nat.cast_add, Fin.cast_val_eq_self, Fin.cast_val_eq_self, hLsub,
    neg_add, sub_eq_add_neg, sub_eq_add_neg]
  dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  ac_rfl

/-- `SU2Mat`-valued closed line product at `n = 0` (`linkField U`). -/
def lineAtSU2 (d : Fin 3) (x : Fin L × Fin L × Fin L) (U : Cfg) : SU2Mat :=
  ((List.range L).map fun k =>
    U (lineEdge d ((coord x d).val + k) (transU d x) (transV d x))).prod

private lemma list_prod_su2Mat_val (l : List SU2Mat) :
    l.prod.val = (l.map SU2Mat.val).prod := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.prod_cons, List.map_cons]
    change a.val * t.prod.val = a.val * (t.map SU2Mat.val).prod
    rw [ih]

lemma lineAt_linkField_eq_su2Val (d : Fin 3) (x : Fin L × Fin L × Fin L) (U : Cfg) :
    lineAt d x (linkField U) = (lineAtSU2 d x U).val := by
  unfold lineAt lineProdOff lineAtSU2 linkField
  rw [list_prod_su2Mat_val, List.map_map]
  rfl

lemma abs_halfRe_su2Mat_le_one (A : SU2Mat) : |halfRe A.val| ≤ 1 := by
  have h := halfReTr_mem_Icc A
  exact abs_le.mpr h

lemma abs_halfRe_lineAt_linkField_le_one (d : Fin 3) (x : Fin L × Fin L × Fin L) (U : Cfg) :
    |halfRe (lineAt d x (linkField U))| ≤ 1 := by
  rw [lineAt_linkField_eq_su2Val]
  exact abs_halfRe_su2Mat_le_one _

lemma abs_halfRe_lineAt_mul_linkField_le_one (d e : Fin 3) (x : Fin L × Fin L × Fin L) (U : Cfg) :
    |halfRe (lineAt d x (linkField U) * lineAt e x (linkField U))| ≤ 1 := by
  rw [lineAt_linkField_eq_su2Val, lineAt_linkField_eq_su2Val]
  exact abs_halfRe_su2Mat_le_one (lineAtSU2 d x U * lineAtSU2 e x U)

/-- Exact evaluation of `crossVal 0 α 0 1 x (refl1Cfg U)` in terms of `refl1Site x`. -/
lemma crossVal_zero_refl1Cfg (α : ℝ) (x : Fin L × Fin L × Fin L) (U : Cfg) :
    crossVal 0 α 0 1 x (refl1Cfg U) =
      halfRe (lineAt 0 (refl1Site x) (linkField U)) *
        halfRe (lineAt 1 (refl1Site x) (linkField U)) *
        halfRe (lineAt 0 (refl1Site x) (linkField U) *
          star (lineAt 1 (refl1Site x) (linkField U))) := by
  unfold crossVal
  change halfRe (lineAt 0 x (linkField (refl1Cfg U))) *
      halfRe (lineAt 1 x (linkField (refl1Cfg U))) *
      halfRe (lineAt 0 x (linkField (refl1Cfg U)) * lineAt 1 x (linkField (refl1Cfg U))) = _
  rw [linkField_refl1Cfg, lineAt_refl1Field_dir0, lineAt_refl1Field_dir1, halfRe_star']

/-- **Exact `refl1Cfg`-Even Sum Identity for `zeroModeY 0 α _ 2`:**
    For every `L ≥ 1`, `α : ℝ`, and `U : Cfg`,
    `zeroModeY 0 α U 2 + zeroModeY 0 α (refl1Cfg U) 2 =
      (2 / (L : ℝ) ^ 3) * ∑ x, halfRe (lineAt 0 x (linkField U)) ^ 2 *
        halfRe (lineAt 1 x (linkField U)) ^ 2`. -/
theorem zeroModeY_zero_add_refl1Cfg (α : ℝ) (U : Cfg) :
    zeroModeY 0 α U 2 + zeroModeY 0 α (refl1Cfg U) 2 =
      (2 / (L : ℝ) ^ 3) * ∑ x : Fin L × Fin L × Fin L,
        halfRe (lineAt 0 x (linkField U)) ^ 2 * halfRe (lineAt 1 x (linkField U)) ^ 2 := by
  unfold zeroModeY
  have h21 : ((2 : Fin 3) + 1) = 0 := by decide
  have h22 : ((2 : Fin 3) + 2) = 1 := by decide
  rw [h21, h22]
  have hsum_refl :
      ∑ x : Fin L × Fin L × Fin L, crossVal 0 α 0 1 x (refl1Cfg U) =
        ∑ x : Fin L × Fin L × Fin L,
          halfRe (lineAt 0 x (linkField U)) * halfRe (lineAt 1 x (linkField U)) *
            halfRe (lineAt 0 x (linkField U) * star (lineAt 1 x (linkField U))) := by
    simp_rw [crossVal_zero_refl1Cfg]
    exact Fintype.sum_equiv refl1SiteEquiv _ _ (fun _ => rfl)
  rw [hsum_refl, ← mul_add, ← Finset.sum_add_distrib]
  have hterm : ∀ x : Fin L × Fin L × Fin L,
      crossVal 0 α 0 1 x U +
        halfRe (lineAt 0 x (linkField U)) * halfRe (lineAt 1 x (linkField U)) *
          halfRe (lineAt 0 x (linkField U) * star (lineAt 1 x (linkField U))) =
        2 * (halfRe (lineAt 0 x (linkField U)) ^ 2 * halfRe (lineAt 1 x (linkField U)) ^ 2) := by
    intro x
    unfold crossVal
    change halfRe (lineAt 0 x (linkField U)) * halfRe (lineAt 1 x (linkField U)) *
        halfRe (lineAt 0 x (linkField U) * lineAt 1 x (linkField U)) +
      halfRe (lineAt 0 x (linkField U)) * halfRe (lineAt 1 x (linkField U)) *
        halfRe (lineAt 0 x (linkField U) * star (lineAt 1 x (linkField U))) = _
    rw [← mul_add, lineAt_linkField_eq_su2Val 0 x U, lineAt_linkField_eq_su2Val 1 x U,
      halfRe_mul_add_mul_star]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- **Explicit Disproof that `coordY2Obs ∘ zeroModeFull n α` is `refl1Cfg`-Odd:**
    For every `L ≥ 1`, `n : ℕ`, and `α : ℝ`, `coordY2Obs ∘ zeroModeFull n α` is NOT `refl1Cfg`-odd
    (witnessed by `orientPlus`, where `Y_2(orientPlus) = 0` and `Y_2(orientMinus) = 1 / 2`). -/
theorem not_refl1Odd_coordY2Obs (n : ℕ) (α : ℝ) :
    ¬ (refl1Obs (compObs (zeroModeCoordFull L n α) coordY2Obs) =
        -compObs (zeroModeCoordFull L n α) coordY2Obs) := by
  intro h
  have hpt := congrArg (fun f : BoundedMeasurableObs Cfg =>
    f (flatConst (L := L) (abelianToron L orientPlus))) h
  change coordY2Obs (zeroModeFull n α
      (refl1Cfg (flatConst (L := L) (abelianToron L orientPlus)))) =
    -coordY2Obs (zeroModeFull n α (flatConst (L := L) (abelianToron L orientPlus))) at hpt
  rw [refl1Cfg_orientPlus] at hpt
  obtain ⟨_, hYplus, hYminus⟩ := orientation_separated (L := L) n α
  change max (-1 : ℝ) (min (1 : ℝ)
      (zeroModeY n α (flatConst (L := L) (abelianToron L orientMinus)) 2)) =
    -max (-1 : ℝ) (min (1 : ℝ)
      (zeroModeY n α (flatConst (L := L) (abelianToron L orientPlus)) 2)) at hpt
  rw [hYplus, hYminus] at hpt
  norm_num at hpt

/-- At `n = 0`, `|zeroModeY 0 α U j| ≤ 1` unconditionally (so clamping in `coordY2Obs` is a no-op). -/
theorem abs_zeroModeY_zero_le_one (α : ℝ) (U : Cfg) (j : Fin 3) :
    |zeroModeY 0 α U j| ≤ 1 := by
  unfold zeroModeY
  have hL_pos : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) 3
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hL_pos)]
  have hsum : |∑ x : Fin L × Fin L × Fin L, crossVal 0 α (j + 1) (j + 2) x U| ≤
      ∑ _x : Fin L × Fin L × Fin L, (1 : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    unfold crossVal
    change |halfRe (lineAt (j + 1) x (linkField U)) * halfRe (lineAt (j + 2) x (linkField U)) *
      halfRe (lineAt (j + 1) x (linkField U) * lineAt (j + 2) x (linkField U))| ≤ 1
    rw [abs_mul, abs_mul]
    have h1 := abs_halfRe_lineAt_linkField_le_one (j + 1) x U
    have h2 := abs_halfRe_lineAt_linkField_le_one (j + 2) x U
    have h3 := abs_halfRe_lineAt_mul_linkField_le_one (j + 1) (j + 2) x U
    have h12 : |halfRe (lineAt (j + 1) x (linkField U))| *
        |halfRe (lineAt (j + 2) x (linkField U))| ≤ 1 := by
      nlinarith [abs_nonneg (halfRe (lineAt (j + 1) x (linkField U))),
        abs_nonneg (halfRe (lineAt (j + 2) x (linkField U)))]
    nlinarith [abs_nonneg (halfRe (lineAt (j + 1) x (linkField U)) *
        halfRe (lineAt (j + 2) x (linkField U))),
      abs_nonneg (halfRe (lineAt (j + 1) x (linkField U) * lineAt (j + 2) x (linkField U)))]
  have hcard : (∑ _x : Fin L × Fin L × Fin L, (1 : ℝ)) = (L : ℝ) ^ 3 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    push_cast
    ring
  rw [hcard] at hsum
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  calc (1 / (L : ℝ) ^ 3) * |∑ x : Fin L × Fin L × Fin L, crossVal 0 α (j + 1) (j + 2) x U|
      ≤ (1 / (L : ℝ) ^ 3) * (L : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hsum (one_div_pos.mpr hL_pos).le
    _ = 1 := by field_simp [hL_ne]

/-- Exact covariance identity for `Y_2 + Y_2 ∘ refl1 - 2 Z_0 Z_1` at `n = 0` and general `L ≥ 1`. -/
theorem zeroModeY_zero_sub_Z0Z1_cov_identity (α : ℝ) (U : Cfg) :
    zeroModeY 0 α U 2 + zeroModeY 0 α (refl1Cfg U) 2 -
      2 * zeroModeZ 0 α U 0 * zeroModeZ 0 α U 1 =
      2 * ((1 / (L : ℝ) ^ 3) * ∑ x : Fin L × Fin L × Fin L,
        halfRe (lineAt 0 x (linkField U)) ^ 2 * halfRe (lineAt 1 x (linkField U)) ^ 2 -
        zeroModeZ 0 α U 0 * zeroModeZ 0 α U 1) := by
  rw [zeroModeY_zero_add_refl1Cfg]
  ring

/-- **At `n = 0, L = 1`, `Y_2 - Z_0 Z_1` is pointwise `refl1Cfg`-odd on every configuration.** -/
theorem zeroModeY_zero_sub_Z0Z1_refl1Odd_of_L_eq_one (α : ℝ)
    (U : SpatialConfig (spatialTorus3D 1)) :
    zeroModeY 0 α (refl1Cfg U) 2 -
        zeroModeZ 0 α (refl1Cfg U) 0 * zeroModeZ 0 α (refl1Cfg U) 1 =
      -(zeroModeY 0 α U 2 - zeroModeZ 0 α U 0 * zeroModeZ 0 α U 1) := by
  have hZ : zeroModeZ 0 α (refl1Cfg U) = zeroModeZ 0 α U := zeroModeZ_refl1Cfg 0 α U
  rw [hZ]
  have hsum := zeroModeY_zero_add_refl1Cfg (L := 1) α U
  have hZ0 : zeroModeZ 0 α U 0 = halfRe (lineAt 0 (0, 0, 0) (linkField U)) ^ 2 := by
    unfold zeroModeZ lineVal
    simp only [Nat.cast_one, one_pow, div_one, one_mul, Fintype.sum_prod_type, Fin.sum_univ_one]
    rfl
  have hZ1 : zeroModeZ 0 α U 1 = halfRe (lineAt 1 (0, 0, 0) (linkField U)) ^ 2 := by
    unfold zeroModeZ lineVal
    simp only [Nat.cast_one, one_pow, div_one, one_mul, Fintype.sum_prod_type, Fin.sum_univ_one]
    rfl
  have hYsum : zeroModeY 0 α U 2 + zeroModeY 0 α (refl1Cfg U) 2 =
      2 * (zeroModeZ 0 α U 0 * zeroModeZ 0 α U 1) := by
    rw [hsum, hZ0, hZ1]
    simp only [Nat.cast_one, one_pow, div_one, Fintype.sum_prod_type, Fin.sum_univ_one]
  linarith

end SU2TraceAndRefl1Action

-- ============================================================================
-- Section 2: Genuinely Reflection-Odd Bounded Witness `oddY2Obs`
-- ============================================================================

section OddY2Witness

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "μL" => sliceHaar (spatialTorus3D L)

/-- **Genuinely `refl1Cfg`-Odd Bounded Witness Observable `oddY2Obs`:**
    `oddY2Obs n α := refl1OddPart (compObs (zeroModeCoordFull L n α) coordY2Obs)`,
    with zero `refl1`-even contamination. -/
def oddY2Obs (n : ℕ) (α : ℝ) : BoundedMeasurableObs Cfg :=
  refl1OddPart (compObs (zeroModeCoordFull L n α) coordY2Obs)

/-- Corresponding `L²(sliceHaar)` soft vector `oddY2SoftVec E n α := E.ψ0 * oddY2Obs n α`. -/
def oddY2SoftVec (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) :
    BoundedMeasurableObs Cfg :=
  E.ψ0 * oddY2Obs n α

lemma oddY2SoftVec_eq_refl1OddPart_softObs (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) (α : ℝ) :
    oddY2SoftVec E n α = refl1OddPart (softObs E (zeroModeCoordFull L n α) coordY2Obs) := by
  ext U
  change E.ψ0 U * ((1 / 2 : ℝ) * (coordY2Obs (zeroModeFull n α U) -
      coordY2Obs (zeroModeFull n α (refl1Cfg U)))) =
    (1 / 2 : ℝ) *
      ((E.ψ0 U * coordY2Obs (zeroModeFull n α U) -
        l2Inner μL E.ψ0 (E.ψ0 * compObs (zeroModeCoordFull L n α) coordY2Obs) * E.ψ0 U) -
      (E.ψ0 (refl1Cfg U) * coordY2Obs (zeroModeFull n α (refl1Cfg U)) -
        l2Inner μL E.ψ0 (E.ψ0 * compObs (zeroModeCoordFull L n α) coordY2Obs) *
          E.ψ0 (refl1Cfg U)))
  rw [psi0_refl1_invariant E U]
  ring

lemma continuous_oddY2Obs (n : ℕ) (α : ℝ) : Continuous (oddY2Obs (L := L) n α) := by
  have hc : Continuous (fun U : Cfg => coordY2Obs (zeroModeFull n α U)) :=
    continuous_coordY2Obs.comp (continuous_zeroModeFull n α)
  exact continuous_const.mul (hc.sub (hc.comp continuous_refl1Cfg))

/-- `oddY2Obs n α` is genuinely `refl1Cfg`-odd (`refl1Obs (oddY2Obs n α) = -oddY2Obs n α`). -/
theorem refl1Obs_oddY2Obs (n : ℕ) (α : ℝ) :
    refl1Obs (oddY2Obs (L := L) n α) = -oddY2Obs n α :=
  refl1Obs_refl1OddPart _

/-- Uniform pointwise bound `|oddY2Obs n α U| ≤ 1` for every `U : Cfg`. -/
theorem abs_oddY2Obs_le_one (n : ℕ) (α : ℝ) (U : Cfg) :
    |(oddY2Obs (L := L) n α) U| ≤ 1 := by
  change |(1 / 2 : ℝ) * (coordY2Obs (zeroModeFull n α U) -
      coordY2Obs (zeroModeFull n α (refl1Cfg U)))| ≤ 1
  have h1 : |coordY2Obs (zeroModeFull n α U)| ≤ 1 := by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have h2 : |coordY2Obs (zeroModeFull n α (refl1Cfg U))| ≤ 1 := by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsub := abs_sub (coordY2Obs (zeroModeFull n α U))
    (coordY2Obs (zeroModeFull n α (refl1Cfg U)))
  linarith

/-- Exact ground-state expectation `∫ U, oddY2Obs n α U ∂(groundStateMeasure E) = 0`. -/
theorem integral_oddY2Obs_eq_zero (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) (α : ℝ) :
    ∫ U, (oddY2Obs n α) U ∂(groundStateMeasure E) = 0 := by
  have hmp := measurePreserving_refl1_groundState E
  have hint : Integrable (oddY2Obs (L := L) n α) (groundStateMeasure E) :=
    (oddY2Obs (L := L) n α).integrable _
  have hmap := integral_map (μ := groundStateMeasure E) (f := fun U => (oddY2Obs (L := L) n α) U)
    hmp.measurable.aemeasurable (by simpa [hmp.map_eq] using hint.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  have hodd : (fun U => (oddY2Obs (L := L) n α) (refl1Cfg U)) =
      fun U => -(oddY2Obs (L := L) n α) U := by
    funext U
    have h := congrArg (fun f : BoundedMeasurableObs Cfg => f U) (refl1Obs_oddY2Obs (L := L) n α)
    exact h
  rw [hodd, integral_neg] at hmap
  linarith

/-- Exact orthogonality `l2Inner μL E.ψ0 (oddY2Obs n α) = 0`. -/
lemma l2Inner_psi0_oddY2Obs (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) :
    l2Inner μL E.ψ0 (oddY2Obs n α) = 0 := by
  have hpsi : refl1Obs E.ψ0 = E.ψ0 := by
    ext U; exact psi0_refl1_invariant E U
  have h1 : l2Inner μL E.ψ0 (oddY2Obs n α) =
      l2Inner μL (refl1Obs E.ψ0) (refl1Obs (oddY2Obs n α)) :=
    (l2Inner_refl1Obs _ _).symm
  rw [hpsi, refl1Obs_oddY2Obs] at h1
  have hneg : l2Inner μL E.ψ0 (-oddY2Obs n α) = -l2Inner μL E.ψ0 (oddY2Obs n α) := by
    unfold l2Inner
    have hrew : (fun U => E.ψ0 U * (-oddY2Obs n α) U) = fun U => -(E.ψ0 U * oddY2Obs n α U) := by
      funext U; change E.ψ0 U * (-oddY2Obs n α U) = _; ring
    rw [hrew, integral_neg]
  linarith

/-- `oddY2SoftVec E n α` lies in `hardSpaceZ E n α`. -/
theorem oddY2SoftVec_mem_hardSpaceZ (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) (α : ℝ) :
    oddY2SoftVec E n α ∈ hardSpaceZ E n α := by
  rw [oddY2SoftVec_eq_refl1OddPart_softObs]
  exact refl1OddPart_mem_hardSpaceZ E n α (softObs_mem_centreSector E (zeroModeCoordFull L n α) coordY2Obs)

/-- `oddY2SoftVec E n α` lies in `centreSector E`. -/
theorem oddY2SoftVec_mem_centreSector (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) (α : ℝ) :
    oddY2SoftVec E n α ∈ centreSector E :=
  (oddY2SoftVec_mem_hardSpaceZ E n α).1

/-- `oddY2Obs n α` lies in `centreSector E`. -/
theorem oddY2Obs_mem_centreSector (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) (α : ℝ) :
    oddY2Obs n α ∈ centreSector E := by
  have hmem := oddY2SoftVec_mem_centreSector E n α
  refine ⟨?_, ?_, l2Inner_psi0_oddY2Obs E n α⟩
  · intro g U
    have h := hmem.1 g U
    change E.ψ0 (gaugeAct (spatialTorus3D L) g U) * oddY2Obs n α (gaugeAct (spatialTorus3D L) g U) =
      E.ψ0 U * oddY2Obs n α U at h
    rw [psi0_gaugeInvariant E g U] at h
    exact mul_left_cancel₀ (E.ψ0_pos U).ne' h
  · intro i c U
    have h := hmem.2.1 i c U
    change E.ψ0 (flipOn (centreSet i c) U) * oddY2Obs n α (flipOn (centreSet i c) U) =
      E.ψ0 U * oddY2Obs n α U at h
    rw [psi0_centreEven E i c U] at h
    exact mul_left_cancel₀ (E.ψ0_pos U).ne' h

/-- `oddY2Obs n α` lies in `hardSpaceZ E n α`. -/
theorem oddY2Obs_mem_hardSpaceZ (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) (α : ℝ) :
    oddY2Obs n α ∈ hardSpaceZ E n α := by
  have heq : refl1OddPart (oddY2Obs (L := L) n α) = oddY2Obs n α := by
    ext U
    have h := congrArg (fun f : BoundedMeasurableObs Cfg => f U) (refl1Obs_oddY2Obs (L := L) n α)
    change (1 / 2 : ℝ) * (oddY2Obs n α U - refl1Obs (oddY2Obs n α) U) = oddY2Obs n α U
    rw [h]
    change (1 / 2 : ℝ) * (oddY2Obs n α U - (-oddY2Obs n α U)) = oddY2Obs n α U
    ring
  rw [← heq]
  exact refl1OddPart_mem_hardSpaceZ E n α (oddY2Obs_mem_centreSector E n α)

/-- Exact evaluation on `orientPlus`: `(oddY2Obs n α) (orientPlus) = -(1 / 4)`. -/
theorem oddY2Obs_orientPlus (n : ℕ) (α : ℝ) :
    (oddY2Obs (L := L) n α) (flatConst (L := L) (abelianToron L orientPlus)) = -(1 / 4 : ℝ) := by
  change (1 / 2 : ℝ) * (coordY2Obs (zeroModeFull n α (flatConst (L := L) (abelianToron L orientPlus))) -
      coordY2Obs (zeroModeFull n α (refl1Cfg (flatConst (L := L) (abelianToron L orientPlus))))) =
    -(1 / 4 : ℝ)
  rw [refl1Cfg_orientPlus]
  obtain ⟨_, hYplus, hYminus⟩ := orientation_separated (L := L) n α
  change (1 / 2 : ℝ) *
      (max (-1 : ℝ) (min (1 : ℝ) (zeroModeY n α (flatConst (L := L) (abelianToron L orientPlus)) 2)) -
       max (-1 : ℝ) (min (1 : ℝ) (zeroModeY n α (flatConst (L := L) (abelianToron L orientMinus)) 2))) =
    -(1 / 4 : ℝ)
  rw [hYplus, hYminus]
  norm_num

/-- Exact evaluation on `orientMinus`: `(oddY2Obs n α) (orientMinus) = 1 / 4`. -/
theorem oddY2Obs_orientMinus (n : ℕ) (α : ℝ) :
    (oddY2Obs (L := L) n α) (flatConst (L := L) (abelianToron L orientMinus)) = (1 / 4 : ℝ) := by
  have h1 := congrArg (fun f : BoundedMeasurableObs Cfg =>
      f (flatConst (L := L) (abelianToron L orientPlus))) (refl1Obs_oddY2Obs (L := L) n α)
  change oddY2Obs n α (refl1Cfg (flatConst (L := L) (abelianToron L orientPlus))) =
    -(oddY2Obs n α (flatConst (L := L) (abelianToron L orientPlus))) at h1
  rw [refl1Cfg_orientPlus, oddY2Obs_orientPlus] at h1
  linarith

/-- Exact Doob unitary identification:
    `l2NormSq (groundStateMeasure E) (oddY2Obs n α) = l2NormSq μL (oddY2SoftVec E n α)`. -/
lemma l2NormSq_groundState_oddY2Obs_eq (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) (α : ℝ) :
    l2NormSq (groundStateMeasure E) (oddY2Obs n α) = l2NormSq μL (oddY2SoftVec E n α) := by
  rw [← l2Inner_self_eq_l2NormSq, ← l2Inner_self_eq_l2NormSq]
  exact (doobUnitary_inner E (oddY2Obs n α) (oddY2Obs n α)).symm

/-- Exact variance identification `doobVar E (oddY2Obs n α) = l2NormSq (groundStateMeasure E) (oddY2Obs n α)`. -/
lemma doobVar_oddY2Obs_eq_l2NormSq (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) (α : ℝ) :
    doobVar E (oddY2Obs n α) = l2NormSq (groundStateMeasure E) (oddY2Obs n α) := by
  unfold doobVar doobMean l2NormSq
  rw [integral_oddY2Obs_eq_zero E n α]
  simp only [sub_zero]

/-- **Strict Positivity of the Ground-State Variance of `oddY2Obs n α`:**
    For every `L ≥ 1`, `β : ℝ`, `E`, `n : ℕ`, and `α : ℝ`,
    `0 < l2NormSq (groundStateMeasure E) (oddY2Obs n α)`. -/
theorem oddY2Obs_var_pos (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) :
    0 < l2NormSq (groundStateMeasure E) (oddY2Obs n α) := by
  have hnn : 0 ≤ l2NormSq (groundStateMeasure E) (oddY2Obs n α) :=
    l2NormSq_nonneg (groundStateMeasure E) (oddY2Obs n α)
  rcases lt_or_eq_of_le hnn with hpos | hzero
  · exact hpos
  · exfalso
    have hae_sq : (fun U => ((oddY2Obs n α) U) ^ 2) =ᵐ[groundStateMeasure E] (fun _ => (0 : ℝ)) :=
      (integral_eq_zero_iff_of_nonneg (fun U => sq_nonneg _)
        (((oddY2Obs n α).pow 2).integrable _)).mp hzero.symm
    have hae_zero : ∀ᵐ U ∂(groundStateMeasure E), (oddY2Obs n α) U = 0 := by
      filter_upwards [hae_sq] with U hU
      exact sq_eq_zero_iff.mp hU
    set U_nz : Set Cfg := {U | (oddY2Obs n α) U ≠ 0}
    have hU_open : IsOpen U_nz := isOpen_ne_fun (continuous_oddY2Obs n α) continuous_const
    have hU_ne : U_nz.Nonempty := by
      refine ⟨flatConst (L := L) (abelianToron L orientMinus), ?_⟩
      change (oddY2Obs n α) (flatConst (L := L) (abelianToron L orientMinus)) ≠ 0
      rw [oddY2Obs_orientMinus]
      norm_num
    have hpos : 0 < groundStateMeasure E U_nz := groundStateMeasure_open_pos E hU_open hU_ne
    have hzero_set : groundStateMeasure E U_nz = 0 := by
      rwa [ae_iff] at hae_zero
    exact hpos.ne' hzero_set

end OddY2Witness

-- ============================================================================
-- Section 3: Actual Wilson-Law Variance & Physical-Time Covariance Estimates
-- ============================================================================

section WilsonLawTimeCovariance

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "μL" => sliceHaar (spatialTorus3D L)

/-- Physical-time autocovariance of `oddY2Obs n α` under the canonical Wilson ground-state law:
    `oddY2TimeCov E n α t = E_π[oddY2Obs(U_0) * (P^[t] oddY2Obs)(U_0)]`. -/
def oddY2TimeCov (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) (t : ℕ) : ℝ :=
  l2Inner (groundStateMeasure E) (oddY2Obs n α) ((doobMarkovOp E)^[t] (oddY2Obs n α))

/-- Exact Doob unitary identity: `oddY2TimeCov` equals the `transferOpNorm E` inner product of
    `oddY2SoftVec E n α` in `L²(sliceHaar)`. -/
theorem oddY2TimeCov_eq_transferOpNorm (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) (α : ℝ) (t : ℕ) :
    oddY2TimeCov E n α t =
      l2Inner μL (oddY2SoftVec E n α) ((transferOpNorm E)^[t] (oddY2SoftVec E n α)) := by
  unfold oddY2TimeCov oddY2SoftVec
  rw [transferOpNorm_iterate_mul_psi0, doobUnitary_inner]

/-- At `t = 0`, `oddY2TimeCov E n α 0 = l2NormSq (groundStateMeasure E) (oddY2Obs n α)`. -/
theorem oddY2TimeCov_zero (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) :
    oddY2TimeCov E n α 0 = l2NormSq (groundStateMeasure E) (oddY2Obs n α) := by
  unfold oddY2TimeCov
  simp only [Function.iterate_zero, id_eq, l2Inner_self_eq_l2NormSq]

/-- At `t = 2`, `oddY2TimeCov E n α 2 = l2NormSq (groundStateMeasure E) (doobMarkovOp E (oddY2Obs n α))`. -/
theorem oddY2TimeCov_two (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) :
    oddY2TimeCov E n α 2 = l2NormSq (groundStateMeasure E) (doobMarkovOp E (oddY2Obs n α)) := by
  unfold oddY2TimeCov
  change l2Inner (groundStateMeasure E) (oddY2Obs n α)
      (doobMarkovOp E (doobMarkovOp E (oddY2Obs n α))) = _
  rw [doobMarkovOp_selfAdjoint, l2Inner_self_eq_l2NormSq]

/-- Exact one-step Dirichlet drop equals the lag-0 minus lag-2 covariance drop:
    `‖φ‖²_π - ‖P φ‖²_π = oddY2TimeCov 0 - oddY2TimeCov 2`
    (equivalently `‖ψ₀ φ‖²_Haar - ‖T_norm (ψ₀ φ)‖²_Haar`). -/
theorem oddY2_oneStep_dirichlet_eq_cov_drop (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) (α : ℝ) :
    l2NormSq (groundStateMeasure E) (oddY2Obs n α) -
        l2NormSq (groundStateMeasure E) (doobMarkovOp E (oddY2Obs n α)) =
      oddY2TimeCov E n α 0 - oddY2TimeCov E n α 2 := by
  rw [oddY2TimeCov_zero, oddY2TimeCov_two]

/-- At `β = 0` (infinite coupling), `transferOpNorm E (oddY2SoftVec E n α) = 0`,
    `doobMarkovOp E (oddY2Obs n α) = 0`, `oddY2TimeCov E n α (t + 1) = 0` for all `t`, and the
    one-step Dirichlet drop equals the full variance `l2NormSq (groundStateMeasure E) (oddY2Obs n α)`. -/
theorem oddY2TimeCov_beta_zero (E : PrincipalEigenpair (spatialTorus3D L) 0)
    (n : ℕ) (α : ℝ) :
    transferOpNorm E (oddY2SoftVec E n α) = 0 ∧
      doobMarkovOp E (oddY2Obs n α) = 0 ∧
      (∀ t : ℕ, oddY2TimeCov E n α (t + 1) = 0) ∧
      l2NormSq (groundStateMeasure E) (oddY2Obs n α) -
        l2NormSq (groundStateMeasure E) (doobMarkovOp E (oddY2Obs n α)) =
        l2NormSq (groundStateMeasure E) (oddY2Obs n α) := by
  have hT_zero : transferOpNorm E (oddY2SoftVec E n α) = 0 := by
    ext U
    change E.r0⁻¹ * (∫ V, wilsonTransferKernel (spatialTorus3D L) 0 U V *
        (E.ψ0 V * oddY2Obs n α V) ∂μL) = 0
    have hker : ∀ V, wilsonTransferKernel (spatialTorus3D L) 0 U V = 1 := fun V => by
      unfold wilsonTransferKernel
      simp
    simp_rw [hker, one_mul]
    change E.r0⁻¹ * l2Inner μL E.ψ0 (oddY2Obs n α) = 0
    rw [l2Inner_psi0_oddY2Obs E n α, mul_zero]
  have hP_zero : doobMarkovOp E (oddY2Obs n α) = 0 := by
    ext U
    have hinter := congrArg (fun f : BoundedMeasurableObs Cfg => f U)
      (doobUnitary_intertwines E (oddY2Obs n α))
    change transferOpNorm E (oddY2SoftVec E n α) U = E.ψ0 U * doobMarkovOp E (oddY2Obs n α) U at hinter
    rw [hT_zero] at hinter
    change (0 : ℝ) = E.ψ0 U * doobMarkovOp E (oddY2Obs n α) U at hinter
    exact (mul_eq_zero.mp hinter.symm).resolve_left (E.ψ0_pos U).ne'
  have hP_iter : ∀ t : ℕ, (doobMarkovOp E)^[t + 1] (oddY2Obs n α) = 0 := by
    intro t
    induction t with
    | zero => simpa using hP_zero
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, map_zero]
  have hcov : ∀ t : ℕ, oddY2TimeCov E n α (t + 1) = 0 := fun t => by
    unfold oddY2TimeCov
    rw [hP_iter t]
    unfold l2Inner
    simp
  have hdrop : l2NormSq (groundStateMeasure E) (oddY2Obs n α) -
      l2NormSq (groundStateMeasure E) (doobMarkovOp E (oddY2Obs n α)) =
      l2NormSq (groundStateMeasure E) (oddY2Obs n α) := by
    rw [hP_zero]
    have h0 : l2NormSq (groundStateMeasure E) (0 : BoundedMeasurableObs Cfg) = 0 := by
      unfold l2NormSq; simp
    rw [h0, sub_zero]
  exact ⟨hT_zero, hP_zero, hcov, hdrop⟩

/-- **Unconditional Volume-Uniform Strong-Coupling Exponential Decay of `oddY2TimeCov`:**
    For every `L ≥ 3`, `0 < β < √3 / 7`, `E : PrincipalEigenpair (spatialTorus3D L) β`,
    `n : ℕ`, `α : ℝ`, and `t : ℕ`:
    1. `|oddY2TimeCov E n α t| ≤ ((7 / Real.sqrt 3) * β) ^ t * l2NormSq (groundStateMeasure E) (oddY2Obs n α)`,
    2. `(1 - ((7 / Real.sqrt 3) * β) ^ 2) * l2NormSq (groundStateMeasure E) (oddY2Obs n α) ≤
          l2NormSq (groundStateMeasure E) (oddY2Obs n α) -
            l2NormSq (groundStateMeasure E) (doobMarkovOp E (oddY2Obs n α))`. -/
theorem oddY2TimeCov_strongCoupling_exp_decay
    (hL : 3 ≤ L) (hβ : 0 < β) (hβ_lt : β < Real.sqrt 3 / 7)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) (t : ℕ) :
    |oddY2TimeCov E n α t| ≤
        ((7 / Real.sqrt 3) * β) ^ t * l2NormSq (groundStateMeasure E) (oddY2Obs n α) ∧
      (1 - ((7 / Real.sqrt 3) * β) ^ 2) * l2NormSq (groundStateMeasure E) (oddY2Obs n α) ≤
        l2NormSq (groundStateMeasure E) (oddY2Obs n α) -
          l2NormSq (groundStateMeasure E) (doobMarkovOp E (oddY2Obs n α)) := by
  set ρ : ℝ := (7 / Real.sqrt 3) * β
  have hρ_nonneg : 0 ≤ ρ := by positivity
  have hmem : oddY2SoftVec E n α ∈ centreSector E := oddY2SoftVec_mem_centreSector E n α
  have hcontr_t := transferOpNorm_iterate_strongCoupling_contraction hL hβ hβ_lt E t
    (oddY2SoftVec E n α) hmem
  have hnorm_t : l2Norm μL ((transferOpNorm E)^[t] (oddY2SoftVec E n α)) ≤
      ρ ^ t * l2Norm μL (oddY2SoftVec E n α) := by
    have hsq : l2NormSq μL ((transferOpNorm E)^[t] (oddY2SoftVec E n α)) ≤
        (ρ ^ t * l2Norm μL (oddY2SoftVec E n α)) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm t 2, l2Norm_sq]
      exact hcontr_t
    have hle := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (mul_nonneg (pow_nonneg hρ_nonneg t) (l2Norm_nonneg μL _))] at hle
  have hdecay : |oddY2TimeCov E n α t| ≤
      ρ ^ t * l2NormSq (groundStateMeasure E) (oddY2Obs n α) := by
    rw [oddY2TimeCov_eq_transferOpNorm, l2NormSq_groundState_oddY2Obs_eq]
    calc |l2Inner μL (oddY2SoftVec E n α) ((transferOpNorm E)^[t] (oddY2SoftVec E n α))|
        ≤ l2Norm μL (oddY2SoftVec E n α) *
            l2Norm μL ((transferOpNorm E)^[t] (oddY2SoftVec E n α)) :=
          abs_l2Inner_le μL _ _
      _ ≤ l2Norm μL (oddY2SoftVec E n α) * (ρ ^ t * l2Norm μL (oddY2SoftVec E n α)) :=
          mul_le_mul_of_nonneg_left hnorm_t (l2Norm_nonneg μL _)
      _ = ρ ^ t * (l2Norm μL (oddY2SoftVec E n α)) ^ 2 := by ring
      _ = ρ ^ t * l2NormSq μL (oddY2SoftVec E n α) := by rw [l2Norm_sq]
  have hdrop : (1 - ρ ^ 2) * l2NormSq (groundStateMeasure E) (oddY2Obs n α) ≤
      l2NormSq (groundStateMeasure E) (oddY2Obs n α) -
        l2NormSq (groundStateMeasure E) (doobMarkovOp E (oddY2Obs n α)) := by
    have h1 := transferOpNorm_iterate_strongCoupling_contraction hL hβ hβ_lt E 1
      (oddY2SoftVec E n α) hmem
    simp only [Function.iterate_one, mul_one] at h1
    have hP_norm : l2NormSq (groundStateMeasure E) (doobMarkovOp E (oddY2Obs n α)) =
        l2NormSq μL (transferOpNorm E (oddY2SoftVec E n α)) := by
      rw [← oddY2TimeCov_two, oddY2TimeCov_eq_transferOpNorm]
      change l2Inner μL (oddY2SoftVec E n α)
          (transferOpNorm E (transferOpNorm E (oddY2SoftVec E n α))) = _
      rw [transferOpNorm_selfAdjoint, l2Inner_self_eq_l2NormSq]
    rw [l2NormSq_groundState_oddY2Obs_eq, hP_norm]
    linarith
  exact ⟨hdecay, hdrop⟩

end WilsonLawTimeCovariance

-- ============================================================================
-- Section 4: Quantitative Failure of Fixed-Slice Positivity Witnesses
--            & Stage 9 Interface
-- ============================================================================

section FixedSliceFailureAndStage9

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "μL" => sliceHaar (spatialTorus3D L)

-- ----------------------------------------------------------------------------
-- 4.1 Exact `O(1 / L^3)` Haar Variance Bound at `n = 0`
-- ----------------------------------------------------------------------------

/-- Per-site reflection-odd cross summand at `n = 0`. -/
def oddCross0 (x : Fin L × Fin L × Fin L) (U : Cfg) : ℝ :=
  (1 / 2 : ℝ) * halfRe (lineAt 0 x (linkField U)) * halfRe (lineAt 1 x (linkField U)) *
    (halfRe (lineAt 0 x (linkField U) * lineAt 1 x (linkField U)) -
      halfRe (lineAt 0 x (linkField U) * star (lineAt 1 x (linkField U))))

lemma continuous_oddCross0 (x : Fin L × Fin L × Fin L) : Continuous (oddCross0 (L := L) x) := by
  have h0 : Continuous fun U : Cfg => lineAt 0 x (linkField U) :=
    (continuous_lineAt 0 x).comp continuous_linkField
  have h1 : Continuous fun U : Cfg => lineAt 1 x (linkField U) :=
    (continuous_lineAt 1 x).comp continuous_linkField
  unfold oddCross0
  exact ((continuous_const.mul (continuous_halfRe.comp h0)).mul (continuous_halfRe.comp h1)).mul
    ((continuous_halfRe.comp (h0.mul h1)).sub (continuous_halfRe.comp (h0.mul h1.star)))

lemma abs_oddCross0_le_one (x : Fin L × Fin L × Fin L) (U : Cfg) :
    |oddCross0 x U| ≤ 1 := by
  unfold oddCross0
  have h0 := abs_halfRe_lineAt_linkField_le_one 0 x U
  have h1 := abs_halfRe_lineAt_linkField_le_one 1 x U
  have h01 := abs_halfRe_lineAt_mul_linkField_le_one 0 1 x U
  have h01s : |halfRe (lineAt 0 x (linkField U) * star (lineAt 1 x (linkField U)))| ≤ 1 := by
    rw [lineAt_linkField_eq_su2Val 0 x U, lineAt_linkField_eq_su2Val 1 x U]
    have hstar : star (lineAtSU2 1 x U).val = (lineAtSU2 1 x U)⁻¹.val := rfl
    rw [hstar]
    exact abs_halfRe_su2Mat_le_one (lineAtSU2 0 x U * (lineAtSU2 1 x U)⁻¹)
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hdiff : |halfRe (lineAt 0 x (linkField U) * lineAt 1 x (linkField U)) -
      halfRe (lineAt 0 x (linkField U) * star (lineAt 1 x (linkField U)))| ≤ 2 :=
    (abs_sub _ _).trans (by linarith)
  have hprod : |halfRe (lineAt 0 x (linkField U))| * |halfRe (lineAt 1 x (linkField U))| ≤ 1 := by
    nlinarith [abs_nonneg (halfRe (lineAt 0 x (linkField U))),
      abs_nonneg (halfRe (lineAt 1 x (linkField U)))]
  have hprod_nn : 0 ≤ |halfRe (lineAt 0 x (linkField U))| * |halfRe (lineAt 1 x (linkField U))| :=
    mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hdiff_nn : 0 ≤ |halfRe (lineAt 0 x (linkField U) * lineAt 1 x (linkField U)) -
      halfRe (lineAt 0 x (linkField U) * star (lineAt 1 x (linkField U)))| := abs_nonneg _
  nlinarith

lemma oddY2Obs_zero_eq_avg_oddCross0 (α : ℝ) (U : Cfg) :
    (oddY2Obs (L := L) 0 α) U =
      (1 / (L : ℝ) ^ 3) * ∑ x : Fin L × Fin L × Fin L, oddCross0 x U := by
  have hcl : ∀ V : Cfg, coordY2Obs (zeroModeFull 0 α V) = zeroModeY 0 α V 2 := fun V => by
    have hle := abs_le.mp (abs_zeroModeY_zero_le_one α V 2)
    change max (-1 : ℝ) (min (1 : ℝ) (zeroModeY 0 α V 2)) = zeroModeY 0 α V 2
    rw [min_eq_right hle.2, max_eq_right hle.1]
  change (1 / 2 : ℝ) * (coordY2Obs (zeroModeFull 0 α U) -
      coordY2Obs (zeroModeFull 0 α (refl1Cfg U))) = _
  rw [hcl U, hcl (refl1Cfg U)]
  unfold zeroModeY
  have h21 : ((2 : Fin 3) + 1) = 0 := by decide
  have h22 : ((2 : Fin 3) + 2) = 1 := by decide
  rw [h21, h22]
  have hsum_refl :
      ∑ x : Fin L × Fin L × Fin L, crossVal 0 α 0 1 x (refl1Cfg U) =
        ∑ x : Fin L × Fin L × Fin L,
          halfRe (lineAt 0 x (linkField U)) * halfRe (lineAt 1 x (linkField U)) *
            halfRe (lineAt 0 x (linkField U) * star (lineAt 1 x (linkField U))) := by
    simp_rw [crossVal_zero_refl1Cfg]
    exact Fintype.sum_equiv refl1SiteEquiv _ _ (fun _ => rfl)
  rw [hsum_refl, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_assoc, mul_comm (1 / 2 : ℝ),
    mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold crossVal oddCross0
  change (1 / 2 : ℝ) *
      (halfRe (lineAt 0 x (linkField U)) * halfRe (lineAt 1 x (linkField U)) *
          halfRe (lineAt 0 x (linkField U) * lineAt 1 x (linkField U)) -
        halfRe (lineAt 0 x (linkField U)) * halfRe (lineAt 1 x (linkField U)) *
          halfRe (lineAt 0 x (linkField U) * star (lineAt 1 x (linkField U)))) = _
  ring

/-- Edge involution reversing a single direction-0 line through `x`. -/
private def flipLine0Edge (x : Fin L × Fin L × Fin L) (e : (spatialTorus3D L).Edge) :
    (spatialTorus3D L).Edge :=
  if e.2 = 0 ∧ e.1.2.1 = x.2.1 ∧ e.1.2.2 = x.2.2 then
    ((x.1 + x.1 - e.1.1 - 1, x.2.1, x.2.2), 0)
  else
    e

private lemma flipLine0Edge_involutive (x : Fin L × Fin L × Fin L) :
    Function.Involutive (flipLine0Edge x) := by
  intro ⟨⟨t, u, v⟩, d⟩
  unfold flipLine0Edge
  by_cases h : d = 0 ∧ u = x.2.1 ∧ v = x.2.2
  · rcases h with ⟨rfl, rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    dsimp only
    abel
  · simp [h]

private def flipLine0EdgeEquiv (x : Fin L × Fin L × Fin L) :
    (spatialTorus3D L).Edge ≃ (spatialTorus3D L).Edge where
  toFun := flipLine0Edge x
  invFun := flipLine0Edge x
  left_inv := flipLine0Edge_involutive x
  right_inv := flipLine0Edge_involutive x

/-- Single-line inversion involution along the direction-0 line through `x`. -/
private def flipLine0 (x : Fin L × Fin L × Fin L) (U : Cfg) : Cfg :=
  fun e =>
    if e.2 = 0 ∧ e.1.2.1 = x.2.1 ∧ e.1.2.2 = x.2.2 then
      (U (flipLine0Edge x e))⁻¹
    else
      U e

private lemma measurePreserving_flipLine0 (x : Fin L × Fin L × Fin L) :
    MeasurePreserving (flipLine0 x) μL μL := by
  let permF : Cfg → Cfg := fun U e => U (flipLine0EdgeEquiv x e)
  let invF : (spatialTorus3D L).Edge → SU2Mat → SU2Mat := fun e =>
    if e.2 = 0 ∧ e.1.2.1 = x.2.1 ∧ e.1.2.2 = x.2.2 then Inv.inv else id
  let invCfg : Cfg → Cfg := fun U e => invF e (U e)
  have hcomp : flipLine0 x = invCfg ∘ permF := by
    funext U e
    simp only [flipLine0, invCfg, invF, permF, Function.comp_apply, flipLine0EdgeEquiv, Equiv.coe_fn_mk]
    by_cases h : e.2 = 0 ∧ e.1.2.1 = x.2.1 ∧ e.1.2.2 = x.2.2
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]; simp [flipLine0Edge, h]
  have hperm : MeasurePreserving permF μL μL := by
    have h := MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : (spatialTorus3D L).Edge => su2Haar) (flipLine0EdgeEquiv x)
    have heq : ⇑(MeasurableEquiv.piCongrLeft (fun _ : (spatialTorus3D L).Edge => SU2Mat)
        (flipLine0EdgeEquiv x)) = permF := by
      funext U e
      simp [permF, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, flipLine0EdgeEquiv]
    rwa [heq] at h
  have hinv : MeasurePreserving invCfg μL μL :=
    MeasureTheory.measurePreserving_pi
      (fun _ : (spatialTorus3D L).Edge => su2Haar)
      (fun _ : (spatialTorus3D L).Edge => su2Haar)
      (f := invF)
      (fun e => by
        by_cases h : e.2 = 0 ∧ e.1.2.1 = x.2.1 ∧ e.1.2.2 = x.2.2
        · simpa [invF, h] using R2ZeroModeH2TransverseBandBridge.measurePreserving_inv_su2Haar
        · simpa [invF, h] using MeasurePreserving.id su2Haar)
  rw [hcomp]
  exact hinv.comp hperm

private lemma lineAt_dir0_flipLine0_self (x : Fin L × Fin L × Fin L) (U : Cfg) :
    lineAt 0 x (linkField (flipLine0 x U)) = star (lineAt 0 x (linkField U)) := by
  open Fin.NatCast in
  unfold lineAt lineProdOff
  rw [← list_prod_star_reverse']
  congr 1
  rw [List.map_reverse, List.map_map]
  have hlen : ((List.range L).map fun k =>
        linkField (flipLine0 x U) (lineEdge 0 ((coord x 0).val + k) (transU 0 x) (transV 0 x))).length =
      ((List.range L).map (star ∘ fun k =>
        linkField U (lineEdge 0 ((coord x 0).val + k) (transU 0 x) (transV 0 x)))).reverse.length := by
    simp
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have hiL : i < L := by simpa using hi₁
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_map,
    List.length_range, Function.comp_apply]
  unfold linkField flipLine0 flipLine0Edge lineEdge linePt coord transU transV
  simp only [and_self, ↓reduceIte]
  change star (U ((x.1 + x.1 - ((x.1.val + i : ℕ) : Fin L) - 1, x.2.1, x.2.2), 0)).val =
    star (U ((((x.1.val + (L - 1 - i) : ℕ) : Fin L), x.2.1, x.2.2), 0)).val
  congr 4
  refine Prod.ext ?_ rfl
  have hLsub : (((L - 1 - i : ℕ) : Fin L)) = -((i : ℕ) : Fin L) - 1 := by
    have h1 : (L - 1 - i) + i + 1 = L := by omega
    have hsum : (((L - 1 - i : ℕ) : Fin L)) + ((i : ℕ) : Fin L) + 1 = 0 := by
      have : (((L - 1 - i : ℕ) : Fin L)) + ((i : ℕ) : Fin L) + 1 =
          (((L - 1 - i + i + 1 : ℕ) : Fin L)) := by push_cast; rfl
      rw [this, h1]
      simp
    have h2 := eq_sub_of_add_eq hsum
    have h3 := eq_sub_of_add_eq h2
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h3
  rw [Nat.cast_add, Nat.cast_add, Fin.cast_val_eq_self, hLsub]
  abel

private lemma lineAt_dir1_flipLine0 (x y : Fin L × Fin L × Fin L) (U : Cfg) :
    lineAt 1 y (linkField (flipLine0 x U)) = lineAt 1 y (linkField U) := rfl

private lemma lineAt_dir0_flipLine0_other {x y : Fin L × Fin L × Fin L}
    (hne : (x.2.1, x.2.2) ≠ (y.2.1, y.2.2)) (U : Cfg) :
    lineAt 0 y (linkField (flipLine0 x U)) = lineAt 0 y (linkField U) := by
  unfold lineAt lineProdOff
  congr 1
  refine List.map_congr_left fun k _ => ?_
  unfold linkField flipLine0 lineEdge linePt transU transV
  have hnot : ¬ (y.2.1 = x.2.1 ∧ y.2.2 = x.2.2) := by
    rintro ⟨h1, h2⟩
    exact hne (Prod.ext h1.symm h2.symm)
  simp [hnot]

private lemma oddCross0_flipLine0_self (x : Fin L × Fin L × Fin L) (U : Cfg) :
    oddCross0 x (flipLine0 x U) = -oddCross0 x U := by
  unfold oddCross0
  rw [lineAt_dir0_flipLine0_self, lineAt_dir1_flipLine0, halfRe_star']
  set A := lineAt 0 x (linkField U)
  set B := lineAt 1 x (linkField U)
  have h1 : halfRe (star A * B) = halfRe (A * star B) := by
    rw [← halfRe_star' (star A * B), star_mul, star_star, halfRe_mul_comm]
  have h2 : halfRe (star A * star B) = halfRe (A * B) := by
    rw [← halfRe_star' (star A * star B), star_mul, star_star, star_star, halfRe_mul_comm]
  rw [h1, h2]
  ring

private lemma oddCross0_flipLine0_other {x y : Fin L × Fin L × Fin L}
    (hne : (x.2.1, x.2.2) ≠ (y.2.1, y.2.2)) (U : Cfg) :
    oddCross0 y (flipLine0 x U) = oddCross0 y U := by
  unfold oddCross0
  rw [lineAt_dir0_flipLine0_other hne, lineAt_dir1_flipLine0]

/-- Edge involution reversing a single direction-1 line through `x`. -/
private def flipLine1Edge (x : Fin L × Fin L × Fin L) (e : (spatialTorus3D L).Edge) :
    (spatialTorus3D L).Edge :=
  if e.2 = 1 ∧ e.1.1 = x.1 ∧ e.1.2.2 = x.2.2 then
    ((x.1, x.2.1 + x.2.1 - e.1.2.1 - 1, x.2.2), 1)
  else
    e

private lemma flipLine1Edge_involutive (x : Fin L × Fin L × Fin L) :
    Function.Involutive (flipLine1Edge x) := by
  intro ⟨⟨u, t, v⟩, d⟩
  unfold flipLine1Edge
  by_cases h : d = 1 ∧ u = x.1 ∧ v = x.2.2
  · rcases h with ⟨rfl, rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl
    dsimp only
    abel
  · simp [h]

private def flipLine1EdgeEquiv (x : Fin L × Fin L × Fin L) :
    (spatialTorus3D L).Edge ≃ (spatialTorus3D L).Edge where
  toFun := flipLine1Edge x
  invFun := flipLine1Edge x
  left_inv := flipLine1Edge_involutive x
  right_inv := flipLine1Edge_involutive x

/-- Single-line inversion involution along the direction-1 line through `x`. -/
private def flipLine1 (x : Fin L × Fin L × Fin L) (U : Cfg) : Cfg :=
  fun e =>
    if e.2 = 1 ∧ e.1.1 = x.1 ∧ e.1.2.2 = x.2.2 then
      (U (flipLine1Edge x e))⁻¹
    else
      U e

private lemma measurePreserving_flipLine1 (x : Fin L × Fin L × Fin L) :
    MeasurePreserving (flipLine1 x) μL μL := by
  let permF : Cfg → Cfg := fun U e => U (flipLine1EdgeEquiv x e)
  let invF : (spatialTorus3D L).Edge → SU2Mat → SU2Mat := fun e =>
    if e.2 = 1 ∧ e.1.1 = x.1 ∧ e.1.2.2 = x.2.2 then Inv.inv else id
  let invCfg : Cfg → Cfg := fun U e => invF e (U e)
  have hcomp : flipLine1 x = invCfg ∘ permF := by
    funext U e
    simp only [flipLine1, invCfg, invF, permF, Function.comp_apply, flipLine1EdgeEquiv, Equiv.coe_fn_mk]
    by_cases h : e.2 = 1 ∧ e.1.1 = x.1 ∧ e.1.2.2 = x.2.2
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]; simp [flipLine1Edge, h]
  have hperm : MeasurePreserving permF μL μL := by
    have h := MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : (spatialTorus3D L).Edge => su2Haar) (flipLine1EdgeEquiv x)
    have heq : ⇑(MeasurableEquiv.piCongrLeft (fun _ : (spatialTorus3D L).Edge => SU2Mat)
        (flipLine1EdgeEquiv x)) = permF := by
      funext U e
      simp [permF, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, flipLine1EdgeEquiv]
    rwa [heq] at h
  have hinv : MeasurePreserving invCfg μL μL :=
    MeasureTheory.measurePreserving_pi
      (fun _ : (spatialTorus3D L).Edge => su2Haar)
      (fun _ : (spatialTorus3D L).Edge => su2Haar)
      (f := invF)
      (fun e => by
        by_cases h : e.2 = 1 ∧ e.1.1 = x.1 ∧ e.1.2.2 = x.2.2
        · simpa [invF, h] using R2ZeroModeH2TransverseBandBridge.measurePreserving_inv_su2Haar
        · simpa [invF, h] using MeasurePreserving.id su2Haar)
  rw [hcomp]
  exact hinv.comp hperm

private lemma lineAt_dir1_flipLine1_self (x : Fin L × Fin L × Fin L) (U : Cfg) :
    lineAt 1 x (linkField (flipLine1 x U)) = star (lineAt 1 x (linkField U)) := by
  open Fin.NatCast in
  unfold lineAt lineProdOff
  rw [← list_prod_star_reverse']
  congr 1
  rw [List.map_reverse, List.map_map]
  have hlen : ((List.range L).map fun k =>
        linkField (flipLine1 x U) (lineEdge 1 ((coord x 1).val + k) (transU 1 x) (transV 1 x))).length =
      ((List.range L).map (star ∘ fun k =>
        linkField U (lineEdge 1 ((coord x 1).val + k) (transU 1 x) (transV 1 x)))).reverse.length := by
    simp
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have hiL : i < L := by simpa using hi₁
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_map,
    List.length_range, Function.comp_apply]
  unfold linkField flipLine1 flipLine1Edge lineEdge linePt coord transU transV
  simp only [and_self, ↓reduceIte]
  change star (U ((x.1, x.2.1 + x.2.1 - ((x.2.1.val + i : ℕ) : Fin L) - 1, x.2.2), 1)).val =
    star (U ((x.1, (((x.2.1.val + (L - 1 - i) : ℕ) : Fin L)), x.2.2), 1)).val
  congr 4
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  have hLsub : (((L - 1 - i : ℕ) : Fin L)) = -((i : ℕ) : Fin L) - 1 := by
    have h1 : (L - 1 - i) + i + 1 = L := by omega
    have hsum : (((L - 1 - i : ℕ) : Fin L)) + ((i : ℕ) : Fin L) + 1 = 0 := by
      have : (((L - 1 - i : ℕ) : Fin L)) + ((i : ℕ) : Fin L) + 1 =
          (((L - 1 - i + i + 1 : ℕ) : Fin L)) := by push_cast; rfl
      rw [this, h1]
      simp
    have h2 := eq_sub_of_add_eq hsum
    have h3 := eq_sub_of_add_eq h2
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h3
  rw [Nat.cast_add, Nat.cast_add, Fin.cast_val_eq_self, hLsub]
  abel

private lemma lineAt_dir0_flipLine1 (x y : Fin L × Fin L × Fin L) (U : Cfg) :
    lineAt 0 y (linkField (flipLine1 x U)) = lineAt 0 y (linkField U) := rfl

private lemma lineAt_dir1_flipLine1_other {x y : Fin L × Fin L × Fin L}
    (hne : (x.1, x.2.2) ≠ (y.1, y.2.2)) (U : Cfg) :
    lineAt 1 y (linkField (flipLine1 x U)) = lineAt 1 y (linkField U) := by
  unfold lineAt lineProdOff
  congr 1
  refine List.map_congr_left fun k _ => ?_
  unfold linkField flipLine1 lineEdge linePt transU transV
  have hnot : ¬ (y.1 = x.1 ∧ y.2.2 = x.2.2) := by
    rintro ⟨h1, h2⟩
    exact hne (Prod.ext h1.symm h2.symm)
  simp [hnot]

private lemma oddCross0_flipLine1_self (x : Fin L × Fin L × Fin L) (U : Cfg) :
    oddCross0 x (flipLine1 x U) = -oddCross0 x U := by
  unfold oddCross0
  rw [lineAt_dir0_flipLine1, lineAt_dir1_flipLine1_self, halfRe_star', star_star]
  ring

private lemma oddCross0_flipLine1_other {x y : Fin L × Fin L × Fin L}
    (hne : (x.1, x.2.2) ≠ (y.1, y.2.2)) (U : Cfg) :
    oddCross0 y (flipLine1 x U) = oddCross0 y U := by
  unfold oddCross0
  rw [lineAt_dir0_flipLine1, lineAt_dir1_flipLine1_other hne]

private lemma integrable_oddCross0_mul (x y : Fin L × Fin L × Fin L) :
    Integrable (fun U : Cfg => oddCross0 x U * oddCross0 y U) μL := by
  refine Integrable.of_bound
    (((continuous_oddCross0 x).mul (continuous_oddCross0 y)).measurable.aestronglyMeasurable)
    1 (Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hx := abs_oddCross0_le_one x U
  have hy := abs_oddCross0_le_one y U
  nlinarith [abs_nonneg (oddCross0 x U), abs_nonneg (oddCross0 y U)]

/-- Exact Haar orthogonality of distinct sites for `oddCross0`:
    for `x ≠ y`, `∫ U, oddCross0 x U * oddCross0 y U ∂μL = 0`. -/
theorem haar_integral_oddCross0_mul_eq_zero {x y : Fin L × Fin L × Fin L} (hxy : x ≠ y) :
    ∫ U, oddCross0 x U * oddCross0 y U ∂μL = 0 := by
  have hint := integrable_oddCross0_mul x y
  by_cases h12 : (x.2.1, x.2.2) ≠ (y.2.1, y.2.2)
  · have hmp := measurePreserving_flipLine0 x
    have hmap := integral_map (μ := μL) (f := fun U => oddCross0 x U * oddCross0 y U)
      hmp.measurable.aemeasurable (by simpa [hmp.map_eq] using hint.aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    have hneg : (fun U => oddCross0 x (flipLine0 x U) * oddCross0 y (flipLine0 x U)) =
        fun U => -(oddCross0 x U * oddCross0 y U) := by
      funext U
      rw [oddCross0_flipLine0_self, oddCross0_flipLine0_other h12]
      ring
    rw [hneg, integral_neg] at hmap
    linarith
  · push Not at h12
    have h02 : (x.1, x.2.2) ≠ (y.1, y.2.2) := by
      intro heq
      apply hxy
      rcases x with ⟨x0, x1, x2⟩
      rcases y with ⟨y0, y1, y2⟩
      have h0 : x0 = y0 := congrArg Prod.fst heq
      have h1 : x1 = y1 := congrArg Prod.fst h12
      have h2 : x2 = y2 := congrArg Prod.snd h12
      subst h0; subst h1; subst h2; rfl
    have hmp := measurePreserving_flipLine1 x
    have hmap := integral_map (μ := μL) (f := fun U => oddCross0 x U * oddCross0 y U)
      hmp.measurable.aemeasurable (by simpa [hmp.map_eq] using hint.aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    have hneg : (fun U => oddCross0 x (flipLine1 x U) * oddCross0 y (flipLine1 x U)) =
        fun U => -(oddCross0 x U * oddCross0 y U) := by
      funext U
      rw [oddCross0_flipLine1_self, oddCross0_flipLine1_other h02]
      ring
    rw [hneg, integral_neg] at hmap
    linarith

/-- **Exact `O(1 / L^3)` Haar Variance Bound for `oddY2Obs 0 α`:**
    At `n = 0`, for every `L ≥ 1` and `α : ℝ`,
    `∫ U, ((oddY2Obs 0 α) U) ^ 2 ∂(sliceHaar (spatialTorus3D L)) ≤ 1 / (L : ℝ) ^ 3`. -/
theorem haar_var_oddY2_zero_le_inv_cube (α : ℝ) :
    ∫ U, ((oddY2Obs (L := L) 0 α) U) ^ 2 ∂μL ≤ 1 / (L : ℝ) ^ 3 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) 3
  have hexp : (fun U : Cfg => ((oddY2Obs (L := L) 0 α) U) ^ 2) =
      fun U => (1 / (L : ℝ) ^ 3) ^ 2 *
        ∑ x : Fin L × Fin L × Fin L, ∑ y : Fin L × Fin L × Fin L,
          oddCross0 x U * oddCross0 y U := by
    funext U
    rw [oddY2Obs_zero_eq_avg_oddCross0, mul_pow]
    congr 1
    rw [sq, Finset.sum_mul_sum]
  rw [hexp, integral_const_mul, integral_finsetSum]
  · have hinner : ∀ x : Fin L × Fin L × Fin L,
        ∫ U, (∑ y : Fin L × Fin L × Fin L, oddCross0 x U * oddCross0 y U) ∂μL =
          ∫ U, oddCross0 x U * oddCross0 x U ∂μL := by
      intro x
      rw [integral_finsetSum _ (fun y _ => integrable_oddCross0_mul x y)]
      rw [Finset.sum_eq_single x]
      · intro y _ hyx
        exact haar_integral_oddCross0_mul_eq_zero hyx.symm
      · intro hx; exact absurd (Finset.mem_univ x) hx
    simp_rw [hinner]
    have hdiag : ∀ x : Fin L × Fin L × Fin L,
        ∫ U, oddCross0 x U * oddCross0 x U ∂μL ≤ 1 := by
      intro x
      calc ∫ U, oddCross0 x U * oddCross0 x U ∂μL
          ≤ ∫ _U, (1 : ℝ) ∂μL := by
            refine integral_mono (integrable_oddCross0_mul x x) (integrable_const _) fun U => ?_
            have hx := abs_oddCross0_le_one x U
            have hsq : (oddCross0 x U) ^ 2 ≤ 1 := by
              rw [← sq_abs]; nlinarith [abs_nonneg (oddCross0 x U)]
            linarith [sq (oddCross0 x U)]
        _ = 1 := by simp [integral_const, probReal_univ]
    have hsum_le : (∑ x : Fin L × Fin L × Fin L, ∫ U, oddCross0 x U * oddCross0 x U ∂μL) ≤
        (L : ℝ) ^ 3 := by
      calc ∑ x : Fin L × Fin L × Fin L, ∫ U, oddCross0 x U * oddCross0 x U ∂μL
          ≤ ∑ _x : Fin L × Fin L × Fin L, (1 : ℝ) := Finset.sum_le_sum fun x _ => hdiag x
        _ = (L : ℝ) ^ 3 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
            push_cast; ring
    calc (1 / (L : ℝ) ^ 3) ^ 2 *
            ∑ x : Fin L × Fin L × Fin L, ∫ U, oddCross0 x U * oddCross0 x U ∂μL
        ≤ (1 / (L : ℝ) ^ 3) ^ 2 * (L : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = 1 / (L : ℝ) ^ 3 := by field_simp [hL_pos.ne']
  · intro x _
    exact integrable_finsetSum _ fun y _ => integrable_oddCross0_mul x y

-- ----------------------------------------------------------------------------
-- 4.2 Explicit Wilson-to-Haar `L²` Density-Ratio Sandwich (`exp(±24 |β| L^3)`)
-- ----------------------------------------------------------------------------

private lemma card_plaq_add_edge_torus :
    (Fintype.card (spatialTorus3D L).Plaq : ℝ) + (Fintype.card (spatialTorus3D L).Edge : ℝ) =
      6 * (L : ℝ) ^ 3 := by
  have hp : Fintype.card (spatialTorus3D L).Plaq = 3 * L ^ 3 := by
    change Fintype.card ((Fin L × Fin L × Fin L) × Fin 3) = 3 * L ^ 3
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  have he : Fintype.card (spatialTorus3D L).Edge = 3 * L ^ 3 := by
    change Fintype.card ((Fin L × Fin L × Fin L) × Fin 3) = 3 * L ^ 3
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hp, he]
  push_cast
  ring

/-- Pointwise two-sided bound on the ground-state density `(E.ψ0 U)^2` from
    `wilsonTransferKernel_bounds_abs` and `E.norm_sq_eq_one`:
    `exp(-24 |β| L^3) ≤ (E.ψ0 U)^2 ≤ exp(24 |β| L^3)`. -/
theorem psi0_sq_density_sandwich (E : PrincipalEigenpair (spatialTorus3D L) β) (U : Cfg) :
    Real.exp (-24 * |β| * (L : ℝ) ^ 3) ≤ (E.ψ0 U) ^ 2 ∧
      (E.ψ0 U) ^ 2 ≤ Real.exp (24 * |β| * (L : ℝ) ^ 3) := by
  let S := spatialTorus3D L
  set cmin := kernelCMin S |β|
  set cmax := kernelCMax S |β|
  have hcmin : 0 < cmin := kernelCMin_pos S |β|
  have hcmax : 0 < cmax := kernelCMax_pos S |β|
  set I1 : ℝ := ∫ W, E.ψ0 W ∂μL
  have hI1_pos : 0 < I1 := by
    have hle : E.m_ψ ≤ I1 := by
      calc E.m_ψ = ∫ _W, E.m_ψ ∂μL := by rw [integral_const, probReal_univ, one_smul]
        _ ≤ I1 := integral_mono (integrable_const _) (E.ψ0.integrable μL) E.ψ0_lower
    exact lt_of_lt_of_le E.m_ψ_pos hle
  have heig_upper : ∀ X, E.r0 * E.ψ0 X ≤ cmax * I1 := by
    intro X
    have heq : E.r0 * E.ψ0 X = ∫ W, wilsonTransferKernel S β X W * E.ψ0 W ∂μL :=
      (congrArg (fun h : BoundedMeasurableObs Cfg => h X) E.eigen).symm
    rw [heq, ← integral_const_mul]
    exact integral_mono (kernelOp_integrable_right μL (wilsonTransferKernelBM S β) E.ψ0 X)
      ((E.ψ0.integrable μL).const_mul cmax)
      fun W => mul_le_mul_of_nonneg_right (wilsonTransferKernel_bounds_abs S β X W).2 (E.ψ0_pos W).le
  have heig_lower : ∀ X, cmin * I1 ≤ E.r0 * E.ψ0 X := by
    intro X
    have heq : E.r0 * E.ψ0 X = ∫ W, wilsonTransferKernel S β X W * E.ψ0 W ∂μL :=
      (congrArg (fun h : BoundedMeasurableObs Cfg => h X) E.eigen).symm
    rw [heq, ← integral_const_mul]
    exact integral_mono ((E.ψ0.integrable μL).const_mul cmin)
      (kernelOp_integrable_right μL (wilsonTransferKernelBM S β) E.ψ0 X)
      fun W => mul_le_mul_of_nonneg_right (wilsonTransferKernel_bounds_abs S β X W).1 (E.ψ0_pos W).le
  have hratio_pt : ∀ V, (cmin / cmax) * E.ψ0 V ≤ E.ψ0 U ∧ E.ψ0 U ≤ (cmax / cmin) * E.ψ0 V := by
    intro V
    have h1 := heig_lower U
    have h2 := heig_upper V
    have h3 := heig_upper U
    have h4 := heig_lower V
    constructor
    · have hmul : cmin * (E.r0 * E.ψ0 V) ≤ cmax * (E.r0 * E.ψ0 U) := by
        calc cmin * (E.r0 * E.ψ0 V) ≤ cmin * (cmax * I1) := mul_le_mul_of_nonneg_left h2 hcmin.le
          _ = cmax * (cmin * I1) := by ring
          _ ≤ cmax * (E.r0 * E.ψ0 U) := mul_le_mul_of_nonneg_left h1 hcmax.le
      have hmul' : cmin * E.ψ0 V ≤ cmax * E.ψ0 U := by
        have : E.r0 * (cmin * E.ψ0 V) ≤ E.r0 * (cmax * E.ψ0 U) := by linarith
        exact le_of_mul_le_mul_left this E.r0_pos
      rw [div_mul_eq_mul_div, div_le_iff₀ hcmax]
      linarith
    · have hmul : cmin * (E.r0 * E.ψ0 U) ≤ cmax * (E.r0 * E.ψ0 V) := by
        calc cmin * (E.r0 * E.ψ0 U) ≤ cmin * (cmax * I1) := mul_le_mul_of_nonneg_left h3 hcmin.le
          _ = cmax * (cmin * I1) := by ring
          _ ≤ cmax * (E.r0 * E.ψ0 V) := mul_le_mul_of_nonneg_left h4 hcmax.le
      have hmul' : cmin * E.ψ0 U ≤ cmax * E.ψ0 V := by
        have : E.r0 * (cmin * E.ψ0 U) ≤ E.r0 * (cmax * E.ψ0 V) := by linarith
        exact le_of_mul_le_mul_left this E.r0_pos
      rw [div_mul_eq_mul_div, le_div_iff₀ hcmin]
      linarith
  have hsq_lo : (cmin / cmax) ^ 2 ≤ (E.ψ0 U) ^ 2 := by
    have hpt : ∀ V, (cmin / cmax) ^ 2 * (E.ψ0 V) ^ 2 ≤ (E.ψ0 U) ^ 2 := fun V => by
      have h := (hratio_pt V).1
      have hsq := pow_le_pow_left₀ (mul_nonneg (div_nonneg hcmin.le hcmax.le) (E.ψ0_pos V).le) h 2
      rwa [mul_pow] at hsq
    calc (cmin / cmax) ^ 2 = (cmin / cmax) ^ 2 * 1 := (mul_one _).symm
      _ = (cmin / cmax) ^ 2 * ∫ V, (E.ψ0 V) ^ 2 ∂μL := by rw [← E.norm_sq_eq_one]; rfl
      _ = ∫ V, (cmin / cmax) ^ 2 * (E.ψ0 V) ^ 2 ∂μL := (integral_const_mul _ _).symm
      _ ≤ ∫ _V, (E.ψ0 U) ^ 2 ∂μL :=
          integral_mono (((E.ψ0.pow 2).integrable μL).const_mul _) (integrable_const _) hpt
      _ = (E.ψ0 U) ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  have hsq_hi : (E.ψ0 U) ^ 2 ≤ (cmax / cmin) ^ 2 := by
    have hpt : ∀ V, (E.ψ0 U) ^ 2 ≤ (cmax / cmin) ^ 2 * (E.ψ0 V) ^ 2 := fun V => by
      have h := (hratio_pt V).2
      have hsq := pow_le_pow_left₀ (E.ψ0_pos U).le h 2
      rwa [mul_pow] at hsq
    calc (E.ψ0 U) ^ 2 = ∫ _V, (E.ψ0 U) ^ 2 ∂μL := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ V, (cmax / cmin) ^ 2 * (E.ψ0 V) ^ 2 ∂μL :=
          integral_mono (integrable_const _) (((E.ψ0.pow 2).integrable μL).const_mul _) hpt
      _ = (cmax / cmin) ^ 2 * ∫ V, (E.ψ0 V) ^ 2 ∂μL := integral_const_mul _ _
      _ = (cmax / cmin) ^ 2 := by rw [show (∫ V, (E.ψ0 V) ^ 2 ∂μL) = 1 from E.norm_sq_eq_one, mul_one]
  have hexp_lo : (cmin / cmax) ^ 2 = Real.exp (-24 * |β| * (L : ℝ) ^ 3) := by
    change (kernelCMin (spatialTorus3D L) |β| / kernelCMax (spatialTorus3D L) |β|) ^ 2 = _
    unfold kernelCMin kernelCMax
    rw [card_plaq_add_edge_torus, ← Real.exp_sub, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hexp_hi : (cmax / cmin) ^ 2 = Real.exp (24 * |β| * (L : ℝ) ^ 3) := by
    change (kernelCMax (spatialTorus3D L) |β| / kernelCMin (spatialTorus3D L) |β|) ^ 2 = _
    unfold kernelCMin kernelCMax
    rw [card_plaq_add_edge_torus, ← Real.exp_sub, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hexp_lo] at hsq_lo
  rw [hexp_hi] at hsq_hi
  exact ⟨hsq_lo, hsq_hi⟩

/-- **Explicit Volume-Exponential Wilson-to-Haar `L²` Sandwich:**
    For every `L ≥ 1`, `β : ℝ`, `E : PrincipalEigenpair (spatialTorus3D L) β`, and every
    `f : BoundedMeasurableObs Cfg`:
    `exp(-24 |β| L^3) * ∫ f² dμL ≤ l2NormSq (groundStateMeasure E) f ≤ exp(24 |β| L^3) * ∫ f² dμL`. -/
theorem groundStateMeasure_density_ratio_sandwich
    (E : PrincipalEigenpair (spatialTorus3D L) β) (f : BoundedMeasurableObs Cfg) :
    Real.exp (-24 * |β| * (L : ℝ) ^ 3) * (∫ U, (f U) ^ 2 ∂μL) ≤
        l2NormSq (groundStateMeasure E) f ∧
      l2NormSq (groundStateMeasure E) f ≤
        Real.exp (24 * |β| * (L : ℝ) ^ 3) * (∫ U, (f U) ^ 2 ∂μL) := by
  have hrewrite : l2NormSq (groundStateMeasure E) f = ∫ U, (E.ψ0 U) ^ 2 * (f U) ^ 2 ∂μL := by
    rw [← l2Inner_self_eq_l2NormSq, ← doobUnitary_inner E f f, l2Inner_self_eq_l2NormSq]
    unfold l2NormSq
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    change (E.ψ0 U * f U) ^ 2 = (E.ψ0 U) ^ 2 * (f U) ^ 2
    ring
  rw [hrewrite]
  have hf2 : Integrable (fun U => (f U) ^ 2) μL := (f.pow 2).integrable μL
  have hwf2 : Integrable (fun U => (E.ψ0 U) ^ 2 * (f U) ^ 2) μL := by
    have heq : (fun U => (E.ψ0 U) ^ 2 * (f U) ^ 2) = fun U => ((E.ψ0 * f).pow 2) U := by
      funext U; change (E.ψ0 U) ^ 2 * (f U) ^ 2 = (E.ψ0 U * f U) ^ 2; ring
    rw [heq]; exact ((E.ψ0 * f).pow 2).integrable μL
  constructor
  · rw [← integral_const_mul]
    exact integral_mono (hf2.const_mul _) hwf2 fun U =>
      mul_le_mul_of_nonneg_right (psi0_sq_density_sandwich E U).1 (sq_nonneg _)
  · rw [← integral_const_mul]
    exact integral_mono hwf2 (hf2.const_mul _) fun U =>
      mul_le_mul_of_nonneg_right (psi0_sq_density_sandwich E U).2 (sq_nonneg _)

/-- Corollary: Wilson-law variance upper bound for `oddY2Obs 0 α` via Haar `O(1/L^3)` decay
    and the `exp(24 |β| L^3)` sandwich (demonstrating why naive Haar-to-Wilson transfers lose
    `exp(±24 |β| L^3)`). -/
theorem oddY2Obs_zero_wilson_var_le_exp_div_cube
    (E : PrincipalEigenpair (spatialTorus3D L) β) (α : ℝ) :
    l2NormSq (groundStateMeasure E) (oddY2Obs 0 α) ≤
      Real.exp (24 * |β| * (L : ℝ) ^ 3) / (L : ℝ) ^ 3 := by
  have hsand := (groundStateMeasure_density_ratio_sandwich E (oddY2Obs 0 α)).2
  have hhaar := haar_var_oddY2_zero_le_inv_cube (L := L) α
  calc l2NormSq (groundStateMeasure E) (oddY2Obs 0 α)
      ≤ Real.exp (24 * |β| * (L : ℝ) ^ 3) * (∫ U, ((oddY2Obs 0 α) U) ^ 2 ∂μL) := hsand
    _ ≤ Real.exp (24 * |β| * (L : ℝ) ^ 3) * (1 / (L : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hhaar (Real.exp_pos _).le
    _ = Real.exp (24 * |β| * (L : ℝ) ^ 3) / (L : ℝ) ^ 3 := by ring

-- ----------------------------------------------------------------------------
-- 4.3 Fixed-Slice Variance Positivity Cannot Certify Any Positive Ratio Bound
-- ----------------------------------------------------------------------------

/-- Convex-combination reversible `groundStateMeasure E`-stationary Markov operator
    `P_ε f = (1 - ε) • f + ε • (E_π[f] • 1)` on the exact same ground-state measure `π`. -/
def lazyMixOp (E : PrincipalEigenpair (spatialTorus3D L) β) (ε : ℝ)
    (f : BoundedMeasurableObs Cfg) : BoundedMeasurableObs Cfg :=
  (1 - ε) • f + ε • (doobMean E f • (1 : BoundedMeasurableObs Cfg))

lemma lazyMixOp_one (E : PrincipalEigenpair (spatialTorus3D L) β) (ε : ℝ) :
    lazyMixOp E ε (1 : BoundedMeasurableObs Cfg) = 1 := by
  have hm : doobMean E (1 : BoundedMeasurableObs Cfg) = 1 := by
    unfold doobMean
    change ∫ _U, (1 : ℝ) ∂(groundStateMeasure E) = 1
    simp [integral_const, probReal_univ]
  ext U
  change (1 - ε) * 1 + ε * (doobMean E 1 * 1) = 1
  rw [hm]; ring

lemma lazyMixOp_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {f : BoundedMeasurableObs Cfg} (hf : ∀ U, 0 ≤ f U) (U : Cfg) :
    0 ≤ lazyMixOp E ε f U := by
  have hm : 0 ≤ doobMean E f := integral_nonneg hf
  change 0 ≤ (1 - ε) * f U + ε * (doobMean E f * 1)
  nlinarith [hf U]

lemma integral_lazyMixOp (E : PrincipalEigenpair (spatialTorus3D L) β) (ε : ℝ)
    (f : BoundedMeasurableObs Cfg) :
    ∫ U, lazyMixOp E ε f U ∂(groundStateMeasure E) =
      ∫ U, f U ∂(groundStateMeasure E) := by
  have hfun : (fun U => lazyMixOp E ε f U) =
      fun U => (1 - ε) * f U + ε * doobMean E f := by
    funext U
    change (1 - ε) * f U + ε * (doobMean E f * 1) = _
    ring
  rw [hfun, integral_add ((f.integrable _).const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  change (1 - ε) * doobMean E f + ε * doobMean E f = doobMean E f
  ring

lemma lazyMixOp_selfAdjoint (E : PrincipalEigenpair (spatialTorus3D L) β) (ε : ℝ)
    (f g : BoundedMeasurableObs Cfg) :
    l2Inner (groundStateMeasure E) (lazyMixOp E ε f) g =
      l2Inner (groundStateMeasure E) f (lazyMixOp E ε g) := by
  unfold l2Inner
  have hL : (fun U => lazyMixOp E ε f U * g U) =
      fun U => (1 - ε) * (f U * g U) + (ε * doobMean E f) * g U := by
    funext U
    change ((1 - ε) * f U + ε * (doobMean E f * 1)) * g U = _
    ring
  have hR : (fun U => f U * lazyMixOp E ε g U) =
      fun U => (1 - ε) * (f U * g U) + (ε * doobMean E g) * f U := by
    funext U
    change f U * ((1 - ε) * g U + ε * (doobMean E g * 1)) = _
    ring
  have hfg : Integrable (fun U : Cfg => (1 - ε) * (f U * g U)) (groundStateMeasure E) :=
    ((f * g).integrable _).const_mul (1 - ε)
  have hg' : Integrable (fun U : Cfg => (ε * doobMean E f) * g U) (groundStateMeasure E) :=
    (g.integrable _).const_mul (ε * doobMean E f)
  have hf' : Integrable (fun U : Cfg => (ε * doobMean E g) * f U) (groundStateMeasure E) :=
    (f.integrable _).const_mul (ε * doobMean E g)
  rw [hL, hR, integral_add hfg hg', integral_add hfg hf',
    integral_const_mul, integral_const_mul, integral_const_mul]
  change (1 - ε) * (∫ U, f U * g U ∂(groundStateMeasure E)) + ε * doobMean E f * doobMean E g =
    (1 - ε) * (∫ U, f U * g U ∂(groundStateMeasure E)) + ε * doobMean E g * doobMean E f
  ring

/-- **Quantitative Failure of Fixed-Slice Positivity Witnesses:**
    On the exact same ground-state measure `π = groundStateMeasure E` and any mean-zero observable
    `φ` with `Var_π(φ) = v₀ > 0` (in particular `φ = oddY2Obs n α`), for any target ratio `γ > 0`
    and any `ε ∈ [0, 1]` with `1 - (1 - ε)^2 < γ`, the reversible `π`-stationary Markov operator
    `P_ε = lazyMixOp E ε` preserves `Var_π(φ) = v₀` identically while achieving
    `(Var_π(φ) - Var_π(P_ε φ)) / Var_π(φ) = 1 - (1 - ε)^2 < γ`.
    Hence fixed-slice variance positivity alone cannot certify ANY positive continuum ratio lower
    bound without dynamical control. Here `P_ε` is a stationary comparison operator on the same
    measure. The estimate for the actual weak-coupling Wilson transfer remains open. -/
theorem fixedSlice_variance_cannot_certify_ratio
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (φ : BoundedMeasurableObs Cfg)
    (hmean : doobMean E φ = 0)
    {v₀ γ ε : ℝ} (hv₀ : doobVar E φ = v₀) (hv₀_pos : 0 < v₀)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hγ : 1 - (1 - ε) ^ 2 < γ) :
    lazyMixOp E ε 1 = 1 ∧
      (∀ f : BoundedMeasurableObs Cfg, (∀ U, 0 ≤ f U) → ∀ U, 0 ≤ lazyMixOp E ε f U) ∧
      (∀ f : BoundedMeasurableObs Cfg,
        ∫ U, lazyMixOp E ε f U ∂(groundStateMeasure E) = ∫ U, f U ∂(groundStateMeasure E)) ∧
      (∀ f g : BoundedMeasurableObs Cfg,
        l2Inner (groundStateMeasure E) (lazyMixOp E ε f) g =
          l2Inner (groundStateMeasure E) f (lazyMixOp E ε g)) ∧
      doobVar E φ = v₀ ∧
      (doobVar E φ - doobVar E (lazyMixOp E ε φ)) / doobVar E φ = 1 - (1 - ε) ^ 2 ∧
      (doobVar E φ - doobVar E (lazyMixOp E ε φ)) / doobVar E φ < γ := by
  have hPφ : lazyMixOp E ε φ = (1 - ε) • φ := by
    ext U
    change (1 - ε) * φ U + ε * (doobMean E φ * 1) = (1 - ε) * φ U
    rw [hmean]; ring
  have hvar_Pφ : doobVar E (lazyMixOp E ε φ) = (1 - ε) ^ 2 * doobVar E φ := by
    have hmP : doobMean E (lazyMixOp E ε φ) = 0 := by
      unfold doobMean; rw [integral_lazyMixOp, show (∫ U, φ U ∂(groundStateMeasure E)) = 0 from hmean]
    unfold doobVar
    rw [hmP, hmean, hPφ]
    have hfun : (fun U => (((1 - ε) • φ) U - 0) ^ 2) = fun U => (1 - ε) ^ 2 * (φ U - 0) ^ 2 := by
      funext U; change ((1 - ε) * φ U - 0) ^ 2 = (1 - ε) ^ 2 * (φ U - 0) ^ 2; ring
    rw [hfun, integral_const_mul]
  have hratio : (doobVar E φ - doobVar E (lazyMixOp E ε φ)) / doobVar E φ = 1 - (1 - ε) ^ 2 := by
    rw [hvar_Pφ, hv₀]
    field_simp [hv₀_pos.ne']
  exact ⟨lazyMixOp_one E ε,
    fun _ hf U => lazyMixOp_nonneg E hε0 hε1 hf U,
    fun f => integral_lazyMixOp E ε f,
    fun f g => lazyMixOp_selfAdjoint E ε f g,
    hv₀, hratio, hratio.symm ▸ hγ⟩

/-- Direct instantiation of `fixedSlice_variance_cannot_certify_ratio` on `oddY2Obs n α`:
    for every `γ > 0`, there exists `ε ∈ (0, 1]` such that `lazyMixOp E ε` is a reversible
    `groundStateMeasure E`-stationary Markov operator with the exact same variance
    `doobVar E (oddY2Obs n α) > 0` yet one-step Dirichlet ratio `< γ`. -/
theorem oddY2Obs_fixedSlice_variance_cannot_certify_ratio
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ)
    {γ : ℝ} (hγ_pos : 0 < γ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      (doobVar E (oddY2Obs n α) - doobVar E (lazyMixOp E ε (oddY2Obs n α))) /
        doobVar E (oddY2Obs n α) < γ := by
  set ε : ℝ := min (1 / 2) (γ / 4)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_q : ε ≤ γ / 4 := min_le_right _ _
  have hlt : 1 - (1 - ε) ^ 2 < γ := by nlinarith
  have hvar_pos : 0 < doobVar E (oddY2Obs n α) := by
    rw [doobVar_oddY2Obs_eq_l2NormSq]
    exact oddY2Obs_var_pos E n α
  have h := fixedSlice_variance_cannot_certify_ratio E (oddY2Obs n α)
    (integral_oddY2Obs_eq_zero E n α) rfl hvar_pos hε_pos.le (by linarith) hlt
  exact ⟨ε, hε_pos, by linarith, h.2.2.2.2.2.2⟩

end FixedSliceFailureAndStage9

end

-- ============================================================================
-- Axiom Audit
-- ============================================================================

#print axioms su2Mat_add_star
#print axioms halfRe_mul_add_mul_star
#print axioms lineAt_refl1Field_dir0
#print axioms lineAt_refl1Field_dir1
#print axioms zeroModeY_zero_add_refl1Cfg
#print axioms not_refl1Odd_coordY2Obs
#print axioms abs_zeroModeY_zero_le_one
#print axioms zeroModeY_zero_sub_Z0Z1_cov_identity
#print axioms zeroModeY_zero_sub_Z0Z1_refl1Odd_of_L_eq_one
#print axioms refl1Obs_oddY2Obs
#print axioms abs_oddY2Obs_le_one
#print axioms integral_oddY2Obs_eq_zero
#print axioms oddY2SoftVec_mem_hardSpaceZ
#print axioms oddY2SoftVec_mem_centreSector
#print axioms oddY2Obs_mem_centreSector
#print axioms oddY2Obs_mem_hardSpaceZ
#print axioms oddY2Obs_orientPlus
#print axioms oddY2Obs_orientMinus
#print axioms oddY2Obs_var_pos
#print axioms oddY2TimeCov_eq_transferOpNorm
#print axioms oddY2TimeCov_zero
#print axioms oddY2TimeCov_two
#print axioms oddY2_oneStep_dirichlet_eq_cov_drop
#print axioms oddY2TimeCov_beta_zero
#print axioms oddY2TimeCov_strongCoupling_exp_decay
#print axioms haar_integral_oddCross0_mul_eq_zero
#print axioms haar_var_oddY2_zero_le_inv_cube
#print axioms psi0_sq_density_sandwich
#print axioms groundStateMeasure_density_ratio_sandwich
#print axioms oddY2Obs_zero_wilson_var_le_exp_div_cube
#print axioms fixedSlice_variance_cannot_certify_ratio
#print axioms oddY2Obs_fixedSlice_variance_cannot_certify_ratio

end MathIR.YM.R2ZeroModeH2OddWitnessVarianceBridge
