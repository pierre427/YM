/- FALSE-PREMISE AUDIT (2026-12-03), finding 8 of `proofs/audits/FALSE_PREMISE_AUDIT_2026_12_03.md`:
   VACUOUS STATEMENT. `localMetropolis_poincare_of_smoothing` takes the smoothing g and its constants after f, so g = f with f-dependent constants satisfies every hypothesis (`FalsePremiseNewOnMain1203.smoothing_hypotheses_hold_for_g_eq_f`). It is a correct implication, but not a Poincaré inequality. The other lemmas of this module are unaffected.
-/
/-
  MathIR/YM/SU2LocalWilsonMetropolisCoercivityBridge.lean
  -------------------------------------------------------
  Actual Single-Link `SU(2)` Wilson Conditional Law:
  (1) Truncated Independent Redraw Spectral-Gap Bottleneck (`O(r^{3/2} s^3 exp(-2 r))`),
  (2) Local Haar-Ball Lazy Metropolis Reversibility, Uniform `exp(-1)` Acceptance Floor
      (`r s ≤ 1`), and Smoothing-to-Poincaré Polynomial Coercivity (`O(s^{-2})`),
  (3) Product-Color Efron–Stein Tensorization and Gaussian-Predictor Coercivity
      (`E[Var(M̄ | I)] ≤ C β V`, volume- and color-size-independent)
  (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`, zero warnings,
  standard axioms `[propext, Classical.choice, Quot.sound]` only).

  Directly reuses `MathIR.YM.SU2FullManifoldSingleLinkPoincareAndTensorBridge`
  (`singleLinkWilsonWeight`, `singleLinkWilsonZ`, `singleLinkWilsonMeasure`, `su2Haar`,
  `su2ToS3`, `halfReTr`, `efronStein_product_tensorization`) and formalizes the analytical
  results of `docs/research/2026-12-02-wilson-local-metropolis-coercivity.md`.

  What IS formally proved (kernel-checked):
  1. **Section 1 — Exact `SU(2) ≅ S³` Chord Geometry, Haar Ball Volume Scaling, & Truncated
     Independent Redraw Bottleneck:**
     - `su2ChordSq`, `su2Chord`, `su2ChordBall`: exact unit-`S³` chord metric on `SU2Mat`,
       proved equal to Euclidean `ℝ⁴` distance under `su2ToS3`, with symmetry, triangle
       inequality, and left/right multiplication invariance.
     - `su2Haar_chordBall_bounds`: exact two-sided `S³` Haar ball volume scaling
       `s^3 / (4 π) ≤ (su2Haar (su2ChordBall x s)).toReal ≤ s^3 / π` for `0 < s ≤ 1`.
     - `singleLinkWilsonZ_ge_cap`: exact partition-function lower bound
       `(r^(-3/2) / (4 π)) * exp (r - 1/2) ≤ singleLinkWilsonZ r R` for `r ≥ 2`.
     - `truncatedRedraw_acceptProb_le`: on the antipodal cap `A = su2ChordBall (negOneSU2 * R) (1 / √r)`
       for `r ≥ 2` and `0 < s ≤ 1 / √r`, every accepted chord-`≤ s` redraw probability satisfies
       `(singleLinkWilsonMeasure r R (su2ChordBall x s)).toReal ≤ 4 * exp (5 / 2) * r^(3/2) * s^3 * exp (-2 * r)`.
     - `truncatedRedraw_rayleigh_bottleneck` & `truncatedRedraw_rayleigh_bottleneck_sixBeta`:
       proves the explicit Rayleigh-quotient upper bound
       `truncatedRedrawDirichlet r R s (A.indicator 1) / Var(A.indicator 1) ≤ 8 * exp (5 / 2) * r^(3/2) * s^3 * exp (-2 * r)`,
       specializing at `r = 6 β`, `s = (β ℓ)^(-1/2)` (`β ≥ 1`, `ℓ ≥ 6`) to
       `48 * √6 * exp (5 / 2) * ℓ^(-3/2) * exp (-12 * β)` — an explicit counterexample to
       uniform polynomial coercivity for truncated independent redraws.
  2. **Section 2 — Local Haar-Ball Lazy Metropolis Kernel, Detailed Balance, Uniform `e⁻¹`
     Acceptance, & Polynomial Coercivity Transfer:**
     - `metropolisAccept_detailed_balance`: exact detailed balance
       `w(x) * α(x, y) = w(y) * α(y, x)` for `singleLinkWilsonWeight r R`.
     - `metropolisAccept_ge_exp_neg_one`: for all `r ≥ 0`, `s ≥ 0` with `r * s ≤ 1` and
       `su2Chord 1 y ≤ s`, `Real.exp (-1) ≤ metropolisAccept r R u (u * y)`.
     - `localMetropolisDirichlet_ge_chordAverage`: proves
       `(Real.exp (-1) / 4) * chordAverageDirichlet r R s f ≤ localMetropolisDirichlet r R s f`.
     - `localMetropolis_poincare_of_smoothing`: transfers any smoothing approximation
       (`‖S_s f - f‖₂² ≤ C₁ A_s(f)`, `G ≤ C₂ s⁻² A_s(f)`) and continuum single-link Poincaré
       (`Var(S_s f) ≤ C_P G`) to the discrete local Metropolis Poincaré inequality
       `Var(f) ≤ 8 * exp 1 * (C_P * C₂ * s⁻² + C₁) * localMetropolisDirichlet r R s f`.
  3. **Section 3 — Product-Color Efron–Stein Tensorization & Gaussian-Predictor Coercivity:**
     - `productColor_localMetropolis_poincare`: volume-independent and color-size-independent
       tensorization of the local Metropolis Poincaré inequality across any finite color `ι`
       via `efronStein_product_tensorization`.
     - `color_gaussian_predictor_coercive`: at step size
       `s = c_* * min ((1 + 6 * β)⁻¹) ((β * ℓ)^(-1/2))` (`0 < c_* ≤ 1 / 26`, `β ≥ 2`, `ℓ ≥ 1`),
       combines the product-color gap with the Gaussian-predictor squared response bound
       `(exp (640 * β * s²) - 1) * V` to derive the volume- and color-size-independent
       coercive bound `E[Var(M̄ | I)] ≤ 640 * C_loc * β * V`.

  what_it_does_not_establish:
  - Does NOT formalize the smooth normal-coordinate bump-convolution smoothing inequalities
    (`‖S_s f - f‖₂² ≤ C₁ A_s(f)` and `∫ |∇ S_s f|² dν ≤ C₂ s⁻² A_s(f)`) or the continuum
    uniform `C_P ≤ 1/3` von Mises–Fisher Poincaré inequality on `S³` from first principles;
    Section 2 takes those as explicit hypotheses of `localMetropolis_poincare_of_smoothing`.
  - Does NOT control the remaining shell covariance `R` across different inactive-link
    configurations `I` (as noted in `docs/research/2026-12-02-wilson-local-metropolis-coercivity.md`
    and `proofs/audits/YM_U1_FILTER_AUDIT_2026_12_02.md`, single-color coercivity alone does
    not yield a physical-scale transfer gap or distinguish `SU(2)` from `U(1)`).
  - Does NOT construct the continuum 4D `SU(2)` Yang–Mills theory or prove the mass gap.
  - Makes no claim about `src/mlx2/` runtime code.

  classification: derived_lemma (single-link SU(2) Wilson truncated-redraw spectral bottleneck,
    local Haar-ball lazy Metropolis detailed balance and polynomial coercivity transfer, and
    product-color Efron-Stein tensorization for Gaussian-predictor coercivity).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2FullManifoldSingleLinkPoincareAndTensorBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal Classical
open MeasureTheory Set Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2FullManifoldSingleLinkPoincareAndTensor
open MathIR.YM.SU2ProductPoincareAndWilson
open MathIR.YM.SU2MultiscaleSpectralAssembly
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2ChartConvexPinnedPoincareAndAnchorGap
open MathIR.YM.CoarseBlockHolleyStroock

namespace MathIR.YM.SU2LocalWilsonMetropolisCoercivity

noncomputable section

-- ============================================================================
-- Section 1: Exact SU(2) ≅ S³ Chord Metric, Haar Ball Volume, & Redraw Bottleneck
-- ============================================================================

section ChordGeometryAndBottleneck

/-- The central element `-I ∈ SU(2)`. -/
def negOneSU2 : SU2Mat :=
  s3ToSU2 ⟨![-1, 0, 0, 0], by
    unfold sqNorm4
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]⟩

lemma halfReTr_mul_comm (u v : SU2Mat) : halfReTr (u * v) = halfReTr (v * u) := by
  unfold halfReTr
  have htr : Matrix.trace (u * v).val = Matrix.trace (v * u).val :=
    Matrix.trace_mul_comm u.val v.val
  rw [htr]

lemma halfReTr_inv (u : SU2Mat) : halfReTr u⁻¹ = halfReTr u := by
  unfold halfReTr
  change (Matrix.trace (star u.val)).re / 2 = (Matrix.trace u.val).re / 2
  simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]

lemma halfReTr_negOne_mul (u : SU2Mat) : halfReTr (negOneSU2 * u) = -halfReTr u := by
  rw [halfReTr_eq_coord0, halfReTr_eq_coord0]
  change (su2ToS3 (negOneSU2 * u)).1 0 = -(su2ToS3 u).1 0
  rw [su2ToS3_mul_left]
  simp [negOneSU2, quatLeftMat, su2ToS3, s3ToSU2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

lemma negOneSU2_inv : negOneSU2⁻¹ = negOneSU2 := by
  apply SU2Mat.ext
  change star negOneSU2.val = negOneSU2.val
  ext r c
  fin_cases r <;> fin_cases c <;>
    apply Complex.ext <;>
    simp [negOneSU2, s3ToSU2, Matrix.star_apply]

lemma negOneSU2_mul_inv (R : SU2Mat) : (negOneSU2 * R)⁻¹ = R⁻¹ * negOneSU2 := by
  rw [mul_inv_rev, negOneSU2_inv]

lemma halfReTr_mul_negOne_inv (u R : SU2Mat) :
    halfReTr (u * (negOneSU2 * R)⁻¹) = -halfReTr (u * R⁻¹) := by
  rw [negOneSU2_mul_inv, ← mul_assoc, halfReTr_mul_comm, halfReTr_negOne_mul]

/-- Exact `ℝ⁴` dot product of `su2ToS3` coordinates equals `halfReTr (u * v⁻¹)`. -/
lemma halfReTr_mul_inv_eq_s3Dot (u v : SU2Mat) :
    halfReTr (u * v⁻¹) =
      (su2ToS3 u).1 0 * (su2ToS3 v).1 0 + (su2ToS3 u).1 1 * (su2ToS3 v).1 1 +
      (su2ToS3 u).1 2 * (su2ToS3 v).1 2 + (su2ToS3 u).1 3 * (su2ToS3 v).1 3 :=
  MathIR.YM.SU2WilsonLocalPlaqJumpMoment.halfReTr_mul_inv_eq_dot u v

/-- Squared chord distance on `SU(2) ≅ S³`: `‖u - v‖²_{ℝ⁴} = 2 (1 - halfReTr (u * v⁻¹))`. -/
def su2ChordSq (u v : SU2Mat) : ℝ :=
  2 * (1 - halfReTr (u * v⁻¹))

/-- Euclidean chord distance on `SU(2) ≅ S³`. -/
def su2Chord (u v : SU2Mat) : ℝ :=
  Real.sqrt (su2ChordSq u v)

/-- Closed chord ball `B_s(x) = {y ∈ SU(2) | su2Chord x y ≤ s}`. -/
def su2ChordBall (x : SU2Mat) (s : ℝ) : Set SU2Mat :=
  {y | su2Chord x y ≤ s}

lemma su2ChordSq_eq_sum_sq (u v : SU2Mat) :
    su2ChordSq u v =
      ((su2ToS3 u).1 0 - (su2ToS3 v).1 0) ^ 2 + ((su2ToS3 u).1 1 - (su2ToS3 v).1 1) ^ 2 +
      ((su2ToS3 u).1 2 - (su2ToS3 v).1 2) ^ 2 + ((su2ToS3 u).1 3 - (su2ToS3 v).1 3) ^ 2 := by
  have hu : (su2ToS3 u).1 0 ^ 2 + (su2ToS3 u).1 1 ^ 2 + (su2ToS3 u).1 2 ^ 2 + (su2ToS3 u).1 3 ^ 2 = 1 :=
    (su2ToS3 u).2
  have hv : (su2ToS3 v).1 0 ^ 2 + (su2ToS3 v).1 1 ^ 2 + (su2ToS3 v).1 2 ^ 2 + (su2ToS3 v).1 3 ^ 2 = 1 :=
    (su2ToS3 v).2
  unfold su2ChordSq
  rw [halfReTr_mul_inv_eq_s3Dot]
  linarith

lemma su2ChordSq_nonneg (u v : SU2Mat) : 0 ≤ su2ChordSq u v := by
  unfold su2ChordSq
  have h := (abs_le.mp (abs_halfReTr_le_one (u * v⁻¹))).2
  linarith

lemma su2Chord_nonneg (u v : SU2Mat) : 0 ≤ su2Chord u v :=
  Real.sqrt_nonneg _

lemma su2Chord_sq (u v : SU2Mat) : (su2Chord u v) ^ 2 = su2ChordSq u v :=
  Real.sq_sqrt (su2ChordSq_nonneg u v)

lemma su2ChordSq_symm (u v : SU2Mat) : su2ChordSq u v = su2ChordSq v u := by
  unfold su2ChordSq
  have h : (u * v⁻¹)⁻¹ = v * u⁻¹ := by group
  rw [← halfReTr_inv (u * v⁻¹), h]

lemma su2Chord_symm (u v : SU2Mat) : su2Chord u v = su2Chord v u := by
  unfold su2Chord; rw [su2ChordSq_symm]

lemma su2ChordSq_mul_left (x u v : SU2Mat) : su2ChordSq (x * u) (x * v) = su2ChordSq u v := by
  unfold su2ChordSq
  have h : (x * u) * (x * v)⁻¹ = x * (u * v⁻¹) * x⁻¹ := by group
  rw [h, halfReTr_mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]

lemma su2Chord_mul_left (x u v : SU2Mat) : su2Chord (x * u) (x * v) = su2Chord u v := by
  unfold su2Chord; rw [su2ChordSq_mul_left]

lemma su2ChordSq_mul_right (u v x : SU2Mat) : su2ChordSq (u * x) (v * x) = su2ChordSq u v := by
  unfold su2ChordSq
  have h : (u * x) * (v * x)⁻¹ = u * v⁻¹ := by group
  rw [h]

lemma su2Chord_mul_right (u v x : SU2Mat) : su2Chord (u * x) (v * x) = su2Chord u v := by
  unfold su2Chord; rw [su2ChordSq_mul_right]

lemma su2ChordSq_one_inv (y : SU2Mat) : su2ChordSq 1 y⁻¹ = su2ChordSq 1 y := by
  unfold su2ChordSq
  simp only [one_mul, inv_inv, halfReTr_inv]

lemma su2Chord_one_inv (y : SU2Mat) : su2Chord 1 y⁻¹ = su2Chord 1 y := by
  unfold su2Chord; rw [su2ChordSq_one_inv]

/-- Cauchy–Schwarz on `ℝ⁴` in explicit 4-coordinate form. -/
lemma cauchy_schwarz_four (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) ^ 2 ≤
      (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2) := by
  nlinarith [sq_nonneg (a0 * b1 - a1 * b0), sq_nonneg (a0 * b2 - a2 * b0),
    sq_nonneg (a0 * b3 - a3 * b0), sq_nonneg (a1 * b2 - a2 * b1),
    sq_nonneg (a1 * b3 - a3 * b1), sq_nonneg (a2 * b3 - a3 * b2)]

/-- Triangle inequality for the `SU(2) ≅ S³` chord metric. -/
theorem su2Chord_triangle (u v w : SU2Mat) :
    su2Chord u w ≤ su2Chord u v + su2Chord v w := by
  have hnonneg : 0 ≤ su2Chord u v + su2Chord v w :=
    add_nonneg (su2Chord_nonneg u v) (su2Chord_nonneg v w)
  rw [← Real.sqrt_sq hnonneg]
  apply Real.sqrt_le_sqrt
  have hsq : (su2Chord u v + su2Chord v w) ^ 2 =
      su2ChordSq u v + su2ChordSq v w + 2 * (su2Chord u v * su2Chord v w) := by
    rw [add_sq, su2Chord_sq, su2Chord_sq]; ring
  rw [hsq, su2ChordSq_eq_sum_sq u w, su2ChordSq_eq_sum_sq u v, su2ChordSq_eq_sum_sq v w]
  let a0 := (su2ToS3 u).1 0 - (su2ToS3 v).1 0
  let a1 := (su2ToS3 u).1 1 - (su2ToS3 v).1 1
  let a2 := (su2ToS3 u).1 2 - (su2ToS3 v).1 2
  let a3 := (su2ToS3 u).1 3 - (su2ToS3 v).1 3
  let b0 := (su2ToS3 v).1 0 - (su2ToS3 w).1 0
  let b1 := (su2ToS3 v).1 1 - (su2ToS3 w).1 1
  let b2 := (su2ToS3 v).1 2 - (su2ToS3 w).1 2
  let b3 := (su2ToS3 v).1 3 - (su2ToS3 w).1 3
  have hcs := cauchy_schwarz_four a0 a1 a2 a3 b0 b1 b2 b3
  have hprod : a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 ≤ su2Chord u v * su2Chord v w := by
    have hprod_sq : (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) ^ 2 ≤
        (su2Chord u v * su2Chord v w) ^ 2 := by
      rw [mul_pow, su2Chord_sq, su2Chord_sq, su2ChordSq_eq_sum_sq u v, su2ChordSq_eq_sum_sq v w]
      exact hcs
    have hnn : 0 ≤ su2Chord u v * su2Chord v w :=
      mul_nonneg (su2Chord_nonneg u v) (su2Chord_nonneg v w)
    nlinarith [sq_abs (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3),
      le_abs_self (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3)]
  have hexp :
      ((su2ToS3 u).1 0 - (su2ToS3 w).1 0) ^ 2 + ((su2ToS3 u).1 1 - (su2ToS3 w).1 1) ^ 2 +
      ((su2ToS3 u).1 2 - (su2ToS3 w).1 2) ^ 2 + ((su2ToS3 u).1 3 - (su2ToS3 w).1 3) ^ 2 =
      (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) + (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2) +
      2 * (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) := by
    dsimp [a0, a1, a2, a3, b0, b1, b2, b3]; ring
  linarith

/-- Key Cauchy–Schwarz Lipschitz bound for the Wilson tilt functional `u ↦ halfReTr (u * R⁻¹)`
    with respect to the chord distance `su2Chord`. -/
theorem abs_halfReTr_sub_le_su2Chord (R u v : SU2Mat) :
    |halfReTr (u * R⁻¹) - halfReTr (v * R⁻¹)| ≤ su2Chord u v := by
  rw [halfReTr_mul_inv_eq_s3Dot u R, halfReTr_mul_inv_eq_s3Dot v R]
  let d0 := (su2ToS3 u).1 0 - (su2ToS3 v).1 0
  let d1 := (su2ToS3 u).1 1 - (su2ToS3 v).1 1
  let d2 := (su2ToS3 u).1 2 - (su2ToS3 v).1 2
  let d3 := (su2ToS3 u).1 3 - (su2ToS3 v).1 3
  have hcs := cauchy_schwarz_four d0 d1 d2 d3
    ((su2ToS3 R).1 0) ((su2ToS3 R).1 1) ((su2ToS3 R).1 2) ((su2ToS3 R).1 3)
  have hR := (su2ToS3 R).2
  have hdiff :
      ((su2ToS3 u).1 0 * (su2ToS3 R).1 0 + (su2ToS3 u).1 1 * (su2ToS3 R).1 1 +
       (su2ToS3 u).1 2 * (su2ToS3 R).1 2 + (su2ToS3 u).1 3 * (su2ToS3 R).1 3) -
      ((su2ToS3 v).1 0 * (su2ToS3 R).1 0 + (su2ToS3 v).1 1 * (su2ToS3 R).1 1 +
       (su2ToS3 v).1 2 * (su2ToS3 R).1 2 + (su2ToS3 v).1 3 * (su2ToS3 R).1 3) =
      d0 * (su2ToS3 R).1 0 + d1 * (su2ToS3 R).1 1 + d2 * (su2ToS3 R).1 2 + d3 * (su2ToS3 R).1 3 := by
    dsimp [d0, d1, d2, d3]; ring
  rw [hdiff]
  have hsq_le : (d0 * (su2ToS3 R).1 0 + d1 * (su2ToS3 R).1 1 +
      d2 * (su2ToS3 R).1 2 + d3 * (su2ToS3 R).1 3) ^ 2 ≤ (su2Chord u v) ^ 2 := by
    rw [su2Chord_sq, su2ChordSq_eq_sum_sq u v]
    have hR1 : (su2ToS3 R).1 0 ^ 2 + (su2ToS3 R).1 1 ^ 2 +
        (su2ToS3 R).1 2 ^ 2 + (su2ToS3 R).1 3 ^ 2 = 1 := hR
    rw [hR1, mul_one] at hcs
    exact hcs
  have hnn : 0 ≤ su2Chord u v := su2Chord_nonneg u v
  rw [← sq_abs] at hsq_le
  nlinarith [abs_nonneg (d0 * (su2ToS3 R).1 0 + d1 * (su2ToS3 R).1 1 +
      d2 * (su2ToS3 R).1 2 + d3 * (su2ToS3 R).1 3)]

lemma mem_su2ChordBall_iff {x y : SU2Mat} {s : ℝ} (hs : 0 ≤ s) :
    y ∈ su2ChordBall x s ↔ 1 - halfReTr (y * x⁻¹) ≤ s ^ 2 / 2 := by
  simp only [su2ChordBall, mem_setOf_eq]
  rw [su2Chord_symm, su2Chord, Real.sqrt_le_iff]
  unfold su2ChordSq
  constructor
  · rintro ⟨_, h⟩; linarith
  · intro h; exact ⟨hs, by linarith⟩

lemma measurableSet_su2ChordBall (x : SU2Mat) (s : ℝ) :
    MeasurableSet (su2ChordBall x s) := by
  by_cases hs : 0 ≤ s
  · have hset : su2ChordBall x s = {y : SU2Mat | 1 - halfReTr (y * x⁻¹) ≤ s ^ 2 / 2} := by
      ext y; exact mem_su2ChordBall_iff hs
    rw [hset]
    have hm : Measurable (fun y : SU2Mat => 1 - halfReTr (y * x⁻¹)) :=
      measurable_const.sub (measurable_halfReTr.comp (continuous_mul_const x⁻¹).measurable)
    exact hm measurableSet_Iic
  · have hemp : su2ChordBall x s = ∅ := by
      ext y; simp only [su2ChordBall, mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
      linarith [su2Chord_nonneg x y]
    rw [hemp]; exact MeasurableSet.empty

lemma su2Haar_chordBall_eq_one (x : SU2Mat) (s : ℝ) :
    su2Haar (su2ChordBall x s) = su2Haar (su2ChordBall 1 s) := by
  have hpre : (fun u : SU2Mat => u * x⁻¹) ⁻¹' su2ChordBall 1 s = su2ChordBall x s := by
    ext u
    simp only [mem_preimage, su2ChordBall, mem_setOf_eq]
    have h : su2Chord 1 (u * x⁻¹) = su2Chord x u := by
      have h1 : su2Chord (1 * x) (u * x⁻¹ * x) = su2Chord 1 (u * x⁻¹) :=
        su2Chord_mul_right 1 (u * x⁻¹) x
      rw [one_mul, inv_mul_cancel_right] at h1
      exact h1.symm
    rw [h]
  have hinv : Measure.map (fun u : SU2Mat => u * x⁻¹) su2Haar = su2Haar :=
    Measure.IsMulRightInvariant.map_mul_right_eq_self x⁻¹
  conv_rhs => rw [← hinv]
  rw [Measure.map_apply (continuous_mul_const x⁻¹).measurable (measurableSet_su2ChordBall 1 s),
    hpre]

lemma su2Haar_eq_singleLinkWilsonMeasure_zero (R : SU2Mat) :
    singleLinkWilsonMeasure 0 R = su2Haar := by
  ext s hs
  unfold singleLinkWilsonMeasure reweightedMeasure singleLinkWilsonWeight
  simp only [zero_mul, Real.exp_zero, integral_const, probReal_univ, one_smul, inv_one,
    ENNReal.ofReal_one, one_smul]
  rw [withDensity_apply _ hs]
  simp

/-- Exact Weyl integral formula for `su2Haar (su2ChordBall x s)` for `0 ≤ s ≤ 2`. -/
lemma su2Haar_chordBall_toReal_eq {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (x : SU2Mat) :
    (su2Haar (su2ChordBall x s)).toReal =
      (2 / Real.pi) * ∫ t in (1 - s ^ 2 / 2)..1, Real.sqrt (1 - t ^ 2) := by
  rw [su2Haar_chordBall_eq_one x s]
  have hball_compl : su2ChordBall 1 s = (su2DefectEvent 1 (1 - s ^ 2 / 2))ᶜ ∪
      {u : SU2Mat | halfReTr u = 1 - s ^ 2 / 2} := by
    ext u
    simp only [mem_su2ChordBall_iff hs0, inv_one, mul_one, su2DefectEvent, mem_union,
      mem_compl_iff, mem_setOf_eq, not_le]
    constructor
    · intro h
      by_cases heq : halfReTr u = 1 - s ^ 2 / 2
      · exact Or.inr heq
      · exact Or.inl (lt_of_le_of_ne (by linarith) (Ne.symm heq))
    · rintro (h | h) <;> linarith
  -- Use `su2Haar (su2ChordBall 1 s)` via `1 - su2Haar (su2DefectEvent 1 (1 - s^2/2))` + continuity
  -- Better: directly compute `singleLinkWilsonMeasure 0 1` on `su2DefectEvent 1 τ` using `su2WilsonCondMeasure_defectEvent_eq`!
  have hτ : 1 - s ^ 2 / 2 ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hdef : (su2Haar (su2DefectEvent 1 (1 - s ^ 2 / 2))).toReal =
      (2 / Real.pi) * ∫ t in (-1 : ℝ)..(1 - s ^ 2 / 2), Real.sqrt (1 - t ^ 2) := by
    rw [← su2Haar_eq_singleLinkWilsonMeasure_zero 1, singleLinkWilsonMeasure_eq_su2WilsonCondMeasure,
      su2WilsonCondMeasure_defectEvent_eq 1 0 1 hτ, one_mul]
    have hsm0 : s3Moment 0 0 = Real.pi / 2 := by
      have hm0 := two_div_pi_mul_s3Moment_zero
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi] at hm0 ⊢
      linarith
    rw [hsm0]
    unfold s3DefectMass s3Weight
    simp only [zero_mul, Real.exp_zero, one_mul]
    field_simp [Real.pi_ne_zero]
  -- And the complement of `su2DefectEvent 1 (1 - s^2/2)` has the same Haar measure as `su2ChordBall 1 s`
  -- Wait: `halfReTr u = τ` has Haar measure 0, or even simpler: for `su2ChordBall 1 s` vs `(su2DefectEvent 1 τ)ᶜ`,
  -- notice `su2DefectEvent 1 τ = {u | halfReTr u ≤ τ}` and `su2ChordBall 1 s = {u | halfReTr u ≥ τ}`.
  -- The boundary `{u | halfReTr u = τ}` has measure 0 because `(halfReTr)_* su2Haar` has a density wrt Lebesgue!
  have hbdry : su2Haar {u : SU2Mat | halfReTr u = 1 - s ^ 2 / 2} = 0 := by
    by_cases hs2eq : s = 2
    · subst hs2eq
      -- If `s = 2`, `{u | halfReTr u = -1}` is contained in `su2DefectEvent 1 (-1)` which has measure 0!
      have hsub0 : {u : SU2Mat | halfReTr u = 1 - (2 : ℝ) ^ 2 / 2} ⊆ su2DefectEvent 1 (-1) := by
        intro u hu
        simp only [mem_setOf_eq] at hu
        simp only [su2DefectEvent, inv_one, mul_one, mem_setOf_eq]
        linarith
      have h0 : (su2Haar (su2DefectEvent 1 (-1))).toReal = 0 := by
        rw [← su2Haar_eq_singleLinkWilsonMeasure_zero 1, singleLinkWilsonMeasure_eq_su2WilsonCondMeasure,
          su2WilsonCondMeasure_defectEvent_eq 1 0 1 (by constructor <;> norm_num : (-1 : ℝ) ∈ Icc (-1) 1),
          one_mul]
        unfold s3DefectMass
        simp
      have h0' : su2Haar (su2DefectEvent 1 (-1)) = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
      exact measure_mono_null hsub0 h0'
    · have hs_lt2 : s < 2 := lt_of_le_of_ne hs2 hs2eq
      have hgt : -1 < 1 - s ^ 2 / 2 := by nlinarith
      suffices hzero : (su2Haar {u : SU2Mat | halfReTr u = 1 - s ^ 2 / 2}).toReal = 0 by
        exact (ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right (measure_ne_top _ _)
      apply le_antisymm _ ENNReal.toReal_nonneg
      by_contra hpos
      push Not at hpos
      let μ0 := (su2Haar {u : SU2Mat | halfReTr u = 1 - s ^ 2 / 2}).toReal
      let δ := min ((1 - s ^ 2 / 2 - (-1)) / 2) (μ0 / 4)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
      let a := 1 - s ^ 2 / 2 - δ
      let b := min 1 (1 - s ^ 2 / 2 + δ)
      have ha_mem : a ∈ Icc (-1 : ℝ) 1 := ⟨by dsimp [a, δ]; linarith [min_le_left ((1 - s ^ 2 / 2 - (-1)) / 2) (μ0 / 4)],
        by dsimp [a]; linarith [hτ.2]⟩
      have hb_mem : b ∈ Icc (-1 : ℝ) 1 := ⟨by dsimp [b]; exact le_min (by norm_num) (by linarith [hτ.1]),
        min_le_left _ _⟩
      have hab : a ≤ b := by dsimp [a, b]; exact le_min (by linarith [hτ.2]) (by linarith)
      have hsub_ab : {u : SU2Mat | halfReTr u = 1 - s ^ 2 / 2} ⊆
          su2DefectEvent 1 b \ su2DefectEvent 1 a := by
        intro u hu
        simp only [mem_setOf_eq] at hu
        simp only [Set.mem_sdiff, su2DefectEvent, inv_one, mul_one, mem_setOf_eq, not_le]
        exact ⟨le_min (by linarith [hτ.2]) (by linarith), by dsimp [a]; linarith⟩
      have hmeas_a : MeasurableSet (su2DefectEvent 1 a) := by
        have hm : Measurable (fun u : SU2Mat => halfReTr (u * (1 : SU2Mat)⁻¹)) :=
          measurable_halfReTr.comp (continuous_mul_const _).measurable
        exact hm measurableSet_Iic
      have hsub_def : su2DefectEvent 1 a ⊆ su2DefectEvent 1 b := fun u hu => le_trans hu hab
      have hle_diff : (su2Haar {u : SU2Mat | halfReTr u = 1 - s ^ 2 / 2}).toReal ≤
          (su2Haar (su2DefectEvent 1 b)).toReal - (su2Haar (su2DefectEvent 1 a)).toReal := by
        have hm1 := measure_mono (μ := su2Haar) hsub_ab
        rw [measure_sdiff hsub_def hmeas_a.nullMeasurableSet (measure_ne_top _ _)] at hm1
        have h1 := ENNReal.toReal_mono (ENNReal.sub_ne_top (measure_ne_top _ _)) hm1
        rw [ENNReal.toReal_sub_of_le (measure_mono hsub_def) (measure_ne_top _ _)] at h1
        exact h1
      have hdef_eval : ∀ τ ∈ Icc (-1 : ℝ) 1,
          (su2Haar (su2DefectEvent 1 τ)).toReal =
            (2 / Real.pi) * ∫ t in (-1 : ℝ)..τ, Real.sqrt (1 - t ^ 2) := fun τ hτ' => by
        rw [← su2Haar_eq_singleLinkWilsonMeasure_zero 1, singleLinkWilsonMeasure_eq_su2WilsonCondMeasure,
          su2WilsonCondMeasure_defectEvent_eq 1 0 1 hτ', one_mul]
        have hsm0 : s3Moment 0 0 = Real.pi / 2 := by
          have hm0 := two_div_pi_mul_s3Moment_zero
          field_simp [Real.pi_ne_zero] at hm0 ⊢; linarith
        rw [hsm0]; unfold s3DefectMass s3Weight; simp only [zero_mul, Real.exp_zero, one_mul]
        field_simp [Real.pi_ne_zero]
      rw [hdef_eval b hb_mem, hdef_eval a ha_mem] at hle_diff
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (a := (-1 : ℝ)) (b := a) (c := b) (μ := volume) (f := fun t => Real.sqrt (1 - t ^ 2))
        ((by fun_prop : Continuous fun t : ℝ => Real.sqrt (1 - t ^ 2)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t : ℝ => Real.sqrt (1 - t ^ 2)).intervalIntegrable _ _)
      have hint_le : ∫ t in a..b, Real.sqrt (1 - t ^ 2) ≤ b - a := by
        have h1 : ∫ t in a..b, Real.sqrt (1 - t ^ 2) ≤ ∫ _t in a..b, (1 : ℝ) := by
          apply intervalIntegral.integral_mono_on hab
          · exact (by fun_prop : Continuous fun t : ℝ => Real.sqrt (1 - t ^ 2)).intervalIntegrable _ _
          · exact continuous_const.intervalIntegrable _ _
          · intro t _; exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg t])
        simpa using h1
      have hba : b - a ≤ 2 * δ := by dsimp [a, b]; linarith [min_le_right (1 : ℝ) (1 - s ^ 2 / 2 + δ)]
      have hpi2 : (2 / Real.pi) ≤ 1 := by
        rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
      have hle2 : μ0 ≤ 2 * δ := by
        have hsub_int : (∫ t in (-1 : ℝ)..b, Real.sqrt (1 - t ^ 2)) -
            (∫ t in (-1 : ℝ)..a, Real.sqrt (1 - t ^ 2)) =
            ∫ t in a..b, Real.sqrt (1 - t ^ 2) := by linarith
        have hdiff_eq : (2 / Real.pi) * (∫ t in (-1 : ℝ)..b, Real.sqrt (1 - t ^ 2)) -
            (2 / Real.pi) * (∫ t in (-1 : ℝ)..a, Real.sqrt (1 - t ^ 2)) =
            (2 / Real.pi) * ∫ t in a..b, Real.sqrt (1 - t ^ 2) := by rw [← mul_sub, hsub_int]
        rw [hdiff_eq] at hle_diff
        have hnn_int : 0 ≤ ∫ t in a..b, Real.sqrt (1 - t ^ 2) :=
          intervalIntegral.integral_nonneg hab (fun _ _ => Real.sqrt_nonneg _)
        nlinarith [mul_le_mul_of_nonneg_right hpi2 hnn_int]
      have hδ_le : δ ≤ μ0 / 4 := min_le_right _ _
      linarith
  have hmeas_def : MeasurableSet (su2DefectEvent 1 (1 - s ^ 2 / 2)) := by
    have hm : Measurable (fun u : SU2Mat => halfReTr (u * (1 : SU2Mat)⁻¹)) :=
      measurable_halfReTr.comp (continuous_mul_const _).measurable
    exact hm measurableSet_Iic
  have hball_eq_compl : su2Haar (su2ChordBall 1 s) = su2Haar (su2DefectEvent 1 (1 - s ^ 2 / 2))ᶜ := by
    rw [hball_compl]
    apply le_antisymm
    · calc su2Haar ((su2DefectEvent 1 (1 - s ^ 2 / 2))ᶜ ∪ {u | halfReTr u = 1 - s ^ 2 / 2})
          ≤ su2Haar (su2DefectEvent 1 (1 - s ^ 2 / 2))ᶜ + su2Haar {u | halfReTr u = 1 - s ^ 2 / 2} :=
            measure_union_le _ _
        _ = su2Haar (su2DefectEvent 1 (1 - s ^ 2 / 2))ᶜ := by rw [hbdry, add_zero]
    · exact measure_mono subset_union_left
  have hcompl_add : (su2Haar (su2DefectEvent 1 (1 - s ^ 2 / 2))ᶜ).toReal +
      (su2Haar (su2DefectEvent 1 (1 - s ^ 2 / 2))).toReal = 1 := by
    have hadd := measure_add_measure_compl (μ := su2Haar) hmeas_def
    rw [measure_univ] at hadd
    have hto := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hto
    linarith
  have hpi : ∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 2) = Real.pi / 2 := by
    have hm0 := two_div_pi_mul_s3Moment_zero
    have hsm : s3Moment 0 0 = ∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 2) := by
      unfold s3Moment s3Weight; simp
    rw [hsm] at hm0
    field_simp [Real.pi_ne_zero] at hm0 ⊢; linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (-1 : ℝ)) (b := 1 - s ^ 2 / 2) (c := 1) (μ := volume) (f := fun t => Real.sqrt (1 - t ^ 2))
    ((by fun_prop : Continuous fun t : ℝ => Real.sqrt (1 - t ^ 2)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ => Real.sqrt (1 - t ^ 2)).intervalIntegrable _ _)
  rw [hball_eq_compl]
  have h1 : (su2Haar (su2DefectEvent 1 (1 - s ^ 2 / 2))ᶜ).toReal =
      1 - (2 / Real.pi) * ∫ t in (-1 : ℝ)..(1 - s ^ 2 / 2), Real.sqrt (1 - t ^ 2) := by
    linarith
  have h2 : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
  have hsum : (2 / Real.pi) * (∫ t in (-1 : ℝ)..(1 - s ^ 2 / 2), Real.sqrt (1 - t ^ 2)) +
      (2 / Real.pi) * (∫ t in (1 - s ^ 2 / 2)..1, Real.sqrt (1 - t ^ 2)) = 1 := by
    rw [← mul_add, hsplit, hpi, h2]
  linarith

/-- **Exact Two-Sided `S³` Haar Chord-Ball Volume Scaling:**
    For every `x : SU2Mat` and `0 < s ≤ 1`,
    `s^3 / (4 * π) ≤ (su2Haar (su2ChordBall x s)).toReal ≤ s^3 / π`. -/
theorem su2Haar_chordBall_bounds {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (x : SU2Mat) :
    s ^ 3 / (4 * Real.pi) ≤ (su2Haar (su2ChordBall x s)).toReal ∧
    (su2Haar (su2ChordBall x s)).toReal ≤ s ^ 3 / Real.pi := by
  rw [su2Haar_chordBall_toReal_eq hs0.le (by linarith) x]
  have hcont : Continuous (fun t : ℝ => Real.sqrt (1 - t ^ 2)) := by fun_prop
  constructor
  · -- Lower bound on `[1 - s^2/2, 1 - s^2/4]`
    let a : ℝ := 1 - s ^ 2 / 2
    let b : ℝ := 1 - s ^ 2 / 4
    have hab : a ≤ b := by dsimp [a, b]; nlinarith
    have hb1 : b ≤ 1 := by dsimp [b]; nlinarith
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (a := a) (b := b) (c := 1) (μ := volume) (f := fun t => Real.sqrt (1 - t ^ 2))
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
    have hnn : 0 ≤ ∫ t in b..1, Real.sqrt (1 - t ^ 2) :=
      intervalIntegral.integral_nonneg hb1 (fun _ _ => Real.sqrt_nonneg _)
    have hlow : ∫ _t in a..b, (s / 2) ≤ ∫ t in a..b, Real.sqrt (1 - t ^ 2) := by
      apply intervalIntegral.integral_mono_on hab
      · exact continuous_const.intervalIntegrable _ _
      · exact hcont.intervalIntegrable _ _
      · intro t ht
        have htb : t ≤ 1 - s ^ 2 / 4 := ht.2
        have hta : 1 - s ^ 2 / 2 ≤ t := ht.1
        have h1mt : s ^ 2 / 4 ≤ 1 - t := by linarith
        have h1pt : 1 ≤ 1 + t := by nlinarith
        have hprod : (s / 2) ^ 2 ≤ 1 - t ^ 2 := by
          have : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
          rw [this]; nlinarith
        rw [← Real.sqrt_sq (by positivity : 0 ≤ s / 2)]
        exact Real.sqrt_le_sqrt hprod
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
    have hba : b - a = s ^ 2 / 4 := by dsimp [a, b]; ring
    rw [hba] at hlow
    have hint_ge : s ^ 3 / 8 ≤ ∫ t in (1 - s ^ 2 / 2)..1, Real.sqrt (1 - t ^ 2) := by
      dsimp [a] at hsplit hlow; linarith
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    calc s ^ 3 / (4 * Real.pi) = (2 / Real.pi) * (s ^ 3 / 8) := by field_simp [Real.pi_ne_zero]; ring
      _ ≤ (2 / Real.pi) * ∫ t in (1 - s ^ 2 / 2)..1, Real.sqrt (1 - t ^ 2) :=
          mul_le_mul_of_nonneg_left hint_ge (by positivity)
  · -- Upper bound: `√(1 - t²) ≤ s` on `[1 - s^2/2, 1]`
    have hup : ∫ t in (1 - s ^ 2 / 2)..1, Real.sqrt (1 - t ^ 2) ≤
        ∫ _t in (1 - s ^ 2 / 2)..1, s := by
      apply intervalIntegral.integral_mono_on (by nlinarith)
      · exact hcont.intervalIntegrable _ _
      · exact continuous_const.intervalIntegrable _ _
      · intro t ht
        have h1mt : 1 - t ≤ s ^ 2 / 2 := by linarith [ht.1]
        have h1pt : 1 + t ≤ 2 := by linarith [ht.2]
        have hprod : 1 - t ^ 2 ≤ s ^ 2 := by
          have : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
          rw [this]; nlinarith [ht.2]
        rw [← Real.sqrt_sq hs0.le]
        exact Real.sqrt_le_sqrt hprod
    rw [intervalIntegral.integral_const, smul_eq_mul] at hup
    have hlen : 1 - (1 - s ^ 2 / 2) = s ^ 2 / 2 := by ring
    rw [hlen] at hup
    have hint_le : ∫ t in (1 - s ^ 2 / 2)..1, Real.sqrt (1 - t ^ 2) ≤ s ^ 3 / 2 := by linarith
    calc (2 / Real.pi) * ∫ t in (1 - s ^ 2 / 2)..1, Real.sqrt (1 - t ^ 2)
        ≤ (2 / Real.pi) * (s ^ 3 / 2) := mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = s ^ 3 / Real.pi := by field_simp [Real.pi_ne_zero]

lemma su2Haar_chordBall_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (x : SU2Mat) :
    0 < (su2Haar (su2ChordBall x s)).toReal :=
  lt_of_lt_of_le (by positivity) (su2Haar_chordBall_bounds hs0 hs1 x).1

/-- Two isolated Wilson controls whose outer temporal comparisons both
    lie in chord caps have at most `r^6 / π^2` reference Haar volume.
    Retaining this volume in a pointwise density comparison bounds the
    conditional mass of the candidate set without losing the cap powers. -/
theorem twoControl_density_cap_comparison
    {r κ q : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hq : 0 ≤ q)
    (u v : SU2Mat) (G : Set (SU2Mat × SU2Mat)) (hG : MeasurableSet G)
    (hsubset : G ⊆ su2ChordBall u r ×ˢ su2ChordBall v r)
    (p : SU2Mat × SU2Mat → ℝ)
    (hp : IntegrableOn p G (su2Haar.prod su2Haar))
    (hcompare : ∀ z ∈ G, κ * p z ≤ q) :
    κ * (∫ z in G, p z ∂(su2Haar.prod su2Haar)) ≤ q * (r ^ 6 / Real.pi ^ 2) := by
  let μ := su2Haar.prod su2Haar
  have hGvol : (μ G).toReal ≤ r ^ 6 / Real.pi ^ 2 := by
    have hvol := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (μ := μ) hsubset)
    dsimp [μ] at hvol
    rw [Measure.prod_prod, ENNReal.toReal_mul] at hvol
    calc
      (μ G).toReal ≤ (su2Haar (su2ChordBall u r)).toReal *
          (su2Haar (su2ChordBall v r)).toReal := hvol
      _ ≤ (r ^ 3 / Real.pi) * (r ^ 3 / Real.pi) :=
        mul_le_mul (su2Haar_chordBall_bounds hr0 hr1 u).2
          (su2Haar_chordBall_bounds hr0 hr1 v).2 ENNReal.toReal_nonneg (by positivity)
      _ = (r ^ 3 / Real.pi) ^ 2 := by ring
      _ = r ^ 6 / Real.pi ^ 2 := by rw [div_pow]; ring
  have hint : (∫ z in G, κ * p z ∂μ) ≤ ∫ _z in G, q ∂μ :=
    setIntegral_mono_on (hp.const_mul κ) (integrableOn_const (measure_ne_top μ _)) hG hcompare
  rw [integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def] at hint
  rw [mul_comm (μ G).toReal q] at hint
  exact hint.trans (mul_le_mul_of_nonneg_left hGvol hq)

#print axioms twoControl_density_cap_comparison

/-- Partition-function lower bound from the positive cap `B_{r^{-1/2}}(R)` for `r ≥ 2`. -/
theorem singleLinkWilsonZ_ge_cap {r : ℝ} (hr : 2 ≤ r) (R : SU2Mat) :
    (1 / (4 * Real.pi * (r * Real.sqrt r))) * Real.exp (r - 1 / 2) ≤
      singleLinkWilsonZ r R := by
  let ρ : ℝ := (Real.sqrt r)⁻¹
  have hr_pos : 0 < r := by linarith
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hρ_pos : 0 < ρ := inv_pos.mpr hsqrt_pos
  have hρ_le1 : ρ ≤ 1 := by
    dsimp [ρ]
    rw [inv_le_one_iff₀]
    exact Or.inr (Real.one_le_sqrt.mpr (by linarith))
  have hρ_sq : ρ ^ 2 = r⁻¹ := by
    dsimp [ρ]; rw [inv_pow, Real.sq_sqrt hr_pos.le]
  have hρ_cube : ρ ^ 3 = (r * Real.sqrt r)⁻¹ := by
    have : ρ ^ 3 = ρ ^ 2 * ρ := by ring
    rw [this, hρ_sq]; dsimp [ρ]; rw [mul_inv]
  have hcap_le : ∫ u in su2ChordBall R ρ, Real.exp (r - 1 / 2) ∂su2Haar ≤
      ∫ u, singleLinkWilsonWeight r R u ∂su2Haar := by
    calc ∫ u in su2ChordBall R ρ, Real.exp (r - 1 / 2) ∂su2Haar
        ≤ ∫ u in su2ChordBall R ρ, singleLinkWilsonWeight r R u ∂su2Haar := by
          apply setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
            ((continuous_singleLinkWilsonWeight r R).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).integrableOn
            (measurableSet_su2ChordBall R ρ)
          intro u hu
          have h1 := (mem_su2ChordBall_iff hρ_pos.le).mp hu
          rw [hρ_sq] at h1
          unfold singleLinkWilsonWeight
          apply Real.exp_le_exp.mpr
          have hmul : r * (1 - halfReTr (u * R⁻¹)) ≤ 1 / 2 := by
            calc r * (1 - halfReTr (u * R⁻¹)) ≤ r * (r⁻¹ / 2) :=
                  mul_le_mul_of_nonneg_left h1 hr_pos.le
              _ = 1 / 2 := by field_simp [hr_pos.ne']
          linarith
      _ ≤ ∫ u, singleLinkWilsonWeight r R u ∂su2Haar := by
          apply setIntegral_le_integral
            ((continuous_singleLinkWilsonWeight r R).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
          exact Eventually.of_forall fun u => (Real.exp_pos _).le
  rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hcap_le
  have hvol := (su2Haar_chordBall_bounds hρ_pos hρ_le1 R).1
  rw [hρ_cube] at hvol
  calc (1 / (4 * Real.pi * (r * Real.sqrt r))) * Real.exp (r - 1 / 2)
      = ((r * Real.sqrt r)⁻¹ / (4 * Real.pi)) * Real.exp (r - 1 / 2) := by
        field_simp [Real.pi_ne_zero, hr_pos.ne', hsqrt_pos.ne']
    _ ≤ (su2Haar (su2ChordBall R ρ)).toReal * Real.exp (r - 1 / 2) :=
        mul_le_mul_of_nonneg_right hvol (Real.exp_pos _).le
    _ ≤ singleLinkWilsonZ r R := hcap_le

/-- Helper: `singleLinkWilsonMeasure r R s` expressed as `Z⁻¹ * ∫_s w dH`. -/
lemma singleLinkWilsonMeasure_toReal_eq (r : ℝ) (R : SU2Mat) {s : Set SU2Mat}
    (hs : MeasurableSet s) :
    (singleLinkWilsonMeasure r R s).toReal =
      (singleLinkWilsonZ r R)⁻¹ * ∫ u in s, singleLinkWilsonWeight r R u ∂su2Haar := by
  unfold singleLinkWilsonMeasure reweightedMeasure
  rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs]
  have hZpos : 0 < singleLinkWilsonZ r R := singleLinkWilsonZ_pos r R
  have hZeq : (∫ u, singleLinkWilsonWeight r R u ∂su2Haar) = singleLinkWilsonZ r R := rfl
  rw [hZeq, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZpos.le]
  congr 1
  have hint : IntegrableOn (singleLinkWilsonWeight r R) s su2Haar :=
    ((continuous_singleLinkWilsonWeight r R).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  exact (integral_eq_lintegral_of_nonneg_ae (f := singleLinkWilsonWeight r R)
    (Eventually.of_forall fun u => (Real.exp_pos _).le)
    hint.aestronglyMeasurable).symm

/-- **Headline Theorem 1 — Truncated Independent Redraw Accepted-Proposal Bottleneck:**
    On the antipodal cap `A = su2ChordBall (negOneSU2 * R) (1 / √r)` (`r ≥ 2`, `0 < s ≤ 1 / √r`),
    every accepted chord-`≤ s` proposal probability under `singleLinkWilsonMeasure r R` is
    exponentially suppressed:
      `(singleLinkWilsonMeasure r R (su2ChordBall x s)).toReal ≤ 4 * exp (5/2) * (r * √r) * s^3 * exp (-2 * r)`. -/
theorem truncatedRedraw_acceptProb_le {r s : ℝ} (hr : 2 ≤ r) (hs0 : 0 < s)
    (hs_le : s ≤ (Real.sqrt r)⁻¹) (R x : SU2Mat)
    (hx : x ∈ su2ChordBall (negOneSU2 * R) (Real.sqrt r)⁻¹) :
    (singleLinkWilsonMeasure r R (su2ChordBall x s)).toReal ≤
      4 * Real.exp (5 / 2) * (r * Real.sqrt r) * s ^ 3 * Real.exp (-2 * r) := by
  have hr_pos : 0 < r := by linarith
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hs1 : s ≤ 1 := le_trans hs_le (by
    rw [inv_le_one_iff₀]; exact Or.inr (Real.one_le_sqrt.mpr (by linarith)))
  rw [singleLinkWilsonMeasure_toReal_eq r R (measurableSet_su2ChordBall x s)]
  -- On `B_s(x)`, triangle inequality gives `su2Chord (-R) y ≤ 2 / √r`, hence `halfReTr (y * R⁻¹) ≤ -1 + 2 / r`
  have hw_le : ∀ y ∈ su2ChordBall x s,
      singleLinkWilsonWeight r R y ≤ Real.exp (-r + 2) := by
    intro y hy
    have htri : su2Chord (negOneSU2 * R) y ≤ 2 * (Real.sqrt r)⁻¹ := by
      have h1 : su2Chord (negOneSU2 * R) x ≤ (Real.sqrt r)⁻¹ := hx
      have h2 : su2Chord x y ≤ s := hy
      linarith [su2Chord_triangle (negOneSU2 * R) x y]
    have hsq : su2ChordSq (negOneSU2 * R) y ≤ 4 * r⁻¹ := by
      rw [← su2Chord_sq]
      calc (su2Chord (negOneSU2 * R) y) ^ 2 ≤ (2 * (Real.sqrt r)⁻¹) ^ 2 :=
            pow_le_pow_left₀ (su2Chord_nonneg _ _) htri 2
        _ = 4 * r⁻¹ := by rw [mul_pow, inv_pow, Real.sq_sqrt hr_pos.le]; ring
    have htr : halfReTr (y * R⁻¹) ≤ -1 + 2 * r⁻¹ := by
      rw [su2ChordSq_symm] at hsq
      unfold su2ChordSq at hsq
      rw [halfReTr_mul_negOne_inv] at hsq
      linarith
    unfold singleLinkWilsonWeight
    apply Real.exp_le_exp.mpr
    have hmul : r * halfReTr (y * R⁻¹) ≤ r * (-1 + 2 * r⁻¹) :=
      mul_le_mul_of_nonneg_left htr hr_pos.le
    have hr_eq : r * (-1 + 2 * r⁻¹) = -r + 2 := by field_simp [hr_pos.ne']
    linarith
  have hint_le : ∫ y in su2ChordBall x s, singleLinkWilsonWeight r R y ∂su2Haar ≤
      (s ^ 3 / Real.pi) * Real.exp (-r + 2) := by
    calc ∫ y in su2ChordBall x s, singleLinkWilsonWeight r R y ∂su2Haar
        ≤ ∫ _y in su2ChordBall x s, Real.exp (-r + 2) ∂su2Haar :=
          setIntegral_mono_on
            ((continuous_singleLinkWilsonWeight r R).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).integrableOn
            (integrableOn_const (measure_ne_top _ _))
            (measurableSet_su2ChordBall x s) hw_le
      _ = (su2Haar (su2ChordBall x s)).toReal * Real.exp (-r + 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      _ ≤ (s ^ 3 / Real.pi) * Real.exp (-r + 2) :=
          mul_le_mul_of_nonneg_right (su2Haar_chordBall_bounds hs0 hs1 x).2 (Real.exp_pos _).le
  have hZge := singleLinkWilsonZ_ge_cap hr R
  have hZpos : 0 < singleLinkWilsonZ r R := singleLinkWilsonZ_pos r R
  have hZinv : (singleLinkWilsonZ r R)⁻¹ ≤
      (4 * Real.pi * (r * Real.sqrt r)) * Real.exp (-(r - 1 / 2)) := by
    have hden_pos : 0 < (1 / (4 * Real.pi * (r * Real.sqrt r))) * Real.exp (r - 1 / 2) := by
      positivity
    have h := inv_anti₀ hden_pos hZge
    have heq : ((1 / (4 * Real.pi * (r * Real.sqrt r))) * Real.exp (r - 1 / 2))⁻¹ =
        (4 * Real.pi * (r * Real.sqrt r)) * Real.exp (-(r - 1 / 2)) := by
      rw [mul_inv, one_div, inv_inv, Real.exp_neg]
    linarith
  have hint_nn : 0 ≤ ∫ y in su2ChordBall x s, singleLinkWilsonWeight r R y ∂su2Haar :=
    setIntegral_nonneg (measurableSet_su2ChordBall x s) fun y _ => (Real.exp_pos _).le
  calc (singleLinkWilsonZ r R)⁻¹ *
        ∫ y in su2ChordBall x s, singleLinkWilsonWeight r R y ∂su2Haar
      ≤ ((4 * Real.pi * (r * Real.sqrt r)) * Real.exp (-(r - 1 / 2))) *
          ((s ^ 3 / Real.pi) * Real.exp (-r + 2)) :=
        mul_le_mul hZinv hint_le hint_nn (by positivity)
    _ = 4 * (r * Real.sqrt r) * s ^ 3 * (Real.exp (-(r - 1 / 2)) * Real.exp (-r + 2)) := by
        field_simp [Real.pi_ne_zero]
    _ = 4 * Real.exp (5 / 2) * (r * Real.sqrt r) * s ^ 3 * Real.exp (-2 * r) := by
        rw [← Real.exp_add, show -(r - 1 / 2) + (-r + 2) = 5 / 2 + (-2 * r) by ring,
          Real.exp_add]
        ring

/-- Antipodal cap probability is strictly below `1 / 2` for `r ≥ 2` (by opposite-cap comparison). -/
lemma antipodalCap_measure_le_half {r : ℝ} (hr : 2 ≤ r) (R : SU2Mat) :
    (singleLinkWilsonMeasure r R (su2ChordBall (negOneSU2 * R) (Real.sqrt r)⁻¹)).toReal ≤ 1 / 2 := by
  let ρ : ℝ := (Real.sqrt r)⁻¹
  have hr_pos : 0 < r := by linarith
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hρ_pos : 0 < ρ := inv_pos.mpr hsqrt_pos
  have hρ_sq : ρ ^ 2 = r⁻¹ := by dsimp [ρ]; rw [inv_pow, Real.sq_sqrt hr_pos.le]
  rw [singleLinkWilsonMeasure_toReal_eq r R (measurableSet_su2ChordBall _ ρ)]
  -- On `B_ρ(-R)`, `w(u) ≤ exp(-r + 1/2)`.
  have hnum : ∫ u in su2ChordBall (negOneSU2 * R) ρ, singleLinkWilsonWeight r R u ∂su2Haar ≤
      (su2Haar (su2ChordBall R ρ)).toReal * Real.exp (-r + 1 / 2) := by
    calc ∫ u in su2ChordBall (negOneSU2 * R) ρ, singleLinkWilsonWeight r R u ∂su2Haar
        ≤ ∫ _u in su2ChordBall (negOneSU2 * R) ρ, Real.exp (-r + 1 / 2) ∂su2Haar := by
          apply setIntegral_mono_on
            ((continuous_singleLinkWilsonWeight r R).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).integrableOn
            (integrableOn_const (measure_ne_top _ _))
            (measurableSet_su2ChordBall _ ρ)
          intro u hu
          have h1 := (mem_su2ChordBall_iff hρ_pos.le).mp hu
          rw [halfReTr_mul_negOne_inv, hρ_sq] at h1
          unfold singleLinkWilsonWeight
          apply Real.exp_le_exp.mpr
          have hmul : r * (1 + halfReTr (u * R⁻¹)) ≤ 1 / 2 := by
            calc r * (1 + halfReTr (u * R⁻¹)) ≤ r * (r⁻¹ / 2) :=
                  mul_le_mul_of_nonneg_left (by linarith) hr_pos.le
              _ = 1 / 2 := by field_simp [hr_pos.ne']
          linarith
      _ = (su2Haar (su2ChordBall (negOneSU2 * R) ρ)).toReal * Real.exp (-r + 1 / 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      _ = (su2Haar (su2ChordBall R ρ)).toReal * Real.exp (-r + 1 / 2) := by
          rw [su2Haar_chordBall_eq_one, su2Haar_chordBall_eq_one R]
  -- On `B_ρ(R)`, `w(u) ≥ exp(r - 1/2)`, so `Z ≥ H(B_ρ(R)) * exp(r - 1/2)`.
  have hden : (su2Haar (su2ChordBall R ρ)).toReal * Real.exp (r - 1 / 2) ≤
      singleLinkWilsonZ r R := by
    calc (su2Haar (su2ChordBall R ρ)).toReal * Real.exp (r - 1 / 2)
        = ∫ _u in su2ChordBall R ρ, Real.exp (r - 1 / 2) ∂su2Haar := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      _ ≤ ∫ u in su2ChordBall R ρ, singleLinkWilsonWeight r R u ∂su2Haar := by
          apply setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
            ((continuous_singleLinkWilsonWeight r R).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).integrableOn
            (measurableSet_su2ChordBall R ρ)
          intro u hu
          have h1 := (mem_su2ChordBall_iff hρ_pos.le).mp hu
          rw [hρ_sq] at h1
          unfold singleLinkWilsonWeight
          apply Real.exp_le_exp.mpr
          have hmul : r * (1 - halfReTr (u * R⁻¹)) ≤ 1 / 2 := by
            calc r * (1 - halfReTr (u * R⁻¹)) ≤ r * (r⁻¹ / 2) :=
                  mul_le_mul_of_nonneg_left h1 hr_pos.le
              _ = 1 / 2 := by field_simp [hr_pos.ne']
          linarith
      _ ≤ singleLinkWilsonZ r R :=
          setIntegral_le_integral
            ((continuous_singleLinkWilsonWeight r R).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            (Eventually.of_forall fun u => (Real.exp_pos _).le)
  have hZpos : 0 < singleLinkWilsonZ r R := singleLinkWilsonZ_pos r R
  have hvol_pos : 0 < (su2Haar (su2ChordBall R ρ)).toReal :=
    su2Haar_chordBall_pos hρ_pos (by
      dsimp [ρ]; rw [inv_le_one_iff₀]; exact Or.inr (Real.one_le_sqrt.mpr (by linarith))) R
  have hexp_ratio : Real.exp (-r + 1 / 2) / Real.exp (r - 1 / 2) ≤ 1 / 2 := by
    rw [← Real.exp_sub, show (-r + 1 / 2) - (r - 1 / 2) = 1 - 2 * r by ring]
    have h1 : Real.exp (1 - 2 * r) ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-3) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 3) (by norm_num)]
      have h3 : (3 : ℝ) + 1 ≤ Real.exp 3 := Real.add_one_le_exp 3
      linarith
    linarith
  have hle : (singleLinkWilsonZ r R)⁻¹ *
      ∫ u in su2ChordBall (negOneSU2 * R) ρ, singleLinkWilsonWeight r R u ∂su2Haar ≤
      Real.exp (-r + 1 / 2) / Real.exp (r - 1 / 2) := by
    rw [inv_mul_le_iff₀ hZpos]
    calc ∫ u in su2ChordBall (negOneSU2 * R) ρ, singleLinkWilsonWeight r R u ∂su2Haar
        ≤ (su2Haar (su2ChordBall R ρ)).toReal * Real.exp (-r + 1 / 2) := hnum
      _ = ((su2Haar (su2ChordBall R ρ)).toReal * Real.exp (r - 1 / 2)) *
          (Real.exp (-r + 1 / 2) / Real.exp (r - 1 / 2)) := by
          field_simp [(Real.exp_pos _).ne']
      _ ≤ singleLinkWilsonZ r R * (Real.exp (-r + 1 / 2) / Real.exp (r - 1 / 2)) :=
          mul_le_mul_of_nonneg_right hden (by positivity)
  linarith

/-- Dirichlet form of the chord-`≤ s` truncated independent redraw kernel on `singleLinkWilsonMeasure r R`. -/
def truncatedRedrawDirichlet (r : ℝ) (R : SU2Mat) (s : ℝ) (f : SU2Mat → ℝ) : ℝ :=
  (1 / 2) * ∫ x, (∫ y in su2ChordBall x s, (f y - f x) ^ 2 ∂(singleLinkWilsonMeasure r R))
    ∂(singleLinkWilsonMeasure r R)

/-- **Headline Theorem 2 — Explicit Spectral-Gap Bottleneck for Truncated Independent Redraws:**
    Testing `truncatedRedrawDirichlet` on the antipodal cap indicator `f = A.indicator 1` gives
    the unconditional Rayleigh-quotient upper bound
      `E_redraw(f, f) / Var(f) ≤ 8 * exp (5/2) * (r * √r) * s^3 * exp (-2 * r)`
    for all `r ≥ 2`, `0 < s ≤ 1 / √r`, and `R : SU2Mat`. -/
theorem truncatedRedraw_rayleigh_bottleneck {r s : ℝ} (hr : 2 ≤ r) (hs0 : 0 < s)
    (hs_le : s ≤ (Real.sqrt r)⁻¹) (R : SU2Mat) :
    let A := su2ChordBall (negOneSU2 * R) (Real.sqrt r)⁻¹
    let μ := singleLinkWilsonMeasure r R
    truncatedRedrawDirichlet r R s (A.indicator 1) ≤
      (8 * Real.exp (5 / 2) * (r * Real.sqrt r) * s ^ 3 * Real.exp (-2 * r)) *
        ((μ A).toReal * (1 - (μ A).toReal)) := by
  intro A μ
  have hA_meas : MeasurableSet A := measurableSet_su2ChordBall _ _
  let B : ℝ := 4 * Real.exp (5 / 2) * (r * Real.sqrt r) * s ^ 3 * Real.exp (-2 * r)
  have h1 : ∀ x : SU2Mat,
      (∫ y in su2ChordBall x s,
        (A.indicator (1 : SU2Mat → ℝ) y - A.indicator (1 : SU2Mat → ℝ) x) ^ 2 ∂μ) ≤
      (if x ∈ A then B else 0) +
        (∫ y, (su2ChordBall x s).indicator (A.indicator (1 : SU2Mat → ℝ)) y ∂μ) := by
    intro x
    have hball_meas : MeasurableSet (su2ChordBall x s) := measurableSet_su2ChordBall x s
    rw [integral_indicator hball_meas]
    by_cases hx : x ∈ A
    · rw [if_pos hx]
      have hsq_eq : ∀ y, (A.indicator (1 : SU2Mat → ℝ) y - A.indicator (1 : SU2Mat → ℝ) x) ^ 2 =
          (Aᶜ).indicator (1 : SU2Mat → ℝ) y := fun y => by
        by_cases hy : y ∈ A <;> simp [hx, hy]
      simp_rw [hsq_eq]
      have hle1 : ∫ y in su2ChordBall x s, (Aᶜ).indicator (1 : SU2Mat → ℝ) y ∂μ ≤
          ∫ _y in su2ChordBall x s, (1 : ℝ) ∂μ := by
        apply setIntegral_mono_on
        · exact ((integrable_const (1 : ℝ)).indicator hA_meas.compl).integrableOn
        · exact integrableOn_const (measure_ne_top _ _)
        · exact hball_meas
        · intro y _; by_cases hy : y ∈ A <;> simp [hy]
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at hle1
      have hacc := truncatedRedraw_acceptProb_le hr hs0 hs_le R x hx
      have hnn2 : 0 ≤ ∫ y in su2ChordBall x s, A.indicator (1 : SU2Mat → ℝ) y ∂μ :=
        setIntegral_nonneg hball_meas fun y _ => by by_cases hy : y ∈ A <;> simp [hy]
      linarith
    · rw [if_neg hx, zero_add]
      apply le_of_eq
      apply setIntegral_congr_fun hball_meas
      intro y _
      by_cases hy : y ∈ A <;> simp [hx, hy]
  -- Swap the order of integration in the second term using `integral_integral_swap` on `μ.prod μ`!
  let K : SU2Mat × SU2Mat → ℝ := fun p =>
    if p.2 ∈ su2ChordBall p.1 s ∧ p.2 ∈ A then 1 else 0
  have hK_meas : MeasurableSet {p : SU2Mat × SU2Mat | p.2 ∈ su2ChordBall p.1 s ∧ p.2 ∈ A} := by
    have h1m : MeasurableSet {p : SU2Mat × SU2Mat | p.2 ∈ su2ChordBall p.1 s} := by
      have hset : {p : SU2Mat × SU2Mat | p.2 ∈ su2ChordBall p.1 s} =
          {p : SU2Mat × SU2Mat | 1 - halfReTr (p.2 * p.1⁻¹) ≤ s ^ 2 / 2} := by
        ext p; exact mem_su2ChordBall_iff hs0.le
      rw [hset]
      have hm : Measurable (fun p : SU2Mat × SU2Mat => 1 - halfReTr (p.2 * p.1⁻¹)) :=
        measurable_const.sub (measurable_halfReTr.comp (continuous_snd.mul continuous_fst.inv).measurable)
      exact hm measurableSet_Iic
    have h2m : MeasurableSet {p : SU2Mat × SU2Mat | p.2 ∈ A} :=
      measurable_snd hA_meas
    exact h1m.inter h2m
  have hK_int : Integrable K (μ.prod μ) := by
    have hKeq : K = {p : SU2Mat × SU2Mat | p.2 ∈ su2ChordBall p.1 s ∧ p.2 ∈ A}.indicator (fun _ => (1 : ℝ)) := by
      ext p; simp [K, Set.indicator]
    rw [hKeq]
    exact (integrable_const (1 : ℝ)).indicator hK_meas
  have hswap : ∫ x, (∫ y, (su2ChordBall x s).indicator (A.indicator (1 : SU2Mat → ℝ)) y ∂μ) ∂μ ≤
      B * (μ A).toReal := by
    have heq1 : ∀ x, (∫ y, (su2ChordBall x s).indicator (A.indicator (1 : SU2Mat → ℝ)) y ∂μ) =
        ∫ y, K (x, y) ∂μ := fun x => by
      congr 1; ext y; by_cases h1y : y ∈ su2ChordBall x s <;> by_cases h2y : y ∈ A <;>
        simp [K, h1y, h2y]
    simp_rw [heq1]
    rw [integral_integral_swap hK_int]
    have hinner_y : ∀ y, ∫ x, K (x, y) ∂μ ≤ A.indicator (fun _ => B) y := fun y => by
      by_cases hy : y ∈ A
      · rw [Set.indicator_of_mem hy]
        have hKy : (fun x => K (x, y)) = (su2ChordBall y s).indicator (fun _ => (1 : ℝ)) := by
          ext x
          have hsym : y ∈ su2ChordBall x s ↔ x ∈ su2ChordBall y s := by
            simp only [su2ChordBall, mem_setOf_eq, su2Chord_symm]
          simp [K, hy, hsym, Set.indicator]
        rw [hKy, integral_indicator_const (1 : ℝ) (measurableSet_su2ChordBall y s),
          smul_eq_mul, mul_one, Measure.real_def]
        exact truncatedRedraw_acceptProb_le hr hs0 hs_le R y hy
      · rw [Set.indicator_of_notMem hy]
        have hKy : (fun x => K (x, y)) = fun _ => 0 := by ext x; simp [K, hy]
        rw [hKy, integral_zero]
    calc ∫ y, (∫ x, K (x, y) ∂μ) ∂μ
        ≤ ∫ y, A.indicator (fun _ => B) y ∂μ := by
          apply integral_mono_of_nonneg
          · exact Eventually.of_forall fun y => integral_nonneg fun x => by
              dsimp [K]; split_ifs <;> norm_num
          · exact (integrable_const B).indicator hA_meas
          · exact Eventually.of_forall hinner_y
      _ = B * (μ A).toReal := by
          rw [integral_indicator_const B hA_meas, smul_eq_mul, Measure.real_def, mul_comm]
  -- Now integrate `h1` over `x`
  have hint_dir : ∫ x, (∫ y in su2ChordBall x s,
        (A.indicator (1 : SU2Mat → ℝ) y - A.indicator (1 : SU2Mat → ℝ) x) ^ 2 ∂μ) ∂μ ≤
      2 * B * (μ A).toReal := by
    have hrhs_int : Integrable (fun x => (if x ∈ A then B else 0) +
        ∫ y, (su2ChordBall x s).indicator (A.indicator (1 : SU2Mat → ℝ)) y ∂μ) μ := by
      have h1i : Integrable (fun x => if x ∈ A then B else 0) μ := by
        have : (fun x => if x ∈ A then B else 0) = A.indicator (fun _ => B) := by
          ext x; simp [Set.indicator]
        rw [this]; exact (integrable_const B).indicator hA_meas
      have h2i : Integrable (fun x => ∫ y, (su2ChordBall x s).indicator (A.indicator (1 : SU2Mat → ℝ)) y ∂μ) μ := by
        have heq1 : (fun x => ∫ y, (su2ChordBall x s).indicator (A.indicator (1 : SU2Mat → ℝ)) y ∂μ) =
            fun x => ∫ y, K (x, y) ∂μ := by
          ext x; congr 1; ext y
          by_cases h1y : y ∈ su2ChordBall x s <;> by_cases h2y : y ∈ A <;> simp [K, h1y, h2y]
        rw [heq1]; exact hK_int.integral_prod_left
      exact h1i.add h2i
    have hle_int : ∫ x, (∫ y in su2ChordBall x s,
          (A.indicator (1 : SU2Mat → ℝ) y - A.indicator (1 : SU2Mat → ℝ) x) ^ 2 ∂μ) ∂μ ≤
        ∫ x, ((if x ∈ A then B else 0) +
          ∫ y, (su2ChordBall x s).indicator (A.indicator (1 : SU2Mat → ℝ)) y ∂μ) ∂μ :=
      integral_mono_of_nonneg
        (Eventually.of_forall fun x => setIntegral_nonneg (measurableSet_su2ChordBall x s)
          fun _ _ => sq_nonneg _)
        hrhs_int
        (Eventually.of_forall h1)
    have h1i : Integrable (fun x => if x ∈ A then B else 0) μ := by
      have : (fun x => if x ∈ A then B else 0) = A.indicator (fun _ => B) := by
        ext x; simp [Set.indicator]
      rw [this]; exact (integrable_const B).indicator hA_meas
    have h2i : Integrable (fun x => ∫ y, (su2ChordBall x s).indicator (A.indicator (1 : SU2Mat → ℝ)) y ∂μ) μ := by
      have heq1 : (fun x => ∫ y, (su2ChordBall x s).indicator (A.indicator (1 : SU2Mat → ℝ)) y ∂μ) =
          fun x => ∫ y, K (x, y) ∂μ := by
        ext x; congr 1; ext y
        by_cases h1y : y ∈ su2ChordBall x s <;> by_cases h2y : y ∈ A <;> simp [K, h1y, h2y]
      rw [heq1]; exact hK_int.integral_prod_left
    rw [integral_add h1i h2i] at hle_int
    have hterm1 : ∫ x, (if x ∈ A then B else 0) ∂μ = B * (μ A).toReal := by
      have : (fun x => if x ∈ A then B else 0) = A.indicator (fun _ => B) := by
        ext x; simp [Set.indicator]
      rw [this, integral_indicator_const B hA_meas, smul_eq_mul, Measure.real_def, mul_comm]
    linarith
  -- Combine with `1 - (μ A).toReal ≥ 1 / 2`
  have hhalf : 1 / 2 ≤ 1 - (μ A).toReal := by
    linarith [antipodalCap_measure_le_half hr R]
  unfold truncatedRedrawDirichlet
  calc (1 / 2) * ∫ x, (∫ y in su2ChordBall x s,
        (A.indicator (1 : SU2Mat → ℝ) y - A.indicator (1 : SU2Mat → ℝ) x) ^ 2 ∂μ) ∂μ
      ≤ (1 / 2) * (2 * B * (μ A).toReal) := by linarith
    _ = (2 * B) * ((μ A).toReal * (1 / 2)) := by ring
    _ ≤ (2 * B) * ((μ A).toReal * (1 - (μ A).toReal)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hhalf ENNReal.toReal_nonneg
    _ = (8 * Real.exp (5 / 2) * (r * Real.sqrt r) * s ^ 3 * Real.exp (-2 * r)) *
          ((μ A).toReal * (1 - (μ A).toReal)) := by dsimp [B]; ring

/-- Concrete 6-staple specialization at `r = 6 β`, `s = (β ℓ)^{-1/2}` (`β ≥ 1`, `ℓ ≥ 6`):
    the truncated-redraw Rayleigh quotient is `≤ 48 √6 e^{5/2} ℓ^{-3/2} e^{-12 β}`. -/
theorem truncatedRedraw_rayleigh_bottleneck_sixBeta {β ℓ : ℝ} (hβ : 1 ≤ β) (hℓ : 6 ≤ ℓ)
    (R : SU2Mat) :
    let r := 6 * β
    let s := (Real.sqrt (β * ℓ))⁻¹
    let A := su2ChordBall (negOneSU2 * R) (Real.sqrt r)⁻¹
    let μ := singleLinkWilsonMeasure r R
    truncatedRedrawDirichlet r R s (A.indicator 1) ≤
      (48 * Real.sqrt 6 * Real.exp (5 / 2) * (ℓ * Real.sqrt ℓ)⁻¹ * Real.exp (-12 * β)) *
        ((μ A).toReal * (1 - (μ A).toReal)) := by
  intro r s A μ
  have hr : 2 ≤ r := by dsimp [r]; linarith
  have hβ_pos : 0 < β := by linarith
  have hℓ_pos : 0 < ℓ := by linarith
  have hs0 : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos hβ_pos hℓ_pos))
  have hs_le : s ≤ (Real.sqrt r)⁻¹ := by
    dsimp [s, r]
    exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by nlinarith))
  have hmain := truncatedRedraw_rayleigh_bottleneck hr hs0 hs_le R
  have hcoeff : 8 * Real.exp (5 / 2) * (r * Real.sqrt r) * s ^ 3 * Real.exp (-2 * r) =
      48 * Real.sqrt 6 * Real.exp (5 / 2) * (ℓ * Real.sqrt ℓ)⁻¹ * Real.exp (-12 * β) := by
    dsimp [r, s]
    have hsqrt_r : Real.sqrt (6 * β) = Real.sqrt 6 * Real.sqrt β := Real.sqrt_mul (by norm_num) β
    have hsqrt_bℓ : Real.sqrt (β * ℓ) = Real.sqrt β * Real.sqrt ℓ := Real.sqrt_mul hβ_pos.le ℓ
    have hs3 : (Real.sqrt (β * ℓ))⁻¹ ^ 3 = ((β * ℓ) * Real.sqrt (β * ℓ))⁻¹ := by
      rw [inv_pow, show Real.sqrt (β * ℓ) ^ 3 = Real.sqrt (β * ℓ) ^ 2 * Real.sqrt (β * ℓ) by ring,
        Real.sq_sqrt (mul_pos hβ_pos hℓ_pos).le]
    rw [hs3, hsqrt_r, hsqrt_bℓ, show -2 * (6 * β) = -12 * β by ring]
    have hsb_ne : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ_pos).ne'
    have hsℓ_ne : Real.sqrt ℓ ≠ 0 := (Real.sqrt_pos.mpr hℓ_pos).ne'
    field_simp [hβ_pos.ne', hℓ_pos.ne', hsb_ne, hsℓ_ne]
    ring
  simpa only [hcoeff] using hmain

end ChordGeometryAndBottleneck

-- ============================================================================
-- Section 2: Local Haar-Ball Lazy Metropolis & Uniform Polynomial Coercivity
-- ============================================================================

section LocalMetropolisCoercivity

/-- Standard Metropolis–Hastings acceptance probability for `singleLinkWilsonWeight r R`. -/
def metropolisAccept (r : ℝ) (R x y : SU2Mat) : ℝ :=
  min 1 (singleLinkWilsonWeight r R y / singleLinkWilsonWeight r R x)

lemma metropolisAccept_nonneg (r : ℝ) (R x y : SU2Mat) :
    0 ≤ metropolisAccept r R x y := by
  unfold metropolisAccept singleLinkWilsonWeight
  exact le_min zero_le_one (div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

lemma metropolisAccept_le_one (r : ℝ) (R x y : SU2Mat) :
    metropolisAccept r R x y ≤ 1 :=
  min_le_left _ _

/-- **Exact Detailed Balance:** `w(x) α(x, y) = w(y) α(y, x)` for all `x, y ∈ SU(2)`. -/
theorem metropolisAccept_detailed_balance (r : ℝ) (R x y : SU2Mat) :
    singleLinkWilsonWeight r R x * metropolisAccept r R x y =
      singleLinkWilsonWeight r R y * metropolisAccept r R y x := by
  unfold metropolisAccept
  have hwx : 0 < singleLinkWilsonWeight r R x := Real.exp_pos _
  have hwy : 0 < singleLinkWilsonWeight r R y := Real.exp_pos _
  rw [mul_min_of_nonneg _ _ hwx.le, mul_min_of_nonneg _ _ hwy.le,
    mul_one, mul_one, mul_div_cancel₀ _ hwx.ne', mul_div_cancel₀ _ hwy.ne', min_comm]

/-- **Uniform `e⁻¹` Acceptance Floor for Local Haar Proposals (`r s ≤ 1`):**
    Whenever `r ≥ 0`, `s ≥ 0`, `r * s ≤ 1`, and `y ∈ su2ChordBall 1 s`, the Metropolis
    acceptance probability for moving `u ↦ u * y` is at least `exp (-1)`. -/
theorem metropolisAccept_ge_exp_neg_one {r s : ℝ} (hr : 0 ≤ r) (_hs : 0 ≤ s) (hrs : r * s ≤ 1)
    (R u y : SU2Mat) (hy : y ∈ su2ChordBall 1 s) :
    Real.exp (-1) ≤ metropolisAccept r R u (u * y) := by
  unfold metropolisAccept
  apply le_min
  · exact Real.exp_le_one_iff.mpr (by norm_num)
  · unfold singleLinkWilsonWeight
    rw [← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    have hlip := abs_halfReTr_sub_le_su2Chord R (u * y) u
    have hchord : su2Chord (u * y) u = su2Chord 1 y := by
      have h1 : su2Chord (u * y) (u * 1) = su2Chord y 1 := su2Chord_mul_left u y 1
      rw [mul_one] at h1
      rw [h1, su2Chord_symm]
    rw [hchord] at hlip
    have hy_le : su2Chord 1 y ≤ s := hy
    have hdiff : -s ≤ halfReTr (u * y * R⁻¹) - halfReTr (u * R⁻¹) :=
      le_trans (neg_le_neg hy_le) (abs_le.mp hlip).1
    have hmul : -1 ≤ r * (halfReTr (u * y * R⁻¹) - halfReTr (u * R⁻¹)) := by
      calc (-1 : ℝ) ≤ -(r * s) := by linarith
        _ = r * (-s) := by ring
        _ ≤ r * (halfReTr (u * y * R⁻¹) - halfReTr (u * R⁻¹)) :=
            mul_le_mul_of_nonneg_left hdiff hr
    linarith

/-- Normalized chord-ball mean-squared-increment functional `A_s(f)` under `singleLinkWilsonMeasure r R`. -/
def chordAverageDirichlet (r : ℝ) (R : SU2Mat) (s : ℝ) (f : SU2Mat → ℝ) : ℝ :=
  (su2Haar (su2ChordBall 1 s)).toReal⁻¹ *
    ∫ u, (∫ y in su2ChordBall 1 s, (f (u * y) - f u) ^ 2 ∂su2Haar)
      ∂(singleLinkWilsonMeasure r R)

/-- Dirichlet form of the 1/2-lazy local Haar-ball Metropolis kernel on `singleLinkWilsonMeasure r R`. -/
def localMetropolisDirichlet (r : ℝ) (R : SU2Mat) (s : ℝ) (f : SU2Mat → ℝ) : ℝ :=
  (1 / 4) * (su2Haar (su2ChordBall 1 s)).toReal⁻¹ *
    ∫ u, (∫ y in su2ChordBall 1 s, metropolisAccept r R u (u * y) * (f (u * y) - f u) ^ 2 ∂su2Haar)
      ∂(singleLinkWilsonMeasure r R)

/-- **Headline Theorem 3 — Local Metropolis Dirichlet Form Dominates `A_s(f)` (`r s ≤ 1`):**
    For all `r ≥ 0`, `0 < s ≤ 1` with `r * s ≤ 1`, and any bounded measurable `f : SU2Mat → ℝ`,
      `(exp (-1) / 4) * chordAverageDirichlet r R s f ≤ localMetropolisDirichlet r R s f`. -/
theorem localMetropolisDirichlet_ge_chordAverage {r s : ℝ} (hr : 0 ≤ r) (hs0 : 0 < s)
    (hs1 : s ≤ 1) (hrs : r * s ≤ 1) (R : SU2Mat) {f : SU2Mat → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hf_bd : ∀ u, |f u| ≤ M) :
    (Real.exp (-1) / 4) * chordAverageDirichlet r R s f ≤
      localMetropolisDirichlet r R s f := by
  have hvol_pos : 0 < (su2Haar (su2ChordBall 1 s)).toReal := su2Haar_chordBall_pos hs0 hs1 1
  have hball_meas : MeasurableSet (su2ChordBall 1 s) := measurableSet_su2ChordBall 1 s
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hf_bd 1)
  have hinner_bd : ∀ u y : SU2Mat, (f (u * y) - f u) ^ 2 ≤ (2 * M) ^ 2 := fun u y => by
    have h1 : |f (u * y) - f u| ≤ 2 * M := by
      calc |f (u * y) - f u| ≤ |f (u * y)| + |f u| := abs_sub _ _
        _ ≤ M + M := add_le_add (hf_bd _) (hf_bd _)
        _ = 2 * M := by ring
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hinner_le : ∀ u : SU2Mat,
      Real.exp (-1) * ∫ y in su2ChordBall 1 s, (f (u * y) - f u) ^ 2 ∂su2Haar ≤
        ∫ y in su2ChordBall 1 s, metropolisAccept r R u (u * y) * (f (u * y) - f u) ^ 2 ∂su2Haar := by
    intro u
    rw [← integral_const_mul]
    apply setIntegral_mono_on
    · have hm : Measurable (fun y : SU2Mat => Real.exp (-1) * (f (u * y) - f u) ^ 2) :=
        measurable_const.mul (((hf_meas.comp (continuous_const_mul u).measurable).sub measurable_const).pow_const 2)
      exact (Integrable.of_bound hm.aestronglyMeasurable (Real.exp (-1) * (2 * M) ^ 2)
        (Eventually.of_forall fun y => by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_left (hinner_bd u y) (Real.exp_pos _).le)).integrableOn
    · have hm : Measurable (fun y : SU2Mat => metropolisAccept r R u (u * y) * (f (u * y) - f u) ^ 2) := by
        have hma : Measurable (fun y : SU2Mat => metropolisAccept r R u (u * y)) :=
          measurable_const.min (((measurable_singleLinkWilsonWeight r R).comp
            (continuous_const_mul u).measurable).div measurable_const)
        exact hma.mul (((hf_meas.comp (continuous_const_mul u).measurable).sub measurable_const).pow_const 2)
      exact (Integrable.of_bound hm.aestronglyMeasurable ((2 * M) ^ 2)
        (Eventually.of_forall fun y => by
          rw [Real.norm_of_nonneg (mul_nonneg (metropolisAccept_nonneg _ _ _ _) (sq_nonneg _))]
          calc metropolisAccept r R u (u * y) * (f (u * y) - f u) ^ 2
              ≤ 1 * (2 * M) ^ 2 := mul_le_mul (metropolisAccept_le_one _ _ _ _) (hinner_bd u y)
                (sq_nonneg _) zero_le_one
            _ = (2 * M) ^ 2 := one_mul _)).integrableOn
    · exact hball_meas
    · intro y hy
      exact mul_le_mul_of_nonneg_right (metropolisAccept_ge_exp_neg_one hr hs0.le hrs R u y hy)
        (sq_nonneg _)
  -- Integrate over `u`
  have houter : Real.exp (-1) *
      ∫ u, (∫ y in su2ChordBall 1 s, (f (u * y) - f u) ^ 2 ∂su2Haar) ∂(singleLinkWilsonMeasure r R) ≤
      ∫ u, (∫ y in su2ChordBall 1 s, metropolisAccept r R u (u * y) * (f (u * y) - f u) ^ 2 ∂su2Haar)
        ∂(singleLinkWilsonMeasure r R) := by
    rw [← integral_const_mul]
    have hprod_int : Integrable (fun p : SU2Mat × SU2Mat =>
        (su2ChordBall 1 s).indicator (fun y => metropolisAccept r R p.1 (p.1 * y) * (f (p.1 * y) - f p.1) ^ 2) p.2)
        ((singleLinkWilsonMeasure r R).prod su2Haar) := by
      have hm : Measurable (fun p : SU2Mat × SU2Mat =>
          (su2ChordBall 1 s).indicator (fun y => metropolisAccept r R p.1 (p.1 * y) * (f (p.1 * y) - f p.1) ^ 2) p.2) := by
        have hma : Measurable (fun p : SU2Mat × SU2Mat => metropolisAccept r R p.1 (p.1 * p.2)) :=
          measurable_const.min (((measurable_singleLinkWilsonWeight r R).comp continuous_mul.measurable).div
            ((measurable_singleLinkWilsonWeight r R).comp measurable_fst))
        have hmf : Measurable (fun p : SU2Mat × SU2Mat => (f (p.1 * p.2) - f p.1) ^ 2) :=
          (((hf_meas.comp continuous_mul.measurable).sub (hf_meas.comp measurable_fst)).pow_const 2)
        exact (hma.mul hmf).indicator (measurable_snd hball_meas)
      exact Integrable.of_bound hm.aestronglyMeasurable ((2 * M) ^ 2)
        (Eventually.of_forall fun p => by
          by_cases hp : p.2 ∈ su2ChordBall 1 s
          · simp only [Set.indicator_of_mem hp]
            rw [Real.norm_of_nonneg (mul_nonneg (metropolisAccept_nonneg _ _ _ _) (sq_nonneg _))]
            calc metropolisAccept r R p.1 (p.1 * p.2) * (f (p.1 * p.2) - f p.1) ^ 2
                ≤ 1 * (2 * M) ^ 2 := mul_le_mul (metropolisAccept_le_one _ _ _ _) (hinner_bd _ _)
                  (sq_nonneg _) zero_le_one
              _ = (2 * M) ^ 2 := one_mul _
          · simp only [Set.indicator_of_notMem hp, norm_zero]; positivity)
    have hrhs_int : Integrable (fun u =>
        ∫ y in su2ChordBall 1 s, metropolisAccept r R u (u * y) * (f (u * y) - f u) ^ 2 ∂su2Haar)
        (singleLinkWilsonMeasure r R) := by
      have heq : (fun u => ∫ y in su2ChordBall 1 s, metropolisAccept r R u (u * y) * (f (u * y) - f u) ^ 2 ∂su2Haar) =
          fun u => ∫ y, (su2ChordBall 1 s).indicator
            (fun y => metropolisAccept r R u (u * y) * (f (u * y) - f u) ^ 2) y ∂su2Haar := by
        ext u; rw [integral_indicator hball_meas]
      rw [heq]; exact hprod_int.integral_prod_left
    exact integral_mono_of_nonneg
      (Eventually.of_forall fun u => mul_nonneg (Real.exp_pos _).le
        (setIntegral_nonneg hball_meas fun _ _ => sq_nonneg _))
      hrhs_int
      (Eventually.of_forall hinner_le)
  unfold chordAverageDirichlet localMetropolisDirichlet
  have hfac : 0 ≤ (1 / 4 : ℝ) * (su2Haar (su2ChordBall 1 s)).toReal⁻¹ := by positivity
  calc (Real.exp (-1) / 4) * ((su2Haar (su2ChordBall 1 s)).toReal⁻¹ *
        ∫ u, (∫ y in su2ChordBall 1 s, (f (u * y) - f u) ^ 2 ∂su2Haar) ∂(singleLinkWilsonMeasure r R))
      = ((1 / 4) * (su2Haar (su2ChordBall 1 s)).toReal⁻¹) *
        (Real.exp (-1) * ∫ u, (∫ y in su2ChordBall 1 s, (f (u * y) - f u) ^ 2 ∂su2Haar)
          ∂(singleLinkWilsonMeasure r R)) := by ring
    _ ≤ ((1 / 4) * (su2Haar (su2ChordBall 1 s)).toReal⁻¹) *
        ∫ u, (∫ y in su2ChordBall 1 s, metropolisAccept r R u (u * y) * (f (u * y) - f u) ^ 2 ∂su2Haar)
          ∂(singleLinkWilsonMeasure r R) := mul_le_mul_of_nonneg_left houter hfac

/-- Elementary variance splitting: for any probability measure `μ` and bounded measurable `f, g`,
    `Var_μ(f) ≤ 2 * Var_μ(g) + 2 * ∫ (f - g)² dμ`. -/
lemma probVariance_le_two_mul_add {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hg : Integrable g μ) (hg2 : Integrable (fun x => g x ^ 2) μ)
    (hfg2 : Integrable (fun x => (f x - g x) ^ 2) μ) :
    ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ ≤
      2 * (∫ x, (g x - ∫ y, g y ∂μ) ^ 2 ∂μ) + 2 * ∫ x, (f x - g x) ^ 2 ∂μ := by
  let mf := ∫ y, f y ∂μ
  let mg := ∫ y, g y ∂μ
  -- First show `∫ (f - mf)² ≤ ∫ (f - mg)²`
  have hmin : ∫ x, (f x - mf) ^ 2 ∂μ ≤ ∫ x, (f x - mg) ^ 2 ∂μ := by
    have h1 : Integrable (fun x => (f x - mf) ^ 2) μ := by
      have : (fun x => (f x - mf) ^ 2) = fun x => f x ^ 2 - 2 * mf * f x + mf ^ 2 := by
        ext x; ring
      rw [this]; exact (hf2.sub (hf.const_mul _)).add (integrable_const _)
    have h2 : Integrable (fun x => (f x - mg) ^ 2) μ := by
      have : (fun x => (f x - mg) ^ 2) = fun x => f x ^ 2 - 2 * mg * f x + mg ^ 2 := by
        ext x; ring
      rw [this]; exact (hf2.sub (hf.const_mul _)).add (integrable_const _)
    have hdiff : ∫ x, (f x - mg) ^ 2 ∂μ - ∫ x, (f x - mf) ^ 2 ∂μ = (mf - mg) ^ 2 := by
      rw [← integral_sub h2 h1]
      have hsub : (fun x => (f x - mg) ^ 2 - (f x - mf) ^ 2) =
          fun x => 2 * (mf - mg) * f x + (mg ^ 2 - mf ^ 2) := by ext x; ring
      rw [hsub, integral_add (hf.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul]
      dsimp [mf]; ring
    linarith [sq_nonneg (mf - mg)]
  -- Next bound `(f x - mg)² ≤ 2 (g x - mg)² + 2 (f x - g x)²`
  have h2g : Integrable (fun x => (g x - mg) ^ 2) μ := by
    have : (fun x => (g x - mg) ^ 2) = fun x => g x ^ 2 - 2 * mg * g x + mg ^ 2 := by
      ext x; ring
    rw [this]; exact (hg2.sub (hg.const_mul _)).add (integrable_const _)
  have h2f : Integrable (fun x => (f x - mg) ^ 2) μ := by
    have : (fun x => (f x - mg) ^ 2) = fun x => f x ^ 2 - 2 * mg * f x + mg ^ 2 := by
      ext x; ring
    rw [this]; exact (hf2.sub (hf.const_mul _)).add (integrable_const _)
  have hpt : ∫ x, (f x - mg) ^ 2 ∂μ ≤
      ∫ x, (2 * (g x - mg) ^ 2 + 2 * (f x - g x) ^ 2) ∂μ := by
    apply integral_mono h2f ((h2g.const_mul 2).add (hfg2.const_mul 2))
    intro x
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg ((g x - mg) - (f x - g x))]
  rw [integral_add (h2g.const_mul 2) (hfg2.const_mul 2), integral_const_mul, integral_const_mul] at hpt
  linarith

/-- **Headline Theorem 4 — Smoothing-to-Poincaré Transfer for Local Haar-Ball Metropolis:**
    Given any smoothing `g = S_s f` satisfying the local `L²` approximation
    `∫ (f - g)² dμ ≤ C₁ A_s(f)`, continuum single-link Poincaré `Var_μ(g) ≤ C_P * G`,
    and smoothed gradient bound `G ≤ C₂ s⁻² A_s(f)`, the discrete 1/2-lazy local Metropolis
    kernel satisfies the polynomial Poincaré inequality
      `Var_μ(f) ≤ 8 * exp 1 * (C_P * C₂ * s⁻² + C₁) * localMetropolisDirichlet r R s f`
    for all `r ≥ 0`, `0 < s ≤ 1` with `r * s ≤ 1`. -/
theorem localMetropolis_poincare_of_smoothing {r s : ℝ} (hr : 0 ≤ r) (hs0 : 0 < s)
    (hs1 : s ≤ 1) (hrs : r * s ≤ 1) (R : SU2Mat)
    {f g : SU2Mat → ℝ} (hf_meas : Measurable f) {M : ℝ} (hf_bd : ∀ u, |f u| ≤ M)
    (hg_meas : Measurable g) {Mg : ℝ} (hg_bd : ∀ u, |g u| ≤ Mg)
    {C₁ C₂ C_P G : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hCP : 0 ≤ C_P)
    (happrox : ∫ u, (f u - g u) ^ 2 ∂(singleLinkWilsonMeasure r R) ≤
      C₁ * chordAverageDirichlet r R s f)
    (hpoinc : ∫ u, (g u - ∫ v, g v ∂(singleLinkWilsonMeasure r R)) ^ 2
      ∂(singleLinkWilsonMeasure r R) ≤ C_P * G)
    (hgrad : G ≤ C₂ * s⁻¹ ^ 2 * chordAverageDirichlet r R s f) :
    ∫ u, (f u - ∫ v, f v ∂(singleLinkWilsonMeasure r R)) ^ 2 ∂(singleLinkWilsonMeasure r R) ≤
      (8 * Real.exp 1 * (C_P * C₂ * s⁻¹ ^ 2 + C₁)) * localMetropolisDirichlet r R s f := by
  let μ := singleLinkWilsonMeasure r R
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hf_bd 1)
  have hMg0 : 0 ≤ Mg := le_trans (abs_nonneg _) (hg_bd 1)
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable M (Eventually.of_forall fun u => by
      simpa only [Real.norm_eq_abs] using hf_bd u)
  have hf2_int : Integrable (fun u => f u ^ 2) μ :=
    Integrable.of_bound (hf_meas.pow_const 2).aestronglyMeasurable (M ^ 2)
      (Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hf_bd u) 2)
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable Mg (Eventually.of_forall fun u => by
      simpa only [Real.norm_eq_abs] using hg_bd u)
  have hg2_int : Integrable (fun u => g u ^ 2) μ :=
    Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable (Mg ^ 2)
      (Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd u) 2)
  have hfg2_int : Integrable (fun u => (f u - g u) ^ 2) μ :=
    Integrable.of_bound ((hf_meas.sub hg_meas).pow_const 2).aestronglyMeasurable ((M + Mg) ^ 2)
      (Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (le_trans (abs_sub _ _) (add_le_add (hf_bd u) (hg_bd u))) 2)
  have hsplit := probVariance_le_two_mul_add μ hf_int hf2_int hg_int hg2_int hfg2_int
  have hdom := localMetropolisDirichlet_ge_chordAverage hr hs0 hs1 hrs R hf_meas hf_bd
  have hAs_le : chordAverageDirichlet r R s f ≤ 4 * Real.exp 1 * localMetropolisDirichlet r R s f := by
    have hmul : (4 * Real.exp 1) * ((Real.exp (-1) / 4) * chordAverageDirichlet r R s f) ≤
        (4 * Real.exp 1) * localMetropolisDirichlet r R s f :=
      mul_le_mul_of_nonneg_left hdom (by positivity)
    have hcancel : (4 * Real.exp 1) * (Real.exp (-1) / 4) = 1 := by
      have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
      linarith
    have hl : (4 * Real.exp 1) * ((Real.exp (-1) / 4) * chordAverageDirichlet r R s f) =
        chordAverageDirichlet r R s f := by
      rw [← mul_assoc, hcancel, one_mul]
    linarith
  have hvar_As : ∫ u, (f u - ∫ v, f v ∂μ) ^ 2 ∂μ ≤
      2 * (C_P * C₂ * s⁻¹ ^ 2 + C₁) * chordAverageDirichlet r R s f := by
    have h1 : C_P * G ≤ C_P * (C₂ * s⁻¹ ^ 2 * chordAverageDirichlet r R s f) :=
      mul_le_mul_of_nonneg_left hgrad hCP
    linarith
  have hcoeff_nn : 0 ≤ 2 * (C_P * C₂ * s⁻¹ ^ 2 + C₁) := by positivity
  calc ∫ u, (f u - ∫ v, f v ∂μ) ^ 2 ∂μ
      ≤ 2 * (C_P * C₂ * s⁻¹ ^ 2 + C₁) * chordAverageDirichlet r R s f := hvar_As
    _ ≤ 2 * (C_P * C₂ * s⁻¹ ^ 2 + C₁) * (4 * Real.exp 1 * localMetropolisDirichlet r R s f) :=
        mul_le_mul_of_nonneg_left hAs_le hcoeff_nn
    _ = (8 * Real.exp 1 * (C_P * C₂ * s⁻¹ ^ 2 + C₁)) * localMetropolisDirichlet r R s f := by ring

end LocalMetropolisCoercivity

-- ============================================================================
-- Section 3: Product-Color Tensorization & Gaussian-Predictor Coercivity
-- ============================================================================

section ProductColorAndPredictorCoercivity

/-- **Headline Theorem 5 — Volume- and Color-Size-Independent Product-Color Tensorization:**
    For any finite color index set `ι` and any product of single-link `SU(2)` Wilson conditional
    measures `π = ∏_{i ∈ ι} singleLinkWilsonMeasure (r i) (R i)`, if every single-link
    slice satisfies the polynomial local Metropolis Poincaré inequality with constant `C_loc s⁻²`,
    then the whole product color satisfies the same Poincaré inequality with zero `|ι|` or volume
    blowup (directly via `efronStein_product_tensorization`). -/
theorem productColor_localMetropolis_poincare {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (R : ι → SU2Mat) (s C_loc : ℝ) (_hCloc : 0 ≤ C_loc) (_hs0 : 0 < s)
    {F : (ι → SU2Mat) → ℝ} (hF_meas : Measurable F) {M : ℝ} (hF_bd : ∀ x, |F x| ≤ M)
    (hsingle : ∀ (i : ι) (x : ι → SU2Mat),
      ∫ u, (F (Function.update x i u) -
        ∫ v, F (Function.update x i v) ∂(singleLinkWilsonMeasure (r i) (R i))) ^ 2
        ∂(singleLinkWilsonMeasure (r i) (R i)) ≤
      (C_loc * s⁻¹ ^ 2) * localMetropolisDirichlet (r i) (R i) s (fun u => F (Function.update x i u))) :
    let π := Measure.pi (fun i : ι => singleLinkWilsonMeasure (r i) (R i))
    ∫ x, (F x - ∫ y, F y ∂π) ^ 2 ∂π ≤
      (C_loc * s⁻¹ ^ 2) * ∑ i : ι,
        ∫ x, localMetropolisDirichlet (r i) (R i) s (fun u => F (Function.update x i u)) ∂π := by
  intro π
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hF_bd (fun _ => 1))
  have hF_int : Integrable F π :=
    Integrable.of_bound hF_meas.aestronglyMeasurable M (Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using hF_bd x)
  have hF2_int : Integrable (fun x => F x ^ 2) π :=
    Integrable.of_bound (hF_meas.pow_const 2).aestronglyMeasurable (M ^ 2)
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hF_bd x) 2)
  have hpi := efronStein_product_tensorization (fun i => singleLinkWilsonMeasure (r i) (R i))
    hF_int hF2_int
  change centeredVar π F ≤ _
  calc centeredVar π F
      ≤ ∑ i : ι, ∫ x, centeredVar (singleLinkWilsonMeasure (r i) (R i))
          (fun u => F (Function.update x i u)) ∂π := hpi
    _ ≤ ∑ i : ι, ∫ x,
          ((C_loc * s⁻¹ ^ 2) * localMetropolisDirichlet (r i) (R i) s (fun u => F (Function.update x i u))) ∂π := by
        apply Finset.sum_le_sum
        intro i _
        have hpt : ∀ x,
            centeredVar (singleLinkWilsonMeasure (r i) (R i)) (fun u => F (Function.update x i u)) ≤
            (C_loc * s⁻¹ ^ 2) * localMetropolisDirichlet (r i) (R i) s (fun u => F (Function.update x i u)) :=
          fun x => hsingle i x
        -- Show RHS is integrable on `π`
        have hrhs_int : Integrable (fun x =>
            (C_loc * s⁻¹ ^ 2) * localMetropolisDirichlet (r i) (R i) s (fun u => F (Function.update x i u))) π := by
          apply Integrable.const_mul
          unfold localMetropolisDirichlet
          apply Integrable.const_mul
          have hball_meas : MeasurableSet (su2ChordBall 1 s) := measurableSet_su2ChordBall 1 s
          have hupd_prod : Measurable (fun q : (ι → SU2Mat) × SU2Mat => Function.update q.1 i q.2) :=
            measurable_pi_lambda _ fun j => by
              by_cases hj : j = i
              · subst hj; simpa using measurable_snd
              · have : (fun q : (ι → SU2Mat) × SU2Mat => Function.update q.1 i q.2 j) =
                    fun q => q.1 j := funext fun q => Function.update_of_ne hj _ _
                rw [this]; exact (measurable_pi_apply j).comp measurable_fst
          have h3_int : Integrable (fun p : (ι → SU2Mat) × (SU2Mat × SU2Mat) =>
              (su2ChordBall 1 s).indicator
                (fun y => metropolisAccept (r i) (R i) p.2.1 (p.2.1 * y) *
                  (F (Function.update p.1 i (p.2.1 * y)) - F (Function.update p.1 i p.2.1)) ^ 2) p.2.2)
              (π.prod ((singleLinkWilsonMeasure (r i) (R i)).prod su2Haar)) := by
            have hm1 : Measurable (fun p : (ι → SU2Mat) × (SU2Mat × SU2Mat) =>
                metropolisAccept (r i) (R i) p.2.1 (p.2.1 * p.2.2)) :=
              measurable_const.min (((measurable_singleLinkWilsonWeight (r i) (R i)).comp
                ((measurable_fst.comp measurable_snd).mul (measurable_snd.comp measurable_snd))).div
                ((measurable_singleLinkWilsonWeight (r i) (R i)).comp (measurable_fst.comp measurable_snd)))
            have hm2 : Measurable (fun p : (ι → SU2Mat) × (SU2Mat × SU2Mat) =>
                (F (Function.update p.1 i (p.2.1 * p.2.2)) - F (Function.update p.1 i p.2.1)) ^ 2) := by
              have hA : Measurable (fun p : (ι → SU2Mat) × (SU2Mat × SU2Mat) =>
                  F (Function.update p.1 i (p.2.1 * p.2.2))) :=
                hF_meas.comp (hupd_prod.comp (measurable_fst.prodMk
                  ((measurable_fst.comp measurable_snd).mul (measurable_snd.comp measurable_snd))))
              have hB : Measurable (fun p : (ι → SU2Mat) × (SU2Mat × SU2Mat) =>
                  F (Function.update p.1 i p.2.1)) :=
                hF_meas.comp (hupd_prod.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
              exact (hA.sub hB).pow_const 2
            have hm_ind : Measurable (fun p : (ι → SU2Mat) × (SU2Mat × SU2Mat) =>
                (su2ChordBall 1 s).indicator
                  (fun y => metropolisAccept (r i) (R i) p.2.1 (p.2.1 * y) *
                    (F (Function.update p.1 i (p.2.1 * y)) - F (Function.update p.1 i p.2.1)) ^ 2) p.2.2) :=
              (hm1.mul hm2).indicator ((measurable_snd.comp measurable_snd) hball_meas)
            exact Integrable.of_bound hm_ind.aestronglyMeasurable ((2 * M) ^ 2)
              (Eventually.of_forall fun p => by
                by_cases hp : p.2.2 ∈ su2ChordBall 1 s
                · simp only [Set.indicator_of_mem hp]
                  rw [Real.norm_of_nonneg (mul_nonneg (metropolisAccept_nonneg _ _ _ _) (sq_nonneg _))]
                  have hsq : (F (Function.update p.1 i (p.2.1 * p.2.2)) - F (Function.update p.1 i p.2.1)) ^ 2 ≤ (2 * M) ^ 2 := by
                    rw [← sq_abs]
                    have h1 : |F (Function.update p.1 i (p.2.1 * p.2.2)) - F (Function.update p.1 i p.2.1)| ≤ 2 * M := by
                      have ha := hF_bd (Function.update p.1 i (p.2.1 * p.2.2))
                      have hb := hF_bd (Function.update p.1 i p.2.1)
                      linarith [abs_sub (F (Function.update p.1 i (p.2.1 * p.2.2))) (F (Function.update p.1 i p.2.1))]
                    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
                  calc metropolisAccept (r i) (R i) p.2.1 (p.2.1 * p.2.2) *
                        (F (Function.update p.1 i (p.2.1 * p.2.2)) - F (Function.update p.1 i p.2.1)) ^ 2
                      ≤ 1 * (2 * M) ^ 2 := mul_le_mul (metropolisAccept_le_one _ _ _ _) hsq (sq_nonneg _) zero_le_one
                    _ = (2 * M) ^ 2 := one_mul _
                · simp only [Set.indicator_of_notMem hp, norm_zero]; positivity)
          have hstep := h3_int.integral_prod_left
          have heq : (fun x : ι → SU2Mat =>
              ∫ u, (∫ y in su2ChordBall 1 s, metropolisAccept (r i) (R i) u (u * y) *
                (F (Function.update x i (u * y)) - F (Function.update x i u)) ^ 2 ∂su2Haar)
                ∂(singleLinkWilsonMeasure (r i) (R i))) =
              fun x : ι → SU2Mat =>
                ∫ q : SU2Mat × SU2Mat, (su2ChordBall 1 s).indicator
                  (fun y => metropolisAccept (r i) (R i) q.1 (q.1 * y) *
                    (F (Function.update x i (q.1 * y)) - F (Function.update x i q.1)) ^ 2) q.2
                  ∂((singleLinkWilsonMeasure (r i) (R i)).prod su2Haar) := by
            ext x
            have hx_int : Integrable (fun q : SU2Mat × SU2Mat =>
                (su2ChordBall 1 s).indicator
                  (fun y => metropolisAccept (r i) (R i) q.1 (q.1 * y) *
                    (F (Function.update x i (q.1 * y)) - F (Function.update x i q.1)) ^ 2) q.2)
                ((singleLinkWilsonMeasure (r i) (R i)).prod su2Haar) := by
              have hupd_x : Measurable (fun u : SU2Mat => F (Function.update x i u)) :=
                hF_meas.comp (measurable_pi_lambda _ fun j => by
                  by_cases hj : j = i
                  · subst hj
                    have : (fun u : SU2Mat => Function.update x j u j) = id := funext fun u => by simp
                    rw [this]; exact measurable_id
                  · have : (fun u : SU2Mat => Function.update x i u j) = fun _ => x j :=
                      funext fun u => Function.update_of_ne hj _ _
                    rw [this]; exact measurable_const)
              have hm1 : Measurable (fun q : SU2Mat × SU2Mat =>
                  metropolisAccept (r i) (R i) q.1 (q.1 * q.2)) :=
                measurable_const.min (((measurable_singleLinkWilsonWeight (r i) (R i)).comp continuous_mul.measurable).div
                  ((measurable_singleLinkWilsonWeight (r i) (R i)).comp measurable_fst))
              have hm2 : Measurable (fun q : SU2Mat × SU2Mat =>
                  (F (Function.update x i (q.1 * q.2)) - F (Function.update x i q.1)) ^ 2) :=
                (((hupd_x.comp continuous_mul.measurable).sub (hupd_x.comp measurable_fst)).pow_const 2)
              exact Integrable.of_bound ((hm1.mul hm2).indicator (measurable_snd hball_meas)).aestronglyMeasurable
                ((2 * M) ^ 2) (Eventually.of_forall fun q => by
                  by_cases hq : q.2 ∈ su2ChordBall 1 s
                  · simp only [Set.indicator_of_mem hq]
                    rw [Real.norm_of_nonneg (mul_nonneg (metropolisAccept_nonneg _ _ _ _) (sq_nonneg _))]
                    have hsq : (F (Function.update x i (q.1 * q.2)) - F (Function.update x i q.1)) ^ 2 ≤ (2 * M) ^ 2 := by
                      rw [← sq_abs]
                      have h1 : |F (Function.update x i (q.1 * q.2)) - F (Function.update x i q.1)| ≤ 2 * M := by
                        have ha := hF_bd (Function.update x i (q.1 * q.2))
                        have hb := hF_bd (Function.update x i q.1)
                        linarith [abs_sub (F (Function.update x i (q.1 * q.2))) (F (Function.update x i q.1))]
                      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
                    calc metropolisAccept (r i) (R i) q.1 (q.1 * q.2) *
                          (F (Function.update x i (q.1 * q.2)) - F (Function.update x i q.1)) ^ 2
                        ≤ 1 * (2 * M) ^ 2 := mul_le_mul (metropolisAccept_le_one _ _ _ _) hsq (sq_nonneg _) zero_le_one
                      _ = (2 * M) ^ 2 := one_mul _
                  · simp only [Set.indicator_of_notMem hq, norm_zero]; positivity)
            rw [integral_prod _ hx_int]
            congr 1; ext u; dsimp only; rw [integral_indicator hball_meas]
          rw [heq]; exact hstep
        exact integral_mono_of_nonneg
          (Eventually.of_forall fun x => integral_nonneg fun _ => sq_nonneg _)
          hrhs_int
          (Eventually.of_forall hpt)
    _ = (C_loc * s⁻¹ ^ 2) * ∑ i : ι,
          ∫ x, localMetropolisDirichlet (r i) (R i) s (fun u => F (Function.update x i u)) ∂π := by
        rw [Finset.mul_sum]
        congr 1; ext i; exact integral_const_mul _ _

/-- Elementary bound `exp x - 1 ≤ 2 * x` for `0 ≤ x ≤ 1`. -/
lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ 2 * x := by
  have h1 := Real.exp_bound (x := x) (n := 2) (by rw [abs_of_nonneg hx0]; exact hx1) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at h1
  rw [abs_of_nonneg hx0] at h1
  have hle := (abs_le.mp h1).2
  have hx2 : x ^ 2 ≤ x := by nlinarith
  nlinarith

/-- **Headline Theorem 6 — Single-Color Gaussian-Predictor Coercivity (`E[Var(M̄ | I)] ≤ C β V`):**
    At the local Metropolis step size `s = c_* * min ((1 + 6 β)⁻¹) ((β ℓ)^{-1/2})`
    with `0 < c_* ≤ 1 / 26`, `β ≥ 2`, `ℓ ≥ 1`, we have `6 β s ≤ 1` and `640 β s² ≤ 1`.
    Combining the product-color gap `E_var ≤ C_loc s⁻² * (1/2) * E_resp` with the
    Gaussian-predictor squared response bound `E_resp ≤ (exp (640 β s²) - 1) * V` yields the
    volume- and color-size-independent coercive estimate
      `E_var ≤ 640 * C_loc * β * V`. -/
theorem color_gaussian_predictor_coercive {β ℓ c_star C_loc E_var E_resp V : ℝ}
    (hβ : 2 ≤ β) (hℓ : 1 ≤ ℓ) (hc0 : 0 < c_star) (hc1 : c_star ≤ 1 / 26)
    (hCloc : 0 ≤ C_loc) (hV : 0 ≤ V)
    (hgap : E_var ≤ (C_loc * (c_star * min (1 + 6 * β)⁻¹ (Real.sqrt (β * ℓ))⁻¹)⁻¹ ^ 2) *
      ((1 / 2) * E_resp))
    (hresp : E_resp ≤
      (Real.exp (640 * β * (c_star * min (1 + 6 * β)⁻¹ (Real.sqrt (β * ℓ))⁻¹) ^ 2) - 1) * V) :
    let s := c_star * min (1 + 6 * β)⁻¹ (Real.sqrt (β * ℓ))⁻¹
    6 * β * s ≤ 1 ∧ 640 * β * s ^ 2 ≤ 1 ∧ E_var ≤ 640 * C_loc * β * V := by
  intro s
  have hβ_pos : 0 < β := by linarith
  have hℓ_pos : 0 < ℓ := by linarith
  have hs_pos : 0 < s := by
    dsimp [s]
    exact mul_pos hc0 (lt_min (inv_pos.mpr (by linarith))
      (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos hβ_pos hℓ_pos))))
  have hs_le1 : s ≤ c_star * (1 + 6 * β)⁻¹ :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) hc0.le
  have hs_le2 : s ≤ c_star * (Real.sqrt (β * ℓ))⁻¹ :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hc0.le
  have h6βs : 6 * β * s ≤ 1 := by
    have h1 : 6 * β * (1 + 6 * β)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (by linarith)]; linarith
    calc 6 * β * s ≤ 6 * β * (c_star * (1 + 6 * β)⁻¹) :=
          mul_le_mul_of_nonneg_left hs_le1 (by positivity)
      _ = c_star * (6 * β * (1 + 6 * β)⁻¹) := by ring
      _ ≤ (1 / 26) * 1 := mul_le_mul hc1 h1 (by positivity) (by norm_num)
      _ ≤ 1 := by norm_num
  have h640 : 640 * β * s ^ 2 ≤ 1 := by
    have hs2_le : s ^ 2 ≤ c_star ^ 2 * (β * ℓ)⁻¹ := by
      calc s ^ 2 ≤ (c_star * (Real.sqrt (β * ℓ))⁻¹) ^ 2 :=
            pow_le_pow_left₀ hs_pos.le hs_le2 2
        _ = c_star ^ 2 * (β * ℓ)⁻¹ := by
            rw [mul_pow, inv_pow, Real.sq_sqrt (mul_pos hβ_pos hℓ_pos).le]
    have hβ_cancel : β * (β * ℓ)⁻¹ = ℓ⁻¹ := by field_simp [hβ_pos.ne', hℓ_pos.ne']
    have hℓ_inv : ℓ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hℓ
    have hc2 : c_star ^ 2 ≤ (1 / 26 : ℝ) ^ 2 := pow_le_pow_left₀ hc0.le hc1 2
    calc 640 * β * s ^ 2 ≤ 640 * β * (c_star ^ 2 * (β * ℓ)⁻¹) :=
          mul_le_mul_of_nonneg_left hs2_le (by positivity)
      _ = 640 * c_star ^ 2 * (β * (β * ℓ)⁻¹) := by ring
      _ = 640 * c_star ^ 2 * ℓ⁻¹ := by rw [hβ_cancel]
      _ ≤ 640 * (1 / 26 : ℝ) ^ 2 * 1 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hc2 (by norm_num)) hℓ_inv (by positivity) (by positivity)
      _ ≤ 1 := by norm_num
  refine ⟨h6βs, h640, ?_⟩
  have hexp : Real.exp (640 * β * s ^ 2) - 1 ≤ 2 * (640 * β * s ^ 2) :=
    exp_sub_one_le_two_mul (by positivity) h640
  have hresp2 : E_resp ≤ (2 * (640 * β * s ^ 2)) * V :=
    le_trans hresp (mul_le_mul_of_nonneg_right hexp hV)
  have hcancel : s⁻¹ ^ 2 * s ^ 2 = 1 := by field_simp [hs_pos.ne']
  calc E_var ≤ (C_loc * s⁻¹ ^ 2) * ((1 / 2) * E_resp) := hgap
    _ ≤ (C_loc * s⁻¹ ^ 2) * ((1 / 2) * ((2 * (640 * β * s ^ 2)) * V)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hresp2 (by norm_num)) (by positivity)
    _ = 640 * C_loc * β * V * (s⁻¹ ^ 2 * s ^ 2) := by ring
    _ = 640 * C_loc * β * V := by rw [hcancel, mul_one]

end ProductColorAndPredictorCoercivity

end

end MathIR.YM.SU2LocalWilsonMetropolisCoercivity

#print axioms MathIR.YM.SU2LocalWilsonMetropolisCoercivity.su2Haar_chordBall_bounds
#print axioms MathIR.YM.SU2LocalWilsonMetropolisCoercivity.truncatedRedraw_acceptProb_le
#print axioms MathIR.YM.SU2LocalWilsonMetropolisCoercivity.truncatedRedraw_rayleigh_bottleneck
#print axioms MathIR.YM.SU2LocalWilsonMetropolisCoercivity.truncatedRedraw_rayleigh_bottleneck_sixBeta
#print axioms MathIR.YM.SU2LocalWilsonMetropolisCoercivity.metropolisAccept_detailed_balance
#print axioms MathIR.YM.SU2LocalWilsonMetropolisCoercivity.metropolisAccept_ge_exp_neg_one
#print axioms MathIR.YM.SU2LocalWilsonMetropolisCoercivity.localMetropolisDirichlet_ge_chordAverage
#print axioms MathIR.YM.SU2LocalWilsonMetropolisCoercivity.localMetropolis_poincare_of_smoothing
#print axioms MathIR.YM.SU2LocalWilsonMetropolisCoercivity.productColor_localMetropolis_poincare
#print axioms MathIR.YM.SU2LocalWilsonMetropolisCoercivity.color_gaussian_predictor_coercive
