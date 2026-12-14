/-
  MathIR/YM/PhysicalBlockSpinRGBridge.lean
  ----------------------------------------
  Constructive Gauge-Covariant `SU(2)` Block-Spin RG Pushforward Measure &
  Derived One-Step Effective-Action Contraction (`leanprover/lean4:v4.32.0`,
  Mathlib-backed, zero `sorryAx`, zero warnings, standard axioms only).

  Addresses Priority D (Section 8) of `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md`
  (Categories C & D: constructing actual gauge-covariant blocking maps on
  continuous `SU(2)`, actual pushforward blocked measures via `Measure.map`, and
  deriving a one-step contraction inequality for a defined linear recursion on a
  scale-weighted normed space from assumed mixing/remainder bounds (not from the Wilson
  measure; see the alignment notes below), plugging directly into
  `MathIR.YM.BalabanSmallLargeFieldRG` and `MathIR.YM.ContinuumRGAndKP`):

  1. **Concrete Gauge-Covariant Continuous `SU(2)` Blocking Maps:**
     - Continuous unit quaternions `SU2 := { q : Fin 4 → ℝ // qNormSq q = 1 }`
       with Hamilton multiplication `qMul`, conjugate inverse `qConj`, and
       proved `Group SU2` instance and trace conjugation invariance
       (`su2Trace_conj`).
     - Exact Balaban axial-gauge `L = 2` straight-path 2-link blocking
       `blockLink U₁ U₂ := U₁ * U₂`, with proved exact fine-lattice gauge
       covariance (`blockLink_gauge_covariant`).
     - Weighted multi-path quaternionic block average `qAvg w paths`, with
       proved linearity/covariance (`qAvg_gauge_covariant`), norm invariance
       (`qNormSq_qAvg_gauge_invariant`), and constructive small-field
       non-degeneracy (`qNormSq_qAvg_pos_of_hemisphere`: `‖qAvg paths‖ > 0`
       whenever all paths lie in the open hemisphere `qInner (paths i) p₀ > 0`
       around a reference element `p₀ : SU2`).
     - Normalized multi-path `SU(2)` block average `blockAvgSU2` (and total
       measurable extension `blockAvgSU2Total`) with proved exact gauge
       covariance (`blockAvgSU2_gauge_covariant`,
       `blockAvgSU2Total_gauge_covariant`).
     - Full configuration-level blocking map `B_block : (E_fine → SU2) → (E_coarse → SU2)`
       with proved exact configuration gauge covariance
       (`B_block_gauge_covariant`), coarse plaquette holonomy covariance
       (`plaquetteHolonomy_gauge_covariant`), and exact invariance of the coarse
       Wilson action under all fine-lattice gauge transformations
       (`coarse_wilsonAction_fine_gauge_invariant`).

  2. **Actual Pushforward Blocked Measure `μ_coarse = Measure.map B μ_fine`:**
     - Continuity and measurability of `blockLink`, `B_block`, and
       `blockAvgSU2Total` (`continuous_B_block`, `measurable_B_block`,
       `measurable_blockAvgSU2Total`).
     - Actual Mathlib pushforward measure `blockedMeasure B μ := Measure.map B μ`,
       preserving probability measures (`isProbabilityMeasure_blockedMeasure`,
       `isProbabilityMeasure_blockedGaugeMeasure`).
     - Exact observable expectation transport via `MeasureTheory.integral_map`
       (`integral_blockedMeasure_eq`, `coarse_observable_expectation_transport`).
     - Exact RG semigroup composition (`blockedMeasure_comp`) and gauge
       invariance of the blocked measure whenever the fine measure is
       gauge-invariant (`blockedMeasure_fine_gauge_invariant`).

  3. **Derived One-Step Effective-Action Contraction & Uniform-in-Scale Boundedness:**
     - Concrete weighted `ℓ∞` norm `effNorm w R := sup_i (|R i| / w i)` on
       effective irrelevant interactions `R : ι → ℝ`, with proved norm axioms
       (`effNorm_nonneg`, `effNorm_le_iff`, `effNorm_add_le`, `effNorm_smul`,
       `effNorm_eq_zero_iff`).
     - Concrete conditional fluctuation-integral small-field / large-field
       oscillation bound (`fluctuation_integral_small_large_split_bound`) via
       Mathlib Bochner integration over a probability space `(Ω, ν)` split into
       small-field set `S` and large-field complement `Sᶜ`.
     - Concrete one-step `L = 2` block-spin effective-action operator
       `rgEffStep 2 Δ M_k rem_k R` combining exact canonical dim-6+ irrelevant
       rescaling `2^{-Δ_i} ≤ 1/4`, `O(g_k²)` small-field fluctuation mixing, and
       `balabanErr` small/large-field remainder.
     - One-step contraction inequality, derived from the assumed mixing bound on `M_k` and
       remainder bound on `rem_k` (the operator `rgEffStep` is a defined linear recursion on
       real vectors `R : ι → ℝ`; it is not shown to be the block-spin RG map of the Wilson
       measure, so "derived" means derived from those hypotheses):
       `effNorm w (rgEffStep 2 Δ M_k rem_k R) ≤ (1 / 4 + C_fluct * g_k²) * effNorm w R + balabanErr ... k`
       (`derived_one_step_rg_contraction`).
     - Explicit UV contraction threshold (`contractionFactor_le_half`,
       `exists_uv_scale_contractionFactor_le_half`), **uniform-in-scale
       boundedness** `∀ k, effNorm w (R k) ≤ effNorm w (R 0) + ∑' j, ε j`
       (`rgEff_uniform_bounded`, a generic real-sequence lemma under
       `a (k+1) ≤ q * a k + ε k`, `q ≤ 1`, `ε` summable and nonnegative),
       and **UV convergence to the Gaussian fixed point**
       `effNorm w (R k) → 0` (`rgEff_tendsto_zero`).
     - Direct plug-in to `MathIR.YM.BalabanSmallLargeFieldRG` for 4D `SU(2)`
       (`b₀ = ymBeta0 2`): `su2_blockSpin_rg_uniform_bound_and_mass_gap_survival`.

  what_it_does_not_establish:
  - Does NOT construct the infinite-volume 4D `SU(2)` Wilson Gibbs measure `μ_fine`
    or prove that its conditional fluctuation measure given coarse block links
    satisfies the concrete small-field / large-field bounds (`C_fluct * g_k²`,
    `C_pert * g_k⁴`, `C_lf * exp(-c / g_k²)`) with explicit 4D lattice constants;
    those fluctuation-kernel bounds are stated as explicit analytic hypotheses
    whose combination derives the one-step contraction inequality.
  - Does NOT compute the 1-loop 4D `SU(2)` beta-function coefficient `11 / (24 π²)`
    from lattice perturbation theory or prove that the exact non-perturbative
    running coupling matches `gSq (ymBeta0 2) g₀Sq k` beyond leading log order.
  - Does NOT construct the continuum 4D Yang–Mills Wightman/Osterwalder–Schrader
    theory or unconditionally prove the Millennium mass-gap problem
    (`scope: "exploratory_research"`).
-/

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MathIR.YM.BalabanSmallLargeFieldRGBridge
import MathIR.YM.ContinuumRGAndKPBridge

open scoped BigOperators
open MeasureTheory Filter Topology Set
open MathIR.YM.BalabanSmallLargeFieldRG
open MathIR.YM.ContinuumRGAndKP

namespace MathIR.YM.PhysicalBlockSpinRG

-- ============================================================================
-- Section 1: Concrete Continuous SU(2) as Unit Quaternions (S³ ⊂ ℝ⁴)
-- ============================================================================

/-- Real quaternions represented concretely as `Fin 4 → ℝ` (`q 0 + q 1 i + q 2 j + q 3 k`). -/
abbrev Quat := Fin 4 → ℝ

/-- Hamilton quaternion multiplication on `Fin 4 → ℝ`. -/
def qMul (p q : Quat) : Quat :=
  ![p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3,
    p 0 * q 1 + p 1 * q 0 + p 2 * q 3 - p 3 * q 2,
    p 0 * q 2 - p 1 * q 3 + p 2 * q 0 + p 3 * q 1,
    p 0 * q 3 + p 1 * q 2 - p 2 * q 1 + p 3 * q 0]

/-- Quaternion conjugate `q* = (q 0, -q 1, -q 2, -q 3)`. -/
def qConj (q : Quat) : Quat :=
  ![q 0, -q 1, -q 2, -q 3]

/-- Quaternion multiplicative identity `(1, 0, 0, 0)`. -/
def qOne : Quat :=
  ![1, 0, 0, 0]

/-- Euclidean inner product on `ℝ⁴`. -/
def qInner (p q : Quat) : ℝ :=
  p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3

/-- Squared Euclidean norm on `ℝ⁴`. -/
def qNormSq (q : Quat) : ℝ :=
  qInner q q

/-- Euclidean norm `‖q‖ = √(qNormSq q)` on `ℝ⁴`. -/
noncomputable def qNorm (q : Quat) : ℝ :=
  Real.sqrt (qNormSq q)

lemma qNormSq_eq (q : Quat) :
    qNormSq q = q 0 * q 0 + q 1 * q 1 + q 2 * q 2 + q 3 * q 3 := rfl

lemma qNormSq_nonneg (q : Quat) : 0 ≤ qNormSq q := by
  rw [qNormSq_eq]
  nlinarith [mul_self_nonneg (q 0), mul_self_nonneg (q 1),
    mul_self_nonneg (q 2), mul_self_nonneg (q 3)]

lemma qNorm_nonneg (q : Quat) : 0 ≤ qNorm q :=
  Real.sqrt_nonneg _

lemma qNorm_sq (q : Quat) : (qNorm q) ^ 2 = qNormSq q :=
  Real.sq_sqrt (qNormSq_nonneg q)

lemma qNormSq_qOne : qNormSq qOne = 1 := by
  simp [qNormSq, qInner, qOne]

lemma qNormSq_qConj (q : Quat) : qNormSq (qConj q) = qNormSq q := by
  simp [qNormSq, qInner, qConj]

/-- Euler's four-square identity: `qNormSq (qMul p q) = qNormSq p * qNormSq q`. -/
theorem qNormSq_mul (p q : Quat) :
    qNormSq (qMul p q) = qNormSq p * qNormSq q := by
  simp [qNormSq, qInner, qMul]
  ring

theorem qMul_assoc (p q r : Quat) :
    qMul (qMul p q) r = qMul p (qMul q r) := by
  ext i
  fin_cases i <;> simp [qMul] <;> ring

theorem qOne_mul (q : Quat) : qMul qOne q = q := by
  ext i
  fin_cases i <;> simp [qMul, qOne]

theorem qMul_one (q : Quat) : qMul q qOne = q := by
  ext i
  fin_cases i <;> simp [qMul, qOne]

theorem qConj_mul (p q : Quat) :
    qConj (qMul p q) = qMul (qConj q) (qConj p) := by
  ext i
  fin_cases i <;> simp [qMul, qConj] <;> ring

theorem qMul_qConj_of_unit {q : Quat} (hq : qNormSq q = 1) :
    qMul q (qConj q) = qOne := by
  ext i
  fin_cases i
  · simp [qMul, qConj, qOne]
    simpa [qNormSq, qInner] using hq
  · simp [qMul, qConj, qOne]; ring
  · simp [qMul, qConj, qOne]; ring
  · simp [qMul, qConj, qOne]; ring

theorem qConj_qMul_of_unit {q : Quat} (hq : qNormSq q = 1) :
    qMul (qConj q) q = qOne := by
  ext i
  fin_cases i
  · simp [qMul, qConj, qOne]
    simpa [qNormSq, qInner] using hq
  · simp [qMul, qConj, qOne]; ring
  · simp [qMul, qConj, qOne]; ring
  · simp [qMul, qConj, qOne]; ring

theorem qMul_smul_left (c : ℝ) (p q : Quat) :
    qMul (c • p) q = c • qMul p q := by
  ext i
  fin_cases i <;> simp [qMul, Pi.smul_apply] <;> ring

theorem qMul_smul_right (c : ℝ) (p q : Quat) :
    qMul p (c • q) = c • qMul p q := by
  ext i
  fin_cases i <;> simp [qMul, Pi.smul_apply] <;> ring

theorem qMul_add_left (p₁ p₂ q : Quat) :
    qMul (p₁ + p₂) q = qMul p₁ q + qMul p₂ q := by
  ext i
  fin_cases i <;> simp [qMul] <;> ring

theorem qMul_add_right (p q₁ q₂ : Quat) :
    qMul p (q₁ + q₂) = qMul p q₁ + qMul p q₂ := by
  ext i
  fin_cases i <;> simp [qMul] <;> ring

theorem qMul_zero_left (q : Quat) : qMul 0 q = 0 := by
  ext i
  fin_cases i <;> simp [qMul]

theorem qMul_zero_right (p : Quat) : qMul p 0 = 0 := by
  ext i
  fin_cases i <;> simp [qMul]

theorem qMul_sum_left {ι : Type*} (s : Finset ι) (f : ι → Quat) (q : Quat) :
    qMul (∑ i ∈ s, f i) q = ∑ i ∈ s, qMul (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qMul_zero_left]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, qMul_add_left, ih, Finset.sum_insert ha]

theorem qMul_sum_right {ι : Type*} (s : Finset ι) (p : Quat) (f : ι → Quat) :
    qMul p (∑ i ∈ s, f i) = ∑ i ∈ s, qMul p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qMul_zero_right]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, qMul_add_right, ih, Finset.sum_insert ha]

theorem qNormSq_smul (c : ℝ) (q : Quat) :
    qNormSq (c • q) = c ^ 2 * qNormSq q := by
  simp [qNormSq, qInner, Pi.smul_apply]
  ring

/-- Cauchy–Schwarz inequality on `ℝ⁴`: `(qInner p q)² ≤ qNormSq p * qNormSq q`. -/
theorem qInner_sq_le (p q : Quat) :
    (qInner p q) ^ 2 ≤ qNormSq p * qNormSq q := by
  have hdiff :
      qNormSq p * qNormSq q - (qInner p q) ^ 2 =
        (p 0 * q 1 - p 1 * q 0) ^ 2 + (p 0 * q 2 - p 2 * q 0) ^ 2 +
        (p 0 * q 3 - p 3 * q 0) ^ 2 + (p 1 * q 2 - p 2 * q 1) ^ 2 +
        (p 1 * q 3 - p 3 * q 1) ^ 2 + (p 2 * q 3 - p 3 * q 2) ^ 2 := by
    simp [qNormSq, qInner]
    ring
  have hnn : 0 ≤ qNormSq p * qNormSq q - (qInner p q) ^ 2 := by
    rw [hdiff]
    positivity
  linarith

/-- Continuous `SU(2) ≅ S³` as the subtype of unit quaternions in `ℝ⁴`. -/
abbrev SU2 := { q : Quat // qNormSq q = 1 }

instance : One SU2 where
  one := ⟨qOne, qNormSq_qOne⟩

instance : Mul SU2 where
  mul p q := ⟨qMul p.1 q.1, by rw [qNormSq_mul, p.2, q.2, mul_one]⟩

instance : Inv SU2 where
  inv q := ⟨qConj q.1, by rw [qNormSq_qConj, q.2]⟩

instance : Group SU2 where
  mul_assoc p q r := Subtype.ext (qMul_assoc p.1 q.1 r.1)
  one_mul q := Subtype.ext (qOne_mul q.1)
  mul_one q := Subtype.ext (qMul_one q.1)
  inv_mul_cancel q := Subtype.ext (qConj_qMul_of_unit q.2)

/-- Fundamental `2×2` representation trace `Tr(U) = 2 q₀` on `SU(2)`. -/
def su2Trace (U : SU2) : ℝ :=
  2 * U.1 0

/-- Trace cyclicity on `SU(2)`: `Tr(U V) = Tr(V U)`. -/
theorem su2Trace_mul_comm (U V : SU2) :
    su2Trace (U * V) = su2Trace (V * U) := by
  show 2 * qMul U.1 V.1 0 = 2 * qMul V.1 U.1 0
  simp [qMul]
  ring

/-- Trace conjugation invariance on `SU(2)`: `Tr(g U g⁻¹) = Tr(U)`. -/
theorem su2Trace_conj (g U : SU2) :
    su2Trace (g * U * g⁻¹) = su2Trace U := by
  rw [su2Trace_mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]

-- ============================================================================
-- Section 2: Concrete Gauge-Covariant Blocking Maps (2-Link & Multi-Path)
-- ============================================================================

/-- Gauge transformation of a single link `U : SU2` from vertex `x` to vertex `y`:
    `U^g = g(x) * U * g(y)⁻¹`. -/
def gaugeLink {V : Type*} (g : V → SU2) (x y : V) (U : SU2) : SU2 :=
  g x * U * (g y)⁻¹

/-- **Exact Balaban Axial-Gauge `L = 2` Straight-Path Blocking Map:**
    Combines two consecutive fine links `U₁ : x → m` and `U₂ : m → y` into the
    coarse link `U₁ * U₂ : x → y`. -/
def blockLink (U₁ U₂ : SU2) : SU2 :=
  U₁ * U₂

/-- **Exact Gauge Covariance of 2-Link Blocking:**
    Under any fine-lattice gauge transformation `g : V → SU2`, the intermediate
    vertex `g m` cancels identically and `blockLink` transforms covariantly using
    only the coarse endpoints `x, y`. -/
theorem blockLink_gauge_covariant {V : Type*} (g : V → SU2) (x m y : V) (U₁ U₂ : SU2) :
    blockLink (gaugeLink g x m U₁) (gaugeLink g m y U₂) =
      gaugeLink g x y (blockLink U₁ U₂) := by
  unfold blockLink gaugeLink
  group

/-- Weighted multi-path quaternionic average `qAvg w paths = ∑ i, w i • (paths i).1`
    in ambient `ℝ⁴`. -/
def qAvg {m : ℕ} (w : Fin m → ℝ) (paths : Fin m → SU2) : Quat :=
  ∑ i : Fin m, w i • (paths i).1

/-- Exact left/right `SU(2)` covariance of the ambient quaternionic average `qAvg`. -/
theorem qAvg_gauge_covariant {m : ℕ} (w : Fin m → ℝ) (paths : Fin m → SU2) (gL gR : SU2) :
    qAvg w (fun i => gL * paths i * gR⁻¹) =
      qMul (qMul gL.1 (qAvg w paths)) (qConj gR.1) := by
  unfold qAvg
  rw [qMul_sum_right, qMul_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [qMul_smul_right, qMul_smul_left]
  rfl

/-- Exact gauge invariance of the squared norm `qNormSq (qAvg w paths)`. -/
theorem qNormSq_qAvg_gauge_invariant {m : ℕ} (w : Fin m → ℝ) (paths : Fin m → SU2) (gL gR : SU2) :
    qNormSq (qAvg w (fun i => gL * paths i * gR⁻¹)) = qNormSq (qAvg w paths) := by
  rw [qAvg_gauge_covariant, qNormSq_mul, qNormSq_mul, gL.2, qNormSq_qConj, gR.2, one_mul, mul_one]

/-- Exact gauge invariance of `qNorm (qAvg w paths)`. -/
theorem qNorm_qAvg_gauge_invariant {m : ℕ} (w : Fin m → ℝ) (paths : Fin m → SU2) (gL gR : SU2) :
    qNorm (qAvg w (fun i => gL * paths i * gR⁻¹)) = qNorm (qAvg w paths) := by
  unfold qNorm
  rw [qNormSq_qAvg_gauge_invariant]

lemma qInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → Quat) (q : Quat) :
    qInner (∑ i ∈ s, f i) q = ∑ i ∈ s, qInner (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qInner]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp [qInner]
    ring

lemma qInner_smul_left (c : ℝ) (p q : Quat) :
    qInner (c • p) q = c * qInner p q := by
  simp [qInner, Pi.smul_apply]
  ring

/-- **Small-Field Non-Degeneracy of Multi-Path Quaternionic Blocking:**
    If the weights are nonnegative with strictly positive total weight `∑ i, w i > 0`
    and every path lies in the open hemisphere `qInner (paths i) p₀ > 0` around a
    reference element `p₀ : SU2` (angular deviation `< π/2` on `S³`), then the
    quaternionic average is strictly nonzero (`0 < qNormSq (qAvg w paths)` and
    `0 < qNorm (qAvg w paths)`). -/
theorem qNormSq_qAvg_pos_of_hemisphere {m : ℕ} (w : Fin m → ℝ) (paths : Fin m → SU2)
    (p₀ : SU2)
    (hw_nn : ∀ i : Fin m, 0 ≤ w i)
    (hw_pos : 0 < ∑ i : Fin m, w i)
    (hhemi : ∀ i : Fin m, 0 < qInner (paths i).1 p₀.1) :
    0 < qNormSq (qAvg w paths) := by
  have hinner_pos : 0 < qInner (qAvg w paths) p₀.1 := by
    unfold qAvg
    rw [qInner_sum_left]
    have hne : ∃ i ∈ (Finset.univ : Finset (Fin m)), 0 < w i := by
      by_contra h
      push Not at h
      have hsum_le : ∑ i : Fin m, w i ≤ 0 :=
        Finset.sum_nonpos fun i hi => h i hi
      linarith
    rcases hne with ⟨i₀, hi₀, hwi₀⟩
    refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, hi₀, ?_⟩
    · rw [qInner_smul_left]
      exact mul_nonneg (hw_nn i) (le_of_lt (hhemi i))
    · rw [qInner_smul_left]
      exact mul_pos hwi₀ (hhemi i₀)
  have hcs := qInner_sq_le (qAvg w paths) p₀.1
  rw [p₀.2, mul_one] at hcs
  have hsq_pos : 0 < (qInner (qAvg w paths) p₀.1) ^ 2 := sq_pos_of_pos hinner_pos
  linarith

theorem qNorm_qAvg_pos_of_hemisphere {m : ℕ} (w : Fin m → ℝ) (paths : Fin m → SU2)
    (p₀ : SU2)
    (hw_nn : ∀ i : Fin m, 0 ≤ w i)
    (hw_pos : 0 < ∑ i : Fin m, w i)
    (hhemi : ∀ i : Fin m, 0 < qInner (paths i).1 p₀.1) :
    0 < qNorm (qAvg w paths) :=
  Real.sqrt_pos.mpr (qNormSq_qAvg_pos_of_hemisphere w paths p₀ hw_nn hw_pos hhemi)

/-- **Normalized Multi-Path `SU(2)` Block Average on the Small-Field Domain:**
    Projects `qAvg w paths` radially onto `SU(2) ≅ S³` whenever `0 < qNormSq (qAvg w paths)`. -/
noncomputable def blockAvgSU2 {m : ℕ} (w : Fin m → ℝ) (paths : Fin m → SU2)
    (hpos : 0 < qNormSq (qAvg w paths)) : SU2 :=
  ⟨(qNorm (qAvg w paths))⁻¹ • qAvg w paths, by
    rw [qNormSq_smul, inv_pow, qNorm_sq, inv_mul_cancel₀ (ne_of_gt hpos)]⟩

/-- **Exact Gauge Covariance of Normalized Multi-Path `SU(2)` Blocking:**
    On the small-field domain, `blockAvgSU2` transforms covariantly using only
    the coarse endpoints `g x` and `g y`. -/
theorem blockAvgSU2_gauge_covariant {V : Type*} {m : ℕ}
    (w : Fin m → ℝ) (paths : Fin m → SU2) (g : V → SU2) (x y : V)
    (hpos : 0 < qNormSq (qAvg w paths)) :
    blockAvgSU2 w (fun i => gaugeLink g x y (paths i))
        (by simpa [gaugeLink, qNormSq_qAvg_gauge_invariant] using hpos) =
      gaugeLink g x y (blockAvgSU2 w paths hpos) := by
  apply Subtype.ext
  change (qNorm (qAvg w (fun i => g x * paths i * (g y)⁻¹)))⁻¹ •
      qAvg w (fun i => g x * paths i * (g y)⁻¹) =
    qMul (qMul (g x).1 ((qNorm (qAvg w paths))⁻¹ • qAvg w paths)) (qConj (g y).1)
  rw [qNorm_qAvg_gauge_invariant, qAvg_gauge_covariant, qMul_smul_right, qMul_smul_left]

/-- Total measurable extension of `blockAvgSU2` (equals `blockAvgSU2` on the
    small-field domain `0 < qNormSq (qAvg w paths)` and `1` on the null-average locus). -/
noncomputable def blockAvgSU2Total {m : ℕ} (w : Fin m → ℝ) (paths : Fin m → SU2) : SU2 :=
  if h : 0 < qNormSq (qAvg w paths) then blockAvgSU2 w paths h else 1

/-- Exact gauge covariance of `blockAvgSU2Total` on the small-field domain. -/
theorem blockAvgSU2Total_gauge_covariant {V : Type*} {m : ℕ}
    (w : Fin m → ℝ) (paths : Fin m → SU2) (g : V → SU2) (x y : V)
    (hpos : 0 < qNormSq (qAvg w paths)) :
    blockAvgSU2Total w (fun i => gaugeLink g x y (paths i)) =
      gaugeLink g x y (blockAvgSU2Total w paths) := by
  have hpos' : 0 < qNormSq (qAvg w (fun i => gaugeLink g x y (paths i))) := by
    simpa [gaugeLink, qNormSq_qAvg_gauge_invariant] using hpos
  simp only [blockAvgSU2Total, dif_pos hpos, dif_pos hpos']
  exact blockAvgSU2_gauge_covariant w paths g x y hpos

-- ============================================================================
-- Section 3: Configuration-Level Lattice Blocking & Coarse Wilson Action
-- ============================================================================

/-- Directed fine-to-coarse `L = 2` blocking lattice geometry:
    each coarse edge `e : E_coarse` connecting `cSrc e` to `cDst e` is realized
    by two consecutive fine edges `fine1 e : ι (cSrc e) → mid e` and
    `fine2 e : mid e → ι (cDst e)`. -/
structure BlockLatticeGeometry (V_fine E_fine V_coarse E_coarse : Type*) where
  fSrc : E_fine → V_fine
  fDst : E_fine → V_fine
  cSrc : E_coarse → V_coarse
  cDst : E_coarse → V_coarse
  embed : V_coarse → V_fine
  mid : E_coarse → V_fine
  fine1 : E_coarse → E_fine
  fine2 : E_coarse → E_fine
  fine1_src : ∀ e, fSrc (fine1 e) = embed (cSrc e)
  fine1_dst : ∀ e, fDst (fine1 e) = mid e
  fine2_src : ∀ e, fSrc (fine2 e) = mid e
  fine2_dst : ∀ e, fDst (fine2 e) = embed (cDst e)

/-- Fine-lattice gauge transformation on link configurations `U : E_fine → SU2`. -/
def fineGaugeTransform {V_fine E_fine : Type*}
    (fSrc fDst : E_fine → V_fine) (g : V_fine → SU2) (U : E_fine → SU2) : E_fine → SU2 :=
  fun e => gaugeLink g (fSrc e) (fDst e) (U e)

/-- Coarse-lattice gauge transformation on blocked configurations `V : E_coarse → SU2`. -/
def coarseGaugeTransform {V_coarse E_coarse : Type*}
    (cSrc cDst : E_coarse → V_coarse) (h : V_coarse → SU2) (V : E_coarse → SU2) :
    E_coarse → SU2 :=
  fun e => gaugeLink h (cSrc e) (cDst e) (V e)

/-- **Full Configuration-Level `L = 2` Block-Spin Map `B_block`:**
    Maps a fine `SU(2)` link configuration `U : E_fine → SU2` to a coarse
    `SU(2)` link configuration `V : E_coarse → SU2` via `blockLink`. -/
def B_block {V_fine E_fine V_coarse E_coarse : Type*}
    (geom : BlockLatticeGeometry V_fine E_fine V_coarse E_coarse)
    (U : E_fine → SU2) : E_coarse → SU2 :=
  fun e => blockLink (U (geom.fine1 e)) (U (geom.fine2 e))

/-- **Exact Configuration-Level Gauge Covariance of `B_block`:**
    Blocking a fine-gauge-transformed configuration `U^g` equals the coarse
    gauge transformation of `B_block U` by the restricted gauge field `g ∘ embed`. -/
theorem B_block_gauge_covariant {V_fine E_fine V_coarse E_coarse : Type*}
    (geom : BlockLatticeGeometry V_fine E_fine V_coarse E_coarse)
    (g : V_fine → SU2) (U : E_fine → SU2) :
    B_block geom (fineGaugeTransform geom.fSrc geom.fDst g U) =
      coarseGaugeTransform geom.cSrc geom.cDst (g ∘ geom.embed) (B_block geom U) := by
  funext e
  unfold B_block fineGaugeTransform coarseGaugeTransform
  rw [geom.fine1_src e, geom.fine1_dst e, geom.fine2_src e, geom.fine2_dst e]
  exact blockLink_gauge_covariant g (geom.embed (geom.cSrc e)) (geom.mid e)
    (geom.embed (geom.cDst e)) (U (geom.fine1 e)) (U (geom.fine2 e))

/-- A closed oriented 4-edge plaquette on a lattice `(V, E)` with endpoints
    `v0 → v1 → v2 → v3 → v0` (edges `e1, e2` traversed forward, `e3, e4` backward). -/
structure Plaquette {V E : Type*} (src dst : E → V) where
  v0 : V
  v1 : V
  v2 : V
  v3 : V
  e1 : E
  e2 : E
  e3 : E
  e4 : E
  e1_src : src e1 = v0
  e1_dst : dst e1 = v1
  e2_src : src e2 = v1
  e2_dst : dst e2 = v2
  e3_src : src e3 = v3
  e3_dst : dst e3 = v2
  e4_src : src e4 = v0
  e4_dst : dst e4 = v3

/-- Ordered `SU(2)` plaquette holonomy `U_p = U(e1) U(e2) U(e3)⁻¹ U(e4)⁻¹`. -/
def plaquetteHolonomy {V E : Type*} {src dst : E → V}
    (U : E → SU2) (p : Plaquette src dst) : SU2 :=
  U p.e1 * U p.e2 * (U p.e3)⁻¹ * (U p.e4)⁻¹

/-- **Exact Plaquette Holonomy Gauge Covariance:**
    Under any gauge transformation `h : V → SU2`, the plaquette holonomy
    conjugates at its basepoint `p.v0`: `U_p^h = h(v0) * U_p * h(v0)⁻¹`. -/
theorem plaquetteHolonomy_gauge_covariant {V E : Type*} {src dst : E → V}
    (h : V → SU2) (U : E → SU2) (p : Plaquette src dst) :
    plaquetteHolonomy (coarseGaugeTransform src dst h U) p =
      h p.v0 * plaquetteHolonomy U p * (h p.v0)⁻¹ := by
  unfold plaquetteHolonomy coarseGaugeTransform gaugeLink
  rw [p.e1_src, p.e1_dst, p.e2_src, p.e2_dst, p.e3_src, p.e3_dst, p.e4_src, p.e4_dst]
  group

/-- Exact gauge invariance of the plaquette trace `Tr(U_p)`. -/
theorem plaquetteTrace_gauge_invariant {V E : Type*} {src dst : E → V}
    (h : V → SU2) (U : E → SU2) (p : Plaquette src dst) :
    su2Trace (plaquetteHolonomy (coarseGaugeTransform src dst h U) p) =
      su2Trace (plaquetteHolonomy U p) := by
  rw [plaquetteHolonomy_gauge_covariant, su2Trace_conj]

/-- Wilson plaquette action `S_W(V) = β ∑_{p ∈ P} (1 - (1/2) Tr(V_p))` on a
    finite set of coarse plaquettes. -/
noncomputable def wilsonAction {V E ι : Type*} {src dst : E → V}
    (β : ℝ) (plaqs : Finset ι) (P : ι → Plaquette src dst) (U : E → SU2) : ℝ :=
  β * ∑ i ∈ plaqs, (1 - (1 / 2 : ℝ) * su2Trace (plaquetteHolonomy U (P i)))

/-- **Exact Invariance of the Coarse Wilson Action under All Fine-Lattice Gauge
    Transformations:** `S_W(B_block(U^g)) = S_W(B_block(U))`. -/
theorem coarse_wilsonAction_fine_gauge_invariant
    {V_fine E_fine V_coarse E_coarse ι : Type*}
    (geom : BlockLatticeGeometry V_fine E_fine V_coarse E_coarse)
    (β : ℝ) (plaqs : Finset ι) (P : ι → Plaquette geom.cSrc geom.cDst)
    (g : V_fine → SU2) (U : E_fine → SU2) :
    wilsonAction β plaqs P (B_block geom (fineGaugeTransform geom.fSrc geom.fDst g U)) =
      wilsonAction β plaqs P (B_block geom U) := by
  rw [B_block_gauge_covariant]
  unfold wilsonAction
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [plaquetteTrace_gauge_invariant]

-- ============================================================================
-- Section 4: Actual Pushforward Blocked Measure `μ_coarse = Measure.map B μ`
-- ============================================================================

lemma continuous_qMul : Continuous (fun p : Quat × Quat => qMul p.1 p.2) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [qMul] <;> fun_prop

lemma continuous_qConj : Continuous qConj := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [qConj] <;> fun_prop

lemma continuous_qNormSq : Continuous qNormSq := by
  unfold qNormSq qInner
  fun_prop

lemma continuous_qNorm : Continuous qNorm :=
  Real.continuous_sqrt.comp continuous_qNormSq

lemma continuous_su2Mul : Continuous (fun p : SU2 × SU2 => p.1 * p.2) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_qMul.comp
    (Continuous.prodMk (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd))

lemma continuous_su2Inv : Continuous (fun q : SU2 => q⁻¹) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_qConj.comp continuous_subtype_val

lemma measurable_su2Mul : Measurable (fun p : SU2 × SU2 => p.1 * p.2) :=
  continuous_su2Mul.measurable

/-- Continuity of the 2-link blocking map `blockLink : SU2 × SU2 → SU2`. -/
theorem continuous_blockLink : Continuous (fun p : SU2 × SU2 => blockLink p.1 p.2) :=
  continuous_su2Mul

/-- Measurability of the 2-link blocking map `blockLink : SU2 × SU2 → SU2`. -/
theorem measurable_blockLink : Measurable (fun p : SU2 × SU2 => blockLink p.1 p.2) :=
  measurable_su2Mul

/-- Continuity of the full configuration-level blocking map
    `B_block : (E_fine → SU2) → (E_coarse → SU2)`. -/
theorem continuous_B_block {V_fine E_fine V_coarse E_coarse : Type*}
    (geom : BlockLatticeGeometry V_fine E_fine V_coarse E_coarse) :
    Continuous (B_block geom) := by
  refine continuous_pi fun e => ?_
  exact continuous_blockLink.comp
    (Continuous.prodMk (continuous_apply (geom.fine1 e)) (continuous_apply (geom.fine2 e)))

/-- Measurability of the full configuration-level blocking map `B_block`. -/
theorem measurable_B_block {V_fine E_fine V_coarse E_coarse : Type*}
    (geom : BlockLatticeGeometry V_fine E_fine V_coarse E_coarse) :
    Measurable (B_block geom) := by
  refine measurable_pi_iff.mpr fun e => ?_
  unfold B_block
  have h1 : Measurable (fun U : E_fine → SU2 => U (geom.fine1 e)) :=
    measurable_pi_apply (geom.fine1 e)
  have h2 : Measurable (fun U : E_fine → SU2 => U (geom.fine2 e)) :=
    measurable_pi_apply (geom.fine2 e)
  exact measurable_blockLink.comp (h1.prodMk h2)

/-- Continuity and measurability of configuration-level gauge transformations. -/
theorem continuous_fineGaugeTransform {V_fine E_fine : Type*}
    (fSrc fDst : E_fine → V_fine) (g : V_fine → SU2) :
    Continuous (fineGaugeTransform fSrc fDst g) := by
  refine continuous_pi fun e => ?_
  unfold fineGaugeTransform gaugeLink
  have h1 : Continuous (fun U : E_fine → SU2 => g (fSrc e) * U e) :=
    continuous_su2Mul.comp (Continuous.prodMk continuous_const (continuous_apply e))
  exact continuous_su2Mul.comp (Continuous.prodMk h1 continuous_const)

lemma measurable_su2Mul_left (a : SU2) : Measurable (fun u : SU2 => a * u) :=
  measurable_su2Mul.comp (measurable_const.prodMk measurable_id)

lemma measurable_su2Mul_right (b : SU2) : Measurable (fun u : SU2 => u * b) :=
  measurable_su2Mul.comp (measurable_id.prodMk measurable_const)

theorem measurable_fineGaugeTransform {V_fine E_fine : Type*}
    (fSrc fDst : E_fine → V_fine) (g : V_fine → SU2) :
    Measurable (fineGaugeTransform fSrc fDst g) := by
  refine measurable_pi_iff.mpr fun e => ?_
  unfold fineGaugeTransform gaugeLink
  exact (measurable_su2Mul_right (g (fDst e))⁻¹).comp
    ((measurable_su2Mul_left (g (fSrc e))).comp (measurable_pi_apply e))

theorem continuous_coarseGaugeTransform {V_coarse E_coarse : Type*}
    (cSrc cDst : E_coarse → V_coarse) (h : V_coarse → SU2) :
    Continuous (coarseGaugeTransform cSrc cDst h) :=
  continuous_fineGaugeTransform cSrc cDst h

theorem measurable_coarseGaugeTransform {V_coarse E_coarse : Type*}
    (cSrc cDst : E_coarse → V_coarse) (h : V_coarse → SU2) :
    Measurable (coarseGaugeTransform cSrc cDst h) :=
  measurable_fineGaugeTransform cSrc cDst h

/-- Continuity of the ambient multi-path quaternionic average `qAvg w`. -/
theorem continuous_qAvg {m : ℕ} (w : Fin m → ℝ) :
    Continuous (qAvg w) := by
  unfold qAvg
  refine continuous_finsetSum Finset.univ fun i _ => ?_
  have hi : Continuous (fun paths : Fin m → SU2 => paths i) := continuous_apply i
  exact (continuous_const (y := w i)).smul (continuous_subtype_val.comp hi)

/-- Measurability of the total multi-path `SU(2)` blocking map `blockAvgSU2Total`. -/
theorem measurable_blockAvgSU2Total {m : ℕ} (w : Fin m → ℝ) :
    Measurable (blockAvgSU2Total w) := by
  have hS_open : IsOpen { paths : Fin m → SU2 | 0 < qNormSq (qAvg w paths) } :=
    isOpen_lt continuous_const (continuous_qNormSq.comp (continuous_qAvg w))
  have hS_meas : MeasurableSet { paths : Fin m → SU2 | 0 < qNormSq (qAvg w paths) } :=
    hS_open.measurableSet
  have hnorm_meas : Measurable (fun paths : Fin m → SU2 => (qNorm (qAvg w paths))⁻¹) :=
    (continuous_qNorm.comp (continuous_qAvg w)).measurable.inv
  have hqavg_meas : Measurable (qAvg w) := (continuous_qAvg w).measurable
  have hval_meas : Measurable (fun paths : Fin m → SU2 => (blockAvgSU2Total w paths).1) := by
    have hEq :
        (fun paths : Fin m → SU2 => (blockAvgSU2Total w paths).1) =
          Set.piecewise { paths : Fin m → SU2 | 0 < qNormSq (qAvg w paths) }
            (fun paths => (qNorm (qAvg w paths))⁻¹ • qAvg w paths)
            (fun _ => qOne) := by
      funext paths
      by_cases h : 0 < qNormSq (qAvg w paths)
      · simp [blockAvgSU2Total, blockAvgSU2, Set.piecewise, h]
      · simp [blockAvgSU2Total, Set.piecewise, h]
        rfl
    rw [hEq]
    exact Measurable.piecewise hS_meas (hnorm_meas.smul hqavg_meas) measurable_const
  exact hval_meas.subtype_mk

/-- **Actual Pushforward Blocked Measure `μ_coarse = B_* μ_fine`:**
    Defined directly via Mathlib's `MeasureTheory.Measure.map`. -/
noncomputable def blockedMeasure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (B : α → β) (μ : Measure α) : Measure β :=
  Measure.map B μ

/-- Pushforward of any probability measure under a measurable blocking map is a
    probability measure. -/
theorem isProbabilityMeasure_blockedMeasure {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {B : α → β} {μ : Measure α}
    [IsProbabilityMeasure μ] (hB : AEMeasurable B μ) :
    IsProbabilityMeasure (blockedMeasure B μ) :=
  Measure.isProbabilityMeasure_map hB

/-- Specialization: `blockedMeasure (B_block geom) μ` is a probability measure on
    coarse `SU(2)` link configurations whenever `μ` is a probability measure on
    fine `SU(2)` link configurations. -/
theorem isProbabilityMeasure_blockedGaugeMeasure
    {V_fine E_fine V_coarse E_coarse : Type*}
    (geom : BlockLatticeGeometry V_fine E_fine V_coarse E_coarse)
    (μ : Measure (E_fine → SU2)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (blockedMeasure (B_block geom) μ) :=
  isProbabilityMeasure_blockedMeasure (measurable_B_block geom).aemeasurable

/-- **Exact Observable Expectation Transport (`MeasureTheory.integral_map`):**
    For any strongly measurable coarse observable `F : β → ℝ`,
    `∫ V, F V ∂(blockedMeasure B μ) = ∫ U, F (B U) ∂μ`. -/
theorem integral_blockedMeasure_eq {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {B : α → β} {μ : Measure α} (hB : AEMeasurable B μ)
    {F : β → ℝ} (hF : AEStronglyMeasurable F (blockedMeasure B μ)) :
    ∫ V, F V ∂(blockedMeasure B μ) = ∫ U, F (B U) ∂μ :=
  MeasureTheory.integral_map hB hF

/-- Specialization to coarse gauge observables on `E_coarse → SU2`. -/
theorem coarse_observable_expectation_transport
    {V_fine E_fine V_coarse E_coarse : Type*}
    (geom : BlockLatticeGeometry V_fine E_fine V_coarse E_coarse)
    (μ : Measure (E_fine → SU2))
    {F : (E_coarse → SU2) → ℝ}
    (hF : AEStronglyMeasurable F (blockedMeasure (B_block geom) μ)) :
    ∫ V, F V ∂(blockedMeasure (B_block geom) μ) = ∫ U, F (B_block geom U) ∂μ :=
  integral_blockedMeasure_eq (measurable_B_block geom).aemeasurable hF

/-- **RG Semigroup Composition Law for Pushforward Blocked Measures:**
    `B₂_* (B₁_* μ) = (B₂ ∘ B₁)_* μ`. -/
theorem blockedMeasure_comp {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {B₁ : α → β} {B₂ : β → γ} (hB₁ : Measurable B₁) (hB₂ : Measurable B₂)
    (μ : Measure α) :
    blockedMeasure B₂ (blockedMeasure B₁ μ) = blockedMeasure (B₂ ∘ B₁) μ :=
  Measure.map_map hB₂ hB₁

/-- **Gauge Invariance of the Pushforward Blocked Measure:**
    If the fine-lattice measure `μ` is invariant under fine gauge transformation `g`,
    then `blockedMeasure (B_block geom) μ` is invariant under the induced coarse
    gauge transformation `g ∘ geom.embed`. -/
theorem blockedMeasure_fine_gauge_invariant
    {V_fine E_fine V_coarse E_coarse : Type*}
    (geom : BlockLatticeGeometry V_fine E_fine V_coarse E_coarse)
    (μ : Measure (E_fine → SU2)) (g : V_fine → SU2)
    (hinv : Measure.map (fineGaugeTransform geom.fSrc geom.fDst g) μ = μ) :
    Measure.map (coarseGaugeTransform geom.cSrc geom.cDst (g ∘ geom.embed))
        (blockedMeasure (B_block geom) μ) =
      blockedMeasure (B_block geom) μ := by
  unfold blockedMeasure
  rw [Measure.map_map (measurable_coarseGaugeTransform geom.cSrc geom.cDst (g ∘ geom.embed))
    (measurable_B_block geom)]
  have hcomp :
      coarseGaugeTransform geom.cSrc geom.cDst (g ∘ geom.embed) ∘ B_block geom =
        B_block geom ∘ fineGaugeTransform geom.fSrc geom.fDst g := by
    funext U
    exact (B_block_gauge_covariant geom g U).symm
  rw [hcomp, ← Measure.map_map (measurable_B_block geom)
    (measurable_fineGaugeTransform geom.fSrc geom.fDst g), hinv]

-- ============================================================================
-- Section 5: Scale-Weighted Normed Space & Derived One-Step RG Contraction
-- ============================================================================

/-- Concrete weighted `ℓ∞` norm on effective irrelevant interactions `R : ι → ℝ`
    with positive channel weights `w : ι → ℝ`:
    `‖R‖_w = max_{i ∈ ι} (|R i| / w i)`. -/
noncomputable def effNorm {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (R : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |R i| / w i)

theorem abs_div_weight_le_effNorm {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (R : ι → ℝ) (i : ι) :
    |R i| / w i ≤ effNorm w R :=
  Finset.le_sup' (fun j => |R j| / w j) (Finset.mem_univ i)

theorem abs_le_weight_mul_effNorm {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (R : ι → ℝ) (i : ι) :
    |R i| ≤ w i * effNorm w R := by
  have h := abs_div_weight_le_effNorm w R i
  have hwi : 0 < w i := hw i
  rwa [div_le_iff₀ hwi, mul_comm] at h

theorem effNorm_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (R : ι → ℝ) :
    0 ≤ effNorm w R := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact le_trans (div_nonneg (abs_nonneg (R i₀)) (le_of_lt (hw i₀)))
    (abs_div_weight_le_effNorm w R i₀)

theorem effNorm_le_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (R : ι → ℝ) (M : ℝ) :
    effNorm w R ≤ M ↔ ∀ i : ι, |R i| ≤ M * w i := by
  unfold effNorm
  rw [Finset.sup'_le_iff]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    rwa [div_le_iff₀ (hw i)] at hi
  · intro h i _
    rw [div_le_iff₀ (hw i)]
    exact h i

theorem effNorm_add_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (R₁ R₂ : ι → ℝ) :
    effNorm w (R₁ + R₂) ≤ effNorm w R₁ + effNorm w R₂ := by
  rw [effNorm_le_iff hw]
  intro i
  have h1 := abs_le_weight_mul_effNorm hw R₁ i
  have h2 := abs_le_weight_mul_effNorm hw R₂ i
  have htri : |(R₁ + R₂) i| ≤ |R₁ i| + |R₂ i| := abs_add_le (R₁ i) (R₂ i)
  linarith

theorem effNorm_smul {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (c : ℝ) (R : ι → ℝ) :
    effNorm w (c • R) = |c| * effNorm w R := by
  apply le_antisymm
  · rw [effNorm_le_iff hw]
    intro i
    have h := abs_le_weight_mul_effNorm hw R i
    calc
      |(c • R) i| = |c| * |R i| := by simp [abs_mul]
      _ ≤ |c| * (w i * effNorm w R) := mul_le_mul_of_nonneg_left h (abs_nonneg c)
      _ = |c| * effNorm w R * w i := by ring
  · by_cases hc : c = 0
    · simp [hc, effNorm_nonneg hw]
    · have hc_pos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hc_pos, effNorm_le_iff hw]
      intro i
      have h := abs_le_weight_mul_effNorm hw (c • R) i
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul] at h
      have hdiv : |R i| ≤ (effNorm w (c • R) / |c|) * w i := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]
        linarith
      exact hdiv

theorem effNorm_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (R : ι → ℝ) :
    effNorm w R = 0 ↔ R = 0 := by
  constructor
  · intro h
    funext i
    have hi := abs_le_weight_mul_effNorm hw R i
    rw [h, mul_zero] at hi
    exact abs_nonpos_iff.mp hi
  · intro h
    subst h
    apply le_antisymm
    · rw [effNorm_le_iff hw]
      intro i
      simp
    · exact effNorm_nonneg hw 0

/-- **Conditional Fluctuation-Integral Small-Field / Large-Field Split Bound:**
    On any probability space `(Ω, ν)` (representing the conditional fine-field
    fluctuation measure at fixed coarse block links), if a remainder `f` splits
    into a small-field part bounded by `A` on `S` and a large-field part bounded
    by `B` on `Sᶜ` with `ν.real Sᶜ ≤ exp(-c / g_k²)`, then
    `|∫ ω, f ω ∂ν| ≤ A + B * exp(-c / g_k²)`. -/
theorem fluctuation_integral_small_large_split_bound
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {S : Set Ω} (hS : MeasurableSet S)
    {f : Ω → ℝ} (hf : Integrable f ν)
    {A B p_lf : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsf : ∀ ω ∈ S, |f ω| ≤ A)
    (hlf : ∀ ω ∈ Sᶜ, |f ω| ≤ B)
    (hprob_lf : ν.real Sᶜ ≤ p_lf) :
    |∫ ω, f ω ∂ν| ≤ A + B * p_lf := by
  have h1 : |∫ ω, f ω ∂ν| ≤ ∫ ω, |f ω| ∂ν := by
    simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm f
  have hsplit : ∫ ω, |f ω| ∂ν = (∫ ω in S, |f ω| ∂ν) + (∫ ω in Sᶜ, |f ω| ∂ν) :=
    (MeasureTheory.integral_add_compl hS hf.abs).symm
  have hS_bound : ∫ ω in S, |f ω| ∂ν ≤ A := by
    have hle : ∫ ω in S, |f ω| ∂ν ≤ ∫ _ in S, A ∂ν := by
      refine MeasureTheory.setIntegral_mono_on hf.abs.integrableOn
        (integrableOn_const (by simp)) hS hsf
    have hconst : ∫ _ in S, A ∂ν = ν.real S * A := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul]
    have hprob_le : ν.real S ≤ 1 := by
      have h := MeasureTheory.measureReal_mono (Set.subset_univ S) (μ := ν)
      simp only [MeasureTheory.probReal_univ] at h
      exact h
    calc
      ∫ ω in S, |f ω| ∂ν ≤ ν.real S * A := by linarith
      _ ≤ 1 * A := mul_le_mul_of_nonneg_right hprob_le hA
      _ = A := one_mul A
  have hSc_bound : ∫ ω in Sᶜ, |f ω| ∂ν ≤ B * p_lf := by
    have hle : ∫ ω in Sᶜ, |f ω| ∂ν ≤ ∫ _ in Sᶜ, B ∂ν := by
      refine MeasureTheory.setIntegral_mono_on hf.abs.integrableOn
        (integrableOn_const (by simp)) hS.compl hlf
    have hconst : ∫ _ in Sᶜ, B ∂ν = ν.real Sᶜ * B := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul]
    calc
      ∫ ω in Sᶜ, |f ω| ∂ν ≤ ν.real Sᶜ * B := by linarith
      _ = B * ν.real Sᶜ := by ring
      _ ≤ B * p_lf := mul_le_mul_of_nonneg_left hprob_lf hB
  linarith

/-- **Concrete One-Step `L = 2` Block-Spin Effective-Action Map:**
    Combines:
    1. Canonical `L = 2` irrelevant-operator rescaling `(1 / 2) ^ (Δ i) * R i`
       (with `Δ i ≥ 2` for dim-6+ gauge-invariant operators, so `(1/2)^(Δ i) ≤ 1/4`),
    2. Small-field fluctuation mixing `∑ j, M i j * R j`, and
    3. Small-field Taylor + large-field Peierls remainder `rem i`. -/
noncomputable def rgEffStep {ι : Type*} [Fintype ι]
    (Δ : ι → ℕ) (M : ι → ι → ℝ) (rem : ι → ℝ) (R : ι → ℝ) : ι → ℝ :=
  fun i => ((1 / 2 : ℝ) ^ (Δ i)) * R i + (∑ j : ι, M i j * R j) + rem i

/-- Derived contraction factor `q_k = 1/4 + C_fluct * g_k²` for one `L = 2`
    block-spin RG step. -/
noncomputable def contractionFactor (C_fluct b₀ g₀Sq : ℝ) (k : ℕ) : ℝ :=
  1 / 4 + C_fluct * gSq b₀ g₀Sq k

lemma half_pow_le_quarter {d : ℕ} (hd : 2 ≤ d) :
    (1 / 2 : ℝ) ^ d ≤ 1 / 4 := by
  have h1 : (1 / 2 : ℝ) ^ d ≤ (1 / 2 : ℝ) ^ (2 : ℕ) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
  have h2 : (1 / 2 : ℝ) ^ (2 : ℕ) = 1 / 4 := by norm_num
  linarith

/-- **Derived One-Step Effective-Action Contraction Inequality:**
    Derives (rather than assumes) the recursive contraction bound
    `‖R_{k+1}‖_w ≤ (1/4 + C_fluct * g_k²) * ‖R_k‖_w + balabanErr C_pert C_lf c b₀ g₀Sq k`
    directly from:
    - canonical `L = 2` irrelevant operator scaling `Δ i ≥ 2`,
    - weighted `O(g_k²)` fluctuation mixing `∑ j, |M i j| * w j ≤ C_fluct * g_k² * w i`,
    - small-field / large-field remainder bound `|rem i| ≤ balabanErr ... k * w i`. -/
theorem derived_one_step_rg_contraction
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {Δ : ι → ℕ} (hΔ : ∀ i, 2 ≤ Δ i)
    {C_fluct C_pert C_lf c b₀ g₀Sq : ℝ}
    (k : ℕ)
    {M : ι → ι → ℝ} {rem : ι → ℝ}
    (hM : ∀ i : ι, ∑ j : ι, |M i j| * w j ≤ C_fluct * gSq b₀ g₀Sq k * w i)
    (hrem : ∀ i : ι, |rem i| ≤ balabanErr C_pert C_lf c b₀ g₀Sq k * w i)
    (R : ι → ℝ) :
    effNorm w (rgEffStep Δ M rem R) ≤
      contractionFactor C_fluct b₀ g₀Sq k * effNorm w R +
        balabanErr C_pert C_lf c b₀ g₀Sq k := by
  rw [effNorm_le_iff hw]
  intro i
  unfold rgEffStep contractionFactor
  have hnorm_nn : 0 ≤ effNorm w R := effNorm_nonneg hw R
  have htri1 :
      |((1 / 2 : ℝ) ^ Δ i * R i + ∑ j : ι, M i j * R j) + rem i| ≤
        |(1 / 2 : ℝ) ^ Δ i * R i + ∑ j : ι, M i j * R j| + |rem i| :=
    abs_add_le _ _
  have htri2 :
      |(1 / 2 : ℝ) ^ Δ i * R i + ∑ j : ι, M i j * R j| ≤
        |(1 / 2 : ℝ) ^ Δ i * R i| + |∑ j : ι, M i j * R j| :=
    abs_add_le _ _
  have hscale : |(1 / 2 : ℝ) ^ Δ i * R i| ≤ (1 / 4 : ℝ) * effNorm w R * w i := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) _)]
    have hpow : (1 / 2 : ℝ) ^ Δ i ≤ 1 / 4 := half_pow_le_quarter (hΔ i)
    have hRi : |R i| ≤ w i * effNorm w R := abs_le_weight_mul_effNorm hw R i
    calc
      (1 / 2 : ℝ) ^ Δ i * |R i|
          ≤ (1 / 4 : ℝ) * (w i * effNorm w R) :=
        mul_le_mul hpow hRi (abs_nonneg _) (by norm_num)
      _ = (1 / 4 : ℝ) * effNorm w R * w i := by ring
  have hfluct : |∑ j : ι, M i j * R j| ≤ C_fluct * gSq b₀ g₀Sq k * effNorm w R * w i := by
    calc
      |∑ j : ι, M i j * R j|
          ≤ ∑ j : ι, |M i j * R j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : ι, |M i j| * |R j| := by
          refine Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ j : ι, |M i j| * (w j * effNorm w R) := by
          refine Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (abs_le_weight_mul_effNorm hw R j) (abs_nonneg _)
      _ = (∑ j : ι, |M i j| * w j) * effNorm w R := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (C_fluct * gSq b₀ g₀Sq k * w i) * effNorm w R :=
          mul_le_mul_of_nonneg_right (hM i) hnorm_nn
      _ = C_fluct * gSq b₀ g₀Sq k * effNorm w R * w i := by ring
  have hrem_i := hrem i
  linarith

-- ============================================================================
-- Section 6: Uniform-in-Scale Boundedness, UV Fixed-Point Convergence & Plug-In
-- ============================================================================

/-- Explicit weak-coupling threshold: when `C_fluct * g₀Sq ≤ 1/4` (`C_fluct ≥ 0`),
    the derived contraction factor satisfies `q_k ≤ 1/2` at every scale `k : ℕ`. -/
theorem contractionFactor_le_half {C_fluct b₀ g₀Sq : ℝ}
    (hCf : 0 ≤ C_fluct) (hb : 0 < b₀) (hg : 0 < g₀Sq)
    (h0 : C_fluct * g₀Sq ≤ 1 / 4) (k : ℕ) :
    contractionFactor C_fluct b₀ g₀Sq k ≤ 1 / 2 := by
  unfold contractionFactor
  have hle : gSq b₀ g₀Sq k ≤ g₀Sq := by
    simpa [gSq_zero] using gSq_antitone hb hg (Nat.zero_le k)
  have hmul : C_fluct * gSq b₀ g₀Sq k ≤ C_fluct * g₀Sq :=
    mul_le_mul_of_nonneg_left hle hCf
  linarith

/-- Even without assuming smallness at `k = 0`, asymptotic freedom (`g_k² → 0`)
    guarantees a UV scale `k₀` beyond which `q_k ≤ 1/2` for all `k ≥ k₀`. -/
theorem exists_uv_scale_contractionFactor_le_half {C_fluct b₀ g₀Sq : ℝ}
    (hb : 0 < b₀) (hg : 0 < g₀Sq) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, contractionFactor C_fluct b₀ g₀Sq k ≤ 1 / 2 := by
  have htend : Tendsto (fun k => C_fluct * gSq b₀ g₀Sq k) atTop (𝓝 0) := by
    simpa [mul_zero] using (gSq_tendsto_zero hb hg).const_mul C_fluct
  have hev : ∀ᶠ k in atTop, C_fluct * gSq b₀ g₀Sq k < 1 / 4 :=
    htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  rcases Filter.eventually_atTop.mp hev with ⟨k₀, hk₀⟩
  refine ⟨k₀, fun k hk => ?_⟩
  unfold contractionFactor
  linarith [hk₀ k hk]

/-- **Uniform-in-Scale Boundedness from One-Step Contraction + Summable Error:**
    If `0 ≤ a k`, `a (k + 1) ≤ q * a k + ε k` with `q ≤ 1`, `0 ≤ ε k`, and
    `Summable ε`, then `∀ k, a k ≤ a 0 + ∑' j, ε j`. -/
theorem rgEff_uniform_bounded (a ε : ℕ → ℝ) (q : ℝ)
    (hq1 : q ≤ 1)
    (ha_nn : ∀ k, 0 ≤ a k)
    (hε_nn : ∀ k, 0 ≤ ε k)
    (hsum : Summable ε)
    (hstep : ∀ k, a (k + 1) ≤ q * a k + ε k) :
    ∀ k : ℕ, a k ≤ a 0 + ∑' j : ℕ, ε j := by
  have hpart : ∀ k : ℕ, a k ≤ a 0 + ∑ j ∈ Finset.range k, ε j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hq_le : q * a k ≤ a k := by
        calc
          q * a k ≤ 1 * a k := mul_le_mul_of_nonneg_right hq1 (ha_nn k)
          _ = a k := one_mul _
      linarith [hstep k]
  intro k
  have hle_tsum : ∑ j ∈ Finset.range k, ε j ≤ ∑' j : ℕ, ε j :=
    hsum.sum_le_tsum (Finset.range k) (fun j _ => hε_nn j)
  linarith [hpart k]

/-- **UV Convergence to the Gaussian Fixed Point (`a k → 0`):**
    Under strict contraction `0 ≤ q < 1` and vanishing per-scale error `ε k → 0`,
    the irrelevant effective-action norm `a k` converges to `0` as `k → ∞`. -/
theorem rgEff_tendsto_zero (a ε : ℕ → ℝ) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ha_nn : ∀ k, 0 ≤ a k)
    (hε_nn : ∀ k, 0 ≤ ε k)
    (hε_zero : Tendsto ε atTop (𝓝 0))
    (hstep : ∀ k, a (k + 1) ≤ q * a k + ε k) :
    Tendsto a atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have h1q : 0 < 1 - q := by linarith
  have hδ2 : 0 < δ * (1 - q) / 2 := by positivity
  rcases (Metric.tendsto_atTop.mp hε_zero) (δ * (1 - q) / 2) hδ2 with ⟨N₁, hN₁⟩
  have htail : ∀ n : ℕ, a (N₁ + n) ≤ q ^ n * a N₁ + δ / 2 := by
    intro n
    induction n with
    | zero =>
      simp
      linarith
    | succ n ih =>
      have hε_le : ε (N₁ + n) ≤ δ * (1 - q) / 2 := by
        have h := hN₁ (N₁ + n) (Nat.le_add_right N₁ n)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hε_nn _)] at h
        exact le_of_lt h
      have hst : a (N₁ + (n + 1)) ≤ q * a (N₁ + n) + ε (N₁ + n) := by
        simpa [Nat.add_assoc] using hstep (N₁ + n)
      have hmul : q * a (N₁ + n) ≤ q * (q ^ n * a N₁ + δ / 2) :=
        mul_le_mul_of_nonneg_left ih hq0
      have halg : q * (q ^ n * a N₁ + δ / 2) + δ * (1 - q) / 2 =
          q ^ (n + 1) * a N₁ + δ / 2 := by
        rw [pow_succ']
        ring
      linarith
  have hpow : Tendsto (fun n : ℕ => q ^ n * a N₁) atTop (𝓝 0) := by
    simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (a N₁)
  rcases (Metric.tendsto_atTop.mp hpow) (δ / 2) (by linarith) with ⟨N₂, hN₂⟩
  refine ⟨N₁ + N₂, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn k)]
  have hsub : N₂ ≤ k - N₁ := Nat.le_sub_of_add_le' hk
  have hrew : N₁ + (k - N₁) = k := Nat.add_sub_of_le (le_trans (Nat.le_add_right N₁ N₂) hk)
  have h1 := htail (k - N₁)
  rw [hrew] at h1
  have h2 := hN₂ (k - N₁) hsub
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hq0 _) (ha_nn N₁))] at h2
  linarith

/-- **Headline Bridge Theorem (4D `SU(2)` Block-Spin RG Contraction + Uniform
    Effective-Action Bound + Continuum Mass-Gap Survival):**
    Directly couples our derived one-step `L = 2` effective-action contraction
    (`derived_one_step_rg_contraction`) to `BalabanSmallLargeFieldRG.suN_balaban_continuum_mass_gap_survival`
    at `N = 2` (`b₀ = ymBeta0 2 = 11 / (24 π²)`):
    1. There exists a UV scale `k₀` beyond which BOTH `contractionFactor ≤ 1/2`
       AND `balabanErr ≤ 1/2`.
    2. Any concrete sequence of effective irrelevant actions `R : ℕ → (ι → ℝ)`
       generated by `R (k + 1) = rgEffStep Δ (M k) (rem k) (R k)` obeying the
       `O(g_k²)` fluctuation mixing and `balabanErr` remainder bounds is
       **uniformly bounded** for all `k ≥ k₀` by
       `effNorm w (R k₀) + ∑' j, balabanErr ... (k₀ + j)` AND **converges to 0**
       (`effNorm w (R k) → 0` as `k → ∞`).
    3. Any real sequence `m` with `m k₀ > 0` and per-step loss `(1 - ε k) * m k ≤ m (k + 1)`,
       `0 ≤ ε k ≤ balabanErr ... k`, obeys `m k₀ * exp(-2 * ∑' j, ε (k₀ + j)) ≤ m k`.
       (Alignment note 2026-12-03: `m`, `ε`, `R`, `M`, `rem` are arbitrary sequences; no
       Wilson-measure mass or effective action enters, so "mass-gap survival" names this
       real-sequence implication, not a property of the 4D theory.) -/
theorem su2_blockSpin_rg_uniform_bound_and_mass_gap_survival
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {Δ : ι → ℕ} (hΔ : ∀ i, 2 ≤ Δ i)
    {C_fluct C_pert C_lf c g₀Sq : ℝ}
    (hCp : 0 ≤ C_pert) (hClf : 0 ≤ C_lf)
    (hc : 0 < c) (hg : 0 < g₀Sq) :
    ∃ k₀ : ℕ,
      (∀ k ≥ k₀, contractionFactor C_fluct (ymBeta0 2) g₀Sq k ≤ 1 / 2) ∧
      (∀ k ≥ k₀, balabanErr C_pert C_lf c (ymBeta0 2) g₀Sq k ≤ 1 / 2) ∧
      (∀ (R : ℕ → (ι → ℝ)) (M : ℕ → ι → ι → ℝ) (rem : ℕ → ι → ℝ),
        (∀ k, R (k + 1) = rgEffStep Δ (M k) (rem k) (R k)) →
        (∀ k i, ∑ j : ι, |M k i j| * w j ≤ C_fluct * gSq (ymBeta0 2) g₀Sq k * w i) →
        (∀ k i, |rem k i| ≤ balabanErr C_pert C_lf c (ymBeta0 2) g₀Sq k * w i) →
        (∀ k ≥ k₀,
          effNorm w (R k) ≤
            effNorm w (R k₀) + ∑' j : ℕ, balabanErr C_pert C_lf c (ymBeta0 2) g₀Sq (k₀ + j)) ∧
        Tendsto (fun k => effNorm w (R k)) atTop (𝓝 0)) ∧
      (∀ (m ε : ℕ → ℝ),
        0 < m k₀ →
        (∀ k, 0 ≤ ε k) →
        (∀ k, ε k ≤ balabanErr C_pert C_lf c (ymBeta0 2) g₀Sq k) →
        (∀ k, (1 - ε k) * m k ≤ m (k + 1)) →
        0 < m k₀ * Real.exp (-2 * ∑' j, ε (k₀ + j)) ∧
        ∀ k ≥ k₀, m k₀ * Real.exp (-2 * ∑' j, ε (k₀ + j)) ≤ m k) := by
  have hb : 0 < ymBeta0 2 := ymBeta0_two_pos
  rcases exists_uv_scale_contractionFactor_le_half (C_fluct := C_fluct) hb hg with ⟨k₁, hk₁⟩
  rcases exists_uv_scale_balabanErr_le_half (C_pert := C_pert) (C_lf := C_lf) hc hb hg with ⟨k₂, hk₂⟩
  refine ⟨max k₁ k₂,
    fun k hk => hk₁ k (le_trans (le_max_left k₁ k₂) hk),
    fun k hk => hk₂ k (le_trans (le_max_right k₁ k₂) hk), ?_, ?_⟩
  · intro R M rem hR hM hrem
    set k₀ := max k₁ k₂
    have hsum_err : Summable (balabanErr C_pert C_lf c (ymBeta0 2) g₀Sq) :=
      summable_balabanErr hc hb hg
    have hsum_shift : Summable (fun j : ℕ => balabanErr C_pert C_lf c (ymBeta0 2) g₀Sq (k₀ + j)) := by
      have h := (summable_nat_add_iff k₀).mpr hsum_err
      simpa [Nat.add_comm] using h
    have hstep_shift :
        ∀ j : ℕ,
          effNorm w (R (k₀ + (j + 1))) ≤
            (1 / 2 : ℝ) * effNorm w (R (k₀ + j)) +
              balabanErr C_pert C_lf c (ymBeta0 2) g₀Sq (k₀ + j) := by
      intro j
      have h1 : effNorm w (R (k₀ + j + 1)) ≤
          contractionFactor C_fluct (ymBeta0 2) g₀Sq (k₀ + j) * effNorm w (R (k₀ + j)) +
            balabanErr C_pert C_lf c (ymBeta0 2) g₀Sq (k₀ + j) := by
        rw [hR (k₀ + j)]
        exact derived_one_step_rg_contraction hw hΔ (k₀ + j) (hM (k₀ + j)) (hrem (k₀ + j)) (R (k₀ + j))
      have hq : contractionFactor C_fluct (ymBeta0 2) g₀Sq (k₀ + j) ≤ 1 / 2 :=
        hk₁ (k₀ + j) (le_trans (le_max_left k₁ k₂) (Nat.le_add_right k₀ j))
      have hmul :
          contractionFactor C_fluct (ymBeta0 2) g₀Sq (k₀ + j) * effNorm w (R (k₀ + j)) ≤
            (1 / 2 : ℝ) * effNorm w (R (k₀ + j)) :=
        mul_le_mul_of_nonneg_right hq (effNorm_nonneg hw (R (k₀ + j)))
      have hrew : k₀ + (j + 1) = k₀ + j + 1 := (Nat.add_assoc k₀ j 1).symm
      rw [hrew]
      linarith
    have hbound_shift :=
      rgEff_uniform_bounded (fun j => effNorm w (R (k₀ + j)))
        (fun j => balabanErr C_pert C_lf c (ymBeta0 2) g₀Sq (k₀ + j))
        (1 / 2) (by norm_num)
        (fun j => effNorm_nonneg hw _)
        (fun j => balabanErr_nonneg hCp hClf _)
        hsum_shift hstep_shift
    have hshift_tend : Tendsto (fun j : ℕ => k₀ + j) atTop atTop := by
      have h : (fun j : ℕ => k₀ + j) = (fun j : ℕ => j + k₀) := funext (Nat.add_comm k₀)
      rw [h]
      exact tendsto_add_atTop_nat k₀
    have htend_shift :
        Tendsto (fun j => effNorm w (R (k₀ + j))) atTop (𝓝 0) :=
      rgEff_tendsto_zero (fun j => effNorm w (R (k₀ + j)))
        (fun j => balabanErr C_pert C_lf c (ymBeta0 2) g₀Sq (k₀ + j))
        (1 / 2) (by norm_num) (by norm_num)
        (fun j => effNorm_nonneg hw _)
        (fun j => balabanErr_nonneg hCp hClf _)
        ((balabanErr_tendsto_zero hc hb hg).comp hshift_tend)
        hstep_shift
    refine ⟨?_, ?_⟩
    · intro k hk
      have hrew : k₀ + (k - k₀) = k := Nat.add_sub_of_le hk
      have hb' := hbound_shift (k - k₀)
      simpa [hrew] using hb'
    · exact (tendsto_add_atTop_iff_nat k₀).mp (by simpa [Nat.add_comm] using htend_shift)
  · intro m ε hmk₀ hε_nn hε_le hstep
    set k₀ := max k₁ k₂
    have hsum_ε : Summable ε :=
      Summable.of_nonneg_of_le hε_nn hε_le (summable_balabanErr hc hb hg)
    have hsum_shift : Summable (fun j : ℕ => ε (k₀ + j)) := by
      have h := (summable_nat_add_iff k₀).mpr hsum_ε
      simpa [Nat.add_comm] using h
    have hε_shift_bounds : ∀ j : ℕ, 0 ≤ ε (k₀ + j) ∧ ε (k₀ + j) ≤ 1 / 2 := by
      intro j
      refine ⟨hε_nn (k₀ + j), ?_⟩
      exact le_trans (hε_le (k₀ + j))
        (hk₂ (k₀ + j) (le_trans (le_max_right k₁ k₂) (Nat.le_add_right k₀ j)))
    have hstep_shift : ∀ j : ℕ, (1 - ε (k₀ + j)) * m (k₀ + j) ≤ m (k₀ + (j + 1)) := by
      intro j
      simpa [Nat.add_assoc] using hstep (k₀ + j)
    have hbase :=
      continuum_mass_gap_uniform_lower_bound
        (fun j => m (k₀ + j)) (fun j => ε (k₀ + j))
        (by simpa using hmk₀) hε_shift_bounds hsum_shift hstep_shift
    refine ⟨by simpa using hbase.1, ?_⟩
    intro k hk
    have hrew : k₀ + (k - k₀) = k := Nat.add_sub_of_le hk
    have hbound := hbase.2 (k - k₀)
    simpa [hrew] using hbound

-- ============================================================================
-- Section 7: Axiom Audit on Headline Theorems
-- ============================================================================

#print axioms blockLink_gauge_covariant
#print axioms qNormSq_qAvg_pos_of_hemisphere
#print axioms blockAvgSU2_gauge_covariant
#print axioms B_block_gauge_covariant
#print axioms coarse_wilsonAction_fine_gauge_invariant
#print axioms isProbabilityMeasure_blockedGaugeMeasure
#print axioms coarse_observable_expectation_transport
#print axioms blockedMeasure_fine_gauge_invariant
#print axioms fluctuation_integral_small_large_split_bound
#print axioms derived_one_step_rg_contraction
#print axioms rgEff_uniform_bounded
#print axioms rgEff_tendsto_zero
#print axioms su2_blockSpin_rg_uniform_bound_and_mass_gap_survival

end MathIR.YM.PhysicalBlockSpinRG
