/-
  MathIR/YM/SU2PhysicalTransferEigenbasisBridge.lean
  --------------------------------------------------
  Countable Orthonormal Eigenbasis, Compactness, Spectral Maximum `r0` (Simple Multiplicity 1),
  and Normalized Spectral Partition Sum for `R ≥ 2`, `β ≥ 0` (`seq 3526` / `seq 3534`, 2026-12-02;
  `leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`, zero `admit`,
  zero `axiom`, zero `native_decide`, zero warnings, standard axioms
  `[propext, Classical.choice, Quot.sound]` only).

  Companion report: `proofs/reports/YM_PHYSICAL_TRANSFER_EIGENBASIS_2026_12_02.md`.

  What IS formally proved (all KERNEL-CHECKED, without assuming compactness or an eigenbasis):

  1. **General Compact Self-Adjoint Positive Hilbert–Schmidt Spectral Theorem (Section 1):**
     - `isCompactOperator_of_hilbertSchmidt`: any self-adjoint Hilbert–Schmidt operator
       `A : H →L[ℝ] H` is compact (`IsCompactOperator A`), proved via finite-rank partial-sum
       approximants `approx A b F` and `isCompactOperator_of_tendsto`.
     - `exists_top_eigenvector_of_compact_selfAdjoint_nonneg`: any nonzero compact self-adjoint
       positive-semidefinite operator `A : H →L[ℝ] H` attains its operator norm `‖A‖ > 0` at a
       unit eigenvector `u` (`‖u‖ = 1`, `A u = ‖A‖ • u`), proved directly from
       `Rayleigh.norm_eq_iSup_rayleighQuotient`, `‖A x - ‖A‖ x‖² ≤ 2‖A‖(‖A‖ - ⟪x, A x⟫)`,
       and `IsCompactOperator.isCompact_closure_image_closedBall`.
     - `compact_selfAdjoint_nonneg_hs_spectral`: constructive inductive extraction of the
       monotone eigenvalue sequence `lam : ℕ → ℝ` (`lam (n+1) ≤ lam n`, `Tendsto lam atTop (𝓝 0)`),
       vectors `e : ℕ → H` (`A (e n) = lam n • e n`), strictly positive index set
       `PosIdx := {n : ℕ // 0 < lam n}` with orthonormal `e|_{PosIdx}`, exact orthogonal
       complement `(span (e|_{PosIdx}))ᗮ = ker A`, and a `HilbertBasis PosIdx ℝ (ker A)ᗮ`.

  2. **Canonical Physical Transfer Operator `physTransferOpL2 S β` (`0 ≤ β`) (Section 2):**
     - `physTransferOpL2_selfAdjoint`, `physTransferOpL2_inner_nonneg`, `physTransferOpL2_hs`
       (from `physSubspace_transferOp_pow_trace_eq_seamGauge` at `R = 2`), and
       `physTransferOpL2_isCompact` (`IsCompactOperator (physTransferOpL2 S β)`).
     - Concrete positive-sector eigenbasis `physEigenbasis S β hβ` (`physEigenval`, `physEigenvec`,
       `physPosIdx := {n : ℕ // 0 < physEigenval S β hβ n}`), separating zero eigenvalues into
       `LinearMap.ker (physTransferOpL2 S β).toLinearMap` so `0^R = 0` contributes nothing to
       the `R ≥ 2` trace and `E_k = -log(λ_k / r0)` is well-defined on `physPosIdx` (`seq 3534`).

  3. **Spectral Maximum `r0`, Simple Multiplicity 1, & Normalized Spectral Partition Sum (`R ≥ 2`, `0 ≤ β`):**
     - `psi0Phys E : physSubspace S` (unit gauge-invariant `L²` lift of `E.ψ0` with
       `physTransferOpL2 S β (psi0Phys E) = E.r0 • psi0Phys E`).
     - `physTransferOpL2_opNorm_eq_r0` (`‖physTransferOpL2 S β‖ = E.r0`) and
       `physEigenval_zero_eq_r0` (`physEigenval S β hβ 0 = E.r0`).
     - `physTransferOpL2_r0_eigenspace_simple` (multiplicity 1 via lifted
       `transferOpNorm_finite_volume_doeblin_gap`) and `physEigenval_excited_le_doeblin`
       (`∀ n ≥ 1, physEigenval S β hβ n ≤ (1 - (c_min/c_max)²) * E.r0 < E.r0`).
     - `seamGauge_eq_tsum_physEigenval_pow` (`R ≥ 2`, `0 ≤ β`):
       `seamGaugeProjectedCyclicKernelIntegral S β R = ∑' k : physPosIdx S β hβ, (physEigenval S β hβ k.1) ^ R`.
     - `normalized_seamGauge_eq_tsum_exp_neg_energy` (`R ≥ 2`, `0 ≤ β`):
       `seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R = ∑' k, (λ_k / E.r0)^R = ∑' k, exp (-R * E_k)`
       with `E_0 = 0` and `E_k > 0` for all `k.1 ≠ 0`.

  classification: derived_lemma (constructive compact self-adjoint Hilbert–Schmidt spectral
    theorem instantiated on canonical `physTransferOpL2 S β` for `β ≥ 0` and `R ≥ 2`).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - **`R = 1` is explicitly OPEN:** relies on `physSubspace_transferOp_pow_trace_eq_seamGauge`
    (`R ≥ 2`). Does NOT prove `∑' k, λ_k < ∞` or `R = 1` trace-class / Mercer identity.
  - **Negative `β < 0`:** OS positivity (`transferOpL2_inner_nonneg`) is proved for `0 ≤ β`;
    this eigenbasis construction is scoped to physical `0 ≤ β`.
  - **Uniform-in-volume spectral gap / cluster bounds / `f_inf = log r0`:** the finite-volume
    Doeblin gap `1 - (c_min/c_max)²` collapses exponentially in volume `|S|` and coupling `β`;
    does NOT prove a volume-uniform gap, a winding-cluster bound, or the continuum 4D mass gap.
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.BridgeTwoPeriodicFirstDifference
import MathIR.YM.SU2PhysicalTransferOperatorTraceBridge
import MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal RealInnerProductSpace
open MeasureTheory Filter Topology TopologicalSpace
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.ResamplingTransferComparator
open MathIR.YM.SU2PeriodicTemporalWindingClusterTrace
open MathIR.YM.SU2PhysicalTransferOperatorTrace

namespace MathIR.YM.SU2PhysicalTransferEigenbasis

noncomputable section

-- ============================================================================
-- Section 1: Compact Self-Adjoint Positive Hilbert–Schmidt Spectral Theorem
-- ============================================================================

section CompactSelfAdjointSpectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Helper: Parseval identity in `ℝ≥0∞` for any Hilbert basis. -/
private lemma hilbertBasis_parseval_enn {ι : Type*} (b : HilbertBasis ι ℝ H) (v : H) :
    ENNReal.ofReal (‖v‖ ^ 2) = ∑' i, ENNReal.ofReal (⟪b i, v⟫ ^ 2) := by
  have hhs : HasSum (fun i => ⟪(b.repr v) i, (b.repr v) i⟫) ⟪b.repr v, b.repr v⟫ :=
    lp.hasSum_inner (b.repr v) (b.repr v)
  have hnorm : ⟪b.repr v, b.repr v⟫ = ‖v‖ ^ 2 := by
    rw [LinearIsometryEquiv.inner_map_map, real_inner_self_eq_norm_sq]
  rw [hnorm] at hhs
  have hhs' : HasSum (fun i => ⟪b i, v⟫ ^ 2) (‖v‖ ^ 2) := by
    refine hhs.congr_fun fun i => ?_
    rw [RCLike.inner_apply, conj_trivial, ← sq, b.repr_apply_apply]
  rw [← hhs'.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) hhs'.summable]

omit [CompleteSpace H] in
/-- Helper: Hilbert–Schmidt norm squared is basis-independent for any self-adjoint operator
(proved via Parseval + `ENNReal.tsum_comm`, with NO countability assumption on index sets). -/
lemma hs_norm_sq_basis_independent {ι₁ ι₂ : Type*}
    (A : H →L[ℝ] H) (hsa : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (b₁ : HilbertBasis ι₁ ℝ H) (b₂ : HilbertBasis ι₂ ℝ H)
    (h1 : Summable (fun i => ‖A (b₁ i)‖ ^ 2)) :
    Summable (fun j => ‖A (b₂ j)‖ ^ 2) ∧
      ∑' j, ‖A (b₂ j)‖ ^ 2 = ∑' i, ‖A (b₁ i)‖ ^ 2 := by
  have heq_enn : ∑' j, ENNReal.ofReal (‖A (b₂ j)‖ ^ 2) = ∑' i, ENNReal.ofReal (‖A (b₁ i)‖ ^ 2) := by
    calc ∑' j, ENNReal.ofReal (‖A (b₂ j)‖ ^ 2)
        = ∑' j, ∑' i, ENNReal.ofReal (⟪b₁ i, A (b₂ j)⟫ ^ 2) :=
          tsum_congr fun j => hilbertBasis_parseval_enn b₁ (A (b₂ j))
      _ = ∑' i, ∑' j, ENNReal.ofReal (⟪b₁ i, A (b₂ j)⟫ ^ 2) := ENNReal.tsum_comm
      _ = ∑' i, ∑' j, ENNReal.ofReal (⟪b₂ j, A (b₁ i)⟫ ^ 2) := by
          refine tsum_congr fun i => tsum_congr fun j => ?_
          rw [← hsa, real_inner_comm]
      _ = ∑' i, ENNReal.ofReal (‖A (b₁ i)‖ ^ 2) :=
          tsum_congr fun i => (hilbertBasis_parseval_enn b₂ (A (b₁ i))).symm
  have h1_enn : ∑' i, ENNReal.ofReal (‖A (b₁ i)‖ ^ 2) = ENNReal.ofReal (∑' i, ‖A (b₁ i)‖ ^ 2) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) h1).symm
  have hne_top : ∑' j, ENNReal.ofReal (‖A (b₂ j)‖ ^ 2) ≠ ⊤ := by
    rw [heq_enn, h1_enn]; exact ENNReal.ofReal_ne_top
  have h2 : Summable (fun j => ‖A (b₂ j)‖ ^ 2) := by
    let g : ι₂ → ℝ≥0 := fun j => ⟨‖A (b₂ j)‖ ^ 2, sq_nonneg _⟩
    have hcoe : (fun j => ENNReal.ofReal (‖A (b₂ j)‖ ^ 2)) = fun j => (g j : ℝ≥0∞) :=
      funext fun j => ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)
    rw [hcoe] at hne_top
    exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hne_top)
  refine ⟨h2, ?_⟩
  have hof : ENNReal.ofReal (∑' j, ‖A (b₂ j)‖ ^ 2) = ENNReal.ofReal (∑' i, ‖A (b₁ i)‖ ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg _) h2, heq_enn, h1_enn]
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => sq_nonneg _)
    (tsum_nonneg fun _ => sq_nonneg _)).mp hof

/-- Finite-rank partial-sum approximant `x ↦ ∑ i ∈ F, ⟪b i, x⟫ • A (b i)`. -/
def hsApprox {ι : Type*} (A : H →L[ℝ] H) (b : HilbertBasis ι ℝ H) (F : Finset ι) :
    H →L[ℝ] H :=
  ∑ i ∈ F, (InnerProductSpace.toDual ℝ H (b i)).smulRight (A (b i))

lemma isCompactOperator_hsApprox {ι : Type*} (A : H →L[ℝ] H) (b : HilbertBasis ι ℝ H)
    (F : Finset ι) : IsCompactOperator (hsApprox A b F) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [hsApprox, Finset.sum_empty]
    change IsCompactOperator (0 : H → H)
    exact isCompactOperator_zero
  | @insert a s ha ih =>
    have heq : hsApprox A b (insert a s) =
        (InnerProductSpace.toDual ℝ H (b a)).smulRight (A (b a)) + hsApprox A b s := by
      unfold hsApprox; rw [Finset.sum_insert ha]
    rw [heq]
    have hrank1 : IsCompactOperator ((InnerProductSpace.toDual ℝ H (b a)).smulRight (A (b a))) := by
      have h1 : IsCompactOperator (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (A (b a))) := by
        refine (isCompactOperator_iff_isCompact_closure_image_closedBall
          (f := (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (A (b a))).toLinearMap)
          (r := (1 : ℝ)) zero_lt_one).mpr ?_
        have himg : IsCompact
            ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (A (b a))) ''
              Metric.closedBall (0 : ℝ) 1) :=
          (isCompact_closedBall (0 : ℝ) 1).image
            (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (A (b a))).continuous
        change IsCompact (closure ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (A (b a))) ''
          Metric.closedBall (0 : ℝ) 1))
        rwa [himg.isClosed.closure_eq]
      exact h1.comp_clm (InnerProductSpace.toDual ℝ H (b a))
    exact hrank1.add ih

/-- **Any self-adjoint Hilbert–Schmidt operator is compact (`IsCompactOperator A`).** -/
theorem isCompactOperator_of_hilbertSchmidt {ι : Type*}
    (A : H →L[ℝ] H) (hsa : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (b : HilbertBasis ι ℝ H) (hHS : Summable (fun i => ‖A (b i)‖ ^ 2)) :
    IsCompactOperator A := by
  classical
  -- Tail norm bound: `‖A - hsApprox A b F‖ ≤ √(∑' i, if i ∈ F then 0 else ‖A (b i)‖²)`
  have htail_bound : ∀ (F : Finset ι) (x : H),
      ‖(A - hsApprox A b F) x‖ ^ 2 ≤
        ((∑' i, ‖A (b i)‖ ^ 2) - ∑ i ∈ F, ‖A (b i)‖ ^ 2) * ‖x‖ ^ 2 := by
    intro F x
    set r : H := x - ∑ i ∈ F, ⟪b i, x⟫ • b i
    have hAr : (A - hsApprox A b F) x = A r := by
      rw [sub_apply, hsApprox, sum_apply, map_sub, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply, map_smul]
    rw [hAr]
    -- `⟪b i, r⟫ = 0` for `i ∈ F`, and `⟪b i, r⟫ = ⟪b i, x⟫` for `i ∉ F`
    have hr_inner : ∀ i : ι, ⟪b i, r⟫ = if i ∈ F then 0 else ⟪b i, x⟫ := by
      intro i
      dsimp only [r]
      rw [inner_sub_right, inner_sum]
      have hsum : ∑ k ∈ F, ⟪b i, ⟪b k, x⟫ • b k⟫ = if i ∈ F then ⟪b i, x⟫ else 0 := by
        have hterm : ∀ k ∈ F, ⟪b i, ⟪b k, x⟫ • b k⟫ = if k = i then ⟪b i, x⟫ else 0 := by
          intro k _
          rw [inner_smul_right]
          by_cases hki : k = i
          · subst hki; rw [if_pos rfl, real_inner_self_eq_norm_sq, b.orthonormal.1 k]; ring
          · rw [if_neg hki, b.orthonormal.2 (Ne.symm hki), mul_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      rw [hsum]
      split_ifs <;> ring
    have hr_norm_le : ‖r‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have h1 : ⟪r, ∑ i ∈ F, ⟪b i, x⟫ • b i⟫ = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [inner_smul_right, real_inner_comm (b i) r, hr_inner i, if_pos hi, mul_zero]
      have hdecomp : x = r + ∑ i ∈ F, ⟪b i, x⟫ • b i := by dsimp only [r]; abel
      conv_rhs => rw [hdecomp, norm_add_sq_real, h1]
      nlinarith [sq_nonneg ‖∑ i ∈ F, ⟪b i, x⟫ • b i‖]
    -- For each `j`, `⟪b j, A r⟫² ≤ (∑' i, if i ∈ F then 0 else ⟪b i, A (b j)⟫²) * ‖r‖²`
    have hparseval_enn : ∀ v : H,
        ENNReal.ofReal (‖v‖ ^ 2) = ∑' i, ENNReal.ofReal (⟪b i, v⟫ ^ 2) := by
      intro v
      have hhs : HasSum (fun i => ⟪(b.repr v) i, (b.repr v) i⟫) ⟪b.repr v, b.repr v⟫ :=
        lp.hasSum_inner (b.repr v) (b.repr v)
      have hnorm : ⟪b.repr v, b.repr v⟫ = ‖v‖ ^ 2 := by
        rw [LinearIsometryEquiv.inner_map_map, real_inner_self_eq_norm_sq]
      rw [hnorm] at hhs
      have hhs' : HasSum (fun i => ⟪b i, v⟫ ^ 2) (‖v‖ ^ 2) := by
        refine hhs.congr_fun fun i => ?_
        rw [RCLike.inner_apply, conj_trivial, ← sq, b.repr_apply_apply]
      rw [← hhs'.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) hhs'.summable]
    have hterm_le : ∀ j : ι,
        ⟪b j, A r⟫ ^ 2 ≤
          ((∑' i, ⟪b i, A (b j)⟫ ^ 2) - ∑ i ∈ F, ⟪b i, A (b j)⟫ ^ 2) * ‖r‖ ^ 2 := by
      intro j
      set w := A (b j) - ∑ i ∈ F, ⟪b i, A (b j)⟫ • b i
      have hinner_eq : ⟪b j, A r⟫ = ⟪w, r⟫ := by
        rw [← hsa (b j) r]
        dsimp only [w]
        rw [inner_sub_left, sum_inner]
        have h0 : ∑ i ∈ F, ⟪⟪b i, A (b j)⟫ • b i, r⟫ = 0 :=
          Finset.sum_eq_zero fun i hi => by
            rw [inner_smul_left, conj_trivial, hr_inner i, if_pos hi, mul_zero]
        rw [h0, sub_zero]
      have hw_sq : ‖w‖ ^ 2 = (∑' i, ⟪b i, A (b j)⟫ ^ 2) - ∑ i ∈ F, ⟪b i, A (b j)⟫ ^ 2 := by
        have hhs : HasSum (fun i => ⟪(b.repr (A (b j))) i, (b.repr (A (b j))) i⟫)
            ⟪b.repr (A (b j)), b.repr (A (b j))⟫ :=
          lp.hasSum_inner (b.repr (A (b j))) (b.repr (A (b j)))
        have hnorm : ⟪b.repr (A (b j)), b.repr (A (b j))⟫ = ‖A (b j)‖ ^ 2 := by
          rw [LinearIsometryEquiv.inner_map_map, real_inner_self_eq_norm_sq]
        rw [hnorm] at hhs
        have hts : ∑' i, ⟪b i, A (b j)⟫ ^ 2 = ‖A (b j)‖ ^ 2 := by
          have hhs' : HasSum (fun i => ⟪b i, A (b j)⟫ ^ 2) (‖A (b j)‖ ^ 2) := by
            refine hhs.congr_fun fun i => ?_
            rw [RCLike.inner_apply, conj_trivial, ← sq, b.repr_apply_apply]
          exact hhs'.tsum_eq
        rw [hts]
        have hsum_norm : ‖∑ i ∈ F, ⟪b i, A (b j)⟫ • b i‖ ^ 2 = ∑ i ∈ F, ⟪b i, A (b j)⟫ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, sum_inner]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [inner_sum]
          have ht : ∀ k ∈ F, ⟪⟪b i, A (b j)⟫ • b i, ⟪b k, A (b j)⟫ • b k⟫ =
              if k = i then ⟪b i, A (b j)⟫ ^ 2 else 0 := by
            intro k _
            rw [inner_smul_left, inner_smul_right, conj_trivial]
            by_cases hki : k = i
            · subst hki; rw [if_pos rfl, real_inner_self_eq_norm_sq, b.orthonormal.1 k]; ring
            · rw [if_neg hki, b.orthonormal.2 (Ne.symm hki)]; ring
          rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq', if_pos hi]
        have horth : ⟪w, ∑ i ∈ F, ⟪b i, A (b j)⟫ • b i⟫ = 0 := by
          dsimp only [w]
          rw [inner_sub_left, inner_sum, sum_inner]
          have hR : ∑ i ∈ F, ⟪⟪b i, A (b j)⟫ • b i, ∑ k ∈ F, ⟪b k, A (b j)⟫ • b k⟫ =
              ∑ i ∈ F, ⟪b i, A (b j)⟫ ^ 2 := by
            rw [← sum_inner, real_inner_self_eq_norm_sq, hsum_norm]
          have hL : ∑ i ∈ F, ⟪A (b j), ⟪b i, A (b j)⟫ • b i⟫ = ∑ i ∈ F, ⟪b i, A (b j)⟫ ^ 2 :=
            Finset.sum_congr rfl fun i _ => by
              rw [inner_smul_right, real_inner_comm]; ring
          rw [hL, hR, sub_self]
        have hdecomp : A (b j) = w + ∑ i ∈ F, ⟪b i, A (b j)⟫ • b i := by dsimp only [w]; abel
        have hpyth : ‖A (b j)‖ ^ 2 = ‖w‖ ^ 2 + ‖∑ i ∈ F, ⟪b i, A (b j)⟫ • b i‖ ^ 2 := by
          calc ‖A (b j)‖ ^ 2
              = ‖w + ∑ i ∈ F, ⟪b i, A (b j)⟫ • b i‖ ^ 2 := by rw [← hdecomp]
            _ = ‖w‖ ^ 2 + ‖∑ i ∈ F, ⟪b i, A (b j)⟫ • b i‖ ^ 2 := by
                rw [norm_add_sq_real, horth]; ring
        linarith
      rw [hinner_eq, ← hw_sq]
      have hcs := abs_real_inner_le_norm w r
      nlinarith [abs_nonneg ⟪w, r⟫, sq_abs ⟪w, r⟫, norm_nonneg w, norm_nonneg r]
    -- Sum over `j` in `ℝ≥0∞` using `ENNReal.tsum_comm`
    have htail_enn : ENNReal.ofReal (‖A r‖ ^ 2) ≤
        ENNReal.ofReal (((∑' i, ‖A (b i)‖ ^ 2) - ∑ i ∈ F, ‖A (b i)‖ ^ 2) * ‖r‖ ^ 2) := by
      have htail_nn : 0 ≤ (∑' i, ‖A (b i)‖ ^ 2) - ∑ i ∈ F, ‖A (b i)‖ ^ 2 :=
        sub_nonneg.mpr (hHS.sum_le_tsum F fun _ _ => sq_nonneg _)
      have hterm_ite : ∀ j : ι,
          ENNReal.ofReal ((∑' i, ⟪b i, A (b j)⟫ ^ 2) - ∑ i ∈ F, ⟪b i, A (b j)⟫ ^ 2) =
            ∑' i, if i ∈ F then (0 : ℝ≥0∞) else ENNReal.ofReal (⟪b i, A (b j)⟫ ^ 2) := by
        intro j
        have hhs : HasSum (fun i => ⟪(b.repr (A (b j))) i, (b.repr (A (b j))) i⟫)
            ⟪b.repr (A (b j)), b.repr (A (b j))⟫ :=
          lp.hasSum_inner (b.repr (A (b j))) (b.repr (A (b j)))
        have hsumm_j : Summable (fun i => ⟪b i, A (b j)⟫ ^ 2) := by
          refine hhs.summable.congr fun i => ?_
          rw [RCLike.inner_apply, conj_trivial, ← sq, b.repr_apply_apply]
        have hite_summ : Summable (fun i => if i ∈ F then (0 : ℝ) else ⟪b i, A (b j)⟫ ^ 2) :=
          Summable.of_nonneg_of_le (fun i => by split_ifs <;> positivity)
            (fun i => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]) hsumm_j
        have hadd_eq : (∑' i, if i ∈ F then (0 : ℝ) else ⟪b i, A (b j)⟫ ^ 2) +
            ∑ i ∈ F, ⟪b i, A (b j)⟫ ^ 2 = ∑' i, ⟪b i, A (b j)⟫ ^ 2 := by
          have hfin : ∑ i ∈ F, ⟪b i, A (b j)⟫ ^ 2 =
              ∑' i, if i ∈ F then ⟪b i, A (b j)⟫ ^ 2 else 0 := by
            rw [tsum_eq_sum (s := F) (fun _ h => if_neg h)]
            exact Finset.sum_congr rfl fun i hi => (if_pos hi).symm
          rw [hfin, ← hite_summ.tsum_add (summable_of_ne_finset_zero (s := F) (fun _ h => if_neg h))]
          refine tsum_congr fun i => ?_
          split_ifs <;> ring
        have hdiff_eq : (∑' i, ⟪b i, A (b j)⟫ ^ 2) - ∑ i ∈ F, ⟪b i, A (b j)⟫ ^ 2 =
            ∑' i, if i ∈ F then (0 : ℝ) else ⟪b i, A (b j)⟫ ^ 2 := by linarith
        rw [hdiff_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => by split_ifs <;> positivity) hite_summ]
        refine tsum_congr fun i => ?_
        split_ifs <;> simp
      have htail_ite : ENNReal.ofReal ((∑' i, ‖A (b i)‖ ^ 2) - ∑ i ∈ F, ‖A (b i)‖ ^ 2) =
          ∑' i, if i ∈ F then (0 : ℝ≥0∞) else ENNReal.ofReal (‖A (b i)‖ ^ 2) := by
        have hite_summ : Summable (fun i => if i ∈ F then (0 : ℝ) else ‖A (b i)‖ ^ 2) :=
          Summable.of_nonneg_of_le (fun i => by split_ifs <;> positivity)
            (fun i => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]) hHS
        have hadd_eq : (∑' i, if i ∈ F then (0 : ℝ) else ‖A (b i)‖ ^ 2) +
            ∑ i ∈ F, ‖A (b i)‖ ^ 2 = ∑' i, ‖A (b i)‖ ^ 2 := by
          have hfin : ∑ i ∈ F, ‖A (b i)‖ ^ 2 = ∑' i, if i ∈ F then ‖A (b i)‖ ^ 2 else 0 := by
            rw [tsum_eq_sum (s := F) (fun _ h => if_neg h)]
            exact Finset.sum_congr rfl fun i hi => (if_pos hi).symm
          rw [hfin, ← hite_summ.tsum_add (summable_of_ne_finset_zero (s := F) (fun _ h => if_neg h))]
          refine tsum_congr fun i => ?_
          split_ifs <;> ring
        have hdiff_eq : (∑' i, ‖A (b i)‖ ^ 2) - ∑ i ∈ F, ‖A (b i)‖ ^ 2 =
            ∑' i, if i ∈ F then (0 : ℝ) else ‖A (b i)‖ ^ 2 := by linarith
        rw [hdiff_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => by split_ifs <;> positivity) hite_summ]
        refine tsum_congr fun i => ?_
        split_ifs <;> simp
      calc ENNReal.ofReal (‖A r‖ ^ 2)
          = ∑' j, ENNReal.ofReal (⟪b j, A r⟫ ^ 2) := hparseval_enn (A r)
        _ ≤ ∑' j, ENNReal.ofReal (((∑' i, ⟪b i, A (b j)⟫ ^ 2) - ∑ i ∈ F, ⟪b i, A (b j)⟫ ^ 2) * ‖r‖ ^ 2) :=
            ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal (hterm_le j)
        _ = (∑' j, ENNReal.ofReal ((∑' i, ⟪b i, A (b j)⟫ ^ 2) - ∑ i ∈ F, ⟪b i, A (b j)⟫ ^ 2)) *
              ENNReal.ofReal (‖r‖ ^ 2) := by
            rw [← ENNReal.tsum_mul_right]
            refine tsum_congr fun j => ?_
            rw [ENNReal.ofReal_mul (sub_nonneg.mpr ?_)]
            have hhs : HasSum (fun i => ⟪(b.repr (A (b j))) i, (b.repr (A (b j))) i⟫)
                ⟪b.repr (A (b j)), b.repr (A (b j))⟫ :=
              lp.hasSum_inner (b.repr (A (b j))) (b.repr (A (b j)))
            have hsumm_j : Summable (fun i => ⟪b i, A (b j)⟫ ^ 2) := by
              refine hhs.summable.congr fun i => ?_
              rw [RCLike.inner_apply, conj_trivial, ← sq, b.repr_apply_apply]
            exact hsumm_j.sum_le_tsum F fun _ _ => sq_nonneg _
        _ = (∑' j, ∑' i, if i ∈ F then (0 : ℝ≥0∞) else ENNReal.ofReal (⟪b i, A (b j)⟫ ^ 2)) *
              ENNReal.ofReal (‖r‖ ^ 2) := by
            congr 1; exact tsum_congr hterm_ite
        _ = (∑' i, ∑' j, if i ∈ F then (0 : ℝ≥0∞) else ENNReal.ofReal (⟪b i, A (b j)⟫ ^ 2)) *
              ENNReal.ofReal (‖r‖ ^ 2) := by rw [ENNReal.tsum_comm]
        _ = (∑' i, if i ∈ F then (0 : ℝ≥0∞) else ENNReal.ofReal (‖A (b i)‖ ^ 2)) *
              ENNReal.ofReal (‖r‖ ^ 2) := by
            congr 1
            refine tsum_congr fun i => ?_
            by_cases hi : i ∈ F
            · simp [hi]
            · simp only [if_neg hi, hparseval_enn (A (b i))]
              refine tsum_congr fun j => ?_
              rw [← hsa, real_inner_comm]
        _ = ENNReal.ofReal (((∑' i, ‖A (b i)‖ ^ 2) - ∑ i ∈ F, ‖A (b i)‖ ^ 2) * ‖r‖ ^ 2) := by
            rw [← htail_ite, ← ENNReal.ofReal_mul htail_nn]
    have htail_nn : 0 ≤ (∑' i, ‖A (b i)‖ ^ 2) - ∑ i ∈ F, ‖A (b i)‖ ^ 2 :=
      sub_nonneg.mpr (hHS.sum_le_tsum F fun _ _ => sq_nonneg _)
    have hreal : ‖A r‖ ^ 2 ≤ ((∑' i, ‖A (b i)‖ ^ 2) - ∑ i ∈ F, ‖A (b i)‖ ^ 2) * ‖r‖ ^ 2 :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg htail_nn (sq_nonneg _))).mp htail_enn
    exact hreal.trans (mul_le_mul_of_nonneg_left hr_norm_le htail_nn)
  have hnorm_le : ∀ F : Finset ι,
      ‖A - hsApprox A b F‖ ≤ Real.sqrt ((∑' i, ‖A (b i)‖ ^ 2) - ∑ i ∈ F, ‖A (b i)‖ ^ 2) := by
    intro F
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have hsq := htail_bound F x
    have htail_nn : 0 ≤ (∑' i, ‖A (b i)‖ ^ 2) - ∑ i ∈ F, ‖A (b i)‖ ^ 2 :=
      sub_nonneg.mpr (hHS.sum_le_tsum F fun _ _ => sq_nonneg _)
    have hsq' : ‖(A - hsApprox A b F) x‖ ^ 2 ≤
        (Real.sqrt ((∑' i, ‖A (b i)‖ ^ 2) - ∑ i ∈ F, ‖A (b i)‖ ^ 2) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt htail_nn]; exact hsq
    nlinarith [norm_nonneg ((A - hsApprox A b F) x),
      mul_nonneg (Real.sqrt_nonneg ((∑' i, ‖A (b i)‖ ^ 2) - ∑ i ∈ F, ‖A (b i)‖ ^ 2)) (norm_nonneg x)]
  have htend_tail : Tendsto (fun F : Finset ι =>
      Real.sqrt ((∑' i, ‖A (b i)‖ ^ 2) - ∑ i ∈ F, ‖A (b i)‖ ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun F : Finset ι => ∑ i ∈ F, ‖A (b i)‖ ^ 2) atTop (𝓝 (∑' i, ‖A (b i)‖ ^ 2)) :=
      hHS.hasSum
    have h2 : Tendsto (fun F : Finset ι => (∑' i, ‖A (b i)‖ ^ 2) - ∑ i ∈ F, ‖A (b i)‖ ^ 2) atTop (𝓝 0) := by
      rw [← sub_self (∑' i, ‖A (b i)‖ ^ 2)]
      exact tendsto_const_nhds.sub h1
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h2
  have htend : Tendsto (fun F : Finset ι => hsApprox A b F) atTop (𝓝 A) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun F => ?_) htend_tail
    rw [norm_sub_rev]
    exact hnorm_le F
  exact isCompactOperator_of_tendsto htend (Eventually.of_forall (isCompactOperator_hsApprox A b))

omit [CompleteSpace H] in
/-- **Existence of Top Unit Eigenvector for any Nonzero Compact Self-Adjoint Positive Operator:**
If `A : H →L[ℝ] H` is compact, self-adjoint, positive-semidefinite, and `0 < ‖A‖`, then there
exists `u : H` with `‖u‖ = 1` and `A u = ‖A‖ • u`. -/
theorem exists_top_eigenvector_of_compact_selfAdjoint_nonneg
    (A : H →L[ℝ] H) (hcomp : IsCompactOperator A)
    (hsa : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hpos : ∀ x, 0 ≤ ⟪x, A x⟫) (hA : 0 < ‖A‖) :
    ∃ u : H, ‖u‖ = 1 ∧ A u = ‖A‖ • u := by
  have hsym : (A : H →ₗ[ℝ] H).IsSymmetric := hsa
  have hnorm_sup : ‖A‖ = ⨆ x : H, |A.rayleighQuotient x| :=
    A.norm_eq_iSup_rayleighQuotient hsym
  have hray_eq : ∀ x : H, |A.rayleighQuotient x| = ⟪x, A x⟫ / ‖x‖ ^ 2 := by
    intro x
    change |⟪A x, x⟫ / ‖x‖ ^ 2| = ⟪x, A x⟫ / ‖x‖ ^ 2
    rw [real_inner_comm, abs_of_nonneg (div_nonneg (hpos x) (sq_nonneg _))]
  -- For every `n : ℕ`, pick unit `x n` with `‖A‖ - 1 / (n + 1) < ⟪x n, A (x n)⟫`
  have hpick : ∀ n : ℕ, ∃ x : H, ‖x‖ = 1 ∧ ‖A‖ - 1 / ((n : ℝ) + 1) < ⟪x, A x⟫ := by
    intro n
    have hlt : max 0 (‖A‖ - 1 / ((n : ℝ) + 1)) < ‖A‖ := by
      have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact max_lt hA (by linarith)
    have hlt_sup : max 0 (‖A‖ - 1 / ((n : ℝ) + 1)) < ⨆ x : H, |A.rayleighQuotient x| :=
      hnorm_sup ▸ hlt
    obtain ⟨v, hlt_v⟩ := exists_lt_of_lt_ciSup hlt_sup
    have hv_ne : v ≠ 0 := by
      intro hv0
      subst hv0
      have h0 : |A.rayleighQuotient (0 : H)| = 0 := by
        rw [hray_eq, inner_zero_left, zero_div]
      have hpos_v : (0 : ℝ) < |A.rayleighQuotient (0 : H)| :=
        lt_of_le_of_lt (le_max_left _ _) hlt_v
      linarith
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hlt_v' : ‖A‖ - 1 / ((n : ℝ) + 1) < ⟪v, A v⟫ / ‖v‖ ^ 2 := by
      rw [← hray_eq v]
      exact lt_of_le_of_lt (le_max_right _ _) hlt_v
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
    · rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial]
      have heq : ‖v‖⁻¹ * (‖v‖⁻¹ * ⟪v, A v⟫) = ⟪v, A v⟫ / ‖v‖ ^ 2 := by
        field_simp [hv_pos.ne']
      rw [heq]
      exact hlt_v'
  choose x hx_norm hx_gt using hpick
  have hx_le : ∀ n : ℕ, ⟪x n, A (x n)⟫ ≤ ‖A‖ := fun n => by
    calc ⟪x n, A (x n)⟫ ≤ ‖x n‖ * ‖A (x n)‖ := real_inner_le_norm _ _
      _ ≤ ‖x n‖ * (‖A‖ * ‖x n‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
      _ = ‖A‖ := by rw [hx_norm n]; ring
  have hinner_tend : Tendsto (fun n => ⟪x n, A (x n)⟫) atTop (𝓝 ‖A‖) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ => ‖A‖ - 1 / ((n : ℝ) + 1))
      (h := fun _ => ‖A‖) ?_ tendsto_const_nhds (fun n => (hx_gt n).le) hx_le
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [sub_zero] using (tendsto_const_nhds (x := ‖A‖)).sub hinv
  -- Key identity: `‖A (x n) - ‖A‖ • x n‖² ≤ 2 ‖A‖ (‖A‖ - ⟪x n, A (x n)⟫) → 0`
  have hdiff_tend : Tendsto (fun n => A (x n) - ‖A‖ • x n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq_le : ∀ n, ‖A (x n) - ‖A‖ • x n‖ ^ 2 ≤ 2 * ‖A‖ * (‖A‖ - ⟪x n, A (x n)⟫) := by
      intro n
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hA, hx_norm n, mul_one, real_inner_comm (A (x n))]
      have hAx : ‖A (x n)‖ ^ 2 ≤ ‖A‖ ^ 2 := by
        have h1 : ‖A (x n)‖ ≤ ‖A‖ := by simpa [hx_norm n] using A.le_opNorm (x n)
        nlinarith [norm_nonneg (A (x n))]
      linarith
    have hbound_tend : Tendsto (fun n => Real.sqrt (2 * ‖A‖ * (‖A‖ - ⟪x n, A (x n)⟫))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => 2 * ‖A‖ * (‖A‖ - ⟪x n, A (x n)⟫)) atTop (𝓝 0) := by
        have hsub : Tendsto (fun n => ‖A‖ - ⟪x n, A (x n)⟫) atTop (𝓝 0) := by
          simpa only [sub_self] using (tendsto_const_nhds (x := ‖A‖)).sub hinner_tend
        simpa only [mul_zero] using hsub.const_mul (2 * ‖A‖)
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h1
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hbound_tend
    have hnn : 0 ≤ 2 * ‖A‖ * (‖A‖ - ⟪x n, A (x n)⟫) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (hx_le n))
    calc ‖A (x n) - ‖A‖ • x n‖ = Real.sqrt (‖A (x n) - ‖A‖ • x n‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (2 * ‖A‖ * (‖A‖ - ⟪x n, A (x n)⟫)) := Real.sqrt_le_sqrt (hsq_le n)
  -- Compactness of `closure (A '' closedBall 0 1)` gives a convergent subsequence `A (x (φ k)) → y`
  have hK : IsCompact (closure (A '' Metric.closedBall (0 : H) 1)) :=
    hcomp.isCompact_closure_image_closedBall 1
  have hmem : ∀ n, A (x n) ∈ closure (A '' Metric.closedBall (0 : H) 1) := fun n =>
    subset_closure ⟨x n, by simp [Metric.mem_closedBall, hx_norm n], rfl⟩
  obtain ⟨y, _, φ, hφ_mono, hφ_tend⟩ := hK.tendsto_subseq hmem
  set u : H := ‖A‖⁻¹ • y
  have hx_tend : Tendsto (fun k => x (φ k)) atTop (𝓝 u) := by
    have hdiff_sub : Tendsto (fun k => A (x (φ k)) - ‖A‖ • x (φ k)) atTop (𝓝 0) :=
      hdiff_tend.comp hφ_mono.tendsto_atTop
    have hsm_tend : Tendsto (fun k => ‖A‖ • x (φ k)) atTop (𝓝 y) := by
      have heq : (fun k => ‖A‖ • x (φ k)) = fun k => A (x (φ k)) - (A (x (φ k)) - ‖A‖ • x (φ k)) := by
        funext k; abel
      rw [heq]
      simpa only [Function.comp_def, sub_zero] using hφ_tend.sub hdiff_sub
    have hinv_tend := hsm_tend.const_smul (‖A‖⁻¹ : ℝ)
    refine hinv_tend.congr fun k => ?_
    rw [smul_smul, inv_mul_cancel₀ hA.ne', one_smul]
  have hu_norm : ‖u‖ = 1 := by
    have h1 : Tendsto (fun k => ‖x (φ k)‖) atTop (𝓝 ‖u‖) :=
      (continuous_norm.tendsto u).comp hx_tend
    have h2 : Tendsto (fun k => ‖x (φ k)‖) atTop (𝓝 (1 : ℝ)) := by
      simp_rw [hx_norm]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hAu : A u = ‖A‖ • u := by
    have h1 : Tendsto (fun k => A (x (φ k))) atTop (𝓝 (A u)) :=
      (A.continuous.tendsto u).comp hx_tend
    have hEq : A u = y := tendsto_nhds_unique h1 hφ_tend
    rw [hEq]
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hA.ne', one_smul]
  exact ⟨u, hu_norm, hAu⟩

/-- Restriction of a self-adjoint operator `A` to a closed `A`-invariant subspace `V`. -/
def restrictSelfAdjoint (A : H →L[ℝ] H) (V : Submodule ℝ H) (hV : ∀ v ∈ V, A v ∈ V) :
    V →L[ℝ] V :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨A x.1, hV x.1 x.2⟩
      map_add' := fun x y => Subtype.ext (A.map_add x.1 y.1)
      map_smul' := fun c x => Subtype.ext (A.map_smul c x.1) }
    ‖A‖
    (fun x => A.le_opNorm x.1)

omit [CompleteSpace H] in
lemma restrictSelfAdjoint_isCompact (A : H →L[ℝ] H) (hcomp : IsCompactOperator A)
    (V : Submodule ℝ H) [CompleteSpace V] (hV : ∀ v ∈ V, A v ∈ V) :
    IsCompactOperator (restrictSelfAdjoint A V hV) :=
  hcomp.restrict' hV

omit [CompleteSpace H] in
lemma restrictSelfAdjoint_opNorm_le_of_le (A : H →L[ℝ] H)
    {V W : Submodule ℝ H} (hVW : V ≤ W)
    (hV : ∀ v ∈ V, A v ∈ V) (hW : ∀ w ∈ W, A w ∈ W) :
    ‖restrictSelfAdjoint A V hV‖ ≤ ‖restrictSelfAdjoint A W hW‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (restrictSelfAdjoint A W hW)) fun x =>
    (restrictSelfAdjoint A W hW).le_opNorm ⟨x.1, hVW x.2⟩

omit [CompleteSpace H] in
/-- Clean invariant subspace lemma: if `∀ k, A (vec k) = val k • vec k` and `A` is self-adjoint,
then `(span (range vec))ᗮ` is `A`-invariant. -/
lemma orth_span_invariant {ι : Type*} (A : H →L[ℝ] H) (hsa : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (vec : ι → H) (val : ι → ℝ) (heig : ∀ k, A (vec k) = val k • vec k) :
    ∀ v ∈ (Submodule.span ℝ (Set.range vec))ᗮ, A v ∈ (Submodule.span ℝ (Set.range vec))ᗮ := by
  intro v hv
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro u hu
  refine Submodule.span_induction (p := fun u _ => ⟪u, A v⟫ = 0) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨k, rfl⟩
    rw [← hsa, heig k, inner_smul_left, conj_trivial,
      hv (vec k) (Submodule.subset_span ⟨k, rfl⟩), mul_zero]
  · simp
  · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
  · intro c x _ hx; rw [inner_smul_left, conj_trivial, hx, mul_zero]

/-- Clean inductive spectral extraction for any compact self-adjoint positive Hilbert–Schmidt
operator `A : H →L[ℝ] H`. -/
structure SpectralPrefix (A : H →L[ℝ] H) (hsa : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (n : ℕ) where
  vec : Fin n → H
  val : Fin n → ℝ
  val_nonneg : ∀ k, 0 ≤ val k
  eigen : ∀ k, A (vec k) = val k • vec k
  orth : ∀ i j, i ≠ j → ⟪vec i, vec j⟫ = 0
  norm_or_zero : ∀ k, (0 < val k ∧ ‖vec k‖ = 1) ∨ (val k = 0 ∧ vec k = 0)
  norm_eq_restr : ∀ k,
    val k = ‖restrictSelfAdjoint A
      (Submodule.span ℝ (Set.range (fun j : Fin k.1 => vec ⟨j.1, lt_trans j.2 k.2⟩)))ᗮ
      (orth_span_invariant A hsa _ _ fun j => eigen ⟨j.1, lt_trans j.2 k.2⟩)‖

def spectralPrefixStep (A : H →L[ℝ] H) (hcomp : IsCompactOperator A)
    (hsa : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hpos : ∀ x, 0 ≤ ⟪x, A x⟫)
    {n : ℕ} (P : SpectralPrefix A hsa n) :
    SpectralPrefix A hsa (n + 1) := by
  set V : Submodule ℝ H := (Submodule.span ℝ (Set.range P.vec))ᗮ
  have hV_inv : ∀ v ∈ V, A v ∈ V := orth_span_invariant A hsa P.vec P.val P.eigen
  set AV : V →L[ℝ] V := restrictSelfAdjoint A V hV_inv
  have hAV_comp : IsCompactOperator AV := restrictSelfAdjoint_isCompact A hcomp V hV_inv
  have hAV_sa : ∀ x y : V, ⟪AV x, y⟫ = ⟪x, AV y⟫ := fun x y => hsa x.1 y.1
  have hAV_pos : ∀ x : V, 0 ≤ ⟪x, AV x⟫ := fun x => hpos x.1
  set lam_new : ℝ := ‖AV‖
  have hpick : ∃ v_new : H, v_new ∈ V ∧ A v_new = lam_new • v_new ∧
      ((0 < lam_new ∧ ‖v_new‖ = 1) ∨ (lam_new = 0 ∧ v_new = 0)) := by
    by_cases h0 : 0 < lam_new
    · obtain ⟨u, hu_norm, hu_eig⟩ :=
        exists_top_eigenvector_of_compact_selfAdjoint_nonneg AV hAV_comp hAV_sa hAV_pos h0
      refine ⟨u.1, u.2, ?_, Or.inl ⟨h0, hu_norm⟩⟩
      exact congrArg Subtype.val hu_eig
    · have hlam0 : lam_new = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg AV)
      exact ⟨0, V.zero_mem, by simp [hlam0], Or.inr ⟨hlam0, rfl⟩⟩
  let v_new : H := Classical.choose hpick
  have hv_spec := Classical.choose_spec hpick
  let vec' : Fin (n + 1) → H := Fin.snoc P.vec v_new
  let val' : Fin (n + 1) → ℝ := Fin.snoc P.val lam_new
  have hvec_last : vec' (Fin.last n) = v_new := by
    dsimp only [vec']; exact Fin.snoc_last (α := fun _ => H) v_new P.vec
  have hvec_cast : ∀ i : Fin n, vec' i.castSucc = P.vec i := fun i => by
    dsimp only [vec']; exact Fin.snoc_castSucc (α := fun _ => H) v_new P.vec i
  have hval_last : val' (Fin.last n) = lam_new := by
    dsimp only [val']; exact Fin.snoc_last (α := fun _ => ℝ) lam_new P.val
  have hval_cast : ∀ i : Fin n, val' i.castSucc = P.val i := fun i => by
    dsimp only [val']; exact Fin.snoc_castSucc (α := fun _ => ℝ) lam_new P.val i
  refine
    { vec := vec'
      val := val'
      val_nonneg := fun k => by
        refine Fin.lastCases ?_ (fun i => ?_) k
        · rw [hval_last]; exact norm_nonneg AV
        · rw [hval_cast]; exact P.val_nonneg i
      eigen := fun k => by
        refine Fin.lastCases ?_ (fun i => ?_) k
        · rw [hvec_last, hval_last]; exact hv_spec.2.1
        · rw [hvec_cast, hval_cast]; exact P.eigen i
      orth := fun i j => by
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases (fun h => absurd rfl h) (fun j' _ => ?_) j
          rw [hvec_last, hvec_cast, real_inner_comm]
          exact hv_spec.1 (P.vec j') (Submodule.subset_span ⟨j', rfl⟩)
        · refine Fin.lastCases (fun _ => ?_) (fun j' h' => ?_) j
          · rw [hvec_cast, hvec_last]
            exact hv_spec.1 (P.vec i') (Submodule.subset_span ⟨i', rfl⟩)
          · rw [hvec_cast, hvec_cast]
            exact P.orth i' j' fun h => h' (congrArg Fin.castSucc h)
      norm_or_zero := fun k => by
        refine Fin.lastCases ?_ (fun i => ?_) k
        · rw [hval_last, hvec_last]; exact hv_spec.2.2
        · rw [hval_cast, hvec_cast]; exact P.norm_or_zero i
      norm_eq_restr := fun k => by
        refine Fin.lastCases ?_ (fun i => ?_) k
        · refine hval_last.trans ?_
          have hrange : Set.range (fun j : Fin n => vec' ⟨j.1, lt_trans j.2 (Nat.lt_succ_self n)⟩) =
              Set.range P.vec := by
            ext z; constructor
            · rintro ⟨j, rfl⟩
              exact ⟨j, (hvec_cast j).symm⟩
            · rintro ⟨j, rfl⟩
              exact ⟨j, hvec_cast j⟩
          have hsub : (Submodule.span ℝ (Set.range (fun j : Fin n =>
              vec' ⟨j.1, lt_trans j.2 (Nat.lt_succ_self n)⟩)))ᗮ = V := by
            dsimp only [V]; rw [hrange]
          change ‖AV‖ = _
          exact le_antisymm
            (restrictSelfAdjoint_opNorm_le_of_le A hsub.ge _ _)
            (restrictSelfAdjoint_opNorm_le_of_le A hsub.le _ _)
        · refine (hval_cast i).trans ?_
          have hrange : Set.range (fun j : Fin i.1 =>
              vec' ⟨j.1, lt_trans j.2 (lt_trans i.2 (Nat.lt_succ_self n))⟩) =
              Set.range (fun j : Fin i.1 => P.vec ⟨j.1, lt_trans j.2 i.2⟩) := by
            ext z; constructor
            · rintro ⟨j, rfl⟩
              exact ⟨j, (hvec_cast ⟨j.1, lt_trans j.2 i.2⟩).symm⟩
            · rintro ⟨j, rfl⟩
              exact ⟨j, hvec_cast ⟨j.1, lt_trans j.2 i.2⟩⟩
          have hsub : (Submodule.span ℝ (Set.range (fun j : Fin i.1 =>
              vec' ⟨j.1, lt_trans j.2 (lt_trans i.2 (Nat.lt_succ_self n))⟩)))ᗮ =
              (Submodule.span ℝ (Set.range (fun j : Fin i.1 => P.vec ⟨j.1, lt_trans j.2 i.2⟩)))ᗮ := by
            rw [hrange]
          rw [P.norm_eq_restr i]
          exact le_antisymm
            (restrictSelfAdjoint_opNorm_le_of_le A hsub.ge _ _)
            (restrictSelfAdjoint_opNorm_le_of_le A hsub.le _ _) }

def spectralPrefixRec (A : H →L[ℝ] H) (hcomp : IsCompactOperator A)
    (hsa : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hpos : ∀ x, 0 ≤ ⟪x, A x⟫) :
    ∀ n : ℕ, SpectralPrefix A hsa n
  | 0 =>
    { vec := Fin.elim0
      val := Fin.elim0
      val_nonneg := fun k => Fin.elim0 k
      eigen := fun k => Fin.elim0 k
      orth := fun i => Fin.elim0 i
      norm_or_zero := fun k => Fin.elim0 k
      norm_eq_restr := fun k => Fin.elim0 k }
  | n + 1 => spectralPrefixStep A hcomp hsa hpos (spectralPrefixRec A hcomp hsa hpos n)

lemma spectralPrefixRec_vec_eq (A : H →L[ℝ] H) (hcomp : IsCompactOperator A)
    (hsa : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hpos : ∀ x, 0 ≤ ⟪x, A x⟫)
    {m n : ℕ} (hmn : m ≤ n) (k : Fin m) :
    (spectralPrefixRec A hcomp hsa hpos n).vec ⟨k.1, lt_of_lt_of_le k.2 hmn⟩ =
      (spectralPrefixRec A hcomp hsa hpos m).vec k := by
  induction hmn with
  | refl => rfl
  | @step r hmr ih =>
    have hstep : (spectralPrefixRec A hcomp hsa hpos (r + 1)).vec ⟨k.1, Nat.lt_succ_of_lt (lt_of_lt_of_le k.2 hmr)⟩ =
        (spectralPrefixRec A hcomp hsa hpos r).vec ⟨k.1, lt_of_lt_of_le k.2 hmr⟩ := by
      change (spectralPrefixStep A hcomp hsa hpos (spectralPrefixRec A hcomp hsa hpos r)).vec
        (Fin.castSucc ⟨k.1, lt_of_lt_of_le k.2 hmr⟩) = _
      dsimp only [spectralPrefixStep]
      exact Fin.snoc_castSucc (α := fun _ => H) _ (spectralPrefixRec A hcomp hsa hpos r).vec
        ⟨k.1, lt_of_lt_of_le k.2 hmr⟩
    exact hstep.trans ih

lemma spectralPrefixRec_val_eq (A : H →L[ℝ] H) (hcomp : IsCompactOperator A)
    (hsa : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hpos : ∀ x, 0 ≤ ⟪x, A x⟫)
    {m n : ℕ} (hmn : m ≤ n) (k : Fin m) :
    (spectralPrefixRec A hcomp hsa hpos n).val ⟨k.1, lt_of_lt_of_le k.2 hmn⟩ =
      (spectralPrefixRec A hcomp hsa hpos m).val k := by
  induction hmn with
  | refl => rfl
  | @step r hmr ih =>
    have hstep : (spectralPrefixRec A hcomp hsa hpos (r + 1)).val ⟨k.1, Nat.lt_succ_of_lt (lt_of_lt_of_le k.2 hmr)⟩ =
        (spectralPrefixRec A hcomp hsa hpos r).val ⟨k.1, lt_of_lt_of_le k.2 hmr⟩ := by
      change (spectralPrefixStep A hcomp hsa hpos (spectralPrefixRec A hcomp hsa hpos r)).val
        (Fin.castSucc ⟨k.1, lt_of_lt_of_le k.2 hmr⟩) = _
      dsimp only [spectralPrefixStep]
      exact Fin.snoc_castSucc (α := fun _ => ℝ) _ (spectralPrefixRec A hcomp hsa hpos r).val
        ⟨k.1, lt_of_lt_of_le k.2 hmr⟩
    exact hstep.trans ih

/-- Elementary helper: an antitone nonnegative sequence whose strictly-positive entries are
square-summable tends to `0`. -/
private lemma tendsto_zero_of_antitone_pos_summable_sq (lam : ℕ → ℝ)
    (hnonneg : ∀ n, 0 ≤ lam n) (hanti : Antitone lam)
    (hsumm_sq : Summable (fun k : {n : ℕ // 0 < lam n} => (lam k.1) ^ 2)) :
    Tendsto lam atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  have hall_ge : ∀ n : ℕ, ε ≤ lam n := by
    intro n
    have h1 : ¬ ∀ m ≥ n, dist (lam m) 0 < ε := not_exists.mp hnot n
    obtain ⟨m, hm⟩ := not_forall.mp h1
    obtain ⟨hmn, hge⟩ := Classical.not_imp.mp hm
    have hdist : ε ≤ dist (lam m) 0 := not_lt.mp hge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg m)] at hdist
    exact hdist.trans (hanti hmn)
  have hall_pos : ∀ n : ℕ, 0 < lam n := fun n => lt_of_lt_of_le hε (hall_ge n)
  set S : ℝ := ∑' k : {n : ℕ // 0 < lam n}, (lam k.1) ^ 2
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  set N : ℕ := Nat.floor (S / ε ^ 2) + 1
  have hN_gt : S / ε ^ 2 < (N : ℝ) := by
    dsimp only [N]; push_cast; exact Nat.lt_floor_add_one (S / ε ^ 2)
  have hN_mul : S < (N : ℝ) * ε ^ 2 := (div_lt_iff₀ hε2).mp hN_gt
  let emb : ℕ ↪ {n : ℕ // 0 < lam n} := ⟨fun n => ⟨n, hall_pos n⟩, fun _ _ h => congrArg Subtype.val h⟩
  let F : Finset {n : ℕ // 0 < lam n} := (Finset.range N).map emb
  have hsum_le : ∑ k ∈ F, (lam k.1) ^ 2 ≤ S :=
    hsumm_sq.sum_le_tsum F (fun _ _ => sq_nonneg _)
  have hsum_ge : (N : ℝ) * ε ^ 2 ≤ ∑ k ∈ F, (lam k.1) ^ 2 := by
    calc (N : ℝ) * ε ^ 2
        = ∑ _ ∈ F, ε ^ 2 := by simp [F, Finset.card_map, Finset.card_range]
      _ ≤ ∑ k ∈ F, (lam k.1) ^ 2 :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ hε.le (hall_ge k.1) 2
  linarith

/-- Global extracted eigenvalue sequence `lam n` of a compact self-adjoint positive operator `A`. -/
def compactEigenval (A : H →L[ℝ] H) (hcomp : IsCompactOperator A)
    (hsa : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hpos : ∀ x, 0 ≤ ⟪x, A x⟫) (n : ℕ) : ℝ :=
  (spectralPrefixRec A hcomp hsa hpos (n + 1)).val (Fin.last n)

/-- Global extracted eigenvector sequence `e n` of `A` (`‖e n‖ = 1` when `0 < lam n`, else `0`). -/
def compactEigenvec (A : H →L[ℝ] H) (hcomp : IsCompactOperator A)
    (hsa : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hpos : ∀ x, 0 ≤ ⟪x, A x⟫) (n : ℕ) : H :=
  (spectralPrefixRec A hcomp hsa hpos (n + 1)).vec (Fin.last n)

/-- **Constructive Spectral Theorem for Compact Self-Adjoint Positive Hilbert–Schmidt Operators:**
Produces the monotone eigenvalue sequence `lam : ℕ → ℝ` (`lam 0 = ‖A‖`, `lam (n+1) ≤ lam n`,
`Tendsto lam atTop (𝓝 0)`), eigenvectors `e : ℕ → H` (`A (e n) = lam n • e n`), strictly positive
index subtype `PosIdx := {n : ℕ // 0 < lam n}` with orthonormal `e|_{PosIdx}`, exact kernel
characterization `(span (e|_{PosIdx}))ᗮ = ker A`, and a `HilbertBasis PosIdx ℝ (ker A)ᗮ`. -/
theorem compact_selfAdjoint_nonneg_hs_spectral
    (A : H →L[ℝ] H) (hcomp : IsCompactOperator A)
    (hsa : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hpos : ∀ x, 0 ≤ ⟪x, A x⟫)
    {ι₀ : Type*} (b₀ : HilbertBasis ι₀ ℝ H) (hHS : Summable (fun i => ‖A (b₀ i)‖ ^ 2)) :
    let lam := compactEigenval A hcomp hsa hpos
    let e := compactEigenvec A hcomp hsa hpos
    let PosIdx := {n : ℕ // 0 < lam n}
    (∀ n, 0 ≤ lam n) ∧
    (lam 0 = ‖A‖) ∧
    (Antitone lam) ∧
    (∀ n, A (e n) = lam n • e n) ∧
    (Orthonormal ℝ (fun k : PosIdx => e k.1)) ∧
    (Summable (fun k : PosIdx => (lam k.1) ^ 2)) ∧
    (Tendsto lam atTop (𝓝 0)) ∧
    ((Submodule.span ℝ (Set.range (fun k : PosIdx => e k.1)))ᗮ = LinearMap.ker A.toLinearMap) ∧
    (∃ b_pos : HilbertBasis PosIdx ℝ (LinearMap.ker A.toLinearMap)ᗮ,
      ∀ k : PosIdx, (b_pos k : H) = e k.1) := by
  intro lam e PosIdx
  have hnonneg : ∀ n, 0 ≤ lam n := fun n =>
    (spectralPrefixRec A hcomp hsa hpos (n + 1)).val_nonneg (Fin.last n)
  have heig : ∀ n, A (e n) = lam n • e n := fun n =>
    (spectralPrefixRec A hcomp hsa hpos (n + 1)).eigen (Fin.last n)
  have hnorm_or_zero : ∀ n, (0 < lam n ∧ ‖e n‖ = 1) ∨ (lam n = 0 ∧ e n = 0) := fun n =>
    (spectralPrefixRec A hcomp hsa hpos (n + 1)).norm_or_zero (Fin.last n)
  have horth_all : ∀ m n, m ≠ n → ⟪e m, e n⟫ = 0 := by
    intro m n hmn
    set N := max m n + 1
    have hm : m < N := by omega
    have hn : n < N := by omega
    have hem : (spectralPrefixRec A hcomp hsa hpos N).vec ⟨m, hm⟩ = e m :=
      spectralPrefixRec_vec_eq A hcomp hsa hpos (by omega : m + 1 ≤ N) (Fin.last m)
    have hen : (spectralPrefixRec A hcomp hsa hpos N).vec ⟨n, hn⟩ = e n :=
      spectralPrefixRec_vec_eq A hcomp hsa hpos (by omega : n + 1 ≤ N) (Fin.last n)
    rw [← hem, ← hen]
    exact (spectralPrefixRec A hcomp hsa hpos N).orth ⟨m, hm⟩ ⟨n, hn⟩ (fun h => hmn (congrArg Fin.val h))
  -- Exact norm of `A` restricted to `(span {e 0, ..., e (n-1)})ᗮ` equals `lam n`
  have hlam_eq_restr : ∀ n : ℕ,
      lam n = ‖restrictSelfAdjoint A
        (Submodule.span ℝ (Set.range (fun j : Fin n => e j.1)))ᗮ
        (orth_span_invariant A hsa _ _ fun j => heig j.1)‖ := by
    intro n
    have h1 := (spectralPrefixRec A hcomp hsa hpos (n + 1)).norm_eq_restr (Fin.last n)
    have hrange : Set.range (fun j : Fin n =>
        (spectralPrefixRec A hcomp hsa hpos (n + 1)).vec ⟨j.1, lt_trans j.2 (Nat.lt_succ_self n)⟩) =
        Set.range (fun j : Fin n => e j.1) := by
      ext z; constructor
      · rintro ⟨j, rfl⟩
        exact ⟨j, (spectralPrefixRec_vec_eq A hcomp hsa hpos (by omega : j.1 + 1 ≤ n + 1) (Fin.last j.1)).symm⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j, spectralPrefixRec_vec_eq A hcomp hsa hpos (by omega : j.1 + 1 ≤ n + 1) (Fin.last j.1)⟩
    have hsub : (Submodule.span ℝ (Set.range (fun j : Fin n =>
        (spectralPrefixRec A hcomp hsa hpos (n + 1)).vec ⟨j.1, lt_trans j.2 (Nat.lt_succ_self n)⟩)))ᗮ =
        (Submodule.span ℝ (Set.range (fun j : Fin n => e j.1)))ᗮ := by rw [hrange]
    change (spectralPrefixRec A hcomp hsa hpos (n + 1)).val (Fin.last n) = _
    rw [h1]
    exact le_antisymm
      (restrictSelfAdjoint_opNorm_le_of_le A hsub.le _ _)
      (restrictSelfAdjoint_opNorm_le_of_le A hsub.ge _ _)
  have hlam0 : lam 0 = ‖A‖ := by
    rw [hlam_eq_restr 0]
    have htop : (Submodule.span ℝ (Set.range (fun j : Fin 0 => e j.1)))ᗮ = ⊤ := by
      rw [Set.range_eq_empty, Submodule.span_empty, Submodule.bot_orthogonal_eq_top]
    set A0 := restrictSelfAdjoint A (Submodule.span ℝ (Set.range (fun j : Fin 0 => e j.1)))ᗮ
      (orth_span_invariant A hsa _ _ fun j => heig j.1)
    refine le_antisymm ?_ ?_
    · exact ContinuousLinearMap.opNorm_le_bound A0 (norm_nonneg A) fun x => A.le_opNorm x.1
    · exact ContinuousLinearMap.opNorm_le_bound A (norm_nonneg A0) fun x =>
        A0.le_opNorm ⟨x, htop.symm ▸ Submodule.mem_top⟩
  have hanti : Antitone lam := by
    refine antitone_nat_of_succ_le fun n => ?_
    rw [hlam_eq_restr (n + 1), hlam_eq_restr n]
    have hsub : (Submodule.span ℝ (Set.range (fun j : Fin (n + 1) => e j.1)))ᗮ ≤
        (Submodule.span ℝ (Set.range (fun j : Fin n => e j.1)))ᗮ := by
      refine Submodule.orthogonal_le (Submodule.span_mono ?_)
      rintro _ ⟨j, rfl⟩
      exact ⟨j.castSucc, rfl⟩
    exact restrictSelfAdjoint_opNorm_le_of_le A hsub _ _
  have hortho_pos : Orthonormal ℝ (fun k : PosIdx => e k.1) := by
    refine ⟨fun k => ?_, fun i j hij => horth_all i.1 j.1 (fun h => hij (Subtype.ext h))⟩
    rcases hnorm_or_zero k.1 with ⟨_, hn⟩ | ⟨h0, _⟩
    · exact hn
    · linarith [k.2]
  -- Summability of `(lam k)^2` on `PosIdx` via extending `e|_{PosIdx}` to a Hilbert basis of `H`
  have hsumm_sq : Summable (fun k : PosIdx => (lam k.1) ^ 2) := by
    have hinj : Function.Injective (fun k : PosIdx => e k.1) := by
      intro i j hij
      by_contra hne
      have h0 : ⟪e i.1, e j.1⟫ = 0 := hortho_pos.2 hne
      dsimp only at hij
      rw [hij, real_inner_self_eq_norm_sq, hortho_pos.1 j] at h0
      norm_num at h0
    have hortho_range : Orthonormal ℝ ((↑) : Set.range (fun k : PosIdx => e k.1) → H) := by
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨k, rfl⟩⟩; exact hortho_pos.1 k
      · rintro ⟨_, ⟨i, rfl⟩⟩ ⟨_, ⟨j, rfl⟩⟩ hij
        exact hortho_pos.2 (fun h => hij (by subst h; rfl))
    obtain ⟨w, bw, hsub_w, hbw⟩ := hortho_range.exists_hilbertBasis_extension
    have hbw_hs := (hs_norm_sq_basis_independent A hsa b₀ bw hHS).1
    let emb : PosIdx → w := fun k => ⟨e k.1, hsub_w ⟨k, rfl⟩⟩
    have hemb_inj : Function.Injective emb := fun i j hij => hinj (congrArg Subtype.val hij)
    have hcomp := hbw_hs.comp_injective hemb_inj
    refine hcomp.congr fun k => ?_
    change ‖A (bw (emb k))‖ ^ 2 = (lam k.1) ^ 2
    rw [hbw, heig k.1, norm_smul, Real.norm_eq_abs, abs_of_pos k.2, hortho_pos.1 k, mul_one]
  -- `Tendsto lam atTop (𝓝 0)`
  have hlam_tend : Tendsto lam atTop (𝓝 0) :=
    tendsto_zero_of_antitone_pos_summable_sq lam hnonneg hanti hsumm_sq
  -- Exact orthogonal complement = `ker A`
  have hker_eq : (Submodule.span ℝ (Set.range (fun k : PosIdx => e k.1)))ᗮ =
      LinearMap.ker A.toLinearMap := by
    ext x
    constructor
    · intro hx
      rw [LinearMap.mem_ker]
      change A x = 0
      -- `x ⊥ e j` for ALL `j : ℕ` (for `j ∉ PosIdx`, `e j = 0`)
      have hx_all : ∀ j : ℕ, ⟪e j, x⟫ = 0 := by
        intro j
        by_cases hj : 0 < lam j
        · exact hx (e j) (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
        · rcases hnorm_or_zero j with ⟨hpos_j, _⟩ | ⟨_, h0⟩
          · exact absurd hpos_j hj
          · rw [h0, inner_zero_left]
      have hAx_le : ∀ n : ℕ, ‖A x‖ ≤ lam n * ‖x‖ := by
        intro n
        have hxV : x ∈ (Submodule.span ℝ (Set.range (fun j : Fin n => e j.1)))ᗮ := by
          rw [Submodule.mem_orthogonal]
          intro u hu
          refine Submodule.span_induction (p := fun u _ => ⟪u, x⟫ = 0) ?_ ?_ ?_ ?_ hu
          · rintro _ ⟨j, rfl⟩; exact hx_all j.1
          · simp
          · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
          · intro c a _ ha; rw [inner_smul_left, conj_trivial, ha, mul_zero]
        rw [hlam_eq_restr n]
        exact (restrictSelfAdjoint A _ _).le_opNorm ⟨x, hxV⟩
      have h0 : ‖A x‖ ≤ 0 := by
        have ht : Tendsto (fun n => lam n * ‖x‖) atTop (𝓝 0) := by
          simpa only [zero_mul] using hlam_tend.mul_const ‖x‖
        exact ge_of_tendsto' ht hAx_le
      exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
    · intro hx
      rw [LinearMap.mem_ker] at hx
      change A x = 0 at hx
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction (p := fun u _ => ⟪u, x⟫ = 0) ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨k, rfl⟩
        have h1 : lam k.1 * ⟪e k.1, x⟫ = 0 := by
          rw [← real_inner_smul_left, ← heig k.1, hsa, hx, inner_zero_right]
        exact (mul_eq_zero.mp h1).resolve_left k.2.ne'
      · simp
      · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
      · intro c a _ ha; rw [inner_smul_left, conj_trivial, ha, mul_zero]
  -- Construct `HilbertBasis PosIdx ℝ (ker A)ᗮ`
  have hb_pos : ∃ b_pos : HilbertBasis PosIdx ℝ (LinearMap.ker A.toLinearMap)ᗮ,
      ∀ k : PosIdx, (b_pos k : H) = e k.1 := by
    have hmem_pos : ∀ k : PosIdx, e k.1 ∈ (LinearMap.ker A.toLinearMap)ᗮ := by
      intro k
      rw [← hker_eq]
      exact Submodule.le_orthogonal_orthogonal _ (Submodule.subset_span ⟨k, rfl⟩)
    let v : PosIdx → (LinearMap.ker A.toLinearMap)ᗮ := fun k => ⟨e k.1, hmem_pos k⟩
    have hv_ortho : Orthonormal ℝ v := hortho_pos
    have hv_dense : ⊤ ≤ (Submodule.span ℝ (Set.range v)).topologicalClosure := by
      rw [top_le_iff]
      -- Equivalently `((span (range v)).topologicalClosure)ᗮ = ⊥` in `(ker A)ᗮ`
      have hperp_bot : (Submodule.span ℝ (Set.range v)).topologicalClosureᗮ = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro y hy
        have hy_span : (y : H) ∈ (Submodule.span ℝ (Set.range (fun k : PosIdx => e k.1)))ᗮ := by
          rw [Submodule.mem_orthogonal]
          intro u hu
          refine Submodule.span_induction (p := fun u _ => ⟪u, (y : H)⟫ = 0) ?_ ?_ ?_ ?_ hu
          · rintro _ ⟨k, rfl⟩
            exact hy (v k) (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩))
          · simp
          · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
          · intro c a _ ha; rw [inner_smul_left, conj_trivial, ha, mul_zero]
        have hy_ker : (y : H) ∈ LinearMap.ker A.toLinearMap :=
          (SetLike.ext_iff.mp hker_eq (y : H)).mp hy_span
        have h0 : ⟪(y : H), (y : H)⟫ = 0 := y.2 (y : H) hy_ker
        exact Subtype.ext (inner_self_eq_zero.mp h0)
      haveI : CompleteSpace (Submodule.span ℝ (Set.range v)).topologicalClosure :=
        (Submodule.isClosed_topologicalClosure _).completeSpace_coe
      have hcl : (Submodule.span ℝ (Set.range v)).topologicalClosure =
          (Submodule.span ℝ (Set.range v)).topologicalClosureᗮᗮ :=
        (Submodule.orthogonal_orthogonal (Submodule.span ℝ (Set.range v)).topologicalClosure).symm
      rw [hcl, hperp_bot, Submodule.bot_orthogonal_eq_top]
    refine ⟨HilbertBasis.mk hv_ortho hv_dense, fun k => ?_⟩
    simp [v, HilbertBasis.coe_mk]
  exact ⟨hnonneg, hlam0, hanti, heig, hortho_pos, hsumm_sq, hlam_tend, hker_eq, hb_pos⟩

end CompactSelfAdjointSpectral

-- ============================================================================
-- Section 2: Application to Canonical `physTransferOpL2 S β` (`0 ≤ β`, `R ≥ 2`)
--            & Normalized Spectral Partition Sum + Simple Top Eigenvalue `r0`
-- ============================================================================

section CanonicalPhysicalEigenbasis

variable (S : SpatialSlice)

lemma physTransferOpL2_selfAdjoint (β : ℝ) (x y : physSubspace S) :
    ⟪physTransferOpL2 S β x, y⟫ = ⟪x, physTransferOpL2 S β y⟫ :=
  transferOpL2_selfAdjoint S β x.1 y.1

lemma physTransferOpL2_inner_nonneg {β : ℝ} (hβ : 0 ≤ β) (x : physSubspace S) :
    0 ≤ ⟪x, physTransferOpL2 S β x⟫ :=
  transferOpL2_inner_nonneg S hβ x.1

/-- `physTransferOpL2 S β` is Hilbert–Schmidt on `physSubspace S` for every `β : ℝ`
(proved directly from `physSubspace_transferOp_pow_trace_eq_seamGauge` at `R = 2`). -/
theorem physTransferOpL2_hs (β : ℝ) {ι : Type*}
    (b : HilbertBasis ι ℝ (physSubspace S)) :
    Summable (fun i => ‖physTransferOpL2 S β (b i)‖ ^ 2) ∧
      ∑' i, ‖physTransferOpL2 S β (b i)‖ ^ 2 = seamGaugeProjectedCyclicKernelIntegral S β 2 := by
  have htr := physSubspace_transferOp_pow_trace_eq_seamGauge S β 2 le_rfl b
  have hnorm_eq : ∀ i : ι,
      ‖physTransferOpL2 S β (b i)‖ ^ 2 = ⟪b i, ((physTransferOpL2 S β) ^ 2) (b i)⟫ := by
    intro i
    rw [← real_inner_self_eq_norm_sq, physTransferOpL2_selfAdjoint,
      show physTransferOpL2 S β (physTransferOpL2 S β (b i)) = ((physTransferOpL2 S β) ^ 2) (b i) by
        rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]]
  refine ⟨?_, ?_⟩
  · refine (Summable.of_abs htr.1).congr fun i => (hnorm_eq i).symm
  · rw [tsum_congr hnorm_eq, htr.2]

/-- **`physTransferOpL2 S β` is compact (`IsCompactOperator`) for every `β : ℝ`.** -/
theorem physTransferOpL2_isCompact (β : ℝ) :
    IsCompactOperator (physTransferOpL2 S β) := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ (physSubspace S)
  exact isCompactOperator_of_hilbertSchmidt (physTransferOpL2 S β)
    (physTransferOpL2_selfAdjoint S β) b (physTransferOpL2_hs S β b).1

/-- Extracted monotone eigenvalue sequence `λ_n ≥ 0` of `physTransferOpL2 S β` (`0 ≤ β`). -/
def physEigenval {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) : ℝ :=
  compactEigenval (physTransferOpL2 S β) (physTransferOpL2_isCompact S β)
    (physTransferOpL2_selfAdjoint S β) (physTransferOpL2_inner_nonneg S hβ) n

/-- Extracted eigenvector sequence `e_n ∈ physSubspace S` of `physTransferOpL2 S β` (`0 ≤ β`). -/
def physEigenvec {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) : physSubspace S :=
  compactEigenvec (physTransferOpL2 S β) (physTransferOpL2_isCompact S β)
    (physTransferOpL2_selfAdjoint S β) (physTransferOpL2_inner_nonneg S hβ) n

/-- Strictly positive eigenvalue index set (`0`-eigenvalues live explicitly in `ker`, so
`E_k = -log(λ_k / r0)` is well-defined on `physPosIdx` per `seq 3534`). -/
abbrev physPosIdx {β : ℝ} (hβ : 0 ≤ β) : Type :=
  {n : ℕ // 0 < physEigenval S hβ n}

/-- **Full Spectral Package for `physTransferOpL2 S β` (`0 ≤ β`):**
Constructed without assuming compactness or an eigenbasis. -/
theorem physTransferOpL2_spectral {β : ℝ} (hβ : 0 ≤ β) :
    (∀ n, 0 ≤ physEigenval S hβ n) ∧
    (physEigenval S hβ 0 = ‖physTransferOpL2 S β‖) ∧
    (Antitone (physEigenval S hβ)) ∧
    (∀ n, physTransferOpL2 S β (physEigenvec S hβ n) = physEigenval S hβ n • physEigenvec S hβ n) ∧
    (Orthonormal ℝ (fun k : physPosIdx S hβ => physEigenvec S hβ k.1)) ∧
    (Summable (fun k : physPosIdx S hβ => (physEigenval S hβ k.1) ^ 2)) ∧
    (Tendsto (physEigenval S hβ) atTop (𝓝 0)) ∧
    ((Submodule.span ℝ (Set.range (fun k : physPosIdx S hβ => physEigenvec S hβ k.1)))ᗮ =
      LinearMap.ker (physTransferOpL2 S β).toLinearMap) ∧
    (∃ b_pos : HilbertBasis (physPosIdx S hβ) ℝ (LinearMap.ker (physTransferOpL2 S β).toLinearMap)ᗮ,
      ∀ k : physPosIdx S hβ, (b_pos k : physSubspace S) = physEigenvec S hβ k.1) := by
  obtain ⟨w, b₀, _⟩ := exists_hilbertBasis ℝ (physSubspace S)
  exact compact_selfAdjoint_nonneg_hs_spectral (physTransferOpL2 S β)
    (physTransferOpL2_isCompact S β) (physTransferOpL2_selfAdjoint S β)
    (physTransferOpL2_inner_nonneg S hβ) b₀ (physTransferOpL2_hs S β b₀).1

/-- Helper: combine a Hilbert basis of `Kᗮ` and a Hilbert basis of `K` (for closed `K : Submodule ℝ H`)
into a Hilbert basis of `H`. -/
def combineSubspaceOrthoBasis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (K : Submodule ℝ E) [CompleteSpace K]
    {ι₁ ι₂ : Type*} (b₁ : HilbertBasis ι₁ ℝ Kᗮ) (b₂ : HilbertBasis ι₂ ℝ K) :
    HilbertBasis (ι₁ ⊕ ι₂) ℝ E := by
  set v : ι₁ ⊕ ι₂ → E := Sum.elim (fun i => (b₁ i : E)) (fun j => (b₂ j : E))
  have hortho : Orthonormal ℝ v := by
    refine ⟨fun x => ?_, fun x y hxy => ?_⟩
    · cases x with
      | inl i => exact b₁.orthonormal.1 i
      | inr j => exact b₂.orthonormal.1 j
    · cases x with
      | inl i₁ =>
        cases y with
        | inl i₂ => exact b₁.orthonormal.2 (fun h => hxy (congrArg Sum.inl h))
        | inr j₂ =>
          rw [real_inner_comm]
          exact (b₁ i₁).2 (b₂ j₂).1 (b₂ j₂).2
      | inr j₁ =>
        cases y with
        | inl i₂ => exact (b₁ i₂).2 (b₂ j₁).1 (b₂ j₁).2
        | inr j₂ => exact b₂.orthonormal.2 (fun h => hxy (congrArg Sum.inr h))
  have hspan : (Submodule.span ℝ (Set.range v)).topologicalClosure = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    have hdecomp : x = (K.orthogonalProjectionOnto x : E) + (Kᗮ.orthogonalProjectionOnto x : E) :=
      (K.starProjection_add_starProjection_orthogonal x).symm
    have h2 : (K.orthogonalProjectionOnto x : E) ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure := by
      have hm2 : K.orthogonalProjectionOnto x ∈ closure (Submodule.span ℝ (Set.range b₂) : Set K) := by
        change K.orthogonalProjectionOnto x ∈ ((Submodule.span ℝ (Set.range b₂)).topologicalClosure : Set K)
        rw [b₂.dense_span]; trivial
      have himg := image_closure_subset_closure_image (f := ((↑) : K → E))
        continuous_subtype_val ⟨_, hm2, rfl⟩
      have hsub : ((↑) : K → E) '' (Submodule.span ℝ (Set.range b₂) : Set K) ⊆
          (Submodule.span ℝ (Set.range v) : Set E) := by
        have hmap : Submodule.map K.subtype (Submodule.span ℝ (Set.range b₂)) ≤
            Submodule.span ℝ (Set.range v) := by
          rw [Submodule.map_span]
          refine Submodule.span_mono ?_
          rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
          exact ⟨Sum.inr j, rfl⟩
        exact hmap
      exact closure_mono hsub himg
    have h1 : (Kᗮ.orthogonalProjectionOnto x : E) ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure := by
      have hm1 : Kᗮ.orthogonalProjectionOnto x ∈ closure (Submodule.span ℝ (Set.range b₁) : Set Kᗮ) := by
        change Kᗮ.orthogonalProjectionOnto x ∈ ((Submodule.span ℝ (Set.range b₁)).topologicalClosure : Set Kᗮ)
        rw [b₁.dense_span]; trivial
      have himg := image_closure_subset_closure_image (f := ((↑) : Kᗮ → E))
        continuous_subtype_val ⟨_, hm1, rfl⟩
      have hsub : ((↑) : Kᗮ → E) '' (Submodule.span ℝ (Set.range b₁) : Set Kᗮ) ⊆
          (Submodule.span ℝ (Set.range v) : Set E) := by
        have hmap : Submodule.map Kᗮ.subtype (Submodule.span ℝ (Set.range b₁)) ≤
            Submodule.span ℝ (Set.range v) := by
          rw [Submodule.map_span]
          refine Submodule.span_mono ?_
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          exact ⟨Sum.inl i, rfl⟩
        exact hmap
      exact closure_mono hsub himg
    rw [hdecomp]
    exact Submodule.add_mem _ h2 h1
  exact HilbertBasis.mk hortho hspan.ge

lemma combineSubspaceOrthoBasis_inl {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (K : Submodule ℝ E) [CompleteSpace K]
    {ι₁ ι₂ : Type*} (b₁ : HilbertBasis ι₁ ℝ Kᗮ) (b₂ : HilbertBasis ι₂ ℝ K) (i : ι₁) :
    combineSubspaceOrthoBasis K b₁ b₂ (Sum.inl i) = (b₁ i : E) := by
  simp [combineSubspaceOrthoBasis, HilbertBasis.coe_mk]

lemma combineSubspaceOrthoBasis_inr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (K : Submodule ℝ E) [CompleteSpace K]
    {ι₁ ι₂ : Type*} (b₁ : HilbertBasis ι₁ ℝ Kᗮ) (b₂ : HilbertBasis ι₂ ℝ K) (j : ι₂) :
    combineSubspaceOrthoBasis K b₁ b₂ (Sum.inr j) = (b₂ j : E) := by
  simp [combineSubspaceOrthoBasis, HilbertBasis.coe_mk]

/-- **MAIN THEOREM 1 (Unnormalized Spectral Partition Sum for `R ≥ 2`, `0 ≤ β`):**
Applying `physSubspace_transferOp_pow_trace_eq_seamGauge` to the constructed eigenbasis
(`physPosIdx ⊕ ker`):
`seamGaugeProjectedCyclicKernelIntegral S β R = ∑' k : physPosIdx S hβ, (physEigenval S hβ k.1) ^ R`,
with zero eigenvalues in `ker (physTransferOpL2 S β)` contributing `0` identically. -/
theorem seamGauge_eq_tsum_physEigenval_pow {β : ℝ} (hβ : 0 ≤ β) (R : ℕ) [NeZero R] (hR : 2 ≤ R) :
    Summable (fun k : physPosIdx S hβ => (physEigenval S hβ k.1) ^ R) ∧
      seamGaugeProjectedCyclicKernelIntegral S β R =
        ∑' k : physPosIdx S hβ, (physEigenval S hβ k.1) ^ R := by
  have hspec := physTransferOpL2_spectral S hβ
  set K : Submodule ℝ (physSubspace S) := LinearMap.ker (physTransferOpL2 S β).toLinearMap
  obtain ⟨b_pos, hb_pos⟩ := hspec.2.2.2.2.2.2.2.2
  haveI : CompleteSpace K := (physTransferOpL2 S β).isClosed_ker.completeSpace_coe
  obtain ⟨w_ker, b_ker, _⟩ := exists_hilbertBasis ℝ K
  obtain ⟨b, hb_inl, hb_inr⟩ :
      ∃ b : HilbertBasis (physPosIdx S hβ ⊕ w_ker) ℝ (physSubspace S),
        (∀ k, b (Sum.inl k) = physEigenvec S hβ k.1) ∧
        (∀ j, b (Sum.inr j) = (b_ker j : physSubspace S)) :=
    ⟨combineSubspaceOrthoBasis K b_pos b_ker,
      fun k => (combineSubspaceOrthoBasis_inl K b_pos b_ker k).trans (hb_pos k),
      combineSubspaceOrthoBasis_inr K b_pos b_ker⟩
  have htr := physSubspace_transferOp_pow_trace_eq_seamGauge S β R hR b
  have hpow_eig : ∀ (n : ℕ) (m : ℕ),
      ((physTransferOpL2 S β) ^ m) (physEigenvec S hβ n) =
        (physEigenval S hβ n) ^ m • physEigenvec S hβ n := by
    intro n m
    induction m with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, map_smul,
        hspec.2.2.2.1 n, smul_smul, pow_succ, mul_comm]
  have hpow_ker : ∀ (x : K) (m : ℕ), 1 ≤ m → ((physTransferOpL2 S β) ^ m) x.1 = 0 := by
    intro x m hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    have hx0 : physTransferOpL2 S β x.1 = 0 := x.2
    rw [hx0, map_zero]
  have hval_inl : ∀ k : physPosIdx S hβ,
      ⟪b (Sum.inl k), ((physTransferOpL2 S β) ^ R) (b (Sum.inl k))⟫ =
        (physEigenval S hβ k.1) ^ R := by
    intro k
    rw [hb_inl k, hpow_eig k.1 R, Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_right,
      ← Submodule.coe_inner, real_inner_self_eq_norm_sq, hspec.2.2.2.2.1.1 k, one_pow, mul_one]
  have hval_inr : ∀ j : w_ker,
      ⟪b (Sum.inr j), ((physTransferOpL2 S β) ^ R) (b (Sum.inr j))⟫ = 0 := by
    intro j
    rw [hb_inr j, hpow_ker (b_ker j) R (by omega), inner_zero_right]
  have hF : Summable (fun x : physPosIdx S hβ ⊕ w_ker =>
      ⟪b x, ((physTransferOpL2 S β) ^ R) (b x)⟫) := Summable.of_abs htr.1
  have hsumm_inl : Summable (fun k : physPosIdx S hβ => (physEigenval S hβ k.1) ^ R) :=
    (hF.comp_injective Sum.inl_injective).congr hval_inl
  refine ⟨hsumm_inl, ?_⟩
  have hsp : ∑' x : physPosIdx S hβ ⊕ w_ker,
        ⟪b x, ((physTransferOpL2 S β) ^ R) (b x)⟫ =
      (∑' k : physPosIdx S hβ, ⟪b (Sum.inl k), ((physTransferOpL2 S β) ^ R) (b (Sum.inl k))⟫) +
      (∑' j : w_ker, ⟪b (Sum.inr j), ((physTransferOpL2 S β) ^ R) (b (Sum.inr j))⟫) :=
    (hF.comp_injective Sum.inl_injective).tsum_sum (hF.comp_injective Sum.inr_injective)
  rw [← htr.2, hsp, tsum_congr hval_inr, tsum_zero, add_zero]
  exact tsum_congr hval_inl

-- ----------------------------------------------------------------------------
-- Spectral Maximum `r0`, Simple Multiplicity 1, & Normalized Spectral Sum
-- ----------------------------------------------------------------------------

/-- Canonical vacuum eigenvector `ψ₀` embedded as a unit vector in `physSubspace S`. -/
def psi0Phys {β : ℝ} (E : PrincipalEigenpair S β) : physSubspace S :=
  ⟨obsToL2 S E.ψ0, by
    rw [mem_physSubspace_iff, gaugeProjL2_obsToL2]
    congr 1
    have hgi : IsGaugeInvariantObs S E.ψ0 := by
      have huniq := (canonicalPrincipalEigenpair_unique S β E).2
      rw [huniq]
      exact canonicalPrincipalEigenpair_gaugeInvariant S β
    exact gaugeProj_eq_self_of_invariant S E.ψ0 hgi⟩

lemma psi0Phys_norm {β : ℝ} (E : PrincipalEigenpair S β) :
    ‖psi0Phys S E‖ = 1 := by
  have hsq : ‖psi0Phys S E‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, Submodule.coe_inner]
    change ⟪obsToL2 S E.ψ0, obsToL2 S E.ψ0⟫ = 1
    rw [obsToL2_inner]
    have hself : l2Inner (sliceHaar S) E.ψ0 E.ψ0 = l2NormSq (sliceHaar S) E.ψ0 := by
      simp only [l2Inner, l2NormSq, sq]
    rw [hself]
    exact E.norm_sq_eq_one
  nlinarith [norm_nonneg (psi0Phys S E)]

lemma physTransferOpL2_psi0Phys {β : ℝ} (E : PrincipalEigenpair S β) :
    physTransferOpL2 S β (psi0Phys S E) = E.r0 • psi0Phys S E := by
  apply Subtype.ext
  change transferOpL2 S β (obsToL2 S E.ψ0) = E.r0 • obsToL2 S E.ψ0
  rw [transferOpL2_obsToL2, E.eigen]
  apply Lp.ext
  filter_upwards [obsToL2_coeFn_ae S (E.r0 • E.ψ0),
    Lp.coeFn_smul E.r0 (obsToL2 S E.ψ0),
    obsToL2_coeFn_ae S E.ψ0] with U h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3]; rfl

/-- Lifted `L²` norm contraction: `‖transferOpL2 S β x‖ ≤ E.r0 * ‖x‖` for ALL `x : Lp ℝ 2`. -/
theorem transferOpL2_norm_le_r0 {β : ℝ} (E : PrincipalEigenpair S β)
    (x : Lp ℝ 2 (sliceHaar S)) :
    ‖transferOpL2 S β x‖ ≤ E.r0 * ‖x‖ := by
  haveI : CompactSpace (SpatialConfig S) := inferInstance
  haveI : (sliceHaar S).WeaklyRegular := Measure.Regular.weaklyRegular
  have hdense : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ) :=
    ContinuousMap.toLp_denseRange (E := ℝ) (p := 2) (μ := sliceHaar S) (𝕜 := ℝ) (by norm_num)
  have hclosed : IsClosed {y : Lp ℝ 2 (sliceHaar S) | ‖transferOpL2 S β y‖ ≤ E.r0 * ‖y‖} :=
    isClosed_le (continuous_norm.comp (transferOpL2 S β).continuous)
      (continuous_const.mul continuous_norm)
  have hsub : Set.range (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ) ⊆
      {y : Lp ℝ 2 (sliceHaar S) | ‖transferOpL2 S β y‖ ≤ E.r0 * ‖y‖} := by
    rintro _ ⟨f, rfl⟩
    change ‖transferOpL2 S β (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ f)‖ ≤
      E.r0 * ‖ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ f‖
    rw [continuousMap_toLp_eq_obsToL2, transferOpL2_obsToL2]
    have h1 := transferOpNorm_l2_contraction E (contToObs S f)
    have hnorm_obs : ∀ g : BoundedMeasurableObs (SpatialConfig S),
        ‖obsToL2 S g‖ = l2Norm (sliceHaar S) g := fun g => by
      have hsq : ‖obsToL2 S g‖ ^ 2 = (l2Norm (sliceHaar S) g) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, obsToL2_inner, l2Norm_sq]
        simp only [l2Inner, l2NormSq, sq]
      nlinarith [norm_nonneg (obsToL2 S g), l2Norm_nonneg (sliceHaar S) g]
    have hTnorm : l2Norm (sliceHaar S) (transferOpNorm E (contToObs S f)) =
        E.r0⁻¹ * l2Norm (sliceHaar S) (transferOp S β (contToObs S f)) := by
      unfold transferOpNorm
      change l2Norm (sliceHaar S) (E.r0⁻¹ • transferOp S β (contToObs S f)) = _
      rw [l2Norm_smul, abs_of_pos (inv_pos.mpr E.r0_pos)]
    rw [hTnorm] at h1
    rw [hnorm_obs, hnorm_obs]
    have hmul := mul_le_mul_of_nonneg_left h1 E.r0_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ E.r0_pos.ne', one_mul] at hmul
  have hmem : x ∈ closure (Set.range (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ)) := by
    rw [hdense.closure_eq]; exact Set.mem_univ x
  exact hclosed.closure_subset_iff.mpr hsub hmem

/-- **Exact Operator Norm = Canonical Perron Eigenvalue:** `‖physTransferOpL2 S β‖ = E.r0`. -/
theorem physTransferOpL2_opNorm_eq_r0 {β : ℝ} (E : PrincipalEigenpair S β) :
    ‖physTransferOpL2 S β‖ = E.r0 := by
  refine le_antisymm ?_ ?_
  · exact ContinuousLinearMap.opNorm_le_bound _ E.r0_pos.le fun x =>
      transferOpL2_norm_le_r0 S E x.1
  · have h1 := (physTransferOpL2 S β).le_opNorm (psi0Phys S E)
    rw [physTransferOpL2_psi0Phys, norm_smul, Real.norm_eq_abs, abs_of_pos E.r0_pos,
      psi0Phys_norm, mul_one, mul_one] at h1
    exact h1

/-- **Top Eigenvalue Identification (`λ_0 = E.r0`, `∀ n, λ_n ≤ E.r0`):** -/
theorem physEigenval_zero_eq_r0 {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) :
    physEigenval S hβ 0 = E.r0 ∧ ∀ n : ℕ, physEigenval S hβ n ≤ E.r0 := by
  have hspec := physTransferOpL2_spectral S hβ
  have h0 : physEigenval S hβ 0 = E.r0 := by
    rw [hspec.2.1, physTransferOpL2_opNorm_eq_r0 S E]
  exact ⟨h0, fun n => (hspec.2.2.1 (Nat.zero_le n)).trans h0.le⟩

/-- **Lifted Finite-Volume Doeblin Gap on `psi0Phys E ⊥` (`0 ≤ β`):**
For every `x : physSubspace S` with `⟪psi0Phys S E, x⟫ = 0`,
`‖physTransferOpL2 S β x‖ ≤ (1 - (kernelCMin S β / kernelCMax S β) ^ 2) * E.r0 * ‖x‖`. -/
theorem physTransferOpL2_doeblin_gap_orth {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (x : physSubspace S) (hx : ⟪psi0Phys S E, x⟫ = 0) :
    ‖physTransferOpL2 S β x‖ ≤
      (1 - (kernelCMin S β / kernelCMax S β) ^ 2) * E.r0 * ‖x‖ := by
  set q : ℝ := 1 - (kernelCMin S β / kernelCMax S β) ^ 2
  have hdoeb := (transferOpNorm_finite_volume_doeblin_gap hβ E).2
  haveI : CompactSpace (SpatialConfig S) := inferInstance
  haveI : (sliceHaar S).WeaklyRegular := Measure.Regular.weaklyRegular
  have hdense : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ) :=
    ContinuousMap.toLp_denseRange (E := ℝ) (p := 2) (μ := sliceHaar S) (𝕜 := ℝ) (by norm_num)
  -- Project `y ↦ y - ⟪obsToL2 S E.ψ0, y⟫ • obsToL2 S E.ψ0` onto `(obsToL2 S E.ψ0)⊥`
  set Porth : Lp ℝ 2 (sliceHaar S) →L[ℝ] Lp ℝ 2 (sliceHaar S) :=
    ContinuousLinearMap.id ℝ _ - (InnerProductSpace.toDual ℝ _ (obsToL2 S E.ψ0)).smulRight (obsToL2 S E.ψ0)
  have hclosed : IsClosed {y : Lp ℝ 2 (sliceHaar S) |
      ‖transferOpL2 S β (Porth y)‖ ≤ q * E.r0 * ‖Porth y‖} :=
    isClosed_le (continuous_norm.comp ((transferOpL2 S β).comp Porth).continuous)
      (continuous_const.mul (continuous_norm.comp Porth.continuous))
  have hsub : Set.range (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ) ⊆
      {y : Lp ℝ 2 (sliceHaar S) | ‖transferOpL2 S β (Porth y)‖ ≤ q * E.r0 * ‖Porth y‖} := by
    rintro _ ⟨f, rfl⟩
    change ‖transferOpL2 S β (Porth (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ f))‖ ≤
      q * E.r0 * ‖Porth (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ f)‖
    rw [continuousMap_toLp_eq_obsToL2]
    set fo := contToObs S f
    set c := l2Inner (sliceHaar S) E.ψ0 fo
    set g : BoundedMeasurableObs (SpatialConfig S) := fo - c • E.ψ0
    have hPorth_eq : Porth (obsToL2 S fo) = obsToL2 S g := by
      apply Lp.ext
      have hc_eq : ⟪obsToL2 S E.ψ0, obsToL2 S fo⟫ = c := obsToL2_inner S E.ψ0 fo
      change ((obsToL2 S fo - ⟪obsToL2 S E.ψ0, obsToL2 S fo⟫ • obsToL2 S E.ψ0 : Lp ℝ 2 (sliceHaar S)) :
        SpatialConfig S → ℝ) =ᵐ[sliceHaar S] (obsToL2 S g : SpatialConfig S → ℝ)
      rw [hc_eq]
      filter_upwards [Lp.coeFn_sub (obsToL2 S fo) (c • obsToL2 S E.ψ0),
        Lp.coeFn_smul c (obsToL2 S E.ψ0), obsToL2_coeFn_ae S fo,
        obsToL2_coeFn_ae S E.ψ0, obsToL2_coeFn_ae S g] with U h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, h5]; rfl
    have hg_orth : l2Inner (sliceHaar S) E.ψ0 g = 0 := by
      dsimp only [g]
      have hself : l2Inner (sliceHaar S) E.ψ0 E.ψ0 = l2NormSq (sliceHaar S) E.ψ0 := by
        simp only [l2Inner, l2NormSq, sq]
      rw [l2Inner_sub_right, l2Inner_smul_right, hself, E.norm_sq_eq_one, mul_one, sub_self]
    have h1 := hdoeb g hg_orth
    have hnorm_obs : ∀ h : BoundedMeasurableObs (SpatialConfig S),
        ‖obsToL2 S h‖ = l2Norm (sliceHaar S) h := fun h => by
      have hsq : ‖obsToL2 S h‖ ^ 2 = (l2Norm (sliceHaar S) h) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, obsToL2_inner, l2Norm_sq]
        simp only [l2Inner, l2NormSq, sq]
      nlinarith [norm_nonneg (obsToL2 S h), l2Norm_nonneg (sliceHaar S) h]
    have hTnorm : l2Norm (sliceHaar S) (transferOpNorm E g) =
        E.r0⁻¹ * l2Norm (sliceHaar S) (transferOp S β g) := by
      unfold transferOpNorm
      change l2Norm (sliceHaar S) (E.r0⁻¹ • transferOp S β g) = _
      rw [l2Norm_smul, abs_of_pos (inv_pos.mpr E.r0_pos)]
    rw [hTnorm] at h1
    rw [hPorth_eq, transferOpL2_obsToL2, hnorm_obs, hnorm_obs]
    have hmul := mul_le_mul_of_nonneg_left h1 E.r0_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ E.r0_pos.ne', one_mul] at hmul
    linarith
  have hmem : x.1 ∈ closure (Set.range (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ)) := by
    rw [hdense.closure_eq]; exact Set.mem_univ x.1
  have hres : ‖transferOpL2 S β (Porth x.1)‖ ≤ q * E.r0 * ‖Porth x.1‖ :=
    hclosed.closure_subset_iff.mpr hsub hmem
  have hPx : Porth x.1 = x.1 := by
    change x.1 - ⟪obsToL2 S E.ψ0, x.1⟫ • obsToL2 S E.ψ0 = x.1
    have h0 : ⟪obsToL2 S E.ψ0, x.1⟫ = 0 := hx
    rw [h0, zero_smul, sub_zero]
  change ‖transferOpL2 S β x.1‖ ≤ q * E.r0 * ‖x.1‖
  rwa [hPx] at hres

/-- **Simple Multiplicity 1 of `E.r0` (`0 ≤ β`):**
Every `E.r0`-eigenvector of `physTransferOpL2 S β` is a scalar multiple of `psi0Phys S E`. -/
theorem physTransferOpL2_r0_eigenspace_simple {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (x : physSubspace S) (hx : physTransferOpL2 S β x = E.r0 • x) :
    x = ⟪psi0Phys S E, x⟫ • psi0Phys S E := by
  set y : physSubspace S := x - ⟪psi0Phys S E, x⟫ • psi0Phys S E
  have hy_orth : ⟪psi0Phys S E, y⟫ = 0 := by
    dsimp only [y]
    rw [inner_sub_right]
    have hterm : ⟪psi0Phys S E, ⟪psi0Phys S E, x⟫ • psi0Phys S E⟫ = ⟪psi0Phys S E, x⟫ := by
      rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_right, ← Submodule.coe_inner,
        real_inner_self_eq_norm_sq, psi0Phys_norm, one_pow, mul_one]
    rw [hterm, sub_self]
  have hy_eig : physTransferOpL2 S β y = E.r0 • y := by
    dsimp only [y]
    rw [map_sub, map_smul, hx, physTransferOpL2_psi0Phys, smul_sub, smul_comm]
  have hdoeb := physTransferOpL2_doeblin_gap_orth S hβ E y hy_orth
  have hlt1 : 1 - (kernelCMin S β / kernelCMax S β) ^ 2 < 1 :=
    (transferOpNorm_finite_volume_doeblin_gap hβ E).1
  rw [hy_eig, norm_smul, Real.norm_eq_abs, abs_of_pos E.r0_pos] at hdoeb
  have hy0 : ‖y‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hne)
    have hlt : (1 - (kernelCMin S β / kernelCMax S β) ^ 2) * E.r0 * ‖y‖ < E.r0 * ‖y‖ := by
      have h1 : (1 - (kernelCMin S β / kernelCMax S β) ^ 2) * (E.r0 * ‖y‖) < 1 * (E.r0 * ‖y‖) :=
        mul_lt_mul_of_pos_right hlt1 (mul_pos E.r0_pos hpos)
      linarith
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hy0)

/-- **Strict Gap Below `E.r0` for Every Excited Eigenvalue `n ≥ 1` (`0 ≤ β`):**
`physEigenval S hβ n ≤ (1 - (c_min/c_max)²) * E.r0 < E.r0` for all `n ≥ 1`. -/
theorem physEigenval_excited_le_doeblin {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (n : ℕ) (hn : 1 ≤ n) :
    physEigenval S hβ n ≤ (1 - (kernelCMin S β / kernelCMax S β) ^ 2) * E.r0 ∧
      physEigenval S hβ n < E.r0 := by
  have hspec := physTransferOpL2_spectral S hβ
  have hlt1 : 1 - (kernelCMin S β / kernelCMax S β) ^ 2 < 1 :=
    (transferOpNorm_finite_volume_doeblin_gap hβ E).1
  have h0_eq : physEigenval S hβ 0 = E.r0 := (physEigenval_zero_eq_r0 S hβ E).1
  have h0_pos : 0 < physEigenval S hβ 0 := by rw [h0_eq]; exact E.r0_pos
  have he0_eig : physTransferOpL2 S β (physEigenvec S hβ 0) = E.r0 • physEigenvec S hβ 0 := by
    rw [hspec.2.2.2.1 0, h0_eq]
  have he0_eq := physTransferOpL2_r0_eigenspace_simple S hβ E (physEigenvec S hβ 0) he0_eig
  have he0_norm : ‖physEigenvec S hβ 0‖ = 1 := hspec.2.2.2.2.1.1 ⟨0, h0_pos⟩
  have hc_ne : ⟪psi0Phys S E, physEigenvec S hβ 0⟫ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at he0_eq
    rw [he0_eq, norm_zero] at he0_norm
    norm_num at he0_norm
  by_cases hn_pos : 0 < physEigenval S hβ n
  · have horth0 : ⟪physEigenvec S hβ 0, physEigenvec S hβ n⟫ = 0 :=
      hspec.2.2.2.2.1.2 (i := ⟨0, h0_pos⟩) (j := ⟨n, hn_pos⟩)
        (by intro h; have h1 : (0 : ℕ) = n := congrArg Subtype.val h; omega)
    have horth_psi0 : ⟪psi0Phys S E, physEigenvec S hβ n⟫ = 0 := by
      rw [he0_eq, Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left,
        ← Submodule.coe_inner] at horth0
      exact (mul_eq_zero.mp horth0).resolve_left hc_ne
    have hdoeb := physTransferOpL2_doeblin_gap_orth S hβ E (physEigenvec S hβ n) horth_psi0
    rw [hspec.2.2.2.1 n, norm_smul, Real.norm_eq_abs, abs_of_pos hn_pos,
      hspec.2.2.2.2.1.1 ⟨n, hn_pos⟩, mul_one, mul_one] at hdoeb
    refine ⟨hdoeb, lt_of_le_of_lt hdoeb ?_⟩
    nlinarith [E.r0_pos]
  · have hlam0 : physEigenval S hβ n = 0 := le_antisymm (not_lt.mp hn_pos) (hspec.1 n)
    rw [hlam0]
    have hratio_le : kernelCMin S β / kernelCMax S β ≤ 1 := by
      rw [div_le_one (kernelCMax_pos S β)]
      have h1 := wilsonTransferKernel_bounds S hβ (fun _ => 1) (fun _ => 1)
      linarith [h1.1, h1.2]
    have hq_nn : 0 ≤ 1 - (kernelCMin S β / kernelCMax S β) ^ 2 := by
      have hnn : 0 ≤ kernelCMin S β / kernelCMax S β :=
        div_nonneg (kernelCMin_pos S β).le (kernelCMax_pos S β).le
      nlinarith
    exact ⟨mul_nonneg hq_nn E.r0_pos.le, E.r0_pos⟩

/-- Excitation energy `E_k := -log(λ_k / E.r0)` defined strictly on `physPosIdx S hβ`
(zero eigenvalues are excluded from the index set per `seq 3534`). -/
def physExcitationEnergy {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (k : physPosIdx S hβ) : ℝ :=
  -Real.log (physEigenval S hβ k.1 / E.r0)

/-- The vacuum index `⟨0, _⟩` in `physPosIdx S hβ` has excitation energy `0`. -/
lemma physExcitationEnergy_zero {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) :
    physExcitationEnergy S hβ E ⟨0, by rw [(physEigenval_zero_eq_r0 S hβ E).1]; exact E.r0_pos⟩ = 0 := by
  unfold physExcitationEnergy
  rw [(physEigenval_zero_eq_r0 S hβ E).1, div_self E.r0_pos.ne', Real.log_one, neg_zero]

/-- Every excited index `k.1 ≥ 1` in `physPosIdx S hβ` has strictly positive excitation energy. -/
lemma physExcitationEnergy_pos_of_ne_zero {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (k : physPosIdx S hβ) (hk : k.1 ≠ 0) :
    0 < physExcitationEnergy S hβ E k := by
  unfold physExcitationEnergy
  have hlt : physEigenval S hβ k.1 < E.r0 :=
    (physEigenval_excited_le_doeblin S hβ E k.1 (Nat.pos_of_ne_zero hk)).2
  have hdiv_lt : physEigenval S hβ k.1 / E.r0 < 1 := (div_lt_one E.r0_pos).mpr hlt
  have hdiv_pos : 0 < physEigenval S hβ k.1 / E.r0 := div_pos k.2 E.r0_pos
  linarith [Real.log_neg hdiv_pos hdiv_lt]

/-- **MAIN THEOREM 2 (Normalized Spectral Partition Sum for `R ≥ 2`, `0 ≤ β`):**
For every `S : SpatialSlice`, `0 ≤ β`, `E : PrincipalEigenpair S β`, and `R ≥ 2` (`[NeZero R]`):
1. `seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R = ∑' k : physPosIdx S hβ, (physEigenval S hβ k.1 / E.r0) ^ R`,
2. `seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R = ∑' k : physPosIdx S hβ, Real.exp (-(R : ℝ) * physExcitationEnergy S hβ E k)`,
with `E_0 = 0` (multiplicity 1) and `E_k > 0` for all `k.1 ≠ 0` (zero eigenvalues excluded from
`physPosIdx` and contributing `0` to the trace). -/
theorem normalized_seamGauge_eq_tsum_exp_neg_energy {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (R : ℕ) [NeZero R] (hR : 2 ≤ R) :
    seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R =
      ∑' k : physPosIdx S hβ, (physEigenval S hβ k.1 / E.r0) ^ R ∧
    seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R =
      ∑' k : physPosIdx S hβ, Real.exp (-(R : ℝ) * physExcitationEnergy S hβ E k) := by
  have htr := seamGauge_eq_tsum_physEigenval_pow S hβ R hR
  have hdiv : seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R =
      ∑' k : physPosIdx S hβ, (physEigenval S hβ k.1 / E.r0) ^ R := by
    rw [htr.2, div_eq_mul_inv, ← tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [div_pow, div_eq_mul_inv]
  refine ⟨hdiv, ?_⟩
  rw [hdiv]
  refine tsum_congr fun k => ?_
  unfold physExcitationEnergy
  have hpos : 0 < physEigenval S hβ k.1 / E.r0 := div_pos k.2 E.r0_pos
  have hexp : -(R : ℝ) * -Real.log (physEigenval S hβ k.1 / E.r0) =
      (R : ℝ) * Real.log (physEigenval S hβ k.1 / E.r0) := by ring
  rw [hexp, mul_comm, Real.exp_mul, Real.exp_log hpos, Real.rpow_natCast]

-- ----------------------------------------------------------------------------
-- Exact Doeblin Energy Gap (`β = 0` Edge Case Handled) & Normalized DF Adapter
-- ----------------------------------------------------------------------------

/-- Canonical vacuum index `0` in `physPosIdx S hβ`. -/
def physZeroIdx {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) : physPosIdx S hβ :=
  ⟨0, by rw [(physEigenval_zero_eq_r0 S hβ E).1]; exact E.r0_pos⟩

lemma physExcitationEnergy_nonneg {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (k : physPosIdx S hβ) : 0 ≤ physExcitationEnergy S hβ E k := by
  by_cases hk : k.1 = 0
  · have hkeq : k = physZeroIdx S hβ E := Subtype.ext hk
    rw [hkeq]
    exact (physExcitationEnergy_zero S hβ E).ge
  · exact (physExcitationEnergy_pos_of_ne_zero S hβ E k hk).le

/-- Exact logarithmic Doeblin energy gap when `q := 1 - (c_min/c_max)² > 0`:
`0 < -Real.log q` and every excited index `k ≠ physZeroIdx` satisfies `-Real.log q ≤ E_k`. -/
theorem physExcitationEnergy_ge_doeblin_gap_of_pos {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β)
    (hq : 0 < 1 - (kernelCMin S β / kernelCMax S β) ^ 2) :
    0 < -Real.log (1 - (kernelCMin S β / kernelCMax S β) ^ 2) ∧
    ∀ k : physPosIdx S hβ, k ≠ physZeroIdx S hβ E →
      -Real.log (1 - (kernelCMin S β / kernelCMax S β) ^ 2) ≤ physExcitationEnergy S hβ E k := by
  have hlt1 : 1 - (kernelCMin S β / kernelCMax S β) ^ 2 < 1 :=
    (transferOpNorm_finite_volume_doeblin_gap hβ E).1
  refine ⟨by linarith [Real.log_neg hq hlt1], fun k hk => ?_⟩
  have hk0 : k.1 ≠ 0 := fun h => hk (Subtype.ext h)
  have hle : physEigenval S hβ k.1 ≤ (1 - (kernelCMin S β / kernelCMax S β) ^ 2) * E.r0 :=
    (physEigenval_excited_le_doeblin S hβ E k.1 (Nat.pos_of_ne_zero hk0)).1
  have hdiv_le : physEigenval S hβ k.1 / E.r0 ≤ 1 - (kernelCMin S β / kernelCMax S β) ^ 2 :=
    (div_le_iff₀ E.r0_pos).mpr hle
  have hdiv_pos : 0 < physEigenval S hβ k.1 / E.r0 := div_pos k.2 E.r0_pos
  unfold physExcitationEnergy
  linarith [Real.log_le_log hdiv_pos hdiv_le]

/-- Edge case `q := 1 - (c_min/c_max)² = 0` (which occurs in particular at `β = 0`, where
`c_min = c_max = 1` and `-Real.log q = 0` would be degenerate): every excited eigenvalue vanishes
(`λ_n = 0` for `n ≥ 1`), so `physPosIdx S hβ` is the singleton `{physZeroIdx S hβ E}` and any
positive gap bound on `k ≠ physZeroIdx S hβ E` holds vacuously. -/
theorem physPosIdx_eq_zero_of_doeblin_zero {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β)
    (hq0 : 1 - (kernelCMin S β / kernelCMax S β) ^ 2 = 0)
    (k : physPosIdx S hβ) :
    k = physZeroIdx S hβ E := by
  by_contra hk
  have hk0 : k.1 ≠ 0 := fun h => hk (Subtype.ext h)
  have hle : physEigenval S hβ k.1 ≤ (1 - (kernelCMin S β / kernelCMax S β) ^ 2) * E.r0 :=
    (physEigenval_excited_le_doeblin S hβ E k.1 (Nat.pos_of_ne_zero hk0)).1
  rw [hq0, zero_mul] at hle
  linarith [k.2]

/-- Uniformly positive excitation gap for ALL `0 ≤ β` (handling the `β = 0` / `q = 0` edge case):
equals `-Real.log (1 - (c_min/c_max)²)` whenever `q > 0`, and `1` when `q = 0` (where there are no
excited states in `physPosIdx S hβ`). -/
def physExcitationGap (β : ℝ) : ℝ :=
  if 0 < 1 - (kernelCMin S β / kernelCMax S β) ^ 2 then
    -Real.log (1 - (kernelCMin S β / kernelCMax S β) ^ 2)
  else 1

theorem physExcitationGap_pos {β : ℝ} (hβ : 0 ≤ β) :
    0 < physExcitationGap S β := by
  unfold physExcitationGap
  split_ifs with hq
  · have E := canonicalPrincipalEigenpair S β
    exact (physExcitationEnergy_ge_doeblin_gap_of_pos S hβ E hq).1
  · norm_num

theorem physExcitationEnergy_ge_gap {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (k : physPosIdx S hβ) (hk : k ≠ physZeroIdx S hβ E) :
    physExcitationGap S β ≤ physExcitationEnergy S hβ E k := by
  unfold physExcitationGap
  split_ifs with hq
  · exact (physExcitationEnergy_ge_doeblin_gap_of_pos S hβ E hq).2 k hk
  · have hratio_le : kernelCMin S β / kernelCMax S β ≤ 1 := by
      rw [div_le_one (kernelCMax_pos S β)]
      have h1 := wilsonTransferKernel_bounds S hβ (fun _ => 1) (fun _ => 1)
      linarith [h1.1, h1.2]
    have hq_nn : 0 ≤ 1 - (kernelCMin S β / kernelCMax S β) ^ 2 := by
      have hnn : 0 ≤ kernelCMin S β / kernelCMax S β :=
        div_nonneg (kernelCMin_pos S β).le (kernelCMax_pos S β).le
      nlinarith
    have hq0 : 1 - (kernelCMin S β / kernelCMax S β) ^ 2 = 0 :=
      le_antisymm (not_lt.mp hq) hq_nn
    exact absurd (physPosIdx_eq_zero_of_doeblin_zero S hβ E hq0 k) hk

/-- Normalized partition function identification for `BridgeTwoMarkedThermalToVacuum.Zth`
(`R ≥ 2`, `0 ≤ β`): summability, exact equality with `seamGaugeProjectedCyclicKernelIntegral / E.r0^R`,
and strict positivity (`1 ≤ Zth`). -/
theorem physZth_eq_normalized_seamGauge {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (R : ℕ) [NeZero R] (hR : 2 ≤ R) :
    Summable (fun k : physPosIdx S hβ => Real.exp (-((R : ℝ) * physExcitationEnergy S hβ E k))) ∧
    BridgeTwoMarkedThermalToVacuum.Zth (physExcitationEnergy S hβ E) (R : ℝ) =
      seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R ∧
    1 ≤ BridgeTwoMarkedThermalToVacuum.Zth (physExcitationEnergy S hβ E) (R : ℝ) := by
  have htr := seamGauge_eq_tsum_physEigenval_pow S hβ R hR
  have hnorm := normalized_seamGauge_eq_tsum_exp_neg_energy S hβ E R hR
  have hterm_eq : ∀ k : physPosIdx S hβ,
      Real.exp (-((R : ℝ) * physExcitationEnergy S hβ E k)) = (physEigenval S hβ k.1 / E.r0) ^ R := by
    intro k
    unfold physExcitationEnergy
    have hpos : 0 < physEigenval S hβ k.1 / E.r0 := div_pos k.2 E.r0_pos
    have hexp : -((R : ℝ) * -Real.log (physEigenval S hβ k.1 / E.r0)) =
        (R : ℝ) * Real.log (physEigenval S hβ k.1 / E.r0) := by ring
    rw [hexp, mul_comm, Real.exp_mul, Real.exp_log hpos, Real.rpow_natCast]
  have hsumm : Summable (fun k : physPosIdx S hβ =>
      Real.exp (-((R : ℝ) * physExcitationEnergy S hβ E k))) := by
    have hdiv_summ : Summable (fun k : physPosIdx S hβ => (physEigenval S hβ k.1 / E.r0) ^ R) := by
      refine (htr.1.mul_right (E.r0 ^ R)⁻¹).congr fun k => ?_
      rw [div_pow, div_eq_mul_inv]
    exact hdiv_summ.congr fun k => (hterm_eq k).symm
  have hZeq : BridgeTwoMarkedThermalToVacuum.Zth (physExcitationEnergy S hβ E) (R : ℝ) =
      seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R := by
    unfold BridgeTwoMarkedThermalToVacuum.Zth
    rw [hnorm.2]
    refine tsum_congr fun k => ?_
    congr 1; ring
  have hge1 : 1 ≤ BridgeTwoMarkedThermalToVacuum.Zth (physExcitationEnergy S hβ E) (R : ℝ) := by
    unfold BridgeTwoMarkedThermalToVacuum.Zth
    have h0term : Real.exp (-((R : ℝ) * physExcitationEnergy S hβ E (physZeroIdx S hβ E))) = 1 := by
      dsimp only [physZeroIdx]
      rw [physExcitationEnergy_zero, mul_zero, neg_zero, Real.exp_zero]
    rw [← h0term]
    exact hsumm.le_tsum (physZeroIdx S hβ E) fun _ _ => (Real.exp_pos _).le
  exact ⟨hsumm, hZeq, hge1⟩

/-- **Normalized DF Data Adapter (`BridgeTwoPeriodicFirstDifference.perGram_firstDiff_le_bounded`):**
Discharges ALL unmarked spectral hypotheses (`hE`, `hE0`, `hM`, `hgap`, `hZΘ`, `hZ`, and exact
identification of `Zth` with `seamGaugeProjectedCyclicKernelIntegral / E.r0^R`) directly from
`physTransferOpL2 S β` for every `0 ≤ β` (including `β = 0`) and `R, Θ ≥ 2`, while keeping the
marked matrix `w`, column bound `K`, and marked summability hypotheses `h0, h1, h2` explicit.
The conclusion is about the eigen-data `perGram`. Its identification with the actual marked Wilson
Gram, including the endpoint correction, remains open. The explicit Doeblin gap is for one fixed
spatial slice. A common positive physical gap floor across cutoffs remains open.

**Zero-eigenvalue endpoint note (`seq 3560`):** `physPosIdx S hβ` excludes `ker (physTransferOpL2 S β)`.
For strictly interior separations (`t > 0`, `R - t > 0`), both `T^{R-t}` and `T^t` annihilate `ker`,
so marked sums over `physPosIdx × physPosIdx` are exact. At the endpoint `t = 0` (`T^0 = I`),
the intermediate Parseval sum over `physPosIdx` omits the `ker`-projected weight
`‖P_{ker}(M e_i)‖²` (quantified explicitly by `physTransferOpL2_endpoint_parseval_split` below). -/
theorem physTransferOpL2_df_firstDiff_le_bounded {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β)
    (w : physPosIdx S hβ → physPosIdx S hβ → ℝ) (hw : ∀ j i, 0 ≤ w j i)
    {K : ℝ} (hK : ∀ i, BridgeTwoMarkedThermalToVacuum.col w i ≤ K)
    {R Θ : ℕ} [NeZero R] [NeZero Θ] (hR : 2 ≤ R) (hΘ : 2 ≤ Θ)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (h0 : Summable (BridgeTwoPeriodicFirstDifference.coef (physExcitationEnergy S hβ E) w (R : ℝ)))
    (h1 : Summable fun p =>
      BridgeTwoPeriodicFirstDifference.coef (physExcitationEnergy S hβ E) w (R : ℝ) p *
        Real.exp (-(t * BridgeTwoPeriodicFirstDifference.omega (physExcitationEnergy S hβ E) p)))
    (h2 : Summable fun p =>
      BridgeTwoPeriodicFirstDifference.coef (physExcitationEnergy S hβ E) w (R : ℝ) p *
        Real.exp (-((t + s) * BridgeTwoPeriodicFirstDifference.omega (physExcitationEnergy S hβ E) p))) :
    BridgeTwoMarkedThermalToVacuum.perGram (physExcitationEnergy S hβ E) w (R : ℝ) t (Θ : ℝ) -
      BridgeTwoMarkedThermalToVacuum.perGram (physExcitationEnergy S hβ E) w (R : ℝ) (t + s) (Θ : ℝ) ≤
      K * (Real.exp (-(t * physExcitationGap S β)) *
            (seamGaugeProjectedCyclicKernelIntegral S β R / E.r0 ^ R) +
          (1 - Real.exp (-(s * physExcitationGap S β))) *
            BridgeTwoMarkedThermalToVacuum.excZ (physExcitationEnergy S hβ E) (R : ℝ) (physZeroIdx S hβ E)) /
        (seamGaugeProjectedCyclicKernelIntegral S β Θ / E.r0 ^ Θ) := by
  classical
  have hZR := physZth_eq_normalized_seamGauge S hβ E R hR
  have hZΘ := physZth_eq_normalized_seamGauge S hβ E Θ hΘ
  have hDF := BridgeTwoPeriodicFirstDifference.perGram_firstDiff_le_bounded
    (physExcitationEnergy S hβ E) w hw
    (physExcitationEnergy_nonneg S hβ E)
    (physExcitationEnergy_zero S hβ E)
    (physExcitationGap_pos S hβ).le
    (physExcitationEnergy_ge_gap S hβ E)
    hK ht hs (lt_of_lt_of_le zero_lt_one hZΘ.2.2) hZR.1 h0 h1 h2
  rwa [hZR.2.1, hZΘ.2.1] at hDF

/-- **Zero-Eigenvalue Endpoint Parseval Split (`seq 3560`):**
For any vector `v : physSubspace S` (in particular `v = M (physEigenvec S hβ i)` at the `t = 0`
marked endpoint `T^0 = I`), `‖v‖²` decomposes as the positive-spectrum Parseval sum
`∑' j : physPosIdx S hβ, ⟪physEigenvec S hβ j.1, v⟫²` PLUS the nonnegative kernel deficit
`‖v - orthogonalProjection (ker)ᗮ v‖²` (equivalently `∑' j ∈ ker_basis, ⟪b_ker j, v⟫²`).
Thus restricting intermediate states to `physPosIdx` at `t = 0` gives an exact lower bound
`∑' j : physPosIdx S hβ, ⟪e_j, v⟫² ≤ ‖v‖²`, with equality iff `v ∈ (ker (physTransferOpL2 S β))ᗮ`. -/
theorem physTransferOpL2_endpoint_parseval_split {β : ℝ} (hβ : 0 ≤ β) (v : physSubspace S) :
    Summable (fun j : physPosIdx S hβ => ⟪physEigenvec S hβ j.1, v⟫ ^ 2) ∧
    (∑' j : physPosIdx S hβ, ⟪physEigenvec S hβ j.1, v⟫ ^ 2) ≤ ‖v‖ ^ 2 ∧
    ∃ (ι_ker : Type) (b_ker : HilbertBasis ι_ker ℝ (LinearMap.ker (physTransferOpL2 S β).toLinearMap)),
      Summable (fun j : ι_ker => ⟪(b_ker j : physSubspace S), v⟫ ^ 2) ∧
      ‖v‖ ^ 2 = (∑' j : physPosIdx S hβ, ⟪physEigenvec S hβ j.1, v⟫ ^ 2) +
        (∑' j : ι_ker, ⟪(b_ker j : physSubspace S), v⟫ ^ 2) := by
  have hspec := physTransferOpL2_spectral S hβ
  set K : Submodule ℝ (physSubspace S) := LinearMap.ker (physTransferOpL2 S β).toLinearMap
  obtain ⟨b_pos, hb_pos⟩ := hspec.2.2.2.2.2.2.2.2
  haveI : CompleteSpace K := (physTransferOpL2 S β).isClosed_ker.completeSpace_coe
  obtain ⟨w_ker, b_ker, _⟩ := exists_hilbertBasis ℝ K
  let b := combineSubspaceOrthoBasis K b_pos b_ker
  have hhs : HasSum (fun i => ⟪(b.repr v) i, (b.repr v) i⟫) ⟪b.repr v, b.repr v⟫ :=
    lp.hasSum_inner (b.repr v) (b.repr v)
  have hnorm : ⟪b.repr v, b.repr v⟫ = ‖v‖ ^ 2 := by
    rw [LinearIsometryEquiv.inner_map_map, real_inner_self_eq_norm_sq]
  rw [hnorm] at hhs
  have hhs' : HasSum (fun i => ⟪b i, v⟫ ^ 2) (‖v‖ ^ 2) := by
    refine hhs.congr_fun fun i => ?_
    rw [RCLike.inner_apply, conj_trivial, ← sq, b.repr_apply_apply]
  have hinl : Summable (fun j : physPosIdx S hβ => ⟪physEigenvec S hβ j.1, v⟫ ^ 2) := by
    refine (hhs'.summable.comp_injective Sum.inl_injective).congr fun j => ?_
    change ⟪b (Sum.inl j), v⟫ ^ 2 = ⟪physEigenvec S hβ j.1, v⟫ ^ 2
    rw [combineSubspaceOrthoBasis_inl K b_pos b_ker j, hb_pos j]
  have hinr : Summable (fun j : w_ker => ⟪(b_ker j : physSubspace S), v⟫ ^ 2) := by
    refine (hhs'.summable.comp_injective Sum.inr_injective).congr fun j => ?_
    change ⟪b (Sum.inr j), v⟫ ^ 2 = ⟪(b_ker j : physSubspace S), v⟫ ^ 2
    rw [combineSubspaceOrthoBasis_inr K b_pos b_ker j]
  have hsplit : ‖v‖ ^ 2 =
      (∑' j : physPosIdx S hβ, ⟪physEigenvec S hβ j.1, v⟫ ^ 2) +
      (∑' j : w_ker, ⟪(b_ker j : physSubspace S), v⟫ ^ 2) := by
    rw [← hhs'.tsum_eq,
      (hhs'.summable.comp_injective Sum.inl_injective).tsum_sum
        (hhs'.summable.comp_injective Sum.inr_injective)]
    congr 1
    · refine tsum_congr fun j => ?_
      rw [combineSubspaceOrthoBasis_inl K b_pos b_ker j, hb_pos j]
    · refine tsum_congr fun j => ?_
      rw [combineSubspaceOrthoBasis_inr K b_pos b_ker j]
  have hle : (∑' j : physPosIdx S hβ, ⟪physEigenvec S hβ j.1, v⟫ ^ 2) ≤ ‖v‖ ^ 2 := by
    rw [hsplit]
    have hnn : 0 ≤ ∑' j : w_ker, ⟪(b_ker j : physSubspace S), v⟫ ^ 2 :=
      tsum_nonneg fun j => sq_nonneg _
    linarith
  exact ⟨hinl, hle, w_ker, b_ker, hinr, hsplit⟩

end CanonicalPhysicalEigenbasis

end

end MathIR.YM.SU2PhysicalTransferEigenbasis

#print axioms MathIR.YM.SU2PhysicalTransferEigenbasis.isCompactOperator_of_hilbertSchmidt
#print axioms MathIR.YM.SU2PhysicalTransferEigenbasis.exists_top_eigenvector_of_compact_selfAdjoint_nonneg
#print axioms MathIR.YM.SU2PhysicalTransferEigenbasis.compact_selfAdjoint_nonneg_hs_spectral
#print axioms MathIR.YM.SU2PhysicalTransferEigenbasis.physTransferOpL2_hs
#print axioms MathIR.YM.SU2PhysicalTransferEigenbasis.physTransferOpL2_isCompact
#print axioms MathIR.YM.SU2PhysicalTransferEigenbasis.physTransferOpL2_spectral
#print axioms MathIR.YM.SU2PhysicalTransferEigenbasis.seamGauge_eq_tsum_physEigenval_pow
#print axioms MathIR.YM.SU2PhysicalTransferEigenbasis.physTransferOpL2_opNorm_eq_r0
#print axioms MathIR.YM.SU2PhysicalTransferEigenbasis.physEigenval_zero_eq_r0
#print axioms MathIR.YM.SU2PhysicalTransferEigenbasis.physTransferOpL2_doeblin_gap_orth
#print axioms MathIR.YM.SU2PhysicalTransferEigenbasis.physTransferOpL2_r0_eigenspace_simple
#print axioms MathIR.YM.SU2PhysicalTransferEigenbasis.physEigenval_excited_le_doeblin
#print axioms MathIR.YM.SU2PhysicalTransferEigenbasis.physExcitationEnergy_zero
#print axioms MathIR.YM.SU2PhysicalTransferEigenbasis.physExcitationEnergy_pos_of_ne_zero
#print axioms MathIR.YM.SU2PhysicalTransferEigenbasis.normalized_seamGauge_eq_tsum_exp_neg_energy
#print axioms MathIR.YM.SU2PhysicalTransferEigenbasis.physExcitationEnergy_ge_doeblin_gap_of_pos
#print axioms MathIR.YM.SU2PhysicalTransferEigenbasis.physPosIdx_eq_zero_of_doeblin_zero
#print axioms MathIR.YM.SU2PhysicalTransferEigenbasis.physExcitationGap_pos
#print axioms MathIR.YM.SU2PhysicalTransferEigenbasis.physExcitationEnergy_ge_gap
#print axioms MathIR.YM.SU2PhysicalTransferEigenbasis.physZth_eq_normalized_seamGauge
#print axioms MathIR.YM.SU2PhysicalTransferEigenbasis.physTransferOpL2_df_firstDiff_le_bounded
#print axioms MathIR.YM.SU2PhysicalTransferEigenbasis.physTransferOpL2_endpoint_parseval_split
