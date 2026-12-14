/-
  MathIR/YM/WilsonPerronFrobeniusVacuumBridge.lean
  ------------------------------------------------
  Constructive Perron–Frobenius Vacuum State `ω₀`, Top Eigenvalue `λ₀ > 0`,
  Ground-State Markov Transform `P_GS`, and Unconditional All-Coupling
  Finite-Volume Physical Mass Gap directly from the Strictly Positive
  Wilson Boltzmann Kernel (Priority C).

  `scope: "exploratory_research"` — Lean 4.32.0 + Mathlib, zero `sorryAx`,
  zero custom axioms, standard axioms `[propext, Classical.choice, Quot.sound]` only.

  What IS formally constructed and proved in this module:
    1. **Unconditional Strict Positivity of the Physical Wilson Boltzmann Kernel
       (`wilsonBoltzmannKernel_pos_bounds`):**
       For any bounded measurable spatial action `S_sp : BoundedMeasurableObs Ω₀`,
       any finite family of couplings `c : Fin k → ℝ` (arbitrary coupling `β ≥ 0`
       on any finite spatial volume), and bounded measurable time-crossing
       observables `B : Fin k → BoundedMeasurableObs Ω₀`, derives explicit
       constants `0 < m_K ≤ M_K` such that
         `m_K ≤ wilsonBoltzmannKernel S_sp c B x y ≤ M_K` for all `x, y : Ω₀`.
    2. **Exact Birkhoff–Hilbert Projective Contraction (`birkhoff_hilbert_contraction`):**
       On the normalized positive measurable cone `PosDensity μ₀ m_K M_K`
       (`m_K / M_K ≤ f x ≤ M_K / m_K`, `∫ f ∂μ₀ = 1`) equipped with the Hilbert
       projective log-oscillation `oscLog f g := sSup (range (log (f / g))) - sInf (range (log (f / g)))`,
       proves that the normalized transfer map
         `Φ(f)(x) := (wilsonTransferOp μ₀ K f)(x) / ∫ (wilsonTransferOp μ₀ K f) ∂μ₀`
       contracts `oscLog` by the exact Birkhoff factor
         `θ := (M_K - m_K) / (M_K + m_K) ∈ [0, 1)`.
    3. **Constructive Perron–Frobenius Vacuum Existence & Uniqueness
       (`perron_frobenius_vacuum_exists`, `perron_frobenius_vacuum_unique`):**
       Iterates `Φ^[n] 1` to obtain a uniformly Cauchy sequence in `log`,
       constructing the **unique** strictly positive bounded measurable vacuum
       eigenfunction `ω₀ : PosDensity μ₀ m_K M_K` and top eigenvalue
       `λ₀ ∈ [m_K, M_K]` (`λ₀ > 0`) satisfying
         `∀ x, (wilsonTransferOp μ₀ K ω₀.toObs) x = λ₀ * ω₀ x`,
       together with its `L²`-normalized Hilbert-space representative
       `ψ₀ : SliceL2 μ₀` (`‖ψ₀‖ = 1`, `wilsonTransferOpHilbert μ₀ K ψ₀ = λ₀ • ψ₀`).
    4. **Ground-State Probability Measure `π₀`, Reversible Markov Operator `P_GS`,
       & Exact Doeblin Minorization:**
       Constructs the physical vacuum probability measure
         `π₀ := μ₀.withDensity (fun x => ENNReal.ofReal ((ω₀ x)^2 / ∫ ω₀^2 ∂μ₀))`
       (`IsProbabilityMeasure π₀`) and the ground-state Markov transfer operator
         `(P_GS h) x := (1 / (λ₀ * ω₀ x)) * ∫ y, K x y * ω₀ y * h y ∂μ₀`,
       proving exact Markov normalization `P_GS 1 = 1`, exact reversibility with
       respect to `π₀`, and the explicit Doeblin minorization bound
         `p_GS(x, y) ≥ δ_GS := m_K^2 / M_K^2 > 0`.
    5. **Unconditional All-Coupling Finite-Volume Physical Mass Gap & Correlator
       Exponential Decay (`groundStateMarkovOp_l2_contraction`,
       `wilsonTransferOpHilbert_vacOrtho_contraction`,
       `wilson_perron_frobenius_finite_vol_gap`):**
       Proves `∫ (P_GS h)^2 ∂π₀ ≤ (1 - δ_GS)^2 * ∫ h^2 ∂π₀` for all `π₀`-mean-zero
       `h`, transfers this isometrically to `‖wilsonTransferOpHilbert μ₀ K ψ‖ ≤ (1 - δ_GS) * λ₀ * ‖ψ‖`
       for all `ψ ⊥ ψ₀` in `SliceL2 μ₀`, and instantiates
       `WilsonTransferOperator.transfer_correlator_exp_decay` unconditionally on
       `wilsonBoltzmannKernel S_sp c B` with strictly positive lattice mass gap
       `m_lat > 0` at every coupling `β ≥ 0` (discharging the previously assumed
       ground state `ω`, eigenvalue `λ₀`, and finite-volume gap hypotheses of
       `wilsonBoltzmannTransferOpHilbert_correlator_exp_decay`).

  `what_it_does_not_establish`:
    - **Volume-uniformity (`L → ∞`) is NOT established:** For `wilsonBoltzmannKernel`,
      `m_K = exp(-E_max)` and `M_K = exp(E_max)` where `E_max` scales linearly with
      the spatial slice volume `|Λ_3|`, so the Doeblin minorization constant
      `δ_GS = m_K^2 / M_K^2 = exp(-4 * E_max)` and the resulting finite-volume mass
      gap `m_lat ≥ -Real.log (1 - δ_GS)` decay exponentially in spatial volume `L`.
      Establishing a volume-uniform (`L`-independent) mass gap `m_lat(β) > 0` at
      arbitrary coupling `β > 0` remains an open analytical step.
    - Does NOT construct the thermodynamic limit (`L → ∞`), continuum scaling
      limit (`a ↓ 0`), or Euclidean invariance (OS-2).
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/`
      runtime code.
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.CauSeqFilter
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import MathIR.YM.WilsonTransferOperatorBridge

open scoped BigOperators RealInnerProductSpace ENNReal
open MeasureTheory Filter Topology
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.WilsonTransferOperator

namespace MathIR.YM.WilsonPerronFrobeniusVacuum

-- ============================================================================
-- 0. Unconditional Strict Positivity Bounds for `wilsonBoltzmannKernel`
-- ============================================================================

section BoltzmannKernelPositivity

variable {Ω₀ : Type*} [MeasurableSpace Ω₀]

/-- **Unconditional Strict Positivity & Uniform Bounds of `wilsonBoltzmannKernel`:**
    For any bounded measurable spatial action `S_sp`, any finite family of couplings
    `c : Fin k → ℝ` (arbitrary coupling `β ≥ 0` on any finite spatial volume), and
    any bounded measurable time-crossing observables `B : Fin k → BoundedMeasurableObs Ω₀`,
    there exist explicit strictly positive constants `0 < m_K < M_K` bracketing
    `wilsonBoltzmannKernel S_sp c B x y` uniformly for all `x, y : Ω₀`. -/
theorem wilsonBoltzmannKernel_pos_bounds {k : ℕ}
    (S_sp : BoundedMeasurableObs Ω₀) (c : Fin k → ℝ)
    (B : Fin k → BoundedMeasurableObs Ω₀) :
    ∃ m_K M_K : ℝ, 0 < m_K ∧ m_K < M_K ∧
      ∀ x y : Ω₀,
        m_K ≤ wilsonBoltzmannKernel S_sp c B x y ∧
        wilsonBoltzmannKernel S_sp c B x y ≤ M_K := by
  rcases S_sp.nonneg_bound with ⟨MS, hMS0, hMS⟩
  have hBex : ∀ i : Fin k, ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Ω₀, |B i x| ≤ M :=
    fun i => (B i).nonneg_bound
  choose MB hMB0 hMB using hBex
  let E : ℝ := MS + ∑ i : Fin k, |c i| * (MB i) ^ 2 + 1
  have hE_pos : 0 < E := by
    have hsum : 0 ≤ ∑ i : Fin k, |c i| * (MB i) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
    dsimp [E]
    linarith
  refine ⟨Real.exp (-E), Real.exp E, Real.exp_pos (-E),
    Real.exp_lt_exp.mpr (by linarith), fun x y => ?_⟩
  rw [wilsonBoltzmannKernel_apply]
  have harg : |S_sp x / 2 + S_sp y / 2 + ∑ i : Fin k, c i * B i x * B i y| ≤ E := by
    have h1 : |S_sp x / 2 + S_sp y / 2| ≤ MS := by
      calc
        |S_sp x / 2 + S_sp y / 2| ≤ |S_sp x / 2| + |S_sp y / 2| := abs_add_le _ _
        _ = |S_sp x| / 2 + |S_sp y| / 2 := by
            rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ MS / 2 + MS / 2 := add_le_add (div_le_div_of_nonneg_right (hMS x) (by norm_num))
            (div_le_div_of_nonneg_right (hMS y) (by norm_num))
        _ = MS := by ring
    have h2 : |∑ i : Fin k, c i * B i x * B i y| ≤ ∑ i : Fin k, |c i| * (MB i) ^ 2 := by
      calc
        |∑ i : Fin k, c i * B i x * B i y|
            ≤ ∑ i : Fin k, |c i * B i x * B i y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin k, |c i| * (MB i) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_mul, sq, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (hMB i x) (hMB i y) (abs_nonneg _) (hMB0 i)) (abs_nonneg _)
    calc
      |S_sp x / 2 + S_sp y / 2 + ∑ i : Fin k, c i * B i x * B i y|
          ≤ |S_sp x / 2 + S_sp y / 2| + |∑ i : Fin k, c i * B i x * B i y| := abs_add_le _ _
      _ ≤ MS + ∑ i : Fin k, |c i| * (MB i) ^ 2 := add_le_add h1 h2
      _ ≤ E := by dsimp [E]; linarith
  have hle := abs_le.mp harg
  exact ⟨Real.exp_le_exp.mpr hle.1, Real.exp_le_exp.mpr hle.2⟩

end BoltzmannKernelPositivity

-- ============================================================================
-- 1. Normalized Positive Measurable Cone `PosDensity` & Projective Metric `oscLog`
-- ============================================================================

section PosDensityAndOscLog

variable {Ω₀ : Type*} [MeasurableSpace Ω₀]

lemma nonempty_of_isProbabilityMeasure (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀] :
    Nonempty Ω₀ := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 : μ₀ Set.univ = 1 := measure_univ
  have h2 : (Set.univ : Set Ω₀) = ∅ := Set.eq_empty_of_isEmpty Set.univ
  rw [h2, measure_empty] at h1
  exact zero_ne_one h1

/-- The invariant cone slice of strictly positive bounded measurable densities
    normalized by `∫ f ∂μ₀ = 1` and uniformly bracketed by `[m_K / M_K, M_K / m_K]`. -/
structure PosDensity (μ₀ : Measure Ω₀) (m_K M_K : ℝ) where
  toFun : Ω₀ → ℝ
  measurable' : Measurable toFun
  lower' : ∀ x, m_K / M_K ≤ toFun x
  upper' : ∀ x, toFun x ≤ M_K / m_K
  integral_eq_one' : ∫ x, toFun x ∂μ₀ = 1

namespace PosDensity

variable {μ₀ : Measure Ω₀} {m_K M_K : ℝ}

instance : FunLike (PosDensity μ₀ m_K M_K) Ω₀ ℝ where
  coe := PosDensity.toFun
  coe_injective := by
    intro f g h
    cases f; cases g
    congr

@[ext]
theorem ext {f g : PosDensity μ₀ m_K M_K} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

lemma integral_eq_one (f : PosDensity μ₀ m_K M_K) :
    ∫ x, f x ∂μ₀ = 1 :=
  f.integral_eq_one'

lemma pos (f : PosDensity μ₀ m_K M_K) (hm : 0 < m_K) (hM : 0 < M_K) (x : Ω₀) :
    0 < f x :=
  lt_of_lt_of_le (div_pos hm hM) (f.lower' x)

lemma nonneg (f : PosDensity μ₀ m_K M_K) (hm : 0 < m_K) (hM : 0 < M_K) (x : Ω₀) :
    0 ≤ f x :=
  le_of_lt (f.pos hm hM x)

/-- Embed a `PosDensity` as a `BoundedMeasurableObs Ω₀`. -/
def toObs (f : PosDensity μ₀ m_K M_K) (hm : 0 < m_K) (hM : 0 < M_K) :
    BoundedMeasurableObs Ω₀ where
  toFun := f
  measurable' := f.measurable'
  bounded' := ⟨M_K / m_K, fun x => by
    rw [abs_of_pos (f.pos hm hM x)]
    exact f.upper' x⟩

@[simp]
lemma toObs_apply (f : PosDensity μ₀ m_K M_K) (hm : 0 < m_K) (hM : 0 < M_K) (x : Ω₀) :
    (f.toObs hm hM) x = f x :=
  rfl

/-- Constant unit density `1 ∈ PosDensity μ₀ m_K M_K` whenever `0 < m_K ≤ M_K`. -/
def one (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀] {m_K M_K : ℝ}
    (hm : 0 < m_K) (hKM : m_K ≤ M_K) : PosDensity μ₀ m_K M_K where
  toFun := fun _ => 1
  measurable' := measurable_const
  lower' := fun _ => (div_le_one (lt_of_lt_of_le hm hKM)).mpr hKM
  upper' := fun _ => (one_le_div hm).mpr hKM
  integral_eq_one' := by simp

end PosDensity

/-- The Hilbert projective log-oscillation distance between two positive functions:
    `oscLog f g := sSup (range (fun x => log (f x / g x))) - sInf (range (fun x => log (f x / g x)))`. -/
noncomputable def oscLog (f g : Ω₀ → ℝ) : ℝ :=
  sSup (Set.range (fun x => Real.log (f x / g x))) -
    sInf (Set.range (fun x => Real.log (f x / g x)))

omit [MeasurableSpace Ω₀] in
lemma bddAbove_log_ratio {f g : Ω₀ → ℝ} {c_lo c_hi : ℝ} (hlo : 0 < c_lo)
    (hf_hi : ∀ x, f x ≤ c_hi) (hg_lo : ∀ x, c_lo ≤ g x)
    (hf_pos : ∀ x, 0 < f x) :
    BddAbove (Set.range (fun x => Real.log (f x / g x))) := by
  refine ⟨Real.log (c_hi / c_lo), ?_⟩
  rintro _ ⟨x, rfl⟩
  have hgx : 0 < g x := lt_of_lt_of_le hlo (hg_lo x)
  exact Real.log_le_log (div_pos (hf_pos x) hgx)
    (div_le_div₀ (le_trans (le_of_lt (hf_pos x)) (hf_hi x)) (hf_hi x) hlo (hg_lo x))

omit [MeasurableSpace Ω₀] in
lemma bddBelow_log_ratio {f g : Ω₀ → ℝ} {c_lo c_hi : ℝ} (hlo : 0 < c_lo)
    (hf_lo : ∀ x, c_lo ≤ f x) (hg_hi : ∀ x, g x ≤ c_hi)
    (hg_pos : ∀ x, 0 < g x) :
    BddBelow (Set.range (fun x => Real.log (f x / g x))) := by
  by_cases hne : Nonempty Ω₀
  · obtain ⟨x₀⟩ := hne
    have hhi' : 0 < c_hi := lt_of_lt_of_le (hg_pos x₀) (hg_hi x₀)
    refine ⟨Real.log (c_lo / c_hi), ?_⟩
    rintro _ ⟨x, rfl⟩
    exact Real.log_le_log (div_pos hlo hhi')
      (div_le_div₀ (le_trans (le_of_lt hlo) (hf_lo x)) (hf_lo x) (hg_pos x) (hg_hi x))
  · rw [not_nonempty_iff] at hne
    refine ⟨0, ?_⟩
    rintro _ ⟨x, _⟩
    exact (IsEmpty.false x).elim

omit [MeasurableSpace Ω₀] in
lemma oscLog_nonneg [Nonempty Ω₀] {f g : Ω₀ → ℝ} {c_lo c_hi : ℝ} (hlo : 0 < c_lo)
    (hf_lo : ∀ x, c_lo ≤ f x) (hf_hi : ∀ x, f x ≤ c_hi)
    (hg_lo : ∀ x, c_lo ≤ g x) (hg_hi : ∀ x, g x ≤ c_hi) :
    0 ≤ oscLog f g := by
  obtain ⟨x₀⟩ := ‹Nonempty Ω₀›
  have hf_pos : ∀ x, 0 < f x := fun x => lt_of_lt_of_le hlo (hf_lo x)
  have hg_pos : ∀ x, 0 < g x := fun x => lt_of_lt_of_le hlo (hg_lo x)
  have h1 : Real.log (f x₀ / g x₀) ≤ sSup (Set.range (fun x => Real.log (f x / g x))) :=
    le_csSup (bddAbove_log_ratio hlo hf_hi hg_lo hf_pos) ⟨x₀, rfl⟩
  have h2 : sInf (Set.range (fun x => Real.log (f x / g x))) ≤ Real.log (f x₀ / g x₀) :=
    csInf_le (bddBelow_log_ratio hlo hf_lo hg_hi hg_pos) ⟨x₀, rfl⟩
  unfold oscLog
  linarith

omit [MeasurableSpace Ω₀] in
lemma oscLog_scale_invariant [Nonempty Ω₀] {f g : Ω₀ → ℝ} {c_lo c_hi c₁ c₂ : ℝ}
    (hlo : 0 < c_lo) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hf_lo : ∀ x, c_lo ≤ f x) (hf_hi : ∀ x, f x ≤ c_hi)
    (hg_lo : ∀ x, c_lo ≤ g x) (hg_hi : ∀ x, g x ≤ c_hi) :
    oscLog (fun x => c₁ * f x) (fun x => c₂ * g x) = oscLog f g := by
  have hf_pos : ∀ x, 0 < f x := fun x => lt_of_lt_of_le hlo (hf_lo x)
  have hg_pos : ∀ x, 0 < g x := fun x => lt_of_lt_of_le hlo (hg_lo x)
  have hshift : ∀ x, Real.log ((c₁ * f x) / (c₂ * g x)) =
      Real.log (f x / g x) + Real.log (c₁ / c₂) := by
    intro x
    have hmul : (c₁ * f x) / (c₂ * g x) = (f x / g x) * (c₁ / c₂) := by ring
    rw [hmul, Real.log_mul (ne_of_gt (div_pos (hf_pos x) (hg_pos x)))
      (ne_of_gt (div_pos hc₁ hc₂))]
  have hne : (Set.range (fun x => Real.log (f x / g x))).Nonempty :=
    Set.range_nonempty _
  have hab : BddAbove (Set.range (fun x => Real.log (f x / g x))) :=
    bddAbove_log_ratio hlo hf_hi hg_lo hf_pos
  have hbe : BddBelow (Set.range (fun x => Real.log (f x / g x))) :=
    bddBelow_log_ratio hlo hf_lo hg_hi hg_pos
  have hset : Set.range (fun x => Real.log ((c₁ * f x) / (c₂ * g x))) =
      (· + Real.log (c₁ / c₂)) '' Set.range (fun x => Real.log (f x / g x)) := by
    ext r
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨Real.log (f x / g x), ⟨x, rfl⟩, (hshift x).symm⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, hshift x⟩
  have hab_img : BddAbove ((· + Real.log (c₁ / c₂)) '' Set.range (fun x => Real.log (f x / g x))) := by
    rcases hab with ⟨M, hM⟩
    refine ⟨M + Real.log (c₁ / c₂), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    linarith [hM hy]
  have hbe_img : BddBelow ((· + Real.log (c₁ / c₂)) '' Set.range (fun x => Real.log (f x / g x))) := by
    rcases hbe with ⟨m, hm⟩
    refine ⟨m + Real.log (c₁ / c₂), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    linarith [hm hy]
  have hsup : sSup (Set.range (fun x => Real.log ((c₁ * f x) / (c₂ * g x)))) =
      sSup (Set.range (fun x => Real.log (f x / g x))) + Real.log (c₁ / c₂) := by
    rw [hset]
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      linarith [le_csSup hab ⟨x, rfl⟩]
    · have hle : sSup (Set.range (fun x => Real.log (f x / g x))) ≤
          sSup ((· + Real.log (c₁ / c₂)) '' Set.range (fun x => Real.log (f x / g x))) -
            Real.log (c₁ / c₂) := by
        refine csSup_le hne ?_
        rintro _ ⟨x, rfl⟩
        have h1 := le_csSup hab_img ⟨Real.log (f x / g x), ⟨x, rfl⟩, rfl⟩
        dsimp only at h1
        linarith
      linarith
  have hinf : sInf (Set.range (fun x => Real.log ((c₁ * f x) / (c₂ * g x)))) =
      sInf (Set.range (fun x => Real.log (f x / g x))) + Real.log (c₁ / c₂) := by
    rw [hset]
    refine le_antisymm ?_ ?_
    · have hle : sInf ((· + Real.log (c₁ / c₂)) '' Set.range (fun x => Real.log (f x / g x))) -
          Real.log (c₁ / c₂) ≤ sInf (Set.range (fun x => Real.log (f x / g x))) := by
        refine le_csInf hne ?_
        rintro _ ⟨x, rfl⟩
        have h1 := csInf_le hbe_img ⟨Real.log (f x / g x), ⟨x, rfl⟩, rfl⟩
        dsimp only at h1
        linarith
      linarith
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      linarith [csInf_le hbe ⟨x, rfl⟩]
  unfold oscLog
  rw [hsup, hinf]
  ring

/-- For any two normalized densities `f, g : PosDensity μ₀ m_K M_K`, the supremum
    of `log (f / g)` is `≥ 0` and the infimum is `≤ 0`, so pointwise
    `|log (f x) - log (g x)| ≤ oscLog f g`. -/
lemma abs_log_sub_le_oscLog (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K)
    (f g : PosDensity μ₀ m_K M_K) (x : Ω₀) :
    |Real.log (f x) - Real.log (g x)| ≤ oscLog f g := by
  haveI : Nonempty Ω₀ := nonempty_of_isProbabilityMeasure μ₀
  have hM : 0 < M_K := lt_of_lt_of_le hm hKM
  have hlo : 0 < m_K / M_K := div_pos hm hM
  have hab : BddAbove (Set.range (fun y => Real.log (f y / g y))) :=
    bddAbove_log_ratio hlo f.upper' g.lower' (f.pos hm hM)
  have hbe : BddBelow (Set.range (fun y => Real.log (f y / g y))) :=
    bddBelow_log_ratio hlo f.lower' g.upper' (g.pos hm hM)
  set S := sSup (Set.range (fun y => Real.log (f y / g y)))
  set I := sInf (Set.range (fun y => Real.log (f y / g y)))
  have hI_le_zero : I ≤ 0 := by
    by_contra hlt
    push Not at hlt
    have hfg : ∀ y, Real.exp I * g y ≤ f y := by
      intro y
      have h1 : I ≤ Real.log (f y / g y) := csInf_le hbe ⟨y, rfl⟩
      have h2 : Real.exp I ≤ f y / g y := by
        have := Real.exp_le_exp.mpr h1
        rwa [Real.exp_log (div_pos (f.pos hm hM y) (g.pos hm hM y))] at this
      exact (le_div_iff₀ (g.pos hm hM y)).mp h2
    have hint : Real.exp I * ∫ y, g y ∂μ₀ ≤ ∫ y, f y ∂μ₀ := by
      rw [← integral_const_mul]
      exact integral_mono (((g.toObs hm hM).integrable μ₀).const_mul _)
        ((f.toObs hm hM).integrable μ₀) hfg
    rw [f.integral_eq_one, g.integral_eq_one, mul_one] at hint
    have : 1 < Real.exp I := Real.one_lt_exp_iff.mpr hlt
    linarith
  have hzero_le_S : 0 ≤ S := by
    by_contra hlt
    push Not at hlt
    have hfg : ∀ y, f y ≤ Real.exp S * g y := by
      intro y
      have h1 : Real.log (f y / g y) ≤ S := le_csSup hab ⟨y, rfl⟩
      have h2 : f y / g y ≤ Real.exp S := by
        have := Real.exp_le_exp.mpr h1
        rwa [Real.exp_log (div_pos (f.pos hm hM y) (g.pos hm hM y))] at this
      exact (div_le_iff₀ (g.pos hm hM y)).mp h2
    have hint : ∫ y, f y ∂μ₀ ≤ Real.exp S * ∫ y, g y ∂μ₀ := by
      rw [← integral_const_mul]
      exact integral_mono ((f.toObs hm hM).integrable μ₀)
        (((g.toObs hm hM).integrable μ₀).const_mul _) hfg
    rw [f.integral_eq_one, g.integral_eq_one, mul_one] at hint
    have : Real.exp S < 1 := Real.exp_lt_one_iff.mpr hlt
    linarith
  have hx_lo : I ≤ Real.log (f x / g x) := csInf_le hbe ⟨x, rfl⟩
  have hx_hi : Real.log (f x / g x) ≤ S := le_csSup hab ⟨x, rfl⟩
  rw [← Real.log_div (ne_of_gt (f.pos hm hM x)) (ne_of_gt (g.pos hm hM x))]
  unfold oscLog
  rw [abs_le]
  constructor <;> linarith

lemma posDensity_eq_of_oscLog_eq_zero (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K)
    {f g : PosDensity μ₀ m_K M_K} (h0 : oscLog f g = 0) :
    f = g := by
  have hM : 0 < M_K := lt_of_lt_of_le hm hKM
  ext x
  have habs := abs_log_sub_le_oscLog μ₀ hm hKM f g x
  rw [h0] at habs
  have hlog : Real.log (f x) = Real.log (g x) :=
    sub_eq_zero.mp (abs_nonpos_iff.mp habs)
  exact Real.log_injOn_pos (f.pos hm hM x) (g.pos hm hM x) hlog

end PosDensityAndOscLog

-- ============================================================================
-- 2. Normalized Transfer Map & Exact Birkhoff–Hilbert Contraction Theorem
-- ============================================================================

section BirkhoffContraction

variable {Ω₀ : Type*} [MeasurableSpace Ω₀]

/-- Birkhoff contraction factor `θ = (M_K - m_K) / (M_K + m_K) ∈ [0, 1)`. -/
noncomputable def birkhoffFactor (m_K M_K : ℝ) : ℝ :=
  (M_K - m_K) / (M_K + m_K)

lemma birkhoffFactor_nonneg {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K) :
    0 ≤ birkhoffFactor m_K M_K :=
  div_nonneg (sub_nonneg.mpr hKM) (by linarith)

lemma birkhoffFactor_lt_one {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K) :
    birkhoffFactor m_K M_K < 1 := by
  unfold birkhoffFactor
  rw [div_lt_one (by linarith)]
  linarith

/-- Core analytical inequality for Birkhoff's projective contraction:
    for all `0 ≤ θ < 1` and `x ≥ 0`,
    `((1 + θ) * exp x + (1 - θ)) / ((1 + θ) + (1 - θ) * exp x) ≤ exp (θ * x)`.
    Proved directly from `Real.add_one_le_exp` and monotonicity via `deriv`. -/
lemma birkhoff_exp_ineq {θ x : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hx : 0 ≤ x) :
    ((1 + θ) * Real.exp x + (1 - θ)) / ((1 + θ) + (1 - θ) * Real.exp x) ≤
      Real.exp (θ * x) := by
  let F : ℝ → ℝ := fun t =>
    (1 + θ) * Real.exp (θ * t) + (1 - θ) * Real.exp ((1 + θ) * t) -
      (1 + θ) * Real.exp t - (1 - θ)
  have hF_deriv : ∀ t : ℝ, HasDerivAt F
      ((1 + θ) * Real.exp t * (θ * Real.exp (-(1 - θ) * t) + (1 - θ) * Real.exp (θ * t) - 1)) t := by
    intro t
    have h1 : HasDerivAt (fun s => (1 + θ) * Real.exp (θ * s))
        ((1 + θ) * (Real.exp (θ * t) * θ)) t := by
      have ha : HasDerivAt (fun s => θ * s) θ t := by
        simpa using (hasDerivAt_id t).const_mul θ
      exact (ha.exp).const_mul (1 + θ)
    have h2 : HasDerivAt (fun s => (1 - θ) * Real.exp ((1 + θ) * s))
        ((1 - θ) * (Real.exp ((1 + θ) * t) * (1 + θ))) t := by
      have ha : HasDerivAt (fun s => (1 + θ) * s) (1 + θ) t := by
        simpa using (hasDerivAt_id t).const_mul (1 + θ)
      exact (ha.exp).const_mul (1 - θ)
    have h3 : HasDerivAt (fun s => (1 + θ) * Real.exp s) ((1 + θ) * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul (1 + θ)
    have h4 : HasDerivAt (fun _ : ℝ => (1 - θ)) 0 t := hasDerivAt_const t (1 - θ)
    have hsum := ((h1.add h2).sub h3).sub h4
    have hderiv_eq :
        (1 + θ) * (Real.exp (θ * t) * θ) + (1 - θ) * (Real.exp ((1 + θ) * t) * (1 + θ)) -
          (1 + θ) * Real.exp t - 0 =
        (1 + θ) * Real.exp t *
          (θ * Real.exp (-(1 - θ) * t) + (1 - θ) * Real.exp (θ * t) - 1) := by
      have he1 : Real.exp (θ * t) = Real.exp t * Real.exp (-(1 - θ) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp ((1 + θ) * t) = Real.exp t * Real.exp (θ * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he2]
      nth_rw 1 [he1]
      ring
    rw [← hderiv_eq]
    exact hsum
  have hF_mono : Monotone F := by
    refine monotone_of_deriv_nonneg (fun t => (hF_deriv t).differentiableAt) fun t => ?_
    rw [(hF_deriv t).deriv]
    have hterm1 : 1 + (-(1 - θ) * t) ≤ Real.exp (-(1 - θ) * t) := by
      linarith [Real.add_one_le_exp (-(1 - θ) * t)]
    have hterm2 : 1 + θ * t ≤ Real.exp (θ * t) := by
      linarith [Real.add_one_le_exp (θ * t)]
    have hbracket : 0 ≤ θ * Real.exp (-(1 - θ) * t) + (1 - θ) * Real.exp (θ * t) - 1 := by
      have ha := mul_le_mul_of_nonneg_left hterm1 hθ0
      have hb := mul_le_mul_of_nonneg_left hterm2 (by linarith : 0 ≤ 1 - θ)
      nlinarith
    exact mul_nonneg (mul_nonneg (by linarith) (le_of_lt (Real.exp_pos t))) hbracket
  have hFx : 0 ≤ F x := by
    have h0 : F 0 = 0 := by simp [F]
    rw [← h0]
    exact hF_mono hx
  have hden : 0 < (1 + θ) + (1 - θ) * Real.exp x := by
    have := Real.exp_pos x
    nlinarith
  rw [div_le_iff₀ hden]
  have heq : Real.exp (θ * x) * ((1 + θ) + (1 - θ) * Real.exp x) -
      ((1 + θ) * Real.exp x + (1 - θ)) = F x := by
    dsimp [F]
    have hexp : Real.exp (θ * x) * Real.exp x = Real.exp ((1 + θ) * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    nlinarith
  linarith

/-- Exact algebraic Birkhoff ratio contraction:
    for `0 < m_K ≤ M_K`, `0 < a ≤ b`, `0 ≤ R, S`, `0 < R + S`,
    letting `A' = (a * M_K * S + b * m_K * R) / (M_K * S + m_K * R)` and
    `B' = (a * m_K * S + b * M_K * R) / (m_K * S + M_K * R)`,
    `log (B' / A') ≤ ((M_K - m_K) / (M_K + m_K)) * log (b / a)`. -/
lemma birkhoff_ratio_bound {m_K M_K a b R S : ℝ}
    (hm : 0 < m_K) (hKM : m_K ≤ M_K) (ha : 0 < a) (hab : a ≤ b)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hRS : 0 < R + S) :
    Real.log (((a * m_K * S + b * M_K * R) / (m_K * S + M_K * R)) /
        ((a * M_K * S + b * m_K * R) / (M_K * S + m_K * R))) ≤
      birkhoffFactor m_K M_K * Real.log (b / a) := by
  have hM : 0 < M_K := lt_of_lt_of_le hm hKM
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hθ0 : 0 ≤ birkhoffFactor m_K M_K := birkhoffFactor_nonneg hm hKM
  have hθ1 : birkhoffFactor m_K M_K < 1 := birkhoffFactor_lt_one hm hKM
  have hlog_ba_nn : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).mpr hab)
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · have hSpos : 0 < S := by linarith
    have h1 : (a * m_K * S + b * M_K * 0) / (m_K * S + M_K * 0) = a := by
      field_simp [ne_of_gt hm, ne_of_gt hSpos]; ring
    have h2 : (a * M_K * S + b * m_K * 0) / (M_K * S + m_K * 0) = a := by
      field_simp [ne_of_gt hM, ne_of_gt hSpos]; ring
    rw [h1, h2, div_self (ne_of_gt ha), Real.log_one]
    exact mul_nonneg hθ0 hlog_ba_nn
  rcases eq_or_lt_of_le hS with rfl | hSpos
  · have h1 : (a * m_K * 0 + b * M_K * R) / (m_K * 0 + M_K * R) = b := by
      field_simp [ne_of_gt hM, ne_of_gt hRpos]; ring
    have h2 : (a * M_K * 0 + b * m_K * R) / (M_K * 0 + m_K * R) = b := by
      field_simp [ne_of_gt hm, ne_of_gt hRpos]; ring
    rw [h1, h2, div_self (ne_of_gt hb), Real.log_one]
    exact mul_nonneg hθ0 hlog_ba_nn
  -- Main case: R > 0 and S > 0
  set lam : ℝ := M_K / m_K
  set u : ℝ := b / a
  set w : ℝ := Real.sqrt u
  set t : ℝ := R / S
  have hlam : 1 ≤ lam := (one_le_div hm).mpr hKM
  have hu : 1 ≤ u := (one_le_div ha).mpr hab
  have hw1 : 1 ≤ w := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hu
  have hwpos : 0 < w := by linarith
  have hw2 : w ^ 2 = u := Real.sq_sqrt (by linarith)
  have htpos : 0 < t := div_pos hRpos hSpos
  have hden1 : 0 < m_K * S + M_K * R := by positivity
  have hden2 : 0 < M_K * S + m_K * R := by positivity
  have hnum1 : 0 < a * m_K * S + b * M_K * R := by positivity
  have hnum2 : 0 < a * M_K * S + b * m_K * R := by positivity
  have hratio_eq :
      ((a * m_K * S + b * M_K * R) / (m_K * S + M_K * R)) /
        ((a * M_K * S + b * m_K * R) / (M_K * S + m_K * R)) =
      ((1 + w ^ 2 * lam * t) * (lam + t)) / ((lam + w ^ 2 * t) * (1 + lam * t)) := by
    rw [hw2]
    dsimp [lam, u, t]
    field_simp [ne_of_gt hm, ne_of_gt ha, ne_of_gt hSpos, ne_of_gt hden1, ne_of_gt hden2]
  have hstep1 :
      ((1 + w ^ 2 * lam * t) * (lam + t)) / ((lam + w ^ 2 * t) * (1 + lam * t)) ≤
        ((lam * w + 1) / (lam + w)) ^ 2 := by
    have hd1 : 0 < (lam + w ^ 2 * t) * (1 + lam * t) := by positivity
    have hd2 : 0 < (lam + w) ^ 2 := by positivity
    rw [div_pow, div_le_div_iff₀ hd1 hd2]
    have hident :
        (lam * w + 1) ^ 2 * ((lam + w ^ 2 * t) * (1 + lam * t)) -
          (1 + w ^ 2 * lam * t) * (lam + t) * (lam + w) ^ 2 =
        lam * (lam ^ 2 - 1) * (w ^ 2 - 1) * (w * t - 1) ^ 2 := by ring
    have hnonneg : 0 ≤ lam * (lam ^ 2 - 1) * (w ^ 2 - 1) * (w * t - 1) ^ 2 := by
      have hlam2 : 0 ≤ lam ^ 2 - 1 := by nlinarith
      have hw2_1 : 0 ≤ w ^ 2 - 1 := by nlinarith
      positivity
    linarith
  have hstep2 : (lam * w + 1) / (lam + w) ≤ Real.exp (birkhoffFactor m_K M_K * Real.log w) := by
    set θ := birkhoffFactor m_K M_K
    have hx : 0 ≤ Real.log w := Real.log_nonneg hw1
    have hrew : (lam * w + 1) / (lam + w) =
        ((1 + θ) * Real.exp (Real.log w) + (1 - θ)) /
          ((1 + θ) + (1 - θ) * Real.exp (Real.log w)) := by
      rw [Real.exp_log hwpos]
      have hden_l : 0 < lam + w := by positivity
      have hden_r : 0 < (1 + θ) + (1 - θ) * w := by nlinarith
      rw [div_eq_div_iff (ne_of_gt hden_l) (ne_of_gt hden_r)]
      dsimp [lam, θ, birkhoffFactor]
      have hmp : M_K + m_K ≠ 0 := by linarith
      field_simp [ne_of_gt hm, hmp]
      ring
    rw [hrew]
    exact birkhoff_exp_ineq hθ0 hθ1 hx
  have hstep3 :
      ((a * m_K * S + b * M_K * R) / (m_K * S + M_K * R)) /
        ((a * M_K * S + b * m_K * R) / (M_K * S + m_K * R)) ≤
      Real.exp (birkhoffFactor m_K M_K * Real.log u) := by
    rw [hratio_eq]
    have hsq : ((lam * w + 1) / (lam + w)) ^ 2 ≤
        (Real.exp (birkhoffFactor m_K M_K * Real.log w)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hstep2 2
    have hexp_sq : (Real.exp (birkhoffFactor m_K M_K * Real.log w)) ^ 2 =
        Real.exp (birkhoffFactor m_K M_K * Real.log u) := by
      rw [sq, ← Real.exp_add, ← hw2, Real.log_pow]
      congr 1
      push_cast
      ring
    exact hstep1.trans (hsq.trans_eq hexp_sq)
  have hpos_lhs :
      0 < ((a * m_K * S + b * M_K * R) / (m_K * S + M_K * R)) /
        ((a * M_K * S + b * m_K * R) / (M_K * S + m_K * R)) := by positivity
  calc
    Real.log (((a * m_K * S + b * M_K * R) / (m_K * S + M_K * R)) /
        ((a * M_K * S + b * m_K * R) / (M_K * S + m_K * R)))
        ≤ Real.log (Real.exp (birkhoffFactor m_K M_K * Real.log u)) :=
          Real.log_le_log hpos_lhs hstep3
    _ = birkhoffFactor m_K M_K * Real.log (b / a) := Real.log_exp _

/-- Pointwise bounds on `wilsonTransferOp μ₀ K f` for a normalized positive density `f`. -/
lemma wilsonTransferOp_posDensity_bounds (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K)
    (hK_lo : ∀ x y, m_K ≤ K x y) (hK_hi : ∀ x y, K x y ≤ M_K)
    (f : PosDensity μ₀ m_K M_K) (x : Ω₀) :
    m_K ≤ (wilsonTransferOp μ₀ K (f.toObs hm (lt_of_lt_of_le hm hKM))) x ∧
      (wilsonTransferOp μ₀ K (f.toObs hm (lt_of_lt_of_le hm hKM))) x ≤ M_K := by
  have hM : 0 < M_K := lt_of_lt_of_le hm hKM
  have hf_int : Integrable (fun y => f y) μ₀ := (f.toObs hm hM).integrable μ₀
  have hKf_int : Integrable (fun y => K x y * f y) μ₀ :=
    kernel_mul_obs_integrable μ₀ K (f.toObs hm hM) x
  constructor
  · calc
      m_K = m_K * ∫ y, f y ∂μ₀ := by rw [f.integral_eq_one, mul_one]
      _ = ∫ y, m_K * f y ∂μ₀ := (integral_const_mul m_K _).symm
      _ ≤ ∫ y, K x y * f y ∂μ₀ :=
          integral_mono (hf_int.const_mul m_K) hKf_int fun y =>
            mul_le_mul_of_nonneg_right (hK_lo x y) (f.nonneg hm hM y)
  · calc
      ∫ y, K x y * f y ∂μ₀
          ≤ ∫ y, M_K * f y ∂μ₀ :=
            integral_mono hKf_int (hf_int.const_mul M_K) fun y =>
              mul_le_mul_of_nonneg_right (hK_hi x y) (f.nonneg hm hM y)
      _ = M_K * ∫ y, f y ∂μ₀ := integral_const_mul M_K _
      _ = M_K := by rw [f.integral_eq_one, mul_one]

/-- Normalization factor `Z(f) := ∫ x, (T f) x ∂μ₀` of the transfer operator on `PosDensity`. -/
noncomputable def transferNorm (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K)
    (f : PosDensity μ₀ m_K M_K) : ℝ :=
  ∫ x, (wilsonTransferOp μ₀ K (f.toObs hm (lt_of_lt_of_le hm hKM))) x ∂μ₀

lemma transferNorm_bounds (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K)
    (hK_lo : ∀ x y, m_K ≤ K x y) (hK_hi : ∀ x y, K x y ≤ M_K)
    (f : PosDensity μ₀ m_K M_K) :
    m_K ≤ transferNorm μ₀ K hm hKM f ∧ transferNorm μ₀ K hm hKM f ≤ M_K := by
  have hM : 0 < M_K := lt_of_lt_of_le hm hKM
  have hTf_int := (wilsonTransferOp μ₀ K (f.toObs hm hM)).integrable μ₀
  constructor
  · calc
      m_K = ∫ _x, m_K ∂μ₀ := by simp
      _ ≤ transferNorm μ₀ K hm hKM f :=
          integral_mono (integrable_const m_K) hTf_int fun x =>
            (wilsonTransferOp_posDensity_bounds μ₀ K hm hKM hK_lo hK_hi f x).1
  · calc
      transferNorm μ₀ K hm hKM f
          ≤ ∫ _x, M_K ∂μ₀ :=
            integral_mono hTf_int (integrable_const M_K) fun x =>
              (wilsonTransferOp_posDensity_bounds μ₀ K hm hKM hK_lo hK_hi f x).2
      _ = M_K := by simp

/-- Normalized projective transfer map `Φ(f)(x) := (T f)(x) / ∫ (T f) ∂μ₀`
    mapping `PosDensity μ₀ m_K M_K` into itself. -/
noncomputable def normalizedTransferMap (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K)
    (hK_lo : ∀ x y, m_K ≤ K x y) (hK_hi : ∀ x y, K x y ≤ M_K)
    (f : PosDensity μ₀ m_K M_K) : PosDensity μ₀ m_K M_K where
  toFun := fun x =>
    (wilsonTransferOp μ₀ K (f.toObs hm (lt_of_lt_of_le hm hKM))) x /
      transferNorm μ₀ K hm hKM f
  measurable' :=
    (wilsonTransferOp μ₀ K (f.toObs hm (lt_of_lt_of_le hm hKM))).measurable'.div_const _
  lower' := fun x => by
    have hTf := wilsonTransferOp_posDensity_bounds μ₀ K hm hKM hK_lo hK_hi f x
    have hZ := transferNorm_bounds μ₀ K hm hKM hK_lo hK_hi f
    exact div_le_div₀ (le_trans (le_of_lt hm) hTf.1) hTf.1 (lt_of_lt_of_le hm hZ.1) hZ.2
  upper' := fun x => by
    have hTf := wilsonTransferOp_posDensity_bounds μ₀ K hm hKM hK_lo hK_hi f x
    have hZ := transferNorm_bounds μ₀ K hm hKM hK_lo hK_hi f
    exact div_le_div₀ (le_trans (le_of_lt hm) hKM) hTf.2 hm hZ.1
  integral_eq_one' := by
    have hZ := transferNorm_bounds μ₀ K hm hKM hK_lo hK_hi f
    have hZpos : 0 < transferNorm μ₀ K hm hKM f := lt_of_lt_of_le hm hZ.1
    rw [integral_div]
    exact div_self (ne_of_gt hZpos)

/-- **Exact Birkhoff–Hilbert Projective Contraction Theorem (`birkhoff_hilbert_contraction`):**
    For any strictly positive bounded measurable kernel `0 < m_K ≤ K x y ≤ M_K`
    on a probability space `(Ω₀, μ₀)`, the normalized transfer map `Φ` contracts
    the Hilbert projective log-oscillation `oscLog` by the exact factor
    `θ = (M_K - m_K) / (M_K + m_K) < 1`:
      `oscLog (Φ f) (Φ g) ≤ ((M_K - m_K) / (M_K + m_K)) * oscLog f g`. -/
theorem birkhoff_hilbert_contraction (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K)
    (hK_lo : ∀ x y, m_K ≤ K x y) (hK_hi : ∀ x y, K x y ≤ M_K)
    (f g : PosDensity μ₀ m_K M_K) :
    oscLog (normalizedTransferMap μ₀ K hm hKM hK_lo hK_hi f)
        (normalizedTransferMap μ₀ K hm hKM hK_lo hK_hi g) ≤
      birkhoffFactor m_K M_K * oscLog f g := by
  haveI : Nonempty Ω₀ := nonempty_of_isProbabilityMeasure μ₀
  have hM : 0 < M_K := lt_of_lt_of_le hm hKM
  have hlo : 0 < m_K / M_K := div_pos hm hM
  set Tf := wilsonTransferOp μ₀ K (f.toObs hm hM)
  set Tg := wilsonTransferOp μ₀ K (g.toObs hm hM)
  set Zf := transferNorm μ₀ K hm hKM f
  set Zg := transferNorm μ₀ K hm hKM g
  have hZf_pos : 0 < Zf := lt_of_lt_of_le hm (transferNorm_bounds μ₀ K hm hKM hK_lo hK_hi f).1
  have hZg_pos : 0 < Zg := lt_of_lt_of_le hm (transferNorm_bounds μ₀ K hm hKM hK_lo hK_hi g).1
  -- By scale invariance, oscLog (Φ f) (Φ g) = oscLog Tf Tg
  have hscale :
      oscLog (normalizedTransferMap μ₀ K hm hKM hK_lo hK_hi f)
        (normalizedTransferMap μ₀ K hm hKM hK_lo hK_hi g) =
      oscLog Tf Tg := by
    have hf_eq : (normalizedTransferMap μ₀ K hm hKM hK_lo hK_hi f : Ω₀ → ℝ) =
        fun x => Zf⁻¹ * Tf x := by
      ext x; exact div_eq_inv_mul (Tf x) Zf
    have hg_eq : (normalizedTransferMap μ₀ K hm hKM hK_lo hK_hi g : Ω₀ → ℝ) =
        fun x => Zg⁻¹ * Tg x := by
      ext x; exact div_eq_inv_mul (Tg x) Zg
    rw [hf_eq, hg_eq]
    exact oscLog_scale_invariant hm (inv_pos.mpr hZf_pos) (inv_pos.mpr hZg_pos)
      (fun x => (wilsonTransferOp_posDensity_bounds μ₀ K hm hKM hK_lo hK_hi f x).1)
      (fun x => (wilsonTransferOp_posDensity_bounds μ₀ K hm hKM hK_lo hK_hi f x).2)
      (fun x => (wilsonTransferOp_posDensity_bounds μ₀ K hm hKM hK_lo hK_hi g x).1)
      (fun x => (wilsonTransferOp_posDensity_bounds μ₀ K hm hKM hK_lo hK_hi g x).2)
  rw [hscale]
  -- Extract tight log-ratio bounds a ≤ f y / g y ≤ b
  have hab : BddAbove (Set.range (fun y => Real.log (f y / g y))) :=
    bddAbove_log_ratio hlo f.upper' g.lower' (f.pos hm hM)
  have hbe : BddBelow (Set.range (fun y => Real.log (f y / g y))) :=
    bddBelow_log_ratio hlo f.lower' g.upper' (g.pos hm hM)
  set logHi := sSup (Set.range (fun y => Real.log (f y / g y)))
  set logLo := sInf (Set.range (fun y => Real.log (f y / g y)))
  set a := Real.exp logLo
  set b := Real.exp logHi
  have ha_pos : 0 < a := Real.exp_pos logLo
  have hlog_le : logLo ≤ logHi := by
    obtain ⟨x₀⟩ := ‹Nonempty Ω₀›
    exact (csInf_le hbe ⟨x₀, rfl⟩).trans (le_csSup hab ⟨x₀, rfl⟩)
  have hab_le : a ≤ b := Real.exp_le_exp.mpr hlog_le
  have hosc_fg : oscLog f g = Real.log (b / a) := by
    unfold oscLog
    rw [Real.log_div (ne_of_gt (Real.exp_pos logHi)) (ne_of_gt ha_pos),
      Real.log_exp, Real.log_exp]
  rw [hosc_fg]
  rcases eq_or_lt_of_le hab_le with hab_eq | hab_lt
  · -- Constant ratio case: f = a • g, so Tf = a • Tg and oscLog Tf Tg = 0
    have hfg_eq : ∀ y, f y = a * g y := by
      intro y
      have h1 : a ≤ f y / g y := by
        have := Real.exp_le_exp.mpr (csInf_le hbe ⟨y, rfl⟩)
        rwa [Real.exp_log (div_pos (f.pos hm hM y) (g.pos hm hM y))] at this
      have h2 : f y / g y ≤ a := by
        rw [hab_eq]
        have := Real.exp_le_exp.mpr (le_csSup hab ⟨y, rfl⟩)
        rwa [Real.exp_log (div_pos (f.pos hm hM y) (g.pos hm hM y))] at this
      have hdiv : f y / g y = a := le_antisymm h2 h1
      exact (div_eq_iff (ne_of_gt (g.pos hm hM y))).mp hdiv
    have hTfg : ∀ x, Tf x / Tg x = a := by
      intro x
      have hTf_eq : Tf x = a * Tg x := by
        change (∫ y, K x y * f y ∂μ₀) = a * ∫ y, K x y * g y ∂μ₀
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [hfg_eq y]; ring
      rw [hTf_eq]
      have hTg_pos : 0 < Tg x :=
        lt_of_lt_of_le hm (wilsonTransferOp_posDensity_bounds μ₀ K hm hKM hK_lo hK_hi g x).1
      exact mul_div_cancel_right₀ a (ne_of_gt hTg_pos)
    have hconst : (fun x => Real.log (Tf x / Tg x)) = fun _ => Real.log a := by
      ext x; rw [hTfg x]
    unfold oscLog
    rw [hconst, Set.range_const, csSup_singleton, csInf_singleton, sub_self,
      hab_eq, div_self (ne_of_gt (Real.exp_pos logHi)), Real.log_one, mul_zero]
  · -- Strict case: a < b
    let rObs : BoundedMeasurableObs Ω₀ := f.toObs hm hM - a • g.toObs hm hM
    let sObs : BoundedMeasurableObs Ω₀ := b • g.toObs hm hM - f.toObs hm hM
    have hr_nn : ∀ y, 0 ≤ rObs y := by
      intro y
      change 0 ≤ f y - a * g y
      have h1 : a ≤ f y / g y := by
        have := Real.exp_le_exp.mpr (csInf_le hbe ⟨y, rfl⟩)
        rwa [Real.exp_log (div_pos (f.pos hm hM y) (g.pos hm hM y))] at this
      linarith [(le_div_iff₀ (g.pos hm hM y)).mp h1]
    have hs_nn : ∀ y, 0 ≤ sObs y := by
      intro y
      change 0 ≤ b * g y - f y
      have h2 : f y / g y ≤ b := by
        have := Real.exp_le_exp.mpr (le_csSup hab ⟨y, rfl⟩)
        rwa [Real.exp_log (div_pos (f.pos hm hM y) (g.pos hm hM y))] at this
      linarith [(div_le_iff₀ (g.pos hm hM y)).mp h2]
    set R : ℝ := ∫ y, rObs y ∂μ₀
    set S : ℝ := ∫ y, sObs y ∂μ₀
    have hR_nn : 0 ≤ R := integral_nonneg hr_nn
    have hS_nn : 0 ≤ S := integral_nonneg hs_nn
    have hRS_eq : R + S = b - a := by
      dsimp [R, S]
      rw [← integral_add (rObs.integrable μ₀) (sObs.integrable μ₀)]
      have hfun : (fun y => rObs y + sObs y) = fun y => (b - a) * g y := by
        ext y
        change (f y - a * g y) + (b * g y - f y) = (b - a) * g y
        ring
      rw [hfun, integral_const_mul, g.integral_eq_one, mul_one]
    have hRS_pos : 0 < R + S := by linarith
    set A' : ℝ := (a * M_K * S + b * m_K * R) / (M_K * S + m_K * R)
    set B' : ℝ := (a * m_K * S + b * M_K * R) / (m_K * S + M_K * R)
    have hdenA : 0 < M_K * S + m_K * R := by
      have : m_K * (R + S) ≤ M_K * S + m_K * R := by nlinarith
      linarith [mul_pos hm hRS_pos]
    have hdenB : 0 < m_K * S + M_K * R := by
      have : m_K * (R + S) ≤ m_K * S + M_K * R := by nlinarith
      linarith [mul_pos hm hRS_pos]
    have hA'_pos : 0 < A' := by
      have hnum : 0 < a * M_K * S + b * m_K * R := by
        have hba : 0 ≤ (b - a) * (m_K * R) := by positivity
        have : a * (M_K * S + m_K * R) ≤ a * M_K * S + b * m_K * R := by linarith
        linarith [mul_pos ha_pos hdenA]
      exact div_pos hnum hdenA
    have hB'_pos : 0 < B' := by
      have hnum : 0 < a * m_K * S + b * M_K * R := by
        have hba : 0 ≤ (b - a) * (M_K * R) := by positivity
        have : a * (m_K * S + M_K * R) ≤ a * m_K * S + b * M_K * R := by linarith
        linarith [mul_pos ha_pos hdenB]
      exact div_pos hnum hdenB
    -- Pointwise sandwich: A' ≤ Tf x / Tg x ≤ B' for every x : Ω₀
    have hsand : ∀ x, A' ≤ Tf x / Tg x ∧ Tf x / Tg x ≤ B' := by
      intro x
      set α : ℝ := (wilsonTransferOp μ₀ K rObs) x
      set β : ℝ := (wilsonTransferOp μ₀ K sObs) x
      have hα_lo : m_K * R ≤ α := by
        calc
          m_K * R = ∫ y, m_K * rObs y ∂μ₀ := (integral_const_mul m_K _).symm
          _ ≤ ∫ y, K x y * rObs y ∂μ₀ :=
              integral_mono ((rObs.integrable μ₀).const_mul m_K)
                (kernel_mul_obs_integrable μ₀ K rObs x) fun y =>
                  mul_le_mul_of_nonneg_right (hK_lo x y) (hr_nn y)
      have hα_hi : α ≤ M_K * R := by
        calc
          ∫ y, K x y * rObs y ∂μ₀
              ≤ ∫ y, M_K * rObs y ∂μ₀ :=
                integral_mono (kernel_mul_obs_integrable μ₀ K rObs x)
                  ((rObs.integrable μ₀).const_mul M_K) fun y =>
                    mul_le_mul_of_nonneg_right (hK_hi x y) (hr_nn y)
          _ = M_K * R := integral_const_mul M_K _
      have hβ_lo : m_K * S ≤ β := by
        calc
          m_K * S = ∫ y, m_K * sObs y ∂μ₀ := (integral_const_mul m_K _).symm
          _ ≤ ∫ y, K x y * sObs y ∂μ₀ :=
              integral_mono ((sObs.integrable μ₀).const_mul m_K)
                (kernel_mul_obs_integrable μ₀ K sObs x) fun y =>
                  mul_le_mul_of_nonneg_right (hK_lo x y) (hs_nn y)
      have hβ_hi : β ≤ M_K * S := by
        calc
          ∫ y, K x y * sObs y ∂μ₀
              ≤ ∫ y, M_K * sObs y ∂μ₀ :=
                integral_mono (kernel_mul_obs_integrable μ₀ K sObs x)
                  ((sObs.integrable μ₀).const_mul M_K) fun y =>
                    mul_le_mul_of_nonneg_right (hK_hi x y) (hs_nn y)
          _ = M_K * S := integral_const_mul M_K _
      have hαβ_eq : α + β = (b - a) * Tg x := by
        dsimp [α, β, Tg]
        rw [← integral_add (kernel_mul_obs_integrable μ₀ K rObs x)
            (kernel_mul_obs_integrable μ₀ K sObs x), ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        change K x y * (f y - a * g y) + K x y * (b * g y - f y) = (b - a) * (K x y * g y)
        ring
      have hTf_eq : a * β + b * α = (b - a) * Tf x := by
        dsimp [α, β, Tf]
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add ((kernel_mul_obs_integrable μ₀ K sObs x).const_mul a)
            ((kernel_mul_obs_integrable μ₀ K rObs x).const_mul b), ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        change a * (K x y * (b * g y - f y)) + b * (K x y * (f y - a * g y)) =
          (b - a) * (K x y * f y)
        ring
      have hTg_pos : 0 < Tg x :=
        lt_of_lt_of_le hm (wilsonTransferOp_posDensity_bounds μ₀ K hm hKM hK_lo hK_hi g x).1
      have hαβ_pos : 0 < α + β := by rw [hαβ_eq]; exact mul_pos (by linarith) hTg_pos
      have hratio : Tf x / Tg x = (a * β + b * α) / (α + β) := by
        rw [div_eq_div_iff (ne_of_gt hTg_pos) (ne_of_gt hαβ_pos)]
        have hba : b - a ≠ 0 := by linarith
        apply mul_left_cancel₀ hba
        calc
          (b - a) * (Tf x * (α + β)) = ((b - a) * Tf x) * (α + β) := by ring
          _ = (a * β + b * α) * ((b - a) * Tg x) := by rw [← hTf_eq, hαβ_eq]
          _ = (b - a) * ((a * β + b * α) * Tg x) := by ring
      rw [hratio]
      constructor
      · rw [div_le_div_iff₀ hdenA hαβ_pos]
        have hdiff : (a * β + b * α) * (M_K * S + m_K * R) -
            (a * M_K * S + b * m_K * R) * (α + β) =
            (b - a) * (α * (M_K * S) - β * (m_K * R)) := by ring
        have hprod : β * (m_K * R) ≤ α * (M_K * S) :=
          mul_le_mul hβ_hi hα_lo (mul_nonneg (le_of_lt hm) hR_nn)
            (mul_nonneg (le_of_lt hM) hS_nn) |> fun h => by linarith
        nlinarith
      · rw [div_le_div_iff₀ hαβ_pos hdenB]
        have hdiff : (a * m_K * S + b * M_K * R) * (α + β) -
            (a * β + b * α) * (m_K * S + M_K * R) =
            (b - a) * (β * (M_K * R) - α * (m_K * S)) := by ring
        have hprod : α * (m_K * S) ≤ β * (M_K * R) :=
          mul_le_mul hα_hi hβ_lo (mul_nonneg (le_of_lt hm) hS_nn)
            (mul_nonneg (le_of_lt hM) hR_nn) |> fun h => by linarith
        nlinarith
    have hsup_le : sSup (Set.range (fun x => Real.log (Tf x / Tg x))) ≤ Real.log B' := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      have hTf_pos : 0 < Tf x :=
        lt_of_lt_of_le hm (wilsonTransferOp_posDensity_bounds μ₀ K hm hKM hK_lo hK_hi f x).1
      have hTg_pos : 0 < Tg x :=
        lt_of_lt_of_le hm (wilsonTransferOp_posDensity_bounds μ₀ K hm hKM hK_lo hK_hi g x).1
      exact Real.log_le_log (div_pos hTf_pos hTg_pos) (hsand x).2
    have hle_inf : Real.log A' ≤ sInf (Set.range (fun x => Real.log (Tf x / Tg x))) := by
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      exact Real.log_le_log hA'_pos (hsand x).1
    have hosc_le : oscLog Tf Tg ≤ Real.log (B' / A') := by
      unfold oscLog
      rw [Real.log_div (ne_of_gt hB'_pos) (ne_of_gt hA'_pos)]
      linarith
    exact hosc_le.trans (birkhoff_ratio_bound hm hKM ha_pos hab_le hR_nn hS_nn hRS_pos)

end BirkhoffContraction

-- ============================================================================
-- 3. Constructive Perron–Frobenius Vacuum Existence & Uniqueness
-- ============================================================================

section PerronFrobeniusExistence

variable {Ω₀ : Type*} [MeasurableSpace Ω₀]

/-- **Constructive Perron–Frobenius Vacuum Existence Theorem (`perron_frobenius_vacuum_exists`):**
    For any probability space `(Ω₀, μ₀)` and any strictly positive bounded measurable
    kernel `0 < m_K ≤ K x y ≤ M_K`, iterating the normalized transfer map `Φ^[n] 1`
    constructs a strictly positive bounded measurable vacuum eigenfunction
    `ω₀ : PosDensity μ₀ m_K M_K` (`m_K / M_K ≤ ω₀ x ≤ M_K / m_K`, `∫ ω₀ ∂μ₀ = 1`)
    and a strictly positive top eigenvalue `λ₀ ∈ [m_K, M_K]` satisfying the exact
    pointwise eigenfunction equation
      `∀ x, (wilsonTransferOp μ₀ K (ω₀.toObs hm hM)) x = λ₀ * ω₀ x`. -/
theorem perron_frobenius_vacuum_exists (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K)
    (hK_lo : ∀ x y, m_K ≤ K x y) (hK_hi : ∀ x y, K x y ≤ M_K) :
    ∃ (ω₀ : PosDensity μ₀ m_K M_K) (lam₀ : ℝ),
      m_K ≤ lam₀ ∧ lam₀ ≤ M_K ∧
      ∀ x : Ω₀,
        (wilsonTransferOp μ₀ K (ω₀.toObs hm (lt_of_lt_of_le hm hKM))) x = lam₀ * ω₀ x := by
  haveI : Nonempty Ω₀ := nonempty_of_isProbabilityMeasure μ₀
  have hM : 0 < M_K := lt_of_lt_of_le hm hKM
  have hlo : 0 < m_K / M_K := div_pos hm hM
  let Φ : PosDensity μ₀ m_K M_K → PosDensity μ₀ m_K M_K :=
    normalizedTransferMap μ₀ K hm hKM hK_lo hK_hi
  let seq : ℕ → PosDensity μ₀ m_K M_K := fun n => (Φ^[n]) (PosDensity.one μ₀ hm hKM)
  set θ : ℝ := birkhoffFactor m_K M_K
  have hθ0 : 0 ≤ θ := birkhoffFactor_nonneg hm hKM
  have hθ1 : θ < 1 := birkhoffFactor_lt_one hm hKM
  set C : ℝ := oscLog (seq 1) (seq 0)
  have hC0 : 0 ≤ C := oscLog_nonneg hlo (seq 1).lower' (seq 1).upper' (seq 0).lower' (seq 0).upper'
  -- Step 1: Geometric decay of oscLog (seq (n + 1)) (seq n)
  have hstep : ∀ n : ℕ, oscLog (seq (n + 1)) (seq n) ≤ θ ^ n * C := by
    intro n
    induction n with
    | zero => simp [C]
    | succ k ih =>
      have h1 : seq (k + 2) = Φ (seq (k + 1)) := Function.iterate_succ_apply' Φ (k + 1) _
      have h2 : seq (k + 1) = Φ (seq k) := Function.iterate_succ_apply' Φ k _
      calc
        oscLog (seq (k + 2)) (seq (k + 1))
            = oscLog (Φ (seq (k + 1))) (Φ (seq k)) := by rw [h1]; nth_rw 2 [h2]
        _ ≤ θ * oscLog (seq (k + 1)) (seq k) :=
              birkhoff_hilbert_contraction μ₀ K hm hKM hK_lo hK_hi (seq (k + 1)) (seq k)
        _ ≤ θ * (θ ^ k * C) := mul_le_mul_of_nonneg_left ih hθ0
        _ = θ ^ (k + 1) * C := by rw [pow_succ']; ring
  -- Step 2: Uniform Cauchy bound on log (seq n x)
  have hdiff : ∀ (n m : ℕ) (x : Ω₀), n ≤ m →
      |Real.log (seq m x) - Real.log (seq n x)| ≤ C * θ ^ n / (1 - θ) := by
    intro n m x hnm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have htelesc : |Real.log (seq (n + k) x) - Real.log (seq n x)| ≤
        ∑ j ∈ Finset.range k, |Real.log (seq (n + j + 1) x) - Real.log (seq (n + j) x)| := by
      induction k with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ]
        have hstep_abs :
            |Real.log (seq (n + (j + 1)) x) - Real.log (seq n x)| ≤
              |Real.log (seq (n + j + 1) x) - Real.log (seq (n + j) x)| +
                |Real.log (seq (n + j) x) - Real.log (seq n x)| := by
          have heq : Real.log (seq (n + (j + 1)) x) - Real.log (seq n x) =
              (Real.log (seq (n + j + 1) x) - Real.log (seq (n + j) x)) +
                (Real.log (seq (n + j) x) - Real.log (seq n x)) := by
            rw [← add_assoc]; ring
          rw [heq]
          exact abs_add_le _ _
        have ih' := ih (Nat.le_add_right n j)
        linarith
    have hsum_le :
        ∑ j ∈ Finset.range k, |Real.log (seq (n + j + 1) x) - Real.log (seq (n + j) x)| ≤
          ∑ j ∈ Finset.range k, θ ^ (n + j) * C := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact (abs_log_sub_le_oscLog μ₀ hm hKM (seq (n + j + 1)) (seq (n + j)) x).trans
        (hstep (n + j))
    have hgeom : ∑ j ∈ Finset.range k, θ ^ (n + j) * C ≤ C * θ ^ n / (1 - θ) := by
      have hfactor : ∑ j ∈ Finset.range k, θ ^ (n + j) * C =
          (C * θ ^ n) * ∑ j ∈ Finset.range k, θ ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_add]; ring
      rw [hfactor]
      have hgeom_k : ∑ j ∈ Finset.range k, θ ^ j ≤ 1 / (1 - θ) := by
        rw [geom_sum_eq (ne_of_lt hθ1)]
        have h1θ : 0 < 1 - θ := by linarith
        have hrew : (θ ^ k - 1) / (θ - 1) = (1 - θ ^ k) / (1 - θ) := by
          have : θ - 1 = -(1 - θ) := by ring
          have : θ ^ k - 1 = -(1 - θ ^ k) := by ring
          rw [‹θ - 1 = -(1 - θ)›, ‹θ ^ k - 1 = -(1 - θ ^ k)›, neg_div_neg_eq]
        rw [hrew]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hθ0 k]) (le_of_lt h1θ)
      calc
        (C * θ ^ n) * ∑ j ∈ Finset.range k, θ ^ j
            ≤ (C * θ ^ n) * (1 / (1 - θ)) :=
              mul_le_mul_of_nonneg_left hgeom_k (mul_nonneg hC0 (pow_nonneg hθ0 n))
        _ = C * θ ^ n / (1 - θ) := by ring
    exact htelesc.trans (hsum_le.trans hgeom)
  -- Step 3: Pointwise Cauchy convergence of log (seq n x) and exp limit ω₀ x
  have hcauchy : ∀ x : Ω₀, CauchySeq (fun n => Real.log (seq n x)) := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend : Tendsto (fun n : ℕ => C * θ ^ n / (1 - θ)) atTop (nhds 0) := by
      have hpow : Tendsto (fun n : ℕ => θ ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1
      simpa using ((hpow.const_mul C).div_const (1 - θ))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    refine ⟨N, fun m hmN n hnN => ?_⟩
    rw [Real.dist_eq]
    have hbound : C * θ ^ N / (1 - θ) < ε := by
      have h0 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (mul_nonneg hC0 (pow_nonneg hθ0 N))
        (by linarith : 0 ≤ 1 - θ))] at h0
      exact h0
    rcases le_total n m with hnm | hmn
    · have h1 := hdiff n m x hnm
      have h2 : θ ^ n ≤ θ ^ N := pow_le_pow_of_le_one hθ0 (le_of_lt hθ1) hnN
      have h3 : C * θ ^ n / (1 - θ) ≤ C * θ ^ N / (1 - θ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC0) (by linarith)
      linarith
    · rw [abs_sub_comm]
      have h1 := hdiff m n x hmn
      have h2 : θ ^ m ≤ θ ^ N := pow_le_pow_of_le_one hθ0 (le_of_lt hθ1) hmN
      have h3 : C * θ ^ m / (1 - θ) ≤ C * θ ^ N / (1 - θ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC0) (by linarith)
      linarith
  have hex_lim : ∀ x : Ω₀, ∃ u : ℝ, Tendsto (fun n => Real.log (seq n x)) atTop (nhds u) :=
    fun x => cauchySeq_tendsto_of_complete (hcauchy x)
  choose u hu using hex_lim
  let ω₀_fn : Ω₀ → ℝ := fun x => Real.exp (u x)
  have hω₀_tend : ∀ x : Ω₀, Tendsto (fun n => seq n x) atTop (nhds (ω₀_fn x)) := by
    intro x
    have hexp : Tendsto (fun n => Real.exp (Real.log (seq n x))) atTop (nhds (Real.exp (u x))) :=
      (Real.continuous_exp.tendsto (u x)).comp (hu x)
    refine hexp.congr fun n => ?_
    exact Real.exp_log ((seq n).pos hm hM x)
  -- Step 4: Verify ω₀ ∈ PosDensity μ₀ m_K M_K
  have hω₀_meas : Measurable ω₀_fn :=
    measurable_of_tendsto_metrizable (fun n => (seq n).measurable') (tendsto_pi_nhds.mpr hω₀_tend)
  have hω₀_lo : ∀ x, m_K / M_K ≤ ω₀_fn x :=
    fun x => ge_of_tendsto' (hω₀_tend x) fun n => (seq n).lower' x
  have hω₀_hi : ∀ x, ω₀_fn x ≤ M_K / m_K :=
    fun x => le_of_tendsto' (hω₀_tend x) fun n => (seq n).upper' x
  have hω₀_int1 : ∫ x, ω₀_fn x ∂μ₀ = 1 := by
    have ht : Tendsto (fun n => ∫ x, seq n x ∂μ₀) atTop (nhds (∫ x, ω₀_fn x ∂μ₀)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => M_K / m_K)
        (fun n => (seq n).measurable'.aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall hω₀_tend)
      rw [Real.norm_eq_abs, abs_of_pos ((seq n).pos hm hM x)]
      exact (seq n).upper' x
    have hconst : (fun n => ∫ x, seq n x ∂μ₀) = fun _ => 1 := by
      ext n; exact (seq n).integral_eq_one'
    rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  let ω₀ : PosDensity μ₀ m_K M_K :=
    { toFun := ω₀_fn
      measurable' := hω₀_meas
      lower' := hω₀_lo
      upper' := hω₀_hi
      integral_eq_one' := hω₀_int1 }
  -- Step 5: Pass to the limit in seq (n + 1) x = (T (seq n)) x / Z (seq n)
  let lam₀ : ℝ := transferNorm μ₀ K hm hKM ω₀
  have hlam₀_bounds := transferNorm_bounds μ₀ K hm hKM hK_lo hK_hi ω₀
  have hlam₀_pos : 0 < lam₀ := lt_of_lt_of_le hm hlam₀_bounds.1
  have hT_tend : ∀ x : Ω₀,
      Tendsto (fun n => (wilsonTransferOp μ₀ K ((seq n).toObs hm hM)) x) atTop
        (nhds ((wilsonTransferOp μ₀ K (ω₀.toObs hm hM)) x)) := by
    intro x
    refine tendsto_integral_of_dominated_convergence (fun _ => M_K * (M_K / m_K))
      (fun n => (kernel_mul_obs_integrable μ₀ K ((seq n).toObs hm hM) x).aestronglyMeasurable)
      (integrable_const _)
      (fun n => Eventually.of_forall fun y => ?_)
      (Eventually.of_forall fun y => tendsto_const_nhds.mul (hω₀_tend y))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (lt_of_lt_of_le hm (hK_lo x y))]
    simp only [PosDensity.toObs_apply]
    rw [abs_of_pos ((seq n).pos hm hM y)]
    exact mul_le_mul (hK_hi x y) ((seq n).upper' y) ((seq n).nonneg hm hM y) (le_of_lt hM)
  have hZ_tend : Tendsto (fun n => transferNorm μ₀ K hm hKM (seq n)) atTop (nhds lam₀) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M_K)
      (fun n => (wilsonTransferOp μ₀ K ((seq n).toObs hm hM)).measurable'.aestronglyMeasurable)
      (integrable_const _)
      (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall hT_tend)
    have hb := wilsonTransferOp_posDensity_bounds μ₀ K hm hKM hK_lo hK_hi (seq n) x
    rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hm hb.1)]
    exact hb.2
  refine ⟨ω₀, lam₀, hlam₀_bounds.1, hlam₀_bounds.2, fun x => ?_⟩
  have hlhs : Tendsto (fun n => seq (n + 1) x) atTop (nhds (ω₀ x)) :=
    (hω₀_tend x).comp (tendsto_add_atTop_nat 1)
  have hrhs : Tendsto (fun n => seq (n + 1) x) atTop
      (nhds ((wilsonTransferOp μ₀ K (ω₀.toObs hm hM)) x / lam₀)) := by
    have hdiv := (hT_tend x).div hZ_tend (ne_of_gt hlam₀_pos)
    refine hdiv.congr fun n => ?_
    have hstep_n : seq (n + 1) = Φ (seq n) := Function.iterate_succ_apply' Φ n _
    rw [hstep_n]
    rfl
  have heq : ω₀ x = (wilsonTransferOp μ₀ K (ω₀.toObs hm hM)) x / lam₀ :=
    tendsto_nhds_unique hlhs hrhs
  exact ((eq_div_iff (ne_of_gt hlam₀_pos)).mp heq).symm.trans (mul_comm _ _)

/-- **Uniqueness of the Perron–Frobenius Vacuum (`perron_frobenius_vacuum_unique`):**
    Any two positive normalized eigenfunctions `ω₁, ω₂ : PosDensity μ₀ m_K M_K` of
    `wilsonTransferOp μ₀ K` with positive eigenvalues `lam₁, lam₂ > 0` are identical
    pointwise (`ω₁ = ω₂`) and share the exact same eigenvalue (`lam₁ = lam₂`). -/
theorem perron_frobenius_vacuum_unique (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K)
    (hK_lo : ∀ x y, m_K ≤ K x y) (hK_hi : ∀ x y, K x y ≤ M_K)
    {ω₁ ω₂ : PosDensity μ₀ m_K M_K} {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hEig₁ : ∀ x, (wilsonTransferOp μ₀ K (ω₁.toObs hm (lt_of_lt_of_le hm hKM))) x = lam₁ * ω₁ x)
    (hEig₂ : ∀ x, (wilsonTransferOp μ₀ K (ω₂.toObs hm (lt_of_lt_of_le hm hKM))) x = lam₂ * ω₂ x) :
    ω₁ = ω₂ ∧ lam₁ = lam₂ := by
  haveI : Nonempty Ω₀ := nonempty_of_isProbabilityMeasure μ₀
  have hM : 0 < M_K := lt_of_lt_of_le hm hKM
  have hlo : 0 < m_K / M_K := div_pos hm hM
  have hZ₁ : transferNorm μ₀ K hm hKM ω₁ = lam₁ := by
    unfold transferNorm
    calc
      ∫ x, (wilsonTransferOp μ₀ K (ω₁.toObs hm hM)) x ∂μ₀
          = ∫ x, lam₁ * ω₁ x ∂μ₀ := integral_congr_ae (Eventually.of_forall hEig₁)
      _ = lam₁ * ∫ x, ω₁ x ∂μ₀ := integral_const_mul lam₁ _
      _ = lam₁ := by rw [ω₁.integral_eq_one, mul_one]
  have hZ₂ : transferNorm μ₀ K hm hKM ω₂ = lam₂ := by
    unfold transferNorm
    calc
      ∫ x, (wilsonTransferOp μ₀ K (ω₂.toObs hm hM)) x ∂μ₀
          = ∫ x, lam₂ * ω₂ x ∂μ₀ := integral_congr_ae (Eventually.of_forall hEig₂)
      _ = lam₂ * ∫ x, ω₂ x ∂μ₀ := integral_const_mul lam₂ _
      _ = lam₂ := by rw [ω₂.integral_eq_one, mul_one]
  have hfix₁ : normalizedTransferMap μ₀ K hm hKM hK_lo hK_hi ω₁ = ω₁ := by
    ext x
    change (wilsonTransferOp μ₀ K (ω₁.toObs hm hM)) x / transferNorm μ₀ K hm hKM ω₁ = ω₁ x
    rw [hEig₁ x, hZ₁, mul_div_cancel_left₀ _ (ne_of_gt hlam₁)]
  have hfix₂ : normalizedTransferMap μ₀ K hm hKM hK_lo hK_hi ω₂ = ω₂ := by
    ext x
    change (wilsonTransferOp μ₀ K (ω₂.toObs hm hM)) x / transferNorm μ₀ K hm hKM ω₂ = ω₂ x
    rw [hEig₂ x, hZ₂, mul_div_cancel_left₀ _ (ne_of_gt hlam₂)]
  have hcontr := birkhoff_hilbert_contraction μ₀ K hm hKM hK_lo hK_hi ω₁ ω₂
  rw [hfix₁, hfix₂] at hcontr
  have hnn : 0 ≤ oscLog ω₁ ω₂ :=
    oscLog_nonneg hlo ω₁.lower' ω₁.upper' ω₂.lower' ω₂.upper'
  have hθ1 : birkhoffFactor m_K M_K < 1 := birkhoffFactor_lt_one hm hKM
  have h0 : oscLog ω₁ ω₂ = 0 := by nlinarith
  have hω : ω₁ = ω₂ := posDensity_eq_of_oscLog_eq_zero μ₀ hm hKM h0
  refine ⟨hω, ?_⟩
  rw [← hZ₁, ← hZ₂, hω]

end PerronFrobeniusExistence

-- ============================================================================
-- 4. Ground-State Probability Measure `π₀`, Reversible Markov Operator `P_GS`,
--    & Exact Doeblin Minorization
-- ============================================================================

section GroundStateTransform

variable {Ω₀ : Type*} [MeasurableSpace Ω₀]

/-- `L²` normalization constant `Z₂ := ∫ x, (ω₀ x)^2 ∂μ₀` of the vacuum density. -/
noncomputable def vacuumNormSq (μ₀ : Measure Ω₀) {m_K M_K : ℝ}
    (ω₀ : PosDensity μ₀ m_K M_K) : ℝ :=
  ∫ x, (ω₀ x) ^ 2 ∂μ₀

/-- `1 ≤ ∫ x, (ω₀ x)^2 ∂μ₀` (by variance nonnegativity `0 ≤ ∫ (ω₀ - 1)^2 ∂μ₀`). -/
lemma one_le_vacuumNormSq (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K)
    (ω₀ : PosDensity μ₀ m_K M_K) :
    1 ≤ vacuumNormSq μ₀ ω₀ := by
  have hM : 0 < M_K := lt_of_lt_of_le hm hKM
  have h0 : 0 ≤ ∫ x, (ω₀ x - 1) ^ 2 ∂μ₀ := integral_nonneg fun x => sq_nonneg _
  have hsq_int : Integrable (fun x => (ω₀ x) ^ 2) μ₀ := ((ω₀.toObs hm hM).pow 2).integrable μ₀
  have h1_int : Integrable (fun x => ω₀ x) μ₀ := (ω₀.toObs hm hM).integrable μ₀
  have hexp : (fun x => (ω₀ x - 1) ^ 2) = fun x => ((ω₀ x) ^ 2 + (-2) * ω₀ x) + 1 := by
    ext x; ring
  have h12 : Integrable (fun x => (ω₀ x) ^ 2 + (-2) * ω₀ x) μ₀ :=
    hsq_int.add (h1_int.const_mul (-2))
  rw [hexp, integral_add h12 (integrable_const 1),
    integral_add hsq_int (h1_int.const_mul (-2)), integral_const_mul,
    ω₀.integral_eq_one] at h0
  simp only [integral_const, probReal_univ, one_smul] at h0
  unfold vacuumNormSq
  linarith

lemma vacuumNormSq_pos (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K)
    (ω₀ : PosDensity μ₀ m_K M_K) :
    0 < vacuumNormSq μ₀ ω₀ :=
  lt_of_lt_of_le zero_lt_one (one_le_vacuumNormSq μ₀ hm hKM ω₀)

/-- **Physical Vacuum Probability Measure `π₀`:**
    `dπ₀(x) := ((ω₀ x)^2 / ∫ (ω₀)^2 dμ₀) dμ₀`. -/
noncomputable def vacuumMeasure (μ₀ : Measure Ω₀) {m_K M_K : ℝ}
    (ω₀ : PosDensity μ₀ m_K M_K) : Measure Ω₀ :=
  μ₀.withDensity (fun x => ENNReal.ofReal ((ω₀ x) ^ 2 / vacuumNormSq μ₀ ω₀))

lemma vacuumMeasure_isProbabilityMeasure (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K)
    (ω₀ : PosDensity μ₀ m_K M_K) :
    IsProbabilityMeasure (vacuumMeasure μ₀ ω₀) := by
  have hM : 0 < M_K := lt_of_lt_of_le hm hKM
  have hZ2_pos : 0 < vacuumNormSq μ₀ ω₀ := vacuumNormSq_pos μ₀ hm hKM ω₀
  constructor
  unfold vacuumMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun x => (ω₀ x) ^ 2 / vacuumNormSq μ₀ ω₀) μ₀ :=
    (((ω₀.toObs hm hM).pow 2).integrable μ₀).div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x => div_nonneg (sq_nonneg _) (le_of_lt hZ2_pos)),
    integral_div]
  change ENNReal.ofReal (vacuumNormSq μ₀ ω₀ / vacuumNormSq μ₀ ω₀) = 1
  rw [div_self (ne_of_gt hZ2_pos), ENNReal.ofReal_one]

/-- Exact change-of-measure integration formula for `vacuumMeasure μ₀ ω₀`:
    `∫ x, h x ∂π₀ = (1 / Z₂) * ∫ x, (ω₀ x)^2 * h x ∂μ₀`. -/
theorem integral_vacuumMeasure (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K)
    (ω₀ : PosDensity μ₀ m_K M_K) (h : Ω₀ → ℝ) :
    (∫ x, h x ∂(vacuumMeasure μ₀ ω₀)) =
      (1 / vacuumNormSq μ₀ ω₀) * ∫ x, (ω₀ x) ^ 2 * h x ∂μ₀ := by
  have hZ2_pos : 0 < vacuumNormSq μ₀ ω₀ := vacuumNormSq_pos μ₀ hm hKM ω₀
  have hmeas : Measurable (fun x => ENNReal.ofReal ((ω₀ x) ^ 2 / vacuumNormSq μ₀ ω₀)) :=
    ENNReal.measurable_ofReal.comp ((ω₀.measurable'.pow_const 2).div_const _)
  have hlt : ∀ᵐ x ∂μ₀, ENNReal.ofReal ((ω₀ x) ^ 2 / vacuumNormSq μ₀ ω₀) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  unfold vacuumMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (le_of_lt hZ2_pos)), smul_eq_mul]
  ring

/-- **Ground-State Markov Kernel `p_GS(x, y)` with respect to `π₀`:**
    `p_GS(x, y) := (Z₂ * K x y) / (lam₀ * ω₀ x * ω₀ y)`. -/
noncomputable def groundStateKernel (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K)
    (ω₀ : PosDensity μ₀ m_K M_K) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    BoundedMeasurableKernel Ω₀ where
  toFun := fun x y => (vacuumNormSq μ₀ ω₀ * K x y) / (lam₀ * ω₀ x * ω₀ y)
  measurable' :=
    (measurable_const.mul K.measurable').div
      ((measurable_const.mul (ω₀.measurable'.comp measurable_fst)).mul
        (ω₀.measurable'.comp measurable_snd))
  bounded' := by
    have hM : 0 < M_K := lt_of_lt_of_le hm hKM
    have hZ2_pos : 0 < vacuumNormSq μ₀ ω₀ := vacuumNormSq_pos μ₀ hm hKM ω₀
    rcases K.nonneg_bound with ⟨MK, hMK0, hMK⟩
    refine ⟨(vacuumNormSq μ₀ ω₀ * MK) / (lam₀ * (m_K / M_K) * (m_K / M_K)), fun x y => ?_⟩
    have hden_pos : 0 < lam₀ * ω₀ x * ω₀ y :=
      mul_pos (mul_pos hlam₀ (ω₀.pos hm hM x)) (ω₀.pos hm hM y)
    have hden_lo : lam₀ * (m_K / M_K) * (m_K / M_K) ≤ lam₀ * ω₀ x * ω₀ y :=
      mul_le_mul (mul_le_mul_of_nonneg_left (ω₀.lower' x) (le_of_lt hlam₀))
        (ω₀.lower' y) (div_nonneg (le_of_lt hm) (le_of_lt hM))
        (le_of_lt (mul_pos hlam₀ (ω₀.pos hm hM x)))
    rw [abs_div, abs_mul, abs_of_pos hZ2_pos, abs_of_pos hden_pos]
    exact div_le_div₀ (mul_nonneg (le_of_lt hZ2_pos) hMK0)
      (mul_le_mul_of_nonneg_left (hMK x y) (le_of_lt hZ2_pos))
      (mul_pos (mul_pos hlam₀ (div_pos hm hM)) (div_pos hm hM)) hden_lo

@[simp]
lemma groundStateKernel_apply (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K)
    (ω₀ : PosDensity μ₀ m_K M_K) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (x y : Ω₀) :
    groundStateKernel μ₀ K hm hKM ω₀ hlam₀ x y =
      (vacuumNormSq μ₀ ω₀ * K x y) / (lam₀ * ω₀ x * ω₀ y) :=
  rfl

lemma groundStateKernel_symm (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) (hSymm : ∀ x y, K x y = K y x)
    {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K)
    (ω₀ : PosDensity μ₀ m_K M_K) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (x y : Ω₀) :
    groundStateKernel μ₀ K hm hKM ω₀ hlam₀ x y =
      groundStateKernel μ₀ K hm hKM ω₀ hlam₀ y x := by
  simp only [groundStateKernel_apply, hSymm x y]
  ring

/-- **Exact Doeblin Minorization of the Ground-State Markov Kernel (`groundStateKernel_doeblin_lower`):**
    `δ_GS := m_K^2 / M_K^2 ≤ p_GS(x, y)` uniformly for ALL `x, y : Ω₀`. -/
theorem groundStateKernel_doeblin_lower (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K)
    (hK_lo : ∀ x y, m_K ≤ K x y) (hK_hi : ∀ x y, K x y ≤ M_K)
    (ω₀ : PosDensity μ₀ m_K M_K) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hEig : ∀ x, (wilsonTransferOp μ₀ K (ω₀.toObs hm (lt_of_lt_of_le hm hKM))) x = lam₀ * ω₀ x)
    (x y : Ω₀) :
    m_K ^ 2 / M_K ^ 2 ≤ groundStateKernel μ₀ K hm hKM ω₀ hlam₀ x y := by
  have hM : 0 < M_K := lt_of_lt_of_le hm hKM
  have hZ2 : 1 ≤ vacuumNormSq μ₀ ω₀ := one_le_vacuumNormSq μ₀ hm hKM ω₀
  have hlamω_le : lam₀ * ω₀ x ≤ M_K := by
    rw [← hEig x]
    exact (wilsonTransferOp_posDensity_bounds μ₀ K hm hKM hK_lo hK_hi ω₀ x).2
  have hωy_le : ω₀ y ≤ M_K / m_K := ω₀.upper' y
  have hden_pos : 0 < lam₀ * ω₀ x * ω₀ y :=
    mul_pos (mul_pos hlam₀ (ω₀.pos hm hM x)) (ω₀.pos hm hM y)
  have hden_le : lam₀ * ω₀ x * ω₀ y ≤ M_K * (M_K / m_K) :=
    mul_le_mul hlamω_le hωy_le (ω₀.nonneg hm hM y) (le_of_lt hM)
  have hnum_ge : m_K ≤ vacuumNormSq μ₀ ω₀ * K x y := by
    calc
      m_K = 1 * m_K := (one_mul m_K).symm
      _ ≤ vacuumNormSq μ₀ ω₀ * K x y :=
          mul_le_mul hZ2 (hK_lo x y) (le_of_lt hm) (le_trans zero_le_one hZ2)
  rw [groundStateKernel_apply]
  calc
    m_K ^ 2 / M_K ^ 2 = m_K / (M_K * (M_K / m_K)) := by
      field_simp [ne_of_gt hm, ne_of_gt hM]
    _ ≤ (vacuumNormSq μ₀ ω₀ * K x y) / (lam₀ * ω₀ x * ω₀ y) :=
        div_le_div₀ (le_trans (le_of_lt hm) hnum_ge) hnum_ge hden_pos hden_le

/-- **Ground-State Markov Transfer Operator `P_GS`:**
    `(P_GS h)(x) := (1 / (lam₀ * ω₀ x)) * ∫ y, K x y * ω₀ y * h y ∂μ₀`. -/
noncomputable def groundStateMarkovOp (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K)
    (ω₀ : PosDensity μ₀ m_K M_K) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (h : BoundedMeasurableObs Ω₀) : BoundedMeasurableObs Ω₀ where
  toFun := fun x =>
    (1 / (lam₀ * ω₀ x)) * ∫ y, K x y * ω₀ y * h y ∂μ₀
  measurable' := by
    have hM : 0 < M_K := lt_of_lt_of_le hm hKM
    have h1 : Measurable (fun x => 1 / (lam₀ * ω₀ x)) :=
      measurable_const.div (measurable_const.mul ω₀.measurable')
    have h2 : Measurable (fun x => ∫ y, K x y * ω₀ y * h y ∂μ₀) := by
      have heq : (fun x => ∫ y, K x y * ω₀ y * h y ∂μ₀) =
          fun x => (wilsonTransferOp μ₀ K (ω₀.toObs hm hM * h)) x := by
        ext x
        rw [wilsonTransferOp_apply]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [BoundedMeasurableObs.coe_mul, PosDensity.toObs_apply]
        ring
      rw [heq]
      exact (wilsonTransferOp μ₀ K (ω₀.toObs hm hM * h)).measurable'
    exact h1.mul h2
  bounded' := by
    have hM : 0 < M_K := lt_of_lt_of_le hm hKM
    rcases (wilsonTransferOp μ₀ K (ω₀.toObs hm hM * h)).nonneg_bound with ⟨MT, hMT0, hMT⟩
    refine ⟨(1 / (lam₀ * (m_K / M_K))) * MT, fun x => ?_⟩
    have hden_pos : 0 < lam₀ * ω₀ x := mul_pos hlam₀ (ω₀.pos hm hM x)
    have hden_lo : lam₀ * (m_K / M_K) ≤ lam₀ * ω₀ x :=
      mul_le_mul_of_nonneg_left (ω₀.lower' x) (le_of_lt hlam₀)
    have hrew : (∫ y, K x y * ω₀ y * h y ∂μ₀) =
        (wilsonTransferOp μ₀ K (ω₀.toObs hm hM * h)) x := by
      rw [wilsonTransferOp_apply]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [BoundedMeasurableObs.coe_mul, PosDensity.toObs_apply]
      ring
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hden_pos), hrew]
    exact mul_le_mul (one_div_le_one_div_of_le (mul_pos hlam₀ (div_pos hm hM)) hden_lo)
      (hMT x) (abs_nonneg _) (le_of_lt (one_div_pos.mpr (mul_pos hlam₀ (div_pos hm hM))))

@[simp]
lemma groundStateMarkovOp_apply (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K)
    (ω₀ : PosDensity μ₀ m_K M_K) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (h : BoundedMeasurableObs Ω₀) (x : Ω₀) :
    groundStateMarkovOp μ₀ K hm hKM ω₀ hlam₀ h x =
      (1 / (lam₀ * ω₀ x)) * ∫ y, K x y * ω₀ y * h y ∂μ₀ :=
  rfl

/-- Exact integral representation of `P_GS` against the vacuum probability measure `π₀`:
    `(P_GS h)(x) = ∫ y, p_GS(x, y) * h y ∂π₀`. -/
theorem groundStateMarkovOp_eq_integral_vacuumMeasure (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K)
    (ω₀ : PosDensity μ₀ m_K M_K) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (h : BoundedMeasurableObs Ω₀) (x : Ω₀) :
    groundStateMarkovOp μ₀ K hm hKM ω₀ hlam₀ h x =
      ∫ y, groundStateKernel μ₀ K hm hKM ω₀ hlam₀ x y * h y ∂(vacuumMeasure μ₀ ω₀) := by
  have hM : 0 < M_K := lt_of_lt_of_le hm hKM
  have hZ2_pos : 0 < vacuumNormSq μ₀ ω₀ := vacuumNormSq_pos μ₀ hm hKM ω₀
  rw [integral_vacuumMeasure μ₀ hm hKM ω₀, groundStateMarkovOp_apply,
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [groundStateKernel_apply]
  have hωx : ω₀ x ≠ 0 := ne_of_gt (ω₀.pos hm hM x)
  have hωy : ω₀ y ≠ 0 := ne_of_gt (ω₀.pos hm hM y)
  field_simp [ne_of_gt hZ2_pos, ne_of_gt hlam₀, hωx, hωy]

/-- **Exact Markov Normalization (`groundStateMarkovOp_one`):** `P_GS 1 = 1`. -/
theorem groundStateMarkovOp_one (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K)
    (ω₀ : PosDensity μ₀ m_K M_K) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hEig : ∀ x, (wilsonTransferOp μ₀ K (ω₀.toObs hm (lt_of_lt_of_le hm hKM))) x = lam₀ * ω₀ x) :
    groundStateMarkovOp μ₀ K hm hKM ω₀ hlam₀ 1 = 1 := by
  have hM : 0 < M_K := lt_of_lt_of_le hm hKM
  ext x
  rw [groundStateMarkovOp_apply, BoundedMeasurableObs.coe_one]
  have hint : (∫ y, K x y * ω₀ y * (1 : BoundedMeasurableObs Ω₀) y ∂μ₀) =
      (wilsonTransferOp μ₀ K (ω₀.toObs hm hM)) x := by
    rw [wilsonTransferOp_apply]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp
  rw [hint, hEig x]
  have hωx : ω₀ x ≠ 0 := ne_of_gt (ω₀.pos hm hM x)
  field_simp [ne_of_gt hlam₀, hωx]

/-- Exact row normalization of the ground-state kernel: `∫ y, p_GS(x, y) ∂π₀ = 1`. -/
lemma integral_groundStateKernel_right (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K)
    (ω₀ : PosDensity μ₀ m_K M_K) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hEig : ∀ x, (wilsonTransferOp μ₀ K (ω₀.toObs hm (lt_of_lt_of_le hm hKM))) x = lam₀ * ω₀ x)
    (x : Ω₀) :
    (∫ y, groundStateKernel μ₀ K hm hKM ω₀ hlam₀ x y ∂(vacuumMeasure μ₀ ω₀)) = 1 := by
  have h1 := groundStateMarkovOp_eq_integral_vacuumMeasure μ₀ K hm hKM ω₀ hlam₀ 1 x
  rw [groundStateMarkovOp_one μ₀ K hm hKM ω₀ hlam₀ hEig] at h1
  simpa using h1.symm

/-- **Exact Reversibility of `P_GS` with respect to `π₀` (`groundStateMarkovOp_reversible`):**
    `∫ x, f x * (P_GS g) x ∂π₀ = ∫ x, (P_GS f) x * g x ∂π₀`. -/
theorem groundStateMarkovOp_reversible (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) (hSymm : ∀ x y, K x y = K y x)
    {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K)
    (ω₀ : PosDensity μ₀ m_K M_K) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (f g : BoundedMeasurableObs Ω₀) :
    (∫ x, f x * groundStateMarkovOp μ₀ K hm hKM ω₀ hlam₀ g x ∂(vacuumMeasure μ₀ ω₀)) =
      ∫ x, groundStateMarkovOp μ₀ K hm hKM ω₀ hlam₀ f x * g x ∂(vacuumMeasure μ₀ ω₀) := by
  have hM : 0 < M_K := lt_of_lt_of_le hm hKM
  rw [integral_vacuumMeasure μ₀ hm hKM ω₀, integral_vacuumMeasure μ₀ hm hKM ω₀]
  congr 1
  have hlhs :
      (∫ x, (ω₀ x) ^ 2 * (f x * groundStateMarkovOp μ₀ K hm hKM ω₀ hlam₀ g x) ∂μ₀) =
        lam₀⁻¹ * ∫ x, (ω₀.toObs hm hM * f) x *
          (wilsonTransferOp μ₀ K (ω₀.toObs hm hM * g)) x ∂μ₀ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [groundStateMarkovOp_apply, wilsonTransferOp_apply]
    simp only [BoundedMeasurableObs.coe_mul, PosDensity.toObs_apply]
    have hinner : (∫ y, K x y * ω₀ y * g y ∂μ₀) = ∫ y, K x y * (ω₀ y * g y) ∂μ₀ :=
      integral_congr_ae (Eventually.of_forall fun y => by ring)
    rw [hinner]
    have hωx : ω₀ x ≠ 0 := ne_of_gt (ω₀.pos hm hM x)
    field_simp [ne_of_gt hlam₀, hωx]
  have hrhs :
      (∫ x, (ω₀ x) ^ 2 * (groundStateMarkovOp μ₀ K hm hKM ω₀ hlam₀ f x * g x) ∂μ₀) =
        lam₀⁻¹ * ∫ x, (wilsonTransferOp μ₀ K (ω₀.toObs hm hM * f)) x *
          (ω₀.toObs hm hM * g) x ∂μ₀ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [groundStateMarkovOp_apply, wilsonTransferOp_apply]
    simp only [BoundedMeasurableObs.coe_mul, PosDensity.toObs_apply]
    have hinner : (∫ y, K x y * ω₀ y * f y ∂μ₀) = ∫ y, K x y * (ω₀ y * f y) ∂μ₀ :=
      integral_congr_ae (Eventually.of_forall fun y => by ring)
    rw [hinner]
    have hωx : ω₀ x ≠ 0 := ne_of_gt (ω₀.pos hm hM x)
    field_simp [ne_of_gt hlam₀, hωx]
  rw [hlhs, hrhs, wilsonTransferOp_selfAdjoint μ₀ K hSymm]

end GroundStateTransform

-- ============================================================================
-- 5. Unconditional All-Coupling Finite-Volume Physical Mass Gap & Correlator Decay
-- ============================================================================

section FiniteVolumeMassGap

variable {Ω₀ : Type*} [MeasurableSpace Ω₀]

/-- **Unconditional All-Coupling Finite-Volume `L²(π₀)` Spectral Contraction
    (`groundStateMarkovOp_l2_contraction`):**
    For every `π₀`-mean-zero observable `h : BoundedMeasurableObs Ω₀`
    (`∫ h ∂π₀ = 0`), the ground-state Markov transfer operator satisfies
      `∫ x, ((P_GS h) x)^2 ∂π₀ ≤ (1 - m_K^2 / M_K^2)^2 * ∫ x, (h x)^2 ∂π₀`.
    Proved directly from Doeblin minorization `p_GS(x, y) ≥ δ_GS := m_K^2 / M_K^2`,
    Bochner Cauchy–Schwarz (`integral_mul_sq_le`), and Fubini (`integral_integral_swap`). -/
theorem groundStateMarkovOp_l2_contraction (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) (hSymm : ∀ x y, K x y = K y x)
    {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K)
    (hK_lo : ∀ x y, m_K ≤ K x y) (hK_hi : ∀ x y, K x y ≤ M_K)
    (ω₀ : PosDensity μ₀ m_K M_K) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hEig : ∀ x, (wilsonTransferOp μ₀ K (ω₀.toObs hm (lt_of_lt_of_le hm hKM))) x = lam₀ * ω₀ x)
    (h : BoundedMeasurableObs Ω₀)
    (hmean : ∫ x, h x ∂(vacuumMeasure μ₀ ω₀) = 0) :
    (∫ x, (groundStateMarkovOp μ₀ K hm hKM ω₀ hlam₀ h x) ^ 2 ∂(vacuumMeasure μ₀ ω₀)) ≤
      (1 - m_K ^ 2 / M_K ^ 2) ^ 2 * ∫ x, (h x) ^ 2 ∂(vacuumMeasure μ₀ ω₀) := by
  letI : IsProbabilityMeasure (vacuumMeasure μ₀ ω₀) :=
    vacuumMeasure_isProbabilityMeasure μ₀ hm hKM ω₀
  set π₀ := vacuumMeasure μ₀ ω₀
  set p := groundStateKernel μ₀ K hm hKM ω₀ hlam₀
  set δ : ℝ := m_K ^ 2 / M_K ^ 2
  have hM : 0 < M_K := lt_of_lt_of_le hm hKM
  have hp_ge : ∀ x y, 0 ≤ p x y - δ := fun x y =>
    sub_nonneg.mpr (groundStateKernel_doeblin_lower μ₀ K hm hKM hK_lo hK_hi ω₀ hlam₀ hEig x y)
  -- Residual kernel q(x, y) = p(x, y) - δ ≥ 0
  let q : BoundedMeasurableKernel Ω₀ := p.add (BoundedMeasurableKernel.smul (-δ) BoundedMeasurableKernel.one)
  have hq_apply : ∀ x y, q x y = p x y - δ := fun x y => by
    change p x y + (-δ) * 1 = p x y - δ; ring
  have hq_nn : ∀ x y, 0 ≤ q x y := fun x y => by rw [hq_apply]; exact hp_ge x y
  have hq_symm : ∀ x y, q x y = q y x := fun x y => by
    rw [hq_apply, hq_apply, groundStateKernel_symm μ₀ K hSymm hm hKM ω₀ hlam₀ x y]
  have hq_row : ∀ x, (∫ y, q x y ∂π₀) = 1 - δ := by
    intro x
    have hp_int : Integrable (fun y => p x y) π₀ := by
      have heq : (fun y => p x y) = fun y => (1 : BoundedMeasurableObs Ω₀) x * (1 : BoundedMeasurableObs Ω₀) y * p x y := by
        ext y; simp
      rw [heq]; exact p.integrable_right π₀ 1 1 x
    have hfun : (fun y => q x y) = fun y => p x y - δ := by ext y; exact hq_apply x y
    rw [hfun, integral_sub hp_int (integrable_const δ),
      integral_groundStateKernel_right μ₀ K hm hKM ω₀ hlam₀ hEig x]
    simp
  -- Pointwise Cauchy-Schwarz: ((P_GS h) x)^2 ≤ (1 - δ) * ∫ y, q x y * (h y)^2 ∂π₀
  have hpt : ∀ x, (groundStateMarkovOp μ₀ K hm hKM ω₀ hlam₀ h x) ^ 2 ≤
      (1 - δ) * ∫ y, q x y * (h y) ^ 2 ∂π₀ := by
    intro x
    have hrew : groundStateMarkovOp μ₀ K hm hKM ω₀ hlam₀ h x = ∫ y, q x y * h y ∂π₀ := by
      rw [groundStateMarkovOp_eq_integral_vacuumMeasure μ₀ K hm hKM ω₀ hlam₀ h x]
      have hp_h : Integrable (fun y => p x y * h y) π₀ := kernel_mul_obs_integrable π₀ p h x
      have hfun : (fun y => q x y * h y) = fun y => p x y * h y - δ * h y := by
        ext y; rw [hq_apply]; ring
      rw [hfun, integral_sub hp_h ((h.integrable π₀).const_mul δ),
        integral_const_mul, hmean, mul_zero, sub_zero]
    rw [hrew]
    let a : Ω₀ → ℝ := fun y => Real.sqrt (q x y)
    let b : Ω₀ → ℝ := fun y => Real.sqrt (q x y) * h y
    have hab_eq : (fun y => q x y * h y) = fun y => a y * b y := by
      ext y; dsimp [a, b]
      rw [← mul_assoc, Real.mul_self_sqrt (hq_nn x y)]
    have ha2_eq : (fun y => (a y) ^ 2) = fun y => q x y := by
      ext y; dsimp [a]; exact Real.sq_sqrt (hq_nn x y)
    have hb2_eq : (fun y => (b y) ^ 2) = fun y => q x y * (h y) ^ 2 := by
      ext y; dsimp [b]; rw [mul_pow, Real.sq_sqrt (hq_nn x y)]
    have ha2_int : Integrable (fun y => (a y) ^ 2) π₀ := by
      rw [ha2_eq]
      have heq : (fun y => q x y) = fun y => q x y * (1 : BoundedMeasurableObs Ω₀) y := by
        ext y; simp
      rw [heq]; exact kernel_mul_obs_integrable π₀ q 1 x
    have hb2_int : Integrable (fun y => (b y) ^ 2) π₀ := by
      rw [hb2_eq]
      exact kernel_mul_obs_integrable π₀ q (h.pow 2) x
    have hab_int : Integrable (fun y => a y * b y) π₀ := by
      rw [← hab_eq]
      exact kernel_mul_obs_integrable π₀ q h x
    have hcs := integral_mul_sq_le π₀ ha2_int hb2_int hab_int
    rw [← hab_eq, ha2_eq, hb2_eq, hq_row x] at hcs
    exact hcs
  -- Integrate over x and apply Fubini using symmetry of q
  have hlhs_int : Integrable (fun x => (groundStateMarkovOp μ₀ K hm hKM ω₀ hlam₀ h x) ^ 2) π₀ :=
    ((groundStateMarkovOp μ₀ K hm hKM ω₀ hlam₀ h).pow 2).integrable π₀
  have hprod_int : Integrable (Function.uncurry fun x y => (1 : BoundedMeasurableObs Ω₀) x * (h.pow 2) y * q x y) (π₀.prod π₀) :=
    q.integrable_prod π₀ 1 (h.pow 2)
  have hprod_int' : Integrable (Function.uncurry fun x y => q x y * (h y) ^ 2) (π₀.prod π₀) := by
    have heq : (Function.uncurry fun x y => q x y * (h y) ^ 2) =
        Function.uncurry fun x y => (1 : BoundedMeasurableObs Ω₀) x * (h.pow 2) y * q x y := by
      ext ⟨x, y⟩; simp [mul_comm]
    rw [heq]; exact hprod_int
  have hrhs_int : Integrable (fun x => (1 - δ) * ∫ y, q x y * (h y) ^ 2 ∂π₀) π₀ :=
    hprod_int'.integral_prod_left.const_mul (1 - δ)
  calc
    ∫ x, (groundStateMarkovOp μ₀ K hm hKM ω₀ hlam₀ h x) ^ 2 ∂π₀
        ≤ ∫ x, (1 - δ) * ∫ y, q x y * (h y) ^ 2 ∂π₀ ∂π₀ :=
          integral_mono hlhs_int hrhs_int hpt
    _ = (1 - δ) * ∫ x, ∫ y, q x y * (h y) ^ 2 ∂π₀ ∂π₀ := integral_const_mul _ _
    _ = (1 - δ) * ∫ y, ∫ x, q x y * (h y) ^ 2 ∂π₀ ∂π₀ := by
          rw [integral_integral_swap hprod_int']
    _ = (1 - δ) * ∫ y, (1 - δ) * (h y) ^ 2 ∂π₀ := by
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp only
          rw [integral_mul_const]
          have hsym : (∫ x, q x y ∂π₀) = ∫ x, q y x ∂π₀ :=
            integral_congr_ae (Eventually.of_forall fun x => hq_symm x y)
          rw [hsym, hq_row y]
    _ = (1 - δ) ^ 2 * ∫ y, (h y) ^ 2 ∂π₀ := by
          rw [integral_const_mul]; ring

/-- Isometric transfer of `groundStateMarkovOp_l2_contraction` from `L²(Ω₀, π₀)`
    back to `L²(Ω₀, μ₀)` for `wilsonTransferOp μ₀ K` on `ω₀`-orthogonal observables. -/
theorem wilsonTransferOp_vacOrtho_l2_contraction (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) (hSymm : ∀ x y, K x y = K y x)
    {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K)
    (hK_lo : ∀ x y, m_K ≤ K x y) (hK_hi : ∀ x y, K x y ≤ M_K)
    (ω₀ : PosDensity μ₀ m_K M_K) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hEig : ∀ x, (wilsonTransferOp μ₀ K (ω₀.toObs hm (lt_of_lt_of_le hm hKM))) x = lam₀ * ω₀ x)
    (g : BoundedMeasurableObs Ω₀) (horth : ∫ x, ω₀ x * g x ∂μ₀ = 0) :
    (∫ x, ((wilsonTransferOp μ₀ K g) x) ^ 2 ∂μ₀) ≤
      ((1 - m_K ^ 2 / M_K ^ 2) * lam₀) ^ 2 * ∫ x, (g x) ^ 2 ∂μ₀ := by
  have hM : 0 < M_K := lt_of_lt_of_le hm hKM
  have hZ2_pos : 0 < vacuumNormSq μ₀ ω₀ := vacuumNormSq_pos μ₀ hm hKM ω₀
  -- Define h(x) := g(x) / ω₀(x) ∈ BoundedMeasurableObs Ω₀
  let h : BoundedMeasurableObs Ω₀ :=
    { toFun := fun x => g x / ω₀ x
      measurable' := g.measurable'.div ω₀.measurable'
      bounded' := by
        rcases g.nonneg_bound with ⟨Mg, hMg0, hMg⟩
        refine ⟨Mg / (m_K / M_K), fun x => ?_⟩
        rw [abs_div, abs_of_pos (ω₀.pos hm hM x)]
        exact div_le_div₀ hMg0 (hMg x) (div_pos hm hM) (ω₀.lower' x) }
  have hmean : ∫ x, h x ∂(vacuumMeasure μ₀ ω₀) = 0 := by
    rw [integral_vacuumMeasure μ₀ hm hKM ω₀]
    have hfun : (fun x => (ω₀ x) ^ 2 * h x) = fun x => ω₀ x * g x := by
      ext x
      change (ω₀ x) ^ 2 * (g x / ω₀ x) = ω₀ x * g x
      field_simp [ne_of_gt (ω₀.pos hm hM x)]
    rw [hfun, horth, mul_zero]
  have hcontr := groundStateMarkovOp_l2_contraction μ₀ K hSymm hm hKM hK_lo hK_hi ω₀ hlam₀ hEig h hmean
  rw [integral_vacuumMeasure μ₀ hm hKM ω₀, integral_vacuumMeasure μ₀ hm hKM ω₀] at hcontr
  have hlhs_eq :
      (∫ x, (ω₀ x) ^ 2 * (groundStateMarkovOp μ₀ K hm hKM ω₀ hlam₀ h x) ^ 2 ∂μ₀) =
        (1 / lam₀ ^ 2) * ∫ x, ((wilsonTransferOp μ₀ K g) x) ^ 2 ∂μ₀ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [groundStateMarkovOp_apply, wilsonTransferOp_apply]
    have hinner : (∫ y, K x y * ω₀ y * h y ∂μ₀) = ∫ y, K x y * g y ∂μ₀ := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      change K x y * ω₀ y * (g y / ω₀ y) = K x y * g y
      field_simp [ne_of_gt (ω₀.pos hm hM y)]
    rw [hinner]
    have hωx : ω₀ x ≠ 0 := ne_of_gt (ω₀.pos hm hM x)
    field_simp [ne_of_gt hlam₀, hωx]
  have hrhs_eq : (∫ x, (ω₀ x) ^ 2 * (h x) ^ 2 ∂μ₀) = ∫ x, (g x) ^ 2 ∂μ₀ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (ω₀ x) ^ 2 * (g x / ω₀ x) ^ 2 = (g x) ^ 2
    field_simp [ne_of_gt (ω₀.pos hm hM x)]
  rw [hlhs_eq, hrhs_eq] at hcontr
  have hscale : 0 < vacuumNormSq μ₀ ω₀ * lam₀ ^ 2 := mul_pos hZ2_pos (sq_pos_of_pos hlam₀)
  have hmul := mul_le_mul_of_nonneg_left hcontr (le_of_lt hscale)
  have hsimp_l :
      vacuumNormSq μ₀ ω₀ * lam₀ ^ 2 *
        ((1 / vacuumNormSq μ₀ ω₀) * ((1 / lam₀ ^ 2) * ∫ x, ((wilsonTransferOp μ₀ K g) x) ^ 2 ∂μ₀)) =
      ∫ x, ((wilsonTransferOp μ₀ K g) x) ^ 2 ∂μ₀ := by
    field_simp [ne_of_gt hZ2_pos, ne_of_gt hlam₀]
  have hsimp_r :
      vacuumNormSq μ₀ ω₀ * lam₀ ^ 2 *
        ((1 - m_K ^ 2 / M_K ^ 2) ^ 2 * ((1 / vacuumNormSq μ₀ ω₀) * ∫ x, (g x) ^ 2 ∂μ₀)) =
      ((1 - m_K ^ 2 / M_K ^ 2) * lam₀) ^ 2 * ∫ x, (g x) ^ 2 ∂μ₀ := by
    field_simp [ne_of_gt hZ2_pos]
  rw [hsimp_l, hsimp_r] at hmul
  exact hmul

/-- Normalized vacuum vector `ψ₀ ∈ SliceL2 μ₀` constructed from `ω₀ : PosDensity μ₀ m_K M_K`. -/
noncomputable def vacuumHilbertVec (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K)
    (ω₀ : PosDensity μ₀ m_K M_K) : SliceL2 μ₀ :=
  (Real.sqrt (vacuumNormSq μ₀ ω₀))⁻¹ •
    osToHilbert (l2OSForm μ₀) (osMk (l2OSForm μ₀) (ω₀.toObs hm (lt_of_lt_of_le hm hKM)))

lemma vacuumHilbertVec_norm (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K)
    (ω₀ : PosDensity μ₀ m_K M_K) :
    ‖vacuumHilbertVec μ₀ hm hKM ω₀‖ = 1 := by
  have hM : 0 < M_K := lt_of_lt_of_le hm hKM
  have hZ2_pos : 0 < vacuumNormSq μ₀ ω₀ := vacuumNormSq_pos μ₀ hm hKM ω₀
  have hsqrt_pos : 0 < Real.sqrt (vacuumNormSq μ₀ ω₀) := Real.sqrt_pos.mpr hZ2_pos
  unfold vacuumHilbertVec
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt_pos)]
  have hinner :
      ‖osToHilbert (l2OSForm μ₀) (osMk (l2OSForm μ₀) (ω₀.toObs hm hM))‖ ^ 2 =
        vacuumNormSq μ₀ ω₀ := by
    rw [← real_inner_self_eq_norm_sq, osToHilbert_inner_mk]
    change (∫ x, ω₀ x * ω₀ x ∂μ₀) = ∫ x, (ω₀ x) ^ 2 ∂μ₀
    exact integral_congr_ae (Eventually.of_forall fun x => (sq _).symm)
  have hnorm : ‖osToHilbert (l2OSForm μ₀) (osMk (l2OSForm μ₀) (ω₀.toObs hm hM))‖ =
      Real.sqrt (vacuumNormSq μ₀ ω₀) := by
    rw [← hinner, Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm, inv_mul_cancel₀ (ne_of_gt hsqrt_pos)]

lemma vacuumHilbertVec_eigen (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K)
    (ω₀ : PosDensity μ₀ m_K M_K) {lam₀ : ℝ}
    (hEig : ∀ x, (wilsonTransferOp μ₀ K (ω₀.toObs hm (lt_of_lt_of_le hm hKM))) x = lam₀ * ω₀ x) :
    wilsonTransferOpHilbert μ₀ K (vacuumHilbertVec μ₀ hm hKM ω₀) =
      lam₀ • vacuumHilbertVec μ₀ hm hKM ω₀ := by
  have hM : 0 < M_K := lt_of_lt_of_le hm hKM
  have hobs : wilsonTransferOpLinear μ₀ K (ω₀.toObs hm hM) = lam₀ • ω₀.toObs hm hM := by
    ext x; exact hEig x
  unfold vacuumHilbertVec wilsonTransferOpHilbert
  rw [map_smul, osOpHilbert_apply_toHilbert, osOpQuot_mk, hobs, map_smul, map_smul, smul_comm]

/-- **Hilbert-Space Vacuum-Orthogonal Contraction (`wilsonTransferOpHilbert_vacOrtho_contraction`):**
    Extends the `L²(μ₀)` contraction by density from `BoundedMeasurableObs Ω₀` to
    every vacuum-orthogonal vector `ψ ∈ SliceL2 μ₀` (`⟪ψ₀, ψ⟫ = 0`):
      `‖wilsonTransferOpHilbert μ₀ K ψ‖ ≤ (1 - m_K^2 / M_K^2) * lam₀ * ‖ψ‖`. -/
theorem wilsonTransferOpHilbert_vacOrtho_contraction (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (K : BoundedMeasurableKernel Ω₀) (hSymm : ∀ x y, K x y = K y x)
    {m_K M_K : ℝ} (hm : 0 < m_K) (hKM : m_K ≤ M_K)
    (hK_lo : ∀ x y, m_K ≤ K x y) (hK_hi : ∀ x y, K x y ≤ M_K)
    (ω₀ : PosDensity μ₀ m_K M_K) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hEig : ∀ x, (wilsonTransferOp μ₀ K (ω₀.toObs hm (lt_of_lt_of_le hm hKM))) x = lam₀ * ω₀ x)
    (ψ : SliceL2 μ₀) (horth : ⟪vacuumHilbertVec μ₀ hm hKM ω₀, ψ⟫ = 0) :
    ‖wilsonTransferOpHilbert μ₀ K ψ‖ ≤ (1 - m_K ^ 2 / M_K ^ 2) * lam₀ * ‖ψ‖ := by
  have hM : 0 < M_K := lt_of_lt_of_le hm hKM
  have hZ2_pos : 0 < vacuumNormSq μ₀ ω₀ := vacuumNormSq_pos μ₀ hm hKM ω₀
  have h1δ_nn : 0 ≤ 1 - m_K ^ 2 / M_K ^ 2 := by
    have : m_K ^ 2 / M_K ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hM)).mpr
      (pow_le_pow_left₀ (le_of_lt hm) hKM 2)
    linarith
  let T := wilsonTransferOpHilbert μ₀ K
  let ψ₀ := vacuumHilbertVec μ₀ hm hKM ω₀
  have hψ₀_norm : ‖ψ₀‖ = 1 := vacuumHilbertVec_norm μ₀ hm hKM ω₀
  -- First prove the bound for all projections `φ - ⟪ψ₀, φ⟫ • ψ₀` on the dense subspace
  have hproj_bound : ∀ φ : SliceL2 μ₀,
      ‖T (φ - ⟪ψ₀, φ⟫ • ψ₀)‖ ≤ (1 - m_K ^ 2 / M_K ^ 2) * lam₀ * ‖φ - ⟪ψ₀, φ⟫ • ψ₀‖ := by
    intro φ
    have hinner_cont : Continuous (fun x : SliceL2 μ₀ => ⟪ψ₀, x⟫) :=
      continuous_const.inner continuous_id
    have hproj_cont : Continuous (fun x : SliceL2 μ₀ => x - ⟪ψ₀, x⟫ • ψ₀) :=
      continuous_id.sub (hinner_cont.smul continuous_const)
    have hclosed : IsClosed {x : SliceL2 μ₀ |
        ‖T (x - ⟪ψ₀, x⟫ • ψ₀)‖ ≤ (1 - m_K ^ 2 / M_K ^ 2) * lam₀ * ‖x - ⟪ψ₀, x⟫ • ψ₀‖} :=
      isClosed_le (T.continuous.comp hproj_cont).norm
        (continuous_const.mul hproj_cont.norm)
    refine (osToHilbert_denseRange (l2OSForm μ₀)).induction_on φ hclosed fun u => ?_
    obtain ⟨f, rfl⟩ := osMk_surjective (l2OSForm μ₀) u
    set c : ℝ := (∫ x, ω₀ x * f x ∂μ₀) / vacuumNormSq μ₀ ω₀
    let g : BoundedMeasurableObs Ω₀ := f - c • ω₀.toObs hm hM
    have hproj_eq :
        osToHilbert (l2OSForm μ₀) (osMk (l2OSForm μ₀) f) -
          ⟪ψ₀, osToHilbert (l2OSForm μ₀) (osMk (l2OSForm μ₀) f)⟫ • ψ₀ =
        osToHilbert (l2OSForm μ₀) (osMk (l2OSForm μ₀) g) := by
      have hinner_eq :
          ⟪ψ₀, osToHilbert (l2OSForm μ₀) (osMk (l2OSForm μ₀) f)⟫ • ψ₀ =
            c • osToHilbert (l2OSForm μ₀) (osMk (l2OSForm μ₀) (ω₀.toObs hm hM)) := by
        dsimp [ψ₀]
        unfold vacuumHilbertVec
        rw [real_inner_smul_left, osToHilbert_inner_mk, smul_smul]
        congr 1
        change (Real.sqrt (vacuumNormSq μ₀ ω₀))⁻¹ * (∫ x, ω₀ x * f x ∂μ₀) *
            (Real.sqrt (vacuumNormSq μ₀ ω₀))⁻¹ =
          (∫ x, ω₀ x * f x ∂μ₀) / vacuumNormSq μ₀ ω₀
        rw [mul_comm _ (Real.sqrt (vacuumNormSq μ₀ ω₀))⁻¹, ← mul_assoc, ← mul_inv,
          Real.mul_self_sqrt (le_of_lt hZ2_pos), div_eq_inv_mul]
      rw [hinner_eq]
      dsimp [g]
      rw [map_sub, map_smul, map_sub, map_smul]
    change ‖T (osToHilbert (l2OSForm μ₀) (osMk (l2OSForm μ₀) f) -
        ⟪ψ₀, osToHilbert (l2OSForm μ₀) (osMk (l2OSForm μ₀) f)⟫ • ψ₀)‖ ≤
      (1 - m_K ^ 2 / M_K ^ 2) * lam₀ *
        ‖osToHilbert (l2OSForm μ₀) (osMk (l2OSForm μ₀) f) -
          ⟪ψ₀, osToHilbert (l2OSForm μ₀) (osMk (l2OSForm μ₀) f)⟫ • ψ₀‖
    rw [hproj_eq]
    have hg_orth : ∫ x, ω₀ x * g x ∂μ₀ = 0 := by
      have hfun : (fun x => ω₀ x * g x) = fun x => ω₀ x * f x - c * (ω₀ x) ^ 2 := by
        ext x
        change ω₀ x * (f x - c * ω₀ x) = ω₀ x * f x - c * (ω₀ x) ^ 2
        ring
      have h1 : Integrable (fun x => ω₀ x * f x) μ₀ := (ω₀.toObs hm hM * f).integrable μ₀
      have h2 : Integrable (fun x => c * (ω₀ x) ^ 2) μ₀ :=
        (((ω₀.toObs hm hM).pow 2).integrable μ₀).const_mul c
      rw [hfun, integral_sub h1 h2, integral_const_mul]
      change (∫ x, ω₀ x * f x ∂μ₀) - c * vacuumNormSq μ₀ ω₀ = 0
      dsimp [c]
      rw [div_mul_cancel₀ _ (ne_of_gt hZ2_pos), sub_self]
    have hl2 := wilsonTransferOp_vacOrtho_l2_contraction μ₀ K hSymm hm hKM hK_lo hK_hi
      ω₀ hlam₀ hEig g hg_orth
    have hTg_sq : ‖T (osToHilbert (l2OSForm μ₀) (osMk (l2OSForm μ₀) g))‖ ^ 2 =
        ∫ x, ((wilsonTransferOp μ₀ K g) x) ^ 2 ∂μ₀ := by
      dsimp [T]; unfold wilsonTransferOpHilbert
      rw [osOpHilbert_apply_toHilbert, osOpQuot_mk, ← real_inner_self_eq_norm_sq,
        osToHilbert_inner_mk]
      exact integral_congr_ae (Eventually.of_forall fun x => (sq _).symm)
    have hg_sq : ‖osToHilbert (l2OSForm μ₀) (osMk (l2OSForm μ₀) g)‖ ^ 2 =
        ∫ x, (g x) ^ 2 ∂μ₀ := by
      rw [← real_inner_self_eq_norm_sq, osToHilbert_inner_mk]
      exact integral_congr_ae (Eventually.of_forall fun x => (sq _).symm)
    rw [← hTg_sq, ← hg_sq, ← mul_pow] at hl2
    exact le_of_sq_le_sq hl2 (mul_nonneg (mul_nonneg h1δ_nn (le_of_lt hlam₀)) (norm_nonneg _))
  have h := hproj_bound ψ
  rwa [horth, zero_smul, sub_zero] at h

/-- **Headline Theorem — Unconditional All-Coupling Finite-Volume Perron–Frobenius
    Vacuum, Ground-State Markov Contraction, Physical Mass Gap, and Temporal
    Correlator Exponential Decay for the Physical Wilson Boltzmann Kernel
    (`wilson_perron_frobenius_finite_vol_gap`):**

    For ANY probability space `(Ω₀, μ₀)` (e.g., normalized product Haar measure on
    `SU(2)^|E_slice|`), ANY bounded measurable spatial action `S_sp`, ANY finite
    family of couplings `c : Fin k → ℝ` (every coupling `β ≥ 0` on any finite spatial
    volume), and ANY bounded measurable time-crossing observables `B`, this theorem
    **constructs** (with ZERO assumed vacuum state, ZERO assumed eigenvalue, and ZERO
    assumed spectral gap):
    - a strictly positive bounded measurable Perron–Frobenius vacuum `ω₀`,
    - its strictly positive top eigenvalue `λ₀ > 0`,
    - its `L²`-normalized Hilbert-space vacuum `ψ₀ : SliceL2 μ₀`,
    - the physical vacuum probability measure `π₀ := vacuumMeasure μ₀ ω₀`,
    - and a strictly positive finite-volume physical lattice mass gap `m_lat > 0`,
    satisfying:
    1. Exact eigenfunction equations: `T ω₀ = λ₀ • ω₀` pointwise and `T_H ψ₀ = λ₀ • ψ₀`
       with `‖ψ₀‖ = 1`;
    2. Exact `L²(π₀)` ground-state Markov contraction:
       `∫ (P_GS h)^2 ∂π₀ ≤ exp(-2 * m_lat) * ∫ h^2 ∂π₀` for all `π₀`-mean-zero `h`;
    3. Exact `t`-step connected Euclidean temporal correlator exponential decay for ALL
       `t : ℕ` and ALL observables `f, g : SliceL2 μ₀`:
       `|connCorr T_H λ₀ ψ₀ t f g| ≤ exp(-m_lat * t) * ‖f - ⟪ψ₀, f⟫ • ψ₀‖ * ‖g - ⟪ψ₀, g⟫ • ψ₀‖`. -/
theorem wilson_perron_frobenius_finite_vol_gap (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (S_sp : BoundedMeasurableObs Ω₀) {k : ℕ} (c : Fin k → ℝ)
    (B : Fin k → BoundedMeasurableObs Ω₀) :
    ∃ (m_K M_K : ℝ) (hm : 0 < m_K) (hKM : m_K ≤ M_K)
      (ω₀ : PosDensity μ₀ m_K M_K) (lam₀ : ℝ) (hlam₀ : 0 < lam₀) (m_lat : ℝ),
      0 < m_lat ∧
      (∀ x : Ω₀,
        (wilsonTransferOp μ₀ (wilsonBoltzmannKernel S_sp c B)
          (ω₀.toObs hm (lt_of_lt_of_le hm hKM))) x = lam₀ * ω₀ x) ∧
      ‖vacuumHilbertVec μ₀ hm hKM ω₀‖ = 1 ∧
      wilsonTransferOpHilbert μ₀ (wilsonBoltzmannKernel S_sp c B)
        (vacuumHilbertVec μ₀ hm hKM ω₀) = lam₀ • vacuumHilbertVec μ₀ hm hKM ω₀ ∧
      (∀ (h : BoundedMeasurableObs Ω₀),
        ∫ x, h x ∂(vacuumMeasure μ₀ ω₀) = 0 →
          (∫ x, (groundStateMarkovOp μ₀ (wilsonBoltzmannKernel S_sp c B) hm hKM ω₀
              hlam₀ h x) ^ 2 ∂(vacuumMeasure μ₀ ω₀)) ≤
            Real.exp (-2 * m_lat) * ∫ x, (h x) ^ 2 ∂(vacuumMeasure μ₀ ω₀)) ∧
      (∀ (t : ℕ) (f g : SliceL2 μ₀),
        |connCorr (wilsonTransferOpHilbert μ₀ (wilsonBoltzmannKernel S_sp c B))
            lam₀ (vacuumHilbertVec μ₀ hm hKM ω₀) t f g| ≤
          Real.exp (-m_lat * (t : ℝ)) *
            ‖f - ⟪vacuumHilbertVec μ₀ hm hKM ω₀, f⟫ • vacuumHilbertVec μ₀ hm hKM ω₀‖ *
            ‖g - ⟪vacuumHilbertVec μ₀ hm hKM ω₀, g⟫ • vacuumHilbertVec μ₀ hm hKM ω₀‖) := by
  let K := wilsonBoltzmannKernel S_sp c B
  rcases wilsonBoltzmannKernel_pos_bounds S_sp c B with ⟨m_K, M_K, hm, hlt, hK⟩
  have hKM : m_K ≤ M_K := le_of_lt hlt
  have hM : 0 < M_K := lt_of_lt_of_le hm hKM
  have hK_lo : ∀ x y, m_K ≤ K x y := fun x y => (hK x y).1
  have hK_hi : ∀ x y, K x y ≤ M_K := fun x y => (hK x y).2
  have hSymm : ∀ x y, K x y = K y x := wilsonBoltzmannKernel_symm S_sp c B
  rcases perron_frobenius_vacuum_exists μ₀ K hm hKM hK_lo hK_hi with
    ⟨ω₀, lam₀, hlam_lo, _hlam_hi, hEig⟩
  have hlam₀ : 0 < lam₀ := lt_of_lt_of_le hm hlam_lo
  set δ : ℝ := m_K ^ 2 / M_K ^ 2
  have hδ_pos : 0 < δ := div_pos (sq_pos_of_pos hm) (sq_pos_of_pos hM)
  have hδ_lt1 : δ < 1 := (div_lt_one (sq_pos_of_pos hM)).mpr (pow_lt_pow_left₀ hlt (le_of_lt hm) (by norm_num))
  have h1δ_pos : 0 < 1 - δ := by linarith
  have h1δ_lt1 : 1 - δ < 1 := by linarith
  set m_lat : ℝ := -Real.log (1 - δ)
  have hm_lat : 0 < m_lat := neg_pos.mpr (Real.log_neg h1δ_pos h1δ_lt1)
  have hexp_gap : Real.exp (-m_lat) = 1 - δ := by
    dsimp [m_lat]; rw [neg_neg, Real.exp_log h1δ_pos]
  have hexp_2gap : Real.exp (-2 * m_lat) = (1 - δ) ^ 2 := by
    have hrew : -2 * m_lat = (-m_lat) + (-m_lat) := by ring
    rw [hrew, Real.exp_add, hexp_gap, sq]
  refine ⟨m_K, M_K, hm, hKM, ω₀, lam₀, hlam₀, m_lat, hm_lat, hEig,
    vacuumHilbertVec_norm μ₀ hm hKM ω₀,
    vacuumHilbertVec_eigen μ₀ K hm hKM ω₀ hEig, ?_, ?_⟩
  · intro h hmean
    rw [hexp_2gap]
    exact groundStateMarkovOp_l2_contraction μ₀ K hSymm hm hKM hK_lo hK_hi ω₀ hlam₀ hEig h hmean
  · intro t f g
    refine transfer_correlator_exp_decay
      (vacuumHilbertVec_norm μ₀ hm hKM ω₀)
      (wilsonTransferOpHilbert_selfAdjoint μ₀ K hSymm)
      (vacuumHilbertVec_eigen μ₀ K hm hKM ω₀ hEig)
      hlam₀ hm_lat ?_ t f g
    intro ψ horth
    rw [hexp_gap]
    exact wilsonTransferOpHilbert_vacOrtho_contraction μ₀ K hSymm hm hKM hK_lo hK_hi
      ω₀ hlam₀ hEig ψ horth

end FiniteVolumeMassGap

-- ============================================================================
-- 6. Axiom Audit (Standard Lean Axioms Only)
-- ============================================================================

#print axioms wilsonBoltzmannKernel_pos_bounds
#print axioms birkhoff_hilbert_contraction
#print axioms perron_frobenius_vacuum_exists
#print axioms perron_frobenius_vacuum_unique
#print axioms vacuumMeasure_isProbabilityMeasure
#print axioms groundStateKernel_doeblin_lower
#print axioms groundStateMarkovOp_one
#print axioms groundStateMarkovOp_reversible
#print axioms groundStateMarkovOp_l2_contraction
#print axioms wilsonTransferOp_vacOrtho_l2_contraction
#print axioms wilsonTransferOpHilbert_vacOrtho_contraction
#print axioms wilson_perron_frobenius_finite_vol_gap

end MathIR.YM.WilsonPerronFrobeniusVacuum
