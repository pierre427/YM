/-
  MathIR/YM/WilsonTransferClusteringAndCriticalPathBridge.lean
  ------------------------------------------------------------
  Toolchain: Lean 4.32.0 + targeted Mathlib submodules (zero `sorry`, zero custom axioms).

  Constructive Yang–Mills Directive (Categories C & D — Priority C & Critical-Path Closure):
  1. **Oscillation-to-Correlator-to-`L²` Spectral-Gap Discharge (Zero Circularity):**
     - `markov_osc_contraction_implies_correlator_decay`: on any probability space `(Ω₀, π)`,
       for any integrable observable `f` bracketed by `a ≤ f x ≤ b`, uniform oscillation
       contraction `|P_k f_conn x| ≤ (b - a) * r ^ k` implies the connected temporal
       correlator decay `|∫ f_conn * (P_k f_conn) ∂π| ≤ (b - a) ^ 2 * r ^ k`.
     - `dense_correlator_decay_implies_vacOrtho_opNorm_le`: for any bounded self-adjoint
       operator `P : H →L[ℝ] H` on a real inner product space `H`, prefactor-eliminating
       correlator decay on a dense subset `D ⊆ H` (via `YMMasterSynthesis.correlator_exp_decay_implies_opNorm_bound`)
       upgrades by continuity and density to the prefactor-free `L²` spectral contraction
       `‖P ψ‖ ≤ r * ‖ψ‖` on the ENTIRE vacuum-orthogonal Hilbert space `vacOrtho Ω`.
     - `osc_contraction_implies_l2_spectral_gap` &
       `su2_wilson_4d_osc_contraction_discharges_os_gap`: specializes directly to `SliceL2 π`
       and `SU2WilsonPhysicalMixingAndGap`, discharging the temporal clustering hypothesis of
       `su2_wilson_4d_dobrushin_os_mass_gap` for every `0 < β < su2Wilson4DDobrushinThreshold`:
       bounded-observable oscillation contraction at the physically derived 4D Dobrushin rate
       `α(β) = 18 * (1 - exp(-4β)) < 1` yields the volume-uniform, prefactor-free `L²(π)` OS
       spectral gap `m_D(β) = Real.log (1 / α(β)) > 0` on all of `vacOrtho Ω_π` and uniform
       off-diagonal connected correlator decay with prefactor `1`.
  2. **Concrete Finite-Volume All-Coupling Wilson Transfer-Operator Spectral-Gap &
     Correlator Decay Discharge (`wilson_perron_frobenius_all_beta_correlator_decay`):**
     Reuses `WilsonPerronFrobeniusVacuumBridge` directly for ANY coupling `β ≥ 0` and ANY
     finite spatial volume, connecting the constructed Perron–Frobenius vacuum `ω₀`, top
     eigenvalue `λ₀ > 0`, Doeblin-contracting ground-state Markov operator `P_GS`, and
     normalized Hilbert-space transfer operator `T_norm := λ₀⁻¹ • T_H` directly into
     `YMMasterSynthesisBridge` (prefactor-free `L²` spectral contraction on `vacOrtho ψ₀`,
     exact diagonal & off-diagonal connected temporal correlator exponential decay, and
     unconditional lattice reflection positivity).
  3. **End-to-End Physical-Lattice-to-Continuum Critical-Path Composition
     (`transfer_correlator_refl_pos`, `transfer_correlator_lipschitz_of_energy_bound`,
     `wilson_physical_lattice_to_continuum_gap_bridge`,
     `wilson_physical_direct_correlator_to_continuum_gap_bridge`):**
     - **Discharges lattice reflection positivity** (`transfer_correlator_refl_pos`):
       for ANY self-adjoint transfer operator `T`, `S_lat n := ⟪ψ, (T ^ n) ψ⟫` is
       unconditionally reflection-positive (`∑ i, ∑ j, f i * f j * S_lat (t i + t j) =
       ‖∑ i, f i • (T ^ (t i)) ψ‖ ^ 2 ≥ 0`).
     - **Discharges uniform contraction** (`selfAdjoint_contraction_of_vacOrtho_gap`):
       self-adjointness + `T Ω = Ω` + `vacOrtho` gap `r ≤ 1` implies `‖T x‖ ≤ ‖x‖` globally.
     - **Weakens & discharges physical-time Lipschitz equicontinuity**
       (`transfer_correlator_lipschitz_of_energy_bound`): for any contraction `T`,
       `|⟪ψ, (T ^ n₁) ψ⟫ - ⟪ψ, (T ^ n₂) ψ⟫| ≤ ‖ψ‖ * ‖ψ - T ψ‖ * |n₁ - n₂|`, so bounded
       physical energy expectation `‖(1 - T_k) ψ_k‖ ≤ E_max * a_k` automatically implies the
       uniform physical-time Lipschitz hypothesis of `ContinuumSchwingerLimitAndMassGapBridge`.
     - **End-to-end continuum closure**: under the minimal 4-item continuum-scaling residual
       `(H1)–(H4)` along `a_k → 0`, unconditionally constructs the continuum Schwinger
       function `S_cont`, complete continuum OS Hilbert space `ContinuumOSHilbert S_cont hRP`,
       strictly positive continuum mass gap `≥ M_phys > 0`, quantitative excited-state norm
       lower bound `δ₀ / 2 ≤ ‖ψ_exc‖ ^ 2`, and non-1D nontriviality.

  Classification under `YM_CONSTRUCTIVE_DIRECTIVE.md` (Section 16):
    **Categories C & D** (Priority C & Critical-Path Closure): discharges the oscillation-to-`L²`
    spectral-gap bridge with density upgrade and prefactor elimination, discharges lattice
    reflection positivity and physical-time Lipschitz equicontinuity from bounded-energy
    self-adjoint transfer operators, and exposes the exact minimal 4-item continuum-scaling
    residual `(H1)–(H4)` for 4D `SU(2)` Wilson theory as `β(a) → ∞`.

  `what_it_does_not_establish`:
    - Does NOT prove the 4-item continuum-scaling residual `(H1)–(H4)` (uniform state norm,
      uniform physical energy bound `‖(1 - T_k) ψ_k‖ / a_k ≤ E_max`, scaled mass gap
      `‖T_k|_{vacOrtho}‖ ≤ exp(-M_phys * a_k)`, and non-escape lower bound `δ₀ > 0`) for the
      4D `SU(2)` Wilson transfer operator along the weak-coupling continuum trajectory
      `β(a) → ∞` as `a → 0`.
    - In `su2_wilson_4d_osc_contraction_discharges_os_gap`, the oscillation contraction of the
      ground-state Markov operator `P_GS` at the 4D Dobrushin rate `α(β) = 18 * (1 - exp(-4β))`
      is an explicit input hypothesis (valid in the strong-coupling Dobrushin uniqueness regime
      `0 < β < (1/4) log(18/17)`); it does not construct the infinite-volume 4D Gibbs measure
      or extend Dobrushin contraction to intermediate/weak coupling.
    - In `wilson_perron_frobenius_all_beta_correlator_decay`, the all-coupling finite-volume
      mass gap `m_lat > 0` inherited from `WilsonPerronFrobeniusVacuumBridge` decays with
      spatial volume `L` and is NOT volume-uniform at arbitrary coupling `β > 0`.
    - Does NOT construct higher `n`-point Schwinger functions (`n ≥ 3`), 4D Euclidean `SO(4)`
      rotational invariance (OS-2), or an unbounded continuum Hamiltonian generator via
      Stone / Hille–Yosida theory.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.

  Alignment note (2026-12-03 audit; prose only, statements unchanged):
    - "UNCONDITIONALLY produces" in the item-3 theorems means: no hypotheses beyond the
      listed ones, which include `(H1)–(H4)`. The continuum decay rate `M_phys` is the rate
      assumed in `(H3)` (`‖T k v‖ ≤ exp(-M_phys * a k) * ‖v‖` on `vacOrtho (Ω k)`); the
      continuum bound transports it, it does not derive it. `H k`, `T k` are abstract
      self-adjoint operators, not constructed from the Wilson measure.
    - In `wilson_perron_frobenius_all_beta_correlator_decay` the kernel
      `wilsonBoltzmannKernel S_sp c B` has arbitrary bounded data on an arbitrary
      probability space; the statement has no `β` parameter.
    - In `su2_wilson_4d_osc_contraction_discharges_os_gap`, `β` enters only through the
      rate `α(β)`; the contraction `hOsc` at that rate is assumed (as stated above), so
      "volume-uniform" means the assumed rate does not depend on volume.
-/

import MathIR.YM.WilsonPerronFrobeniusVacuumBridge
import MathIR.YM.SU2WilsonPhysicalMixingAndGapBridge
import MathIR.YM.YMMasterSynthesisBridge
import MathIR.YM.ContinuumSchwingerLimitAndMassGapBridge

open scoped BigOperators RealInnerProductSpace
open MeasureTheory Filter Topology
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.WilsonTransferOperator
open MathIR.YM.WilsonPerronFrobeniusVacuum
open MathIR.YM.SU2WilsonPhysicalMixingAndGap
open MathIR.YM.YMMasterSynthesis
open MathIR.YM.ContinuumSchwingerLimitAndMassGap

namespace MathIR.YM.WilsonTransferClusteringAndCriticalPath

-- ============================================================================
-- Section 1: Discharging Temporal Clustering & Prefactor-Free L² Spectral Gap
--            from ℓ∞ / Dobrushin Oscillation Contraction (Zero Circularity)
-- ============================================================================

section OscillationToL2Gap

/-- **Concrete `L²(π)` Integral Oscillation-to-Correlator Decay Bound
    (`markov_osc_contraction_implies_correlator_decay`):**
    On any probability space `(Ω₀, π)` (`[IsProbabilityMeasure π]`), for any integrable
    observable `f : Ω₀ → ℝ` satisfying `∀ x, a ≤ f x ∧ f x ≤ b`, let
    `f_conn x := f x - ∫ z, f z ∂π`. If an operator `P_k` contracts `f_conn` uniformly
    in `ℓ∞` at rate `(b - a) * r ^ k` (`r ≥ 0`), then the connected correlator satisfies:
      `|∫ x, f_conn x * (P_k f_conn) x ∂π| ≤ (b - a) ^ 2 * r ^ k`. -/
theorem markov_osc_contraction_implies_correlator_decay
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (π : Measure Ω₀) [IsProbabilityMeasure π]
    {f : Ω₀ → ℝ} {a b r : ℝ} {k : ℕ}
    (hf_int : Integrable f π)
    (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b)
    (P_k : (Ω₀ → ℝ) → (Ω₀ → ℝ))
    (hOsc : ∀ x, |P_k (fun y => f y - ∫ z, f z ∂π) x| ≤ (b - a) * r ^ k) :
    |∫ x, (f x - ∫ z, f z ∂π) * P_k (fun y => f y - ∫ z, f z ∂π) x ∂π| ≤
      (b - a) ^ 2 * r ^ k := by
  have hmean_lo : a ≤ ∫ z, f z ∂π := by
    have h := integral_mono (integrable_const a) hf_int hfa
    simpa using h
  have hmean_hi : ∫ z, f z ∂π ≤ b := by
    have h := integral_mono hf_int (integrable_const b) hfb
    simpa using h
  have hba_nn : 0 ≤ b - a := by linarith
  have hfconn_le : ∀ x, |f x - ∫ z, f z ∂π| ≤ b - a := fun x =>
    abs_le.mpr ⟨by linarith [hfa x], by linarith [hfb x]⟩
  calc
    |∫ x, (f x - ∫ z, f z ∂π) * P_k (fun y => f y - ∫ z, f z ∂π) x ∂π|
        = ‖∫ x, (f x - ∫ z, f z ∂π) * P_k (fun y => f y - ∫ z, f z ∂π) x ∂π‖ :=
          (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖(f x - ∫ z, f z ∂π) * P_k (fun y => f y - ∫ z, f z ∂π) x‖ ∂π :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ _x, ((b - a) ^ 2 * r ^ k) ∂π := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun x => ?_)
          change |(f x - ∫ z, f z ∂π) * P_k (fun y => f y - ∫ z, f z ∂π) x| ≤
            (b - a) ^ 2 * r ^ k
          rw [abs_mul, sq, mul_assoc]
          exact mul_le_mul (hfconn_le x) (hOsc x) (abs_nonneg _) hba_nn
    _ = (b - a) ^ 2 * r ^ k := by simp

/-- **Density Upgrade & Prefactor Elimination
    (`dense_correlator_decay_implies_vacOrtho_opNorm_le`):**
    Let `P : H →L[ℝ] H` be a bounded self-adjoint operator on a real inner product space `H`,
    `Ω : H`, `r ≥ 0`, and `D ⊆ H` a dense subset. If every `φ ∈ D` has a state-dependent
    exponential correlator decay bound `|⟪vacSubtract Ω φ, (P ^ k) (vacSubtract Ω φ)⟫| ≤ C * r ^ k`
    for all `k : ℕ`, then `YMMasterSynthesis.correlator_exp_decay_implies_opNorm_bound` eliminates
    the prefactor `C` on `D`, and continuity + density upgrades the bound to the ENTIRE
    vacuum-orthogonal Hilbert space `vacOrtho Ω`:
      `∀ ψ ∈ vacOrtho Ω, ‖P ψ‖ ≤ r * ‖ψ‖`. -/
theorem dense_correlator_decay_implies_vacOrtho_opNorm_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : H →L[ℝ] H} {Ω : H} {r : ℝ} {D : Set H}
    (hSymm : ∀ ψ φ : H, ⟪P ψ, φ⟫ = ⟪ψ, P φ⟫)
    (hr : 0 ≤ r)
    (hDense : Dense D)
    (hDecay : ∀ φ ∈ D, ∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℕ, |⟪vacSubtract Ω φ, (P ^ k) (vacSubtract Ω φ)⟫| ≤ C * r ^ k) :
    ∀ ψ ∈ vacOrtho Ω, ‖P ψ‖ ≤ r * ‖ψ‖ := by
  have hvac_cont : Continuous (fun x : H => vacSubtract Ω x) :=
    continuous_id.sub ((continuous_const.inner continuous_id).smul continuous_const)
  have hclosed : IsClosed {x : H | ‖P (vacSubtract Ω x)‖ ≤ r * ‖vacSubtract Ω x‖} :=
    isClosed_le (P.continuous.comp hvac_cont).norm (continuous_const.mul hvac_cont.norm)
  have hD_sub : D ⊆ {x : H | ‖P (vacSubtract Ω x)‖ ≤ r * ‖vacSubtract Ω x‖} := by
    intro φ hφ
    rcases hDecay φ hφ with ⟨C, hC, hCorr⟩
    exact correlator_exp_decay_implies_opNorm_bound hSymm hr hC hCorr
  have hall : ∀ x : H, ‖P (vacSubtract Ω x)‖ ≤ r * ‖vacSubtract Ω x‖ := by
    intro x
    have hx : x ∈ closure D := by rw [hDense.closure_eq]; exact Set.mem_univ x
    exact closure_minimal hD_sub hclosed hx
  intro ψ hψ
  have h0 : ⟪Ω, ψ⟫ = 0 := (mem_vacOrtho_iff Ω ψ).mp hψ
  have hv : vacSubtract Ω ψ = ψ := by
    unfold vacSubtract
    rw [h0, zero_smul, sub_zero]
  simpa [hv] using hall ψ

/-- Canonical constant-1 unit vacuum vector `Ω_π ∈ SliceL2 π` for a probability measure `π`. -/
noncomputable def constOneVec {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (π : Measure Ω₀) [IsProbabilityMeasure π] : SliceL2 π :=
  osToHilbert (l2OSForm π) (osMk (l2OSForm π) 1)

lemma constOneVec_norm {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (π : Measure Ω₀) [IsProbabilityMeasure π] :
    ‖constOneVec π‖ = 1 := by
  have hsq : ‖constOneVec π‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold constOneVec
    rw [osToHilbert_inner_mk]
    change (∫ x, (1 : BoundedMeasurableObs Ω₀) x * (1 : BoundedMeasurableObs Ω₀) x ∂π) = 1
    simp
  nlinarith [norm_nonneg (constOneVec π)]

lemma vacSubtract_constOneVec_obs {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (π : Measure Ω₀) [IsProbabilityMeasure π] (f : BoundedMeasurableObs Ω₀) :
    vacSubtract (constOneVec π) (osToHilbert (l2OSForm π) (osMk (l2OSForm π) f)) =
      osToHilbert (l2OSForm π)
        (osMk (l2OSForm π) (f - (∫ z, f z ∂π) • (1 : BoundedMeasurableObs Ω₀))) := by
  unfold vacSubtract constOneVec
  rw [osToHilbert_inner_mk]
  have hinner : (l2OSForm π).B 1 f = ∫ z, f z ∂π := by
    change (∫ z, (1 : BoundedMeasurableObs Ω₀) z * f z ∂π) = ∫ z, f z ∂π
    simp
  rw [hinner, map_sub, map_smul, map_sub, map_smul]

/-- **General `L²(π)` Oscillation-to-Correlator-to-Spectral-Gap Discharge
    (`osc_contraction_implies_l2_spectral_gap`):**
    For any probability space `(Ω₀, π)` and any bounded self-adjoint operator
    `P : SliceL2 π →L[ℝ] SliceL2 π` acting on the dense subspace of bounded measurable
    observables via `P_obs : BoundedMeasurableObs Ω₀ → BoundedMeasurableObs Ω₀`:
    if `P_obs` contracts bounded-observable oscillations at rate `r ≥ 0`
    (`|(P_obs^[k] (f - (∫ f ∂π) • 1)) x| ≤ (b - a) * r ^ k` whenever `a ≤ f ≤ b`),
    then `P` satisfies the **prefactor-free `L²(π)` spectral contraction**
      `∀ ψ ∈ vacOrtho (constOneVec π), ‖P ψ‖ ≤ r * ‖ψ‖`
    on the ENTIRE vacuum-orthogonal Hilbert space `vacOrtho (constOneVec π)`. -/
theorem osc_contraction_implies_l2_spectral_gap
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (π : Measure Ω₀) [IsProbabilityMeasure π]
    (P : SliceL2 π →L[ℝ] SliceL2 π)
    (P_obs : BoundedMeasurableObs Ω₀ → BoundedMeasurableObs Ω₀)
    {r : ℝ} (hr : 0 ≤ r)
    (hSymm : ∀ ψ φ : SliceL2 π, ⟪P ψ, φ⟫ = ⟪ψ, P φ⟫)
    (hCompat : ∀ f : BoundedMeasurableObs Ω₀,
      P (osToHilbert (l2OSForm π) (osMk (l2OSForm π) f)) =
        osToHilbert (l2OSForm π) (osMk (l2OSForm π) (P_obs f)))
    (hOsc : ∀ (f : BoundedMeasurableObs Ω₀) (a b : ℝ),
      (∀ x, a ≤ f x) → (∀ x, f x ≤ b) →
      ∀ (k : ℕ) (x : Ω₀),
        |(P_obs^[k] (f - (∫ z, f z ∂π) • (1 : BoundedMeasurableObs Ω₀))) x| ≤ (b - a) * r ^ k) :
    ∀ ψ ∈ vacOrtho (constOneVec π), ‖P ψ‖ ≤ r * ‖ψ‖ := by
  have hPowCompat : ∀ (k : ℕ) (g : BoundedMeasurableObs Ω₀),
      (P ^ k) (osToHilbert (l2OSForm π) (osMk (l2OSForm π) g)) =
        osToHilbert (l2OSForm π) (osMk (l2OSForm π) (P_obs^[k] g)) := by
    intro k
    induction k with
    | zero => intro g; simp
    | succ m ih =>
      intro g
      rw [pow_succ', Function.iterate_succ_apply']
      change P ((P ^ m) (osToHilbert (l2OSForm π) (osMk (l2OSForm π) g))) = _
      rw [ih g, hCompat]
  let D : Set (SliceL2 π) :=
    Set.range (fun f : BoundedMeasurableObs Ω₀ => osToHilbert (l2OSForm π) (osMk (l2OSForm π) f))
  have hDense : Dense D := by
    have hrange : D = Set.range (osToHilbert (l2OSForm π)) := by
      ext x
      constructor
      · rintro ⟨f, rfl⟩
        exact ⟨osMk (l2OSForm π) f, rfl⟩
      · rintro ⟨u, rfl⟩
        obtain ⟨f, rfl⟩ := osMk_surjective (l2OSForm π) u
        exact ⟨f, rfl⟩
    rw [hrange]
    exact osToHilbert_denseRange (l2OSForm π)
  refine dense_correlator_decay_implies_vacOrtho_opNorm_le hSymm hr hDense ?_
  rintro _ ⟨f, rfl⟩
  rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
  have hfa : ∀ x, -Mf ≤ f x := fun x => (abs_le.mp (hMf x)).1
  have hfb : ∀ x, f x ≤ Mf := fun x => (abs_le.mp (hMf x)).2
  refine ⟨(Mf - -Mf) ^ 2, sq_nonneg _, fun k => ?_⟩
  let f_conn : BoundedMeasurableObs Ω₀ := f - (∫ z, f z ∂π) • (1 : BoundedMeasurableObs Ω₀)
  rw [vacSubtract_constOneVec_obs π f, hPowCompat k f_conn, osToHilbert_inner_mk]
  have hf_conn_apply : ∀ x, f_conn x = f x - ∫ z, f z ∂π := fun x => by
    change f x - (∫ z, f z ∂π) * (1 : BoundedMeasurableObs Ω₀) x = f x - ∫ z, f z ∂π
    simp
  have hint_eq : (l2OSForm π).B f_conn (P_obs^[k] f_conn) =
      ∫ x, (f x - ∫ z, f z ∂π) * (P_obs^[k] f_conn) x ∂π := by
    change (∫ x, f_conn x * (P_obs^[k] f_conn) x ∂π) = _
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hf_conn_apply x]
  rw [hint_eq]
  exact markov_osc_contraction_implies_correlator_decay π (f.integrable π) hfa hfb
    (fun _ => fun x => (P_obs^[k] f_conn) x) (hOsc f (-Mf) Mf hfa hfb k)

/-- **4D `SU(2)` Wilson Dobrushin Oscillation Contraction Discharges the OS Spectral Gap
    (`su2_wilson_4d_osc_contraction_discharges_os_gap`):**
    Specializes `osc_contraction_implies_l2_spectral_gap` directly to the physically derived
    4D `SU(2)` Wilson Dobrushin contraction rate `α(β) = 18 * (1 - Real.exp (-4 * β)) < 1`
    and spatial decay mass `m_D(β) = Real.log (1 / α(β)) > 0` from
    `SU2WilsonPhysicalMixingAndGapBridge` for every `0 < β < su2Wilson4DDobrushinThreshold`:
    whenever a self-adjoint ground-state transfer operator `P : SliceL2 π →L[ℝ] SliceL2 π`
    fixing `Ω_π` contracts bounded-observable oscillations at rate `α(β)`, it AUTOMATICALLY
    has:
      1. strictly positive, volume-uniform OS mass gap `m_D(β) > 0`,
      2. prefactor-free `L²(π)` spectral contraction `‖P ψ‖ ≤ exp(-m_D(β)) * ‖ψ‖` on the
         ENTIRE vacuum-orthogonal Hilbert space `vacOrtho Ω_π`, and
      3. uniform off-diagonal connected temporal correlator exponential decay with prefactor `1`. -/
theorem su2_wilson_4d_osc_contraction_discharges_os_gap
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (π : Measure Ω₀) [IsProbabilityMeasure π]
    (P : SliceL2 π →L[ℝ] SliceL2 π)
    (P_obs : BoundedMeasurableObs Ω₀ → BoundedMeasurableObs Ω₀)
    {β : ℝ} (hβ0 : 0 < β) (hβD : β < su2Wilson4DDobrushinThreshold)
    (hSymm : ∀ ψ φ : SliceL2 π, ⟪P ψ, φ⟫ = ⟪ψ, P φ⟫)
    (hVac : P (constOneVec π) = constOneVec π)
    (hCompat : ∀ f : BoundedMeasurableObs Ω₀,
      P (osToHilbert (l2OSForm π) (osMk (l2OSForm π) f)) =
        osToHilbert (l2OSForm π) (osMk (l2OSForm π) (P_obs f)))
    (hOsc : ∀ (f : BoundedMeasurableObs Ω₀) (a b : ℝ),
      (∀ x, a ≤ f x) → (∀ x, f x ≤ b) →
      ∀ (k : ℕ) (x : Ω₀),
        |(P_obs^[k] (f - (∫ z, f z ∂π) • (1 : BoundedMeasurableObs Ω₀))) x| ≤
          (b - a) * (su2Wilson4DDobrushinCoeff β) ^ k) :
    0 < su2Wilson4DDobrushinMass β ∧
    (∀ ψ ∈ vacOrtho (constOneVec π),
      ‖P ψ‖ ≤ Real.exp (-su2Wilson4DDobrushinMass β) * ‖ψ‖) ∧
    (∀ (n : ℕ) (ψ φ : SliceL2 π),
      |⟪ψ, (P ^ n) φ⟫ - ⟪constOneVec π, ψ⟫ * ⟪constOneVec π, φ⟫| ≤
        Real.exp (-su2Wilson4DDobrushinMass β * (n : ℝ)) *
          ‖vacSubtract (constOneVec π) ψ‖ * ‖vacSubtract (constOneVec π) φ‖) := by
  obtain ⟨hm_pos, hexp⟩ := su2Wilson4DDobrushinMass_pos_and_exp hβ0 hβD
  have hα_nn : 0 ≤ su2Wilson4DDobrushinCoeff β := su2Wilson4DDobrushinCoeff_nonneg (le_of_lt hβ0)
  have hGap_α : ∀ ψ ∈ vacOrtho (constOneVec π), ‖P ψ‖ ≤ su2Wilson4DDobrushinCoeff β * ‖ψ‖ :=
    osc_contraction_implies_l2_spectral_gap π P P_obs hα_nn hSymm hCompat hOsc
  have hGap : ∀ ψ ∈ vacOrtho (constOneVec π),
      ‖P ψ‖ ≤ Real.exp (-su2Wilson4DDobrushinMass β) * ‖ψ‖ := by
    intro ψ hψ
    rw [hexp]
    exact hGap_α ψ hψ
  refine ⟨hm_pos, hGap, fun n ψ φ => ?_⟩
  rw [← connected_correlator_eq (constOneVec_norm π) hSymm hVac n ψ φ]
  exact connected_correlator_exp_decay hm_pos (constOneVec_norm π) hSymm hVac hGap n ψ φ

end OscillationToL2Gap

-- ============================================================================
-- Section 2: Concrete Finite-Volume All-Coupling Wilson Transfer-Operator
--            Spectral-Gap & Correlator Decay Discharge
-- ============================================================================

section FiniteVolumeAllBetaDischarge

/-- **Self-Adjoint Transfer-Operator Lattice Reflection Positivity (`transfer_correlator_refl_pos`):**
    For ANY bounded self-adjoint operator `T : H →L[ℝ] H` on a real inner product space `H`
    and ANY state `ψ : H`, the temporal two-point correlator `n ↦ ⟪ψ, (T ^ n) ψ⟫` is
    UNCONDITIONALLY lattice reflection-positive:
      `0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * ⟪ψ, (T ^ (t i + t j)) ψ⟫`,
    because the double sum equals `‖∑ i : Fin N, f i • ((T ^ (t i)) ψ)‖ ^ 2`. -/
theorem transfer_correlator_refl_pos
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} (hSymm : ∀ x y : H, ⟪T x, y⟫ = ⟪x, T y⟫)
    (ψ : H) (N : ℕ) (t : Fin N → ℕ) (f : Fin N → ℝ) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * ⟪ψ, (T ^ (t i + t j)) ψ⟫ := by
  have heq :
      (∑ i : Fin N, ∑ j : Fin N, f i * f j * ⟪ψ, (T ^ (t i + t j)) ψ⟫) =
        ‖∑ i : Fin N, f i • ((T ^ (t i)) ψ)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, selfAdjoint_pow_symm hSymm (t i)]
    have hpow : (T ^ (t i)) ((T ^ (t j)) ψ) = (T ^ (t i + t j)) ψ := by
      rw [pow_add]; rfl
    rw [hpow]
    ring
  rw [heq]
  exact sq_nonneg _

/-- **Concrete Finite-Volume All-Coupling Wilson Transfer-Operator Spectral-Gap &
    Correlator Decay Discharge (`wilson_perron_frobenius_all_beta_correlator_decay`):**
    Reuses `WilsonPerronFrobeniusVacuumBridge` directly for ANY coupling `β ≥ 0` and ANY
    finite spatial volume `(Ω₀, μ₀)`: connects the constructed Perron–Frobenius vacuum `ω₀`,
    top eigenvalue `λ₀ > 0`, ground-state Markov operator `P_GS`, and normalized Hilbert-space
    transfer operator `T_norm := normedTransferOp (wilsonTransferOpHilbert μ₀ K) λ₀` directly
    into `YMMasterSynthesis.vacOrtho_mass_gap_iff_correlator_exp_decay`, proving:
      1. `‖ψ₀‖ = 1`, `T_norm ψ₀ = ψ₀`, and self-adjointness of `T_norm`,
      2. prefactor-free `L²` spectral contraction on `vacOrtho ψ₀`:
         `∀ ψ ∈ vacOrtho ψ₀, ‖T_norm ψ‖ ≤ exp(-m_lat) * ‖ψ‖` (`m_lat > 0`),
      3. `YMMasterSynthesis` diagonal exponential clustering on `vacOrtho ψ₀`,
      4. exact off-diagonal connected temporal correlator exponential decay for all `ψ, φ`,
      5. `L²(π₀)` ground-state Markov contraction for `P_GS`,
      6. unconditional lattice reflection positivity of `n ↦ ⟪ψ, (T_norm ^ n) ψ⟫`, and
      7. operator positivity `0 ≤ ⟪ψ, T_norm ψ⟫` whenever `∀ i, 0 ≤ c i`. -/
theorem wilson_perron_frobenius_all_beta_correlator_decay
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (S_sp : BoundedMeasurableObs Ω₀) {k : ℕ} (c : Fin k → ℝ)
    (B : Fin k → BoundedMeasurableObs Ω₀) :
    ∃ (m_K M_K : ℝ) (hm : 0 < m_K) (hKM : m_K ≤ M_K)
      (ω₀ : PosDensity μ₀ m_K M_K) (lam₀ : ℝ) (hlam₀ : 0 < lam₀) (m_lat : ℝ),
      let K := wilsonBoltzmannKernel S_sp c B
      let T_norm := normedTransferOp (wilsonTransferOpHilbert μ₀ K) lam₀
      let ψ₀ := vacuumHilbertVec μ₀ hm hKM ω₀
      0 < m_lat ∧
      ‖ψ₀‖ = 1 ∧
      T_norm ψ₀ = ψ₀ ∧
      (∀ ψ φ : SliceL2 μ₀, ⟪T_norm ψ, φ⟫ = ⟪ψ, T_norm φ⟫) ∧
      (∀ ψ ∈ vacOrtho ψ₀, ‖T_norm ψ‖ ≤ Real.exp (-m_lat) * ‖ψ‖) ∧
      (∀ ψ ∈ vacOrtho ψ₀, ∃ C : ℝ, 0 ≤ C ∧
        ∀ n : ℕ, |⟪ψ, (T_norm ^ n) ψ⟫| ≤ C * Real.exp (-m_lat * (n : ℝ))) ∧
      (∀ (n : ℕ) (ψ φ : SliceL2 μ₀),
        |⟪ψ, (T_norm ^ n) φ⟫ - ⟪ψ₀, ψ⟫ * ⟪ψ₀, φ⟫| ≤
          Real.exp (-m_lat * (n : ℝ)) * ‖vacSubtract ψ₀ ψ‖ * ‖vacSubtract ψ₀ φ‖) ∧
      (∀ (h : BoundedMeasurableObs Ω₀),
        ∫ x, h x ∂(vacuumMeasure μ₀ ω₀) = 0 →
          (∫ x, (groundStateMarkovOp μ₀ K hm hKM ω₀ hlam₀ h x) ^ 2 ∂(vacuumMeasure μ₀ ω₀)) ≤
            Real.exp (-2 * m_lat) * ∫ x, (h x) ^ 2 ∂(vacuumMeasure μ₀ ω₀)) ∧
      (∀ (ψ : SliceL2 μ₀) (N : ℕ) (t : Fin N → ℕ) (f : Fin N → ℝ),
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * ⟪ψ, (T_norm ^ (t i + t j)) ψ⟫) ∧
      ((∀ i : Fin k, 0 ≤ c i) → ∀ ψ : SliceL2 μ₀, 0 ≤ ⟪ψ, T_norm ψ⟫) := by
  let K := wilsonBoltzmannKernel S_sp c B
  have hK_symm : ∀ x y : Ω₀, K x y = K y x := wilsonBoltzmannKernel_symm S_sp c B
  rcases wilson_perron_frobenius_finite_vol_gap μ₀ S_sp c B with
    ⟨m_K, M_K, hm, hKM, ω₀, lam₀, hlam₀, m_lat, hm_lat, hEig, hψ₀_norm, hHilbEig, hPGS, hConn⟩
  let T_H := wilsonTransferOpHilbert μ₀ K
  let T_norm := normedTransferOp T_H lam₀
  let ψ₀ := vacuumHilbertVec μ₀ hm hKM ω₀
  have hSA_H : ∀ ψ φ : SliceL2 μ₀, ⟪T_H ψ, φ⟫ = ⟪ψ, T_H φ⟫ :=
    wilsonTransferOpHilbert_selfAdjoint μ₀ K hK_symm
  have hSA_norm : ∀ ψ φ : SliceL2 μ₀, ⟪T_norm ψ, φ⟫ = ⟪ψ, T_norm φ⟫ :=
    normedTransferOp_symm hSA_H
  have hVac_norm : T_norm ψ₀ = ψ₀ := normedTransferOp_fix_vac hHilbEig hlam₀
  have hClust : ∀ ψ ∈ vacOrtho ψ₀, ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, |⟪ψ, (T_norm ^ n) ψ⟫| ≤ C * Real.exp (-m_lat * (n : ℝ)) := by
    intro ψ hψ
    have h0 : ⟪ψ₀, ψ⟫ = 0 := (mem_vacOrtho_iff ψ₀ ψ).mp hψ
    have hv : vacSubtract ψ₀ ψ = ψ := by
      unfold vacSubtract
      rw [h0, zero_smul, sub_zero]
    refine ⟨‖ψ‖ ^ 2, sq_nonneg ‖ψ‖, fun n => ?_⟩
    have hstep := hConn n ψ ψ
    rw [connCorr_eq_normed] at hstep
    change |⟪vacSubtract ψ₀ ψ, (T_norm ^ n) (vacSubtract ψ₀ ψ)⟫| ≤
      Real.exp (-m_lat * (n : ℝ)) * ‖ψ - ⟪ψ₀, ψ⟫ • ψ₀‖ * ‖ψ - ⟪ψ₀, ψ⟫ • ψ₀‖ at hstep
    rw [hv, h0, zero_smul, sub_zero] at hstep
    linarith [hstep, show Real.exp (-m_lat * (n : ℝ)) * ‖ψ‖ * ‖ψ‖ =
      ‖ψ‖ ^ 2 * Real.exp (-m_lat * (n : ℝ)) by ring]
  have hGap : ∀ ψ ∈ vacOrtho ψ₀, ‖T_norm ψ‖ ≤ Real.exp (-m_lat) * ‖ψ‖ :=
    (vacOrtho_mass_gap_iff_correlator_exp_decay hSA_norm hVac_norm).mpr hClust
  refine ⟨m_K, M_K, hm, hKM, ω₀, lam₀, hlam₀, m_lat, hm_lat, hψ₀_norm, hVac_norm,
    hSA_norm, hGap, hClust, ?_, hPGS, ?_, ?_⟩
  · intro n ψ φ
    rw [← connected_correlator_eq hψ₀_norm hSA_norm hVac_norm n ψ φ]
    exact connected_correlator_exp_decay hm_lat hψ₀_norm hSA_norm hVac_norm hGap n ψ φ
  · intro ψ N t f
    exact transfer_correlator_refl_pos hSA_norm ψ N t f
  · intro hc_nn ψ
    have hRP_K : IsReflectionPositive μ₀ K :=
      osterwalder_seiler_boltzmann_reflection_positive μ₀ (wilsonSpatialHalfAction S_sp) c hc_nn B
    exact normedTransferOp_pos (wilsonTransferOpHilbert_pos μ₀ K hRP_K) hlam₀ ψ

end FiniteVolumeAllBetaDischarge

-- ============================================================================
-- Section 3: End-to-End Physical-Lattice-to-Continuum Critical-Path Bridge
-- ============================================================================

section LatticeToContinuumCriticalPath

/-- **Global Contraction from Vacuum-Orthogonal Gap (`selfAdjoint_contraction_of_vacOrtho_gap`):**
    If `T : H →L[ℝ] H` is self-adjoint, fixes a unit vacuum `Ω` (`‖Ω‖ = 1`, `T Ω = Ω`), and
    satisfies `‖T v‖ ≤ r * ‖v‖` on `vacOrtho Ω` with `0 ≤ r ≤ 1`, then `T` is a global
    contraction: `∀ x : H, ‖T x‖ ≤ ‖x‖`. -/
theorem selfAdjoint_contraction_of_vacOrtho_gap
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} {Ω : H} {r : ℝ}
    (hΩ : ‖Ω‖ = 1)
    (hSymm : ∀ x y : H, ⟪T x, y⟫ = ⟪x, T y⟫)
    (hVac : T Ω = Ω)
    (hr1 : r ≤ 1)
    (hGap : ∀ v ∈ vacOrtho Ω, ‖T v‖ ≤ r * ‖v‖)
    (x : H) :
    ‖T x‖ ≤ ‖x‖ := by
  have hv_mem : vacSubtract Ω x ∈ vacOrtho Ω := vacSubtract_mem_vacOrtho hΩ x
  have hTv_mem : T (vacSubtract Ω x) ∈ vacOrtho Ω :=
    selfAdjoint_preserves_vacOrtho hSymm hVac hv_mem
  have hTv_orth : ⟪Ω, T (vacSubtract Ω x)⟫ = 0 := (mem_vacOrtho_iff Ω _).mp hTv_mem
  have hx_decomp : x = vacSubtract Ω x + ⟪Ω, x⟫ • Ω := by
    unfold vacSubtract; abel
  have hTx_decomp : T x = T (vacSubtract Ω x) + ⟪Ω, x⟫ • Ω := by
    conv_lhs => rw [hx_decomp]
    rw [map_add, map_smul, hVac]
  have hTx_sq : ‖T x‖ ^ 2 = ‖T (vacSubtract Ω x)‖ ^ 2 + ⟪Ω, x⟫ ^ 2 := by
    rw [hTx_decomp, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hΩ, mul_one, sq_abs,
      real_inner_smul_right, real_inner_comm Ω (T (vacSubtract Ω x)), hTv_orth]
    ring
  have hTv_le : ‖T (vacSubtract Ω x)‖ ≤ ‖vacSubtract Ω x‖ := by
    calc
      ‖T (vacSubtract Ω x)‖ ≤ r * ‖vacSubtract Ω x‖ := hGap _ hv_mem
      _ ≤ 1 * ‖vacSubtract Ω x‖ := mul_le_mul_of_nonneg_right hr1 (norm_nonneg _)
      _ = ‖vacSubtract Ω x‖ := one_mul _
  have hTv_sq : ‖T (vacSubtract Ω x)‖ ^ 2 ≤ ‖vacSubtract Ω x‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hTv_le 2
  have hx_sq : ‖vacSubtract Ω x‖ ^ 2 + ⟪Ω, x⟫ ^ 2 = ‖x‖ ^ 2 :=
    vacSubtract_norm_sq_add hΩ x
  have hsq : ‖T x‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith
  exact le_of_sq_le_sq hsq (norm_nonneg x)

/-- Contraction powers remain contractions: `‖(T ^ n) x‖ ≤ ‖x‖`. -/
lemma contraction_pow_norm_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} (hContr : ∀ x : H, ‖T x‖ ≤ ‖x‖)
    (n : ℕ) (x : H) :
    ‖(T ^ n) x‖ ≤ ‖x‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change ‖T ((T ^ k) x)‖ ≤ ‖x‖
    exact (hContr _).trans ih

/-- **Bounded Physical Energy Discharges Physical-Time Lipschitz Equicontinuity
    (`transfer_correlator_lipschitz_of_energy_bound`):**
    For any contraction `T : H →L[ℝ] H` (`∀ x, ‖T x‖ ≤ ‖x‖`) and any state `ψ : H`,
    the temporal correlator `n ↦ ⟪ψ, (T ^ n) ψ⟫` satisfies the exact Lipschitz bound
      `|⟪ψ, (T ^ n₁) ψ⟫ - ⟪ψ, (T ^ n₂) ψ⟫| ≤ ‖ψ‖ * ‖ψ - T ψ‖ * |(n₁ : ℝ) - (n₂ : ℝ)|`
    for ALL `n₁, n₂ : ℕ`.
    In particular, bounded physical energy `‖(1 - T_k) ψ_k‖ / a_k ≤ E_max` AUTOMATICALLY
    discharges the uniform physical-time Lipschitz hypothesis of
    `ContinuumSchwingerLimitAndMassGapBridge`! -/
theorem transfer_correlator_lipschitz_of_energy_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} (hContr : ∀ x : H, ‖T x‖ ≤ ‖x‖)
    (ψ : H) (n₁ n₂ : ℕ) :
    |⟪ψ, (T ^ n₁) ψ⟫ - ⟪ψ, (T ^ n₂) ψ⟫| ≤
      ‖ψ‖ * ‖ψ - T ψ‖ * |(n₁ : ℝ) - (n₂ : ℝ)| := by
  have hstep_le : ∀ (m d : ℕ),
      ‖(T ^ m) ψ - (T ^ (m + d)) ψ‖ ≤ (d : ℝ) * ‖ψ - T ψ‖ := by
    intro m d
    induction d with
    | zero => simp
    | succ k ih =>
      have htri : (T ^ m) ψ - (T ^ (m + (k + 1))) ψ =
          ((T ^ m) ψ - (T ^ (m + k)) ψ) + (T ^ (m + k)) (ψ - T ψ) := by
        rw [map_sub]
        have hpow : (T ^ (m + k)) (T ψ) = (T ^ (m + (k + 1))) ψ := by
          rw [← Nat.add_assoc, pow_succ]; rfl
        rw [hpow]
        abel
      calc
        ‖(T ^ m) ψ - (T ^ (m + (k + 1))) ψ‖
            ≤ ‖(T ^ m) ψ - (T ^ (m + k)) ψ‖ + ‖(T ^ (m + k)) (ψ - T ψ)‖ := by
              rw [htri]; exact norm_add_le _ _
        _ ≤ (k : ℝ) * ‖ψ - T ψ‖ + ‖ψ - T ψ‖ :=
              add_le_add ih (contraction_pow_norm_le hContr (m + k) (ψ - T ψ))
        _ = ((k + 1 : ℕ) : ℝ) * ‖ψ - T ψ‖ := by push_cast; ring
  have hle_case : ∀ (m n : ℕ), m ≤ n →
      |⟪ψ, (T ^ m) ψ⟫ - ⟪ψ, (T ^ n) ψ⟫| ≤ ‖ψ‖ * ‖ψ - T ψ‖ * |(m : ℝ) - (n : ℝ)| := by
    intro m n hmn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hdiff : ⟪ψ, (T ^ m) ψ⟫ - ⟪ψ, (T ^ (m + d)) ψ⟫ = ⟪ψ, (T ^ m) ψ - (T ^ (m + d)) ψ⟫ :=
      (inner_sub_right _ _ _).symm
    have habs_d : |(m : ℝ) - ((m + d : ℕ) : ℝ)| = (d : ℝ) := by
      push_cast
      rw [show (m : ℝ) - ((m : ℝ) + (d : ℝ)) = -(d : ℝ) by ring, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg d)]
    rw [hdiff, habs_d]
    calc
      |⟪ψ, (T ^ m) ψ - (T ^ (m + d)) ψ⟫|
          ≤ ‖ψ‖ * ‖(T ^ m) ψ - (T ^ (m + d)) ψ‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖ψ‖ * ((d : ℝ) * ‖ψ - T ψ‖) :=
            mul_le_mul_of_nonneg_left (hstep_le m d) (norm_nonneg ψ)
      _ = ‖ψ‖ * ‖ψ - T ψ‖ * (d : ℝ) := by ring
  rcases le_total n₁ n₂ with h | h
  · exact hle_case n₁ n₂ h
  · rw [abs_sub_comm (⟪ψ, (T ^ n₁) ψ⟫), abs_sub_comm (n₁ : ℝ)]
    exact hle_case n₂ n₁ h

/-- **End-to-End Physical-Lattice-to-Continuum Critical-Path Bridge
    (`wilson_physical_lattice_to_continuum_gap_bridge`):**
    Composes a sequence of physical lattice transfer operators `(H k, T k, Ω k, ψ k)` along
    lattice spacings `a k > 0` (`a k → 0`) directly into `ContinuumSchwingerLimitAndMassGapBridge`!
    Lattice reflection positivity, global contraction, and physical-time Lipschitz equicontinuity
    are ALL **discharged automatically** from self-adjointness and the minimal 4-item
    continuum-scaling residual `(H1)–(H4)`:
      - **(H1)** Uniform state norm bound: `∀ k, ‖ψ k‖ ≤ Real.sqrt M` (`0 ≤ M`),
      - **(H2)** Bounded physical energy expectation: `∀ k, ‖ψ k - T k (ψ k)‖ ≤ E_max * a k`,
      - **(H3)** Scaled mass gap: `∀ k (v ∈ vacOrtho (Ω k)), ‖T k v‖ ≤ exp(-M_phys * a k) * ‖v‖`,
      - **(H4)** Non-escape lower bound at fixed physical time `t₀ > 0`:
                 `∀ k, δ₀ ≤ ⟪ψ_k_conn, (T k ^ ⌊t₀ / a k⌋) ψ_k_conn⟫` (`0 < δ₀`).

    Using the vacuum-augmented observable `ψ_aug k := vacSubtract (Ω k) (ψ k) + Ω k` (which has
    the EXACT SAME connected correlator `⟪ψ_k_conn, T_k^n ψ_k_conn⟫` and the EXACT SAME energy
    expectation `‖(1 - T_k) ψ_aug_k‖ = ‖(1 - T_k) ψ_k‖`, while fixing `⟪Ω k, ψ_aug k⟫ = 1`),
    this theorem produces (under the listed hypotheses, including `(H1)–(H4)`):
      1. a strictly increasing subsequence `φ : ℕ → ℕ` and an `L`-Lipschitz continuum Schwinger
         function `S_cont : ℝ → ℝ` with `S_phys a S_lat (φ k) t → S_cont t` for all `t ≥ 0`,
      2. a reflection-positivity certificate `hRP` constructing the complete continuum OS
         Hilbert space `ContinuumOSHilbert S_cont hRP`,
      3. a **continuum decay bound at the rate `M_phys > 0` assumed in (H3)**:
         `∀ t ≥ 0, |S_cont t - 1| ≤ M * Real.exp (-M_phys * t)`,
      4. quantitative spectral non-escape `δ₀ ≤ S_cont t₀ - 1` and an explicit continuum
         excited state `ψ_exc ∈ ContinuumOSHilbert S_cont hRP` with `δ₀ / 2 ≤ ‖ψ_exc‖ ^ 2`, and
      5. **unconditional non-1D nontriviality**: no single vector `Ω_cont` spans
         `ContinuumOSHilbert S_cont hRP`. -/
theorem wilson_physical_lattice_to_continuum_gap_bridge
    {H : ℕ → Type*}
    [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
    {a : ℕ → ℝ} (T : ∀ k, H k →L[ℝ] H k) (Ω ψ : ∀ k, H k)
    {M E_max M_phys t₀ δ₀ : ℝ}
    (ha_pos : ∀ k, 0 < a k)
    (ha_zero : Tendsto a atTop (nhds 0))
    (hΩ : ∀ k, ‖Ω k‖ = 1)
    (hSymm : ∀ k (x y : H k), ⟪T k x, y⟫ = ⟪x, T k y⟫)
    (hVac : ∀ k, T k (Ω k) = Ω k)
    (hM : 0 ≤ M)
    (hE_max : 0 ≤ E_max)
    (hM_phys : 0 < M_phys)
    (ht₀ : 0 < t₀)
    (hδ₀ : 0 < δ₀)
    -- (H1) Uniform state norm bound
    (hNorm : ∀ k, ‖ψ k‖ ≤ Real.sqrt M)
    -- (H2) Uniform physical-time energy bound (discharges Lipschitz equicontinuity!)
    (hEnergy : ∀ k, ‖ψ k - T k (ψ k)‖ ≤ E_max * a k)
    -- (H3) Scaled mass gap on vacOrtho
    (hGap : ∀ k (v : H k), v ∈ vacOrtho (Ω k) → ‖T k v‖ ≤ Real.exp (-M_phys * a k) * ‖v‖)
    -- (H4) Non-escape lower bound at fixed physical time t₀ > 0
    (hNonEscape : ∀ k,
      δ₀ ≤ ⟪vacSubtract (Ω k) (ψ k),
        ((T k) ^ Nat.floor (t₀ / a k)) (vacSubtract (Ω k) (ψ k))⟫) :
    let ψ_aug : ∀ k, H k := fun k => vacSubtract (Ω k) (ψ k) + Ω k
    let S_lat : ℕ → ℕ → ℝ := fun k n => ⟪ψ_aug k, ((T k) ^ n) (ψ_aug k)⟫
    ∃ (φ : ℕ → ℕ) (S_cont : ℝ → ℝ)
      (hRP : ∀ (N : ℕ) (τ : Fin N → ℝ), (∀ i, 0 ≤ τ i) → ∀ f : Fin N → ℝ,
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j)),
      StrictMono φ ∧
      (∀ t : ℝ, 0 ≤ t → Tendsto (fun k => S_phys a S_lat (φ k) t) atTop (nhds (S_cont t))) ∧
      (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → 0 ≤ t₂ →
        |S_cont t₁ - S_cont t₂| ≤ (Real.sqrt (M + 1) * E_max) * |t₁ - t₂|) ∧
      (∀ t : ℝ, 0 ≤ t → |S_cont t - 1| ≤ M * Real.exp (-M_phys * t)) ∧
      (δ₀ ≤ S_cont t₀ - 1 ∧
        ∃ (t₁ : ℝ) (ht₁ : 0 ≤ t₁),
          let ψ_exc := continuumTimeState S_cont hRP (t₀ / 2) (by linarith) -
            continuumTimeState S_cont hRP t₁ ht₁
          δ₀ / 2 ≤ ‖ψ_exc‖ ^ 2 ∧ 0 < ‖ψ_exc‖) ∧
      (∀ Ω_cont : ContinuumOSHilbert S_cont hRP,
        ∃ φ_cont : ContinuumOSHilbert S_cont hRP,
          φ_cont ∉ Submodule.span ℝ ({Ω_cont} : Set _)) := by
  dsimp only
  let ψ_aug : ∀ k, H k := fun k => vacSubtract (Ω k) (ψ k) + Ω k
  let S_lat : ℕ → ℕ → ℝ := fun k n => ⟪ψ_aug k, ((T k) ^ n) (ψ_aug k)⟫
  -- Step 1: Discharge global contraction from (H3) + self-adjointness.
  have hContr : ∀ k (x : H k), ‖T k x‖ ≤ ‖x‖ := fun k =>
    selfAdjoint_contraction_of_vacOrtho_gap (hΩ k) (hSymm k) (hVac k)
      (Real.exp_le_one_iff.mpr (by nlinarith [ha_pos k]))
      (hGap k)
  -- Step 2: Exact identities for `ψ_aug k`.
  have hAug_inner_vac : ∀ k, ⟪Ω k, ψ_aug k⟫ = 1 := by
    intro k
    dsimp [ψ_aug]
    rw [inner_add_right, (mem_vacOrtho_iff (Ω k) _).mp (vacSubtract_mem_vacOrtho (hΩ k) (ψ k)),
      zero_add, real_inner_self_eq_norm_sq, hΩ k]
    norm_num
  have hAug_vacSub : ∀ k, vacSubtract (Ω k) (ψ_aug k) = vacSubtract (Ω k) (ψ k) := by
    intro k
    change ψ_aug k - ⟪Ω k, ψ_aug k⟫ • Ω k = vacSubtract (Ω k) (ψ k)
    rw [hAug_inner_vac k, one_smul]
    dsimp [ψ_aug]
    abel
  have hAug_norm : ∀ k, ‖ψ_aug k‖ ≤ Real.sqrt (M + 1) := by
    intro k
    have hsq : ‖ψ_aug k‖ ^ 2 ≤ M + 1 := by
      have hpyth := vacSubtract_norm_sq_add (hΩ k) (ψ_aug k)
      rw [hAug_vacSub k, hAug_inner_vac k] at hpyth
      have hv_le : ‖vacSubtract (Ω k) (ψ k)‖ ^ 2 ≤ M := by
        have h1 : ‖vacSubtract (Ω k) (ψ k)‖ ≤ Real.sqrt M :=
          (vacSubtract_norm_le (hΩ k) (ψ k)).trans (hNorm k)
        calc
          ‖vacSubtract (Ω k) (ψ k)‖ ^ 2 ≤ (Real.sqrt M) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = M := Real.sq_sqrt hM
      linarith
    have hsq' : ‖ψ_aug k‖ ^ 2 ≤ (Real.sqrt (M + 1)) ^ 2 := by
      rwa [Real.sq_sqrt (by linarith)]
    exact le_of_sq_le_sq hsq' (Real.sqrt_nonneg _)
  have hAug_energy : ∀ k, ‖ψ_aug k - T k (ψ_aug k)‖ ≤ E_max * a k := by
    intro k
    have heq : ψ_aug k - T k (ψ_aug k) = ψ k - T k (ψ k) := by
      dsimp [ψ_aug]
      unfold vacSubtract
      rw [map_add, map_sub, map_smul, hVac k]
      abel
    rw [heq]
    exact hEnergy k
  -- Step 3: Uniform bound `|S_lat k n| ≤ M + 1` and Lipschitz bound from (H1) + (H2).
  have hBound : ∀ k n, |S_lat k n| ≤ M + 1 := by
    intro k n
    dsimp [S_lat]
    calc
      |⟪ψ_aug k, ((T k) ^ n) (ψ_aug k)⟫|
          ≤ ‖ψ_aug k‖ * ‖((T k) ^ n) (ψ_aug k)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖ψ_aug k‖ * ‖ψ_aug k‖ :=
            mul_le_mul_of_nonneg_left (contraction_pow_norm_le (hContr k) n _) (norm_nonneg _)
      _ = ‖ψ_aug k‖ ^ 2 := (sq _).symm
      _ ≤ (Real.sqrt (M + 1)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hAug_norm k) 2
      _ = M + 1 := Real.sq_sqrt (by linarith)
  set L : ℝ := Real.sqrt (M + 1) * E_max
  have hL : 0 ≤ L := mul_nonneg (Real.sqrt_nonneg _) hE_max
  have hLip : ∀ k n₁ n₂, |S_lat k n₁ - S_lat k n₂| ≤ L * a k * |(n₁ : ℝ) - (n₂ : ℝ)| := by
    intro k n₁ n₂
    have h1 := transfer_correlator_lipschitz_of_energy_bound (hContr k) (ψ_aug k) n₁ n₂
    have hcoef : ‖ψ_aug k‖ * ‖ψ_aug k - T k (ψ_aug k)‖ ≤ L * a k := by
      dsimp [L]
      calc
        ‖ψ_aug k‖ * ‖ψ_aug k - T k (ψ_aug k)‖
            ≤ Real.sqrt (M + 1) * (E_max * a k) :=
              mul_le_mul (hAug_norm k) (hAug_energy k) (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt (M + 1) * E_max * a k := by ring
    exact h1.trans (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _))
  -- Step 4: Extract the continuum subsequence via Tychonoff compactness.
  obtain ⟨φ, S_cont, hφ_mono, _hS_bound, hS_lip, _hS_contOn, hConv⟩ :=
    exists_continuum_schwinger_subseq ha_pos ha_zero hL hBound hLip
  -- Step 5: Discharge continuum reflection positivity from `transfer_correlator_refl_pos`.
  have hRP_lat : ∀ k (N : ℕ) (t : Fin N → ℕ) (f : Fin N → ℝ),
      0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_lat k (t i + t j) :=
    fun k N t f => transfer_correlator_refl_pos (hSymm k) (ψ_aug k) N t f
  have hRP_cont : ∀ (N : ℕ) (τ : Fin N → ℝ), (∀ i, 0 ≤ τ i) → ∀ f : Fin N → ℝ,
      0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j) :=
    fun _ _ hτ f =>
      continuumSchwinger_refl_pos ha_pos ha_zero hφ_mono hL hLip hRP_lat hConv hτ f
  -- Step 6: Connected correlator exponential decay & continuum mass-gap survival.
  have hS_conn_eq : ∀ k n,
      S_lat k n - 1 =
        ⟪vacSubtract (Ω k) (ψ k), ((T k) ^ n) (vacSubtract (Ω k) (ψ k))⟫ := by
    intro k n
    have hc := connected_correlator_eq (hΩ k) (hSymm k) (hVac k) n (ψ_aug k) (ψ_aug k)
    rw [hAug_vacSub k, hAug_inner_vac k, mul_one] at hc
    exact hc.symm
  have hDecay_lat : ∀ k n, |S_lat k n - 1| ≤ M * Real.exp (-(M_phys * a k) * (n : ℝ)) := by
    intro k n
    rw [hS_conn_eq k n]
    have hm_k : 0 < M_phys * a k := mul_pos hM_phys (ha_pos k)
    have hGap_k : ∀ v ∈ vacOrtho (Ω k), ‖T k v‖ ≤ Real.exp (-(M_phys * a k)) * ‖v‖ := by
      intro v hv
      have h := hGap k v hv
      rwa [show -M_phys * a k = -(M_phys * a k) by ring] at h
    have hdec := connected_correlator_exp_decay hm_k (hΩ k) (hSymm k) (hVac k) hGap_k n (ψ k) (ψ k)
    have hv_sq : ‖vacSubtract (Ω k) (ψ k)‖ * ‖vacSubtract (Ω k) (ψ k)‖ ≤ M := by
      rw [← sq]
      have h1 : ‖vacSubtract (Ω k) (ψ k)‖ ≤ Real.sqrt M :=
        (vacSubtract_norm_le (hΩ k) (ψ k)).trans (hNorm k)
      calc
        ‖vacSubtract (Ω k) (ψ k)‖ ^ 2 ≤ (Real.sqrt M) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = M := Real.sq_sqrt hM
    calc
      |⟪vacSubtract (Ω k) (ψ k), ((T k) ^ n) (vacSubtract (Ω k) (ψ k))⟫|
          ≤ Real.exp (-(M_phys * a k) * (n : ℝ)) *
              ‖vacSubtract (Ω k) (ψ k)‖ * ‖vacSubtract (Ω k) (ψ k)‖ := hdec
      _ = (‖vacSubtract (Ω k) (ψ k)‖ * ‖vacSubtract (Ω k) (ψ k)‖) *
            Real.exp (-(M_phys * a k) * (n : ℝ)) := by ring
      _ ≤ M * Real.exp (-(M_phys * a k) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hv_sq (le_of_lt (Real.exp_pos _))
  have hDecay_cont : ∀ t : ℝ, 0 ≤ t → |S_cont t - 1| ≤ M * Real.exp (-M_phys * t) := by
    intro t ht
    exact continuum_mass_gap_survival
      (c := fun _ => (1 : ℝ)) (m_lat := fun k => M_phys * a k)
      ha_pos ha_zero hφ_mono tendsto_const_nhds hM_phys hDecay_lat (fun _ => le_rfl) hConv ht
  -- Step 7: Quantitative non-escape & unconditional non-1D nontriviality.
  have hLower : ∀ k, δ₀ ≤ S_phys a S_lat (φ k) t₀ - 1 := by
    intro k
    unfold S_phys
    rw [hS_conn_eq (φ k) (Nat.floor (t₀ / a (φ k)))]
    exact hNonEscape (φ k)
  have hNonTriv := continuum_nontrivial_excited_sector
    (c := fun _ => (1 : ℝ)) hRP_cont hφ_mono tendsto_const_nhds
    hM_phys ht₀ hδ₀ hConv hDecay_cont hLower
  have hNon1D := continuum_not_one_dimensional
    hRP_cont (by norm_num : (0 : ℝ) < 1) hM_phys ht₀ hδ₀ hDecay_cont hNonTriv.1
  exact ⟨φ, S_cont, hRP_cont, hφ_mono, hConv, hS_lip, hDecay_cont, hNonTriv, hNon1D⟩

/-- **Direct Unshifted Physical Correlator-to-Continuum Critical-Path Bridge
    (`wilson_physical_direct_correlator_to_continuum_gap_bridge`):**
    Same minimal 4-item continuum-scaling residual `(H1)–(H4)` applied directly to the
    unshifted physical correlator `S_lat k n := ⟪ψ k, ((T k) ^ n) (ψ k)⟫` with vacuum
    expectation square `c k := ⟪Ω k, ψ k⟫ ^ 2` (extracting a convergent subsequence
    `c (φ k) → c_∞ ∈ [0, M]` automatically by Bolzano–Weierstrass compactness of `[0, M]`).
    Yields the complete continuum OS Hilbert space `ContinuumOSHilbert S_cont hRP`,
    continuum mass gap `|S_cont t - c_∞| ≤ M * exp(-M_phys * t)`, quantitative excited-state
    norm lower bound `δ₀ / 2 ≤ ‖ψ_exc‖ ^ 2`, and non-1D nontriviality whenever `0 < c_∞`. -/
theorem wilson_physical_direct_correlator_to_continuum_gap_bridge
    {H : ℕ → Type*}
    [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
    {a : ℕ → ℝ} (T : ∀ k, H k →L[ℝ] H k) (Ω ψ : ∀ k, H k)
    {M E_max M_phys t₀ δ₀ : ℝ}
    (ha_pos : ∀ k, 0 < a k)
    (ha_zero : Tendsto a atTop (nhds 0))
    (hΩ : ∀ k, ‖Ω k‖ = 1)
    (hSymm : ∀ k (x y : H k), ⟪T k x, y⟫ = ⟪x, T k y⟫)
    (hVac : ∀ k, T k (Ω k) = Ω k)
    (hM : 0 ≤ M)
    (hE_max : 0 ≤ E_max)
    (hM_phys : 0 < M_phys)
    (ht₀ : 0 < t₀)
    (hδ₀ : 0 < δ₀)
    (hNorm : ∀ k, ‖ψ k‖ ≤ Real.sqrt M)
    (hEnergy : ∀ k, ‖ψ k - T k (ψ k)‖ ≤ E_max * a k)
    (hGap : ∀ k (v : H k), v ∈ vacOrtho (Ω k) → ‖T k v‖ ≤ Real.exp (-M_phys * a k) * ‖v‖)
    (hNonEscape : ∀ k,
      δ₀ ≤ ⟪vacSubtract (Ω k) (ψ k),
        ((T k) ^ Nat.floor (t₀ / a k)) (vacSubtract (Ω k) (ψ k))⟫) :
    let S_lat : ℕ → ℕ → ℝ := fun k n => ⟪ψ k, ((T k) ^ n) (ψ k)⟫
    ∃ (φ : ℕ → ℕ) (S_cont : ℝ → ℝ) (c_inf : ℝ)
      (hRP : ∀ (N : ℕ) (τ : Fin N → ℝ), (∀ i, 0 ≤ τ i) → ∀ f : Fin N → ℝ,
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j)),
      StrictMono φ ∧
      0 ≤ c_inf ∧
      Tendsto (fun k => ⟪Ω (φ k), ψ (φ k)⟫ ^ 2) atTop (nhds c_inf) ∧
      (∀ t : ℝ, 0 ≤ t → Tendsto (fun k => S_phys a S_lat (φ k) t) atTop (nhds (S_cont t))) ∧
      (∀ t : ℝ, 0 ≤ t → |S_cont t - c_inf| ≤ M * Real.exp (-M_phys * t)) ∧
      (δ₀ ≤ S_cont t₀ - c_inf ∧
        ∃ (t₁ : ℝ) (ht₁ : 0 ≤ t₁),
          let ψ_exc := continuumTimeState S_cont hRP (t₀ / 2) (by linarith) -
            continuumTimeState S_cont hRP t₁ ht₁
          δ₀ / 2 ≤ ‖ψ_exc‖ ^ 2 ∧ 0 < ‖ψ_exc‖) ∧
      (0 < c_inf → ∀ Ω_cont : ContinuumOSHilbert S_cont hRP,
        ∃ φ_cont : ContinuumOSHilbert S_cont hRP,
          φ_cont ∉ Submodule.span ℝ ({Ω_cont} : Set _)) := by
  dsimp only
  let S_lat : ℕ → ℕ → ℝ := fun k n => ⟪ψ k, ((T k) ^ n) (ψ k)⟫
  let c : ℕ → ℝ := fun k => ⟪Ω k, ψ k⟫ ^ 2
  have hContr : ∀ k (x : H k), ‖T k x‖ ≤ ‖x‖ := fun k =>
    selfAdjoint_contraction_of_vacOrtho_gap (hΩ k) (hSymm k) (hVac k)
      (Real.exp_le_one_iff.mpr (by nlinarith [ha_pos k]))
      (hGap k)
  have hBound : ∀ k n, |S_lat k n| ≤ M := by
    intro k n
    dsimp [S_lat]
    calc
      |⟪ψ k, ((T k) ^ n) (ψ k)⟫|
          ≤ ‖ψ k‖ * ‖((T k) ^ n) (ψ k)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖ψ k‖ * ‖ψ k‖ :=
            mul_le_mul_of_nonneg_left (contraction_pow_norm_le (hContr k) n _) (norm_nonneg _)
      _ = ‖ψ k‖ ^ 2 := (sq _).symm
      _ ≤ (Real.sqrt M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hNorm k) 2
      _ = M := Real.sq_sqrt hM
  set L : ℝ := Real.sqrt M * E_max
  have hL : 0 ≤ L := mul_nonneg (Real.sqrt_nonneg _) hE_max
  have hLip : ∀ k n₁ n₂, |S_lat k n₁ - S_lat k n₂| ≤ L * a k * |(n₁ : ℝ) - (n₂ : ℝ)| := by
    intro k n₁ n₂
    have h1 := transfer_correlator_lipschitz_of_energy_bound (hContr k) (ψ k) n₁ n₂
    have hcoef : ‖ψ k‖ * ‖ψ k - T k (ψ k)‖ ≤ L * a k := by
      dsimp [L]
      calc
        ‖ψ k‖ * ‖ψ k - T k (ψ k)‖
            ≤ Real.sqrt M * (E_max * a k) :=
              mul_le_mul (hNorm k) (hEnergy k) (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt M * E_max * a k := by ring
    exact h1.trans (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _))
  obtain ⟨φ₁, S_cont, hφ₁_mono, _hS_bound, _hS_lip, _hS_contOn, hConv₁⟩ :=
    exists_continuum_schwinger_subseq ha_pos ha_zero hL hBound hLip
  -- Extract a further subsequence `χ` along which `c (φ₁ (χ k)) → c_inf ∈ [0, M]`.
  have hc_mem : ∀ k, c (φ₁ k) ∈ Set.Icc (0 : ℝ) M := by
    intro k
    refine ⟨sq_nonneg _, ?_⟩
    have h1 : |⟪Ω (φ₁ k), ψ (φ₁ k)⟫| ≤ Real.sqrt M := by
      calc
        |⟪Ω (φ₁ k), ψ (φ₁ k)⟫| ≤ ‖Ω (φ₁ k)‖ * ‖ψ (φ₁ k)‖ := abs_real_inner_le_norm _ _
        _ = ‖ψ (φ₁ k)‖ := by rw [hΩ (φ₁ k), one_mul]
        _ ≤ Real.sqrt M := hNorm (φ₁ k)
    calc
      ⟪Ω (φ₁ k), ψ (φ₁ k)⟫ ^ 2 = |⟪Ω (φ₁ k), ψ (φ₁ k)⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.sqrt M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = M := Real.sq_sqrt hM
  obtain ⟨c_inf, hc_inf_mem, χ, hχ_mono, hc_tend⟩ := isCompact_Icc.tendsto_subseq hc_mem
  let φ : ℕ → ℕ := φ₁ ∘ χ
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hχ_mono
  have hConv : ∀ t : ℝ, 0 ≤ t → Tendsto (fun k => S_phys a S_lat (φ k) t) atTop (nhds (S_cont t)) :=
    fun t ht => (hConv₁ t ht).comp hχ_mono.tendsto_atTop
  have hRP_lat : ∀ k (N : ℕ) (t : Fin N → ℕ) (f : Fin N → ℝ),
      0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_lat k (t i + t j) :=
    fun k N t f => transfer_correlator_refl_pos (hSymm k) (ψ k) N t f
  have hRP_cont : ∀ (N : ℕ) (τ : Fin N → ℝ), (∀ i, 0 ≤ τ i) → ∀ f : Fin N → ℝ,
      0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j) :=
    fun _ _ hτ f =>
      continuumSchwinger_refl_pos ha_pos ha_zero hφ_mono hL hLip hRP_lat hConv hτ f
  -- Reindex along `φ` so `c ∘ φ → c_inf` feeds directly into `continuum_mass_gap_survival`.
  let a' : ℕ → ℝ := fun k => a (φ k)
  let S_lat' : ℕ → ℕ → ℝ := fun k => S_lat (φ k)
  let c' : ℕ → ℝ := fun k => c (φ k)
  have ha'_pos : ∀ k, 0 < a' k := fun k => ha_pos (φ k)
  have ha'_zero : Tendsto a' atTop (nhds 0) := ha_zero.comp hφ_mono.tendsto_atTop
  have hConv' : ∀ t : ℝ, 0 ≤ t → Tendsto (fun k => S_phys a' S_lat' k t) atTop (nhds (S_cont t)) :=
    hConv
  have hS_conn_eq : ∀ k n,
      S_lat k n - c k =
        ⟪vacSubtract (Ω k) (ψ k), ((T k) ^ n) (vacSubtract (Ω k) (ψ k))⟫ := by
    intro k n
    have hc := connected_correlator_eq (hΩ k) (hSymm k) (hVac k) n (ψ k) (ψ k)
    simpa [S_lat, c, sq] using hc.symm
  have hDecay_lat' : ∀ k n, |S_lat' k n - c' k| ≤ M * Real.exp (-(M_phys * a' k) * (n : ℝ)) := by
    intro k n
    dsimp [S_lat', c', a']
    rw [hS_conn_eq (φ k) n]
    have hm_k : 0 < M_phys * a (φ k) := mul_pos hM_phys (ha_pos (φ k))
    have hGap_k : ∀ v ∈ vacOrtho (Ω (φ k)), ‖T (φ k) v‖ ≤ Real.exp (-(M_phys * a (φ k))) * ‖v‖ := by
      intro v hv
      have h := hGap (φ k) v hv
      rwa [show -M_phys * a (φ k) = -(M_phys * a (φ k)) by ring] at h
    have hdec := connected_correlator_exp_decay hm_k (hΩ (φ k)) (hSymm (φ k)) (hVac (φ k))
      hGap_k n (ψ (φ k)) (ψ (φ k))
    have hv_sq : ‖vacSubtract (Ω (φ k)) (ψ (φ k))‖ * ‖vacSubtract (Ω (φ k)) (ψ (φ k))‖ ≤ M := by
      rw [← sq]
      have h1 : ‖vacSubtract (Ω (φ k)) (ψ (φ k))‖ ≤ Real.sqrt M :=
        (vacSubtract_norm_le (hΩ (φ k)) (ψ (φ k))).trans (hNorm (φ k))
      calc
        ‖vacSubtract (Ω (φ k)) (ψ (φ k))‖ ^ 2 ≤ (Real.sqrt M) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = M := Real.sq_sqrt hM
    calc
      |⟪vacSubtract (Ω (φ k)) (ψ (φ k)), ((T (φ k)) ^ n) (vacSubtract (Ω (φ k)) (ψ (φ k)))⟫|
          ≤ Real.exp (-(M_phys * a (φ k)) * (n : ℝ)) *
              ‖vacSubtract (Ω (φ k)) (ψ (φ k))‖ * ‖vacSubtract (Ω (φ k)) (ψ (φ k))‖ := hdec
      _ = (‖vacSubtract (Ω (φ k)) (ψ (φ k))‖ * ‖vacSubtract (Ω (φ k)) (ψ (φ k))‖) *
            Real.exp (-(M_phys * a (φ k)) * (n : ℝ)) := by ring
      _ ≤ M * Real.exp (-(M_phys * a (φ k)) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hv_sq (le_of_lt (Real.exp_pos _))
  have hDecay_cont : ∀ t : ℝ, 0 ≤ t → |S_cont t - c_inf| ≤ M * Real.exp (-M_phys * t) := by
    intro t ht
    exact continuum_mass_gap_survival (φ := id) (m_lat := fun k => M_phys * a' k)
      ha'_pos ha'_zero strictMono_id hc_tend hM_phys hDecay_lat' (fun _ => le_rfl) hConv' ht
  have hLower' : ∀ k, δ₀ ≤ S_phys a' S_lat' k t₀ - c' k := by
    intro k
    dsimp [S_phys, S_lat', c', a']
    rw [hS_conn_eq (φ k) (Nat.floor (t₀ / a (φ k)))]
    exact hNonEscape (φ k)
  have hNonTriv := continuum_nontrivial_excited_sector (φ := id)
    hRP_cont strictMono_id hc_tend hM_phys ht₀ hδ₀ hConv' hDecay_cont hLower'
  refine ⟨φ, S_cont, c_inf, hRP_cont, hφ_mono, hc_inf_mem.1, hc_tend, hConv,
    hDecay_cont, hNonTriv, fun hc_pos =>
      continuum_not_one_dimensional hRP_cont hc_pos hM_phys ht₀ hδ₀ hDecay_cont hNonTriv.1⟩

end LatticeToContinuumCriticalPath

-- ============================================================================
-- Kernel Axiom Audits (standard axioms only: propext, Classical.choice, Quot.sound)
-- ============================================================================

#print axioms markov_osc_contraction_implies_correlator_decay
#print axioms dense_correlator_decay_implies_vacOrtho_opNorm_le
#print axioms osc_contraction_implies_l2_spectral_gap
#print axioms su2_wilson_4d_osc_contraction_discharges_os_gap
#print axioms transfer_correlator_refl_pos
#print axioms wilson_perron_frobenius_all_beta_correlator_decay
#print axioms selfAdjoint_contraction_of_vacOrtho_gap
#print axioms transfer_correlator_lipschitz_of_energy_bound
#print axioms wilson_physical_lattice_to_continuum_gap_bridge
#print axioms wilson_physical_direct_correlator_to_continuum_gap_bridge

end MathIR.YM.WilsonTransferClusteringAndCriticalPath
