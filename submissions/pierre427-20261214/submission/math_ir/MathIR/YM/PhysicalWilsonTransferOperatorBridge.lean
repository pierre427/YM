/-
  MathIR/YM/PhysicalWilsonTransferOperatorBridge.lean
  ---------------------------------------------------
  Physical 4D `SU(2)` Wilson Reflection Positivity, Time-Slice Transfer Operator,
  and Uniform-in-Volume Connected Correlation Decay (Constructive YM Priority C).

  What IS formally proved in this module (Lean 4.32.0 + Mathlib, zero `sorryAx`,
  zero custom axioms, standard axioms `propext`, `Classical.choice`, `Quot.sound` only):
    1. **Exact 4-Channel Quaternion Factorization of Time-Crossing `SU(2)` Wilson Plaquettes:**
       - Unit-quaternion representation `SU2Quat := { q : Fin 4 → ℝ // ∑ α : Fin 4, (q α) ^ 2 = 1 }`
         and spatial time-slice gauge configuration space `SliceConfig M := Fin M → SU2Quat`
         (temporal gauge: all temporal links gauge-fixed to identity `1 ∈ SU(2)`).
       - Exact quaternion multiplication identity (`quatMul_conj_zero`):
         `(quatMul u (quatConj v)) 0 = ∑ α : Fin 4, u α * v α`, showing that the
         normalized character `(1/2) Re Tr(U_i V_i⁻¹)` of each time-crossing `SU(2)`
         plaquette is the exact `ℝ⁴` inner product of unit quaternions.
       - Unit-sphere coordinate bound (`su2Quat_coord_abs_le_one`: `|q.1 α| ≤ 1`) and
         sharp unit-sphere inner-product bound (`su2Quat_inner_abs_le_one`:
         `|∑ α : Fin 4, u.1 α * v.1 α| ≤ 1`).
       - Exact `4 * M`-channel factorization (`wilsonKernel_eq_boltzmannKernel`) of the
         physical Wilson time-crossing Boltzmann weight
         `wilsonKernel β S_spatial U V := exp (S_spatial U + S_spatial V + β * ∑ i, ∑ α, (U i).1 α * (V i).1 α)`
         into `OsterwalderSeiler.boltzmannKernel (-S_spatial) (fun _ => β) wilsonChannel`.
       - **Physical `SU(2)` Reflection Positivity (`wilsonKernel_reflection_positive`):**
         for any `β ≥ 0`, finite reference measure `μ` on `SliceConfig M`, and bounded
         measurable spatial action `S_spatial`, `wilsonKernel β S_spatial` is reflection
         positive on all of `BoundedMeasurableObs (SliceConfig M)`, proved by directly
         instantiating `OsterwalderSeiler.osterwalder_seiler_boltzmann_reflection_positive`
         on the `4 * M` unit-quaternion coordinate channels.
    2. **Actual Physical Wilson Transfer Operator `wilsonTransferOp` & `OSForm` Instantiation:**
       - Bounded measurable kernel packaging `wilsonKernelBM` with sharp uniform bound
         `wilsonKernel_abs_le`: `|wilsonKernel β S_spatial U V| ≤ exp (2 * M_sp + β * M)`.
       - Actual linear transfer operator
         `wilsonTransferOp μ β S_spatial : BoundedMeasurableObs (SliceConfig M) →ₗ[ℝ] BoundedMeasurableObs (SliceConfig M)`
         defined by `(wilsonTransferOp μ β S_spatial f) U := ∫ V, wilsonKernel β S_spatial U V * f V ∂μ`,
         with measurability and uniform boundedness proved directly.
       - Exact pairing identity (`l2Inner_wilsonTransferOp_eq_osKernelPairing`):
         `l2Inner μ f (wilsonTransferOp μ β S_spatial g) = osKernelPairing μ (wilsonKernel β S_spatial) f g`.
       - **Self-adjointness in `L²(μ)` (`wilsonTransferOp_selfAdjoint`):**
         `l2Inner μ f (T g) = l2Inner μ (T f) g` via Fubini (`osKernelPairing_symm`) and
         kernel symmetry `wilsonKernel_symm`.
       - **Positivity in `L²(μ)` (`wilsonTransferOp_pos`):**
         `0 ≤ l2Inner μ f (T f)` directly from `wilsonKernel_reflection_positive`.
       - **`L²` Operator-Norm Bounds (`wilsonTransferOp_l2Norm_le`,
         `wilsonTransferOpNorm_l2Norm_le`)** from integral Cauchy–Schwarz, plus
         **Schur's Test `L²` Contraction (`symmNonnegKernelOp_l2Norm_le_of_rowSum`)**
         giving exact `L²` contraction `‖T_K f‖₂ ≤ C * ‖f‖₂` when `∀ U, ∫ V, K U V ∂μ ≤ C`.
       - **Direct Instantiation of `OSHilbertCompletion.OSForm` (`wilsonOSForm`):**
         constructs the concrete `OSForm (BoundedMeasurableObs (SliceConfig M))` directly
         from `wilsonKernel β S_spatial`, with verified `CompleteSpace` and
         `InnerProductSpace ℝ` instances on `OSHilbert (wilsonOSForm ...)` reproducing
         `l2Inner μ F (wilsonTransferOp μ β S_spatial G)` (`wilsonOSForm_hilbert_inner_mk`),
         plus the `L²(μ)` Hilbert completion `OSHilbert (l2OSForm μ)` and bounded
         self-adjoint Hilbert lift `wilsonTransferOpHilbert`.
    3. **Physical Uniform-in-Volume Connected Correlation Decay from Spectral Gap:**
       - Vacuum-orthogonality invariance (`vacOrthoObs_invariant`) and spectral-gap
         iteration (`transferOp_pow_l2Norm_le`) for any `L²(μ_stat)`-symmetric transfer
         operator fixing `1` with `‖T_norm f‖₂ ≤ λ₁ * ‖f‖₂` on `{f | ∫ f ∂μ_stat = 0}`.
       - **Euclidean Temporal Connected Correlation Decay
         (`connected_correlator_decay_of_spectral_gap`,
          `connected_correlator_exp_decay_of_spectral_gap`):**
         `|⟨f, T_norm^t g⟩| ≤ λ₁^t * ‖f‖₂ * ‖g‖₂ = exp(-m_lat * t) * ‖f‖₂ * ‖g‖₂`
         with `m_lat = -Real.log λ₁ > 0`, and full vacuum-subtracted connected correlator
         bound on probability measures (`connected_twoPoint_exp_decay`).
       - **Uniform-in-Volume Lattice Decay, conditional on an assumed uniform `λ₁ < 1`
         (`uniform_volume_connected_correlator_exp_decay`):**
         for any family of spatial lattice volumes `M_vol : ℕ → ℕ`, a volume-uniform
         spectral-gap constant `0 < λ₁ < 1` yields a strictly positive volume-independent
         lattice mass gap `m_lat = -Real.log λ₁ > 0` across all volumes `L : ℕ`.
       - Direct bridge to `OSHilbertCompletion.osHilbert_connected_correlator_exp_decay`
         (`wilsonTransferOpHilbert_connected_correlator_exp_decay`).

  `what_it_does_not_establish`:
    - Does NOT construct the normalized Haar measure on `SU(2)` or prove the existence
      of a volume-uniform spectral gap `λ₁ < 1` for 4D `SU(2)` Wilson lattice gauge theory
      at weak coupling (`β → ∞`).
    - Does NOT prove the thermodynamic limit (`M → ∞`) or continuum limit (`a ↓ 0`) of
      the lattice transfer operator or verify Euclidean invariance (OS-2).
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MathIR.YM.OSHilbertCompletionBridge
import MathIR.YM.OsterwalderSeilerReflectionPositivityBridge

open scoped BigOperators RealInnerProductSpace ENNReal
open MeasureTheory Filter Topology
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.OsterwalderSeiler

namespace MathIR.YM.PhysicalWilsonTransferOperator

-- ============================================================================
-- 1. Exact 4-Channel Quaternion Factorization of Time-Crossing SU(2) Plaquettes
-- ============================================================================

section SU2QuaternionPlaquettes

/-- Unit quaternion in `S³ ≅ SU(2)` represented by its four real coordinates
    `(q₀, q₁, q₂, q₃) ∈ ℝ⁴` with `∑ α : Fin 4, (q α)² = 1`. -/
abbrev SU2Quat : Type :=
  { q : Fin 4 → ℝ // ∑ α : Fin 4, (q α) ^ 2 = 1 }

/-- Spatial time-slice gauge configuration of `M` spatial `SU(2)` links
    (in temporal gauge, where temporal links are gauge-fixed to identity `1 ∈ SU(2)`). -/
abbrev SliceConfig (M : ℕ) : Type :=
  Fin M → SU2Quat

/-- Quaternion multiplication on `ℝ⁴` corresponding to `SU(2)` group multiplication
    `q₀ I + i (q₁ σ₁ + q₂ σ₂ + q₃ σ₃)`. -/
def quatMul (u v : Fin 4 → ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3
  | ⟨1, _⟩ => u 0 * v 1 + u 1 * v 0 + u 2 * v 3 - u 3 * v 2
  | ⟨2, _⟩ => u 0 * v 2 - u 1 * v 3 + u 2 * v 0 + u 3 * v 1
  | ⟨3, _⟩ => u 0 * v 3 + u 1 * v 2 - u 2 * v 1 + u 3 * v 0

/-- Quaternion conjugation `(q₀, q₁, q₂, q₃) ↦ (q₀, -q₁, -q₂, -q₃)` corresponding
    to `SU(2)` group inversion `U ↦ U⁻¹ = U†`. -/
def quatConj (q : Fin 4 → ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => q 0
  | ⟨1, _⟩ => -q 1
  | ⟨2, _⟩ => -q 2
  | ⟨3, _⟩ => -q 3

/-- **Exact 4-Channel Quaternion Plaquette Character Identity:**
    In temporal gauge, a time-crossing plaquette around spatial link `i` between
    adjacent time slices `U` and `V` has holonomy `U_i * V_i⁻¹`, whose normalized
    character `(1/2) Re Tr(U_i V_i⁻¹) = (quatMul u (quatConj v)) 0` equals the
    exact `ℝ⁴` inner product `∑ α : Fin 4, u α * v α`. -/
theorem quatMul_conj_zero (u v : Fin 4 → ℝ) :
    quatMul u (quatConj v) 0 = ∑ α : Fin 4, u α * v α := by
  rw [Fin.sum_univ_four]
  simp [quatMul, quatConj]

/-- Every coordinate of a unit quaternion `q ∈ SU(2) ≅ S³` satisfies `|q α| ≤ 1`. -/
theorem su2Quat_coord_abs_le_one (q : SU2Quat) (α : Fin 4) : |q.1 α| ≤ 1 := by
  have hsq : (q.1 α) ^ 2 ≤ 1 := by
    have hle : (q.1 α) ^ 2 ≤ ∑ γ : Fin 4, (q.1 γ) ^ 2 :=
      Finset.single_le_sum (fun γ _ => sq_nonneg (q.1 γ)) (Finset.mem_univ α)
    linarith [q.2]
  have habs_sq : |q.1 α| ^ 2 ≤ 1 ^ 2 := by
    rw [sq_abs, one_pow]
    exact hsq
  nlinarith [abs_nonneg (q.1 α)]

/-- Sharp unit-sphere inner-product bound: for any `u, v ∈ SU(2) ≅ S³`,
    `|∑ α : Fin 4, u α * v α| ≤ 1`. -/
theorem su2Quat_inner_abs_le_one (u v : SU2Quat) :
    |∑ α : Fin 4, u.1 α * v.1 α| ≤ 1 := by
  have hupper : ∑ α : Fin 4, u.1 α * v.1 α ≤ 1 := by
    have hterm : ∀ α : Fin 4, 2 * (u.1 α * v.1 α) ≤ (u.1 α) ^ 2 + (v.1 α) ^ 2 := fun α => by
      nlinarith [sq_nonneg (u.1 α - v.1 α)]
    have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hterm α
    rw [← Finset.mul_sum, Finset.sum_add_distrib, u.2, v.2] at hsum
    linarith
  have hlower : -1 ≤ ∑ α : Fin 4, u.1 α * v.1 α := by
    have hterm : ∀ α : Fin 4, -((u.1 α) ^ 2 + (v.1 α) ^ 2) ≤ 2 * (u.1 α * v.1 α) := fun α => by
      nlinarith [sq_nonneg (u.1 α + v.1 α)]
    have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hterm α
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, u.2, v.2] at hsum
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Sum of all `M` time-crossing `SU(2)` plaquette characters between adjacent
    spatial slices `U, V : SliceConfig M` in temporal gauge:
    `∑ i : Fin M, ∑ α : Fin 4, (U i).1 α * (V i).1 α`. -/
def wilsonCrossSum {M : ℕ} (U V : SliceConfig M) : ℝ :=
  ∑ i : Fin M, ∑ α : Fin 4, (U i).1 α * (V i).1 α

/-- Sharp bound on the time-crossing plaquette sum: `|wilsonCrossSum U V| ≤ M`. -/
theorem wilsonCrossSum_abs_le {M : ℕ} (U V : SliceConfig M) :
    |wilsonCrossSum U V| ≤ (M : ℝ) := by
  unfold wilsonCrossSum
  calc
    |∑ i : Fin M, ∑ α : Fin 4, (U i).1 α * (V i).1 α|
        ≤ ∑ i : Fin M, |∑ α : Fin 4, (U i).1 α * (V i).1 α| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin M, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => su2Quat_inner_abs_le_one (U i) (V i)
    _ = (M : ℝ) := by simp

/-- Symmetry of the time-crossing plaquette sum: `wilsonCrossSum U V = wilsonCrossSum V U`. -/
theorem wilsonCrossSum_symm {M : ℕ} (U V : SliceConfig M) :
    wilsonCrossSum U V = wilsonCrossSum V U := by
  unfold wilsonCrossSum
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => mul_comm _ _

/-- **Physical 4D `SU(2)` Wilson Time-Crossing Boltzmann Kernel (Temporal Gauge):**
    `K_wilson β S_spatial U V := exp (S_spatial U + S_spatial V + β * ∑ i, ∑ α, (U i) α * (V i) α)`. -/
noncomputable def wilsonKernel {M : ℕ} (β : ℝ) (S_spatial : SliceConfig M → ℝ)
    (U V : SliceConfig M) : ℝ :=
  Real.exp (S_spatial U + S_spatial V + β * wilsonCrossSum U V)

/-- Symmetry of the physical Wilson kernel: `K_wilson U V = K_wilson V U`. -/
theorem wilsonKernel_symm {M : ℕ} (β : ℝ) (S_spatial : SliceConfig M → ℝ)
    (U V : SliceConfig M) :
    wilsonKernel β S_spatial U V = wilsonKernel β S_spatial V U := by
  unfold wilsonKernel
  rw [wilsonCrossSum_symm U V, add_comm (S_spatial U) (S_spatial V)]

/-- Positivity of the physical Wilson kernel: `0 < K_wilson U V`. -/
theorem wilsonKernel_pos {M : ℕ} (β : ℝ) (S_spatial : SliceConfig M → ℝ)
    (U V : SliceConfig M) :
    0 < wilsonKernel β S_spatial U V :=
  Real.exp_pos _

/-- Sharp uniform upper bound on the physical Wilson kernel:
    if `0 ≤ β` and `|S_spatial U| ≤ M_sp` for all `U`, then
    `|wilsonKernel β S_spatial U V| ≤ exp (2 * M_sp + β * M)`. -/
theorem wilsonKernel_abs_le {M : ℕ} {β M_sp : ℝ} (hβ : 0 ≤ β)
    {S_spatial : SliceConfig M → ℝ} (hS : ∀ U, |S_spatial U| ≤ M_sp)
    (U V : SliceConfig M) :
    |wilsonKernel β S_spatial U V| ≤ Real.exp (2 * M_sp + β * (M : ℝ)) := by
  unfold wilsonKernel
  rw [abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  have hU : S_spatial U ≤ M_sp := (le_abs_self _).trans (hS U)
  have hV : S_spatial V ≤ M_sp := (le_abs_self _).trans (hS V)
  have hcross : wilsonCrossSum U V ≤ (M : ℝ) :=
    (le_abs_self _).trans (wilsonCrossSum_abs_le U V)
  have hβcross : β * wilsonCrossSum U V ≤ β * (M : ℝ) :=
    mul_le_mul_of_nonneg_left hcross hβ
  linarith

/-- The `4 * M` bounded measurable quaternion coordinate channels
    `k ↦ (U ↦ (U i).1 α)` where `(α, i) = finProdFinEquiv.symm k`. -/
def wilsonChannel {M : ℕ} (k : Fin (4 * M)) : BoundedMeasurableObs (SliceConfig M) where
  toFun U := (U (finProdFinEquiv.symm k).2).1 (finProdFinEquiv.symm k).1
  measurable' :=
    (measurable_pi_apply (finProdFinEquiv.symm k).1).comp
      (measurable_subtype_coe.comp (measurable_pi_apply (finProdFinEquiv.symm k).2))
  bounded' := ⟨1, fun U => su2Quat_coord_abs_le_one (U _) _⟩

/-- **Exact `4 * M`-Channel Factorization of the Wilson Cross-Coupling:**
    `β * ∑ i : Fin M, ∑ α : Fin 4, (U i) α * (V i) α = ∑ k : Fin (4 * M), β * A_k(U) * A_k(V)`. -/
theorem wilsonCrossSum_eq_channel_sum {M : ℕ} (β : ℝ) (U V : SliceConfig M) :
    β * wilsonCrossSum U V =
      ∑ k : Fin (4 * M), β * wilsonChannel k U * wilsonChannel k V := by
  unfold wilsonCrossSum
  change β * ∑ i : Fin M, ∑ α : Fin 4, (U i).1 α * (V i).1 α =
    ∑ k : Fin (4 * M),
      β * (U (finProdFinEquiv.symm k).2).1 (finProdFinEquiv.symm k).1 *
        (V (finProdFinEquiv.symm k).2).1 (finProdFinEquiv.symm k).1
  have heq :
      (∑ k : Fin (4 * M),
          β * (U (finProdFinEquiv.symm k).2).1 (finProdFinEquiv.symm k).1 *
            (V (finProdFinEquiv.symm k).2).1 (finProdFinEquiv.symm k).1) =
        ∑ p : Fin 4 × Fin M, β * (U p.2).1 p.1 * (V p.2).1 p.1 :=
    Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl
  rw [heq, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => by ring

/-- **Exact Identification with `OsterwalderSeiler.boltzmannKernel`:**
    The physical 4D `SU(2)` Wilson kernel is literally `boltzmannKernel (-S_spatial) (fun _ => β) wilsonChannel`. -/
theorem wilsonKernel_eq_boltzmannKernel {M : ℕ} (β : ℝ)
    (S_spatial : BoundedMeasurableObs (SliceConfig M)) :
    wilsonKernel β S_spatial =
      boltzmannKernel (-S_spatial) (fun _ : Fin (4 * M) => β) (fun k => wilsonChannel k) := by
  ext U V
  unfold wilsonKernel boltzmannKernel
  congr 1
  rw [wilsonCrossSum_eq_channel_sum β U V]
  simp only [BoundedMeasurableObs.coe_neg, neg_neg]
  ring

/-- The physical 4D `SU(2)` Wilson kernel packaged as a `BoundedMeasurableKernel (SliceConfig M)`. -/
noncomputable def wilsonKernelBM {M : ℕ} (β : ℝ)
    (S_spatial : BoundedMeasurableObs (SliceConfig M)) :
    BoundedMeasurableKernel (SliceConfig M) where
  toFun := wilsonKernel β S_spatial
  measurable' := by
    have heq : Function.uncurry (wilsonKernel β S_spatial) =
        Function.uncurry (boltzmannKernelBM (-S_spatial) (fun _ : Fin (4 * M) => β) wilsonChannel) := by
      ext ⟨U, V⟩
      exact congrFun (congrFun (wilsonKernel_eq_boltzmannKernel β S_spatial) U) V
    rw [heq]
    exact (boltzmannKernelBM (-S_spatial) (fun _ : Fin (4 * M) => β) wilsonChannel).measurable'
  bounded' := by
    rcases (boltzmannKernelBM (-S_spatial) (fun _ : Fin (4 * M) => β) wilsonChannel).bounded' with
      ⟨MK, hMK⟩
    refine ⟨MK, fun U V => ?_⟩
    have heq := congrFun (congrFun (wilsonKernel_eq_boltzmannKernel β S_spatial) U) V
    rw [heq]
    exact hMK U V

/-- **Main Theorem 1 (Physical 4D `SU(2)` Wilson Reflection Positivity):**
    For any `β ≥ 0`, any finite reference measure `μ` on `SliceConfig M`, and any
    bounded measurable spatial action `S_spatial`, the temporal-gauge 4D `SU(2)` Wilson
    Boltzmann kernel `wilsonKernel β S_spatial` is reflection positive on all of
    `BoundedMeasurableObs (SliceConfig M)`.

    Proved by directly instantiating `osterwalder_seiler_boltzmann_reflection_positive`
    on the `4 * M` unit-quaternion coordinate channels `wilsonChannel`. -/
theorem wilsonKernel_reflection_positive {M : ℕ}
    (μ : Measure (SliceConfig M)) [IsFiniteMeasure μ]
    {β : ℝ} (hβ : 0 ≤ β)
    (S_spatial : BoundedMeasurableObs (SliceConfig M)) :
    IsReflectionPositive μ (wilsonKernel β S_spatial) := by
  rw [wilsonKernel_eq_boltzmannKernel β S_spatial]
  exact osterwalder_seiler_boltzmann_reflection_positive μ (-S_spatial)
    (fun _ : Fin (4 * M) => β) (fun _ => hβ) wilsonChannel

end SU2QuaternionPlaquettes

-- ============================================================================
-- 2. L² Geometry on Bounded Measurable Observables & Physical Transfer Operator
-- ============================================================================

section L2AndTransferOperator

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `L²(μ)` inner product on bounded measurable observables. -/
noncomputable def l2Inner (μ : Measure Ω) (f g : BoundedMeasurableObs Ω) : ℝ :=
  ∫ U, f U * g U ∂μ

/-- Squared `L²(μ)` norm on bounded measurable observables. -/
noncomputable def l2NormSq (μ : Measure Ω) (f : BoundedMeasurableObs Ω) : ℝ :=
  ∫ U, (f U) ^ 2 ∂μ

/-- `L²(μ)` norm `‖f‖₂ := √(∫ (f U)² ∂μ)` on bounded measurable observables. -/
noncomputable def l2Norm (μ : Measure Ω) (f : BoundedMeasurableObs Ω) : ℝ :=
  Real.sqrt (l2NormSq μ f)

lemma l2Inner_comm (μ : Measure Ω) (f g : BoundedMeasurableObs Ω) :
    l2Inner μ f g = l2Inner μ g f := by
  unfold l2Inner
  refine integral_congr_ae (Eventually.of_forall fun U => mul_comm (f U) (g U))

lemma l2Inner_self_eq_l2NormSq (μ : Measure Ω) (f : BoundedMeasurableObs Ω) :
    l2Inner μ f f = l2NormSq μ f := by
  unfold l2Inner l2NormSq
  refine integral_congr_ae (Eventually.of_forall fun U => (sq (f U)).symm)

lemma l2NormSq_nonneg (μ : Measure Ω) (f : BoundedMeasurableObs Ω) : 0 ≤ l2NormSq μ f :=
  integral_nonneg fun U => sq_nonneg (f U)

lemma l2Norm_nonneg (μ : Measure Ω) (f : BoundedMeasurableObs Ω) : 0 ≤ l2Norm μ f :=
  Real.sqrt_nonneg _

lemma l2Norm_sq (μ : Measure Ω) (f : BoundedMeasurableObs Ω) : (l2Norm μ f) ^ 2 = l2NormSq μ f :=
  Real.sq_sqrt (l2NormSq_nonneg μ f)

lemma l2Inner_add_left (μ : Measure Ω) [IsFiniteMeasure μ]
    (f₁ f₂ g : BoundedMeasurableObs Ω) :
    l2Inner μ (f₁ + f₂) g = l2Inner μ f₁ g + l2Inner μ f₂ g := by
  unfold l2Inner
  have heq : (fun U => (f₁ + f₂) U * g U) = fun U => (f₁ * g) U + (f₂ * g) U := by
    ext U; change (f₁ U + f₂ U) * g U = f₁ U * g U + f₂ U * g U; ring
  rw [heq]
  exact integral_add ((f₁ * g).integrable μ) ((f₂ * g).integrable μ)

lemma l2Inner_add_right (μ : Measure Ω) [IsFiniteMeasure μ]
    (f g₁ g₂ : BoundedMeasurableObs Ω) :
    l2Inner μ f (g₁ + g₂) = l2Inner μ f g₁ + l2Inner μ f g₂ := by
  rw [l2Inner_comm, l2Inner_add_left, l2Inner_comm μ g₁ f, l2Inner_comm μ g₂ f]

lemma l2Inner_smul_left (μ : Measure Ω) (r : ℝ) (f g : BoundedMeasurableObs Ω) :
    l2Inner μ (r • f) g = r * l2Inner μ f g := by
  unfold l2Inner
  have heq : (fun U => (r • f) U * g U) = fun U => r * (f U * g U) := by
    ext U; change (r * f U) * g U = _; ring
  rw [heq, integral_const_mul]

lemma l2Inner_smul_right (μ : Measure Ω) (r : ℝ) (f g : BoundedMeasurableObs Ω) :
    l2Inner μ f (r • g) = r * l2Inner μ f g := by
  rw [l2Inner_comm, l2Inner_smul_left, l2Inner_comm]

lemma l2Inner_sub_left (μ : Measure Ω) [IsFiniteMeasure μ]
    (f₁ f₂ g : BoundedMeasurableObs Ω) :
    l2Inner μ (f₁ - f₂) g = l2Inner μ f₁ g - l2Inner μ f₂ g := by
  unfold l2Inner
  have heq : (fun U => (f₁ - f₂) U * g U) = fun U => (f₁ * g) U - (f₂ * g) U := by
    ext U; change (f₁ U - f₂ U) * g U = f₁ U * g U - f₂ U * g U; ring
  rw [heq]
  exact integral_sub ((f₁ * g).integrable μ) ((f₂ * g).integrable μ)

lemma l2Inner_sub_right (μ : Measure Ω) [IsFiniteMeasure μ]
    (f g₁ g₂ : BoundedMeasurableObs Ω) :
    l2Inner μ f (g₁ - g₂) = l2Inner μ f g₁ - l2Inner μ f g₂ := by
  rw [l2Inner_comm, l2Inner_sub_left, l2Inner_comm μ g₁ f, l2Inner_comm μ g₂ f]

lemma l2Norm_smul (μ : Measure Ω) (r : ℝ) (f : BoundedMeasurableObs Ω) :
    l2Norm μ (r • f) = |r| * l2Norm μ f := by
  unfold l2Norm l2NormSq
  have heq : (fun U => ((r • f) U) ^ 2) = fun U => r ^ 2 * (f U) ^ 2 := by
    ext U; change (r * f U) ^ 2 = _; ring
  rw [heq, integral_const_mul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

/-- Bilinear `L²(μ)` inner-product form as an `OSHilbertCompletion.OSForm`. -/
noncomputable def l2OSForm (μ : Measure Ω) [IsFiniteMeasure μ] :
    OSForm (BoundedMeasurableObs Ω) where
  B :=
    { toFun := fun f =>
        { toFun := fun g => l2Inner μ f g
          map_add' := fun g₁ g₂ => l2Inner_add_right μ f g₁ g₂
          map_smul' := fun r g => by
            simp only [RingHom.id_apply, smul_eq_mul]
            exact l2Inner_smul_right μ r f g }
      map_add' := fun f₁ f₂ => by
        apply LinearMap.ext; intro g
        exact l2Inner_add_left μ f₁ f₂ g
      map_smul' := fun r f => by
        apply LinearMap.ext; intro g
        change l2Inner μ (r • f) g = r * l2Inner μ f g
        exact l2Inner_smul_left μ r f g }
  symm := fun f g => l2Inner_comm μ f g
  nonneg := fun f => by
    change 0 ≤ l2Inner μ f f
    rw [l2Inner_self_eq_l2NormSq]
    exact l2NormSq_nonneg μ f

/-- Elementary integral Cauchy–Schwarz inequality for arbitrary integrable `a, b`
    whose squares and product are integrable:
    `(∫ a * b ∂μ)² ≤ (∫ a² ∂μ) * (∫ b² ∂μ)`. -/
theorem integral_mul_sq_le (μ : Measure Ω) {a b : Ω → ℝ}
    (ha2 : Integrable (fun x => (a x) ^ 2) μ)
    (hb2 : Integrable (fun x => (b x) ^ 2) μ)
    (hab : Integrable (fun x => a x * b x) μ) :
    (∫ x, a x * b x ∂μ) ^ 2 ≤ (∫ x, (a x) ^ 2 ∂μ) * (∫ x, (b x) ^ 2 ∂μ) := by
  have hquad : ∀ t : ℝ,
      0 ≤ (∫ x, (a x) ^ 2 ∂μ) + 2 * t * (∫ x, a x * b x ∂μ) + t ^ 2 * (∫ x, (b x) ^ 2 ∂μ) := by
    intro t
    have h0 : 0 ≤ ∫ x, (a x + t * b x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have hexp : (fun x => (a x + t * b x) ^ 2) =
        fun x => (a x) ^ 2 + (2 * t) * (a x * b x) + t ^ 2 * (b x) ^ 2 := by
      ext x; ring
    have h12 : Integrable (fun x => (a x) ^ 2 + (2 * t) * (a x * b x)) μ :=
      ha2.add (hab.const_mul (2 * t))
    rw [hexp, integral_add h12 (hb2.const_mul (t ^ 2)),
      integral_add ha2 (hab.const_mul (2 * t)), integral_const_mul, integral_const_mul] at h0
    linarith
  set A := ∫ x, (a x) ^ 2 ∂μ
  set B := ∫ x, (b x) ^ 2 ∂μ
  set C := ∫ x, a x * b x ∂μ
  have hB0 : 0 ≤ B := integral_nonneg fun x => sq_nonneg _
  by_cases hB : B = 0
  · have hC : C = 0 := by
      by_contra hne
      have h := hquad (-(A + 1) / (2 * C))
      rw [hB, mul_zero, add_zero] at h
      have h2C : 2 * C ≠ 0 := mul_ne_zero two_ne_zero hne
      have hcalc : A + 2 * (-(A + 1) / (2 * C)) * C = -1 := by
        field_simp [h2C]
        ring
      linarith
    rw [hC, hB]
    norm_num
  · have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
    have h := hquad (-C / B)
    have hmul : 0 ≤ B * (A + 2 * (-C / B) * C + (-C / B) ^ 2 * B) :=
      mul_nonneg (le_of_lt hBpos) h
    have hsimp : B * (A + 2 * (-C / B) * C + (-C / B) ^ 2 * B) = A * B - C ^ 2 := by
      field_simp [hB]
      ring
    linarith

/-- `L²(μ)` Cauchy–Schwarz inequality on `BoundedMeasurableObs Ω`:
    `|l2Inner μ f g| ≤ l2Norm μ f * l2Norm μ g`. -/
theorem abs_l2Inner_le (μ : Measure Ω) [IsFiniteMeasure μ]
    (f g : BoundedMeasurableObs Ω) :
    |l2Inner μ f g| ≤ l2Norm μ f * l2Norm μ g := by
  have hsq : (l2Inner μ f g) ^ 2 ≤ (l2Norm μ f * l2Norm μ g) ^ 2 := by
    rw [mul_pow, l2Norm_sq, l2Norm_sq]
    exact integral_mul_sq_le μ ((f.pow 2).integrable μ) ((g.pow 2).integrable μ)
      ((f * g).integrable μ)
  have habs_sq : |l2Inner μ f g| ^ 2 ≤ (l2Norm μ f * l2Norm μ g) ^ 2 := by
    rw [sq_abs]
    exact hsq
  nlinarith [abs_nonneg (l2Inner μ f g), mul_nonneg (l2Norm_nonneg μ f) (l2Norm_nonneg μ g)]

/-- General bounded measurable integral-kernel operator
    `(kernelOp μ K f) U := ∫ V, K U V * f V ∂μ`
    as a linear map `BoundedMeasurableObs Ω →ₗ[ℝ] BoundedMeasurableObs Ω`. -/
noncomputable def kernelOpFun (μ : Measure Ω) [IsFiniteMeasure μ]
    (K : BoundedMeasurableKernel Ω) (f : BoundedMeasurableObs Ω) :
    BoundedMeasurableObs Ω where
  toFun U := ∫ V, K U V * f V ∂μ
  measurable' := by
    have hmeas_prod : Measurable (fun p : Ω × Ω => K p.1 p.2 * f p.2) :=
      K.measurable'.mul (f.measurable'.comp measurable_snd)
    exact hmeas_prod.stronglyMeasurable.integral_prod_right'.measurable
  bounded' := by
    rcases K.nonneg_bound with ⟨MK, hMK0, hMK⟩
    rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
    refine ⟨MK * Mf * (μ Set.univ).toReal, fun U => ?_⟩
    calc
      |∫ V, K U V * f V ∂μ|
          = ‖∫ V, K U V * f V ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ V, ‖K U V * f V‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _V, (MK * Mf) ∂μ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_const _) (Eventually.of_forall fun V => ?_)
            change |K U V * f V| ≤ MK * Mf
            rw [abs_mul]
            exact mul_le_mul (hMK U V) (hMf V) (abs_nonneg _) hMK0
      _ = MK * Mf * (μ Set.univ).toReal := by
            rw [integral_const, smul_eq_mul, mul_comm]
            rfl

lemma kernelOp_integrable_right (μ : Measure Ω) [IsFiniteMeasure μ]
    (K : BoundedMeasurableKernel Ω) (f : BoundedMeasurableObs Ω) (U : Ω) :
    Integrable (fun V => K U V * f V) μ := by
  have h := K.integrable_right μ 1 f U
  refine h.congr (Eventually.of_forall fun V => ?_)
  simp [mul_comm]

/-- Linear integral-kernel operator `BoundedMeasurableObs Ω →ₗ[ℝ] BoundedMeasurableObs Ω`. -/
noncomputable def kernelOp (μ : Measure Ω) [IsFiniteMeasure μ]
    (K : BoundedMeasurableKernel Ω) :
    BoundedMeasurableObs Ω →ₗ[ℝ] BoundedMeasurableObs Ω where
  toFun := kernelOpFun μ K
  map_add' f g := by
    ext U
    change (∫ V, K U V * (f V + g V) ∂μ) = (∫ V, K U V * f V ∂μ) + ∫ V, K U V * g V ∂μ
    have heq : (fun V => K U V * (f V + g V)) = fun V => K U V * f V + K U V * g V := by
      ext V; ring
    rw [heq, integral_add (kernelOp_integrable_right μ K f U) (kernelOp_integrable_right μ K g U)]
  map_smul' r f := by
    ext U
    change (∫ V, K U V * (r * f V) ∂μ) = r * ∫ V, K U V * f V ∂μ
    have heq : (fun V => K U V * (r * f V)) = fun V => r * (K U V * f V) := by
      ext V; ring
    rw [heq, integral_const_mul]

/-- Exact link between `l2Inner μ f (kernelOp μ K g)` and `osKernelPairing μ K f g`. -/
theorem l2Inner_kernelOp_eq_osKernelPairing (μ : Measure Ω) [IsFiniteMeasure μ]
    (K : BoundedMeasurableKernel Ω) (f g : BoundedMeasurableObs Ω) :
    l2Inner μ f (kernelOp μ K g) = osKernelPairing μ K f g := by
  unfold l2Inner osKernelPairing
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  change f U * (∫ V, K U V * g V ∂μ) = ∫ V, f U * g V * K U V ∂μ
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun V => by ring)

/-- Hilbert–Schmidt / uniform-kernel `L²(μ)` norm bound for `kernelOp μ K`:
    if `∀ U V, |K U V| ≤ MK` with `0 ≤ MK`, then
    `l2Norm μ (kernelOp μ K f) ≤ (MK * (μ Set.univ).toReal) * l2Norm μ f`. -/
theorem kernelOp_l2Norm_le (μ : Measure Ω) [IsFiniteMeasure μ]
    (K : BoundedMeasurableKernel Ω) {MK : ℝ} (hMK0 : 0 ≤ MK)
    (hMK : ∀ U V, |K U V| ≤ MK) (f : BoundedMeasurableObs Ω) :
    l2Norm μ (kernelOp μ K f) ≤ (MK * (μ Set.univ).toReal) * l2Norm μ f := by
  have hpoint : ∀ U : Ω, ((kernelOp μ K f) U) ^ 2 ≤
      (MK ^ 2 * (μ Set.univ).toReal) * l2NormSq μ f := by
    intro U
    have hK_meas : Measurable (fun V => K U V) :=
      K.measurable'.comp (measurable_const.prodMk measurable_id)
    have hK2_int : Integrable (fun V => (K U V) ^ 2) μ := by
      refine Integrable.of_bound (hK_meas.pow_const 2).aestronglyMeasurable (MK ^ 2)
        (Eventually.of_forall fun V => ?_)
      change |(K U V) ^ 2| ≤ MK ^ 2
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hMK U V) 2
    have hcs := integral_mul_sq_le μ hK2_int ((f.pow 2).integrable μ)
      (kernelOp_integrable_right μ K f U)
    have hK2_le : ∫ V, (K U V) ^ 2 ∂μ ≤ MK ^ 2 * (μ Set.univ).toReal := by
      calc
        ∫ V, (K U V) ^ 2 ∂μ ≤ ∫ _V, (MK ^ 2) ∂μ := by
          refine integral_mono hK2_int (integrable_const _) fun V => ?_
          have h := pow_le_pow_left₀ (abs_nonneg _) (hMK U V) 2
          rwa [sq_abs] at h
        _ = MK ^ 2 * (μ Set.univ).toReal := by
          rw [integral_const, smul_eq_mul, mul_comm]; rfl
    exact hcs.trans (mul_le_mul_of_nonneg_right hK2_le (l2NormSq_nonneg μ f))
  have hsq : l2NormSq μ (kernelOp μ K f) ≤
      ((MK * (μ Set.univ).toReal) * l2Norm μ f) ^ 2 := by
    have hint : Integrable (fun U => ((kernelOp μ K f) U) ^ 2) μ :=
      ((kernelOp μ K f).pow 2).integrable μ
    calc
      l2NormSq μ (kernelOp μ K f)
          ≤ ∫ _U, ((MK ^ 2 * (μ Set.univ).toReal) * l2NormSq μ f) ∂μ :=
            integral_mono hint (integrable_const _) hpoint
      _ = (μ Set.univ).toReal * ((MK ^ 2 * (μ Set.univ).toReal) * l2NormSq μ f) := by
            rw [integral_const, smul_eq_mul]; rfl
      _ = ((MK * (μ Set.univ).toReal) * l2Norm μ f) ^ 2 := by
            rw [mul_pow, l2Norm_sq]; ring
  have hnorm_sq : (l2Norm μ (kernelOp μ K f)) ^ 2 ≤
      ((MK * (μ Set.univ).toReal) * l2Norm μ f) ^ 2 := by
    rw [l2Norm_sq]
    exact hsq
  nlinarith [l2Norm_nonneg μ (kernelOp μ K f),
    mul_nonneg (mul_nonneg hMK0 (ENNReal.toReal_nonneg (a := μ Set.univ))) (l2Norm_nonneg μ f)]

/-- **Schur's Test `L²(μ)` Contraction for Nonnegative Symmetric Kernels:**
    If `K` is symmetric (`K U V = K V U`), nonnegative (`0 ≤ K U V`), and has uniform
    row-sum bound `∀ U, ∫ V, K U V ∂μ ≤ C` (`0 ≤ C`), then
    `l2Norm μ (kernelOp μ K f) ≤ C * l2Norm μ f`.
    In particular, for a Markov / Perron–Frobenius normalized kernel (`C = 1`),
    `kernelOp μ K` is an exact `L²(μ)` contraction (`‖T f‖₂ ≤ ‖f‖₂`). -/
theorem symmNonnegKernelOp_l2Norm_le_of_rowSum (μ : Measure Ω) [IsFiniteMeasure μ]
    (K : BoundedMeasurableKernel Ω)
    (hSymm : ∀ U V, K U V = K V U)
    (hNonneg : ∀ U V, 0 ≤ K U V)
    {C : ℝ} (hC : 0 ≤ C) (hRow : ∀ U, ∫ V, K U V ∂μ ≤ C)
    (f : BoundedMeasurableObs Ω) :
    l2Norm μ (kernelOp μ K f) ≤ C * l2Norm μ f := by
  rcases K.nonneg_bound with ⟨MK, hMK0, hMK⟩
  rcases f.nonneg_bound with ⟨Mf, hMf0, hMf⟩
  have hpoint : ∀ U : Ω, ((kernelOp μ K f) U) ^ 2 ≤ C * ∫ V, K U V * (f V) ^ 2 ∂μ := by
    intro U
    have hK_meas : Measurable (fun V => K U V) :=
      K.measurable'.comp (measurable_const.prodMk measurable_id)
    have hsqK_meas : Measurable (fun V => Real.sqrt (K U V)) :=
      Real.continuous_sqrt.measurable.comp hK_meas
    have ha2 : Integrable (fun V => (Real.sqrt (K U V)) ^ 2) μ := by
      refine Integrable.of_bound (hsqK_meas.pow_const 2).aestronglyMeasurable MK
        (Eventually.of_forall fun V => ?_)
      rw [Real.sq_sqrt (hNonneg U V)]
      simpa [Real.norm_eq_abs] using hMK U V
    have hb2 : Integrable (fun V => (Real.sqrt (K U V) * f V) ^ 2) μ := by
      refine Integrable.of_bound ((hsqK_meas.mul f.measurable').pow_const 2).aestronglyMeasurable
        (MK * Mf ^ 2) (Eventually.of_forall fun V => ?_)
      rw [mul_pow, Real.sq_sqrt (hNonneg U V)]
      change |K U V * (f V) ^ 2| ≤ MK * Mf ^ 2
      rw [abs_mul, abs_pow]
      exact mul_le_mul (hMK U V) (pow_le_pow_left₀ (abs_nonneg _) (hMf V) 2)
        (pow_nonneg (abs_nonneg _) 2) hMK0
    have hab : Integrable (fun V => Real.sqrt (K U V) * (Real.sqrt (K U V) * f V)) μ := by
      refine (kernelOp_integrable_right μ K f U).congr (Eventually.of_forall fun V => ?_)
      dsimp only
      rw [← mul_assoc, Real.mul_self_sqrt (hNonneg U V)]
    have hcs := integral_mul_sq_le μ ha2 hb2 hab
    have hlhs : ∫ V, Real.sqrt (K U V) * (Real.sqrt (K U V) * f V) ∂μ = (kernelOp μ K f) U := by
      refine integral_congr_ae (Eventually.of_forall fun V => ?_)
      dsimp only
      rw [← mul_assoc, Real.mul_self_sqrt (hNonneg U V)]
    have hr1 : ∫ V, (Real.sqrt (K U V)) ^ 2 ∂μ = ∫ V, K U V ∂μ :=
      integral_congr_ae (Eventually.of_forall fun V => Real.sq_sqrt (hNonneg U V))
    have hr2 : ∫ V, (Real.sqrt (K U V) * f V) ^ 2 ∂μ = ∫ V, K U V * (f V) ^ 2 ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun V => ?_)
      dsimp only
      rw [mul_pow, Real.sq_sqrt (hNonneg U V)]
    rw [hlhs, hr1, hr2] at hcs
    have hr2_nonneg : 0 ≤ ∫ V, K U V * (f V) ^ 2 ∂μ :=
      integral_nonneg fun V => mul_nonneg (hNonneg U V) (sq_nonneg (f V))
    exact hcs.trans (mul_le_mul_of_nonneg_right (hRow U) hr2_nonneg)
  have hprod_int : Integrable (Function.uncurry fun U V => K U V * (f V) ^ 2) (μ.prod μ) := by
    have hmeas : Measurable (Function.uncurry fun U V => K U V * (f V) ^ 2) :=
      K.measurable'.mul ((f.measurable'.pow_const 2).comp measurable_snd)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (MK * Mf ^ 2)
      (Eventually.of_forall fun p => ?_)
    change |K p.1 p.2 * (f p.2) ^ 2| ≤ MK * Mf ^ 2
    rw [abs_mul, abs_pow]
    exact mul_le_mul (hMK p.1 p.2) (pow_le_pow_left₀ (abs_nonneg _) (hMf p.2) 2)
      (pow_nonneg (abs_nonneg _) 2) hMK0
  have hsq : l2NormSq μ (kernelOp μ K f) ≤ (C * l2Norm μ f) ^ 2 := by
    calc
      l2NormSq μ (kernelOp μ K f)
          ≤ ∫ U, (C * ∫ V, K U V * (f V) ^ 2 ∂μ) ∂μ :=
            integral_mono (((kernelOp μ K f).pow 2).integrable μ)
              (hprod_int.integral_prod_left.const_mul C) hpoint
      _ = C * ∫ U, (∫ V, K U V * (f V) ^ 2 ∂μ) ∂μ := integral_const_mul C _
      _ = C * ∫ V, (∫ U, K U V * (f V) ^ 2 ∂μ) ∂μ := by
            rw [integral_integral_swap hprod_int]
      _ = C * ∫ V, (f V) ^ 2 * (∫ U, K V U ∂μ) ∂μ := by
            congr 1
            refine integral_congr_ae (Eventually.of_forall fun V => ?_)
            dsimp only
            rw [← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun U => ?_)
            dsimp only
            rw [hSymm U V, mul_comm]
      _ ≤ C * ∫ V, (f V) ^ 2 * C ∂μ := by
            refine mul_le_mul_of_nonneg_left ?_ hC
            have hleft_int : Integrable (fun V => (f V) ^ 2 * ∫ U, K V U ∂μ) μ := by
              refine hprod_int.integral_prod_right.congr (Eventually.of_forall fun V => ?_)
              dsimp only
              rw [← integral_const_mul]
              refine integral_congr_ae (Eventually.of_forall fun U => ?_)
              dsimp only [Function.uncurry]
              rw [hSymm U V, mul_comm]
            exact integral_mono hleft_int (((f.pow 2).integrable μ).mul_const C) fun V =>
              mul_le_mul_of_nonneg_left (hRow V) (sq_nonneg (f V))
      _ = (C * l2Norm μ f) ^ 2 := by
            rw [integral_mul_const, mul_pow, l2Norm_sq]
            unfold l2NormSq
            ring
  have hnorm_sq : (l2Norm μ (kernelOp μ K f)) ^ 2 ≤ (C * l2Norm μ f) ^ 2 := by
    rw [l2Norm_sq]
    exact hsq
  nlinarith [l2Norm_nonneg μ (kernelOp μ K f), mul_nonneg hC (l2Norm_nonneg μ f)]

-- ============================================================================
-- 2b. Actual Physical Wilson Transfer Operator & Direct OSForm Instantiation
-- ============================================================================

/-- **Actual Physical 4D `SU(2)` Wilson Time-Slice Transfer Operator:**
    `(wilsonTransferOp μ β S_spatial f) U := ∫ V, wilsonKernel β S_spatial U V * f V ∂μ`. -/
noncomputable def wilsonTransferOp {M : ℕ}
    (μ : Measure (SliceConfig M)) [IsFiniteMeasure μ]
    (β : ℝ) (S_spatial : BoundedMeasurableObs (SliceConfig M)) :
    BoundedMeasurableObs (SliceConfig M) →ₗ[ℝ] BoundedMeasurableObs (SliceConfig M) :=
  kernelOp μ (wilsonKernelBM β S_spatial)

/-- Normalized physical Wilson transfer operator `T_norm := (1 / Z_slice) • T_wilson`. -/
noncomputable def wilsonTransferOpNorm {M : ℕ}
    (μ : Measure (SliceConfig M)) [IsFiniteMeasure μ]
    (β : ℝ) (S_spatial : BoundedMeasurableObs (SliceConfig M)) (Z_slice : ℝ) :
    BoundedMeasurableObs (SliceConfig M) →ₗ[ℝ] BoundedMeasurableObs (SliceConfig M) :=
  (1 / Z_slice) • wilsonTransferOp μ β S_spatial

@[simp]
theorem wilsonTransferOp_apply {M : ℕ}
    (μ : Measure (SliceConfig M)) [IsFiniteMeasure μ]
    (β : ℝ) (S_spatial f : BoundedMeasurableObs (SliceConfig M)) (U : SliceConfig M) :
    wilsonTransferOp μ β S_spatial f U = ∫ V, wilsonKernel β S_spatial U V * f V ∂μ :=
  rfl

/-- Exact pairing identity:
    `l2Inner μ f (T_wilson g) = osKernelPairing μ (wilsonKernel β S_spatial) f g`. -/
theorem l2Inner_wilsonTransferOp_eq_osKernelPairing {M : ℕ}
    (μ : Measure (SliceConfig M)) [IsFiniteMeasure μ]
    (β : ℝ) (S_spatial f g : BoundedMeasurableObs (SliceConfig M)) :
    l2Inner μ f (wilsonTransferOp μ β S_spatial g) =
      osKernelPairing μ (wilsonKernel β S_spatial) f g :=
  l2Inner_kernelOp_eq_osKernelPairing μ (wilsonKernelBM β S_spatial) f g

/-- **Main Theorem 2a (Self-Adjointness of `T_wilson` in `L²(μ)`):**
    `⟨f, T_wilson g⟩ = ⟨T_wilson f, g⟩` via Fubini (`MeasureTheory.integral_integral_swap`)
    and symmetry of the physical Wilson kernel `wilsonKernel_symm`. -/
theorem wilsonTransferOp_selfAdjoint {M : ℕ}
    (μ : Measure (SliceConfig M)) [IsFiniteMeasure μ]
    (β : ℝ) (S_spatial f g : BoundedMeasurableObs (SliceConfig M)) :
    l2Inner μ f (wilsonTransferOp μ β S_spatial g) =
      l2Inner μ (wilsonTransferOp μ β S_spatial f) g := by
  rw [l2Inner_wilsonTransferOp_eq_osKernelPairing, l2Inner_comm,
    l2Inner_wilsonTransferOp_eq_osKernelPairing]
  exact osKernelPairing_symm μ (wilsonKernelBM β S_spatial)
    (wilsonKernel_symm β S_spatial) f g

/-- **Main Theorem 2b (Positivity of `T_wilson` in `L²(μ)`):**
    `0 ≤ ⟨f, T_wilson f⟩` for every bounded measurable observable `f`, proved directly
    from the 4-channel Osterwalder–Seiler reflection-positivity theorem. -/
theorem wilsonTransferOp_pos {M : ℕ}
    (μ : Measure (SliceConfig M)) [IsFiniteMeasure μ]
    {β : ℝ} (hβ : 0 ≤ β)
    (S_spatial f : BoundedMeasurableObs (SliceConfig M)) :
    0 ≤ l2Inner μ f (wilsonTransferOp μ β S_spatial f) := by
  rw [l2Inner_wilsonTransferOp_eq_osKernelPairing]
  exact wilsonKernel_reflection_positive μ hβ S_spatial f

/-- **Main Theorem 2c (Uniform `L²` Operator-Norm Bound on `T_wilson`):**
    `‖T_wilson f‖₂ ≤ exp (2 * M_sp + β * M) * μ(univ) * ‖f‖₂`. -/
theorem wilsonTransferOp_l2Norm_le {M : ℕ}
    (μ : Measure (SliceConfig M)) [IsFiniteMeasure μ]
    {β M_sp : ℝ} (hβ : 0 ≤ β)
    {S_spatial : BoundedMeasurableObs (SliceConfig M)}
    (hS : ∀ U, |S_spatial U| ≤ M_sp)
    (f : BoundedMeasurableObs (SliceConfig M)) :
    l2Norm μ (wilsonTransferOp μ β S_spatial f) ≤
      (Real.exp (2 * M_sp + β * (M : ℝ)) * (μ Set.univ).toReal) * l2Norm μ f :=
  kernelOp_l2Norm_le μ (wilsonKernelBM β S_spatial)
    (le_of_lt (Real.exp_pos _)) (wilsonKernel_abs_le hβ hS) f

/-- **Exact `L²` Norm Bound on the Normalized Transfer Operator `T_norm := (1 / Z_slice) • T_wilson`:**
    for `Z_slice > 0`,
    `‖T_norm f‖₂ ≤ (exp (2 * M_sp + β * M) * μ(univ) / Z_slice) * ‖f‖₂`. -/
theorem wilsonTransferOpNorm_l2Norm_le {M : ℕ}
    (μ : Measure (SliceConfig M)) [IsFiniteMeasure μ]
    {β M_sp Z_slice : ℝ} (hβ : 0 ≤ β) (hZ : 0 < Z_slice)
    {S_spatial : BoundedMeasurableObs (SliceConfig M)}
    (hS : ∀ U, |S_spatial U| ≤ M_sp)
    (f : BoundedMeasurableObs (SliceConfig M)) :
    l2Norm μ (wilsonTransferOpNorm μ β S_spatial Z_slice f) ≤
      (Real.exp (2 * M_sp + β * (M : ℝ)) * (μ Set.univ).toReal / Z_slice) * l2Norm μ f := by
  change l2Norm μ ((1 / Z_slice) • wilsonTransferOp μ β S_spatial f) ≤ _
  rw [l2Norm_smul, abs_of_pos (one_div_pos.mpr hZ)]
  have hbound := wilsonTransferOp_l2Norm_le μ hβ hS f
  calc
    (1 / Z_slice) * l2Norm μ (wilsonTransferOp μ β S_spatial f)
        ≤ (1 / Z_slice) * ((Real.exp (2 * M_sp + β * (M : ℝ)) * (μ Set.univ).toReal) * l2Norm μ f) :=
          mul_le_mul_of_nonneg_left hbound (le_of_lt (one_div_pos.mpr hZ))
    _ = (Real.exp (2 * M_sp + β * (M : ℝ)) * (μ Set.univ).toReal / Z_slice) * l2Norm μ f := by
          ring

/-- **Main Theorem 2d (Direct Instantiation of `OSHilbertCompletion.OSForm` from `K_wilson`):**
    Constructs the actual `OSForm (BoundedMeasurableObs (SliceConfig M))` directly from
    the physical 4D `SU(2)` Wilson kernel `wilsonKernel β S_spatial`. -/
noncomputable def wilsonOSForm {M : ℕ}
    (μ : Measure (SliceConfig M)) [IsFiniteMeasure μ]
    {β : ℝ} (hβ : 0 ≤ β)
    (S_spatial : BoundedMeasurableObs (SliceConfig M)) :
    OSForm (BoundedMeasurableObs (SliceConfig M)) where
  B := osKernelBilin μ (wilsonKernelBM β S_spatial)
  symm := fun F G =>
    osKernelPairing_symm μ (wilsonKernelBM β S_spatial)
      (wilsonKernel_symm β S_spatial) F G
  nonneg := fun F =>
    wilsonKernel_reflection_positive μ hβ S_spatial F

/-- Explicit witness that the completed physical Wilson OS Hilbert space
    `OSHilbert (wilsonOSForm μ hβ S_spatial)` is a Mathlib `CompleteSpace`. -/
noncomputable example {M : ℕ}
    (μ : Measure (SliceConfig M)) [IsFiniteMeasure μ]
    {β : ℝ} (hβ : 0 ≤ β)
    (S_spatial : BoundedMeasurableObs (SliceConfig M)) :
    CompleteSpace (OSHilbert (wilsonOSForm μ hβ S_spatial)) :=
  inferInstance

/-- Explicit witness that `OSHilbert (wilsonOSForm μ hβ S_spatial)` is a Mathlib
    real `InnerProductSpace`. -/
noncomputable example {M : ℕ}
    (μ : Measure (SliceConfig M)) [IsFiniteMeasure μ]
    {β : ℝ} (hβ : 0 ≤ β)
    (S_spatial : BoundedMeasurableObs (SliceConfig M)) :
    InnerProductSpace ℝ (OSHilbert (wilsonOSForm μ hβ S_spatial)) :=
  inferInstance

/-- On slice observables `F, G`, the inner product on the completed physical Wilson OS
    Hilbert space `OSHilbert (wilsonOSForm μ hβ S_spatial)` reproduces the exact transfer
    operator pairing `⟨F, T_wilson G⟩_{L²(μ)}`. -/
theorem wilsonOSForm_hilbert_inner_mk {M : ℕ}
    (μ : Measure (SliceConfig M)) [IsFiniteMeasure μ]
    {β : ℝ} (hβ : 0 ≤ β)
    (S_spatial F G : BoundedMeasurableObs (SliceConfig M)) :
    let form := wilsonOSForm μ hβ S_spatial
    ⟪osToHilbert form (osMk form F), osToHilbert form (osMk form G)⟫ =
      l2Inner μ F (wilsonTransferOp μ β S_spatial G) := by
  dsimp only
  rw [osToHilbert_inner_mk]
  exact (l2Inner_wilsonTransferOp_eq_osKernelPairing μ β S_spatial F G).symm

/-- Continuous self-adjoint lift of `wilsonTransferOpNorm` to the completed `L²(μ)`
    Hilbert space `OSHilbert (l2OSForm μ)` using `OSHilbertCompletion.osOpHilbert`. -/
noncomputable def wilsonTransferOpHilbert {M : ℕ}
    (μ : Measure (SliceConfig M)) [IsFiniteMeasure μ]
    {β M_sp Z_slice : ℝ} (hβ : 0 ≤ β) (hZ : 0 < Z_slice)
    {S_spatial : BoundedMeasurableObs (SliceConfig M)}
    (hS : ∀ U, |S_spatial U| ≤ M_sp) :
    OSHilbert (l2OSForm μ) →L[ℝ] OSHilbert (l2OSForm μ) :=
  osOpHilbert (l2OSForm μ) (wilsonTransferOpNorm μ β S_spatial Z_slice)
    (div_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) ENNReal.toReal_nonneg) (le_of_lt hZ))
    (fun f => by
      change l2Inner μ (wilsonTransferOpNorm μ β S_spatial Z_slice f)
          (wilsonTransferOpNorm μ β S_spatial Z_slice f) ≤
        (Real.exp (2 * M_sp + β * (M : ℝ)) * (μ Set.univ).toReal / Z_slice) ^ 2 * l2Inner μ f f
      rw [l2Inner_self_eq_l2NormSq, l2Inner_self_eq_l2NormSq, ← l2Norm_sq, ← l2Norm_sq, ← mul_pow]
      exact pow_le_pow_left₀ (l2Norm_nonneg μ _)
        (wilsonTransferOpNorm_l2Norm_le μ hβ hZ hS f) 2)

/-- The Hilbert-space lift `wilsonTransferOpHilbert` is self-adjoint on all of
    `OSHilbert (l2OSForm μ)`. -/
theorem wilsonTransferOpHilbert_selfAdjoint {M : ℕ}
    (μ : Measure (SliceConfig M)) [IsFiniteMeasure μ]
    {β M_sp Z_slice : ℝ} (hβ : 0 ≤ β) (hZ : 0 < Z_slice)
    {S_spatial : BoundedMeasurableObs (SliceConfig M)}
    (hS : ∀ U, |S_spatial U| ≤ M_sp)
    (ψ φ : OSHilbert (l2OSForm μ)) :
    ⟪wilsonTransferOpHilbert μ hβ hZ hS ψ, φ⟫ =
      ⟪ψ, wilsonTransferOpHilbert μ hβ hZ hS φ⟫ := by
  unfold wilsonTransferOpHilbert
  refine osOpHilbert_selfAdjoint (l2OSForm μ) (wilsonTransferOpNorm μ β S_spatial Z_slice) _ ?_ _ ψ φ
  intro f g
  change l2Inner μ ((1 / Z_slice) • wilsonTransferOp μ β S_spatial f) g =
    l2Inner μ f ((1 / Z_slice) • wilsonTransferOp μ β S_spatial g)
  rw [l2Inner_smul_left, l2Inner_smul_right, wilsonTransferOp_selfAdjoint]

end L2AndTransferOperator

-- ============================================================================
-- 3. Physical Uniform-in-Volume Connected Correlation Decay from Spectral Gap
-- ============================================================================

section SpectralGapDecay

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Vacuum-orthogonal (zero-mean) bounded measurable observables wrt a stationary
    measure `μ_stat`: `∫ f ∂μ_stat = 0`. -/
def IsVacOrthoObs (μ_stat : Measure Ω) (f : BoundedMeasurableObs Ω) : Prop :=
  ∫ U, f U ∂μ_stat = 0

/-- Vacuum-subtracted observable `f_conn := f - (∫ f ∂μ_stat) • 1`. -/
noncomputable def vacSubtractObs (μ_stat : Measure Ω) (f : BoundedMeasurableObs Ω) :
    BoundedMeasurableObs Ω :=
  f - (∫ U, f U ∂μ_stat) • (1 : BoundedMeasurableObs Ω)

/-- On a probability measure `μ_stat`, `vacSubtractObs μ_stat f` has zero mean. -/
theorem vacSubtractObs_isVacOrtho (μ_stat : Measure Ω) [IsProbabilityMeasure μ_stat]
    (f : BoundedMeasurableObs Ω) :
    IsVacOrthoObs μ_stat (vacSubtractObs μ_stat f) := by
  unfold IsVacOrthoObs vacSubtractObs
  have heq : (fun U => (f - (∫ V, f V ∂μ_stat) • (1 : BoundedMeasurableObs Ω)) U) =
      fun U => f U - (∫ V, f V ∂μ_stat) := by
    ext U; simp
  rw [heq, integral_sub (f.integrable μ_stat) (integrable_const _), integral_const,
    probReal_univ, one_smul, sub_self]

/-- Any `L²(μ_stat)`-symmetric transfer operator fixing the constant vacuum `T 1 = 1`
    preserves the vacuum-orthogonal subspace `{f | ∫ f ∂μ_stat = 0}`. -/
theorem vacOrthoObs_invariant (μ_stat : Measure Ω)
    (T : BoundedMeasurableObs Ω →ₗ[ℝ] BoundedMeasurableObs Ω)
    (hSymm : ∀ f g, l2Inner μ_stat f (T g) = l2Inner μ_stat (T f) g)
    (hVac : T 1 = 1)
    {f : BoundedMeasurableObs Ω} (hf : IsVacOrthoObs μ_stat f) :
    IsVacOrthoObs μ_stat (T f) := by
  unfold IsVacOrthoObs at hf ⊢
  have h1 : ∫ U, (T f) U ∂μ_stat = l2Inner μ_stat 1 (T f) := by
    unfold l2Inner
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp
  have h2 : l2Inner μ_stat 1 f = ∫ U, f U ∂μ_stat := by
    unfold l2Inner
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp
  rw [h1, hSymm 1 f, hVac, h2, hf]

/-- Powers `T ^ t` fix the constant vacuum `1` whenever `T 1 = 1`. -/
lemma transferOp_pow_fix_vac
    (T : BoundedMeasurableObs Ω →ₗ[ℝ] BoundedMeasurableObs Ω)
    (hVac : T 1 = 1) (t : ℕ) :
    (T ^ t) 1 = 1 := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ']
    change T ((T ^ k) 1) = 1
    rw [ih, hVac]

/-- Powers `T ^ t` preserve the vacuum-orthogonal subspace `{f | ∫ f ∂μ_stat = 0}`. -/
theorem vacOrthoObs_pow_invariant (μ_stat : Measure Ω)
    (T : BoundedMeasurableObs Ω →ₗ[ℝ] BoundedMeasurableObs Ω)
    (hSymm : ∀ f g, l2Inner μ_stat f (T g) = l2Inner μ_stat (T f) g)
    (hVac : T 1 = 1) (t : ℕ)
    {f : BoundedMeasurableObs Ω} (hf : IsVacOrthoObs μ_stat f) :
    IsVacOrthoObs μ_stat ((T ^ t) f) := by
  induction t with
  | zero => exact hf
  | succ k ih =>
    rw [pow_succ']
    exact vacOrthoObs_invariant μ_stat T hSymm hVac ih

/-- Spectral-gap iteration on vacuum-orthogonal observables:
    `‖(T ^ t) g‖₂ ≤ lam1 ^ t * ‖g‖₂`. -/
theorem transferOp_pow_l2Norm_le (μ_stat : Measure Ω)
    (T : BoundedMeasurableObs Ω →ₗ[ℝ] BoundedMeasurableObs Ω)
    {lam1 : ℝ} (hlam0 : 0 ≤ lam1)
    (hSymm : ∀ f g, l2Inner μ_stat f (T g) = l2Inner μ_stat (T f) g)
    (hVac : T 1 = 1)
    (hGap : ∀ g, IsVacOrthoObs μ_stat g → l2Norm μ_stat (T g) ≤ lam1 * l2Norm μ_stat g)
    (t : ℕ) {g : BoundedMeasurableObs Ω} (hg : IsVacOrthoObs μ_stat g) :
    l2Norm μ_stat ((T ^ t) g) ≤ lam1 ^ t * l2Norm μ_stat g := by
  induction t with
  | zero =>
    change l2Norm μ_stat g ≤ 1 * l2Norm μ_stat g
    linarith
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change l2Norm μ_stat (T ((T ^ k) g)) ≤ lam1 * lam1 ^ k * l2Norm μ_stat g
    have hmem : IsVacOrthoObs μ_stat ((T ^ k) g) :=
      vacOrthoObs_pow_invariant μ_stat T hSymm hVac k hg
    calc
      l2Norm μ_stat (T ((T ^ k) g))
          ≤ lam1 * l2Norm μ_stat ((T ^ k) g) := hGap _ hmem
      _ ≤ lam1 * (lam1 ^ k * l2Norm μ_stat g) := mul_le_mul_of_nonneg_left ih hlam0
      _ = lam1 * lam1 ^ k * l2Norm μ_stat g := by ring

/-- **Main Theorem 3a (Temporal Connected Correlation Decay from Spectral Gap):**
    For any `L²(μ_stat)`-symmetric transfer operator `T_norm` fixing `1` with spectral gap
    `‖T_norm g‖₂ ≤ lam1 * ‖g‖₂` on `{g | ∫ g ∂μ_stat = 0}` (`0 ≤ lam1`),
    `|⟨f, T_norm^t g⟩| ≤ lam1^t * ‖f‖₂ * ‖g‖₂` for all `f` and all vacuum-orthogonal `g`. -/
theorem connected_correlator_decay_of_spectral_gap (μ_stat : Measure Ω) [IsFiniteMeasure μ_stat]
    (T_norm : BoundedMeasurableObs Ω →ₗ[ℝ] BoundedMeasurableObs Ω)
    {lam1 : ℝ} (hlam0 : 0 ≤ lam1)
    (hSymm : ∀ f g, l2Inner μ_stat f (T_norm g) = l2Inner μ_stat (T_norm f) g)
    (hVac : T_norm 1 = 1)
    (hGap : ∀ g, IsVacOrthoObs μ_stat g → l2Norm μ_stat (T_norm g) ≤ lam1 * l2Norm μ_stat g)
    (t : ℕ) (f g : BoundedMeasurableObs Ω) (hg : IsVacOrthoObs μ_stat g) :
    |l2Inner μ_stat f ((T_norm ^ t) g)| ≤
      lam1 ^ t * l2Norm μ_stat f * l2Norm μ_stat g := by
  have hcs := abs_l2Inner_le μ_stat f ((T_norm ^ t) g)
  have hpow := transferOp_pow_l2Norm_le μ_stat T_norm hlam0 hSymm hVac hGap t hg
  calc
    |l2Inner μ_stat f ((T_norm ^ t) g)|
        ≤ l2Norm μ_stat f * l2Norm μ_stat ((T_norm ^ t) g) := hcs
    _ ≤ l2Norm μ_stat f * (lam1 ^ t * l2Norm μ_stat g) :=
          mul_le_mul_of_nonneg_left hpow (l2Norm_nonneg μ_stat f)
    _ = lam1 ^ t * l2Norm μ_stat f * l2Norm μ_stat g := by ring

/-- **Main Theorem 3b (Exponential Mass-Gap Decay with `m_lat = -log lam1 > 0`):**
    When `0 < lam1 < 1`, the lattice mass gap `m_lat := -Real.log lam1` is strictly positive
    and `|⟨f, T_norm^t g⟩| ≤ exp (-m_lat * t) * ‖f‖₂ * ‖g‖₂`. -/
theorem connected_correlator_exp_decay_of_spectral_gap (μ_stat : Measure Ω)
    [IsFiniteMeasure μ_stat]
    (T_norm : BoundedMeasurableObs Ω →ₗ[ℝ] BoundedMeasurableObs Ω)
    {lam1 : ℝ} (hlam_pos : 0 < lam1) (hlam_lt : lam1 < 1)
    (hSymm : ∀ f g, l2Inner μ_stat f (T_norm g) = l2Inner μ_stat (T_norm f) g)
    (hVac : T_norm 1 = 1)
    (hGap : ∀ g, IsVacOrthoObs μ_stat g → l2Norm μ_stat (T_norm g) ≤ lam1 * l2Norm μ_stat g)
    (t : ℕ) (f g : BoundedMeasurableObs Ω) (hg : IsVacOrthoObs μ_stat g) :
    0 < -Real.log lam1 ∧
      |l2Inner μ_stat f ((T_norm ^ t) g)| ≤
        Real.exp (-(-Real.log lam1) * (t : ℝ)) * l2Norm μ_stat f * l2Norm μ_stat g := by
  have hm_pos : 0 < -Real.log lam1 := neg_pos.mpr (Real.log_neg hlam_pos hlam_lt)
  refine ⟨hm_pos, ?_⟩
  have hdec := connected_correlator_decay_of_spectral_gap μ_stat T_norm (le_of_lt hlam_pos)
    hSymm hVac hGap t f g hg
  have hexp : lam1 ^ t = Real.exp (-(-Real.log lam1) * (t : ℝ)) := by
    rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hlam_pos]
  rwa [hexp] at hdec

/-- Exact connected two-point identity on a probability measure `μ_stat`:
    `⟨f_conn, T^t g_conn⟩ = ⟨f, T^t g⟩ - (∫ f) * (∫ g)`. -/
theorem connected_twoPoint_eq (μ_stat : Measure Ω) [IsProbabilityMeasure μ_stat]
    (T_norm : BoundedMeasurableObs Ω →ₗ[ℝ] BoundedMeasurableObs Ω)
    (hSymm : ∀ f g, l2Inner μ_stat f (T_norm g) = l2Inner μ_stat (T_norm f) g)
    (hVac : T_norm 1 = 1) (t : ℕ) (f g : BoundedMeasurableObs Ω) :
    l2Inner μ_stat (vacSubtractObs μ_stat f) ((T_norm ^ t) (vacSubtractObs μ_stat g)) =
      l2Inner μ_stat f ((T_norm ^ t) g) - (∫ U, f U ∂μ_stat) * (∫ U, g U ∂μ_stat) := by
  have hTpow_symm : ∀ a b, l2Inner μ_stat a ((T_norm ^ t) b) = l2Inner μ_stat ((T_norm ^ t) a) b := by
    induction t with
    | zero => intro a b; rfl
    | succ k ih =>
      intro a b
      calc
        l2Inner μ_stat a ((T_norm ^ (k + 1)) b)
            = l2Inner μ_stat a (T_norm ((T_norm ^ k) b)) := by rw [pow_succ']; rfl
        _ = l2Inner μ_stat (T_norm a) ((T_norm ^ k) b) := hSymm a _
        _ = l2Inner μ_stat ((T_norm ^ k) (T_norm a)) b := ih (T_norm a) b
        _ = l2Inner μ_stat ((T_norm ^ (k + 1)) a) b := by rw [pow_succ]; rfl
  have hTpow_vac : (T_norm ^ t) 1 = 1 := transferOp_pow_fix_vac T_norm hVac t
  have h1_int : ∀ h : BoundedMeasurableObs Ω, l2Inner μ_stat h 1 = ∫ U, h U ∂μ_stat := fun h => by
    unfold l2Inner; refine integral_congr_ae (Eventually.of_forall fun U => by simp)
  have h1_1 : l2Inner μ_stat (1 : BoundedMeasurableObs Ω) 1 = 1 := by
    rw [h1_int 1]
    change ∫ _U, (1 : ℝ) ∂μ_stat = 1
    rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
  have h1_Tg : l2Inner μ_stat 1 ((T_norm ^ t) g) = ∫ U, g U ∂μ_stat := by
    rw [hTpow_symm, hTpow_vac, l2Inner_comm, h1_int]
  unfold vacSubtractObs
  rw [map_sub, map_smul, hTpow_vac, l2Inner_sub_left, l2Inner_sub_right, l2Inner_sub_right,
    l2Inner_smul_left, l2Inner_smul_left, l2Inner_smul_right, l2Inner_smul_right,
    h1_int f, h1_Tg, h1_1]
  ring

/-- **Full Connected Two-Point Exponential Decay on a Stationary Probability Measure:**
    `|⟨f, T_norm^t g⟩ - ⟨f⟩⟨g⟩| ≤ exp (-m_lat * t) * ‖f_conn‖₂ * ‖g_conn‖₂`
    with `m_lat = -Real.log lam1 > 0`. -/
theorem connected_twoPoint_exp_decay (μ_stat : Measure Ω) [IsProbabilityMeasure μ_stat]
    (T_norm : BoundedMeasurableObs Ω →ₗ[ℝ] BoundedMeasurableObs Ω)
    {lam1 : ℝ} (hlam_pos : 0 < lam1) (hlam_lt : lam1 < 1)
    (hSymm : ∀ f g, l2Inner μ_stat f (T_norm g) = l2Inner μ_stat (T_norm f) g)
    (hVac : T_norm 1 = 1)
    (hGap : ∀ g, IsVacOrthoObs μ_stat g → l2Norm μ_stat (T_norm g) ≤ lam1 * l2Norm μ_stat g)
    (t : ℕ) (f g : BoundedMeasurableObs Ω) :
    0 < -Real.log lam1 ∧
      |l2Inner μ_stat f ((T_norm ^ t) g) - (∫ U, f U ∂μ_stat) * (∫ U, g U ∂μ_stat)| ≤
        Real.exp (-(-Real.log lam1) * (t : ℝ)) *
          l2Norm μ_stat (vacSubtractObs μ_stat f) *
          l2Norm μ_stat (vacSubtractObs μ_stat g) := by
  rw [← connected_twoPoint_eq μ_stat T_norm hSymm hVac t f g]
  exact connected_correlator_exp_decay_of_spectral_gap μ_stat T_norm hlam_pos hlam_lt
    hSymm hVac hGap t (vacSubtractObs μ_stat f) (vacSubtractObs μ_stat g)
    (vacSubtractObs_isVacOrtho μ_stat g)

/-- **Main Theorem 3c (Uniform-in-Volume Physical Mass Gap on 4D `SU(2)` Spatial Slices):**
    Given a sequence of spatial lattice volumes `M_vol : ℕ → ℕ`, stationary probability
    measures `μ_L` on `SliceConfig (M_vol L)`, and symmetric vacuum-preserving transfer
    operators `T_L` satisfying a **volume-uniform** spectral-gap bound `0 < lam1 < 1`
    independent of `L`, there exists a single strictly positive mass gap
    `m_lat = -Real.log lam1 > 0` independent of spatial volume `L` such that for every
    volume `L`, every time separation `t : ℕ`, and all observables `f, g`:
    `|⟨f, T_L^t g⟩ - ⟨f⟩⟨g⟩| ≤ exp (-m_lat * t) * ‖f_conn‖₂ * ‖g_conn‖₂`. -/
theorem uniform_volume_connected_correlator_exp_decay
    (M_vol : ℕ → ℕ)
    (μ_vol : ∀ L : ℕ, Measure (SliceConfig (M_vol L)))
    [∀ L : ℕ, IsProbabilityMeasure (μ_vol L)]
    (T_vol : ∀ L : ℕ,
      BoundedMeasurableObs (SliceConfig (M_vol L)) →ₗ[ℝ]
        BoundedMeasurableObs (SliceConfig (M_vol L)))
    {lam1 : ℝ} (hlam_pos : 0 < lam1) (hlam_lt : lam1 < 1)
    (hSymm : ∀ L f g, l2Inner (μ_vol L) f (T_vol L g) = l2Inner (μ_vol L) (T_vol L f) g)
    (hVac : ∀ L, T_vol L 1 = 1)
    (hGap : ∀ L g, IsVacOrthoObs (μ_vol L) g →
      l2Norm (μ_vol L) (T_vol L g) ≤ lam1 * l2Norm (μ_vol L) g) :
    ∃ m_lat : ℝ, 0 < m_lat ∧
      ∀ (L t : ℕ) (f g : BoundedMeasurableObs (SliceConfig (M_vol L))),
        |l2Inner (μ_vol L) f ((T_vol L ^ t) g) -
            (∫ U, f U ∂(μ_vol L)) * (∫ U, g U ∂(μ_vol L))| ≤
          Real.exp (-m_lat * (t : ℝ)) *
            l2Norm (μ_vol L) (vacSubtractObs (μ_vol L) f) *
            l2Norm (μ_vol L) (vacSubtractObs (μ_vol L) g) := by
  refine ⟨-Real.log lam1, neg_pos.mpr (Real.log_neg hlam_pos hlam_lt), fun L t f g => ?_⟩
  exact (connected_twoPoint_exp_decay (μ_vol L) (T_vol L) hlam_pos hlam_lt
    (hSymm L) (hVac L) (hGap L) t f g).2

/-- Direct bridge to `OSHilbertCompletion.osHilbert_connected_correlator_exp_decay`
    for `wilsonTransferOpHilbert` on the completed `L²(μ)` Hilbert space. -/
theorem wilsonTransferOpHilbert_connected_correlator_exp_decay {M : ℕ}
    (μ : Measure (SliceConfig M)) [IsFiniteMeasure μ]
    {β M_sp Z_slice lam1 : ℝ} (hβ : 0 ≤ β) (hZ : 0 < Z_slice)
    (hlam_pos : 0 < lam1) (hlam_lt : lam1 < 1)
    {S_spatial : BoundedMeasurableObs (SliceConfig M)}
    (hS : ∀ U, |S_spatial U| ≤ M_sp)
    {Ω_vac : OSHilbert (l2OSForm μ)} (hΩ : ‖Ω_vac‖ = 1)
    (hVac : wilsonTransferOpHilbert μ hβ hZ hS Ω_vac = Ω_vac)
    (hGap : ∀ ψ ∈ vacOrtho Ω_vac,
      ‖wilsonTransferOpHilbert μ hβ hZ hS ψ‖ ≤ lam1 * ‖ψ‖)
    (t : ℕ) (ψ φ : OSHilbert (l2OSForm μ)) :
    0 < -Real.log lam1 ∧
      |⟪ψ, ((wilsonTransferOpHilbert μ hβ hZ hS) ^ t) φ⟫ - ⟪Ω_vac, ψ⟫ * ⟪Ω_vac, φ⟫| ≤
        Real.exp (-(-Real.log lam1) * (t : ℝ)) *
          ‖vacSubtract Ω_vac ψ‖ * ‖vacSubtract Ω_vac φ‖ := by
  have hm_pos : 0 < -Real.log lam1 := neg_pos.mpr (Real.log_neg hlam_pos hlam_lt)
  refine ⟨hm_pos, ?_⟩
  have hGap' : ∀ ψ ∈ vacOrtho Ω_vac,
      ‖wilsonTransferOpHilbert μ hβ hZ hS ψ‖ ≤ Real.exp (-(-Real.log lam1)) * ‖ψ‖ := by
    intro ψ hψ
    rw [neg_neg, Real.exp_log hlam_pos]
    exact hGap ψ hψ
  exact osHilbert_connected_correlator_exp_decay (l2OSForm μ)
    (wilsonTransferOpNorm μ β S_spatial Z_slice)
    (div_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) ENNReal.toReal_nonneg) (le_of_lt hZ))
    hm_pos
    (fun f g => by
      change l2Inner μ ((1 / Z_slice) • wilsonTransferOp μ β S_spatial f) g =
        l2Inner μ f ((1 / Z_slice) • wilsonTransferOp μ β S_spatial g)
      rw [l2Inner_smul_left, l2Inner_smul_right, wilsonTransferOp_selfAdjoint])
    (fun f => by
      change l2Inner μ (wilsonTransferOpNorm μ β S_spatial Z_slice f)
          (wilsonTransferOpNorm μ β S_spatial Z_slice f) ≤
        (Real.exp (2 * M_sp + β * (M : ℝ)) * (μ Set.univ).toReal / Z_slice) ^ 2 * l2Inner μ f f
      rw [l2Inner_self_eq_l2NormSq, l2Inner_self_eq_l2NormSq, ← l2Norm_sq, ← l2Norm_sq, ← mul_pow]
      exact pow_le_pow_left₀ (l2Norm_nonneg μ _)
        (wilsonTransferOpNorm_l2Norm_le μ hβ hZ hS f) 2)
    hΩ hVac hGap' t ψ φ

end SpectralGapDecay

end MathIR.YM.PhysicalWilsonTransferOperator

#print axioms MathIR.YM.PhysicalWilsonTransferOperator.quatMul_conj_zero
#print axioms MathIR.YM.PhysicalWilsonTransferOperator.wilsonKernel_reflection_positive
#print axioms MathIR.YM.PhysicalWilsonTransferOperator.wilsonTransferOp_selfAdjoint
#print axioms MathIR.YM.PhysicalWilsonTransferOperator.wilsonTransferOp_pos
#print axioms MathIR.YM.PhysicalWilsonTransferOperator.wilsonTransferOp_l2Norm_le
#print axioms MathIR.YM.PhysicalWilsonTransferOperator.symmNonnegKernelOp_l2Norm_le_of_rowSum
#print axioms MathIR.YM.PhysicalWilsonTransferOperator.wilsonOSForm_hilbert_inner_mk
#print axioms MathIR.YM.PhysicalWilsonTransferOperator.wilsonTransferOpHilbert_selfAdjoint
#print axioms MathIR.YM.PhysicalWilsonTransferOperator.connected_correlator_exp_decay_of_spectral_gap
#print axioms MathIR.YM.PhysicalWilsonTransferOperator.uniform_volume_connected_correlator_exp_decay
#print axioms MathIR.YM.PhysicalWilsonTransferOperator.wilsonTransferOpHilbert_connected_correlator_exp_decay
