/-
  MathIR/YM/PhysicalSU2WilsonMeasure.lean
  ---------------------------------------
  Constructive Continuous Physical 4D `SU(2)` Wilson Lattice Gauge Measure
  (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`, zero warnings,
  standard axioms only).

  Addresses Priority A of the constructive Yang–Mills wave
  (`proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md`, Categories C & D):
  constructs the actual continuous unit-quaternion Lie group `SU(2) ≅ S³`,
  the actual finite-volume 4D `SU(2)` Wilson lattice gauge action, local gauge
  invariance, partition function, probability measure, and the exact single-link
  6-staple conditional Boltzmann reduction to `ContinuousS3IntegralBridge.s3Weight`.

  What this module establishes (proved in Lean 4.32.0 with Mathlib):
  1. **Continuous `SU(2) ≅ S³` Unit-Quaternion Group (`SU2`):**
     - Unit quaternions `(q0, q1, q2, q3) ∈ ℝ⁴` with `q0² + q1² + q2² + q3² = 1`.
     - Explicit Hamilton multiplication `mul`, conjugate inverse `inv`, identity `one`,
       and full `Group SU2` instance (verified via Euler's four-square identity).
     - Induced subspace topology and Borel measurable structure (`TopologicalSpace SU2`,
       `MeasurableSpace SU2`, `BorelSpace SU2`) with proved continuity and measurability
       of multiplication, inversion, coordinates, and half-trace.
     - Exact half-trace `halfTr U := U.q0` (`= ½ ReTr(U)`):
       * `|halfTr U| ≤ 1` (`abs_halfTr_le_one`),
       * `halfTr U⁻¹ = halfTr U` (`halfTr_inv`),
       * Exact cyclicity `halfTr (U * V) = halfTr (V * U)` (`halfTr_mul_comm`),
       * Exact conjugation invariance `halfTr (g * U * g⁻¹) = halfTr U` (`halfTr_conj`),
       * Exact `ℝ⁴` inner-product identity `halfTr (U * V⁻¹) = U · V` (`halfTr_mul_inv_eq_dot`).
  2. **Actual 4D Finite-Volume Wilson Action, Local Gauge Invariance & Partition Function:**
     - `FiniteGaugeLattice`: general finite oriented lattice `(V, E, P)` with closed
       4-edge plaquettes `U_p = U(e₁) U(e₂) U(e₃)⁻¹ U(e₄)⁻¹`, together with the concrete
       4D periodic hypercubic lattice `torus4DLattice N` on `(ℤ/Nℤ)⁴`.
     - Local gauge transformation `gaugeTransform L g U e = g(src e) * U e * (g(dst e))⁻¹`.
     - Exact plaquette covariance `plaqHolonomy L (gaugeTransform L g U) p = g(src(e₁ p)) * plaqHolonomy L U p * (g(src(e₁ p)))⁻¹`,
       exact plaquette half-trace invariance (`halfTr_plaqHolonomy_gauge_invariant`),
       and exact full Wilson action & Boltzmann weight local gauge invariance
       (`wilsonAction_gauge_invariant`, `wilsonWeight_gauge_invariant`).
     - Proved measurability and integrability of `wilsonWeight L β` for every probability
       measure `μ` on `GaugeConfig L`, explicit positive partition-function bounds
       `exp(-|β| * |P|) ≤ wilsonZ L μ β ≤ exp(|β| * |P|)` and `0 < wilsonZ L μ β`
       (`wilsonZ_bounds`, `wilsonZ_pos`), and construction of the actual normalized
       finite-volume Wilson probability measure `wilsonMeasure L μ β` with
       `IsProbabilityMeasure (wilsonMeasure L μ β)`.
  3. **Exact Single-Link 6-Staple Conditional Distribution Reduction:**
     - All four plaquette-slot staple identities (`halfTr_plaq_slot1` .. `halfTr_plaq_slot4`),
       reducing every plaquette incident to a link `ℓ` to `halfTr (U ℓ * S⁻¹)`.
     - Ambient `ℝ⁴` quaternion algebra `Quat4` with Euclidean inner product `Quat4.dot`,
       norm `Quat4.norm`, Cauchy–Schwarz (`Quat4.abs_dot_le_norm_mul`), triangle inequality
       (`Quat4.norm_add_le`, `Quat4.norm_sum_le`), and staple-sum bound
       `Quat4.norm (stapleSum staples) ≤ Fintype.card ι` (`norm_stapleSum_le`;
       `≤ 6` for 4D 6-staple links, `norm_stapleSum_le_six`).
     - Exact polar normalization `normalizeQuat4 W hW : SU2` giving
       `U · W = ‖W‖ * halfTr (U * V⁻¹)` and exact conditional Boltzmann factorization
       `exp(β * ∑ s, halfTr(U * S_s⁻¹)) = exp((β * ‖W‖) * halfTr(U * V⁻¹))`,
       with `|β * ‖W‖| ≤ 6 * |β|` (and `β * ‖W‖ ∈ [0, 6 β]` for `0 ≤ β`), directly
       matching `MathIR.YM.ContinuousS3IntegralBridge.s3Weight (β * ‖W‖) (halfTr (U * V⁻¹))`.

  `what_it_does_not_establish`:
  - Does NOT construct the normalized left/right-invariant Haar probability measure
    on `SU(2) ≅ S³` from scratch (instead parameterizes `wilsonZ` and `wilsonMeasure`
    over any probability measure `μ` on `E → SU2`, such as the product Haar measure).
  - Does NOT prove the Weyl integration formula reducing `∫_{SU(2)} f(halfTr(U * V⁻¹)) dH(U)`
    to `(2 / π) ∫_{-1}^1 f(x) √(1 - x²) dx` (connects the exact pointwise conditional
    Boltzmann weight `exp(z * halfTr(U * V⁻¹))` directly to `s3Weight z`).
  - Does NOT establish the infinite-volume limit, continuum limit, or Yang–Mills mass gap.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.ContinuousS3IntegralBridge

set_option maxHeartbeats 400000

open scoped BigOperators
open MeasureTheory Set
open MathIR.YM.ContinuousS3IntegralBridge

namespace MathIR.YM.PhysicalSU2WilsonMeasure

-- ============================================================================
-- Section 1: Continuous `SU(2) ≅ S³` Unit-Quaternion Group
-- ============================================================================

/-- Continuous `SU(2) ≅ S³` represented as unit quaternions
    `q₀ + q₁ i + q₂ j + q₃ k ∈ ℝ⁴` with `q₀² + q₁² + q₂² + q₃² = 1`.
    Under the standard isomorphism `U = q₀ I₂ + i (q₁ σ₁ + q₂ σ₂ + q₃ σ₃)`,
    `q₀ = ½ ReTr(U)`. -/
@[ext]
structure SU2 where
  q0 : ℝ
  q1 : ℝ
  q2 : ℝ
  q3 : ℝ
  norm_sq_eq_one : q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1

namespace SU2

/-- Group identity `1 ∈ SU(2)`. -/
def one : SU2 where
  q0 := 1
  q1 := 0
  q2 := 0
  q3 := 0
  norm_sq_eq_one := by norm_num

/-- Explicit Hamilton quaternion multiplication on `SU(2)`, preserving unit norm
    by Euler's four-square identity. -/
def mul (U V : SU2) : SU2 where
  q0 := U.q0 * V.q0 - U.q1 * V.q1 - U.q2 * V.q2 - U.q3 * V.q3
  q1 := U.q0 * V.q1 + U.q1 * V.q0 + U.q2 * V.q3 - U.q3 * V.q2
  q2 := U.q0 * V.q2 - U.q1 * V.q3 + U.q2 * V.q0 + U.q3 * V.q1
  q3 := U.q0 * V.q3 + U.q1 * V.q2 - U.q2 * V.q1 + U.q3 * V.q0
  norm_sq_eq_one := by
    have hfour :
        (U.q0 * V.q0 - U.q1 * V.q1 - U.q2 * V.q2 - U.q3 * V.q3) ^ 2 +
        (U.q0 * V.q1 + U.q1 * V.q0 + U.q2 * V.q3 - U.q3 * V.q2) ^ 2 +
        (U.q0 * V.q2 - U.q1 * V.q3 + U.q2 * V.q0 + U.q3 * V.q1) ^ 2 +
        (U.q0 * V.q3 + U.q1 * V.q2 - U.q2 * V.q1 + U.q3 * V.q0) ^ 2 =
        (U.q0 ^ 2 + U.q1 ^ 2 + U.q2 ^ 2 + U.q3 ^ 2) *
        (V.q0 ^ 2 + V.q1 ^ 2 + V.q2 ^ 2 + V.q3 ^ 2) := by
      ring
    rw [hfour, U.norm_sq_eq_one, V.norm_sq_eq_one, mul_one]

/-- Quaternion conjugate inverse `U⁻¹ = (q₀, -q₁, -q₂, -q₃)` on `SU(2)`. -/
def inv (U : SU2) : SU2 where
  q0 := U.q0
  q1 := -U.q1
  q2 := -U.q2
  q3 := -U.q3
  norm_sq_eq_one := by
    have h := U.norm_sq_eq_one
    linarith [show (-U.q1) ^ 2 = U.q1 ^ 2 by ring,
              show (-U.q2) ^ 2 = U.q2 ^ 2 by ring,
              show (-U.q3) ^ 2 = U.q3 ^ 2 by ring]

instance : One SU2 := ⟨SU2.one⟩
instance : Mul SU2 := ⟨SU2.mul⟩
instance : Inv SU2 := ⟨SU2.inv⟩

@[simp] lemma one_q0 : (1 : SU2).q0 = 1 := rfl
@[simp] lemma one_q1 : (1 : SU2).q1 = 0 := rfl
@[simp] lemma one_q2 : (1 : SU2).q2 = 0 := rfl
@[simp] lemma one_q3 : (1 : SU2).q3 = 0 := rfl

@[simp] lemma mul_q0 (U V : SU2) :
    (U * V).q0 = U.q0 * V.q0 - U.q1 * V.q1 - U.q2 * V.q2 - U.q3 * V.q3 := rfl
@[simp] lemma mul_q1 (U V : SU2) :
    (U * V).q1 = U.q0 * V.q1 + U.q1 * V.q0 + U.q2 * V.q3 - U.q3 * V.q2 := rfl
@[simp] lemma mul_q2 (U V : SU2) :
    (U * V).q2 = U.q0 * V.q2 - U.q1 * V.q3 + U.q2 * V.q0 + U.q3 * V.q1 := rfl
@[simp] lemma mul_q3 (U V : SU2) :
    (U * V).q3 = U.q0 * V.q3 + U.q1 * V.q2 - U.q2 * V.q1 + U.q3 * V.q0 := rfl

@[simp] lemma inv_q0 (U : SU2) : U⁻¹.q0 = U.q0 := rfl
@[simp] lemma inv_q1 (U : SU2) : U⁻¹.q1 = -U.q1 := rfl
@[simp] lemma inv_q2 (U : SU2) : U⁻¹.q2 = -U.q2 := rfl
@[simp] lemma inv_q3 (U : SU2) : U⁻¹.q3 = -U.q3 := rfl

/-- Full `Group SU2` instance proved directly from the unit-quaternion laws. -/
instance : Group SU2 where
  mul := SU2.mul
  one := SU2.one
  inv := SU2.inv
  mul_assoc U V W := by
    ext <;> simp only [mul_q0, mul_q1, mul_q2, mul_q3] <;> ring
  one_mul U := by
    ext <;> simp only [mul_q0, mul_q1, mul_q2, mul_q3, one_q0, one_q1, one_q2, one_q3] <;> ring
  mul_one U := by
    ext <;> simp only [mul_q0, mul_q1, mul_q2, mul_q3, one_q0, one_q1, one_q2, one_q3] <;> ring
  inv_mul_cancel U := by
    ext
    · simp only [mul_q0, SU2.inv, one_q0]
      linarith [U.norm_sq_eq_one]
    · simp only [mul_q1, SU2.inv, one_q1]; ring
    · simp only [mul_q2, SU2.inv, one_q2]; ring
    · simp only [mul_q3, SU2.inv, one_q3]; ring

/-- Coordinate embedding `SU(2) ↪ ℝ × ℝ × ℝ × ℝ`. -/
def toProd (U : SU2) : ℝ × ℝ × ℝ × ℝ :=
  (U.q0, U.q1, U.q2, U.q3)

/-- Subspace topology on `SU(2) ≅ S³` induced by `toProd : SU2 → ℝ⁴`. -/
instance : TopologicalSpace SU2 :=
  TopologicalSpace.induced toProd inferInstance

/-- Borel measurable space on `SU(2) ≅ S³`. -/
instance : MeasurableSpace SU2 := borel SU2

instance : BorelSpace SU2 := ⟨rfl⟩

lemma continuous_toProd : Continuous toProd :=
  continuous_induced_dom

lemma continuous_q0 : Continuous SU2.q0 :=
  continuous_fst.comp continuous_toProd

lemma continuous_q1 : Continuous SU2.q1 :=
  (continuous_fst.comp continuous_snd).comp continuous_toProd

lemma continuous_q2 : Continuous SU2.q2 :=
  (continuous_fst.comp (continuous_snd.comp continuous_snd)).comp continuous_toProd

lemma continuous_q3 : Continuous SU2.q3 :=
  (continuous_snd.comp (continuous_snd.comp continuous_snd)).comp continuous_toProd

lemma continuous_mk_iff {α : Type*} [TopologicalSpace α] (f : α → SU2) :
    Continuous f ↔
      Continuous (fun a => (f a).q0) ∧ Continuous (fun a => (f a).q1) ∧
      Continuous (fun a => (f a).q2) ∧ Continuous (fun a => (f a).q3) := by
  rw [continuous_induced_rng]
  constructor
  · intro hf
    exact ⟨continuous_fst.comp hf,
      (continuous_fst.comp continuous_snd).comp hf,
      (continuous_fst.comp (continuous_snd.comp continuous_snd)).comp hf,
      (continuous_snd.comp (continuous_snd.comp continuous_snd)).comp hf⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact h0.prodMk (h1.prodMk (h2.prodMk h3))

lemma continuous_mul_su2 : Continuous (fun p : SU2 × SU2 => p.1 * p.2) := by
  rw [continuous_mk_iff]
  have h10 : Continuous (fun p : SU2 × SU2 => p.1.q0) := continuous_q0.comp continuous_fst
  have h11 : Continuous (fun p : SU2 × SU2 => p.1.q1) := continuous_q1.comp continuous_fst
  have h12 : Continuous (fun p : SU2 × SU2 => p.1.q2) := continuous_q2.comp continuous_fst
  have h13 : Continuous (fun p : SU2 × SU2 => p.1.q3) := continuous_q3.comp continuous_fst
  have h20 : Continuous (fun p : SU2 × SU2 => p.2.q0) := continuous_q0.comp continuous_snd
  have h21 : Continuous (fun p : SU2 × SU2 => p.2.q1) := continuous_q1.comp continuous_snd
  have h22 : Continuous (fun p : SU2 × SU2 => p.2.q2) := continuous_q2.comp continuous_snd
  have h23 : Continuous (fun p : SU2 × SU2 => p.2.q3) := continuous_q3.comp continuous_snd
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (((h10.mul h20).sub (h11.mul h21)).sub (h12.mul h22)).sub (h13.mul h23)
  · exact (((h10.mul h21).add (h11.mul h20)).add (h12.mul h23)).sub (h13.mul h22)
  · exact (((h10.mul h22).sub (h11.mul h23)).add (h12.mul h20)).add (h13.mul h21)
  · exact (((h10.mul h23).add (h11.mul h22)).sub (h12.mul h21)).add (h13.mul h20)

lemma continuous_inv_su2 : Continuous (fun U : SU2 => U⁻¹) := by
  rw [continuous_mk_iff]
  exact ⟨continuous_q0, continuous_q1.neg, continuous_q2.neg, continuous_q3.neg⟩

lemma measurable_mul_su2 {α : Type*} [MeasurableSpace α] {f g : α → SU2}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => f a * g a) := by
  have h : Measurable (fun p : SU2 × SU2 => p.1 * p.2) := by
    haveI : SecondCountableTopology SU2 :=
      Topology.IsInducing.secondCountableTopology (⟨rfl⟩ : Topology.IsInducing toProd)
    exact continuous_mul_su2.measurable
  exact h.comp (hf.prodMk hg)

lemma measurable_inv_su2 {α : Type*} [MeasurableSpace α] {f : α → SU2}
    (hf : Measurable f) :
    Measurable (fun a => (f a)⁻¹) :=
  continuous_inv_su2.measurable.comp hf

/-- Exact half-trace `½ ReTr(U) = U.q0` on `SU(2)`. -/
def halfTr (U : SU2) : ℝ := U.q0

lemma continuous_halfTr : Continuous halfTr := continuous_q0

lemma measurable_halfTr : Measurable halfTr := continuous_halfTr.measurable

@[simp] theorem halfTr_one : halfTr 1 = 1 := rfl

/-- Exact unit bound `|halfTr U| ≤ 1` for every `U ∈ SU(2)`. -/
theorem abs_halfTr_le_one (U : SU2) : |halfTr U| ≤ 1 := by
  have hsq : (halfTr U) ^ 2 ≤ 1 := by
    have h := U.norm_sq_eq_one
    have h1 : 0 ≤ U.q1 ^ 2 := sq_nonneg _
    have h2 : 0 ≤ U.q2 ^ 2 := sq_nonneg _
    have h3 : 0 ≤ U.q3 ^ 2 := sq_nonneg _
    unfold halfTr
    linarith
  rw [abs_le]
  constructor <;> nlinarith

/-- Inversion invariance: `halfTr (U⁻¹) = halfTr U`. -/
@[simp] theorem halfTr_inv (U : SU2) : halfTr U⁻¹ = halfTr U := rfl

/-- Exact cyclicity of the half-trace: `halfTr (U * V) = halfTr (V * U)`. -/
theorem halfTr_mul_comm (U V : SU2) : halfTr (U * V) = halfTr (V * U) := by
  simp only [halfTr, mul_q0]
  ring

/-- Exact conjugation invariance: `halfTr (g * U * g⁻¹) = halfTr U`. -/
theorem halfTr_conj (g U : SU2) : halfTr (g * U * g⁻¹) = halfTr U := by
  rw [halfTr_mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]

/-- Exact Euclidean inner-product identity in `ℝ⁴`:
    `halfTr (U * V⁻¹) = U.q0 * V.q0 + U.q1 * V.q1 + U.q2 * V.q2 + U.q3 * V.q3`. -/
theorem halfTr_mul_inv_eq_dot (U V : SU2) :
    halfTr (U * V⁻¹) =
      U.q0 * V.q0 + U.q1 * V.q1 + U.q2 * V.q2 + U.q3 * V.q3 := by
  simp only [halfTr, mul_q0, inv_q0, inv_q1, inv_q2, inv_q3]
  ring

/-- Exact cyclic-shift helper for 4-factor plaquette traces. -/
theorem halfTr_mul_assoc_cycle (a b c : SU2) :
    halfTr (a * b * c) = halfTr (b * c * a) := by
  rw [mul_assoc, halfTr_mul_comm]

end SU2

-- ============================================================================
-- Section 2: Finite 4D Gauge Lattice, Local Gauge Invariance & Wilson Measure
-- ============================================================================

/-- General finite oriented lattice `(V, E, P)` with closed 4-edge plaquettes
    `(e1 p, e2 p, e3 p, e4 p)` oriented so that
    `U_p = U(e1 p) * U(e2 p) * U(e3 p)⁻¹ * U(e4 p)⁻¹` is a closed loop based at
    `src (e1 p)`. -/
structure FiniteGaugeLattice where
  V : Type
  E : Type
  P : Type
  [fintypeV : Fintype V]
  [fintypeE : Fintype E]
  [fintypeP : Fintype P]
  [decEqV : DecidableEq V]
  [decEqE : DecidableEq E]
  [decEqP : DecidableEq P]
  src : E → V
  dst : E → V
  e1 : P → E
  e2 : P → E
  e3 : P → E
  e4 : P → E
  closed_12 : ∀ p : P, dst (e1 p) = src (e2 p)
  closed_23 : ∀ p : P, dst (e2 p) = dst (e3 p)
  closed_34 : ∀ p : P, src (e3 p) = dst (e4 p)
  closed_41 : ∀ p : P, src (e4 p) = src (e1 p)

attribute [instance] FiniteGaugeLattice.fintypeV FiniteGaugeLattice.fintypeE
  FiniteGaugeLattice.fintypeP FiniteGaugeLattice.decEqV
  FiniteGaugeLattice.decEqE FiniteGaugeLattice.decEqP

/-- Concrete 4D periodic hypercubic lattice `Λ_N = (ℤ/Nℤ)⁴` (`NeZero N`)
    instantiating `FiniteGaugeLattice` with oriented links `(x, μ)` and
    `6` oriented plaquette planes `μ < ν` at every site `x`. -/
def torus4DLattice (N : ℕ) [NeZero N] : FiniteGaugeLattice where
  V := Fin 4 → ZMod N
  E := (Fin 4 → ZMod N) × Fin 4
  P := (Fin 4 → ZMod N) × { d : Fin 4 × Fin 4 // d.1 < d.2 }
  src e := e.1
  dst e := e.1 + Pi.single e.2 (1 : ZMod N)
  e1 p := (p.1, p.2.1.1)
  e2 p := (p.1 + Pi.single p.2.1.1 (1 : ZMod N), p.2.1.2)
  e3 p := (p.1 + Pi.single p.2.1.2 (1 : ZMod N), p.2.1.1)
  e4 p := (p.1, p.2.1.2)
  closed_12 _ := rfl
  closed_23 p := by
    dsimp only
    abel
  closed_34 _ := rfl
  closed_41 _ := rfl

/-- A gauge field configuration on `L` assigns a continuous `SU(2)` matrix to every edge. -/
abbrev GaugeConfig (L : FiniteGaugeLattice) : Type := L.E → SU2

/-- A local gauge transformation assigns an `SU(2)` element to every vertex. -/
abbrev GaugeTransform (L : FiniteGaugeLattice) : Type := L.V → SU2

/-- Local gauge transformation acting on a gauge configuration:
    `(g · U)(e) = g(src e) * U(e) * g(dst e)⁻¹`. -/
def gaugeTransform (L : FiniteGaugeLattice) (g : GaugeTransform L)
    (U : GaugeConfig L) : GaugeConfig L :=
  fun e => g (L.src e) * U e * (g (L.dst e))⁻¹

/-- Local gauge transformations form a left group action on `GaugeConfig L`:
    identity element acts trivially. -/
theorem gaugeTransform_one (L : FiniteGaugeLattice) (U : GaugeConfig L) :
    gaugeTransform L (fun _ => (1 : SU2)) U = U := by
  funext e
  simp [gaugeTransform]

/-- Local gauge transformations form a left group action on `GaugeConfig L`:
    composition law `(g · h) · U = g · (h · U)`. -/
theorem gaugeTransform_mul (L : FiniteGaugeLattice)
    (g h : GaugeTransform L) (U : GaugeConfig L) :
    gaugeTransform L (fun v => g v * h v) U = gaugeTransform L g (gaugeTransform L h U) := by
  funext e
  simp only [gaugeTransform, mul_inv_rev, mul_assoc]

/-- Plaquette holonomy `U_p = U(e₁) * U(e₂) * U(e₃)⁻¹ * U(e₄)⁻¹`. -/
def plaqHolonomy (L : FiniteGaugeLattice) (U : GaugeConfig L) (p : L.P) : SU2 :=
  U (L.e1 p) * U (L.e2 p) * (U (L.e3 p))⁻¹ * (U (L.e4 p))⁻¹

/-- **Exact Plaquette Gauge Covariance:**
    Under a local gauge transformation `g : V → SU(2)`, every plaquette holonomy
    transforms by pure conjugation at its base vertex `src (e1 p)`:
    `U_p(g · U) = g(src(e1 p)) * U_p(U) * g(src(e1 p))⁻¹`. -/
theorem plaqHolonomy_gaugeTransform (L : FiniteGaugeLattice)
    (g : GaugeTransform L) (U : GaugeConfig L) (p : L.P) :
    plaqHolonomy L (gaugeTransform L g U) p =
      g (L.src (L.e1 p)) * plaqHolonomy L U p * (g (L.src (L.e1 p)))⁻¹ := by
  unfold plaqHolonomy gaugeTransform
  have h12 := L.closed_12 p
  have h23 := L.closed_23 p
  have h34 := L.closed_34 p
  have h41 := L.closed_41 p
  simp only [mul_inv_rev, inv_inv]
  rw [← h12, ← h23, h34, h41]
  simp only [mul_assoc, inv_mul_cancel_left]

/-- **Exact Local Gauge Invariance of Every Plaquette Half-Trace:**
    `½ ReTr(U_p(g · U)) = ½ ReTr(U_p(U))`. -/
theorem halfTr_plaqHolonomy_gauge_invariant (L : FiniteGaugeLattice)
    (g : GaugeTransform L) (U : GaugeConfig L) (p : L.P) :
    SU2.halfTr (plaqHolonomy L (gaugeTransform L g U) p) =
      SU2.halfTr (plaqHolonomy L U p) := by
  rw [plaqHolonomy_gaugeTransform, SU2.halfTr_conj]

/-- Finite-volume 4D `SU(2)` Wilson action:
    `S_W(U) = β * ∑_{p ∈ P} ½ ReTr(U_p)`. -/
def wilsonAction (L : FiniteGaugeLattice) (β : ℝ) (U : GaugeConfig L) : ℝ :=
  β * ∑ p : L.P, SU2.halfTr (plaqHolonomy L U p)

/-- **Exact Local Gauge Invariance of the Full Wilson Action:**
    `S_W(g · U) = S_W(U)` for every local gauge transformation `g : V → SU(2)`. -/
theorem wilsonAction_gauge_invariant (L : FiniteGaugeLattice) (β : ℝ)
    (g : GaugeTransform L) (U : GaugeConfig L) :
    wilsonAction L β (gaugeTransform L g U) = wilsonAction L β U := by
  unfold wilsonAction
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  exact halfTr_plaqHolonomy_gauge_invariant L g U p

/-- Finite-volume `SU(2)` Wilson Boltzmann weight `exp(S_W(U))`. -/
noncomputable def wilsonWeight (L : FiniteGaugeLattice) (β : ℝ) (U : GaugeConfig L) : ℝ :=
  Real.exp (wilsonAction L β U)

/-- **Exact Local Gauge Invariance of the Wilson Boltzmann Weight:**
    `exp(S_W(g · U)) = exp(S_W(U))`. -/
theorem wilsonWeight_gauge_invariant (L : FiniteGaugeLattice) (β : ℝ)
    (g : GaugeTransform L) (U : GaugeConfig L) :
    wilsonWeight L β (gaugeTransform L g U) = wilsonWeight L β U := by
  unfold wilsonWeight
  rw [wilsonAction_gauge_invariant]

/-- Uniform action bound: `|S_W(U)| ≤ |β| * |P|`. -/
theorem abs_wilsonAction_le (L : FiniteGaugeLattice) (β : ℝ) (U : GaugeConfig L) :
    |wilsonAction L β U| ≤ |β| * (Fintype.card L.P : ℝ) := by
  unfold wilsonAction
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg β)
  calc
    |∑ p : L.P, SU2.halfTr (plaqHolonomy L U p)|
      ≤ ∑ p : L.P, |SU2.halfTr (plaqHolonomy L U p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : L.P, (1 : ℝ) :=
        Finset.sum_le_sum fun p _ => SU2.abs_halfTr_le_one _
    _ = (Fintype.card L.P : ℝ) := by
        simp [Finset.sum_const, Finset.card_univ]

/-- Explicit positive pointwise lower and upper bounds on the Wilson Boltzmann weight. -/
theorem wilsonWeight_bounds (L : FiniteGaugeLattice) (β : ℝ) (U : GaugeConfig L) :
    Real.exp (-(|β| * (Fintype.card L.P : ℝ))) ≤ wilsonWeight L β U ∧
      wilsonWeight L β U ≤ Real.exp (|β| * (Fintype.card L.P : ℝ)) := by
  have h := abs_le.mp (abs_wilsonAction_le L β U)
  exact ⟨Real.exp_le_exp.mpr h.1, Real.exp_le_exp.mpr h.2⟩

theorem wilsonWeight_pos (L : FiniteGaugeLattice) (β : ℝ) (U : GaugeConfig L) :
    0 < wilsonWeight L β U :=
  Real.exp_pos _

/-- Measurability of every plaquette holonomy with respect to the product σ-algebra on `E → SU2`. -/
lemma measurable_plaqHolonomy (L : FiniteGaugeLattice) (p : L.P) :
    Measurable (fun U : GaugeConfig L => plaqHolonomy L U p) := by
  unfold plaqHolonomy
  have h1 : Measurable (fun U : GaugeConfig L => U (L.e1 p)) := measurable_pi_apply (L.e1 p)
  have h2 : Measurable (fun U : GaugeConfig L => U (L.e2 p)) := measurable_pi_apply (L.e2 p)
  have h3 : Measurable (fun U : GaugeConfig L => (U (L.e3 p))⁻¹) :=
    SU2.measurable_inv_su2 (measurable_pi_apply (L.e3 p))
  have h4 : Measurable (fun U : GaugeConfig L => (U (L.e4 p))⁻¹) :=
    SU2.measurable_inv_su2 (measurable_pi_apply (L.e4 p))
  exact SU2.measurable_mul_su2
    (SU2.measurable_mul_su2 (SU2.measurable_mul_su2 h1 h2) h3) h4

/-- Measurability of the full Wilson action `U ↦ S_W(U)`. -/
lemma measurable_wilsonAction (L : FiniteGaugeLattice) (β : ℝ) :
    Measurable (wilsonAction L β) := by
  unfold wilsonAction
  refine measurable_const.mul ?_
  refine Finset.measurable_sum Finset.univ fun p _ => ?_
  exact SU2.measurable_halfTr.comp (measurable_plaqHolonomy L p)

/-- Measurability of the Wilson Boltzmann weight `U ↦ exp(S_W(U))`. -/
lemma measurable_wilsonWeight (L : FiniteGaugeLattice) (β : ℝ) :
    Measurable (wilsonWeight L β) :=
  Real.measurable_exp.comp (measurable_wilsonAction L β)

/-- Unconditional integrability of the Wilson Boltzmann weight with respect to any
    finite (in particular, probability) measure `μ` on `GaugeConfig L`. -/
theorem wilsonWeight_integrable (L : FiniteGaugeLattice)
    (μ : Measure (GaugeConfig L)) [IsFiniteMeasure μ] (β : ℝ) :
    Integrable (wilsonWeight L β) μ := by
  refine Integrable.of_bound (measurable_wilsonWeight L β).aestronglyMeasurable
    (Real.exp (|β| * (Fintype.card L.P : ℝ))) ?_
  refine Filter.Eventually.of_forall fun U => ?_
  rw [Real.norm_eq_abs, abs_of_pos (wilsonWeight_pos L β U)]
  exact (wilsonWeight_bounds L β U).2

/-- Finite-volume `SU(2)` Wilson partition function
    `Z_{β,Λ} = ∫ exp(β ∑_p ½ ReTr(U_p)) dμ(U)` for a reference probability measure `μ`
    (e.g. product Haar measure on `E → SU2`). -/
noncomputable def wilsonZ (L : FiniteGaugeLattice)
    (μ : Measure (GaugeConfig L)) (β : ℝ) : ℝ :=
  ∫ U, wilsonWeight L β U ∂μ

/-- **Explicit Positive Partition-Function Bounds:**
    For every probability measure `μ` on `E → SU(2)` and every real coupling `β`,
    `exp(-|β| * |P|) ≤ Z_{β,Λ} ≤ exp(|β| * |P|)`. -/
theorem wilsonZ_bounds (L : FiniteGaugeLattice)
    (μ : Measure (GaugeConfig L)) [IsProbabilityMeasure μ] (β : ℝ) :
    Real.exp (-(|β| * (Fintype.card L.P : ℝ))) ≤ wilsonZ L μ β ∧
      wilsonZ L μ β ≤ Real.exp (|β| * (Fintype.card L.P : ℝ)) := by
  have hint := wilsonWeight_integrable L μ β
  have hconst_lo : Integrable (fun _ : GaugeConfig L => Real.exp (-(|β| * (Fintype.card L.P : ℝ)))) μ :=
    integrable_const _
  have hconst_hi : Integrable (fun _ : GaugeConfig L => Real.exp (|β| * (Fintype.card L.P : ℝ))) μ :=
    integrable_const _
  have hlo : ∫ _U : GaugeConfig L, Real.exp (-(|β| * (Fintype.card L.P : ℝ))) ∂μ ≤ wilsonZ L μ β :=
    integral_mono hconst_lo hint fun U => (wilsonWeight_bounds L β U).1
  have hhi : wilsonZ L μ β ≤ ∫ _U : GaugeConfig L, Real.exp (|β| * (Fintype.card L.P : ℝ)) ∂μ :=
    integral_mono hint hconst_hi fun U => (wilsonWeight_bounds L β U).2
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- **Strict Positivity of the Finite-Volume `SU(2)` Wilson Partition Function:**
    `0 < Z_{β,Λ}` for every probability measure `μ` and every real coupling `β`. -/
theorem wilsonZ_pos (L : FiniteGaugeLattice)
    (μ : Measure (GaugeConfig L)) [IsProbabilityMeasure μ] (β : ℝ) :
    0 < wilsonZ L μ β :=
  lt_of_lt_of_le (Real.exp_pos _) (wilsonZ_bounds L μ β).1

/-- The actual normalized finite-volume 4D `SU(2)` Wilson probability measure:
    `dμ_{β,Λ}(U) = Z_{β,Λ}⁻¹ * exp(S_W(U)) dμ(U)`. -/
noncomputable def wilsonMeasure (L : FiniteGaugeLattice)
    (μ : Measure (GaugeConfig L)) (β : ℝ) : Measure (GaugeConfig L) :=
  (ENNReal.ofReal (wilsonZ L μ β))⁻¹ •
    μ.withDensity (fun U => ENNReal.ofReal (wilsonWeight L β U))

/-- The finite-volume `SU(2)` Wilson measure `wilsonMeasure L μ β` is an actual
    Mathlib `IsProbabilityMeasure` whenever `μ` is a probability measure. -/
theorem wilsonMeasure_isProbabilityMeasure (L : FiniteGaugeLattice)
    (μ : Measure (GaugeConfig L)) [IsProbabilityMeasure μ] (β : ℝ) :
    IsProbabilityMeasure (wilsonMeasure L μ β) := by
  constructor
  unfold wilsonMeasure
  rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hint := wilsonWeight_integrable L μ β
  have hnonneg : 0 ≤ᵐ[μ] wilsonWeight L β :=
    Filter.Eventually.of_forall fun U => (wilsonWeight_pos L β U).le
  have hlint : ∫⁻ U, ENNReal.ofReal (wilsonWeight L β U) ∂μ = ENNReal.ofReal (wilsonZ L μ β) :=
    (ofReal_integral_eq_lintegral_ofReal hint hnonneg).symm
  rw [hlint]
  have hZpos : 0 < wilsonZ L μ β := wilsonZ_pos L μ β
  have hne0 : ENNReal.ofReal (wilsonZ L μ β) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  exact ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top

/-- Normalized Wilson expectation `⟨f⟩_{β,Λ} = Z_{β,Λ}⁻¹ ∫ f(U) exp(S_W(U)) dμ(U)`. -/
noncomputable def wilsonExpect (L : FiniteGaugeLattice)
    (μ : Measure (GaugeConfig L)) (β : ℝ) (f : GaugeConfig L → ℝ) : ℝ :=
  (∫ U, f U * wilsonWeight L β U ∂μ) / wilsonZ L μ β

/-- Exact normalization `⟨1⟩_{β,Λ} = 1`. -/
theorem wilsonExpect_one (L : FiniteGaugeLattice)
    (μ : Measure (GaugeConfig L)) [IsProbabilityMeasure μ] (β : ℝ) :
    wilsonExpect L μ β (fun _ => 1) = 1 := by
  unfold wilsonExpect wilsonZ
  simp only [one_mul]
  exact div_self (wilsonZ_pos L μ β).ne'

-- ============================================================================
-- Section 3: Exact Single-Link 6-Staple Reduction to `ContinuousS3IntegralBridge`
-- ============================================================================

/-- Slot-1 staple reduction: `halfTr (u1 * u2 * u3⁻¹ * u4⁻¹) = halfTr (u1 * (u4 * u3 * u2⁻¹)⁻¹)`. -/
theorem halfTr_plaq_slot1 (u1 u2 u3 u4 : SU2) :
    SU2.halfTr (u1 * u2 * u3⁻¹ * u4⁻¹) = SU2.halfTr (u1 * (u4 * u3 * u2⁻¹)⁻¹) := by
  simp only [mul_inv_rev, inv_inv, mul_assoc]

/-- Slot-2 staple reduction: `halfTr (u1 * u2 * u3⁻¹ * u4⁻¹) = halfTr (u2 * (u1⁻¹ * u4 * u3)⁻¹)`. -/
theorem halfTr_plaq_slot2 (u1 u2 u3 u4 : SU2) :
    SU2.halfTr (u1 * u2 * u3⁻¹ * u4⁻¹) = SU2.halfTr (u2 * (u1⁻¹ * u4 * u3)⁻¹) := by
  calc
    SU2.halfTr (u1 * u2 * u3⁻¹ * u4⁻¹)
      = SU2.halfTr (u1 * (u2 * u3⁻¹ * u4⁻¹)) := by simp only [mul_assoc]
    _ = SU2.halfTr ((u2 * u3⁻¹ * u4⁻¹) * u1) := SU2.halfTr_mul_comm _ _
    _ = SU2.halfTr (u2 * (u1⁻¹ * u4 * u3)⁻¹) := by simp only [mul_inv_rev, inv_inv, mul_assoc]

/-- Slot-3 staple reduction: `halfTr (u1 * u2 * u3⁻¹ * u4⁻¹) = halfTr (u3 * (u4⁻¹ * u1 * u2)⁻¹)`. -/
theorem halfTr_plaq_slot3 (u1 u2 u3 u4 : SU2) :
    SU2.halfTr (u1 * u2 * u3⁻¹ * u4⁻¹) = SU2.halfTr (u3 * (u4⁻¹ * u1 * u2)⁻¹) := by
  calc
    SU2.halfTr (u1 * u2 * u3⁻¹ * u4⁻¹)
      = SU2.halfTr ((u1 * u2 * u3⁻¹ * u4⁻¹)⁻¹) := (SU2.halfTr_inv _).symm
    _ = SU2.halfTr (u4 * (u3 * u2⁻¹ * u1⁻¹)) := by simp only [mul_inv_rev, inv_inv, mul_assoc]
    _ = SU2.halfTr ((u3 * u2⁻¹ * u1⁻¹) * u4) := SU2.halfTr_mul_comm _ _
    _ = SU2.halfTr (u3 * (u4⁻¹ * u1 * u2)⁻¹) := by simp only [mul_inv_rev, inv_inv, mul_assoc]

/-- Slot-4 staple reduction: `halfTr (u1 * u2 * u3⁻¹ * u4⁻¹) = halfTr (u4 * (u1 * u2 * u3⁻¹)⁻¹)`. -/
theorem halfTr_plaq_slot4 (u1 u2 u3 u4 : SU2) :
    SU2.halfTr (u1 * u2 * u3⁻¹ * u4⁻¹) = SU2.halfTr (u4 * (u1 * u2 * u3⁻¹)⁻¹) := by
  calc
    SU2.halfTr (u1 * u2 * u3⁻¹ * u4⁻¹)
      = SU2.halfTr ((u1 * u2 * u3⁻¹ * u4⁻¹)⁻¹) := (SU2.halfTr_inv _).symm
    _ = SU2.halfTr (u4 * (u1 * u2 * u3⁻¹)⁻¹) := by simp only [mul_inv_rev, inv_inv, mul_assoc]

/-- Ambient `ℝ⁴` quaternion vector space for summing `SU(2)` staples `W_ℓ = ∑_s S_{ℓ,s}`. -/
@[ext]
structure Quat4 where
  q0 : ℝ
  q1 : ℝ
  q2 : ℝ
  q3 : ℝ

namespace Quat4

def zero : Quat4 := ⟨0, 0, 0, 0⟩
def add (a b : Quat4) : Quat4 := ⟨a.q0 + b.q0, a.q1 + b.q1, a.q2 + b.q2, a.q3 + b.q3⟩
def smul (c : ℝ) (a : Quat4) : Quat4 := ⟨c * a.q0, c * a.q1, c * a.q2, c * a.q3⟩

instance : Zero Quat4 := ⟨Quat4.zero⟩
instance : Add Quat4 := ⟨Quat4.add⟩

@[simp] lemma zero_q0 : (0 : Quat4).q0 = 0 := rfl
@[simp] lemma zero_q1 : (0 : Quat4).q1 = 0 := rfl
@[simp] lemma zero_q2 : (0 : Quat4).q2 = 0 := rfl
@[simp] lemma zero_q3 : (0 : Quat4).q3 = 0 := rfl

@[simp] lemma add_q0 (a b : Quat4) : (a + b).q0 = a.q0 + b.q0 := rfl
@[simp] lemma add_q1 (a b : Quat4) : (a + b).q1 = a.q1 + b.q1 := rfl
@[simp] lemma add_q2 (a b : Quat4) : (a + b).q2 = a.q2 + b.q2 := rfl
@[simp] lemma add_q3 (a b : Quat4) : (a + b).q3 = a.q3 + b.q3 := rfl

instance : AddCommMonoid Quat4 where
  add := Quat4.add
  zero := Quat4.zero
  add_assoc a b c := by ext <;> simp only [add_q0, add_q1, add_q2, add_q3] <;> ring
  zero_add a := by ext <;> simp only [add_q0, add_q1, add_q2, add_q3, zero_q0, zero_q1, zero_q2, zero_q3, zero_add]
  add_zero a := by ext <;> simp only [add_q0, add_q1, add_q2, add_q3, zero_q0, zero_q1, zero_q2, zero_q3, add_zero]
  add_comm a b := by ext <;> simp only [add_q0, add_q1, add_q2, add_q3] <;> ring
  nsmul := nsmulRec

/-- Euclidean inner product on `ℝ⁴`. -/
def dot (a b : Quat4) : ℝ :=
  a.q0 * b.q0 + a.q1 * b.q1 + a.q2 * b.q2 + a.q3 * b.q3

/-- Squared Euclidean norm `‖a‖²` on `ℝ⁴`. -/
def normSq (a : Quat4) : ℝ :=
  a.q0 ^ 2 + a.q1 ^ 2 + a.q2 ^ 2 + a.q3 ^ 2

/-- Euclidean norm `‖a‖ = √(a₀² + a₁² + a₂² + a₃²)` on `ℝ⁴`. -/
noncomputable def norm (a : Quat4) : ℝ :=
  Real.sqrt (normSq a)

lemma normSq_nonneg (a : Quat4) : 0 ≤ normSq a := by
  unfold normSq
  positivity

lemma norm_nonneg (a : Quat4) : 0 ≤ norm a :=
  Real.sqrt_nonneg _

lemma sq_norm (a : Quat4) : (norm a) ^ 2 = normSq a :=
  Real.sq_sqrt (normSq_nonneg a)

@[simp] lemma norm_zero : norm 0 = 0 := by
  unfold norm normSq
  simp

lemma dot_add_right (a b c : Quat4) : dot a (b + c) = dot a b + dot a c := by
  simp only [dot, add_q0, add_q1, add_q2, add_q3]
  ring

@[simp] lemma dot_zero_right (a : Quat4) : dot a 0 = 0 := by
  simp [dot]

lemma dot_sum_right {ι : Type*} (a : Quat4) (s : Finset ι) (f : ι → Quat4) :
    dot a (∑ i ∈ s, f i) = ∑ i ∈ s, dot a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, dot_add_right, ih, Finset.sum_insert hi]

/-- Lagrange's four-dimensional identity proving Cauchy–Schwarz in `ℝ⁴`:
    `(a · b)² ≤ ‖a‖² ‖b‖²`. -/
theorem dot_sq_le_normSq_mul (a b : Quat4) :
    (dot a b) ^ 2 ≤ normSq a * normSq b := by
  have hlag :
      normSq a * normSq b - (dot a b) ^ 2 =
        (a.q0 * b.q1 - a.q1 * b.q0) ^ 2 +
        (a.q0 * b.q2 - a.q2 * b.q0) ^ 2 +
        (a.q0 * b.q3 - a.q3 * b.q0) ^ 2 +
        (a.q1 * b.q2 - a.q2 * b.q1) ^ 2 +
        (a.q1 * b.q3 - a.q3 * b.q1) ^ 2 +
        (a.q2 * b.q3 - a.q3 * b.q2) ^ 2 := by
    unfold normSq dot
    ring
  have hnn : 0 ≤ normSq a * normSq b - (dot a b) ^ 2 := by
    rw [hlag]
    positivity
  linarith

/-- Cauchy–Schwarz inequality in `ℝ⁴`: `|a · b| ≤ ‖a‖ * ‖b‖`. -/
theorem abs_dot_le_norm_mul (a b : Quat4) :
    |dot a b| ≤ norm a * norm b := by
  have hsq : (dot a b) ^ 2 ≤ (norm a * norm b) ^ 2 := by
    rw [mul_pow, sq_norm, sq_norm]
    exact dot_sq_le_normSq_mul a b
  have hnn : 0 ≤ norm a * norm b := mul_nonneg (norm_nonneg a) (norm_nonneg b)
  rw [abs_le]
  constructor <;> nlinarith

/-- Triangle inequality in `ℝ⁴`: `‖a + b‖ ≤ ‖a‖ + ‖b‖`. -/
theorem norm_add_le (a b : Quat4) : norm (a + b) ≤ norm a + norm b := by
  have hdot : dot a b ≤ norm a * norm b :=
    le_trans (le_abs_self _) (abs_dot_le_norm_mul a b)
  have hsq : normSq (a + b) ≤ (norm a + norm b) ^ 2 := by
    have hexp : normSq (a + b) = normSq a + 2 * dot a b + normSq b := by
      unfold normSq dot
      simp only [add_q0, add_q1, add_q2, add_q3]
      ring
    rw [hexp, ← sq_norm a, ← sq_norm b]
    nlinarith
  have hnn : 0 ≤ norm a + norm b := add_nonneg (norm_nonneg a) (norm_nonneg b)
  calc
    norm (a + b) = Real.sqrt (normSq (a + b)) := rfl
    _ ≤ Real.sqrt ((norm a + norm b) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = norm a + norm b := Real.sqrt_sq hnn

/-- Finite-sum triangle inequality in `ℝ⁴`: `‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖`. -/
theorem norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Quat4) :
    norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact le_trans (norm_add_le (f i) (∑ j ∈ s, f j)) (add_le_add le_rfl ih)

end Quat4

/-- Canonical embedding `SU(2) ↪ Quat4` (`S³ ⊂ ℝ⁴`). -/
def SU2.toQuat4 (U : SU2) : Quat4 := ⟨U.q0, U.q1, U.q2, U.q3⟩

@[simp] lemma SU2.normSq_toQuat4 (U : SU2) : Quat4.normSq U.toQuat4 = 1 :=
  U.norm_sq_eq_one

@[simp] lemma SU2.norm_toQuat4 (U : SU2) : Quat4.norm U.toQuat4 = 1 := by
  unfold Quat4.norm
  rw [SU2.normSq_toQuat4, Real.sqrt_one]

/-- `halfTr (U * V⁻¹)` equals the `ℝ⁴` inner product `U.toQuat4 · V.toQuat4`. -/
theorem SU2.halfTr_mul_inv_eq_quatDot (U V : SU2) :
    SU2.halfTr (U * V⁻¹) = Quat4.dot U.toQuat4 V.toQuat4 :=
  SU2.halfTr_mul_inv_eq_dot U V

/-- Polar normalization of a nonzero quaternionic staple sum `W ∈ ℝ⁴` onto `SU(2) ≅ S³`:
    `V = W / ‖W‖ ∈ SU(2)`. -/
noncomputable def normalizeQuat4 (W : Quat4) (hW : 0 < Quat4.norm W) : SU2 where
  q0 := W.q0 / Quat4.norm W
  q1 := W.q1 / Quat4.norm W
  q2 := W.q2 / Quat4.norm W
  q3 := W.q3 / Quat4.norm W
  norm_sq_eq_one := by
    have hne : Quat4.norm W ≠ 0 := hW.ne'
    have hsq : (Quat4.norm W) ^ 2 = W.q0 ^ 2 + W.q1 ^ 2 + W.q2 ^ 2 + W.q3 ^ 2 :=
      Quat4.sq_norm W
    have hsq_ne : (Quat4.norm W) ^ 2 ≠ 0 := pow_ne_zero 2 hne
    calc
      (W.q0 / Quat4.norm W) ^ 2 + (W.q1 / Quat4.norm W) ^ 2 +
          (W.q2 / Quat4.norm W) ^ 2 + (W.q3 / Quat4.norm W) ^ 2
        = (W.q0 ^ 2 + W.q1 ^ 2 + W.q2 ^ 2 + W.q3 ^ 2) / (Quat4.norm W) ^ 2 := by
          field_simp [hne]
      _ = (Quat4.norm W) ^ 2 / (Quat4.norm W) ^ 2 := by rw [← hsq]
      _ = 1 := div_self hsq_ne

/-- **Exact Polar-Normalization Inner-Product Identity:**
    When `0 < ‖W‖` and `V = W / ‖W‖ ∈ SU(2)`,
    `U · W = ‖W‖ * halfTr (U * V⁻¹)` for every `U ∈ SU(2)`. -/
theorem quatDot_eq_norm_mul_halfTr_normalize (U : SU2) (W : Quat4) (hW : 0 < Quat4.norm W) :
    Quat4.dot U.toQuat4 W =
      Quat4.norm W * SU2.halfTr (U * (normalizeQuat4 W hW)⁻¹) := by
  rw [SU2.halfTr_mul_inv_eq_dot]
  have hne : Quat4.norm W ≠ 0 := hW.ne'
  simp only [Quat4.dot, SU2.toQuat4, normalizeQuat4]
  field_simp [hne]

/-- Quaternionic staple sum `W_ℓ = ∑_{s ∈ ι} S_{ℓ,s} ∈ ℝ⁴` for a finite family of staples. -/
def stapleSum {ι : Type*} [Fintype ι] (staples : ι → SU2) : Quat4 :=
  ∑ i : ι, (staples i).toQuat4

/-- Uniform norm bound on any finite staple sum: `‖W_ℓ‖ ≤ |ι|`. -/
theorem norm_stapleSum_le {ι : Type*} [Fintype ι] (staples : ι → SU2) :
    Quat4.norm (stapleSum staples) ≤ (Fintype.card ι : ℝ) := by
  unfold stapleSum
  calc
    Quat4.norm (∑ i : ι, (staples i).toQuat4)
      ≤ ∑ i : ι, Quat4.norm (staples i).toQuat4 := Quat4.norm_sum_le Finset.univ _
    _ = ∑ _i : ι, (1 : ℝ) := by simp only [SU2.norm_toQuat4]
    _ = (Fintype.card ι : ℝ) := by simp [Finset.sum_const, Finset.card_univ]

/-- Specialization to the 4D hypercubic lattice (6 staples per link): `‖W_ℓ‖ ≤ 6`. -/
theorem norm_stapleSum_le_six (staples : Fin 6 → SU2) :
    Quat4.norm (stapleSum staples) ≤ 6 := by
  simpa using norm_stapleSum_le staples

/-- **Exact Linear Representation of the Single-Link Wilson Action:**
    `β * ∑_s halfTr (U * S_s⁻¹) = β * (U · W_ℓ)`. -/
theorem singleLink_action_eq_dot {ι : Type*} [Fintype ι]
    (β : ℝ) (U : SU2) (staples : ι → SU2) :
    β * ∑ i : ι, SU2.halfTr (U * (staples i)⁻¹) =
      β * Quat4.dot U.toQuat4 (stapleSum staples) := by
  congr 1
  unfold stapleSum
  rw [Quat4.dot_sum_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact SU2.halfTr_mul_inv_eq_quatDot U (staples i)

/-- **Exact Single-Link Conditional Boltzmann Weight Reduction:**
    When `0 < ‖W_ℓ‖` and `V_ℓ = W_ℓ / ‖W_ℓ‖ ∈ SU(2)`, the single-link Boltzmann weight is
    identically `exp (z * halfTr (U * V_ℓ⁻¹))` with effective field `z = β * ‖W_ℓ‖`. -/
theorem singleLink_boltzmann_eq_exp_effective_field {ι : Type*} [Fintype ι]
    (β : ℝ) (U : SU2) (staples : ι → SU2)
    (hW : 0 < Quat4.norm (stapleSum staples)) :
    Real.exp (β * ∑ i : ι, SU2.halfTr (U * (staples i)⁻¹)) =
      Real.exp ((β * Quat4.norm (stapleSum staples)) *
        SU2.halfTr (U * (normalizeQuat4 (stapleSum staples) hW)⁻¹)) := by
  rw [singleLink_action_eq_dot, quatDot_eq_norm_mul_halfTr_normalize U (stapleSum staples) hW,
    mul_assoc]

/-- **Effective-Field Range in 4D (`6` staples per link):**
    For `0 ≤ β`, the effective field `z = β * ‖W_ℓ‖` satisfies `0 ≤ z ≤ 6 * β`;
    for arbitrary `β : ℝ`, `|z| ≤ 6 * |β|`. -/
theorem effectiveField_bounds_4d (β : ℝ) (staples : Fin 6 → SU2) :
    |β * Quat4.norm (stapleSum staples)| ≤ 6 * |β| := by
  rw [abs_mul, abs_of_nonneg (Quat4.norm_nonneg _), mul_comm (6 : ℝ)]
  exact mul_le_mul_of_nonneg_left (norm_stapleSum_le_six staples) (abs_nonneg β)

theorem effectiveField_nonneg_bounds_4d {β : ℝ} (hβ : 0 ≤ β) (staples : Fin 6 → SU2) :
    0 ≤ β * Quat4.norm (stapleSum staples) ∧
      β * Quat4.norm (stapleSum staples) ≤ 6 * β := by
  refine ⟨mul_nonneg hβ (Quat4.norm_nonneg _), ?_⟩
  have h := norm_stapleSum_le_six staples
  nlinarith

/-- **Direct Exact Match to `ContinuousS3IntegralBridge.s3Weight`:**
    With `V_ℓ = W_ℓ / ‖W_ℓ‖ ∈ SU(2)` and `x = halfTr (U * V_ℓ⁻¹) ∈ [-1, 1]`,
    multiplying the exact 4D 6-staple single-link Boltzmann weight by the `S³`
    Weyl Jacobian `√(1 - x²)` equals `ContinuousS3IntegralBridge.s3Weight z x`
    identically with `z = β * ‖W_ℓ‖ ∈ [0, 6 |β|]`. -/
theorem singleLink_6staple_matches_s3Weight
    (β : ℝ) (U : SU2) (staples : Fin 6 → SU2)
    (hW : 0 < Quat4.norm (stapleSum staples)) :
    let V := normalizeQuat4 (stapleSum staples) hW
    let z := β * Quat4.norm (stapleSum staples)
    Real.exp (β * ∑ i : Fin 6, SU2.halfTr (U * (staples i)⁻¹)) *
        Real.sqrt (1 - (SU2.halfTr (U * V⁻¹)) ^ 2) =
      s3Weight z (SU2.halfTr (U * V⁻¹)) := by
  dsimp only
  rw [singleLink_boltzmann_eq_exp_effective_field β U staples hW]
  rfl

/-- Degenerate zero-staple case: when `‖W_ℓ‖ = 0`, the single-link Boltzmann weight is
    identically `1` (uniform Haar conditional measure, effective field `z = 0`). -/
theorem singleLink_boltzmann_zero_staple {ι : Type*} [Fintype ι]
    (β : ℝ) (U : SU2) (staples : ι → SU2)
    (hW : Quat4.norm (stapleSum staples) = 0) :
    Real.exp (β * ∑ i : ι, SU2.halfTr (U * (staples i)⁻¹)) = 1 := by
  rw [singleLink_action_eq_dot]
  have hdot : Quat4.dot U.toQuat4 (stapleSum staples) = 0 := by
    have hcs := Quat4.abs_dot_le_norm_mul U.toQuat4 (stapleSum staples)
    rw [hW, mul_zero] at hcs
    exact abs_eq_zero.mp (le_antisymm hcs (abs_nonneg _))
  rw [hdot, mul_zero, Real.exp_zero]

/-- **Full-Lattice Single-Link Conditional Factorization of the Wilson Boltzmann Weight:**
    Splitting the plaquettes of `L` into an incident set `I` (each reduced to a staple `S_p`)
    and its complement `Iᶜ` yields the exact factorization
    `wilsonWeight L β U = exp(β ∑_{p ∉ I} ½ ReTr U_p) * exp(β * (U ℓ · W_ℓ))`. -/
theorem wilsonWeight_singleLink_factorization (L : FiniteGaugeLattice) (β : ℝ)
    (U : GaugeConfig L) (ℓ : L.E) (I : Finset L.P)
    (stapleOf : L.P → SU2)
    (hstaple : ∀ p ∈ I, SU2.halfTr (plaqHolonomy L U p) = SU2.halfTr (U ℓ * (stapleOf p)⁻¹)) :
    wilsonWeight L β U =
      Real.exp (β * ∑ p ∈ Iᶜ, SU2.halfTr (plaqHolonomy L U p)) *
        Real.exp (β * Quat4.dot (U ℓ).toQuat4 (∑ p ∈ I, (stapleOf p).toQuat4)) := by
  unfold wilsonWeight wilsonAction
  rw [← Real.exp_add, ← mul_add]
  congr 2
  have hsplit :
      (∑ p : L.P, SU2.halfTr (plaqHolonomy L U p)) =
        (∑ p ∈ Iᶜ, SU2.halfTr (plaqHolonomy L U p)) +
        (∑ p ∈ I, SU2.halfTr (plaqHolonomy L U p)) := by
    rw [add_comm, Finset.sum_add_sum_compl]
  rw [hsplit]
  congr 1
  rw [Quat4.dot_sum_right]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [hstaple p hp, SU2.halfTr_mul_inv_eq_quatDot]

end MathIR.YM.PhysicalSU2WilsonMeasure

-- ============================================================================
-- Axiom Verification (Standard Lean/Mathlib Axioms Only)
-- ============================================================================

#print axioms MathIR.YM.PhysicalSU2WilsonMeasure.SU2.abs_halfTr_le_one
#print axioms MathIR.YM.PhysicalSU2WilsonMeasure.SU2.halfTr_inv
#print axioms MathIR.YM.PhysicalSU2WilsonMeasure.SU2.halfTr_mul_comm
#print axioms MathIR.YM.PhysicalSU2WilsonMeasure.SU2.halfTr_conj
#print axioms MathIR.YM.PhysicalSU2WilsonMeasure.SU2.halfTr_mul_inv_eq_dot
#print axioms MathIR.YM.PhysicalSU2WilsonMeasure.plaqHolonomy_gaugeTransform
#print axioms MathIR.YM.PhysicalSU2WilsonMeasure.halfTr_plaqHolonomy_gauge_invariant
#print axioms MathIR.YM.PhysicalSU2WilsonMeasure.wilsonAction_gauge_invariant
#print axioms MathIR.YM.PhysicalSU2WilsonMeasure.wilsonWeight_gauge_invariant
#print axioms MathIR.YM.PhysicalSU2WilsonMeasure.wilsonWeight_integrable
#print axioms MathIR.YM.PhysicalSU2WilsonMeasure.wilsonZ_bounds
#print axioms MathIR.YM.PhysicalSU2WilsonMeasure.wilsonZ_pos
#print axioms MathIR.YM.PhysicalSU2WilsonMeasure.wilsonMeasure_isProbabilityMeasure
#print axioms MathIR.YM.PhysicalSU2WilsonMeasure.wilsonExpect_one
#print axioms MathIR.YM.PhysicalSU2WilsonMeasure.halfTr_plaq_slot1
#print axioms MathIR.YM.PhysicalSU2WilsonMeasure.halfTr_plaq_slot2
#print axioms MathIR.YM.PhysicalSU2WilsonMeasure.halfTr_plaq_slot3
#print axioms MathIR.YM.PhysicalSU2WilsonMeasure.halfTr_plaq_slot4
#print axioms MathIR.YM.PhysicalSU2WilsonMeasure.norm_stapleSum_le_six
#print axioms MathIR.YM.PhysicalSU2WilsonMeasure.singleLink_action_eq_dot
#print axioms MathIR.YM.PhysicalSU2WilsonMeasure.singleLink_boltzmann_eq_exp_effective_field
#print axioms MathIR.YM.PhysicalSU2WilsonMeasure.effectiveField_bounds_4d
#print axioms MathIR.YM.PhysicalSU2WilsonMeasure.effectiveField_nonneg_bounds_4d
#print axioms MathIR.YM.PhysicalSU2WilsonMeasure.singleLink_6staple_matches_s3Weight
#print axioms MathIR.YM.PhysicalSU2WilsonMeasure.gaugeTransform_one
#print axioms MathIR.YM.PhysicalSU2WilsonMeasure.gaugeTransform_mul
#print axioms MathIR.YM.PhysicalSU2WilsonMeasure.singleLink_boltzmann_zero_staple
#print axioms MathIR.YM.PhysicalSU2WilsonMeasure.wilsonWeight_singleLink_factorization
