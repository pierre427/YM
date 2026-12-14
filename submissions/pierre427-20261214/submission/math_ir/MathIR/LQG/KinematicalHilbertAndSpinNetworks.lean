/-
  MathIR/LQG/KinematicalHilbertAndSpinNetworks.lean
  -------------------------------------------------
  Ashtekar–Lewandowski Kinematical Hilbert Space on Finite Graphs, Gauge-Invariant
  Spin-j Wilson-Loop Cylindrical States, Exact Simple-Loop Haar Orthonormality,
  and Cylindrical Consistency under Edge Subdivision
  (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorry`, zero custom axioms).

  Reuses existing verified `MathIR` primitives directly:
  `SU2Mat`, `su2Haar`, `halfReTr`, `su2Char`, `su2WeylAvg`, `su2Haar_integral_halfReTr_eq_su2WeylAvg`,
  `SpatialSlice`, `SpatialConfig`, `sliceHaar`, `gaugeHaar`, `gaugeAct`, `gaugeProj`,
  `gaugeProjL2`, `gaugeProjL2_idem`, `gaugeProjL2_selfAdjoint`, `physSubspace`, `obsToL2`.

  What IS formally proved in this module (Lean 4.32.0 + Mathlib, zero `sorryAx`,
  zero custom axioms, standard axioms `[propext, Classical.choice, Quot.sound]` only):
    1. **Ashtekar–Lewandowski Kinematical Hilbert Space on Finite Graphs (`SpatialSlice`):**
       - `LQGKinematicHilbert S := Lp ℝ 2 (sliceHaar S)` equipped with the canonical
         gauge-invariant physical subspace
         `lqgGaugeInvariantSubspace S := LinearMap.range (gaugeProjL2 S).toLinearMap`.
       - Exact identification `lqgGaugeInvariantSubspace S = physSubspace S`, completeness,
         orthogonal-projection characterization (`gaugeProjL2_eq_orthogonalProjection`,
         `gaugeProjL2_sub_mem_orthogonal`), and contraction bound `‖gaugeProjL2 S‖ ≤ 1`.
    2. **Oriented Paths, Closed Loops, and Holonomy Gauge Covariance:**
       - `OrientedStep S`, `IsPathFromTo S`, `pathHolonomy S`, `ClosedLoop S`, and
         `loopHolonomy S γ U : SU2Mat`.
       - Exact gauge covariance `loopHolonomy_gaugeAct`:
         `loopHolonomy S γ (gaugeAct S g U) = g γ.basepoint * loopHolonomy S γ U * (g γ.basepoint)⁻¹`.
    3. **Spin-j `SU(2)` Characters & Gauge-Invariant Wilson-Loop Cylindrical States:**
       - `chiJ n U := su2Char n (Real.arccos (halfReTr U))` (`n = 2j : ℕ`), compatible with
         `SU2WeylCharacterBridge.su2Char` on the maximal torus (`chiJ_su2Torus`), invariant
         under conjugation (`chiJ_conj`) and inversion (`chiJ_inv`), and orthonormal under
         `su2Haar` (`su2Haar_integral_chiJ_mul`).
       - Wilson-loop cylindrical states `wilsonLoopState S γ n U := chiJ n (loopHolonomy S γ U)`
         and their `L²` classes `wilsonLoopL2 S γ n : LQGKinematicHilbert S`.
       - Exact gauge invariance (`wilsonLoopState_gauge_invariant`) and membership in the
         gauge-invariant subspace (`gaugeProjL2_wilsonLoopL2`,
         `wilsonLoopL2_mem_lqgGaugeInvariantSubspace`).
       - Exact Haar pushforward `MeasurePreserving (loopHolonomy S γ) (sliceHaar S) su2Haar`
         and exact `L²` orthonormality `⟪wilsonLoopL2 S γ m, wilsonLoopL2 S γ n⟫_ℝ = if m = n then 1 else 0`
         (`wilsonLoopL2_inner_of_hasUniqueEdge`, `orthonormal_wilsonLoopL2_of_hasUniqueEdge`)
         for every closed loop containing an edge traversed exactly once (`HasUniqueEdge S γ e₀`).
    4. **Cylindrical Consistency under Edge Subdivision:**
       - Single-edge subdivision `subdivideProj (U₁, U₂) := U₁ * U₂ : SU2Mat × SU2Mat → SU2Mat`
         satisfies `MeasurePreserving subdivideProj (su2Haar.prod su2Haar) su2Haar`
         (`measurePreserving_subdivideProj`), inducing an isometric pullback
         `subdividePullbackL2 : Lp ℝ 2 su2Haar →ₗᵢ[ℝ] Lp ℝ 2 (su2Haar.prod su2Haar)`.
       - Full finite-graph edge subdivision `subdivideEdgeProj S e₀` on `SpatialSlice`
         satisfies `MeasurePreserving (subdivideEdgeProj S e₀) (refinedSliceHaar S) (sliceHaar S)`
         (`measurePreserving_subdivideEdgeProj`) and induces the isometric pullback
         `subdivideEdgePullbackL2 S e₀` preserving all `L²` norms and inner products.

  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  What this module does NOT establish (`what_it_does_not_establish`):
    - Does NOT construct the full infinite-graph Ashtekar–Lewandowski projective/inductive
      limit Hilbert space `H_kin = lim_→ H_Γ` over the directed poset of all piecewise-analytic
      embedded graphs in a 3-manifold `Σ`.
    - Does NOT formalize the spatial diffeomorphism constraint, s-knot equivalence classes,
      or the group-averaging rigging map for diffeomorphisms.
    - Does NOT formalize the Hamiltonian constraint, Thiemann's volume/area operators,
      or quantum dynamics / semiclassical limit.
    - Does NOT prove Peter–Weyl completeness of arbitrary multi-edge spin-network intertwiner
      bases on `LQGKinematicHilbert S`.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2PhysicalTransferOperatorTraceBridge

set_option maxHeartbeats 600000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal RealInnerProductSpace
open MeasureTheory Filter Topology Set
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PhysicalTransferOperatorTrace

namespace MathIR.LQG.KinematicalHilbertAndSpinNetworks

noncomputable section

-- ============================================================================
-- Section 1: Ashtekar–Lewandowski Kinematical Hilbert Space on Finite Graphs
-- ============================================================================

section KinematicalHilbertSpace

variable (S : SpatialSlice)

/-- The Ashtekar–Lewandowski kinematical Hilbert space `H_Γ = L²(SU(2)^|E|, dμ_Haar)`
associated with a finite oriented graph `S : SpatialSlice`. -/
abbrev LQGKinematicHilbert : Type := Lp ℝ 2 (sliceHaar S)

/-- The gauge-invariant kinematical subspace `H_Γ^{inv} = range(P_gauge) ⊆ L²(sliceHaar S)`. -/
def lqgGaugeInvariantSubspace : Submodule ℝ (LQGKinematicHilbert S) :=
  LinearMap.range (gaugeProjL2 S).toLinearMap

/-- Membership in `lqgGaugeInvariantSubspace S` is equivalent to being fixed by `gaugeProjL2 S`. -/
theorem mem_lqgGaugeInvariantSubspace_iff (x : LQGKinematicHilbert S) :
    x ∈ lqgGaugeInvariantSubspace S ↔ gaugeProjL2 S x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact congrArg (fun T => T y) (gaugeProjL2_idem S)
  · intro hx
    exact ⟨x, hx⟩

/-- Exact identification with the closed physical subspace `physSubspace S = ker(1 - P_gauge)`. -/
theorem lqgGaugeInvariantSubspace_eq_physSubspace :
    lqgGaugeInvariantSubspace S = physSubspace S := by
  ext x
  rw [mem_lqgGaugeInvariantSubspace_iff, mem_physSubspace_iff]

/-- `lqgGaugeInvariantSubspace S` is closed and hence complete as a Hilbert subspace. -/
instance completeSpace_lqgGaugeInvariantSubspace :
    CompleteSpace (lqgGaugeInvariantSubspace S) := by
  have hclosed : IsClosed (lqgGaugeInvariantSubspace S : Set (LQGKinematicHilbert S)) := by
    rw [lqgGaugeInvariantSubspace_eq_physSubspace]
    exact (ContinuousLinearMap.id ℝ (Lp ℝ 2 (sliceHaar S)) - gaugeProjL2 S).isClosed_ker
  exact hclosed.completeSpace_coe

/-- Every projected state `gaugeProjL2 S x` lies in `lqgGaugeInvariantSubspace S`. -/
theorem gaugeProjL2_mem_lqgGaugeInvariantSubspace (x : LQGKinematicHilbert S) :
    gaugeProjL2 S x ∈ lqgGaugeInvariantSubspace S :=
  ⟨x, rfl⟩

/-- `gaugeProjL2 S` acts as the identity on `lqgGaugeInvariantSubspace S`. -/
theorem gaugeProjL2_eq_self_of_mem {x : LQGKinematicHilbert S}
    (hx : x ∈ lqgGaugeInvariantSubspace S) :
    gaugeProjL2 S x = x :=
  (mem_lqgGaugeInvariantSubspace_iff S x).mp hx

/-- The residual `x - gaugeProjL2 S x` is orthogonal to `lqgGaugeInvariantSubspace S`. -/
theorem gaugeProjL2_sub_mem_orthogonal (x : LQGKinematicHilbert S) :
    x - gaugeProjL2 S x ∈ (lqgGaugeInvariantSubspace S)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro y hy
  have hy_fix : gaugeProjL2 S y = y := gaugeProjL2_eq_self_of_mem S hy
  rw [inner_sub_right, ← gaugeProjL2_selfAdjoint S y x, hy_fix, sub_self]

/-- `gaugeProjL2 S` coincides with Mathlib's canonical orthogonal projection onto
`lqgGaugeInvariantSubspace S`. -/
theorem gaugeProjL2_eq_orthogonalProjection (x : LQGKinematicHilbert S) :
    gaugeProjL2 S x =
      ((lqgGaugeInvariantSubspace S).orthogonalProjectionOnto x : LQGKinematicHilbert S) := by
  have hdecomp :
      x = ((lqgGaugeInvariantSubspace S).orthogonalProjectionOnto x : LQGKinematicHilbert S) +
        ((lqgGaugeInvariantSubspace S)ᗮ.orthogonalProjectionOnto x : LQGKinematicHilbert S) :=
    ((lqgGaugeInvariantSubspace S).starProjection_add_starProjection_orthogonal x).symm
  have hfix :
      gaugeProjL2 S
        ((lqgGaugeInvariantSubspace S).orthogonalProjectionOnto x : LQGKinematicHilbert S) =
      ((lqgGaugeInvariantSubspace S).orthogonalProjectionOnto x : LQGKinematicHilbert S) :=
    gaugeProjL2_eq_self_of_mem S ((lqgGaugeInvariantSubspace S).orthogonalProjectionOnto x).2
  have hkill :
      gaugeProjL2 S
        ((lqgGaugeInvariantSubspace S)ᗮ.orthogonalProjectionOnto x : LQGKinematicHilbert S) = 0 := by
    have horth : ((lqgGaugeInvariantSubspace S)ᗮ.orthogonalProjectionOnto x : LQGKinematicHilbert S) ∈
        (physSubspace S)ᗮ := by
      rw [← lqgGaugeInvariantSubspace_eq_physSubspace S]
      exact ((lqgGaugeInvariantSubspace S)ᗮ.orthogonalProjectionOnto x).2
    exact gaugeProjL2_eq_zero_on_orthogonal S horth
  conv_lhs => rw [hdecomp]
  rw [map_add, hfix, hkill, add_zero]

/-- Pointwise contraction bound `‖gaugeProjL2 S x‖ ≤ ‖x‖`. -/
theorem gaugeProjL2_norm_apply_le (x : LQGKinematicHilbert S) :
    ‖gaugeProjL2 S x‖ ≤ ‖x‖ := by
  have hsq : ‖gaugeProjL2 S x‖ ^ 2 ≤ ‖gaugeProjL2 S x‖ * ‖x‖ := by
    calc ‖gaugeProjL2 S x‖ ^ 2
        = ⟪gaugeProjL2 S x, gaugeProjL2 S x⟫ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪gaugeProjL2 S (gaugeProjL2 S x), x⟫ := (gaugeProjL2_selfAdjoint S _ _).symm
      _ = ⟪gaugeProjL2 S x, x⟫ := by
            rw [show gaugeProjL2 S (gaugeProjL2 S x) = gaugeProjL2 S x from
              congrArg (fun T => T x) (gaugeProjL2_idem S)]
      _ ≤ ‖gaugeProjL2 S x‖ * ‖x‖ := real_inner_le_norm _ _
  by_cases h0 : ‖gaugeProjL2 S x‖ = 0
  · rw [h0]; exact norm_nonneg x
  · have hpos : 0 < ‖gaugeProjL2 S x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- Operator norm bound `‖gaugeProjL2 S‖ ≤ 1`. -/
theorem gaugeProjL2_opNorm_le_one : ‖gaugeProjL2 S‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound (gaugeProjL2 S) zero_le_one fun x => ?_
  rw [one_mul]
  exact gaugeProjL2_norm_apply_le S x

end KinematicalHilbertSpace

-- ============================================================================
-- Section 2: Oriented Paths, Closed Loops, and Holonomy Gauge Covariance
-- ============================================================================

section PathsAndLoops

variable (S : SpatialSlice)

/-- A single oriented traversal of an edge of `S` (`forward = true` traverses `src → dst`;
`forward = false` traverses `dst → src`). -/
structure OrientedStep where
  edge : S.Edge
  forward : Bool

/-- Starting vertex of an oriented step. -/
def OrientedStep.startSite (st : OrientedStep S) : S.Site :=
  if st.forward then S.src st.edge else S.dst st.edge

/-- Ending vertex of an oriented step. -/
def OrientedStep.endSite (st : OrientedStep S) : S.Site :=
  if st.forward then S.dst st.edge else S.src st.edge

/-- `SU(2)` holonomy along a single oriented step: `U_e` if forward, `U_e⁻¹` if reversed. -/
def OrientedStep.holonomy (st : OrientedStep S) (U : SpatialConfig S) : SU2Mat :=
  if st.forward then U st.edge else (U st.edge)⁻¹

lemma OrientedStep.continuous_holonomy (st : OrientedStep S) :
    Continuous (fun U : SpatialConfig S => st.holonomy S U) := by
  unfold OrientedStep.holonomy
  cases st.forward with
  | true => exact continuous_apply st.edge
  | false => exact (continuous_apply st.edge).inv

/-- Exact gauge covariance of a single oriented step holonomy. -/
lemma OrientedStep.holonomy_gaugeAct (st : OrientedStep S)
    (g : GaugeGroup S) (U : SpatialConfig S) :
    st.holonomy S (gaugeAct S g U) =
      g (st.startSite S) * st.holonomy S U * (g (st.endSite S))⁻¹ := by
  unfold OrientedStep.holonomy OrientedStep.startSite OrientedStep.endSite gaugeAct
  cases st.forward with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    group

/-- Predicate: a list of oriented steps forms a contiguous path from `v₀` to `v₁`. -/
def IsPathFromTo : S.Site → S.Site → List (OrientedStep S) → Prop
  | v₀, v₁, [] => v₀ = v₁
  | v₀, v₁, st :: rest => st.startSite S = v₀ ∧ IsPathFromTo (st.endSite S) v₁ rest

/-- Ordered product of step holonomies along a path. -/
def pathHolonomy : List (OrientedStep S) → SpatialConfig S → SU2Mat
  | [], _ => 1
  | st :: rest, U => st.holonomy S U * pathHolonomy rest U

lemma pathHolonomy_append (p q : List (OrientedStep S)) (U : SpatialConfig S) :
    pathHolonomy S (p ++ q) U = pathHolonomy S p U * pathHolonomy S q U := by
  induction p with
  | nil => simp [pathHolonomy]
  | cons st rest ih =>
    simp only [List.cons_append, pathHolonomy, ih, mul_assoc]

lemma continuous_pathHolonomy (steps : List (OrientedStep S)) :
    Continuous (fun U : SpatialConfig S => pathHolonomy S steps U) := by
  induction steps with
  | nil => exact continuous_const
  | cons st rest ih => exact (st.continuous_holonomy S).mul ih

lemma measurable_pathHolonomy (steps : List (OrientedStep S)) :
    Measurable (fun U : SpatialConfig S => pathHolonomy S steps U) :=
  (continuous_pathHolonomy S steps).measurable

/-- Exact gauge covariance of open-path holonomy from `v₀` to `v₁`. -/
theorem pathHolonomy_gaugeAct {v₀ v₁ : S.Site} {steps : List (OrientedStep S)}
    (hpath : IsPathFromTo S v₀ v₁ steps) (g : GaugeGroup S) (U : SpatialConfig S) :
    pathHolonomy S steps (gaugeAct S g U) =
      g v₀ * pathHolonomy S steps U * (g v₁)⁻¹ := by
  induction steps generalizing v₀ with
  | nil =>
    have hv : v₀ = v₁ := hpath
    subst hv
    simp [pathHolonomy]
  | cons st rest ih =>
    rcases hpath with ⟨hstart, hrest⟩
    simp only [pathHolonomy]
    rw [st.holonomy_gaugeAct S g U, ih hrest, hstart]
    group

/-- An oriented closed loop based at `basepoint : S.Site`. -/
structure ClosedLoop where
  basepoint : S.Site
  steps : List (OrientedStep S)
  closed : IsPathFromTo S basepoint basepoint steps

/-- The `SU(2)` holonomy `U_γ ∈ SU2Mat` around a closed loop `γ`. -/
def loopHolonomy (γ : ClosedLoop S) (U : SpatialConfig S) : SU2Mat :=
  pathHolonomy S γ.steps U

lemma continuous_loopHolonomy (γ : ClosedLoop S) :
    Continuous (loopHolonomy S γ) :=
  continuous_pathHolonomy S γ.steps

lemma measurable_loopHolonomy (γ : ClosedLoop S) :
    Measurable (loopHolonomy S γ) :=
  (continuous_loopHolonomy S γ).measurable

/-- **Exact Gauge Covariance of Closed-Loop Holonomy:**
`U_γ(g · U) = g(v₀) * U_γ(U) * g(v₀)⁻¹`. -/
theorem loopHolonomy_gaugeAct (γ : ClosedLoop S) (g : GaugeGroup S) (U : SpatialConfig S) :
    loopHolonomy S γ (gaugeAct S g U) =
      g γ.basepoint * loopHolonomy S γ U * (g γ.basepoint)⁻¹ :=
  pathHolonomy_gaugeAct S γ.closed g U

end PathsAndLoops

-- ============================================================================
-- Section 3: Spin-j `SU(2)` Characters `chiJ` and Exact Haar Orthonormality
-- ============================================================================

section SU2Characters

/-- Spin-`j` irreducible character `χ_j(U)` on `SU2Mat` indexed by `n = 2j : ℕ`,
defined directly via `SU2WeylCharacterBridge.su2Char` and `Real.arccos (halfReTr U)`. -/
def chiJ (n : ℕ) (U : SU2Mat) : ℝ :=
  su2Char n (Real.arccos (halfReTr U))

lemma continuous_chiJ (n : ℕ) : Continuous (chiJ n) :=
  (continuous_su2Char n).comp (Real.continuous_arccos.comp continuous_halfReTr)

lemma measurable_chiJ (n : ℕ) : Measurable (chiJ n) :=
  (continuous_chiJ n).measurable

lemma abs_chiJ_le (n : ℕ) (U : SU2Mat) : |chiJ n U| ≤ (n + 1 : ℝ) :=
  abs_su2Char_le n (Real.arccos (halfReTr U))

/-- `chiJ n` is a class function on `SU(2)`: `χ_n(V U V⁻¹) = χ_n(U)`. -/
theorem chiJ_conj (n : ℕ) (U V : SU2Mat) : chiJ n (V * U * V⁻¹) = chiJ n U := by
  unfold chiJ
  rw [halfReTr_conj]

/-- `chiJ n` is invariant under inversion: `χ_n(U⁻¹) = χ_n(U)`. -/
theorem chiJ_inv (n : ℕ) (U : SU2Mat) : chiJ n (U⁻¹) = chiJ n U := by
  unfold chiJ
  rw [halfReTr_inv]

/-- Exact compatibility of `chiJ n` with `SU2WeylCharacterBridge.su2Char n` on the
maximal torus `su2Torus θ` for `θ ∈ [0, π]`. -/
theorem chiJ_su2Torus (n : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    chiJ n (su2Torus θ) = su2Char n θ := by
  unfold chiJ
  rw [halfReTr_su2Torus, Real.arccos_cos h0 hpi]

/-- **Exact `SU(2)` Character Orthonormality under `su2Haar`:**
`∫ U, chiJ m U * chiJ n U ∂su2Haar = if m = n then 1 else 0`. -/
theorem su2Haar_integral_chiJ_mul (m n : ℕ) :
    ∫ U, chiJ m U * chiJ n U ∂su2Haar = if m = n then 1 else 0 := by
  let f : ℝ → ℝ := fun x => su2Char m (Real.arccos x) * su2Char n (Real.arccos x)
  have hf : Continuous f :=
    ((continuous_su2Char m).comp Real.continuous_arccos).mul
      ((continuous_su2Char n).comp Real.continuous_arccos)
  have hweyl := su2Haar_integral_halfReTr_eq_su2WeylAvg hf
  change (∫ U, f (halfReTr U) ∂su2Haar) = if m = n then 1 else 0
  rw [hweyl]
  have havg : su2WeylAvg (fun θ => f (Real.cos θ)) =
      su2WeylAvg (fun θ => su2Char m θ * su2Char n θ) := by
    unfold su2WeylAvg
    congr 1
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    dsimp only [f]
    rw [Real.arccos_cos hθ.1 hθ.2]
  rw [havg, su2Char_orthogonality m n]

end SU2Characters

-- ============================================================================
-- Section 4: Gauge-Invariant Spin-j Wilson-Loop Cylindrical States &
--            Exact Haar Orthonormality on Simple Closed Loops
-- ============================================================================

section WilsonLoopStates

variable (S : SpatialSlice)

/-- Spin-`j` (`n = 2j`) Wilson-loop cylindrical function `W_{γ, n}(U) = χ_n(U_γ)`. -/
def wilsonLoopState (γ : ClosedLoop S) (n : ℕ) (U : SpatialConfig S) : ℝ :=
  chiJ n (loopHolonomy S γ U)

/-- **Exact Gauge Invariance of Spin-`j` Wilson-Loop Cylindrical States.** -/
theorem wilsonLoopState_gauge_invariant (γ : ClosedLoop S) (n : ℕ)
    (g : GaugeGroup S) (U : SpatialConfig S) :
    wilsonLoopState S γ n (gaugeAct S g U) = wilsonLoopState S γ n U := by
  unfold wilsonLoopState
  rw [loopHolonomy_gaugeAct, chiJ_conj]

/-- Package `wilsonLoopState S γ n` as a `BoundedMeasurableObs (SpatialConfig S)`. -/
def wilsonLoopObs (γ : ClosedLoop S) (n : ℕ) : BoundedMeasurableObs (SpatialConfig S) where
  toFun := wilsonLoopState S γ n
  measurable' := (measurable_chiJ n).comp (measurable_loopHolonomy S γ)
  bounded' := ⟨(n + 1 : ℝ), fun U => abs_chiJ_le n (loopHolonomy S γ U)⟩

/-- The `L²(sliceHaar S)` class of the spin-`j` Wilson-loop cylindrical state `W_{γ, n}`. -/
def wilsonLoopL2 (γ : ClosedLoop S) (n : ℕ) : LQGKinematicHilbert S :=
  obsToL2 S (wilsonLoopObs S γ n)

/-- Every spin-`j` Wilson-loop state is fixed by the spatial gauge projector `gaugeProjL2 S`. -/
theorem gaugeProjL2_wilsonLoopL2 (γ : ClosedLoop S) (n : ℕ) :
    gaugeProjL2 S (wilsonLoopL2 S γ n) = wilsonLoopL2 S γ n := by
  unfold wilsonLoopL2
  rw [gaugeProjL2_obsToL2, gaugeProj_eq_self_of_invariant S (wilsonLoopObs S γ n)]
  intro g U
  exact wilsonLoopState_gauge_invariant S γ n g U

/-- Every spin-`j` Wilson-loop state lies in the gauge-invariant LQG subspace. -/
theorem wilsonLoopL2_mem_lqgGaugeInvariantSubspace (γ : ClosedLoop S) (n : ℕ) :
    wilsonLoopL2 S γ n ∈ lqgGaugeInvariantSubspace S :=
  (mem_lqgGaugeInvariantSubspace_iff S _).mpr (gaugeProjL2_wilsonLoopL2 S γ n)

/-- Predicate: the closed loop `γ` traverses the edge `e₀` exactly once (so `γ` splits as
`pre ++ [st] ++ post` with `st.edge = e₀` and `e₀` absent from `pre` and `post`). -/
def HasUniqueEdge (γ : ClosedLoop S) (e₀ : S.Edge) : Prop :=
  ∃ (pre : List (OrientedStep S)) (st : OrientedStep S) (post : List (OrientedStep S)),
    γ.steps = pre ++ [st] ++ post ∧
    st.edge = e₀ ∧
    (∀ s ∈ pre, s.edge ≠ e₀) ∧
    (∀ s ∈ post, s.edge ≠ e₀)

/-- Helper: if two link configurations agree on all edges in a path, they yield identical
path holonomies. -/
lemma pathHolonomy_congr_on_steps (steps : List (OrientedStep S))
    {U V : SpatialConfig S} (h : ∀ s ∈ steps, U s.edge = V s.edge) :
    pathHolonomy S steps U = pathHolonomy S steps V := by
  induction steps with
  | nil => rfl
  | cons st rest ih =>
    simp only [pathHolonomy]
    have hst : st.holonomy S U = st.holonomy S V := by
      unfold OrientedStep.holonomy
      rw [h st (List.mem_cons_self ..)]
    rw [hst, ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]

/-- Helper: splitting off a single edge `e₀` from `SpatialConfig S` preserves `sliceHaar S`. -/
def splitSingleEdgeEquiv (e₀ : S.Edge) :
    SpatialConfig S ≃ᵐ SU2Mat × ({ e : S.Edge // e ≠ e₀ } → SU2Mat) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : S.Edge => SU2Mat) (fun e => e = e₀)).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piUnique (fun _ : { e : S.Edge // e = e₀ } => SU2Mat))
      (MeasurableEquiv.refl ({ e : S.Edge // e ≠ e₀ } → SU2Mat)))

lemma measurePreserving_splitSingleEdgeEquiv (e₀ : S.Edge) :
    MeasurePreserving (splitSingleEdgeEquiv S e₀) (sliceHaar S)
      (su2Haar.prod (Measure.pi (fun _ : { e : S.Edge // e ≠ e₀ } => su2Haar))) := by
  unfold splitSingleEdgeEquiv sliceHaar
  have h1 : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : S.Edge => SU2Mat) (fun e => e = e₀))
      (Measure.pi (fun _ : S.Edge => su2Haar))
      ((Measure.pi (fun _ : { e : S.Edge // e = e₀ } => su2Haar)).prod
        (Measure.pi (fun _ : { e : S.Edge // e ≠ e₀ } => su2Haar))) := by
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : S.Edge => su2Haar) (fun e => e = e₀)
  have h2 : MeasurePreserving
      (MeasurableEquiv.piUnique (fun _ : { e : S.Edge // e = e₀ } => su2Haar |> fun _ => SU2Mat))
      (Measure.pi (fun _ : { e : S.Edge // e = e₀ } => su2Haar))
      su2Haar :=
    measurePreserving_piUnique (fun _ : { e : S.Edge // e = e₀ } => su2Haar)
  exact (h2.prod (MeasurePreserving.id _)).comp h1

lemma splitSingleEdgeEquiv_symm_apply_eq (e₀ : S.Edge) (u : SU2Mat)
    (V : { e : S.Edge // e ≠ e₀ } → SU2Mat) :
    (splitSingleEdgeEquiv S e₀).symm (u, V) e₀ = u := by
  change (Equiv.piEquivPiSubtypeProd (fun e => e = e₀) (fun _ : S.Edge => SU2Mat)).symm
      ((Equiv.piUnique (fun _ : { e : S.Edge // e = e₀ } => SU2Mat)).symm u, V) e₀ = u
  simp [Equiv.piEquivPiSubtypeProd, Equiv.piUnique]

lemma splitSingleEdgeEquiv_symm_apply_ne (e₀ : S.Edge) (u : SU2Mat)
    (V : { e : S.Edge // e ≠ e₀ } → SU2Mat) {e : S.Edge} (he : e ≠ e₀) :
    (splitSingleEdgeEquiv S e₀).symm (u, V) e = V ⟨e, he⟩ := by
  change (Equiv.piEquivPiSubtypeProd (fun e => e = e₀) (fun _ : S.Edge => SU2Mat)).symm
      ((Equiv.piUnique (fun _ : { e : S.Edge // e = e₀ } => SU2Mat)).symm u, V) e = V ⟨e, he⟩
  simp [Equiv.piEquivPiSubtypeProd, he]

/-- General Haar-invariance pushforward lemma: for any probability measure `ν` on `Y`,
any measurable `A B : Y → SU2Mat`, and any `forward : Bool`, the map
`(u, y) ↦ A y * (if forward then u else u⁻¹) * B y` pushes `su2Haar.prod ν` forward to `su2Haar`. -/
theorem measurePreserving_haar_sandwich {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (A B : Y → SU2Mat) (hA : Measurable A) (hB : Measurable B) (forward : Bool) :
    MeasurePreserving
      (fun p : SU2Mat × Y => A p.2 * (if forward then p.1 else p.1⁻¹) * B p.2)
      (su2Haar.prod ν) su2Haar := by
  let F : SU2Mat × Y → SU2Mat :=
    fun p => A p.2 * (if forward then p.1 else p.1⁻¹) * B p.2
  have hF_mid : Measurable (fun p : SU2Mat × Y => if forward then p.1 else p.1⁻¹) := by
    cases forward with
    | true => exact measurable_fst
    | false => exact continuous_inv.measurable.comp measurable_fst
  have hF_meas : Measurable F :=
    ((hA.comp measurable_snd).mul hF_mid).mul (hB.comp measurable_snd)
  refine ⟨hF_meas, ?_⟩
  ext s hs
  rw [Measure.map_apply hF_meas hs, Measure.prod_apply_symm (hF_meas hs)]
  have hslice : ∀ y : Y,
      su2Haar ((fun u : SU2Mat => (u, y)) ⁻¹' (F ⁻¹' s)) = su2Haar s := by
    intro y
    have hmid : MeasurePreserving (fun u : SU2Mat => if forward then u else u⁻¹) su2Haar su2Haar := by
      cases forward with
      | true => exact MeasurePreserving.id su2Haar
      | false => exact measurePreserving_inv_su2Haar
    have hL : MeasurePreserving (fun u : SU2Mat => A y * u) su2Haar su2Haar :=
      measurePreserving_mul_left su2Haar (A y)
    have hR : MeasurePreserving (fun u : SU2Mat => u * B y) su2Haar su2Haar :=
      measurePreserving_mul_right su2Haar (B y)
    have hcomp : MeasurePreserving
        (fun u : SU2Mat => A y * (if forward then u else u⁻¹) * B y) su2Haar su2Haar :=
      (hR.comp hL).comp hmid
    exact hcomp.measure_preimage hs.nullMeasurableSet
  simp_rw [hslice]
  rw [lintegral_const, measure_univ, mul_one]

/-- **Exact Haar Pushforward of Simple Closed-Loop Holonomy:**
If a closed loop `γ` traverses some edge `e₀` exactly once, then `loopHolonomy S γ`
is measure-preserving from `(SpatialConfig S, sliceHaar S)` to `(SU2Mat, su2Haar)`. -/
theorem measurePreserving_loopHolonomy_of_hasUniqueEdge (γ : ClosedLoop S)
    {e₀ : S.Edge} (huniq : HasUniqueEdge S γ e₀) :
    MeasurePreserving (loopHolonomy S γ) (sliceHaar S) su2Haar := by
  rcases huniq with ⟨pre, st, post, hsteps, hedge, hpre, hpost⟩
  let Y := { e : S.Edge // e ≠ e₀ } → SU2Mat
  let ν : Measure Y := Measure.pi (fun _ : { e : S.Edge // e ≠ e₀ } => su2Haar)
  haveI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  let embed : Y → SpatialConfig S := fun V => (splitSingleEdgeEquiv S e₀).symm (1, V)
  have hembed : Measurable embed :=
    (splitSingleEdgeEquiv S e₀).symm.measurable.comp (measurable_const.prodMk measurable_id)
  let A : Y → SU2Mat := fun V => pathHolonomy S pre (embed V)
  let B : Y → SU2Mat := fun V => pathHolonomy S post (embed V)
  have hA : Measurable A := (measurable_pathHolonomy S pre).comp hembed
  have hB : Measurable B := (measurable_pathHolonomy S post).comp hembed
  have hsand := measurePreserving_haar_sandwich ν A B hA hB st.forward
  have hsplit := measurePreserving_splitSingleEdgeEquiv S e₀
  have hcomp := hsand.comp hsplit
  have hfun :
      (fun U : SpatialConfig S =>
        A (splitSingleEdgeEquiv S e₀ U).2 *
          (if st.forward then (splitSingleEdgeEquiv S e₀ U).1
            else ((splitSingleEdgeEquiv S e₀ U).1)⁻¹) *
          B (splitSingleEdgeEquiv S e₀ U).2) = loopHolonomy S γ := by
    funext U
    set p := splitSingleEdgeEquiv S e₀ U with hp
    have hU : (splitSingleEdgeEquiv S e₀).symm p = U :=
      (splitSingleEdgeEquiv S e₀).symm_apply_apply U
    have hpre_eq : A p.2 = pathHolonomy S pre U := by
      dsimp only [A, embed]
      refine pathHolonomy_congr_on_steps S pre fun s hs => ?_
      have hne : s.edge ≠ e₀ := hpre s hs
      rw [splitSingleEdgeEquiv_symm_apply_ne S e₀ 1 p.2 hne,
        ← hU, splitSingleEdgeEquiv_symm_apply_ne S e₀ p.1 p.2 hne]
    have hpost_eq : B p.2 = pathHolonomy S post U := by
      dsimp only [B, embed]
      refine pathHolonomy_congr_on_steps S post fun s hs => ?_
      have hne : s.edge ≠ e₀ := hpost s hs
      rw [splitSingleEdgeEquiv_symm_apply_ne S e₀ 1 p.2 hne,
        ← hU, splitSingleEdgeEquiv_symm_apply_ne S e₀ p.1 p.2 hne]
    have hst_eq : (if st.forward then p.1 else p.1⁻¹) = st.holonomy S U := by
      unfold OrientedStep.holonomy
      rw [hedge, ← hU, splitSingleEdgeEquiv_symm_apply_eq S e₀ p.1 p.2]
    rw [hpre_eq, hpost_eq, hst_eq]
    unfold loopHolonomy
    rw [hsteps, pathHolonomy_append, pathHolonomy_append]
    simp [pathHolonomy]
  rw [← hfun]
  exact hcomp

/-- Pushforward measure equality form of `measurePreserving_loopHolonomy_of_hasUniqueEdge`. -/
theorem map_loopHolonomy_sliceHaar_eq_su2Haar (γ : ClosedLoop S)
    {e₀ : S.Edge} (huniq : HasUniqueEdge S γ e₀) :
    Measure.map (loopHolonomy S γ) (sliceHaar S) = su2Haar :=
  (measurePreserving_loopHolonomy_of_hasUniqueEdge S γ huniq).map_eq

/-- **Exact Haar Orthonormality of Spin-`j` Wilson-Loop States on Any Simple Closed Loop:**
`⟪wilsonLoopL2 S γ m, wilsonLoopL2 S γ n⟫ = if m = n then 1 else 0`. -/
theorem wilsonLoopL2_inner_of_hasUniqueEdge (γ : ClosedLoop S)
    {e₀ : S.Edge} (huniq : HasUniqueEdge S γ e₀) (m n : ℕ) :
    ⟪wilsonLoopL2 S γ m, wilsonLoopL2 S γ n⟫ = if m = n then 1 else 0 := by
  unfold wilsonLoopL2
  rw [obsToL2_inner, l2Inner]
  change (∫ U, chiJ m (loopHolonomy S γ U) * chiJ n (loopHolonomy S γ U) ∂(sliceHaar S)) =
    if m = n then 1 else 0
  have hmp := measurePreserving_loopHolonomy_of_hasUniqueEdge S γ huniq
  have hcont : Continuous (fun u : SU2Mat => chiJ m u * chiJ n u) :=
    (continuous_chiJ m).mul (continuous_chiJ n)
  have hmap := integral_map (μ := sliceHaar S) (φ := loopHolonomy S γ)
    (f := fun u : SU2Mat => chiJ m u * chiJ n u)
    hmp.measurable.aemeasurable hcont.aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  rw [← hmap, su2Haar_integral_chiJ_mul m n]

/-- The family `{wilsonLoopL2 S γ n}_{n : ℕ}` is an orthonormal family in `LQGKinematicHilbert S`
for every closed loop `γ` containing a uniquely traversed edge. -/
theorem orthonormal_wilsonLoopL2_of_hasUniqueEdge (γ : ClosedLoop S)
    {e₀ : S.Edge} (huniq : HasUniqueEdge S γ e₀) :
    Orthonormal ℝ (fun n : ℕ => wilsonLoopL2 S γ n) := by
  rw [orthonormal_iff_ite]
  intro m n
  exact wilsonLoopL2_inner_of_hasUniqueEdge S γ huniq m n

end WilsonLoopStates

-- ============================================================================
-- Section 5: Cylindrical Consistency under Edge Subdivision
--            (Ashtekar–Lewandowski Projective Limit Prerequisite)
-- ============================================================================

section EdgeSubdivision

/-- Composition map for subdividing an edge `e` into two consecutive edges `(e₁, e₂)`:
`(U₁, U₂) ↦ U₁ * U₂`. -/
def subdivideProj (p : SU2Mat × SU2Mat) : SU2Mat :=
  p.1 * p.2

/-- **Single-Edge Subdivision Preserves Haar Measure:**
`MeasurePreserving (fun p : SU2Mat × SU2Mat => p.1 * p.2) (su2Haar.prod su2Haar) su2Haar`. -/
theorem measurePreserving_subdivideProj :
    MeasurePreserving subdivideProj (su2Haar.prod su2Haar) su2Haar := by
  have h := measurePreserving_haar_sandwich su2Haar
    (fun _ : SU2Mat => (1 : SU2Mat)) (fun u : SU2Mat => u)
    measurable_const measurable_id true
  have hfun : (fun p : SU2Mat × SU2Mat => (1 : SU2Mat) * (if true then p.1 else p.1⁻¹) * p.2) =
      subdivideProj := by
    funext p; simp [subdivideProj]
  rwa [hfun] at h

/-- Isometric pullback `p* : L²(SU(2), dμ_Haar) →ₗᵢ L²(SU(2) × SU(2), dμ_Haar ⊗ dμ_Haar)`
induced by single-edge subdivision `(U₁, U₂) ↦ U₁ * U₂`. -/
def subdividePullbackL2 : Lp ℝ 2 su2Haar →ₗᵢ[ℝ] Lp ℝ 2 (su2Haar.prod su2Haar) :=
  Lp.compMeasurePreservingₗᵢ ℝ subdivideProj measurePreserving_subdivideProj

/-- Single-edge subdivision pullback preserves all `L²` inner products. -/
theorem subdividePullbackL2_inner (f g : Lp ℝ 2 su2Haar) :
    ⟪subdividePullbackL2 f, subdividePullbackL2 g⟫ = ⟪f, g⟫ :=
  subdividePullbackL2.inner_map_map f g

/-- Single-edge subdivision pullback preserves all `L²` norms. -/
theorem subdividePullbackL2_norm (f : Lp ℝ 2 su2Haar) :
    ‖subdividePullbackL2 f‖ = ‖f‖ :=
  subdividePullbackL2.norm_map f

/-- Refined edge set obtained by splitting a single edge `e₀ : S.Edge` of a finite graph
`S : SpatialSlice` into two consecutive sub-edges: `some e₀` (first half) and `none`
(second half), while every other edge `e ≠ e₀` remains `some e`. -/
abbrev RefinedEdge (S : SpatialSlice) : Type :=
  Option S.Edge

/-- Product Haar probability measure on the subdivided finite graph. -/
def refinedSliceHaar (S : SpatialSlice) :
    Measure (RefinedEdge S → SU2Mat) :=
  Measure.pi (fun _ : RefinedEdge S => su2Haar)

instance isProbabilityMeasure_refinedSliceHaar (S : SpatialSlice) :
    IsProbabilityMeasure (refinedSliceHaar S) := by
  unfold refinedSliceHaar; infer_instance

/-- Projection from the subdivided graph's link configurations back to `SpatialConfig S`,
composing the two sub-edge holonomies `U'(some e₀) * U'(none)` along the split edge `e₀`. -/
def subdivideEdgeProj (S : SpatialSlice) (e₀ : S.Edge)
    (U' : RefinedEdge S → SU2Mat) : SpatialConfig S :=
  fun e => if e = e₀ then U' (some e₀) * U' none else U' (some e)

/-- **Full Finite-Graph Edge Subdivision Preserves Product Haar Measure:**
`subdivideEdgeProj S e₀` pushes `refinedSliceHaar S` forward to `sliceHaar S`. -/
theorem measurePreserving_subdivideEdgeProj (S : SpatialSlice) (e₀ : S.Edge) :
    MeasurePreserving (subdivideEdgeProj S e₀) (refinedSliceHaar S) (sliceHaar S) := by
  let eSome : { x : Option S.Edge // x ≠ none } ≃ S.Edge :=
    { toFun := fun x => Option.get x.1 (Option.isSome_iff_ne_none.mpr x.2)
      invFun := fun e => ⟨some e, Option.some_ne_none e⟩
      left_inv := fun ⟨x, hx⟩ => by
        cases x with
        | none => exact (hx rfl).elim
        | some e => rfl
      right_inv := fun _ => rfl }
  let eSplit : (RefinedEdge S → SU2Mat) ≃ᵐ SU2Mat × SpatialConfig S :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Option S.Edge => SU2Mat) (fun x => x = none)).trans
      (MeasurableEquiv.prodCongr
        (MeasurableEquiv.piUnique (fun _ : { x : Option S.Edge // x = none } => SU2Mat))
        (MeasurableEquiv.piCongrLeft (fun _ : S.Edge => SU2Mat) eSome))
  have hSplit : MeasurePreserving eSplit (refinedSliceHaar S) (su2Haar.prod (sliceHaar S)) := by
    unfold eSplit refinedSliceHaar sliceHaar
    have h1 : MeasurePreserving
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Option S.Edge => SU2Mat) (fun x => x = none))
        (Measure.pi (fun _ : Option S.Edge => su2Haar))
        ((Measure.pi (fun _ : { x : Option S.Edge // x = none } => su2Haar)).prod
          (Measure.pi (fun _ : { x : Option S.Edge // x ≠ none } => su2Haar))) := by
      convert measurePreserving_piEquivPiSubtypeProd (fun _ : Option S.Edge => su2Haar) (fun x => x = none)
    have h2 : MeasurePreserving
        (MeasurableEquiv.piUnique (fun _ : { x : Option S.Edge // x = none } => SU2Mat))
        (Measure.pi (fun _ : { x : Option S.Edge // x = none } => su2Haar)) su2Haar :=
      measurePreserving_piUnique (fun _ : { x : Option S.Edge // x = none } => su2Haar)
    have h3 : MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ : S.Edge => SU2Mat) eSome)
        (Measure.pi (fun _ : { x : Option S.Edge // x ≠ none } => su2Haar))
        (Measure.pi (fun _ : S.Edge => su2Haar)) :=
      measurePreserving_piCongrLeft (fun _ : S.Edge => su2Haar) eSome
    exact (h2.prod h3).comp h1
  let act : SU2Mat × SpatialConfig S → SpatialConfig S :=
    fun p e => if e = e₀ then p.2 e₀ * p.1 else p.2 e
  have hAct_meas : Measurable act := by
    rw [measurable_pi_iff]
    intro e
    by_cases he : e = e₀
    · subst he
      have h1 : Measurable (fun p : SU2Mat × SpatialConfig S => p.2 e) :=
        (measurable_pi_apply e).comp measurable_snd
      simp only [act, ↓reduceIte]
      exact h1.mul measurable_fst
    · have h1 : Measurable (fun p : SU2Mat × SpatialConfig S => p.2 e) :=
        (measurable_pi_apply e).comp measurable_snd
      simp only [act, he, ↓reduceIte]
      exact h1
  have hAct : MeasurePreserving act (su2Haar.prod (sliceHaar S)) (sliceHaar S) := by
    refine ⟨hAct_meas, ?_⟩
    ext s hs
    rw [Measure.map_apply hAct_meas hs, Measure.prod_apply (hAct_meas hs)]
    have hslice : ∀ u₂ : SU2Mat,
        sliceHaar S ((fun U : SpatialConfig S => (u₂, U)) ⁻¹' (act ⁻¹' s)) = sliceHaar S s := by
      intro u₂
      have hcoord : ∀ e : S.Edge,
          MeasurePreserving (fun u : SU2Mat => if e = e₀ then u * u₂ else u) su2Haar su2Haar := by
        intro e
        by_cases he : e = e₀
        · simp only [he, ↓reduceIte]
          exact measurePreserving_mul_right su2Haar u₂
        · simp only [he, ↓reduceIte]
          exact MeasurePreserving.id su2Haar
      have hmpU : MeasurePreserving
          (fun U : SpatialConfig S => fun e => if e = e₀ then U e * u₂ else U e)
          (sliceHaar S) (sliceHaar S) := by
        unfold sliceHaar
        refine ⟨?_, ?_⟩
        · rw [measurable_pi_iff]
          intro e
          exact (hcoord e).measurable.comp (measurable_pi_apply e)
        · exact (Measure.pi_map_pi (fun e => (hcoord e).measurable.aemeasurable)).trans
            (by congr 1; funext e; exact (hcoord e).map_eq)
      have heqU : (fun U : SpatialConfig S => act (u₂, U)) =
          fun U : SpatialConfig S => fun e => if e = e₀ then U e * u₂ else U e := by
        funext U e
        by_cases he : e = e₀ <;> simp [act, he]
      change sliceHaar S ((fun U : SpatialConfig S => act (u₂, U)) ⁻¹' s) = sliceHaar S s
      rw [heqU]
      exact hmpU.measure_preimage hs.nullMeasurableSet
    simp_rw [hslice]
    rw [lintegral_const, measure_univ, mul_one]
  have hcomp := hAct.comp hSplit
  have hfun : (fun U' : RefinedEdge S → SU2Mat => act (eSplit U')) = subdivideEdgeProj S e₀ := by
    funext U' e
    have h1 : (eSplit U').1 = U' none := rfl
    have h2 : ∀ e' : S.Edge, (eSplit U').2 e' = U' (some e') := fun e' => by
      change U' ((eSome.symm e').1) = U' (some e')
      rfl
    by_cases he : e = e₀
    · subst he
      simp [act, subdivideEdgeProj, h1, h2]
    · simp [act, subdivideEdgeProj, he, h2]
  rw [← hfun]
  exact hcomp

/-- Isometric pullback of cylindrical `L²` states under subdividing an edge `e₀` of `S`. -/
def subdivideEdgePullbackL2 (S : SpatialSlice) (e₀ : S.Edge) :
    LQGKinematicHilbert S →ₗᵢ[ℝ] Lp ℝ 2 (refinedSliceHaar S) :=
  Lp.compMeasurePreservingₗᵢ ℝ (subdivideEdgeProj S e₀)
    (measurePreserving_subdivideEdgeProj S e₀)

/-- Cylindrical consistency: subdividing an edge of a finite graph preserves all `L²` inner
products between cylindrical observables. -/
theorem subdivideEdgePullbackL2_inner (S : SpatialSlice) (e₀ : S.Edge)
    (f g : LQGKinematicHilbert S) :
    ⟪subdivideEdgePullbackL2 S e₀ f, subdivideEdgePullbackL2 S e₀ g⟫ = ⟪f, g⟫ :=
  (subdivideEdgePullbackL2 S e₀).inner_map_map f g

/-- Cylindrical consistency: subdividing an edge of a finite graph preserves all `L²` norms. -/
theorem subdivideEdgePullbackL2_norm (S : SpatialSlice) (e₀ : S.Edge)
    (f : LQGKinematicHilbert S) :
    ‖subdivideEdgePullbackL2 S e₀ f‖ = ‖f‖ :=
  (subdivideEdgePullbackL2 S e₀).norm_map f

end EdgeSubdivision

end

end MathIR.LQG.KinematicalHilbertAndSpinNetworks
