/-
  MathIR/YM/R2ZeroModeH2OrientRayleighBridge.lean
  ----------------------------------------------
  Bridge round 2, P1 H2 axis-1 reflection symmetry of the canonical `SU(2)` Wilson transfer
  operator, exact even/odd Dirichlet energy split, concrete orientation witness one-step Rayleigh
  quotient wiring, and pinned cutoff-trajectory scaling (`L(a), β(a), n(a), α(a)` as `a → 0⁺`),
  2026-12-02.
  `leanprover/lean4:v4.32.0`, Mathlib.

  Continues `R2ZeroModeH2TransverseBandBridge` on the actual canonical `SU(2)` Wilson transfer
  operator `transferOpNorm E`, ground-state wave function `E.ψ0`, ground-state measure
  `groundStateMeasure E`, and smeared zero-mode coordinate `zeroModeCoordFull L n α`:

  1. **Exact Axis-1 Reflection Symmetry of `transferOpNorm E`, `E.ψ0`, and `groundStateMeasure E`:**
     * `refl1Obs f`: bounded measurable pullback `U ↦ f (refl1Cfg U)` along the spatial axis-1
       reflection involution `refl1Cfg` from `R2ZeroModeH2TransverseBandBridge`.
     * `interSliceKinetic_refl1Cfg`, `spatialWilsonAction_refl1Cfg`, and
       `wilsonTransferKernel_refl1Cfg`: exact invariance of the temporal-gauge kinetic term,
       spatial Wilson action, and inter-slice Wilson transfer kernel under `refl1Cfg`.
     * `transferOp_commutes_refl1`, `psi0_refl1_invariant` (via Perron–Frobenius uniqueness
       `canonicalPrincipalEigenpair_unique`), `transferOpNorm_commutes_refl1`, and
       `measurePreserving_refl1_groundState`.
     * `refl1EvenPart f := (1 / 2) • (f + refl1Obs f)` and
       `refl1OddPart f := (1 / 2) • (f - refl1Obs f)`:
       - exact pointwise decomposition `refl1EvenPart f + refl1OddPart f = f`,
       - exact `L²(sliceHaar)` orthogonality `l2Inner μL (refl1EvenPart f) (refl1OddPart g) = 0`,
       - exact Pythagorean identities for `l2NormSq μL f` and `l2NormSq μL (transferOpNorm E f)`,
       - commutation `transferOpNorm E (refl1EvenPart f) = refl1EvenPart (transferOpNorm E f)` and
         `transferOpNorm E (refl1OddPart f) = refl1OddPart (transferOpNorm E f)`,
       - **Exact Dirichlet Energy Split (`oneStep_dirichlet_refl1_split`):**
         `‖f‖² − ‖T_norm f‖² = (‖f_+‖² − ‖T_norm f_+‖²) + (‖f_-‖² − ‖T_norm f_-‖²)` with both
         terms `≥ 0`,
       - `refl1OddPart_mem_hardSpaceZ`: for any `f ∈ centreSector E`,
         `refl1OddPart f ∈ hardSpaceZ E n α`.

  2. **Concrete Orientation Witness `orientWitnessObs` & Direct `R2ZeroModeH2` One-Step Rayleigh
     Wiring:**
     * `orientWitnessObs`: continuous bounded observable `p ↦ max (-2) (min 2 (p.2 2 - p.1 0 * p.1 1))`
       (bounded by `2` everywhere), taking values `-1 / 4` on `orientPlus` and `+1 / 4` on
       `orientMinus` for every `L ≥ 1, n : ℕ, α : ℝ`.
     * `orientSoftVec E n α := softObs E (zeroModeCoordFull L n α) orientWitnessObs`.
     * `orientOddPart_norm_sq_pos` & `orientSoftVec_norm_sq_pos`: for every `L ≥ 1`, `β : ℝ`, `E`,
       `n : ℕ`, `α : ℝ`,
       `0 < l2NormSq μL (refl1OddPart (orientSoftVec E n α)) ≤ l2NormSq μL (orientSoftVec E n α)`.
     * **Direct reuse of `R2ZeroModeH2.oneStep_dirichlet_of_zeroModeH2` and
       `R2ZeroModeH2.not_zeroModeH2_of_slow`:**
       - `zeroModeH2_forces_orient_rayleigh_lb`:
         `((1 - √θ₀) / (τ + a₀)) * a ≤ (‖φ‖² − ‖T_norm φ‖²) / ‖φ‖²` on `φ = orientSoftVec E n α`.
       - `not_zeroModeH2_of_slow_orient`: if the normalized one-step Rayleigh quotient of
         `orientSoftVec E n α` is `< ((1 - √θ₀) / (τ + a₀)) * a`, then
         `¬ ZeroModeH2 E (zeroModeCoordFull L n α) τ a θ₀`.

  3. **Pinned Cutoff-Trajectory Scaling (`L(a), β(a), n(a), α(a)` as `a → 0⁺`):**
     * `orientRayleigh L β E n α a`: normalized one-step orientation Rayleigh quotient along any
       cutoff trajectory `a ↦ (L a, β a, E a, n a, α a)`.
     * `not_zeroModeH2_eventually_of_little_o_orient_rayleigh`: if
       `orientRayleigh L β E n α a / a → 0` as `a → 0⁺`, then for every fixed `τ > 0` and
       `θ₀ ∈ [0, 1)`, eventually `¬ ZeroModeH2 (E a) (zeroModeCoordFull (L a) (n a) (α a)) τ a θ₀`.
     * `not_zeroModeH2_eventually_of_beta_suppressed_orient`: if `β(a) → +∞`, the unnormalized
       one-step orientation Dirichlet energy is eventually `≤ K * a / β(a)`, and
       `l2NormSq _ (orientSoftVec ...) ≥ v₀ > 0` uniformly as `a → 0⁺`, then eventually
       `¬ ZeroModeH2 (E a) (zeroModeCoordFull (L a) (n a) (α a)) τ a θ₀`.

  classification: derived_lemma; Category C/D symmetry decomposition, concrete orientation Rayleigh
  necessary criterion, and weak-coupling trajectory scaling obstruction on the actual canonical
  4D `SU(2)` Wilson transfer operator.
  Classical.  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - **Weakest missing weak-coupling estimates (NOT proved here):**
    * Cutoff-uniform non-collapse of the orientation witness variance along a weak-coupling
      trajectory `β(a) → ∞`:
      `∃ v₀ > 0, ∀ᶠ a in 𝓝[>] 0, v₀ ≤ l2NormSq (sliceHaar (spatialTorus3D (L a))) (orientSoftVec (E a) (n a) (α a))`
      (equivalently `v₀ ≤ Var_π(orientWitnessObs ∘ zeroModeFull (n a) (α a))`).
      `orientOddPart_norm_sq_pos` establishes strict positivity at every fixed `(L, β, n, α)`, but
      its lower bound is qualitative (via open-set support) and NOT uniform in `L(a)` or `β(a) → ∞`.
    * Cutoff-uniform `O(a)` one-step orientation Dirichlet lower bound (or equivalently `O(1)`
      physical-time decorrelation) at weak coupling:
      `∃ c > 0, ∀ᶠ a in 𝓝[>] 0, c * a * ‖φ_a‖² ≤ ‖φ_a‖² − ‖T_norm φ_a‖²` on `φ_a = orientSoftVec ...`
      (nor does it prove the opposite `O(a / β(a))` suppression hypothesis of
      `not_zeroModeH2_eventually_of_beta_suppressed_orient`).
  - **Strict separation from fixed-box and strong-coupling bounds:**
    * No fixed-box Doeblin bound (which collapses exponentially in `|β| * L^3`) and no
      strong-coupling Dobrushin/cluster bound (`β < √3 / 7`) is used or claimed at weak coupling
      `β(a) → ∞`.
  - Does NOT prove or refute `ZeroModeH2` at weak coupling, does NOT construct a continuum limit,
    and does NOT prove a 4D `SU(2)` Yang–Mills mass gap.
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.R2ZeroModeH2TransverseBandBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

namespace MathIR.YM.R2ZeroModeH2OrientRayleighBridge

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
open MathIR.YM.R2ZeroModeH2ToronNonDominationBridge
open MathIR.YM.R2ZeroModeH2TransverseBandBridge
open MathIR.Bridge.CompactGroupOSInstantiation

noncomputable section

-- ============================================================================
-- Section 1: Exact Axis-1 Reflection Symmetry of `transferOpNorm E`, `E.ψ0`,
--            `groundStateMeasure E`, and Exact Even/Odd Dirichlet Split
-- ============================================================================

section Axis1ReflectionSymmetry

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "μL" => sliceHaar (spatialTorus3D L)

/-- Axis-1 spatial reflection `refl1Cfg` is an involution on `SpatialConfig (spatialTorus3D L)`. -/
lemma refl1Cfg_involutive : Function.Involutive (refl1Cfg (L := L)) := by
  intro U
  funext ⟨⟨x0, x1, x2⟩, d⟩
  fin_cases d
  · change U (refl1Edge (refl1Edge ((x0, x1, x2), 0))) = U ((x0, x1, x2), 0)
    rw [refl1Edge_involutive]
  · change ((U (refl1Edge (refl1Edge ((x0, x1, x2), 1))))⁻¹)⁻¹ = U ((x0, x1, x2), 1)
    rw [refl1Edge_involutive, inv_inv]
  · change U (refl1Edge (refl1Edge ((x0, x1, x2), 2))) = U ((x0, x1, x2), 2)
    rw [refl1Edge_involutive]

/-- Pullback of a bounded measurable observable along the axis-1 spatial reflection `refl1Cfg`. -/
def refl1Obs (f : BoundedMeasurableObs Cfg) : BoundedMeasurableObs Cfg where
  toFun U := f (refl1Cfg U)
  measurable' := f.measurable'.comp continuous_refl1Cfg.measurable
  bounded' := by
    rcases f.bounded' with ⟨M, hM⟩
    exact ⟨M, fun U => hM (refl1Cfg U)⟩

@[simp] lemma refl1Obs_apply (f : BoundedMeasurableObs Cfg) (U : Cfg) :
    refl1Obs f U = f (refl1Cfg U) := rfl

lemma refl1Obs_involutive (f : BoundedMeasurableObs Cfg) :
    refl1Obs (refl1Obs f) = f := by
  ext U
  simp [refl1Cfg_involutive U]

private lemma halfReTr_inv_mul (a b : SU2Mat) :
    halfReTr (a⁻¹ * b) = halfReTr (a * b⁻¹) := by
  have h1 : halfReTr (a⁻¹ * b) = halfReTr (b⁻¹ * a) := by
    rw [← halfReTr_inv (a⁻¹ * b)]
    simp [mul_inv_rev]
  have h2 : a * (b⁻¹ * a) * a⁻¹ = a * b⁻¹ := by
    group
  rw [h1, ← h2, halfReTr_conj]

/-- **Exact axis-1 reflection invariance of `interSliceKinetic`.** -/
theorem interSliceKinetic_refl1Cfg (U V : Cfg) :
    interSliceKinetic (spatialTorus3D L) (refl1Cfg U) (refl1Cfg V) =
      interSliceKinetic (spatialTorus3D L) U V := by
  unfold interSliceKinetic
  have hterm : ∀ e : (spatialTorus3D L).Edge,
      halfReTr (refl1Cfg U e * (refl1Cfg V e)⁻¹) =
        halfReTr (U (refl1EdgeEquiv e) * (V (refl1EdgeEquiv e))⁻¹) := by
    intro ⟨x, d⟩
    fin_cases d
    · rfl
    · change halfReTr ((U (refl1Edge (x, 1)))⁻¹ * ((V (refl1Edge (x, 1)))⁻¹)⁻¹) =
        halfReTr (U (refl1Edge (x, 1)) * (V (refl1Edge (x, 1)))⁻¹)
      rw [inv_inv, halfReTr_inv_mul]
    · rfl
  simp_rw [hterm]
  exact Fintype.sum_equiv refl1EdgeEquiv _ _ (fun _ => rfl)

/-- Induced axis-1 spatial reflection involution on plaquettes of `spatialTorus3D L`. -/
def refl1Plaq (p : (spatialTorus3D L).Plaq) : (spatialTorus3D L).Plaq :=
  match p.2 with
  | ⟨0, _⟩ => ((p.1.1, -p.1.2.1 - 1, p.1.2.2), ⟨0, by omega⟩)
  | ⟨1, _⟩ => ((p.1.1, -p.1.2.1 - 1, p.1.2.2), ⟨1, by omega⟩)
  | ⟨2, _⟩ => ((p.1.1, -p.1.2.1, p.1.2.2), ⟨2, by omega⟩)

lemma refl1Plaq_involutive : Function.Involutive (refl1Plaq (L := L)) := by
  intro ⟨⟨x0, x1, x2⟩, d⟩
  fin_cases d <;> simp [refl1Plaq]

/-- Induced axis-1 spatial reflection equivalence on `(spatialTorus3D L).Plaq`. -/
def refl1PlaqEquiv : (spatialTorus3D L).Plaq ≃ (spatialTorus3D L).Plaq where
  toFun := refl1Plaq
  invFun := refl1Plaq
  left_inv := refl1Plaq_involutive
  right_inv := refl1Plaq_involutive

private lemma halfReTr_plaq_dir0 (a b c d : SU2Mat) :
    halfReTr (c * b⁻¹ * a⁻¹ * d) = halfReTr (a * b * c⁻¹ * d⁻¹) := by
  have h1 : (a * b * c⁻¹ * d⁻¹)⁻¹ = d * c * b⁻¹ * a⁻¹ := by
    group
  have h2 : d⁻¹ * (d * c * b⁻¹ * a⁻¹) * (d⁻¹)⁻¹ = c * b⁻¹ * a⁻¹ * d := by
    group
  rw [← halfReTr_inv (a * b * c⁻¹ * d⁻¹), h1, ← h2, halfReTr_conj]

private lemma halfReTr_plaq_dir1 (a b c d : SU2Mat) :
    halfReTr (a⁻¹ * d * c * b⁻¹) = halfReTr (a * b * c⁻¹ * d⁻¹) := by
  have h1 : (a * b * c⁻¹ * d⁻¹)⁻¹ = d * c * b⁻¹ * a⁻¹ := by
    group
  have h2 : a⁻¹ * (d * c * b⁻¹ * a⁻¹) * (a⁻¹)⁻¹ = a⁻¹ * d * c * b⁻¹ := by
    group
  rw [← halfReTr_inv (a * b * c⁻¹ * d⁻¹), h1, ← h2, halfReTr_conj]

/-- **Exact axis-1 reflection invariance of `spatialWilsonAction`.** -/
theorem spatialWilsonAction_refl1Cfg (U : Cfg) :
    spatialWilsonAction (spatialTorus3D L) (refl1Cfg U) =
      spatialWilsonAction (spatialTorus3D L) U := by
  unfold spatialWilsonAction
  have hterm : ∀ p : (spatialTorus3D L).Plaq,
      halfReTr (plaqHolonomy (spatialTorus3D L) (refl1Cfg U) p) =
        halfReTr (plaqHolonomy (spatialTorus3D L) U (refl1PlaqEquiv p)) := by
    intro ⟨⟨x0, x1, x2⟩, d⟩
    fin_cases d
    · -- `xy`-plaquette: `(x0, x1, x2), 0` maps to `(x0, -x1 - 1, x2), 0`
      change halfReTr (
        U ((x0, -x1, x2), 0) *
        (U ((x0 + 1, -x1 - 1, x2), 1))⁻¹ *
        (U ((x0, -(x1 + 1), x2), 0))⁻¹ *
        ((U ((x0, -x1 - 1, x2), 1))⁻¹)⁻¹) =
        halfReTr (
        U ((x0, -x1 - 1, x2), 0) *
        U ((x0 + 1, -x1 - 1, x2), 1) *
        (U ((x0, (-x1 - 1) + 1, x2), 0))⁻¹ *
        (U ((x0, -x1 - 1, x2), 1))⁻¹)
      have hneg : -(x1 + 1) = -x1 - 1 := by abel
      have hadd : (-x1 - 1 : Fin L) + 1 = -x1 := by abel
      rw [inv_inv, hneg, hadd]
      exact halfReTr_plaq_dir0 _ _ _ _
    · -- `yz`-plaquette: `(x0, x1, x2), 1` maps to `(x0, -x1 - 1, x2), 1`
      change halfReTr (
        (U ((x0, -x1 - 1, x2), 1))⁻¹ *
        U ((x0, -(x1 + 1), x2), 2) *
        ((U ((x0, -x1 - 1, x2 + 1), 1))⁻¹)⁻¹ *
        (U ((x0, -x1, x2), 2))⁻¹) =
        halfReTr (
        U ((x0, -x1 - 1, x2), 1) *
        U ((x0, (-x1 - 1) + 1, x2), 2) *
        (U ((x0, -x1 - 1, x2 + 1), 1))⁻¹ *
        (U ((x0, -x1 - 1, x2), 2))⁻¹)
      have hneg : -(x1 + 1) = -x1 - 1 := by abel
      have hadd : (-x1 - 1 : Fin L) + 1 = -x1 := by abel
      rw [inv_inv, hneg, hadd]
      exact halfReTr_plaq_dir1 _ _ _ _
    · -- `zx`-plaquette: `(x0, x1, x2), 2` maps to `(x0, -x1, x2), 2`
      rfl
  simp_rw [hterm]
  exact Fintype.sum_equiv refl1PlaqEquiv _ _ (fun _ => rfl)

/-- **Exact axis-1 reflection invariance of `wilsonTransferKernel`.** -/
theorem wilsonTransferKernel_refl1Cfg (β : ℝ) (U V : Cfg) :
    wilsonTransferKernel (spatialTorus3D L) β (refl1Cfg U) (refl1Cfg V) =
      wilsonTransferKernel (spatialTorus3D L) β U V := by
  unfold wilsonTransferKernel
  rw [spatialWilsonAction_refl1Cfg, spatialWilsonAction_refl1Cfg, interSliceKinetic_refl1Cfg]

/-- **`transferOp` commutes with axis-1 spatial reflection `refl1Obs`.** -/
theorem transferOp_commutes_refl1 (β : ℝ) (f : BoundedMeasurableObs Cfg) :
    transferOp (spatialTorus3D L) β (refl1Obs f) =
      refl1Obs (transferOp (spatialTorus3D L) β f) := by
  ext U
  have hmp := measurePreserving_refl1Cfg (L := L)
  change (∫ V, wilsonTransferKernel (spatialTorus3D L) β U V * f (refl1Cfg V) ∂μL) =
    ∫ W, wilsonTransferKernel (spatialTorus3D L) β (refl1Cfg U) W * f W ∂μL
  have hrew :
      (fun V => wilsonTransferKernel (spatialTorus3D L) β U V * f (refl1Cfg V)) =
        fun V => (fun W => wilsonTransferKernel (spatialTorus3D L) β (refl1Cfg U) W * f W)
          (refl1Cfg V) := by
    funext V
    dsimp only
    rw [wilsonTransferKernel_refl1Cfg]
  rw [hrew]
  have hint : Integrable
      (fun W => wilsonTransferKernel (spatialTorus3D L) β (refl1Cfg U) W * f W) μL :=
    kernelOp_integrable_right μL (wilsonTransferKernelBM (spatialTorus3D L) β) f (refl1Cfg U)
  have hmap := integral_map (μ := μL)
    (f := fun W => wilsonTransferKernel (spatialTorus3D L) β (refl1Cfg U) W * f W)
    hmp.measurable.aemeasurable (by simpa [hmp.map_eq] using hint.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  exact hmap.symm

/-- **The principal eigenfunction `E.ψ0` is invariant under axis-1 spatial reflection `refl1Cfg`**
    (by Perron–Frobenius uniqueness `canonicalPrincipalEigenpair_unique`). -/
theorem psi0_refl1_invariant (E : PrincipalEigenpair (spatialTorus3D L) β) (U : Cfg) :
    E.ψ0 (refl1Cfg U) = E.ψ0 U := by
  let Er : PrincipalEigenpair (spatialTorus3D L) β :=
    { r0 := E.r0
      r0_pos := E.r0_pos
      ψ0 := refl1Obs E.ψ0
      m_ψ := E.m_ψ
      m_ψ_pos := E.m_ψ_pos
      ψ0_lower := fun V => E.ψ0_lower (refl1Cfg V)
      eigen := by
        rw [transferOp_commutes_refl1, E.eigen]
        ext V; rfl
      norm_sq_eq_one := by
        unfold l2NormSq
        have hmp := measurePreserving_refl1Cfg (L := L)
        have hint : Integrable (fun V => (E.ψ0 V) ^ 2) μL := (E.ψ0.pow 2).integrable μL
        have hmap := integral_map (μ := μL) (f := fun V => (E.ψ0 V) ^ 2)
          hmp.measurable.aemeasurable (by simpa [hmp.map_eq] using hint.aestronglyMeasurable)
        rw [hmp.map_eq] at hmap
        exact hmap.symm.trans E.norm_sq_eq_one }
  have h1 := (canonicalPrincipalEigenpair_unique (spatialTorus3D L) β Er).2
  have h2 := (canonicalPrincipalEigenpair_unique (spatialTorus3D L) β E).2
  exact congrArg (fun f : BoundedMeasurableObs Cfg => f U) (h1.trans h2.symm)

/-- **`transferOpNorm E` commutes with axis-1 spatial reflection `refl1Obs`.** -/
theorem transferOpNorm_commutes_refl1 (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) :
    transferOpNorm E (refl1Obs f) = refl1Obs (transferOpNorm E f) := by
  ext U
  change E.r0⁻¹ * transferOp (spatialTorus3D L) β (refl1Obs f) U =
    E.r0⁻¹ * transferOp (spatialTorus3D L) β f (refl1Cfg U)
  rw [transferOp_commutes_refl1]
  rfl

/-- **`refl1Cfg` preserves `groundStateMeasure E`.** -/
theorem measurePreserving_refl1_groundState (E : PrincipalEigenpair (spatialTorus3D L) β) :
    MeasurePreserving (refl1Cfg (L := L)) (groundStateMeasure E) (groundStateMeasure E) := by
  refine ⟨continuous_refl1Cfg.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply continuous_refl1Cfg.measurable hs]
  rw [groundStateMeasure, withDensity_apply _ (continuous_refl1Cfg.measurable hs),
    withDensity_apply _ hs]
  have hmp := measurePreserving_refl1Cfg (L := L)
  have hmeas_dens : Measurable (fun V : Cfg => ENNReal.ofReal ((E.ψ0 V) ^ 2)) :=
    ENNReal.continuous_ofReal.measurable.comp ((E.ψ0.measurable').pow_const 2)
  have hmeas_ind : Measurable (s.indicator fun V : Cfg => ENNReal.ofReal ((E.ψ0 V) ^ 2)) :=
    hmeas_dens.indicator hs
  have h1 : ∫⁻ U in refl1Cfg ⁻¹' s, ENNReal.ofReal ((E.ψ0 U) ^ 2) ∂μL =
      ∫⁻ U, (s.indicator fun V : Cfg => ENNReal.ofReal ((E.ψ0 V) ^ 2)) (refl1Cfg U) ∂μL := by
    rw [← lintegral_indicator (continuous_refl1Cfg.measurable hs)]
    refine lintegral_congr fun U => ?_
    by_cases hU : refl1Cfg U ∈ s
    · have hU' : U ∈ refl1Cfg ⁻¹' s := hU
      simp [Set.indicator_of_mem hU, Set.indicator_of_mem hU', psi0_refl1_invariant E U]
    · have hU' : U ∉ refl1Cfg ⁻¹' s := hU
      simp [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU']
  rw [h1, ← lintegral_map hmeas_ind hmp.measurable, hmp.map_eq, lintegral_indicator hs]

/-- `refl1Obs` is an isometry of `l2Inner μL`. -/
lemma l2Inner_refl1Obs (f g : BoundedMeasurableObs Cfg) :
    l2Inner μL (refl1Obs f) (refl1Obs g) = l2Inner μL f g := by
  unfold l2Inner
  have hmp := measurePreserving_refl1Cfg (L := L)
  have hint : Integrable (fun V => f V * g V) μL := (f * g).integrable μL
  have hmap := integral_map (μ := μL) (f := fun V => f V * g V)
    hmp.measurable.aemeasurable (by simpa [hmp.map_eq] using hint.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  exact hmap.symm

/-- Axis-1 reflection-even part `(1 / 2) • (f + refl1Obs f)`. -/
def refl1EvenPart (f : BoundedMeasurableObs Cfg) : BoundedMeasurableObs Cfg :=
  (1 / 2 : ℝ) • (f + refl1Obs f)

/-- Axis-1 reflection-odd part `(1 / 2) • (f - refl1Obs f)`. -/
def refl1OddPart (f : BoundedMeasurableObs Cfg) : BoundedMeasurableObs Cfg :=
  (1 / 2 : ℝ) • (f - refl1Obs f)

lemma refl1EvenPart_add_refl1OddPart (f : BoundedMeasurableObs Cfg) :
    refl1EvenPart f + refl1OddPart f = f := by
  ext U
  change (1 / 2 : ℝ) * (f U + f (refl1Cfg U)) + (1 / 2 : ℝ) * (f U - f (refl1Cfg U)) = f U
  ring

lemma refl1Obs_refl1EvenPart (f : BoundedMeasurableObs Cfg) :
    refl1Obs (refl1EvenPart f) = refl1EvenPart f := by
  ext U
  change (1 / 2 : ℝ) * (f (refl1Cfg U) + f (refl1Cfg (refl1Cfg U))) =
    (1 / 2 : ℝ) * (f U + f (refl1Cfg U))
  rw [refl1Cfg_involutive U]
  ring

lemma refl1Obs_refl1OddPart (f : BoundedMeasurableObs Cfg) :
    refl1Obs (refl1OddPart f) = -refl1OddPart f := by
  ext U
  change (1 / 2 : ℝ) * (f (refl1Cfg U) - f (refl1Cfg (refl1Cfg U))) =
    -((1 / 2 : ℝ) * (f U - f (refl1Cfg U)))
  rw [refl1Cfg_involutive U]
  ring

/-- **Exact `L²(sliceHaar)` orthogonality of `refl1EvenPart f` and `refl1OddPart g`.** -/
theorem l2Inner_refl1EvenPart_refl1OddPart (f g : BoundedMeasurableObs Cfg) :
    l2Inner μL (refl1EvenPart f) (refl1OddPart g) = 0 := by
  have h1 : l2Inner μL (refl1EvenPart f) (refl1OddPart g) =
      l2Inner μL (refl1Obs (refl1EvenPart f)) (refl1Obs (refl1OddPart g)) :=
    (l2Inner_refl1Obs _ _).symm
  rw [refl1Obs_refl1EvenPart, refl1Obs_refl1OddPart] at h1
  have hneg : l2Inner μL (refl1EvenPart f) (-refl1OddPart g) =
      -l2Inner μL (refl1EvenPart f) (refl1OddPart g) := by
    unfold l2Inner
    have hrew : (fun U => refl1EvenPart f U * (-refl1OddPart g) U) =
        fun U => -(refl1EvenPart f U * refl1OddPart g U) := by
      funext U; change refl1EvenPart f U * (-refl1OddPart g U) = _; ring
    rw [hrew, integral_neg]
  linarith

/-- **Exact Pythagorean decomposition of `l2NormSq μL f` into `refl1`-even and `refl1`-odd parts.** -/
theorem l2NormSq_refl1_split (f : BoundedMeasurableObs Cfg) :
    l2NormSq μL f = l2NormSq μL (refl1EvenPart f) + l2NormSq μL (refl1OddPart f) := by
  have h1 : l2NormSq μL f =
      l2Inner μL (refl1EvenPart f + refl1OddPart f) (refl1EvenPart f + refl1OddPart f) := by
    rw [refl1EvenPart_add_refl1OddPart, l2Inner_self_eq_l2NormSq]
  have hsymm : l2Inner μL (refl1OddPart f) (refl1EvenPart f) =
      l2Inner μL (refl1EvenPart f) (refl1OddPart f) := by
    unfold l2Inner
    congr 1; funext U; ring
  rw [h1, l2Inner_add_left, l2Inner_add_right, l2Inner_add_right,
    l2Inner_self_eq_l2NormSq, l2Inner_self_eq_l2NormSq,
    hsymm, l2Inner_refl1EvenPart_refl1OddPart]
  ring

/-- `transferOpNorm E` commutes with `refl1EvenPart`. -/
theorem transferOpNorm_refl1EvenPart (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) :
    transferOpNorm E (refl1EvenPart f) = refl1EvenPart (transferOpNorm E f) := by
  unfold refl1EvenPart
  rw [map_smul, map_add, transferOpNorm_commutes_refl1]

/-- `transferOpNorm E` commutes with `refl1OddPart`. -/
theorem transferOpNorm_refl1OddPart (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) :
    transferOpNorm E (refl1OddPart f) = refl1OddPart (transferOpNorm E f) := by
  unfold refl1OddPart
  rw [map_smul, map_sub, transferOpNorm_commutes_refl1]

/-- **Exact Pythagorean decomposition of `l2NormSq μL (transferOpNorm E f)`.** -/
theorem l2NormSq_transferOpNorm_refl1_split (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) :
    l2NormSq μL (transferOpNorm E f) =
      l2NormSq μL (transferOpNorm E (refl1EvenPart f)) +
        l2NormSq μL (transferOpNorm E (refl1OddPart f)) := by
  rw [l2NormSq_refl1_split (transferOpNorm E f),
    transferOpNorm_refl1EvenPart, transferOpNorm_refl1OddPart]

/-- Non-negativity of the one-step Dirichlet energy `‖f‖² − ‖T_norm f‖²` (from `L²` contraction). -/
lemma oneStep_dirichlet_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) :
    0 ≤ l2NormSq μL f - l2NormSq μL (transferOpNorm E f) := by
  have hcontr : l2Norm μL (transferOpNorm E f) ≤ l2Norm μL f :=
    transferOpNorm_l2_contraction E f
  have hsq : (l2Norm μL (transferOpNorm E f)) ^ 2 ≤ (l2Norm μL f) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hcontr 2
  rw [l2Norm, l2Norm, Real.sq_sqrt (l2NormSq_nonneg μL _), Real.sq_sqrt (l2NormSq_nonneg μL _)] at hsq
  linarith

/-- **Exact One-Step Dirichlet Energy Split into `refl1`-Even and `refl1`-Odd Contributions:**
    both summands are nonnegative. -/
theorem oneStep_dirichlet_refl1_split (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) :
    (l2NormSq μL f - l2NormSq μL (transferOpNorm E f)) =
      (l2NormSq μL (refl1EvenPart f) - l2NormSq μL (transferOpNorm E (refl1EvenPart f))) +
      (l2NormSq μL (refl1OddPart f) - l2NormSq μL (transferOpNorm E (refl1OddPart f))) ∧
    0 ≤ l2NormSq μL (refl1EvenPart f) - l2NormSq μL (transferOpNorm E (refl1EvenPart f)) ∧
    0 ≤ l2NormSq μL (refl1OddPart f) - l2NormSq μL (transferOpNorm E (refl1OddPart f)) := by
  refine ⟨?_, oneStep_dirichlet_nonneg E (refl1EvenPart f),
    oneStep_dirichlet_nonneg E (refl1OddPart f)⟩
  rw [l2NormSq_refl1_split f, l2NormSq_transferOpNorm_refl1_split E f]
  ring

private def refl1Gauge (g : GaugeGroup (spatialTorus3D L)) : GaugeGroup (spatialTorus3D L) :=
  fun x => g (x.1, -x.2.1, x.2.2)

private lemma refl1Cfg_gaugeAct (g : GaugeGroup (spatialTorus3D L)) (U : Cfg) :
    refl1Cfg (gaugeAct (spatialTorus3D L) g U) =
      gaugeAct (spatialTorus3D L) (refl1Gauge g) (refl1Cfg U) := by
  funext ⟨⟨x0, x1, x2⟩, d⟩
  fin_cases d
  · rfl
  · change (g (x0, -x1 - 1, x2) * U ((x0, -x1 - 1, x2), 1) *
        (g (x0, (-x1 - 1) + 1, x2))⁻¹)⁻¹ =
      g (x0, -x1, x2) * (U ((x0, -x1 - 1, x2), 1))⁻¹ * (g (x0, -(x1 + 1), x2))⁻¹
    have hneg : -(x1 + 1) = -x1 - 1 := by abel
    have hadd : (-x1 - 1 : Fin L) + 1 = -x1 := by abel
    rw [hneg, hadd]
    group
  · rfl

private lemma refl1Cfg_flipOn_centreSet (i : Fin 3) (c : Fin L) (U : Cfg) :
    refl1Cfg (flipOn (centreSet i c) U) =
      flipOn (centreSet i (if i = 1 then -c - 1 else c)) (refl1Cfg U) := by
  funext ⟨⟨x0, x1, x2⟩, d⟩
  fin_cases i <;> fin_cases d
  · simp [refl1Cfg, flipOn, centreSet, refl1Edge, coord]
  · simp [refl1Cfg, flipOn, centreSet, refl1Edge, coord]
  · simp [refl1Cfg, flipOn, centreSet, refl1Edge, coord]
  · simp [refl1Cfg, flipOn, centreSet, refl1Edge, coord]
  · have hiff : -x1 - 1 = c ↔ x1 = -c - 1 := by
      constructor <;> intro h
      · calc x1 = -(-x1 - 1) - 1 := by abel
          _ = -c - 1 := by rw [h]
      · rw [h]; abel
    simp [refl1Cfg, flipOn, centreSet, refl1Edge, coord, hiff]
    split_ifs
    · rw [mul_inv_rev, su2NegOne_inv, su2NegOne_mul_comm]
    · rfl
  · simp [refl1Cfg, flipOn, centreSet, refl1Edge, coord]
  · simp [refl1Cfg, flipOn, centreSet, refl1Edge, coord]
  · simp [refl1Cfg, flipOn, centreSet, refl1Edge, coord]
  · simp [refl1Cfg, flipOn, centreSet, refl1Edge, coord]

/-- `refl1Obs` maps `centreSector E` into itself. -/
lemma refl1Obs_mem_centreSector (E : PrincipalEigenpair (spatialTorus3D L) β)
    {f : BoundedMeasurableObs Cfg} (hf : f ∈ centreSector E) :
    refl1Obs f ∈ centreSector E := by
  rcases hf with ⟨hg, hc, ho⟩
  refine ⟨?_, ?_, ?_⟩
  · intro g U
    change f (refl1Cfg (gaugeAct (spatialTorus3D L) g U)) = f (refl1Cfg U)
    rw [refl1Cfg_gaugeAct]
    exact hg (refl1Gauge g) (refl1Cfg U)
  · intro i c U
    change f (refl1Cfg (flipOn (centreSet i c) U)) = f (refl1Cfg U)
    rw [refl1Cfg_flipOn_centreSet]
    exact hc i (if i = 1 then -c - 1 else c) (refl1Cfg U)
  · have hpsi : refl1Obs E.ψ0 = E.ψ0 := by
      ext U; exact psi0_refl1_invariant E U
    calc l2Inner μL E.ψ0 (refl1Obs f)
        = l2Inner μL (refl1Obs E.ψ0) (refl1Obs (refl1Obs f)) := (l2Inner_refl1Obs _ _).symm
      _ = l2Inner μL E.ψ0 f := by rw [hpsi, refl1Obs_involutive]
      _ = 0 := ho

/-- **Every `refl1`-odd projection of a `centreSector E` vector lies in `hardSpaceZ E n α`.** -/
theorem refl1OddPart_mem_hardSpaceZ (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) (α : ℝ) {f : BoundedMeasurableObs Cfg} (hf : f ∈ centreSector E) :
    refl1OddPart f ∈ hardSpaceZ E n α := by
  have hfr : refl1Obs f ∈ centreSector E := refl1Obs_mem_centreSector E hf
  rcases hf with ⟨hg1, hc1, ho1⟩
  rcases hfr with ⟨hg2, hc2, ho2⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro g U
    change (1 / 2 : ℝ) * (f (gaugeAct _ g U) - refl1Obs f (gaugeAct _ g U)) =
      (1 / 2 : ℝ) * (f U - refl1Obs f U)
    rw [hg1 g U, hg2 g U]
  · intro i c U
    change (1 / 2 : ℝ) * (f (flipOn _ U) - refl1Obs f (flipOn _ U)) =
      (1 / 2 : ℝ) * (f U - refl1Obs f U)
    rw [hc1 i c U, hc2 i c U]
  · unfold refl1OddPart
    rw [l2Inner_smul_right, l2Inner_sub_right, ho1, ho2]
    ring
  · rintro _ ⟨φ, rfl⟩
    have hZ_even : refl1Obs (softObs E (zeroModeCoordZ L n α) φ) =
        softObs E (zeroModeCoordZ L n α) φ := by
      ext U
      change E.ψ0 (refl1Cfg U) * φ (zeroModeZ n α (refl1Cfg U)) -
          l2Inner μL E.ψ0 (E.ψ0 * compObs (zeroModeCoordZ L n α) φ) * E.ψ0 (refl1Cfg U) =
        E.ψ0 U * φ (zeroModeZ n α U) -
          l2Inner μL E.ψ0 (E.ψ0 * compObs (zeroModeCoordZ L n α) φ) * E.ψ0 U
      rw [psi0_refl1_invariant E U, zeroModeZ_refl1Cfg]
    have h1 : l2Inner μL (softObs E (zeroModeCoordZ L n α) φ) (refl1OddPart f) =
        l2Inner μL (refl1Obs (softObs E (zeroModeCoordZ L n α) φ))
          (refl1Obs (refl1OddPart f)) :=
      (l2Inner_refl1Obs _ _).symm
    rw [hZ_even, refl1Obs_refl1OddPart] at h1
    have hneg : l2Inner μL (softObs E (zeroModeCoordZ L n α) φ) (-refl1OddPart f) =
        -l2Inner μL (softObs E (zeroModeCoordZ L n α) φ) (refl1OddPart f) := by
      unfold l2Inner
      have hrew : (fun U => softObs E (zeroModeCoordZ L n α) φ U * (-refl1OddPart f) U) =
          fun U => -(softObs E (zeroModeCoordZ L n α) φ U * refl1OddPart f U) := by
        funext U; change _ * (-_) = _; ring
      rw [hrew, integral_neg]
    linarith

end Axis1ReflectionSymmetry

-- ============================================================================
-- Section 2: Concrete Orientation Witness `orientWitnessObs` & Direct
--            `R2ZeroModeH2` One-Step Rayleigh Wiring
-- ============================================================================

section OrientationWitnessRayleigh

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "μL" => sliceHaar (spatialTorus3D L)

/-- Concrete bounded continuous orientation witness on `(Fin 3 → ℝ) × (Fin 3 → ℝ)`:
    `p ↦ max (-2) (min 2 (p.2 2 - p.1 0 * p.1 1))`, bounded by `2` everywhere. -/
def orientWitnessObs : BoundedMeasurableObs ((Fin 3 → ℝ) × (Fin 3 → ℝ)) where
  toFun p := max (-2 : ℝ) (min (2 : ℝ) (p.2 2 - p.1 0 * p.1 1))
  measurable' :=
    measurable_const.max (measurable_const.min
      (((measurable_pi_apply (2 : Fin 3)).comp measurable_snd).sub
        (((measurable_pi_apply (0 : Fin 3)).comp measurable_fst).mul
          ((measurable_pi_apply (1 : Fin 3)).comp measurable_fst))))
  bounded' := ⟨2, fun p => by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

lemma continuous_orientWitnessObs :
    Continuous (orientWitnessObs : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) → ℝ) :=
  continuous_const.max (continuous_const.min
    (((continuous_apply (2 : Fin 3)).comp continuous_snd).sub
      (((continuous_apply (0 : Fin 3)).comp continuous_fst).mul
        ((continuous_apply (1 : Fin 3)).comp continuous_fst))))

/-- Soft orientation vector `softObs E (zeroModeCoordFull L n α) orientWitnessObs`. -/
def orientSoftVec (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) :
    BoundedMeasurableObs Cfg :=
  softObs E (zeroModeCoordFull L n α) orientWitnessObs

/-- Exact evaluation of `orientWitnessObs` on `orientPlus = (π/4, π/4, 0)`: equals `-(1 / 4)`. -/
theorem orientWitnessObs_orientPlus (n : ℕ) (α : ℝ) :
    orientWitnessObs (zeroModeFull n α (flatConst (L := L) (abelianToron L orientPlus))) =
      -(1 / 4 : ℝ) := by
  change max (-2 : ℝ) (min (2 : ℝ)
      (zeroModeY n α (flatConst (L := L) (abelianToron L orientPlus)) 2 -
        zeroModeZ n α (flatConst (L := L) (abelianToron L orientPlus)) 0 *
        zeroModeZ n α (flatConst (L := L) (abelianToron L orientPlus)) 1)) = -(1 / 4 : ℝ)
  have hY : zeroModeY n α (flatConst (L := L) (abelianToron L orientPlus)) 2 = 0 :=
    (orientation_separated (L := L) n α).2.1
  have hZ0 : zeroModeZ n α (flatConst (L := L) (abelianToron L orientPlus)) 0 = 1 / 2 := by
    rw [zeroModeZ_abelianToron]
    simp only [orientPlus, Matrix.cons_val_zero, Real.cos_pi_div_four]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hZ1 : zeroModeZ n α (flatConst (L := L) (abelianToron L orientPlus)) 1 = 1 / 2 := by
    rw [zeroModeZ_abelianToron]
    simp only [orientPlus, Matrix.cons_val_one, Matrix.cons_val_zero, Real.cos_pi_div_four]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hY, hZ0, hZ1]
  norm_num

/-- Exact evaluation of `orientWitnessObs` on `orientMinus = (π/4, -π/4, 0)`: equals `1 / 4`. -/
theorem orientWitnessObs_orientMinus (n : ℕ) (α : ℝ) :
    orientWitnessObs (zeroModeFull n α (flatConst (L := L) (abelianToron L orientMinus))) =
      (1 / 4 : ℝ) := by
  change max (-2 : ℝ) (min (2 : ℝ)
      (zeroModeY n α (flatConst (L := L) (abelianToron L orientMinus)) 2 -
        zeroModeZ n α (flatConst (L := L) (abelianToron L orientMinus)) 0 *
        zeroModeZ n α (flatConst (L := L) (abelianToron L orientMinus)) 1)) = (1 / 4 : ℝ)
  have hY : zeroModeY n α (flatConst (L := L) (abelianToron L orientMinus)) 2 = 1 / 2 :=
    (orientation_separated (L := L) n α).2.2
  have hZ0 : zeroModeZ n α (flatConst (L := L) (abelianToron L orientMinus)) 0 = 1 / 2 := by
    rw [zeroModeZ_abelianToron]
    simp only [orientMinus, Matrix.cons_val_zero, Real.cos_pi_div_four]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hZ1 : zeroModeZ n α (flatConst (L := L) (abelianToron L orientMinus)) 1 = 1 / 2 := by
    rw [zeroModeZ_abelianToron]
    simp only [orientMinus, Matrix.cons_val_one, Matrix.cons_val_zero, Real.cos_neg,
      Real.cos_pi_div_four]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hY, hZ0, hZ1]
  norm_num

/-- **Strict positivity of the `refl1`-odd orientation component at every finite `(L, β, n, α)`:**
    `0 < l2NormSq μL (refl1OddPart (orientSoftVec E n α)) ≤ l2NormSq μL (orientSoftVec E n α)`. -/
theorem orientOddPart_norm_sq_pos (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) (α : ℝ) :
    0 < l2NormSq μL (refl1OddPart (orientSoftVec E n α)) ∧
      l2NormSq μL (refl1OddPart (orientSoftVec E n α)) ≤ l2NormSq μL (orientSoftVec E n α) := by
  set h := refl1OddPart (orientSoftVec E n α)
  have hle : l2NormSq μL h ≤ l2NormSq μL (orientSoftVec E n α) := by
    rw [l2NormSq_refl1_split (orientSoftVec E n α)]
    linarith [l2NormSq_nonneg μL (refl1EvenPart (orientSoftVec E n α))]
  refine ⟨?_, hle⟩
  have hnn : 0 ≤ l2NormSq μL h := l2NormSq_nonneg μL h
  rcases lt_or_eq_of_le hnn with hpos | hzero
  · exact hpos
  · exfalso
    have hae_sq : (fun U => (h U) ^ 2) =ᵐ[μL] (fun _ => (0 : ℝ)) :=
      (integral_eq_zero_iff_of_nonneg (fun U => sq_nonneg (h U))
        ((h.pow 2).integrable μL)).mp hzero.symm
    have hae_zero : ∀ᵐ U ∂μL, h U = 0 := by
      filter_upwards [hae_sq] with U hU
      exact sq_eq_zero_iff.mp hU
    have hpt : ∀ U, h U = (1 / 2 : ℝ) * E.ψ0 U *
        (orientWitnessObs (zeroModeFull n α U) -
          orientWitnessObs (zeroModeFull n α (refl1Cfg U))) := fun U => by
      change (1 / 2 : ℝ) *
        ((E.ψ0 U * orientWitnessObs (zeroModeFull n α U) -
          l2Inner μL E.ψ0 (E.ψ0 * compObs (zeroModeCoordFull L n α) orientWitnessObs) * E.ψ0 U) -
        (E.ψ0 (refl1Cfg U) * orientWitnessObs (zeroModeFull n α (refl1Cfg U)) -
          l2Inner μL E.ψ0 (E.ψ0 * compObs (zeroModeCoordFull L n α) orientWitnessObs) *
            E.ψ0 (refl1Cfg U))) = _
      rw [psi0_refl1_invariant E U]
      ring
    have hae_same : ∀ᵐ U ∂μL,
        orientWitnessObs (zeroModeFull n α U) = orientWitnessObs (zeroModeFull n α (refl1Cfg U)) := by
      filter_upwards [hae_zero] with U hU
      rw [hpt U] at hU
      have hcoef : (1 / 2 : ℝ) * E.ψ0 U ≠ 0 := mul_ne_zero (by norm_num) (E.ψ0_pos U).ne'
      have hdiff : orientWitnessObs (zeroModeFull n α U) -
          orientWitnessObs (zeroModeFull n α (refl1Cfg U)) = 0 :=
        (mul_eq_zero.mp hU).resolve_left hcoef
      linarith
    set U_sep : Set Cfg :=
      {U | orientWitnessObs (zeroModeFull n α U) ≠ orientWitnessObs (zeroModeFull n α (refl1Cfg U))}
    have hU_open : IsOpen U_sep :=
      isOpen_ne_fun
        (continuous_orientWitnessObs.comp (continuous_zeroModeFull n α))
        ((continuous_orientWitnessObs.comp (continuous_zeroModeFull n α)).comp continuous_refl1Cfg)
    have hU_ne : U_sep.Nonempty := by
      refine ⟨flatConst (L := L) (abelianToron L orientPlus), ?_⟩
      change orientWitnessObs (zeroModeFull n α (flatConst (L := L) (abelianToron L orientPlus))) ≠
        orientWitnessObs (zeroModeFull n α (refl1Cfg (flatConst (L := L) (abelianToron L orientPlus))))
      rw [refl1Cfg_orientPlus, orientWitnessObs_orientPlus, orientWitnessObs_orientMinus]
      norm_num
    have hpos : 0 < μL U_sep := hU_open.measure_pos μL hU_ne
    have hzero_set : μL U_sep = 0 := by
      rwa [ae_iff] at hae_same
    exact hpos.ne' hzero_set

/-- Strict positivity of `l2NormSq μL (orientSoftVec E n α)` at every `(L, β, n, α)`. -/
theorem orientSoftVec_norm_sq_pos (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) (α : ℝ) :
    0 < l2NormSq μL (orientSoftVec E n α) :=
  lt_of_lt_of_le (orientOddPart_norm_sq_pos E n α).1 (orientOddPart_norm_sq_pos E n α).2

/-- **Direct `R2ZeroModeH2` One-Step Orientation Rayleigh Lower Bound:**
    Reuses `R2ZeroModeH2.oneStep_dirichlet_of_zeroModeH2` directly on `orientWitnessObs`. -/
theorem zeroModeH2_forces_orient_rayleigh_lb
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ)
    {τ a a₀ θ₀ : ℝ} (hτ : 0 < τ) (ha : 0 < a) (haa : a ≤ a₀)
    (hθ₀ : 0 ≤ θ₀) (hθ₁ : θ₀ ≤ 1)
    (hH2 : ZeroModeH2 E (zeroModeCoordFull L n α) τ a θ₀) :
    (1 - Real.sqrt θ₀) / (τ + a₀) * a ≤
      (l2NormSq μL (orientSoftVec E n α) -
        l2NormSq μL (transferOpNorm E (orientSoftVec E n α))) /
      l2NormSq μL (orientSoftVec E n α) := by
  have hdir := oneStep_dirichlet_of_zeroModeH2 E (zeroModeCoordFull L n α)
    hτ ha haa hθ₀ hθ₁ hH2 orientWitnessObs
  have hpos := orientSoftVec_norm_sq_pos E n α
  exact (le_div_iff₀ hpos).mpr hdir

/-- **Direct `R2ZeroModeH2` Slow-Orientation Refutation:**
    Reuses `R2ZeroModeH2.not_zeroModeH2_of_slow` directly on `orientWitnessObs`. -/
theorem not_zeroModeH2_of_slow_orient
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ)
    {τ a a₀ θ₀ : ℝ} (hτ : 0 < τ) (ha : 0 < a) (haa : a ≤ a₀)
    (hθ₀ : 0 ≤ θ₀) (hθ₁ : θ₀ ≤ 1)
    (hslow :
      (l2NormSq μL (orientSoftVec E n α) -
        l2NormSq μL (transferOpNorm E (orientSoftVec E n α))) /
      l2NormSq μL (orientSoftVec E n α) <
      (1 - Real.sqrt θ₀) / (τ + a₀) * a) :
    ¬ ZeroModeH2 E (zeroModeCoordFull L n α) τ a θ₀ := by
  have hpos := orientSoftVec_norm_sq_pos E n α
  exact not_zeroModeH2_of_slow E (zeroModeCoordFull L n α) hτ ha haa hθ₀ hθ₁ orientWitnessObs
    ((div_lt_iff₀ hpos).mp hslow)

end OrientationWitnessRayleigh

-- ============================================================================
-- Section 3: Pinned Cutoff-Trajectory Scaling (`L(a), β(a), n(a), α(a)` as `a → 0⁺`)
-- ============================================================================

section CutoffTrajectoryScaling

/-- Normalized one-step orientation Rayleigh quotient along a cutoff trajectory
    `a ↦ (L a, β a, E a, n a, α a)`. -/
def orientRayleigh
    (L : ℝ → ℕ) [∀ a, NeZero (L a)] (β : ℝ → ℝ)
    (E : ∀ a, PrincipalEigenpair (spatialTorus3D (L a)) (β a))
    (n : ℝ → ℕ) (α : ℝ → ℝ) (a : ℝ) : ℝ :=
  (l2NormSq (sliceHaar (spatialTorus3D (L a))) (orientSoftVec (E a) (n a) (α a)) -
    l2NormSq (sliceHaar (spatialTorus3D (L a)))
      (transferOpNorm (E a) (orientSoftVec (E a) (n a) (α a)))) /
  l2NormSq (sliceHaar (spatialTorus3D (L a))) (orientSoftVec (E a) (n a) (α a))

lemma orientRayleigh_nonneg
    (L : ℝ → ℕ) [∀ a, NeZero (L a)] (β : ℝ → ℝ)
    (E : ∀ a, PrincipalEigenpair (spatialTorus3D (L a)) (β a))
    (n : ℝ → ℕ) (α : ℝ → ℝ) (a : ℝ) :
    0 ≤ orientRayleigh L β E n α a :=
  div_nonneg (oneStep_dirichlet_nonneg (E a) (orientSoftVec (E a) (n a) (α a)))
    (orientSoftVec_norm_sq_pos (E a) (n a) (α a)).le

/-- **Little-`o(a)` Orientation Rayleigh Quotient Refutes `ZeroModeH2` Eventually as `a → 0⁺`:**
    for any fixed `τ > 0` and `θ₀ ∈ [0, 1)`, if `orientRayleigh L β E n α a / a → 0`
    as `a → 0⁺`, then `∀ᶠ a in 𝓝[>] 0, ¬ ZeroModeH2 (E a) (zeroModeCoordFull (L a) (n a) (α a)) τ a θ₀`. -/
theorem not_zeroModeH2_eventually_of_little_o_orient_rayleigh
    (L : ℝ → ℕ) [∀ a, NeZero (L a)] (β : ℝ → ℝ)
    (E : ∀ a, PrincipalEigenpair (spatialTorus3D (L a)) (β a))
    (n : ℝ → ℕ) (α : ℝ → ℝ)
    {τ θ₀ : ℝ} (hτ : 0 < τ) (hθ₀ : 0 ≤ θ₀) (hθ₁ : θ₀ < 1)
    (hlo : Tendsto (fun a => orientRayleigh L β E n α a / a) (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ a in 𝓝[>] 0,
      ¬ ZeroModeH2 (E a) (zeroModeCoordFull (L a) (n a) (α a)) τ a θ₀ := by
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, 0 < a₀ := ⟨1, one_pos⟩
  have hsqrt_lt : Real.sqrt θ₀ < 1 := by
    have h := Real.sqrt_lt_sqrt hθ₀ hθ₁
    rwa [Real.sqrt_one] at h
  have hc_pos : 0 < (1 - Real.sqrt θ₀) / (τ + a₀) := by
    have hnum : 0 < 1 - Real.sqrt θ₀ := sub_pos.mpr hsqrt_lt
    have hden : 0 < τ + a₀ := add_pos hτ ha₀
    exact div_pos hnum hden
  have ha_pos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  have ha_le : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ≤ a₀ := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ha₀)] with a ha
    exact le_of_lt ha
  have hratio_lt : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      orientRayleigh L β E n α a / a < (1 - Real.sqrt θ₀) / (τ + a₀) :=
    hlo.eventually (gt_mem_nhds hc_pos)
  filter_upwards [ha_pos, ha_le, hratio_lt] with a hap hale hlt
  have hslow : orientRayleigh L β E n α a < (1 - Real.sqrt θ₀) / (τ + a₀) * a :=
    (div_lt_iff₀ hap).mp hlt
  exact not_zeroModeH2_of_slow_orient (E a) (n a) (α a) hτ hap hale hθ₀ hθ₁.le hslow

/-- **`O(a / β(a))` Orientation Dirichlet Suppression + Cutoff-Uniform Non-Collapse Refutes
    `ZeroModeH2` Eventually as `a → 0⁺`:**
    Along any weak-coupling trajectory `β(a) → +∞`, if the unnormalized one-step orientation
    Dirichlet energy is eventually `≤ K * a / β(a)` and the orientation soft-vector squared norm
    stays bounded below by `v₀ > 0`, then eventually
    `¬ ZeroModeH2 (E a) (zeroModeCoordFull (L a) (n a) (α a)) τ a θ₀`. -/
theorem not_zeroModeH2_eventually_of_beta_suppressed_orient
    (L : ℝ → ℕ) [∀ a, NeZero (L a)] (β : ℝ → ℝ)
    (E : ∀ a, PrincipalEigenpair (spatialTorus3D (L a)) (β a))
    (n : ℝ → ℕ) (α : ℝ → ℝ)
    {τ θ₀ K v₀ : ℝ} (hτ : 0 < τ) (hθ₀ : 0 ≤ θ₀) (hθ₁ : θ₀ < 1)
    (_hK : 0 ≤ K) (hv₀ : 0 < v₀)
    (hβ : Tendsto β (𝓝[>] 0) atTop)
    (hDir : ∀ᶠ a in 𝓝[>] 0,
      l2NormSq (sliceHaar (spatialTorus3D (L a))) (orientSoftVec (E a) (n a) (α a)) -
        l2NormSq (sliceHaar (spatialTorus3D (L a)))
          (transferOpNorm (E a) (orientSoftVec (E a) (n a) (α a))) ≤
        K * a / β a)
    (hVar : ∀ᶠ a in 𝓝[>] 0,
      v₀ ≤ l2NormSq (sliceHaar (spatialTorus3D (L a))) (orientSoftVec (E a) (n a) (α a))) :
    ∀ᶠ a in 𝓝[>] 0,
      ¬ ZeroModeH2 (E a) (zeroModeCoordFull (L a) (n a) (α a)) τ a θ₀ := by
  refine not_zeroModeH2_eventually_of_little_o_orient_rayleigh L β E n α hτ hθ₀ hθ₁ ?_
  have hupper_tendsto : Tendsto (fun a => (K / v₀) / β a) (𝓝[>] 0) (𝓝 0) := by
    have hinv : Tendsto (fun a => (β a)⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hβ
    have hmul : Tendsto (fun a => (K / v₀) * (β a)⁻¹) (𝓝[>] 0) (𝓝 ((K / v₀) * 0)) :=
      hinv.const_mul (K / v₀)
    simpa [div_eq_mul_inv] using hmul
  refine squeeze_zero' ?_ ?_ hupper_tendsto
  · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    exact div_nonneg (orientRayleigh_nonneg L β E n α a) ha.le
  · filter_upwards [self_mem_nhdsWithin, hβ.eventually (eventually_gt_atTop (0 : ℝ)),
      hDir, hVar] with a (ha : 0 < a) (hβp : 0 < β a) hdir hvar
    unfold orientRayleigh
    set D := l2NormSq (sliceHaar (spatialTorus3D (L a))) (orientSoftVec (E a) (n a) (α a)) -
      l2NormSq (sliceHaar (spatialTorus3D (L a)))
        (transferOpNorm (E a) (orientSoftVec (E a) (n a) (α a)))
    set V := l2NormSq (sliceHaar (spatialTorus3D (L a))) (orientSoftVec (E a) (n a) (α a))
    have hD_nn : 0 ≤ D := oneStep_dirichlet_nonneg (E a) (orientSoftVec (E a) (n a) (α a))
    have hstep1 : D / V ≤ (K * a / β a) / v₀ := by
      calc D / V ≤ D / v₀ := div_le_div_of_nonneg_left hD_nn hv₀ hvar
        _ ≤ (K * a / β a) / v₀ := div_le_div_of_nonneg_right hdir hv₀.le
    have hstep2 : (D / V) / a ≤ ((K * a / β a) / v₀) / a :=
      div_le_div_of_nonneg_right hstep1 ha.le
    have hsimp : ((K * a / β a) / v₀) / a = (K / v₀) / β a := by
      have ha_ne : a ≠ 0 := ha.ne'
      have hv_ne : v₀ ≠ 0 := hv₀.ne'
      have hβ_ne : β a ≠ 0 := hβp.ne'
      field_simp
    rwa [hsimp] at hstep2

end CutoffTrajectoryScaling

end

-- ============================================================================
-- Axiom Audit
-- ============================================================================

#print axioms interSliceKinetic_refl1Cfg
#print axioms spatialWilsonAction_refl1Cfg
#print axioms wilsonTransferKernel_refl1Cfg
#print axioms transferOp_commutes_refl1
#print axioms psi0_refl1_invariant
#print axioms transferOpNorm_commutes_refl1
#print axioms measurePreserving_refl1_groundState
#print axioms l2Inner_refl1EvenPart_refl1OddPart
#print axioms l2NormSq_refl1_split
#print axioms transferOpNorm_refl1EvenPart
#print axioms transferOpNorm_refl1OddPart
#print axioms l2NormSq_transferOpNorm_refl1_split
#print axioms oneStep_dirichlet_refl1_split
#print axioms refl1OddPart_mem_hardSpaceZ
#print axioms orientWitnessObs_orientPlus
#print axioms orientWitnessObs_orientMinus
#print axioms orientOddPart_norm_sq_pos
#print axioms orientSoftVec_norm_sq_pos
#print axioms zeroModeH2_forces_orient_rayleigh_lb
#print axioms not_zeroModeH2_of_slow_orient
#print axioms not_zeroModeH2_eventually_of_little_o_orient_rayleigh
#print axioms not_zeroModeH2_eventually_of_beta_suppressed_orient

end MathIR.YM.R2ZeroModeH2OrientRayleighBridge
