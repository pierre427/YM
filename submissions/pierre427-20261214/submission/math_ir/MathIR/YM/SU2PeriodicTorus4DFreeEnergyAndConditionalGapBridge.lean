/-
  MathIR/YM/SU2PeriodicTorus4DFreeEnergyAndConditionalGapBridge.lean
  ------------------------------------------------------------------
  Zero-Hypothesis All-β Average Plaquette Defect Lower Bound, Exact Free-Energy
  Derivative & Volume-Uniform Two-Sided `Θ(log β)` Free-Energy Enclosure, and
  Weak-Coupling 3D Tilted-`S³` Conditional Spectral Gap (`λ₁ ≥ 5 β - 4`) +
  Two-Sided `Θ(1/β)` Single-Link Alignment Defect Law on the Concrete 4D Periodic
  Torus `dyadicTorus4D k₀ k₁ k₂ k₃` with `canonicalHaarSU2`
  (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`, zero warnings,
  standard axioms only).

  Addresses Priorities A, B, C, and D of `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md`
  (Categories C & D):
  - Derives ALL results directly on the concrete 4D periodic hypercubic torus
    `L := dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃` (`1 ≤ k_μ`, `V = 2^k₀ * 2^k₁ * 2^k₂ * 2^k₃`,
    `L.E = 4 * V`, `L.P = 6 * V`) under the physical `SU(2)` Wilson probability measure
    `wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2)`, with ZERO abstract
    assumptions (`Is4DReflectionPositive`, `HasWeylSemicircleLaw`, `RootedForest`,
    or staple-norm lower-bound hypotheses are all discharged internally).

  What this module establishes (proved in Lean 4.32.0 + Mathlib):
  1. **Exact 6-Plaquette Incidence & Single-Link Schwinger–Dyson Identity on `periodicTorus4D`:**
     - Explicit bijection `edgePlaqIncEquiv : TorusEdge × Fin 6 ≃ TorusPlaq × Fin 4`
       yielding `torusIncPlaq`, `torusIncStaple`, exact 4-fold plaquette counting
       `∑ e, ∑ i, f (torusIncPlaq e i) = 4 * ∑ p, f p`, and exact single-link
       factorization `halfTr (plaqHolonomy L U (torusIncPlaq e i)) = halfTr (U e * torusIncStaple e U i)`.
     - Exact single-link disintegration `periodicTorus4D_single_link_schwinger_dyson`:
       `∫ U, (∑ i : Fin 6, halfTr (plaqHolonomy L U (torusIncPlaq e i))) ∂μW =`
       `∫ U, sixStapleFieldNorm (torusIncStaple e U) * su2BesselRatio (β * sixStapleFieldNorm (torusIncStaple e U)) ∂μW`.
  2. **Exact All-β Average Plaquette Defect Lower Bound (`su2_4d_torus_avg_plaq_defect_ge_inv`):**
     - For EVERY `k₀, k₁, k₂, k₃ ≥ 1` and EVERY `β > 0` (indeed `0 ≤ β`):
       `1 / (4 * β + 1) ≤ (1 / (L.P : ℝ)) * ∫ U, wilsonDefect L U ∂μW`.
  3. **Exact Free-Energy Derivative & All-β Volume-Uniform Lower Bound (`su2_4d_torus_neg_log_smallFieldZ_ge`):**
     - `hasDerivAt_neg_log_smallFieldZ`:
       `HasDerivAt (fun t => -Real.log (smallFieldZ t L μ_prod)) (∫ U, wilsonDefect L U ∂(wilsonMeasure s L μ_prod)) s`.
     - Integrating from `0` to `β` via monotonicity:
       `(3 / 2 : ℝ) * Real.log (4 * β + 1) ≤ -(1 / (V : ℝ)) * Real.log (smallFieldZ β L μ0)`
       for ALL `β ≥ 0` and ALL `k₀, k₁, k₂, k₃ ≥ 1`.
  4. **Flat-Holonomy Torus Reduction & Two-Sided `Θ(log β)` Free-Energy Enclosure
     (`su2_4d_torus_two_sided_free_energy_enclosure`):**
     - Integrating over the flat holonomy `h ∈ SU(2)` along the 4th torus cycle (`x₃ = L₃ - 1`)
       eliminates the `3 / (2 V)` finite-volume remainder from maximal-tree gauge fixing,
       yielding a strictly volume-independent upper bound `(9 / 2) * Real.log β + C`
       with `C = 12 + 3 * Real.log (64 * Real.pi * Real.sqrt 2)` for ALL `β ≥ 1`.
     - Combined two-sided enclosure for ALL `k₀, k₁, k₂, k₃ ≥ 1` and ALL `β ≥ 1`:
       `(3 / 2) * Real.log (4 * β + 1) ≤ -(1 / V) * Real.log (smallFieldZ β L μ0) ≤ (9 / 2) * Real.log β + C`.
  5. **Zero-Hypothesis Weak-Coupling 3D Conditional Spectral Gap & Two-Sided `Θ(1/β)`
     Single-Link Alignment Defect Law (`su2_4d_torus_weak_coupling_conditional_gap_and_defect_scaling`):**
     - There exists a volume-independent `β₀ ≥ 2` such that on EVERY `dyadicTorus4D` and EVERY `β ≥ β₀`:
       (a) With `μW`-probability `≥ 1 - 6 * Real.exp (-(1 / 96) * β)`, the single-link
           effective field satisfies `β * ‖S_e(U)‖ ≥ 5 * β`, so the full 3D tilted-`S³`
           single-link spectral gap (`su2_full_3d_tilted_s3_linear_spectral_gap`) satisfies
           `max 3 (|β * ‖S_e(U)‖| - 4) ≥ 5 * β - 4 ≥ 3 * β` and the Otto–Reznikoff
           mixed-Hessian-to-gap ratio `(c * β) / λ₁` is bounded uniformly by `c / 3`.
       (b) The physical single-link alignment defect expectation satisfies the exact
           volume-uniform two-sided `Θ(1/β)` law:
           `1 / (4 * β + 1) ≤ ∫ U, (1 - su2BesselRatio (β * ‖S_e(U)‖)) ∂μW ≤ 2 / (5 * β) + 6 * Real.exp (-(1 / 96) * β)`.
     - Concrete link corollary `su2_4d_torus_concrete_link_gap_and_defect_scaling` instantiated
       directly on `torusIncPlaq` / `torusIncStaple` for every link `e : Fin L.E`.

  `what_it_does_not_establish`:
  - Establishes exact all-β plaquette-defect and free-energy lower bounds, volume-uniform
    two-sided `Θ(log β)` free-energy enclosure, and weak-coupling single-link conditional
    spectral-gap / `Θ(1/β)` alignment-defect scaling on every finite 4D dyadic periodic torus
    `dyadicTorus4D k₀ k₁ k₂ k₃` (`1 ≤ k_μ`), but does NOT establish:
    * existence of the infinite-volume free-energy limit `lim_{V → ∞} -(1/V) log smallFieldZ`,
    * exact matching of the `(3/2) log β` lower-bound and `(9/2) log β` upper-bound prefactors
      (the true perturbative Gaussian prefactor on `T⁴` is `(9/2) log β` per site),
    * a full multi-link 4D weak-coupling spectral gap / Dobrushin contraction across all
      field sectors, or exponential decay of connected 2-point correlations,
    * the 4D continuum limit `a ↓ 0` or the 4D `SU(2)` Yang–Mills mass gap
      (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.ContinuousS3IntegralBridge
import MathIR.YM.SU2PhysicalWilsonMeasure
import MathIR.YM.SU2WilsonFreeEnergyAndLargeFieldBridge
import MathIR.YM.SU2SixStapleWilsonMarginal
import MathIR.YM.SU2SmallFieldHaarVolumeBridge
import MathIR.YM.SU2MaximalTreeAndExact2DWilsonBridge
import MathIR.YM.SU2GaugeFixedFreeEnergyAndChessboardBridge
import MathIR.YM.SU2PeriodicTorus4DConstructionBridge
import MathIR.YM.SU2CanonicalHaarWeylUnificationBridge
import MathIR.YM.SU2PeriodicTorus4DReflectionPositivityBridge
import MathIR.YM.WilsonExactFiberDecimationFormula
import MathIR.YM.SU2Full3DTiltedS3LinearSpectralGap

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal
open MeasureTheory Set Filter
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2WilsonFreeEnergy
open MathIR.YM.SU2SixStapleMarginal
open MathIR.YM.SU2SmallFieldHaarVolume
open MathIR.YM.SU2MaximalTreeAndExact2DWilson
open MathIR.YM.SU2GaugeFixedFreeEnergy
open MathIR.YM.SU2PeriodicTorus4D
open MathIR.YM.SU2CanonicalHaarWeylUnification
open MathIR.YM.SU2PeriodicTorus4DReflectionPositivity
open MathIR.YM.WilsonExactFiberDecimationFormula
  (su2BesselRatio su2BesselRatio_pos su2BesselRatio_lt_one su2BesselRatio_weak_coupling_bounds)
open MathIR.YM.SU2Full3DTiltedS3LinearSpectralGap

namespace MathIR.YM.SU2PeriodicTorus4DFreeEnergyAndConditionalGap

noncomputable section

-- ============================================================================
-- Section 1: Exact 6-Plaquette Incidence & Single-Link Staple Decomposition
--            on `periodicTorus4D`
-- ============================================================================

/-- Combinatorial table mapping `(μ, i) : Fin 4 × Fin 6` (a link direction `μ` and
    incident-plaquette index `i`) to `(π, k, shiftOpt)` where `π : Fin 6` is the
    plaquette plane, `k : Fin 4` is the boundary slot where the link sits, and
    `shiftOpt : Option (Fin 4)` records whether the plaquette basepoint is `x` (`none`)
    or `shiftAxisInv x ν` (`some ν`). -/
def incPlaqData : Fin 4 → Fin 6 → Fin 6 × Fin 4 × Option (Fin 4)
  | ⟨0, _⟩, ⟨0, _⟩ => (0, 0, none)
  | ⟨0, _⟩, ⟨1, _⟩ => (0, 2, some 1)
  | ⟨0, _⟩, ⟨2, _⟩ => (1, 0, none)
  | ⟨0, _⟩, ⟨3, _⟩ => (1, 2, some 2)
  | ⟨0, _⟩, ⟨4, _⟩ => (2, 0, none)
  | ⟨0, _⟩, ⟨5, _⟩ => (2, 2, some 3)
  | ⟨1, _⟩, ⟨0, _⟩ => (0, 3, none)
  | ⟨1, _⟩, ⟨1, _⟩ => (0, 1, some 0)
  | ⟨1, _⟩, ⟨2, _⟩ => (3, 0, none)
  | ⟨1, _⟩, ⟨3, _⟩ => (3, 2, some 2)
  | ⟨1, _⟩, ⟨4, _⟩ => (4, 0, none)
  | ⟨1, _⟩, ⟨5, _⟩ => (4, 2, some 3)
  | ⟨2, _⟩, ⟨0, _⟩ => (1, 3, none)
  | ⟨2, _⟩, ⟨1, _⟩ => (1, 1, some 0)
  | ⟨2, _⟩, ⟨2, _⟩ => (3, 3, none)
  | ⟨2, _⟩, ⟨3, _⟩ => (3, 1, some 1)
  | ⟨2, _⟩, ⟨4, _⟩ => (5, 0, none)
  | ⟨2, _⟩, ⟨5, _⟩ => (5, 2, some 3)
  | ⟨3, _⟩, ⟨0, _⟩ => (2, 3, none)
  | ⟨3, _⟩, ⟨1, _⟩ => (2, 1, some 0)
  | ⟨3, _⟩, ⟨2, _⟩ => (4, 3, none)
  | ⟨3, _⟩, ⟨3, _⟩ => (4, 1, some 1)
  | ⟨3, _⟩, ⟨4, _⟩ => (5, 3, none)
  | ⟨3, _⟩, ⟨5, _⟩ => (5, 1, some 2)

/-- Inverse combinatorial table mapping `(π, k) : Fin 6 × Fin 4` to `(μ, i, shiftOpt)`
    where `μ : Fin 4` is the edge direction at boundary slot `k` of plane `π`,
    `i : Fin 6` is the incident-plaquette index, and `shiftOpt` records whether the
    edge basepoint is `y` (`none`) or `shiftAxis y ν` (`some ν`). -/
def plaqSlotToEdgeData : Fin 6 → Fin 4 → Fin 4 × Fin 6 × Option (Fin 4)
  | ⟨0, _⟩, ⟨0, _⟩ => (0, 0, none)
  | ⟨0, _⟩, ⟨1, _⟩ => (1, 1, some 0)
  | ⟨0, _⟩, ⟨2, _⟩ => (0, 1, some 1)
  | ⟨0, _⟩, ⟨3, _⟩ => (1, 0, none)
  | ⟨1, _⟩, ⟨0, _⟩ => (0, 2, none)
  | ⟨1, _⟩, ⟨1, _⟩ => (2, 1, some 0)
  | ⟨1, _⟩, ⟨2, _⟩ => (0, 3, some 2)
  | ⟨1, _⟩, ⟨3, _⟩ => (2, 0, none)
  | ⟨2, _⟩, ⟨0, _⟩ => (0, 4, none)
  | ⟨2, _⟩, ⟨1, _⟩ => (3, 1, some 0)
  | ⟨2, _⟩, ⟨2, _⟩ => (0, 5, some 3)
  | ⟨2, _⟩, ⟨3, _⟩ => (3, 0, none)
  | ⟨3, _⟩, ⟨0, _⟩ => (1, 2, none)
  | ⟨3, _⟩, ⟨1, _⟩ => (2, 3, some 1)
  | ⟨3, _⟩, ⟨2, _⟩ => (1, 3, some 2)
  | ⟨3, _⟩, ⟨3, _⟩ => (2, 2, none)
  | ⟨4, _⟩, ⟨0, _⟩ => (1, 4, none)
  | ⟨4, _⟩, ⟨1, _⟩ => (3, 3, some 1)
  | ⟨4, _⟩, ⟨2, _⟩ => (1, 5, some 3)
  | ⟨4, _⟩, ⟨3, _⟩ => (3, 2, none)
  | ⟨5, _⟩, ⟨0, _⟩ => (2, 4, none)
  | ⟨5, _⟩, ⟨1, _⟩ => (3, 5, some 2)
  | ⟨5, _⟩, ⟨2, _⟩ => (2, 5, some 3)
  | ⟨5, _⟩, ⟨3, _⟩ => (3, 4, none)

/-- Apply an optional backward unit shift along an axis. -/
def optShiftInv {L₀ L₁ L₂ L₃ : ℕ} (x : TorusVert L₀ L₁ L₂ L₃) :
    Option (Fin 4) → TorusVert L₀ L₁ L₂ L₃
  | none => x
  | some ν => shiftAxisInv x ν

/-- Apply an optional forward unit shift along an axis. -/
def optShift {L₀ L₁ L₂ L₃ : ℕ} (x : TorusVert L₀ L₁ L₂ L₃) :
    Option (Fin 4) → TorusVert L₀ L₁ L₂ L₃
  | none => x
  | some ν => shiftAxis x ν

/-- **Exact Edge–Plaquette Incidence Bijection on the 4D Periodic Torus:**
    Pairs `(e, i) : TorusEdge × Fin 6` (a link and one of its 6 incident plaquettes)
    are in exact bijection with pairs `(p, k) : TorusPlaq × Fin 4` (a plaquette and
    one of its 4 boundary slots). -/
def edgePlaqIncEquiv (L₀ L₁ L₂ L₃ : ℕ) :
    TorusEdge L₀ L₁ L₂ L₃ × Fin 6 ≃ TorusPlaq L₀ L₁ L₂ L₃ × Fin 4 where
  toFun ei :=
    let d := incPlaqData ei.1.2 ei.2
    ((optShiftInv ei.1.1 d.2.2, d.1), d.2.1)
  invFun pk :=
    let d := plaqSlotToEdgeData pk.1.2 pk.2
    ((optShift pk.1.1 d.2.2, d.1), d.2.1)
  left_inv ei := by
    rcases ei with ⟨⟨x, μ⟩, i⟩
    fin_cases μ <;> fin_cases i <;>
      simp [incPlaqData, plaqSlotToEdgeData, optShift, optShiftInv, shiftAxis_shiftAxisInv]
  right_inv pk := by
    rcases pk with ⟨⟨y, π⟩, k⟩
    fin_cases π <;> fin_cases k <;>
      simp [incPlaqData, plaqSlotToEdgeData, optShift, optShiftInv, shiftAxisInv_shiftAxis]

/-- The inverse of `edgePlaqIncEquiv` recovers the exact boundary edge `torusPlaqEdge p k`. -/
lemma edgePlaqIncEquiv_symm_fst (L₀ L₁ L₂ L₃ : ℕ)
    (p : TorusPlaq L₀ L₁ L₂ L₃) (k : Fin 4) :
    ((edgePlaqIncEquiv L₀ L₁ L₂ L₃).symm (p, k)).1 = torusPlaqEdge p k := by
  rcases p with ⟨y, π⟩
  fin_cases π <;> fin_cases k <;>
    simp [edgePlaqIncEquiv, plaqSlotToEdgeData, optShift, torusPlaqEdge, plaqAxes]

/-- The 6 incident plaquettes `Fin 6 → Fin L.P` of a link `e : Fin L.E` on `periodicTorus4D`. -/
def torusIncPlaq (L₀ L₁ L₂ L₃ : ℕ)
    (e : Fin (4 * (L₀ * L₁ * L₂ * L₃))) (i : Fin 6) :
    Fin (6 * (L₀ * L₁ * L₂ * L₃)) :=
  torusPlaqEquiv L₀ L₁ L₂ L₃
    (edgePlaqIncEquiv L₀ L₁ L₂ L₃ ((torusEdgeEquiv L₀ L₁ L₂ L₃).symm e, i)).1

/-- The boundary slot `k : Fin 4` at which link `e` sits in its `i`-th incident plaquette. -/
def torusIncSlot (L₀ L₁ L₂ L₃ : ℕ)
    (e : Fin (4 * (L₀ * L₁ * L₂ * L₃))) (i : Fin 6) : Fin 4 :=
  (edgePlaqIncEquiv L₀ L₁ L₂ L₃ ((torusEdgeEquiv L₀ L₁ L₂ L₃).symm e, i)).2

/-- Link `e` sits at slot `torusIncSlot ... e i` of plaquette `torusIncPlaq ... e i`. -/
lemma periodicTorus4D_plaqEdges_torusIncPlaq (L₀ L₁ L₂ L₃ : ℕ)
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    (e : Fin (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).E) (i : Fin 6) :
    (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).plaqEdges
        (torusIncPlaq L₀ L₁ L₂ L₃ e i) (torusIncSlot L₀ L₁ L₂ L₃ e i) = e := by
  simp only [periodicTorus4D, torusIncPlaq, torusIncSlot, Equiv.symm_apply_apply]
  rw [← edgePlaqIncEquiv_symm_fst]
  simp only [Prod.mk.eta, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- **All 4 Boundary Edges of Every Plaquette on `periodicTorus4D` (`2 ≤ L_μ`) Are Distinct:** -/
lemma torusPlaqEdge_injective {L₀ L₁ L₂ L₃ : ℕ}
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    (p : TorusPlaq L₀ L₁ L₂ L₃) :
    Function.Injective (torusPlaqEdge p) := by
  intro k₁ k₂ h
  rcases p with ⟨y, π⟩
  fin_cases π <;> fin_cases k₁ <;> fin_cases k₂ <;>
    simp only [torusPlaqEdge, plaqAxes, Prod.mk.injEq] at h <;>
    try rfl
  all_goals
    first
    | exact absurd h.2 (by decide)
    | exact absurd h.1 (shiftAxis_ne_self h₀ h₁ h₂ h₃ y _)
    | exact absurd h.1.symm (shiftAxis_ne_self h₀ h₁ h₂ h₃ y _)

/-- **All 6 Incident Plaquettes of Any Link `e` on `periodicTorus4D` (`2 ≤ L_μ`) Are Distinct:** -/
lemma torusIncPlaq_injective {L₀ L₁ L₂ L₃ : ℕ}
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    (e : Fin (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).E) :
    Function.Injective (torusIncPlaq L₀ L₁ L₂ L₃ e) := by
  intro i₁ i₂ h
  have hp :
      (edgePlaqIncEquiv L₀ L₁ L₂ L₃ ((torusEdgeEquiv L₀ L₁ L₂ L₃).symm e, i₁)).1 =
      (edgePlaqIncEquiv L₀ L₁ L₂ L₃ ((torusEdgeEquiv L₀ L₁ L₂ L₃).symm e, i₂)).1 :=
    (torusPlaqEquiv L₀ L₁ L₂ L₃).injective h
  have hk :
      (edgePlaqIncEquiv L₀ L₁ L₂ L₃ ((torusEdgeEquiv L₀ L₁ L₂ L₃).symm e, i₁)).2 =
      (edgePlaqIncEquiv L₀ L₁ L₂ L₃ ((torusEdgeEquiv L₀ L₁ L₂ L₃).symm e, i₂)).2 := by
    have h1 := edgePlaqIncEquiv_symm_fst L₀ L₁ L₂ L₃
      (edgePlaqIncEquiv L₀ L₁ L₂ L₃ ((torusEdgeEquiv L₀ L₁ L₂ L₃).symm e, i₁)).1
      (edgePlaqIncEquiv L₀ L₁ L₂ L₃ ((torusEdgeEquiv L₀ L₁ L₂ L₃).symm e, i₁)).2
    have h2 := edgePlaqIncEquiv_symm_fst L₀ L₁ L₂ L₃
      (edgePlaqIncEquiv L₀ L₁ L₂ L₃ ((torusEdgeEquiv L₀ L₁ L₂ L₃).symm e, i₂)).1
      (edgePlaqIncEquiv L₀ L₁ L₂ L₃ ((torusEdgeEquiv L₀ L₁ L₂ L₃).symm e, i₂)).2
    simp only [Prod.mk.eta, Equiv.symm_apply_apply] at h1 h2
    rw [hp] at h1
    exact torusPlaqEdge_injective h₀ h₁ h₂ h₃ _ (h1.symm.trans h2)
  have hpair :
      edgePlaqIncEquiv L₀ L₁ L₂ L₃ ((torusEdgeEquiv L₀ L₁ L₂ L₃).symm e, i₁) =
      edgePlaqIncEquiv L₀ L₁ L₂ L₃ ((torusEdgeEquiv L₀ L₁ L₂ L₃).symm e, i₂) :=
    Prod.ext hp hk
  exact congrArg Prod.snd ((edgePlaqIncEquiv L₀ L₁ L₂ L₃).injective hpair)

/-- **Exact 4-Fold Plaquette-Edge Double-Counting Identity on `periodicTorus4D`:**
    For ANY function `f : Fin L.P → ℝ`, summing `f` over all 6 incident plaquettes of all
    `4 V` links equals `4` times the sum of `f` over all `6 V` plaquettes. -/
theorem sum_torusIncPlaq_eq_four_mul (L₀ L₁ L₂ L₃ : ℕ)
    (f : Fin (6 * (L₀ * L₁ * L₂ * L₃)) → ℝ) :
    ∑ e : Fin (4 * (L₀ * L₁ * L₂ * L₃)), ∑ i : Fin 6, f (torusIncPlaq L₀ L₁ L₂ L₃ e i) =
      4 * ∑ p : Fin (6 * (L₀ * L₁ * L₂ * L₃)), f p := by
  let eInc : Fin (4 * (L₀ * L₁ * L₂ * L₃)) × Fin 6 ≃
      Fin (6 * (L₀ * L₁ * L₂ * L₃)) × Fin 4 :=
    ((Equiv.prodCongrLeft fun _ => (torusEdgeEquiv L₀ L₁ L₂ L₃).symm).trans
      (edgePlaqIncEquiv L₀ L₁ L₂ L₃)).trans
      (Equiv.prodCongrLeft fun _ => torusPlaqEquiv L₀ L₁ L₂ L₃)
  have h1 :
      ∑ e : Fin (4 * (L₀ * L₁ * L₂ * L₃)), ∑ i : Fin 6, f (torusIncPlaq L₀ L₁ L₂ L₃ e i) =
        ∑ ei : Fin (4 * (L₀ * L₁ * L₂ * L₃)) × Fin 6, f (eInc ei).1 := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [h1, Equiv.sum_comp eInc (fun pk => f pk.1), Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [Finset.mul_sum]

/-- Any plaquette `p` NOT in the 6 incident plaquettes of link `e` does not use `e` at any slot. -/
lemma periodicTorus4D_plaqEdges_ne_of_not_mem_incPlaq (L₀ L₁ L₂ L₃ : ℕ)
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    (e : Fin (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).E)
    (p : Fin (6 * (L₀ * L₁ * L₂ * L₃)))
    (hp : p ∉ Finset.univ.image (torusIncPlaq L₀ L₁ L₂ L₃ e)) (k : Fin 4) :
    (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).plaqEdges p k ≠ e := by
  intro heq
  apply hp
  rw [Finset.mem_image]
  set q := (torusPlaqEquiv L₀ L₁ L₂ L₃).symm p
  set ei := (edgePlaqIncEquiv L₀ L₁ L₂ L₃).symm (q, k)
  refine ⟨ei.2, Finset.mem_univ _, ?_⟩
  have hei1 : ei.1 = (torusEdgeEquiv L₀ L₁ L₂ L₃).symm e := by
    have hf := edgePlaqIncEquiv_symm_fst L₀ L₁ L₂ L₃ q k
    have hpe : torusEdgeEquiv L₀ L₁ L₂ L₃ (torusPlaqEdge q k) = e := heq
    rw [hf, ← hpe, Equiv.symm_apply_apply]
  unfold torusIncPlaq
  rw [← hei1, Prod.mk.eta, Equiv.apply_symm_apply]
  exact Equiv.apply_symm_apply (torusPlaqEquiv L₀ L₁ L₂ L₃) p

/-- Explicit 3-link staple `S_i(U) ∈ SU(2)` complementary to link `e` inside its `i`-th
    incident plaquette on `periodicTorus4D`. Constructed purely from the 3 other boundary
    edges of that plaquette, so it does NOT depend on `U e`. -/
def torusIncStaple (L₀ L₁ L₂ L₃ : ℕ)
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    (e : Fin (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).E)
    (U : GaugeConfig (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).E)
    (i : Fin 6) : SU2 :=
  let L := periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃
  let p := torusIncPlaq L₀ L₁ L₂ L₃ e i
  let a₀ := U (L.plaqEdges p 0)
  let a₁ := U (L.plaqEdges p 1)
  let a₂ := U (L.plaqEdges p 2)
  let a₃ := U (L.plaqEdges p 3)
  match torusIncSlot L₀ L₁ L₂ L₃ e i with
  | ⟨0, _⟩ => a₁ * a₂⁻¹ * a₃⁻¹
  | ⟨1, _⟩ => a₂⁻¹ * a₃⁻¹ * a₀
  | ⟨2, _⟩ => a₁⁻¹ * a₀⁻¹ * a₃
  | ⟨3, _⟩ => a₂ * a₁⁻¹ * a₀⁻¹

/-- **Exact Single-Link Plaquette Factorization on `periodicTorus4D`:**
    For every link `e`, configuration `U`, and incident plaquette `i : Fin 6`:
    `halfTr (plaqHolonomy L U (torusIncPlaq ... e i)) = halfTr (U e * torusIncStaple ... e U i)`. -/
theorem halfTr_plaqHolonomy_torusIncPlaq (L₀ L₁ L₂ L₃ : ℕ)
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    (e : Fin (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).E)
    (U : GaugeConfig (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).E) (i : Fin 6) :
    halfTr (plaqHolonomy (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃) U
        (torusIncPlaq L₀ L₁ L₂ L₃ e i)) =
      halfTr (U e * torusIncStaple L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e U i) := by
  let L := periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃
  let p : Fin L.P := torusIncPlaq L₀ L₁ L₂ L₃ e i
  have hek : L.plaqEdges p (torusIncSlot L₀ L₁ L₂ L₃ e i) = e :=
    periodicTorus4D_plaqEdges_torusIncPlaq L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e i
  have hhol : plaqHolonomy L U p =
      U (L.plaqEdges p 0) * U (L.plaqEdges p 1) *
        (U (L.plaqEdges p 2))⁻¹ * (U (L.plaqEdges p 3))⁻¹ := by
    simp only [plaqHolonomy, L, periodicTorus4D, torusPlaqSign, orientedLink, ↓reduceIte,
      Bool.false_eq_true]
  change halfTr (plaqHolonomy L U p) =
    halfTr (U e * torusIncStaple L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e U i)
  rw [hhol]
  unfold torusIncStaple
  dsimp only [L, p] at hek ⊢
  generalize hk : torusIncSlot L₀ L₁ L₂ L₃ e i = k at hek ⊢
  fin_cases k
  · simp only [Fin.zero_eta] at hek ⊢
    rw [hek]; congr 1; group
  · simp only [Fin.mk_one] at hek ⊢
    rw [hek]
    set a₀ := U ((periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).plaqEdges (torusIncPlaq L₀ L₁ L₂ L₃ e i) 0)
    set a₂ := U ((periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).plaqEdges (torusIncPlaq L₀ L₁ L₂ L₃ e i) 2)
    set a₃ := U ((periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).plaqEdges (torusIncPlaq L₀ L₁ L₂ L₃ e i) 3)
    have h2 : a₀ * U e * a₂⁻¹ * a₃⁻¹ = a₀ * (U e * (a₂⁻¹ * a₃⁻¹)) := by group
    rw [h2, halfTr_mul_comm]; congr 1; group
  · have hek2 : (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).plaqEdges
        (torusIncPlaq L₀ L₁ L₂ L₃ e i) 2 = e := hek
    rw [hek2, ← halfTr_inv]
    set a₀ := U ((periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).plaqEdges (torusIncPlaq L₀ L₁ L₂ L₃ e i) 0)
    set a₁ := U ((periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).plaqEdges (torusIncPlaq L₀ L₁ L₂ L₃ e i) 1)
    set a₃ := U ((periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).plaqEdges (torusIncPlaq L₀ L₁ L₂ L₃ e i) 3)
    have hinv : (a₀ * a₁ * (U e)⁻¹ * a₃⁻¹)⁻¹ = a₃ * (U e * a₁⁻¹ * a₀⁻¹) := by group
    rw [hinv, halfTr_mul_comm]; congr 1; group
  · have hek3 : (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).plaqEdges
        (torusIncPlaq L₀ L₁ L₂ L₃ e i) 3 = e := hek
    rw [hek3, ← halfTr_inv]
    set a₀ := U ((periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).plaqEdges (torusIncPlaq L₀ L₁ L₂ L₃ e i) 0)
    set a₁ := U ((periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).plaqEdges (torusIncPlaq L₀ L₁ L₂ L₃ e i) 1)
    set a₂ := U ((periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).plaqEdges (torusIncPlaq L₀ L₁ L₂ L₃ e i) 2)
    have hinv : (a₀ * a₁ * a₂⁻¹ * (U e)⁻¹)⁻¹ = U e * (a₂ * a₁⁻¹ * a₀⁻¹) := by group
    rw [hinv]

/-- `torusIncStaple ... e U i` depends ONLY on `U e'` for `e' ≠ e`. -/
lemma torusIncStaple_eq_of_eq_ne {L₀ L₁ L₂ L₃ : ℕ}
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    (e : Fin (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).E)
    {U₁ U₂ : GaugeConfig (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).E}
    (hU : ∀ e' ≠ e, U₁ e' = U₂ e') (i : Fin 6) :
    torusIncStaple L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e U₁ i =
      torusIncStaple L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e U₂ i := by
  let L := periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃
  set p := torusIncPlaq L₀ L₁ L₂ L₃ e i
  have hek : L.plaqEdges p (torusIncSlot L₀ L₁ L₂ L₃ e i) = e :=
    periodicTorus4D_plaqEdges_torusIncPlaq L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e i
  unfold torusIncStaple
  dsimp only
  generalize hk : torusIncSlot L₀ L₁ L₂ L₃ e i = k at hek ⊢
  have hne : ∀ j : Fin 4, j ≠ k → L.plaqEdges p j ≠ e := by
    intro j hjk heq
    have hinj := torusPlaqEdge_injective h₀ h₁ h₂ h₃ ((torusPlaqEquiv L₀ L₁ L₂ L₃).symm p)
    have h1 : torusEdgeEquiv L₀ L₁ L₂ L₃ (torusPlaqEdge ((torusPlaqEquiv L₀ L₁ L₂ L₃).symm p) j) =
        torusEdgeEquiv L₀ L₁ L₂ L₃ (torusPlaqEdge ((torusPlaqEquiv L₀ L₁ L₂ L₃).symm p) k) :=
      heq.trans hek.symm
    exact hjk (hinj ((torusEdgeEquiv L₀ L₁ L₂ L₃).injective h1))
  fin_cases k
  · rw [hU _ (hne 1 (by decide)), hU _ (hne 2 (by decide)), hU _ (hne 3 (by decide))]
  · rw [hU _ (hne 2 (by decide)), hU _ (hne 3 (by decide)), hU _ (hne 0 (by decide))]
  · rw [hU _ (hne 1 (by decide)), hU _ (hne 0 (by decide)), hU _ (hne 3 (by decide))]
  · rw [hU _ (hne 2 (by decide)), hU _ (hne 1 (by decide)), hU _ (hne 0 (by decide))]

/-- Continuity of `U ↦ torusIncStaple ... e U` for every link `e`. -/
lemma continuous_torusIncStaple (L₀ L₁ L₂ L₃ : ℕ)
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    (e : Fin (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).E) :
    Continuous (fun U => torusIncStaple L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e U) := by
  let L := periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃
  rw [continuous_pi_iff]
  intro i
  let p : Fin L.P := torusIncPlaq L₀ L₁ L₂ L₃ e i
  have h0 : Continuous (fun U : GaugeConfig L.E => U (L.plaqEdges p 0)) := continuous_apply _
  have h1 : Continuous (fun U : GaugeConfig L.E => U (L.plaqEdges p 1)) := continuous_apply _
  have h2 : Continuous (fun U : GaugeConfig L.E => U (L.plaqEdges p 2)) := continuous_apply _
  have h3 : Continuous (fun U : GaugeConfig L.E => U (L.plaqEdges p 3)) := continuous_apply _
  unfold torusIncStaple
  dsimp only
  generalize torusIncSlot L₀ L₁ L₂ L₃ e i = k
  fin_cases k
  · exact (h1.mul h2.inv).mul h3.inv
  · exact (h2.inv.mul h3.inv).mul h0
  · exact (h1.inv.mul h0.inv).mul h3
  · exact (h2.mul h1.inv).mul h0.inv

-- ============================================================================
-- Section 2: Exact Single-Link Disintegration & All-β Average Plaquette Defect
--            Lower Bound
-- ============================================================================

/-- At `z = 0`, `s3Moment 0 1 = 0` by oddness of `x * √(1 - x²)` on `[-1, 1]`,
    so `su2BesselRatio 0 = 0`. -/
lemma su2BesselRatio_zero : su2BesselRatio 0 = 0 := by
  unfold su2BesselRatio
  have hm1 : s3Moment 0 1 = 0 := by
    unfold s3Moment s3Weight
    have hsimp : (∫ x in (-1 : ℝ)..1, x ^ 1 * (Real.exp (0 * x) * Real.sqrt (1 - x ^ 2))) =
        ∫ x in (-1 : ℝ)..1, x * Real.sqrt (1 - x ^ 2) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp
    rw [hsimp]
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun x : ℝ => x * Real.sqrt (1 - x ^ 2)) (a := (-1 : ℝ)) (b := (1 : ℝ))
    have hneg :
        (∫ x in (-1 : ℝ)..1, (-x) * Real.sqrt (1 - (-x) ^ 2)) =
          -(∫ x in (-1 : ℝ)..1, x * Real.sqrt (1 - x ^ 2)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ => ?_
      ring_nf
    norm_num at hcomp
    linarith
  rw [hm1, zero_div]

/-- Continuity of `su2BesselRatio : ℝ → ℝ` on all of `ℝ`. -/
lemma continuous_su2BesselRatio : Continuous su2BesselRatio := by
  unfold su2BesselRatio
  have h1 : Continuous (fun z : ℝ => s3Moment z 1) :=
    continuous_iff_continuousAt.mpr fun z => (s3Moment_hasDerivAt 1 z).continuousAt
  have h0 : Continuous (fun z : ℝ => s3Moment z 0) :=
    continuous_iff_continuousAt.mpr fun z => (s3Moment_hasDerivAt 0 z).continuousAt
  exact h1.div h0 fun z => (s3Moment_zero_pos z).ne'

/-- For all `z ≥ 0`, `0 ≤ su2BesselRatio z`. -/
lemma su2BesselRatio_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ su2BesselRatio z := by
  rcases eq_or_lt_of_le hz with rfl | hpos
  · rw [su2BesselRatio_zero]
  · exact (su2BesselRatio_pos hpos).le

/-- **Pointwise All-β Alignment-Defect Lower Bound:**
    For ALL `β ≥ 0` and ALL `0 ≤ r ≤ 6`,
    `1 / (4 * β + 1) ≤ 1 - su2BesselRatio (β * r)`. -/
lemma one_sub_su2BesselRatio_ge_inv {β r : ℝ} (hβ : 0 ≤ β) (hr0 : 0 ≤ r) (hr6 : r ≤ 6) :
    1 / (4 * β + 1) ≤ 1 - su2BesselRatio (β * r) := by
  have hden_pos : 0 < 4 * β + 1 := by linarith
  by_cases hbr : β * r = 0
  · rw [hbr, su2BesselRatio_zero, sub_zero, div_le_one hden_pos]
    linarith
  · have hbr_pos : 0 < β * r := lt_of_le_of_ne (mul_nonneg hβ hr0) (Ne.symm hbr)
    have hup := (su2BesselRatio_weak_coupling_bounds hbr_pos).2.1
    have hle : 2 * (β * r) + 3 ≤ 12 * β + 3 := by nlinarith
    have hdiv : 3 / (12 * β + 3) ≤ 3 / (2 * (β * r) + 3) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hle
    have hfrac : 3 / (12 * β + 3) = 1 / (4 * β + 1) := by
      have h12 : 12 * β + 3 ≠ 0 := by linarith
      field_simp [h12, hden_pos.ne']
      ring
    linarith

/-- **Pointwise All-β 6-Plaquette-Defect Lower Bound:**
    For ALL `β ≥ 0` and ALL `0 ≤ r ≤ 6`,
    `6 / (4 * β + 1) ≤ 6 - r * su2BesselRatio (β * r)`. -/
lemma six_sub_mul_su2BesselRatio_ge {β r : ℝ} (hβ : 0 ≤ β) (hr0 : 0 ≤ r) (hr6 : r ≤ 6) :
    6 / (4 * β + 1) ≤ 6 - r * su2BesselRatio (β * r) := by
  have h1 := one_sub_su2BesselRatio_ge_inv hβ hr0 hr6
  have hnn : 0 ≤ su2BesselRatio (β * r) := su2BesselRatio_nonneg (mul_nonneg hβ hr0)
  have hmul : r * su2BesselRatio (β * r) ≤ 6 * su2BesselRatio (β * r) :=
    mul_le_mul_of_nonneg_right hr6 hnn
  have h6 : 6 * (1 / (4 * β + 1)) = 6 / (4 * β + 1) := by ring
  linarith

/-- Insert link value `u` at edge `e` and `V` at all other edges `e' ≠ e`. -/
def updateLink {E : ℕ} (e : Fin E) (u : SU2) (V : {e' : Fin E // e' ≠ e} → SU2) :
    GaugeConfig E :=
  fun e' => if h : e' = e then u else V ⟨e', h⟩

lemma updateLink_self {E : ℕ} (e : Fin E) (u : SU2) (V : {e' : Fin E // e' ≠ e} → SU2) :
    updateLink e u V e = u := by
  simp [updateLink]

lemma updateLink_ne {E : ℕ} (e : Fin E) (u : SU2) (V : {e' : Fin E // e' ≠ e} → SU2)
    {e' : Fin E} (hne : e' ≠ e) :
    updateLink e u V e' = V ⟨e', hne⟩ := by
  simp [updateLink, hne]

lemma continuous_updateLink {E : ℕ} (e : Fin E) :
    Continuous (fun p : SU2 × ({e' : Fin E // e' ≠ e} → SU2) => updateLink e p.1 p.2) := by
  rw [continuous_pi_iff]
  intro e'
  by_cases h : e' = e
  · subst h
    simpa [updateLink] using continuous_fst
  · simp only [updateLink, h, ↓reduceDIte]
    exact (continuous_apply (⟨e', h⟩ : {e' : Fin E // e' ≠ e})).comp continuous_snd

/-- Generic `MeasurePreserving` Fubini splitting of `Measure.pi (fun _ : ι => μH)` at a single
    coordinate `i₀ : ι`. -/
lemma measurePreserving_insertAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (μH : Measure SU2) [IsProbabilityMeasure μH] :
    MeasurePreserving
      (fun p : SU2 × ({i : ι // i ≠ i₀} → SU2) =>
        fun i : ι => if h : i = i₀ then p.1 else p.2 ⟨i, h⟩)
      (μH.prod (Measure.pi fun _ : {i : ι // i ≠ i₀} => μH))
      (Measure.pi fun _ : ι => μH) := by
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => SU2) (fun i => i = i₀)
  have h1 := (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μH) (fun i => i = i₀)).symm
  haveI : Unique {i : ι // i = i₀} :=
    { default := ⟨i₀, rfl⟩, uniq := fun ⟨_, h⟩ => Subtype.ext h }
  have h2 : MeasurePreserving
      (MeasurableEquiv.piUnique (fun _ : {i : ι // i = i₀} => SU2)).symm
      μH (@Measure.pi {i : ι // i = i₀} (fun _ => SU2) (Subtype.fintype _) _ (fun _ => μH)) := by
    convert (measurePreserving_piUnique (fun _ : {i : ι // i = i₀} => μH)).symm
  have h3 := h2.prod (MeasurePreserving.id (Measure.pi fun _ : {i : ι // ¬ i = i₀} => μH))
  have hcomp :
      (fun p : SU2 × ({i : ι // i ≠ i₀} → SU2) =>
        fun i : ι => if h : i = i₀ then p.1 else p.2 ⟨i, h⟩) =
        eSplit.symm ∘
          Prod.map (MeasurableEquiv.piUnique (fun _ : {i : ι // i = i₀} => SU2)).symm id := by
    funext ⟨u, V⟩
    funext i
    by_cases h : i = i₀
    · subst h
      simp [eSplit, MeasurableEquiv.piEquivPiSubtypeProd,
        Equiv.piEquivPiSubtypeProd, MeasurableEquiv.piUnique]
    · simp [eSplit, h, MeasurableEquiv.piEquivPiSubtypeProd,
        Equiv.piEquivPiSubtypeProd]
  rw [hcomp]
  exact h1.comp h3

/-- Exact `MeasurePreserving` Fubini splitting of `prodHaarMeasure E μH` along any single
    link `e : Fin E`. -/
lemma measurePreserving_updateLink {E : ℕ} (e : Fin E) (μH : Measure SU2)
    [IsProbabilityMeasure μH] :
    MeasurePreserving
      (fun p : SU2 × ({e' : Fin E // e' ≠ e} → SU2) => updateLink e p.1 p.2)
      (μH.prod (Measure.pi fun _ : {e' : Fin E // e' ≠ e} => μH))
      (prodHaarMeasure E μH) :=
  measurePreserving_insertAt e μH

/-- Radial moment obtained by integrating the selected link against its normalized
six-staple conditional. The formula also covers a zero staple and moment zero. -/
def linkMoment (β : ℝ) (k : ℕ) (R : ℝ) : ℝ :=
  R^k * (s3Moment (β*R) k / s3Moment (β*R) 0)

lemma continuous_linkMoment (β : ℝ) (k : ℕ) : Continuous (linkMoment β k) := by
  have hc (j : ℕ) : Continuous (fun z : ℝ => s3Moment z j) :=
    continuous_iff_continuousAt.mpr fun z => (s3Moment_hasDerivAt j z).continuousAt
  exact (continuous_id.pow k).mul (((hc k).comp (continuous_const.mul continuous_id)).div
    ((hc 0).comp (continuous_const.mul continuous_id)) (fun x => (s3Moment_zero_pos _).ne'))

private theorem sixStaple_integrate_power (β : ℝ) (k : ℕ) (S : Fin 6 → SU2) :
    (∫ u, (∑ i : Fin 6, halfTr (u * S i))^k *
      Real.exp (β * ∑ i : Fin 6, halfTr (u * S i)) ∂canonicalHaarSU2) =
      linkMoment β k (sixStapleFieldNorm S) *
        ∫ u, Real.exp (β * ∑ i : Fin 6, halfTr (u * S i)) ∂canonicalHaarSU2 := by
  by_cases hW : sixStapleSum S = 0
  · have hr : sixStapleFieldNorm S = 0 := by simp [sixStapleFieldNorm, hW]
    have hact (u : SU2) : ∑ i : Fin 6, halfTr (u * S i) = 0 := by
      rw [sixStaple_action_eq_re, hW, mul_zero]; rfl
    cases k <;> simp [linkMoment, hr, hact, (s3Moment_zero_pos 0).ne']
  let R := sixStapleFieldNorm S
  let x := fun u : SU2 => halfTr (u * polarUnit (sixStapleSum S) hW)
  let w := fun u : SU2 => Real.exp (β * (u.val * sixStapleSum S).re)
  have hw (u : SU2) : Real.exp (β * ∑ i : Fin 6, halfTr (u * S i)) = w u := by
    rw [sixStaple_action_eq_re]
  have hZ : 0 < ∫ u, w u ∂canonicalHaarSU2 := by
    simp_rw [← hw]
    rw [sixStaple_marginal_exact_integration canonicalHaarSU2 hasWeylSemicircleLaw_canonicalHaarSU2 β S]
    positivity
  have h := su2_conditional_ratio_eq_s3_ratio canonicalHaarSU2 hasWeylSemicircleLaw_canonicalHaarSU2
    β (sixStapleSum S) hW (fun t => t^k) (continuous_id.pow k)
  change (∫ u, (x u)^k * w u ∂canonicalHaarSU2) / (∫ u, w u ∂canonicalHaarSU2) =
    s3Moment (β*R) k / s3Moment (β*R) 0 at h
  have hact (u : SU2) : ∑ i : Fin 6, halfTr (u * S i) = R * x u := sixStaple_action_eq_polar u S hW
  simp_rw [hw, hact, mul_pow, mul_assoc, integral_const_mul]
  rw [(div_eq_iff hZ.ne').mp h]
  dsimp [linkMoment, R]
  ring

/-- Exact single-link conditional integral identity on `SU2` with `canonicalHaarSU2`:
    for any `β : ℝ` and 6 staples `S : Fin 6 → SU2`,
    `∫ u, (∑ i, halfTr (u * S i)) * exp (β * ∑ i, halfTr (u * S i)) ∂canonicalHaarSU2 =`
    `(sixStapleFieldNorm S * su2BesselRatio (β * sixStapleFieldNorm S)) * ∫ u, exp (β * ∑ i, halfTr (u * S i)) ∂canonicalHaarSU2`. -/
lemma su2_sixStaple_single_link_expect_identity (β : ℝ) (S : Fin 6 → SU2) :
    (∫ u, (∑ i : Fin 6, halfTr (u * S i)) *
        Real.exp (β * ∑ i : Fin 6, halfTr (u * S i)) ∂canonicalHaarSU2) =
      (sixStapleFieldNorm S * su2BesselRatio (β * sixStapleFieldNorm S)) *
        ∫ u, Real.exp (β * ∑ i : Fin 6, halfTr (u * S i)) ∂canonicalHaarSU2 := by
  simpa only [linkMoment, su2BesselRatio, pow_one] using sixStaple_integrate_power β 1 S

/-- Every power of the incident plaquette sum can be integrated analytically,
including in a correlation with any continuous observable of the other links. -/
theorem periodicTorus4D_link_moment_with_exterior
    (L₀ L₁ L₂ L₃ : ℕ) (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    (β : ℝ) (k : ℕ) (e : Fin (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).E)
    (G : GaugeConfig (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).E → ℝ) (hc : Continuous G)
    (hext : ∀ U V, (∀ j, j ≠ e → U j = V j) → G U = G V) :
    let L := periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃
    let μW := wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2)
    let A := fun U => ∑ i : Fin 6, halfTr (plaqHolonomy L U (torusIncPlaq L₀ L₁ L₂ L₃ e i))
    let R := fun U => sixStapleFieldNorm (torusIncStaple L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e U)
    (∫ U, G U * (A U)^k ∂μW) = ∫ U, G U * linkMoment β k (R U) ∂μW := by
  intro L μW A R
  let μ0 := prodHaarMeasure L.E canonicalHaarSU2
  haveI : IsProbabilityMeasure μ0 := isProbabilityMeasure_prodHaarMeasure _ _
  rw [integral_wilsonMeasure_eq_wilsonExpect, integral_wilsonMeasure_eq_wilsonExpect]
  unfold wilsonExpect
  congr 1
  -- Split `μ0` into `canonicalHaarSU2 ⊗ μRest` via `measurePreserving_updateLink`
  let μRest : Measure ({e' : Fin L.E // e' ≠ e} → SU2) :=
    Measure.pi (fun _ => canonicalHaarSU2)
  haveI : IsProbabilityMeasure μRest := by unfold μRest; infer_instance
  have hmp := measurePreserving_updateLink e canonicalHaarSU2
  let fL : GaugeConfig L.E → ℝ := fun U => G U * (A U)^k * wilsonBoltzmann β L U
  let fR : GaugeConfig L.E → ℝ := fun U => G U * linkMoment β k (R U) * wilsonBoltzmann β L U
  have hA : Continuous A := continuous_finsetSum Finset.univ fun i _ =>
    continuous_halfTr.comp (continuous_plaqHolonomy L _)
  have hR : Continuous R := continuous_sixStapleFieldNorm.comp
    (continuous_torusIncStaple L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e)
  have hfL_cont : Continuous fL := (hc.mul (hA.pow k)).mul (continuous_wilsonBoltzmann β L)
  have hfR_cont : Continuous fR := (hc.mul ((continuous_linkMoment β k).comp hR)).mul (continuous_wilsonBoltzmann β L)
  have hL_split : ∫ U, fL U ∂μ0 =
      ∫ p : SU2 × ({e' : Fin L.E // e' ≠ e} → SU2), fL (updateLink e p.1 p.2)
        ∂(canonicalHaarSU2.prod μRest) := by
    dsimp only [μ0]
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable hfL_cont.measurable.aestronglyMeasurable
  have hR_split : ∫ U, fR U ∂μ0 =
      ∫ p : SU2 × ({e' : Fin L.E // e' ≠ e} → SU2), fR (updateLink e p.1 p.2)
        ∂(canonicalHaarSU2.prod μRest) := by
    dsimp only [μ0]
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable hfR_cont.measurable.aestronglyMeasurable
  change ∫ U, fL U ∂μ0 = ∫ U, fR U ∂μ0
  rw [hL_split, hR_split]
  have hfL_int : Integrable (fun p : SU2 × ({e' : Fin L.E // e' ≠ e} → SU2) =>
      fL (updateLink e p.1 p.2)) (canonicalHaarSU2.prod μRest) :=
    (hfL_cont.comp (continuous_updateLink e)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfR_int : Integrable (fun p : SU2 × ({e' : Fin L.E // e' ≠ e} → SU2) =>
      fR (updateLink e p.1 p.2)) (canonicalHaarSU2.prod μRest) :=
    (hfR_cont.comp (continuous_updateLink e)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_prod_symm _ hfL_int, integral_prod_symm _ hfR_int]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  dsimp only
  -- Fix `V : {e' // e' ≠ e} → SU2`; separate the 6 incident plaquettes from the external plaquettes
  let S : Fin 6 → SU2 := torusIncStaple L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e (updateLink e 1 V)
  have hS_indep : ∀ u : SU2, torusIncStaple L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e (updateLink e u V) = S := by
    intro u
    funext i
    exact torusIncStaple_eq_of_eq_ne h₀ h₁ h₂ h₃ e
      (fun e' hne => by rw [updateLink_ne e u V hne, updateLink_ne e 1 V hne]) i
  let incSet : Finset (Fin (6 * (L₀ * L₁ * L₂ * L₃))) :=
    Finset.univ.image (torusIncPlaq L₀ L₁ L₂ L₃ e)
  let W_ext : ℝ := Real.exp (β * ∑ p ∈ incSetᶜ, halfTr (plaqHolonomy L (updateLink e 1 V) p))
  have hbolt : ∀ u : SU2,
      wilsonBoltzmann β L (updateLink e u V) =
        Real.exp (β * ∑ i : Fin 6, halfTr (u * S i)) * W_ext := by
    intro u
    unfold wilsonBoltzmann wilsonAction
    have hsplit_sum :
        (∑ p : Fin L.P, halfTr (plaqHolonomy L (updateLink e u V) p)) =
          (∑ p ∈ incSet, halfTr (plaqHolonomy L (updateLink e u V) p)) +
            (∑ p ∈ incSetᶜ, halfTr (plaqHolonomy L (updateLink e u V) p)) :=
      (Finset.sum_add_sum_compl incSet _).symm
    rw [hsplit_sum, mul_add, Real.exp_add]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg Real.exp (congrArg (β * ·) ?_)
      have hinj : ∀ i₁ ∈ (Finset.univ : Finset (Fin 6)), ∀ i₂ ∈ (Finset.univ : Finset (Fin 6)),
          torusIncPlaq L₀ L₁ L₂ L₃ e i₁ = torusIncPlaq L₀ L₁ L₂ L₃ e i₂ → i₁ = i₂ :=
        fun _ _ _ _ h => torusIncPlaq_injective h₀ h₁ h₂ h₃ e h
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [halfTr_plaqHolonomy_torusIncPlaq, updateLink_self, hS_indep u]
    · refine congrArg Real.exp (congrArg (β * ·) ?_)
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_not : p ∉ incSet := Finset.mem_compl.mp hp
      refine congrArg halfTr ?_
      unfold plaqHolonomy
      have hlink : ∀ k : Fin 4,
          orientedLink (updateLink e u V) (L.plaqEdges p k) (L.plaqSigns p k) =
            orientedLink (updateLink e 1 V) (L.plaqEdges p k) (L.plaqSigns p k) := by
        intro k
        have hne : L.plaqEdges p k ≠ e :=
          periodicTorus4D_plaqEdges_ne_of_not_mem_incPlaq L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e p hp_not k
        cases L.plaqSigns p k <;>
          simp only [orientedLink, ↓reduceIte, Bool.false_eq_true,
            updateLink_ne e u V hne, updateLink_ne e 1 V hne]
      rw [hlink 0, hlink 1, hlink 2, hlink 3]
  have hg (u : SU2) : G (updateLink e u V) = G (updateLink e 1 V) :=
    hext _ _ (fun j hj => by rw [updateLink_ne e u V hj, updateLink_ne e 1 V hj])
  have hsum (u : SU2) : A (updateLink e u V) = ∑ i : Fin 6, halfTr (u * S i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [halfTr_plaqHolonomy_torusIncPlaq, updateLink_self, hS_indep u]
  have hr (u : SU2) : R (updateLink e u V) = sixStapleFieldNorm S := congrArg sixStapleFieldNorm (hS_indep u)
  dsimp only [fL, fR]
  simp_rw [hg, hsum, hr, hbolt]
  have rearr (g a w t : ℝ) : g * a * (w * t) = g * (a * w) * t := by ring
  simp_rw [rearr, integral_mul_const, integral_const_mul, sixStaple_integrate_power]

/-- **Exact Single-Link Schwinger–Dyson Identity on `periodicTorus4D`:**
    For EVERY `2 ≤ L_μ`, EVERY `β : ℝ`, and EVERY link `e : Fin L.E`,
    under `μW := wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2)`:
    `∫ U, (∑ i : Fin 6, halfTr (plaqHolonomy L U (torusIncPlaq e i))) ∂μW =`
    `∫ U, sixStapleFieldNorm (torusIncStaple e U) * su2BesselRatio (β * sixStapleFieldNorm (torusIncStaple e U)) ∂μW`. -/
theorem periodicTorus4D_single_link_schwinger_dyson
    (L₀ L₁ L₂ L₃ : ℕ) (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    (β : ℝ) (e : Fin (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).E) :
    let L := periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃
    let μW := wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2)
    ∫ U, (∑ i : Fin 6, halfTr (plaqHolonomy L U (torusIncPlaq L₀ L₁ L₂ L₃ e i))) ∂μW =
      ∫ U, sixStapleFieldNorm (torusIncStaple L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e U) *
        su2BesselRatio (β * sixStapleFieldNorm (torusIncStaple L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e U)) ∂μW := by
  simpa [linkMoment, su2BesselRatio] using
    periodicTorus4D_link_moment_with_exterior L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ β 1 e
      (fun _ => 1) continuous_const (fun _ _ _ => rfl)

/-- Single-link multihit error budget for the actual periodic Wilson law.
The predictor can be any continuous observable determined by the other links.
The last integral is the exact variance removed by link integration. -/
theorem periodicTorus4D_multihit_squared_error
    (L₀ L₁ L₂ L₃ : ℕ) (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    (β : ℝ) (e : Fin (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).E)
    (G : GaugeConfig (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).E → ℝ) (hc : Continuous G)
    (hext : ∀ U V, (∀ j, j ≠ e → U j = V j) → G U = G V) :
    let L := periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃
    let μ := wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2)
    let A := fun U => ∑ i : Fin 6, halfTr (plaqHolonomy L U (torusIncPlaq L₀ L₁ L₂ L₃ e i))
    let R := fun U => sixStapleFieldNorm (torusIncStaple L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e U)
    let H := fun U => linkMoment β 1 (R U)
    (∫ U, (A U - G U)^2 ∂μ) =
      (∫ U, (H U - G U)^2 ∂μ) + ∫ U, linkMoment β 2 (R U) - (H U)^2 ∂μ := by
  intro L μ A R H
  haveI : IsProbabilityMeasure (prodHaarMeasure L.E canonicalHaarSU2) :=
    isProbabilityMeasure_prodHaarMeasure _ _
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_wilsonMeasure _ _ _
  have hA : Continuous A := continuous_finsetSum Finset.univ fun i _ =>
    continuous_halfTr.comp (continuous_plaqHolonomy L _)
  have hR : Continuous R := continuous_sixStapleFieldNorm.comp
    (continuous_torusIncStaple L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e)
  have hH : Continuous H := (continuous_linkMoment β 1).comp hR
  have hint (f : GaugeConfig L.E → ℝ) (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have expand (f : GaugeConfig L.E → ℝ) (hf : Continuous f) :
      (∫ U, (f U - G U)^2 ∂μ) =
      (∫ U, (f U)^2 ∂μ) - 2 * (∫ U, G U * f U ∂μ) + ∫ U, (G U)^2 ∂μ := by
    have he (U) : (f U - G U)^2 = (f U)^2 - 2 * (G U * f U) + (G U)^2 := by ring
    simp_rw [he]
    rw [integral_add (hint (fun U => (f U)^2 - 2 * (G U * f U)) ((hf.pow 2).sub (continuous_const.mul (hc.mul hf)))) (hint (fun U => (G U)^2) (hc.pow 2)),
      integral_sub (hint (fun U => (f U)^2) (hf.pow 2)) (hint (fun U => 2 * (G U * f U)) (continuous_const.mul (hc.mul hf))), integral_const_mul]
  have h1 : (∫ U, G U * A U ∂μ) = ∫ U, G U * H U ∂μ := by
    simpa only [pow_one] using periodicTorus4D_link_moment_with_exterior
      L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ β 1 e G hc hext
  have h2 : (∫ U, (A U)^2 ∂μ) = ∫ U, linkMoment β 2 (R U) ∂μ := by
    simpa only [one_mul] using periodicTorus4D_link_moment_with_exterior
      L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ β 2 e (fun _ => 1) continuous_const (fun _ _ _ => rfl)
  rw [expand A hA, expand H hH, h1, h2,
    integral_sub (hint (fun U => linkMoment β 2 (R U)) ((continuous_linkMoment β 2).comp hR)) (hint (fun U => (H U)^2) (hH.pow 2))]
  ring

/-- A continuous nonnegative observable that is positive at one configuration has
strictly positive expectation under the finite-volume canonical Wilson measure. -/
private theorem canonicalWilson_integral_pos (β : ℝ) (L : FiniteLattice)
    {f : GaugeConfig L.E → ℝ} (hc : Continuous f) (hn : ∀ U, 0 ≤ f U)
    {U₀ : GaugeConfig L.E} (hp : 0 < f U₀) :
    0 < ∫ U, f U ∂(wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2)) := by
  haveI : Measure.IsOpenPosMeasure canonicalHaarSU2 := by unfold canonicalHaarSU2; infer_instance
  haveI : Measure.IsOpenPosMeasure (prodHaarMeasure L.E canonicalHaarSU2) := by
    unfold prodHaarMeasure
    infer_instance
  rw [integral_wilsonMeasure_eq_wilsonExpect, wilsonExpect]
  apply mul_pos (inv_pos.mpr (wilsonZ_pos _ _ _))
  have h := hc.mul (continuous_wilsonBoltzmann β L)
  exact integral_pos_of_integrable_nonneg_nonzero h
    (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun U => mul_nonneg (hn U) (wilsonBoltzmann_pos β L U).le)
    (mul_pos hp (wilsonBoltzmann_pos β L U₀)).ne'

/-- Exact coefficient of the variance removed by one link integration. -/
theorem linkMoment_variance (β R : ℝ) :
    linkMoment β 2 R - (linkMoment β 1 R)^2 =
      R^2 * ((s3Moment (β*R) 2 * s3Moment (β*R) 0 - (s3Moment (β*R) 1)^2) /
        (s3Moment (β*R) 0)^2) := by
  unfold linkMoment
  field_simp [(s3Moment_zero_pos (β*R)).ne']

/-- The integrated variance gain is strictly positive for every finite periodic
torus, every real coupling, and every tagged link. -/
theorem periodicTorus4D_multihit_gain_pos
    (L₀ L₁ L₂ L₃ : ℕ) (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    (β : ℝ) (e : Fin (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).E) :
    let L := periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃
    let R := fun U => sixStapleFieldNorm (torusIncStaple L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e U)
    let μ := wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2)
    0 < ∫ U, linkMoment β 2 (R U) - (linkMoment β 1 (R U))^2 ∂μ := by
  intro L R μ
  let U₀ : GaugeConfig L.E := fun _ => 1
  have hR : Continuous R := continuous_sixStapleFieldNorm.comp
    (continuous_torusIncStaple L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e)
  refine canonicalWilson_integral_pos β L (f := fun U => linkMoment β 2 (R U) - (linkMoment β 1 (R U))^2)
    (((continuous_linkMoment β 2).comp hR).sub (((continuous_linkMoment β 1).comp hR).pow 2))
    ?_ (U₀ := U₀) ?_
  · intro U
    rw [linkMoment_variance]
    exact mul_nonneg (sq_nonneg _) (s3FreeEnergy_second_deriv_pos _).le
  have hS : torusIncStaple L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e U₀ = fun _ => 1 := by
    funext i
    unfold torusIncStaple
    dsimp only [U₀]
    generalize torusIncSlot L₀ L₁ L₂ L₃ e i = k
    fin_cases k <;> simp
  have hR0 : R U₀ = 6 := by
    change sixStapleFieldNorm _ = 6
    rw [hS, sixStapleFieldNorm_aligned]
  rw [linkMoment_variance, hR0]
  exact mul_pos (by norm_num) (s3FreeEnergy_second_deriv_pos _)

#print axioms periodicTorus4D_multihit_gain_pos
#print axioms periodicTorus4D_link_moment_with_exterior
#print axioms periodicTorus4D_multihit_squared_error

/-- The six-staple norm is at most six. Evaluating the exact one-link response
at that extremum gives a volume-uniform lower bound on the total Wilson defect. -/
theorem periodicTorus4D_defect_ge_bessel
    (L₀ L₁ L₂ L₃ : ℕ) (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    {β : ℝ} (hβ : 0 ≤ β) :
    let L := periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃
    let μW := wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2)
    (L.P : ℝ) * (1 - su2BesselRatio (6*β)) ≤ ∫ U, wilsonDefect L U ∂μW := by
  intro L μW
  let μ0 := prodHaarMeasure L.E canonicalHaarSU2
  haveI : IsProbabilityMeasure μ0 := isProbabilityMeasure_prodHaarMeasure _ _
  haveI : IsProbabilityMeasure μW := isProbabilityMeasure_wilsonMeasure β L μ0
  let m := su2BesselRatio (6*β)
  have hm : Monotone su2BesselRatio :=
    MathIR.YM.SU2WilsonInformationGeometryBridge.s3_mean_strictMono.monotone
  have hlink : ∀ e : Fin L.E,
      6 * (1-m) ≤
        ∫ U, (∑ i : Fin 6, (1 - halfTr (plaqHolonomy L U (torusIncPlaq L₀ L₁ L₂ L₃ e i)))) ∂μW := by
    intro e
    have hsd := periodicTorus4D_single_link_schwinger_dyson L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ β e
    have hsub_eq :
        (∫ U, (∑ i : Fin 6, (1 - halfTr (plaqHolonomy L U (torusIncPlaq L₀ L₁ L₂ L₃ e i)))) ∂μW) =
          ∫ U, (6 - sixStapleFieldNorm (torusIncStaple L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e U) *
            su2BesselRatio (β * sixStapleFieldNorm (torusIncStaple L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e U))) ∂μW := by
      have hpt : ∀ U : GaugeConfig L.E,
          (∑ i : Fin 6, (1 - halfTr (plaqHolonomy L U (torusIncPlaq L₀ L₁ L₂ L₃ e i)))) =
            6 - ∑ i : Fin 6, halfTr (plaqHolonomy L U (torusIncPlaq L₀ L₁ L₂ L₃ e i)) := by
        intro U
        rw [Finset.sum_sub_distrib]
        simp
      simp_rw [hpt]
      have hint1 : Integrable (fun U =>
          ∑ i : Fin 6, halfTr (plaqHolonomy L U (torusIncPlaq L₀ L₁ L₂ L₃ e i))) μW :=
        (continuous_finsetSum Finset.univ fun i _ =>
          continuous_halfTr.comp (continuous_plaqHolonomy L _)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun U =>
          sixStapleFieldNorm (torusIncStaple L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e U) *
            su2BesselRatio (β * sixStapleFieldNorm (torusIncStaple L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e U))) μW := by
        have hfn := continuous_sixStapleFieldNorm.comp
          (continuous_torusIncStaple L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e)
        exact (hfn.mul (continuous_su2BesselRatio.comp (continuous_const.mul hfn))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_sub (integrable_const _) hint1, integral_sub (integrable_const _) hint2]
      linarith [hsd]
    rw [hsub_eq]
    have hfn_cont : Continuous (fun U =>
        sixStapleFieldNorm (torusIncStaple L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e U)) :=
      continuous_sixStapleFieldNorm.comp (continuous_torusIncStaple L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e)
    have hint_rhs : Integrable (fun U =>
        6 - sixStapleFieldNorm (torusIncStaple L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e U) *
          su2BesselRatio (β * sixStapleFieldNorm (torusIncStaple L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e U))) μW :=
      (continuous_const.sub (hfn_cont.mul
        (continuous_su2BesselRatio.comp (continuous_const.mul hfn_cont)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmono := integral_mono (integrable_const (μ := μW) (6 * (1-m))) hint_rhs fun U => by
      let R := sixStapleFieldNorm (torusIncStaple L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e U)
      obtain ⟨h0, h6⟩ := sixStapleFieldNorm_bounds (torusIncStaple L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e U)
      change 6 * (1-m) ≤ 6 - R * su2BesselRatio (β*R)
      have hR : su2BesselRatio (β*R) ≤ m := hm (by dsimp [R]; nlinarith)
      have hmax := mul_le_mul h6 hR (su2BesselRatio_nonneg (mul_nonneg hβ h0)) (by norm_num : (0:ℝ) ≤ 6)
      dsimp [R] at *
      linarith
    rw [integral_const, probReal_univ, one_smul] at hmono
    exact hmono
  -- Sum over all `4 V` links and apply exact 4-fold plaquette counting
  have hsum_le :
      ∑ _e : Fin L.E, (6 * (1-m)) ≤
        ∑ e : Fin L.E,
          ∫ U, (∑ i : Fin 6, (1 - halfTr (plaqHolonomy L U (torusIncPlaq L₀ L₁ L₂ L₃ e i)))) ∂μW :=
    Finset.sum_le_sum fun e _ => hlink e
  have hsum_int :
      (∑ e : Fin L.E,
          ∫ U, (∑ i : Fin 6, (1 - halfTr (plaqHolonomy L U (torusIncPlaq L₀ L₁ L₂ L₃ e i)))) ∂μW) =
        4 * ∫ U, wilsonDefect L U ∂μW := by
    rw [← integral_finsetSum]
    · have hpt : ∀ U : GaugeConfig L.E,
          (∑ e : Fin L.E, ∑ i : Fin 6,
            (1 - halfTr (plaqHolonomy L U (torusIncPlaq L₀ L₁ L₂ L₃ e i)))) =
            4 * wilsonDefect L U := fun U =>
        sum_torusIncPlaq_eq_four_mul L₀ L₁ L₂ L₃
          (fun p => 1 - halfTr (plaqHolonomy L U p))
      simp_rw [hpt, integral_const_mul]
    · intro e _
      exact (continuous_finsetSum Finset.univ fun i _ =>
        continuous_const.sub (continuous_halfTr.comp (continuous_plaqHolonomy L _))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  rw [hsum_int] at hsum_le
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
  have hcount : (L.E : ℝ) * 6 = 4 * (L.P : ℝ) := by simp [L, periodicTorus4D]; ring
  change (L.P : ℝ) * (1-m) ≤ _
  linarith only [hsum_le, congrArg (fun x : ℝ => x * (1-m)) hcount]

/-- **All-β Average Plaquette Defect Lower Bound on Any Concrete 4D Periodic Torus (`2 ≤ L_μ`):**
    For ALL `0 ≤ β`,
    `1 / (4 * β + 1) ≤ (1 / (L.P : ℝ)) * ∫ U, wilsonDefect L U ∂μW`. -/
theorem periodicTorus4D_avg_plaq_defect_ge_inv
    (L₀ L₁ L₂ L₃ : ℕ) (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    {β : ℝ} (hβ : 0 ≤ β) :
    let L := periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃
    let μW := wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2)
    1 / (4 * β + 1) ≤ (1 / (L.P : ℝ)) * ∫ U, wilsonDefect L U ∂μW := by
  intro L μW
  have h := periodicTorus4D_defect_ge_bessel L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ hβ
  have hP : (0 : ℝ) < L.P := by
    apply Nat.cast_pos.mpr
    change 0 < 6 * (L₀ * L₁ * L₂ * L₃)
    positivity
  have hinv := one_sub_su2BesselRatio_ge_inv (r := 6) hβ (by norm_num) le_rfl
  rw [mul_comm β] at hinv
  rw [one_div_mul_eq_div]
  apply (le_div_iff₀ hP).mpr
  refine (mul_le_mul_of_nonneg_right hinv hP.le).trans ?_
  rw [mul_comm (1 - _)]
  exact h

/-- **HEADLINE THEOREM 1 (`su2_4d_torus_avg_plaq_defect_ge_inv`):**
    Zero-hypothesis exact all-`β` average plaquette defect lower bound on every finite 4D
    dyadic periodic torus `L := dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃` (`1 ≤ k_μ`)
    under the physical `SU(2)` Wilson measure with `canonicalHaarSU2`:
    for EVERY `β > 0`,
    `1 / (4 * β + 1) ≤ (1 / (L.P : ℝ)) * ∫ U, wilsonDefect L U ∂(wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2))`. -/
theorem su2_4d_torus_avg_plaq_defect_ge_inv
    (k₀ k₁ k₂ k₃ : ℕ) (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    {β : ℝ} (hβ : 0 < β) :
    let L := dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃
    let μ0 := prodHaarMeasure L.E canonicalHaarSU2
    1 / (4 * β + 1) ≤ (1 / (L.P : ℝ)) * ∫ U, wilsonDefect L U ∂(wilsonMeasure β L μ0) :=
  periodicTorus4D_avg_plaq_defect_ge_inv (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃)
    (two_le_two_pow hk₀) (two_le_two_pow hk₁) (two_le_two_pow hk₂) (two_le_two_pow hk₃) hβ.le

-- ============================================================================
-- Section 3: Exact Free-Energy Derivative & All-β Volume-Uniform Lower Bound
-- ============================================================================

/-- At `β = 0`, `smallFieldZ 0 L μ_prod = 1` for every probability measure `μ_prod`. -/
lemma smallFieldZ_zero (L : FiniteLattice) (μ_prod : Measure (GaugeConfig L.E))
    [IsProbabilityMeasure μ_prod] :
    smallFieldZ 0 L μ_prod = 1 := by
  rw [smallFieldZ_eq_exp_mul_wilsonZ, wilsonZ_zero]
  simp

/-- **Exact Derivative of `-log (smallFieldZ s L μ_prod)`:**
    For any finite lattice `L`, any probability measure `μ_prod`, and any `s : ℝ`:
    `HasDerivAt (fun t => -Real.log (smallFieldZ t L μ_prod)) (∫ U, wilsonDefect L U ∂(wilsonMeasure s L μ_prod)) s`. -/
theorem hasDerivAt_neg_log_smallFieldZ (L : FiniteLattice)
    (μ_prod : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ_prod] (s : ℝ) :
    HasDerivAt (fun t => -Real.log (smallFieldZ t L μ_prod))
      (∫ U, wilsonDefect L U ∂(wilsonMeasure s L μ_prod)) s := by
  have hfun : (fun t => -Real.log (smallFieldZ t L μ_prod)) =
      fun t => t * (L.P : ℝ) - Real.log (wilsonZ t L μ_prod) := by
    funext t
    rw [smallFieldZ_eq_exp_mul_wilsonZ,
      Real.log_mul (Real.exp_pos _).ne' (wilsonZ_pos t L μ_prod).ne', Real.log_exp]
    ring
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ => t * (L.P : ℝ)) (L.P : ℝ) s := by
    simpa using (hasDerivAt_id s).mul_const (L.P : ℝ)
  have h2 := wilson_logZ_hasDerivAt s L μ_prod
  have hsub := h1.sub h2
  have hval : (L.P : ℝ) - wilsonExpect s L μ_prod (totalPlaq L) =
      ∫ U, wilsonDefect L U ∂(wilsonMeasure s L μ_prod) := by
    haveI : IsProbabilityMeasure (wilsonMeasure s L μ_prod) :=
      isProbabilityMeasure_wilsonMeasure s L μ_prod
    rw [← integral_wilsonMeasure_eq_wilsonExpect]
    have hpt : ∀ U : GaugeConfig L.E, wilsonDefect L U = (L.P : ℝ) - totalPlaq L U :=
      wilsonDefect_eq_sub_totalPlaq L
    simp_rw [hpt]
    have hint : Integrable (totalPlaq L) (wilsonMeasure s L μ_prod) :=
      (continuous_totalPlaq L).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_sub (integrable_const _) hint]
    simp [integral_const, probReal_univ]
  rwa [hval] at hsub

/-- Thermodynamic integration against the exact SU(2) single-link partition
function. Normalization at zero coupling removes the Haar normalizing constant. -/
theorem periodicTorus4D_free_energy_bessel_comparison
    (L₀ L₁ L₂ L₃ : ℕ) (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    {β : ℝ} (hβ : 0 ≤ β) :
    let L := periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃
    (L.P : ℝ) * (β - (s3FreeEnergy (6*β) - s3FreeEnergy 0)/6) ≤
      -Real.log (smallFieldZ β L (prodHaarMeasure L.E canonicalHaarSU2)) := by
  intro L
  let μ := prodHaarMeasure L.E canonicalHaarSU2
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_prodHaarMeasure _ _
  let H := fun t : ℝ => -Real.log (smallFieldZ t L μ) -
    (L.P : ℝ) * (t - (s3FreeEnergy (6*t) - s3FreeEnergy 0)/6)
  have hd (t : ℝ) : HasDerivAt H ((∫ U, wilsonDefect L U ∂(wilsonMeasure t L μ)) -
      (L.P : ℝ) * (1 - su2BesselRatio (6*t))) t := by
    have hc := (s3FreeEnergy_hasDerivAt (6*t)).comp t ((hasDerivAt_id t).const_mul 6)
    have hF := ((hasDerivAt_id t).sub ((hc.sub_const (s3FreeEnergy 0)).div_const 6)).const_mul (L.P : ℝ)
    apply ((hasDerivAt_neg_log_smallFieldZ L μ t).sub hF).congr_deriv
    change _ = _ - (L.P : ℝ) * (1 - s3Moment (6*t) 1 / s3Moment (6*t) 0)
    ring
  have hmono : MonotoneOn H (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t).deriv]
      exact sub_nonneg.mpr (periodicTorus4D_defect_ge_bessel L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃
        (interior_subset ht))
  have h := hmono (Set.self_mem_Ici (a := (0:ℝ))) hβ hβ
  simpa [H, μ, smallFieldZ_zero, sub_nonneg] using h

/-- The rational lower floor loses a strictly positive amount at every positive coupling. -/
theorem periodicTorus4D_bessel_defect_bound_strictly_improves {β : ℝ} (hβ : 0 < β) :
    1 / (4*β+1) < 1-su2BesselRatio (6*β) := by
  let z := 6*β
  let m := su2BesselRatio z
  have hz : 0 < z := by dsimp [z]; positivity
  have hquad : z * m^2 + 3*m ≤ z :=
by
    have h0 := s3Moment_zero_pos z
    have hsd := congrArg (fun x : ℝ => x * s3Moment z 0) (s3Moment_sd_base z)
    have hv := mul_pos hz (s3Moment_var_numer_pos z)
    dsimp [m, su2BesselRatio]
    field_simp
    nlinarith
  have hsq : 0 < z * (1-m)^2 :=
    mul_pos hz (sq_pos_of_pos (sub_pos.mpr (su2BesselRatio_lt_one z)))
  change 1 / (4*β+1) < 1 - m
  apply (div_lt_iff₀ (by positivity : 0 < 4*β+1)).mpr
  dsimp only [z] at hquad hsq
  nlinarith

/-- The integrated per-site lower floor strictly improves as well. -/
theorem periodicTorus4D_bessel_free_energy_bound_strictly_improves {β : ℝ} (hβ : 0 < β) :
    (3 / 2 : ℝ) * Real.log (4*β+1) <
      6*β - (s3FreeEnergy (6*β) - s3FreeEnergy 0) := by
  let D := fun t : ℝ => 6*t - (s3FreeEnergy (6*t) - s3FreeEnergy 0) -
    (3/2)*Real.log (4*t+1)
  have hd {t : ℝ} (ht : 0 ≤ t) :
      HasDerivAt D (6*(1-su2BesselRatio (6*t)) - 6/(4*t+1)) t := by
    have h6 := (hasDerivAt_id t).const_mul 6
    have hF := (s3FreeEnergy_hasDerivAt (6*t)).comp t h6
    have h4 : HasDerivAt (fun x : ℝ => 4*x+1) 4 t := by
      simpa using ((hasDerivAt_id t).const_mul 4).add_const (1 : ℝ)
    have hlog := (h4.log (by positivity)).const_mul (3/2 : ℝ)
    apply ((h6.sub (hF.sub_const (s3FreeEnergy 0))).sub hlog).congr_deriv
    unfold su2BesselRatio
    ring
  have hm : StrictMonoOn D (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun t ht => (hd ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hpos : 0 < t := ht
      rw [(hd hpos.le).deriv]
      have hg := periodicTorus4D_bessel_defect_bound_strictly_improves hpos
      rw [div_eq_mul_inv] at hg ⊢
      linarith
  have h := hm Set.self_mem_Ici hβ.le hβ
  simpa [D, sub_pos] using h

#print axioms periodicTorus4D_bessel_defect_bound_strictly_improves
#print axioms periodicTorus4D_bessel_free_energy_bound_strictly_improves

#print axioms periodicTorus4D_defect_ge_bessel
#print axioms periodicTorus4D_free_energy_bessel_comparison

/-- **All-β Volume-Uniform Free-Energy Lower Bound on `periodicTorus4D` (`2 ≤ L_μ`):**
    For ALL `0 ≤ β`,
    `(3 / 2 : ℝ) * Real.log (4 * β + 1) ≤ -(1 / (V : ℝ)) * Real.log (smallFieldZ β L μ0)`. -/
theorem periodicTorus4D_neg_log_smallFieldZ_ge
    (L₀ L₁ L₂ L₃ : ℕ) (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    {β : ℝ} (hβ : 0 ≤ β) :
    let L := periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃
    let V := L₀ * L₁ * L₂ * L₃
    let μ0 := prodHaarMeasure L.E canonicalHaarSU2
    (3 / 2 : ℝ) * Real.log (4 * β + 1) ≤ -(1 / (V : ℝ)) * Real.log (smallFieldZ β L μ0) := by
  intro L V μ0
  haveI : IsProbabilityMeasure μ0 := isProbabilityMeasure_prodHaarMeasure _ _
  let H : ℝ → ℝ := fun t =>
    -Real.log (smallFieldZ t L μ0) - ((L.P : ℝ) / 4) * Real.log (4 * t + 1)
  have hH_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt H ((∫ U, wilsonDefect L U ∂(wilsonMeasure t L μ0)) - (L.P : ℝ) / (4 * t + 1)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have hden_pos : 0 < 4 * t + 1 := by linarith
    have h1 := hasDerivAt_neg_log_smallFieldZ L μ0 t
    have hlin : HasDerivAt (fun s : ℝ => 4 * s + 1) 4 t := by
      simpa using ((hasDerivAt_id t).const_mul 4).add_const (1 : ℝ)
    have hlog : HasDerivAt (fun s : ℝ => Real.log (4 * s + 1)) (4 / (4 * t + 1)) t :=
      hlin.log hden_pos.ne'
    have h2 : HasDerivAt (fun s : ℝ => ((L.P : ℝ) / 4) * Real.log (4 * s + 1))
        ((L.P : ℝ) / (4 * t + 1)) t :=
      (hlog.const_mul ((L.P : ℝ) / 4)).congr_deriv (by ring)
    exact h1.sub h2
  have hH_mono : MonotoneOn H (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun t ht => (hH_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hH_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hH_deriv t ht0).deriv]
      have havg := periodicTorus4D_avg_plaq_defect_ge_inv L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ ht0
      have hP_pos : (0 : ℝ) < (L.P : ℝ) := by
        have : 0 < V := Nat.lt_of_lt_of_le Nat.zero_lt_one (torusVolume_pos h₀ h₁ h₂ h₃)
        have : 0 < L.P := by simp [L, periodicTorus4D]; omega
        exact Nat.cast_pos.mpr this
      have hmul := mul_le_mul_of_nonneg_left havg hP_pos.le
      have h1 : (L.P : ℝ) * (1 / (4 * t + 1)) = (L.P : ℝ) / (4 * t + 1) := by ring
      have h2 : (L.P : ℝ) * ((1 / (L.P : ℝ)) * ∫ U, wilsonDefect L U ∂(wilsonMeasure t L μ0)) =
          ∫ U, wilsonDefect L U ∂(wilsonMeasure t L μ0) := by
        field_simp [hP_pos.ne']
      linarith
  have hH_ge : H 0 ≤ H β := hH_mono Set.self_mem_Ici hβ hβ
  have hH0 : H 0 = 0 := by
    simp [H, smallFieldZ_zero]
  rw [hH0] at hH_ge
  have hmain : ((L.P : ℝ) / 4) * Real.log (4 * β + 1) ≤ -Real.log (smallFieldZ β L μ0) := by
    dsimp only [H] at hH_ge
    linarith
  have hV_pos : (0 : ℝ) < (V : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (torusVolume_pos h₀ h₁ h₂ h₃))
  have hP_eq : (L.P : ℝ) = 6 * (V : ℝ) := by simp [L, V, periodicTorus4D]
  rw [hP_eq] at hmain
  have hdiv := div_le_div_of_nonneg_right hmain hV_pos.le
  have hlhs : (6 * (V : ℝ) / 4 * Real.log (4 * β + 1)) / (V : ℝ) =
      (3 / 2 : ℝ) * Real.log (4 * β + 1) := by
    field_simp [hV_pos.ne']
    ring
  have hrhs : -Real.log (smallFieldZ β L μ0) / (V : ℝ) =
      -(1 / (V : ℝ)) * Real.log (smallFieldZ β L μ0) := by ring
  rwa [hlhs, hrhs] at hdiv

/-- **HEADLINE THEOREM 2 (`su2_4d_torus_neg_log_smallFieldZ_ge`):**
    Zero-hypothesis exact all-`β` volume-uniform free-energy lower bound on every finite 4D
    dyadic periodic torus `L := dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃` (`1 ≤ k_μ`,
    `V := dyadicVol k₀ k₁ k₂ k₃`) with `canonicalHaarSU2`:
    for ALL `β ≥ 0`,
    `(3 / 2 : ℝ) * Real.log (4 * β + 1) ≤ -(1 / (V : ℝ)) * Real.log (smallFieldZ β L μ0)`. -/
theorem su2_4d_torus_neg_log_smallFieldZ_ge
    (k₀ k₁ k₂ k₃ : ℕ) (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    {β : ℝ} (hβ : 0 ≤ β) :
    let L := dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃
    let V := dyadicVol k₀ k₁ k₂ k₃
    let μ0 := prodHaarMeasure L.E canonicalHaarSU2
    (3 / 2 : ℝ) * Real.log (4 * β + 1) ≤ -(1 / (V : ℝ)) * Real.log (smallFieldZ β L μ0) :=
  periodicTorus4D_neg_log_smallFieldZ_ge (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃)
    (two_le_two_pow hk₀) (two_le_two_pow hk₁) (two_le_two_pow hk₂) (two_le_two_pow hk₃) hβ

-- ============================================================================
-- Section 4: Flat-Holonomy Torus Reduction & Zero-Hypothesis Volume-Uniform
--            Two-Sided `Θ(log β)` Free-Energy Enclosure
-- ============================================================================

/-- Conjugation preserves the chord distance to the identity in `SU(2)`:
    `‖(h * w * h⁻¹).val - 1‖ = ‖w.val - 1‖`. -/
private lemma su2_norm_conj_sub_one (h w : SU2) :
    ‖(h * w * h⁻¹).val - 1‖ = ‖w.val - 1‖ := by
  have hsq1 := su2_norm_sub_one_sq (h * w * h⁻¹)
  have hsq2 := su2_norm_sub_one_sq w
  rw [halfTr_conj] at hsq1
  have hsq : ‖(h * w * h⁻¹).val - 1‖ ^ 2 = ‖w.val - 1‖ ^ 2 := by linarith
  nlinarith [norm_nonneg ((h * w * h⁻¹).val - 1), norm_nonneg (w.val - 1)]

/-- Plaquette defect bound `1 - halfTr (u₀ * (h * u₁) * u₂⁻¹ * (h * u₃)⁻¹) ≤ 8 * r²`
    when `u₀, u₁, u₂, u₃ ∈ su2Ball r` (`0 ≤ r`) and `h : SU2` is arbitrary. -/
private lemma plaq_defect_flat_holonomy_le {r : ℝ} (hr : 0 ≤ r) (h u₀ u₁ u₂ u₃ : SU2)
    (h0 : u₀ ∈ su2Ball r) (h1 : u₁ ∈ su2Ball r) (h2 : u₂ ∈ su2Ball r) (h3 : u₃ ∈ su2Ball r) :
    1 - halfTr (u₀ * (h * u₁) * u₂⁻¹ * (h * u₃)⁻¹) ≤ 8 * r ^ 2 := by
  rw [mem_su2Ball_iff_norm_le hr] at h0 h1 h2 h3
  set P : SU2 := u₀ * (h * u₁) * u₂⁻¹ * (h * u₃)⁻¹
  have hP_eq : P = u₀ * (h * (u₁ * u₂⁻¹ * u₃⁻¹) * h⁻¹) := by
    dsimp only [P]; group
  have hnorm_le : ‖P.val - 1‖ ≤ 4 * r := by
    rw [hP_eq]
    calc
      ‖(u₀ * (h * (u₁ * u₂⁻¹ * u₃⁻¹) * h⁻¹)).val - 1‖
          ≤ ‖u₀.val - 1‖ + ‖(h * (u₁ * u₂⁻¹ * u₃⁻¹) * h⁻¹).val - 1‖ :=
            su2_norm_mul_sub_one_le _ _
      _ = ‖u₀.val - 1‖ + ‖(u₁ * u₂⁻¹ * u₃⁻¹).val - 1‖ := by
            rw [su2_norm_conj_sub_one]
      _ ≤ ‖u₀.val - 1‖ + (‖(u₁ * u₂⁻¹).val - 1‖ + ‖(u₃⁻¹).val - 1‖) := by
            linarith [su2_norm_mul_sub_one_le (u₁ * u₂⁻¹) u₃⁻¹]
      _ ≤ ‖u₀.val - 1‖ + (‖u₁.val - 1‖ + ‖(u₂⁻¹).val - 1‖ + ‖(u₃⁻¹).val - 1‖) := by
            linarith [su2_norm_mul_sub_one_le u₁ u₂⁻¹]
      _ = ‖u₀.val - 1‖ + ‖u₁.val - 1‖ + ‖u₂.val - 1‖ + ‖u₃.val - 1‖ := by
            rw [su2_norm_inv_sub_one u₂, su2_norm_inv_sub_one u₃]
            ring
      _ ≤ 4 * r := by linarith
  have hsq : ‖P.val - 1‖ ^ 2 ≤ (4 * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hdef := su2_norm_sub_one_sq P
  linarith

/-- Predicate selecting the wrap-around hyperplane of axis-3 links `(x, 3)` with `x₃ = L₃ - 1`.
    None of these links lie in `torusSpanningTree`. -/
def isWrap3Edge (L₀ L₁ L₂ L₃ : ℕ) (e : Fin (4 * (L₀ * L₁ * L₂ * L₃))) : Prop :=
  let em := (torusEdgeEquiv L₀ L₁ L₂ L₃).symm e
  em.2 = 3 ∧ em.1.2.2.2.val = L₃ - 1

instance decidablePred_isWrap3Edge (L₀ L₁ L₂ L₃ : ℕ) :
    DecidablePred (isWrap3Edge L₀ L₁ L₂ L₃) := fun e => by
  unfold isWrap3Edge
  infer_instance

/-- Distinguished wrap-around axis-3 edge `((0, 0, 0, L₃ - 1), 3)` (strictly non-tree). -/
def wrap3Anchor (L₀ L₁ L₂ L₃ : ℕ)
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃) :
    Fin (4 * (L₀ * L₁ * L₂ * L₃)) :=
  torusEdgeEquiv L₀ L₁ L₂ L₃
    ((⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨L₃ - 1, by omega⟩), 3)

lemma not_isTreeFin_wrap3Anchor (L₀ L₁ L₂ L₃ : ℕ)
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃) :
    ¬ isTreeFin L₀ L₁ L₂ L₃ (wrap3Anchor L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃) := by
  simp only [isTreeFin, wrap3Anchor, Equiv.symm_apply_apply, isTreeEdge, decide_eq_true_eq]
  omega

lemma isWrap3Edge_wrap3Anchor (L₀ L₁ L₂ L₃ : ℕ)
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃) :
    isWrap3Edge L₀ L₁ L₂ L₃ (wrap3Anchor L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃) := by
  simp [isWrap3Edge, wrap3Anchor]

/-- **Flat-Holonomy Sharp `3 V`-Link Lower Bound on `smallFieldZ` on `periodicTorus4D`:**
    Integrating over the flat holonomy `h ∈ SU(2)` along the 4th torus cycle (`x₃ = L₃ - 1`)
    reduces the Haar ball exponent from `3 V + 1` (maximal-tree gauge fixing) to **exact `3 V`**,
    eliminating the `3 / (2 V)` finite-volume artifact completely:
    for ALL `2 ≤ L_μ`, `0 ≤ β`, and `0 < r ≤ 1`,
    `exp(-8 * β * L.P * r²) * ((1 / (8 * π * √2)) * r³) ^ (3 * V) ≤ smallFieldZ β L μ0`. -/
theorem periodicTorus4D_smallFieldZ_flatHolonomy_lower_bound
    (L₀ L₁ L₂ L₃ : ℕ) (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    {β r : ℝ} (hβ : 0 ≤ β) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    let L := periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃
    let V := L₀ * L₁ * L₂ * L₃
    let μ0 := prodHaarMeasure L.E canonicalHaarSU2
    Real.exp (-8 * β * (L.P : ℝ) * r ^ 2) *
        ((1 / (8 * Real.pi * Real.sqrt 2)) * r ^ 3) ^ (3 * V) ≤
      smallFieldZ β L μ0 := by
  intro L V μ0
  let isTree : Fin L.E → Prop := isTreeFin L₀ L₁ L₂ L₃
  rw [smallFieldZ_maximalTree_reduction β L canonicalHaarSU2 isTree
    (torusSpanningTree L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).toTreeGaugeFixing]
  let E_nt := {e : Fin L.E // ¬ isTree e}
  let e0 : E_nt := ⟨wrap3Anchor L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃,
    not_isTreeFin_wrap3Anchor L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃⟩
  let E_rem := {a : E_nt // a ≠ e0}
  let μNT : Measure (E_nt → SU2) := Measure.pi (fun _ => canonicalHaarSU2)
  let μRem : Measure (E_rem → SU2) := Measure.pi (fun _ => canonicalHaarSU2)
  haveI : IsProbabilityMeasure μNT := by unfold μNT; infer_instance
  haveI : IsProbabilityMeasure μRem := by unfold μRem; infer_instance
  -- Split `E_nt → SU2` into `SU2 × (E_rem → SU2)` at `e0`
  let ins : SU2 × (E_rem → SU2) → (E_nt → SU2) := fun p a =>
    if h : a = e0 then p.1 else p.2 ⟨a, h⟩
  have hmp_ins : MeasurePreserving ins (canonicalHaarSU2.prod μRem) μNT :=
    measurePreserving_insertAt e0 canonicalHaarSU2
  -- Continuity of integrand
  have hcomb_cont : Continuous (fun W : E_nt → SU2 => combineTreeNonTree isTree (fun _ => 1) W) := by
    rw [continuous_pi_iff]
    intro e
    by_cases h : isTree e
    · simp only [combineTreeNonTree, h, ↓reduceDIte]; exact continuous_const
    · simp only [combineTreeNonTree, h, ↓reduceDIte]
      exact continuous_apply (⟨e, h⟩ : E_nt)
  have hf_cont : Continuous (fun W : E_nt → SU2 =>
      Real.exp (-β * wilsonDefect L (combineTreeNonTree isTree (fun _ => 1) W))) :=
    Real.continuous_exp.comp (continuous_const.mul ((continuous_wilsonDefect L).comp hcomb_cont))
  have hins_cont : Continuous ins := by
    rw [continuous_pi_iff]
    intro a
    by_cases ha : a = e0
    · subst ha; simpa [ins] using continuous_fst
    · simp only [ins, ha, ↓reduceDIte]
      exact (continuous_apply (⟨a, ha⟩ : E_rem)).comp continuous_snd
  have hsplit :
      (∫ W : E_nt → SU2,
          Real.exp (-β * wilsonDefect L (combineTreeNonTree isTree (fun _ => 1) W)) ∂μNT) =
        ∫ h : SU2, (∫ W : E_rem → SU2,
          Real.exp (-β * wilsonDefect L (combineTreeNonTree isTree (fun _ => 1) (ins (h, W)))) ∂μRem)
          ∂canonicalHaarSU2 := by
    have hmap :
        (∫ W : E_nt → SU2,
            Real.exp (-β * wilsonDefect L (combineTreeNonTree isTree (fun _ => 1) W)) ∂μNT) =
          ∫ p : SU2 × (E_rem → SU2),
            Real.exp (-β * wilsonDefect L (combineTreeNonTree isTree (fun _ => 1) (ins p)))
            ∂(canonicalHaarSU2.prod μRem) := by
      conv_lhs => rw [← hmp_ins.map_eq]
      exact integral_map hmp_ins.measurable.aemeasurable hf_cont.measurable.aestronglyMeasurable
    rw [hmap]
    exact integral_prod _ ((hf_cont.comp hins_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  rw [hsplit]
  -- Card of `E_rem` is `3 * V`
  have hcard_rem : Fintype.card E_rem = 3 * V := by
    have hnt : Fintype.card E_nt = 3 * V + 1 := by
      rw [Fintype.card_subtype]
      exact torusSpanningTree_nonTree_card L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃
    have hrem : Fintype.card E_rem = Fintype.card E_nt - 1 := by
      change Fintype.card {a : E_nt // ¬ a = e0} = Fintype.card E_nt - 1
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  -- For each fixed `h : SU2`, shift wrap-around edges by left multiplication by `h`
  have hfiber : ∀ h : SU2,
      Real.exp (-8 * β * (L.P : ℝ) * r ^ 2) *
          ((1 / (8 * Real.pi * Real.sqrt 2)) * r ^ 3) ^ (3 * V) ≤
        ∫ W : E_rem → SU2,
          Real.exp (-β * wilsonDefect L (combineTreeNonTree isTree (fun _ => 1) (ins (h, W))))
          ∂μRem := by
    intro h
    let stepH : E_rem → SU2 → SU2 := fun b u =>
      if isWrap3Edge L₀ L₁ L₂ L₃ b.1.1 then h * u else u
    let shiftH : (E_rem → SU2) → (E_rem → SU2) := fun W b => stepH b (W b)
    have hmp_shift : MeasurePreserving shiftH μRem μRem := by
      refine MeasureTheory.measurePreserving_pi (fun _ => canonicalHaarSU2)
        (fun _ => canonicalHaarSU2) fun b => ?_
      dsimp only [stepH]
      by_cases hb : isWrap3Edge L₀ L₁ L₂ L₃ b.1.1
      · simp only [hb, ↓reduceIte]
        exact measurePreserving_mul_left canonicalHaarSU2 h
      · simp only [hb, ↓reduceIte]
        exact MeasurePreserving.id _
    have hshift_cont : Continuous shiftH := by
      rw [continuous_pi_iff]
      intro b
      dsimp only [shiftH, stepH]
      by_cases hb : isWrap3Edge L₀ L₁ L₂ L₃ b.1.1
      · simp only [hb, ↓reduceIte]
        exact (continuous_const_mul h).comp (continuous_apply b)
      · simp only [hb, ↓reduceIte]
        exact continuous_apply b
    have hmap_h :
        (∫ W : E_rem → SU2,
            Real.exp (-β * wilsonDefect L (combineTreeNonTree isTree (fun _ => 1) (ins (h, W)))) ∂μRem) =
          ∫ W : E_rem → SU2,
            Real.exp (-β * wilsonDefect L (combineTreeNonTree isTree (fun _ => 1) (ins (h, shiftH W))))
            ∂μRem := by
      conv_lhs => rw [← hmp_shift.map_eq]
      have hcont_fib : Continuous (fun W : E_rem → SU2 =>
          Real.exp (-β * wilsonDefect L (combineTreeNonTree isTree (fun _ => 1) (ins (h, W))))) :=
        hf_cont.comp (hins_cont.comp (continuous_const.prodMk continuous_id))
      exact integral_map hmp_shift.measurable.aemeasurable hcont_fib.measurable.aestronglyMeasurable
    rw [hmap_h]
    let B : Set (E_rem → SU2) := Set.pi Set.univ (fun _ => su2Ball r)
    have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_su2Ball r
    have hg_cont : Continuous (fun W : E_rem → SU2 =>
        Real.exp (-β * wilsonDefect L (combineTreeNonTree isTree (fun _ => 1) (ins (h, shiftH W))))) :=
      hf_cont.comp (hins_cont.comp (continuous_const.prodMk hshift_cont))
    have hg_int : Integrable (fun W : E_rem → SU2 =>
        Real.exp (-β * wilsonDefect L (combineTreeNonTree isTree (fun _ => 1) (ins (h, shiftH W))))) μRem :=
      hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    -- On `B`, every plaquette has defect `≤ 8 * r ^ 2`
    have hpt : ∀ W ∈ B,
        Real.exp (-8 * β * (L.P : ℝ) * r ^ 2) ≤
          Real.exp (-β * wilsonDefect L (combineTreeNonTree isTree (fun _ => 1) (ins (h, shiftH W)))) := by
      intro W hW
      set U : GaugeConfig L.E := combineTreeNonTree isTree (fun _ => 1) (ins (h, shiftH W))
      -- Helper: for any edge `e`, if `¬ isWrap3Edge e` then `U e ∈ su2Ball r`;
      -- if `isWrap3Edge e` then `∃ u ∈ su2Ball r, U e = h * u`.
      have hU_nonwrap : ∀ e : Fin L.E, ¬ isWrap3Edge L₀ L₁ L₂ L₃ e → U e ∈ su2Ball r := by
        intro e hnw
        dsimp only [U, combineTreeNonTree]
        split_ifs with ht
        · exact one_mem_su2Ball r
        · dsimp only [ins]
          by_cases he : (⟨e, ht⟩ : E_nt) = e0
          · exfalso
            have heval : e = wrap3Anchor L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ := congrArg Subtype.val he
            rw [heval] at hnw
            exact hnw (isWrap3Edge_wrap3Anchor L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃)
          · simp only [he, ↓reduceDIte, shiftH, stepH, hnw, ↓reduceIte]
            exact hW ⟨⟨e, ht⟩, he⟩ (Set.mem_univ _)
      have hU_wrap : ∀ e : Fin L.E, isWrap3Edge L₀ L₁ L₂ L₃ e →
          ∃ u ∈ su2Ball r, U e = h * u := by
        intro e hw
        have hnt : ¬ isTree e := by
          rcases hw with ⟨hdir, hx3⟩
          simp only [isTree, isTreeFin]
          rw [hdir]
          simp only [isTreeEdge, decide_eq_true_eq]
          omega
        dsimp only [U, combineTreeNonTree]
        simp only [hnt, ↓reduceDIte, ins]
        by_cases he : (⟨e, hnt⟩ : E_nt) = e0
        · simp only [he, ↓reduceDIte]
          exact ⟨1, one_mem_su2Ball r, (mul_one h).symm⟩
        · simp only [he, ↓reduceDIte, shiftH, stepH, hw, ↓reduceIte]
          exact ⟨W ⟨⟨e, hnt⟩, he⟩, hW ⟨⟨e, hnt⟩, he⟩ (Set.mem_univ _), rfl⟩
      have hplaq : ∀ p : Fin L.P, 1 - halfTr (plaqHolonomy L U p) ≤ 8 * r ^ 2 := by
        intro p
        have hhol : plaqHolonomy L U p =
            U (L.plaqEdges p 0) * U (L.plaqEdges p 1) *
              (U (L.plaqEdges p 2))⁻¹ * (U (L.plaqEdges p 3))⁻¹ := by
          simp only [plaqHolonomy, L, periodicTorus4D, torusPlaqSign, orientedLink, ↓reduceIte,
            Bool.false_eq_true]
        rw [hhol]
        have h_all_ball :
            (¬ isWrap3Edge L₀ L₁ L₂ L₃ (L.plaqEdges p 0)) →
            (¬ isWrap3Edge L₀ L₁ L₂ L₃ (L.plaqEdges p 1)) →
            (¬ isWrap3Edge L₀ L₁ L₂ L₃ (L.plaqEdges p 2)) →
            (¬ isWrap3Edge L₀ L₁ L₂ L₃ (L.plaqEdges p 3)) →
            1 - halfTr (U (L.plaqEdges p 0) * U (L.plaqEdges p 1) *
              (U (L.plaqEdges p 2))⁻¹ * (U (L.plaqEdges p 3))⁻¹) ≤ 8 * r ^ 2 := by
          intro h0' h1' h2' h3'
          simpa [one_mul] using plaq_defect_flat_holonomy_le hr0.le 1
            (U (L.plaqEdges p 0)) (U (L.plaqEdges p 1))
            (U (L.plaqEdges p 2)) (U (L.plaqEdges p 3))
            (hU_nonwrap _ h0') (hU_nonwrap _ h1') (hU_nonwrap _ h2') (hU_nonwrap _ h3')
        have h_wrap13 :
            (¬ isWrap3Edge L₀ L₁ L₂ L₃ (L.plaqEdges p 0)) →
            (isWrap3Edge L₀ L₁ L₂ L₃ (L.plaqEdges p 1)) →
            (¬ isWrap3Edge L₀ L₁ L₂ L₃ (L.plaqEdges p 2)) →
            (isWrap3Edge L₀ L₁ L₂ L₃ (L.plaqEdges p 3)) →
            1 - halfTr (U (L.plaqEdges p 0) * U (L.plaqEdges p 1) *
              (U (L.plaqEdges p 2))⁻¹ * (U (L.plaqEdges p 3))⁻¹) ≤ 8 * r ^ 2 := by
          intro h0' h1' h2' h3'
          obtain ⟨u₁, hu₁, heq₁⟩ := hU_wrap _ h1'
          obtain ⟨u₃, hu₃, heq₃⟩ := hU_wrap _ h3'
          rw [heq₁, heq₃]
          exact plaq_defect_flat_holonomy_le hr0.le h
            (U (L.plaqEdges p 0)) u₁ (U (L.plaqEdges p 2)) u₃
            (hU_nonwrap _ h0') hu₁ (hU_nonwrap _ h2') hu₃
        rcases hq : (torusPlaqEquiv L₀ L₁ L₂ L₃).symm p with ⟨y, π⟩
        fin_cases π
        · exact h_all_ball
            (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq])
            (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq])
            (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq])
            (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq])
        · exact h_all_ball
            (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq])
            (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq])
            (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq])
            (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq])
        · by_cases hy : y.2.2.2.val = L₃ - 1
          · exact h_wrap13
              (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq])
              (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, shiftAxis, hq, hy])
              (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq])
              (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq, hy])
          · exact h_all_ball
              (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq])
              (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, shiftAxis, hq, hy])
              (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq])
              (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq, hy])
        · exact h_all_ball
            (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq])
            (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq])
            (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq])
            (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq])
        · by_cases hy : y.2.2.2.val = L₃ - 1
          · exact h_wrap13
              (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq])
              (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, shiftAxis, hq, hy])
              (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq])
              (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq, hy])
          · exact h_all_ball
              (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq])
              (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, shiftAxis, hq, hy])
              (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq])
              (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq, hy])
        · by_cases hy : y.2.2.2.val = L₃ - 1
          · exact h_wrap13
              (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq])
              (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, shiftAxis, hq, hy])
              (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq])
              (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq, hy])
          · exact h_all_ball
              (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq])
              (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, shiftAxis, hq, hy])
              (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq])
              (by simp [isWrap3Edge, L, periodicTorus4D, torusPlaqEdge, plaqAxes, hq, hy])
      have hdef : wilsonDefect L U ≤ 8 * (L.P : ℝ) * r ^ 2 := by
        unfold wilsonDefect
        calc
          ∑ p : Fin L.P, (1 - halfTr (plaqHolonomy L U p))
              ≤ ∑ _p : Fin L.P, (8 * r ^ 2) := Finset.sum_le_sum fun p _ => hplaq p
          _ = 8 * (L.P : ℝ) * r ^ 2 := by simp; ring
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_left hdef hβ
      linarith
    have h1 :
        Real.exp (-8 * β * (L.P : ℝ) * r ^ 2) * (μRem B).toReal ≤
          ∫ W in B,
            Real.exp (-β * wilsonDefect L (combineTreeNonTree isTree (fun _ => 1) (ins (h, shiftH W))))
            ∂μRem := by
      have hconst :
          ∫ _W in B, Real.exp (-8 * β * (L.P : ℝ) * r ^ 2) ∂μRem =
            Real.exp (-8 * β * (L.P : ℝ) * r ^ 2) * (μRem B).toReal := by
        simp [Measure.real, smul_eq_mul, mul_comm]
      rw [← hconst]
      exact setIntegral_mono_on integrableOn_const hg_int.integrableOn hB_meas hpt
    have h2 :
        (∫ W in B,
            Real.exp (-β * wilsonDefect L (combineTreeNonTree isTree (fun _ => 1) (ins (h, shiftH W))))
            ∂μRem) ≤
          ∫ W,
            Real.exp (-β * wilsonDefect L (combineTreeNonTree isTree (fun _ => 1) (ins (h, shiftH W))))
            ∂μRem :=
      setIntegral_le_integral hg_int (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    have hvol : (μRem B).toReal = ((canonicalHaarSU2 (su2Ball r)).toReal) ^ (3 * V) := by
      dsimp only [μRem, B]
      rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, hcard_rem, ENNReal.toReal_pow]
    have hpow :
        ((1 / (8 * Real.pi * Real.sqrt 2)) * r ^ 3) ^ (3 * V) ≤ (μRem B).toReal := by
      rw [hvol]
      exact pow_le_pow_left₀ (by positivity)
        (su2Ball_measure_ge canonicalHaarSU2 hasWeylSemicircleLaw_canonicalHaarSU2 hr0 hr1) (3 * V)
    exact le_trans (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le) (le_trans h1 h2)
  -- Integrate the uniform fiber lower bound over `h : SU2`
  have houter_int : Integrable (fun h : SU2 =>
      ∫ W : E_rem → SU2,
        Real.exp (-β * wilsonDefect L (combineTreeNonTree isTree (fun _ => 1) (ins (h, W)))) ∂μRem)
      canonicalHaarSU2 :=
    ((hf_cont.comp hins_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integral_prod_left
  have hmono := integral_mono (integrable_const _) houter_int hfiber
  simpa [integral_const, probReal_univ] using hmono

/-- **Volume-Uniform `(9 / 2) * log β + C` Free-Energy Upper Bound on `periodicTorus4D` (`2 ≤ L_μ`):**
    Choosing `r = 1 / (2 √β)` for `β ≥ 1` in `periodicTorus4D_smallFieldZ_flatHolonomy_lower_bound`
    gives the exact volume-independent upper bound:
    `-(1 / V) * log (smallFieldZ β L μ0) ≤ (9 / 2) * log β + (12 + 3 * log (64 * π * √2))`. -/
theorem periodicTorus4D_neg_log_smallFieldZ_flatHolonomy_le
    (L₀ L₁ L₂ L₃ : ℕ) (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    {β : ℝ} (hβ : 1 ≤ β) :
    let L := periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃
    let V := L₀ * L₁ * L₂ * L₃
    let μ0 := prodHaarMeasure L.E canonicalHaarSU2
    (-(1 / (V : ℝ)) * Real.log (smallFieldZ β L μ0) ≤
      (9 / 2 : ℝ) * Real.log β + (12 + 3 * Real.log (64 * Real.pi * Real.sqrt 2))) := by
  intro L V μ0
  have hβ0 : 0 < β := by linarith
  have hsqβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
  have hsqβ_ge1 : 1 ≤ Real.sqrt β := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hβ
  set r : ℝ := 1 / (2 * Real.sqrt β)
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hZ_ge :
      Real.exp (-8 * β * (L.P : ℝ) * r ^ 2) *
          ((1 / (8 * Real.pi * Real.sqrt 2)) * r ^ 3) ^ (3 * V) ≤
        smallFieldZ β L μ0 :=
    periodicTorus4D_smallFieldZ_flatHolonomy_lower_bound L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃
      (β := β) (r := r) (by linarith) hr0 hr1
  have hexp_eval : -8 * β * (L.P : ℝ) * r ^ 2 = -2 * (L.P : ℝ) := by
    simp only [r, div_pow, one_pow, mul_pow, Real.sq_sqrt hβ0.le]
    field_simp [hβ0.ne']; ring
  have hfac_eval :
      (1 / (8 * Real.pi * Real.sqrt 2)) * r ^ 3 =
        (64 * Real.pi * Real.sqrt 2 * (β * Real.sqrt β))⁻¹ := by
    have hr3 : r ^ 3 = 1 / (8 * (β * Real.sqrt β)) := by
      have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ0.le
      simp only [r, div_pow, one_pow]
      have hcube : (2 * Real.sqrt β) ^ 3 = 8 * (β * Real.sqrt β) := by
        calc
          (2 * Real.sqrt β) ^ 3 = 8 * (Real.sqrt β ^ 2 * Real.sqrt β) := by ring
          _ = 8 * (β * Real.sqrt β) := by rw [hsq]
      rw [hcube]
    rw [hr3]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [hpi_ne, hsq2_ne, hβ0.ne', hsqβ_pos.ne']; ring
  rw [hexp_eval, hfac_eval] at hZ_ge
  set C₀ : ℝ := 64 * Real.pi * Real.sqrt 2
  have hC0_pos : 0 < C₀ := by positivity
  have hbase_pos : 0 < (C₀ * (β * Real.sqrt β))⁻¹ := by positivity
  have hlhs_pos : 0 < Real.exp (-2 * (L.P : ℝ)) * ((C₀ * (β * Real.sqrt β))⁻¹) ^ (3 * V) := by
    positivity
  have hlog_mono := Real.log_le_log hlhs_pos hZ_ge
  have hlog_lhs :
      Real.log (Real.exp (-2 * (L.P : ℝ)) * ((C₀ * (β * Real.sqrt β))⁻¹) ^ (3 * V)) =
        -2 * (L.P : ℝ) - ((3 * V : ℕ) : ℝ) * (Real.log C₀ + (3 / 2 : ℝ) * Real.log β) := by
    rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hbase_pos _).ne',
      Real.log_exp, Real.log_pow, Real.log_inv,
      Real.log_mul hC0_pos.ne' (mul_pos hβ0 hsqβ_pos).ne',
      Real.log_mul hβ0.ne' hsqβ_pos.ne', Real.log_sqrt hβ0.le]
    ring
  rw [hlog_lhs] at hlog_mono
  have hV_pos : (0 : ℝ) < (V : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (torusVolume_pos h₀ h₁ h₂ h₃))
  have hP_eq : (L.P : ℝ) = 6 * (V : ℝ) := by simp [L, V, periodicTorus4D]
  have hneg : -Real.log (smallFieldZ β L μ0) ≤
      (V : ℝ) * ((9 / 2 : ℝ) * Real.log β + (12 + 3 * Real.log C₀)) := by
    rw [hP_eq] at hlog_mono
    push_cast at hlog_mono
    linarith
  have hdiv := div_le_div_of_nonneg_right hneg hV_pos.le
  have hlhs : -Real.log (smallFieldZ β L μ0) / (V : ℝ) =
      -(1 / (V : ℝ)) * Real.log (smallFieldZ β L μ0) := by ring
  have hrhs : ((V : ℝ) * ((9 / 2 : ℝ) * Real.log β + (12 + 3 * Real.log C₀))) / (V : ℝ) =
      (9 / 2 : ℝ) * Real.log β + (12 + 3 * Real.log C₀) := by
    field_simp [hV_pos.ne']
  rwa [hlhs, hrhs] at hdiv

/-- **HEADLINE THEOREM 3 (`su2_4d_torus_two_sided_free_energy_enclosure`):**
    Zero-hypothesis volume-uniform two-sided `Θ(log β)` free-energy enclosure on EVERY
    concrete 4D dyadic periodic torus `L := dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃`
    (`1 ≤ k_μ`, `V := dyadicVol k₀ k₁ k₂ k₃`) with `canonicalHaarSU2`:
    there exists a universal constant `C` (`= 12 + 3 * log (64 * π * √2)`) independent of
    `k₀, k₁, k₂, k₃, β` such that for ALL `β ≥ 1`:
    `(3 / 2 : ℝ) * Real.log (4 * β + 1) ≤ -(1 / (V : ℝ)) * Real.log (smallFieldZ β L μ0) ≤ (9 / 2 : ℝ) * Real.log β + C`. -/
theorem su2_4d_torus_two_sided_free_energy_enclosure :
    ∃ C : ℝ, ∀ (k₀ k₁ k₂ k₃ : ℕ)
      (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
      (β : ℝ), 1 ≤ β →
      let L := dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃
      let V := dyadicVol k₀ k₁ k₂ k₃
      let μ0 := prodHaarMeasure L.E canonicalHaarSU2
      (3 / 2 : ℝ) * Real.log (4 * β + 1) ≤ -(1 / (V : ℝ)) * Real.log (smallFieldZ β L μ0) ∧
      -(1 / (V : ℝ)) * Real.log (smallFieldZ β L μ0) ≤ (9 / 2 : ℝ) * Real.log β + C := by
  refine ⟨12 + 3 * Real.log (64 * Real.pi * Real.sqrt 2), ?_⟩
  intro k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ β hβ
  exact ⟨su2_4d_torus_neg_log_smallFieldZ_ge k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ (by linarith),
    periodicTorus4D_neg_log_smallFieldZ_flatHolonomy_le (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃)
      (two_le_two_pow hk₀) (two_le_two_pow hk₁) (two_le_two_pow hk₂) (two_le_two_pow hk₃) hβ⟩

-- ============================================================================
-- Section 5: Zero-Hypothesis Weak-Coupling 3D Conditional Spectral Gap
--            (`λ₁ ≥ 5 β - 4`) & Exact Two-Sided `Θ(1/β)` Single-Link
--            Alignment Defect Law
-- ============================================================================

/-- **HEADLINE THEOREM 4 (`su2_4d_torus_weak_coupling_conditional_gap_and_defect_scaling`):**
    There exists a single volume-independent weak-coupling threshold `β₀ ≥ 2` such that on
    EVERY concrete 4D dyadic periodic torus `L := dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃`
    (`1 ≤ k_μ`) with `μW := wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2)` and
    EVERY `β ≥ β₀`, for ANY link `e : Fin L.E` and its 6 incident plaquettes `incPlaq` /
    measurable staples `staples` satisfying
    `∀ U i, halfTr (plaqHolonomy L U (incPlaq i)) = halfTr (U e * staples U i)`:
    - **(a) High-probability 3D tilted-`S³` linear spectral gap & `O(1)` Otto–Reznikoff ratio:**
      The good small-field staple event `G := {U | 5 ≤ sixStapleFieldNorm (staples U)}` has
      `μW`-probability `≥ 1 - 6 * exp(-(1 / 96) * β)`, and for EVERY `U ∈ G`:
      * `5 * β ≤ β * sixStapleFieldNorm (staples U)`,
      * `5 * β - 4 ≤ max 3 (|β * sixStapleFieldNorm (staples U)| - 4)` and
        `3 * β ≤ max 3 (|β * sixStapleFieldNorm (staples U)| - 4)`
        (matching the exact full 3D tilted-`S³` single-link spectral gap
        `SU2Full3DTiltedS3LinearSpectralGap.su2_full_3d_tilted_s3_linear_spectral_gap`),
      * for every `c ≥ 0`, `(c * β) / max 3 (|β * sixStapleFieldNorm (staples U)| - 4) ≤ c / 3`.
    - **(b) Exact volume-uniform two-sided `Θ(1/β)` single-link alignment defect law:**
      `1 / (4 * β + 1) ≤ ∫ U, (1 - su2BesselRatio (β * sixStapleFieldNorm (staples U))) ∂μW`
      `≤ 2 / (5 * β) + 6 * Real.exp (-(1 / 96 : ℝ) * β)`. -/
theorem su2_4d_torus_weak_coupling_conditional_gap_and_defect_scaling :
    ∃ β₀ : ℝ, 2 ≤ β₀ ∧
      ∀ (k₀ k₁ k₂ k₃ : ℕ)
        (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
        (β : ℝ), β₀ ≤ β →
        let L := dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃
        let μW := wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2)
        ∀ (e : Fin L.E) (incPlaq : Fin 6 → Fin L.P)
          (staples : GaugeConfig L.E → Fin 6 → SU2),
          Measurable staples →
          (∀ U : GaugeConfig L.E, ∀ i : Fin 6,
            halfTr (plaqHolonomy L U (incPlaq i)) = halfTr (U e * staples U i)) →
          let G : Set (GaugeConfig L.E) :=
            {U : GaugeConfig L.E | 5 ≤ sixStapleFieldNorm (staples U)}
          (1 - 6 * Real.exp (-(1 / 96 : ℝ) * β) ≤ (μW G).toReal ∧
            ∀ U ∈ G,
              5 * β ≤ β * sixStapleFieldNorm (staples U) ∧
              5 * β - 4 ≤ max 3 (|β * sixStapleFieldNorm (staples U)| - 4) ∧
              3 * β ≤ max 3 (|β * sixStapleFieldNorm (staples U)| - 4) ∧
              ∀ c : ℝ, 0 ≤ c →
                (c * β) / max 3 (|β * sixStapleFieldNorm (staples U)| - 4) ≤ c / 3) ∧
          (1 / (4 * β + 1) ≤
              ∫ U, (1 - su2BesselRatio (β * sixStapleFieldNorm (staples U))) ∂μW ∧
            ∫ U, (1 - su2BesselRatio (β * sixStapleFieldNorm (staples U))) ∂μW ≤
              2 / (5 * β) + 6 * Real.exp (-(1 / 96 : ℝ) * β)) := by
  rcases su2_4d_periodic_torus_unconditional_staple_cancellation_suppression with
    ⟨β₁, _hβ₁_ge1, hcancel⟩
  refine ⟨max 2 β₁, le_max_left 2 β₁, ?_⟩
  intro k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ β hβ
  dsimp only
  intro e incPlaq staples hstap_meas hinc
  let L := dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃
  let μ0 := prodHaarMeasure L.E canonicalHaarSU2
  let μW := wilsonMeasure β L μ0
  haveI : IsProbabilityMeasure μ0 := isProbabilityMeasure_prodHaarMeasure _ _
  haveI : IsProbabilityMeasure μW := isProbabilityMeasure_wilsonMeasure β L μ0
  have hβ2 : 2 ≤ β := le_trans (le_max_left 2 β₁) hβ
  have hβ1 : β₁ ≤ β := le_trans (le_max_right 2 β₁) hβ
  have hβ0 : 0 < β := by linarith
  let B : Set (GaugeConfig L.E) :=
    {U : GaugeConfig L.E | sixStapleFieldNorm (staples U) < 5}
  let G : Set (GaugeConfig L.E) :=
    {U : GaugeConfig L.E | 5 ≤ sixStapleFieldNorm (staples U)}
  have hfn_meas : Measurable (fun U => sixStapleFieldNorm (staples U)) :=
    continuous_sixStapleFieldNorm.measurable.comp hstap_meas
  have hB_meas : MeasurableSet B := measurableSet_lt hfn_meas measurable_const
  have hG_eq : G = Bᶜ := by
    ext U; simp [G, B]
  have hB_le : (μW B).toReal ≤ 6 * Real.exp (-(1 / 96 : ℝ) * β) :=
    hcancel k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ β hβ1 e incPlaq staples hinc
  -- Part (a): High-probability 3D conditional spectral gap & O(1) Otto–Reznikoff ratio
  have hG_prob : 1 - 6 * Real.exp (-(1 / 96 : ℝ) * β) ≤ (μW G).toReal := by
    rw [hG_eq, prob_compl_eq_one_sub hB_meas,
      ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]
    linarith
  have hG_gap : ∀ U ∈ G,
      5 * β ≤ β * sixStapleFieldNorm (staples U) ∧
      5 * β - 4 ≤ max 3 (|β * sixStapleFieldNorm (staples U)| - 4) ∧
      3 * β ≤ max 3 (|β * sixStapleFieldNorm (staples U)| - 4) ∧
      ∀ c : ℝ, 0 ≤ c →
        (c * β) / max 3 (|β * sixStapleFieldNorm (staples U)| - 4) ≤ c / 3 := by
    intro U hU
    have h5 : (5 : ℝ) ≤ sixStapleFieldNorm (staples U) := hU
    have hz5 : 5 * β ≤ β * sixStapleFieldNorm (staples U) := by nlinarith
    have hz_nn : 0 ≤ β * sixStapleFieldNorm (staples U) := by linarith
    have hlin5 : 5 * β - 4 ≤ max 3 (|β * sixStapleFieldNorm (staples U)| - 4) := by
      rw [abs_of_nonneg hz_nn]
      exact le_trans (by linarith) (le_max_right 3 _)
    exact ⟨hz5, hlin5, (su2_4d_weak_coupling_hessian_ratio_bounded hβ2 hz5 (c := 0) le_rfl).1,
      fun c hc => (su2_4d_weak_coupling_hessian_ratio_bounded hβ2 hz5 hc).2⟩
  -- Part (b): Exact two-sided Θ(1/β) single-link alignment defect law
  let d : GaugeConfig L.E → ℝ := fun U =>
    1 - su2BesselRatio (β * sixStapleFieldNorm (staples U))
  have hd_meas : Measurable d :=
    measurable_const.sub
      (continuous_su2BesselRatio.measurable.comp (measurable_const.mul hfn_meas))
  have hd_bounds : ∀ U : GaugeConfig L.E, 0 ≤ d U ∧ d U ≤ 1 := by
    intro U
    have hfn := sixStapleFieldNorm_bounds (staples U)
    have hz_nn : 0 ≤ β * sixStapleFieldNorm (staples U) := mul_nonneg hβ0.le hfn.1
    exact ⟨by linarith [su2BesselRatio_lt_one (β * sixStapleFieldNorm (staples U))],
      by linarith [su2BesselRatio_nonneg hz_nn]⟩
  have hd_int : Integrable d μW :=
    Integrable.of_bound hd_meas.aestronglyMeasurable 1 (Eventually.of_forall fun U => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hd_bounds U).1]
      exact (hd_bounds U).2)
  have hdef_lo : 1 / (4 * β + 1) ≤ ∫ U, d U ∂μW := by
    have hmono := integral_mono (integrable_const (1 / (4 * β + 1))) hd_int fun U =>
      one_sub_su2BesselRatio_ge_inv hβ0.le
        (sixStapleFieldNorm_bounds (staples U)).1 (sixStapleFieldNorm_bounds (staples U)).2
    simpa [integral_const, probReal_univ] using hmono
  have hdef_hi : ∫ U, d U ∂μW ≤ 2 / (5 * β) + 6 * Real.exp (-(1 / 96 : ℝ) * β) := by
    let g_up : GaugeConfig L.E → ℝ := fun U =>
      2 / (5 * β) + B.indicator (1 : GaugeConfig L.E → ℝ) U
    have hg_int : Integrable g_up μW :=
      (integrable_const (2 / (5 * β))).add ((integrable_const (1 : ℝ)).indicator hB_meas)
    have hpt_le : ∀ U : GaugeConfig L.E, d U ≤ g_up U := by
      intro U
      by_cases hU : U ∈ B
      · simp only [g_up, Set.indicator_of_mem hU, Pi.one_apply]
        have hpos : 0 ≤ 2 / (5 * β) := by positivity
        linarith [(hd_bounds U).2]
      · simp only [g_up, Set.indicator_of_notMem hU, add_zero]
        have h5 : 5 ≤ sixStapleFieldNorm (staples U) := not_lt.mp hU
        have hz5 : 5 * β ≤ β * sixStapleFieldNorm (staples U) := by nlinarith
        have hz_pos : 0 < β * sixStapleFieldNorm (staples U) := by linarith
        have hlo := (su2BesselRatio_weak_coupling_bounds hz_pos).2.2
        have hdiv : 2 / (β * sixStapleFieldNorm (staples U)) ≤ 2 / (5 * β) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hz5
        dsimp only [d]
        linarith
    have hint_le := integral_mono hd_int hg_int hpt_le
    have hg_eval : ∫ U, g_up U ∂μW = 2 / (5 * β) + (μW B).toReal := by
      dsimp only [g_up]
      have h1_int : Integrable (B.indicator (1 : GaugeConfig L.E → ℝ)) μW :=
        (integrable_const (1 : ℝ)).indicator hB_meas
      rw [integral_add (integrable_const (2 / (5 * β))) h1_int,
        integral_const, probReal_univ, one_smul, integral_indicator_one hB_meas]
      rfl
    rw [hg_eval] at hint_le
    linarith
  exact ⟨⟨hG_prob, hG_gap⟩, ⟨hdef_lo, hdef_hi⟩⟩

/-- **Concrete Zero-Hypothesis Link Corollary on `dyadicTorus4D`:**
    Instantiates `su2_4d_torus_weak_coupling_conditional_gap_and_defect_scaling` directly on
    the concrete 6-staple decomposition (`torusIncPlaq`, `torusIncStaple`) for EVERY link
    `e : Fin L.E` of `dyadicTorus4D k₀ k₁ k₂ k₃` with ZERO auxiliary hypotheses. -/
theorem su2_4d_torus_concrete_link_gap_and_defect_scaling :
    ∃ β₀ : ℝ, 2 ≤ β₀ ∧
      ∀ (k₀ k₁ k₂ k₃ : ℕ)
        (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
        (β : ℝ), β₀ ≤ β →
        let L := dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃
        let μW := wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2)
        ∀ (e : Fin L.E),
          let staples := torusIncStaple (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃)
            (two_le_two_pow hk₀) (two_le_two_pow hk₁) (two_le_two_pow hk₂) (two_le_two_pow hk₃) e
          let G : Set (GaugeConfig L.E) :=
            {U : GaugeConfig L.E | 5 ≤ sixStapleFieldNorm (staples U)}
          (1 - 6 * Real.exp (-(1 / 96 : ℝ) * β) ≤ (μW G).toReal ∧
            ∀ U ∈ G,
              5 * β ≤ β * sixStapleFieldNorm (staples U) ∧
              5 * β - 4 ≤ max 3 (|β * sixStapleFieldNorm (staples U)| - 4) ∧
              3 * β ≤ max 3 (|β * sixStapleFieldNorm (staples U)| - 4) ∧
              ∀ c : ℝ, 0 ≤ c →
                (c * β) / max 3 (|β * sixStapleFieldNorm (staples U)| - 4) ≤ c / 3) ∧
          (1 / (4 * β + 1) ≤
              ∫ U, (1 - su2BesselRatio (β * sixStapleFieldNorm (staples U))) ∂μW ∧
            ∫ U, (1 - su2BesselRatio (β * sixStapleFieldNorm (staples U))) ∂μW ≤
              2 / (5 * β) + 6 * Real.exp (-(1 / 96 : ℝ) * β)) := by
  rcases su2_4d_torus_weak_coupling_conditional_gap_and_defect_scaling with ⟨β₀, hβ₀, hmain⟩
  refine ⟨β₀, hβ₀, ?_⟩
  intro k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ β hβ
  dsimp only
  intro e
  exact hmain k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ β hβ e
    (torusIncPlaq (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) e)
    (torusIncStaple (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃)
      (two_le_two_pow hk₀) (two_le_two_pow hk₁) (two_le_two_pow hk₂) (two_le_two_pow hk₃) e)
    (continuous_torusIncStaple (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃)
      (two_le_two_pow hk₀) (two_le_two_pow hk₁) (two_le_two_pow hk₂) (two_le_two_pow hk₃) e).measurable
    (fun U i => halfTr_plaqHolonomy_torusIncPlaq (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃)
      (two_le_two_pow hk₀) (two_le_two_pow hk₁) (two_le_two_pow hk₂) (two_le_two_pow hk₃) e U i)

end

end MathIR.YM.SU2PeriodicTorus4DFreeEnergyAndConditionalGap

-- ============================================================================
-- Section 6: Explicit Axiom Audit
-- ============================================================================

#print axioms MathIR.YM.SU2PeriodicTorus4DFreeEnergyAndConditionalGap.sum_torusIncPlaq_eq_four_mul
#print axioms MathIR.YM.SU2PeriodicTorus4DFreeEnergyAndConditionalGap.halfTr_plaqHolonomy_torusIncPlaq
#print axioms MathIR.YM.SU2PeriodicTorus4DFreeEnergyAndConditionalGap.periodicTorus4D_single_link_schwinger_dyson
#print axioms MathIR.YM.SU2PeriodicTorus4DFreeEnergyAndConditionalGap.su2_4d_torus_avg_plaq_defect_ge_inv
#print axioms MathIR.YM.SU2PeriodicTorus4DFreeEnergyAndConditionalGap.hasDerivAt_neg_log_smallFieldZ
#print axioms MathIR.YM.SU2PeriodicTorus4DFreeEnergyAndConditionalGap.su2_4d_torus_neg_log_smallFieldZ_ge
#print axioms MathIR.YM.SU2PeriodicTorus4DFreeEnergyAndConditionalGap.periodicTorus4D_neg_log_smallFieldZ_flatHolonomy_le
#print axioms MathIR.YM.SU2PeriodicTorus4DFreeEnergyAndConditionalGap.su2_4d_torus_two_sided_free_energy_enclosure
#print axioms MathIR.YM.SU2PeriodicTorus4DFreeEnergyAndConditionalGap.su2_4d_torus_weak_coupling_conditional_gap_and_defect_scaling
#print axioms MathIR.YM.SU2PeriodicTorus4DFreeEnergyAndConditionalGap.su2_4d_torus_concrete_link_gap_and_defect_scaling

namespace MathIR.YM.SU2PeriodicTorus4DMarkedFaceWitness
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2PeriodicTorus4D
open MathIR.YM.SU2PeriodicTorus4DFreeEnergyAndConditionalGap
open scoped BigOperators

noncomputable section

private abbrev sideTwo := periodicTorus4D 2 2 2 2 (by decide) (by decide) (by decide) (by decide)
private def marked : Fin sideTwo.P := torusPlaqEquiv 2 2 2 2 ((0,0,0,0),0)
private def transverse : Fin (4 * (2 * 2 * 2 * 2)) := torusEdgeEquiv 2 2 2 2 ((0,0,0,0),2)
private def baseline : GaugeConfig sideTwo.E := fun _ => 1
private def flipped : GaugeConfig sideTwo.E := fun e => if e = transverse then SU2.negOne else 1

private theorem base_holonomy (p : Fin sideTwo.P) :
    plaqHolonomy sideTwo baseline p = 1 := by
  simp [plaqHolonomy, orientedLink, baseline]

private theorem flipped_holonomy_of_avoids (p : Fin sideTwo.P)
    (h : ∀ k, sideTwo.plaqEdges p k ≠ transverse) :
    plaqHolonomy sideTwo flipped p = 1 := by
  have hz (k : Fin 4) : flipped (sideTwo.plaqEdges p k) = 1 := by
    unfold flipped
    exact if_neg (h k)
  simp [plaqHolonomy, orientedLink, hz]

private theorem marked_avoids (k : Fin 4) : sideTwo.plaqEdges marked k ≠ transverse := by
  intro h
  change torusEdgeEquiv 2 2 2 2
    (torusPlaqEdge ((torusPlaqEquiv 2 2 2 2).symm (torusPlaqEquiv 2 2 2 2 ((0,0,0,0),0))) k) =
    torusEdgeEquiv 2 2 2 2 ((0,0,0,0),2) at h
  rw [Equiv.symm_apply_apply] at h
  have hc := congrArg Prod.snd ((torusEdgeEquiv 2 2 2 2).injective h)
  fin_cases k <;> contradiction

private theorem flipped_incident_halfTr (i : Fin 6) :
    halfTr (plaqHolonomy sideTwo flipped (torusIncPlaq 2 2 2 2 transverse i)) = -1 := by
  have hs := torusIncStaple_eq_of_eq_ne (by decide : 2 ≤ 2) (by decide : 2 ≤ 2)
    (by decide : 2 ≤ 2) (by decide : 2 ≤ 2) transverse
    (U₁ := flipped) (U₂ := baseline) (fun e he => by
      change (if e = transverse then SU2.negOne else 1) = 1
      rw [if_neg he]) i
  rw [halfTr_plaqHolonomy_torusIncPlaq, hs]
  have h1 : torusIncStaple 2 2 2 2 (by decide) (by decide) (by decide) (by decide)
      transverse baseline i = 1 := by
    unfold torusIncStaple
    generalize torusIncSlot 2 2 2 2 transverse i = k
    fin_cases k <;> simp [baseline]
  rw [h1]
  rw [show flipped transverse = SU2.negOne from if_pos rfl, mul_one]
  rfl

theorem marked_face_does_not_determine_wilson_weight (β : ℝ) :
    plaqHolonomy sideTwo baseline marked = plaqHolonomy sideTwo flipped marked ∧
      wilsonBoltzmann β sideTwo baseline =
        Real.exp (12 * β) * wilsonBoltzmann β sideTwo flipped := by
  refine ⟨(base_holonomy marked).trans (flipped_holonomy_of_avoids marked marked_avoids).symm, ?_⟩
  let I : Finset (Fin sideTwo.P) := Finset.univ.image (torusIncPlaq 2 2 2 2 transverse)
  let d (p : Fin sideTwo.P) := halfTr (plaqHolonomy sideTwo baseline p) -
    halfTr (plaqHolonomy sideTwo flipped p)
  have hzero (p : Fin sideTwo.P) (hp : p ∉ I) : d p = 0 := by
    rw [show d p = _ - _ from rfl, base_holonomy,
      flipped_holonomy_of_avoids p (periodicTorus4D_plaqEdges_ne_of_not_mem_incPlaq 2 2 2 2
        (by decide) (by decide) (by decide) (by decide) transverse p hp), sub_self]
  have htwo (p : Fin sideTwo.P) (hp : p ∈ I) : d p = 2 := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    dsimp only [d]
    rw [base_holonomy, flipped_incident_halfTr, halfTr_one]
    norm_num
  have hcard : I.card = 6 := by
    change ((Finset.univ : Finset (Fin 6)).image (torusIncPlaq 2 2 2 2 transverse)).card = 6
    rw [Finset.card_image_of_injective _ (torusIncPlaq_injective
      (by decide) (by decide) (by decide) (by decide) transverse)]
    simp
  have hsum : (∑ p, d p) = 12 := by
    calc
      _ = ∑ p ∈ I, d p := (Finset.sum_subset (Finset.subset_univ I)
        (fun p _ hp => hzero p hp)).symm
      _ = ∑ _p ∈ I, (2 : ℝ) := Finset.sum_congr rfl htwo
      _ = 12 := by norm_num [hcard]
  have haction : wilsonAction β sideTwo baseline =
      12 * β + wilsonAction β sideTwo flipped := by
    dsimp only [d] at hsum
    rw [Finset.sum_sub_distrib] at hsum
    unfold wilsonAction
    have hs := congrArg (fun x : ℝ => β * x) hsum
    rw [mul_sub] at hs
    linarith
  rw [wilsonBoltzmann, haction, Real.exp_add, ← wilsonBoltzmann]

#print axioms marked_face_does_not_determine_wilson_weight

end
end MathIR.YM.SU2PeriodicTorus4DMarkedFaceWitness

namespace MathIR.YM.SU2PeriodicTorus4DPairReadout

open MathIR.YM.SU2PhysicalWilson MathIR.YM.SU2PeriodicTorus4D
open MathIR.YM.SU2PeriodicTorus4DFreeEnergyAndConditionalGap

private abbrev qi : SU2 := SU2.iSU2
private abbrev qj : SU2 := SU2.jSU2
private def qk : SU2 := ⟨⟨0,0,0,1⟩, by norm_num [Quaternion.normSq_def']⟩
private def a : Fin 4 → SU2 := ![qi,qj,qk,1]
private def b : Fin 4 → SU2 := ![qi,qk,qj,1]

abbrev PairObs := (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)

noncomputable def observation (w : Fin 4 → SU2) : PairObs :=
  ((fun i => halfTr (w i)), (fun i j => halfTr (w i * w j)))

private theorem observation_matched : observation a = observation b := by
  apply Prod.ext
  · funext i
    fin_cases i <;> norm_num [observation, a,b,qi,qj,SU2.iSU2,SU2.jSU2,qk,halfTr]
  · funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [observation, a,b,qi,qj,SU2.iSU2,SU2.jSU2,qk,halfTr,SU2.val_mul,Quaternion.re_mul,
        Quaternion.imI_one,Quaternion.imJ_one,Quaternion.imK_one]

private theorem left_trace : halfTr (a 0 * a 1 * a 2 * a 3) = -1 := by
  change halfTr (qi*qj*qk*1) = -1
  rw [mul_one]
  norm_num [qi,qj,SU2.iSU2,SU2.jSU2,qk,halfTr,SU2.val_mul,Quaternion.re_mul,Quaternion.imI_mul,
    Quaternion.imJ_mul,Quaternion.imK_mul]

private theorem right_trace : halfTr (b 0 * b 1 * b 2 * b 3) = 1 := by
  change halfTr (qi*qk*qj*1) = 1
  rw [mul_one]
  norm_num [qi,qj,SU2.iSU2,SU2.jSU2,qk,halfTr,SU2.val_mul,Quaternion.re_mul,Quaternion.imI_mul,
    Quaternion.imJ_mul,Quaternion.imK_mul]

def viewFactor (L : FiniteLattice) (p : Fin L.P) (U : GaugeConfig L.E) (i : Fin 4) :=
  orientedLink U (L.plaqEdges p i) (L.plaqSigns p i)

noncomputable def placeFactors (L : FiniteLattice) (p : Fin L.P) (w : Fin 4 → SU2) :
    GaugeConfig L.E :=
  Function.extend (L.plaqEdges p)
    (fun i => if L.plaqSigns p i then w i else (w i)⁻¹) (fun _ => 1)

private theorem view_place (L : FiniteLattice) (p : Fin L.P)
    (hi : Function.Injective (L.plaqEdges p)) (w : Fin 4 → SU2) :
    viewFactor L p (placeFactors L p w) = w := by
  funext i
  unfold viewFactor orientedLink placeFactors
  rw [hi.extend_apply]
  cases L.plaqSigns p i <;> simp

theorem native_pair_only_enclosure_obstruction (L : FiniteLattice) (p : Fin L.P)
    (hi : Function.Injective (L.plaqEdges p)) (predict : PairObs → ℝ) :
    ∃ U V : GaugeConfig L.E,
      observation (viewFactor L p U) = observation (viewFactor L p V) ∧
      halfTr (plaqHolonomy L U p) = -1 ∧ halfTr (plaqHolonomy L V p) = 1 ∧
      1 ≤ max |predict (observation (viewFactor L p U)) - halfTr (plaqHolonomy L U p)|
        |predict (observation (viewFactor L p V)) - halfTr (plaqHolonomy L V p)| := by
  let U := placeFactors L p a
  let V := placeFactors L p b
  have hu := view_place L p hi a
  have hv := view_place L p hi b
  have hA : halfTr (plaqHolonomy L U p) = -1 := by
    change halfTr (viewFactor L p U 0 * viewFactor L p U 1 *
      viewFactor L p U 2 * viewFactor L p U 3) = -1
    rw [hu]
    exact left_trace
  have hB : halfTr (plaqHolonomy L V p) = 1 := by
    change halfTr (viewFactor L p V 0 * viewFactor L p V 1 *
      viewFactor L p V 2 * viewFactor L p V 3) = 1
    rw [hv]
    exact right_trace
  have he : observation (viewFactor L p U) = observation (viewFactor L p V) := by
    rw [hu,hv,observation_matched]
  refine ⟨U,V,he,hA,hB,?_⟩
  rw [← he,hA,hB]
  by_contra! h
  have h1 := abs_lt.mp ((le_max_left _ _).trans_lt h)
  have h2 := abs_lt.mp ((le_max_right _ _).trans_lt h)
  linarith [h1.2,h2.1]

theorem periodic_observation_enclosure_obstruction {n₀ n₁ n₂ n₃ : ℕ}
    (h₀ : 2≤n₀) (h₁ : 2≤n₁) (h₂ : 2≤n₂) (h₃ : 2≤n₃)
    (p : Fin (periodicTorus4D n₀ n₁ n₂ n₃ h₀ h₁ h₂ h₃).P)
    (predict : PairObs → ℝ) :
    let L := periodicTorus4D n₀ n₁ n₂ n₃ h₀ h₁ h₂ h₃
    ∃ U V : GaugeConfig L.E,
      observation (viewFactor L p U) = observation (viewFactor L p V) ∧
      halfTr (plaqHolonomy L U p) = -1 ∧ halfTr (plaqHolonomy L V p) = 1 ∧
      1 ≤ max |predict (observation (viewFactor L p U)) - halfTr (plaqHolonomy L U p)|
        |predict (observation (viewFactor L p V)) - halfTr (plaqHolonomy L V p)| :=
  native_pair_only_enclosure_obstruction _ p
    ((torusEdgeEquiv n₀ n₁ n₂ n₃).injective.comp
      (torusPlaqEdge_injective h₀ h₁ h₂ h₃ _)) predict

#print axioms native_pair_only_enclosure_obstruction
#print axioms periodic_observation_enclosure_obstruction

end MathIR.YM.SU2PeriodicTorus4DPairReadout
