/-
  MathIR/YM/SU2WindingPolyakovTerminalDiagnosticBridge.lean
  ---------------------------------------------------------
  Winding Spatial Polyakov-Loop Terminal Diagnostic on Actual 4D SU(2) Wilson
  Slice Transfer (`seq 4023` / `seq 4032`, Lean 4.32.0):

  Instantiates the winding spatial Polyakov-loop terminal diagnostic directly on the
  actual 4D SU(2) Wilson slice transfer operator (`CanonicalTransferOperatorVacuum`,
  `PrincipalEigenpair`, `groundStateMeasure`, `doobMarkovOp`) and the literal
  non-Abelian straight-link spatial block map (`spatialBlockMap b L'`,
  `SU2WilsonNestedBlockingInstantiationBridge`).

  What IS formally proved (all KERNEL-CHECKED, zero `sorry`, zero `admit`, zero `axiom`,
  zero `native_decide`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]`):

  1. **Section 1 — Adjoint & Spin-2 Characters on `SU(2)`, Gauge Invariance, & Exact
     Non-Abelian Coarse-Measurability:**
     - `su2AdjChar U := 4 * (halfReTr U)^2 - 1` (`χ₁`) and
       `su2Spin2Char U := 16 * (halfReTr U)^4 - 12 * (halfReTr U)^2 + 1` (`χ₂`).
     - Exact Clebsch–Gordan identity `su2AdjChar_sq : χ₁(U)² = 1 + χ₁(U) + χ₂(U)`,
       exact bounds (`-1 ≤ χ₁(U) ≤ 3`, `-5/4 ≤ χ₂(U) ≤ 5`: `su2AdjChar_mem_Icc`,
       `su2Spin2Char_mem_Icc`), and exact conjugation invariance (`su2AdjChar_conj`,
       `su2Spin2Char_conj`). (`ℤ₂` center-evenness of `χ₁` is immediate from the even polynomial
       in `halfReTr`; no separate lemma is stated in this file.)
     - Winding Polyakov adjoint & spin-2 observables `windingAdjObs L d` and `windingSpin2Obs L d`
       on `originPolyakov L d U = segProd U (0, 0, 0) d L`, with **exact 3D spatial gauge
       invariance** (`windingAdjObs_gaugeInvariant`, `windingSpin2Obs_gaugeInvariant`).
     - **Exact non-Abelian coarse-measurability (`windingAdjObs_measurable_coarse`):**
       From `originPolyakov_spatialBlockMap b L' d U`, `windingAdjObs (b * L') d U =
       windingAdjObs L' d (spatialBlockMap b L' U)` identically for EVERY `b ≥ 1, L' ≥ 1`.
       Hence `windingAdjObs (b * L') d` is **literally measurable w.r.t. the actual
       non-Abelian straight-link coarse σ-field** `MeasurableSpace.comap (spatialBlockMap b L') inferInstance`
       (zero projection error: `Π_coarse (χ₁ ∘ W_0) = χ₁ ∘ W_0` identically!).

  2. **Section 2 — Exact Three-Moment Variance & `k`-Step Transfer Dissipation on the
     Actual Stationary SU(2) Wilson Slice Law (`PrincipalEigenpair E`):**
     - Attaching the selected phase `E : PrincipalEigenpair (spatialTorus3D L) β`
       (`groundStateMeasure E` and `k`-step Doob-transformed Wilson slice transfer
       `(doobMarkovOp E)^[k]`):
       - `polyakovMu1 E d := ∫ χ₁(W_0) ∂(groundStateMeasure E)` (`μ₁`),
       - `polyakovMu2 E d := ∫ χ₂(W_0) ∂(groundStateMeasure E)` (`μ₂`),
       - `polyakovTwoTime E d k := ⟨χ₁(W_0), P_E^k (χ₁(W_0))⟩_{groundStateMeasure E}` (`C_k`),
       - `polyakovDissip E d k := ⟨χ₁(W_0), (I - P_E^k) χ₁(W_0)⟩_{groundStateMeasure E}` (`Q_k`).
     - `windingAdj_var_eq_three_moments`: `Var(χ₁(W_0)) = 1 + μ₁ + μ₂ - μ₁²`.
     - `windingAdj_dissip_eq_three_moments`: `Q_k = 1 + μ₁ + μ₂ - C_k`.
     - `windingAdj_dissip_eq_var_sub_cov`: `Q_k = Var(χ₁(W_0)) - (C_k - μ₁²)`,
       showing `Q_k ≥ c * V` is equivalent to the exact two-time covariance contraction
       `C_k - μ₁² ≤ (1 - c) * (1 + μ₁ + μ₂ - μ₁²)`.
     - `polyakovTwoTime_eq_transferPow`: exact identification of `C_k` with the normalized
       Wilson transfer operator power `(transferOpNorm E)^[k]` on `E.ψ0 * χ₁(W_0)`.

  3. **Section 3 — Variance Non-Collapse / Collapse Diagnostics & Genuine Finite-`β`
     Wilson Estimates (Haar Commutator Benchmarks Kept Strictly Separate):**
     - **Exact moment envelope (`polyakovMu1_mem_Icc`, `polyakovMu2_mem_Icc`):** `-1 ≤ μ₁ ≤ 3`,
       `-5/4 ≤ μ₂ ≤ 5` (`0 ≤ V ≤ 4` follows from Popoviciu but is not stated as a theorem here).
     - **Exact flat-collar variance collapse (`windingAdj_var_le_five_mul_three_sub_mu1`):**
       `V = 1 + μ₁ + μ₂ - μ₁² ≤ 5 * (3 - μ₁)` unconditionally, proving that whenever
       `μ₁ → 3` (flat-toron / weak-coupling concentration in finite volume), `V → 0`.
     - **Exact disordered non-collapse (`windingAdj_var_ge_of_small_moments`):**
       `|μ₁| ≤ η ∧ |μ₂| ≤ η → 1 - 2 η - η² ≤ V` (e.g., `V = 1` at `μ₁ = μ₂ = 0`).
     - **Genuine finite-`β` 1-link temporal Wilson contraction (`adjTemporalLinkCoeff_bounds`):**
       For every `β : ℝ`, the 1-link adjoint ratio
       `adjTemporalLinkCoeff β = (∫ χ₁(U) exp(2 β halfReTr U) dU) / (3 ∫ exp(2 β halfReTr U) dU)`
       satisfies `-1 / 3 ≤ adjTemporalLinkCoeff β < 1` strictly.
       Convention note (2026-12-03 alignment audit): a temporal bond of `wilsonTransferKernel`
       at coupling `β` has weight `exp(β halfReTr U)`, so `adjTemporalLinkCoeff β` is the ratio
       at kernel coupling `2β`; the kernel-coupling ratio is
       `stripAdjLinkCoeff β = adjTemporalLinkCoeff (β / 2)` (`SU2WindingStripFactorizationAuditBridge`).
       Classically this ratio is `I₃(2β) / I₁(2β)` (modified Bessel functions).
     - **Genuine finite-volume actual-Wilson `k`-step contraction & exact volume-scaling
       obstruction (`windingAdj_wilson_doeblin_dissip_ge` & `wilson_doeblin_volume_obstruction`):**
       Composing with `doobMarkovOp_finite_volume_doeblin_gap` yields the unconditional
       actual-Wilson bound `Q_k ≥ (1 - (1 - (c_min/c_max)²)^k) * V` for every `β ≥ 0, L ≥ 1, k ≥ 1`,
       while explicitly proving `(c_min / c_max)² = exp(-24 β L³)` collapses exponentially in
       volume `L³` — isolating the exact remaining analytical obligation (a volume-uniform
       local estimate on `C_k - μ₁²` at physical `k ≈ s/a`).

  Explicit Scope Boundaries (`seq 4023` / `seq 4032`):
  - The winding spatial Polyakov observable `χ₁(W_0)` is a single terminal diagnostic and
    gives NO dense local packet conclusion.
  - Haar `SU(2)` commutator benchmarks (center-even gap `8/9`) are kept strictly separate
    and are NOT used as Wilson estimates.
  - Does NOT establish a volume- and cutoff-uniform lower bound `Q_k ≥ c V` at physical
    `k ≈ s/a` or the 4D Yang–Mills mass gap (`scope: "exploratory_research"`).
  - Makes no claim about `src/mlx2/` runtime code.

  classification: derived_lemma (winding spatial Polyakov-loop terminal diagnostic on actual
    4D SU(2) Wilson slice transfer with exact three-moment identities, exact non-Abelian
    coarse-measurability, variance-collapse bounds, and finite-`β` Wilson estimates).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2HaarWeylPushforwardBridge
import MathIR.YM.CanonicalTransferOperatorVacuum
import MathIR.YM.SU2WilsonNestedBlockingInstantiationBridge
import MathIR.YM.SU2PinnedSliceHGRRelayBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory Filter Topology Set
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2WilsonNestedBlockingInstantiation
open MathIR.YM.SU2PinnedSliceHGRRelay

namespace MathIR.YM.SU2WindingPolyakovTerminalDiagnostic

noncomputable section

-- ============================================================================
-- Section 1: SU(2) Adjoint & Spin-2 Characters, Gauge Invariance, and Exact
--            Non-Abelian Coarse-Measurability
-- ============================================================================

section CharactersAndCoarseMeasurability

/-- Spin-1 (adjoint) character on `SU(2)`: `χ₁(U) = 4 * (halfReTr U)² - 1`. -/
def su2AdjChar (U : SU2Mat) : ℝ :=
  4 * (halfReTr U) ^ 2 - 1

/-- Spin-2 character on `SU(2)`: `χ₂(U) = 16 * (halfReTr U)⁴ - 12 * (halfReTr U)² + 1`. -/
def su2Spin2Char (U : SU2Mat) : ℝ :=
  16 * (halfReTr U) ^ 4 - 12 * (halfReTr U) ^ 2 + 1

/-- **Exact SU(2) Clebsch–Gordan Identity:** `χ₁(U)² = 1 + χ₁(U) + χ₂(U)`. -/
theorem su2AdjChar_sq (U : SU2Mat) :
    su2AdjChar U ^ 2 = 1 + su2AdjChar U + su2Spin2Char U := by
  unfold su2AdjChar su2Spin2Char
  ring

lemma su2AdjChar_one : su2AdjChar (1 : SU2Mat) = 3 := by
  unfold su2AdjChar; rw [halfReTr_one]; norm_num

lemma su2Spin2Char_one : su2Spin2Char (1 : SU2Mat) = 5 := by
  unfold su2Spin2Char; rw [halfReTr_one]; norm_num

lemma su2AdjChar_mem_Icc (U : SU2Mat) : su2AdjChar U ∈ Set.Icc (-1 : ℝ) 3 := by
  have h := halfReTr_mem_Icc U
  have hsq_nn : 0 ≤ (halfReTr U) ^ 2 := sq_nonneg _
  have hsq_le : (halfReTr U) ^ 2 ≤ 1 := by nlinarith [h.1, h.2]
  unfold su2AdjChar
  exact ⟨by linarith, by linarith⟩

lemma su2Spin2Char_mem_Icc (U : SU2Mat) : su2Spin2Char U ∈ Set.Icc (-5 / 4 : ℝ) 5 := by
  have h := halfReTr_mem_Icc U
  have hsq_nn : 0 ≤ (halfReTr U) ^ 2 := sq_nonneg _
  have hsq_le : (halfReTr U) ^ 2 ≤ 1 := by nlinarith [h.1, h.2]
  unfold su2Spin2Char
  constructor
  · have hcomp : 16 * (halfReTr U) ^ 4 - 12 * (halfReTr U) ^ 2 + 1 =
        (4 * (halfReTr U) ^ 2 - 3 / 2) ^ 2 - 5 / 4 := by ring
    linarith [sq_nonneg (4 * (halfReTr U) ^ 2 - 3 / 2)]
  · nlinarith [hsq_nn, hsq_le]

lemma abs_su2AdjChar_le (U : SU2Mat) : |su2AdjChar U| ≤ 3 := by
  have h := su2AdjChar_mem_Icc U
  exact abs_le.mpr ⟨by linarith [h.1], h.2⟩

lemma abs_su2Spin2Char_le (U : SU2Mat) : |su2Spin2Char U| ≤ 5 := by
  have h := su2Spin2Char_mem_Icc U
  exact abs_le.mpr ⟨by linarith [h.1], h.2⟩

/-- Exact conjugation invariance of `χ₁` and `χ₂`. -/
theorem su2AdjChar_conj (U V : SU2Mat) : su2AdjChar (V * U * V⁻¹) = su2AdjChar U := by
  unfold su2AdjChar; rw [halfReTr_conj]

theorem su2Spin2Char_conj (U V : SU2Mat) : su2Spin2Char (V * U * V⁻¹) = su2Spin2Char U := by
  unfold su2Spin2Char; rw [halfReTr_conj]

lemma measurable_su2AdjChar : Measurable su2AdjChar := by
  unfold su2AdjChar
  exact ((measurable_const.mul (measurable_halfReTr.pow_const 2)).sub measurable_const)

lemma measurable_su2Spin2Char : Measurable su2Spin2Char := by
  unfold su2Spin2Char
  exact (((measurable_const.mul (measurable_halfReTr.pow_const 4)).sub
    (measurable_const.mul (measurable_halfReTr.pow_const 2))).add measurable_const)

lemma continuous_su2AdjChar : Continuous su2AdjChar := by
  unfold su2AdjChar
  exact ((continuous_const.mul (continuous_halfReTr.pow 2)).sub continuous_const)

/-- Winding spatial Polyakov adjoint observable `U ↦ χ₁(originPolyakov L d U)` as a
    `BoundedMeasurableObs` on `SpatialConfig (spatialTorus3D L)`. -/
def windingAdjObs (L : ℕ) [NeZero L] (d : Fin 3) :
    BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)) where
  toFun U := su2AdjChar (originPolyakov L d U)
  measurable' := measurable_su2AdjChar.comp (measurable_segProd (0, 0, 0) d L)
  bounded' := ⟨3, fun U => abs_su2AdjChar_le (originPolyakov L d U)⟩

/-- Winding spatial Polyakov spin-2 observable `U ↦ χ₂(originPolyakov L d U)` as a
    `BoundedMeasurableObs` on `SpatialConfig (spatialTorus3D L)`. -/
def windingSpin2Obs (L : ℕ) [NeZero L] (d : Fin 3) :
    BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)) where
  toFun U := su2Spin2Char (originPolyakov L d U)
  measurable' := measurable_su2Spin2Char.comp (measurable_segProd (0, 0, 0) d L)
  bounded' := ⟨5, fun U => abs_su2Spin2Char_le (originPolyakov L d U)⟩

/-- **Exact Gauge Transformation Law for Straight Segment Products:**
    `segProd (gaugeAct g U) p d n = g p * segProd U p d n * (g (shiftSite p d n))⁻¹`. -/
lemma segProd_gaugeAct {L : ℕ} [NeZero L] (g : GaugeGroup (spatialTorus3D L))
    (U : SpatialConfig (spatialTorus3D L)) (p : Fin L × Fin L × Fin L) (d : Fin 3) (n : ℕ) :
    segProd (gaugeAct (spatialTorus3D L) g U) p d n =
      g p * segProd U p d n * (g (shiftSite p d n))⁻¹ := by
  induction n with
  | zero =>
    have h0 : shiftSite p d 0 = p := by
      fin_cases d <;> simp [shiftSite]
    simp only [segProd, h0, mul_one, mul_inv_cancel]
  | succ n ih =>
    rw [segProd, ih, segProd]
    have hsrc : (spatialTorus3D L).src (shiftSite p d n, d) = shiftSite p d n := rfl
    have hdst : (spatialTorus3D L).dst (shiftSite p d n, d) = shiftSite p d (n + 1) := by
      have h1 : (1 : Fin L) = Fin.ofNat L 1 := rfl
      fin_cases d <;> simp only [spatialTorus3D, shiftSite, add_assoc, h1, fin_ofNat_add]
    unfold gaugeAct
    rw [hsrc, hdst]
    group

/-- **Exact 3D Spatial Gauge Invariance of `windingAdjObs` and `windingSpin2Obs`:**
    Under any spatial gauge transformation `g`, `originPolyakov` transforms by conjugation
    by `g (0, 0, 0)`, leaving both `χ₁(W_0)` and `χ₂(W_0)` strictly invariant. -/
theorem originPolyakov_gaugeAct {L : ℕ} [NeZero L] (g : GaugeGroup (spatialTorus3D L))
    (U : SpatialConfig (spatialTorus3D L)) (d : Fin 3) :
    originPolyakov L d (gaugeAct (spatialTorus3D L) g U) =
      g (0, 0, 0) * originPolyakov L d U * (g (0, 0, 0))⁻¹ := by
  unfold originPolyakov
  rw [segProd_gaugeAct]
  have hwrap : shiftSite (L := L) (0, 0, 0) d L = (0, 0, 0) := by
    fin_cases d <;> simp [shiftSite]
  rw [hwrap]

theorem windingAdjObs_gaugeInvariant {L : ℕ} [NeZero L] (g : GaugeGroup (spatialTorus3D L))
    (U : SpatialConfig (spatialTorus3D L)) (d : Fin 3) :
    windingAdjObs L d (gaugeAct (spatialTorus3D L) g U) = windingAdjObs L d U := by
  change su2AdjChar (originPolyakov L d (gaugeAct (spatialTorus3D L) g U)) =
    su2AdjChar (originPolyakov L d U)
  rw [originPolyakov_gaugeAct, su2AdjChar_conj]

theorem windingSpin2Obs_gaugeInvariant {L : ℕ} [NeZero L] (g : GaugeGroup (spatialTorus3D L))
    (U : SpatialConfig (spatialTorus3D L)) (d : Fin 3) :
    windingSpin2Obs L d (gaugeAct (spatialTorus3D L) g U) = windingSpin2Obs L d U := by
  change su2Spin2Char (originPolyakov L d (gaugeAct (spatialTorus3D L) g U)) =
    su2Spin2Char (originPolyakov L d U)
  rw [originPolyakov_gaugeAct, su2Spin2Char_conj]

/-- **Exact Non-Abelian Straight-Link Coarse σ-Field:**
    `su2CoarseSigma b L' := comap (spatialBlockMap b L') ⊤` on `SpatialConfig (spatialTorus3D (b * L'))`. -/
@[implicit_reducible]
def su2CoarseSigma (b L' : ℕ) [NeZero b] [NeZero L'] :
    MeasurableSpace (SpatialConfig (spatialTorus3D (b * L'))) :=
  MeasurableSpace.comap (spatialBlockMap b L') inferInstance

/-- **Exact Non-Abelian Coarse-Measurability (`seq 4032`):**
    For EVERY `b ≥ 1`, `L' ≥ 1`, and axis `d : Fin 3`, `windingAdjObs (b * L') d` factors
    literally through `spatialBlockMap b L'` (`windingAdjObs (b * L') d U =
    windingAdjObs L' d (spatialBlockMap b L' U)`), hence is **literally measurable w.r.t.
    `su2CoarseSigma b L'`** with ZERO projection error! -/
theorem windingAdjObs_comp_spatialBlockMap (b L' : ℕ) [NeZero b] [NeZero L'] (d : Fin 3)
    (U : SpatialConfig (spatialTorus3D (b * L'))) :
    windingAdjObs (b * L') d U = windingAdjObs L' d (spatialBlockMap b L' U) := by
  change su2AdjChar (originPolyakov (b * L') d U) =
    su2AdjChar (originPolyakov L' d (spatialBlockMap b L' U))
  rw [originPolyakov_spatialBlockMap]

theorem windingAdjObs_measurable_coarse (b L' : ℕ) [NeZero b] [NeZero L'] (d : Fin 3) :
    Measurable[su2CoarseSigma b L'] (fun U => windingAdjObs (b * L') d U) := by
  have hEq : (fun U => windingAdjObs (b * L') d U) =
      (fun V => windingAdjObs L' d V) ∘ spatialBlockMap b L' := by
    funext U
    exact windingAdjObs_comp_spatialBlockMap b L' d U
  rw [hEq]
  exact (windingAdjObs L' d).measurable'.comp (comap_measurable (spatialBlockMap b L'))

end CharactersAndCoarseMeasurability

-- ============================================================================
-- Section 2: Exact Three-Moment Variance & `k`-Step Transfer Dissipation on
--            the Actual Stationary SU(2) Wilson Slice Law
-- ============================================================================

section ThreeMomentTransferIdentities

variable {L : ℕ} [NeZero L] {β : ℝ}

/-- Stationary spin-1 (adjoint) moment `μ₁ = E_{ν₀}[χ₁(W_0)]` under the selected phase
    `groundStateMeasure E`. -/
def polyakovMu1 (E : PrincipalEigenpair (spatialTorus3D L) β) (d : Fin 3) : ℝ :=
  l2Mean (groundStateMeasure E) (windingAdjObs L d)

/-- Stationary spin-2 moment `μ₂ = E_{ν₀}[χ₂(W_0)]` under the selected phase
    `groundStateMeasure E`. -/
def polyakovMu2 (E : PrincipalEigenpair (spatialTorus3D L) β) (d : Fin 3) : ℝ :=
  l2Mean (groundStateMeasure E) (windingSpin2Obs L d)

/-- Exact `k`-step two-time adjoint Polyakov expectation under the actual Doob-transformed
    4D SU(2) Wilson slice transfer operator:
    `C_k = E_{ν₀}[χ₁(W_0) · (P_E^k χ₁(W_0))]`. -/
def polyakovTwoTime (E : PrincipalEigenpair (spatialTorus3D L) β) (d : Fin 3) (k : ℕ) : ℝ :=
  l2Inner (groundStateMeasure E) (windingAdjObs L d)
    ((doobMarkovOp E)^[k] (windingAdjObs L d))

/-- Exact `k`-step transfer dissipation of `χ₁(W_0)` under the actual Doob-transformed
    4D SU(2) Wilson slice transfer operator:
    `Q_k = ⟨χ₁(W_0), (I - P_E^k) χ₁(W_0)⟩_{ν₀}`. -/
def polyakovDissip (E : PrincipalEigenpair (spatialTorus3D L) β) (d : Fin 3) (k : ℕ) : ℝ :=
  l2Inner (groundStateMeasure E) (windingAdjObs L d)
    (windingAdjObs L d - (doobMarkovOp E)^[k] (windingAdjObs L d))

lemma memLp_boundedObs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : BoundedMeasurableObs Ω) : MemLp (fun ω => f ω) 2 μ := by
  rcases f.nonneg_bound with ⟨M, _, hM⟩
  exact MemLp.of_bound f.measurable'.aestronglyMeasurable M
    (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hM ω)

/-- Exact second moment identity: `E[χ₁(W_0)²] = 1 + μ₁ + μ₂`. -/
theorem windingAdj_second_moment_eq (E : PrincipalEigenpair (spatialTorus3D L) β) (d : Fin 3) :
    l2Inner (groundStateMeasure E) (windingAdjObs L d) (windingAdjObs L d) =
      1 + polyakovMu1 E d + polyakovMu2 E d := by
  unfold l2Inner polyakovMu1 polyakovMu2 l2Mean
  have hpt : (fun U => windingAdjObs L d U * windingAdjObs L d U) =
      fun U => (1 + windingAdjObs L d U) + windingSpin2Obs L d U := by
    funext U
    have hsq := su2AdjChar_sq (originPolyakov L d U)
    change su2AdjChar (originPolyakov L d U) * su2AdjChar (originPolyakov L d U) =
      (1 + su2AdjChar (originPolyakov L d U)) + su2Spin2Char (originPolyakov L d U)
    linarith [sq (su2AdjChar (originPolyakov L d U))]
  rw [hpt]
  have h1 : Integrable (fun _ : SpatialConfig (spatialTorus3D L) => (1 : ℝ)) (groundStateMeasure E) :=
    integrable_const 1
  have h2 : Integrable (fun U => windingAdjObs L d U) (groundStateMeasure E) :=
    (windingAdjObs L d).integrable (groundStateMeasure E)
  have h3 : Integrable (fun U => windingSpin2Obs L d U) (groundStateMeasure E) :=
    (windingSpin2Obs L d).integrable (groundStateMeasure E)
  have h12 : Integrable (fun U => 1 + windingAdjObs L d U) (groundStateMeasure E) := h1.add h2
  rw [integral_add h12 h3, integral_add h1 h2, integral_const, probReal_univ, one_smul]

/-- **Exact Three-Moment Variance Identity (`seq 4023` / `seq 4032`):**
    On the actual stationary 4D SU(2) Wilson slice measure `groundStateMeasure E`,
    `Var(χ₁(W_0)) = 1 + μ₁ + μ₂ - μ₁²`. -/
theorem windingAdj_var_eq_three_moments (E : PrincipalEigenpair (spatialTorus3D L) β) (d : Fin 3) :
    l2Var (groundStateMeasure E) (windingAdjObs L d) =
      1 + polyakovMu1 E d + polyakovMu2 E d - (polyakovMu1 E d) ^ 2 := by
  have hmem := memLp_boundedObs (groundStateMeasure E) (windingAdjObs L d)
  rw [l2Var_eq_l2Cov, l2Cov_eq_integral_mul_sub_mul_mean (groundStateMeasure E) hmem hmem]
  have h2 := windingAdj_second_moment_eq E d
  unfold l2Inner at h2
  rw [h2]
  unfold polyakovMu1
  ring

/-- **Exact `k`-Step Transfer Dissipation Identity (`seq 4023` / `seq 4032`):**
    On the actual stationary 4D SU(2) Wilson slice measure `groundStateMeasure E`,
    `Q_k(χ₁(W_0)) = 1 + μ₁ + μ₂ - C_k`. -/
theorem windingAdj_dissip_eq_three_moments (E : PrincipalEigenpair (spatialTorus3D L) β)
    (d : Fin 3) (k : ℕ) :
    polyakovDissip E d k = 1 + polyakovMu1 E d + polyakovMu2 E d - polyakovTwoTime E d k := by
  unfold polyakovDissip polyakovTwoTime
  rw [← windingAdj_second_moment_eq E d]
  unfold l2Inner
  have hpt : (fun U => windingAdjObs L d U *
      (windingAdjObs L d - (doobMarkovOp E)^[k] (windingAdjObs L d)) U) =
      fun U => windingAdjObs L d U * windingAdjObs L d U -
        windingAdjObs L d U * ((doobMarkovOp E)^[k] (windingAdjObs L d)) U := by
    funext U
    change windingAdjObs L d U *
        (windingAdjObs L d U - ((doobMarkovOp E)^[k] (windingAdjObs L d)) U) = _
    ring
  rw [hpt]
  have h1 : Integrable (fun U => windingAdjObs L d U * windingAdjObs L d U) (groundStateMeasure E) :=
    ((windingAdjObs L d) * (windingAdjObs L d)).integrable (groundStateMeasure E)
  have h2 : Integrable (fun U => windingAdjObs L d U * ((doobMarkovOp E)^[k] (windingAdjObs L d)) U)
      (groundStateMeasure E) :=
    ((windingAdjObs L d) * ((doobMarkovOp E)^[k] (windingAdjObs L d))).integrable (groundStateMeasure E)
  exact integral_sub h1 h2

/-- **Exact Equivalence of `Q_k ≥ c V` with Two-Time Covariance Contraction:**
    `Q_k = V - (C_k - μ₁²)`, so `Q_k ≥ c * V ↔ C_k - μ₁² ≤ (1 - c) * V`. -/
theorem windingAdj_dissip_eq_var_sub_cov (E : PrincipalEigenpair (spatialTorus3D L) β)
    (d : Fin 3) (k : ℕ) :
    polyakovDissip E d k =
      l2Var (groundStateMeasure E) (windingAdjObs L d) -
        (polyakovTwoTime E d k - (polyakovMu1 E d) ^ 2) := by
  rw [windingAdj_dissip_eq_three_moments, windingAdj_var_eq_three_moments]
  ring

/-- Iterated intertwining of `transferOpNorm E` and `doobMarkovOp E`:
    `(transferOpNorm E)^[k] (E.ψ0 * f) = E.ψ0 * ((doobMarkovOp E)^[k] f)`. -/
lemma doobUnitary_intertwines_iter {S : SpatialSlice} {β : ℝ} (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (k : ℕ) :
    (transferOpNorm E)^[k] (E.ψ0 * f) = E.ψ0 * ((doobMarkovOp E)^[k] f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, doobUnitary_intertwines]

/-- Exact Wilson transfer-operator representation of `C_k`:
    `C_k = ⟨E.ψ0 * χ₁(W_0), (transferOpNorm E)^[k] (E.ψ0 * χ₁(W_0))⟩_{sliceHaar}`. -/
theorem polyakovTwoTime_eq_transferPow (E : PrincipalEigenpair (spatialTorus3D L) β)
    (d : Fin 3) (k : ℕ) :
    polyakovTwoTime E d k =
      l2Inner (sliceHaar (spatialTorus3D L))
        (E.ψ0 * windingAdjObs L d)
        ((transferOpNorm E)^[k] (E.ψ0 * windingAdjObs L d)) := by
  unfold polyakovTwoTime
  rw [doobUnitary_intertwines_iter, doobUnitary_inner]

end ThreeMomentTransferIdentities

-- ============================================================================
-- Section 3: Variance Collapse / Non-Collapse Regimes & Genuine Finite-β
--            Wilson Estimates (Haar Commutator Benchmarks Kept Separate)
-- ============================================================================

section VarianceDiagnosticsAndWilsonBounds

variable {L : ℕ} [NeZero L] {β : ℝ}

/-- Exact moment bounds: `-1 ≤ μ₁ ≤ 3` and `-5/4 ≤ μ₂ ≤ 5`. -/
theorem polyakovMu1_mem_Icc (E : PrincipalEigenpair (spatialTorus3D L) β) (d : Fin 3) :
    polyakovMu1 E d ∈ Set.Icc (-1 : ℝ) 3 := by
  unfold polyakovMu1 l2Mean
  have hi := (windingAdjObs L d).integrable (groundStateMeasure E)
  constructor
  · have h := integral_mono (integrable_const (-1 : ℝ)) hi (fun U => (su2AdjChar_mem_Icc _).1)
    simpa [integral_const, probReal_univ] using h
  · have h := integral_mono hi (integrable_const (3 : ℝ)) (fun U => (su2AdjChar_mem_Icc _).2)
    simpa [integral_const, probReal_univ] using h

theorem polyakovMu2_mem_Icc (E : PrincipalEigenpair (spatialTorus3D L) β) (d : Fin 3) :
    polyakovMu2 E d ∈ Set.Icc (-5 / 4 : ℝ) 5 := by
  unfold polyakovMu2 l2Mean
  have hi := (windingSpin2Obs L d).integrable (groundStateMeasure E)
  constructor
  · have h := integral_mono (integrable_const (-5 / 4 : ℝ)) hi (fun U => (su2Spin2Char_mem_Icc _).1)
    simpa [integral_const, probReal_univ] using h
  · have h := integral_mono hi (integrable_const (5 : ℝ)) (fun U => (su2Spin2Char_mem_Icc _).2)
    simpa [integral_const, probReal_univ] using h

/-- **Exact Flat-Collar Variance Collapse Bound (`seq 4023` / `seq 4032`):**
    Unconditionally on the actual stationary Wilson law,
    `Var(χ₁(W_0)) ≤ 5 * (3 - μ₁)`.
    Consequently, in any weak-coupling / small-field regime where `W_0` concentrates near
    center elements `±1` (`μ₁ → 3`), the adjoint Polyakov variance collapses to `0`! -/
theorem windingAdj_var_le_five_mul_three_sub_mu1 (E : PrincipalEigenpair (spatialTorus3D L) β)
    (d : Fin 3) :
    l2Var (groundStateMeasure E) (windingAdjObs L d) ≤ 5 * (3 - polyakovMu1 E d) := by
  rw [windingAdj_var_eq_three_moments]
  have h1 := polyakovMu1_mem_Icc E d
  have h2 := polyakovMu2_mem_Icc E d
  nlinarith [h1.1, h1.2, h2.2]

/-- **Exact Disordered Non-Collapse Lower Bound:**
    Whenever `|μ₁| ≤ η` and `|μ₂| ≤ η`, `1 - 2 * η - η² ≤ Var(χ₁(W_0))`
    (in particular `Var = 1` at `μ₁ = μ₂ = 0`). -/
theorem windingAdj_var_ge_of_small_moments (E : PrincipalEigenpair (spatialTorus3D L) β)
    (d : Fin 3) {η : ℝ} (h1 : |polyakovMu1 E d| ≤ η) (h2 : |polyakovMu2 E d| ≤ η) :
    1 - 2 * η - η ^ 2 ≤ l2Var (groundStateMeasure E) (windingAdjObs L d) := by
  rw [windingAdj_var_eq_three_moments]
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  have hsq : polyakovMu1 E d ^ 2 ≤ η ^ 2 := by
    rw [← sq_abs (polyakovMu1 E d)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  linarith

-- ----------------------------------------------------------------------------
-- Genuine Finite-β 1-Link Temporal Wilson Contraction Factor `c₁(β) < 1`
-- ----------------------------------------------------------------------------

/-- 1-link Boltzmann weight `exp(2 β halfReTr U)` on `SU(2)`. A temporal bond of
    `wilsonTransferKernel` at coupling `β` carries `exp(β halfReTr U)`, so this is that bond at
    coupling `2β` (alignment note 2026-12-03). -/
def temporalLinkWeight (β : ℝ) (U : SU2Mat) : ℝ :=
  Real.exp (2 * β * halfReTr U)

lemma temporalLinkWeight_pos (β : ℝ) (U : SU2Mat) : 0 < temporalLinkWeight β U :=
  Real.exp_pos _

lemma continuous_temporalLinkWeight (β : ℝ) : Continuous (temporalLinkWeight β) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_halfReTr)

lemma integrable_temporalLinkWeight (β : ℝ) : Integrable (temporalLinkWeight β) su2Haar := by
  refine Integrable.of_bound (continuous_temporalLinkWeight β).aestronglyMeasurable
    (Real.exp (2 * |β|)) (Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (temporalLinkWeight_pos β U)]
  unfold temporalLinkWeight
  apply Real.exp_le_exp.mpr
  have h := halfReTr_mem_Icc U
  have habs : |halfReTr U| ≤ 1 := abs_le.mpr h
  calc 2 * β * halfReTr U ≤ |2 * β * halfReTr U| := le_abs_self _
    _ = 2 * |β| * |halfReTr U| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 * |β| * 1 := mul_le_mul_of_nonneg_left habs (by positivity)
    _ = 2 * |β| := mul_one _

lemma integral_temporalLinkWeight_pos (β : ℝ) : 0 < ∫ U, temporalLinkWeight β U ∂su2Haar := by
  have hlb : ∀ U : SU2Mat, Real.exp (-(2 * |β|)) ≤ temporalLinkWeight β U := by
    intro U
    unfold temporalLinkWeight
    apply Real.exp_le_exp.mpr
    have h := halfReTr_mem_Icc U
    have habs : |halfReTr U| ≤ 1 := abs_le.mpr h
    have h1 : -(2 * |β|) ≤ -(2 * |β| * |halfReTr U|) := by nlinarith [abs_nonneg β]
    have h2 : -(2 * |β| * |halfReTr U|) ≤ 2 * β * halfReTr U := by
      have := neg_abs_le (2 * β * halfReTr U)
      rwa [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
    linarith
  have hle := integral_mono (integrable_const (Real.exp (-(2 * |β|))))
    (integrable_temporalLinkWeight β) hlb
  rw [integral_const, probReal_univ, one_smul] at hle
  exact lt_of_lt_of_le (Real.exp_pos _) hle

/-- Exact 1-link temporal Wilson adjoint character contraction ratio:
    `adjTemporalLinkCoeff β = (∫ χ₁(U) exp(2 β halfReTr U) dU) / (3 ∫ exp(2 β halfReTr U) dU)`. -/
def adjTemporalLinkCoeff (β : ℝ) : ℝ :=
  (∫ U, su2AdjChar U * temporalLinkWeight β U ∂su2Haar) /
    (3 * ∫ U, temporalLinkWeight β U ∂su2Haar)

/-- **Genuine Finite-`β` Strict 1-Link Contraction:**
    For EVERY `β : ℝ`, `-1/3 ≤ adjTemporalLinkCoeff β < 1` strictly. -/
theorem adjTemporalLinkCoeff_bounds (β : ℝ) :
    -1 / 3 ≤ adjTemporalLinkCoeff β ∧ adjTemporalLinkCoeff β < 1 := by
  have hZ_pos := integral_temporalLinkWeight_pos β
  have h3Z_pos : 0 < 3 * ∫ U, temporalLinkWeight β U ∂su2Haar := by linarith
  have hint_prod : Integrable (fun U => su2AdjChar U * temporalLinkWeight β U) su2Haar := by
    refine Integrable.of_bound
      (continuous_su2AdjChar.mul (continuous_temporalLinkWeight β)).aestronglyMeasurable
      (3 * Real.exp (2 * |β|)) (Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (temporalLinkWeight_pos β U)]
    have h1 := abs_su2AdjChar_le U
    have h2 : temporalLinkWeight β U ≤ Real.exp (2 * |β|) := by
      unfold temporalLinkWeight
      apply Real.exp_le_exp.mpr
      have habs : |halfReTr U| ≤ 1 := abs_le.mpr (halfReTr_mem_Icc U)
      calc 2 * β * halfReTr U ≤ |2 * β * halfReTr U| := le_abs_self _
        _ = 2 * |β| * |halfReTr U| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * |β| := by nlinarith [abs_nonneg β]
    exact mul_le_mul h1 h2 (temporalLinkWeight_pos β U).le (by norm_num)
  constructor
  · -- Lower bound `-1/3 ≤ adjTemporalLinkCoeff β`
    unfold adjTemporalLinkCoeff
    rw [le_div_iff₀ h3Z_pos]
    have hle : ∫ U, (-1 : ℝ) * temporalLinkWeight β U ∂su2Haar ≤
        ∫ U, su2AdjChar U * temporalLinkWeight β U ∂su2Haar :=
      integral_mono ((integrable_temporalLinkWeight β).const_mul _) hint_prod fun U =>
        mul_le_mul_of_nonneg_right (su2AdjChar_mem_Icc U).1 (temporalLinkWeight_pos β U).le
    rw [integral_const_mul] at hle
    linarith
  · -- Strict upper bound `adjTemporalLinkCoeff β < 1`:
    -- `(3 - χ₁(U)) * w_β(U) ≥ 0` everywhere and `> 0` on the open nonempty set `{U | halfReTr U < 1/2 ∧ -1/2 < halfReTr U}`
    unfold adjTemporalLinkCoeff
    rw [div_lt_one h3Z_pos]
    set S_mid : Set SU2Mat := {U : SU2Mat | (halfReTr U) ^ 2 < (1 / 2 : ℝ)}
    have hopen : IsOpen S_mid :=
      isOpen_lt (continuous_halfReTr.pow 2) continuous_const
    -- Exhibit a point in `S_mid` using `su2ToS3Homeomorph.symm` at `(0, 1, 0, 0) ∈ S³`!
    have hne : S_mid.Nonempty := by
      let v : Fin 4 → ℝ := ![0, 1, 0, 0]
      have hv : sqNorm4 v = 1 := by
        unfold sqNorm4
        simp [v]
      refine ⟨su2ToS3Homeomorph.symm ⟨v, hv⟩, ?_⟩
      change (halfReTr (su2ToS3Homeomorph.symm ⟨v, hv⟩)) ^ 2 < 1 / 2
      rw [halfReTr_eq_coord0]
      simp [v]
    have hmeas_pos : 0 < (su2Haar S_mid).toReal :=
      ENNReal.toReal_pos (hopen.measure_pos su2Haar hne).ne' (measure_lt_top su2Haar _).ne
    have hdiff_nn : ∀ U : SU2Mat, 0 ≤ (3 - su2AdjChar U) * temporalLinkWeight β U := fun U =>
      mul_nonneg (by linarith [(su2AdjChar_mem_Icc U).2]) (temporalLinkWeight_pos β U).le
    have hint_diff : Integrable (fun U => (3 - su2AdjChar U) * temporalLinkWeight β U) su2Haar := by
      have hrew : (fun U => (3 - su2AdjChar U) * temporalLinkWeight β U) =
          fun U => 3 * temporalLinkWeight β U - su2AdjChar U * temporalLinkWeight β U := by
        funext U; ring
      rw [hrew]
      exact ((integrable_temporalLinkWeight β).const_mul 3).sub hint_prod
    have hlb_mid : ∀ U ∈ S_mid,
        2 * Real.exp (-(2 * |β|)) ≤ (3 - su2AdjChar U) * temporalLinkWeight β U := by
      intro U hU
      have hU' : (halfReTr U) ^ 2 < 1 / 2 := hU
      have h3m : (2 : ℝ) ≤ 3 - su2AdjChar U := by unfold su2AdjChar; linarith
      have hw : Real.exp (-(2 * |β|)) ≤ temporalLinkWeight β U := by
        unfold temporalLinkWeight
        apply Real.exp_le_exp.mpr
        have habs : |halfReTr U| ≤ 1 := abs_le.mpr (halfReTr_mem_Icc U)
        have h1 : -(2 * |β|) ≤ -(2 * |β| * |halfReTr U|) := by nlinarith [abs_nonneg β]
        have h2 : -(2 * |β| * |halfReTr U|) ≤ 2 * β * halfReTr U := by
          have := neg_abs_le (2 * β * halfReTr U)
          rwa [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
        linarith
      exact mul_le_mul h3m hw (Real.exp_pos _).le (by linarith)
    have hset_ge : (2 * Real.exp (-(2 * |β|))) * (su2Haar S_mid).toReal ≤
        ∫ U in S_mid, (3 - su2AdjChar U) * temporalLinkWeight β U ∂su2Haar := by
      have hconst : (∫ _ in S_mid, (2 * Real.exp (-(2 * |β|))) ∂su2Haar) =
          (2 * Real.exp (-(2 * |β|))) * (su2Haar S_mid).toReal := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
      rw [← hconst]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top su2Haar _))
        hint_diff.integrableOn hopen.measurableSet hlb_mid
    have htot_ge : (∫ U in S_mid, (3 - su2AdjChar U) * temporalLinkWeight β U ∂su2Haar) ≤
        ∫ U, (3 - su2AdjChar U) * temporalLinkWeight β U ∂su2Haar :=
      setIntegral_le_integral hint_diff (Eventually.of_forall hdiff_nn)
    have hdiff_pos : 0 < ∫ U, (3 - su2AdjChar U) * temporalLinkWeight β U ∂su2Haar :=
      lt_of_lt_of_le (mul_pos (by positivity) hmeas_pos) (hset_ge.trans htot_ge)
    have hrew : (∫ U, (3 - su2AdjChar U) * temporalLinkWeight β U ∂su2Haar) =
        3 * (∫ U, temporalLinkWeight β U ∂su2Haar) -
        ∫ U, su2AdjChar U * temporalLinkWeight β U ∂su2Haar := by
      have hf : (fun U => (3 - su2AdjChar U) * temporalLinkWeight β U) =
          fun U => 3 * temporalLinkWeight β U - su2AdjChar U * temporalLinkWeight β U := by
        funext U; ring
      rw [hf, integral_sub ((integrable_temporalLinkWeight β).const_mul 3) hint_prod,
          integral_const_mul]
    linarith

-- ----------------------------------------------------------------------------
-- Genuine Actual-Wilson Finite-Volume `k`-Step Contraction & Volume Obstruction
-- ----------------------------------------------------------------------------

/-- Helper: `doobMarkovOp E` preserves the centered (zero-mean) sector `∫ f dν₀ = 0`. -/
lemma doobMarkovOp_mean_zero {S : SpatialSlice} {β : ℝ} (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : l2Mean (groundStateMeasure E) f = 0) :
    l2Mean (groundStateMeasure E) (doobMarkovOp E f) = 0 := by
  have h1 : l2Mean (groundStateMeasure E) (doobMarkovOp E f) =
      l2Inner (groundStateMeasure E) 1 (doobMarkovOp E f) := by
    unfold l2Mean l2Inner
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    change (doobMarkovOp E f) U = 1 * (doobMarkovOp E f) U
    rw [one_mul]
  rw [h1, doobMarkovOp_selfAdjoint, doobMarkovOp_one]
  unfold l2Inner
  have h2 : (∫ U, (1 : BoundedMeasurableObs (SpatialConfig S)) U * f U ∂(groundStateMeasure E)) =
      l2Mean (groundStateMeasure E) f := by
    unfold l2Mean
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    change 1 * f U = f U
    rw [one_mul]
  rw [h2, hf]

/-- Iterated finite-volume Doeblin contraction of `doobMarkovOp E` on zero-mean observables. -/
lemma doobMarkovOp_iter_l2Norm_le {S : SpatialSlice} {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : l2Mean (groundStateMeasure E) f = 0) (k : ℕ) :
    l2Mean (groundStateMeasure E) ((doobMarkovOp E)^[k] f) = 0 ∧
    l2Norm (groundStateMeasure E) ((doobMarkovOp E)^[k] f) ≤
      (1 - (kernelCMin S β / kernelCMax S β) ^ 2) ^ k * l2Norm (groundStateMeasure E) f := by
  obtain ⟨_, _, hgap⟩ := doobMarkovOp_finite_volume_doeblin_gap hβ E
  have hρ_nn : 0 ≤ 1 - (kernelCMin S β / kernelCMax S β) ^ 2 := by
    have hle : kernelCMin S β ≤ kernelCMax S β := by
      unfold kernelCMin kernelCMax
      apply Real.exp_le_exp.mpr
      have hnn : 0 ≤ β * ((Fintype.card S.Plaq : ℝ) + (Fintype.card S.Edge : ℝ)) := by positivity
      linarith
    have hdiv : kernelCMin S β / kernelCMax S β ≤ 1 :=
      (div_le_one (kernelCMax_pos S β)).mpr hle
    have hdiv_nn : 0 ≤ kernelCMin S β / kernelCMax S β :=
      div_nonneg (kernelCMin_pos S β).le (kernelCMax_pos S β).le
    nlinarith
  induction k with
  | zero =>
    simp [hf]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hmean := doobMarkovOp_mean_zero E _ ih.1
    refine ⟨hmean, ?_⟩
    have hstep := hgap ((doobMarkovOp E)^[k] f) ih.1
    calc l2Norm (groundStateMeasure E) (doobMarkovOp E ((doobMarkovOp E)^[k] f))
        ≤ (1 - (kernelCMin S β / kernelCMax S β) ^ 2) *
            l2Norm (groundStateMeasure E) ((doobMarkovOp E)^[k] f) := hstep
      _ ≤ (1 - (kernelCMin S β / kernelCMax S β) ^ 2) *
            ((1 - (kernelCMin S β / kernelCMax S β) ^ 2) ^ k * l2Norm (groundStateMeasure E) f) :=
            mul_le_mul_of_nonneg_left ih.2 hρ_nn
      _ = (1 - (kernelCMin S β / kernelCMax S β) ^ 2) ^ (k + 1) *
            l2Norm (groundStateMeasure E) f := by ring

/-- **Genuine Unconditional Actual-Wilson `k`-Step Bound on `C_k - μ₁²` and `Q_k`:**
    For EVERY `β ≥ 0`, `L ≥ 1`, `d : Fin 3`, `k : ℕ`, on the actual stationary 4D SU(2)
    Wilson slice transfer operator:
    1. `|C_k - μ₁²| ≤ (1 - (c_min / c_max)²)^k * Var(χ₁(W_0))`,
    2. `(1 - (1 - (c_min / c_max)²)^k) * Var(χ₁(W_0)) ≤ Q_k(χ₁(W_0))`.
    Note: as proved immediately below (`wilson_doeblin_volume_obstruction`), `(c_min / c_max)²`
    decays exponentially in the spatial volume `L³`, so this global minorization bound is NOT
    uniform in `L` — pinpointing the exact remaining analytical obligation. -/
theorem windingAdj_wilson_doeblin_dissip_ge {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (d : Fin 3) (k : ℕ) :
    |polyakovTwoTime E d k - (polyakovMu1 E d) ^ 2| ≤
      (1 - (kernelCMin (spatialTorus3D L) β / kernelCMax (spatialTorus3D L) β) ^ 2) ^ k *
        l2Var (groundStateMeasure E) (windingAdjObs L d) ∧
    (1 - (1 - (kernelCMin (spatialTorus3D L) β / kernelCMax (spatialTorus3D L) β) ^ 2) ^ k) *
        l2Var (groundStateMeasure E) (windingAdjObs L d) ≤
      polyakovDissip E d k := by
  let μ1 : ℝ := polyakovMu1 E d
  let fc : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)) :=
    windingAdjObs L d - μ1 • (1 : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))
  have hfc_mean : l2Mean (groundStateMeasure E) fc = 0 := by
    unfold l2Mean
    have hpt : (fun U => fc U) = fun U => windingAdjObs L d U - μ1 := by
      funext U; change windingAdjObs L d U - μ1 * 1 = _; ring
    rw [hpt, integral_sub ((windingAdjObs L d).integrable _) (integrable_const μ1),
        integral_const, probReal_univ, one_smul]
    change polyakovMu1 E d - polyakovMu1 E d = 0
    ring
  -- Show `(doobMarkovOp E)^[k] fc = (doobMarkovOp E)^[k] (windingAdjObs L d) - μ1 • 1`
  have hiter_const : ∀ n : ℕ,
      (doobMarkovOp E)^[n] (μ1 • (1 : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))) =
        μ1 • (1 : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, doobMarkovOp_one]
  have hiter_sub : ∀ (a b : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) (n : ℕ),
      (doobMarkovOp E)^[n] (a - b) = (doobMarkovOp E)^[n] a - (doobMarkovOp E)^[n] b := by
    intro a b n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
          ih, map_sub]
  have hfc_iter : (doobMarkovOp E)^[k] fc =
      (doobMarkovOp E)^[k] (windingAdjObs L d) -
        μ1 • (1 : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) := by
    dsimp only [fc]
    rw [hiter_sub, hiter_const]
  -- Exact identity: `C_k - μ₁² = ⟨fc, P_E^k fc⟩`
  have hcov_eq : polyakovTwoTime E d k - (polyakovMu1 E d) ^ 2 =
      l2Inner (groundStateMeasure E) fc ((doobMarkovOp E)^[k] fc) := by
    have hP_mean : l2Mean (groundStateMeasure E) ((doobMarkovOp E)^[k] fc) = 0 :=
      (doobMarkovOp_iter_l2Norm_le hβ E fc hfc_mean k).1
    have hP_w_mean : l2Mean (groundStateMeasure E) ((doobMarkovOp E)^[k] (windingAdjObs L d)) = μ1 := by
      have hsub_m : l2Mean (groundStateMeasure E) ((doobMarkovOp E)^[k] fc) =
          l2Mean (groundStateMeasure E) ((doobMarkovOp E)^[k] (windingAdjObs L d)) - μ1 := by
        rw [hfc_iter]
        unfold l2Mean
        have hpt : (fun U => (((doobMarkovOp E)^[k] (windingAdjObs L d)) -
              μ1 • (1 : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))) U) =
            fun U => ((doobMarkovOp E)^[k] (windingAdjObs L d)) U - μ1 := by
          funext U; change ((doobMarkovOp E)^[k] (windingAdjObs L d)) U - μ1 * 1 = _; ring
        rw [hpt, integral_sub (((doobMarkovOp E)^[k] (windingAdjObs L d)).integrable _)
          (integrable_const μ1), integral_const, probReal_univ, one_smul]
      linarith
    have hmem1 := memLp_boundedObs (groundStateMeasure E) (windingAdjObs L d)
    have hmem2 := memLp_boundedObs (groundStateMeasure E) ((doobMarkovOp E)^[k] (windingAdjObs L d))
    have hcov := l2Cov_eq_integral_mul_sub_mul_mean (groundStateMeasure E) hmem1 hmem2
    rw [hP_w_mean] at hcov
    have hlhs : l2Cov (groundStateMeasure E) (windingAdjObs L d) ((doobMarkovOp E)^[k] (windingAdjObs L d)) =
        l2Inner (groundStateMeasure E) fc ((doobMarkovOp E)^[k] fc) := by
      unfold l2Cov l2Inner
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      rw [hfc_iter, hP_w_mean]
      change (windingAdjObs L d U - μ1) * (((doobMarkovOp E)^[k] (windingAdjObs L d)) U - μ1) =
        (windingAdjObs L d U - μ1 * 1) * (((doobMarkovOp E)^[k] (windingAdjObs L d)) U - μ1 * 1)
      ring
    rw [← hlhs, hcov]
    dsimp only [μ1]
    unfold polyakovTwoTime l2Inner polyakovMu1
    ring
  -- Apply Cauchy–Schwarz and `doobMarkovOp_iter_l2Norm_le`
  have hnorm_fc : l2Norm (groundStateMeasure E) fc ^ 2 =
      l2Var (groundStateMeasure E) (windingAdjObs L d) := by
    rw [l2Norm, Real.sq_sqrt (l2NormSq_nonneg _ _), ← l2Inner_self_eq_l2NormSq]
    unfold l2Inner l2Var
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    change (windingAdjObs L d U - μ1 * 1) * (windingAdjObs L d U - μ1 * 1) =
      (windingAdjObs L d U - μ1) ^ 2
    ring
  have hcs : |l2Inner (groundStateMeasure E) fc ((doobMarkovOp E)^[k] fc)| ≤
      l2Norm (groundStateMeasure E) fc * l2Norm (groundStateMeasure E) ((doobMarkovOp E)^[k] fc) := by
    have hP_mean : l2Mean (groundStateMeasure E) ((doobMarkovOp E)^[k] fc) = 0 :=
      (doobMarkovOp_iter_l2Norm_le hβ E fc hfc_mean k).1
    have hcov_in : l2Inner (groundStateMeasure E) fc ((doobMarkovOp E)^[k] fc) =
        l2Cov (groundStateMeasure E) fc ((doobMarkovOp E)^[k] fc) := by
      unfold l2Inner l2Cov
      rw [hfc_mean, hP_mean]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      ring
    have hvar1 : l2Var (groundStateMeasure E) fc = l2Norm (groundStateMeasure E) fc ^ 2 := by
      rw [l2Norm, Real.sq_sqrt (l2NormSq_nonneg _ _), ← l2Inner_self_eq_l2NormSq]
      unfold l2Var l2Inner
      rw [hfc_mean]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      ring
    have hvar2 : l2Var (groundStateMeasure E) ((doobMarkovOp E)^[k] fc) =
        l2Norm (groundStateMeasure E) ((doobMarkovOp E)^[k] fc) ^ 2 := by
      rw [l2Norm, Real.sq_sqrt (l2NormSq_nonneg _ _), ← l2Inner_self_eq_l2NormSq]
      unfold l2Var l2Inner
      rw [hP_mean]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      ring
    rw [hcov_in]
    have h1 := abs_l2Cov_le_sqrt_mul_sqrt (groundStateMeasure E)
      (memLp_boundedObs _ fc) (memLp_boundedObs _ ((doobMarkovOp E)^[k] fc))
    rw [hvar1, hvar2, Real.sqrt_sq (l2Norm_nonneg _ _), Real.sqrt_sq (l2Norm_nonneg _ _)] at h1
    exact h1
  have hiter := (doobMarkovOp_iter_l2Norm_le hβ E fc hfc_mean k).2
  have hbound : |polyakovTwoTime E d k - (polyakovMu1 E d) ^ 2| ≤
      (1 - (kernelCMin (spatialTorus3D L) β / kernelCMax (spatialTorus3D L) β) ^ 2) ^ k *
        l2Var (groundStateMeasure E) (windingAdjObs L d) := by
    rw [hcov_eq]
    calc |l2Inner (groundStateMeasure E) fc ((doobMarkovOp E)^[k] fc)|
        ≤ l2Norm (groundStateMeasure E) fc * l2Norm (groundStateMeasure E) ((doobMarkovOp E)^[k] fc) := hcs
      _ ≤ l2Norm (groundStateMeasure E) fc *
            ((1 - (kernelCMin (spatialTorus3D L) β / kernelCMax (spatialTorus3D L) β) ^ 2) ^ k *
              l2Norm (groundStateMeasure E) fc) :=
            mul_le_mul_of_nonneg_left hiter (l2Norm_nonneg _ _)
      _ = (1 - (kernelCMin (spatialTorus3D L) β / kernelCMax (spatialTorus3D L) β) ^ 2) ^ k *
            l2Norm (groundStateMeasure E) fc ^ 2 := by ring
      _ = (1 - (kernelCMin (spatialTorus3D L) β / kernelCMax (spatialTorus3D L) β) ^ 2) ^ k *
            l2Var (groundStateMeasure E) (windingAdjObs L d) := by rw [hnorm_fc]
  refine ⟨hbound, ?_⟩
  rw [windingAdj_dissip_eq_var_sub_cov]
  have hle := (abs_le.mp hbound).2
  linarith

/-- **Exact Volume-Scaling Obstruction of Global Kernel Minorization:**
    On `spatialTorus3D L`, `(kernelCMin / kernelCMax)² = exp(-24 * β * L³)` (for `β ≥ 0`),
    which vanishes exponentially in the spatial volume `L³`. Thus global Doeblin minorization
    cannot supply a volume-uniform bound `Q_k ≥ c V` at physical `k ≈ s/a`; a genuine local
    two-time estimate on `C_k - μ₁²` is required. -/
theorem wilson_doeblin_volume_obstruction {β : ℝ} :
    (kernelCMin (spatialTorus3D L) β / kernelCMax (spatialTorus3D L) β) ^ 2 =
      Real.exp (-24 * β * (L : ℝ) ^ 3) := by
  unfold kernelCMin kernelCMax
  have hPlaq : (Fintype.card (spatialTorus3D L).Plaq : ℝ) = 3 * (L : ℝ) ^ 3 := by
    change (Fintype.card ((Fin L × Fin L × Fin L) × Fin 3) : ℝ) = 3 * (L : ℝ) ^ 3
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast; ring
  have hEdge : (Fintype.card (spatialTorus3D L).Edge : ℝ) = 3 * (L : ℝ) ^ 3 := by
    change (Fintype.card ((Fin L × Fin L × Fin L) × Fin 3) : ℝ) = 3 * (L : ℝ) ^ 3
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast; ring
  rw [← Real.exp_sub, ← Real.exp_nat_mul]
  congr 1
  rw [hPlaq, hEdge]
  push_cast
  ring

end VarianceDiagnosticsAndWilsonBounds

-- Axiom audits (must be strictly standard: [propext, Classical.choice, Quot.sound])
#print axioms su2AdjChar_sq
#print axioms windingAdjObs_gaugeInvariant
#print axioms windingAdjObs_comp_spatialBlockMap
#print axioms windingAdjObs_measurable_coarse
#print axioms windingAdj_second_moment_eq
#print axioms windingAdj_var_eq_three_moments
#print axioms windingAdj_dissip_eq_three_moments
#print axioms windingAdj_dissip_eq_var_sub_cov
#print axioms polyakovTwoTime_eq_transferPow
#print axioms polyakovMu1_mem_Icc
#print axioms polyakovMu2_mem_Icc
#print axioms windingAdj_var_le_five_mul_three_sub_mu1
#print axioms windingAdj_var_ge_of_small_moments
#print axioms adjTemporalLinkCoeff_bounds
#print axioms windingAdj_wilson_doeblin_dissip_ge
#print axioms wilson_doeblin_volume_obstruction

end

end MathIR.YM.SU2WindingPolyakovTerminalDiagnostic
