/-
  MathIR/YM/SU2CellFiltrationRefinementAuditBridge.lean
  -----------------------------------------------------
  P0 Cell-Filtration Refinement & Localized Dirichlet Comparison Audit (`seq 4049`,
  2026-12-02, Lean 4.32.0):
  Constructs a literal cell-filtration refinement of the implemented two-slice slab map
  `slabBlockStep L` (`SU2SlabConfined4DBlockingBridge`), audits the global overlap hypothesis
  `hov` against `doobDissip E 1 f` (exact unrestricted `β = 0` refutation with `L³` blowup
  plus the low-energy spectral escape `∑ (1 - λ_c) ≤ 2 (1 - ∏ λ_c)`), and proves exact
  single-cell conditional-variance bounds, conditional tensorization under spatial mixing,
  and the exact unconstrained `β = 0` product-measure cellwise comparison
  (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`, zero `admit`,
  zero `axiom`, zero `unsafe`, zero `native_decide`, zero `implemented_by`, zero warnings,
  standard axioms `[propext, Classical.choice, Quot.sound]` only).

  What IS formally proved (all KERNEL-CHECKED):
  1. **Section 1 — Literal Cell-Filtration Refinement of `slabBlockStep L`:**
     - `cellFineEdges L X`: the 24 fine spatial edges on `spatialTorus3D (2 * L)` whose source
       vertex maps under `fineSiteToCoarse L` to coarse site `X : (spatialTorus3D L).Site`.
       Proved: `(cellFineEdges L X).card = 24` (`cellFineEdges_card`), pairwise disjointness
       (`cellFineEdges_disjoint`), and exact partition of `(spatialTorus3D (2 * L)).Edge`
       (`cellFineEdges_cover`).
     - `twoSliceLaw E := (groundStateMeasure E) ⊗ₘ (doobKernelK E)`: stationary two-slice
       Markov law on `SpatialConfig (spatialTorus3D (2 * L)) × SpatialConfig (spatialTorus3D (2 * L))`
       with `IsProbabilityMeasure (twoSliceLaw E)` and exact `Prod.fst` marginal
       `groundStateMeasure E` (`twoSliceLaw_fst_marginal`).
     - `slabCellFiltration L : Fin (L ^ 3 + 1) → MeasurableSpace (Cfg₂ × Cfg₂)`:
       starts at `slabCellFiltration L 0 = MeasurableSpace.comap (slabBlockStep L) inferInstance`
       and sequentially adjoins the 24 slice-0 fine links of coarse cell `c : Fin (L ^ 3)`.
       Proved: monotonicity (`slabCellFiltration_monotone`), ambient measurability
       (`slabCellFiltration_le_ambient`), slice-0 generation at the final step
       (`slabCellFiltration_last_ge_slice0`), and exact cell-by-cell conditional-variance
       Pythagoras (`slabCellFiltration_pythagoras`) instantiating `increasing_condExp_pythagoras`
       on `twoSliceLaw E`.
  2. **Section 2 — Exact Audit of `hov` (Summing Local Cell Energies Against `doobDissip`):**
     - `cellExtSigma L c` and `cellLocalEnergy E c f := ∫ (f - π[f | cellExtSigma L c])² dπ`.
     - **Part 2A (`hov_refuted_unrestricted_beta_zero`):**
       Constructs `canonicalBetaZeroEigenpair` at `β = 0`, proves for ANY
       `E0 : PrincipalEigenpair S 0` that `groundStateMeasure E0 = sliceHaar S` and
       `doobMarkovOp E0 f U = ∫ V, f V ∂sliceHaar S`, and evaluates the `L³`-cell product witness
       `cellProdWitness L U = ∏ c : Fin (L ^ 3), (2 * halfReTr (U (cellRepEdge L c)))`:
       `l2NormSq (sliceHaar _) (cellProdWitness L) = 1`, `doobDissip E0 1 (cellProdWitness L) = 1`,
       `cellLocalEnergy E0 c (cellProdWitness L) = 1` for every `c`, hence
       `∑ c, cellLocalEnergy E0 c (cellProdWitness L) = (L : ℝ) ^ 3`.
       Concludes `hov_refuted_unrestricted_beta_zero`: no `L`-independent `M_ov` can satisfy
       `∑ c, cellLocalEnergy E0 c f ≤ M_ov * doobDissip E0 1 f` for all `f`.
     - **Part 2B (`sum_one_sub_le_two_one_sub_prod`):**
       Low-energy spectral escape: for `lam : Fin N → ℝ` with `∀ c, 0 ≤ lam c ≤ 1` and
       `1 / 2 ≤ ∏ c, lam c`, `∑ c, (1 - lam c) ≤ 2 * (1 - ∏ c, lam c)`.
  3. **Section 3 — Conditioning & Single-Cell Increment Comparison:**
     - `cellIncrement_le_remaining_condVar`: exact conditional-variance monotonicity bound
       `V_c(f) ≤ ∫ (f₀ - μ₂[f₀ | m_c])² dμ₂`.
     - `cellIncrement_le_of_conditional_mixing`: exact conditional tensorization bound
       `V_c(f) ≤ 2 * (1 + ε_mix) * ∫ (f₀ - μ₂[f₀ | ext_c])² dμ₂` (and sharp factor `1` when
       `ε_mix = 0`, `cellIncrement_le_of_exact_condIndep`), isolating the exact conditional mixing
       defect `∫ (μ₂[g_c | m_{c+1}] - μ₂[g_c | m_c])² dμ₂` caused by `slabBlockStep`'s nonlinear
       `su2MatPolarProj` coupling and non-monotone conditioning direction (`m_c ⊊ ext_c`).
     - `unconstrained_cellIncrement_le_cellLocalEnergy_beta_zero`: exact cellwise comparison
       `∫ (π[f | m_{c+1}^{unc}] - π[f | m_c^{unc}])² dπ ≤ cellLocalEnergy E0 c f` for the
       unconstrained cell filtration on `sliceHaar` at `β = 0` via product-measure Fubini
       conditional independence.

  classification: derived_lemma (literal cell-filtration refinement of `slabBlockStep L`,
    exact `β = 0` refutation of unrestricted `hov` with `L³` blowup, low-energy spectral
    escape inequality, conditional tensorization / mixing-defect isolation, and exact
    unconstrained `β = 0` cellwise comparison).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Does NOT prove `hov` (`∑ c, cellLocalEnergy E c f ≤ M_ov * doobDissip E 1 f`) for low-energy
    transfer eigenfunctions at `β > 0` (it refutes unrestricted `hov` at `β = 0` and proves the
    algebraic low-energy escape inequality for product spectra).
  - Does NOT prove conditional mixing `ε_mix = O(1)` for the coupled 4D `SU(2)` Wilson measure
    `twoSliceLaw E` conditioned on `slabBlockStep L` at `β > 0`.
  - Does NOT prove the good-cell local Poincaré constant `κ_good` on the nonlinear 4D `SU(2)`
    Wilson measure or close the `SU(2)` mass gap (`scope: "exploratory_research"`).
  - Does NOT count the tagged bare-slice chessboard contraction alone as a cellwise comparison.
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.CanonicalSU2WilsonMeasure
import MathIR.YM.CanonicalTransferOperatorVacuum
import MathIR.YM.SU2SlabConfined4DBlockingBridge
import MathIR.YM.SU2LocalAdditiveBlockAbsorptionBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory Filter ProbabilityTheory
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.CanonicalSU2Wilson
open MathIR.YM.SU2WilsonBadExteriorEscape
open MathIR.YM.SU2DoobMultiStepLyapunovKilled
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.SU2MultiscaleSpectralAssembly
open MathIR.YM.SU2WilsonNestedBlockingInstantiation
open MathIR.YM.SU2SlabConfined4DBlocking
open MathIR.YM.SU2LocalAdditiveBlockAbsorption

namespace MathIR.YM.SU2CellFiltrationRefinementAudit

noncomputable section

-- ============================================================================
-- Section 1: Literal Cell-Filtration Refinement of `slabBlockStep L`
-- ============================================================================

section CellFiltration

/-- Fine-to-coarse vertex projection on `spatialTorus3D (2 * L) → spatialTorus3D L`:
    divides each coordinate by `2`. -/
def fineSiteToCoarse (L : ℕ) [NeZero L]
    (p : (spatialTorus3D (2 * L)).Site) : (spatialTorus3D L).Site :=
  (⟨p.1.val / 2, by have := p.1.isLt; omega⟩,
   ⟨p.2.1.val / 2, by have := p.2.1.isLt; omega⟩,
   ⟨p.2.2.val / 2, by have := p.2.2.isLt; omega⟩)

/-- The `24` fine spatial edges of `spatialTorus3D (2 * L)` belonging to coarse cell `X`:
    all edges whose source vertex projects to `X` under `fineSiteToCoarse L`. -/
def cellFineEdges (L : ℕ) [NeZero L]
    (X : (spatialTorus3D L).Site) : Finset ((spatialTorus3D (2 * L)).Edge) :=
  Finset.univ.filter (fun e => fineSiteToCoarse L e.1 = X)

/-- Local offset coordinates `(Fin 2 × Fin 2 × Fin 2) × Fin 3` biject onto `cellFineEdges L X`. -/
def cellFineEdgeEquiv (L : ℕ) [NeZero L] (X : (spatialTorus3D L).Site) :
    ((Fin 2 × Fin 2 × Fin 2) × Fin 3) ≃ { e : (spatialTorus3D (2 * L)).Edge // e ∈ cellFineEdges L X } where
  toFun q :=
    ⟨((⟨2 * X.1.val + q.1.1.val, by have := X.1.isLt; have := q.1.1.isLt; omega⟩,
       ⟨2 * X.2.1.val + q.1.2.1.val, by have := X.2.1.isLt; have := q.1.2.1.isLt; omega⟩,
       ⟨2 * X.2.2.val + q.1.2.2.val, by have := X.2.2.isLt; have := q.1.2.2.isLt; omega⟩), q.2),
      by
        simp only [cellFineEdges, Finset.mem_filter, Finset.mem_univ, true_and, fineSiteToCoarse]
        refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
        · dsimp only; have := q.1.1.isLt; omega
        · dsimp only; have := q.1.2.1.isLt; omega
        · dsimp only; have := q.1.2.2.isLt; omega⟩
  invFun e :=
    (((⟨e.1.1.1.val % 2, by omega⟩,
       ⟨e.1.1.2.1.val % 2, by omega⟩,
       ⟨e.1.1.2.2.val % 2, by omega⟩), e.1.2))
  left_inv q := by
    refine Prod.ext (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))) rfl
    · dsimp only; have := q.1.1.isLt; omega
    · dsimp only; have := q.1.2.1.isLt; omega
    · dsimp only; have := q.1.2.2.isLt; omega
  right_inv e := by
    have hmem : fineSiteToCoarse L e.1.1 = X := (Finset.mem_filter.mp e.2).2
    have hx : e.1.1.1.val / 2 = X.1.val := congrArg (fun p => p.1.val) hmem
    have hy : e.1.1.2.1.val / 2 = X.2.1.val := congrArg (fun p => p.2.1.val) hmem
    have hz : e.1.1.2.2.val / 2 = X.2.2.val := congrArg (fun p => p.2.2.val) hmem
    apply Subtype.ext
    refine Prod.ext (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))) rfl <;>
      · dsimp only; omega

/-- Every coarse cell `X` contains exactly `24` fine spatial edges (`2³` fine sites × `3` axes). -/
theorem cellFineEdges_card (L : ℕ) [NeZero L] (X : (spatialTorus3D L).Site) :
    (cellFineEdges L X).card = 24 := by
  have hcard : Fintype.card { e : (spatialTorus3D (2 * L)).Edge // e ∈ cellFineEdges L X } =
      Fintype.card ((Fin 2 × Fin 2 × Fin 2) × Fin 3) :=
    Fintype.card_congr (cellFineEdgeEquiv L X).symm
  rw [Fintype.card_coe] at hcard
  simpa using hcard

/-- Distinct coarse cells have disjoint fine-edge sets. -/
theorem cellFineEdges_disjoint (L : ℕ) [NeZero L]
    {X Y : (spatialTorus3D L).Site} (hXY : X ≠ Y) :
    Disjoint (cellFineEdges L X) (cellFineEdges L Y) := by
  rw [Finset.disjoint_left]
  intro e heX heY
  have hX : fineSiteToCoarse L e.1 = X := (Finset.mem_filter.mp heX).2
  have hY : fineSiteToCoarse L e.1 = Y := (Finset.mem_filter.mp heY).2
  exact hXY (hX.symm.trans hY)

/-- Every fine spatial edge belongs to a unique coarse cell `X`. -/
theorem cellFineEdges_cover (L : ℕ) [NeZero L]
    (e : (spatialTorus3D (2 * L)).Edge) :
    ∃! X : (spatialTorus3D L).Site, e ∈ cellFineEdges L X := by
  refine ⟨fineSiteToCoarse L e.1, ?_, ?_⟩
  · simp [cellFineEdges]
  · intro Y hY
    exact ((Finset.mem_filter.mp hY).2).symm

/-- Number of coarse sites on `spatialTorus3D L` equals `L ^ 3`. -/
lemma card_coarseSite (L : ℕ) [NeZero L] :
    Fintype.card (spatialTorus3D L).Site = L ^ 3 := by
  change Fintype.card (Fin L × Fin L × Fin L) = L ^ 3
  simp [pow_succ, mul_assoc]

/-- Canonical enumeration of the `L ^ 3` coarse sites on `spatialTorus3D L`. -/
def coarseSiteEquiv (L : ℕ) [NeZero L] :
    Fin (L ^ 3) ≃ (spatialTorus3D L).Site :=
  (Fintype.equivFinOfCardEq (card_coarseSite L)).symm

/-- Stationary two-slice Markov law `(groundStateMeasure E) ⊗ₘ (doobKernelK E)` on
    `SpatialConfig (spatialTorus3D (2 * L)) × SpatialConfig (spatialTorus3D (2 * L))`. -/
def twoSliceLaw {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D (2 * L)) β) :
    Measure (SpatialConfig (spatialTorus3D (2 * L)) × SpatialConfig (spatialTorus3D (2 * L))) :=
  (groundStateMeasure E) ⊗ₘ (doobKernelK E)

instance isProbabilityMeasure_twoSliceLaw {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D (2 * L)) β) :
    IsProbabilityMeasure (twoSliceLaw E) := by
  unfold twoSliceLaw
  infer_instance

/-- The `Prod.fst` marginal of `twoSliceLaw E` is `groundStateMeasure E`. -/
theorem twoSliceLaw_fst_marginal {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D (2 * L)) β) :
    (twoSliceLaw E).map Prod.fst = groundStateMeasure E := by
  unfold twoSliceLaw
  exact Measure.fst_compProd (groundStateMeasure E) (doobKernelK E)

/-- Sub-σ-algebra on the two-slice slab generated by the `24` slice-0 fine links of cell `c`. -/
@[implicit_reducible]
def cellSlice0Sigma (L : ℕ) [NeZero L] (c : Fin (L ^ 3)) :
    MeasurableSpace (SpatialConfig (spatialTorus3D (2 * L)) ×
      SpatialConfig (spatialTorus3D (2 * L))) :=
  MeasurableSpace.comap
    (fun S : SpatialConfig (spatialTorus3D (2 * L)) × SpatialConfig (spatialTorus3D (2 * L)) =>
      fun e : { e // e ∈ cellFineEdges L (coarseSiteEquiv L c) } => S.1 e.1)
    inferInstance

lemma cellSlice0Sigma_le_ambient (L : ℕ) [NeZero L] (c : Fin (L ^ 3)) :
    cellSlice0Sigma L c ≤ (inferInstance : MeasurableSpace _) := by
  have hm : Measurable (fun S : SpatialConfig (spatialTorus3D (2 * L)) ×
      SpatialConfig (spatialTorus3D (2 * L)) =>
      fun e : { e // e ∈ cellFineEdges L (coarseSiteEquiv L c) } => S.1 e.1) :=
    measurable_pi_lambda _ fun e => (measurable_pi_apply e.1).comp measurable_fst
  exact hm.comap_le

/-- Recursive helper defining the cell-by-cell refinement of `slabBlockStep L`. -/
@[implicit_reducible]
def slabCellFiltrationNat (L : ℕ) [NeZero L] :
    ℕ → MeasurableSpace (SpatialConfig (spatialTorus3D (2 * L)) ×
      SpatialConfig (spatialTorus3D (2 * L)))
  | 0 => MeasurableSpace.comap (slabBlockStep L) inferInstance
  | k + 1 =>
      if hk : k < L ^ 3 then
        slabCellFiltrationNat L k ⊔ cellSlice0Sigma L ⟨k, hk⟩
      else
        slabCellFiltrationNat L k

/-- **Literal Cell-Filtration Refinement of `slabBlockStep L`:**
    Starts at `m 0 = σ(slabBlockStep L)` and at step `c + 1` reveals the `24` slice-0 fine links
    in coarse cell `c : Fin (L ^ 3)`. -/
@[implicit_reducible]
def slabCellFiltration (L : ℕ) [NeZero L] :
    Fin (L ^ 3 + 1) → MeasurableSpace (SpatialConfig (spatialTorus3D (2 * L)) ×
      SpatialConfig (spatialTorus3D (2 * L))) :=
  fun i => slabCellFiltrationNat L i.val

lemma slabCellFiltration_zero (L : ℕ) [NeZero L] :
    slabCellFiltration L 0 = MeasurableSpace.comap (slabBlockStep L) inferInstance := rfl

lemma slabCellFiltration_succ (L : ℕ) [NeZero L] (c : Fin (L ^ 3)) :
    slabCellFiltration L c.succ =
      slabCellFiltration L c.castSucc ⊔ cellSlice0Sigma L c := by
  simp only [slabCellFiltration, Fin.val_succ, Fin.val_castSucc, slabCellFiltrationNat,
    dif_pos c.isLt]

lemma slabCellFiltrationNat_monotone (L : ℕ) [NeZero L] :
    Monotone (slabCellFiltrationNat L) := by
  refine monotone_nat_of_le_succ fun k => ?_
  dsimp only [slabCellFiltrationNat]
  split_ifs
  · exact le_sup_left
  · exact le_rfl

/-- `slabCellFiltration L` is monotone across `Fin (L ^ 3 + 1)`. -/
theorem slabCellFiltration_monotone (L : ℕ) [NeZero L] :
    Monotone (slabCellFiltration L) :=
  fun _ _ h => slabCellFiltrationNat_monotone L h

/-- Stepwise monotonicity `m c.castSucc ≤ m c.succ`. -/
theorem slabCellFiltration_step_le (L : ℕ) [NeZero L] (c : Fin (L ^ 3)) :
    slabCellFiltration L c.castSucc ≤ slabCellFiltration L c.succ :=
  slabCellFiltration_monotone L (Fin.castSucc_le_succ c)

lemma slabCellFiltrationNat_le_ambient (L : ℕ) [NeZero L] :
    ∀ k : ℕ, slabCellFiltrationNat L k ≤ (inferInstance : MeasurableSpace _)
  | 0 => (measurable_slabBlockStep L).comap_le
  | k + 1 => by
      dsimp only [slabCellFiltrationNat]
      split_ifs with hk
      · exact sup_le (slabCellFiltrationNat_le_ambient L k)
          (cellSlice0Sigma_le_ambient L ⟨k, hk⟩)
      · exact slabCellFiltrationNat_le_ambient L k

/-- Every level of `slabCellFiltration L` is a sub-σ-algebra of the ambient product σ-algebra. -/
theorem slabCellFiltration_le_ambient (L : ℕ) [NeZero L] (i : Fin (L ^ 3 + 1)) :
    slabCellFiltration L i ≤ (inferInstance : MeasurableSpace _) :=
  slabCellFiltrationNat_le_ambient L i.val

/-- The final σ-algebra `slabCellFiltration L (Fin.last (L ^ 3))` generates the full slice-0
    configuration `U₀ = Prod.fst S`. -/
theorem slabCellFiltration_last_ge_slice0 (L : ℕ) [NeZero L] :
    MeasurableSpace.comap
      (Prod.fst : SpatialConfig (spatialTorus3D (2 * L)) ×
        SpatialConfig (spatialTorus3D (2 * L)) → SpatialConfig (spatialTorus3D (2 * L)))
      inferInstance ≤ slabCellFiltration L (Fin.last (L ^ 3)) := by
  change MeasurableSpace.comap Prod.fst MeasurableSpace.pi ≤ slabCellFiltration L (Fin.last (L ^ 3))
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine iSup_le fun e => ?_
  rw [MeasurableSpace.comap_comp]
  let c : Fin (L ^ 3) := (coarseSiteEquiv L).symm (fineSiteToCoarse L e.1)
  have hec : e ∈ cellFineEdges L (coarseSiteEquiv L c) := by
    simp [cellFineEdges, c]
  have hcoord : MeasurableSpace.comap
      (fun S : SpatialConfig (spatialTorus3D (2 * L)) × SpatialConfig (spatialTorus3D (2 * L)) =>
        S.1 e) inferInstance ≤ cellSlice0Sigma L c := by
    let proj : ({ e' // e' ∈ cellFineEdges L (coarseSiteEquiv L c) } → SU2Mat) → SU2Mat :=
      fun u => u ⟨e, hec⟩
    have hcomp : (fun S : SpatialConfig (spatialTorus3D (2 * L)) ×
        SpatialConfig (spatialTorus3D (2 * L)) => S.1 e) =
        proj ∘ (fun S => fun e' : { e' // e' ∈ cellFineEdges L (coarseSiteEquiv L c) } => S.1 e'.1) :=
      rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (measurable_pi_apply (⟨e, hec⟩ : { e' // e' ∈ cellFineEdges L (coarseSiteEquiv L c) })).comap_le
  exact hcoord.trans
    (le_sup_right.trans
      ((slabCellFiltration_succ L c).symm.le.trans
        (slabCellFiltration_monotone L (Fin.le_last c.succ))))

/-- Slice-0 observable lift `f₀(U₀, U₁) := f(U₀)`. -/
def liftSlice0 {L : ℕ} [NeZero L]
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * L)))) :
    SpatialConfig (spatialTorus3D (2 * L)) × SpatialConfig (spatialTorus3D (2 * L)) → ℝ :=
  fun S => f S.1

lemma memLp_liftSlice0 {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D (2 * L)) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * L)))) :
    MemLp (liftSlice0 f) 2 (twoSliceLaw E) := by
  rcases f.bounded' with ⟨C, hC⟩
  have hm : AEStronglyMeasurable (liftSlice0 f) (twoSliceLaw E) :=
    (f.measurable'.comp measurable_fst).aestronglyMeasurable
  exact MemLp.of_bound hm C (Eventually.of_forall fun S =>
    (Real.norm_eq_abs _).trans_le (hC S.1))

lemma stronglyMeasurable_liftSlice0_last {L : ℕ} [NeZero L]
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * L)))) :
    StronglyMeasurable[slabCellFiltration L (Fin.last (L ^ 3))] (liftSlice0 f) := by
  have hm_fst : Measurable[MeasurableSpace.comap
      (Prod.fst : SpatialConfig (spatialTorus3D (2 * L)) ×
        SpatialConfig (spatialTorus3D (2 * L)) → SpatialConfig (spatialTorus3D (2 * L)))
      inferInstance] (liftSlice0 f) :=
    f.measurable'.comp (Measurable.of_comap_le le_rfl)
  exact (hm_fst.mono (slabCellFiltration_last_ge_slice0 L) le_rfl).stronglyMeasurable

/-- **Exact Cell-by-Cell Conditional-Variance Pythagoras on `twoSliceLaw E`:**
    Instantiates `increasing_condExp_pythagoras` for the literal cell-filtration refinement of
    `slabBlockStep L`:
    `∫ (f(U₀) - μ₂[f(U₀) | σ(slabBlockStep L)])² dμ₂ = ∑ c, ∫ (μ₂[f₀ | m_{c+1}] - μ₂[f₀ | m_c])² dμ₂`. -/
theorem slabCellFiltration_pythagoras {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D (2 * L)) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * L)))) :
    ∫ S, (liftSlice0 f S -
        (twoSliceLaw E)[liftSlice0 f | slabCellFiltration L 0] S) ^ 2 ∂(twoSliceLaw E) =
      ∑ c : Fin (L ^ 3),
        ∫ S, ((twoSliceLaw E)[liftSlice0 f | slabCellFiltration L c.succ] S -
          (twoSliceLaw E)[liftSlice0 f | slabCellFiltration L c.castSucc] S) ^ 2
          ∂(twoSliceLaw E) := by
  have hpyth := increasing_condExp_pythagoras (μ := twoSliceLaw E) (slabCellFiltration L)
    (slabCellFiltration_le_ambient L) (slabCellFiltration_step_le L) (memLp_liftSlice0 E f)
  have hlast : (twoSliceLaw E)[liftSlice0 f | slabCellFiltration L (Fin.last (L ^ 3))] =
      liftSlice0 f :=
    condExp_of_stronglyMeasurable (slabCellFiltration_le_ambient L (Fin.last (L ^ 3)))
      (stronglyMeasurable_liftSlice0_last f) ((memLp_liftSlice0 E f).integrable one_le_two)
  simpa [hlast] using hpyth

end CellFiltration

-- ============================================================================
-- Section 2: Exact Audit of `hov` (Refutation at `β = 0` & Low-Energy Escape)
-- ============================================================================

section OverlapAudit

/-- Single-slice cell-exterior σ-algebra generated by all fine edges outside coarse cell `c`. -/
@[implicit_reducible]
def cellExtSigma (L : ℕ) [NeZero L] (c : Fin (L ^ 3)) :
    MeasurableSpace (SpatialConfig (spatialTorus3D (2 * L))) :=
  MeasurableSpace.comap
    (fun U : SpatialConfig (spatialTorus3D (2 * L)) =>
      fun e : { e // e ∉ cellFineEdges L (coarseSiteEquiv L c) } => U e.1)
    inferInstance

lemma cellExtSigma_le_ambient (L : ℕ) [NeZero L] (c : Fin (L ^ 3)) :
    cellExtSigma L c ≤ (inferInstance : MeasurableSpace _) := by
  have hm : Measurable (fun U : SpatialConfig (spatialTorus3D (2 * L)) =>
      fun e : { e // e ∉ cellFineEdges L (coarseSiteEquiv L c) } => U e.1) :=
    measurable_pi_lambda _ fun e => measurable_pi_apply e.1
  exact hm.comap_le

/-- Single-slice local cell Dirichlet energy (conditional variance given the cell exterior):
    `cellLocalEnergy E c f := ∫ (f - π[f | cellExtSigma L c])² dπ`. -/
def cellLocalEnergy {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D (2 * L)) β)
    (c : Fin (L ^ 3)) (f : SpatialConfig (spatialTorus3D (2 * L)) → ℝ) : ℝ :=
  ∫ U, (f U - (groundStateMeasure E)[f | cellExtSigma L c] U) ^ 2 ∂(groundStateMeasure E)

-- ---- Part 2A: Exact `β = 0` Principal Eigenpair & Unrestricted `hov` Refutation ----

lemma wilsonTransferKernel_beta_zero (S : SpatialSlice) (U V : SpatialConfig S) :
    wilsonTransferKernel S 0 U V = 1 := by
  unfold wilsonTransferKernel
  simp

lemma transferOp_beta_zero_apply (S : SpatialSlice)
    (f : BoundedMeasurableObs (SpatialConfig S)) (U : SpatialConfig S) :
    transferOp S 0 f U = ∫ V, f V ∂(sliceHaar S) := by
  change ∫ V, wilsonTransferKernel S 0 U V * f V ∂(sliceHaar S) = _
  simp [wilsonTransferKernel_beta_zero]

/-- Explicit canonical principal eigenpair `(r₀ = 1, ψ₀ ≡ 1)` at `β = 0`. -/
def canonicalBetaZeroEigenpair (S : SpatialSlice) : PrincipalEigenpair S 0 where
  r0 := 1
  r0_pos := one_pos
  ψ0 := 1
  m_ψ := 1
  m_ψ_pos := one_pos
  ψ0_lower _ := le_rfl
  eigen := by
    ext U
    rw [transferOp_beta_zero_apply]
    change ∫ _, (1 : ℝ) ∂(sliceHaar S) = 1 * 1
    rw [integral_const, probReal_univ, one_smul, mul_one]
  norm_sq_eq_one := by
    unfold l2NormSq
    change ∫ _, ((1 : ℝ) ^ 2) ∂(sliceHaar S) = 1
    simp [integral_const, probReal_univ]

/-- For ANY `E0 : PrincipalEigenpair S 0`, `E0.ψ0 ≡ 1` and `E0.r0 = 1`. -/
lemma betaZero_eigenpair_unique {S : SpatialSlice} (E0 : PrincipalEigenpair S 0) :
    (∀ U, E0.ψ0 U = 1) ∧ E0.r0 = 1 := by
  let C : ℝ := ∫ V, E0.ψ0 V ∂(sliceHaar S)
  have hconst : ∀ U, E0.ψ0 U = C / E0.r0 := fun U => by
    have he := congrArg (fun g : BoundedMeasurableObs (SpatialConfig S) => g U) E0.eigen
    rw [transferOp_beta_zero_apply] at he
    change C = E0.r0 * E0.ψ0 U at he
    field_simp [E0.r0_pos.ne']
    linarith
  have hsq : (C / E0.r0) ^ 2 = 1 := by
    have hn := E0.norm_sq_eq_one
    unfold l2NormSq at hn
    have hpt : (fun U => (E0.ψ0 U) ^ 2) = fun _ => (C / E0.r0) ^ 2 := by
      ext U; rw [hconst U]
    rw [hpt, integral_const, probReal_univ, one_smul] at hn
    exact hn
  have hpos : 0 < C / E0.r0 := by
    have U0 : SpatialConfig S := fun _ => 1
    rw [← hconst U0]
    exact E0.ψ0_pos U0
  have hval : C / E0.r0 = 1 := by nlinarith
  have hψ : ∀ U, E0.ψ0 U = 1 := fun U => (hconst U).trans hval
  have hC : C = 1 := by
    change ∫ V, E0.ψ0 V ∂(sliceHaar S) = 1
    have hpt : (fun V => E0.ψ0 V) = fun _ => (1 : ℝ) := funext hψ
    rw [hpt, integral_const, probReal_univ, one_smul]
  have hr0 : E0.r0 = 1 := by
    rw [hC, one_div, inv_eq_one] at hval
    exact hval
  exact ⟨hψ, hr0⟩

/-- At `β = 0`, `groundStateMeasure E0 = sliceHaar S` for every `E0 : PrincipalEigenpair S 0`. -/
theorem betaZero_groundStateMeasure_eq_sliceHaar {S : SpatialSlice}
    (E0 : PrincipalEigenpair S 0) :
    groundStateMeasure E0 = sliceHaar S := by
  have hψ := (betaZero_eigenpair_unique E0).1
  unfold groundStateMeasure
  have hdens : (fun U => ENNReal.ofReal ((E0.ψ0 U) ^ 2)) = 1 := by
    funext U; simp [hψ U]
  rw [hdens, withDensity_one]

/-- At `β = 0`, `doobMarkovOp E0 f U = ∫ V, f V ∂(sliceHaar S)` (projection onto constants). -/
theorem betaZero_doobMarkovOp_eq_const {S : SpatialSlice}
    (E0 : PrincipalEigenpair S 0) (f : BoundedMeasurableObs (SpatialConfig S))
    (U : SpatialConfig S) :
    doobMarkovOp E0 f U = ∫ V, f V ∂(sliceHaar S) := by
  rcases betaZero_eigenpair_unique E0 with ⟨hψ, hr0⟩
  rw [doobMarkovOp_apply, hr0, hψ U, mul_one, inv_one, one_mul, transferOp_beta_zero_apply]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  change E0.ψ0 V * f V = f V
  rw [hψ V, one_mul]

/-- Representative fine edge in coarse cell `c`: axis-0 edge at the cell origin `scaleSite 2 L X`. -/
def cellRepEdge (L : ℕ) [NeZero L] (c : Fin (L ^ 3)) : (spatialTorus3D (2 * L)).Edge :=
  (scaleSite 2 L (coarseSiteEquiv L c), ⟨0, by omega⟩)

lemma cellRepEdge_mem (L : ℕ) [NeZero L] (c : Fin (L ^ 3)) :
    cellRepEdge L c ∈ cellFineEdges L (coarseSiteEquiv L c) := by
  simp only [cellRepEdge, cellFineEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    fineSiteToCoarse, scaleSite, scaleCoord]
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega

lemma cellRepEdge_injective (L : ℕ) [NeZero L] :
    Function.Injective (cellRepEdge L) := by
  intro c₁ c₂ h
  have h1 := cellRepEdge_mem L c₁
  have h2 := cellRepEdge_mem L c₂
  rw [h] at h1
  have hsite : coarseSiteEquiv L c₁ = coarseSiteEquiv L c₂ :=
    ((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2
  exact (coarseSiteEquiv L).injective hsite

lemma cellRepEdge_not_mem_of_ne (L : ℕ) [NeZero L] {c₁ c₂ : Fin (L ^ 3)} (h : c₁ ≠ c₂) :
    cellRepEdge L c₁ ∉ cellFineEdges L (coarseSiteEquiv L c₂) := by
  intro hmem
  have hdisj := cellFineEdges_disjoint L (fun heq => h ((coarseSiteEquiv L).injective heq))
  exact Finset.disjoint_left.mp hdisj (cellRepEdge_mem L c₁) hmem

/-- Single-link normalized Haar character `χ₁(g) = 2 * halfReTr g` (mean `0`, variance `1`). -/
def chi1 (g : SU2Mat) : ℝ := 2 * halfReTr g

lemma integral_chi1_eq_zero : ∫ g, chi1 g ∂su2Haar = 0 := by
  unfold chi1
  rw [integral_const_mul]
  have h0 := CanonicalSU2Wilson.su2Haar_integral_halfReTr_pow 1
  simp only [pow_one] at h0
  have hodd := s3Moment_zero_odd 0
  norm_num at hodd
  rw [h0, hodd, mul_zero, mul_zero]

lemma integral_chi1_sq_eq_one : ∫ g, (chi1 g) ^ 2 ∂su2Haar = 1 := by
  have hpt : (fun g => (chi1 g) ^ 2) = fun g => 4 * (halfReTr g) ^ 2 := by
    ext g; unfold chi1; ring
  rw [hpt, integral_const_mul, CanonicalSU2Wilson.su2Haar_integral_halfReTr_pow 2]
  have heven := weyl_even_moment_eq_catalan 1
  norm_num [catalan_one] at heven
  rw [heven]
  norm_num

lemma abs_chi1_le_two (g : SU2Mat) : |chi1 g| ≤ 2 := by
  unfold chi1
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h : |halfReTr g| ≤ 1 := abs_le.mpr (halfReTr_mem_Icc g)
  linarith

/-- High-frequency `L³`-cell product witness on `spatialTorus3D (2 * L)`:
    `cellProdWitness L U = ∏ c : Fin (L ^ 3), (2 * halfReTr (U (cellRepEdge L c)))`. -/
def cellProdWitness (L : ℕ) [NeZero L] :
    BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * L))) where
  toFun U := ∏ c : Fin (L ^ 3), chi1 (U (cellRepEdge L c))
  measurable' := by
    refine Finset.measurable_prod _ fun c _ => ?_
    exact (continuous_const.mul continuous_halfReTr).measurable.comp
      (measurable_pi_apply (cellRepEdge L c))
  bounded' := by
    refine ⟨(2 : ℝ) ^ (L ^ 3), fun U => ?_⟩
    rw [Finset.abs_prod]
    calc ∏ c : Fin (L ^ 3), |chi1 (U (cellRepEdge L c))|
        ≤ ∏ _c : Fin (L ^ 3), (2 : ℝ) :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun c _ => abs_chi1_le_two _)
      _ = (2 : ℝ) ^ (L ^ 3) := by simp

/-- Image finset of representative edges across all `L³` cells. -/
def cellRepEdgeSet (L : ℕ) [NeZero L] : Finset ((spatialTorus3D (2 * L)).Edge) :=
  Finset.univ.image (cellRepEdge L)

lemma cellProdWitness_eq_prod_set (L : ℕ) [NeZero L]
    (U : SpatialConfig (spatialTorus3D (2 * L))) :
    cellProdWitness L U = ∏ e ∈ cellRepEdgeSet L, chi1 (U e) := by
  change ∏ c : Fin (L ^ 3), chi1 (U (cellRepEdge L c)) = _
  rw [cellRepEdgeSet, Finset.prod_image (fun c₁ _ c₂ _ h => cellRepEdge_injective L h)]

lemma integral_cellProdWitness_eq_zero (L : ℕ) [NeZero L] :
    ∫ U, cellProdWitness L U ∂(sliceHaar (spatialTorus3D (2 * L))) = 0 := by
  let factor : (spatialTorus3D (2 * L)).Edge → SU2Mat → ℝ :=
    fun e g => if e ∈ cellRepEdgeSet L then chi1 g else 1
  have hpt : (fun U : SpatialConfig (spatialTorus3D (2 * L)) => cellProdWitness L U) =
      fun U => ∏ e : (spatialTorus3D (2 * L)).Edge, factor e (U e) := by
    ext U
    rw [cellProdWitness_eq_prod_set]
    have hfilt : Finset.filter (fun e => e ∈ cellRepEdgeSet L) Finset.univ = cellRepEdgeSet L := by
      ext e; simp
    simp only [factor]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, hfilt]
  rw [hpt, sliceHaar, MeasureTheory.integral_fintype_prod_eq_prod]
  have hLpos : 0 < L ^ 3 := pow_pos (NeZero.pos L) 3
  let c0 : Fin (L ^ 3) := ⟨0, hLpos⟩
  have he0 : cellRepEdge L c0 ∈ cellRepEdgeSet L :=
    Finset.mem_image.mpr ⟨c0, Finset.mem_univ _, rfl⟩
  refine Finset.prod_eq_zero (Finset.mem_univ (cellRepEdge L c0)) ?_
  simp [factor, he0, integral_chi1_eq_zero]

lemma l2NormSq_cellProdWitness_eq_one (L : ℕ) [NeZero L] :
    l2NormSq (sliceHaar (spatialTorus3D (2 * L))) (cellProdWitness L) = 1 := by
  unfold l2NormSq
  let factor : (spatialTorus3D (2 * L)).Edge → SU2Mat → ℝ :=
    fun e g => if e ∈ cellRepEdgeSet L then (chi1 g) ^ 2 else 1
  have hpt : (fun U : SpatialConfig (spatialTorus3D (2 * L)) => (cellProdWitness L U) ^ 2) =
      fun U => ∏ e : (spatialTorus3D (2 * L)).Edge, factor e (U e) := by
    ext U
    rw [cellProdWitness_eq_prod_set, ← Finset.prod_pow]
    have hfilt : Finset.filter (fun e => e ∈ cellRepEdgeSet L) Finset.univ = cellRepEdgeSet L := by
      ext e; simp
    simp only [factor]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, hfilt]
  rw [hpt, sliceHaar, MeasureTheory.integral_fintype_prod_eq_prod]
  refine Finset.prod_eq_one fun e _ => ?_
  by_cases he : e ∈ cellRepEdgeSet L
  · simp [factor, he, integral_chi1_sq_eq_one]
  · simp [factor, he, probReal_univ]

lemma doobDissip_cellProdWitness_beta_zero (L : ℕ) [NeZero L]
    (E0 : PrincipalEigenpair (spatialTorus3D (2 * L)) 0) :
    doobDissip E0 1 (cellProdWitness L) = 1 := by
  unfold doobDissip
  have hP0 : doobMarkovOp E0 (cellProdWitness L) = 0 := by
    ext U
    rw [betaZero_doobMarkovOp_eq_const, integral_cellProdWitness_eq_zero]
    rfl
  change ∫ U, cellProdWitness L U *
    (cellProdWitness L - doobMarkovOp E0 (cellProdWitness L)) U ∂(groundStateMeasure E0) = 1
  rw [hP0, sub_zero, betaZero_groundStateMeasure_eq_sliceHaar]
  have hsq : (fun U => cellProdWitness L U * cellProdWitness L U) =
      fun U => (cellProdWitness L U) ^ 2 := by
    ext U; ring
  rw [hsq]
  exact l2NormSq_cellProdWitness_eq_one L

/-- At `β = 0`, the conditional expectation of `cellProdWitness L` given `cellExtSigma L c` is
    `0` a.e. (the factor `chi1 (U (cellRepEdge L c))` is independent of `cellExtSigma L c` and has
    mean `0`). -/
lemma condExp_cellProdWitness_cellExtSigma_eq_zero (L : ℕ) [NeZero L] (c : Fin (L ^ 3)) :
    (sliceHaar (spatialTorus3D (2 * L)))[cellProdWitness L | cellExtSigma L c] =ᵐ[
      sliceHaar (spatialTorus3D (2 * L))] 0 := by
  let μ := sliceHaar (spatialTorus3D (2 * L))
  have hm := cellExtSigma_le_ambient L c
  have hzero_int : Integrable (0 : SpatialConfig (spatialTorus3D (2 * L)) → ℝ) μ :=
    integrable_zero _ _ _
  have hzero_sm : StronglyMeasurable[cellExtSigma L c]
      (0 : SpatialConfig (spatialTorus3D (2 * L)) → ℝ) := stronglyMeasurable_const
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm
    ((cellProdWitness L).integrable μ) (fun _ _ _ => hzero_int.integrableOn) ?_
    hzero_sm.aestronglyMeasurable
  intro s hs _
  simp only [Pi.zero_apply, integral_zero]
  symm
  -- Every `s ∈ cellExtSigma L c` is a preimage of a measurable set `t` of exterior links.
  rcases hs with ⟨t, ht, rfl⟩
  let P : (spatialTorus3D (2 * L)).Edge → Prop :=
    fun e => e ∈ cellFineEdges L (coarseSiteEquiv L c)
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : (spatialTorus3D (2 * L)).Edge => SU2Mat) P
  letI : Fintype { e // P e } := Subtype.fintype P
  letI : Fintype { e // ¬ P e } := Subtype.fintype (fun e => ¬ P e)
  have hmp : MeasurePreserving eSplit μ
      ((Measure.pi fun _ : { e // P e } => su2Haar).prod
        (Measure.pi fun _ : { e // ¬ P e } => su2Haar)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ => su2Haar) P
  let μ_in : Measure ({ e // P e } → SU2Mat) := Measure.pi fun _ => su2Haar
  let μ_out : Measure ({ e // ¬ P e } → SU2Mat) := Measure.pi fun _ => su2Haar
  -- Rewrite the set integral as an indicator integral and transport across `eSplit`.
  have hpre : (fun U : SpatialConfig (spatialTorus3D (2 * L)) =>
      fun e : { e // ¬ P e } => U e.1) ⁻¹' t = eSplit ⁻¹' (Set.univ ×ˢ t) := by
    ext U; simp [eSplit, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
  rw [hpre, ← integral_indicator (eSplit.measurable (MeasurableSet.univ.prod ht))]
  let g_in : ({ e // P e } → SU2Mat) → ℝ :=
    fun u_in => chi1 (u_in ⟨cellRepEdge L c, cellRepEdge_mem L c⟩)
  let g_out' : ({ e // ¬ P e } → SU2Mat) → ℝ :=
    fun u_out => Set.indicator t
      (fun u_out => ∏ c' : { c' : Fin (L ^ 3) // c' ≠ c },
        chi1 (u_out ⟨cellRepEdge L c'.1, cellRepEdge_not_mem_of_ne L c'.2⟩))
      u_out
  have hind : (fun U : SpatialConfig (spatialTorus3D (2 * L)) =>
      (eSplit ⁻¹' (Set.univ ×ˢ t)).indicator (cellProdWitness L) U) =
      fun U => g_in (eSplit U).1 * g_out' (eSplit U).2 := by
    ext U
    by_cases hU : (eSplit U).2 ∈ t
    · have hmem : U ∈ eSplit ⁻¹' (Set.univ ×ˢ t) := ⟨Set.mem_univ _, hU⟩
      rw [Set.indicator_of_mem hmem]
      simp only [g_in, g_out', Set.indicator_of_mem hU]
      change ∏ c' : Fin (L ^ 3), chi1 (U (cellRepEdge L c')) = _
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
      congr 1
      exact Finset.prod_subtype (Finset.univ.erase c) (fun c' => by simp)
        (fun c' => chi1 (U (cellRepEdge L c')))
    · have hmem : U ∉ eSplit ⁻¹' (Set.univ ×ˢ t) := fun h => hU h.2
      rw [Set.indicator_of_notMem hmem]
      simp [g_out', Set.indicator_of_notMem hU]
  rw [hind]
  have hcomp : ∫ U, g_in (eSplit U).1 * g_out' (eSplit U).2 ∂μ =
      ∫ p, g_in p.1 * g_out' p.2 ∂(μ_in.prod μ_out) := by
    rw [← hmp.map_eq, integral_map eSplit.measurable.aemeasurable]
    have hg1 : AEStronglyMeasurable (fun p : ({ e // P e } → SU2Mat) × ({ e // ¬ P e } → SU2Mat) =>
        g_in p.1) (μ_in.prod μ_out) :=
      ((continuous_const.mul continuous_halfReTr).measurable.comp
        ((measurable_pi_apply _).comp measurable_fst)).aestronglyMeasurable
    have hg2 : AEStronglyMeasurable (fun p : ({ e // P e } → SU2Mat) × ({ e // ¬ P e } → SU2Mat) =>
        g_out' p.2) (μ_in.prod μ_out) := by
      have hm_prod : Measurable (fun u_out : { e // ¬ P e } → SU2Mat =>
          ∏ c' : { c' : Fin (L ^ 3) // c' ≠ c },
            chi1 (u_out ⟨cellRepEdge L c'.1, cellRepEdge_not_mem_of_ne L c'.2⟩)) :=
        Finset.measurable_prod _ fun c' _ =>
          (continuous_const.mul continuous_halfReTr).measurable.comp (measurable_pi_apply _)
      exact ((hm_prod.indicator ht).comp measurable_snd).aestronglyMeasurable
    rw [hmp.map_eq]
    exact hg1.mul hg2
  rw [hcomp, integral_prod_mul]
  have hgin_zero : ∫ u_in, g_in u_in ∂μ_in = 0 := by
    let e0 : { e // P e } := ⟨cellRepEdge L c, cellRepEdge_mem L c⟩
    let factor : { e // P e } → SU2Mat → ℝ := fun e g => if e = e0 then chi1 g else 1
    have hpt : g_in = fun u_in => ∏ e : { e // P e }, factor e (u_in e) := by
      ext u_in
      simp [g_in, factor, e0]
    rw [hpt]
    change ∫ u_in, ∏ e : { e // P e }, factor e (u_in e) ∂(Measure.pi fun _ : { e // P e } => su2Haar) = 0
    rw [MeasureTheory.integral_fintype_prod_eq_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ e0) ?_
    simp [factor, integral_chi1_eq_zero]
  rw [hgin_zero, zero_mul]

/-- Every cell `c` has `cellLocalEnergy E0 c (cellProdWitness L) = 1` at `β = 0`. -/
theorem cellLocalEnergy_cellProdWitness_beta_zero (L : ℕ) [NeZero L]
    (E0 : PrincipalEigenpair (spatialTorus3D (2 * L)) 0) (c : Fin (L ^ 3)) :
    cellLocalEnergy E0 c (cellProdWitness L) = 1 := by
  unfold cellLocalEnergy
  rw [betaZero_groundStateMeasure_eq_sliceHaar]
  have hce := condExp_cellProdWitness_cellExtSigma_eq_zero L c
  have hae : (fun U => (cellProdWitness L U -
      (sliceHaar (spatialTorus3D (2 * L)))[cellProdWitness L | cellExtSigma L c] U) ^ 2) =ᵐ[
      sliceHaar (spatialTorus3D (2 * L))] fun U => (cellProdWitness L U) ^ 2 := by
    filter_upwards [hce] with U hU
    rw [hU]
    simp
  rw [integral_congr_ae hae]
  exact l2NormSq_cellProdWitness_eq_one L

/-- Exact sum of local cell energies of `cellProdWitness L` at `β = 0`: equals `L ^ 3`, while
    `doobDissip E0 1 (cellProdWitness L) = 1`. -/
theorem sum_cellLocalEnergy_cellProdWitness_beta_zero (L : ℕ) [NeZero L]
    (E0 : PrincipalEigenpair (spatialTorus3D (2 * L)) 0) :
    ∑ c : Fin (L ^ 3), cellLocalEnergy E0 c (cellProdWitness L) = (L : ℝ) ^ 3 := by
  simp [cellLocalEnergy_cellProdWitness_beta_zero]

/-- **Exact Refutation of Unrestricted `hov` at `β = 0` (`hov_refuted_unrestricted_beta_zero`):**
    No `L`-independent constant `M_ov` can bound `∑ c, cellLocalEnergy E0 c f` by
    `M_ov * doobDissip E0 1 f` across all `f ∈ L²(π)` on `spatialTorus3D (2 * L)` at `β = 0`. -/
theorem hov_refuted_unrestricted_beta_zero (M_ov : ℝ) :
    ∃ (L : ℕ) (_ : NeZero L) (E0 : PrincipalEigenpair (spatialTorus3D (2 * L)) 0)
      (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * L)))),
      M_ov * doobDissip E0 1 f < ∑ c : Fin (L ^ 3), cellLocalEnergy E0 c f := by
  let L : ℕ := max 1 (Nat.ceil M_ov + 1)
  have hLpos : 0 < L := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  haveI : NeZero L := ⟨Nat.ne_of_gt hLpos⟩
  refine ⟨L, inferInstance, canonicalBetaZeroEigenpair (spatialTorus3D (2 * L)),
    cellProdWitness L, ?_⟩
  rw [doobDissip_cellProdWitness_beta_zero, sum_cellLocalEnergy_cellProdWitness_beta_zero, mul_one]
  have hMltL : M_ov < (L : ℝ) := by
    have hceil : M_ov ≤ (Nat.ceil M_ov : ℝ) := Nat.le_ceil M_ov
    have hLge : (Nat.ceil M_ov + 1 : ℕ) ≤ L := le_max_right _ _
    have hLgeR : ((Nat.ceil M_ov : ℝ) + 1) ≤ (L : ℝ) := by exact_mod_cast hLge
    linarith
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLpos
  have hLle3 : (L : ℝ) ≤ (L : ℝ) ^ 3 := by
    have h1 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
    nlinarith
  linarith

-- ---- Part 2B: Low-Energy Spectral Escape (`sum_one_sub_le_two_one_sub_prod`) ----

/-- **Low-Energy Spectral Escape Inequality (`sum_one_sub_le_two_one_sub_prod`):**
    If per-cell contractions `lam : Fin N → ℝ` satisfy `0 ≤ lam c ≤ 1` and the product eigenvalue
    stays in the low-energy spectral window `1 / 2 ≤ ∏ c, lam c`, then the additive local
    dissipation sum is controlled with universal constant `2` (independent of `N`):
    `∑ c : Fin N, (1 - lam c) ≤ 2 * (1 - ∏ c : Fin N, lam c)`. -/
theorem sum_one_sub_le_two_one_sub_prod {N : ℕ} (lam : Fin N → ℝ)
    (h0 : ∀ c, 0 ≤ lam c) (h1 : ∀ c, lam c ≤ 1)
    (hprod : (1 / 2 : ℝ) ≤ ∏ c : Fin N, lam c) :
    ∑ c : Fin N, (1 - lam c) ≤ 2 * (1 - ∏ c : Fin N, lam c) := by
  set u : ℝ := ∏ c : Fin N, lam c
  have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hprod
  have hu_le_one : u ≤ 1 := Finset.prod_le_one (fun c _ => h0 c) (fun c _ => h1 c)
  have hpos : ∀ c : Fin N, 0 < lam c := by
    intro c
    by_contra hle
    have hzero : lam c = 0 := le_antisymm (not_lt.mp hle) (h0 c)
    have hu0 : u = 0 := Finset.prod_eq_zero (Finset.mem_univ c) hzero
    linarith
  have hterm : ∀ c : Fin N, 1 - lam c ≤ -Real.log (lam c) := fun c => by
    have hlog := Real.log_le_sub_one_of_pos (hpos c)
    linarith
  have hsum_log : ∑ c : Fin N, (1 - lam c) ≤ -Real.log u := by
    calc ∑ c : Fin N, (1 - lam c)
        ≤ ∑ c : Fin N, (-Real.log (lam c)) := Finset.sum_le_sum fun c _ => hterm c
      _ = -(∑ c : Fin N, Real.log (lam c)) := by rw [Finset.sum_neg_distrib]
      _ = -Real.log u := by
          rw [Real.log_prod (fun c _ => (hpos c).ne')]
  have hlog_inv : -Real.log u ≤ u⁻¹ - 1 := by
    rw [← Real.log_inv]
    exact Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
  have hinv_bound : u⁻¹ - 1 ≤ 2 * (1 - u) := by
    have hmul : (u⁻¹ - 1) * u ≤ (2 * (1 - u)) * u := by
      have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu_le_one
      have hlhs : (u⁻¹ - 1) * u = 1 - u := by field_simp [hu_pos.ne']
      rw [hlhs]
      nlinarith
    exact le_of_mul_le_mul_right hmul hu_pos
  linarith

end OverlapAudit

-- ============================================================================
-- Section 3: Conditioning & Single-Cell Increment Comparison
-- ============================================================================

section SingleCellComparison

/-- Conditional-variance increment at cell `c` for the literal `slabCellFiltration L`. -/
def slabCellIncrement {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D (2 * L)) β)
    (c : Fin (L ^ 3))
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * L)))) : ℝ :=
  ∫ S, ((twoSliceLaw E)[liftSlice0 f | slabCellFiltration L c.succ] S -
    (twoSliceLaw E)[liftSlice0 f | slabCellFiltration L c.castSucc] S) ^ 2 ∂(twoSliceLaw E)

/-- **Conditional-Variance Monotonicity / Refinement Upper Bound:**
    Each cell increment `slabCellIncrement E c f` is bounded above by the remaining conditional
    variance `∫ (f₀ - μ₂[f₀ | m_c])² dμ₂`. -/
theorem cellIncrement_le_remaining_condVar {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D (2 * L)) β)
    (c : Fin (L ^ 3))
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * L)))) :
    slabCellIncrement E c f ≤
      ∫ S, (liftSlice0 f S -
        (twoSliceLaw E)[liftSlice0 f | slabCellFiltration L c.castSucc] S) ^ 2
        ∂(twoSliceLaw E) := by
  have hpyth := threeLevel_condExp_pythagoras (μ := twoSliceLaw E)
    (slabCellFiltration_step_le L c)
    (slabCellFiltration_monotone L (Fin.le_last c.succ))
    (slabCellFiltration_le_ambient L (Fin.last (L ^ 3)))
    (memLp_liftSlice0 E f)
  have hlast : (twoSliceLaw E)[liftSlice0 f | slabCellFiltration L (Fin.last (L ^ 3))] =
      liftSlice0 f :=
    condExp_of_stronglyMeasurable (slabCellFiltration_le_ambient L (Fin.last (L ^ 3)))
      (stronglyMeasurable_liftSlice0_last f) ((memLp_liftSlice0 E f).integrable one_le_two)
  rw [hlast] at hpyth
  have hnn : 0 ≤ ∫ S, (liftSlice0 f S -
      (twoSliceLaw E)[liftSlice0 f | slabCellFiltration L c.succ] S) ^ 2 ∂(twoSliceLaw E) :=
    integral_nonneg fun _ => sq_nonneg _
  unfold slabCellIncrement
  linarith

/-- `L²` contraction of conditional expectation: `∫ (μ[h | m])² dμ ≤ ∫ h² dμ`. -/
lemma integral_sq_condExp_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {h : Ω → ℝ} (hh : MemLp h 2 μ) :
    ∫ ω, (μ[h | m] ω) ^ 2 ∂μ ≤ ∫ ω, (h ω) ^ 2 ∂μ := by
  have hpyth := threeLevel_condExp_pythagoras (μ := μ) (m₀ := ⊥) (m₁ := m) (m₂ := mΩ)
    bot_le hm le_rfl hh
  -- Direct orthogonal decomposition `h = (h - μ[h | m]) + μ[h | m]`:
  have hP : MemLp (μ[h | m]) 2 μ := hh.condExp one_le_two
  have hsub : MemLp (fun ω => h ω - μ[h | m] ω) 2 μ := hh.sub hP
  have hcross : ∫ ω, (h ω - μ[h | m] ω) * μ[h | m] ω ∂μ = 0 := by
    have hsm : StronglyMeasurable[m] (μ[h | m]) := stronglyMeasurable_condExp
    have h1 : Integrable (fun ω => h ω * μ[h | m] ω) μ := hh.integrable_mul hP
    have h2 : Integrable (fun ω => μ[h | m] ω * μ[h | m] ω) μ := hP.integrable_mul hP
    have hpt : (fun ω => (h ω - μ[h | m] ω) * μ[h | m] ω) =
        fun ω => h ω * μ[h | m] ω - μ[h | m] ω * μ[h | m] ω := by
      ext ω; ring
    rw [hpt, integral_sub h1 h2]
    have heq : ∫ ω, h ω * μ[h | m] ω ∂μ = ∫ ω, μ[h | m] ω * μ[h | m] ω ∂μ := by
      have hce := condExp_mul_of_stronglyMeasurable_right hsm h1 (hh.integrable one_le_two)
      calc ∫ ω, h ω * μ[h | m] ω ∂μ
          = ∫ ω, μ[fun ω => h ω * μ[h | m] ω | m] ω ∂μ := (integral_condExp hm).symm
        _ = ∫ ω, μ[h | m] ω * μ[h | m] ω ∂μ := integral_congr_ae hce
    linarith
  have hdecomp : ∫ ω, (h ω) ^ 2 ∂μ =
      (∫ ω, (h ω - μ[h | m] ω) ^ 2 ∂μ) + ∫ ω, (μ[h | m] ω) ^ 2 ∂μ := by
    have hpt : (fun ω => (h ω) ^ 2) =
        fun ω => ((h ω - μ[h | m] ω) ^ 2 + (μ[h | m] ω) ^ 2) +
          2 * ((h ω - μ[h | m] ω) * μ[h | m] ω) := by
      ext ω; ring
    have ha : Integrable (fun ω => (h ω - μ[h | m] ω) ^ 2) μ := hsub.integrable_sq
    have hb : Integrable (fun ω => (μ[h | m] ω) ^ 2) μ := hP.integrable_sq
    have hc : Integrable (fun ω => 2 * ((h ω - μ[h | m] ω) * μ[h | m] ω)) μ :=
      (hsub.integrable_mul hP).const_mul 2
    have hab : Integrable (fun ω => (h ω - μ[h | m] ω) ^ 2 + (μ[h | m] ω) ^ 2) μ := ha.add hb
    rw [hpt, integral_add hab hc, integral_add ha hb, integral_const_mul, hcross]
    ring
  have hnn : 0 ≤ ∫ ω, (h ω - μ[h | m] ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  linarith

/-- **Exact Conditional Tensorization under Exact Conditional Independence (`ε_mix = 0`):**
    For any σ-algebra `ext_c` satisfying `m_c ≤ ext_c ≤ mΩ`, if the exterior conditional
    expectation `g_c := μ[f | ext_c]` satisfies `μ[g_c | m_{c+1}] =ᵐ[μ] μ[g_c | m_c]`, then
    `∫ (μ[f | m_{c+1}] - μ[f | m_c])² dμ ≤ ∫ (f - μ[f | ext_c])² dμ`. -/
theorem cellIncrement_le_of_exact_condIndep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {m_c m_next ext_c : MeasurableSpace Ω}
    (hm_next : m_next ≤ mΩ)
    (hm_ext : m_c ≤ ext_c) (hext : ext_c ≤ mΩ)
    {f : Ω → ℝ} (hf : MemLp f 2 μ)
    (hindep : μ[μ[f | ext_c] | m_next] =ᵐ[μ] μ[μ[f | ext_c] | m_c]) :
    ∫ ω, (μ[f | m_next] ω - μ[f | m_c] ω) ^ 2 ∂μ ≤
      ∫ ω, (f ω - μ[f | ext_c] ω) ^ 2 ∂μ := by
  let g := μ[f | ext_c]
  have hg : MemLp g 2 μ := hf.condExp one_le_two
  have hsub : MemLp (fun ω => f ω - g ω) 2 μ := hf.sub hg
  have htower : μ[g | m_c] =ᵐ[μ] μ[f | m_c] := condExp_condExp_of_le hm_ext hext
  have hlin : μ[fun ω => f ω - g ω | m_next] =ᵐ[μ] fun ω => μ[f | m_next] ω - μ[g | m_next] ω :=
    condExp_sub (hf.integrable one_le_two) (hg.integrable one_le_two) m_next
  have hae : (fun ω => (μ[f | m_next] ω - μ[f | m_c] ω) ^ 2) =ᵐ[μ]
      fun ω => (μ[fun ω => f ω - g ω | m_next] ω) ^ 2 := by
    filter_upwards [hindep, htower, hlin] with ω h1 h2 h3
    rw [h3, h1, h2]
  rw [integral_congr_ae hae]
  exact integral_sq_condExp_le hm_next hsub

/-- **Exact Conditional Tensorization with Explicit Spatial-Mixing Defect (`ε_mix`):**
    For any σ-algebra `ext_c` with `m_c ≤ ext_c ≤ mΩ` (e.g.,
    `ext_c = slabCellFiltration L c.castSucc ⊔ comap Prod.fst (cellExtSigma L c)`),
    letting `g_c := μ[f | ext_c]`:
    `∫ (μ[f | m_{c+1}] - μ[f | m_c])² dμ ≤ 2 ∫ (f - g_c)² dμ + 2 ∫ (μ[g_c | m_{c+1}] - μ[g_c | m_c])² dμ`.
    Consequently, any mixing bound `∫ (μ[g_c | m_{c+1}] - μ[g_c | m_c])² dμ ≤ ε_mix ∫ (f - g_c)² dμ`
    yields `∫ (μ[f | m_{c+1}] - μ[f | m_c])² dμ ≤ 2 (1 + ε_mix) ∫ (f - g_c)² dμ`. -/
theorem cellIncrement_le_of_conditional_mixing {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {m_c m_next ext_c : MeasurableSpace Ω}
    (hm_next : m_next ≤ mΩ) (hm_ext : m_c ≤ ext_c) (hext : ext_c ≤ mΩ)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) {ε_mix : ℝ}
    (hmix : ∫ ω, (μ[μ[f | ext_c] | m_next] ω - μ[μ[f | ext_c] | m_c] ω) ^ 2 ∂μ ≤
      ε_mix * ∫ ω, (f ω - μ[f | ext_c] ω) ^ 2 ∂μ) :
    ∫ ω, (μ[f | m_next] ω - μ[f | m_c] ω) ^ 2 ∂μ ≤
      2 * (1 + ε_mix) * ∫ ω, (f ω - μ[f | ext_c] ω) ^ 2 ∂μ := by
  let g := μ[f | ext_c]
  have hg : MemLp g 2 μ := hf.condExp one_le_two
  have hsub : MemLp (fun ω => f ω - g ω) 2 μ := hf.sub hg
  have htower : μ[g | m_c] =ᵐ[μ] μ[f | m_c] := condExp_condExp_of_le hm_ext hext
  have hlin : μ[fun ω => f ω - g ω | m_next] =ᵐ[μ] fun ω => μ[f | m_next] ω - μ[g | m_next] ω :=
    condExp_sub (hf.integrable one_le_two) (hg.integrable one_le_two) m_next
  have hA : MemLp (μ[fun ω => f ω - g ω | m_next]) 2 μ := hsub.condExp one_le_two
  have hB : MemLp (fun ω => μ[g | m_next] ω - μ[g | m_c] ω) 2 μ :=
    (hg.condExp one_le_two).sub (hg.condExp one_le_two)
  have hL : MemLp (fun ω => μ[f | m_next] ω - μ[f | m_c] ω) 2 μ :=
    (hf.condExp one_le_two).sub (hf.condExp one_le_two)
  have hpt_le : (fun ω => (μ[f | m_next] ω - μ[f | m_c] ω) ^ 2) ≤ᵐ[μ]
      fun ω => 2 * (μ[fun ω => f ω - g ω | m_next] ω) ^ 2 +
        2 * (μ[g | m_next] ω - μ[g | m_c] ω) ^ 2 := by
    filter_upwards [htower, hlin] with ω h1 h2
    have hsplit : μ[f | m_next] ω - μ[f | m_c] ω =
        μ[fun ω => f ω - g ω | m_next] ω + (μ[g | m_next] ω - μ[g | m_c] ω) := by
      rw [h1, h2]; ring
    rw [hsplit]
    nlinarith [sq_nonneg (μ[fun ω => f ω - g ω | m_next] ω - (μ[g | m_next] ω - μ[g | m_c] ω))]
  have hint_rhs : Integrable (fun ω =>
      2 * (μ[fun ω => f ω - g ω | m_next] ω) ^ 2 +
      2 * (μ[g | m_next] ω - μ[g | m_c] ω) ^ 2) μ :=
    (hA.integrable_sq.const_mul 2).add (hB.integrable_sq.const_mul 2)
  have hstep1 : ∫ ω, (μ[f | m_next] ω - μ[f | m_c] ω) ^ 2 ∂μ ≤
      2 * (∫ ω, (μ[fun ω => f ω - g ω | m_next] ω) ^ 2 ∂μ) +
      2 * (∫ ω, (μ[g | m_next] ω - μ[g | m_c] ω) ^ 2 ∂μ) := by
    calc ∫ ω, (μ[f | m_next] ω - μ[f | m_c] ω) ^ 2 ∂μ
        ≤ ∫ ω, (2 * (μ[fun ω => f ω - g ω | m_next] ω) ^ 2 +
            2 * (μ[g | m_next] ω - μ[g | m_c] ω) ^ 2) ∂μ :=
          integral_mono_ae hL.integrable_sq hint_rhs hpt_le
      _ = 2 * (∫ ω, (μ[fun ω => f ω - g ω | m_next] ω) ^ 2 ∂μ) +
          2 * (∫ ω, (μ[g | m_next] ω - μ[g | m_c] ω) ^ 2 ∂μ) := by
          rw [integral_add (hA.integrable_sq.const_mul 2) (hB.integrable_sq.const_mul 2),
            integral_const_mul, integral_const_mul]
  have hcontr := integral_sq_condExp_le hm_next hsub
  linarith

-- ---- Unconstrained Cell Filtration on `sliceHaar` at `β = 0` ----

/-- Fine edges belonging to cells with index `< k`. -/
def prefixCellPred (L : ℕ) [NeZero L] (k : ℕ) (e : (spatialTorus3D (2 * L)).Edge) : Prop :=
  ((coarseSiteEquiv L).symm (fineSiteToCoarse L e.1)).val < k

instance decidablePrefixCellPred (L : ℕ) [NeZero L] (k : ℕ) :
    DecidablePred (prefixCellPred L k) := fun _ => inferInstanceAs (Decidable (_ < _))

/-- Unconstrained single-slice cell filtration `m_k^{unc}` generated by all fine edges in cells
    with index `< k` (no `slabBlockStep` coarse polar-projection coupling). -/
@[implicit_reducible]
def unconstrainedCellFiltration (L : ℕ) [NeZero L] (k : Fin (L ^ 3 + 1)) :
    MeasurableSpace (SpatialConfig (spatialTorus3D (2 * L))) :=
  MeasurableSpace.comap
    (fun U : SpatialConfig (spatialTorus3D (2 * L)) =>
      fun e : { e // prefixCellPred L k.val e } => U e.1)
    inferInstance

lemma unconstrainedCellFiltration_le_ambient (L : ℕ) [NeZero L] (k : Fin (L ^ 3 + 1)) :
    unconstrainedCellFiltration L k ≤ (inferInstance : MeasurableSpace _) := by
  have hm : Measurable (fun U : SpatialConfig (spatialTorus3D (2 * L)) =>
      fun e : { e // prefixCellPred L k.val e } => U e.1) :=
    measurable_pi_lambda _ fun e => measurable_pi_apply e.1
  exact hm.comap_le

lemma unconstrainedCellFiltration_step_le (L : ℕ) [NeZero L] (c : Fin (L ^ 3)) :
    unconstrainedCellFiltration L c.castSucc ≤ unconstrainedCellFiltration L c.succ := by
  let proj : ({ e // prefixCellPred L c.succ.val e } → SU2Mat) →
      ({ e // prefixCellPred L c.castSucc.val e } → SU2Mat) :=
    fun u e => u ⟨e.1, Nat.lt_succ_of_lt e.2⟩
  have hcomp : (fun U : SpatialConfig (spatialTorus3D (2 * L)) =>
      fun e : { e // prefixCellPred L c.castSucc.val e } => U e.1) =
      proj ∘ (fun U => fun e : { e // prefixCellPred L c.succ.val e } => U e.1) := rfl
  unfold unconstrainedCellFiltration
  rw [hcomp, ← MeasurableSpace.comap_comp]
  have hproj : Measurable proj := measurable_pi_lambda _ fun e => measurable_pi_apply _
  exact MeasurableSpace.comap_mono hproj.comap_le

lemma unconstrainedCellFiltration_le_cellExtSigma (L : ℕ) [NeZero L] (c : Fin (L ^ 3)) :
    unconstrainedCellFiltration L c.castSucc ≤ cellExtSigma L c := by
  have hsub : ∀ e, prefixCellPred L c.castSucc.val e →
      e ∉ cellFineEdges L (coarseSiteEquiv L c) := by
    intro e he hmem
    have hsite : fineSiteToCoarse L e.1 = coarseSiteEquiv L c := (Finset.mem_filter.mp hmem).2
    have hidx : (coarseSiteEquiv L).symm (fineSiteToCoarse L e.1) = c := by
      simp [hsite]
    have hlt : c.val < c.val := by simp [prefixCellPred, hidx] at he
    exact lt_irrefl _ hlt
  let proj : ({ e // e ∉ cellFineEdges L (coarseSiteEquiv L c) } → SU2Mat) →
      ({ e // prefixCellPred L c.castSucc.val e } → SU2Mat) :=
    fun u e => u ⟨e.1, hsub e.1 e.2⟩
  have hcomp : (fun U : SpatialConfig (spatialTorus3D (2 * L)) =>
      fun e : { e // prefixCellPred L c.castSucc.val e } => U e.1) =
      proj ∘ (fun U => fun e : { e // e ∉ cellFineEdges L (coarseSiteEquiv L c) } => U e.1) := rfl
  unfold unconstrainedCellFiltration cellExtSigma
  rw [hcomp, ← MeasurableSpace.comap_comp]
  have hproj : Measurable proj := measurable_pi_lambda _ fun e => measurable_pi_apply _
  exact MeasurableSpace.comap_mono hproj.comap_le

/-- Explicit product-Haar formula for conditional expectation given a coordinate subset `P`:
    `sliceHaar[f | comap (restrict to P)] U = ∫ u_out, f (merge (U|_P) u_out) ∂μ_out`. -/
lemma condExp_sliceHaar_comap_restrict {S : SpatialSlice} (P : S.Edge → Prop) [DecidablePred P]
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    (sliceHaar S)[f | MeasurableSpace.comap
      (fun U : SpatialConfig S => fun e : { e // P e } => U e.1) inferInstance] =ᵐ[sliceHaar S]
    fun U => ∫ u_out, f ((MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : S.Edge => SU2Mat) P).symm (fun e : { e // P e } => U e.1, u_out))
      ∂(Measure.pi fun _ : { e // ¬ P e } => su2Haar) := by
  let μ := sliceHaar S
  let mP : MeasurableSpace (SpatialConfig S) :=
    MeasurableSpace.comap (fun U : SpatialConfig S => fun e : { e // P e } => U e.1) inferInstance
  letI : MeasurableSpace (SpatialConfig S) := MeasurableSpace.pi
  have hmP : mP ≤ (inferInstance : MeasurableSpace (SpatialConfig S)) :=
    (measurable_pi_lambda _ fun e => measurable_pi_apply e.1).comap_le
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : S.Edge => SU2Mat) P
  let μ_in : Measure ({ e // P e } → SU2Mat) := Measure.pi fun _ => su2Haar
  let μ_out : Measure ({ e // ¬ P e } → SU2Mat) := Measure.pi fun _ => su2Haar
  have hmp : MeasurePreserving eSplit μ (μ_in.prod μ_out) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ => su2Haar) P
  let g_red : ({ e // P e } → SU2Mat) → ℝ :=
    fun u_in => ∫ u_out, f (eSplit.symm (u_in, u_out)) ∂μ_out
  let g : SpatialConfig S → ℝ := fun U => g_red (fun e : { e // P e } => U e.1)
  have hg_red_sm : StronglyMeasurable g_red := by
    have hsm_un : StronglyMeasurable
        (Function.uncurry fun (u_in : { e // P e } → SU2Mat) (u_out : { e // ¬ P e } → SU2Mat) =>
          f (eSplit.symm (u_in, u_out))) :=
      (f.measurable'.comp eSplit.symm.measurable).stronglyMeasurable
    exact hsm_un.integral_prod_right
  have hg_sm : StronglyMeasurable[mP] g :=
    hg_red_sm.comp_measurable (Measurable.of_comap_le le_rfl)
  have hg_int : Integrable g μ := by
    rcases f.bounded' with ⟨C, hC⟩
    refine Integrable.of_bound (hg_sm.mono hmP).aestronglyMeasurable C
      (Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs]
    calc |g U|
        ≤ ∫ u_out, ‖f (eSplit.symm (fun e : { e // P e } => U e.1, u_out))‖ ∂μ_out :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _u_out, C ∂μ_out := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const C) (Eventually.of_forall fun u_out => ?_)
          exact (Real.norm_eq_abs _).trans_le (hC _)
      _ = C := by rw [integral_const, probReal_univ, one_smul]
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hmP (f.integrable μ)
    (fun _ _ _ => hg_int.integrableOn) ?_ hg_sm.aestronglyMeasurable
  intro s hs _
  rcases hs with ⟨t, ht, rfl⟩
  have hpre : (fun U : SpatialConfig S => fun e : { e // P e } => U e.1) ⁻¹' t =
      eSplit ⁻¹' (t ×ˢ Set.univ) := by
    ext U; simp [eSplit, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
  rw [hpre, ← integral_indicator (eSplit.measurable (ht.prod MeasurableSet.univ)),
    ← integral_indicator (eSplit.measurable (ht.prod MeasurableSet.univ))]
  have hcompL : (fun U => (eSplit ⁻¹' (t ×ˢ Set.univ)).indicator g U) =
      (fun p => (t ×ˢ Set.univ).indicator (fun p => g_red p.1) p) ∘ eSplit := by
    ext U
    by_cases hU : (eSplit U).1 ∈ t
    · have h1 : U ∈ eSplit ⁻¹' (t ×ˢ Set.univ) := ⟨hU, Set.mem_univ _⟩
      have h2 : eSplit U ∈ t ×ˢ Set.univ := ⟨hU, Set.mem_univ _⟩
      simp only [Function.comp_apply, Set.indicator_of_mem h1, Set.indicator_of_mem h2, g]
      rfl
    · have h1 : U ∉ eSplit ⁻¹' (t ×ˢ Set.univ) := fun h => hU h.1
      have h2 : eSplit U ∉ t ×ˢ Set.univ := fun h => hU h.1
      simp only [Function.comp_apply, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have hcompR : (fun U => (eSplit ⁻¹' (t ×ˢ Set.univ)).indicator f U) =
      (fun p => (t ×ˢ Set.univ).indicator (fun p => f (eSplit.symm p)) p) ∘ eSplit := by
    ext U
    by_cases hU : (eSplit U).1 ∈ t
    · have h1 : U ∈ eSplit ⁻¹' (t ×ˢ Set.univ) := ⟨hU, Set.mem_univ _⟩
      have h2 : eSplit U ∈ t ×ˢ Set.univ := ⟨hU, Set.mem_univ _⟩
      simp only [Function.comp_apply, Set.indicator_of_mem h1, Set.indicator_of_mem h2,
        eSplit.symm_apply_apply]
    · have h1 : U ∉ eSplit ⁻¹' (t ×ˢ Set.univ) := fun h => hU h.1
      have h2 : eSplit U ∉ t ×ˢ Set.univ := fun h => hU h.1
      simp only [Function.comp_apply, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have hL : ∫ U, (eSplit ⁻¹' (t ×ˢ Set.univ)).indicator g U ∂μ =
      ∫ p, (t ×ˢ Set.univ).indicator (fun p => g_red p.1) p ∂(μ_in.prod μ_out) := by
    have hasm : AEStronglyMeasurable
        (fun p : ({ e // P e } → SU2Mat) × ({ e // ¬ P e } → SU2Mat) =>
          (t ×ˢ Set.univ).indicator (fun p => g_red p.1) p) (Measure.map eSplit μ) := by
      rw [hmp.map_eq]
      exact ((hg_red_sm.comp_measurable measurable_fst).indicator
        (ht.prod MeasurableSet.univ)).aestronglyMeasurable
    rw [hcompL, ← hmp.map_eq, integral_map eSplit.measurable.aemeasurable hasm]
    rfl
  have hR : ∫ U, (eSplit ⁻¹' (t ×ˢ Set.univ)).indicator f U ∂μ =
      ∫ p, (t ×ˢ Set.univ).indicator (fun p => f (eSplit.symm p)) p ∂(μ_in.prod μ_out) := by
    have hasm : AEStronglyMeasurable
        (fun p : ({ e // P e } → SU2Mat) × ({ e // ¬ P e } → SU2Mat) =>
          (t ×ˢ Set.univ).indicator (fun p => f (eSplit.symm p)) p) (Measure.map eSplit μ) := by
      rw [hmp.map_eq]
      exact ((f.measurable'.comp eSplit.symm.measurable).stronglyMeasurable.indicator
        (ht.prod MeasurableSet.univ)).aestronglyMeasurable
    rw [hcompR, ← hmp.map_eq, integral_map eSplit.measurable.aemeasurable hasm]
    rfl
  rw [hL, hR]
  have hintL : Integrable ((t ×ˢ Set.univ).indicator (fun p : ({ e // P e } → SU2Mat) ×
      ({ e // ¬ P e } → SU2Mat) => g_red p.1)) (μ_in.prod μ_out) := by
    have h1 : Integrable ((fun p => (t ×ˢ Set.univ).indicator (fun p => g_red p.1) p) ∘ eSplit) μ := by
      rw [← hcompL]
      exact hg_int.indicator (eSplit.measurable (ht.prod MeasurableSet.univ))
    exact (hmp.integrable_comp_emb eSplit.measurableEmbedding).mp h1
  have hintR : Integrable ((t ×ˢ Set.univ).indicator (fun p : ({ e // P e } → SU2Mat) ×
      ({ e // ¬ P e } → SU2Mat) => f (eSplit.symm p))) (μ_in.prod μ_out) := by
    have h1 : Integrable ((fun p => (t ×ˢ Set.univ).indicator (fun p => f (eSplit.symm p)) p) ∘ eSplit) μ := by
      rw [← hcompR]
      exact (f.integrable μ).indicator (eSplit.measurable (ht.prod MeasurableSet.univ))
    exact (hmp.integrable_comp_emb eSplit.measurableEmbedding).mp h1
  rw [integral_prod _ hintL, integral_prod _ hintR]
  refine integral_congr_ae (Eventually.of_forall fun u_in => ?_)
  by_cases hu : u_in ∈ t
  · simp [Set.indicator_of_mem, hu, g_red, integral_const, probReal_univ]
  · simp [Set.indicator_of_notMem, hu]

/-- **Exact Unconstrained `β = 0` Cellwise Comparison (`unconstrained_cellIncrement_le_cellLocalEnergy_beta_zero`):**
    On `groundStateMeasure E0 = sliceHaar (spatialTorus3D (2 * L))`, the unconstrained cell
    filtration (without `slabBlockStep`'s polar-projection constraint) satisfies exact conditional
    independence across cells, yielding for EVERY bounded measurable `f` and EVERY cell `c`:
    `∫ (π[f | m_{c+1}^{unc}] - π[f | m_c^{unc}])² dπ ≤ cellLocalEnergy E0 c f`. -/
theorem unconstrained_cellIncrement_le_cellLocalEnergy_beta_zero {L : ℕ} [NeZero L]
    (E0 : PrincipalEigenpair (spatialTorus3D (2 * L)) 0)
    (c : Fin (L ^ 3))
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * L)))) :
    ∫ U, ((groundStateMeasure E0)[f | unconstrainedCellFiltration L c.succ] U -
      (groundStateMeasure E0)[f | unconstrainedCellFiltration L c.castSucc] U) ^ 2
      ∂(groundStateMeasure E0) ≤
      cellLocalEnergy E0 c f := by
  unfold cellLocalEnergy
  rw [betaZero_groundStateMeasure_eq_sliceHaar]
  let μ := sliceHaar (spatialTorus3D (2 * L))
  -- Build a `BoundedMeasurableObs` version of `g = μ[f | cellExtSigma L c]` from the explicit Fubini formula.
  let P_ext : (spatialTorus3D (2 * L)).Edge → Prop :=
    fun e => e ∉ cellFineEdges L (coarseSiteEquiv L c)
  let eExt := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : (spatialTorus3D (2 * L)).Edge => SU2Mat) P_ext
  let μ_cell : Measure ({ e // ¬ P_ext e } → SU2Mat) := Measure.pi fun _ => su2Haar
  let gObs : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * L))) :=
    { toFun := fun U => ∫ u_cell, f (eExt.symm (fun e : { e // P_ext e } => U e.1, u_cell)) ∂μ_cell
      measurable' := by
        have hsm : StronglyMeasurable
            (Function.uncurry fun (u_in : { e // P_ext e } → SU2Mat)
              (u_cell : { e // ¬ P_ext e } → SU2Mat) => f (eExt.symm (u_in, u_cell))) :=
          (f.measurable'.comp eExt.symm.measurable).stronglyMeasurable
        exact (hsm.integral_prod_right (ν := μ_cell)).measurable.comp
          (measurable_pi_lambda _ fun e => measurable_pi_apply e.1)
      bounded' := by
        rcases f.bounded' with ⟨C, hC⟩
        refine ⟨C, fun U => ?_⟩
        calc |∫ u_cell, f (eExt.symm (fun e : { e // P_ext e } => U e.1, u_cell)) ∂μ_cell|
            ≤ ∫ u_cell, |f (eExt.symm (fun e : { e // P_ext e } => U e.1, u_cell))| ∂μ_cell :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _u_cell, C ∂μ_cell :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
                (integrable_const C) (Eventually.of_forall fun _ => hC _)
          _ = C := by rw [integral_const, probReal_univ, one_smul] }
  have hg_ae : μ[f | cellExtSigma L c] =ᵐ[μ] gObs :=
    condExp_sliceHaar_comap_restrict P_ext f
  -- Notice `gObs U` does NOT depend on coordinates in cell `c`!
  -- Therefore its conditional expectation given `m_{c+1}^{unc}` equals its conditional expectation
  -- given `m_c^{unc}`:
  have hg_indep_cell : ∀ U V : SpatialConfig (spatialTorus3D (2 * L)),
      (∀ e, e ∉ cellFineEdges L (coarseSiteEquiv L c) → U e = V e) → gObs U = gObs V := by
    intro U V hUV
    change ∫ u_cell, f (eExt.symm (fun e : { e // P_ext e } => U e.1, u_cell)) ∂μ_cell =
      ∫ u_cell, f (eExt.symm (fun e : { e // P_ext e } => V e.1, u_cell)) ∂μ_cell
    have heq : (fun e : { e // P_ext e } => U e.1) = (fun e : { e // P_ext e } => V e.1) :=
      funext fun e => hUV e.1 e.2
    rw [heq]
  have hindep : μ[μ[f | cellExtSigma L c] | unconstrainedCellFiltration L c.succ] =ᵐ[μ]
      μ[μ[f | cellExtSigma L c] | unconstrainedCellFiltration L c.castSucc] := by
    have hL : μ[μ[f | cellExtSigma L c] | unconstrainedCellFiltration L c.succ] =ᵐ[μ]
        μ[gObs | unconstrainedCellFiltration L c.succ] := condExp_congr_ae hg_ae
    have hR : μ[μ[f | cellExtSigma L c] | unconstrainedCellFiltration L c.castSucc] =ᵐ[μ]
        μ[gObs | unconstrainedCellFiltration L c.castSucc] := condExp_congr_ae hg_ae
    -- Use `condExp_sliceHaar_comap_restrict` on both `m_{c+1}` and `m_c` for `gObs`!
    have h1 := condExp_sliceHaar_comap_restrict (prefixCellPred L c.succ.val) gObs
    have h2 := condExp_sliceHaar_comap_restrict (prefixCellPred L c.castSucc.val) gObs
    -- Show the two explicit Fubini integrals are pointwise equal because `gObs` ignores cell `c`.
    have hpt_eq : ∀ U : SpatialConfig (spatialTorus3D (2 * L)),
        (∫ u_out, gObs ((MeasurableEquiv.piEquivPiSubtypeProd
          (fun _ : (spatialTorus3D (2 * L)).Edge => SU2Mat) (prefixCellPred L c.succ.val)).symm
          (fun e => U e.1, u_out))
          ∂(Measure.pi fun _ : { e // ¬ prefixCellPred L c.succ.val e } => su2Haar)) =
        (∫ u_out, gObs ((MeasurableEquiv.piEquivPiSubtypeProd
          (fun _ : (spatialTorus3D (2 * L)).Edge => SU2Mat) (prefixCellPred L c.castSucc.val)).symm
          (fun e => U e.1, u_out))
          ∂(Measure.pi fun _ : { e // ¬ prefixCellPred L c.castSucc.val e } => su2Haar)) := by
      intro U
      -- Split `{ e // ¬ prefixCellPred L c.castSucc.val e }` into cell `c` and `{ e // ¬ prefixCellPred L c.succ.val e }`.
      let Q : { e // ¬ prefixCellPred L c.castSucc.val e } → Prop :=
        fun e => ¬ prefixCellPred L c.succ.val e.1
      let eQ := MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : { e // ¬ prefixCellPred L c.castSucc.val e } => SU2Mat) Q
      have hmpQ : MeasurePreserving eQ
          (Measure.pi fun _ : { e // ¬ prefixCellPred L c.castSucc.val e } => su2Haar)
          ((Measure.pi fun _ : { e : { e // ¬ prefixCellPred L c.castSucc.val e } // Q e } => su2Haar).prod
            (Measure.pi fun _ : { e : { e // ¬ prefixCellPred L c.castSucc.val e } // ¬ Q e } => su2Haar)) :=
        measurePreserving_piEquivPiSubtypeProd (fun _ => su2Haar) Q
      -- Bijection between `{ e : { e // ¬ P_c e } // Q e }` and `{ e // ¬ P_{c+1} e }`.
      let eIdx : { e : { e // ¬ prefixCellPred L c.castSucc.val e } // Q e } ≃
          { e // ¬ prefixCellPred L c.succ.val e } :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, fun h => y.2 (Nat.lt_succ_of_lt h)⟩, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hmpIdx : MeasurePreserving
          (MeasurableEquiv.piCongrLeft (fun _ => SU2Mat) eIdx)
          (Measure.pi fun _ : { e : { e // ¬ prefixCellPred L c.castSucc.val e } // Q e } => su2Haar)
          (Measure.pi fun _ : { e // ¬ prefixCellPred L c.succ.val e } => su2Haar) :=
        measurePreserving_piCongrLeft (fun _ => su2Haar) eIdx
      let eSucc := MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : (spatialTorus3D (2 * L)).Edge => SU2Mat) (prefixCellPred L c.succ.val)
      let eCur := MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : (spatialTorus3D (2 * L)).Edge => SU2Mat) (prefixCellPred L c.castSucc.val)
      have hagree : ∀ u_out : { e // ¬ prefixCellPred L c.castSucc.val e } → SU2Mat,
          gObs (eCur.symm (fun e => U e.1, u_out)) =
          gObs (eSucc.symm (fun e => U e.1,
            (MeasurableEquiv.piCongrLeft (fun _ => SU2Mat) eIdx) (eQ u_out).1)) := by
        intro u_out
        refine hg_indep_cell _ _ fun e he => ?_
        by_cases hlt : prefixCellPred L c.castSucc.val e
        · have hlt' : prefixCellPred L c.succ.val e := Nat.lt_succ_of_lt hlt
          change (if h : prefixCellPred L c.castSucc.val e then U e else u_out ⟨e, h⟩) =
            (if h : prefixCellPred L c.succ.val e then U e
              else (MeasurableEquiv.piCongrLeft (fun _ => SU2Mat) eIdx) (eQ u_out).1 ⟨e, h⟩)
          rw [dif_pos hlt, dif_pos hlt']
        · have hne : (coarseSiteEquiv L).symm (fineSiteToCoarse L e.1) ≠ c := by
            intro heq
            apply he
            simp only [cellFineEdges, Finset.mem_filter, Finset.mem_univ, true_and]
            simpa using congrArg (coarseSiteEquiv L) heq
          have hnot_succ : ¬ prefixCellPred L c.succ.val e := by
            intro hs
            have h1' : ((coarseSiteEquiv L).symm (fineSiteToCoarse L e.1)).val < c.val + 1 := hs
            have h2' : ¬ ((coarseSiteEquiv L).symm (fineSiteToCoarse L e.1)).val < c.val := hlt
            have hval : ((coarseSiteEquiv L).symm (fineSiteToCoarse L e.1)).val = c.val := by omega
            exact hne (Fin.ext hval)
          change (if h : prefixCellPred L c.castSucc.val e then U e else u_out ⟨e, h⟩) =
            (if h : prefixCellPred L c.succ.val e then U e
              else (MeasurableEquiv.piCongrLeft (fun _ => SU2Mat) eIdx) (eQ u_out).1 ⟨e, h⟩)
          rw [dif_neg hlt, dif_neg hnot_succ]
          rfl
      let h_fun : ({ e // ¬ prefixCellPred L c.succ.val e } → SU2Mat) → ℝ :=
        fun w => gObs (eSucc.symm (fun e => U e.1, w))
      have hrew : (fun u_out : { e // ¬ prefixCellPred L c.castSucc.val e } → SU2Mat =>
          gObs (eCur.symm (fun e => U e.1, u_out))) =
          fun u_out => h_fun ((MeasurableEquiv.piCongrLeft (fun _ => SU2Mat) eIdx) (eQ u_out).1) :=
        funext hagree
      change ∫ w, h_fun w ∂(Measure.pi fun _ : { e // ¬ prefixCellPred L c.succ.val e } => su2Haar) =
        ∫ u_out, gObs (eCur.symm (fun e => U e.1, u_out))
          ∂(Measure.pi fun _ : { e // ¬ prefixCellPred L c.castSucc.val e } => su2Haar)
      rw [hrew]
      have hfst : MeasurePreserving
          (fun u_out => (MeasurableEquiv.piCongrLeft (fun _ => SU2Mat) eIdx) (eQ u_out).1)
          (Measure.pi fun _ : { e // ¬ prefixCellPred L c.castSucc.val e } => su2Haar)
          (Measure.pi fun _ : { e // ¬ prefixCellPred L c.succ.val e } => su2Haar) :=
        hmpIdx.comp (MeasureTheory.measurePreserving_fst.comp hmpQ)
      have hh_asm : AEStronglyMeasurable h_fun
          (Measure.pi fun _ : { e // ¬ prefixCellPred L c.succ.val e } => su2Haar) :=
        (gObs.measurable'.comp (eSucc.symm.measurable.comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      rw [← hfst.map_eq, integral_map hfst.measurable.aemeasurable (by rwa [hfst.map_eq])]
    filter_upwards [hL, hR, h1, h2] with U hLU hRU h1U h2U
    rw [hLU, hRU]
    exact h1U.trans ((hpt_eq U).trans h2U.symm)
  exact cellIncrement_le_of_exact_condIndep
    (unconstrainedCellFiltration_le_ambient L c.succ)
    (unconstrainedCellFiltration_le_cellExtSigma L c)
    (cellExtSigma_le_ambient L c)
    (memLp_boundedObs (μ := μ) f) hindep

end SingleCellComparison

end

end MathIR.YM.SU2CellFiltrationRefinementAudit

#print axioms MathIR.YM.SU2CellFiltrationRefinementAudit.cellFineEdges_card
#print axioms MathIR.YM.SU2CellFiltrationRefinementAudit.cellFineEdges_disjoint
#print axioms MathIR.YM.SU2CellFiltrationRefinementAudit.cellFineEdges_cover
#print axioms MathIR.YM.SU2CellFiltrationRefinementAudit.slabCellFiltration_last_ge_slice0
#print axioms MathIR.YM.SU2CellFiltrationRefinementAudit.slabCellFiltration_pythagoras
#print axioms MathIR.YM.SU2CellFiltrationRefinementAudit.hov_refuted_unrestricted_beta_zero
#print axioms MathIR.YM.SU2CellFiltrationRefinementAudit.sum_one_sub_le_two_one_sub_prod
#print axioms MathIR.YM.SU2CellFiltrationRefinementAudit.cellIncrement_le_remaining_condVar
#print axioms MathIR.YM.SU2CellFiltrationRefinementAudit.cellIncrement_le_of_exact_condIndep
#print axioms MathIR.YM.SU2CellFiltrationRefinementAudit.cellIncrement_le_of_conditional_mixing
#print axioms MathIR.YM.SU2CellFiltrationRefinementAudit.unconstrained_cellIncrement_le_cellLocalEnergy_beta_zero
