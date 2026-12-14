/-
  MathIR/YM/SU2WilsonExteriorLowerComparatorBridge.lean
  -----------------------------------------------------
  P0 #1 (2026-12-02): Exact Product-Haar 8-Shift Telescoping ANOVA Lower Bound,
  Actual Finite-Scale Wilson Lower Comparator on `threeSliceLaw E` (explicit exponent `c_tot = 48`),
  Centered Low-Energy Sector & Uncentered Constant-Shift Obstruction, and Exact Detailed-Balance
  Escape/Occupancy Identity (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only,
  zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero warnings,
  standard axioms `[propext, Classical.choice, Quot.sound]` only).

  What IS formally proved (all KERNEL-CHECKED on actual `sliceHaar (spatialTorus3D L)`,
  `VacuumThreeSliceLawWitness.threeSliceLaw E`, `CanonicalTransferOperatorVacuum.groundStateMeasure E`,
  `doobMarkovOp E`, `SU2VacuumOverlappingBlockComparison.torusOverlappingBlock`, and
  `SU2ThreeSliceBadExteriorVariance.wilsonGoodExterior L B m ε`):

  1. **Section 1 — Exact Product-Haar 8-Shift Telescoping ANOVA Lower Bound:**
     - `spliceCfg A U V`: splices links on `A : Finset Edge` from `V` and on `Aᶜ` from `U`.
     - `measurePreserving_swapOn`: exact measure-preservation of `(U, V) ↦ (spliceCfg A U V, spliceCfg A V U)`
       for `Measure.prod (sliceHaar (spatialTorus3D L)) (sliceHaar (spatialTorus3D L))`.
     - `partialHaarExp A f U := ∫ V, f (spliceCfg A U V) ∂(sliceHaar (spatialTorus3D L))`
       and bundled `partialHaarExpObs A f : BoundedMeasurableObs Cfg`.
     - `partialHaarExp_empty`, `partialHaarExp_univ`, `partialHaarExp_comp`
       (`partialHaarExp A (partialHaarExp B f) U = partialHaarExp (A ∪ B) f U`),
       `partialHaarExp_sq_le` (Jensen), `integral_partialHaarExp`,
       `haar_orthogonality`, `haar_condVar_eq_partialHaarExp_diff_sq` (exact least-squares
       optimality over all `Aᶜ`-invariant functions `Z`), and `haar_partialExp_diff_sq_le`.
     - **`product_haar_eight_shift_anova_lb`**: using `torusOverlappingBlock_cover_all_edges`
       (`B ≥ 4`, `m ≥ 1`, `L = 2 * m * B`),
       `(1 / 8 : ℝ) * (∫ U, (f U - ∫ V, f V ∂μL) ^ 2 ∂μL) ≤
         (1 / 8 : ℝ) * ∑ s : ShiftClass,
           ∫ U, (f U - partialHaarExp (activeBlockEdges L B m s) f U) ^ 2 ∂μL`.

  2. **Section 2 — Actual Finite-Scale Wilson Lower Comparator on `threeSliceLaw E` (`c_tot = 48`):**
     - `integral_threeSliceLaw_ge_exp_mul_prod_haar`: exact density lower bound of `threeSliceLaw E`
       against `(groundStateMeasure E) ⊗ (sliceHaar (spatialTorus3D L)) ⊗ (groundStateMeasure E)`
       with lower bound `Real.exp (-24 * |β| * (L : ℝ) ^ 3)` (the middle-slice `(E.ψ0 Y0)^2`
       cancels identically between `doobKernel E Ym Y0 * doobKernel E Y0 Y1` and `groundStateMeasure E`).
     - `avgExteriorCondVar_ge_finiteScale_haarVar`:
       `(Real.exp (-24 * |β| * (L : ℝ) ^ 3) / 8) * ∫ U, (f U - ∫ V, f V ∂μL) ^ 2 ∂μL ≤
         avgExteriorCondVar E B m f`.
     - `groundState_var_le_exp_mul_haarVar` (`Var_π(f) ≤ exp(24 |β| L³) · Var_{μL}(f)`) and
       `oneStep_dirichlet_le_groundState_var` (`‖f‖₂² - ‖P f‖₂² ≤ Var_π(f)`).
     - **UNCONDITIONAL HEADLINE THEOREMS (`c_tot = 48`):**
       - **`avgExteriorCondVar_ge_finiteScale_var`**:
         `(Real.exp (-48 * |β| * (L : ℝ) ^ 3) / 8) *
             ∫ U, (f U - ∫ V, f V ∂(groundStateMeasure E)) ^ 2 ∂(groundStateMeasure E) ≤
           avgExteriorCondVar E B m f`.
       - **`avgExteriorCondVar_ge_finiteScale_dirichlet`**:
         `(Real.exp (-48 * |β| * (L : ℝ) ^ 3) / 8) *
             (l2NormSq (groundStateMeasure E) f - l2NormSq (groundStateMeasure E) (doobMarkovOp E f)) ≤
           avgExteriorCondVar E B m f`.
       - **`avgBadExteriorCondVar_le_rel_finiteScale`**: wires directly into
         `avgBadExteriorCondVar_le_rel_of_predResidual_and_lowerComparator` to yield
         `avgBadExteriorCondVar E B m Good f ≤ (8 * Real.exp (48 * |β| * (L : ℝ) ^ 3) * η_res) *
           avgExteriorCondVar E B m f` (exhibiting the volume-exponential `exp(48 |β| L³)` loss
         versus a cutoff-uniform constant).
     - **`condVar_exterior_eq_zero_of_all_edges_revealed`**: cover necessity — when all middle-slice
       edges are revealed (`Measurable[m₁] Y0`), conditional variance vanishes identically (`= 0`),
       confirming that `torusOverlappingBlock_cover_all_edges` is structurally essential.

  3. **Section 3 — Centered Low-Energy Sector & Uncentered Constant-Shift Obstruction:**
     - `IsCenteredLowEnergyDirichlet E γ f := (∫ U, f U ∂(groundStateMeasure E) = 0) ∧ IsLowEnergyDirichlet E γ f`.
     - **`uncentered_isLowEnergyDirichlet_admits_bad_obstruction`**: for every `B ≥ 4`, `m ≥ 1`,
       `L = 2 * m * B`, `β : ℝ`, `ε < 2`, `γ > 0`, and `E : PrincipalEigenpair (spatialTorus3D L) β`,
       shifting `obstructionCenteredObs hB hm hL ε E` by a sufficiently large constant `C` produces
       `f_C` satisfying `IsLowEnergyDirichlet E γ f_C` (uncentered) while
       `avgBadExteriorCondVar E B m (wilsonGoodExterior L B m ε) f_C = avgExteriorCondVar E B m f_C > 0`.
       This proves rigorously why centering (`∫ f dπ = 0`) is mandatory in every relative low-energy claim.

  4. **Section 4 — Detailed Balance Identity for Two-Step Escape & Occupancy:**
     - `twoStep_detailed_balance_eq`: exact symmetry identity
       `∫ U in Gᶜ, twoStepEscapeProb E G hG U ∂(groundStateMeasure E) =
         ∫ V in G, twoStepHitProb E G hG V ∂(groundStateMeasure E)`.
     - **`twoStep_detailed_balance_escape_hit`**:
       `p_min * (groundStateMeasure E).real Gᶜ ≤ q_max * (groundStateMeasure E).real G`.
     - **`twoStep_detailed_balance_wilson`**: specialization to `wilsonGoodSlice L B m ε s` and
       `wilsonBadSlice L B m ε s`.
     - Wording clarification: `twoStepHitProb E G hG V` is the exact 2-step bad-set occupancy
       probability `P²(1_{Gᶜ})(V)` (not first-hitting time), and
       `wilson_perScale_escape_prefactor_blowup` in `SU2WilsonBadExteriorEscapeBridge` establishes
       divergence of the displayed per-scale kernel-ratio upper bound, not a lower obstruction on
       true escape.

  classification: derived_lemma (product-Haar 8-shift ANOVA lower bound, finite-scale Wilson
    lower comparator with explicit exponent `c_tot = 48`, cover necessity, uncentered low-energy
    constant-shift obstruction, and two-step detailed-balance escape/occupancy identity).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Does NOT prove a cutoff-uniform (`L`- and `β`-independent) lower comparator
    `c_cmp * (‖f‖₂² - ‖P f‖₂²) ≤ avgExteriorCondVar E B m f` at weak coupling `β(a) → ∞`
    (the finite-scale constant proved here is `exp(-48 |β| L³) / 8`).
  - Does NOT prove the localized prediction-residual fraction `η_res → 0` at weak coupling.
  - Does NOT prove cutoff-uniform (U1) hitting/occupancy or (U2) escape bounds.
  - Does NOT prove the continuum 4D Yang–Mills mass gap (`scope: "exploratory_research"`).
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Probability.CondVar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2WilsonBadExteriorEscapeBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.SU2VacuumOverlappingBlockComparison
open MathIR.YM.SU2ThreeSliceBadExteriorVariance
open MathIR.YM.SU2LowEnergyBadExteriorNonconcentration
open MathIR.YM.R2ZeroModeH2OddWitnessVarianceBridge
open MathIR.YM.R2ZeroModeH2OddKineticResamplingBridge
open MathIR.YM.SU2WilsonBadExteriorEscape

namespace MathIR.YM.SU2WilsonExteriorLowerComparator

noncomputable section

-- ============================================================================
-- Section 1: Exact Product-Haar 8-Shift Telescoping ANOVA Lower Bound
-- ============================================================================

section ProductHaarEightShiftANOVA

variable {L B m : ℕ} [NeZero L]

abbrev TorusEdge (L : ℕ) [NeZero L] := (spatialTorus3D L).Edge

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "μL" => sliceHaar (spatialTorus3D L)

/-- Splice two spatial configurations along `A : Finset (TorusEdge L)`: take links in `A` from `V`
    and links outside `A` from `U`. -/
def spliceCfg (A : Finset (TorusEdge L)) (U V : Cfg) : Cfg :=
  fun e => if e ∈ A then V e else U e

/-- Involution on `Cfg × Cfg` swapping links in `A` between the two configurations. -/
def swapOn (A : Finset (TorusEdge L)) (p : Cfg × Cfg) : Cfg × Cfg :=
  (spliceCfg A p.1 p.2, spliceCfg A p.2 p.1)

lemma measurable_spliceCfg (A : Finset (TorusEdge L)) :
    Measurable (fun p : Cfg × Cfg => spliceCfg A p.1 p.2) := by
  refine measurable_pi_lambda _ fun e => ?_
  by_cases he : e ∈ A
  · simp only [spliceCfg, he, ↓reduceIte]
    exact (measurable_pi_apply e).comp measurable_snd
  · simp only [spliceCfg, he, ↓reduceIte]
    exact (measurable_pi_apply e).comp measurable_fst

lemma measurable_swapOn (A : Finset (TorusEdge L)) : Measurable (swapOn A) := by
  unfold swapOn
  exact (measurable_spliceCfg A).prodMk ((measurable_spliceCfg A).comp measurable_swap)

lemma swapOn_involutive (A : Finset (TorusEdge L)) (p : Cfg × Cfg) : swapOn A (swapOn A p) = p := by
  rcases p with ⟨U, V⟩
  ext e <;> simp only [swapOn, spliceCfg] <;> by_cases he : e ∈ A <;> simp [he]

lemma spliceCfg_empty (U V : Cfg) : spliceCfg (L := L) ∅ U V = U := by
  funext e; simp [spliceCfg]

lemma spliceCfg_univ (U V : Cfg) : spliceCfg (L := L) Finset.univ U V = V := by
  funext e; simp [spliceCfg]

lemma spliceCfg_spliceCfg_right (A : Finset (TorusEdge L)) (U V W : Cfg) :
    spliceCfg A (spliceCfg A U V) W = spliceCfg A U W := by
  funext e; by_cases he : e ∈ A <;> simp [spliceCfg, he]

lemma spliceCfg_comp_union (A B : Finset (TorusEdge L)) (U V W : Cfg) :
    spliceCfg B (spliceCfg A U V) W = spliceCfg (A ∪ B) U (spliceCfg B V W) := by
  funext e
  by_cases hB : e ∈ B
  · simp [spliceCfg, hB]
  · by_cases hA : e ∈ A
    · simp [spliceCfg, hA, hB]
    · simp [spliceCfg, hA, hB]

/-- Measurable involution equivalence `swapOnEquiv A : (Cfg × Cfg) ≃ᵐ (Cfg × Cfg)`. -/
def swapOnEquiv (A : Finset (TorusEdge L)) : (Cfg × Cfg) ≃ᵐ (Cfg × Cfg) where
  toFun := swapOn A
  invFun := swapOn A
  left_inv := swapOn_involutive A
  right_inv := swapOn_involutive A
  measurable_toFun := measurable_swapOn A
  measurable_invFun := measurable_swapOn A

/-- Exact measure-preservation of `swapOn A` for the product Haar measure `Measure.prod μL μL`. -/
theorem measurePreserving_swapOn (A : Finset (TorusEdge L)) :
    MeasurePreserving (swapOn A) (Measure.prod μL μL) (Measure.prod μL μL) := by
  refine ⟨measurable_swapOn A, ?_⟩
  let C1 : Set (Set Cfg) :=
    Set.univ.pi '' Set.univ.pi (fun _ : TorusEdge L => {s : Set SU2Mat | MeasurableSet s})
  let C : Set (Set (Cfg × Cfg)) := Set.image2 (· ×ˢ ·) C1 C1
  have hgen1 : (inferInstance : MeasurableSpace Cfg) = MeasurableSpace.generateFrom C1 :=
    (generateFrom_pi (α := fun _ : TorusEdge L => SU2Mat)).symm
  have huniv1 : (Set.univ : Set Cfg) ∈ C1 :=
    ⟨fun _ => Set.univ, fun _ _ => Set.mem_setOf_eq.mpr MeasurableSet.univ, by simp⟩
  have hspan1 : IsCountablySpanning C1 :=
    ⟨fun _ => Set.univ, fun _ => huniv1, Set.iUnion_const Set.univ⟩
  have hgen : (inferInstance : MeasurableSpace (Cfg × Cfg)) = MeasurableSpace.generateFrom C := by
    have hprod := generateFrom_prod_eq (α := Cfg) (β := Cfg) hspan1 hspan1
    rw [← hgen1] at hprod
    exact hprod
  have hpi : IsPiSystem C := by
    rintro _ ⟨s₁, ⟨f₁, hf₁, rfl⟩, t₁, ⟨g₁, hg₁, rfl⟩, rfl⟩
      _ ⟨s₂, ⟨f₂, hf₂, rfl⟩, t₂, ⟨g₂, hg₂, rfl⟩, rfl⟩ _
    refine ⟨Set.univ.pi (fun e => f₁ e ∩ f₂ e),
      ⟨fun e => f₁ e ∩ f₂ e, fun e _ => Set.mem_setOf_eq.mpr
        ((Set.mem_setOf_eq.mp (hf₁ e trivial)).inter (Set.mem_setOf_eq.mp (hf₂ e trivial))), rfl⟩,
      Set.univ.pi (fun e => g₁ e ∩ g₂ e),
      ⟨fun e => g₁ e ∩ g₂ e, fun e _ => Set.mem_setOf_eq.mpr
        ((Set.mem_setOf_eq.mp (hg₁ e trivial)).inter (Set.mem_setOf_eq.mp (hg₂ e trivial))), rfl⟩, ?_⟩
    ext ⟨U, V⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ_pi]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun e => (h1 e).1, fun e => (h2 e).1⟩, ⟨fun e => (h1 e).2, fun e => (h2 e).2⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨fun e => ⟨h1 e, h3 e⟩, fun e => ⟨h2 e, h4 e⟩⟩
  refine Measure.ext_of_generateFrom_of_iUnion C (fun _ : ℕ => Set.univ) hgen hpi
    (Set.iUnion_const Set.univ)
    (fun _ => ⟨Set.univ, huniv1, Set.univ, huniv1, by simp⟩)
    (fun _ => by
      rw [Measure.map_apply (measurable_swapOn A) MeasurableSet.univ, Set.preimage_univ]
      exact measure_ne_top _ _)
    (fun S hS => ?_)
  rcases hS with ⟨_, ⟨f, hf, rfl⟩, _, ⟨g, hg, rfl⟩, rfl⟩
  have hS_meas : MeasurableSet (Set.univ.pi f ×ˢ Set.univ.pi g) :=
    (MeasurableSet.univ_pi fun e => Set.mem_setOf_eq.mp (hf e trivial)).prod
      (MeasurableSet.univ_pi fun e => Set.mem_setOf_eq.mp (hg e trivial))
  rw [Measure.map_apply (measurable_swapOn A) hS_meas]
  let f' : TorusEdge L → Set SU2Mat := fun e => if e ∈ A then g e else f e
  let g' : TorusEdge L → Set SU2Mat := fun e => if e ∈ A then f e else g e
  have hpre : swapOn A ⁻¹' (Set.univ.pi f ×ˢ Set.univ.pi g) =
      Set.univ.pi f' ×ˢ Set.univ.pi g' := by
    ext ⟨U, V⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, swapOn, spliceCfg, f', g']
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun e => ?_, fun e => ?_⟩
      · have h1e := h1 e; have h2e := h2 e
        by_cases he : e ∈ A <;> simp [he] at h1e h2e ⊢ <;> assumption
      · have h1e := h1 e; have h2e := h2 e
        by_cases he : e ∈ A <;> simp [he] at h1e h2e ⊢ <;> assumption
    · rintro ⟨h1, h2⟩
      refine ⟨fun e => ?_, fun e => ?_⟩
      · have h1e := h1 e; have h2e := h2 e
        by_cases he : e ∈ A <;> simp [he] at h1e h2e ⊢ <;> assumption
      · have h1e := h1 e; have h2e := h2 e
        by_cases he : e ∈ A <;> simp [he] at h1e h2e ⊢ <;> assumption
  rw [hpre, Measure.prod_prod, Measure.prod_prod]
  unfold sliceHaar
  rw [Measure.pi_pi, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases he : e ∈ A
  · simp [f', g', he, mul_comm]
  · simp [f', g', he]

/-- Partial-resampling expectation on `sliceHaar (spatialTorus3D L)`: integrates out the links in
    `A : Finset (TorusEdge L)` while holding links in `Aᶜ` fixed at `U`. -/
def partialHaarExp (A : Finset (TorusEdge L)) (f : Cfg → ℝ) (U : Cfg) : ℝ :=
  ∫ V, f (spliceCfg A U V) ∂μL

lemma partialHaarExp_empty (f : Cfg → ℝ) (U : Cfg) :
    partialHaarExp (L := L) ∅ f U = f U := by
  unfold partialHaarExp
  simp_rw [spliceCfg_empty]
  rw [integral_const, probReal_univ, one_smul]

lemma partialHaarExp_univ (f : Cfg → ℝ) (U : Cfg) :
    partialHaarExp (L := L) Finset.univ f U = ∫ V, f V ∂μL := by
  unfold partialHaarExp
  simp_rw [spliceCfg_univ]

lemma partialHaarExp_spliceCfg_invariant (A : Finset (TorusEdge L)) (f : Cfg → ℝ) (U V : Cfg) :
    partialHaarExp A f (spliceCfg A U V) = partialHaarExp A f U := by
  unfold partialHaarExp
  simp_rw [spliceCfg_spliceCfg_right]

/-- Bundled `BoundedMeasurableObs` version of `partialHaarExp A f`. -/
def partialHaarExpObs (A : Finset (TorusEdge L)) (f : BoundedMeasurableObs Cfg) :
    BoundedMeasurableObs Cfg where
  toFun := partialHaarExp A f
  measurable' := by
    have hsm : StronglyMeasurable (fun p : Cfg × Cfg => f (spliceCfg A p.1 p.2)) :=
      (f.measurable'.comp (measurable_spliceCfg A)).stronglyMeasurable
    exact hsm.integral_prod_right'.measurable
  bounded' := by
    obtain ⟨M, hM_nn, hM⟩ := f.nonneg_bound
    refine ⟨M, fun U => ?_⟩
    unfold partialHaarExp
    calc |∫ V, f (spliceCfg A U V) ∂μL|
        ≤ ∫ V, |f (spliceCfg A U V)| ∂μL := abs_integral_le_integral_abs
      _ ≤ ∫ _V, M ∂μL := by
          have hint : Integrable (fun V => |f (spliceCfg A U V)|) μL :=
            Integrable.of_bound
              ((f.measurable'.comp ((measurable_spliceCfg A).comp
                (measurable_const.prodMk measurable_id))).abs.aestronglyMeasurable)
              M (Eventually.of_forall fun V => by
                rw [Real.norm_eq_abs, abs_abs]; exact hM _)
          exact integral_mono hint (integrable_const M) fun V => hM _
      _ = M := by rw [integral_const, probReal_univ, one_smul]

lemma partialHaarExpObs_apply (A : Finset (TorusEdge L)) (f : BoundedMeasurableObs Cfg) (U : Cfg) :
    partialHaarExpObs A f U = partialHaarExp A f U := rfl

/-- Exact composition law for partial Haar resampling:
    `partialHaarExp A (partialHaarExp B f) U = partialHaarExp (A ∪ B) f U`. -/
theorem partialHaarExp_comp (A B : Finset (TorusEdge L)) (f : BoundedMeasurableObs Cfg) (U : Cfg) :
    partialHaarExp A (partialHaarExp B f) U = partialHaarExp (A ∪ B) f U := by
  obtain ⟨M, _, hM⟩ := f.nonneg_bound
  have hmeas_int : Measurable (fun p : Cfg × Cfg => f (spliceCfg (A ∪ B) U p.1)) :=
    f.measurable'.comp ((measurable_spliceCfg (A ∪ B)).comp
      (measurable_const.prodMk measurable_fst))
  have hint_prod : Integrable (fun p : Cfg × Cfg => f (spliceCfg (A ∪ B) U p.1))
      (Measure.prod μL μL) :=
    Integrable.of_bound hmeas_int.aestronglyMeasurable M (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]; exact hM _)
  have hmeas_comp : Measurable (fun p : Cfg × Cfg => f (spliceCfg (A ∪ B) U (spliceCfg B p.1 p.2))) :=
    f.measurable'.comp ((measurable_spliceCfg (A ∪ B)).comp
      (measurable_const.prodMk (measurable_spliceCfg B)))
  have hint_comp : Integrable (fun p : Cfg × Cfg =>
      f (spliceCfg (A ∪ B) U (spliceCfg B p.1 p.2))) (Measure.prod μL μL) :=
    Integrable.of_bound hmeas_comp.aestronglyMeasurable M (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]; exact hM _)
  have h1 : partialHaarExp A (partialHaarExp B f) U =
      ∫ V, ∫ W, f (spliceCfg (A ∪ B) U (spliceCfg B V W)) ∂μL ∂μL := by
    unfold partialHaarExp
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    refine integral_congr_ae (Eventually.of_forall fun W => ?_)
    dsimp only
    rw [spliceCfg_comp_union]
  rw [h1, ← MeasureTheory.integral_prod _ hint_comp]
  have hmp := (measurePreserving_swapOn B).integral_comp' (f := swapOnEquiv B)
    (g := fun p : Cfg × Cfg => f (spliceCfg (A ∪ B) U p.1))
  have hcomp_eq : (fun p : Cfg × Cfg => f (spliceCfg (A ∪ B) U (swapOnEquiv B p).1)) =
      fun p : Cfg × Cfg => f (spliceCfg (A ∪ B) U (spliceCfg B p.1 p.2)) := rfl
  rw [← hcomp_eq, hmp, MeasureTheory.integral_prod _ hint_prod]
  simp_rw [integral_const, probReal_univ, one_smul]
  rfl

/-- Exact invariance of `∫ · ∂μL` under `partialHaarExp A`. -/
theorem integral_partialHaarExp (A : Finset (TorusEdge L)) (f : BoundedMeasurableObs Cfg) :
    ∫ U, partialHaarExp A f U ∂μL = ∫ U, f U ∂μL := by
  obtain ⟨M, _, hM⟩ := f.nonneg_bound
  have hint_comp : Integrable (fun p : Cfg × Cfg => f (spliceCfg A p.1 p.2))
      (Measure.prod μL μL) :=
    Integrable.of_bound (f.measurable'.comp (measurable_spliceCfg A)).aestronglyMeasurable M
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hM _)
  have hint_fst : Integrable (fun p : Cfg × Cfg => f p.1) (Measure.prod μL μL) :=
    Integrable.of_bound (f.measurable'.comp measurable_fst).aestronglyMeasurable M
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hM _)
  unfold partialHaarExp
  rw [← MeasureTheory.integral_prod _ hint_comp]
  have hmp := (measurePreserving_swapOn A).integral_comp' (f := swapOnEquiv A)
    (g := fun p : Cfg × Cfg => f p.1)
  have hcomp_eq : (fun p : Cfg × Cfg => f (swapOnEquiv A p).1) =
      fun p : Cfg × Cfg => f (spliceCfg A p.1 p.2) := rfl
  rw [← hcomp_eq, hmp, MeasureTheory.integral_prod _ hint_fst]
  simp_rw [integral_const, probReal_univ, one_smul]

/-- Elementary Jensen inequality `(∫ g dμ)^2 ≤ ∫ g^2 dμ` on any probability space for bounded
    measurable `g`. -/
lemma integral_sq_le_integral_sq_of_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (g : Ω → ℝ) (hg_int : Integrable g μ)
    (hg2_int : Integrable (fun x => (g x) ^ 2) μ) :
    (∫ x, g x ∂μ) ^ 2 ≤ ∫ x, (g x) ^ 2 ∂μ := by
  set c := ∫ x, g x ∂μ
  have hnn : 0 ≤ ∫ x, (g x - c) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hexp : (fun x => (g x - c) ^ 2) = fun x => ((g x) ^ 2 - (2 * c) * g x) + c ^ 2 := by
    funext x; ring
  have h12 : Integrable (fun x => (g x) ^ 2 - (2 * c) * g x) μ :=
    hg2_int.sub (hg_int.const_mul (2 * c))
  rw [hexp, integral_add h12 (integrable_const _), integral_sub hg2_int (hg_int.const_mul (2 * c)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
  linarith

/-- Pointwise Jensen inequality for `partialHaarExp A`:
    `(partialHaarExp A f U)^2 ≤ partialHaarExp A (fun V => (f V)^2) U`. -/
theorem partialHaarExp_sq_le (A : Finset (TorusEdge L)) (f : BoundedMeasurableObs Cfg) (U : Cfg) :
    (partialHaarExp A f U) ^ 2 ≤ partialHaarExp A (fun V => (f V) ^ 2) U := by
  obtain ⟨M, hM_nn, hM⟩ := f.nonneg_bound
  have hmeas : Measurable (fun V : Cfg => f (spliceCfg A U V)) :=
    f.measurable'.comp ((measurable_spliceCfg A).comp (measurable_const.prodMk measurable_id))
  have hg : Integrable (fun V : Cfg => f (spliceCfg A U V)) μL :=
    Integrable.of_bound hmeas.aestronglyMeasurable M (Eventually.of_forall fun V => by
      rw [Real.norm_eq_abs]; exact hM _)
  have hg2 : Integrable (fun V : Cfg => (f (spliceCfg A U V)) ^ 2) μL :=
    Integrable.of_bound (hmeas.pow_const 2).aestronglyMeasurable (M ^ 2)
      (Eventually.of_forall fun V => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM _) 2)
  exact integral_sq_le_integral_sq_of_prob μL _ hg hg2

/-- Exact orthogonality of `f - partialHaarExp A f` against any bounded measurable `Aᶜ`-invariant
    function `Z` on `sliceHaar (spatialTorus3D L)`. -/
theorem integral_sub_partialHaarExp_mul_inv_eq_zero (A : Finset (TorusEdge L))
    (f : BoundedMeasurableObs Cfg) (Z : Cfg → ℝ)
    (hZ_meas : Measurable Z) {MZ : ℝ} (hZ_bd : ∀ U, |Z U| ≤ MZ)
    (hZ_inv : ∀ U V, Z (spliceCfg A U V) = Z U) :
    ∫ U, (f U - partialHaarExp A f U) * Z U ∂μL = 0 := by
  obtain ⟨Mf, hMf_nn, hMf⟩ := f.nonneg_bound
  have hMZ_nn : 0 ≤ MZ := le_trans (abs_nonneg _) (hZ_bd (fun _ => 1))
  let g : BoundedMeasurableObs Cfg :=
    { toFun := fun U => (f U - partialHaarExp A f U) * Z U
      measurable' := (f.measurable'.sub (partialHaarExpObs A f).measurable').mul hZ_meas
      bounded' := ⟨(2 * Mf) * MZ, fun U => by
        rw [abs_mul]
        have h1 : |f U - partialHaarExp A f U| ≤ 2 * Mf := by
          have hfa := hMf U
          have hpa : |partialHaarExp A f U| ≤ Mf := by
            unfold partialHaarExp
            calc |∫ V, f (spliceCfg A U V) ∂μL|
                ≤ ∫ V, |f (spliceCfg A U V)| ∂μL := abs_integral_le_integral_abs
              _ ≤ ∫ _V, Mf ∂μL := by
                  refine integral_mono ?_ (integrable_const Mf) fun V => hMf _
                  exact Integrable.of_bound
                    ((f.measurable'.comp ((measurable_spliceCfg A).comp
                      (measurable_const.prodMk measurable_id))).abs.aestronglyMeasurable)
                    Mf (Eventually.of_forall fun V => by
                      rw [Real.norm_eq_abs, abs_abs]; exact hMf _)
              _ = Mf := by rw [integral_const, probReal_univ, one_smul]
          calc |f U - partialHaarExp A f U|
              ≤ |f U| + |partialHaarExp A f U| := abs_sub _ _
            _ ≤ Mf + Mf := add_le_add hfa hpa
            _ = 2 * Mf := by ring
        exact mul_le_mul h1 (hZ_bd U) (abs_nonneg _) (by linarith)⟩ }
  change ∫ U, g U ∂μL = 0
  rw [← integral_partialHaarExp A g]
  have hzero : ∀ U : Cfg, partialHaarExp A g U = 0 := fun U => by
    unfold partialHaarExp
    have hrew : (fun V : Cfg => g (spliceCfg A U V)) =
        fun V => (f (spliceCfg A U V) - partialHaarExp A f U) * Z U := by
      funext V
      change (f (spliceCfg A U V) - partialHaarExp A f (spliceCfg A U V)) *
          Z (spliceCfg A U V) = _
      rw [partialHaarExp_spliceCfg_invariant, hZ_inv]
    rw [hrew, integral_mul_const]
    have hf_int : Integrable (fun V : Cfg => f (spliceCfg A U V)) μL :=
      Integrable.of_bound
        ((f.measurable'.comp ((measurable_spliceCfg A).comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
        Mf (Eventually.of_forall fun V => by rw [Real.norm_eq_abs]; exact hMf _)
    rw [integral_sub hf_int (integrable_const _), integral_const, probReal_univ, one_smul]
    change (partialHaarExp A f U - partialHaarExp A f U) * Z U = 0
    ring
  simp_rw [hzero]
  exact integral_zero _ _

/-- **Exact least-squares optimality of `partialHaarExp A f` on `sliceHaar (spatialTorus3D L)`:**
    for ANY bounded measurable `Aᶜ`-invariant `Z`,
    `∫ U, (f U - partialHaarExp A f U)^2 ∂μL ≤ ∫ U, (f U - Z U)^2 ∂μL`. -/
theorem haar_condVar_eq_partialHaarExp_diff_sq (A : Finset (TorusEdge L))
    (f : BoundedMeasurableObs Cfg) (Z : Cfg → ℝ)
    (hZ_meas : Measurable Z) {MZ : ℝ} (hZ_bd : ∀ U, |Z U| ≤ MZ)
    (hZ_inv : ∀ U V, Z (spliceCfg A U V) = Z U) :
    ∫ U, (f U - partialHaarExp A f U) ^ 2 ∂μL ≤ ∫ U, (f U - Z U) ^ 2 ∂μL := by
  obtain ⟨Mf, hMf_nn, hMf⟩ := f.nonneg_bound
  obtain ⟨Mp, hMp_nn, hMp⟩ := (partialHaarExpObs A f).nonneg_bound
  have hMZ_nn : 0 ≤ MZ := le_trans (abs_nonneg _) (hZ_bd (fun _ => 1))
  let D : Cfg → ℝ := fun U => partialHaarExp A f U - Z U
  have hD_meas : Measurable D := (partialHaarExpObs A f).measurable'.sub hZ_meas
  have hD_bd : ∀ U, |D U| ≤ Mp + MZ := fun U =>
    (abs_sub _ _).trans (add_le_add (hMp U) (hZ_bd U))
  have hD_inv : ∀ U V, D (spliceCfg A U V) = D U := fun U V => by
    change partialHaarExp A f (spliceCfg A U V) - Z (spliceCfg A U V) = _
    rw [partialHaarExp_spliceCfg_invariant, hZ_inv]
  have hcross : ∫ U, (f U - partialHaarExp A f U) * D U ∂μL = 0 :=
    integral_sub_partialHaarExp_mul_inv_eq_zero A f D hD_meas hD_bd hD_inv
  have hI1 : Integrable (fun U => (f U - partialHaarExp A f U) ^ 2) μL :=
    ((f - partialHaarExpObs A f).pow 2).integrable μL
  have hI2 : Integrable (fun U => 2 * ((f U - partialHaarExp A f U) * D U)) μL := by
    refine Integrable.of_bound
      ((measurable_const.mul ((f.measurable'.sub (partialHaarExpObs A f).measurable').mul hD_meas)).aestronglyMeasurable)
      (2 * ((Mf + Mp) * (Mp + MZ))) (Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 : |f U - partialHaarExp A f U| ≤ Mf + Mp :=
      (abs_sub _ _).trans (add_le_add (hMf U) (hMp U))
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul h1 (hD_bd U) (abs_nonneg _) (by linarith)) (by norm_num)
  have hI12 : Integrable (fun U => (f U - partialHaarExp A f U) ^ 2 +
      2 * ((f U - partialHaarExp A f U) * D U)) μL := hI1.add hI2
  have hI3 : Integrable (fun U => (D U) ^ 2) μL := by
    refine Integrable.of_bound (hD_meas.pow_const 2).aestronglyMeasurable ((Mp + MZ) ^ 2)
      (Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hD_bd U) 2
  have hexp : (fun U => (f U - Z U) ^ 2) =
      fun U => ((f U - partialHaarExp A f U) ^ 2 + 2 * ((f U - partialHaarExp A f U) * D U)) +
        (D U) ^ 2 := by
    funext U; simp only [D]; ring
  rw [hexp, integral_add hI12 hI3, integral_add hI1 hI2, integral_const_mul, hcross]
  have hD2_nn : 0 ≤ ∫ U, (D U) ^ 2 ∂μL := integral_nonneg fun _ => sq_nonneg _
  linarith

/-- Exact Pythagoras identity for nested partial Haar expectations:
    `∫ (partialHaarExp A f - partialHaarExp (A ∪ B) f)^2 dμL =
      ∫ (partialHaarExp A f)^2 dμL - ∫ (partialHaarExp (A ∪ B) f)^2 dμL`. -/
theorem haar_orthogonality (A B : Finset (TorusEdge L)) (f : BoundedMeasurableObs Cfg) :
    ∫ U, (partialHaarExp A f U - partialHaarExp (A ∪ B) f U) ^ 2 ∂μL =
      ∫ U, (partialHaarExp A f U) ^ 2 ∂μL - ∫ U, (partialHaarExp (A ∪ B) f U) ^ 2 ∂μL := by
  let g := partialHaarExpObs A f
  let h := partialHaarExpObs (A ∪ B) f
  have hcomp : ∀ U, partialHaarExp B g U = h U := fun U => by
    change partialHaarExp B (partialHaarExp A f) U = partialHaarExp (A ∪ B) f U
    rw [partialHaarExp_comp, Finset.union_comm]
  obtain ⟨Mh, _, hMh⟩ := h.nonneg_bound
  have hinv : ∀ U V, h (spliceCfg B U V) = h U := fun U V => by
    rw [← hcomp (spliceCfg B U V), ← hcomp U]
    exact partialHaarExp_spliceCfg_invariant B g U V
  have hcross : ∫ U, (g U - h U) * h U ∂μL = 0 := by
    have h0 := integral_sub_partialHaarExp_mul_inv_eq_zero B g h h.measurable' hMh hinv
    simpa [hcomp] using h0
  have hI1 : Integrable (fun U => (g U - h U) ^ 2) μL := ((g - h).pow 2).integrable μL
  have hI2 : Integrable (fun U => 2 * ((g U - h U) * h U)) μL :=
    (((g - h) * h).integrable μL).const_mul 2
  have hI12 : Integrable (fun U => (g U - h U) ^ 2 + 2 * ((g U - h U) * h U)) μL := hI1.add hI2
  have hI3 : Integrable (fun U => (h U) ^ 2) μL := (h.pow 2).integrable μL
  have hexp : (fun U => (g U) ^ 2) =
      fun U => ((g U - h U) ^ 2 + 2 * ((g U - h U) * h U)) + (h U) ^ 2 := by
    funext U; ring
  have hsum : ∫ U, (g U) ^ 2 ∂μL =
      ∫ U, (g U - h U) ^ 2 ∂μL + 2 * (∫ U, (g U - h U) * h U ∂μL) + ∫ U, (h U) ^ 2 ∂μL := by
    rw [hexp, integral_add hI12 hI3, integral_add hI1 hI2, integral_const_mul]
  change ∫ U, (g U - h U) ^ 2 ∂μL = ∫ U, (g U) ^ 2 ∂μL - ∫ U, (h U) ^ 2 ∂μL
  linarith

/-- Contraction of conditional variance under partial Haar expectation:
    `∫ (partialHaarExp A f - partialHaarExp (A ∪ B) f)^2 dμL ≤
      ∫ (f - partialHaarExp B f)^2 dμL`. -/
theorem haar_partialExp_diff_sq_le (A B : Finset (TorusEdge L)) (f : BoundedMeasurableObs Cfg) :
    ∫ U, (partialHaarExp A f U - partialHaarExp (A ∪ B) f U) ^ 2 ∂μL ≤
      ∫ U, (f U - partialHaarExp B f U) ^ 2 ∂μL := by
  let d : BoundedMeasurableObs Cfg := f - partialHaarExpObs B f
  have hpt : ∀ U : Cfg, partialHaarExp A f U - partialHaarExp (A ∪ B) f U =
      partialHaarExp A d U := fun U => by
    rw [← partialHaarExp_comp A B f U]
    obtain ⟨Mf, _, hMf⟩ := f.nonneg_bound
    obtain ⟨Mp, _, hMp⟩ := (partialHaarExpObs B f).nonneg_bound
    have h1 : Integrable (fun V : Cfg => f (spliceCfg A U V)) μL :=
      Integrable.of_bound
        ((f.measurable'.comp ((measurable_spliceCfg A).comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
        Mf (Eventually.of_forall fun V => by rw [Real.norm_eq_abs]; exact hMf _)
    have h2 : Integrable (fun V : Cfg => partialHaarExp B f (spliceCfg A U V)) μL :=
      Integrable.of_bound
        (((partialHaarExpObs B f).measurable'.comp ((measurable_spliceCfg A).comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
        Mp (Eventually.of_forall fun V => by rw [Real.norm_eq_abs]; exact hMp _)
    change (∫ V, f (spliceCfg A U V) ∂μL) - (∫ V, partialHaarExp B f (spliceCfg A U V) ∂μL) =
      ∫ V, d (spliceCfg A U V) ∂μL
    rw [← integral_sub h1 h2]
    rfl
  calc ∫ U, (partialHaarExp A f U - partialHaarExp (A ∪ B) f U) ^ 2 ∂μL
      = ∫ U, (partialHaarExp A d U) ^ 2 ∂μL := by
        refine integral_congr_ae (Eventually.of_forall fun U => by dsimp only; rw [hpt U])
    _ ≤ ∫ U, partialHaarExp A (d.pow 2) U ∂μL :=
        integral_mono (((partialHaarExpObs A d).pow 2).integrable μL)
          ((partialHaarExpObs A (d.pow 2)).integrable μL)
          (fun U => partialHaarExp_sq_le A d U)
    _ = ∫ U, (d.pow 2) U ∂μL := integral_partialHaarExp A (d.pow 2)
    _ = ∫ U, (f U - partialHaarExp B f U) ^ 2 ∂μL := rfl

/-- Explicit enumeration of the 8 RS-2 shift classes `ShiftClass = Fin 2 × Fin 2 × Fin 2`. -/
def enumShift : Fin 8 → ShiftClass
  | ⟨0, _⟩ => (0, 0, 0)
  | ⟨1, _⟩ => (0, 0, 1)
  | ⟨2, _⟩ => (0, 1, 0)
  | ⟨3, _⟩ => (0, 1, 1)
  | ⟨4, _⟩ => (1, 0, 0)
  | ⟨5, _⟩ => (1, 0, 1)
  | ⟨6, _⟩ => (1, 1, 0)
  | ⟨7, _⟩ => (1, 1, 1)

lemma enumShift_bijective : Function.Bijective enumShift := by
  constructor
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [enumShift]
  · rintro ⟨s0, s1, s2⟩
    fin_cases s0 <;> fin_cases s1 <;> fin_cases s2
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩

/-- Cumulative union of the first `k` RS-2 shift classes' active block edges. -/
def cumActiveEdges (L B m : ℕ) [NeZero L] : ℕ → Finset (TorusEdge L)
  | 0 => ∅
  | k + 1 =>
      if h : k < 8 then cumActiveEdges L B m k ∪ activeBlockEdges L B m (enumShift ⟨k, h⟩)
      else cumActiveEdges L B m k

lemma mem_cumActiveEdges_of_lt {L B m : ℕ} [NeZero L] {k : ℕ} (hk : k < 8) {e : TorusEdge L}
    (he : e ∈ activeBlockEdges L B m (enumShift ⟨k, hk⟩)) :
    ∀ n, k < n → e ∈ cumActiveEdges L B m n := by
  intro n hkn
  induction n with
  | zero => omega
  | succ n ih =>
    unfold cumActiveEdges
    by_cases hkn' : k = n
    · subst hkn'
      simp [hk, he]
    · have hlt : k < n := by omega
      have hmem := ih hlt
      split_ifs
      · exact Finset.mem_union_left _ hmem
      · exact hmem

lemma cumActiveEdges_eight_eq_univ (hB : 4 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B) :
    cumActiveEdges L B m 8 = Finset.univ := by
  ext e
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨s, j, hj⟩ := torusOverlappingBlock_cover_all_edges hB hm hL e
  obtain ⟨k, rfl⟩ := enumShift_bijective.2 s
  have he : e ∈ activeBlockEdges L B m (enumShift k) := by
    unfold activeBlockEdges
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩
  exact mem_cumActiveEdges_of_lt k.isLt he 8 k.isLt

/-- **Exact Product-Haar 8-Shift Telescoping ANOVA Lower Bound:**
    for every `B ≥ 4`, `m ≥ 1`, `L = 2 * m * B`, and every `f : BoundedMeasurableObs Cfg`,
    `(1 / 8) * Var_{μL}(f) ≤ (1 / 8) * ∑ s : ShiftClass, ∫ (f - partialHaarExp (activeBlockEdges s) f)² dμL`. -/
theorem product_haar_eight_shift_anova_lb (hB : 4 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B)
    (f : BoundedMeasurableObs Cfg) :
    (1 / 8 : ℝ) * (∫ U, (f U - ∫ V, f V ∂μL) ^ 2 ∂μL) ≤
      (1 / 8 : ℝ) * ∑ s : ShiftClass,
        ∫ U, (f U - partialHaarExp (activeBlockEdges L B m s) f U) ^ 2 ∂μL := by
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  let a : ℕ → ℝ := fun k => ∫ U, (partialHaarExp (cumActiveEdges L B m k) f U) ^ 2 ∂μL
  have htele : a 0 - a 8 = ∑ k ∈ Finset.range 8, (a k - a (k + 1)) := by
    have hsum := Finset.sum_range_sub' a 8
    linarith
  have ha0 : a 0 = ∫ U, (f U) ^ 2 ∂μL := by
    simp only [a, cumActiveEdges, partialHaarExp_empty]
  have ha8 : a 8 = (∫ V, f V ∂μL) ^ 2 := by
    simp only [a, cumActiveEdges_eight_eq_univ hB hm hL, partialHaarExp_univ,
      integral_const, probReal_univ, one_smul]
  have hvar : ∫ U, (f U - ∫ V, f V ∂μL) ^ 2 ∂μL = a 0 - a 8 := by
    rw [ha0, ha8]
    set c := ∫ V, f V ∂μL
    have h1 : Integrable (fun U => (f U) ^ 2) μL := (f.pow 2).integrable μL
    have h2 : Integrable (fun U => (2 * c) * f U) μL := (f.integrable μL).const_mul (2 * c)
    have h12 : Integrable (fun U => (f U) ^ 2 - (2 * c) * f U) μL := h1.sub h2
    have hexp : (fun U => (f U - c) ^ 2) = fun U => ((f U) ^ 2 - (2 * c) * f U) + c ^ 2 := by
      funext U; ring
    rw [hexp, integral_add h12 (integrable_const _), integral_sub h1 h2,
      integral_const_mul, integral_const, probReal_univ, one_smul]
    ring
  have hstep : ∀ k : Fin 8,
      a k.1 - a (k.1 + 1) ≤
        ∫ U, (f U - partialHaarExp (activeBlockEdges L B m (enumShift k)) f U) ^ 2 ∂μL := by
    intro k
    have hk8 : k.1 < 8 := k.isLt
    have hcum : cumActiveEdges L B m (k.1 + 1) =
        cumActiveEdges L B m k.1 ∪ activeBlockEdges L B m (enumShift k) := by
      simp [cumActiveEdges, hk8]
    change ∫ U, (partialHaarExp (cumActiveEdges L B m k.1) f U) ^ 2 ∂μL -
        ∫ U, (partialHaarExp (cumActiveEdges L B m (k.1 + 1)) f U) ^ 2 ∂μL ≤ _
    rw [hcum, ← haar_orthogonality]
    exact haar_partialExp_diff_sq_le _ _ f
  have hsum_range : ∑ k ∈ Finset.range 8, (a k - a (k + 1)) ≤
      ∑ k : Fin 8, ∫ U, (f U - partialHaarExp (activeBlockEdges L B m (enumShift k)) f U) ^ 2 ∂μL := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => a k - a (k + 1))]
    exact Finset.sum_le_sum fun k _ => hstep k
  have hbij : ∑ k : Fin 8,
        ∫ U, (f U - partialHaarExp (activeBlockEdges L B m (enumShift k)) f U) ^ 2 ∂μL =
      ∑ s : ShiftClass,
        ∫ U, (f U - partialHaarExp (activeBlockEdges L B m s) f U) ^ 2 ∂μL :=
    Fintype.sum_bijective enumShift enumShift_bijective _ _ (fun _ => rfl)
  linarith

end ProductHaarEightShiftANOVA

-- ============================================================================
-- Section 2: Actual Finite-Scale Wilson Lower Comparator on `threeSliceLaw E`
-- ============================================================================

section FiniteScaleWilsonLowerComparator

variable {L B m : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "μL" => sliceHaar (spatialTorus3D L)

private lemma card_plaq_add_edge_torus_cmp (L : ℕ) [NeZero L] :
    ((Fintype.card (spatialTorus3D L).Plaq : ℝ) + (Fintype.card (spatialTorus3D L).Edge : ℝ)) =
      6 * (L : ℝ) ^ 3 := by
  have hp : Fintype.card (spatialTorus3D L).Plaq = 3 * L ^ 3 := by
    change Fintype.card ((Fin L × Fin L × Fin L) × Fin 3) = 3 * L ^ 3
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  have he : Fintype.card (spatialTorus3D L).Edge = 3 * L ^ 3 := by
    change Fintype.card ((Fin L × Fin L × Fin L) × Fin 3) = 3 * L ^ 3
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hp, he]
  push_cast
  ring

/-- Sharp density lower bound of the three-slice Wilson transition factor against `π ⊗ μL ⊗ π`:
    `(E.ψ0 Y0)^2 * doobKernel E Ym Y0 * doobKernel E Y0 Y1 ≥ Real.exp (-24 * |β| * L^3)`. -/
lemma threeSlice_density_factor_ge_exp (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Ym Y0 Y1 : Cfg) :
    Real.exp (-24 * |β| * (L : ℝ) ^ 3) ≤
      (E.ψ0 Y0) ^ 2 * doobKernel E Ym Y0 * doobKernel E Y0 Y1 := by
  let S := spatialTorus3D L
  set cmin := kernelCMin S |β|
  set cmax := kernelCMax S |β|
  have hcmin : 0 < cmin := kernelCMin_pos S |β|
  have hcmax : 0 < cmax := kernelCMax_pos S |β|
  set I1 := ∫ W, E.ψ0 W ∂μL
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun W => (E.ψ0_pos W).le
  have heig_hi : ∀ X, E.r0 * E.ψ0 X ≤ cmax * I1 := fun X => by
    have heq : E.r0 * E.ψ0 X = ∫ W, wilsonTransferKernel S β X W * E.ψ0 W ∂μL :=
      (congrArg (fun h : BoundedMeasurableObs Cfg => h X) E.eigen).symm
    rw [heq, ← integral_const_mul]
    exact integral_mono (kernelOp_integrable_right μL (wilsonTransferKernelBM S β) E.ψ0 X)
      ((E.ψ0.integrable μL).const_mul cmax)
      fun W => mul_le_mul_of_nonneg_right (wilsonTransferKernel_bounds_abs S β X W).2
        (E.ψ0_pos W).le
  have hI1_sq_le : I1 ^ 2 ≤ 1 := by
    have h := integral_sq_le_integral_sq_of_prob μL (fun W => E.ψ0 W)
      (E.ψ0.integrable μL) ((E.ψ0.pow 2).integrable μL)
    have hnorm : ∫ W, (E.ψ0 W) ^ 2 ∂μL = 1 := E.norm_sq_eq_one
    linarith
  have hden_hi : (E.r0 * E.ψ0 Ym) * (E.r0 * E.ψ0 Y1) ≤ cmax ^ 2 := by
    calc (E.r0 * E.ψ0 Ym) * (E.r0 * E.ψ0 Y1)
        ≤ (cmax * I1) * (cmax * I1) :=
          mul_le_mul (heig_hi Ym) (heig_hi Y1)
            (mul_nonneg E.r0_pos.le (E.ψ0_pos Y1).le)
            (mul_nonneg hcmax.le hI1_nn)
      _ = cmax ^ 2 * I1 ^ 2 := by ring
      _ ≤ cmax ^ 2 * 1 := mul_le_mul_of_nonneg_left hI1_sq_le (sq_nonneg cmax)
      _ = cmax ^ 2 := mul_one _
  have hnum_lo : cmin ^ 2 ≤ wilsonTransferKernel S β Ym Y0 * wilsonTransferKernel S β Y0 Y1 := by
    have h1 := (wilsonTransferKernel_bounds_abs S β Ym Y0).1
    have h2 := (wilsonTransferKernel_bounds_abs S β Y0 Y1).1
    have h2_nn : 0 ≤ wilsonTransferKernel S β Y0 Y1 := le_trans hcmin.le h2
    calc cmin ^ 2 = cmin * cmin := sq cmin
      _ ≤ wilsonTransferKernel S β Ym Y0 * wilsonTransferKernel S β Y0 Y1 :=
          mul_le_mul h1 h2 hcmin.le (le_trans hcmin.le h1)
  have hfactor : (E.ψ0 Y0) ^ 2 * doobKernel E Ym Y0 * doobKernel E Y0 Y1 =
      (wilsonTransferKernel S β Ym Y0 * wilsonTransferKernel S β Y0 Y1) /
        ((E.r0 * E.ψ0 Ym) * (E.r0 * E.ψ0 Y1)) := by
    unfold doobKernel
    have hψ0 : E.ψ0 Y0 ≠ 0 := (E.ψ0_pos Y0).ne'
    have hψm : E.ψ0 Ym ≠ 0 := (E.ψ0_pos Ym).ne'
    have hψ1 : E.ψ0 Y1 ≠ 0 := (E.ψ0_pos Y1).ne'
    have hr0 : E.r0 ≠ 0 := E.r0_pos.ne'
    field_simp [hψ0, hψm, hψ1, hr0]
    rfl
  have hexp_lo : (cmin / cmax) ^ 2 = Real.exp (-24 * |β| * (L : ℝ) ^ 3) := by
    change (kernelCMin (spatialTorus3D L) |β| / kernelCMax (spatialTorus3D L) |β|) ^ 2 = _
    unfold kernelCMin kernelCMax
    rw [card_plaq_add_edge_torus_cmp, ← Real.exp_sub, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hden_pos : 0 < (E.r0 * E.ψ0 Ym) * (E.r0 * E.ψ0 Y1) := by
    have := E.r0_pos; have := E.ψ0_pos Ym; have := E.ψ0_pos Y1; positivity
  rw [hfactor, ← hexp_lo, div_pow]
  rw [div_le_div_iff₀ (sq_pos_of_pos hcmax) hden_pos]
  exact mul_le_mul hnum_lo hden_hi hden_pos.le (le_trans (sq_nonneg cmin) hnum_lo)

/-- **Exact Density Lower Bound of `threeSliceLaw E` against `π ⊗ μL ⊗ π`:**
    for every bounded measurable nonnegative `H : ThreeSliceConfig (spatialTorus3D L) → ℝ`,
    `exp(-24 |β| L³) * ∫ Ym, ∫ Y0, ∫ Y1, H ((Ym, Y0), Y1) dπ dμL dπ ≤ ∫ p, H p d(threeSliceLaw E)`. -/
theorem integral_threeSliceLaw_ge_exp_mul_prod_haar
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (H : ThreeSliceConfig (spatialTorus3D L) → ℝ)
    (hH_meas : Measurable H) (hH_nn : ∀ p, 0 ≤ H p)
    {C : ℝ} (hH_bd : ∀ p, H p ≤ C) :
    Real.exp (-24 * |β| * (L : ℝ) ^ 3) *
        ∫ Ym, ∫ Y0, ∫ Y1, H ((Ym, Y0), Y1) ∂(groundStateMeasure E) ∂μL ∂(groundStateMeasure E) ≤
      ∫ p, H p ∂(threeSliceLaw E) := by
  have hC_nn : 0 ≤ C := le_trans (hH_nn ((fun _ => 1, fun _ => 1), fun _ => 1)) (hH_bd _)
  have hH_int : Integrable H (threeSliceLaw E) :=
    Integrable.of_bound hH_meas.aestronglyMeasurable C (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hH_nn p)]; exact hH_bd p)
  obtain ⟨Md, hMd⟩ := (doobKernelBM E).bounded'
  have hMd_nn : 0 ≤ Md := le_trans (abs_nonneg _) (hMd (fun _ => 1) (fun _ => 1))
  have hdoob_le : ∀ U V, doobKernel E U V ≤ Md := fun U V =>
    (le_abs_self _).trans (hMd U V)
  obtain ⟨Mψ, hMψ_nn, hMψ⟩ := E.ψ0.nonneg_bound
  have hψ2_le : ∀ U, (E.ψ0 U) ^ 2 ≤ Mψ ^ 2 := fun U => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hMψ U) 2
  -- Unfold `threeSliceLaw E` twice via `Measure.integral_compProd`
  have hstep1 : ∫ p, H p ∂(threeSliceLaw E) =
      ∫ q, (∫ Y1, doobKernel E q.2 Y1 * H (q, Y1) ∂(groundStateMeasure E))
        ∂((groundStateMeasure E) ⊗ₘ (doobKernelK E)) := by
    unfold threeSliceLaw
    rw [Measure.integral_compProd hH_int]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only
    rw [doobKernelSnd_apply, doobKernelK_apply]
    have hm : Measurable (fun Y1 => doobDensity E q.2 Y1) :=
      measurable_real_toNNReal.comp (doobKernelBM E).measurable'.of_uncurry_left
    rw [integral_withDensity_eq_integral_smul hm]
    refine integral_congr_ae (Eventually.of_forall fun Y1 => ?_)
    show doobDensity E q.2 Y1 • H (q, Y1) = doobKernel E q.2 Y1 * H (q, Y1)
    rw [NNReal.smul_def, doobDensity_coe, smul_eq_mul]
  let G1 : Cfg × Cfg → ℝ :=
    fun q => ∫ Y1, doobKernel E q.2 Y1 * H (q, Y1) ∂(groundStateMeasure E)
  have hG1_meas : Measurable G1 := by
    have hsm : StronglyMeasurable (fun p : (Cfg × Cfg) × Cfg => doobKernel E p.1.2 p.2 * H p) :=
      (((doobKernelBM E).measurable'.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul hH_meas).stronglyMeasurable
    exact hsm.integral_prod_right'.measurable
  have hG1_nn : ∀ q, 0 ≤ G1 q := fun q =>
    integral_nonneg fun Y1 => mul_nonneg (doobKernel_pos E q.2 Y1).le (hH_nn (q, Y1))
  have hG1_bd : ∀ q, G1 q ≤ Md * C := fun q => by
    have hint : Integrable (fun Y1 => doobKernel E q.2 Y1 * H (q, Y1)) (groundStateMeasure E) :=
      Integrable.of_bound
        ((((doobKernelBM E).measurable'.of_uncurry_left).mul
          (hH_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
        (Md * C) (Eventually.of_forall fun Y1 => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (doobKernel_pos E q.2 Y1).le (hH_nn _))]
          exact mul_le_mul (hdoob_le q.2 Y1) (hH_bd _) (hH_nn _) hMd_nn)
    calc G1 q ≤ ∫ _Y1, Md * C ∂(groundStateMeasure E) :=
          integral_mono hint (integrable_const _) fun Y1 =>
            mul_le_mul (hdoob_le q.2 Y1) (hH_bd _) (hH_nn _) hMd_nn
      _ = Md * C := by rw [integral_const, probReal_univ, one_smul]
  have hG1_int : Integrable G1 ((groundStateMeasure E) ⊗ₘ (doobKernelK E)) :=
    Integrable.of_bound hG1_meas.aestronglyMeasurable (Md * C) (Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hG1_nn q)]; exact hG1_bd q)
  have hstep2 : ∫ q, G1 q ∂((groundStateMeasure E) ⊗ₘ (doobKernelK E)) =
      ∫ Ym, ∫ Y0, (E.ψ0 Y0) ^ 2 * doobKernel E Ym Y0 * G1 (Ym, Y0) ∂μL
        ∂(groundStateMeasure E) := by
    rw [Measure.integral_compProd hG1_int]
    refine integral_congr_ae (Eventually.of_forall fun Ym => ?_)
    dsimp only
    rw [doobKernelK_apply]
    have hm : Measurable (fun Y0 => doobDensity E Ym Y0) :=
      measurable_real_toNNReal.comp (doobKernelBM E).measurable'.of_uncurry_left
    rw [integral_withDensity_eq_integral_smul hm]
    have hrew1 : (fun Y0 => doobDensity E Ym Y0 • G1 (Ym, Y0)) =
        fun Y0 => doobKernel E Ym Y0 * G1 (Ym, Y0) := by
      funext Y0
      show doobDensity E Ym Y0 • G1 (Ym, Y0) = _
      rw [NNReal.smul_def, doobDensity_coe, smul_eq_mul]
    rw [hrew1]
    -- Convert `∂(groundStateMeasure E)` to `∂μL` via `groundStateMeasure` definition
    unfold groundStateMeasure
    have hw : Measurable (fun Y0 : Cfg => Real.toNNReal ((E.ψ0 Y0) ^ 2)) :=
      measurable_real_toNNReal.comp (E.ψ0.measurable'.pow_const 2)
    have hwd : (fun Y0 : Cfg => ENNReal.ofReal ((E.ψ0 Y0) ^ 2)) =
        fun Y0 => ((Real.toNNReal ((E.ψ0 Y0) ^ 2) : ℝ≥0) : ℝ≥0∞) := by
      funext Y0; rfl
    rw [hwd, integral_withDensity_eq_integral_smul hw]
    refine integral_congr_ae (Eventually.of_forall fun Y0 => ?_)
    show Real.toNNReal ((E.ψ0 Y0) ^ 2) • (doobKernel E Ym Y0 * G1 (Ym, Y0)) =
      (E.ψ0 Y0) ^ 2 * doobKernel E Ym Y0 * G1 (Ym, Y0)
    rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _), smul_eq_mul, mul_assoc]
  rw [hstep1, hstep2]
  -- Pointwise lower bound inside the `(Ym, Y0, Y1)` triple integral
  set c_exp := Real.exp (-24 * |β| * (L : ℝ) ^ 3)
  have hc_pos : 0 < c_exp := Real.exp_pos _
  -- Integrability of the LHS and RHS outer integrands
  let L_inner : Cfg × Cfg → ℝ :=
    fun q => ∫ Y1, H (q, Y1) ∂(groundStateMeasure E)
  have hL_inner_meas : Measurable L_inner :=
    hH_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hL_inner_nn : ∀ q, 0 ≤ L_inner q := fun q => integral_nonneg fun Y1 => hH_nn (q, Y1)
  have hL_inner_bd : ∀ q, L_inner q ≤ C := fun q => by
    have hint : Integrable (fun Y1 => H (q, Y1)) (groundStateMeasure E) :=
      Integrable.of_bound
        (hH_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
        (Eventually.of_forall fun Y1 => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hH_nn _)]; exact hH_bd _)
    calc L_inner q ≤ ∫ _Y1, C ∂(groundStateMeasure E) :=
          integral_mono hint (integrable_const _) fun Y1 => hH_bd _
      _ = C := by rw [integral_const, probReal_univ, one_smul]
  have hL_outer_int : Integrable (fun Ym => ∫ Y0, L_inner (Ym, Y0) ∂μL) (groundStateMeasure E) := by
    refine Integrable.of_bound
      hL_inner_meas.stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable
      C (Eventually.of_forall fun Ym => ?_)
    have hnn : 0 ≤ ∫ Y0, L_inner (Ym, Y0) ∂μL := integral_nonneg fun Y0 => hL_inner_nn (Ym, Y0)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hint : Integrable (fun Y0 => L_inner (Ym, Y0)) μL :=
      Integrable.of_bound
        (hL_inner_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
        (Eventually.of_forall fun Y0 => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hL_inner_nn _)]; exact hL_inner_bd _)
    calc ∫ Y0, L_inner (Ym, Y0) ∂μL ≤ ∫ _Y0, C ∂μL :=
          integral_mono hint (integrable_const _) fun Y0 => hL_inner_bd _
      _ = C := by rw [integral_const, probReal_univ, one_smul]
  have hR_outer_int : Integrable (fun Ym =>
      ∫ Y0, (E.ψ0 Y0) ^ 2 * doobKernel E Ym Y0 * G1 (Ym, Y0) ∂μL) (groundStateMeasure E) := by
    have hmeas_in : Measurable (fun q : Cfg × Cfg =>
        (E.ψ0 q.2) ^ 2 * doobKernel E q.1 q.2 * G1 q) :=
      (((E.ψ0.measurable'.pow_const 2).comp measurable_snd).mul
        (doobKernelBM E).measurable').mul hG1_meas
    refine Integrable.of_bound
      hmeas_in.stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable
      (Mψ ^ 2 * Md * (Md * C)) (Eventually.of_forall fun Ym => ?_)
    have hnn : 0 ≤ ∫ Y0, (E.ψ0 Y0) ^ 2 * doobKernel E Ym Y0 * G1 (Ym, Y0) ∂μL :=
      integral_nonneg fun Y0 =>
        mul_nonneg (mul_nonneg (sq_nonneg _) (doobKernel_pos E Ym Y0).le) (hG1_nn _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hbd_Y0 : ∀ Y0, (E.ψ0 Y0) ^ 2 * doobKernel E Ym Y0 * G1 (Ym, Y0) ≤
        Mψ ^ 2 * Md * (Md * C) := fun Y0 =>
      mul_le_mul
        (mul_le_mul (hψ2_le Y0) (hdoob_le Ym Y0) (doobKernel_pos E Ym Y0).le (sq_nonneg Mψ))
        (hG1_bd _) (hG1_nn _) (mul_nonneg (sq_nonneg Mψ) hMd_nn)
    have hint : Integrable (fun Y0 => (E.ψ0 Y0) ^ 2 * doobKernel E Ym Y0 * G1 (Ym, Y0)) μL :=
      Integrable.of_bound
        (hmeas_in.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Mψ ^ 2 * Md * (Md * C)) (Eventually.of_forall fun Y0 => by
          rw [Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg (mul_nonneg (sq_nonneg _) (doobKernel_pos E Ym Y0).le) (hG1_nn _))]
          exact hbd_Y0 Y0)
    calc ∫ Y0, (E.ψ0 Y0) ^ 2 * doobKernel E Ym Y0 * G1 (Ym, Y0) ∂μL
        ≤ ∫ _Y0, Mψ ^ 2 * Md * (Md * C) ∂μL := integral_mono hint (integrable_const _) hbd_Y0
      _ = Mψ ^ 2 * Md * (Md * C) := by rw [integral_const, probReal_univ, one_smul]
  change c_exp * ∫ Ym, ∫ Y0, L_inner (Ym, Y0) ∂μL ∂(groundStateMeasure E) ≤ _
  rw [← integral_const_mul]
  refine integral_mono (hL_outer_int.const_mul c_exp) hR_outer_int fun Ym => ?_
  rw [← integral_const_mul]
  have hL_Y0_int : Integrable (fun Y0 => L_inner (Ym, Y0)) μL :=
    Integrable.of_bound
      (hL_inner_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
      (Eventually.of_forall fun Y0 => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hL_inner_nn _)]; exact hL_inner_bd _)
  have hR_Y0_int : Integrable (fun Y0 => (E.ψ0 Y0) ^ 2 * doobKernel E Ym Y0 * G1 (Ym, Y0)) μL := by
    have hmeas_in : Measurable (fun Y0 : Cfg =>
        (E.ψ0 Y0) ^ 2 * doobKernel E Ym Y0 * G1 (Ym, Y0)) :=
      ((E.ψ0.measurable'.pow_const 2).mul ((doobKernelBM E).measurable'.of_uncurry_left)).mul
        (hG1_meas.comp (measurable_const.prodMk measurable_id))
    exact Integrable.of_bound hmeas_in.aestronglyMeasurable (Mψ ^ 2 * Md * (Md * C))
      (Eventually.of_forall fun Y0 => by
        rw [Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (mul_nonneg (sq_nonneg _) (doobKernel_pos E Ym Y0).le) (hG1_nn _))]
        exact mul_le_mul
          (mul_le_mul (hψ2_le Y0) (hdoob_le Ym Y0) (doobKernel_pos E Ym Y0).le (sq_nonneg Mψ))
          (hG1_bd _) (hG1_nn _) (mul_nonneg (sq_nonneg Mψ) hMd_nn))
  refine integral_mono (hL_Y0_int.const_mul c_exp) hR_Y0_int fun Y0 => ?_
  dsimp only [L_inner, G1]
  rw [← integral_const_mul, ← integral_const_mul]
  have hL_Y1_int : Integrable (fun Y1 => H ((Ym, Y0), Y1)) (groundStateMeasure E) :=
    Integrable.of_bound
      (hH_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
      (Eventually.of_forall fun Y1 => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hH_nn _)]; exact hH_bd _)
  have hR_Y1_int : Integrable (fun Y1 => doobKernel E Y0 Y1 * H ((Ym, Y0), Y1))
      (groundStateMeasure E) :=
    Integrable.of_bound
      (((doobKernelBM E).measurable'.of_uncurry_left).mul
        (hH_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (Md * C) (Eventually.of_forall fun Y1 => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (doobKernel_pos E Y0 Y1).le (hH_nn _))]
        exact mul_le_mul (hdoob_le Y0 Y1) (hH_bd _) (hH_nn _) hMd_nn)
  refine integral_mono (hL_Y1_int.const_mul c_exp)
    (hR_Y1_int.const_mul ((E.ψ0 Y0) ^ 2 * doobKernel E Ym Y0)) fun Y1 => ?_
  have hfac := threeSlice_density_factor_ge_exp E Ym Y0 Y1
  have hrew : (E.ψ0 Y0) ^ 2 * doobKernel E Ym Y0 * (doobKernel E Y0 Y1 * H ((Ym, Y0), Y1)) =
      ((E.ψ0 Y0) ^ 2 * doobKernel E Ym Y0 * doobKernel E Y0 Y1) * H ((Ym, Y0), Y1) := by ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_right hfac (hH_nn _)

/-- Any `exteriorSigma L B m s`-measurable real function depends only on `exteriorProj L B m s`. -/
lemma eq_of_exteriorProj_eq (s : ShiftClass)
    {Z : ThreeSliceConfig (spatialTorus3D L) → ℝ}
    (hZ : StronglyMeasurable[exteriorSigma L B m s] Z)
    {p q : ThreeSliceConfig (spatialTorus3D L)}
    (hpq : exteriorProj L B m s p = exteriorProj L B m s q) :
    Z p = Z q := by
  have hmeas : MeasurableSet[exteriorSigma L B m s] (Z ⁻¹' {Z p}) :=
    hZ.measurable (measurableSet_singleton (Z p))
  rcases hmeas with ⟨S, _, hS⟩
  have hp : p ∈ exteriorProj L B m s ⁻¹' S := by rw [hS]; rfl
  have hq : q ∈ exteriorProj L B m s ⁻¹' S := by simpa [Set.mem_preimage, hpq] using hp
  rw [hS] at hq
  exact hq.symm

/-- Clamping a predictor `x` to `[-M, M]` never increases `(a - x)^2` when `|a| ≤ M`. -/
private lemma sq_sub_clamp_le {a x M : ℝ} (ha : |a| ≤ M) :
    (a - max (-M) (min M x)) ^ 2 ≤ (a - x) ^ 2 := by
  have ha1 : -M ≤ a := (abs_le.mp ha).1
  have ha2 : a ≤ M := (abs_le.mp ha).2
  by_cases h1 : x ≤ M
  · rw [min_eq_right h1]
    by_cases h2 : -M ≤ x
    · rw [max_eq_right h2]
    · push Not at h2
      rw [max_eq_left h2.le]
      nlinarith
  · push Not at h1
    rw [min_eq_left h1.le, max_eq_right (by linarith)]
    nlinarith

/-- Single shift-class finite-scale lower bound of `∫ Var(f(Y₀) | 𝒢_s) d(threeSliceLaw E)`
    in terms of the product-Haar partial conditional variance `∫ (f - partialHaarExp A_s f)² dμL`. -/
theorem exteriorCondVar_ge_exp_mul_partialHaar (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B m : ℕ) (s : ShiftClass) (f : BoundedMeasurableObs Cfg) :
    Real.exp (-24 * |β| * (L : ℝ) ^ 3) *
        ∫ U, (f U - partialHaarExp (activeBlockEdges L B m s) f U) ^ 2 ∂μL ≤
      ∫ p, Var[(fun p => f (Y0 p)); threeSliceLaw E | exteriorSigma L B m s] p
        ∂(threeSliceLaw E) := by
  obtain ⟨M, hM_nn, hM⟩ := f.nonneg_bound
  set Z : ThreeSliceConfig (spatialTorus3D L) → ℝ :=
    (threeSliceLaw E)[fun p => f (Y0 p) | exteriorSigma L B m s]
  set Z' : ThreeSliceConfig (spatialTorus3D L) → ℝ := fun p => max (-M) (min M (Z p))
  have hZ_sm : StronglyMeasurable[exteriorSigma L B m s] Z := stronglyMeasurable_condExp
  have hZ'_sm : StronglyMeasurable[exteriorSigma L B m s] Z' :=
    ((continuous_const.max (continuous_const.min continuous_id)).measurable.comp
      hZ_sm.measurable).stronglyMeasurable
  have hZ'_meas : Measurable Z' := hZ'_sm.measurable.mono (exteriorSigma_le L B m s) le_rfl
  have hZ'_bd : ∀ p, |Z' p| ≤ M := fun p => by
    rw [abs_le]
    refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  let H : ThreeSliceConfig (spatialTorus3D L) → ℝ := fun p => (f (Y0 p) - Z' p) ^ 2
  have hH_meas : Measurable H :=
    ((f.measurable'.comp (measurable_snd.comp measurable_fst)).sub hZ'_meas).pow_const 2
  have hH_nn : ∀ p, 0 ≤ H p := fun _ => sq_nonneg _
  have hH_bd : ∀ p, H p ≤ (2 * M) ^ 2 := fun p => by
    have h1 : |f (Y0 p) - Z' p| ≤ 2 * M := by
      calc |f (Y0 p) - Z' p| ≤ |f (Y0 p)| + |Z' p| := abs_sub _ _
        _ ≤ M + M := add_le_add (hM (Y0 p)) (hZ'_bd p)
        _ = 2 * M := by ring
    change (f (Y0 p) - Z' p) ^ 2 ≤ (2 * M) ^ 2
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  -- Step 1: `∫ Var = ∫ (f(Y0) - Z)^2 ≥ ∫ H`
  have hvar_eq : ∫ p, Var[(fun p => f (Y0 p)); threeSliceLaw E | exteriorSigma L B m s] p
      ∂(threeSliceLaw E) = ∫ p, (f (Y0 p) - Z p) ^ 2 ∂(threeSliceLaw E) := by
    unfold condVar
    exact integral_condExp (exteriorSigma_le L B m s)
  have hZ_lp : MemLp Z 2 (threeSliceLaw E) := (memLp_obs_Y0 E f).condExp one_le_two
  have hvar_ge_H : ∫ p, H p ∂(threeSliceLaw E) ≤
      ∫ p, Var[(fun p => f (Y0 p)); threeSliceLaw E | exteriorSigma L B m s] p
        ∂(threeSliceLaw E) := by
    rw [hvar_eq]
    refine integral_mono
      (Integrable.of_bound hH_meas.aestronglyMeasurable ((2 * M) ^ 2)
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (hH_nn p)]; exact hH_bd p))
      ((memLp_obs_Y0 E f).sub hZ_lp).integrable_sq
      (fun p => sq_sub_clamp_le (hM (Y0 p)))
  -- Step 2: Density lower bound to `π ⊗ μL ⊗ π`
  have hdens := integral_threeSliceLaw_ge_exp_mul_prod_haar E H hH_meas hH_nn hH_bd
  -- Step 3: Swap `Y0` and `Y1`, then apply `haar_condVar_eq_partialHaarExp_diff_sq`
  have htriple : ∫ U, (f U - partialHaarExp (activeBlockEdges L B m s) f U) ^ 2 ∂μL ≤
      ∫ Ym, ∫ Y0, ∫ Y1, H ((Ym, Y0), Y1) ∂(groundStateMeasure E) ∂μL
        ∂(groundStateMeasure E) := by
    set V0 := ∫ U, (f U - partialHaarExp (activeBlockEdges L B m s) f U) ^ 2 ∂μL
    have hinner : ∀ Ym : Cfg, V0 ≤ ∫ Y0, ∫ Y1, H ((Ym, Y0), Y1) ∂(groundStateMeasure E) ∂μL := by
      intro Ym
      have hint_prod : Integrable (fun q : Cfg × Cfg => H ((Ym, q.1), q.2))
          (Measure.prod μL (groundStateMeasure E)) :=
        Integrable.of_bound
          (hH_meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
          ((2 * M) ^ 2) (Eventually.of_forall fun q => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hH_nn _)]; exact hH_bd _)
      rw [MeasureTheory.integral_integral_swap hint_prod]
      have hY1_le : ∀ Y1 : Cfg, V0 ≤ ∫ Y0, H ((Ym, Y0), Y1) ∂μL := fun Y1 => by
        let Zfix : Cfg → ℝ := fun Y0 => Z' ((Ym, Y0), Y1)
        have hZfix_meas : Measurable Zfix :=
          hZ'_meas.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
        have hZfix_bd : ∀ Y0, |Zfix Y0| ≤ M := fun Y0 => hZ'_bd ((Ym, Y0), Y1)
        have hZfix_inv : ∀ U V, Zfix (spliceCfg (activeBlockEdges L B m s) U V) = Zfix U := by
          intro U V
          apply eq_of_exteriorProj_eq (B := B) (m := m) s hZ'_sm
          simp only [exteriorProj, Y0, spliceCfg, Prod.mk.injEq, true_and]
          funext e
          simp [e.2]
        exact haar_condVar_eq_partialHaarExp_diff_sq (activeBlockEdges L B m s) f Zfix
          hZfix_meas hZfix_bd hZfix_inv
      have hY1_int : Integrable (fun Y1 => ∫ Y0, H ((Ym, Y0), Y1) ∂μL) (groundStateMeasure E) :=
        hint_prod.swap.integral_prod_left
      calc V0 = ∫ _Y1, V0 ∂(groundStateMeasure E) := by
            rw [integral_const, probReal_univ, one_smul]
        _ ≤ ∫ Y1, ∫ Y0, H ((Ym, Y0), Y1) ∂μL ∂(groundStateMeasure E) :=
            integral_mono (integrable_const V0) hY1_int hY1_le
    have hYm_int : Integrable (fun Ym => ∫ Y0, ∫ Y1, H ((Ym, Y0), Y1) ∂(groundStateMeasure E) ∂μL)
        (groundStateMeasure E) := by
      have hmeas_in : Measurable (fun q : Cfg × Cfg =>
          ∫ Y1, H (q, Y1) ∂(groundStateMeasure E)) :=
        hH_meas.stronglyMeasurable.integral_prod_right'.measurable
      refine Integrable.of_bound
        hmeas_in.stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable
        ((2 * M) ^ 2) (Eventually.of_forall fun Ym => ?_)
      have hnn : 0 ≤ ∫ Y0, ∫ Y1, H ((Ym, Y0), Y1) ∂(groundStateMeasure E) ∂μL :=
        integral_nonneg fun Y0 => integral_nonneg fun Y1 => hH_nn _
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hle_Y0 : ∀ Y0, ∫ Y1, H ((Ym, Y0), Y1) ∂(groundStateMeasure E) ≤ (2 * M) ^ 2 := fun Y0 => by
        have hint : Integrable (fun Y1 => H ((Ym, Y0), Y1)) (groundStateMeasure E) :=
          Integrable.of_bound
            (hH_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ((2 * M) ^ 2)
            (Eventually.of_forall fun Y1 => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hH_nn _)]; exact hH_bd _)
        calc ∫ Y1, H ((Ym, Y0), Y1) ∂(groundStateMeasure E)
            ≤ ∫ _Y1, (2 * M) ^ 2 ∂(groundStateMeasure E) :=
              integral_mono hint (integrable_const _) fun Y1 => hH_bd _
          _ = (2 * M) ^ 2 := by rw [integral_const, probReal_univ, one_smul]
      have hint_Y0 : Integrable (fun Y0 => ∫ Y1, H ((Ym, Y0), Y1) ∂(groundStateMeasure E)) μL :=
        Integrable.of_bound
          (hmeas_in.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ((2 * M) ^ 2)
          (Eventually.of_forall fun Y0 => by
            rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun Y1 => hH_nn _)]
            exact hle_Y0 Y0)
      calc ∫ Y0, ∫ Y1, H ((Ym, Y0), Y1) ∂(groundStateMeasure E) ∂μL
          ≤ ∫ _Y0, (2 * M) ^ 2 ∂μL := integral_mono hint_Y0 (integrable_const _) hle_Y0
        _ = (2 * M) ^ 2 := by rw [integral_const, probReal_univ, one_smul]
    calc V0 = ∫ _Ym, V0 ∂(groundStateMeasure E) := by
          rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ Ym, ∫ Y0, ∫ Y1, H ((Ym, Y0), Y1) ∂(groundStateMeasure E) ∂μL
            ∂(groundStateMeasure E) :=
          integral_mono (integrable_const V0) hYm_int hinner
  calc Real.exp (-24 * |β| * (L : ℝ) ^ 3) *
          ∫ U, (f U - partialHaarExp (activeBlockEdges L B m s) f U) ^ 2 ∂μL
      ≤ Real.exp (-24 * |β| * (L : ℝ) ^ 3) *
          ∫ Ym, ∫ Y0, ∫ Y1, H ((Ym, Y0), Y1) ∂(groundStateMeasure E) ∂μL
            ∂(groundStateMeasure E) :=
        mul_le_mul_of_nonneg_left htriple (Real.exp_pos _).le
    _ ≤ ∫ p, H p ∂(threeSliceLaw E) := hdens
    _ ≤ ∫ p, Var[(fun p => f (Y0 p)); threeSliceLaw E | exteriorSigma L B m s] p
          ∂(threeSliceLaw E) := hvar_ge_H

/-- Shift-averaged finite-scale Wilson lower comparator against product-Haar variance `Var_{μL}(f)`. -/
theorem avgExteriorCondVar_ge_finiteScale_haarVar (hB : 4 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (f : BoundedMeasurableObs Cfg) :
    (Real.exp (-24 * |β| * (L : ℝ) ^ 3) / 8) * (∫ U, (f U - ∫ V, f V ∂μL) ^ 2 ∂μL) ≤
      avgExteriorCondVar E B m f := by
  unfold avgExteriorCondVar
  have hsum : Real.exp (-24 * |β| * (L : ℝ) ^ 3) *
        ∑ s : ShiftClass,
          ∫ U, (f U - partialHaarExp (activeBlockEdges L B m s) f U) ^ 2 ∂μL ≤
      ∑ s : ShiftClass,
        ∫ p, Var[(fun p => f (Y0 p)); threeSliceLaw E | exteriorSigma L B m s] p
          ∂(threeSliceLaw E) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ => exteriorCondVar_ge_exp_mul_partialHaar E B m s f
  have hanova := product_haar_eight_shift_anova_lb hB hm hL f
  have h1 : (Real.exp (-24 * |β| * (L : ℝ) ^ 3) / 8) * (∫ U, (f U - ∫ V, f V ∂μL) ^ 2 ∂μL) =
      Real.exp (-24 * |β| * (L : ℝ) ^ 3) * ((1 / 8 : ℝ) * ∫ U, (f U - ∫ V, f V ∂μL) ^ 2 ∂μL) := by
    ring
  rw [h1]
  calc Real.exp (-24 * |β| * (L : ℝ) ^ 3) *
          ((1 / 8 : ℝ) * ∫ U, (f U - ∫ V, f V ∂μL) ^ 2 ∂μL)
      ≤ Real.exp (-24 * |β| * (L : ℝ) ^ 3) *
          ((1 / 8 : ℝ) * ∑ s : ShiftClass,
            ∫ U, (f U - partialHaarExp (activeBlockEdges L B m s) f U) ^ 2 ∂μL) :=
        mul_le_mul_of_nonneg_left hanova (Real.exp_pos _).le
    _ = (1 / 8 : ℝ) * (Real.exp (-24 * |β| * (L : ℝ) ^ 3) *
          ∑ s : ShiftClass,
            ∫ U, (f U - partialHaarExp (activeBlockEdges L B m s) f U) ^ 2 ∂μL) := by ring
    _ ≤ (1 / 8 : ℝ) * ∑ s : ShiftClass,
          ∫ p, Var[(fun p => f (Y0 p)); threeSliceLaw E | exteriorSigma L B m s] p
            ∂(threeSliceLaw E) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)

/-- Variance comparison between `groundStateMeasure E` and `sliceHaar (spatialTorus3D L)`:
    `Var_π(f) ≤ Real.exp (24 * |β| * L^3) * Var_{μL}(f)`. -/
theorem groundState_var_le_exp_mul_haarVar (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) :
    ∫ U, (f U - ∫ V, f V ∂(groundStateMeasure E)) ^ 2 ∂(groundStateMeasure E) ≤
      Real.exp (24 * |β| * (L : ℝ) ^ 3) * (∫ U, (f U - ∫ V, f V ∂μL) ^ 2 ∂μL) := by
  set cπ := ∫ V, f V ∂(groundStateMeasure E)
  set cμ := ∫ V, f V ∂μL
  -- Step 1: Least-squares optimality of `cπ` under `groundStateMeasure E`
  have hopt : ∫ U, (f U - cπ) ^ 2 ∂(groundStateMeasure E) ≤
      ∫ U, (f U - cμ) ^ 2 ∂(groundStateMeasure E) := by
    have h1 := integral_sub_const_sq (groundStateMeasure E) f cπ
      (f.integrable (groundStateMeasure E)) ((f.pow 2).integrable (groundStateMeasure E))
    have h2 := integral_sub_const_sq (groundStateMeasure E) f cμ
      (f.integrable (groundStateMeasure E)) ((f.pow 2).integrable (groundStateMeasure E))
    have hdiff : ∫ U, (f U - cμ) ^ 2 ∂(groundStateMeasure E) -
        ∫ U, (f U - cπ) ^ 2 ∂(groundStateMeasure E) = (cμ - cπ) ^ 2 := by
      rw [h1, h2]; ring
    nlinarith [sq_nonneg (cμ - cπ)]
  -- Step 2: Density upper bound `(E.ψ0 U)^2 ≤ exp(24 |β| L^3)` via `psi0_sq_density_sandwich`
  let g : BoundedMeasurableObs Cfg := (f - cμ • (1 : BoundedMeasurableObs Cfg)).pow 2
  have hg_eq : ∀ U, (f U - cμ) ^ 2 = g U := fun U => by
    change (f U - cμ) ^ 2 = (f U - cμ * 1) ^ 2; ring
  have hgs : ∫ U, (f U - cμ) ^ 2 ∂(groundStateMeasure E) =
      ∫ U, (E.ψ0 U) ^ 2 * (f U - cμ) ^ 2 ∂μL := by
    simp_rw [hg_eq]
    exact integral_groundStateMeasure E g
  have hdens : ∫ U, (E.ψ0 U) ^ 2 * (f U - cμ) ^ 2 ∂μL ≤
      Real.exp (24 * |β| * (L : ℝ) ^ 3) * (∫ U, (f U - cμ) ^ 2 ∂μL) := by
    simp_rw [hg_eq]
    rw [← integral_const_mul]
    have hL_int : Integrable (fun U => (E.ψ0 U) ^ 2 * g U) μL :=
      ((E.ψ0.pow 2) * g).integrable μL
    refine integral_mono hL_int ((g.integrable μL).const_mul _) fun U => ?_
    have hg_nn : 0 ≤ g U := by rw [← hg_eq U]; exact sq_nonneg _
    exact mul_le_mul_of_nonneg_right (psi0_sq_density_sandwich E U).2 hg_nn
  linarith

/-- One-step Dirichlet form is bounded above by the ground-state variance:
    `‖f‖₂² - ‖P f‖₂² ≤ Var_π(f)` for every `f : BoundedMeasurableObs Cfg`. -/
theorem oneStep_dirichlet_le_groundState_var (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) :
    l2NormSq (groundStateMeasure E) f - l2NormSq (groundStateMeasure E) (doobMarkovOp E f) ≤
      ∫ U, (f U - ∫ V, f V ∂(groundStateMeasure E)) ^ 2 ∂(groundStateMeasure E) := by
  set c := ∫ V, f V ∂(groundStateMeasure E)
  let g : BoundedMeasurableObs Cfg := f - c • (1 : BoundedMeasurableObs Cfg)
  have hPg : doobMarkovOp E g = doobMarkovOp E f - c • (1 : BoundedMeasurableObs Cfg) := by
    change doobMarkovOp E (f - c • 1) = _
    rw [map_sub, map_smul, doobMarkovOp_one]
  have hnorm_g : l2NormSq (groundStateMeasure E) g =
      l2NormSq (groundStateMeasure E) f - c ^ 2 := by
    change ∫ U, (f U - c * 1) ^ 2 ∂(groundStateMeasure E) = _
    simp_rw [mul_one]
    rw [integral_sub_const_sq (groundStateMeasure E) f c
      (f.integrable (groundStateMeasure E)) ((f.pow 2).integrable (groundStateMeasure E))]
    change l2NormSq (groundStateMeasure E) f - 2 * c * c + c ^ 2 = _
    ring
  have hnorm_Pg : l2NormSq (groundStateMeasure E) (doobMarkovOp E g) =
      l2NormSq (groundStateMeasure E) (doobMarkovOp E f) - c ^ 2 := by
    rw [hPg]
    change ∫ U, (doobMarkovOp E f U - c * 1) ^ 2 ∂(groundStateMeasure E) = _
    simp_rw [mul_one]
    rw [integral_sub_const_sq (groundStateMeasure E) (doobMarkovOp E f) c
      ((doobMarkovOp E f).integrable (groundStateMeasure E))
      (((doobMarkovOp E f).pow 2).integrable (groundStateMeasure E)),
      integral_doobMarkovOp E f]
    change l2NormSq (groundStateMeasure E) (doobMarkovOp E f) - 2 * c * c + c ^ 2 = _
    ring
  have hvar_eq : ∫ U, (f U - c) ^ 2 ∂(groundStateMeasure E) = l2NormSq (groundStateMeasure E) g := by
    change _ = ∫ U, (f U - c * 1) ^ 2 ∂(groundStateMeasure E)
    simp_rw [mul_one]
  have hPg_nn : 0 ≤ l2NormSq (groundStateMeasure E) (doobMarkovOp E g) :=
    l2NormSq_nonneg (groundStateMeasure E) (doobMarkovOp E g)
  linarith

/-- **UNCONDITIONAL HEADLINE THEOREM 1 — Finite-Scale Wilson Lower Comparator vs. Variance (`c_tot = 48`):**
    for every `B ≥ 4`, `m ≥ 1`, `L = 2 * m * B`, `β : ℝ`, `E : PrincipalEigenpair (spatialTorus3D L) β`,
    and every `f : BoundedMeasurableObs Cfg`,
    `(Real.exp (-48 * |β| * L^3) / 8) * Var_π(f) ≤ avgExteriorCondVar E B m f`. -/
theorem avgExteriorCondVar_ge_finiteScale_var (hB : 4 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (f : BoundedMeasurableObs Cfg) :
    (Real.exp (-48 * |β| * (L : ℝ) ^ 3) / 8) *
        (∫ U, (f U - ∫ V, f V ∂(groundStateMeasure E)) ^ 2 ∂(groundStateMeasure E)) ≤
      avgExteriorCondVar E B m f := by
  have h1 := groundState_var_le_exp_mul_haarVar E f
  have h2 := avgExteriorCondVar_ge_finiteScale_haarVar hB hm hL E f
  have hexp : Real.exp (-48 * |β| * (L : ℝ) ^ 3) * Real.exp (24 * |β| * (L : ℝ) ^ 3) =
      Real.exp (-24 * |β| * (L : ℝ) ^ 3) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (Real.exp (-48 * |β| * (L : ℝ) ^ 3) / 8) *
          (∫ U, (f U - ∫ V, f V ∂(groundStateMeasure E)) ^ 2 ∂(groundStateMeasure E))
      ≤ (Real.exp (-48 * |β| * (L : ℝ) ^ 3) / 8) *
          (Real.exp (24 * |β| * (L : ℝ) ^ 3) * (∫ U, (f U - ∫ V, f V ∂μL) ^ 2 ∂μL)) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg (Real.exp_pos _).le (by norm_num))
    _ = ((Real.exp (-48 * |β| * (L : ℝ) ^ 3) * Real.exp (24 * |β| * (L : ℝ) ^ 3)) / 8) *
          (∫ U, (f U - ∫ V, f V ∂μL) ^ 2 ∂μL) := by ring
    _ = (Real.exp (-24 * |β| * (L : ℝ) ^ 3) / 8) * (∫ U, (f U - ∫ V, f V ∂μL) ^ 2 ∂μL) := by
        rw [hexp]
    _ ≤ avgExteriorCondVar E B m f := h2

/-- **UNCONDITIONAL HEADLINE THEOREM 2 — Finite-Scale Wilson Lower Comparator vs. Dirichlet Form (`c_tot = 48`):**
    for every `B ≥ 4`, `m ≥ 1`, `L = 2 * m * B`, `β : ℝ`, `E : PrincipalEigenpair (spatialTorus3D L) β`,
    and every `f : BoundedMeasurableObs Cfg`,
    `(Real.exp (-48 * |β| * L^3) / 8) * (‖f‖₂² - ‖P f‖₂²) ≤ avgExteriorCondVar E B m f`. -/
theorem avgExteriorCondVar_ge_finiteScale_dirichlet (hB : 4 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (f : BoundedMeasurableObs Cfg) :
    (Real.exp (-48 * |β| * (L : ℝ) ^ 3) / 8) *
        (l2NormSq (groundStateMeasure E) f - l2NormSq (groundStateMeasure E) (doobMarkovOp E f)) ≤
      avgExteriorCondVar E B m f := by
  calc (Real.exp (-48 * |β| * (L : ℝ) ^ 3) / 8) *
          (l2NormSq (groundStateMeasure E) f - l2NormSq (groundStateMeasure E) (doobMarkovOp E f))
      ≤ (Real.exp (-48 * |β| * (L : ℝ) ^ 3) / 8) *
          (∫ U, (f U - ∫ V, f V ∂(groundStateMeasure E)) ^ 2 ∂(groundStateMeasure E)) :=
        mul_le_mul_of_nonneg_left (oneStep_dirichlet_le_groundState_var E f)
          (div_nonneg (Real.exp_pos _).le (by norm_num))
    _ ≤ avgExteriorCondVar E B m f :=
        avgExteriorCondVar_ge_finiteScale_var hB hm hL E f

/-- **Finite-Scale Relative Bad-Exterior Endpoint (`c_tot = 48`):**
    wiring `avgExteriorCondVar_ge_finiteScale_dirichlet` directly into
    `avgBadExteriorCondVar_le_rel_of_predResidual_and_lowerComparator`.
    Note the explicit `8 * exp(48 |β| L^3)` volume-exponential loss versus a cutoff-uniform
    lower comparator constant. -/
theorem avgBadExteriorCondVar_le_rel_finiteScale (hB : 4 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Good : ShiftClass → Set (ThreeSliceConfig (spatialTorus3D L)))
    (hGood : ∀ s, MeasurableSet[exteriorSigma L B m s] (Good s))
    {η_res : ℝ} (hη : 0 ≤ η_res)
    {f : BoundedMeasurableObs Cfg}
    (hRes : (1 / 8 : ℝ) * ∑ s : ShiftClass,
        ∫ p in (Good s)ᶜ, (f (Y0 p) - doobMarkovOp E f p.1.1) ^ 2 ∂(threeSliceLaw E) ≤
      η_res * (l2NormSq (groundStateMeasure E) f -
        l2NormSq (groundStateMeasure E) (doobMarkovOp E f))) :
    avgBadExteriorCondVar E B m Good f ≤
      (8 * Real.exp (48 * |β| * (L : ℝ) ^ 3) * η_res) * avgExteriorCondVar E B m f := by
  have hc_pos : 0 < Real.exp (-48 * |β| * (L : ℝ) ^ 3) / 8 :=
    div_pos (Real.exp_pos _) (by norm_num)
  have hrel := avgBadExteriorCondVar_le_rel_of_predResidual_and_lowerComparator
    E B m Good hGood hη hc_pos hRes
    (avgExteriorCondVar_ge_finiteScale_dirichlet hB hm hL E f)
  have hcoef : η_res / (Real.exp (-48 * |β| * (L : ℝ) ^ 3) / 8) =
      8 * Real.exp (48 * |β| * (L : ℝ) ^ 3) * η_res := by
    have hneg : Real.exp (-48 * |β| * (L : ℝ) ^ 3) = (Real.exp (48 * |β| * (L : ℝ) ^ 3))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hneg]
    field_simp [(Real.exp_pos _).ne']
  rwa [hcoef] at hrel

/-- **Cover Necessity (`seq 3798`):**
    If a conditioning σ-algebra `m₁ ≤ m₀` reveals all middle-slice edges (i.e. `Y0` is
    `m₁`-measurable, corresponding to an empty active resampling set), then the conditional
    variance of `f(Y₀)` vanishes identically (`= 0`) for EVERY `f : BoundedMeasurableObs Cfg`.
    This confirms that `torusOverlappingBlock_cover_all_edges` is structurally essential for any
    positive lower comparator. -/
theorem condVar_exterior_eq_zero_of_all_edges_revealed
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    {m₁ : MeasurableSpace (ThreeSliceConfig (spatialTorus3D L))}
    (hm₁ : m₁ ≤ Prod.instMeasurableSpace)
    (hY0_meas : Measurable[m₁] (Y0 (S := spatialTorus3D L)))
    (f : BoundedMeasurableObs Cfg) :
    ∫ p, Var[(fun p => f (Y0 p)); threeSliceLaw E | m₁] p ∂(threeSliceLaw E) = 0 := by
  have hsm : StronglyMeasurable[m₁] (fun p : ThreeSliceConfig (spatialTorus3D L) => f (Y0 p)) :=
    (f.measurable'.comp hY0_meas).stronglyMeasurable
  have hce : (threeSliceLaw E)[fun p => f (Y0 p) | m₁] = fun p => f (Y0 p) :=
    condExp_of_stronglyMeasurable (μ := threeSliceLaw E) hm₁ hsm
      ((memLp_obs_Y0 E f).integrable one_le_two)
  unfold condVar
  rw [integral_condExp hm₁, hce]
  simp

end FiniteScaleWilsonLowerComparator

-- ============================================================================
-- Section 3: Centered Low-Energy Sector (`seq 3802`) & Uncentered Constant-Shift
--            Obstruction
-- ============================================================================

section CenteredLowEnergyAndConstantShiftObstruction

variable {L B m : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)

/-- Centered low-energy Dirichlet sector: enforces `∫ f dπ = 0` alongside
    `IsLowEnergyDirichlet E γ f`. -/
def IsCenteredLowEnergyDirichlet (E : PrincipalEigenpair (spatialTorus3D L) β) (γ : ℝ)
    (f : BoundedMeasurableObs Cfg) : Prop :=
  (∫ U, f U ∂(groundStateMeasure E) = 0) ∧ IsLowEnergyDirichlet E γ f

/-- Conditional variance is invariant under adding a constant `C` to the observable. -/
private lemma condVar_add_const_ae {Ω : Type*} {m₁ m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    [IsProbabilityMeasure μ] (hm : m₁ ≤ m₀) {X : Ω → ℝ} (hX : MemLp X 2 μ) (C : ℝ) :
    Var[fun ω => X ω + C; μ | m₁] =ᵐ[μ] Var[X; μ | m₁] := by
  unfold condVar
  have hce_add : μ[fun ω => X ω + C | m₁] =ᵐ[μ] fun ω => μ[X | m₁] ω + C := by
    have hfun : (fun ω => X ω + C) = X + (fun _ : Ω => C) := rfl
    have h1 := condExp_add (hX.integrable one_le_two) (integrable_const C) m₁
    have h2 : μ[fun _ : Ω => C | m₁] = fun _ => C := condExp_const hm C
    rw [hfun]
    filter_upwards [h1] with ω hω
    simpa [Pi.add_apply, h2] using hω
  refine condExp_congr_ae ?_
  filter_upwards [hce_add] with ω hω
  simp only [Pi.pow_apply, Pi.sub_apply]
  rw [hω]
  ring

private lemma avgExteriorCondVar_add_const (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B m : ℕ) (f : BoundedMeasurableObs Cfg) (C : ℝ) :
    avgExteriorCondVar E B m (f + C • (1 : BoundedMeasurableObs Cfg)) =
      avgExteriorCondVar E B m f := by
  unfold avgExteriorCondVar
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  have hae := condVar_add_const_ae (exteriorSigma_le L B m s) (memLp_obs_Y0 E f) C
  have hfun : (fun p : ThreeSliceConfig (spatialTorus3D L) =>
      (f + C • (1 : BoundedMeasurableObs Cfg)) (Y0 p)) = fun p => f (Y0 p) + C := by
    funext p; change f (Y0 p) + C * 1 = f (Y0 p) + C; ring
  rw [hfun]
  exact integral_congr_ae hae

private lemma avgBadExteriorCondVar_add_const (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B m : ℕ) (Good : ShiftClass → Set (ThreeSliceConfig (spatialTorus3D L)))
    (f : BoundedMeasurableObs Cfg) (C : ℝ) :
    avgBadExteriorCondVar E B m Good (f + C • (1 : BoundedMeasurableObs Cfg)) =
      avgBadExteriorCondVar E B m Good f := by
  unfold avgBadExteriorCondVar
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  have hae := condVar_add_const_ae (exteriorSigma_le L B m s) (memLp_obs_Y0 E f) C
  have hfun : (fun p : ThreeSliceConfig (spatialTorus3D L) =>
      (f + C • (1 : BoundedMeasurableObs Cfg)) (Y0 p)) = fun p => f (Y0 p) + C := by
    funext p; change f (Y0 p) + C * 1 = f (Y0 p) + C; ring
  rw [hfun]
  exact integral_congr_ae (ae_restrict_of_ae hae)

/-- **Uncentered Low-Energy Constant-Shift Obstruction (`seq 3802`):**
    For EVERY `B ≥ 4`, `m ≥ 1`, `L = 2 * m * B`, `β : ℝ`, `ε < 2`, `γ > 0`, and EVERY
    `E : PrincipalEigenpair (spatialTorus3D L) β`, shifting `obstructionCenteredObs hB hm hL ε E`
    by a sufficiently large constant `C` produces `f_C` satisfying:
    - `IsLowEnergyDirichlet E γ f_C` (uncentered!),
    - `avgBadExteriorCondVar E B m (wilsonGoodExterior L B m ε) f_C = avgExteriorCondVar E B m f_C`,
    - `0 < avgExteriorCondVar E B m f_C`.
    This proves rigorously why centering (`∫ f dπ = 0`, i.e. `IsCenteredLowEnergyDirichlet`) is
    mandatory in every relative low-energy claim. -/
theorem uncentered_isLowEnergyDirichlet_admits_bad_obstruction
    (hB : 4 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B) {ε γ : ℝ} (hε : ε < 2) (hγ : 0 < γ)
    (E : PrincipalEigenpair (spatialTorus3D L) β) :
    ∃ f : BoundedMeasurableObs Cfg,
      IsLowEnergyDirichlet E γ f ∧
      avgBadExteriorCondVar E B m (wilsonGoodExterior L B m ε) f =
        avgExteriorCondVar E B m f ∧
      0 < avgExteriorCondVar E B m f := by
  let f₀ := obstructionCenteredObs hB hm hL ε E
  obtain ⟨hmem, _, hbad_eq, hpos⟩ := wilson_bad_exterior_obstruction_on_centreSector hB hm hL hε E
  -- Extract `∫ f₀ dπ = 0` from `E.ψ0 * f₀ ∈ centreSector E`
  have hmean0 : ∫ U, f₀ U ∂(groundStateMeasure E) = 0 := by
    have horth : l2Inner (sliceHaar (spatialTorus3D L)) E.ψ0 (E.ψ0 * f₀) = 0 := hmem.2.2
    rw [integral_groundStateMeasure E f₀]
    have hrew : (fun U => E.ψ0 U * (E.ψ0 * f₀) U) = fun U => (E.ψ0 U) ^ 2 * f₀ U := by
      funext U; change E.ψ0 U * (E.ψ0 U * f₀ U) = _; ring
    unfold l2Inner at horth
    rw [hrew] at horth
    exact horth
  -- Pick `C = max 1 (l2NormSq π f₀ / γ)` so `C^2 ≥ l2NormSq π f₀ / γ`
  set N0 := l2NormSq (groundStateMeasure E) f₀
  set C : ℝ := max 1 (N0 / γ)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC2 : N0 / γ ≤ C := le_max_right _ _
  have hC_sq : N0 / γ ≤ C ^ 2 := by nlinarith
  let fC : BoundedMeasurableObs Cfg := f₀ + C • (1 : BoundedMeasurableObs Cfg)
  refine ⟨fC, ?_, ?_, ?_⟩
  · -- `IsLowEnergyDirichlet E γ fC`
    unfold IsLowEnergyDirichlet
    have hPfC : doobMarkovOp E fC = doobMarkovOp E f₀ + C • (1 : BoundedMeasurableObs Cfg) := by
      change doobMarkovOp E (f₀ + C • 1) = _
      rw [map_add, map_smul, doobMarkovOp_one]
    have hnorm_fC : l2NormSq (groundStateMeasure E) fC = N0 + C ^ 2 := by
      change ∫ U, (f₀ U + C * 1) ^ 2 ∂(groundStateMeasure E) = _
      have hrew : (fun U => (f₀ U + C * 1) ^ 2) = fun U => (f₀ U - (-C)) ^ 2 := by
        funext U; ring
      rw [hrew, integral_sub_const_sq (groundStateMeasure E) f₀ (-C)
        (f₀.integrable (groundStateMeasure E)) ((f₀.pow 2).integrable (groundStateMeasure E)),
        hmean0]
      change N0 - 2 * (-C) * 0 + (-C) ^ 2 = N0 + C ^ 2
      ring
    have hnorm_PfC : l2NormSq (groundStateMeasure E) (doobMarkovOp E fC) =
        l2NormSq (groundStateMeasure E) (doobMarkovOp E f₀) + C ^ 2 := by
      rw [hPfC]
      change ∫ U, (doobMarkovOp E f₀ U + C * 1) ^ 2 ∂(groundStateMeasure E) = _
      have hrew : (fun U => (doobMarkovOp E f₀ U + C * 1) ^ 2) =
          fun U => (doobMarkovOp E f₀ U - (-C)) ^ 2 := by
        funext U; ring
      rw [hrew, integral_sub_const_sq (groundStateMeasure E) (doobMarkovOp E f₀) (-C)
        ((doobMarkovOp E f₀).integrable (groundStateMeasure E))
        (((doobMarkovOp E f₀).pow 2).integrable (groundStateMeasure E)),
        integral_doobMarkovOp E f₀, hmean0]
      change l2NormSq (groundStateMeasure E) (doobMarkovOp E f₀) - 2 * (-C) * 0 + (-C) ^ 2 = _
      ring
    rw [hnorm_fC, hnorm_PfC]
    have hP0_nn : 0 ≤ l2NormSq (groundStateMeasure E) (doobMarkovOp E f₀) :=
      l2NormSq_nonneg (groundStateMeasure E) (doobMarkovOp E f₀)
    have hN0_nn : 0 ≤ N0 := l2NormSq_nonneg (groundStateMeasure E) f₀
    have hγC : N0 ≤ γ * C ^ 2 := by linarith [(div_le_iff₀ hγ).mp hC_sq]
    nlinarith
  · rw [avgBadExteriorCondVar_add_const, avgExteriorCondVar_add_const]
    exact hbad_eq
  · rw [avgExteriorCondVar_add_const]
    exact hpos

end CenteredLowEnergyAndConstantShiftObstruction

-- ============================================================================
-- Section 4: Exact Detailed-Balance Identity for Two-Step Escape & Occupancy
--            (`seq 3798`)
-- ============================================================================

section DetailedBalanceEscapeOccupancy

variable {L B m : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)

/-- **Exact Two-Step Detailed-Balance Identity on `groundStateMeasure E`:**
    for any measurable `G : Set Cfg`,
    `∫ U in Gᶜ, twoStepEscapeProb E G hG U ∂π = ∫ V in G, twoStepHitProb E G hG V ∂π`.
    Here `twoStepHitProb E G hG V = P²(1_{Gᶜ})(V)` is the exact 2-step bad-set occupancy
    probability starting from `V`. -/
theorem twoStep_detailed_balance_eq (E : PrincipalEigenpair (spatialTorus3D L) β)
    (G : Set Cfg) (hG : MeasurableSet G) :
    ∫ U in Gᶜ, twoStepEscapeProb E G hG U ∂(groundStateMeasure E) =
      ∫ V in G, twoStepHitProb E G hG V ∂(groundStateMeasure E) := by
  have hL := twoStepJointExpect_indicator_left_right E Gᶜ G hG.compl hG (1 : BoundedMeasurableObs Cfg)
  have hR := twoStepJointExpect_indicator_right_left E Gᶜ G hG.compl hG (1 : BoundedMeasurableObs Cfg)
  have h1fn : ((1 : BoundedMeasurableObs Cfg) : Cfg → ℝ) = fun _ => (1 : ℝ) := rfl
  rw [h1fn] at hL hR
  have heq := hL.symm.trans hR
  simpa [twoStepEscapeProb, twoStepHitProb] using heq

/-- **Two-Step Detailed-Balance Escape/Occupancy Inequality (`seq 3798`):**
    if `∀ U ∈ Gᶜ, p_min ≤ twoStepEscapeProb E G hG U` and
    `∀ V ∈ G, twoStepHitProb E G hG V ≤ q_max`, then
    `p_min * (groundStateMeasure E).real Gᶜ ≤ q_max * (groundStateMeasure E).real G`. -/
theorem twoStep_detailed_balance_escape_hit (E : PrincipalEigenpair (spatialTorus3D L) β)
    (G : Set Cfg) (hG : MeasurableSet G) {p_min q_max : ℝ}
    (hp : ∀ U ∈ Gᶜ, p_min ≤ twoStepEscapeProb E G hG U)
    (hq : ∀ V ∈ G, twoStepHitProb E G hG V ≤ q_max) :
    p_min * (groundStateMeasure E).real Gᶜ ≤ q_max * (groundStateMeasure E).real G := by
  have hlo : p_min * (groundStateMeasure E).real Gᶜ ≤
      ∫ U in Gᶜ, twoStepEscapeProb E G hG U ∂(groundStateMeasure E) := by
    have hint : IntegrableOn (twoStepEscapeProb E G hG) Gᶜ (groundStateMeasure E) :=
      (((doobMarkovOp E)^[2] (indObs G hG)).integrable (groundStateMeasure E)).integrableOn
    calc p_min * (groundStateMeasure E).real Gᶜ
        = ∫ _U in Gᶜ, p_min ∂(groundStateMeasure E) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ U in Gᶜ, twoStepEscapeProb E G hG U ∂(groundStateMeasure E) :=
          setIntegral_mono_on (integrable_const p_min).integrableOn hint hG.compl hp
  have hhi : ∫ V in G, twoStepHitProb E G hG V ∂(groundStateMeasure E) ≤
      q_max * (groundStateMeasure E).real G := by
    have hint : IntegrableOn (twoStepHitProb E G hG) G (groundStateMeasure E) :=
      (((doobMarkovOp E)^[2] (indObs Gᶜ hG.compl)).integrable (groundStateMeasure E)).integrableOn
    calc ∫ V in G, twoStepHitProb E G hG V ∂(groundStateMeasure E)
        ≤ ∫ _V in G, q_max ∂(groundStateMeasure E) :=
          setIntegral_mono_on hint (integrable_const q_max).integrableOn hG hq
      _ = q_max * (groundStateMeasure E).real G := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [twoStep_detailed_balance_eq E G hG] at hlo
  exact hlo.trans hhi

/-- Specialization of `twoStep_detailed_balance_escape_hit` to the actual Wilson exterior event
    `wilsonGoodSlice L B m ε s` / `wilsonBadSlice L B m ε s`. -/
theorem twoStep_detailed_balance_wilson (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B m : ℕ) (ε : ℝ) (s : ShiftClass) {p_min q_max : ℝ}
    (hp : ∀ U ∈ wilsonBadSlice L B m ε s,
      p_min ≤ twoStepEscapeProb E (wilsonGoodSlice L B m ε s)
        (measurableSet_wilsonGoodSlice L B m ε s) U)
    (hq : ∀ V ∈ wilsonGoodSlice L B m ε s,
      twoStepHitProb E (wilsonGoodSlice L B m ε s)
        (measurableSet_wilsonGoodSlice L B m ε s) V ≤ q_max) :
    p_min * (groundStateMeasure E).real (wilsonBadSlice L B m ε s) ≤
      q_max * (groundStateMeasure E).real (wilsonGoodSlice L B m ε s) :=
  twoStep_detailed_balance_escape_hit E (wilsonGoodSlice L B m ε s)
    (measurableSet_wilsonGoodSlice L B m ε s) hp hq

end DetailedBalanceEscapeOccupancy

end

end MathIR.YM.SU2WilsonExteriorLowerComparator

#print axioms MathIR.YM.SU2WilsonExteriorLowerComparator.measurePreserving_swapOn
#print axioms MathIR.YM.SU2WilsonExteriorLowerComparator.partialHaarExp_comp
#print axioms MathIR.YM.SU2WilsonExteriorLowerComparator.partialHaarExp_sq_le
#print axioms MathIR.YM.SU2WilsonExteriorLowerComparator.haar_orthogonality
#print axioms MathIR.YM.SU2WilsonExteriorLowerComparator.haar_condVar_eq_partialHaarExp_diff_sq
#print axioms MathIR.YM.SU2WilsonExteriorLowerComparator.haar_partialExp_diff_sq_le
#print axioms MathIR.YM.SU2WilsonExteriorLowerComparator.product_haar_eight_shift_anova_lb
#print axioms MathIR.YM.SU2WilsonExteriorLowerComparator.integral_threeSliceLaw_ge_exp_mul_prod_haar
#print axioms MathIR.YM.SU2WilsonExteriorLowerComparator.avgExteriorCondVar_ge_finiteScale_haarVar
#print axioms MathIR.YM.SU2WilsonExteriorLowerComparator.avgExteriorCondVar_ge_finiteScale_var
#print axioms MathIR.YM.SU2WilsonExteriorLowerComparator.avgExteriorCondVar_ge_finiteScale_dirichlet
#print axioms MathIR.YM.SU2WilsonExteriorLowerComparator.avgBadExteriorCondVar_le_rel_finiteScale
#print axioms MathIR.YM.SU2WilsonExteriorLowerComparator.condVar_exterior_eq_zero_of_all_edges_revealed
#print axioms MathIR.YM.SU2WilsonExteriorLowerComparator.uncentered_isLowEnergyDirichlet_admits_bad_obstruction
#print axioms MathIR.YM.SU2WilsonExteriorLowerComparator.twoStep_detailed_balance_eq
#print axioms MathIR.YM.SU2WilsonExteriorLowerComparator.twoStep_detailed_balance_escape_hit
#print axioms MathIR.YM.SU2WilsonExteriorLowerComparator.twoStep_detailed_balance_wilson
