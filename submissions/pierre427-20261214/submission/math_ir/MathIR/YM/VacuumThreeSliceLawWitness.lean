/-
  MathIR/YM/VacuumThreeSliceLawWitness.lean
  -----------------------------------------
  Concrete three-slice vacuum law (dispatch seq 3340; owner claude-mlx2-main-ym)
  (`leanprover/lean4:v4.32.0`, Mathlib).

  Builds the stationary three-slice path law of the canonical Doob chain as an actual
  probability measure, `π ⊗ₘ P ⊗ₘ P` on `(SpatialConfig S × SpatialConfig S) × SpatialConfig S`,
  from the canonical `PrincipalEigenpair` objects, and proves that it satisfies the premise
  `VacuumThreeSliceLaw` of `ResamplingTransferComparator`.  This discharges that premise:
  the integrated conditional-variance comparators (constant 2, and constant 3/2 for `β ≥ 0`) hold on the canonical vacuum law
  with no hypothesis other than the eigenpair.

  Results (all KERNEL-CHECKED):
  * `doobKernelK E`: the Doob transition as a Mathlib `Kernel`
    (`Kernel.withDensity (Kernel.const _ π) (doobKernel E)`), with
    `integral_doobKernelK : ∫ y, f y ∂(doobKernelK E x) = doobMarkovOp E f x`.
  * `threeSliceLaw E := (π ⊗ₘ P) ⊗ₘ (P ∘ snd)`, a probability measure
    (`isProbabilityMeasure_threeSliceLaw`).
  * `integral_threeSliceLaw_chain`: for bounded measurable `F, G, H`,
    `∫ F(Yₘ) G(Y₀) H(Y₁) = ∫ F · P(G · P H) dπ`.
  * `vacuumThreeSliceLaw_threeSliceLaw : VacuumThreeSliceLaw E (threeSliceLaw E) Yₘ Y₀ Y₁`
    with the coordinate projections.
  * Unconditional comparators on this law:
    `threeSliceLaw_condVar_le_two_dirichlet`,
    `threeSliceLaw_condVar_le_three_halves_dirichlet` (`β ≥ 0`), and the full-slice form
    `threeSliceLaw_fullSlice_le_three_halves_dirichlet`.

  classification: derived_lemma (construction of an assumed object).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Existence of a `PrincipalEigenpair` is an input (supplied elsewhere by
    `canonicalPrincipalEigenpair`).
  - No identification of this law with a limit of finite-period (thermal) Wilson measures or
    with a longer path; only three consecutive slices.
  - No lower bound on any resampling form (no `κ` estimate).
  - The colour σ-fields `G_S` are not constructed here; the comparators hold for any σ-field
    containing the neighbour slices.
-/
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import MathIR.YM.FullSliceHeatBathComparator

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.ResamplingTransferComparator
open MathIR.YM.FullSliceHeatBathComparator
open scoped NNReal ENNReal

namespace MathIR.YM.VacuumThreeSliceLawWitness

noncomputable section

variable {S : SpatialSlice} {β : ℝ}

/-! ### The Doob transition as a Mathlib kernel -/

/-- Nonnegative Doob density `(U, V) ↦ doobKernel E U V`. -/
def doobDensity (E : PrincipalEigenpair S β) (U V : SpatialConfig S) : ℝ≥0 :=
  Real.toNNReal (doobKernel E U V)

lemma measurable_doobDensity (E : PrincipalEigenpair S β) :
    Measurable (Function.uncurry (doobDensity E)) :=
  measurable_real_toNNReal.comp (doobKernelBM E).measurable'

lemma doobDensity_coe (E : PrincipalEigenpair S β) (U V : SpatialConfig S) :
    ((doobDensity E U V : ℝ≥0) : ℝ) = doobKernel E U V :=
  Real.coe_toNNReal _ (doobKernel_pos E U V).le

/-- The Doob transition kernel `P(U, dV) = doobKernel E U V π(dV)`. -/
def doobKernelK (E : PrincipalEigenpair S β) : Kernel (SpatialConfig S) (SpatialConfig S) :=
  Kernel.withDensity (Kernel.const _ (groundStateMeasure E))
    (fun U V => ((doobDensity E U V : ℝ≥0) : ℝ≥0∞))

instance (E : PrincipalEigenpair S β) : IsSFiniteKernel (doobKernelK E) := by
  unfold doobKernelK; infer_instance

lemma doobKernelK_apply (E : PrincipalEigenpair S β) (U : SpatialConfig S) :
    doobKernelK E U =
      (groundStateMeasure E).withDensity (fun V => ((doobDensity E U V : ℝ≥0) : ℝ≥0∞)) := by
  have hm : Measurable (Function.uncurry fun (U V : SpatialConfig S) =>
      ((doobDensity E U V : ℝ≥0) : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp (measurable_doobDensity E)
  unfold doobKernelK
  rw [Kernel.withDensity_apply _ hm, Kernel.const_apply]

theorem integral_doobKernelK (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (U : SpatialConfig S) :
    ∫ V, f V ∂(doobKernelK E U) = doobMarkovOp E f U := by
  have hmeas : Measurable (fun V => doobDensity E U V) :=
    measurable_real_toNNReal.comp (doobKernelBM E).measurable'.of_uncurry_left
  rw [doobKernelK_apply, integral_withDensity_eq_integral_smul hmeas, doobMarkovOp_eq_kernelOp]
  change _ = ∫ V, doobKernel E U V * f V ∂(groundStateMeasure E)
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  show doobDensity E U V • f V = doobKernel E U V * f V
  rw [NNReal.smul_def, doobDensity_coe, smul_eq_mul]

lemma doobKernel_le (E : PrincipalEigenpair S β) : ∃ M : ℝ≥0, ∀ U V, doobDensity E U V ≤ M := by
  obtain ⟨M, hM⟩ := (doobKernelBM E).bounded'
  refine ⟨Real.toNNReal M, fun U V => ?_⟩
  unfold doobDensity
  exact Real.toNNReal_le_toNNReal ((le_abs_self _).trans (hM U V))

instance (E : PrincipalEigenpair S β) : IsFiniteKernel (doobKernelK E) := by
  obtain ⟨M, hM⟩ := doobKernel_le E
  unfold doobKernelK
  exact Kernel.isFiniteKernel_withDensity_of_bounded _ (B := (M : ℝ≥0∞)) ENNReal.coe_ne_top
    (fun U V => by exact_mod_cast hM U V)

/-! ### The three-slice law -/

/-- The Doob transition from the second coordinate of a pair. -/
def doobKernelSnd (E : PrincipalEigenpair S β) :
    Kernel (SpatialConfig S × SpatialConfig S) (SpatialConfig S) :=
  (doobKernelK E).comap Prod.snd measurable_snd

instance (E : PrincipalEigenpair S β) : IsFiniteKernel (doobKernelSnd E) := by
  unfold doobKernelSnd; infer_instance

lemma doobKernelSnd_apply (E : PrincipalEigenpair S β) (q : SpatialConfig S × SpatialConfig S) :
    doobKernelSnd E q = doobKernelK E q.2 := rfl

/-- Three consecutive vacuum slices `((Yₘ, Y₀), Y₁)`: `π ⊗ₘ P ⊗ₘ (P ∘ snd)`. -/
def threeSliceLaw (E : PrincipalEigenpair S β) :
    Measure ((SpatialConfig S × SpatialConfig S) × SpatialConfig S) :=
  ((groundStateMeasure E) ⊗ₘ (doobKernelK E)) ⊗ₘ (doobKernelSnd E)

instance (E : PrincipalEigenpair S β) : IsFiniteMeasure (threeSliceLaw E) := by
  unfold threeSliceLaw; infer_instance

/-- Bounded measurable integrands are integrable for the three-slice law. -/
lemma integrable_threeSlice_obs (E : PrincipalEigenpair S β)
    (F G H : BoundedMeasurableObs (SpatialConfig S)) :
    Integrable (fun p : (SpatialConfig S × SpatialConfig S) × SpatialConfig S =>
      F p.1.1 * G p.1.2 * H p.2) (threeSliceLaw E) := by
  obtain ⟨MF, hF⟩ := F.bounded'
  obtain ⟨MG, hG⟩ := G.bounded'
  obtain ⟨MH, hH⟩ := H.bounded'
  refine Integrable.of_bound
    (((F.measurable'.comp (measurable_fst.comp measurable_fst)).mul
      (G.measurable'.comp (measurable_snd.comp measurable_fst))).mul
        (H.measurable'.comp measurable_snd)).aestronglyMeasurable (MF * MG * MH)
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 := hF p.1.1
  have h2 := hG p.1.2
  have h3 := hH p.2
  have h1' : 0 ≤ |F p.1.1| := abs_nonneg _
  have h2' : 0 ≤ |G p.1.2| := abs_nonneg _
  exact mul_le_mul (mul_le_mul h1 h2 h2' (h1'.trans h1)) h3 (abs_nonneg _)
    (mul_nonneg (h1'.trans h1) (h2'.trans h2))

lemma integrable_pair_obs (E : PrincipalEigenpair S β)
    (F G : BoundedMeasurableObs (SpatialConfig S)) :
    Integrable (fun q : SpatialConfig S × SpatialConfig S => F q.1 * G q.2)
      ((groundStateMeasure E) ⊗ₘ (doobKernelK E)) := by
  obtain ⟨MF, hF⟩ := F.bounded'
  obtain ⟨MG, hG⟩ := G.bounded'
  refine Integrable.of_bound
    ((F.measurable'.comp measurable_fst).mul (G.measurable'.comp measurable_snd)).aestronglyMeasurable
    (MF * MG) (Filter.Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hF q.1) (hG q.2) (abs_nonneg _) ((abs_nonneg _).trans (hF q.1))

/-- **Chain formula.**  `∫ F(Yₘ) G(Y₀) H(Y₁) d(threeSliceLaw) = ∫ F · P(G · P H) dπ`. -/
theorem integral_threeSliceLaw_chain (E : PrincipalEigenpair S β)
    (F G H : BoundedMeasurableObs (SpatialConfig S)) :
    ∫ p, F p.1.1 * G p.1.2 * H p.2 ∂(threeSliceLaw E) =
      ∫ x, F x * doobMarkovOp E (G * doobMarkovOp E H) x ∂(groundStateMeasure E) := by
  unfold threeSliceLaw
  rw [Measure.integral_compProd (integrable_threeSlice_obs E F G H)]
  have hstep1 : ∀ q : SpatialConfig S × SpatialConfig S,
      ∫ y, F q.1 * G q.2 * H y ∂(doobKernelSnd E q) =
        F q.1 * (G * doobMarkovOp E H) q.2 := by
    intro q
    rw [doobKernelSnd_apply, integral_const_mul, integral_doobKernelK]
    change F q.1 * G q.2 * doobMarkovOp E H q.2 = F q.1 * (G q.2 * doobMarkovOp E H q.2)
    ring
  simp_rw [hstep1]
  rw [Measure.integral_compProd (integrable_pair_obs E F (G * doobMarkovOp E H))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change ∫ z, F x * (G * doobMarkovOp E H) z ∂(doobKernelK E x) = _
  rw [integral_const_mul, integral_doobKernelK]

lemma integral_groundState_eq_l2Inner_one (E : PrincipalEigenpair S β)
    (g : BoundedMeasurableObs (SpatialConfig S)) :
    ∫ x, g x ∂(groundStateMeasure E) = l2Inner (groundStateMeasure E) 1 g := by
  unfold l2Inner
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change g x = 1 * g x
  ring

/-- Stationarity: `∫ P g dπ = ∫ g dπ`. -/
lemma integral_doobMarkovOp (E : PrincipalEigenpair S β)
    (g : BoundedMeasurableObs (SpatialConfig S)) :
    ∫ x, doobMarkovOp E g x ∂(groundStateMeasure E) = ∫ x, g x ∂(groundStateMeasure E) := by
  rw [integral_groundState_eq_l2Inner_one, integral_groundState_eq_l2Inner_one,
    doobMarkovOp_selfAdjoint, doobMarkovOp_one]

lemma one_mul_obs (g : BoundedMeasurableObs (SpatialConfig S)) : (1 : BoundedMeasurableObs _) * g = g := by
  ext x; change 1 * g x = g x; ring

lemma mul_one_obs (g : BoundedMeasurableObs (SpatialConfig S)) : g * (1 : BoundedMeasurableObs _) = g := by
  ext x; change g x * 1 = g x; ring

lemma integral_obs_mul_eq_l2Inner (E : PrincipalEigenpair S β)
    (g h : BoundedMeasurableObs (SpatialConfig S)) :
    ∫ x, g x * h x ∂(groundStateMeasure E) = l2Inner (groundStateMeasure E) g h := rfl

instance isProbabilityMeasure_threeSliceLaw (E : PrincipalEigenpair S β) :
    IsProbabilityMeasure (threeSliceLaw E) := by
  have h := integral_threeSliceLaw_chain E 1 1 1
  rw [one_mul_obs, doobMarkovOp_one, doobMarkovOp_one] at h
  have hL : ∫ p, (1 : BoundedMeasurableObs (SpatialConfig S)) p.1.1 *
      (1 : BoundedMeasurableObs (SpatialConfig S)) p.1.2 *
      (1 : BoundedMeasurableObs (SpatialConfig S)) p.2 ∂(threeSliceLaw E) =
        (threeSliceLaw E).real Set.univ := by
    have e : (fun p : (SpatialConfig S × SpatialConfig S) × SpatialConfig S =>
        (1 : BoundedMeasurableObs (SpatialConfig S)) p.1.1 *
        (1 : BoundedMeasurableObs (SpatialConfig S)) p.1.2 *
        (1 : BoundedMeasurableObs (SpatialConfig S)) p.2) = fun _ => (1 : ℝ) := by
      funext p; change (1 : ℝ) * 1 * 1 = 1; ring
    rw [e, integral_const, smul_eq_mul, mul_one]
  have hR : ∫ x, (1 : BoundedMeasurableObs (SpatialConfig S)) x *
      (1 : BoundedMeasurableObs (SpatialConfig S)) x ∂(groundStateMeasure E) = 1 := by
    have e : (fun x : SpatialConfig S => (1 : BoundedMeasurableObs (SpatialConfig S)) x *
        (1 : BoundedMeasurableObs (SpatialConfig S)) x) = fun _ => (1 : ℝ) := by
      funext x; change (1 : ℝ) * 1 = 1; ring
    rw [e, integral_const, smul_eq_mul, mul_one, probReal_univ]
  rw [hL, hR, measureReal_def] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h⟩

/-- Coordinate projections. -/
abbrev Ym : (SpatialConfig S × SpatialConfig S) × SpatialConfig S → SpatialConfig S := fun p => p.1.1
abbrev Y0 : (SpatialConfig S × SpatialConfig S) × SpatialConfig S → SpatialConfig S := fun p => p.1.2
abbrev Y1 : (SpatialConfig S × SpatialConfig S) × SpatialConfig S → SpatialConfig S := fun p => p.2

/-- **The premise is discharged.**  The concrete three-slice law satisfies
`VacuumThreeSliceLaw`. -/
theorem vacuumThreeSliceLaw_threeSliceLaw (E : PrincipalEigenpair S β) :
    VacuumThreeSliceLaw E (threeSliceLaw E) Ym Y0 Y1 := by
  have chain := integral_threeSliceLaw_chain E
  refine
    { meas_m := measurable_fst.comp measurable_fst
      meas_0 := measurable_snd.comp measurable_fst
      meas_1 := measurable_snd
      marg_m := fun g => ?_
      marg_0 := fun g => ?_
      marg_1 := fun g => ?_
      step_01 := fun g h => ?_
      step_0m := fun g h => ?_
      two_step := fun g h => ?_ }
  · have := chain g 1 1
    simp only [BoundedMeasurableObs.coe_one, mul_one] at this
    rw [this, one_mul_obs, doobMarkovOp_one, doobMarkovOp_one]
    simp only [BoundedMeasurableObs.coe_one, mul_one]
  · have := chain 1 g 1
    simp only [BoundedMeasurableObs.coe_one, one_mul, mul_one] at this
    rw [this, doobMarkovOp_one, mul_one_obs, integral_doobMarkovOp]
  · have := chain 1 1 g
    simp only [BoundedMeasurableObs.coe_one, one_mul] at this
    rw [this, one_mul_obs, integral_doobMarkovOp, integral_doobMarkovOp]
  · have := chain 1 g h
    simp only [BoundedMeasurableObs.coe_one, one_mul] at this
    rw [this, integral_doobMarkovOp]
    rfl
  · have hc := chain h g 1
    rw [doobMarkovOp_one, mul_one_obs] at hc
    have e : ∫ p, g (Y0 p) * h (Ym p) ∂(threeSliceLaw E) =
        ∫ p, h p.1.1 * g p.1.2 * (1 : BoundedMeasurableObs (SpatialConfig S)) p.2
          ∂(threeSliceLaw E) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      change g p.1.2 * h p.1.1 = h p.1.1 * g p.1.2 * 1
      ring
    rw [e, hc, integral_obs_mul_eq_l2Inner, doobMarkovOp_selfAdjoint, l2Inner_comm]
  · have hc := chain g 1 h
    rw [one_mul_obs] at hc
    have e : ∫ p, g (Ym p) * h (Y1 p) ∂(threeSliceLaw E) =
        ∫ p, g p.1.1 * (1 : BoundedMeasurableObs (SpatialConfig S)) p.1.2 * h p.2
          ∂(threeSliceLaw E) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      change g p.1.1 * h p.2 = g p.1.1 * 1 * h p.2
      ring
    rw [e, hc, integral_obs_mul_eq_l2Inner, doobMarkovOp_selfAdjoint]

/-! ### Unconditional comparators on the canonical vacuum law -/

/-- `∫ Var(f(Y₀) | m) ≤ 2 E_T(f)` whenever `f(Y₁)` is `m`-measurable. -/
theorem threeSliceLaw_condVar_le_two_dirichlet (E : PrincipalEigenpair S β)
    {m : MeasurableSpace ((SpatialConfig S × SpatialConfig S) × SpatialConfig S)}
    (hm : m ≤ Prod.instMeasurableSpace) (f : BoundedMeasurableObs (SpatialConfig S))
    (hX1m : StronglyMeasurable[m] (fun p => f (Y1 p))) :
    ∫ p, Var[(fun p => f (Y0 p)); threeSliceLaw E | m] p ∂(threeSliceLaw E) ≤
      2 * (l2Inner (sliceHaar S) (E.ψ0 * f) (E.ψ0 * f) -
        l2Inner (sliceHaar S) (E.ψ0 * f) (transferOpNorm E (E.ψ0 * f))) :=
  vacuum_condVar_le_two_dirichlet (μ := threeSliceLaw E) hm E (vacuumThreeSliceLaw_threeSliceLaw E) f hX1m

/-- `∫ Var(f(Y₀) | m) ≤ (3/2) E_T(f)` for `β ≥ 0` whenever `f(Yₘ), f(Y₁)` are
`m`-measurable. -/
theorem threeSliceLaw_condVar_le_three_halves_dirichlet (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β)
    {m : MeasurableSpace ((SpatialConfig S × SpatialConfig S) × SpatialConfig S)}
    (hm : m ≤ Prod.instMeasurableSpace) (f : BoundedMeasurableObs (SpatialConfig S))
    (hXmm : StronglyMeasurable[m] (fun p => f (Ym p)))
    (hX1m : StronglyMeasurable[m] (fun p => f (Y1 p))) :
    ∫ p, Var[(fun p => f (Y0 p)); threeSliceLaw E | m] p ∂(threeSliceLaw E) ≤
      (3 / 2) * (l2Inner (sliceHaar S) (E.ψ0 * f) (E.ψ0 * f) -
        l2Inner (sliceHaar S) (E.ψ0 * f) (transferOpNorm E (E.ψ0 * f))) :=
  vacuum_condVar_le_three_halves_dirichlet (μ := threeSliceLaw E) hm hβ E (vacuumThreeSliceLaw_threeSliceLaw E) f
    hXmm hX1m

/-- Full-slice heat bath on the canonical vacuum law:
`∫ Var(f(Y₀) | σ(Yₘ, Y₁)) ≤ (3/2) E_T(f)` (`β ≥ 0`). -/
theorem threeSliceLaw_fullSlice_le_three_halves_dirichlet (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S)) :
    ∫ p, Var[(fun p => f (Y0 p)); threeSliceLaw E | neighbourSigma Ym Y1] p ∂(threeSliceLaw E) ≤
      (3 / 2) * (l2Inner (sliceHaar S) (E.ψ0 * f) (E.ψ0 * f) -
        l2Inner (sliceHaar S) (E.ψ0 * f) (transferOpNorm E (E.ψ0 * f))) :=
  fullSlice_condVar_le_three_halves_dirichlet hβ E (vacuumThreeSliceLaw_threeSliceLaw E) f

end

end MathIR.YM.VacuumThreeSliceLawWitness

#print axioms MathIR.YM.VacuumThreeSliceLawWitness.integral_doobKernelK
#print axioms MathIR.YM.VacuumThreeSliceLawWitness.integral_threeSliceLaw_chain
#print axioms MathIR.YM.VacuumThreeSliceLawWitness.isProbabilityMeasure_threeSliceLaw
#print axioms MathIR.YM.VacuumThreeSliceLawWitness.vacuumThreeSliceLaw_threeSliceLaw
#print axioms MathIR.YM.VacuumThreeSliceLawWitness.threeSliceLaw_condVar_le_two_dirichlet
#print axioms MathIR.YM.VacuumThreeSliceLawWitness.threeSliceLaw_condVar_le_three_halves_dirichlet
#print axioms MathIR.YM.VacuumThreeSliceLawWitness.threeSliceLaw_fullSlice_le_three_halves_dirichlet
