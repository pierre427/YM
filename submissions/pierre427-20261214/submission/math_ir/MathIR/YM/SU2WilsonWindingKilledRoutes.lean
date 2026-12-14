import MathIR.YM.SU2WilsonWindingOrbitChord
import MathIR.YM.SU2ToronCapTwoTime
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Short winding jumps of the actual Wilson chain

Restrict the Wilson Doob transition to small changes in the gauge-invariant
winding mean. Every transition admitted by a small orbit-aligned chord is
retained by this restriction. Opposite winding regions in the same
good-density event have zero restricted flow at a fixed physical lag when
the accumulated short-jump threshold is too small.
-/

set_option autoImplicit false

namespace MathIR.YM.SU2WilsonWindingKilledRoutes

open MeasureTheory ProbabilityTheory
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2SlabLocalDensityRatio (edgeChordSum)
open MathIR.YM.SU2WilsonWindingOrbitChord
open MathIR.YM.SU2WilsonLowEnergyExteriorChessboard (badPlaquetteDensitySet)
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.SU2MultiSliceFiberTemporalGain
open MathIR.YM.SU2ToronCapTwoTime
open MathIR.YM.R2ZeroModeH2CoarseTransitionBridge (doobMarkovOp_iterate_one)
open MathIR.YM.R2ZeroModeH2TransverseBandBridge (indicatorObs)
open scoped ENNReal

noncomputable section

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "Slice" => spatialTorus3D L
local notation "Cfg" => SpatialConfig Slice

/-- The measurable event allowing a short winding step. -/
def shortWindingStep (d : Fin 3) (δ : ℝ) : Set (Cfg × Cfg) :=
  {z | |meanWinding d z.1 - meanWinding d z.2| ≤ δ}

theorem measurableSet_shortWindingStep (d : Fin 3) (δ : ℝ) :
    MeasurableSet (shortWindingStep (L := L) d δ) :=
  measurableSet_le
    ((((continuous_meanWinding d).comp continuous_fst).sub
      ((continuous_meanWinding d).comp continuous_snd)).abs.measurable)
    measurable_const

/-- This restriction keeps more transitions than the small-orbit-chord test. -/
theorem mem_shortWindingStep_of_orbitChord (d : Fin 3) {U V : Cfg} {D : ℝ}
    (g : GaugeGroup Slice) (hD : edgeChordSum (gaugeAct Slice g U) V ≤ D) :
    (U, V) ∈ shortWindingStep d (D / (L : ℝ)^2) := by
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  apply (le_div_iff₀ (sq_pos_of_pos hL)).2
  rw [mul_comm]
  exact (area_mul_abs_meanWinding_sub_le_aligned d U V g).trans hD

/-- The native Wilson transition with the long winding steps removed. -/
def shortWindingKernel (E : PrincipalEigenpair Slice β) (d : Fin 3) (δ : ℝ) :
    Kernel Cfg Cfg :=
  ((Kernel.id ×ₖ doobKernelK E).restrict (measurableSet_shortWindingStep d δ)).map Prod.snd

private theorem shortWindingKernel_apply (E : PrincipalEigenpair Slice β)
    (d : Fin 3) (δ : ℝ) (U : Cfg) {B : Set Cfg} (hB : MeasurableSet B) :
    shortWindingKernel E d δ U B =
      doobKernelK E U (B ∩ {V | (U, V) ∈ shortWindingStep d δ}) := by
  rw [shortWindingKernel, Kernel.map_apply' _ measurable_snd _ hB,
    Kernel.restrict_apply' _ _ _ (hB.preimage measurable_snd), Kernel.id_prod_apply']
  · rfl
  · exact (hB.preimage measurable_snd).inter (measurableSet_shortWindingStep d δ)

theorem shortWindingKernel_le (E : PrincipalEigenpair Slice β) (d : Fin 3) (δ : ℝ)
    (U : Cfg) : shortWindingKernel E d δ U ≤ doobKernelK E U := by
  apply Measure.le_iff.mpr
  intro B hB
  rw [shortWindingKernel_apply E d δ U hB]
  exact measure_mono Set.inter_subset_left

instance (E : PrincipalEigenpair Slice β) (d : Fin 3) (δ : ℝ) :
    IsFiniteKernel (shortWindingKernel E d δ) := by
  unfold shortWindingKernel
  infer_instance

/-- Iterates of the restricted transition on the actual Wilson slice. -/
def shortWindingPow (E : PrincipalEigenpair Slice β) (d : Fin 3) (δ : ℝ) :
    ℕ → Kernel Cfg Cfg
  | 0 => Kernel.id
  | k + 1 => (shortWindingPow E d δ k).comp (shortWindingKernel E d δ)

instance (E : PrincipalEigenpair Slice β) (d : Fin 3) (δ : ℝ) (k : ℕ) :
    IsFiniteKernel (shortWindingPow E d δ k) := by
  induction k with
  | zero => unfold shortWindingPow; infer_instance
  | succ k ih => unfold shortWindingPow; infer_instance

private theorem measurableSet_windingDistance_le (d : Fin 3) (U : Cfg) (b : ℝ) :
    MeasurableSet {V : Cfg | |meanWinding d U - meanWinding d V| ≤ b} :=
  measurableSet_le
    ((show Continuous (fun _ : Cfg => meanWinding d U) from continuous_const).sub
      (continuous_meanWinding (L := L) d)).abs.measurable
    measurable_const

private theorem shortWindingKernel_ae (E : PrincipalEigenpair Slice β) (d : Fin 3)
    (δ : ℝ) (U : Cfg) :
    ∀ᵐ V ∂shortWindingKernel E d δ U, |meanWinding d U - meanWinding d V| ≤ δ := by
  rw [ae_iff]
  change shortWindingKernel E d δ U {V : Cfg | |meanWinding d U - meanWinding d V| ≤ δ}ᶜ = 0
  rw [shortWindingKernel_apply E d δ U (measurableSet_windingDistance_le d U δ).compl]
  apply measure_mono_null (t := ∅) _ (measure_empty)
  intro V hV
  exact hV.1 hV.2

/-- Short transitions accumulate winding distance at most linearly in the lag. -/
theorem shortWindingPow_ae (E : PrincipalEigenpair Slice β) (d : Fin 3) (δ : ℝ)
    (k : ℕ) (U : Cfg) :
    ∀ᵐ V ∂shortWindingPow E d δ k U, |meanWinding d U - meanWinding d V| ≤ (k : ℝ) * δ := by
  induction k generalizing U with
  | zero => simp [shortWindingPow, Kernel.id_apply]
  | succ k ih =>
    rw [shortWindingPow, Kernel.ae_comp_iff (measurableSet_windingDistance_le d U _)]
    filter_upwards [shortWindingKernel_ae E d δ U] with V hv
    filter_upwards [ih V] with W hw
    calc
      _ ≤ |meanWinding d U - meanWinding d V| + |meanWinding d V - meanWinding d W| := by
        rw [show meanWinding d U - meanWinding d W =
          (meanWinding d U - meanWinding d V) + (meanWinding d V - meanWinding d W) by ring]
        exact abs_add_le ..
      _ ≤ δ + (k : ℝ) * δ := add_le_add hv hw
      _ = _ := by push_cast; ring

/-- Finite positive-mass opposite winding regions receive no transition mass
from the restricted Wilson chain when its total jump budget is at most one. -/
theorem shortWindingPow_windingEndpoint_zero (E : PrincipalEigenpair Slice β)
    (d : Fin 3) (Q : Finset (spatialTorus3D L).Plaq) (ε δ : ℝ) (k : ℕ)
    (hbudget : (k : ℝ) * δ ≤ 1) {U : Cfg} (hU : U ∈ windingEndpointRegion d Q ε true) :
    shortWindingPow E d δ k U (windingEndpointRegion d Q ε false) = 0 := by
  apply measure_mono_null _ ((ae_iff.1 (shortWindingPow_ae E d δ k U)))
  intro V hV
  have hp : 1 / 2 < meanWinding d U := hU.1
  have hm : 1 / 2 < -meanWinding d V := hV.1
  exact not_le.mpr (hbudget.trans_lt
    ((show 1 < meanWinding d U - meanWinding d V by linarith).trans_le (le_abs_self _)))

/-- The small-orbit-chord route obstruction persists on the actual killed
Wilson kernel at the positive snapped physical lag. Both endpoint events
are those in the Wilson good-density construction. -/
theorem shortWinding_stationaryCross_at_physicalLag
    {n : ℕ} [NeZero (2 * (2 * n))]
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * n))) β)
    (d : Fin 3) (Q : Finset (spatialTorus3D (2 * (2 * n))).Plaq)
    {ε b κ a τ : ℝ} (hε : 0 < ε) (hb : 0 < b) (hκ : 0 ≤ κ)
    (hβ : 0 < β) (ha : 0 < a) (hτ : 0 < τ)
    (hscale : κ * (τ + a) ≤ a * (β * ((2 * (2 * n) : ℕ) : ℝ)^2)) :
    let k := ⌈τ / a⌉₊
    let δ := κ / (β * ((2 * (2 * n) : ℕ) : ℝ)^2)
    let A := windingEndpointRegion d Q ε true
    let B := windingEndpointRegion d Q ε false
    let π := groundStateMeasure E
    (0 < π A ∧ 0 < π B) ∧
      (A ⊆ (badPlaquetteDensitySet Q ε b)ᶜ ∧ B ⊆ (badPlaquetteDensitySet Q ε b)ᶜ) ∧
      (π ⊗ₘ shortWindingPow E d δ k) (A ×ˢ B) = 0 := by
  intro k δ A B π
  have hL : 0 < (((2 * (2 * n) : ℕ) : ℝ)) := Nat.cast_pos.mpr (NeZero.pos _)
  have hden : 0 < β * ((2 * (2 * n) : ℕ) : ℝ)^2 := mul_pos hβ (sq_pos_of_pos hL)
  have hka := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hτ.le ha.le)) ha
  rw [add_mul, div_mul_cancel₀ _ ha.ne', one_mul] at hka
  have hka' : (k : ℝ) * a ≤ τ + a := hka.le
  have hbudget : (k : ℝ) * δ ≤ 1 := by
    dsimp only [δ]
    rw [← mul_div_assoc]
    refine (div_le_one hden).2 ((mul_le_mul_iff_of_pos_right ha).1 ?_)
    calc
      (k : ℝ) * κ * a = κ * ((k : ℝ) * a) := by ring
      _ ≤ κ * (τ + a) := mul_le_mul_of_nonneg_left hka' hκ
      _ ≤ a * (β * ((2 * (2 * n) : ℕ) : ℝ)^2) := hscale
      _ = _ := by ring
  obtain ⟨hpA, hAg⟩ := windingEndpointRegions_on_goodDensity E d Q hε hb true
  obtain ⟨hpB, hBg⟩ := windingEndpointRegions_on_goodDensity E d Q hε hb false
  refine ⟨⟨hpA, hpB⟩, ⟨hAg, hBg⟩, ?_⟩
  have hA : MeasurableSet A := (isOpen_windingEndpointRegion d Q ε true).measurableSet
  have hB : MeasurableSet B := (isOpen_windingEndpointRegion d Q ε false).measurableSet
  rw [Measure.compProd_apply_prod hA hB]
  rw [setLIntegral_congr_fun hA (g := fun _ => 0) fun U hU =>
    shortWindingPow_windingEndpoint_zero E d Q ε δ k hbudget hU, lintegral_zero]

#print axioms shortWindingPow_ae
#print axioms shortWinding_stationaryCross_at_physicalLag

/-- One actual Wilson transition carrying a long winding step. -/
def longWindingKernel (E : PrincipalEigenpair Slice β) (d : Fin 3) (δ : ℝ) :
    Kernel Cfg Cfg :=
  ((Kernel.id ×ₖ doobKernelK E).restrict (measurableSet_shortWindingStep d δ).compl).map Prod.snd

instance (E : PrincipalEigenpair Slice β) (d : Fin 3) (δ : ℝ) :
    IsFiniteKernel (longWindingKernel E d δ) := by
  unfold longWindingKernel
  infer_instance

private theorem short_add_long (E : PrincipalEigenpair Slice β) (d : Fin 3) (δ : ℝ) :
    shortWindingKernel E d δ + longWindingKernel E d δ = doobKernelK E := by
  ext U B hB
  rw [Kernel.add_apply]
  unfold shortWindingKernel longWindingKernel
  rw [Kernel.map_apply _ measurable_snd, Kernel.map_apply _ measurable_snd,
    ← Measure.map_add _ _ measurable_snd, Kernel.restrict_apply, Kernel.restrict_apply,
    Measure.restrict_add_restrict_compl (measurableSet_shortWindingStep d δ),
    Measure.map_apply measurable_snd hB, Kernel.id_prod_apply' _ _ (hB.preimage measurable_snd)]
  rfl

private def lostWindingPow (E : PrincipalEigenpair Slice β) (d : Fin 3) (δ : ℝ) :
    ℕ → Kernel Cfg Cfg
  | 0 => 0
  | k + 1 => (lostWindingPow E d δ k).comp (doobKernelK E) +
      (shortWindingPow E d δ k).comp (longWindingKernel E d δ)

private instance (E : PrincipalEigenpair Slice β) (d : Fin 3) (δ : ℝ) (k : ℕ) :
    IsFiniteKernel (lostWindingPow E d δ k) := by
  induction k with
  | zero => unfold lostWindingPow; infer_instance
  | succ k ih => unfold lostWindingPow; infer_instance

private theorem doobKernelPow_eq_short_add_lost (E : PrincipalEigenpair Slice β)
    (d : Fin 3) (δ : ℝ) (k : ℕ) :
    doobKernelPow E k = shortWindingPow E d δ k + lostWindingPow E d δ k := by
  induction k with
  | zero => simp [doobKernelPow, shortWindingPow, lostWindingPow]
  | succ k ih =>
    rw [doobKernelPow, ih, Kernel.comp_add_left, shortWindingPow, lostWindingPow]
    nth_rw 1 [← short_add_long E d δ]
    rw [Kernel.comp_add_right]
    ac_rfl

private theorem doobKernel_comp_groundState (E : PrincipalEigenpair Slice β) :
    doobKernelK E ∘ₘ groundStateMeasure E = groundStateMeasure E := by
  let π := groundStateMeasure E
  have h1 : doobKernelPow E 1 = doobKernelK E := by simp [doobKernelPow]
  ext B hB
  rw [← Measure.snd_compProd, Measure.snd_apply hB]
  rw [show Prod.snd ⁻¹' B = Set.univ ×ˢ B by ext z; simp]
  rw [← h1]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (stationaryPairLaw E 1).real (Set.univ ×ˢ B) = π.real B
  rw [stationaryPairLaw_real_prod E 1 MeasurableSet.univ hB,
    rectangleFlow_symm E 1 Set.univ B MeasurableSet.univ hB]
  have hind : indicatorObs (Set.univ : Set Cfg) MeasurableSet.univ = 1 := by
    ext U
    change (Set.univ : Set Cfg).indicator (fun _ => (1 : ℝ)) U = 1
    simp
  unfold rectangleFlow
  rw [hind, doobMarkovOp_iterate_one]
  change (∫ _ in B, (1 : ℝ) ∂π) = _
  rw [setIntegral_const, smul_eq_mul, mul_one]

private theorem lostWindingPow_mass_le (E : PrincipalEigenpair Slice β)
    (d : Fin 3) (δ : ℝ) (k : ℕ) :
    (lostWindingPow E d δ k ∘ₘ groundStateMeasure E) Set.univ ≤
      (k : ℝ≥0∞) * (longWindingKernel E d δ ∘ₘ groundStateMeasure E) Set.univ := by
  induction k with
  | zero => simp [lostWindingPow]
  | succ k ih =>
    rw [lostWindingPow, Measure.add_comp, Measure.add_apply,
      ← Measure.comp_assoc, doobKernel_comp_groundState, ← Measure.comp_assoc]
    let μ := longWindingKernel E d δ ∘ₘ groundStateMeasure E
    have hle : (shortWindingPow E d δ k ∘ₘ μ) Set.univ ≤ μ Set.univ := by
      rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
      calc
        _ ≤ ∫⁻ _ : Cfg, 1 ∂μ := by
          refine lintegral_mono fun U => ?_
          have h := congrArg (fun K : Kernel Cfg Cfg => K U Set.univ)
            (doobKernelPow_eq_short_add_lost E d δ k)
          rw [Kernel.add_apply, Measure.add_apply, measure_univ] at h
          exact (le_add_right le_rfl).trans_eq h.symm
        _ = _ := by simp
    calc
      _ ≤ (k : ℝ≥0∞) * μ Set.univ + μ Set.univ := add_le_add ih hle
      _ = _ := by rw [Nat.cast_succ, add_mul, one_mul]

/-- Crossings between the opposite winding regions must use long winding
steps. The one-step tail is under the actual stationary Wilson pair law. -/
theorem windingEndpoint_stationaryCross_le_longTail (E : PrincipalEigenpair Slice β)
    (d : Fin 3) (Q : Finset (spatialTorus3D L).Plaq) (ε δ : ℝ) (k : ℕ)
    (hbudget : (k : ℝ) * δ ≤ 1) :
    let A := windingEndpointRegion d Q ε true
    let B := windingEndpointRegion d Q ε false
    stationaryPairLaw E k (A ×ˢ B) ≤
      (k : ℝ≥0∞) * stationaryPairLaw E 1 (shortWindingStep d δ)ᶜ := by
  intro A B
  let π := groundStateMeasure E
  have hA : MeasurableSet A := (isOpen_windingEndpointRegion d Q ε true).measurableSet
  have hB : MeasurableSet B := (isOpen_windingEndpointRegion d Q ε false).measurableSet
  have hs : (π ⊗ₘ shortWindingPow E d δ k) (A ×ˢ B) = 0 := by
    rw [Measure.compProd_apply_prod hA hB]
    rw [setLIntegral_congr_fun hA (g := fun _ => 0) fun U hU =>
      shortWindingPow_windingEndpoint_zero E d Q ε δ k hbudget hU, lintegral_zero]
  unfold stationaryPairLaw
  rw [doobKernelPow_eq_short_add_lost E d δ k, Measure.compProd_add_right,
    Measure.add_apply, hs, zero_add]
  refine (measure_mono (Set.subset_univ _)).trans ?_
  have hmass := lostWindingPow_mass_le E d δ k
  have htail : (longWindingKernel E d δ ∘ₘ π) Set.univ =
      (π ⊗ₘ doobKernelPow E 1) (shortWindingStep d δ)ᶜ := by
    rw [show doobKernelPow E 1 = doobKernelK E by simp [doobKernelPow],
      Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _),
      Measure.compProd_apply (measurableSet_shortWindingStep d δ).compl]
    refine lintegral_congr fun U => ?_
    rw [longWindingKernel, Kernel.map_apply' _ measurable_snd _ MeasurableSet.univ,
      Set.preimage_univ, Kernel.restrict_apply' _ _ _ MeasurableSet.univ, Set.univ_inter,
      Kernel.id_prod_apply' _ _ (measurableSet_shortWindingStep d δ).compl]
  have hmassEq : (π ⊗ₘ lostWindingPow E d δ k) Set.univ =
      (lostWindingPow E d δ k ∘ₘ π) Set.univ := by
    rw [← Measure.snd_compProd, Measure.snd_apply MeasurableSet.univ, Set.preimage_univ]
  rw [hmassEq, ← htail]
  exact hmass

#print axioms windingEndpoint_stationaryCross_le_longTail

/-- A positive opposite-winding rectangle flow at physical time `τ`
requires order-`a` stationary one-step mass of winding jumps larger than
`a / (τ + a)`. The bound uses the original one-step Wilson pair measure. -/
theorem windingEndpoint_physicalCross_mul_step_le_longTail (E : PrincipalEigenpair Slice β)
    (d : Fin 3) (Q : Finset (spatialTorus3D L).Plaq) (ε : ℝ)
    {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) :
    let k := ⌈τ / a⌉₊
    let δ := a / (τ + a)
    let A := windingEndpointRegion d Q ε true
    let B := windingEndpointRegion d Q ε false
    δ * rectangleFlow E k A B (isOpen_windingEndpointRegion d Q ε false).measurableSet ≤
      (stationaryPairLaw E 1).real (shortWindingStep d δ)ᶜ := by
  intro k δ A B
  have hsum : 0 < τ + a := add_pos hτ ha
  have hδ : 0 ≤ δ := (div_pos ha hsum).le
  have htime := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_pos hτ ha).le) ha
  rw [add_mul, div_mul_cancel₀ _ ha.ne', one_mul] at htime
  have hbudget : (k : ℝ) * δ ≤ 1 := by
    change (k : ℝ) * (a / (τ + a)) ≤ 1
    rw [← mul_div_assoc]
    exact (div_le_one hsum).2 htime.le
  have hflow := windingEndpoint_stationaryCross_le_longTail E d Q ε δ k hbudget
  have hfin : (k : ℝ≥0∞) * stationaryPairLaw E 1 (shortWindingStep d δ)ᶜ ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
  have hreal := ENNReal.toReal_mono hfin hflow
  change (stationaryPairLaw E k).real (A ×ˢ B) ≤ _ at hreal
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    stationaryPairLaw_real_prod E k (isOpen_windingEndpointRegion d Q ε true).measurableSet
      (isOpen_windingEndpointRegion d Q ε false).measurableSet] at hreal
  let p := (stationaryPairLaw E 1).real (shortWindingStep d δ)ᶜ
  change δ * _ ≤ p
  calc
    _ ≤ δ * ((k : ℝ) * p) := mul_le_mul_of_nonneg_left hreal hδ
    _ = ((k : ℝ) * δ) * p := by ring
    _ ≤ p := mul_le_of_le_one_left ENNReal.toReal_nonneg hbudget

#print axioms windingEndpoint_physicalCross_mul_step_le_longTail

end

end MathIR.YM.SU2WilsonWindingKilledRoutes
