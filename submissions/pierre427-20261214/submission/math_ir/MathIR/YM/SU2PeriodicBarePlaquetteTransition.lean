import MathIR.YM.SU2PeriodicGlueballCanonicalMoments

/-!
# Unconditional periodic transition for the bare spatial plaquette mark

**What this proves (Lean 4.32.0, pinned Mathlib).**

* `centeredBarePlaquetteDefect_gaugeInvariant`: the centered bare plaquette
  defect `1 - ½ Re Tr U_p - ⟨·⟩` (and every real multiple of it) lies in the
  spatial gauge-invariant subspace `IsGaugeInvariantObs`. This uses the
  existing exact identity `halfReTr_plaqHolonomy_gauge_invariant`.
* `barePlaquette_periodic_difference_eventually`: on the 3D spatial torus of
  side `L ≥ 2` at fixed coupling `β > 0`, for every principal eigenpair `E`
  and spatial plaquette `p`, the raw normalized periodic Wilson two-point
  function of the mark `β • centeredBarePlaquetteDefect E p` on the full 4D
  periodic lattice of temporal period `R` satisfies
  `G_R(2) < G_R(1)` for all sufficiently large `R`.
  No gauge-invariance or boundedness hypothesis remains: both are discharged.
* `barePlaquette_eventually_thermal_transition`: for the same `R`, the
  physical transfer eigenbasis carries two levels `i, j` with
  `E_i < E_j` and a strictly positive marked slice weight `w_{j i}`.

**What this does not prove.** No rate in `R` (the threshold period depends on
`L`, `β`, `E`, `p` through the canonical first difference and the explicit
excited-trace budget, and is not computed). Nothing is uniform in `L` or `β`.
The transition is between some excitation levels; it is not shown that `i` is
the vacuum, nor is any lower bound on `E_j - E_i` (no mass gap). Finite
volume, fixed `β`, lattice units throughout.

**Period independence.** Neither `sliceMulWeights` nor `physExcitationEnergy`
depends on the period `R`, so `barePlaquette_eventually_thermal_transition` is
equivalent to the `R`-free statement that some pair of levels has positive marked
weight, i.e. that the centered mark is not almost surely constant. It carries no
spectral-gap information. The period-dependent content is
`barePlaquette_periodic_difference_eventually`.
-/

set_option autoImplicit false

open MeasureTheory Filter
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2FixedSlicePressureAndExcitedTrace
open MathIR.YM.BridgeTwoMarkedThermalToVacuum
open MathIR.YM.SU2PeriodicGlueballVisibleWeight
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.CanonicalTwoTimeWindow
open MathIR.YM.SU2PeriodicGlueballCanonicalMoments
open MathIR.YM.WilsonTimeMomentCertificate
open MathIR.YM.SU2HaarWeylPushforward

namespace MathIR.YM.SU2PeriodicBarePlaquetteTransition

noncomputable section

/-- The uncentered bare plaquette defect is spatially gauge invariant. -/
theorem barePlaquetteDefect_gaugeInvariant {S : SpatialSlice} (p : S.Plaq) :
    IsGaugeInvariantObs S (barePlaquetteDefect p) := fun g U => by
  change 1 - halfReTr (plaqHolonomy S (gaugeAct S g U) p) =
    1 - halfReTr (plaqHolonomy S U p)
  rw [halfReTr_plaqHolonomy_gauge_invariant]

/-- Every real multiple of the centered bare plaquette defect is spatially
gauge invariant (the centering constant does not depend on the configuration). -/
theorem centeredBarePlaquetteDefect_gaugeInvariant {S : SpatialSlice} {β : ℝ}
    (E : PrincipalEigenpair S β) (p : S.Plaq) (z : ℝ) :
    IsGaugeInvariantObs S (z • centeredBarePlaquetteDefect E p) := fun g U => by
  change z * (barePlaquetteDefect p (gaugeAct S g U) -
      (∫ V, barePlaquetteDefect p V ∂groundStateMeasure E) * 1) =
    z * (barePlaquetteDefect p U - (∫ V, barePlaquetteDefect p V ∂groundStateMeasure E) * 1)
  rw [barePlaquetteDefect_gaugeInvariant p g U]

/-- A canonical first difference beating the excited-trace budget forces the
periodic lag difference to be positive. -/
theorem periodic_difference_pos_of_canonical {S : SpatialSlice} {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    {R : ℕ} [NeZero R] (hR : 4 ≤ R)
    (hgap : B ^ 2 * excitedTraceBudget S β (R - 2) <
      canonCorr E (E.ψ0 * f) 1 - canonCorr E (E.ψ0 * f) 2) :
    periodicObservation S β f R ⟨2, by omega⟩ < periodicObservation S β f R ⟨1, by omega⟩ := by
  have h1 := (vacuum_le_scaled_periodic_le_vacuum_add_budget S hβ E f hf hB0 hB
    (le_refl 1) (by omega : 1 + 2 ≤ R)).1
  have h2 := (vacuum_le_scaled_periodic_le_vacuum_add_budget S hβ E f hf hB0 hB
    (by norm_num : 1 ≤ 2) (by omega : 2 + 2 ≤ R)).2
  have c1 := canonical_moment_eq_physical_vacuum_column S hβ E f hf 1 one_pos
  have c2 := canonical_moment_eq_physical_vacuum_column S hβ E f hf 2 two_pos
  have hZ : 0 < Zth (physExcitationEnergy S hβ E) (R : ℝ) :=
    lt_of_lt_of_le zero_lt_one (physZth_eq_normalized_seamGauge S hβ E R (by omega)).2.2
  push_cast at c1 c2 h1 h2
  rw [c1, c2] at hgap
  have : Zth (physExcitationEnergy S hβ E) (R : ℝ) * periodicObservation S β f R ⟨2, by omega⟩ <
      Zth (physExcitationEnergy S hβ E) (R : ℝ) * periodicObservation S β f R ⟨1, by omega⟩ := by
    linarith
  exact lt_of_mul_lt_mul_left this hZ.le

/-- The excited-trace budget vanishes as the period grows (fixed slice, `0 ≤ β`). -/
theorem excitedTraceBudget_tendsto_zero (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun n => excitedTraceBudget S β n) atTop (nhds 0) := by
  unfold excitedTraceBudget
  have hc : 0 ≤ sliceVolumeCouplingExponent S β := by
    unfold sliceVolumeCouplingExponent; positivity
  have hlt : 1 - Real.exp (-sliceVolumeCouplingExponent S β) < 1 := by
    linarith [Real.exp_pos (-sliceVolumeCouplingExponent S β)]
  have hge : 0 ≤ 1 - Real.exp (-sliceVolumeCouplingExponent S β) := by
    have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc); linarith
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hge hlt).comp (tendsto_sub_atTop_nat 2)
  simpa using hp.mul_const (Real.exp (sliceVolumeCouplingExponent S β) - 1)

/-- **Bare plaquette, unconditional.** On the spatial torus of side `L ≥ 2` at
fixed `β > 0`, the periodic same-mark Wilson two-point function of the
`β`-normalized centered bare plaquette defect strictly decreases from lag 1 to
lag 2 at every sufficiently long temporal period `R`. -/
theorem barePlaquette_periodic_difference_eventually {L : ℕ} [NeZero L] {β : ℝ}
    (hL : 2 ≤ L) (hβ : 0 < β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (p : (spatialTorus3D L).Plaq) :
    ∀ᶠ R in atTop, ∀ (_ : NeZero R) (hR : 4 ≤ R),
      periodicObservation (spatialTorus3D L) β (β • centeredBarePlaquetteDefect E p) R
          ⟨2, by omega⟩ <
        periodicObservation (spatialTorus3D L) β (β • centeredBarePlaquetteDefect E p) R
          ⟨1, by omega⟩ := by
  obtain ⟨M, hM⟩ := (β • centeredBarePlaquetteDefect E p).bounded'
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM fun _ => 1)
  have hD := stationary_betaNormalized_barePlaquette_firstDifference_pos hL hβ E p
  have ht := ((excitedTraceBudget_tendsto_zero (spatialTorus3D L) hβ.le).comp
    (tendsto_sub_atTop_nat 2)).const_mul (M ^ 2)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hD)] with R hR _ h4
  exact periodic_difference_pos_of_canonical hβ.le E _
    (centeredBarePlaquetteDefect_gaugeInvariant E p β) hM0 hM h4 hR

/-- **Bare plaquette thermal transition.** Two distinct physical excitation levels
with strictly positive marked slice weight. The conclusion does not depend on `R`
(see the module header): it is a non-constancy statement, not spectral evidence. -/
theorem barePlaquette_eventually_thermal_transition {L : ℕ} [NeZero L] {β : ℝ}
    (hL : 2 ≤ L) (hβ : 0 < β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (p : (spatialTorus3D L).Plaq) :
    ∃ R₀ : ℕ, ∀ R ≥ R₀, ∀ (_ : NeZero R), 4 ≤ R →
      ∃ i j : physPosIdx (spatialTorus3D L) hβ.le,
        physExcitationEnergy (spatialTorus3D L) hβ.le E i <
          physExcitationEnergy (spatialTorus3D L) hβ.le E j ∧
        0 < sliceMulWeights (spatialTorus3D L) hβ.le (β • centeredBarePlaquetteDefect E p)
          (centeredBarePlaquetteDefect_gaugeInvariant E p β) j i := by
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (barePlaquette_periodic_difference_eventually hL hβ E p)
  refine ⟨R₀, fun R hR _ h4 => ?_⟩
  exact exists_thermal_transition_of_periodic_difference (spatialTorus3D L) hβ.le E _
    (centeredBarePlaquetteDefect_gaugeInvariant E p β) (R := R) (t := 1) (s := 1)
    le_rfl (by omega) (hR₀ R hR _ h4)

end

end MathIR.YM.SU2PeriodicBarePlaquetteTransition

#print axioms MathIR.YM.SU2PeriodicBarePlaquetteTransition.centeredBarePlaquetteDefect_gaugeInvariant
#print axioms MathIR.YM.SU2PeriodicBarePlaquetteTransition.barePlaquette_periodic_difference_eventually
#print axioms MathIR.YM.SU2PeriodicBarePlaquetteTransition.barePlaquette_eventually_thermal_transition
