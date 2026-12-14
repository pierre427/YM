import MathIR.YM.SU2PeriodicAllLinksHaarBridge
import MathIR.YM.SU2PeriodicPlaquetteAveraging
import MathIR.YM.SU2HighIncomingPlaquetteEndpoint
import MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDysonBridge

/-!
# Plaquette concentration for the original periodic Wilson law

Transport the finite product-Haar ultraviolet estimate to the original all-link
matrix law. The measure, coupling, and period in the numerator and partition
function are identical.
-/

namespace MathIR.YM.SU2PeriodicPlaquetteConcentration

open Filter MeasureTheory Topology
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.BridgeTwoMarkedThermalToVacuum
open MathIR.YM.SU2HighIncomingPlaquetteEndpoint
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2PeriodicAllLinksHaarBridge
open MathIR.YM.SU2PeriodicCylinderClusterLift
open MathIR.YM.SU2PeriodicGlueballVisibleWeight
open MathIR.YM.SU2PeriodicGlueballVacuumWindow
open MathIR.YM.SU2PeriodicPlaquetteAveraging
open MathIR.YM.SU2PeriodicBarePlaquetteTransition
open MathIR.YM.SU2CenteredPlaquetteHankel
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.WilsonTimeMomentCertificate
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward
open MathIR.YM.SU2PeriodicTemporalWindingClusterTrace
open MathIR.YM.SU2ProductHaarWilsonAreaLaw
open MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDyson
open MathIR.YM.SU2WilsonMeasureAndGauge

private theorem perLink_card_spatialTorus3D (L R : ℕ) [NeZero L] :
    Fintype.card (PerLink (spatialTorus3D L) R) = 4 * (R * L ^ 3) := by
  rw [Fintype.card_congr (perLinkEquivSum (spatialTorus3D L) R), Fintype.card_sum,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, (torus3D_plaq_and_edge_counts L).2.1]
  have hs : Fintype.card (spatialTorus3D L).Site = L ^ 3 := by
    change Fintype.card (Fin L × Fin L × Fin L) = _
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hs]
  ring

private theorem allPerPlaqs_card_spatialTorus3D (L R : ℕ) [NeZero L] [NeZero R] :
    (allPerPlaqs (spatialTorus3D L) R).card = 6 * (R * L ^ 3) := by
  rw [allPerPlaqs_card (spatialTorus3D L) R (spatialTorus3D_p0_injective L),
    (torus3D_plaq_and_edge_counts L).2.2]
  ring

/-- Two-sided free energy of the actual rectangular all-links Wilson cylinder.
The lower bound uses the small-field product-Haar cube. The upper bound is
the maximal plaquette action. Both use the same spatial torus and period. -/
theorem log_full4DPeriodicWilsonPartition_bounds (L R : ℕ) [NeZero L] [NeZero R]
    {β : ℝ} (hβ : 1 ≤ β) :
    Real.log (full4DPeriodicWilsonPartition (spatialTorus3D L) β R) ∈
      Set.Icc (6 * ((R : ℝ) * (L : ℝ)^3) * (β - (Real.log β + 5)))
        (6 * ((R : ℝ) * (L : ℝ)^3) * β) := by
  let S := spatialTorus3D L
  let P := allPerPlaqs S R
  let μ := prodHaar (PerLink S R) su2HaarOnSU2
  let V : ℝ := (R : ℝ) * (L : ℝ)^3
  have hV : 0 < V := mul_pos (Nat.cast_pos.mpr (NeZero.pos R))
    (pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) _)
  have hp0 : Function.Injective S.p0 := spatialTorus3D_p0_injective L
  have hp : P.card = 6 * (R * L ^ 3) := allPerPlaqs_card_spatialTorus3D L R
  have hp' : (P.card : ℝ) = 6 * V := by
    dsimp only [V]
    exact_mod_cast hp
  have hn : 0 < (P.card : ℝ) := hp' ▸ by positivity
  have hlinks : (Fintype.card (PerLink S R) : ℝ) = 4 * V := by
    dsimp only [V]
    exact_mod_cast perLink_card_spatialTorus3D L R
  have hratio : (Fintype.card (PerLink S R) : ℝ) / (P.card : ℝ) = 2 / 3 := by
    rw [hlinks, hp']
    field_simp [hV.ne']
    ring
  rw [← wilsonZ_perLink_eq_full4DPeriodicWilsonPartition S R hp0 β]
  change 6 * V * (β - (Real.log β + 5)) ≤ Real.log (wilsonZ μ β P) ∧
    Real.log (wilsonZ μ β P) ≤ 6 * V * β
  constructor
  · have h := wilson_free_energy_uv_lower_bound hβ P (Finset.card_pos.mp (Nat.cast_pos.mp hn))
    rw [hratio, one_div_mul_eq_div] at h
    rw [← hp', mul_comm]
    apply (le_div_iff₀ hn).mp
    linarith
  · have hnn : 0 ≤ β := zero_le_one.trans hβ
    have hu : wilsonZ μ β P ≤ Real.exp (β * (P.card : ℝ)) := by
      unfold wilsonZ
      calc
        _ ≤ ∫ _U, Real.exp (β * (P.card : ℝ)) ∂μ := by
          refine integral_mono (integrable_wilsonWeight μ β P) (integrable_const _) fun U => ?_
          simpa only [abs_of_nonneg hnn] using (wilsonWeight_pos_and_bounded β P U).2
        _ = _ := by simp
    have hlog := Real.log_le_log (wilsonZ_pos μ β P) hu
    rw [Real.log_exp, hp', mul_comm β] at hlog
    exact hlog

private theorem allLinksDefectIntegral_eq (L R : ℕ) [NeZero L] [NeZero R] (β : ℝ) :
    let S := spatialTorus3D L
    let P := allPerPlaqs S R
    let μ := prodHaar (PerLink S R) su2HaarOnSU2
    (∫ p, (6 * ((R : ℝ) * (L : ℝ)^3) - full4DPeriodicWilsonAction S R p.1 p.2) *
      Real.exp (β * full4DPeriodicWilsonAction S R p.1 p.2) ∂(full4DPeriodicHaar S R)) =
      (6 * ((R : ℝ) * (L : ℝ)^3)) * (1 - avgPlaqExpect μ β P) *
      full4DPeriodicWilsonPartition S β R := by
  classical
  let S := spatialTorus3D L
  let P := allPerPlaqs S R
  let μ := prodHaar (PerLink S R) su2HaarOnSU2
  let Z := wilsonZ μ β P
  have hp0 : Function.Injective S.p0 := spatialTorus3D_p0_injective L
  have hp : P.card = 6 * (R * L ^ 3) := allPerPlaqs_card_spatialTorus3D L R
  have hV : 0 < (R : ℝ) * (L : ℝ) ^ 3 := by
    have hr : 0 < R := Nat.pos_of_ne_zero (NeZero.ne R)
    have hl : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    positivity
  have hPcard : (P.card : ℝ) = 6 * ((R : ℝ) * (L : ℝ) ^ 3) := by exact_mod_cast hp
  have hp_pos : 0 < (P.card : ℝ) := hPcard ▸ by positivity
  have hZ : 0 < Z := wilsonZ_pos μ β P
  have hweight := integrable_wilsonWeight μ β P
  have haction :
      Integrable (fun U => wilsonAction P U * wilsonWeight β P U) μ := by
    refine Integrable.of_bound
      ((measurable_wilsonAction P).mul (measurable_wilsonWeight β P)).aestronglyMeasurable
      ((P.card : ℝ) * Real.exp (|β| * (P.card : ℝ))) (ae_of_all μ fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonWeight_pos β P U)]
    exact mul_le_mul (abs_wilsonAction_le P U) (wilsonWeight_pos_and_bounded β P U).2
      (wilsonWeight_pos β P U).le (Nat.cast_nonneg _)
  have hactionInt : ∫ U, wilsonAction P U * wilsonWeight β P U ∂μ =
      avgPlaqExpect μ β P * (P.card : ℝ) * Z := by
    rw [avgPlaqExpect_eq_div_card_mul_action, wilsonExpect]
    change _ = _ * (Z⁻¹ * _) * _ * Z
    field_simp [hp_pos.ne', hZ.ne']
  have hdefInt :
      ∫ U, ((P.card : ℝ) - wilsonAction P U) * wilsonWeight β P U ∂μ =
        (P.card : ℝ) * (1 - avgPlaqExpect μ β P) * Z := by
    simp_rw [sub_mul]
    rw [integral_sub (hweight.const_mul _) haction, integral_const_mul, hactionInt]
    change (P.card : ℝ) * Z - _ = _
    ring
  have hmp := measurePreserving_full4DToPerLink S R
  have htransport :
      ∫ p, ((P.card : ℝ) - full4DPeriodicWilsonAction S R p.1 p.2) *
          Real.exp (β * full4DPeriodicWilsonAction S R p.1 p.2) ∂(full4DPeriodicHaar S R) =
        ∫ U, ((P.card : ℝ) - wilsonAction P U) * wilsonWeight β P U ∂μ := by
    rw [← show Measure.map (full4DToPerLink S R) (full4DPeriodicHaar S R) = μ from hmp.map_eq]
    rw [integral_map hmp.measurable.aemeasurable]
    · apply integral_congr_ae
      filter_upwards with p
      change ((P.card : ℝ) - full4DPeriodicWilsonAction S R p.1 p.2) *
          Real.exp (β * full4DPeriodicWilsonAction S R p.1 p.2) =
        ((P.card : ℝ) - wilsonAction (allPerPlaqs S R) (full4DToPerLink S R p)) *
          wilsonWeight β (allPerPlaqs S R) (full4DToPerLink S R p)
      rw [wilsonAction_full4DToPerLink S R hp0, wilsonWeight_full4DToPerLink S R hp0 β]
    · exact ((measurable_const.sub (measurable_wilsonAction P)).mul
        (measurable_wilsonWeight β P)).aestronglyMeasurable
  change _ = _ * _ * full4DPeriodicWilsonPartition S β R
  rw [← hPcard, ← wilsonZ_perLink_eq_full4DPeriodicWilsonPartition S R hp0 β, htransport, hdefInt]

/-- The expectation of the complete plaquette defect in the original periodic all-links law
is bounded by its plaquette count times the volume-independent UV estimate. -/
theorem totalDefectIntegral_le (L R : ℕ) [NeZero L] [NeZero R] {β : ℝ} (hβ : 1 ≤ β) :
    ∫ p, (6 * ((R : ℝ) * (L : ℝ) ^ 3) -
        full4DPeriodicWilsonAction (spatialTorus3D L) R p.1 p.2) *
        Real.exp (β * full4DPeriodicWilsonAction (spatialTorus3D L) R p.1 p.2)
        ∂(full4DPeriodicHaar (spatialTorus3D L) R) ≤
      6 * ((R : ℝ) * (L : ℝ) ^ 3) * uvPlaqDefectBound (2 / 3) β *
        full4DPeriodicWilsonPartition (spatialTorus3D L) β R := by
  classical
  let S := spatialTorus3D L
  let P := allPerPlaqs S R
  let μ := prodHaar (PerLink S R) su2HaarOnSU2
  have hp : P.card = 6 * (R * L ^ 3) := allPerPlaqs_card_spatialTorus3D L R
  have hV : 0 < (R : ℝ) * (L : ℝ) ^ 3 := by
    have hr : 0 < R := Nat.pos_of_ne_zero (NeZero.ne R)
    have hl : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    positivity
  have hPcard : (P.card : ℝ) = 6 * ((R : ℝ) * (L : ℝ) ^ 3) := by exact_mod_cast hp
  have hp_pos : 0 < (P.card : ℝ) := hPcard ▸ by positivity
  have hp_nonempty : P.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hp_pos)
  have hlink : (Fintype.card (PerLink S R) : ℝ) = 4 * ((R : ℝ) * (L : ℝ) ^ 3) := by
    exact_mod_cast perLink_card_spatialTorus3D L R
  have hratio : (Fintype.card (PerLink S R) : ℝ) / (P.card : ℝ) = 2 / 3 := by
    rw [hlink, hPcard]
    apply (div_eq_iff (mul_ne_zero (by norm_num) hV.ne')).mpr
    ring
  have hbounded :
      1 - avgPlaqExpect μ β P ≤ uvPlaqDefectBound (2 / 3) β := by
    simpa only [← hratio, uvPlaqDefectBound] using
      (wilson_uv_plaquette_concentration_all_beta hβ P hp_nonempty).2
  rw [allLinksDefectIntegral_eq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbounded (by positivity))
    (full4DPeriodicWilsonPartition_pos S β R).le

/-- The mean plaquette defect under the original normalized Wilson cylinder law. -/
noncomputable def periodicMeanDefect (L R : ℕ) [NeZero L] [NeZero R] (β : ℝ) : ℝ :=
  let S := spatialTorus3D L
  (∫ p, (6 * ((R : ℝ) * (L : ℝ)^3) - full4DPeriodicWilsonAction S R p.1 p.2) *
    Real.exp (β * full4DPeriodicWilsonAction S R p.1 p.2) ∂(full4DPeriodicHaar S R)) /
    (6 * ((R : ℝ) * (L : ℝ)^3) * full4DPeriodicWilsonPartition S β R)

private theorem periodicMeanDefect_eq (L R : ℕ) [NeZero L] [NeZero R] (β : ℝ) :
    periodicMeanDefect L R β = 1 -
      avgPlaqExpect (prodHaar (PerLink (spatialTorus3D L) R) su2HaarOnSU2) β
        (allPerPlaqs (spatialTorus3D L) R) := by
  dsimp only [periodicMeanDefect]
  rw [allLinksDefectIntegral_eq L R β]
  have hV : 0 < (6 : ℝ) * ((R : ℝ) * (L : ℝ)^3) := by
    have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
    have hR : (0 : ℝ) < R := Nat.cast_pos.mpr (NeZero.pos R)
    positivity
  rw [mul_right_comm, mul_div_cancel_left₀ _
    (mul_ne_zero hV.ne' (full4DPeriodicWilsonPartition_pos (spatialTorus3D L) β R).ne')]

/-- Free energy divided by the number of plaquettes of the same cylinder. -/
noncomputable def periodicFreeEnergyPerPlaq (L R : ℕ) [NeZero L] [NeZero R] (β : ℝ) : ℝ :=
  Real.log (full4DPeriodicWilsonPartition (spatialTorus3D L) β R) /
    (6 * ((R : ℝ) * (L : ℝ)^3))

theorem hasDerivAt_periodicFreeEnergyPerPlaq (L R : ℕ) [NeZero L] [NeZero R] (β : ℝ) :
    HasDerivAt (periodicFreeEnergyPerPlaq L R) (1 - periodicMeanDefect L R β) β := by
  let S := spatialTorus3D L
  let P := allPerPlaqs S R
  let μ := prodHaar (PerLink S R) su2HaarOnSU2
  have hp : (P.card : ℝ) = 6 * ((R : ℝ) * (L : ℝ)^3) := by
    exact_mod_cast allPerPlaqs_card_spatialTorus3D L R
  have heq : periodicFreeEnergyPerPlaq L R = wilsonFreeEnergy μ P := by
    funext b
    unfold periodicFreeEnergyPerPlaq wilsonFreeEnergy
    rw [← wilsonZ_perLink_eq_full4DPeriodicWilsonPartition S R (spatialTorus3D_p0_injective L),
      hp, one_div_mul_eq_div]
  rw [heq, periodicMeanDefect_eq, sub_sub_cancel]
  exact hasDerivAt_wilsonFreeEnergy μ P β

/-- The difference of the two actual free energies per plaquette is the
coupling integral of the difference of their mean defects. The two cylinders
share the spatial links, and their temporal periods and normalizers can differ. -/
theorem periodicFreeEnergyPerPlaq_sub_eq_integral (L R T : ℕ) [NeZero L] [NeZero R] [NeZero T]
    (β : ℝ) :
    periodicFreeEnergyPerPlaq L R β - periodicFreeEnergyPerPlaq L T β =
      ∫ b in (0 : ℝ)..β, periodicMeanDefect L T b - periodicMeanDefect L R b := by
  have hcont (n : ℕ) [NeZero n] : Continuous (periodicMeanDefect L n) := by
    have heq : periodicMeanDefect L n = fun b => 1 -
        avgPlaqExpect (prodHaar (PerLink (spatialTorus3D L) n) su2HaarOnSU2) b
          (allPerPlaqs (spatialTorus3D L) n) := funext (periodicMeanDefect_eq L n)
    rw [heq]
    apply continuous_const.sub
    exact continuous_iff_continuousAt.mpr fun b =>
      (hasDerivAt_avgPlaqExpect (prodHaar (PerLink (spatialTorus3D L) n) su2HaarOnSU2)
        (allPerPlaqs (spatialTorus3D L) n) b).continuousAt
  have hz (n : ℕ) [NeZero n] : periodicFreeEnergyPerPlaq L n 0 = 0 := by
    simp [periodicFreeEnergyPerPlaq, full4DPeriodicWilsonPartition]
  have hderiv (b : ℝ) : HasDerivAt
      (fun x => periodicFreeEnergyPerPlaq L R x - periodicFreeEnergyPerPlaq L T x)
      (periodicMeanDefect L T b - periodicMeanDefect L R b) b := by
    have heq : (1 - periodicMeanDefect L R b) - (1 - periodicMeanDefect L T b) =
        periodicMeanDefect L T b - periodicMeanDefect L R b := by ring
    change HasDerivAt (periodicFreeEnergyPerPlaq L R - periodicFreeEnergyPerPlaq L T)
      (periodicMeanDefect L T b - periodicMeanDefect L R b) b
    rw [← heq]
    exact (hasDerivAt_periodicFreeEnergyPerPlaq L R b).sub
      (hasDerivAt_periodicFreeEnergyPerPlaq L T b)
  symm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun b _ => hderiv b)
    (((hcont T).sub (hcont R)).intervalIntegrable _ _), hz R, hz T, sub_self, sub_zero]

/-- The Wilson all-links pressure comparison with vacuum energy canceled
is an integral of mean plaquette defects on the two original cylinders. -/
theorem log_partition_sub_periodRatio_mul_log_partition (L R T : ℕ)
    [NeZero L] [NeZero R] [NeZero T] (β : ℝ) :
    Real.log (full4DPeriodicWilsonPartition (spatialTorus3D L) β R) -
      ((R : ℝ) / (T : ℝ)) * Real.log (full4DPeriodicWilsonPartition (spatialTorus3D L) β T) =
    (6 * ((R : ℝ) * (L : ℝ)^3)) *
      (∫ b in (0 : ℝ)..β, periodicMeanDefect L T b - periodicMeanDefect L R b) := by
  rw [← periodicFreeEnergyPerPlaq_sub_eq_integral]
  unfold periodicFreeEnergyPerPlaq
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hR : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne R)
  have hT : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne T)
  field_simp

/-- Convert the per-orientation averaging inequality under the all-link Wilson
weight to the second moment of the exact bare plaquette mark. -/
private theorem barePlaquetteEndpoint_le_of_averaging
    (L R : ℕ) [NeZero L] [NeZero R] {β : ℝ} (hβ : 1 ≤ β)
    (q : (spatialTorus3D L).Plaq)
    (havg :
      ((R : ℝ) * (L : ℝ) ^ 3) *
        (∫ p, barePlaquetteDefect q (p.1 0) *
          Real.exp (β * full4DPeriodicWilsonAction (spatialTorus3D L) R p.1 p.2)
          ∂(full4DPeriodicHaar (spatialTorus3D L) R)) ≤
      ∫ p, (6 * ((R : ℝ) * (L : ℝ) ^ 3) -
          full4DPeriodicWilsonAction (spatialTorus3D L) R p.1 p.2) *
          Real.exp (β * full4DPeriodicWilsonAction (spatialTorus3D L) R p.1 p.2)
          ∂(full4DPeriodicHaar (spatialTorus3D L) R)) :
    periodicObservation (spatialTorus3D L) β (barePlaquetteDefect q) R 0 ≤
      12 * uvPlaqDefectBound (2 / 3) β := by
  let S := spatialTorus3D L
  let weight := fun p : (Fin R → SpatialConfig S) × PeriodicTemporalConfig S R =>
    Real.exp (β * full4DPeriodicWilsonAction S R p.1 p.2)
  let defect := fun p : (Fin R → SpatialConfig S) × PeriodicTemporalConfig S R =>
    barePlaquetteDefect q (p.1 0)
  let Z := full4DPeriodicWilsonPartition S β R
  have hZ : 0 < Z := full4DPeriodicWilsonPartition_pos S β R
  have hV : 0 < (R : ℝ) * (L : ℝ) ^ 3 := by
    have hr : 0 < R := Nat.pos_of_ne_zero (NeZero.ne R)
    have hl : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    positivity
  have hw : Integrable weight (full4DPeriodicHaar S R) := by
    have h := (measurePreserving_temporalGaugeMap S R).integrable_comp_of_integrable
      (integrable_exp_seamGaugePeriodicAction S β R)
    simpa only [weight, Function.comp_def, temporalGaugeMap,
      full4DPeriodicWilsonAction_eq_seamGaugePeriodicAction] using h
  have hd : ∀ p, 0 ≤ defect p ∧ defect p ≤ 2 := by
    intro p
    have h := halfReTr_mem_Icc (CanonicalTransferOperatorVacuum.plaqHolonomy S (p.1 0) q)
    change 0 ≤ 1 - halfReTr (CanonicalTransferOperatorVacuum.plaqHolonomy S (p.1 0) q) ∧
      1 - halfReTr (CanonicalTransferOperatorVacuum.plaqHolonomy S (p.1 0) q) ≤ 2
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hdf : Integrable (fun p => (2 * defect p) * weight p) (full4DPeriodicHaar S R) := by
    refine (hw.const_mul 4).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact (measurable_const.mul ((barePlaquetteDefect q).measurable'.comp
        ((measurable_pi_apply 0).comp measurable_fst))).aestronglyMeasurable.mul
        hw.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (hd p).1) (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right (by linarith [(hd p).2]) (Real.exp_pos _).le
  unfold periodicObservation
  apply (div_le_iff₀ hZ).mpr
  change (∫ p, defect p * defect p * weight p ∂(full4DPeriodicHaar S R)) ≤ _
  calc
    _ ≤ ∫ p, (2 * defect p) * weight p ∂(full4DPeriodicHaar S R) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun p => ?_) hdf (ae_of_all _ fun p => ?_)
      · exact mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hd p).2 (hd p).1) (Real.exp_pos _).le
    _ = 2 * ∫ p, defect p * weight p ∂(full4DPeriodicHaar S R) := by
      simp_rw [mul_assoc]
      rw [integral_const_mul]
    _ ≤ _ := by
      have h := havg.trans (totalDefectIntegral_le L R hβ)
      change ((R : ℝ) * (L : ℝ) ^ 3) *
        (∫ p, defect p * weight p ∂(full4DPeriodicHaar S R)) ≤
        6 * ((R : ℝ) * (L : ℝ) ^ 3) * uvPlaqDefectBound (2 / 3) β * Z at h
      have h' : (∫ p, defect p * weight p ∂(full4DPeriodicHaar S R)) ≤
          6 * uvPlaqDefectBound (2 / 3) β * Z := by
        apply (le_of_mul_le_mul_left ?_ hV)
        convert h using 1
        ring
      linarith

/-- Squared bare plaquette defect under the exact original-period Wilson law,
uniform over all spatial sizes, positive time periods, coordinates and orientations. -/
theorem barePlaquetteEndpoint_le
    (L R : ℕ) [NeZero L] [NeZero R] {β : ℝ} (hβ : 1 ≤ β)
    (q : (spatialTorus3D L).Plaq) :
    periodicObservation (spatialTorus3D L) β (barePlaquetteDefect q) R 0 ≤
      12 * uvPlaqDefectBound (2 / 3) β := by
  obtain ⟨x, d⟩ := q
  exact barePlaquetteEndpoint_le_of_averaging L R hβ (x, d)
    (spatialPlaquetteDefect_mul_volume_le_total (L := L) (R := R) β 0 x d)

/-- At fixed positive physical sampling time and bounded increment,
any selected positive signed block is bounded by a volume-independent
multiple of the bare plaquette ultraviolet defect bound. -/
theorem centeredPlaquetteSelectedIncrement_le_uv_physicalWindow
    (L R k s : ℕ) [NeZero L] [NeZero R] {β : ℝ} (hβ : 1 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (q : (spatialTorus3D L).Plaq)
    (P : physPosIdx (spatialTorus3D L) (zero_le_one.trans hβ) → Prop) [DecidablePred P]
    (hR : 2 ≤ R) {a t δ : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hfit : t ≤ a * ((k : ℝ) + 1)) (hs : a * (s : ℝ) ≤ δ) :
    selectedPositiveIncrement (zero_le_one.trans hβ) E (centeredBarePlaquetteDefect E q)
      (by simpa using centeredBarePlaquetteDefect_gaugeInvariant E q 1) P R k s ≤
      (δ / t) * (12 * uvPlaqDefectBound (2 / 3) β) := by
  have hδ : 0 ≤ δ := (mul_nonneg ha.le (Nat.cast_nonneg s)).trans hs
  have hcoef : (s : ℝ) / ((k : ℝ) + 1) ≤ δ / t := by
    calc
      _ = (a * (s : ℝ)) / (a * ((k : ℝ) + 1)) := by
        rw [mul_div_mul_left _ _ ha.ne']
      _ ≤ δ / (a * ((k : ℝ) + 1)) := div_le_div_of_nonneg_right hs (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left hδ ht hfit
  have hbound : 0 ≤ 12 * uvPlaqDefectBound (2 / 3) β := by
    have hb : 0 < β := zero_lt_one.trans_le hβ
    have hlog : 0 ≤ Real.log β := Real.log_nonneg hβ
    unfold uvPlaqDefectBound
    positivity
  calc
    _ ≤ ((s : ℝ) / ((k : ℝ) + 1)) *
          periodicObservation (spatialTorus3D L) β (barePlaquetteDefect q) R 0 :=
      by
        let d := barePlaquetteDefect q
        let c := -(∫ U, d U ∂groundStateMeasure E)
        have hfg (U : SpatialConfig (spatialTorus3D L)) :
            centeredBarePlaquetteDefect E q U = (1 : ℝ) * d U + c := by
          change d U - (∫ V, d V ∂groundStateMeasure E) * 1 = _
          ring
        simpa only [one_pow, mul_one] using
          selectedPositiveIncrement_le_endpoint (zero_le_one.trans hβ) E
            (centeredBarePlaquetteDefect E q) d
            (by simpa using centeredBarePlaquetteDefect_gaugeInvariant E q 1)
            (barePlaquetteDefect_gaugeInvariant q) hfg P R k s hR
    _ ≤ ((s : ℝ) / ((k : ℝ) + 1)) * (12 * uvPlaqDefectBound (2 / 3) β) :=
      mul_le_mul_of_nonneg_left (barePlaquetteEndpoint_le L R hβ q) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hbound

/-- In particular, the high incoming block obeys this uniform estimate for
every spectral cutoff. -/
theorem centeredPlaquetteHighIncrement_le_uv_physicalWindow
    (L R k s : ℕ) [NeZero L] [NeZero R] {β : ℝ} (hβ : 1 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (q : (spatialTorus3D L).Plaq)
    (hR : 2 ≤ R) (θ : ℝ) {a t δ : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hfit : t ≤ a * ((k : ℝ) + 1)) (hs : a * (s : ℝ) ≤ δ) :
    centeredPlaquetteHighIncrement (zero_le_one.trans hβ) E q R k s θ ≤
      (δ / t) * (12 * uvPlaqDefectBound (2 / 3) β) := by
  classical
  unfold centeredPlaquetteHighIncrement
  exact centeredPlaquetteSelectedIncrement_le_uv_physicalWindow L R k s hβ E q _ hR ha ht hfit hs

private theorem centeredPlaquetteHighIncrement_nonneg
    {S : SpatialSlice} {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (q : S.Plaq) (R k s : ℕ) (θ : ℝ) :
    0 ≤ centeredPlaquetteHighIncrement hβ E q R k s θ := by
  classical
  unfold centeredPlaquetteHighIncrement selectedPositiveIncrement
  let ρ := transferValue S hβ E
  have hρ (i : physPosIdx S hβ) : 0 < ρ i := Real.exp_pos _
  apply div_nonneg
  · apply tsum_nonneg
    intro i
    split
    · apply mul_nonneg (pow_nonneg (hρ i).le _)
      apply tsum_nonneg
      intro j
      split
      · rename_i hj
        have hr0 : 0 ≤ ρ j / ρ i := div_nonneg (hρ j).le (hρ i).le
        have hr1 : ρ j / ρ i ≤ 1 := (div_le_one (hρ i)).mpr hj.le
        exact mul_nonneg (mul_nonneg (pow_nonneg hr0 _)
          (sub_nonneg.mpr (pow_le_one₀ hr0 hr1)))
          (sliceMulWeights_nonneg _ _ _ _ _ _)
      · exact le_rfl
    · exact le_rfl
  · exact tsum_nonneg fun _ => (Real.exp_pos _).le

/-- The positive signed high block tends to zero as the bare coupling diverges,
uniformly even when the spatial size, original period, mesh, cutoff, and marked
plaquette vary. The positive physical sampling lower bound and physical increment
upper bound stay fixed. -/
theorem centeredPlaquetteHighIncrement_eventually_lt
    {t δ ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, ∃ hβ : 1 ≤ β,
      ∀ (L R k s : ℕ) [NeZero L] [NeZero R]
        (E : PrincipalEigenpair (spatialTorus3D L) β) (q : (spatialTorus3D L).Plaq)
        (_ : 2 ≤ R) (θ a : ℝ) (_ : 0 < a) (_ : t ≤ a * ((k : ℝ) + 1))
        (_ : a * (s : ℝ) ≤ δ),
        |centeredPlaquetteHighIncrement (zero_le_one.trans hβ) E q R k s θ| < ε := by
  have hlim : Tendsto (fun β => (δ / t) * (12 * uvPlaqDefectBound (2 / 3) β)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_uvPlaqDefectBound_atTop (2 / 3)).const_mul 12).const_mul (δ / t)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlim.eventually_lt_const hε] with β hβ hlim'
  refine ⟨hβ, ?_⟩
  intro L R k s _ _ E q hR θ a ha hfit hs
  rw [abs_of_nonneg (centeredPlaquetteHighIncrement_nonneg (zero_le_one.trans hβ) E q R k s θ)]
  exact (centeredPlaquetteHighIncrement_le_uv_physicalWindow L R k s hβ E q hR θ ha ht hfit hs).trans_lt hlim'

end MathIR.YM.SU2PeriodicPlaquetteConcentration

#print axioms MathIR.YM.SU2PeriodicPlaquetteConcentration.totalDefectIntegral_le

#print axioms MathIR.YM.SU2PeriodicPlaquetteConcentration.barePlaquetteEndpoint_le

#print axioms MathIR.YM.SU2PeriodicPlaquetteConcentration.centeredPlaquetteSelectedIncrement_le_uv_physicalWindow

#print axioms MathIR.YM.SU2PeriodicPlaquetteConcentration.centeredPlaquetteHighIncrement_le_uv_physicalWindow

#print axioms MathIR.YM.SU2PeriodicPlaquetteConcentration.centeredPlaquetteHighIncrement_eventually_lt

#print axioms MathIR.YM.SU2PeriodicPlaquetteConcentration.log_full4DPeriodicWilsonPartition_bounds

#print axioms MathIR.YM.SU2PeriodicPlaquetteConcentration.periodicFreeEnergyPerPlaq_sub_eq_integral

#print axioms MathIR.YM.SU2PeriodicPlaquetteConcentration.log_partition_sub_periodRatio_mul_log_partition
