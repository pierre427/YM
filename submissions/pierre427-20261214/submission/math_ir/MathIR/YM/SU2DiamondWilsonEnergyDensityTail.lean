import MathIR.YM.SU2DiamondTorusDiagonalReflectionPositivityBridge
import MathIR.YM.SU2CanonicalHaarWeylUnificationBridge
import MathIR.YM.SU2SmallFieldHaarVolumeBridge
import MathIR.YM.CanonicalSU2WilsonTrunkBridge
import MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDysonBridge

/-! # Full-law concentration of the untwisted diamond Wilson action density -/

open MeasureTheory
open scoped Classical ENNReal
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU2DiamondTorusDiagonalReflectionPositivityBridge
open MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDyson (plaquette_defect_four_link_le)

namespace MathIR.YM.SU2DiamondWilsonEnergyDensityTail

variable {M N L1 L2 : ℕ} [NeZero M] [NeZero N] [NeZero L1] [NeZero L2]

/-- Total half-trace defect of the actual untwisted diamond configuration. -/
noncomputable def totalDefect (U : DiamondConfig M N L1 L2) : ℝ :=
  ∑ p : DiamondPlaq M N L1 L2, (1 - SU2.halfTr (diamondPlaqHolonomy U p))

/-- Event that the average Wilson plaquette defect is at least `t`. -/
def energyDensityEvent (t : ℝ) : Set (DiamondConfig M N L1 L2) :=
  {U | t * (Fintype.card (DiamondPlaq M N L1 L2) : ℝ) ≤ totalDefect U}

/-- One-link Haar identity neighborhood used to lower bound the partition
function of the unconditioned law. -/
def linkNeighborhood (δ : ℝ) : Set SU2 := {u | 1 - SU2.halfTr u < δ / 16}

private theorem isOpen_linkNeighborhood (δ : ℝ) : IsOpen (linkNeighborhood δ) :=
  isOpen_lt (continuous_const.sub continuous_a0) continuous_const

theorem linkNeighborhood_mass_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < su2Haar.real (linkNeighborhood δ) := by
  have hn : (linkNeighborhood δ).Nonempty := ⟨1, by
    change 1 - SU2.halfTr 1 < δ / 16
    have hone : SU2.halfTr (1 : SU2) = 1 := rfl
    rw [hone, sub_self]
    positivity⟩
  have hm := (isOpen_linkNeighborhood δ).measure_pos su2Haar hn
  exact ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)

private def allNear (δ : ℝ) : Set (DiamondConfig M N L1 L2) :=
  Set.univ.pi (fun _ => linkNeighborhood δ)

private theorem allNear_measureReal (δ : ℝ) :
    (dProdHaar (DiamondLink M N L1 L2)).real (allNear δ) =
      (su2Haar.real (linkNeighborhood δ)) ^ Fintype.card (DiamondLink M N L1 L2) := by
  simp only [Measure.real, dProdHaar, allNear, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
    ENNReal.toReal_pow]

private theorem totalDefect_allNear {δ : ℝ} (hδ : 0 < δ)
    {U : DiamondConfig M N L1 L2} (hU : U ∈ allNear δ) :
    totalDefect U ≤ δ * Fintype.card (DiamondPlaq M N L1 L2) := by
  have hu (e : DiamondLink M N L1 L2) : 1 - SU2.halfTr (U e) ≤ δ / 16 :=
    (hU e (Set.mem_univ _)).le
  unfold totalDefect
  calc
    _ ≤ ∑ _ : DiamondPlaq M N L1 L2, δ := by
      refine Finset.sum_le_sum (fun p _ => ?_)
      unfold diamondPlaqHolonomy
      rw [mul_assoc, mul_assoc]
      exact (plaquette_defect_four_link_le (δ := δ / 16) (by positivity)
        (hu _) (hu _) (hu _) (hu _)).trans_eq (by ring)
    _ = _ := by simp [mul_comm]

private theorem continuous_totalDefect :
    Continuous (totalDefect (M := M) (N := N) (L1 := L1) (L2 := L2)) := by
  unfold totalDefect
  refine continuous_finsetSum _ (fun p _ => continuous_const.sub (continuous_a0.comp ?_))
  unfold diamondPlaqHolonomy
  have he (l : DiamondLink M N L1 L2) : Continuous (fun U : DiamondConfig M N L1 L2 => U l) :=
    continuous_apply l
  exact (((he _).mul (he _)).mul (he _).inv).mul (he _).inv

private noncomputable def centeredWeight (β : ℝ) (U : DiamondConfig M N L1 L2) : ℝ :=
  Real.exp (-β * totalDefect U)

private theorem centeredWeight_integrable (β : ℝ) :
    Integrable (centeredWeight (M := M) (N := N) (L1 := L1) (L2 := L2) β)
      (dProdHaar (DiamondLink M N L1 L2)) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_totalDefect)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem partition_lower {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) :
    Real.exp (-β * (δ * Fintype.card (DiamondPlaq M N L1 L2))) *
        (su2Haar.real (linkNeighborhood δ)) ^ Fintype.card (DiamondLink M N L1 L2) ≤
      ∫ U, centeredWeight β U ∂dProdHaar (DiamondLink M N L1 L2) := by
  let C := Real.exp (-β * (δ * Fintype.card (DiamondPlaq M N L1 L2)))
  calc
    _ = ∫ _U in allNear δ, C ∂dProdHaar (DiamondLink M N L1 L2) := by
      rw [integral_const, measureReal_restrict_apply_univ, allNear_measureReal, smul_eq_mul, mul_comm]
    _ ≤ ∫ U in allNear δ, centeredWeight β U ∂dProdHaar (DiamondLink M N L1 L2) := by
      apply setIntegral_mono_on (integrable_const C).integrableOn (centeredWeight_integrable β).integrableOn
        (MeasurableSet.univ_pi (fun _ => (isOpen_linkNeighborhood δ).measurableSet))
      intro U hU
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (totalDefect_allNear hδ hU) (neg_nonpos.mpr hβ))
    _ ≤ _ := setIntegral_le_integral (centeredWeight_integrable β)
      (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))

private theorem numerator_upper {β t : ℝ} (hβ : 0 ≤ β) :
    (∫ U in energyDensityEvent t, centeredWeight β U ∂dProdHaar (DiamondLink M N L1 L2)) ≤
      Real.exp (-β * (t * Fintype.card (DiamondPlaq M N L1 L2))) := by
  let C := Real.exp (-β * (t * Fintype.card (DiamondPlaq M N L1 L2)))
  calc
    _ ≤ ∫ _U in energyDensityEvent t, C ∂dProdHaar (DiamondLink M N L1 L2) := by
      apply setIntegral_mono_on (centeredWeight_integrable β).integrableOn (integrable_const C).integrableOn
        (measurableSet_le measurable_const continuous_totalDefect.measurable)
      intro U hU
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hU (neg_nonpos.mpr hβ))
    _ ≤ C := by
      rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
      exact mul_le_of_le_one_left (Real.exp_pos _).le measureReal_le_one

private theorem full_expect_centered (β : ℝ) (F : DiamondConfig M N L1 L2 → ℝ) :
    diamondWilsonExpect β untwistedSign F =
    (∫ U, F U * centeredWeight β U ∂dProdHaar (DiamondLink M N L1 L2)) /
      ∫ U, centeredWeight β U ∂dProdHaar (DiamondLink M N L1 L2) := by
  let C := Real.exp (β * Fintype.card (DiamondPlaq M N L1 L2))
  have h (U : DiamondConfig M N L1 L2) :
      diamondWilsonWeight β untwistedSign U = C * centeredWeight β U := by
    simp only [C, centeredWeight, totalDefect, diamondWilsonWeight, untwistedSign, one_mul,
      ← Real.exp_add, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    ring
  unfold diamondWilsonExpect diamondWilsonZ
  simp_rw [h, ← mul_assoc, mul_comm _ C, mul_assoc]
  rw [integral_const_mul, integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- Full Wilson probability of a large average plaquette defect. The
normalization is that of the unconditioned diamond law. -/
theorem energyDensity_tail {β t δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) :
    diamondWilsonExpect (M := M) (N := N) (L1 := L1) (L2 := L2) β untwistedSign
        ((energyDensityEvent t).indicator (fun _ => 1)) ≤
      Real.exp (-β * ((t - δ) * Fintype.card (DiamondPlaq M N L1 L2))) /
        (su2Haar.real (linkNeighborhood δ)) ^ Fintype.card (DiamondLink M N L1 L2) := by
  let B := energyDensityEvent (M := M) (N := N) (L1 := L1) (L2 := L2) t
  have hB : MeasurableSet B := measurableSet_le measurable_const continuous_totalDefect.measurable
  have hI : (fun U => B.indicator (fun _ => (1 : ℝ)) U * centeredWeight β U) =
      B.indicator (centeredWeight β) := by
    funext U
    by_cases hu : U ∈ B <;> simp [Set.indicator, hu]
  rw [full_expect_centered, hI, integral_indicator hB]
  have hpos : 0 < Real.exp (-β * (δ * Fintype.card (DiamondPlaq M N L1 L2))) *
        (su2Haar.real (linkNeighborhood δ)) ^ Fintype.card (DiamondLink M N L1 L2) :=
    mul_pos (Real.exp_pos _) (pow_pos (linkNeighborhood_mass_pos hδ) _)
  have hlo := partition_lower (M := M) (N := N) (L1 := L1) (L2 := L2) hβ hδ
  refine (div_le_div_of_nonneg_left (integral_nonneg (fun _ => (Real.exp_pos _).le))
    hpos hlo).trans ?_
  refine (div_le_div_of_nonneg_right (numerator_upper (M := M) (N := N) (L1 := L1) (L2 := L2) hβ) hpos.le).trans_eq ?_
  rw [← div_div, ← Real.exp_sub]
  congr 2
  ring

/-- At fixed positive defect thresholds, sufficiently large `β` gives
exponential suppression in the number of diamond sites; the coupling
condition is independent of all periods. -/
theorem energyDensity_tail_exp {β t δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ)
    (hβlog : 4 * (-Real.log (su2Haar.real (linkNeighborhood δ))) ≤ 3 * β * (t - δ)) :
    diamondWilsonExpect (M := M) (N := N) (L1 := L1) (L2 := L2) β untwistedSign
        ((energyDensityEvent t).indicator (fun _ => 1)) ≤
      Real.exp (-(3 * β * (t - δ)) * Fintype.card (DiamondSite M N L1 L2)) := by
  refine (energyDensity_tail hβ hδ).trans ?_
  rw [← Real.exp_log (linkNeighborhood_mass_pos hδ), ← Real.exp_nat_mul, ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  have hL : Fintype.card (DiamondLink M N L1 L2) =
      Fintype.card (DiamondSite M N L1 L2) * 4 := by
    change Fintype.card (DiamondSite M N L1 L2 × Fin 4) = _
    rw [Fintype.card_prod, Fintype.card_fin]
  have hP : Fintype.card (DiamondPlaq M N L1 L2) =
      Fintype.card (DiamondSite M N L1 L2) * 6 := by
    change Fintype.card (DiamondSite M N L1 L2 × _) = _
    rw [Fintype.card_prod, MathIR.YM.SU24DTorusReflectionPositivityAndLargeField.card_orient4D]
  simp only [hL, hP, Nat.cast_mul, Nat.cast_ofNat]
  have hv : 0 ≤ (Fintype.card (DiamondSite M N L1 L2) : ℝ) := by positivity
  calc
    _ = (-6 * β * (t - δ) + 4 * (-Real.log (su2Haar.real (linkNeighborhood δ)))) *
        Fintype.card (DiamondSite M N L1 L2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      calc
        _ ≤ -6 * β * (t - δ) + 3 * β * (t - δ) := by
          simpa only [add_comm] using (add_le_add_left hβlog (-6 * β * (t - δ)))
        _ = _ := by ring) hv

/-- Explicit lower bound on the one-link mass, transported from the
canonical SU(2) semicircle cap estimate. -/
theorem linkNeighborhood_mass_lower {δ : ℝ} (hδ : 0 < δ) (hδmax : δ ≤ 32) :
    (1 / (4 * Real.pi)) * ((δ / 32) * Real.sqrt (δ / 32)) ≤ su2Haar.real (linkNeighborhood δ) := by
  let cap := MathIR.YM.SU2SmallFieldHaarVolume.su2Cap (δ / 32)
  let φ := MathIR.YM.CanonicalSU2WilsonTrunkBridge.gaugeToPhys
  have hmp := MathIR.YM.CanonicalSU2WilsonTrunkBridge.measurePreserving_gaugeToPhys
  have hcap := MathIR.YM.SU2SmallFieldHaarVolume.su2Cap_measure_ge
    MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2
    MathIR.YM.SU2CanonicalHaarWeylUnification.hasWeylSemicircleLaw_canonicalHaarSU2
    (show 0 < δ / 32 by positivity) (show δ / 32 ≤ 1 by linarith)
  change _ ≤ (MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2 cap).toReal at hcap
  rw [← hmp.map_eq, Measure.map_apply hmp.measurable
    (MathIR.YM.SU2SmallFieldHaarVolume.measurableSet_su2Cap _)] at hcap
  refine hcap.trans (measureReal_mono (s₁ := φ ⁻¹' cap) ?_)
  intro x hx
  change 1 - MathIR.YM.SU2PhysicalWilson.halfTr (φ x) ≤ δ / 32 at hx
  change 1 - SU2.halfTr x < δ / 16
  rw [MathIR.YM.CanonicalSU2WilsonTrunkBridge.halfTr_gaugeToPhys] at hx
  linarith

#print axioms energyDensity_tail_exp
#print axioms linkNeighborhood_mass_lower

end MathIR.YM.SU2DiamondWilsonEnergyDensityTail
