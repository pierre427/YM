import MathIR.YM.SU2WilsonBoxPurity
import MathIR.YM.SU2PeriodicTorus4DFreeEnergyAndConditionalGapBridge

/-! Response of the actual Wilson cube partition to mismatched bare couplings. -/
set_option autoImplicit false

noncomputable section

open MeasureTheory
open MathIR.YM.SU2WilsonBoxPurity
open MathIR.YM.SU2WilsonRectangularAllLinks
open MathIR.YM.SU2WilsonFreeEnergy
open MathIR.YM.SU2PeriodicTorus4DFreeEnergyAndConditionalGap
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2PeriodicTorus4D
open MathIR.YM.SU2CanonicalHaarWeylUnification

namespace MathIR.YM.SU2WilsonBoxCouplingSensitivity

/-- Log partition in the plaquette-defect convention, with probability Haar. -/
def defectLogZ (L : ℕ) (β : ℝ) : ℝ :=
  Real.log (partition (cube L) β) - 6 * (L : ℝ)^4 * β

/-- The defect partition in cube coordinates agrees with the direct Haar integral. -/
theorem defectLogZ_eq (L : ℕ) (hL : 2 ≤ L) (β : ℝ) :
    let Λ := periodicTorus4D L L L L hL hL hL hL
    let μ := prodHaarMeasure Λ.E canonicalHaarSU2
    defectLogZ L β = Real.log (smallFieldZ β Λ μ) := by
  intro Λ μ
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_prodHaarMeasure _ _
  have hp : (Λ.P : ℝ) = 6 * (L : ℝ)^4 := by
    change ((6 * (L * L * L * L) : ℕ) : ℝ) = _
    push_cast
    ring
  have hZ : partition (cube L) β = wilsonZ β Λ μ := by
    unfold partition
    have h : ∀ i, 2 ≤ cube L i := fun _ => hL
    rw [dif_pos h]
    rfl
  rw [defectLogZ, hZ, smallFieldZ_eq_exp_mul_wilsonZ,
    Real.log_mul (Real.exp_pos _).ne' (wilsonZ_pos β Λ μ).ne', Real.log_exp, hp]
  ring

/-- Even after the field-independent Wilson shift, coupling sensitivity is
at least extensive divided by the larger coupling. This is a bound for
changing the coupling of one arm while holding its torus fixed. -/
theorem defectLogZ_coupling_decrease {L : ℕ} (hL : 2 ≤ L) {β γ : ℝ}
    (hβ : 0 ≤ β) (hβγ : β ≤ γ) :
    (6 * (L : ℝ)^4 / (4 * γ + 1)) * (γ - β) ≤
      defectLogZ L β - defectLogZ L γ := by
  let Λ := periodicTorus4D L L L L hL hL hL hL
  let μ := prodHaarMeasure Λ.E canonicalHaarSU2
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_prodHaarMeasure _ _
  let c := (6 * (L : ℝ)^4 / (4 * γ + 1))
  let F : ℝ → ℝ := fun s => -Real.log (smallFieldZ s Λ μ) - c * s
  have hD (s : ℝ) : HasDerivAt F
      ((∫ U, wilsonDefect Λ U ∂(wilsonMeasure s Λ μ)) - c) s := by
    exact (hasDerivAt_neg_log_smallFieldZ Λ μ s).sub
      (by simpa only [id, mul_one] using (hasDerivAt_id s).const_mul c)
  have hp : (Λ.P : ℝ) = 6 * (L : ℝ)^4 := by
    change ((6 * (L * L * L * L) : ℕ) : ℝ) = _
    push_cast
    ring
  have hp_pos : (0 : ℝ) < Λ.P := by
    rw [hp]
    positivity
  have hmono : MonotoneOn F (Set.Icc β γ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc β γ) ?_ ?_ ?_
    · exact fun s _ => (hD s).continuousAt.continuousWithinAt
    · exact fun s _ => (hD s).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : s ∈ Set.Icc β γ := interior_subset hs
      have hs0 : 0 ≤ s := hβ.trans hs'.1
      have hden : 0 < 4 * s + 1 := by linarith
      have h := periodicTorus4D_avg_plaq_defect_ge_inv L L L L hL hL hL hL hs0
      have hA : (Λ.P : ℝ) / (4 * s + 1) ≤
          ∫ U, wilsonDefect Λ U ∂(wilsonMeasure s Λ μ) := by
        change 1 / (4 * s + 1) ≤ (1 / (Λ.P : ℝ)) *
          ∫ U, wilsonDefect Λ U ∂(wilsonMeasure s Λ μ) at h
        rw [one_div_mul_eq_div] at h
        simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using (le_div_iff₀ hp_pos).mp h
      have hc : c ≤ (Λ.P : ℝ) / (4 * s + 1) := by
        dsimp only [c]
        rw [hp]
        exact div_le_div_of_nonneg_left (by positivity) hden (by linarith [hs'.2])
      rw [(hD s).deriv]
      exact sub_nonneg.mpr (hc.trans hA)
  have he := hmono (Set.left_mem_Icc.mpr hβγ) (Set.right_mem_Icc.mpr hβγ) hβγ
  change -Real.log (smallFieldZ β Λ μ) - c * β ≤
    -Real.log (smallFieldZ γ Λ μ) - c * γ at he
  rw [defectLogZ_eq L hL β, defectLogZ_eq L hL γ]
  change c * (γ - β) ≤ Real.log (smallFieldZ β Λ μ) - Real.log (smallFieldZ γ Λ μ)
  linarith

/-- Bracketing the target coupling with two different bare couplings gives
an upper bound on its seed, but incurs a strictly extensive penalty for
separating the two couplings. -/
theorem cubeDeficit_add_coupling_width_le {L : ℕ} (hL : 2 ≤ L)
    {α β γ : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβγ : β ≤ γ) :
    cubeDeficit L β + (96 * (L : ℝ)^4 / (4 * γ + 1)) * (γ - α) ≤
      16 * defectLogZ L α - defectLogZ (2*L) γ := by
  have hβ : 0 ≤ β := hα.trans hαβ
  have h₁ := defectLogZ_coupling_decrease hL hα hαβ
  have h₂ := defectLogZ_coupling_decrease (L := 2*L) (by omega) hβ hβγ
  have hden : 0 < 4 * β + 1 := by linarith
  have hs : 6 * (L : ℝ)^4 / (4 * γ + 1) ≤ 6 * (L : ℝ)^4 / (4 * β + 1) :=
    div_le_div_of_nonneg_left (by positivity) hden (by linarith)
  replace h₁ := (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hαβ)).trans h₁
  have hSame :
      cubeDeficit L β = 16 * defectLogZ L β - defectLogZ (2*L) β := by
    unfold cubeDeficit defectLogZ
    change 16 * Real.log (partition (cube L) β) - Real.log (partition (cube (2*L)) β) = _
    push_cast
    ring
  rw [hSame]
  push_cast at h₂
  calc
    _ = 16 * defectLogZ L β - defectLogZ (2*L) β +
        16 * (6 * (L : ℝ)^4 / (4 * γ + 1) * (β - α)) +
        (6 * (2 * (L : ℝ))^4 / (4 * γ + 1)) * (γ - β) := by ring
    _ ≤ _ := by linarith

/-- A contrast computed at bracketing bare couplings can pass the seed
threshold only if the coupling interval shrinks at the stated rate. -/
theorem coupling_width_le_of_bracketed_cube_seed {L : ℕ} (hL : 2 ≤ L)
    {α β γ : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβγ : β ≤ γ)
    (hSeed : 16 * defectLogZ L α - defectLogZ (2*L) γ ≤ 1/30000) :
    γ - α ≤ (4 * γ + 1) / (2880000 * (L : ℝ)^4) := by
  have h := (cubeDeficit_add_coupling_width_le hL hα hαβ hβγ).trans hSeed
  have hn := cubeDeficit_nonneg hL (hα.trans hαβ)
  have hγ : 0 ≤ γ := hα.trans (hαβ.trans hβγ)
  have hden : 0 < 4 * γ + 1 := by linarith
  have hnum : 0 < 2880000 * (L : ℝ)^4 := by positivity
  have h' : (96 * (L : ℝ)^4 * (γ - α)) / (4 * γ + 1) ≤ 1/30000 := by
    rw [← div_mul_eq_mul_div]
    linarith
  exact (le_div_iff₀ hnum).mpr (by
    have hb := (div_le_iff₀ hden).mp h'
    nlinarith only [hb])

end MathIR.YM.SU2WilsonBoxCouplingSensitivity

#print axioms MathIR.YM.SU2WilsonBoxCouplingSensitivity.defectLogZ_coupling_decrease
#print axioms MathIR.YM.SU2WilsonBoxCouplingSensitivity.cubeDeficit_add_coupling_width_le
#print axioms MathIR.YM.SU2WilsonBoxCouplingSensitivity.coupling_width_le_of_bracketed_cube_seed

#print axioms MathIR.YM.SU2WilsonBoxCouplingSensitivity.defectLogZ_eq
