import MathIR.YM.SU2WilsonPlaquetteProjectionGram
import MathIR.YM.SU2SideThreePlaquetteHaarMoments

/-!
# The two-channel Gram test on the actual side-three plaquette

The kinetic projection factors here are proved Wilson character ratios.
The only remaining input to the two-channel test is the nonvanishing of
the two marked integrals on the actual conjugated ground state.
-/

set_option autoImplicit false

open MeasureTheory
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.CanonicalTwoTimeWindow
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2NonAbelianHigherValencePolymer
open MathIR.YM.SU2WilsonConjugatedGroundSmallCoupling
open MathIR.YM.SU2WilsonConjugatedMarkEquation
open MathIR.YM.SU2WilsonPlaquetteTensorConvolution
open MathIR.YM.SU2SideThreePlaquetteHaarMoments
open MathIR.YM.SU2WeylCharacter

namespace MathIR.YM.SU2SideThreePlaquetteProjectionGram

noncomputable section

local notation "S" => spatialTorus3D 3
local notation "Cfg" => SpatialConfig S
local notation "Obs" => BoundedMeasurableObs Cfg
local notation "Haar" => sliceHaar S

/-- The existing matrix plaquette character as a bounded observable. -/
def plaquetteCharacterObs (p : (S).Plaq) (n : ℕ) : Obs :=
  contToObs S ⟨fun U => su2MatChar n (plaqHolonomy S U p),
    (continuous_su2MatChar n).comp (continuous_plaqHolonomy S p)⟩

theorem plaquetteCharacterObs_kinetic (β : ℝ) (p : (S).Plaq) (n : ℕ) (V : Cfg) :
    (∫ U, kineticDensity S β V U * plaquetteCharacterObs p n U ∂Haar) =
      wilsonCharRatio β n ^ 4 * plaquetteCharacterObs p n V :=
  SU2WilsonPlaquetteProjectionGram.spatialTorus3D_plaquetteCharacterObs_kinetic (by decide) β p n V

/-- Exact character coefficient of the actual mean-one conjugated ground state. -/
theorem conjugated_ground_character_moment (β : ℝ) (E : PrincipalEigenpair S β)
    (p : (S).Plaq) (n : ℕ) :
    normalizedGroundValue S β E * (∫ U, meanOneGround S β E U *
        plaquetteCharacterObs p n U ∂Haar) =
      wilsonCharRatio β n ^ 4 * (∫ U, spatialWeight S β U * meanOneGround S β E U *
        plaquetteCharacterObs p n U ∂Haar) :=
  SU2WilsonPlaquetteProjectionGram.conjugated_ground_character_moment S β E p
    (SU2WilsonPlaquetteProjectionGram.spatialTorus3D_plaquetteEdges_injective (by decide) p) n

/-- The two actual Wilson plaquette channels test any bounded mark on the
same physical slice, including the stationary-centered origin half-trace. -/
theorem plaquette_gram_of_cross_ne_zero {β : ℝ} (hβ : 0 < β)
    (E : PrincipalEigenpair S β) (p : (S).Plaq) (f : Obs)
    (hcross :
      let u (n : ℕ) := ∫ U, meanOneGround S β E U * f U * plaquetteCharacterObs p n U ∂Haar
      let v (n : ℕ) := ∫ U, spatialWeight S β U * meanOneGround S β E U * f U *
        plaquetteCharacterObs p n U ∂Haar
      wilsonCharRatio β 2 ^ 4 * v 2 * u 1 - wilsonCharRatio β 1 ^ 4 * v 1 * u 2 ≠ 0) :
    0 < canonCorr E (E.ψ0 * f) 2 * canonCorr E (E.ψ0 * f) 4 -
      canonCorr E (E.ψ0 * f) 3 ^ 2 :=
  SU2WilsonPlaquetteProjectionGram.plaquette_gram_of_cross_ne_zero S hβ E p
    (SU2WilsonPlaquetteProjectionGram.spatialTorus3D_plaquetteEdges_injective (by decide) p) f hcross

end

end MathIR.YM.SU2SideThreePlaquetteProjectionGram

#print axioms MathIR.YM.SU2SideThreePlaquetteProjectionGram.conjugated_ground_character_moment
#print axioms MathIR.YM.SU2SideThreePlaquetteProjectionGram.plaquette_gram_of_cross_ne_zero
