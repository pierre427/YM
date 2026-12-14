import MathIR.YM.SU2WilsonConjugatedMarkEquation
import MathIR.YM.SU2WilsonPlaquetteTensorConvolution
import MathIR.YM.R2ZeroModeH2RawKineticDefectLBBridge
import MathIR.YM.SU2UnitaryTraceChessboardEscapeBridge

/-!
# Plaquette character projection on finite Wilson slices

The finite-slice analytic projection uses only distinctness of the four
plaquette links. Every spatial torus of side at least two has this property.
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
open MathIR.YM.SU2WeylCharacter

namespace MathIR.YM.SU2WilsonPlaquetteProjectionGram

noncomputable section

variable (S : SpatialSlice)
local notation "Cfg" => SpatialConfig S
local notation "Obs" => BoundedMeasurableObs Cfg
local notation "Haar" => sliceHaar S

/-- The existing matrix plaquette character as a bounded observable. -/
def plaquetteCharacterObs (p : S.Plaq) (n : ℕ) : Obs :=
  contToObs S ⟨fun U => su2MatChar n (plaqHolonomy S U p),
    (continuous_su2MatChar n).comp (continuous_plaqHolonomy S p)⟩

theorem plaquetteCharacterObs_kinetic (β : ℝ) (p : S.Plaq) (hp : Function.Injective (plaquetteEdges S p)) (n : ℕ) (V : Cfg) :
    (∫ U, kineticDensity S β V U * plaquetteCharacterObs S p n U ∂Haar) =
      wilsonCharRatio β n ^ 4 * plaquetteCharacterObs S p n V :=
  integral_kineticDensity_su2MatChar S β p hp n V

/-- Exact character coefficient of the actual mean-one conjugated ground state. -/
theorem conjugated_ground_character_moment (β : ℝ) (E : PrincipalEigenpair S β)
    (p : S.Plaq) (hp : Function.Injective (plaquetteEdges S p)) (n : ℕ) :
    normalizedGroundValue S β E * (∫ U, meanOneGround S β E U *
        plaquetteCharacterObs S p n U ∂Haar) =
      wilsonCharRatio β n ^ 4 * (∫ U, spatialWeight S β U * meanOneGround S β E U *
        plaquetteCharacterObs S p n U ∂Haar) := by
  simpa [doobMarkovOp_one] using
    conjugated_doob_mark_moment S β E 1 (plaquetteCharacterObs S p n)
      (wilsonCharRatio β n ^ 4) (plaquetteCharacterObs_kinetic S β p hp n)

/-- The two actual Wilson plaquette channels test any bounded mark on the
same physical slice, including the stationary-centered origin half-trace. -/
theorem plaquette_gram_of_cross_ne_zero {β : ℝ} (hβ : 0 < β)
    (E : PrincipalEigenpair S β) (p : S.Plaq) (hp : Function.Injective (plaquetteEdges S p)) (f : Obs)
    (hcross :
      let u (n : ℕ) := ∫ U, meanOneGround S β E U * f U * plaquetteCharacterObs S p n U ∂Haar
      let v (n : ℕ) := ∫ U, spatialWeight S β U * meanOneGround S β E U * f U *
        plaquetteCharacterObs S p n U ∂Haar
      wilsonCharRatio β 2 ^ 4 * v 2 * u 1 - wilsonCharRatio β 1 ^ 4 * v 1 * u 2 ≠ 0) :
    0 < canonCorr E (E.ψ0 * f) 2 * canonCorr E (E.ψ0 * f) 4 -
      canonCorr E (E.ψ0 * f) 3 ^ 2 :=
  positive_lag_gram_of_two_kinetic_projections S β E hβ f
    (plaquetteCharacterObs S p 1) (plaquetteCharacterObs S p 2)
    (wilsonCharRatio β 1 ^ 4) (wilsonCharRatio β 2 ^ 4)
    (plaquetteCharacterObs_kinetic S β p hp 1) (plaquetteCharacterObs_kinetic S β p hp 2) hcross

/-- Every ordinary periodic spatial torus has four distinct links at each plaquette. -/
theorem spatialTorus3D_plaquetteEdges_injective {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (p : (spatialTorus3D L).Plaq) :
    Function.Injective (plaquetteEdges (spatialTorus3D L) p) := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ :=
    R2ZeroModeH2RawKineticDefectLBBridge.spatialTorus3D_plaq_edges_distinct hL p
  apply List.Nodup.injective_get
  simp [h01, h02, h03, h12, h13, h23]

/-- The same kinetic projection applies at every plaquette on every torus of
side at least two, with a multiplier independent of the torus size. -/
theorem spatialTorus3D_plaquetteCharacterObs_kinetic {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (β : ℝ) (p : (spatialTorus3D L).Plaq) (n : ℕ) (V : SpatialConfig (spatialTorus3D L)) :
    (∫ U, kineticDensity (spatialTorus3D L) β V U *
      plaquetteCharacterObs (spatialTorus3D L) p n U ∂sliceHaar (spatialTorus3D L)) =
      wilsonCharRatio β n ^ 4 * plaquetteCharacterObs (spatialTorus3D L) p n V :=
  plaquetteCharacterObs_kinetic _ β p (spatialTorus3D_plaquetteEdges_injective hL p) n V

open MathIR.YM.SU2UnitaryTraceChessboardEscape
  (spatialTorus3D_edge_card spatialTorus3D_plaq_card)

/-- The global bounded-test estimate grows as the squared spatial volume.
The factorization of the finite-slice kinetic character is volume independent. -/
theorem spatialTorus3D_weightedGround_integral_taylor {L : ℕ} [NeZero L]
    {β : ℝ} (hβ : 0 ≤ β) (hwindow : β * (9 * (L : ℝ)^3) ≤ 1)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (g : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) {B : ℝ}
    (hg : ∀ U, |g U| ≤ B) :
    |(∫ U, spatialWeight (spatialTorus3D L) β U * meanOneGround (spatialTorus3D L) β E U * g U
      ∂sliceHaar (spatialTorus3D L)) -
      (∫ U, g U ∂sliceHaar (spatialTorus3D L)) -
      β * (∫ U, spatialWilsonAction (spatialTorus3D L) U * g U ∂sliceHaar (spatialTorus3D L))| ≤
      4545 * (L : ℝ)^6 * β^2 * B := by
  have hcut : β * (2 * (Fintype.card (spatialTorus3D L).Edge : ℝ) +
      (Fintype.card (spatialTorus3D L).Plaq : ℝ)) ≤ 1 := by
    rw [spatialTorus3D_edge_card, spatialTorus3D_plaq_card]
    push_cast
    convert hwindow using 1
    ring
  have h := weightedGround_integral_taylor (spatialTorus3D L) β E hβ hcut g hg
  convert h using 1
  simp only [weightedGroundQuadraticCoefficient, groundQuadraticCoefficient,
    spatialTorus3D_edge_card, spatialTorus3D_plaq_card]
  push_cast
  ring


end

end MathIR.YM.SU2WilsonPlaquetteProjectionGram

#print axioms MathIR.YM.SU2WilsonPlaquetteProjectionGram.conjugated_ground_character_moment
#print axioms MathIR.YM.SU2WilsonPlaquetteProjectionGram.plaquette_gram_of_cross_ne_zero
#print axioms MathIR.YM.SU2WilsonPlaquetteProjectionGram.spatialTorus3D_plaquetteCharacterObs_kinetic
#print axioms MathIR.YM.SU2WilsonPlaquetteProjectionGram.spatialTorus3D_weightedGround_integral_taylor
