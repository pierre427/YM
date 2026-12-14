import MathIR.YM.SU2SlicePolynomialFeatureDensity
import MathIR.YM.SU2SpatialTorusPlaquetteHaarMoments

/-! Specialization of the spatial torus Haar moments at the side-three origin. -/

set_option autoImplicit false

namespace MathIR.YM.SU2SideThreePlaquetteHaarMoments

open MeasureTheory
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2NonAbelianHigherValencePolymer

noncomputable section

local notation "S" => spatialTorus3D 3
local notation "X" => SpatialConfig S
local notation "μ₃" => sliceHaar S

/-- Chosen origin plaquette in the first spatial plane of the side-three torus. -/
def originPlaquette : (S).Plaq := ((0, 0, 0), 0)

/-- Normalized oriented plaquette half-trace on the physical slice. -/
def plaquetteHalfTrace (p : (S).Plaq) (U : X) : ℝ :=
  halfReTr (plaqHolonomy S U p)

/-- The physical plaquette holonomy has exactly the single-link Haar law in
the product-Haar slice. The proof resamples only the first boundary link. -/
theorem integral_plaqHolonomy_eq_haar (q : (S).Plaq) (F : SU2Mat → ℝ) (hF : Continuous F) :
    (∫ U, F (plaqHolonomy S U q) ∂μ₃) = ∫ G, F G ∂su2Haar :=
  SU2SpatialTorusPlaquetteHaarMoments.integral_plaqHolonomy_eq_haar (by decide) q F hF

/-- Every mixed Haar moment with the spatial Wilson action reduces exactly
to the marked origin plaquette. All other summands are odd in an external link. -/
theorem integral_spatialWilsonAction_mul_origin_eq_haar (F : SU2Mat → ℝ) (hF : Continuous F) :
    (∫ U, spatialWilsonAction S U * F (plaqHolonomy S U originPlaquette) ∂μ₃) =
      ∫ G, halfReTr G * F G ∂su2Haar :=
  SU2SpatialTorusPlaquetteHaarMoments.integral_spatialWilsonAction_mul_plaq_eq_haar (by decide) originPlaquette F hF

/-- The physical slice moment of the spatial Wilson action with the
highest-weight-one character of the origin plaquette is exactly one half. -/
theorem integral_spatialWilsonAction_mul_chi_one :
    (∫ U, spatialWilsonAction S U * su2MatChar 1 (plaqHolonomy S U originPlaquette) ∂μ₃) =
      1 / 2 :=
  SU2SpatialTorusPlaquetteHaarMoments.integral_spatialWilsonAction_mul_chi_one (by decide) originPlaquette

/-- The spatial Wilson action has zero Haar moment against the
highest-weight-two character of the origin plaquette. -/
theorem integral_spatialWilsonAction_mul_chi_two :
    (∫ U, spatialWilsonAction S U * su2MatChar 2 (plaqHolonomy S U originPlaquette) ∂μ₃) =
      0 :=
  SU2SpatialTorusPlaquetteHaarMoments.integral_spatialWilsonAction_mul_chi_two (by decide) originPlaquette

/-- The physical slice moment of the spatial Wilson action with the origin
half-trace times the highest-weight-two character is exactly one quarter. -/
theorem integral_spatialWilsonAction_mul_x_chi_two :
    (∫ U, spatialWilsonAction S U *
      (plaquetteHalfTrace originPlaquette U * su2MatChar 2 (plaqHolonomy S U originPlaquette))
      ∂μ₃) = 1 / 4 :=
  SU2SpatialTorusPlaquetteHaarMoments.integral_spatialWilsonAction_mul_x_chi_two (by decide) originPlaquette

/-- The origin highest-weight-one character is centered under product Haar. -/
theorem integral_origin_chi_one :
    (∫ U, su2MatChar 1 (plaqHolonomy S U originPlaquette) ∂μ₃) = 0 :=
  SU2SpatialTorusPlaquetteHaarMoments.integral_plaq_chi_one (by decide) originPlaquette

/-- The origin highest-weight-two character is centered under product Haar. -/
theorem integral_origin_chi_two :
    (∫ U, su2MatChar 2 (plaqHolonomy S U originPlaquette) ∂μ₃) = 0 :=
  SU2SpatialTorusPlaquetteHaarMoments.integral_plaq_chi_two (by decide) originPlaquette

/-- The origin half-trace times its highest-weight-two character is centered
under product Haar. -/
theorem integral_origin_x_chi_two :
    (∫ U, plaquetteHalfTrace originPlaquette U * su2MatChar 2 (plaqHolonomy S U originPlaquette)
      ∂μ₃) = 0 :=
  SU2SpatialTorusPlaquetteHaarMoments.integral_plaq_x_chi_two (by decide) originPlaquette

end

end MathIR.YM.SU2SideThreePlaquetteHaarMoments

#print axioms MathIR.YM.SU2SideThreePlaquetteHaarMoments.integral_plaqHolonomy_eq_haar
#print axioms MathIR.YM.SU2SideThreePlaquetteHaarMoments.integral_spatialWilsonAction_mul_origin_eq_haar
#print axioms MathIR.YM.SU2SideThreePlaquetteHaarMoments.integral_spatialWilsonAction_mul_chi_one
#print axioms MathIR.YM.SU2SideThreePlaquetteHaarMoments.integral_spatialWilsonAction_mul_x_chi_two
#print axioms MathIR.YM.SU2SideThreePlaquetteHaarMoments.integral_spatialWilsonAction_mul_chi_two
