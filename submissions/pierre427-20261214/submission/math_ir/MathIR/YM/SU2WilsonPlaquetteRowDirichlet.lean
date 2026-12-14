import MathIR.YM.SU2WilsonWindingPivotDissipation
import MathIR.YM.SU2WilsonStationaryPlaquetteDirichlet
import MathIR.YM.SU2WilsonPlaquetteRowRefresh

/-!
# Native Dirichlet energy of a weighted plaquette row

On the actual stationary three-slice law the end slice is fixed during the
central product refresh. The integrated squared increment is twice the
one-step physical Dirichlet form.
-/

set_option autoImplicit false

namespace MathIR.YM.SU2WilsonPlaquetteRowDirichlet

open MeasureTheory
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.ResamplingTransferComparator (doob_dirichlet_eq)
open MathIR.YM.SU2VolumeUniformLocalDoobEscape (incidentPlaqs)
open MathIR.YM.SU2WilsonNestedBlockingInstantiation (doobDissip)
open MathIR.YM.SU2WilsonProjectedPivotVariance (projectedPivotRadius)
open MathIR.YM.SU2WilsonProjectedWindingStrip (projectedStapleConstant)
open MathIR.YM.SU2WilsonStationaryPlaquetteDirichlet
open MathIR.YM.SU2JointPlaquetteHubFlow (parallelXYRow privateFirstLinks_parallelXYRow PrivateFirstLinks)
open MathIR.YM.SU2WilsonPlaquetteRowRefresh
open MathIR.YM.SU2WilsonWindingPivotDissipation
open MathIR.YM.SU2WilsonWindingPivotProduct
open MathIR.YM.VacuumThreeSliceLawWitness (threeSliceLaw)
open MathIR.YM.WilsonTimeMomentCertificate (centeredBarePlaquetteDefect)

noncomputable section

variable {L : ℕ} [NeZero L] {β : ℝ}
local notation "S" => spatialTorus3D L
local notation "Cfg" => SpatialConfig S
local notation "Triple" => (Cfg × Cfg) × Cfg
local notation "Edge" => SpatialSlice.Edge S
local notation "Obs" => BoundedMeasurableObs Cfg

private theorem productRefresh_middle_end_sq (f : Obs) (p : Triple)
    (es : List Edge) :
    let F := atMiddle f
    let G := atEnd f
    productRefresh (β := β) ((F-G)*(F-G)) p es p =
      productRefresh (β := β) ((F-f p.2 • 1)*(F-f p.2 • 1)) p es p := by
  intro F G
  suffices h : ∀ (q : Triple), q.2 = p.2 →
      productRefresh (β := β) ((F-G)*(F-G)) p es q =
        productRefresh (β := β) ((F-f p.2 • 1)*(F-f p.2 • 1)) p es q from h p rfl
  induction es with
  | nil =>
    intro q hq
    change (f q.1.2 - f q.2)*(f q.1.2 - f q.2) =
      (f q.1.2 - f p.2*1)*(f q.1.2 - f p.2*1)
    rw [hq, mul_one]
  | cons e es ih =>
    intro q hq
    rw [productRefresh, productRefresh]
    exact integral_congr_ae (ae_of_all _ fun g => ih _ hq)

/-- A pointwise floor on the frozen-end residual transfers to native
one-step Wilson dissipation. -/
private theorem half_frozen_middle_square_le_doobDissip (hL : 2 ≤ L)
    (E : PrincipalEigenpair S β) (f : Obs) (es : List Edge)
    (hdis : es.Pairwise fun e g => Disjoint (incidentPlaqs e) (incidentPlaqs g))
    (r : ℝ) (hLower : ∀ p : Triple,
      r ≤ productRefresh (β := β)
        ((atMiddle f-f p.2 • 1)*(atMiddle f-f p.2 • 1)) p es p) :
    r/2 ≤ doobDissip E 1 f := by
  let μ := threeSliceLaw E
  let F := atMiddle f
  let G := atEnd f
  let H := (F-G)*(F-G)
  let A := productRefreshObs (β := β) hL H es
  have hpoint (p : Triple) : r ≤ A p := by
    rw [productRefreshObs_apply hL H es hdis, productRefresh_middle_end_sq]
    exact hLower p
  have hi := integral_mono (integrable_const r) (A.integrable μ) hpoint
  have hEq : (∫ p, A p ∂μ) = ∫ p, (f p.1.2 - f p.2)^2 ∂μ := by
    calc
      _ = ∫ p, productRefresh (β := β) H p es p ∂μ :=
        integral_congr_ae (ae_of_all _ fun p => productRefreshObs_apply hL H es hdis p)
      _ = ∫ p, H p ∂μ := (integral_threeSliceLaw_product_refresh hL E H es hdis).symm
      _ = _ := integral_congr_ae (ae_of_all _ fun p => (pow_two _).symm)
  rw [integral_const, probReal_univ, one_smul, hEq,
    integral_middle_end_sq_eq_two_transferDirichlet, doob_dirichlet_eq E f] at hi
  rw [doobDissip, Function.iterate_one, l2Inner_sub_right]
  linarith only [hi]

/-- Uniform native dissipation scale for the coupling-rescaled row. -/
def plaquetteRowDissipationFloor : ℝ := 1 / (4 * (28 * projectedStapleConstant)^2)

theorem plaquetteRowDissipationFloor_pos : 0 < plaquetteRowDissipationFloor := by
  unfold plaquetteRowDissipationFloor projectedStapleConstant
  positivity

/-- The exact projected floor for any marked plaquette family with private
first links and disjoint incidence in the native Wilson conditional law. -/
theorem rescaledPlaquetteFamily_doobDissip_ge_projected {ι : Type*} [Fintype ι]
    (E : PrincipalEigenpair S β) (hβ : 0 ≤ β) (hL : 2 ≤ L)
    (tags : ι → SpatialSlice.Plaq S) (hPrivate : PrivateFirstLinks tags)
    (hInc : (plaquettePivotEdges tags).Pairwise
      (fun e f => Disjoint (incidentPlaqs e) (incidentPlaqs f)))
    (b : ι → ℝ) (k : ℕ) (hk : 0 < k) :
    let f := ∑ j, b j • (β • centeredBarePlaquetteDefect E (tags j))
    (β^2 * projectedPivotRadius β^2/4) * (∑ j, b j^2) ≤ doobDissip E k f := by
  intro f
  have h := half_frozen_middle_square_le_doobDissip hL E f (plaquettePivotEdges tags)
    hInc _ (fun p =>
      productRefresh_taggedPlaquettes_centered_sq_ge E hβ tags hPrivate b p (f p.2))
  refine (le_of_eq ?_).trans (h.trans (doobDissip_one_le_positive_lag hβ E f k hk))
  ring

/-- Coupling rescaling gives the same uniform floor to all such families
and all positive lags. -/
theorem rescaledPlaquetteFamily_doobDissip_ge {ι : Type*} [Fintype ι]
    (E : PrincipalEigenpair S β) (hβ : 1 ≤ β) (hL : 2 ≤ L)
    (tags : ι → SpatialSlice.Plaq S) (hPrivate : PrivateFirstLinks tags)
    (hInc : (plaquettePivotEdges tags).Pairwise
      (fun e f => Disjoint (incidentPlaqs e) (incidentPlaqs f)))
    (b : ι → ℝ) (k : ℕ) (hk : 0 < k) :
    let f := ∑ j, b j • (β • centeredBarePlaquetteDefect E (tags j))
    plaquetteRowDissipationFloor * (∑ j, b j^2) ≤ doobDissip E k f := by
  intro f
  have hC : 0 < projectedStapleConstant := by unfold projectedStapleConstant; positivity
  have hs := pow_le_pow_left₀ (inv_nonneg.mpr (by positivity : (0:ℝ) ≤ 28*projectedStapleConstant))
    (inv_projectedStaple_le_rescaled_pivot hβ) 2
  have hbase := div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 4)
  have hEq : plaquetteRowDissipationFloor = ((28*projectedStapleConstant)^2)⁻¹/4 := by
    unfold plaquetteRowDissipationFloor
    rw [inv_eq_one_div, div_div, mul_comm]
  rw [inv_pow, ← hEq, mul_pow] at hbase
  exact (mul_le_mul_of_nonneg_right hbase (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
    (rescaledPlaquetteFamily_doobDissip_ge_projected E (zero_le_one.trans hβ) hL
      tags hPrivate hInc b k hk)

/-- Disjoint private row pivots give the exact projected row floor. -/
theorem rescaledPlaquetteRow_doobDissip_ge_projected {ι : Type*} [Fintype ι]
    (E : PrincipalEigenpair S β) (hβ : 0 ≤ β) (hL : 2 ≤ L)
    (z : ι → Fin L) (hz : Function.Injective z) (b : ι → ℝ)
    (k : ℕ) (hk : 0 < k) :
    let f := ∑ j, b j • (β • centeredBarePlaquetteDefect E (parallelXYRow (z j)))
    (β^2 * projectedPivotRadius β^2/4) * (∑ j, b j^2) ≤ doobDissip E k f :=
  rescaledPlaquetteFamily_doobDissip_ge_projected E hβ hL (parallelXYRow ∘ z)
    (privateFirstLinks_parallelXYRow hL z hz) (parallelXYRowPivotEdges_pairwise z hz) b k hk

/-- Coupling rescaling makes the row floor uniform over positive lag,
volume, and the number of distinct marked plaquettes in the row. -/
theorem rescaledPlaquetteRow_doobDissip_ge {ι : Type*} [Fintype ι]
    (E : PrincipalEigenpair S β) (hβ : 1 ≤ β) (hL : 2 ≤ L)
    (z : ι → Fin L) (hz : Function.Injective z) (b : ι → ℝ)
    (k : ℕ) (hk : 0 < k) :
    let f := ∑ j, b j • (β • centeredBarePlaquetteDefect E (parallelXYRow (z j)))
    plaquetteRowDissipationFloor * (∑ j, b j^2) ≤ doobDissip E k f :=
  rescaledPlaquetteFamily_doobDissip_ge E hβ hL (parallelXYRow ∘ z)
    (privateFirstLinks_parallelXYRow hL z hz) (parallelXYRowPivotEdges_pairwise z hz) b k hk

#print axioms rescaledPlaquetteFamily_doobDissip_ge
#print axioms rescaledPlaquetteRow_doobDissip_ge_projected
#print axioms rescaledPlaquetteRow_doobDissip_ge

end
end MathIR.YM.SU2WilsonPlaquetteRowDirichlet
