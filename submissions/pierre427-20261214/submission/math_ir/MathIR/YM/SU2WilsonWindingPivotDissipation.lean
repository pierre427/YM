import MathIR.YM.SU2WilsonWindingPivotProduct

/-!
# Diagonal pivot dissipation on the stationary Wilson chain

The exact conditional block refresh provides a lower comparator for the
native one-step squared increment. It uses the same stationary three-slice
law, principal eigenpair and bounded measurable spatial readout.
-/

set_option autoImplicit false

namespace MathIR.YM.SU2WilsonWindingPivotDissipation

open MeasureTheory
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.ResamplingTransferComparator
open MathIR.YM.SU2ThreeSlicePinnedDisintegration
open MathIR.YM.SU2ThreeSliceSingleLinkTilt
open MathIR.YM.SU2VolumeUniformLocalDoobEscape
open MathIR.YM.SU2WilsonLocalPlaqJumpMoment (updateEdge)
open MathIR.YM.SU2WilsonWindingPivotProduct
open MathIR.YM.VacuumThreeSliceLawWitness

noncomputable section

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "Slice" => spatialTorus3D L
local notation "Cfg" => SpatialConfig Slice
local notation "Triple" => (Cfg × Cfg) × Cfg
local notation "Edge" => SpatialSlice.Edge (spatialTorus3D L)

private theorem refreshMiddleLink_idem (p : Triple) (e : Edge) (g h : SU2Mat) :
    refreshMiddleLink e (refreshMiddleLink e p g) h = refreshMiddleLink e p h := by
  change ((p.1.1, Function.update (Function.update p.1.2 e g) e h), p.2) =
    ((p.1.1, Function.update p.1.2 e h), p.2)
  rw [Function.update_idem]

private theorem refreshMiddleLink_comm (p : Triple) (f e : Edge) (hne : f ≠ e)
    (g h : SU2Mat) :
    refreshMiddleLink f (refreshMiddleLink e p g) h =
      refreshMiddleLink e (refreshMiddleLink f p h) g := by
  change ((p.1.1, Function.update (Function.update p.1.2 e g) f h), p.2) =
    ((p.1.1, Function.update (Function.update p.1.2 f h) e g), p.2)
  rw [Function.update_comm hne.symm]

private theorem productRefresh_base (H : BoundedMeasurableObs Triple) (p p' q : Triple)
    (edges : List Edge) (hmatch : ∀ f ∈ edges, singleLinkCondLaw β f p'.1.1 p'.2 p'.1.2 =
      singleLinkCondLaw β f p.1.1 p.2 p.1.2) :
    productRefresh (β := β) H p' edges q = productRefresh (β := β) H p edges q := by
  induction edges generalizing q with
  | nil => rfl
  | cons f edges ih =>
    rw [productRefresh, productRefresh, hmatch f List.mem_cons_self]
    exact integral_congr_ae (ae_of_all _ fun g => ih _ fun e he =>
      hmatch e (List.mem_cons_of_mem f he))

private theorem productRefresh_overwrite (H : BoundedMeasurableObs Triple) (p q : Triple)
    (edges : List Edge) (e : Edge) (he : e ∈ edges) (g : SU2Mat) :
    productRefresh (β := β) H p edges (refreshMiddleLink e q g) =
      productRefresh (β := β) H p edges q := by
  induction edges generalizing q with
  | nil => simp at he
  | cons f edges ih =>
    rw [productRefresh, productRefresh]
    apply integral_congr_ae
    refine ae_of_all _ fun h => ?_
    change productRefresh (β := β) H p edges (refreshMiddleLink f (refreshMiddleLink e q g) h) =
      productRefresh (β := β) H p edges (refreshMiddleLink f q h)
    by_cases hfe : f = e
    · subst f
      rw [refreshMiddleLink_idem]
    · rw [refreshMiddleLink_comm _ _ _ hfe]
      exact ih _ ((List.mem_cons.mp he).resolve_left (fun h => hfe h.symm))

private theorem productRefreshObs_invariant (hL : 2 ≤ L) (H : BoundedMeasurableObs Triple)
    (edges : List Edge)
    (hdis : edges.Pairwise (fun e f => Disjoint (incidentPlaqs e) (incidentPlaqs f)))
    (e : Edge) (he : e ∈ edges) (p : Triple) (g : SU2Mat) :
    productRefreshObs (β := β) hL H edges (refreshMiddleLink e p g) =
      productRefreshObs (β := β) hL H edges p := by
  rw [productRefreshObs_apply hL H edges hdis, productRefreshObs_apply hL H edges hdis,
    productRefresh_base (p := p) (hmatch := ?_), productRefresh_overwrite _ _ _ _ _ he]
  intro f hf
  change singleLinkCondLaw β f p.1.1 p.2 (updateEdge p.1.2 e g) =
    singleLinkCondLaw β f p.1.1 p.2 p.1.2
  by_cases hfe : f = e
  · subst f
    exact singleLinkCondLaw_updateEdge hL β e p.1.1 p.2 p.1.2 g
  · have hall : edges.Pairwise (fun a b => a ≠ b →
        Disjoint (incidentPlaqs a) (incidentPlaqs b)) := hdis.imp (by aesop)
    have hd := hall.forall_of_forall_of_flip (fun _ _ hn => (hn rfl).elim)
      (hall.imp (fun h hn => (h hn.symm).symm)) hf he hfe
    exact singleLinkCondLaw_update_disjoint_incidence f e hd p.1.1 p.2 p.1.2 g

/-- Lift a bounded spatial readout to the middle configuration of the stationary triple. -/
def atMiddle (f : BoundedMeasurableObs Cfg) : BoundedMeasurableObs Triple :=
  ⟨fun p => f p.1.2, f.measurable'.comp (measurable_snd.comp measurable_fst),
    let ⟨M, hM⟩ := f.bounded'
    ⟨M, fun p => hM p.1.2⟩⟩

/-- Lift a bounded spatial readout to the last configuration of the stationary triple. -/
def atEnd (f : BoundedMeasurableObs Cfg) : BoundedMeasurableObs Triple :=
  ⟨fun p => f p.2, f.measurable'.comp measurable_snd,
    let ⟨M, hM⟩ := f.bounded'
    ⟨M, fun p => hM p.2⟩⟩

private theorem integral_invariant_mul_refresh (hL : 2 ≤ L)
    (E : PrincipalEigenpair Slice β) (d : Fin 3) (W H : BoundedMeasurableObs Triple)
    (hW : ∀ e ∈ windingDiagonalPivots d, ∀ p g, W (refreshMiddleLink e p g) = W p) :
    (∫ p, W p * H p ∂threeSliceLaw E) =
      ∫ p, W p * productRefreshObs (β := β) hL H (windingDiagonalPivots d) p ∂threeSliceLaw E := by
  rw [show (fun p => W p * H p) = (W * H : BoundedMeasurableObs Triple) from rfl,
    integral_threeSliceLaw_windingDiagonal_product_refresh hL E d (W * H)]
  exact integral_congr_ae (ae_of_all _ fun p => by
    change productRefresh (β := β) (W * H) p (windingDiagonalPivots d) p =
      W p * productRefreshObs (β := β) hL H (windingDiagonalPivots d) p
    rw [productRefresh_mul_of_invariant _ _ _ _ _ hW,
      productRefreshObs_apply hL H _ (windingDiagonalPivots_pairwise d)])

/-- Integrated conditional variance of the middle-slice readout under the
actual full diagonal pivot update. The squared residual is measured against
the exact product of the frozen one-link Wilson tilts. -/
def windingPivotDissipation (hL : 2 ≤ L) (E : PrincipalEigenpair Slice β)
    (d : Fin 3) (f : BoundedMeasurableObs Cfg) : ℝ :=
  ∫ p, (f p.1.2 - productRefreshObs (β := β) hL (atMiddle f) (windingDiagonalPivots d) p)^2
    ∂threeSliceLaw E

/-- The exact diagonal pivot predictor minimizes squared error against
any bounded predictor invariant under the pivot refreshes. -/
theorem integral_middle_predictor_sq_eq_windingPivotDissipation_add (hL : 2 ≤ L)
    (E : PrincipalEigenpair Slice β) (d : Fin 3) (f : BoundedMeasurableObs Cfg)
    (G : BoundedMeasurableObs Triple)
    (hG : ∀ e ∈ windingDiagonalPivots d, ∀ p g, G (refreshMiddleLink e p g) = G p) :
    (∫ p, (f p.1.2 - G p)^2 ∂threeSliceLaw E) =
      windingPivotDissipation hL E d f +
        ∫ p, (productRefresh (β := β) (atMiddle f) p (windingDiagonalPivots d) p - G p)^2
          ∂threeSliceLaw E := by
  let F := atMiddle f
  let A := productRefreshObs (β := β) hL F (windingDiagonalPivots d)
  let W := A - G
  let μ := threeSliceLaw E
  have hA (p : Triple) : A p = productRefresh (β := β) F p (windingDiagonalPivots d) p :=
    productRefreshObs_apply hL F _ (windingDiagonalPivots_pairwise d) p
  have hW : ∀ e ∈ windingDiagonalPivots d, ∀ p g,
      W (refreshMiddleLink e p g) = W p := by
    intro e he p g
    change A (refreshMiddleLink e p g) - G (refreshMiddleLink e p g) = A p - G p
    rw [productRefreshObs_invariant hL F _ (windingDiagonalPivots_pairwise d) e he p g,
      hG e he p g]
  have horth : (∫ p, W p * (F p - A p) ∂μ) = 0 := by
    simp_rw [mul_sub]
    have hWF : Integrable (fun p => W p * F p) μ := (W * F).integrable μ
    have hWA : Integrable (fun p => W p * A p) μ := (W * A).integrable μ
    rw [integral_sub hWF hWA, integral_invariant_mul_refresh hL E d W F hW]
    exact sub_self _
  have hsplit : (fun p : Triple => (F p - G p)^2) =
      fun p => (F p - A p)^2 + (A p - G p)^2 + 2 * (W p * (F p - A p)) := by
    funext p
    change (F p - G p)^2 = _ + _ + 2 * ((A p - G p) * (F p - A p))
    ring
  have hR : (∫ p, (productRefresh (β := β) (atMiddle f) p (windingDiagonalPivots d) p -
      G p)^2 ∂threeSliceLaw E) = ∫ p, (A p - G p)^2 ∂μ := by
    exact integral_congr_ae (ae_of_all _ fun p => congrArg (fun z : ℝ => (z - G p)^2) (hA p).symm)
  rw [hR]
  change (∫ p, (F p - G p)^2 ∂μ) =
    (∫ p, (F p - A p)^2 ∂μ) + ∫ p, (A p - G p)^2 ∂μ
  have hres1 : Integrable (fun p => (F p - A p)^2) μ := by
    rw [show (fun p => (F p - A p)^2) = (((F - A) * (F - A)) : Triple → ℝ) by
      funext p; exact pow_two _]
    exact ((F - A) * (F - A)).integrable μ
  have hres2 : Integrable (fun p => (A p - G p)^2) μ := by
    rw [show (fun p => (A p - G p)^2) = (((A - G) * (A - G)) : Triple → ℝ) by
      funext p; exact pow_two _]
    exact ((A - G) * (A - G)).integrable μ
  have hcross : Integrable (fun p => W p * (F p - A p)) μ := (W * (F - A)).integrable μ
  have hsum : Integrable (fun p => (F p - A p)^2 + (A p - G p)^2) μ := hres1.add hres2
  rw [hsplit, integral_add hsum (hcross.const_mul 2), integral_const_mul,
    horth, mul_zero, add_zero, integral_add hres1 hres2]

/-- Exact stationary orthogonal splitting of the native middle/end squared
increment into the diagonal block dissipation and the exterior predictor's
squared prediction error. The endpoint is retained by the block update. -/
theorem integral_middle_end_sq_eq_windingPivotDissipation_add (hL : 2 ≤ L)
    (E : PrincipalEigenpair Slice β) (d : Fin 3) (f : BoundedMeasurableObs Cfg) :
    (∫ p, (f p.1.2 - f p.2)^2 ∂threeSliceLaw E) =
      windingPivotDissipation hL E d f +
        ∫ p, (productRefresh (β := β) (atMiddle f) p (windingDiagonalPivots d) p - f p.2)^2
          ∂threeSliceLaw E :=
  integral_middle_predictor_sq_eq_windingPivotDissipation_add hL E d f (atEnd f)
    (fun _ _ _ _ => rfl)

/-- The exact block conditional dissipation is bounded by the unhalved
native one-step squared increment. -/
theorem windingPivotDissipation_le_integral_middle_end_sq (hL : 2 ≤ L)
    (E : PrincipalEigenpair Slice β) (d : Fin 3) (f : BoundedMeasurableObs Cfg) :
    windingPivotDissipation hL E d f ≤ ∫ p, (f p.1.2 - f p.2)^2 ∂threeSliceLaw E := by
  rw [integral_middle_end_sq_eq_windingPivotDissipation_add hL E d f]
  exact le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))

/-- The conditional block dissipation is exactly half of the expected
stationary squared increment between the middle slice and its independent
conditional diagonal redraw. The original value is held fixed while
integrating the redraw. -/
theorem windingPivotDissipation_eq_half_redraw (hL : 2 ≤ L)
    (E : PrincipalEigenpair Slice β) (d : Fin 3) (f : BoundedMeasurableObs Cfg) :
    windingPivotDissipation hL E d f =
      (1 / 2) * ∫ p,
        productRefresh (β := β)
          ((atMiddle f - f p.1.2 • 1) * (atMiddle f - f p.1.2 • 1))
          p (windingDiagonalPivots d) p ∂threeSliceLaw E := by
  let F := atMiddle f
  let edges := windingDiagonalPivots (L := L) d
  let A := productRefreshObs (β := β) hL (F * F) edges
  let B := productRefreshObs (β := β) hL F edges
  let μ := threeSliceLaw E
  have hd := windingDiagonalPivots_pairwise (L := L) d
  have hB : ∀ e ∈ edges, ∀ p g, B (refreshMiddleLink e p g) = B p :=
    productRefreshObs_invariant hL F edges hd
  have hmean : (∫ p, B p * F p ∂μ) = ∫ p, B p * B p ∂μ :=
    integral_invariant_mul_refresh hL E d B F hB
  have hvar : (∫ p, A p ∂μ) = ∫ p, F p * F p ∂μ := by
    calc
      _ = ∫ p, productRefresh (β := β) (F * F) p edges p ∂μ :=
        integral_congr_ae (ae_of_all _ fun p => productRefreshObs_apply hL (F * F) _ hd p)
      _ = _ := (integral_threeSliceLaw_windingDiagonal_product_refresh hL E d (F * F)).symm
  have hpt (p : Triple) : productRefresh (β := β) ((F - F p • 1) * (F - F p • 1)) p edges p =
      (A p - F p * F p) + 2 * (F p - B p)^2 + 2 * (B p * F p - B p * B p) := by
    rw [← productRefreshObs_apply hL _ _ hd, productRefreshObs_square_sub_const]
    change A p - 2 * F p * B p + (F p)^2 = _
    ring
  change (∫ p, (F p - B p)^2 ∂μ) = (1 / 2) *
    ∫ p, productRefresh (β := β) ((F - F p • 1) * (F - F p • 1)) p edges p ∂μ
  simp_rw [hpt]
  have hpred : Integrable (fun p => (F p - B p)^2) μ := by
    rw [show (fun p => (F p - B p)^2) = (((F - B) * (F - B)) : Triple → ℝ) by
      funext p; exact pow_two _]
    exact ((F - B) * (F - B)).integrable μ
  have hA : Integrable (fun p => A p) μ := A.integrable μ
  have hFF : Integrable (fun p => F p * F p) μ := (F * F).integrable μ
  have hBF : Integrable (fun p => B p * F p) μ := (B * F).integrable μ
  have hBB : Integrable (fun p => B p * B p) μ := (B * B).integrable μ
  have hA' : Integrable (fun p => A p - F p * F p) μ := hA.sub hFF
  have hcross : Integrable (fun p => B p * F p - B p * B p) μ := hBF.sub hBB
  have hpred' : Integrable (fun p => 2 * (F p - B p)^2) μ := hpred.const_mul 2
  have hsum : Integrable (fun p => (A p - F p * F p) + 2 * (F p - B p)^2) μ := hA'.add hpred'
  rw [integral_add hsum (hcross.const_mul 2), integral_add hA' hpred', integral_sub hA hFF,
    integral_const_mul, integral_const_mul, integral_sub hBF hBB, hvar, hmean]
  ring

/-- The stationary block dissipation is the expected conditional second
moment minus the square of the conditional mean. -/
theorem windingPivotDissipation_eq_integral_moments (hL : 2 ≤ L)
    (E : PrincipalEigenpair Slice β) (d : Fin 3) (f : BoundedMeasurableObs Cfg) :
    windingPivotDissipation hL E d f = ∫ p,
      productRefreshObs (β := β) hL (atMiddle f * atMiddle f) (windingDiagonalPivots d) p -
        (productRefreshObs (β := β) hL (atMiddle f) (windingDiagonalPivots d) p)^2 ∂threeSliceLaw E := by
  let F := atMiddle f
  let edges := windingDiagonalPivots (L := L) d
  let A := productRefreshObs (β := β) hL (F * F) edges
  let B := productRefreshObs (β := β) hL F edges
  let μ := threeSliceLaw E
  have hd := windingDiagonalPivots_pairwise (L := L) d
  have hB : ∀ e ∈ edges, ∀ p g, B (refreshMiddleLink e p g) = B p :=
    productRefreshObs_invariant hL F edges hd
  have hmean : (∫ p, B p * F p ∂μ) = ∫ p, B p * B p ∂μ :=
    integral_invariant_mul_refresh hL E d B F hB
  have hsecond : (∫ p, A p ∂μ) = ∫ p, F p * F p ∂μ := by
    calc
      _ = ∫ p, productRefresh (β := β) (F * F) p edges p ∂μ :=
        integral_congr_ae (ae_of_all _ fun p => productRefreshObs_apply hL (F * F) _ hd p)
      _ = _ := (integral_threeSliceLaw_windingDiagonal_product_refresh hL E d (F * F)).symm
  have hA : Integrable (fun p => A p) μ := A.integrable μ
  have hFF : Integrable (fun p => F p * F p) μ := (F * F).integrable μ
  have hBF : Integrable (fun p => B p * F p) μ := (B * F).integrable μ
  have hBB : Integrable (fun p => B p * B p) μ := (B * B).integrable μ
  have hcov : Integrable (fun p => 2 * (B p * F p)) μ := hBF.const_mul 2
  have hdiff : Integrable (fun p => F p * F p - 2 * (B p * F p)) μ := hFF.sub hcov
  have heq : (fun p : Triple => (F p - B p)^2) =
      fun p => F p * F p - 2 * (B p * F p) + B p * B p := by
    funext p; ring
  change (∫ p, (F p - B p)^2 ∂μ) = ∫ p, A p - (B p)^2 ∂μ
  simp_rw [heq, pow_two]
  rw [integral_add hdiff hBB, integral_sub hFF hcov, integral_const_mul, integral_sub hA hBB,
    hsecond, hmean]
  ring

/-- Native transfer normalization: the stationary one-step squared
increment is twice the physical transfer Dirichlet form. -/
theorem integral_middle_end_sq_eq_two_transferDirichlet
    (E : PrincipalEigenpair Slice β) (f : BoundedMeasurableObs Cfg) :
    (∫ p, (f p.1.2 - f p.2)^2 ∂threeSliceLaw E) =
      2 * (l2Inner (sliceHaar Slice) (E.ψ0 * f) (E.ψ0 * f) -
        l2Inner (sliceHaar Slice) (E.ψ0 * f) (transferOpNorm E (E.ψ0 * f))) := by
  let μ := threeSliceLaw E
  let F := atMiddle f
  let G := atEnd f
  have h := vacuumThreeSliceLaw_threeSliceLaw E
  have hF : Integrable (fun p => (F p)^2) μ := by
    rw [show (fun p => (F p)^2) = ((F * F) : Triple → ℝ) by funext p; exact pow_two _]
    exact (F * F).integrable μ
  have hG : Integrable (fun p => (G p)^2) μ := by
    rw [show (fun p => (G p)^2) = ((G * G) : Triple → ℝ) by funext p; exact pow_two _]
    exact (G * G).integrable μ
  have hFG : Integrable (fun p => F p * G p) μ := (F * G).integrable μ
  have hsplit : (fun p : Triple => (F p - G p)^2) =
      fun p => (F p)^2 + (G p)^2 - 2 * (F p * G p) := by
    funext p; ring
  change (∫ p, (F p - G p)^2 ∂μ) = _
  have hsum : Integrable (fun p => (F p)^2 + (G p)^2) μ := hF.add hG
  rw [hsplit, integral_sub hsum (hFG.const_mul _), integral_add hF hG,
    integral_const_mul, doob_dirichlet_eq]
  change (∫ p, (f (Y0 p))^2 ∂μ) + (∫ p, (f (Y1 p))^2 ∂μ) -
    2 * (∫ p, f (Y0 p) * f (Y1 p) ∂μ) = _
  rw [integral_obs_sq_of_marg E f h.marg_0, integral_obs_sq_of_marg E f h.marg_1,
    h.step_01 f f]
  ring

/-- The exact conditional pivot dissipation transfers to the physical
one-step Dirichlet form with the standard factor of one half. -/
theorem half_windingPivotDissipation_le_transferDirichlet (hL : 2 ≤ L)
    (E : PrincipalEigenpair Slice β) (d : Fin 3) (f : BoundedMeasurableObs Cfg) :
    (1 / 2) * windingPivotDissipation hL E d f ≤
      l2Inner (sliceHaar Slice) (E.ψ0 * f) (E.ψ0 * f) -
        l2Inner (sliceHaar Slice) (E.ψ0 * f) (transferOpNorm E (E.ψ0 * f)) := by
  have h := windingPivotDissipation_le_integral_middle_end_sq hL E d f
  rw [integral_middle_end_sq_eq_two_transferDirichlet] at h
  linarith

#print axioms windingPivotDissipation_eq_half_redraw
#print axioms half_windingPivotDissipation_le_transferDirichlet
#print axioms integral_middle_end_sq_eq_windingPivotDissipation_add
#print axioms windingPivotDissipation_le_integral_middle_end_sq

end

end MathIR.YM.SU2WilsonWindingPivotDissipation
