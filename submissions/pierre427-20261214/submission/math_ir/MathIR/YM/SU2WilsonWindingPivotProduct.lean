import MathIR.YM.SU2ThreeSliceSingleLinkTiltBridge
import MathIR.YM.BridgeOneSoftModes

/-!
# Independent pivot refreshes on the original stationary Wilson law

Two distinct central-slice links with disjoint plaquette incidence can be
refreshed with the product of their exact Wilson one-link conditionals.
Parallel winding lines provide a concrete pair with this property.
-/

set_option autoImplicit false

namespace MathIR.YM.SU2WilsonWindingPivotProduct

open MeasureTheory
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.BridgeOneColorFactorization (plaqEdge)
open MathIR.YM.BridgeOneSoftModes (coord linePt windingHol continuous_windingHol coord_linePt)
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2ThreeSlicePinnedDisintegration
open MathIR.YM.SU2ThreeSliceSingleLinkTilt
open MathIR.YM.SU2VolumeUniformLocalDoobEscape
open MathIR.YM.SU2WilsonLocalPlaqJumpMoment (updateEdge measurable_updateEdge)
open MathIR.YM.VacuumThreeSliceLawWitness
open scoped BigOperators

noncomputable section

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "Slice" => spatialTorus3D L
local notation "Cfg" => SpatialConfig Slice
local notation "Triple" => (Cfg × Cfg) × Cfg

/-- A link's affine Wilson tilt is unchanged by an update on a link with
disjoint plaquette incidence. -/
theorem singleLinkTiltVec_update_disjoint_incidence
    (e f : (spatialTorus3D L).Edge)
    (hdis : Disjoint (incidentPlaqs e) (incidentPlaqs f))
    (U V X : Cfg) (g : SU2Mat) :
    singleLinkTiltVec e U V (updateEdge X f g) = singleLinkTiltVec e U V X := by
  funext i
  unfold singleLinkTiltVec
  refine congrArg (fun a : ℝ => (su2ToS3 (U e)).1 i + (su2ToS3 (V e)).1 i + a) ?_
  refine Finset.sum_congr rfl fun q hq => ?_
  have hn (k : Fin 4) : plaqEdge Slice q k ≠ f := by
    intro h
    exact Finset.disjoint_left.mp hdis hq (h ▸ mem_incidentPlaqs_of_plaqEdge q k)
  have h0 : (spatialTorus3D L).p0 q ≠ f := hn 0
  have h1 : (spatialTorus3D L).p1 q ≠ f := hn 1
  have h2 : (spatialTorus3D L).p2 q ≠ f := hn 2
  have h3 : (spatialTorus3D L).p3 q ≠ f := hn 3
  simp only [plaqStaple, updateEdge, Function.update_of_ne h0, Function.update_of_ne h1,
    Function.update_of_ne h2, Function.update_of_ne h3]

/-- A second refresh away from all plaquettes of a link leaves its actual
conditional law unchanged. The temporal neighbors are held fixed. -/
theorem singleLinkCondLaw_update_disjoint_incidence
    (e f : (spatialTorus3D L).Edge)
    (hdis : Disjoint (incidentPlaqs e) (incidentPlaqs f))
    (U V X : Cfg) (g : SU2Mat) :
    singleLinkCondLaw β e U V (updateEdge X f g) = singleLinkCondLaw β e U V X := by
  unfold singleLinkCondLaw
  rw [singleLinkTiltVec_update_disjoint_incidence e f hdis U V X g]

/-- Replace the central coordinate at one link, with both ends held fixed. -/
def refreshMiddleLink (e : (spatialTorus3D L).Edge) (p : Triple) (g : SU2Mat) : Triple :=
  ((p.1.1, updateEdge p.1.2 e g), p.2)

private def conditionalRefresh (hL : 2 ≤ L) (e : (spatialTorus3D L).Edge)
    (H : BoundedMeasurableObs Triple) : BoundedMeasurableObs Triple where
  toFun p := ∫ g, H (refreshMiddleLink e p g) ∂singleLinkCondLaw β e p.1.1 p.2 p.1.2
  measurable' := by
    have hp := (measurable_integral_pinnedThreeSliceMeasure Slice β {e} H.measurable').comp
      (measurable_sliceExtProj Slice {e})
    change Measurable (fun p : Triple => ∫ g, H.toFun (refreshMiddleLink e p g)
      ∂singleLinkCondLaw β e p.1.1 p.2 p.1.2)
    simpa only [refreshMiddleLink, Function.comp_def,
      integral_pinnedThreeSliceMeasure_singleton_eq hL β e _ H.measurable'] using hp
  bounded' := by
    obtain ⟨M, hM⟩ := H.bounded'
    refine ⟨M, ?_⟩
    intro p
    have h := norm_integral_le_of_norm_le_const (μ := singleLinkCondLaw β e p.1.1 p.2 p.1.2)
      (f := fun g => H.toFun (refreshMiddleLink e p g)) (C := M)
      (ae_of_all _ fun g => by simpa only [Real.norm_eq_abs] using hM (refreshMiddleLink e p g))
    rw [probReal_univ, mul_one] at h
    exact h

private def sequentialRefresh (hL : 2 ≤ L) (H : BoundedMeasurableObs Triple) :
    List (spatialTorus3D L).Edge → BoundedMeasurableObs Triple
  | [] => H
  | e :: edges => conditionalRefresh (β := β) hL e (sequentialRefresh hL H edges)

/-- Integrate successive updates against the product of the one-link laws
read at the original configuration `p`. The state being updated is `q`. -/
def productRefresh (H : BoundedMeasurableObs Triple) (p : Triple) :
    List (spatialTorus3D L).Edge → Triple → ℝ
  | [], q => H q
  | e :: edges, q => ∫ g, productRefresh H p edges (refreshMiddleLink e q g)
      ∂singleLinkCondLaw β e p.1.1 p.2 p.1.2

private theorem sequentialRefresh_eq_productRefresh (hL : 2 ≤ L)
    (H : BoundedMeasurableObs Triple) (p q : Triple)
    (edges : List (spatialTorus3D L).Edge)
    (hdis : edges.Pairwise (fun e f => Disjoint (incidentPlaqs e) (incidentPlaqs f)))
    (hmatch : ∀ e ∈ edges, singleLinkCondLaw β e q.1.1 q.2 q.1.2 =
      singleLinkCondLaw β e p.1.1 p.2 p.1.2) :
    sequentialRefresh (β := β) hL H edges q = productRefresh (β := β) H p edges q := by
  induction edges generalizing q with
  | nil => rfl
  | cons e edges ih =>
    change (∫ g, sequentialRefresh (β := β) hL H edges (refreshMiddleLink e q g)
        ∂singleLinkCondLaw β e q.1.1 q.2 q.1.2) = _
    rw [productRefresh, hmatch e (List.mem_cons_self)]
    apply integral_congr_ae
    refine ae_of_all _ fun g => ?_
    have hdis' := List.pairwise_cons.mp hdis
    refine ih _ hdis'.2 fun f hf => ?_
    change singleLinkCondLaw β f q.1.1 q.2 (updateEdge q.1.2 e g) =
      singleLinkCondLaw β f p.1.1 p.2 p.1.2
    rw [singleLinkCondLaw_update_disjoint_incidence f e (hdis'.1 f hf).symm,
      hmatch f (List.mem_cons_of_mem e hf)]

/-- The finite product refresh is a bounded measurable averaging operator
when applied to links with pairwise disjoint plaquette incidence. -/
def productRefreshObs (hL : 2 ≤ L) (H : BoundedMeasurableObs Triple)
    (edges : List (spatialTorus3D L).Edge) : BoundedMeasurableObs Triple :=
  sequentialRefresh (β := β) hL H edges

theorem productRefreshObs_apply (hL : 2 ≤ L) (H : BoundedMeasurableObs Triple)
    (edges : List (spatialTorus3D L).Edge)
    (hdis : edges.Pairwise (fun e f => Disjoint (incidentPlaqs e) (incidentPlaqs f)))
    (p : Triple) :
    productRefreshObs (β := β) hL H edges p = productRefresh (β := β) H p edges p :=
  sequentialRefresh_eq_productRefresh hL H p p edges hdis (fun _ _ => rfl)

/-- Averaging a squared residual against the product of the one-link
conditionals gives its usual second-moment expansion. -/
theorem productRefreshObs_square_sub_const (hL : 2 ≤ L) (H : BoundedMeasurableObs Triple)
    (edges : List (spatialTorus3D L).Edge) (p : Triple) (c : ℝ) :
    productRefreshObs (β := β) hL ((H - c • 1) * (H - c • 1)) edges p =
      productRefreshObs (β := β) hL (H * H) edges p -
        2 * c * productRefreshObs (β := β) hL H edges p + c^2 := by
  induction edges generalizing p with
  | nil =>
    change (H p - c * 1) * (H p - c * 1) = H p * H p - 2 * c * H p + c^2
    ring
  | cons e edges ih =>
    let μ := singleLinkCondLaw β e p.1.1 p.2 p.1.2
    let r : SU2Mat → Triple := refreshMiddleLink e p
    let A : BoundedMeasurableObs Triple := productRefreshObs (β := β) hL (H * H) edges
    let B : BoundedMeasurableObs Triple := productRefreshObs (β := β) hL H edges
    change (∫ g, productRefreshObs (β := β) hL ((H - c • 1) * (H - c • 1)) edges (r g) ∂μ) =
      (∫ g, A (r g) ∂μ) - 2 * c * (∫ g, B (r g) ∂μ) + c^2
    simp_rw [ih]
    have hr : Measurable r := by
      exact (measurable_const.prodMk ((measurable_updateEdge e).comp
        (measurable_const.prodMk measurable_id))).prodMk measurable_const
    have hInt (G : BoundedMeasurableObs Triple) : Integrable (fun g => G (r g)) μ := by
      obtain ⟨M, hM⟩ := G.bounded'
      exact Integrable.of_bound (G.measurable'.comp hr).aestronglyMeasurable M
        (ae_of_all _ fun g => by
          rw [Real.norm_eq_abs]
          exact hM (r g))
    change (∫ g, A (r g) - 2 * c * B (r g) + c^2 ∂μ) = _
    have hB : Integrable (fun g => 2 * c * B (r g)) μ := (hInt B).const_mul (2 * c)
    have hsub : Integrable (fun g => A (r g) - 2 * c * B (r g)) μ := (hInt A).sub hB
    rw [integral_add hsub (integrable_const _),
      integral_sub (hInt A) hB, integral_const_mul, integral_const,
      probReal_univ, one_smul]

private theorem integral_sequentialRefresh (hL : 2 ≤ L)
    (E : PrincipalEigenpair Slice β) (H : BoundedMeasurableObs Triple)
    (edges : List (spatialTorus3D L).Edge) :
    (∫ p, sequentialRefresh (β := β) hL H edges p ∂threeSliceLaw E) =
      ∫ p, H p ∂threeSliceLaw E := by
  induction edges with
  | nil => rfl
  | cons e edges ih =>
    rw [← ih]
    let G := sequentialRefresh (β := β) hL H edges
    exact (threeSliceLaw_singleLink_disintegration hL E e G.measurable' (G.integrable _)).symm

/-- Simultaneously refreshing any finite list of links with pairwise
disjoint plaquette incidence preserves the exact stationary Wilson
three-slice law. The refresh samples the product of the original
one-link conditional laws, at fixed temporal neighbors and exterior. -/
theorem integral_threeSliceLaw_product_refresh (hL : 2 ≤ L)
    (E : PrincipalEigenpair Slice β) (H : BoundedMeasurableObs Triple)
    (edges : List (spatialTorus3D L).Edge)
    (hdis : edges.Pairwise (fun e f => Disjoint (incidentPlaqs e) (incidentPlaqs f))) :
    (∫ p, H p ∂threeSliceLaw E) =
      ∫ p, productRefresh (β := β) H p edges p ∂threeSliceLaw E := by
  rw [← integral_sequentialRefresh hL E H edges]
  exact integral_congr_ae (ae_of_all _ fun p =>
    sequentialRefresh_eq_productRefresh hL H p p edges hdis (fun _ _ => rfl))

theorem productRefresh_mul_of_invariant
    (W H : BoundedMeasurableObs Triple) (p q : Triple)
    (edges : List (spatialTorus3D L).Edge)
    (hW : ∀ e ∈ edges, ∀ x g, W (refreshMiddleLink e x g) = W x) :
    productRefresh (β := β) (W * H) p edges q = W q * productRefresh (β := β) H p edges q := by
  induction edges generalizing q with
  | nil => rfl
  | cons e edges ih =>
    rw [productRefresh, productRefresh, ← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun g => ?_
    change productRefresh (β := β) (W * H) p edges (refreshMiddleLink e q g) =
      W q * productRefresh (β := β) H p edges (refreshMiddleLink e q g)
    rw [ih _ (fun f hf x h => hW f (List.mem_cons_of_mem e hf) x h),
      hW e List.mem_cons_self q g]

/-- Conditioning is on the two unchanged temporal neighbors and exactly
the middle-slice coordinates outside the chosen links. Every bounded test
of these exterior data can be pulled outside the product refresh. -/
theorem integral_threeSliceLaw_product_refresh_exterior (hL : 2 ≤ L)
    (E : PrincipalEigenpair Slice β) (H : BoundedMeasurableObs Triple)
    (edges : List (spatialTorus3D L).Edge)
    (hdis : edges.Pairwise (fun e f => Disjoint (incidentPlaqs e) (incidentPlaqs f)))
    (W : BoundedMeasurableObs (ThreeSliceExtParam Slice edges.toFinset)) :
    (∫ p, W (sliceExtProj Slice edges.toFinset p) * H p ∂threeSliceLaw E) =
      ∫ p, W (sliceExtProj Slice edges.toFinset p) *
        productRefresh (β := β) H p edges p ∂threeSliceLaw E := by
  let F : BoundedMeasurableObs Triple :=
    ⟨fun p => W (sliceExtProj Slice edges.toFinset p),
      W.measurable'.comp (measurable_sliceExtProj Slice edges.toFinset),
      let ⟨M, hM⟩ := W.bounded'
      ⟨M, fun p => hM (sliceExtProj Slice edges.toFinset p)⟩⟩
  have hF (e) (he : e ∈ edges) (p : Triple) (g : SU2Mat) :
      F (refreshMiddleLink e p g) = F p := by
    have he' : e ∈ edges.toFinset := List.mem_toFinset.mpr he
    have hext : sliceExtProj Slice edges.toFinset (refreshMiddleLink e p g) =
        sliceExtProj Slice edges.toFinset p := by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      funext v
      have hv : v.1 ≠ e := fun h => v.2 (h ▸ he')
      exact Function.update_of_ne hv _ _
    exact congrArg W hext
  calc
    _ = ∫ p, productRefresh (β := β) (F * H) p edges p ∂threeSliceLaw E :=
      integral_threeSliceLaw_product_refresh hL E (F * H) edges hdis
    _ = _ := integral_congr_ae (ae_of_all _ fun p => productRefresh_mul_of_invariant F H p p edges hF)

/-- The two-link product form uses both conditional tilts read from the
original configuration. -/
theorem integral_threeSliceLaw_twoLink_product_refresh (hL : 2 ≤ L)
    (E : PrincipalEigenpair Slice β) (e f : (spatialTorus3D L).Edge)
    (hdis : Disjoint (incidentPlaqs e) (incidentPlaqs f)) (H : BoundedMeasurableObs Triple) :
    (∫ p, H p ∂threeSliceLaw E) =
      ∫ p, (∫ g, ∫ h, H (refreshMiddleLink f (refreshMiddleLink e p g) h)
          ∂singleLinkCondLaw β f p.1.1 p.2 p.1.2
          ∂singleLinkCondLaw β e p.1.1 p.2 p.1.2) ∂threeSliceLaw E := by
  exact integral_threeSliceLaw_product_refresh hL E H [e, f] (by simpa using hdis)

private theorem incidentPlaqs_coord_eq (d : Fin 3) (k u v : Fin L)
    {q : (spatialTorus3D L).Plaq}
    (hq : q ∈ incidentPlaqs ((linePt d k u v, d) : (spatialTorus3D L).Edge)) :
    coord q.1 d = k := by
  rw [incidentPlaqs, List.mem_toFinset] at hq
  fin_cases d <;>
    (simp only [incidentPlaqsList, linePt, List.mem_cons, List.not_mem_nil, or_false] at hq
     rcases hq with rfl | rfl | rfl | rfl <;> rfl)

/-- The edge at longitudinal coordinate `k` on the winding line `y`. -/
def windingLineEdge (d : Fin 3) (y : Fin L × Fin L) (k : Fin L) : (spatialTorus3D L).Edge :=
  (linePt d k y.1 y.2, d)

theorem windingLineEdge_eq_iff (d : Fin 3) {y z : Fin L × Fin L} {j k : Fin L} :
    windingLineEdge d y j = windingLineEdge d z k ↔ y = z ∧ j = k := by
  constructor
  · intro h
    obtain ⟨u, v⟩ := y
    obtain ⟨u', v'⟩ := z
    have hs : linePt d j u v = linePt d k u' v' := congrArg Prod.fst h
    have hcoords : j = k ∧ u = u' ∧ v = v' := by
      fin_cases d <;> simpa [linePt, and_assoc, and_left_comm, and_comm] using hs
    exact ⟨Prod.ext hcoords.2.1 hcoords.2.2, hcoords.1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem windingLineEdge_ne_of_transverse_ne (d : Fin 3) {y z : Fin L × Fin L}
    (hyz : y ≠ z) (j k : Fin L) : windingLineEdge d y j ≠ windingLineEdge d z k :=
  fun h => hyz ((windingLineEdge_eq_iff d).mp h).1

/-- The actual ordered links of one winding line. -/
def windingLineEdges (d : Fin 3) (y : Fin L × Fin L) : List (spatialTorus3D L).Edge :=
  (List.finRange L).map (windingLineEdge d y)

theorem windingLineEdges_length (d : Fin 3) (y : Fin L × Fin L) :
    (windingLineEdges d y).length = L := by simp [windingLineEdges]

theorem mem_windingLineEdges_iff (d : Fin 3) (y : Fin L × Fin L)
    (e : (spatialTorus3D L).Edge) :
    e ∈ windingLineEdges d y ↔ ∃ k, windingLineEdge d y k = e := by
  simp [windingLineEdges]

theorem windingLineEdge_mem (d : Fin 3) (y : Fin L × Fin L) (k : Fin L) :
    windingLineEdge d y k ∈ windingLineEdges d y :=
  (mem_windingLineEdges_iff d y _).mpr ⟨k, rfl⟩

theorem windingLineEdges_nodup (d : Fin 3) (y : Fin L × Fin L) :
    (windingLineEdges d y).Nodup :=
  List.Nodup.map (fun _ _ h => ((windingLineEdge_eq_iff d).mp h).2) (List.nodup_finRange L)

theorem windingLineEdge_disjoint_incidence (d : Fin 3) (y : Fin L × Fin L)
    {j k : Fin L} (hjk : j ≠ k) :
    Disjoint (incidentPlaqs (windingLineEdge d y j)) (incidentPlaqs (windingLineEdge d y k)) := by
  refine Finset.disjoint_left.mpr fun q hqj hqk => hjk ?_
  exact (incidentPlaqs_coord_eq d j y.1 y.2 hqj).symm.trans
    (incidentPlaqs_coord_eq d k y.1 y.2 hqk)

/-- Distinct collinear winding links may be refreshed with their original
frozen Wilson staple laws because no spatial plaquette meets both. -/
theorem windingLineEdges_pairwise (d : Fin 3) (y : Fin L × Fin L) :
    (windingLineEdges d y).Pairwise (fun e f => Disjoint (incidentPlaqs e) (incidentPlaqs f)) := by
  rw [windingLineEdges, List.pairwise_map]
  exact (List.nodup_finRange L).pairwise_of_forall_ne fun _ _ _ _ hne =>
    windingLineEdge_disjoint_incidence d y hne

/-- The winding holonomy is the ordered product on the refresh list. -/
theorem windingHol_eq_product_lineEdges (d : Fin 3) (y : Fin L × Fin L) (U : Cfg) :
    windingHol d y.1 y.2 U = ((windingLineEdges d y).map U).prod := by
  simp [windingHol, windingLineEdges, List.map_map, Function.comp_def, windingLineEdge]

/-- Pivots in direction `d` at longitudinal positions zero and one,
respectively on transverse lines `(0,0)` and `(1,0)`, have disjoint incident
plaquettes even across periodic boundaries. -/
theorem windingPivotPair_disjoint_incidence (hL : 2 ≤ L) (d : Fin 3) :
    Disjoint (incidentPlaqs ((linePt d (0 : Fin L) 0 0, d) : (spatialTorus3D L).Edge))
      (incidentPlaqs ((linePt d (1 : Fin L) 1 0, d) : (spatialTorus3D L).Edge)) := by
  refine Finset.disjoint_left.mpr fun q hq₀ hq₁ => ?_
  have h0 := incidentPlaqs_coord_eq d 0 0 0 hq₀
  have h1 := incidentPlaqs_coord_eq d 1 1 0 hq₁
  have heq := congrArg Fin.val (h0.symm.trans h1)
  rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)] at heq
  omega

/-- The diagonal pivot for transverse line `(u,v)` starts at longitudinal
position `u+v`, with addition taken on the same periodic spatial torus. -/
def windingDiagonalPivot (d : Fin 3) (uv : Fin L × Fin L) : (spatialTorus3D L).Edge :=
  (linePt d (uv.1 + uv.2) uv.1 uv.2, d)

private theorem same_transverse_coordinate_of_incidence (d : Fin 3)
    (k u v k' u' v' : Fin L) {q : (spatialTorus3D L).Plaq}
    (hq : q ∈ incidentPlaqs ((linePt d k u v, d) : (spatialTorus3D L).Edge))
    (hq' : q ∈ incidentPlaqs ((linePt d k' u' v', d) : (spatialTorus3D L).Edge)) :
    u = u' ∨ v = v' := by
  rw [incidentPlaqs, List.mem_toFinset] at hq hq'
  fin_cases d <;>
    (simp only [incidentPlaqsList, linePt, List.mem_cons, List.not_mem_nil, or_false] at hq hq'
     rcases hq with rfl | rfl | rfl | rfl <;>
       rcases hq' with h | h | h | h
     all_goals
       first
       | exact Or.inl (congrArg (fun p : (spatialTorus3D L).Plaq => p.1.1) h)
       | exact Or.inl (congrArg (fun p : (spatialTorus3D L).Plaq => p.1.2.1) h)
       | exact Or.inr (congrArg (fun p : (spatialTorus3D L).Plaq => p.1.2.1) h)
       | exact Or.inr (congrArg (fun p : (spatialTorus3D L).Plaq => p.1.2.2) h)
       | have hp := congrArg (fun p : (spatialTorus3D L).Plaq => p.2.val) h
         norm_num at hp)

theorem windingDiagonalPivot_disjoint_incidence (d : Fin 3)
    {uv uv' : Fin L × Fin L} (hne : uv ≠ uv') :
    Disjoint (incidentPlaqs (windingDiagonalPivot d uv))
      (incidentPlaqs (windingDiagonalPivot d uv')) := by
  rcases uv with ⟨u, v⟩
  rcases uv' with ⟨u', v'⟩
  refine Finset.disjoint_left.mpr fun q hq hq' => hne ?_
  have hK := (incidentPlaqs_coord_eq d (u + v) u v hq).symm.trans
    (incidentPlaqs_coord_eq d (u' + v') u' v' hq')
  rcases same_transverse_coordinate_of_incidence d (u + v) u v (u' + v') u' v' hq hq' with
    hu | hv
  · exact Prod.ext hu (add_left_cancel (hu ▸ hK))
  · exact Prod.ext (add_right_cancel (hv ▸ hK)) hv

/-- One pivot for each of the `L²` parallel winding lines. -/
def windingDiagonalPivots (d : Fin 3) : List (spatialTorus3D L).Edge :=
  (Finset.univ : Finset (Fin L × Fin L)).toList.map (windingDiagonalPivot d)

theorem windingDiagonalPivots_length (d : Fin 3) :
    (windingDiagonalPivots (L := L) d).length = L ^ 2 := by
  simp [windingDiagonalPivots, Fintype.card_prod, pow_two]

theorem windingDiagonalPivots_pairwise (d : Fin 3) :
    (windingDiagonalPivots (L := L) d).Pairwise
      (fun e f => Disjoint (incidentPlaqs e) (incidentPlaqs f)) := by
  rw [windingDiagonalPivots, List.pairwise_map]
  exact (Finset.nodup_toList _).pairwise_of_forall_ne fun uv _ uv' _ hne =>
    windingDiagonalPivot_disjoint_incidence d hne

/-- The original stationary triple is preserved by the joint exact
conditional refresh of one link on every parallel winding line. -/
theorem integral_threeSliceLaw_windingDiagonal_product_refresh (hL : 2 ≤ L)
    (E : PrincipalEigenpair Slice β) (d : Fin 3) (H : BoundedMeasurableObs Triple) :
    (∫ p, H p ∂threeSliceLaw E) =
      ∫ p, productRefresh (β := β) H p (windingDiagonalPivots d) p ∂threeSliceLaw E :=
  integral_threeSliceLaw_product_refresh hL E H _ (windingDiagonalPivots_pairwise d)

#print axioms windingLineEdges_pairwise
#print axioms windingHol_eq_product_lineEdges
#print axioms integral_threeSliceLaw_product_refresh_exterior
#print axioms integral_threeSliceLaw_windingDiagonal_product_refresh

#print axioms singleLinkCondLaw_update_disjoint_incidence
#print axioms integral_threeSliceLaw_product_refresh
#print axioms integral_threeSliceLaw_twoLink_product_refresh
#print axioms windingPivotPair_disjoint_incidence

end

end MathIR.YM.SU2WilsonWindingPivotProduct
