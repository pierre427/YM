import MathIR.YM.SU2JointPlaquetteHubFlow
import MathIR.YM.SU2WilsonProjectedPivotVariance
import MathIR.YM.SU2WilsonWindingPivotAffine
import MathIR.YM.SU2WilsonWindingPivotDissipation
import MathIR.YM.WilsonTimeMomentCertificate

/-!
# Frozen product variance of tagged Wilson plaquettes

A private first link controls one tagged trace. The sum of the pivot
variances bounds the square of a weighted combination after the
frozen product refresh. Disjoint native plaquette incidence makes
this the stationary conditional refresh. The parallel xy row is one
family where both geometric properties hold.
-/

set_option autoImplicit false

open scoped ENNReal
open MeasureTheory ProbabilityTheory
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.SU2HaarWeylPushforward (halfReTr measurable_halfReTr)
open MathIR.YM.SU2JointPlaquetteHubFlow
open MathIR.YM.SU2ThreeSliceSingleLinkTilt (singleLinkCondLaw)
open MathIR.YM.SU2VolumeUniformLocalDoobEscape (incidentPlaqs)
open MathIR.YM.SU2WilsonLocalPlaqJumpMoment (updateEdge measurable_updateEdge)
open MathIR.YM.SU2WilsonProjectedPivotVariance
open MathIR.YM.SU2WilsonWindingPivotAffine (refreshMiddleLink_comm_of_ne)
open MathIR.YM.SU2WilsonWindingPivotDissipation (atMiddle)
open MathIR.YM.SU2WilsonWindingPivotProduct
open MathIR.YM.WilsonTimeMomentCertificate (barePlaquetteDefect centeredBarePlaquetteDefect)

namespace MathIR.YM.SU2WilsonPlaquetteRowRefresh

noncomputable section

variable {L : ℕ} [NeZero L] {β : ℝ}
local notation "S" => spatialTorus3D L
local notation "Cfg" => SpatialConfig S
local notation "Triple" => (Cfg × Cfg) × Cfg
local notation "Edge" => SpatialSlice.Edge (spatialTorus3D L)
local notation "Obs" => BoundedMeasurableObs Cfg
local notation "TObs" => BoundedMeasurableObs Triple

/-- List the first link of each tagged plaquette in the finite family. -/
def plaquettePivotEdges {ι : Type*} [Fintype ι]
    (tags : ι → (spatialTorus3D L).Plaq) : List Edge :=
  (Finset.univ : Finset ι).toList.map ((S).p0 ∘ tags)

theorem plaquettePivotEdges_pairwise {ι : Type*} [Fintype ι]
    (tags : ι → (spatialTorus3D L).Plaq)
    (hInc : ∀ i j, i ≠ j →
      Disjoint (incidentPlaqs ((S).p0 (tags i))) (incidentPlaqs ((S).p0 (tags j)))) :
    (plaquettePivotEdges tags).Pairwise (fun e f => Disjoint (incidentPlaqs e) (incidentPlaqs f)) := by
  rw [plaquettePivotEdges, List.pairwise_map]
  exact (Finset.nodup_toList _).pairwise_of_forall_ne fun i _ j _ hij => hInc i j hij

/-- The first link belonging to each marked plaquette in a parallel xy row. -/
def parallelXYRowPivotEdges {ι : Type*} [Fintype ι] (x : ι → Fin L) : List Edge :=
  plaquettePivotEdges (parallelXYRow ∘ x)

theorem parallelXYRowPivotEdges_pairwise {ι : Type*} [Fintype ι]
    (x : ι → Fin L) (hx : Function.Injective x) :
    (parallelXYRowPivotEdges x).Pairwise (fun e f => Disjoint (incidentPlaqs e) (incidentPlaqs f)) := by
  apply plaquettePivotEdges_pairwise
  intro i j hij
  change Disjoint (incidentPlaqs (windingLineEdge 0 (0, 0) (x i)))
    (incidentPlaqs (windingLineEdge 0 (0, 0) (x j)))
  exact windingLineEdge_disjoint_incidence 0 (0, 0) (fun h => hij (hx h))

private def squareShift (F : TObs) (z : ℝ) : TObs := (F - z • 1) * (F - z • 1)

private theorem squareShift_apply (F : TObs) (z : ℝ) (q : Triple) :
    squareShift F z q = (F q - z)^2 := by
  change (F q - z * 1) * (F q - z * 1) = _
  rw [mul_one, pow_two]

private theorem memLp_refreshMiddleLink (H : TObs) (e : Edge) (q : Triple)
    (μ : Measure SU2Mat) [IsFiniteMeasure μ] :
    MemLp (fun g => H (refreshMiddleLink e q g)) 2 μ := by
  have hm : Measurable (refreshMiddleLink e q) :=
    (measurable_const.prodMk ((measurable_updateEdge e).comp
      (measurable_const.prodMk measurable_id))).prodMk measurable_const
  obtain ⟨M, hM⟩ := H.bounded'
  exact MemLp.of_bound (H.measurable'.comp hm).aestronglyMeasurable M
    (ae_of_all _ fun g => by rw [Real.norm_eq_abs]; exact hM _)

private theorem integral_const_add_sq_eq {μ : Measure SU2Mat} [IsProbabilityMeasure μ]
    (f : SU2Mat → ℝ) (hf : MemLp f 2 μ) (a v : ℝ) :
    (∫ u, v + (a + f u)^2 ∂μ) = v + variance f μ + (a + ∫ u, f u ∂μ)^2 := by
  have hIf := hf.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hIsq := hf.integrable_sq
  have he : (fun u => v + (a + f u)^2) =
      fun u => (v + a^2) + ((2 * a) * f u + f u ^ 2) := by
    funext u
    ring
  have hSum := integral_add (μ := μ) (f := fun _ : SU2Mat => v + a^2)
    (g := fun u => (2 * a) * f u + f u^2)
    (integrable_const _) ((hIf.const_mul (2 * a)).add hIsq)
  have hTail := integral_add (μ := μ) (f := fun u => (2 * a) * f u)
    (g := fun u => f u ^ 2) (hIf.const_mul (2 * a)) hIsq
  rw [he, hSum, integral_const, probReal_univ, one_smul, hTail,
    integral_const_mul, variance_eq_sub hf]
  change v + a^2 + (2 * a * (∫ u, f u ∂μ) + ∫ u, f u^2 ∂μ) =
    v + ((∫ u, f u^2 ∂μ) - (∫ u, f u ∂μ)^2) + (a + ∫ u, f u ∂μ)^2
  ring

/-- Exact frozen square identity for an additive observable. The
correction terms replace the present value of each selected summand
by its original conditional mean. -/
private theorem productRefresh_additive_square_eq {ι : Type*}
    (edge : ι → Edge) (he : Function.Injective edge)
    (H : ι → TObs) (F : TObs)
    (hPrivate : ∀ i j, i ≠ j → ∀ q g, H i (refreshMiddleLink (edge j) q g) = H i q)
    (hAdditive : ∀ i q g,
      F (refreshMiddleLink (edge i) q g) = F q + (H i (refreshMiddleLink (edge i) q g) - H i q))
    (p q : Triple) (xs : List ι) (hn : xs.Nodup) (z : ℝ) :
    let μ (i : ι) := singleLinkCondLaw β (edge i) p.1.1 p.2 p.1.2
    let read (i : ι) (r : Triple) (u : SU2Mat) := H i (refreshMiddleLink (edge i) r u)
    let v (i : ι) (r : Triple) := variance (read i r) (μ i)
    let corr (i : ι) (r : Triple) := (∫ u, read i r u ∂μ i) - H i r
    productRefresh (β := β) (squareShift F z) p (xs.map edge) q =
      (xs.map (fun i => v i q)).sum + (F q + (xs.map (fun i => corr i q)).sum - z)^2 := by
  intro μ read v corr
  induction xs generalizing q with
  | nil => simp [productRefresh, squareShift_apply]
  | cons i xs ih =>
      obtain ⟨hi, ht⟩ := List.nodup_cons.mp hn
      let tailVar := (xs.map (fun j => v j q)).sum
      let tailCorr := (xs.map (fun j => corr j q)).sum
      let r := F q - H i q + tailCorr - z
      let f := read i q
      have hRead (j : ι) (hj : j ∈ xs) (g : SU2Mat) :
          read j (refreshMiddleLink (edge i) q g) = read j q := by
        have hij : i ≠ j := fun e => hi (e ▸ hj)
        funext u
        change H j (refreshMiddleLink (edge j) (refreshMiddleLink (edge i) q g) u) =
          H j (refreshMiddleLink (edge j) q u)
        rw [refreshMiddleLink_comm_of_ne q (fun e => hij (he e)) g u,
          hPrivate j i hij.symm]
      have hVars (g : SU2Mat) :
          (xs.map (fun j => v j (refreshMiddleLink (edge i) q g))).sum = tailVar := by
        apply congrArg List.sum
        exact List.map_congr_left fun j hj => by
          change variance (read j (refreshMiddleLink (edge i) q g)) (μ j) =
            variance (read j q) (μ j)
          rw [hRead j hj g]
      have hCorr (g : SU2Mat) :
          (xs.map (fun j => corr j (refreshMiddleLink (edge i) q g))).sum = tailCorr := by
        apply congrArg List.sum
        exact List.map_congr_left fun j hj => by
          have hji : j ≠ i := fun e => hi (e ▸ hj)
          change (∫ u, read j (refreshMiddleLink (edge i) q g) u ∂μ j) -
              H j (refreshMiddleLink (edge i) q g) = (∫ u, read j q u ∂μ j) - H j q
          rw [hRead j hj g, hPrivate j i hji]
      simp only [List.map_cons, productRefresh, List.sum_cons]
      have hIntegrand (g : SU2Mat) :
          productRefresh (β := β) (squareShift F z) p (xs.map edge) (refreshMiddleLink (edge i) q g) =
            tailVar + (r + f g)^2 := by
        rw [ih (refreshMiddleLink (edge i) q g) ht, hVars, hCorr, hAdditive]
        dsimp only [r, f, read]
        congr 1
        ring
      simp_rw [hIntegrand]
      rw [integral_const_add_sq_eq f (memLp_refreshMiddleLink (H i) (edge i) q (μ i)) r tailVar]
      change _ = v i q + tailVar + (F q + (corr i q + tailCorr) - z)^2
      dsimp only [r, f, corr]
      change tailVar + v i q + _ = _
      ring

section Tagged
variable {ι : Type*} [Fintype ι]

private def plaquettePiece (E : PrincipalEigenpair S β) (tags : ι → (spatialTorus3D L).Plaq)
    (a : ι → ℝ) (i : ι) : TObs :=
  atMiddle (a i • (β • centeredBarePlaquetteDefect E (tags i)))

omit [Fintype ι] in
private theorem plaquettePiece_update_other (E : PrincipalEigenpair S β)
    (tags : ι → (spatialTorus3D L).Plaq) (hp : PrivateFirstLinks tags) (a : ι → ℝ)
    (i j : ι) (hij : i ≠ j) (q : Triple) (g : SU2Mat) :
    plaquettePiece E tags a i (refreshMiddleLink ((S).p0 (tags j)) q g) =
      plaquettePiece E tags a i q := by
  classical
  have h₀ : (S).p0 (tags i) ≠ (S).p0 (tags j) := fun h => hij (hp.distinct h)
  have h₁ : (S).p1 (tags i) ≠ (S).p0 (tags j) := hp.p1_fixed i j
  have h₂ : (S).p2 (tags i) ≠ (S).p0 (tags j) := hp.p2_fixed i j
  have h₃ : (S).p3 (tags i) ≠ (S).p0 (tags j) := hp.p3_fixed i j
  have h : plaqHolonomy S (updateEdge q.1.2 ((S).p0 (tags j)) g) (tags i) =
      plaqHolonomy S q.1.2 (tags i) := by
    simp only [plaqHolonomy, updateEdge, Function.update_of_ne h₀,
      Function.update_of_ne h₁, Function.update_of_ne h₂, Function.update_of_ne h₃]
  let m := ∫ U, barePlaquetteDefect (tags i) U ∂groundStateMeasure E
  change a i * (β * ((1 - halfReTr (plaqHolonomy S
      (updateEdge q.1.2 ((S).p0 (tags j)) g) (tags i))) - m * 1)) =
    a i * (β * ((1 - halfReTr (plaqHolonomy S q.1.2 (tags i))) - m * 1))
  rw [h]

omit [Fintype ι] in
private theorem plaquettePiece_variance_ge (E : PrincipalEigenpair S β) (hβ : 0 ≤ β)
    (tags : ι → (spatialTorus3D L).Plaq) (hp : PrivateFirstLinks tags) (a : ι → ℝ) (i : ι) (p q : Triple) :
    (β ^ 2 * projectedPivotRadius β ^ 2 / 2) * (a i)^2 ≤
      variance (fun g => plaquettePiece E tags a i (refreshMiddleLink ((S).p0 (tags i)) q g))
        (singleLinkCondLaw β ((S).p0 (tags i)) p.1.1 p.2 p.1.2) := by
  classical
  let e := (S).p0 (tags i)
  let U := q.1.2
  let W := U ((S).p1 (tags i)) * (U ((S).p2 (tags i)))⁻¹ * (U ((S).p3 (tags i)))⁻¹
  let m := ∫ V, barePlaquetteDefect (tags i) V ∂groundStateMeasure E
  let f : SU2Mat → ℝ := fun g => halfReTr (g * W)
  let μ := singleLinkCondLaw β e p.1.1 p.2 p.1.2
  have h₁ : (S).p1 (tags i) ≠ e := hp.p1_fixed i i
  have h₂ : (S).p2 (tags i) ≠ e := hp.p2_fixed i i
  have h₃ : (S).p3 (tags i) ≠ e := hp.p3_fixed i i
  have hHol (g : SU2Mat) : plaqHolonomy S (updateEdge U e g) (tags i) = g * W := by
    have h₀ : (S).p0 (tags i) = e := rfl
    simp only [plaqHolonomy, h₀, updateEdge, Function.update_self, Function.update_of_ne h₁,
      Function.update_of_ne h₂, Function.update_of_ne h₃, W, mul_assoc]
  have hfn : (fun g => plaquettePiece E tags a i (refreshMiddleLink e q g)) =
      fun g => (a i * β) * ((1 - m) - f g) := by
    funext g
    change a i * (β * ((1 - halfReTr (plaqHolonomy S (updateEdge U e g) (tags i))) - m * 1)) = _
    rw [hHol]
    dsimp only [f]
    ring
  have hm : Measurable f := measurable_halfReTr.comp (measurable_id.mul measurable_const)
  change _ ≤ variance (fun g => plaquettePiece E tags a i (refreshMiddleLink e q g)) μ
  rw [hfn, variance_const_mul, variance_const_sub hm.aestronglyMeasurable]
  have hbase := singleLinkCondLaw_halfReTr_variance_ge hβ e p.1.1 p.2 p.1.2 W
  have hh := mul_le_mul_of_nonneg_left hbase (sq_nonneg (a i * β))
  calc
    _ = (a i * β)^2 * (projectedPivotRadius β ^ 2 / 2) := by ring
    _ ≤ _ := hh

/-- The frozen product of native one-link laws gives a variance floor
for tagged plaquettes with private first links, for every scalar
prediction held fixed during the refresh. -/
theorem productRefresh_taggedPlaquettes_centered_sq_ge
    (E : PrincipalEigenpair S β) (hβ : 0 ≤ β)
    (tags : ι → (spatialTorus3D L).Plaq) (hp : PrivateFirstLinks tags) (a : ι → ℝ) (p : Triple) (z : ℝ) :
    let F := atMiddle (∑ i, a i • (β • centeredBarePlaquetteDefect E (tags i)))
    (β ^ 2 * projectedPivotRadius β ^ 2 / 2) * (∑ i, (a i)^2) ≤
      productRefresh (β := β) ((F - z • 1) * (F - z • 1)) p (plaquettePivotEdges tags) p := by
  classical
  intro F
  let edge := (S).p0 ∘ tags
  let H := plaquettePiece E tags a
  let s : Finset ι := Finset.univ
  have he : Function.Injective edge := hp.distinct
  have hEval (q : Triple) : F q = ∑ i ∈ s, H i q := by
    let ev : Obs →ₗ[ℝ] ℝ :=
      {toFun := fun f => f q.1.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl}
    exact map_sum ev (fun i => a i • (β • centeredBarePlaquetteDefect E (tags i))) s
  have hPrivate : ∀ i j, i ≠ j → ∀ q g, H i (refreshMiddleLink (edge j) q g) = H i q :=
    plaquettePiece_update_other E tags hp a
  have hAdditive (i : ι) (q : Triple) (g : SU2Mat) :
      F (refreshMiddleLink (edge i) q g) = F q +
        (H i (refreshMiddleLink (edge i) q g) - H i q) := by
    rw [hEval, hEval]
    rw [← Finset.sum_erase_add s (fun j => H j (refreshMiddleLink (edge i) q g))
      (Finset.mem_univ i), ← Finset.sum_erase_add s (fun j => H j q) (Finset.mem_univ i)]
    have hErase : (∑ j ∈ s.erase i, H j (refreshMiddleLink (edge i) q g)) =
        ∑ j ∈ s.erase i, H j q := by
      exact Finset.sum_congr rfl fun j hj => hPrivate j i (Finset.ne_of_mem_erase hj) q g
    rw [hErase]
    ring
  have h := productRefresh_additive_square_eq (β := β) edge he H F hPrivate hAdditive p p
    s.toList s.nodup_toList z
  dsimp only at h
  change _ ≤ productRefresh (β := β) (squareShift F z) p (s.toList.map edge) p
  rw [h, Finset.sum_map_toList]
  refine le_add_of_le_of_nonneg ?_ (sq_nonneg _)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => plaquettePiece_variance_ge E hβ tags hp a i p p

/-- With disjoint incident plaquettes, the frozen product is the
bounded measurable stationary block refresh of these first links. -/
theorem productRefreshObs_taggedPlaquettes_centered_sq_ge
    (E : PrincipalEigenpair S β) (hβ : 0 ≤ β) (hL : 2 ≤ L)
    (tags : ι → (spatialTorus3D L).Plaq) (hp : PrivateFirstLinks tags)
    (hdis : (plaquettePivotEdges tags).Pairwise (fun e f => Disjoint (incidentPlaqs e) (incidentPlaqs f)))
    (a : ι → ℝ) (p : Triple) (z : ℝ) :
    let F := atMiddle (∑ i, a i • (β • centeredBarePlaquetteDefect E (tags i)))
    (β ^ 2 * projectedPivotRadius β ^ 2 / 2) * (∑ i, (a i)^2) ≤
      productRefreshObs (β := β) hL ((F - z • 1) * (F - z • 1)) (plaquettePivotEdges tags) p := by
  intro F
  rw [productRefreshObs_apply hL _ _ hdis]
  exact productRefresh_taggedPlaquettes_centered_sq_ge E hβ tags hp a p z

/-- The frozen variance floor specialized to the parallel xy row. -/
theorem productRefresh_parallelXYRow_centered_sq_ge
    (E : PrincipalEigenpair S β) (hβ : 0 ≤ β) (hL : 2 ≤ L)
    (x : ι → Fin L) (hx : Function.Injective x) (a : ι → ℝ) (p : Triple) (z : ℝ) :
    let F := atMiddle (∑ i, a i • (β • centeredBarePlaquetteDefect E (parallelXYRow (x i))))
    (β ^ 2 * projectedPivotRadius β ^ 2 / 2) * (∑ i, (a i)^2) ≤
      productRefresh (β := β) ((F - z • 1) * (F - z • 1)) p (parallelXYRowPivotEdges x) p :=
  productRefresh_taggedPlaquettes_centered_sq_ge E hβ (parallelXYRow ∘ x)
    (privateFirstLinks_parallelXYRow hL x hx) a p z

end Tagged

#print axioms plaquettePivotEdges_pairwise
#print axioms productRefresh_taggedPlaquettes_centered_sq_ge
#print axioms productRefreshObs_taggedPlaquettes_centered_sq_ge
#print axioms parallelXYRowPivotEdges_pairwise
#print axioms productRefresh_parallelXYRow_centered_sq_ge

end

end MathIR.YM.SU2WilsonPlaquetteRowRefresh
