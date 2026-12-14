import MathIR.YM.SU2ToronCapTwoTime
import MathIR.YM.SU2VolumeUniformLocalDoobEscapeBridge

/-!
# Local plaquette Wilson endpoint flow

For every fixed exterior, one new Haar variable already supplies the exact
Haar law of a selected plaquette holonomy. The finite-energy comparison
charges just that edge, and the Markov property propagates the bound to
every positive lag in the native stationary Wilson endpoint law. For
families whose selected pivots leave all other plaquette edges fixed,
the same argument gives product Haar on the whole holonomy vector.
The selected plaquettes may share passive edges. The kernel and vacuum
oscillation estimates count a touched plaquette once, giving the coefficient
exp(-2 |β| (2 |A| + |affectedPlaqs A|)) for a pivot set A. For two xy
plaquettes in adjacent spatial layers, the common zx incidence reduces
the uniform exponent from 24 |β| to 22 |β|.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal
open MeasureTheory
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.R2ZeroModeH2CoarseTransitionBridge
open MathIR.YM.R2ZeroModeH2TransverseBandBridge
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2MultiSliceFiberTemporalGain
open MathIR.YM.SU2ThreeSliceBadExteriorVariance
open MathIR.YM.SU2ToronCapTwoTime
open MathIR.YM.SU2VolumeUniformLocalDoobEscape

namespace MathIR.YM.SU2LocalPlaquetteEndpointFlow

noncomputable section

variable {L : ℕ} [NeZero L] {β : ℝ}
local notation "Slice" => spatialTorus3D L
local notation "Cfg" => SpatialConfig Slice

private theorem measurePreserving_pivotCoordinates {ι : Type*} [Fintype ι]
    (e : ι ↪ (Slice).Edge) :
    MeasurePreserving (fun W : Cfg => fun i => W (e i))
      (sliceHaar Slice) (Measure.pi fun _ : ι => su2Haar) := by
  classical
  let F : Cfg → (ι → SU2Mat) := fun W i => W (e i)
  have hF : Measurable F := measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)
  refine ⟨hF, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  let r : (Slice).Edge → Set SU2Mat := Function.extend e s (fun _ => Set.univ)
  have hpre : F ⁻¹' Set.univ.pi s = Set.univ.pi r := by
    ext W
    simp only [Set.mem_preimage, Set.mem_univ_pi, F]
    constructor
    · intro h x
      by_cases hx : ∃ i, e i = x
      · obtain ⟨i, rfl⟩ := hx
        simpa only [r, e.injective.extend_apply] using h i
      · rw [show r x = Set.univ from Function.extend_apply' _ _ _ hx]
        exact Set.mem_univ _
    · intro h i
      simpa only [r, e.injective.extend_apply] using h (e i)
  rw [Measure.map_apply hF (MeasurableSet.univ_pi hs), hpre]
  change (Measure.pi fun _ : (Slice).Edge => su2Haar) (Set.univ.pi r) = _
  rw [Measure.pi_pi]
  calc
    _ = ∏ x ∈ Finset.univ.map e, su2Haar (r x) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro x _ hx
      have hx' : ¬ ∃ i, e i = x := by
        rintro ⟨i, rfl⟩
        exact hx (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      rw [show r x = Set.univ from Function.extend_apply' _ _ _ hx', measure_univ]
    _ = _ := by rw [Finset.prod_map]; simp [r, e.injective.extend_apply]

/-- Resampling the distinct first edges gives the full product Haar law of
the selected holonomies on every fixed exterior. Nonpivot boundary edges
may be shared between plaquettes. -/
theorem measurePreserving_jointPlaquette_mergePivots {ι : Type*} [Fintype ι]
    (p : ι → (Slice).Plaq) (e : ι ↪ (Slice).Edge) (hPivot : ∀ i, e i = (Slice).p0 (p i))
    (hExterior : ∀ i j, e j ≠ (Slice).p1 (p i) ∧ e j ≠ (Slice).p2 (p i) ∧ e j ≠ (Slice).p3 (p i))
    (V : Cfg) :
    MeasurePreserving (fun W : Cfg => fun i =>
      plaqHolonomy Slice (mergeOn Slice (Finset.univ.map e) V W) (p i))
      (sliceHaar Slice) (Measure.pi fun _ : ι => su2Haar) := by
  let A := Finset.univ.map e
  let a := fun i => V ((Slice).p1 (p i)) * (V ((Slice).p2 (p i)))⁻¹ * (V ((Slice).p3 (p i)))⁻¹
  have hmap : (fun W : Cfg => fun i => plaqHolonomy Slice (mergeOn Slice A V W) (p i)) =
      (fun z : ι → SU2Mat => fun i => z i * a i) ∘ (fun W : Cfg => fun i => W (e i)) := by
    funext W i
    have h0 : e i ∈ A := Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have h1 : (Slice).p1 (p i) ∉ A := fun h => by
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
      exact (hExterior i j).1 hj
    have h2 : (Slice).p2 (p i) ∉ A := fun h => by
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
      exact (hExterior i j).2.1 hj
    have h3 : (Slice).p3 (p i) ∉ A := fun h => by
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
      exact (hExterior i j).2.2 hj
    simp [plaqHolonomy, mergeOn, h0, h1, h2, h3, ← hPivot i, a, mul_assoc]
  change MeasurePreserving (fun W : Cfg => fun i =>
    plaqHolonomy Slice (mergeOn Slice A V W) (p i)) (sliceHaar Slice) _
  rw [hmap]
  exact (measurePreserving_pi (fun _ : ι => su2Haar) (fun _ : ι => su2Haar)
    (fun i => measurePreserving_mul_right su2Haar (a i))).comp
    (measurePreserving_pivotCoordinates e)

/-- Joint holonomy event for a selected finite family of spatial plaquettes. -/
def jointPlaquetteEvent {ι : Type*} (p : ι → (Slice).Plaq) (C : Set (ι → SU2Mat)) : Set Cfg :=
  (fun V i => plaqHolonomy Slice V (p i)) ⁻¹' C

theorem measurableSet_jointPlaquetteEvent {ι : Type*} (p : ι → (Slice).Plaq)
    {C : Set (ι → SU2Mat)} (hC : MeasurableSet C) :
    MeasurableSet (jointPlaquetteEvent p C) :=
  (measurable_pi_iff.mpr fun i => measurable_plaqHolonomy Slice (p i)) hC

private theorem doobIterate_ge_of_oneStep (E : PrincipalEigenpair Slice β)
    {k : ℕ} (hk : 0 < k) (f : BoundedMeasurableObs Cfg) {c : ℝ}
    (h : ∀ V, c ≤ doobMarkovOp E f V) (U : Cfg) :
    c ≤ (doobMarkovOp E)^[k] f U := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hnon (V : Cfg) : 0 ≤ (doobMarkovOp E f - constObs Slice c) V := sub_nonneg.mpr (h V)
  have h' := doobMarkovOp_iterate_nonneg E n hnon U
  rw [doobMarkovOp_iterate_sub, doobMarkovOp_pow_const] at h'
  rw [Function.iterate_succ_apply]
  exact sub_nonneg.mp h'

/-- The Wilson hit probability of a joint plaquette event charges one
resampled link per plaquette. The reference law is product Haar, including
when the event couples several holonomy coordinates. -/
theorem doobIterate_ge_jointPlaquetteEvent_affected {ι : Type*} [Fintype ι]
    (E : PrincipalEigenpair Slice β) {k : ℕ} (hk : 0 < k)
    (p : ι → (Slice).Plaq) (e : ι ↪ (Slice).Edge) (hPivot : ∀ i, e i = (Slice).p0 (p i))
    (hExterior : ∀ i j, e j ≠ (Slice).p1 (p i) ∧ e j ≠ (Slice).p2 (p i) ∧ e j ≠ (Slice).p3 (p i))
    (C : Set (ι → SU2Mat)) (hC : MeasurableSet C) (U : Cfg) :
    Real.exp (-2 * wilsonFiberExponent β (Finset.univ.map e)) * ((Measure.pi fun _ : ι => su2Haar) C).toReal ≤
      (doobMarkovOp E)^[k] (indicatorObs (jointPlaquetteEvent p C)
        (measurableSet_jointPlaquetteEvent p hC)) U := by
  let A := Finset.univ.map e
  let G := jointPlaquetteEvent p C
  let hG := measurableSet_jointPlaquetteEvent p hC
  let μ := Measure.pi fun _ : ι => su2Haar
  refine doobIterate_ge_of_oneStep E hk _ (fun V => ?_) U
  change Real.exp (-2 * wilsonFiberExponent β (Finset.univ.map e)) * (μ C).toReal ≤
    doobMarkovOp E (indicatorObs G hG) V
  refine doobMarkovOp_indObs_ge_of_haarFiber_lower_affected E A G hG (fun W => ?_) V
  let F := fun W' : Cfg => fun i => plaqHolonomy Slice (mergeOn Slice A W W') (p i)
  have hF : MeasurePreserving F (sliceHaar Slice) μ :=
    measurePreserving_jointPlaquette_mergePivots p e hPivot hExterior W
  have hind (W' : Cfg) :
      indicatorObs G hG (mergeOn Slice A W W') = C.indicator (fun _ => (1 : ℝ)) (F W') := by
    change G.indicator (fun _ => (1 : ℝ)) (mergeOn Slice A W W') =
      C.indicator (fun _ => (1 : ℝ)) (F W')
    by_cases hW : F W' ∈ C
    · have hW' : mergeOn Slice A W W' ∈ G := hW
      rw [Set.indicator_of_mem hW', Set.indicator_of_mem hW]
    · have hW' : mergeOn Slice A W W' ∉ G := hW
      rw [Set.indicator_of_notMem hW', Set.indicator_of_notMem hW]
  change (μ C).toReal ≤ ∫ W', indicatorObs G hG (mergeOn Slice A W W') ∂sliceHaar Slice
  simp_rw [hind]
  have hm : Measurable (C.indicator (fun _ : ι → SU2Mat => (1 : ℝ))) :=
    measurable_const.indicator hC
  have hmap := integral_map (μ := sliceHaar Slice) hF.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hF.map_eq] at hmap
  rw [← hmap, integral_indicator hC, setIntegral_const, smul_eq_mul, mul_one]
  exact le_rfl

/-- The coarser edge count is available without computing the affected plaquettes. -/
theorem doobIterate_ge_jointPlaquetteEvent {ι : Type*} [Fintype ι]
    (E : PrincipalEigenpair Slice β) {k : ℕ} (hk : 0 < k)
    (p : ι → (Slice).Plaq) (e : ι ↪ (Slice).Edge) (hPivot : ∀ i, e i = (Slice).p0 (p i))
    (hExterior : ∀ i j, e j ≠ (Slice).p1 (p i) ∧ e j ≠ (Slice).p2 (p i) ∧ e j ≠ (Slice).p3 (p i))
    (C : Set (ι → SU2Mat)) (hC : MeasurableSet C) (U : Cfg) :
    Real.exp (-12 * |β| * (Fintype.card ι : ℝ)) * ((Measure.pi fun _ : ι => su2Haar) C).toReal ≤
      (doobMarkovOp E)^[k] (indicatorObs (jointPlaquetteEvent p C)
        (measurableSet_jointPlaquetteEvent p hC)) U := by
  have hcost := wilsonFiberExponent_le_edgeBound β (Finset.univ.map e)
  simp only [Finset.card_map, Finset.card_univ] at hcost
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hcost]))
    ENNReal.toReal_nonneg).trans
    (doobIterate_ge_jointPlaquetteEvent_affected E hk p e hPivot hExterior C hC U)

/-- Native stationary endpoint flow into a joint holonomy event, with
the exact incidence cost of the resampled pivots. -/
theorem rectangleFlow_ge_jointPlaquetteEvent_affected {ι : Type*} [Fintype ι]
    (E : PrincipalEigenpair Slice β) {k : ℕ} (hk : 0 < k) {B : Set Cfg} (hB : MeasurableSet B)
    (p : ι → (Slice).Plaq) (e : ι ↪ (Slice).Edge) (hPivot : ∀ i, e i = (Slice).p0 (p i))
    (hExterior : ∀ i j, e j ≠ (Slice).p1 (p i) ∧ e j ≠ (Slice).p2 (p i) ∧ e j ≠ (Slice).p3 (p i))
    (C : Set (ι → SU2Mat)) (hC : MeasurableSet C) :
    Real.exp (-2 * wilsonFiberExponent β (Finset.univ.map e)) * ((Measure.pi fun _ : ι => su2Haar) C).toReal *
        (groundStateMeasure E).real B ≤
      rectangleFlow E k B (jointPlaquetteEvent p C) (measurableSet_jointPlaquetteEvent p hC) := by
  let π := groundStateMeasure E
  let c := Real.exp (-2 * wilsonFiberExponent β (Finset.univ.map e)) * ((Measure.pi fun _ : ι => su2Haar) C).toReal
  let g := (doobMarkovOp E)^[k]
    (indicatorObs (jointPlaquetteEvent p C) (measurableSet_jointPlaquetteEvent p hC))
  calc
    _ = ∫ _ in B, c ∂π := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ U in B, g U ∂π :=
      setIntegral_mono_on (integrable_const _).integrableOn (g.integrable π).integrableOn hB
        (fun U _ => doobIterate_ge_jointPlaquetteEvent_affected E hk p e hPivot hExterior C hC U)
    _ = _ := rfl

/-- The incidence bound gives the earlier volume-independent edge-count estimate. -/
theorem rectangleFlow_ge_jointPlaquetteEvent {ι : Type*} [Fintype ι]
    (E : PrincipalEigenpair Slice β) {k : ℕ} (hk : 0 < k) {B : Set Cfg} (hB : MeasurableSet B)
    (p : ι → (Slice).Plaq) (e : ι ↪ (Slice).Edge) (hPivot : ∀ i, e i = (Slice).p0 (p i))
    (hExterior : ∀ i j, e j ≠ (Slice).p1 (p i) ∧ e j ≠ (Slice).p2 (p i) ∧ e j ≠ (Slice).p3 (p i))
    (C : Set (ι → SU2Mat)) (hC : MeasurableSet C) :
    Real.exp (-12 * |β| * (Fintype.card ι : ℝ)) * ((Measure.pi fun _ : ι => su2Haar) C).toReal *
        (groundStateMeasure E).real B ≤
      rectangleFlow E k B (jointPlaquetteEvent p C) (measurableSet_jointPlaquetteEvent p hC) := by
  have hcost := wilsonFiberExponent_le_edgeBound β (Finset.univ.map e)
  simp only [Finset.card_map, Finset.card_univ] at hcost
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hcost]))
      ENNReal.toReal_nonneg) ENNReal.toReal_nonneg).trans
    (rectangleFlow_ge_jointPlaquetteEvent_affected E hk hB p e hPivot hExterior C hC)

private theorem finAddOne_ne_self (hL : 2 ≤ L) (y : Fin L) : y + 1 ≠ y := by
  intro h
  have hy : y = y + 1 := h.symm
  have hOne : (0 : Fin L) = 1 := by
    have := congrArg (fun a : Fin L => a - y) hy
    simpa [add_comm] using this
  have hVal : (0 : ℕ) = 1 % L := congrArg Fin.val hOne
  rw [Nat.mod_eq_of_lt (by omega : 1 < L)] at hVal
  omega

/-- The selected spatial xy plaquette whose lower corner is (x,y,z). -/
def xyRowPlaquette (y z x : Fin L) : (Slice).Plaq := ((x, y, z), 0)

/-- An arbitrary measurable joint event on a row of neighboring xy
plaquettes has the one-pivot-per-plaquette flow bound. Neighboring plaquettes
share passive edges, so the construction includes intersecting supports. -/
theorem rectangleFlow_ge_xyRowPlaquetteEvent {ι : Type*} [Fintype ι]
    (hL : 2 ≤ L) (E : PrincipalEigenpair Slice β) {k : ℕ} (hk : 0 < k)
    {B : Set Cfg} (hB : MeasurableSet B) (y z : Fin L) (x : ι ↪ Fin L)
    (C : Set (ι → SU2Mat)) (hC : MeasurableSet C) :
    Real.exp (-12 * |β| * (Fintype.card ι : ℝ)) * ((Measure.pi fun _ : ι => su2Haar) C).toReal *
        (groundStateMeasure E).real B ≤
      rectangleFlow E k B (jointPlaquetteEvent (fun i => xyRowPlaquette y z (x i)) C)
        (measurableSet_jointPlaquetteEvent (fun i => xyRowPlaquette y z (x i)) hC) := by
  let p := fun i => xyRowPlaquette y z (x i)
  let e : ι ↪ (Slice).Edge :=
    ⟨fun i => ((x i, y, z), 0), fun _ _ h => x.injective (congrArg (fun a => a.1.1) h)⟩
  refine rectangleFlow_ge_jointPlaquetteEvent E hk hB p e (fun _ => rfl) ?_ C hC
  intro i j
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact (by decide : (0 : Fin 3) ≠ 1) (congrArg (fun a => a.2) h)
  · exact (finAddOne_ne_self hL y) (congrArg (fun a => a.1.2.1) h).symm
  · exact (by decide : (0 : Fin 3) ≠ 1) (congrArg (fun a => a.2) h)

/-- Two xy plaquettes at the same planar site in adjacent spatial layers. -/
def xyAdjacentLayerPlaquette (x y : Fin L) (i : Fin 2) : (Slice).Plaq :=
  xyRowPlaquette y (if i = 0 then 0 else 0 + 1) x

/-- The two pivots lie on a common zx plaquette, which is charged once.
Thus a measurable joint event of the two xy holonomies has the sharper
flow coefficient with exponent 22 rather than the generic edge cost 24. -/
theorem rectangleFlow_ge_xyAdjacentLayerPlaquetteEvent
    (hL : 2 ≤ L) (E : PrincipalEigenpair Slice β) {k : ℕ} (hk : 0 < k)
    {B : Set Cfg} (hB : MeasurableSet B) (x y : Fin L)
    (C : Set (Fin 2 → SU2Mat)) (hC : MeasurableSet C) :
    Real.exp (-22 * |β|) * ((Measure.pi fun _ : Fin 2 => su2Haar) C).toReal *
        (groundStateMeasure E).real B ≤
      rectangleFlow E k B (jointPlaquetteEvent (xyAdjacentLayerPlaquette x y) C)
        (measurableSet_jointPlaquetteEvent (xyAdjacentLayerPlaquette x y) hC) := by
  let p := xyAdjacentLayerPlaquette x y
  let e : Fin 2 ↪ (Slice).Edge :=
    ⟨fun i => ((x, y, if i = 0 then 0 else 0 + 1), 0), by
      intro i j h
      have hz := congrArg (fun a => a.1.2.2) h
      fin_cases i <;> fin_cases j
      · rfl
      · exact (finAddOne_ne_self hL 0 hz.symm).elim
      · exact (finAddOne_ne_self hL 0 hz).elim
      · rfl⟩
  have hExt : ∀ i j, e j ≠ (Slice).p1 (p i) ∧ e j ≠ (Slice).p2 (p i) ∧
      e j ≠ (Slice).p3 (p i) := by
    intro i j
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact (by decide : (0 : Fin 3) ≠ 1) (congrArg (fun a => a.2) h)
    · exact (finAddOne_ne_self hL y) (congrArg (fun a => a.1.2.1) h).symm
    · exact (by decide : (0 : Fin 3) ≠ 1) (congrArg (fun a => a.2) h)
  let A := Finset.univ.map e
  have hAcard : A.card = 2 := by simp [A]
  have hA : A = {e 0, e 1} := by simp [A, Finset.univ_fin2]
  let q : (Slice).Plaq := ((x, y, 0), 2)
  have hq0 : q ∈ incidentPlaqs (e 0) := mem_incidentPlaqs_of_plaqEdge q 3
  have hq1 : q ∈ incidentPlaqs (e 1) := mem_incidentPlaqs_of_plaqEdge q 1
  have hUnion : affectedPlaqs A = incidentPlaqs (e 0) ∪ incidentPlaqs (e 1) := by
    rw [hA]
    simp [affectedPlaqs]
  have hOverlap : 0 < (incidentPlaqs (e 0) ∩ incidentPlaqs (e 1)).card :=
    Finset.card_pos.mpr ⟨q, Finset.mem_inter.mpr ⟨hq0, hq1⟩⟩
  have hAffected : (affectedPlaqs A).card ≤ 7 := by
    rw [hUnion]
    have h := Finset.card_union_add_card_inter (incidentPlaqs (e 0)) (incidentPlaqs (e 1))
    have h0 := incidentPlaqs_card_le (e 0)
    have h1 := incidentPlaqs_card_le (e 1)
    omega
  have hcost : wilsonFiberExponent β A ≤ 11 * |β| := by
    have hcard : ((affectedPlaqs A).card : ℝ) ≤ 7 := by exact_mod_cast hAffected
    unfold wilsonFiberExponent
    rw [hAcard]
    norm_num
    nlinarith only [mul_le_mul_of_nonneg_left hcard (abs_nonneg β)]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hcost]))
      ENNReal.toReal_nonneg) ENNReal.toReal_nonneg).trans
    (rectangleFlow_ge_jointPlaquetteEvent_affected E hk hB p e (fun _ => rfl) hExt C hC)

/-- A uniform one-edge finite-energy hit bound survives every further Markov
step for the same Wilson law and the same plaquette event. -/
theorem doobIterate_ge_single_plaquette (hL : 2 ≤ L) (E : PrincipalEigenpair Slice β)
    {k : ℕ} (hk : 0 < k) (p : (spatialTorus3D L).Plaq) (C : Set SU2Mat) (hC : MeasurableSet C) (U : Cfg) :
    Real.exp (-12 * |β|) * (su2Haar C).toReal ≤
      (doobMarkovOp E)^[k] (indicatorObs ((fun V => plaqHolonomy Slice V p) ⁻¹' C)
        ((measurable_plaqHolonomy _ p) hC)) U := by
  exact doobIterate_ge_of_oneStep E hk _ (fun V =>
    doobMarkovOp_indObs_ge_single_plaquette hL E p C hC V) U

/-- Stationary flow from any measurable set to a single plaquette event has a
finite-energy lower bound with no total-volume factor. -/
theorem rectangleFlow_ge_single_plaquette_target (hL : 2 ≤ L) (E : PrincipalEigenpair Slice β)
    {k : ℕ} (hk : 0 < k) {B : Set Cfg} (hB : MeasurableSet B)
    (p : (spatialTorus3D L).Plaq) (C : Set SU2Mat) (hC : MeasurableSet C) :
    Real.exp (-12 * |β|) * (su2Haar C).toReal * (groundStateMeasure E).real B ≤
      rectangleFlow E k B ((fun V => plaqHolonomy Slice V p) ⁻¹' C)
        ((measurable_plaqHolonomy _ p) hC) := by
  let π := groundStateMeasure E
  let c := Real.exp (-12 * |β|) * (su2Haar C).toReal
  let G := (fun V => plaqHolonomy Slice V p) ⁻¹' C
  let g := (doobMarkovOp E)^[k] (indicatorObs G ((measurable_plaqHolonomy _ p) hC))
  calc
    _ = ∫ _ in B, c ∂π := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ U in B, g U ∂π :=
      setIntegral_mono_on (integrable_const _).integrableOn (g.integrable π).integrableOn hB
        (fun U _ => doobIterate_ge_single_plaquette hL E hk p C hC U)
    _ = _ := rfl

/-- Reversibility gives the same volume-independent bound in the opposite
direction for a source event of the plaquette half-trace. -/
theorem rectangleFlow_ge_single_plaquette_halfTrace_source (hL : 2 ≤ L)
    (E : PrincipalEigenpair Slice β) {k : ℕ} (hk : 0 < k) (p : (spatialTorus3D L).Plaq)
    (I : Set ℝ) (hI : MeasurableSet I) {B : Set Cfg} (hB : MeasurableSet B) :
    Real.exp (-12 * |β|) * (su2Haar (halfReTr ⁻¹' I)).toReal * (groundStateMeasure E).real B ≤
      rectangleFlow E k ((fun V => halfReTr (plaqHolonomy Slice V p)) ⁻¹' I) B hB := by
  have hC : MeasurableSet (halfReTr ⁻¹' I) := measurable_halfReTr hI
  have hG : MeasurableSet ((fun V => halfReTr (plaqHolonomy Slice V p)) ⁻¹' I) :=
    (measurable_plaqHolonomy _ p) hC
  rw [rectangleFlow_symm E k _ B hG hB]
  exact rectangleFlow_ge_single_plaquette_target hL E hk hB p (halfReTr ⁻¹' I) hC

/-- Every strict plaquette cap below the identity half-trace has positive
flow to each positive-mass stationary event at any positive lag. -/
theorem rectangleFlow_pos_single_plaquette_cap_source (hL : 2 ≤ L)
    (E : PrincipalEigenpair Slice β) {k : ℕ} (hk : 0 < k) (p : (spatialTorus3D L).Plaq)
    {t : ℝ} (ht : t < 1) {B : Set Cfg} (hB : MeasurableSet B)
    (hπB : 0 < (groundStateMeasure E).real B) :
    0 < rectangleFlow E k ((fun V => halfReTr (plaqHolonomy Slice V p)) ⁻¹' Set.Ioi t) B hB := by
  have hCap : IsOpen (halfReTr ⁻¹' Set.Ioi t) := isOpen_Ioi.preimage continuous_halfReTr
  have hOne : (1 : SU2Mat) ∈ halfReTr ⁻¹' Set.Ioi t := by
    change t < halfReTr (1 : SU2Mat)
    simpa only [halfReTr_one] using ht
  have hHaar : 0 < (su2Haar (halfReTr ⁻¹' Set.Ioi t)).toReal :=
    ENNReal.toReal_pos (hCap.measure_pos su2Haar ⟨_, hOne⟩).ne' (measure_ne_top _ _)
  exact (mul_pos (mul_pos (Real.exp_pos _) hHaar) hπB).trans_le
    (rectangleFlow_ge_single_plaquette_halfTrace_source hL E hk p _ measurableSet_Ioi hB)

#print axioms measurePreserving_jointPlaquette_mergePivots
#print axioms doobIterate_ge_jointPlaquetteEvent
#print axioms rectangleFlow_ge_jointPlaquetteEvent
#print axioms rectangleFlow_ge_jointPlaquetteEvent_affected
#print axioms rectangleFlow_ge_xyRowPlaquetteEvent
#print axioms rectangleFlow_ge_xyAdjacentLayerPlaquetteEvent
#print axioms rectangleFlow_ge_single_plaquette_target
#print axioms rectangleFlow_ge_single_plaquette_halfTrace_source
#print axioms rectangleFlow_pos_single_plaquette_cap_source

end

end MathIR.YM.SU2LocalPlaquetteEndpointFlow
