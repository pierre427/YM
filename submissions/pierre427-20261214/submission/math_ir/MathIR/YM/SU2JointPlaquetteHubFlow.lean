import MathIR.YM.SU2LocalPlaquetteEndpointFlow
import MathIR.YM.SU2WilsonOrbitCellCoercivity

/-!
# Joint plaquette hubs for stationary Wilson flow

A plaquette family can share exterior links provided each mark has a private
resampled first link. The exterior-conditioned law of the marked holonomies
is then exactly product Haar. A gauge-invariant joint trace event supplies an
extended hub with a stationary endpoint coefficient depending on the number
of private links.
-/

set_option autoImplicit false

open MeasureTheory
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.R2ZeroModeH2CoarseTransitionBridge
open MathIR.YM.R2ZeroModeH2TransverseBandBridge
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2LocalPlaquetteEndpointFlow
open MathIR.YM.SU2MultiSliceFiberTemporalGain
open MathIR.YM.SU2ThreeSliceBadExteriorVariance
open MathIR.YM.SU2ToronCapTwoTime
open MathIR.YM.SU2VolumeUniformLocalDoobEscape
open MathIR.YM.SU2WilsonBadExteriorEscape
open MathIR.YM.SU2WilsonOrbitCellCoercivity

namespace MathIR.YM.SU2JointPlaquetteHubFlow

noncomputable section

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "S" => spatialTorus3D L
local notation "Cfg" => SpatialConfig (spatialTorus3D L)

/-- A mark's first link is private when the first links are distinct and no
other edge of any marked plaquette belongs to the set of first links. -/
structure PrivateFirstLinks {ι : Type*} (p : ι → (spatialTorus3D L).Plaq) : Prop where
  distinct : Function.Injective ((spatialTorus3D L).p0 ∘ p)
  p1_fixed : ∀ i j, (spatialTorus3D L).p1 (p i) ≠ (spatialTorus3D L).p0 (p j)
  p2_fixed : ∀ i j, (spatialTorus3D L).p2 (p i) ≠ (spatialTorus3D L).p0 (p j)
  p3_fixed : ∀ i j, (spatialTorus3D L).p3 (p i) ≠ (spatialTorus3D L).p0 (p j)

private def pivotEmbedding {ι : Type*}
    (p : ι → (spatialTorus3D L).Plaq) (hp : PrivateFirstLinks p) :
    ι ↪ (spatialTorus3D L).Edge :=
  ⟨(spatialTorus3D L).p0 ∘ p, hp.distinct⟩

private theorem pivotExterior {ι : Type*}
    (p : ι → (spatialTorus3D L).Plaq) (hp : PrivateFirstLinks p) (i j : ι) :
    pivotEmbedding p hp j ≠ (spatialTorus3D L).p1 (p i) ∧
      pivotEmbedding p hp j ≠ (spatialTorus3D L).p2 (p i) ∧
      pivotEmbedding p hp j ≠ (spatialTorus3D L).p3 (p i) :=
  ⟨(hp.p1_fixed i j).symm, (hp.p2_fixed i j).symm, (hp.p3_fixed i j).symm⟩

/-- After one private Haar link redraw per mark, the whole tagged holonomy
vector has product Haar law for every fixed exterior. -/
theorem measurePreserving_joint_plaqHolonomy_merge {ι : Type*} [Fintype ι]
    (p : ι → (spatialTorus3D L).Plaq) (hp : PrivateFirstLinks p) (V : Cfg) :
    MeasurePreserving (fun W : Cfg => fun i =>
      plaqHolonomy S (mergeOn S (Finset.univ.map (pivotEmbedding p hp)) V W) (p i))
      (sliceHaar S) (Measure.pi fun _ : ι => su2Haar) :=
  measurePreserving_jointPlaquette_mergePivots p (pivotEmbedding p hp)
    (fun _ => rfl) (pivotExterior p hp) V

/-- Stationary slice event described by a measurable family of tagged
plaquette half-traces. The set (D) may couple the readouts. -/
def traceHub {ι : Type*} (p : ι → (spatialTorus3D L).Plaq) (D : Set (ι → ℝ)) : Set Cfg :=
  (fun V => fun i => halfReTr (plaqHolonomy S V (p i))) ⁻¹' D

theorem measurableSet_traceHub {ι : Type*} (p : ι → (spatialTorus3D L).Plaq) {D : Set (ι → ℝ)}
    (hD : MeasurableSet D) : MeasurableSet (traceHub p D) :=
  (measurable_pi_lambda _ fun i => measurable_halfReTr.comp (measurable_plaqHolonomy S (p i))) hD

theorem gaugeClosed_traceHub {ι : Type*} (p : ι → (spatialTorus3D L).Plaq) (D : Set (ι → ℝ)) :
    GaugeClosed (traceHub p D) := by
  intro g U
  have h : (fun i => halfReTr (plaqHolonomy S (gaugeAct S g U) (p i))) =
      fun i => halfReTr (plaqHolonomy S U (p i)) :=
    funext fun i => halfReTr_plaqHolonomy_gauge_invariant S g U (p i)
  change ((fun i => halfReTr (plaqHolonomy S (gaugeAct S g U) (p i))) ∈ D) ↔ _
  rw [h]
  rfl

/-- Haar reference probability of the hub in its joint trace coordinates. -/
def hubHaarMass {ι : Type*} [Fintype ι] (D : Set (ι → ℝ)) : ℝ :=
  (Measure.pi fun _ : ι => su2Haar).real ((fun V : ι → SU2Mat => fun i => halfReTr (V i)) ⁻¹' D)

private theorem measurableSet_tracePreimage {ι : Type*}
    {D : Set (ι → ℝ)} (hD : MeasurableSet D) :
    MeasurableSet ((fun W : ι → SU2Mat => fun i => halfReTr (W i)) ⁻¹' D) :=
  (measurable_pi_lambda _ fun i => measurable_halfReTr.comp (measurable_pi_apply i)) hD

/-- The Wilson Markov law hits the extended hub at positive lag with a
penalty for the controlled links, independent of the ambient torus size. -/
theorem doobIterate_ge_traceHub {ι : Type*} [Fintype ι] (E : PrincipalEigenpair S β)
    {k : ℕ} (hk : 0 < k) (p : ι → (spatialTorus3D L).Plaq) (hp : PrivateFirstLinks p)
    {D : Set (ι → ℝ)} (hD : MeasurableSet D) (U : Cfg) :
    Real.exp (-12 * |β| * (Fintype.card ι : ℝ)) * hubHaarMass D ≤
      (doobMarkovOp E)^[k] (indicatorObs (traceHub p D) (measurableSet_traceHub p hD)) U :=
  doobIterate_ge_jointPlaquetteEvent E hk p (pivotEmbedding p hp) (fun _ => rfl)
    (pivotExterior p hp) _ (measurableSet_tracePreimage hD) U

/-- Every region feeds the same extended hub. This is a lower bound for the
actual stationary pair law at any positive lag. -/
theorem rectangleFlow_ge_traceHub {ι : Type*} [Fintype ι] (E : PrincipalEigenpair S β)
    {k : ℕ} (hk : 0 < k) (p : ι → (spatialTorus3D L).Plaq) (hp : PrivateFirstLinks p)
    {D : Set (ι → ℝ)} (hD : MeasurableSet D) {B : Set Cfg} (hB : MeasurableSet B) :
    Real.exp (-12 * |β| * (Fintype.card ι : ℝ)) * hubHaarMass D *
      (groundStateMeasure E).real B ≤
        rectangleFlow E k B (traceHub p D) (measurableSet_traceHub p hD) :=
  rectangleFlow_ge_jointPlaquetteEvent E hk hB p (pivotEmbedding p hp) (fun _ => rfl)
    (pivotExterior p hp) _ (measurableSet_tracePreimage hD)

/-- A uniform hit coefficient is at most the hub's stationary mass.
Stationarity therefore limits a hub whose mass shrinks along the cutoffs. -/
theorem hubCoefficient_le_stationaryMass {ι : Type*} [Fintype ι] (E : PrincipalEigenpair S β)
    (p : ι → (spatialTorus3D L).Plaq) (hp : PrivateFirstLinks p)
    {D : Set (ι → ℝ)} (hD : MeasurableSet D) :
    Real.exp (-12 * |β| * (Fintype.card ι : ℝ)) * hubHaarMass D ≤
      (groundStateMeasure E).real (traceHub p D) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 0 < k := ⟨1, one_pos⟩
  let H := traceHub p D
  have hH : MeasurableSet H := measurableSet_traceHub p hD
  have h := rectangleFlow_ge_traceHub E hk p hp hD (B := Set.univ) MeasurableSet.univ
  rw [probReal_univ, mul_one] at h
  refine h.trans_eq ?_
  change rectangleFlow E k Set.univ H hH = _
  unfold rectangleFlow
  rw [Measure.restrict_univ, integral_doobMarkovOp_iterate E k]
  change (∫ U, H.indicator (fun _ => (1 : ℝ)) U ∂(groundStateMeasure E)) = _
  rw [integral_indicator hH, setIntegral_const, smul_eq_mul, mul_one]

/-- If one cell is the marked trace hub, actual Wilson rectangle flows
control the variance of cell values with the same local coefficient. -/
theorem rectangleFlow_weighted_mean_poincare_of_traceHub
    {ι κ : Type*} [Fintype ι] [Fintype κ] (E : PrincipalEigenpair S β)
    {k : ℕ} (hk : 0 < k) (p : ι → (spatialTorus3D L).Plaq) (hp : PrivateFirstLinks p)
    {D : Set (ι → ℝ)} (hD : MeasurableSet D)
    (A : κ → Set Cfg) (hA : ∀ i, MeasurableSet (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hP : 0 < (groundStateMeasure E).real (⋃ i, A i)) (m : κ → ℝ) (hub : κ)
    (hHub : A hub = traceHub p D) :
    let η := Real.exp (-12 * |β| * (Fintype.card ι : ℝ)) * hubHaarMass D
    let w := fun i => (groundStateMeasure E).real (A i)
    let P := (groundStateMeasure E).real (⋃ i, A i)
    let μ := (∑ i, w i * m i) / P
    η * (∑ i, w i * (m i - μ)^2) ≤
      (1 / 2 : ℝ) * ∑ i, ∑ j, rectangleFlow E k (A i) (A j) (hA j) * (m i - m j)^2 := by
  dsimp only
  refine rectangleFlow_weighted_mean_poincare_of_hub E k A hA hdis hP m hub
    (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg) ?_
  intro i _
  simpa only [hHub] using rectangleFlow_ge_traceHub E hk p hp hD (hA i)

/-- The xy plaquettes along a row may share uncontrolled y-links. -/
def parallelXYRow (x : Fin L) : (spatialTorus3D L).Plaq :=
  xyRowPlaquette 0 0 x

theorem privateFirstLinks_parallelXYRow {ι : Type*} (hL : 2 ≤ L)
    (x : ι → Fin L) (hx : Function.Injective x) :
    PrivateFirstLinks (parallelXYRow ∘ x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j h
    exact hx (congrArg (fun l : (spatialTorus3D L).Edge => l.1.1) h)
  · intro i j h
    exact (by decide : (1 : Fin 3) ≠ 0)
      (congrArg (fun l : (spatialTorus3D L).Edge => l.2) h)
  · intro i j h
    have hy : (0 : Fin L) + 1 = 0 :=
      congrArg (fun l : (spatialTorus3D L).Edge => l.1.2.1) h
    have hv := congrArg Fin.val (by simpa only [zero_add] using hy : (1 : Fin L) = 0)
    change 1 % L = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · intro i j h
    exact (by decide : (1 : Fin 3) ≠ 0)
      (congrArg (fun l : (spatialTorus3D L).Edge => l.2) h)

/-- The first two xy plaquettes along a row are adjacent, even on the side-two torus. -/
def adjacentXYPair (hL : 2 ≤ L) (i : Fin 2) : (spatialTorus3D L).Plaq :=
  parallelXYRow ⟨i.val, lt_of_lt_of_le i.isLt hL⟩

theorem privateFirstLinks_adjacentXYPair (hL : 2 ≤ L) :
    PrivateFirstLinks (adjacentXYPair hL) :=
  privateFirstLinks_parallelXYRow hL _ (fun _ _ h => Fin.ext (congrArg (fun j : Fin L => j.val) h))

theorem adjacentXYPair_shared_exterior (hL : 2 ≤ L) :
    (spatialTorus3D L).p1 (adjacentXYPair hL 0) =
      (spatialTorus3D L).p3 (adjacentXYPair hL 1) := by
  have hL1 : 1 < L := lt_of_lt_of_le (by decide : 1 < 2) hL
  have hx : (0 : Fin L) + 1 = ⟨1, hL1⟩ := by
    rw [zero_add]
    exact Fin.ext (Nat.mod_eq_of_lt hL1)
  change (((0 : Fin L) + 1, (0 : Fin L), (0 : Fin L)), (1 : Fin 3)) =
    ((⟨1, by omega⟩, (0 : Fin L), (0 : Fin L)), (1 : Fin 3))
  rw [hx]

/-- The two-cap reference mass is exactly the square of the single Haar cap mass. -/
theorem hubHaarMass_two_caps (t : ℝ) :
    hubHaarMass (Set.univ.pi fun _ : Fin 2 => Set.Ioi t) =
      (su2Haar (halfReTr ⁻¹' Set.Ioi t)).toReal ^ 2 := by
  have hpre : (fun W : Fin 2 → SU2Mat => fun i => halfReTr (W i)) ⁻¹'
      (Set.univ.pi fun _ => Set.Ioi t) =
        Set.univ.pi (fun _ => halfReTr ⁻¹' Set.Ioi t) := rfl
  rw [hubHaarMass, hpre, Measure.real, Measure.pi_pi, Fin.prod_univ_two,
    ENNReal.toReal_mul, pow_two]

/-- A concrete two-mark hub with a volume-independent rectangle coefficient
at every finite coupling and positive lag. -/
theorem rectangleFlow_ge_adjacentXYPair_caps (hL : 2 ≤ L) (E : PrincipalEigenpair S β)
    {k : ℕ} (hk : 0 < k) (t : ℝ) {B : Set Cfg} (hB : MeasurableSet B) :
    Real.exp (-24 * |β|) * (su2Haar (halfReTr ⁻¹' Set.Ioi t)).toReal ^ 2 *
      (groundStateMeasure E).real B ≤ rectangleFlow E k B
        (traceHub (adjacentXYPair hL) (Set.univ.pi fun _ : Fin 2 => Set.Ioi t))
        (measurableSet_traceHub _ (MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ioi)) := by
  have hD : MeasurableSet (Set.univ.pi fun _ : Fin 2 => Set.Ioi t) :=
    MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ioi
  have h := rectangleFlow_ge_traceHub E hk _ (privateFirstLinks_adjacentXYPair hL) hD hB
  rw [hubHaarMass_two_caps, Fintype.card_fin, Nat.cast_ofNat] at h
  have hexp : -12 * |β| * (2 : ℝ) = -24 * |β| := by ring
  simpa only [hexp] using h

theorem rectangleFlow_pos_adjacentXYPair_caps (hL : 2 ≤ L) (E : PrincipalEigenpair S β)
    {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : t < 1) {B : Set Cfg} (hB : MeasurableSet B)
    (hπB : 0 < (groundStateMeasure E).real B) :
    0 < rectangleFlow E k B
      (traceHub (adjacentXYPair hL) (Set.univ.pi fun _ : Fin 2 => Set.Ioi t))
      (measurableSet_traceHub _ (MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ioi)) := by
  have hCap : IsOpen (halfReTr ⁻¹' Set.Ioi t) := isOpen_Ioi.preimage continuous_halfReTr
  have hOne : (1 : SU2Mat) ∈ halfReTr ⁻¹' Set.Ioi t := by
    change t < halfReTr (1 : SU2Mat)
    simpa only [halfReTr_one] using ht
  have hHaar : 0 < (su2Haar (halfReTr ⁻¹' Set.Ioi t)).toReal :=
    ENNReal.toReal_pos (hCap.measure_pos su2Haar ⟨_, hOne⟩).ne' (measure_ne_top _ _)
  exact (mul_pos (mul_pos (Real.exp_pos _) (pow_pos hHaar _)) hπB).trans_le
    (rectangleFlow_ge_adjacentXYPair_caps hL E hk t hB)

#print axioms measurePreserving_joint_plaqHolonomy_merge
#print axioms gaugeClosed_traceHub
#print axioms rectangleFlow_ge_traceHub
#print axioms hubCoefficient_le_stationaryMass
#print axioms rectangleFlow_weighted_mean_poincare_of_traceHub
#print axioms adjacentXYPair_shared_exterior
#print axioms rectangleFlow_pos_adjacentXYPair_caps

end

end MathIR.YM.SU2JointPlaquetteHubFlow
