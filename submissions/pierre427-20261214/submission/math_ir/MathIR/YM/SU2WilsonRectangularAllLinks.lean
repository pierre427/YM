import MathIR.YM.SU2PeriodicAllLinksHaarBridge
import MathIR.YM.SU2PeriodicTorus4DReflectionPositivityBridge
import MathIR.YM.SU2WilsonKineticEntropy
import MathIR.YM.SU2PhysicalTransferEigenbasisBridge
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Rectangular reindexing of the projected Wilson all-link law

The full periodic space-time Wilson law and the rectangular product-Haar
law use the same links and plaquette defects after an explicit coordinate
reindexing. Reversed plaquettes preserve the real half-trace.
-/

set_option autoImplicit false

namespace MathIR.YM.SU2WilsonRectangularAllLinks

open MeasureTheory
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2CanonicalHaarWeylUnification
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2PeriodicAllLinksHaarBridge
open MathIR.YM.SU2PeriodicCylinderClusterLift
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward
open MathIR.YM.SU2PeriodicTorus4D
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2ProductHaarWilsonAreaLaw
open MathIR.Bridge.CompactGroupOSInstantiation

noncomputable section

/-- The genuine spatial slice of a four-dimensional torus with
independent spatial periods, with the usual oriented xy, yz and zx faces. -/
def spatialTorusRect3D (X Y Z : ℕ) [NeZero X] [NeZero Y] [NeZero Z] : SpatialSlice where
  Site := Fin X × Fin Y × Fin Z
  Edge := (Fin X × Fin Y × Fin Z) × Fin 3
  Plaq := (Fin X × Fin Y × Fin Z) × Fin 3
  src e := e.1
  dst e :=
    match e.2 with
    | ⟨0, _⟩ => (e.1.1 + 1, e.1.2.1, e.1.2.2)
    | ⟨1, _⟩ => (e.1.1, e.1.2.1 + 1, e.1.2.2)
    | ⟨2, _⟩ => (e.1.1, e.1.2.1, e.1.2.2 + 1)
  p0 p :=
    match p.2 with
    | ⟨0, _⟩ => (p.1, ⟨0, by omega⟩)
    | ⟨1, _⟩ => (p.1, ⟨1, by omega⟩)
    | ⟨2, _⟩ => (p.1, ⟨2, by omega⟩)
  p1 p :=
    match p.2 with
    | ⟨0, _⟩ => ((p.1.1 + 1, p.1.2.1, p.1.2.2), ⟨1, by omega⟩)
    | ⟨1, _⟩ => ((p.1.1, p.1.2.1 + 1, p.1.2.2), ⟨2, by omega⟩)
    | ⟨2, _⟩ => ((p.1.1, p.1.2.1, p.1.2.2 + 1), ⟨0, by omega⟩)
  p2 p :=
    match p.2 with
    | ⟨0, _⟩ => ((p.1.1, p.1.2.1 + 1, p.1.2.2), ⟨0, by omega⟩)
    | ⟨1, _⟩ => ((p.1.1, p.1.2.1, p.1.2.2 + 1), ⟨1, by omega⟩)
    | ⟨2, _⟩ => ((p.1.1 + 1, p.1.2.1, p.1.2.2), ⟨2, by omega⟩)
  p3 p :=
    match p.2 with
    | ⟨0, _⟩ => (p.1, ⟨1, by omega⟩)
    | ⟨1, _⟩ => (p.1, ⟨2, by omega⟩)
    | ⟨2, _⟩ => (p.1, ⟨0, by omega⟩)
  loop01 p := by
    rcases p with ⟨⟨x, y, z⟩, d⟩
    fin_cases d <;> rfl
  loop12 p := by
    rcases p with ⟨⟨x, y, z⟩, d⟩
    fin_cases d <;> rfl
  loop23 p := by
    rcases p with ⟨⟨x, y, z⟩, d⟩
    fin_cases d <;> rfl
  loop30 p := by
    rcases p with ⟨⟨x, y, z⟩, d⟩
    fin_cases d <;> rfl

section AllSideLengths

variable {X Y Z R : ℕ} [NeZero X] [NeZero Y] [NeZero Z] [NeZero R]
local notation "S" => spatialTorusRect3D X Y Z
abbrev BoxLinkConfig (X Y Z R : ℕ) [NeZero X] [NeZero Y] [NeZero Z] :=
  (Fin R → SpatialConfig (spatialTorusRect3D X Y Z)) × PeriodicTemporalConfig (spatialTorusRect3D X Y Z) R

/-- Axis zero is the periodic time link. Axes one through three are the
actual spatial links of the corresponding time slice. -/
def boxEdgeEquiv (X Y Z R : ℕ) [NeZero X] [NeZero Y] [NeZero Z] : TorusEdge R X Y Z ≃ PerLink (spatialTorusRect3D X Y Z) R where
  toFun q := Fin.cases (.temporal q.1.1 q.1.2) (fun d => .spatial q.1.1 (q.1.2,d)) q.2
  invFun
    | .spatial t (x,d) => ((t,x),d.succ)
    | .temporal t x => ((t,x),0)
  left_inv := by
    rintro ⟨x,d⟩
    refine Fin.cases ?_ (fun _ => ?_) d <;> rfl
  right_inv := by
    rintro (⟨t,⟨x,d⟩⟩ | ⟨t,x⟩) <;> rfl

private def perLinkToBoxIndex (X Y Z R : ℕ) [NeZero X] [NeZero Y] [NeZero Z] :
    PerLink (spatialTorusRect3D X Y Z) R ≃ Fin (4*(R*X*Y*Z)) :=
  (boxEdgeEquiv X Y Z R).symm.trans (torusEdgeEquiv R X Y Z)

private def rawLinkValue (U : BoxLinkConfig X Y Z R) : PerLink S R → SU2Mat
  | .spatial t e => U.1 t e
  | .temporal t x => U.2 t x

/-- The same link configuration, now indexed by the rectangular torus
and written in the physical quaternion realization of SU(2). -/
def boxConfig (X Y Z R : ℕ) [NeZero X] [NeZero Y] [NeZero Z] (U : BoxLinkConfig X Y Z R) :
    GaugeConfig (4*(R*X*Y*Z)) :=
  fun i => su2PhysicalEquivSU2Mat.symm (rawLinkValue U ((perLinkToBoxIndex X Y Z R).symm i))

private theorem measurable_legacy_to_mat : Measurable su2ToSU2Mat := by
  let g (q : SU2WilsonMeasureAndGauge.SU2) : S3 :=
    ⟨![q.a0, q.a3, q.a2, q.a1], by unfold sqNorm4; dsimp; linarith [q.norm_sq]⟩
  have h : Measurable (fun q => (g q).1) := by
    apply measurable_pi_lambda
    intro i
    fin_cases i
    · exact SU2WilsonMeasureAndGauge.SU2.measurable_a0
    · exact SU2WilsonMeasureAndGauge.SU2.measurable_a3
    · exact SU2WilsonMeasureAndGauge.SU2.measurable_a2
    · exact SU2WilsonMeasureAndGauge.SU2.measurable_a1
  have hg : Measurable g := Measurable.subtype_mk h
  exact su2ToS3Homeomorph.symm.continuous.measurable.comp hg

private def legacyToPhysical : SU2WilsonMeasureAndGauge.SU2 → SU2 :=
  su2PhysicalEquivSU2Mat.symm ∘ su2ToSU2Mat

private theorem measurePreserving_legacyToPhysical :
    MeasurePreserving legacyToPhysical su2HaarOnSU2 canonicalHaarSU2 := by
  have hm := su2PhysicalEquivSU2Mat.symm.continuous.measurable.comp measurable_legacy_to_mat
  refine ⟨hm, ?_⟩
  change Measure.map (su2PhysicalEquivSU2Mat.symm ∘ su2ToSU2Mat) su2HaarOnSU2 = _
  rw [su2HaarOnSU2, Measure.map_map hm measurable_su2MatToSU2, canonicalHaarSU2_eq_map_su2MatHaar]
  congr 1

/-- The all-links reindexing preserves the complete product Haar law. -/
theorem measurePreserving_boxConfig (X Y Z R : ℕ) [NeZero X] [NeZero Y] [NeZero Z] [NeZero R] :
    MeasurePreserving (boxConfig X Y Z R) (full4DPeriodicHaar (spatialTorusRect3D X Y Z) R)
      (prodHaarMeasure (4*(R*X*Y*Z)) canonicalHaarSU2) := by
  let M (U : PerLink (spatialTorusRect3D X Y Z) R → SU2WilsonMeasureAndGauge.SU2) :
      PerLink (spatialTorusRect3D X Y Z) R → SU2 := fun i => legacyToPhysical (U i)
  have hM : MeasurePreserving M (Measure.pi fun _ => su2HaarOnSU2)
      (Measure.pi fun _ => canonicalHaarSU2) := by
    refine ⟨measurable_pi_lambda _ fun i => measurePreserving_legacyToPhysical.measurable.comp (measurable_pi_apply i), ?_⟩
    unfold M
    rw [Measure.pi_map_pi (fun _ => measurePreserving_legacyToPhysical.measurable.aemeasurable)]
    exact congrArg Measure.pi (funext fun _ => measurePreserving_legacyToPhysical.map_eq)
  have h := (measurePreserving_piCongrLeft (fun _ : Fin (4*(R*X*Y*Z)) => canonicalHaarSU2)
    (perLinkToBoxIndex X Y Z R)).comp (hM.comp (measurePreserving_full4DToPerLink (spatialTorusRect3D X Y Z) R))
  change MeasurePreserving (boxConfig X Y Z R) _ (Measure.pi fun _ => canonicalHaarSU2)
  convert h using 1
  funext U i
  obtain ⟨j,rfl⟩ := (perLinkToBoxIndex X Y Z R).surjective i
  simp only [boxConfig, Function.comp_apply, Equiv.symm_apply_apply,
    MeasurableEquiv.piCongrLeft_apply_apply]
  cases j <;> simp [rawLinkValue, M, legacyToPhysical, full4DToPerLink, su2MatToSU2_left_inv]

/-- Rectangular face indices, with the xz face identified with the
oppositely oriented spatial zx face of the slice model. -/
def boxFaceEquiv (X Y Z R : ℕ) [NeZero X] [NeZero Y] [NeZero Z] : TorusPlaq R X Y Z ≃ PerPlaq (spatialTorusRect3D X Y Z) R where
  toFun q :=
    match q.2 with
    | ⟨0,_⟩ => .temporal q.1.1 (q.1.2,0)
    | ⟨1,_⟩ => .temporal q.1.1 (q.1.2,1)
    | ⟨2,_⟩ => .temporal q.1.1 (q.1.2,2)
    | ⟨3,_⟩ => .spatial q.1.1 (q.1.2,0)
    | ⟨4,_⟩ => .spatial q.1.1 (q.1.2,2)
    | ⟨5,_⟩ => .spatial q.1.1 (q.1.2,1)
  invFun
    | .spatial t (x,d) => ((t,x), match d with | ⟨0,_⟩ => 3 | ⟨1,_⟩ => 5 | ⟨2,_⟩ => 4)
    | .temporal t (x,d) => ((t,x),d.castLE (by omega))
  left_inv := by rintro ⟨x,d⟩; fin_cases d <;> rfl
  right_inv := by rintro (⟨t,⟨x,d⟩⟩ | ⟨t,⟨x,d⟩⟩) <;> fin_cases d <;> rfl

def boxFaceTrace (U : BoxLinkConfig X Y Z R) : PerPlaq S R → ℝ
  | .spatial t p => halfReTr (CanonicalTransferOperatorVacuum.plaqHolonomy S (U.1 t) p)
  | .temporal t e => halfReTr (temporalPlaqHolonomy S R U.1 U.2 t e)

private theorem incFin_eq_add_one {N : ℕ} [NeZero N] (i : Fin N) :
    incFin i = i+1 := by
  apply Fin.ext
  change (i.val+1) % N = (i.val+1%N)%N
  rw [Nat.add_mod_mod]

omit [NeZero R] in
private theorem boxConfig_apply (U : BoxLinkConfig X Y Z R) (e : TorusEdge R X Y Z) :
    boxConfig X Y Z R U (torusEdgeEquiv R X Y Z e) =
      su2PhysicalEquivSU2Mat.symm (rawLinkValue U (boxEdgeEquiv X Y Z R e)) := by
  simp [boxConfig, perLinkToBoxIndex]

private theorem halfReTr_flip_face (a b c d : SU2Mat) :
    halfReTr (a*b*c⁻¹*d⁻¹) = halfReTr (d*c*b⁻¹*a⁻¹) := by
  calc
    _ = halfReTr ((a*b*c⁻¹*d⁻¹)⁻¹) := (halfReTr_inv _).symm
    _ = _ := by simp only [mul_inv_rev, inv_inv, mul_assoc]

set_option maxHeartbeats 300000 in
/-- Every face has the same real half-trace in the two representations. -/
theorem box_face_trace (hR : 2 ≤ R) (hX : 2 ≤ X) (hY : 2 ≤ Y) (hZ : 2 ≤ Z)
    (U : BoxLinkConfig X Y Z R) (q : TorusPlaq R X Y Z) :
    halfTr (SU2PhysicalWilson.plaqHolonomy (periodicTorus4D R X Y Z hR hX hY hZ)
      (boxConfig X Y Z R U) (torusPlaqEquiv R X Y Z q)) =
      boxFaceTrace U (boxFaceEquiv X Y Z R q) := by
  unfold SU2PhysicalWilson.plaqHolonomy orientedLink periodicTorus4D
  simp only [Equiv.symm_apply_apply, torusPlaqSign, ↓reduceIte, Bool.false_eq_true,
    boxConfig_apply]
  rw [← halfReTr_su2PhysicalEquivSU2Mat]
  simp only [su2PhysicalEquivSU2Mat_mul, su2PhysicalEquivSU2Mat_inv, Homeomorph.apply_symm_apply]
  rcases q with ⟨⟨t,x,y,z⟩,d⟩
  fin_cases d
  · change halfReTr (U.2 t (x,y,z) * U.1 (incFin t) ((x,y,z),0) *
        (U.2 t (incFin x,y,z))⁻¹ * (U.1 t ((x,y,z),0))⁻¹) =
      halfReTr (U.1 t ((x,y,z),0) * U.2 t (x+1,y,z) *
        (U.1 (t+1) ((x,y,z),0))⁻¹ * (U.2 t (x,y,z))⁻¹)
    simp only [incFin_eq_add_one]
    exact halfReTr_flip_face _ _ _ _
  · change halfReTr (U.2 t (x,y,z) * U.1 (incFin t) ((x,y,z),1) *
        (U.2 t (x,incFin y,z))⁻¹ * (U.1 t ((x,y,z),1))⁻¹) =
      halfReTr (U.1 t ((x,y,z),1) * U.2 t (x,y+1,z) *
        (U.1 (t+1) ((x,y,z),1))⁻¹ * (U.2 t (x,y,z))⁻¹)
    simp only [incFin_eq_add_one]
    exact halfReTr_flip_face _ _ _ _
  · change halfReTr (U.2 t (x,y,z) * U.1 (incFin t) ((x,y,z),2) *
        (U.2 t (x,y,incFin z))⁻¹ * (U.1 t ((x,y,z),2))⁻¹) =
      halfReTr (U.1 t ((x,y,z),2) * U.2 t (x,y,z+1) *
        (U.1 (t+1) ((x,y,z),2))⁻¹ * (U.2 t (x,y,z))⁻¹)
    simp only [incFin_eq_add_one]
    exact halfReTr_flip_face _ _ _ _
  · change halfReTr (U.1 t ((x,y,z),0) * U.1 t ((incFin x,y,z),1) *
        (U.1 t ((x,incFin y,z),0))⁻¹ * (U.1 t ((x,y,z),1))⁻¹) =
      halfReTr (U.1 t ((x,y,z),0) * U.1 t ((x+1,y,z),1) *
        (U.1 t ((x,y+1,z),0))⁻¹ * (U.1 t ((x,y,z),1))⁻¹)
    simp only [incFin_eq_add_one]
  · change halfReTr (U.1 t ((x,y,z),0) * U.1 t ((incFin x,y,z),2) *
        (U.1 t ((x,y,incFin z),0))⁻¹ * (U.1 t ((x,y,z),2))⁻¹) =
      halfReTr (U.1 t ((x,y,z),2) * U.1 t ((x,y,z+1),0) *
        (U.1 t ((x+1,y,z),2))⁻¹ * (U.1 t ((x,y,z),0))⁻¹)
    simp only [incFin_eq_add_one]
    exact halfReTr_flip_face _ _ _ _
  · change halfReTr (U.1 t ((x,y,z),1) * U.1 t ((x,incFin y,z),2) *
        (U.1 t ((x,y,incFin z),1))⁻¹ * (U.1 t ((x,y,z),2))⁻¹) =
      halfReTr (U.1 t ((x,y,z),1) * U.1 t ((x,y+1,z),2) *
        (U.1 t ((x,y,z+1),1))⁻¹ * (U.1 t ((x,y,z),2))⁻¹)
    simp only [incFin_eq_add_one]

/-- The complete anisotropic rectangular action agrees with the physical
full periodic action, including every seam plaquette. -/
theorem box_wilsonAction (hR : 2 ≤ R) (hX : 2 ≤ X) (hY : 2 ≤ Y) (hZ : 2 ≤ Z) (β : ℝ) (U : BoxLinkConfig X Y Z R) :
    wilsonAction β (periodicTorus4D R X Y Z hR hX hY hZ) (boxConfig X Y Z R U) =
      β * full4DPeriodicWilsonAction S R U.1 U.2 := by
  unfold wilsonAction
  congr 1
  calc
    _ = ∑ q : TorusPlaq R X Y Z, halfTr (SU2PhysicalWilson.plaqHolonomy (periodicTorus4D R X Y Z hR hX hY hZ)
        (boxConfig X Y Z R U) (torusPlaqEquiv R X Y Z q)) :=
      ((torusPlaqEquiv R X Y Z).sum_comp _).symm
    _ = ∑ p : PerPlaq S R, boxFaceTrace U p := by
      simp_rw [box_face_trace hR hX hY hZ]
      exact (boxFaceEquiv X Y Z R).sum_comp _
    _ = _ := by
      rw [← (perPlaqEquivSum S R).symm.sum_comp (boxFaceTrace U), Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fintype.sum_prod_type, full4DPeriodicWilsonAction, Finset.sum_add_distrib]
      rfl

/-- Equality of partition functions for the finite all-links Wilson
cylinder and the same rectangular torus in the reflection framework. -/
theorem box_partition_eq (hR : 2 ≤ R) (hX : 2 ≤ X) (hY : 2 ≤ Y) (hZ : 2 ≤ Z) (β : ℝ) :
    wilsonZ β (periodicTorus4D R X Y Z hR hX hY hZ)
      (prodHaarMeasure (4*(R*X*Y*Z)) canonicalHaarSU2) =
        full4DPeriodicWilsonPartition S β R := by
  unfold wilsonZ full4DPeriodicWilsonPartition
  have hm := measurePreserving_boxConfig X Y Z R
  let B : GaugeConfig (4*(R*X*Y*Z)) → ℝ :=
    wilsonBoltzmann β (periodicTorus4D R X Y Z hR hX hY hZ)
  have hB : Continuous B := continuous_wilsonBoltzmann β _
  change (∫ U, B U ∂prodHaarMeasure (4*(R*X*Y*Z)) canonicalHaarSU2) = _
  rw [← hm.map_eq, integral_map hm.measurable.aemeasurable
    hB.measurable.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => by
    dsimp only [Function.comp_apply, B]
    rw [wilsonBoltzmann, box_wilsonAction hR hX hY hZ])

/-- Normalized expectations of measurable real observables agree under the
configuration reindexing with the original full-period Boltzmann law. -/
theorem box_expect_eq (hR : 2 ≤ R) (hX : 2 ≤ X) (hY : 2 ≤ Y) (hZ : 2 ≤ Z) (β : ℝ)
    {F : GaugeConfig (4*(R*X*Y*Z)) → ℝ} (hF : Measurable F) :
    wilsonExpect β (periodicTorus4D R X Y Z hR hX hY hZ)
      (prodHaarMeasure (4*(R*X*Y*Z)) canonicalHaarSU2) F =
      (full4DPeriodicWilsonPartition S β R)⁻¹ *
        ∫ U, F (boxConfig X Y Z R U) *
          Real.exp (β * full4DPeriodicWilsonAction S R U.1 U.2) ∂full4DPeriodicHaar S R := by
  unfold wilsonExpect
  rw [box_partition_eq hR hX hY hZ]
  congr 1
  have hm := measurePreserving_boxConfig X Y Z R
  let B : GaugeConfig (4*(R*X*Y*Z)) → ℝ :=
    wilsonBoltzmann β (periodicTorus4D R X Y Z hR hX hY hZ)
  have hB : Measurable B := (continuous_wilsonBoltzmann β _).measurable
  change (∫ U, F U * B U ∂prodHaarMeasure (4*(R*X*Y*Z)) canonicalHaarSU2) = _
  have hFB : Measurable (fun U => F U * B U) := hF.mul hB
  rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hFB.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => by
    dsimp only [Function.comp_apply, B]
    rw [wilsonBoltzmann, box_wilsonAction hR hX hY hZ])


/-- Partition of the oriented, fully rectangular Wilson torus with normalized
product Haar reference. -/
def boxWilsonZ (R X Y Z : ℕ) (hR : 2 ≤ R) (hX : 2 ≤ X) (hY : 2 ≤ Y) (hZ : 2 ≤ Z)
    (β : ℝ) : ℝ :=
  wilsonZ β (periodicTorus4D R X Y Z hR hX hY hZ)
    (prodHaarMeasure (4*(R*X*Y*Z)) canonicalHaarSU2)

private def cycleVertex (R X Y Z : ℕ) :
    TorusVert R X Y Z ≃ TorusVert X Y Z R where
  toFun v := (v.2.1, v.2.2.1, v.2.2.2, v.1)
  invFun v := (v.2.2.2, v.1, v.2.1, v.2.2.1)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def cycleAxis : Equiv.Perm (Fin 4) where
  toFun := ![3,0,1,2]
  invFun := ![1,2,3,0]
  left_inv := by intro d; fin_cases d <;> rfl
  right_inv := by intro d; fin_cases d <;> rfl

private def cyclePlane : Equiv.Perm (Fin 6) where
  toFun := ![2,4,5,0,1,3]
  invFun := ![3,4,0,5,1,2]
  left_inv := by intro d; fin_cases d <;> rfl
  right_inv := by intro d; fin_cases d <;> rfl

private def cycleEdge (R X Y Z : ℕ) :
    Fin (4*(R*X*Y*Z)) ≃ Fin (4*(X*Y*Z*R)) :=
  (torusEdgeEquiv R X Y Z).symm.trans
    (((cycleVertex R X Y Z).prodCongr cycleAxis).trans (torusEdgeEquiv X Y Z R))

private def cycleFace (R X Y Z : ℕ) :
    TorusPlaq R X Y Z ≃ TorusPlaq X Y Z R :=
  (cycleVertex R X Y Z).prodCongr cyclePlane

private lemma cycleEdge_apply {R X Y Z : ℕ} (e : TorusEdge R X Y Z) :
    cycleEdge R X Y Z (torusEdgeEquiv R X Y Z e) =
      torusEdgeEquiv X Y Z R (cycleVertex R X Y Z e.1, cycleAxis e.2) := by
  simp [cycleEdge, Prod.map]

private lemma halfTr_cycle_flip_face (a b c d : SU2) :
    halfTr (a*b*c⁻¹*d⁻¹) = halfTr (d*c*b⁻¹*a⁻¹) := by
  calc
    _ = halfTr ((a*b*c⁻¹*d⁻¹)⁻¹) := (MathIR.YM.SU2PhysicalWilson.halfTr_inv _).symm
    _ = _ := by simp only [mul_inv_rev, inv_inv, mul_assoc]

private theorem cycle_face_trace {R X Y Z : ℕ} (hR : 2 ≤ R) (hX : 2 ≤ X)
    (hY : 2 ≤ Y) (hZ : 2 ≤ Z) (U : GaugeConfig (4*(X*Y*Z*R)))
    (p : TorusPlaq R X Y Z) :
    halfTr (SU2PhysicalWilson.plaqHolonomy (periodicTorus4D R X Y Z hR hX hY hZ)
      (U ∘ cycleEdge R X Y Z) (torusPlaqEquiv R X Y Z p)) =
    halfTr (SU2PhysicalWilson.plaqHolonomy (periodicTorus4D X Y Z R hX hY hZ hR)
      U (torusPlaqEquiv X Y Z R (cycleFace R X Y Z p))) := by
  unfold SU2PhysicalWilson.plaqHolonomy orientedLink periodicTorus4D
  simp only [Equiv.symm_apply_apply, torusPlaqSign, ↓reduceIte, Bool.false_eq_true,
    Function.comp_apply, cycleEdge_apply]
  rcases p with ⟨⟨r,x,y,z⟩,d⟩
  fin_cases d
  · exact halfTr_cycle_flip_face _ _ _ _
  · exact halfTr_cycle_flip_face _ _ _ _
  · exact halfTr_cycle_flip_face _ _ _ _
  · rfl
  · rfl
  · rfl

private theorem cycle_action {R X Y Z : ℕ} (hR : 2 ≤ R) (hX : 2 ≤ X)
    (hY : 2 ≤ Y) (hZ : 2 ≤ Z) (β : ℝ) (U : GaugeConfig (4*(X*Y*Z*R))) :
    wilsonAction β (periodicTorus4D R X Y Z hR hX hY hZ) (U ∘ cycleEdge R X Y Z) =
      wilsonAction β (periodicTorus4D X Y Z R hX hY hZ hR) U := by
  unfold wilsonAction
  congr 1
  let gto := fun p => halfTr (SU2PhysicalWilson.plaqHolonomy
    (periodicTorus4D X Y Z R hX hY hZ hR) U p)
  let gfrom := fun p => halfTr (SU2PhysicalWilson.plaqHolonomy
    (periodicTorus4D R X Y Z hR hX hY hZ) (U ∘ cycleEdge R X Y Z) p)
  change (∑ p, gfrom p) = ∑ p, gto p
  calc
    _ = ∑ p : TorusPlaq R X Y Z, gfrom (torusPlaqEquiv R X Y Z p) :=
      ((torusPlaqEquiv R X Y Z).sum_comp gfrom).symm
    _ = ∑ p : TorusPlaq R X Y Z, gto (torusPlaqEquiv X Y Z R (cycleFace R X Y Z p)) :=
      Finset.sum_congr rfl (fun p _ => cycle_face_trace hR hX hY hZ U p)
    _ = ∑ p : TorusPlaq X Y Z R, gto (torusPlaqEquiv X Y Z R p) :=
      (cycleFace R X Y Z).sum_comp (gto ∘ torusPlaqEquiv X Y Z R)
    _ = _ := (torusPlaqEquiv X Y Z R).sum_comp gto

private theorem measurePreserving_cycle {R X Y Z : ℕ} :
    MeasurePreserving (fun U => U ∘ cycleEdge R X Y Z)
      (prodHaarMeasure (4*(X*Y*Z*R)) canonicalHaarSU2)
      (prodHaarMeasure (4*(R*X*Y*Z)) canonicalHaarSU2) := by
  change MeasurePreserving (fun U => U ∘ cycleEdge R X Y Z) (Measure.pi fun _ => canonicalHaarSU2)
    (Measure.pi fun _ => canonicalHaarSU2)
  let E := (cycleEdge R X Y Z).symm
  have h := measurePreserving_piCongrLeft (fun _ : Fin (4*(R*X*Y*Z)) => canonicalHaarSU2) E
  convert h using 1
  funext U e
  obtain ⟨j,rfl⟩ := E.surjective e
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  exact congrArg U ((cycleEdge R X Y Z).apply_symm_apply j)

/-- Cycling the role of time simply reindexes the same normalized Wilson
links and plaquettes, including the faces whose orientation flips. -/
theorem boxWilsonZ_cycle {R X Y Z : ℕ} (hR : 2 ≤ R) (hX : 2 ≤ X)
    (hY : 2 ≤ Y) (hZ : 2 ≤ Z) (β : ℝ) :
    boxWilsonZ R X Y Z hR hX hY hZ β = boxWilsonZ X Y Z R hX hY hZ hR β := by
  have hmp := measurePreserving_cycle (R := R) (X := X) (Y := Y) (Z := Z)
  let B : GaugeConfig (4*(R*X*Y*Z)) → ℝ :=
    wilsonBoltzmann β (periodicTorus4D R X Y Z hR hX hY hZ)
  have hB : Continuous B := continuous_wilsonBoltzmann β _
  change (∫ U, B U ∂prodHaarMeasure (4*(R*X*Y*Z)) canonicalHaarSU2) =
    ∫ U : GaugeConfig (4*(X*Y*Z*R)),
      wilsonBoltzmann β (periodicTorus4D X Y Z R hX hY hZ hR) U
        ∂prodHaarMeasure (4*(X*Y*Z*R)) canonicalHaarSU2
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hB.measurable.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => by
    exact congrArg Real.exp (cycle_action hR hX hY hZ β U))


/-- The physical face cycle as a bijection of the periodic cylinder indices. -/
def boxFaceCycle (R X Y Z : ℕ) [NeZero R] [NeZero X] [NeZero Y] [NeZero Z] :
    PerPlaq (spatialTorusRect3D X Y Z) R ≃ PerPlaq (spatialTorusRect3D Y Z R) X :=
  ((boxFaceEquiv X Y Z R).symm.trans (cycleFace R X Y Z)).trans (boxFaceEquiv Y Z R X)

open SU2WilsonMeasureAndGauge in
/-- The finite partition on a chosen set of intrinsic cylinder faces. -/
def perRegionalWilsonZ (β : ℝ) (A : Finset (PerPlaq S R)) : ℝ := by
  classical
  exact SU2WilsonMeasureAndGauge.wilsonZ (prodHaar (PerLink S R) su2HaarOnSU2) β
    (A.image (perPlaqToPlaq S R))

open SU2WilsonMeasureAndGauge in
private theorem perRegionalWilsonZ_eq_boxIntegral
    (hR : 2 ≤ R) (hX : 2 ≤ X) (hY : 2 ≤ Y) (hZ : 2 ≤ Z)
    (hp0 : Function.Injective (spatialTorusRect3D X Y Z).p0) (β : ℝ) (A : Finset (PerPlaq S R)) :
    perRegionalWilsonZ β A =
      ∫ U, Real.exp (β * ∑ p ∈ A, SU2PhysicalWilson.halfTr
        (SU2PhysicalWilson.plaqHolonomy (periodicTorus4D R X Y Z hR hX hY hZ) U
          (torusPlaqEquiv R X Y Z ((boxFaceEquiv X Y Z R).symm p)))) ∂
          prodHaarMeasure (4*(R*X*Y*Z)) canonicalHaarSU2 := by
  classical
  let Λ := periodicTorus4D R X Y Z hR hX hY hZ
  let f (U : GaugeConfig (4*(R*X*Y*Z))) := Real.exp (β * ∑ p ∈ A, SU2PhysicalWilson.halfTr
    (SU2PhysicalWilson.plaqHolonomy Λ U (torusPlaqEquiv R X Y Z ((boxFaceEquiv X Y Z R).symm p))))
  have hf : Continuous f := by
    refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ => ?_))
    exact continuous_halfTr.comp (SU2PhysicalWilson.continuous_plaqHolonomy Λ _)
  let g := SU2WilsonMeasureAndGauge.wilsonWeight β (A.image (perPlaqToPlaq S R))
  have hg := SU2WilsonMeasureAndGauge.measurable_wilsonWeight β (A.image (perPlaqToPlaq S R))
  have hgMap := measurePreserving_full4DToPerLink S R
  have hfMap := measurePreserving_boxConfig X Y Z R
  change (∫ U, g U ∂prodHaar (PerLink S R) su2HaarOnSU2) = ∫ U, f U ∂_
  rw [← hgMap.map_eq, integral_map hgMap.measurable.aemeasurable hg.aestronglyMeasurable,
      ← hfMap.map_eq, integral_map hfMap.measurable.aemeasurable hf.measurable.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with U
  dsimp only [g, f, SU2WilsonMeasureAndGauge.wilsonWeight,
    SU2WilsonMeasureAndGauge.wilsonAction, Function.comp_apply]
  rw [Finset.sum_image (perPlaqToPlaq_injective S R hp0).injOn]
  congr 2
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [box_face_trace hR hX hY hZ U, Equiv.apply_symm_apply]
  cases p
  · exact halfTr_perPlaq_spatial S R U _ _
  · exact halfTr_perPlaq_temporal S R U _ _

/-- Rotation transports the partition for each plaquette subset under the
same normalized Haar measure and at the same bare coupling. -/
theorem perRegionalWilsonZ_cycle
    (hR : 2 ≤ R) (hX : 2 ≤ X) (hY : 2 ≤ Y) (hZ : 2 ≤ Z)
    (hp : Function.Injective (spatialTorusRect3D X Y Z).p0)
    (hp' : Function.Injective (spatialTorusRect3D Y Z R).p0)
    (β : ℝ) (A : Finset (PerPlaq S R)) :
    perRegionalWilsonZ β A =
      perRegionalWilsonZ β (A.map (boxFaceCycle R X Y Z).toEmbedding) := by
  classical
  rw [perRegionalWilsonZ_eq_boxIntegral hR hX hY hZ hp,
    perRegionalWilsonZ_eq_boxIntegral hX hY hZ hR hp']
  have hmp := measurePreserving_cycle (R := R) (X := X) (Y := Y) (Z := Z)
  have hf : Continuous (fun U : GaugeConfig (4*(R*X*Y*Z)) =>
      Real.exp (β * ∑ p ∈ A, halfTr
        (SU2PhysicalWilson.plaqHolonomy (periodicTorus4D R X Y Z hR hX hY hZ) U
          (torusPlaqEquiv R X Y Z ((boxFaceEquiv X Y Z R).symm p))))) := by
    refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ => ?_))
    exact continuous_halfTr.comp (SU2PhysicalWilson.continuous_plaqHolonomy
      (periodicTorus4D R X Y Z hR hX hY hZ) _)
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf.measurable.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with U
  rw [Finset.sum_map]
  congr 2
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [boxFaceCycle, Equiv.toEmbedding_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact cycle_face_trace hR hX hY hZ U _

end AllSideLengths

theorem spatialTorusRect3D_p0_injective (X Y Z : ℕ) [NeZero X] [NeZero Y] [NeZero Z] :
    Function.Injective (spatialTorusRect3D X Y Z).p0 := by
  intro a b h
  rcases a with ⟨a,d⟩
  rcases b with ⟨b,e⟩
  fin_cases d <;> fin_cases e <;> exact h

section Spectrum

open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.BridgeTwoMarkedThermalToVacuum (Zth)
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward

variable {X Y Z R : ℕ} [NeZero X] [NeZero Y] [NeZero Z] [NeZero R]

/-- The unmarked Wilson partition is the thermal trace of the actual
positive gauge-projected transfer on a rectangular slice. All lengths may vary. -/
theorem boxWilsonZ_eq_physicalTrace (hR : 2 ≤ R) (hX : 2 ≤ X) (hY : 2 ≤ Y)
    (hZ : 2 ≤ Z) {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorusRect3D X Y Z) β) :
    boxWilsonZ R X Y Z hR hX hY hZ β =
      Zth (physExcitationEnergy (spatialTorusRect3D X Y Z) hβ E) R * E.r0^R := by
  unfold boxWilsonZ
  rw [box_partition_eq hR hX hY hZ, full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral]
  exact (eq_div_iff (pow_ne_zero _ E.r0_pos.ne')).mp
    (physZth_eq_normalized_seamGauge (spatialTorusRect3D X Y Z) hβ E R hR).2.1 |>.symm

end Spectrum


variable {L R : ℕ} [NeZero L] [NeZero R]
local notation "S" => spatialTorus3D L
abbrev LinkConfig (L R : ℕ) [NeZero L] := BoxLinkConfig L L L R

def rectangularEdgeEquiv (L R : ℕ) [NeZero L] : TorusEdge R L L L ≃ PerLink (spatialTorus3D L) R := boxEdgeEquiv L L L R

def rectangularConfig (L R : ℕ) [NeZero L] (U : LinkConfig L R) :
    GaugeConfig (4*(R*L*L*L)) := boxConfig L L L R U

def rectangularFaceEquiv (L R : ℕ) [NeZero L] : TorusPlaq R L L L ≃ PerPlaq (spatialTorus3D L) R := boxFaceEquiv L L L R

def allLinksFaceTrace (U : LinkConfig L R) : PerPlaq S R → ℝ := boxFaceTrace U

theorem measurePreserving_rectangularConfig (L R : ℕ) [NeZero L] [NeZero R] :
    MeasurePreserving (rectangularConfig L R) (full4DPeriodicHaar (spatialTorus3D L) R)
      (prodHaarMeasure (4*(R*L*L*L)) canonicalHaarSU2) :=
  measurePreserving_boxConfig L L L R

theorem rectangular_face_trace (hR : 2 ≤ R) (hL : 2 ≤ L)
    (U : LinkConfig L R) (q : TorusPlaq R L L L) :
    halfTr (SU2PhysicalWilson.plaqHolonomy (periodicTorus4D R L L L hR hL hL hL)
      (rectangularConfig L R U) (torusPlaqEquiv R L L L q)) =
      allLinksFaceTrace U (rectangularFaceEquiv L R q) :=
  box_face_trace hR hL hL hL U q

theorem rectangular_wilsonAction (hR : 2 ≤ R) (hL : 2 ≤ L) (β : ℝ) (U : LinkConfig L R) :
    wilsonAction β (periodicTorus4D R L L L hR hL hL hL) (rectangularConfig L R U) =
      β * full4DPeriodicWilsonAction S R U.1 U.2 :=
  box_wilsonAction hR hL hL hL β U

theorem rectangular_partition_eq (hR : 2 ≤ R) (hL : 2 ≤ L) (β : ℝ) :
    wilsonZ β (periodicTorus4D R L L L hR hL hL hL)
      (prodHaarMeasure (4*(R*L*L*L)) canonicalHaarSU2) =
        full4DPeriodicWilsonPartition S β R :=
  box_partition_eq hR hL hL hL β

theorem rectangular_expect_eq (hR : 2 ≤ R) (hL : 2 ≤ L) (β : ℝ)
    {F : GaugeConfig (4*(R*L*L*L)) → ℝ} (hF : Measurable F) :
    wilsonExpect β (periodicTorus4D R L L L hR hL hL hL)
      (prodHaarMeasure (4*(R*L*L*L)) canonicalHaarSU2) F =
      (full4DPeriodicWilsonPartition S β R)⁻¹ *
        ∫ U, F (rectangularConfig L R U) *
          Real.exp (β * full4DPeriodicWilsonAction S R U.1 U.2) ∂full4DPeriodicHaar S R :=
  box_expect_eq hR hL hL hL β hF

open MathIR.YM.SU2WilsonFreeEnergy in
/-- A partial coupling shift keeps the full denominator and the shifted
defect partition in the numerator. -/
theorem wilsonExpect_le_shifted_partition {β s : ℝ} (hs : 0 ≤ s)
    (Λ : FiniteLattice) (μ : Measure (GaugeConfig Λ.E)) [IsProbabilityMeasure μ]
    (a : ℝ) {F : GaugeConfig Λ.E → ℝ} (hF : Measurable F)
    (hFn : ∀ U, 0 ≤ F U) (hF1 : ∀ U, F U ≤ 1)
    (hsupp : ∀ U, F U ≠ 0 → a ≤ wilsonDefect Λ U) :
    wilsonExpect β Λ μ F ≤ Real.exp (-s*a) * (smallFieldZ (β-s) Λ μ / smallFieldZ β Λ μ) := by
  let C := Real.exp (β * (Λ.P : ℝ)) * Real.exp (-s*a)
  have hFi : Integrable (fun U => F U * wilsonBoltzmann β Λ U) μ := by
    refine Integrable.of_bound (hF.mul (continuous_wilsonBoltzmann β Λ).measurable).aestronglyMeasurable
      (Real.exp (|β| * (Λ.P : ℝ))) (Filter.Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hFn U) (wilsonBoltzmann_pos β Λ U).le)]
    exact (mul_le_mul_of_nonneg_right (hF1 U) (wilsonBoltzmann_pos β Λ U).le).trans
      (by simpa using (wilsonBoltzmann_bounds β Λ U).2)
  have hi : (∫ U, F U * wilsonBoltzmann β Λ U ∂μ) ≤ C * smallFieldZ (β-s) Λ μ := by
    rw [smallFieldZ, ← integral_const_mul]
    refine integral_mono hFi ((integrable_exp_neg_defect (β-s) Λ μ).const_mul C) fun U => ?_
    by_cases hz : F U = 0
    · simp only [hz, zero_mul]
      positivity
    calc
      F U * wilsonBoltzmann β Λ U ≤ wilsonBoltzmann β Λ U := by
        simpa using mul_le_mul_of_nonneg_right (hF1 U) (wilsonBoltzmann_pos β Λ U).le
      _ ≤ C * Real.exp (-(β-s) * wilsonDefect Λ U) := by
        dsimp [C, wilsonBoltzmann]
        rw [wilsonAction_eq_sub_defect, ← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by
          have h := mul_le_mul_of_nonneg_left (hsupp U hz) hs
          linarith only [h])
  unfold wilsonExpect
  refine (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr (wilsonZ_pos β Λ μ).le)).trans_eq ?_
  dsimp only [C]
  have he : Real.exp (-β * (Λ.P : ℝ)) = (Real.exp (β * (Λ.P : ℝ)))⁻¹ := by
    rw [neg_mul, Real.exp_neg]
  rw [smallFieldZ_eq_exp_mul_wilsonZ β, he]
  field_simp [(wilsonZ_pos β Λ μ).ne', (Real.exp_pos (β * (Λ.P : ℝ))).ne']

open MathIR.YM.SU2WilsonFreeEnergy
open MathIR.YM.SU2PeriodicTorus4DReflectionPositivity
open MathIR.YM.SU2PhysicalChessboard

/-- The half-coupling bound on the disseminated event keeps the shifted
partition numerator. In particular the entropy cost is a ratio. -/
theorem disseminated_cube_le_half_partition {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    {β ε : ℝ} (hβ : 0 ≤ β) :
    let Λ := dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃
    let μ := prodHaarMeasure Λ.E canonicalHaarSU2
    physicalCubeExpect hk₀ hk₁ hk₂ hk₃ β ε (fun _ => true) ≤
      Real.exp (-(β/2) * ((ε/4) * (torus4DVol k₀ k₁ k₂ k₃ : ℝ))) *
        (smallFieldZ (β/2) Λ μ / smallFieldZ β Λ μ) := by
  intro Λ μ
  let F (U : GaugeConfig Λ.E) :=
    ∏ x : Torus4D k₀ k₁ k₂ k₃, cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x U
  have hF : Measurable F :=
    Finset.measurable_prod _ fun x _ => measurable_cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x
  have hn (U : GaugeConfig Λ.E) : 0 ≤ F U :=
    Finset.prod_nonneg fun x _ => cubeAnyDefectInd_nonneg hk₀ hk₁ hk₂ hk₃ ε x U
  have h1 (U : GaugeConfig Λ.E) : F U ≤ 1 :=
    Finset.prod_le_one (fun x _ => cubeAnyDefectInd_nonneg hk₀ hk₁ hk₂ hk₃ ε x U)
      (fun x _ => cubeAnyDefectInd_le_one hk₀ hk₁ hk₂ hk₃ ε x U)
  have hs (U : GaugeConfig Λ.E) (hU : F U ≠ 0) :
      (ε/4) * (torus4DVol k₀ k₁ k₂ k₃ : ℝ) ≤ wilsonDefect Λ U := by
    let d (p : Fin Λ.P) := 1 - halfTr (SU2PhysicalWilson.plaqHolonomy Λ U p)
    have hd (p : Fin Λ.P) : 0 ≤ d p := sub_nonneg.mpr (halfTr_mem_Icc _).2
    have hinc : ∑ x : Torus4D k₀ k₁ k₂ k₃, ∑ p ∈ cubePlaqs x, d p ≤
        4 * wilsonDefect Λ U := sum_cubePlaqs_le_four_mul d hd
    have hV : ε * (torus4DVol k₀ k₁ k₂ k₃ : ℝ) ≤
        ∑ x : Torus4D k₀ k₁ k₂ k₃, ∑ p ∈ cubePlaqs x, d p := by
      calc
        _ = ∑ _x : Torus4D k₀ k₁ k₂ k₃, ε := by
          rw [Finset.sum_const, Finset.card_univ, card_torus4D, nsmul_eq_mul, mul_comm]
        _ ≤ _ := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hx : U ∈ cubeAnyDefectEvent hk₀ hk₁ hk₂ hk₃ ε x := by
            by_contra ha
            apply hU
            exact Finset.prod_eq_zero (Finset.mem_univ x) (by
              rw [cubeAnyDefectInd_eq_indicator]
              exact Set.indicator_of_notMem ha _)
          rcases hx with ⟨p, hp, hε⟩
          exact hε.trans (Finset.single_le_sum (fun q _ => hd q) hp)
    linarith
  have h := wilsonExpect_le_shifted_partition (β := β) (s := β/2) (by positivity) Λ μ
    ((ε/4) * (torus4DVol k₀ k₁ k₂ k₃ : ℝ)) hF hn h1 hs
  rw [show β-β/2 = β/2 by ring] at h
  unfold physicalCubeExpect
  simp only [if_true]
  exact h


/-- Joint large-field estimate at distinct nominated dyadic cubes, with the
half-coupling entropy cost paid once per cube. -/
theorem dyadic_joint_cube_tail_of_half_partition {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    {β ε c : ℝ} (hβ : 0 ≤ β) (J : Finset (Torus4D k₀ k₁ k₂ k₃)) :
    let Λ := dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃
    let μ := prodHaarMeasure Λ.E canonicalHaarSU2
    smallFieldZ (β/2) Λ μ / smallFieldZ β Λ μ ≤
      Real.exp (c * (torus4DVol k₀ k₁ k₂ k₃ : ℝ)) →
    (wilsonMeasure β Λ μ).real (⋂ x ∈ J, cubeAnyDefectEvent hk₀ hk₁ hk₂ hk₃ ε x) ≤
      Real.exp ((c-β*ε/8)*(J.card : ℝ)) := by
  intro Λ μ hcost
  let V := torus4DVol k₀ k₁ k₂ k₃
  let μW := wilsonMeasure β Λ μ
  let A := physicalCubeExpect hk₀ hk₁ hk₂ hk₃ β ε
  let E := fun x => cubeAnyDefectEvent hk₀ hk₁ hk₂ hk₃ ε x
  have hnone : A (fun _ => false) = 1 := by
    change wilsonExpect β Λ μ _ = 1
    rw [← integral_wilsonMeasure_eq_wilsonExpect]
    simp [integral_const, probReal_univ]
  have hs : MeasurableSet (⋂ x ∈ J, E x) :=
    MeasurableSet.biInter J.finite_toSet.countable fun x _ =>
      measurableSet_cubeAnyDefectEvent hk₀ hk₁ hk₂ hk₃ ε x
  let z := μW.real (⋂ x ∈ J, E x)
  have hz : A (subsetAssign4D false true J) = z := by
    change wilsonExpect β Λ μ _ = _
    rw [← integral_wilsonMeasure_eq_wilsonExpect]
    refine Eq.trans ?_ (integral_indicator_one (μ := μW) hs)
    apply integral_congr_ae
    filter_upwards with U
    change GaugeConfig (4*dyadicVol k₀ k₁ k₂ k₃) at U
    classical
    by_cases hU : U ∈ ⋂ x ∈ J, E x
    · refine (Finset.prod_eq_one fun x _ => ?_).trans
        (Set.indicator_of_mem hU (fun _ => (1 : ℝ))).symm
      by_cases hx : x ∈ J
      · have hUx := Set.mem_iInter₂.mp hU x hx
        dsimp [E] at hUx
        simp [subsetAssign4D, hx, cubeAnyDefectInd_eq_indicator, hUx]
      · simp [subsetAssign4D, hx]
    · refine Eq.trans ?_ (Set.indicator_of_notMem hU (fun _ => (1 : ℝ))).symm
      have hnot := hU
      simp only [Set.mem_iInter] at hnot
      push Not at hnot
      obtain ⟨x, hx, hxU⟩ := hnot
      refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
      dsimp [E] at hxU
      simp [subsetAssign4D, hx, cubeAnyDefectInd_eq_indicator, hxU]
  have hcb := chessboard_subset_4d A
    (physicalCubeExpect_is4DReflectionPositive hk₀ hk₁ hk₂ hk₃ β ε) false true hnone J
  rw [hz, abs_of_nonneg (show 0 ≤ z from ENNReal.toReal_nonneg)] at hcb
  have hfull := (disseminated_cube_le_half_partition hk₀ hk₁ hk₂ hk₃ (ε := ε) hβ).trans
    (mul_le_mul_of_nonneg_left hcost (Real.exp_pos _).le)
  have hA : A (fun _ => true) ≤ Real.exp ((c-β*ε/8)*(V : ℝ)) := hfull.trans_eq (by
    rw [← Real.exp_add]
    congr 1
    ring)
  have hA0 : 0 ≤ A (fun _ => true) := by
    change 0 ≤ wilsonExpect β Λ μ _
    rw [← integral_wilsonMeasure_eq_wilsonExpect]
    exact integral_nonneg fun U => Finset.prod_nonneg fun x _ =>
      cubeAnyDefectInd_nonneg hk₀ hk₁ hk₂ hk₃ ε x U
  apply le_of_pow_le_pow_left₀ (torus4DVol_pos k₀ k₁ k₂ k₃).ne' (Real.exp_pos _).le
  refine hcb.trans ((pow_le_pow_left₀ hA0 hA J.card).trans_eq ?_)
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 1
  ring

/-- A per-site half-coupling entropy bound yields a one-plaquette tail
by physical four-axis chessboard, on the same dyadic periodic lattice. -/
theorem dyadic_plaquette_tail_of_half_partition {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    {β ε c : ℝ} (hβ : 0 ≤ β) :
    let Λ := dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃
    let μ := prodHaarMeasure Λ.E canonicalHaarSU2
    smallFieldZ (β/2) Λ μ / smallFieldZ β Λ μ ≤
      Real.exp (c * (torus4DVol k₀ k₁ k₂ k₃ : ℝ)) →
    ∀ p : Fin Λ.P,
      (wilsonMeasure β Λ μ {U | ε ≤ 1 - halfTr (SU2PhysicalWilson.plaqHolonomy Λ U p)}).toReal ≤
        Real.exp (c - β*ε/8) := by
  intro Λ μ hcost p
  let V := torus4DVol k₀ k₁ k₂ k₃
  let μW := wilsonMeasure β Λ μ
  let q := (torusPlaqEquiv (2^k₀) (2^k₁) (2^k₂) (2^k₃)).symm p
  have hp : p ∈ cubePlaqs q.1 := by
    have h := base_plaq_mem_cubePlaqs q.1 q.2
    rwa [show (q.1, q.2) = q from rfl, Equiv.apply_symm_apply] at h
  let A := physicalCubeExpect hk₀ hk₁ hk₂ hk₃ β ε
  have hnone : A (fun _ => false) = 1 := by
    change wilsonExpect β Λ μ _ = 1
    rw [← integral_wilsonMeasure_eq_wilsonExpect]
    simp [integral_const, probReal_univ]
  let z := (μW (cubeAnyDefectEvent hk₀ hk₁ hk₂ hk₃ ε q.1)).toReal
  have hz : A (subsetAssign4D false true {q.1}) = z := by
    change wilsonExpect β Λ μ _ = _
    rw [← integral_wilsonMeasure_eq_wilsonExpect]
    calc
      _ = ∫ U, cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε q.1 U ∂μW := by
        apply integral_congr_ae
        filter_upwards with U
        classical
        simp [subsetAssign4D, Finset.prod_ite_eq', eq_comm]
      _ = z := by
        simp_rw [cubeAnyDefectInd_eq_indicator]
        exact (integral_indicator_one (measurableSet_cubeAnyDefectEvent hk₀ hk₁ hk₂ hk₃ ε q.1)).trans rfl
  have hcb := chessboard_subset_4d A
    (physicalCubeExpect_is4DReflectionPositive hk₀ hk₁ hk₂ hk₃ β ε) false true hnone {q.1}
  rw [hz, abs_of_nonneg ENNReal.toReal_nonneg, Finset.card_singleton, pow_one] at hcb
  have hfull := (disseminated_cube_le_half_partition hk₀ hk₁ hk₂ hk₃ (ε := ε) hβ).trans
    (mul_le_mul_of_nonneg_left hcost (Real.exp_pos _).le)
  have hr : z ≤ Real.exp (c-β*ε/8) := by
    apply le_of_pow_le_pow_left₀ (torus4DVol_pos k₀ k₁ k₂ k₃).ne' (Real.exp_pos _).le
    refine hcb.trans (hfull.trans_eq ?_)
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    ring
  have hsub : {U | ε ≤ 1 - halfTr (SU2PhysicalWilson.plaqHolonomy Λ U p)} ⊆
      cubeAnyDefectEvent hk₀ hk₁ hk₂ hk₃ ε q.1 :=
    fun _ hU => ⟨p, hp, hU⟩
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans hr

open MathIR.YM.SU2UnitaryTraceChessboardEscape
open MathIR.YM.SU2WilsonKineticEntropy
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap

/-- The maximal-action subtractions in the rectangular reflection model
and the projected all-links cylinder coincide exactly. -/
theorem rectangular_smallFieldZ_eq (hR : 2 ≤ R) (hL : 2 ≤ L) (β : ℝ) :
    smallFieldZ β (periodicTorus4D R L L L hR hL hL hL)
      (prodHaarMeasure (4*(R*L*L*L)) canonicalHaarSU2) = defectPartition S β R := by
  rw [smallFieldZ_eq_exp_mul_wilsonZ, rectangular_partition_eq hR hL]
  unfold defectPartition kernelCMax
  rw [← Real.exp_neg, ← Real.exp_nat_mul, spatialTorus3D_edge_card,
    spatialTorus3D_plaq_card]
  congr 2
  change -β * ((6*(R*L*L*L) : ℕ) : ℝ) =
    (R:ℝ) * -(β * (((3*L^3 : ℕ) : ℝ) + ((3*L^3 : ℕ) : ℝ)))
  push_cast
  ring

/-- The explicit per-site entropy cost of shifting the whole finite
projected cylinder from coupling β to β/2. The last term is the seam cost. -/
def projectedHalfCouplingCost (β : ℝ) (R : ℕ) : ℝ :=
  48 + 3*(1-2/(R:ℝ))*(Real.log (8/Real.pi) + (3/2)*Real.log 2) +
    (3+1/(R:ℝ))*Real.log 16 + (21/2)/(R:ℝ)*Real.log β

theorem rectangular_half_partition_ratio_le (hR : 2 ≤ R) (hL : 2 ≤ L)
    {β : ℝ} (hβ : 1 ≤ β) :
    let Λ := periodicTorus4D R L L L hR hL hL hL
    let μ := prodHaarMeasure Λ.E canonicalHaarSU2
    smallFieldZ (β/2) Λ μ / smallFieldZ β Λ μ ≤
      Real.exp (projectedHalfCouplingCost β R * ((R:ℝ)*(L:ℝ)^3)) := by
  intro Λ μ
  have hb := smallFieldZ_pos (β/2) Λ μ
  have hb' := smallFieldZ_pos β Λ μ
  have h := log_defectPartition_half_sub_le S hβ (canonicalPrincipalEigenpair S (β/2)) R hR
  dsimp only at h
  have hv : Fintype.card (spatialTorus3D L).Site = L ^ 3 := by
    change Fintype.card (Fin L × Fin L × Fin L) = _
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  rw [spatialTorus3D_edge_card, spatialTorus3D_plaq_card, hv,
    ← rectangular_smallFieldZ_eq hR hL β, ← rectangular_smallFieldZ_eq hR hL (β/2)] at h
  push_cast at h
  change Real.log (smallFieldZ (β/2) Λ μ) - Real.log (smallFieldZ β Λ μ) ≤ _ at h
  rw [← Real.log_div hb.ne' hb'.ne'] at h
  rw [← Real.exp_log (div_pos hb hb'), Real.exp_le_exp]
  refine h.trans_eq ?_
  have hr : (R:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne R
  unfold projectedHalfCouplingCost
  field_simp [hr]
  ring


/-- The finite joint plaquette tail on the projected all-links law. Each nominated
plaquette has a distinct base cube, so the entropy cost scales with the tag count. -/
theorem projected_dyadic_joint_plaquette_tail {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {β : ℝ} (hβ : 1 ≤ β) (ε : ℝ) :
    let L : ℕ := 2^m
    let R : ℕ := 2^n
    letI : NeZero L := ⟨pow_ne_zero _ (by decide)⟩
    letI : NeZero R := ⟨pow_ne_zero _ (by decide)⟩
    ∀ Q : Finset (PerPlaq (spatialTorus3D L) R),
      Set.InjOn (fun p => ((rectangularFaceEquiv L R).symm p).1) (↑Q) →
      (full4DPeriodicWilsonPartition (spatialTorus3D L) β R)⁻¹ *
        (∫ U : LinkConfig L R,
          (⋂ p ∈ Q, {U | ε ≤ 1 - allLinksFaceTrace U p}).indicator
            (fun _ => (1 : ℝ)) U *
          Real.exp (β * full4DPeriodicWilsonAction (spatialTorus3D L) R U.1 U.2)
            ∂full4DPeriodicHaar (spatialTorus3D L) R) ≤
        Real.exp ((projectedHalfCouplingCost β R - β*ε/8)*(Q.card : ℝ)) := by
  intro L R Q hQ
  letI : NeZero L := ⟨pow_ne_zero _ (by decide)⟩
  letI : NeZero R := ⟨pow_ne_zero _ (by decide)⟩
  let hR : 2 ≤ R := two_le_two_pow hn
  let hL : 2 ≤ L := two_le_two_pow hm
  let Λ := dyadicTorus4D n m m m hn hm hm hm
  let μ := prodHaarMeasure Λ.E canonicalHaarSU2
  let base (p : PerPlaq (spatialTorus3D L) R) := ((rectangularFaceEquiv L R).symm p).1
  let J := Q.image base
  let face (p : PerPlaq (spatialTorus3D L) R) :=
    torusPlaqEquiv R L L L ((rectangularFaceEquiv L R).symm p)
  let C (p : PerPlaq (spatialTorus3D L) R) : Set (GaugeConfig Λ.E) :=
    {U | ε ≤ 1 - halfTr (SU2PhysicalWilson.plaqHolonomy Λ U (face p))}
  let A := ⋂ p ∈ Q, C p
  have hA : MeasurableSet A := by
    exact MeasurableSet.biInter Q.finite_toSet.countable fun p _ =>
      (isClosed_Ici.preimage
        (continuous_const.sub (continuous_halfTr.comp (SU2PhysicalWilson.continuous_plaqHolonomy Λ (face p))))).measurableSet
  have hcost := rectangular_half_partition_ratio_le hR hL hβ
  have hcost' : smallFieldZ (β/2) Λ μ / smallFieldZ β Λ μ ≤
      Real.exp (projectedHalfCouplingCost β R * (torus4DVol n m m m : ℝ)) := by
    exact hcost.trans_eq (by
      change Real.exp (projectedHalfCouplingCost β R * ((R:ℝ)*(L:ℝ)^3)) =
        Real.exp (projectedHalfCouplingCost β R * ((R*L*L*L : ℕ) : ℝ))
      push_cast
      ring_nf)
  have hb := dyadic_joint_cube_tail_of_half_partition hn hm hm hm (ε := ε)
    (zero_le_one.trans hβ) J hcost'
  have hc : J.card = Q.card := Finset.card_image_of_injOn hQ
  have hsubset : A ⊆ ⋂ x ∈ J, cubeAnyDefectEvent hn hm hm hm ε x := by
    intro U hU
    refine Set.mem_iInter₂.mpr fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨face p, base_plaq_mem_cubePlaqs _ _,
      Set.mem_iInter₂.mp hU p hp⟩
  have hbound : (wilsonMeasure β Λ μ).real A ≤
      Real.exp ((projectedHalfCouplingCost β R - β*ε/8)*(Q.card : ℝ)) := by
    rw [← hc]
    exact (measureReal_mono hsubset (measure_ne_top _ _)).trans hb
  let F := A.indicator (fun _ => (1 : ℝ))
  have hF : Measurable F := measurable_const.indicator hA
  have hFin : wilsonExpect β Λ μ F = (wilsonMeasure β Λ μ).real A := by
    rw [← integral_wilsonMeasure_eq_wilsonExpect]
    exact integral_indicator_one hA
  have htransport := rectangular_expect_eq hR hL β hF
  change wilsonExpect β Λ μ F = _ at htransport
  rw [← hFin, htransport] at hbound
  refine le_of_eq_of_le ?_ hbound
  congr 1
  apply integral_congr_ae
  filter_upwards with U
  congr 1
  have hmem : U ∈ (⋂ p ∈ Q, {U | ε ≤ 1-allLinksFaceTrace U p}) ↔
      rectangularConfig L R U ∈ A := by
    have htrace (p : PerPlaq (spatialTorus3D L) R) :
        halfTr (SU2PhysicalWilson.plaqHolonomy Λ (rectangularConfig L R U) (face p)) =
          allLinksFaceTrace U p := by
      simpa only [face, Equiv.apply_symm_apply] using
        rectangular_face_trace hR hL U ((rectangularFaceEquiv L R).symm p)
    constructor
    · intro h
      refine Set.mem_iInter₂.mpr fun p hp => ?_
      have hi := Set.mem_iInter₂.mp h p hp
      change ε ≤ 1-halfTr (SU2PhysicalWilson.plaqHolonomy Λ (rectangularConfig L R U) (face p))
      rwa [htrace]
    · intro h
      refine Set.mem_iInter₂.mpr fun p hp => ?_
      have hi := Set.mem_iInter₂.mp h p hp
      change ε ≤ 1-halfTr (SU2PhysicalWilson.plaqHolonomy Λ (rectangularConfig L R U) (face p)) at hi
      rwa [htrace] at hi
  by_cases hU : U ∈ (⋂ p ∈ Q, {U | ε ≤ 1-allLinksFaceTrace U p})
  · exact (Set.indicator_of_mem hU _).trans
      (show F _ = 1 from Set.indicator_of_mem (hmem.mp hU) _).symm
  · exact (Set.indicator_of_notMem hU _).trans
      (show F _ = 0 from Set.indicator_of_notMem (hU ∘ hmem.mpr) _).symm

/-- One plaquette on the same finite projected all-links cylinder has
exponential decay at a beta-scaled threshold. This uses the product-Haar
reflection positivity of the dyadic geometry, including the temporal seam. -/
theorem projected_dyadic_plaquette_tail {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {β : ℝ} (hβ : 1 ≤ β) (ε : ℝ) :
    let L : ℕ := 2^m
    let R : ℕ := 2^n
    letI : NeZero L := ⟨pow_ne_zero _ (by decide)⟩
    letI : NeZero R := ⟨pow_ne_zero _ (by decide)⟩
    ∀ p : PerPlaq (spatialTorus3D L) R,
      (full4DPeriodicWilsonPartition (spatialTorus3D L) β R)⁻¹ *
        (∫ U : LinkConfig L R,
          ({U | ε ≤ 1 - allLinksFaceTrace U p} : Set (LinkConfig L R)).indicator
            (fun _ => (1 : ℝ)) U *
          Real.exp (β * full4DPeriodicWilsonAction (spatialTorus3D L) R U.1 U.2)
            ∂full4DPeriodicHaar (spatialTorus3D L) R) ≤
        Real.exp (projectedHalfCouplingCost β R - β*ε/8) := by
  intro L R p
  letI : NeZero L := ⟨pow_ne_zero _ (by decide)⟩
  letI : NeZero R := ⟨pow_ne_zero _ (by decide)⟩
  let hR : 2 ≤ R := two_le_two_pow hn
  let hL : 2 ≤ L := two_le_two_pow hm
  let Λ := dyadicTorus4D n m m m hn hm hm hm
  let μ := prodHaarMeasure Λ.E canonicalHaarSU2
  let q := (rectangularFaceEquiv L R).symm p
  let j := torusPlaqEquiv R L L L q
  have hcost := rectangular_half_partition_ratio_le hR hL hβ
  have hcost' : smallFieldZ (β/2) Λ μ / smallFieldZ β Λ μ ≤
      Real.exp (projectedHalfCouplingCost β R * (torus4DVol n m m m : ℝ)) := by
    exact hcost.trans_eq (by
      change Real.exp (projectedHalfCouplingCost β R * ((R:ℝ)*(L:ℝ)^3)) =
        Real.exp (projectedHalfCouplingCost β R * ((R*L*L*L : ℕ) : ℝ))
      push_cast
      ring_nf)
  have hb := dyadic_plaquette_tail_of_half_partition hn hm hm hm
    (ε := ε) (zero_le_one.trans hβ) hcost' j
  let A : Set (GaugeConfig (4*(R*L*L*L))) :=
    {U | ε ≤ 1 - halfTr (SU2PhysicalWilson.plaqHolonomy Λ U j)}
  have hA : MeasurableSet A :=
    (isClosed_Ici.preimage
      (continuous_const.sub (continuous_halfTr.comp (SU2PhysicalWilson.continuous_plaqHolonomy Λ j)))).measurableSet
  let F := A.indicator (fun _ => (1:ℝ))
  have hF : Measurable F := measurable_const.indicator hA
  have hFin : wilsonExpect β Λ μ F = (wilsonMeasure β Λ μ A).toReal := by
    rw [← integral_wilsonMeasure_eq_wilsonExpect]
    exact (integral_indicator_one hA).trans rfl
  have htransport := rectangular_expect_eq hR hL β hF
  change wilsonExpect β Λ μ F = _ at htransport
  change (wilsonMeasure β Λ μ A).toReal ≤ _ at hb
  rw [← hFin, htransport] at hb
  refine le_of_eq_of_le ?_ hb
  congr 1
  apply integral_congr_ae
  filter_upwards with U
  congr 1
  have htrace := rectangular_face_trace hR hL U q
  rw [Equiv.apply_symm_apply] at htrace
  change halfTr (SU2PhysicalWilson.plaqHolonomy Λ (rectangularConfig L R U) j) = _ at htrace
  simp only [F, A, Set.indicator_apply, Set.mem_setOf_eq, htrace]

/-- The finite projected cost is uniform once the period exceeds the
logarithmic seam scale. This condition concerns the time direction alone. -/
theorem projectedHalfCouplingCost_le_constant (R : ℕ) (hR : 2 ≤ R)
    {β : ℝ} (hseam : (21/2 : ℝ)*Real.log β ≤ (R:ℝ)) :
    projectedHalfCouplingCost β R ≤
      49 + 3*|Real.log (8/Real.pi) + (3/2)*Real.log 2| + 4*Real.log 16 := by
  have hR₂ : (2:ℝ) ≤ R := by exact_mod_cast hR
  have hpos : 0 < (R:ℝ) := by linarith
  have h₁ : 0 ≤ 1 - 2/(R:ℝ) :=
    sub_nonneg.mpr ((div_le_one hpos).2 hR₂)
  have h₂ : 1 - 2/(R:ℝ) ≤ 1 := sub_le_self _ (by positivity)
  have h₃ : 1/(R:ℝ) ≤ 1 := (div_le_one hpos).2 (by linarith)
  have h₄ : (21/2)/(R:ℝ)*Real.log β ≤ 1 := by
    rw [div_mul_eq_mul_div]
    exact (div_le_one hpos).2 hseam
  let a := Real.log (8/Real.pi) + (3/2)*Real.log 2
  have ha : (1 - 2/(R:ℝ))*a ≤ |a| :=
    (mul_le_mul_of_nonneg_left (le_abs_self a) h₁).trans
      (by simpa using mul_le_mul_of_nonneg_right h₂ (abs_nonneg a))
  have hlog : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have hb : (3+1/(R:ℝ))*Real.log 16 ≤ 4*Real.log 16 :=
    mul_le_mul_of_nonneg_right (by linarith) hlog
  unfold projectedHalfCouplingCost
  change 48 + 3*(1-2/(R:ℝ))*a + (3+1/(R:ℝ))*Real.log 16 +
      (21/2)/(R:ℝ)*Real.log β ≤ _
  linarith

end

namespace Retained

/-- The literal one-link integral relative to the Wilson action with that
link set to the group identity. -/
noncomputable def oneLinkNormalizer (Λ : FiniteLattice) (β : ℝ) (e : Fin Λ.E) (U : GaugeConfig Λ.E) : ℝ :=
  ∫ u, Real.exp (wilsonAction β Λ (Function.update U e u) -
      wilsonAction β Λ (Function.update U e 1)) ∂canonicalHaarSU2

private theorem plaqHalfTr_eq_of_edge_agreement (Λ : FiniteLattice) (p : Fin Λ.P)
    {U V : GaugeConfig Λ.E} (h : ∀ j, U (Λ.plaqEdges p j) = V (Λ.plaqEdges p j)) :
    halfTr (plaqHolonomy Λ U p) = halfTr (plaqHolonomy Λ V p) := by
  simp only [SU2PhysicalWilson.plaqHolonomy, orientedLink, h]

/-- A bare one-link normalizer reads only the other links in plaquettes
incident to the integrated link. This holds on the actual finite lattice
with its periodic seams, independent of the volume and bare coupling. -/
theorem oneLinkNormalizer_eq_of_incident_agreement (Λ : FiniteLattice) (β : ℝ)
    (e : Fin Λ.E) (U V : GaugeConfig Λ.E)
    (h : ∀ (p : Fin Λ.P), (∃ i, Λ.plaqEdges p i = e) → ∀ j,
      Λ.plaqEdges p j ≠ e → U (Λ.plaqEdges p j) = V (Λ.plaqEdges p j)) :
    oneLinkNormalizer Λ β e U = oneLinkNormalizer Λ β e V := by
  unfold oneLinkNormalizer
  apply integral_congr_ae (ae_of_all _ fun u => ?_)
  congr 1
  simp only [wilsonAction, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : ∃ i, Λ.plaqEdges p i = e
  · have heq (v : SU2) : halfTr (plaqHolonomy Λ (Function.update U e v) p) =
        halfTr (plaqHolonomy Λ (Function.update V e v) p) := by
      apply plaqHalfTr_eq_of_edge_agreement
      intro j
      by_cases hj : Λ.plaqEdges p j = e
      · rw [hj, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj, h p hp j hj]
    rw [heq, heq]
  · have heq (W : GaugeConfig Λ.E) (v : SU2) :
        halfTr (plaqHolonomy Λ (Function.update W e v) p) = halfTr (plaqHolonomy Λ W p) := by
      apply plaqHalfTr_eq_of_edge_agreement
      exact fun j => Function.update_of_ne (fun hj => hp ⟨j,hj⟩) ..
    rw [heq, heq, heq, heq, sub_self, sub_self]

#print axioms oneLinkNormalizer_eq_of_incident_agreement

section Rectangle
variable {L R : ℕ} [NeZero L] [NeZero R]
local notation "M" => (4*(R*L*L*L))
local notation "G" => GaugeConfig M

/-- Unnormalized effective Wilson weight after deleting a specified subset of
actual links of the native rectangular cylinder. -/
noncomputable def retainedWeight (hR : 2 ≤ R) (hL : 2 ≤ L) (β : ℝ)
    (D : Fin M → Prop) [DecidablePred D] (w : {e : Fin M // ¬ D e} → SU2) : ℝ :=
  ∫ a : {e : Fin M // D e} → SU2,
    wilsonBoltzmann β (periodicTorus4D R L L L hR hL hL hL)
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin M => SU2) D).symm (a,w))
    ∂Measure.pi (fun _ => canonicalHaarSU2)

/-- Exact normalizer, including the seam and the absolute Haar prefactor,
on the native rectangular Wilson law after arbitrary exact deletion. -/
theorem retained_partition_eq (hR : 2 ≤ R) (hL : 2 ≤ L) (β : ℝ)
    (D : Fin M → Prop) [DecidablePred D] :
    (∫ w, retainedWeight hR hL β D w ∂Measure.pi (fun _ => canonicalHaarSU2)) =
      full4DPeriodicWilsonPartition (spatialTorus3D L) β R := by
  let Λ := periodicTorus4D R L L L hR hL hL hL
  let B : G → ℝ := wilsonBoltzmann β Λ
  let μ := prodHaarMeasure M canonicalHaarSU2
  let μA := Measure.pi (fun _ : {e : Fin M // D e} => canonicalHaarSU2)
  let μW := Measure.pi (fun _ : {e : Fin M // ¬ D e} => canonicalHaarSU2)
  let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin M => SU2) D
  have hm : MeasurePreserving E μ (μA.prod μW) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Fin M => canonicalHaarSU2) D
  have hB : Continuous B := continuous_wilsonBoltzmann β Λ
  have hI : Integrable B μ := hB.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hP : Integrable (B ∘ E.symm) (μA.prod μW) :=
    hm.symm.integrable_comp_emb E.symm.measurableEmbedding |>.2 hI
  rw [← rectangular_partition_eq hR hL β]
  change (∫ w, ∫ a, B (E.symm (a,w)) ∂μA ∂μW) = ∫ U, B U ∂μ
  exact (integral_prod_symm (B ∘ E.symm) hP).symm.trans (hm.symm.integral_comp' B)

/-- A deleted set is independent when each plaquette meets at most one
distinct deleted link. -/
def PlaquetteIndependent (Λ : FiniteLattice) (D : Fin Λ.E → Prop) : Prop :=
  ∀ (p : Fin Λ.P) (i j : Fin 4), D (Λ.plaqEdges p i) → D (Λ.plaqEdges p j) →
    Λ.plaqEdges p i = Λ.plaqEdges p j

omit [NeZero L] [NeZero R] in
/-- If no plaquette touches two distinct deleted links, the actual
rectangular Wilson Boltzmann action splits into independent one-link
increments on each fixed retained exterior. -/
theorem rectangular_action_split_independent (hR : 2 ≤ R) (hL : 2 ≤ L) (β : ℝ)
    (D : Fin M → Prop) [DecidablePred D]
    (hD : PlaquetteIndependent (periodicTorus4D R L L L hR hL hL hL) D)
    (w : {e : Fin M // ¬ D e} → SU2) (a : Subtype D → SU2) :
    let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin M => SU2) D
    let Λ := periodicTorus4D R L L L hR hL hL hL
    let z : Subtype D → SU2 := fun _ => 1
    wilsonAction β Λ (E.symm (a,w)) = wilsonAction β Λ (E.symm (z,w)) +
      ∑ e : Subtype D, (wilsonAction β Λ (E.symm (Function.update z e (a e),w)) -
        wilsonAction β Λ (E.symm (z,w))) := by
  classical
  let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin M => SU2) D
  let Λ := periodicTorus4D R L L L hR hL hL hL
  let z : Subtype D → SU2 := fun _ => 1
  let g (p : Fin Λ.P) (b : Subtype D → SU2) :=
    halfTr (plaqHolonomy Λ (E.symm (b,w)) p)
  have hread (p : Fin Λ.P) (b c : Subtype D → SU2)
      (hr : ∀ j : Fin 4, ∀ hd : D (Λ.plaqEdges p j),
        b ⟨Λ.plaqEdges p j,hd⟩ = c ⟨Λ.plaqEdges p j,hd⟩) :
      g p b = g p c := by
    have he (j : Fin 4) :
        E.symm (b,w) (Λ.plaqEdges p j) = E.symm (c,w) (Λ.plaqEdges p j) := by
      by_cases hd : D (Λ.plaqEdges p j)
      · simpa [E, MeasurableEquiv.piEquivPiSubtypeProd,
          Equiv.piEquivPiSubtypeProd_symm_apply, hd] using hr j hd
      · simp [E, MeasurableEquiv.piEquivPiSubtypeProd,
          Equiv.piEquivPiSubtypeProd_symm_apply, hd]
    exact plaqHalfTr_eq_of_edge_agreement Λ p he
  have hsum (p : Fin Λ.P) :
      g p a - g p z =
        ∑ e : Subtype D, (g p (Function.update z e (a e)) - g p z) := by
    by_cases h : ∃ j : Fin 4, D (Λ.plaqEdges p j)
    · obtain ⟨j,hj⟩ := h
      let e : Subtype D := ⟨Λ.plaqEdges p j,hj⟩
      have he (i : Fin 4) (hi : D (Λ.plaqEdges p i)) :
          (⟨Λ.plaqEdges p i,hi⟩ : Subtype D) = e :=
        Subtype.ext (hD p i j hi hj)
      have ha : g p a = g p (Function.update z e (a e)) := by
        apply hread
        intro i hi
        rw [he i hi, Function.update_self]
      rw [ha, Finset.sum_eq_single e]
      · intro f _ hf
        rw [hread p (Function.update z f (a f)) z (fun i hi => by
          rw [he i hi, Function.update_of_ne (Ne.symm hf)]), sub_self]
      · simp
    · have hz (b : Subtype D → SU2) : g p b = g p z :=
        hread p b z (fun j hj => False.elim (h ⟨j,hj⟩))
      simp [hz]
  change β * (∑ p : Fin Λ.P, g p a) =
    β * (∑ p : Fin Λ.P, g p z) +
      ∑ e : Subtype D, (β * (∑ p : Fin Λ.P, g p (Function.update z e (a e))) -
        β * (∑ p : Fin Λ.P, g p z))
  simp_rw [← mul_sub, ← Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← hsum]
  rw [Finset.sum_sub_distrib]
  ring

omit [NeZero L] [NeZero R] in
/-- In the independent case the exact retained Boltzmann weight is an
unaffected Wilson factor times the product of the actual single-link
normalizers on that very exterior. -/
theorem retainedWeight_eq_one_link_product (hR : 2 ≤ R) (hL : 2 ≤ L) (β : ℝ)
    (D : Fin M → Prop) [DecidablePred D]
    (hD : PlaquetteIndependent (periodicTorus4D R L L L hR hL hL hL) D)
    (w : {e : Fin M // ¬ D e} → SU2) :
    let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin M => SU2) D
    let Λ := periodicTorus4D R L L L hR hL hL hL
    let z : Subtype D → SU2 := fun _ => 1
    let S₀ := wilsonAction β Λ (E.symm (z,w))
    retainedWeight hR hL β D w = Real.exp S₀ * ∏ e : Subtype D,
      oneLinkNormalizer Λ β e.val (E.symm (z,w)) := by
  let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin M => SU2) D
  let Λ := periodicTorus4D R L L L hR hL hL hL
  let z : Subtype D → SU2 := fun _ => 1
  let S₀ := wilsonAction β Λ (E.symm (z,w))
  let f (e : Subtype D) (u : SU2) :=
    Real.exp (wilsonAction β Λ (E.symm (Function.update z e u,w)) - S₀)
  have hfill (e : Subtype D) (u : SU2) :
      E.symm (Function.update z e u,w) = Function.update (E.symm (z,w)) e.val u := by
    funext i
    by_cases he : i = e.val
    · subst i
      simp [E, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, e.property]
    · by_cases hi : D i
      · have hne : (⟨i,hi⟩ : Subtype D) ≠ e := fun h => he (congrArg Subtype.val h)
        simp [E, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply,
          Function.update_of_ne he, Function.update_of_ne hne, hi]
      · simp [E, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply,
          Function.update_of_ne he,hi]
  have hz (e : Subtype D) : Function.update z e 1 = z :=
    funext fun j => by simp [z, Function.update]
  have hNorm (e : Subtype D) : (∫ u, f e u ∂canonicalHaarSU2) =
      oneLinkNormalizer Λ β e.val (E.symm (z,w)) := by
    unfold oneLinkNormalizer
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp [f, S₀]
    erw [← hfill e u, ← hfill e 1, hz]
  change (∫ a, Real.exp (wilsonAction β Λ (E.symm (a,w))) ∂
      Measure.pi (fun _ : Subtype D => canonicalHaarSU2)) =
    Real.exp S₀ * ∏ e : Subtype D, oneLinkNormalizer Λ β e.val (E.symm (z,w))
  calc
    _ = ∫ a, Real.exp S₀ * (∏ e : Subtype D, f e (a e)) ∂
        Measure.pi (fun _ : Subtype D => canonicalHaarSU2) := by
      apply integral_congr_ae (ae_of_all _ fun a => ?_)
      rw [rectangular_action_split_independent hR hL β D hD w a, Real.exp_add, Real.exp_sum]
    _ = _ := by rw [integral_const_mul, integral_fintype_prod_eq_prod f]; simp_rw [hNorm]

#print axioms retainedWeight_eq_one_link_product
#print axioms rectangular_action_split_independent

end Rectangle

section TwoPeriods
variable {L R T : ℕ} [NeZero L] [NeZero R] [NeZero T]

/-- The signed bulk-subtracted pressure is exactly preserved by
unnormalized Wilson fibre integration on both cylinders. The deleted
sets may differ on the two rectangles. -/
theorem barePressure_eq_retained (hR : 2 ≤ R) (hT : 2 ≤ T) (hL : 2 ≤ L) (β : ℝ)
    (DR : Fin (4*(R*L*L*L)) → Prop) (DT : Fin (4*(T*L*L*L)) → Prop)
    [DecidablePred DR] [DecidablePred DT] :
    Real.log (full4DPeriodicWilsonPartition (spatialTorus3D L) β R) -
        (R : ℝ) / (T : ℝ) * Real.log (full4DPeriodicWilsonPartition (spatialTorus3D L) β T) =
      Real.log (∫ w, retainedWeight hR hL β DR w ∂Measure.pi (fun _ => canonicalHaarSU2)) -
        (R : ℝ) / (T : ℝ) *
          Real.log (∫ w, retainedWeight hT hL β DT w ∂Measure.pi (fun _ => canonicalHaarSU2)) := by
  rw [retained_partition_eq hR hL β DR, retained_partition_eq hT hL β DT]

end TwoPeriods

#print axioms barePressure_eq_retained
#print axioms retained_partition_eq

end Retained

end MathIR.YM.SU2WilsonRectangularAllLinks

#print axioms MathIR.YM.SU2WilsonRectangularAllLinks.rectangular_partition_eq

#print axioms MathIR.YM.SU2WilsonRectangularAllLinks.rectangular_expect_eq
#print axioms MathIR.YM.SU2WilsonRectangularAllLinks.wilsonExpect_le_shifted_partition

#print axioms MathIR.YM.SU2WilsonRectangularAllLinks.disseminated_cube_le_half_partition

#print axioms MathIR.YM.SU2WilsonRectangularAllLinks.dyadic_plaquette_tail_of_half_partition

#print axioms MathIR.YM.SU2WilsonRectangularAllLinks.rectangular_half_partition_ratio_le

#print axioms MathIR.YM.SU2WilsonRectangularAllLinks.projected_dyadic_plaquette_tail

#print axioms MathIR.YM.SU2WilsonRectangularAllLinks.projectedHalfCouplingCost_le_constant
