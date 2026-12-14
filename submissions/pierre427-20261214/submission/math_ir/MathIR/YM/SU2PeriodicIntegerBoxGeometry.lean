import MathIR.YM.CanonicalStrongCouplingMixing
import MathIR.YM.CanonicalSU2WilsonTrunkBridge
import MathIR.YM.SU2CanonicalHaarWeylUnificationBridge
import MathIR.YM.SlabTransferChainBridge
import MathIR.YM.SU2DiamondPeriodicBoxSpecification

/-! # Integer-box coordinates for the native periodic Wilson collar -/

open scoped Classical
open MeasureTheory
open MathIR.YM.SU2DiamondTorusDiagonalReflectionPositivityBridge (dProdHaar)
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.YM.SU2WilsonMeasureAndGauge (SU2)
open MathIR.YM.SU2HaarWeylPushforward (halfReTr)
open MathIR.YM.CanonicalSU2WilsonTrunkBridge
  (gaugeToPhys gaugeToPhys_mul gaugeToPhys_inv halfTr_gaugeToPhys measurePreserving_gaugeToPhys)
open MathIR.YM.SU2CanonicalHaarWeylUnification
  (su2PhysicalEquivSU2Mat su2PhysicalEquivSU2Mat_mul su2PhysicalEquivSU2Mat_inv
    halfReTr_su2PhysicalEquivSU2Mat)
open MathIR.YM.CanonicalStrongCouplingMixing (boxWilsonAction plaqHolonomy4D extendBox productHaar)
open MathIR.YM.SU2WilsonPhysicalMixingAndGap
open MathIR.YM.CanonicalStrongCouplingMixing (cubeBox mem_cubeBox_iff boxPlaqs mem_linkIncidentPlaqs4D_iff)
open MathIR.YM.SU24DTorusReflectionPositivityAndLargeField
open MathIR.YM.SU2DiamondPeriodicPlaquetteIncidence
open MathIR.YM.SU2DiamondPeriodicBoxSpecification

namespace MathIR.YM.SU2PeriodicIntegerBoxGeometry

/-- Translate the centered integer box to the interior of the native patch. -/
def reduceSite (N n : ℕ) (x : Site4D) : Torus4D N :=
  fun i => ((x i + (n : ℤ) + 1 : ℤ) : ZMod (2*N))

def reduceLink (N n : ℕ) (e : Link4D) : TorusLink N :=
  (reduceSite N n e.site, e.dir)

def reducePlaq (N n : ℕ) (p : Plaquette4D) : TorusPlaq N :=
  (reduceSite N n p.site, ⟨(p.dir1,p.dir2),p.lt_dir⟩)

private theorem reduceSite_step (N n : ℕ) (x : Site4D) (j : Fin 4) :
    reduceSite N n (step4D x j 1) = torusStep (reduceSite N n x) j := by
  funext i
  by_cases h : i = j
  · subst i
    simp [reduceSite, step4D, torusStep, torusShift]
    ring
  · simp [reduceSite, step4D, torusStep, torusShift, h]

/-- Reduction commutes with all four ordered edge positions. -/
theorem reduce_plaquetteLinks (N n : ℕ) (p : Plaquette4D) (k : Fin 4) :
    reduceLink N n (plaquetteLinks p k) = nativeEdge (reducePlaq N n p) k := by
  fin_cases k
  · rfl
  · exact Prod.ext (reduceSite_step N n p.site p.dir1) rfl
  · exact Prod.ext (reduceSite_step N n p.site p.dir2) rfl
  · rfl

private def centeredSite {n : ℕ} (x : Fin 4 → Fin (2*n+2)) : Site4D :=
  fun i => (x i).val - (n : ℤ) - 1

/-- The exact active link types of the native box and the existing
integer-lattice `cubeBox` are equivalent, including the zero-radius box. -/
noncomputable def activeCubeEquiv (n : ℕ) : ActiveLink (2*n+2) ≃ (cubeBox n : Finset Link4D) where
  toFun a := ⟨⟨centeredSite a.1.1,a.1.2⟩, (mem_cubeBox_iff _ _).mpr (fun i => by
    have hp := a.2 i
    have ht := (a.1.1 i).isLt
    dsimp [centeredSite]
    omega)⟩
  invFun e :=
    have he := (mem_cubeBox_iff _ _).mp e.2
    ⟨(fun i => ⟨(e.1.site i + n + 1).toNat, by have := he i; omega⟩, e.1.dir),
      fun i => by have := he i; dsimp; omega⟩
  left_inv a := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    funext i
    apply Fin.ext
    have hp := a.2 i
    dsimp [centeredSite]
    omega
  right_inv e := by
    apply Subtype.ext
    refine Link4D.ext ?_ rfl
    funext i
    have h := (mem_cubeBox_iff _ _).mp e.2 i
    dsimp [centeredSite]
    omega

theorem reduce_activeCubeEquiv (N n : ℕ) (a : ActiveLink (2*n+2)) :
    reduceLink N n (activeCubeEquiv n a) = nativeActive N a := by
  apply Prod.ext
  · funext i
    change (((a.1.1 i).val - (n : ℤ) - 1 + n + 1 : ℤ) : ZMod (2*N)) = _
    rw [show (a.1.1 i).val - (n : ℤ) - 1 + n + 1 = ((a.1.1 i).val : ℤ) by omega]
    exact Int.cast_natCast _
  · rfl

private theorem torusStep_injective (N : ℕ) (j : Fin 4) :
    Function.Injective (fun x : Torus4D N => torusStep x j) := by
  intro x y h
  funext i
  have hi := congrFun h i
  by_cases he : i = j
  · subst i
    simpa [torusStep, torusShift] using hi
  · simpa [torusStep, torusShift, he] using hi

private theorem step4D_back_fwd (x : Site4D) (j : Fin 4) :
    step4D (step4D x j (-1)) j 1 = x := by
  funext i
  by_cases h : i = j <;> simp [step4D, h]

private theorem lift_native_incidence {N n : ℕ} (e : Link4D) (p : TorusPlaq N) (k : Fin 4)
    (h : nativeEdge p k = reduceLink N n e) :
    ∃ q : Plaquette4D, reducePlaq N n q = p ∧ plaquetteLinks q k = e := by
  rcases p with ⟨x,⟨⟨i,j⟩,hij⟩⟩
  have hs := congrArg (fun a : TorusLink N => a.1) h
  have hd := congrArg (fun a : TorusLink N => a.2) h
  fin_cases k
  · change x = reduceSite N n e.site at hs
    change i = e.dir at hd
    exact ⟨⟨e.site,i,j,hij⟩,Prod.ext hs.symm rfl, Link4D.ext rfl hd⟩
  · change torusStep x i = reduceSite N n e.site at hs
    change j = e.dir at hd
    have ht := reduceSite_step N n (step4D e.site i (-1)) i
    rw [step4D_back_fwd] at ht
    have hbase := torusStep_injective N i (ht.symm.trans hs.symm)
    exact ⟨⟨step4D e.site i (-1),i,j,hij⟩,Prod.ext hbase rfl,
      Link4D.ext (step4D_back_fwd _ _) hd⟩
  · change torusStep x j = reduceSite N n e.site at hs
    change i = e.dir at hd
    have ht := reduceSite_step N n (step4D e.site j (-1)) j
    rw [step4D_back_fwd] at ht
    have hbase := torusStep_injective N j (ht.symm.trans hs.symm)
    exact ⟨⟨step4D e.site j (-1),i,j,hij⟩,Prod.ext hbase rfl,
      Link4D.ext (step4D_back_fwd _ _) hd⟩
  · change x = reduceSite N n e.site at hs
    change j = e.dir at hd
    exact ⟨⟨e.site,i,j,hij⟩,Prod.ext hs.symm rfl, Link4D.ext rfl hd⟩

private theorem mem_boxPlaqs_iff (n : ℕ) (q : Plaquette4D) :
    q ∈ boxPlaqs (cubeBox n) ↔ ∃ e ∈ cubeBox n, LinkInPlaquette e q := by
  simp only [MathIR.YM.CanonicalStrongCouplingMixing.boxPlaqs, Finset.mem_biUnion,
    mem_linkIncidentPlaqs4D_iff]

/-- The complete active plaquette set on the native torus is exactly the
image of the integer-lattice interaction collar. -/
theorem mem_nativeActive_plaquettes_iff {N n : ℕ} (p : TorusPlaq N) :
    (∃ (a : ActiveLink (2*n+2)) (k : Fin 4), nativeEdge p k = nativeActive N a) ↔
      p ∈ (boxPlaqs (cubeBox n)).image (reducePlaq N n) := by
  constructor
  · rintro ⟨a,k,ha⟩
    let e := activeCubeEquiv n a
    rw [← reduce_activeCubeEquiv N n a] at ha
    obtain ⟨q,hq,he⟩ := lift_native_incidence e.1 p k ha
    exact Finset.mem_image.mpr ⟨q, (mem_boxPlaqs_iff _ _).mpr ⟨e.1,e.2,k,he⟩,hq⟩
  · intro hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨e,he,k,hk⟩ := (mem_boxPlaqs_iff _ _).mp hq
    obtain ⟨a,ha⟩ := (activeCubeEquiv n).surjective ⟨e,he⟩
    refine ⟨a,k,?_⟩
    rw [← reduce_plaquetteLinks, hk, ← reduce_activeCubeEquiv N n a, ha]

private abbrev InCollar (n : ℕ) (x : Site4D) : Prop :=
  ∀ i, -(n : ℤ) - 1 ≤ x i ∧ x i ≤ (n : ℤ) + 1

private theorem reduceSite_inj {N n : ℕ} [NeZero N] (h : 2*n+2 < N)
    {x y : Site4D} (hx : InCollar n x) (hy : InCollar n y)
    (he : reduceSite N n x = reduceSite N n y) : x = y := by
  funext i
  have hi := congrArg (fun a : Torus4D N => (a i).val) he
  have hvol (z : Site4D) (hz : InCollar n z) :
      ((reduceSite N n z i).val : ℤ) = z i + n + 1 := by
    unfold reduceSite
    rw [ZMod.val_intCast, Int.emod_eq_of_lt] <;> have := hz i <;> omega
  have hk := congrArg (fun k : ℕ => (k : ℤ)) hi
  rw [hvol _ hx, hvol _ hy] at hk
  omega

private theorem site_bounds_of_step {n : ℕ} {x y : Site4D} (j : Fin 4)
    (hy : ∀ i, -(n : ℤ) ≤ y i ∧ y i ≤ n) (h : step4D x j 1 = y) :
    ∀ i, -(n : ℤ) - 1 ≤ x i ∧ x i ≤ n := by
  intro i
  have he := congrFun h i
  have hb := hy i
  by_cases hj : i = j
  · subst i
    simp [step4D] at he
    omega
  · simp [step4D, hj] at he
    omega

private theorem boxPlaq_base_bounds {n : ℕ} {p : Plaquette4D}
    (hp : p ∈ boxPlaqs (cubeBox n)) : ∀ i, -(n : ℤ) - 1 ≤ p.site i ∧ p.site i ≤ n := by
  obtain ⟨e,he,k,hk⟩ := (mem_boxPlaqs_iff n p).mp hp
  have hb := (mem_cubeBox_iff n e).mp he
  have hs := congrArg Link4D.site hk
  fin_cases k
  · change p.site = e.site at hs
    intro i
    rw [hs]
    have := hb i
    omega
  · exact site_bounds_of_step p.dir1 hb hs
  · exact site_bounds_of_step p.dir2 hb hs
  · change p.site = e.site at hs
    intro i
    rw [hs]
    have := hb i
    omega

/-- There is no wrapping collision anywhere in the interaction collar. -/
theorem reducePlaq_injOn_boxPlaqs {N n : ℕ} [NeZero N] (h : 2*n+2 < N) :
    Set.InjOn (reducePlaq N n) (↑(boxPlaqs (cubeBox n)) : Set Plaquette4D) := by
  intro x hx y hy he
  have hx' : InCollar n x.site := fun i => by have := boxPlaq_base_bounds hx i; omega
  have hy' : InCollar n y.site := fun i => by have := boxPlaq_base_bounds hy i; omega
  exact Plaquette4D.ext (reduceSite_inj h hx' hy'
    (congrArg (fun p : TorusPlaq N => p.1) he))
    (congrArg (fun p : TorusPlaq N => p.2.1.1) he)
    (congrArg (fun p : TorusPlaq N => p.2.1.2) he)

private theorem collar_edge_bounds {n : ℕ} {p : Plaquette4D}
    (hp : p ∈ boxPlaqs (cubeBox n)) (k : Fin 4) : InCollar n (plaquetteLinks p k).site := by
  have hb := boxPlaq_base_bounds hp
  have hs (j : Fin 4) : InCollar n (step4D p.site j 1) := by
    intro i
    have hi := hb i
    by_cases h : i = j
    · subst i
      simpa only [step4D, Function.update_self] using
        (show -(n : ℤ) - 1 ≤ p.site j + 1 ∧ p.site j + 1 ≤ n + 1 by omega)
    · simp only [step4D, Function.update_of_ne h]
      omega
  have hp' : InCollar n p.site := fun i => by have := hb i; omega
  fin_cases k
  · exact hp'
  · exact hs _
  · exact hs _
  · exact hp'

/-- Link identifications near the periodic seam cannot affect the embedded
integer interaction collar. -/
theorem reduceLink_injOn_collar {N n : ℕ} [NeZero N] (h : 2*n+2 < N) :
    Set.InjOn (reduceLink N n)
      {e | ∃ p ∈ boxPlaqs (cubeBox n), LinkInPlaquette e p} := by
  intro e he f hf hmap
  obtain ⟨p,hp,k,rfl⟩ := he
  obtain ⟨q,hq,j,rfl⟩ := hf
  exact Link4D.ext (reduceSite_inj h (collar_edge_bounds hp k) (collar_edge_bounds hq j)
    (congrArg (fun l : TorusLink N => l.1) hmap))
    (congrArg (fun l : TorusLink N => l.2) hmap)

/-- Pull the native field back to integer links, in the matrix convention of
the infinite-volume Wilson specification. -/
noncomputable def pullbackMatrixField {N : ℕ} (n : ℕ) (U : TorusLink N → SU2) :
    Link4D → SU2Mat :=
  fun e => su2PhysicalEquivSU2Mat (gaugeToPhys (U (reduceLink N n e)))

theorem pullbackMatrixField_halfTr {N : ℕ} (n : ℕ) (U : TorusLink N → SU2)
    (p : Plaquette4D) :
    halfReTr (plaqHolonomy4D (pullbackMatrixField n U) p) =
      SU2.halfTr (torusPlaqHolonomy U (reducePlaq N n p)) := by
  unfold plaqHolonomy4D pullbackMatrixField
  simp only [← su2PhysicalEquivSU2Mat_inv, ← su2PhysicalEquivSU2Mat_mul,
    halfReTr_su2PhysicalEquivSU2Mat, ← gaugeToPhys_inv, ← gaugeToPhys_mul,
    halfTr_gaugeToPhys, reduce_plaquetteLinks]
  rfl

/-- The integer box fill obtained by reindexing the native active links and
transporting each quaternion to the matrix convention. -/
noncomputable def matrixActiveFill {n : ℕ} (u : ActiveLink (2*n+2) → SU2) :
    ↥(cubeBox n) → SU2Mat :=
  fun e => su2PhysicalEquivSU2Mat (gaugeToPhys (u ((activeCubeEquiv n).symm e)))

/-- Filling a box commutes with reduction on every link in its interaction
collar, including exterior links with anchors on the backward boundary. -/
theorem extendBox_pullback_matches_collar {N n : ℕ} [NeZero N] (h : 2*n+2 < N)
    (U : TorusLink N → SU2) (u : ActiveLink (2*n+2) → SU2) (p : Plaquette4D)
    (hp : p ∈ boxPlaqs (cubeBox n)) (k : Fin 4) :
    extendBox (cubeBox n) (pullbackMatrixField n U) (matrixActiveFill u) (plaquetteLinks p k) =
      pullbackMatrixField n (Function.extend (nativeActive N) u U) (plaquetteLinks p k) := by
  let e := plaquetteLinks p k
  have hN : Function.Injective (nativeActive N (R := 2*n+2)) := nativeActive_injective h
  change extendBox _ _ _ e = pullbackMatrixField n (Function.extend (nativeActive N) u U) e
  by_cases he : e ∈ cubeBox n
  · let a := (activeCubeEquiv n).symm ⟨e,he⟩
    have ha : reduceLink N n e = nativeActive N a := by
      simpa only [a, Equiv.apply_symm_apply] using reduce_activeCubeEquiv N n a
    simp only [extendBox, dif_pos he, pullbackMatrixField, ha, hN.extend_apply]
    rfl
  · have hex : ¬ ∃ a : ActiveLink (2*n+2), nativeActive N a = reduceLink N n e := by
      rintro ⟨a,ha⟩
      let v := activeCubeEquiv n a
      have hv (i : Fin 4) := (mem_cubeBox_iff n v.1).mp v.2 i
      have hm : reduceLink N n v.1 = reduceLink N n e :=
        (reduce_activeCubeEquiv N n a).trans ha
      have hs : v.1.site = e.site :=
        reduceSite_inj h (fun i => by have := hv i; omega) (collar_edge_bounds hp k)
          (congrArg (fun l : TorusLink N => l.1) hm)
      have hv' : v.1 = e := Link4D.ext hs (congrArg (fun l : TorusLink N => l.2) hm)
      exact he (hv' ▸ v.2)
    simp only [extendBox, dif_neg he, pullbackMatrixField, Function.extend_apply' _ _ _ hex]

/-- The full frozen-boundary integer-box action of an arbitrary active
fill is the sum over exactly the incident native torus plaquettes. -/
theorem boxWilsonAction_activeFill {N n : ℕ} [NeZero N] (h : 2*n+2 < N)
    (β : ℝ) (U : TorusLink N → SU2) (u : ActiveLink (2*n+2) → SU2) :
    boxWilsonAction β (cubeBox n) (pullbackMatrixField n U) (matrixActiveFill u) =
      β * ∑ p ∈ (boxPlaqs (cubeBox n)).image (reducePlaq N n),
        SU2.halfTr (torusPlaqHolonomy (Function.extend (nativeActive N) u U) p) := by
  rw [boxWilsonAction, Finset.sum_image (fun _ hx _ hy hxy => reducePlaq_injOn_boxPlaqs h hx hy hxy)]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  rw [← pullbackMatrixField_halfTr]
  unfold plaqHolonomy4D
  simp only [extendBox_pullback_matches_collar h U u p hp]

/-- The same active-link reindexing and group map transport the full
product Haar factor of the common box. -/
theorem matrixActiveFill_measurePreserving (n : ℕ) :
    MeasurePreserving (matrixActiveFill (n := n)) (dProdHaar (ActiveLink (2*n+2)))
      (productHaar ↥(cubeBox n)) := by
  let E := ActiveLink (2*n+2)
  let I := ↥(cubeBox n)
  let φ : SU2 → SU2Mat := su2PhysicalEquivSU2Mat ∘ gaugeToPhys
  let μ := MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar.su2Haar
  let ν := MathIR.YM.SU2HaarWeylPushforward.su2Haar
  have hφ : MeasurePreserving φ μ ν :=
    MathIR.YM.SlabTransferChainBridge.measurePreserving_su2PhysicalEquivSU2Mat.comp
      measurePreserving_gaugeToPhys
  have hp : MeasurePreserving (fun (u : E → SU2) a => φ (u a))
      (Measure.pi (fun _ : E => μ)) (Measure.pi (fun _ : E => ν)) :=
    measurePreserving_pi _ _ (fun _ => hφ)
  have hr : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : I => SU2Mat) (activeCubeEquiv n))
      (Measure.pi (fun _ : E => ν)) (Measure.pi (fun _ : I => ν)) :=
    measurePreserving_piCongrLeft (fun _ : I => ν) (activeCubeEquiv n)
  have hmap : (MeasurableEquiv.piCongrLeft (fun _ : I => SU2Mat) (activeCubeEquiv n)) ∘
      (fun (u : E → SU2) a => φ (u a)) = matrixActiveFill (n := n) := by
    funext u a
    change (Equiv.piCongrLeft (fun _ : I => SU2Mat) (activeCubeEquiv n) (fun a => φ (u a))) a = _
    conv_lhs => rw [← (activeCubeEquiv n).apply_symm_apply a]
    rw [Equiv.piCongrLeft_apply_apply]
    rfl
  have hm := hr.comp hp
  rw [hmap] at hm
  exact hm

#print axioms activeCubeEquiv
#print axioms mem_nativeActive_plaquettes_iff
#print axioms reducePlaq_injOn_boxPlaqs
#print axioms reduceLink_injOn_collar
#print axioms boxWilsonAction_activeFill
#print axioms matrixActiveFill_measurePreserving

end MathIR.YM.SU2PeriodicIntegerBoxGeometry
