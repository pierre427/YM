import NovemberBridge.FamilyOMultiSliceWilsonTrace
import NovemberBridge.FamilyOSlabTransferProjection
import NovemberBridge.ReflectedSlabTransferTrace
import NovemberBridge.ReflectionCompatiblePointReturns

/-!
# Native slice marks for Wilson insertion words

An enclosing seam-disjoint window turns a finite product of fitted
`Family.O` insertions into a single gauge-invariant complex slab mark.
Its pullback along the native slice extraction recovers the word pointwise.
-/

set_option autoImplicit false

namespace NovemberBridge

open MeasureTheory ReflectedSlabTransferTrace
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM
open scoped BigOperators ComplexConjugate

noncomputable section

private abbrev Slices (l : ℕ+) (w : ℕ) := Fin (w + 1) → SpatialConfig (NovSpatialTorus l)
private abbrev Temporal (l : ℕ+) (w : ℕ) := Fin w → GaugeGroup (NovSpatialTorus l)

private def extendWindow {l : ℕ+} (a w : ℕ) {A : Type*} [One A]
    (u : Fin w → A) (t : Fin l.val) : A :=
  if ht : a ≤ t.val ∧ t.val < a + w then u ⟨t.val - a, by omega⟩ else 1

private theorem extendWindow_at {l : ℕ+} {a w : ℕ} {A : Type*} [One A]
    (u : Fin w → A) (j : Fin w) (h : a + j.val < l.val) :
    extendWindow a w u ⟨a + j.val, h⟩ = u j := by
  unfold extendWindow
  have hj : a ≤ a + j.val ∧ a + j.val < a + w := by have := j.isLt; omega
  rw [dif_pos hj]
  congr 1
  apply Fin.ext
  simp

private theorem measurable_extendWindow {l : ℕ+} (a w : ℕ) {A : Type*}
    [One A] [MeasurableSpace A] :
    Measurable (fun u : Fin w → A => (extendWindow (l := l) a w u)) := by
  refine measurable_pi_lambda _ fun t => ?_
  unfold extendWindow
  split
  · exact measurable_pi_apply _
  · exact measurable_const

private def canonicalSplit (l : ℕ+) :=
  (cfgEquiv l).trans (torusSplitEquiv l)

private def canonicalSlabCfg (l : ℕ+) (a w : ℕ)
    (U : Slices l w) (V : Temporal l w) : YM.Wilson.Config NovSUtwo l :=
  (canonicalSplit l).symm (extendWindow a (w + 1) U, extendWindow a w V)

private def nativeSlabCfg (l : ℕ+) (a w : ℕ)
    (U : Slices l w) (V : Temporal l w) : YM.Wilson.Config NovSUtwo l :=
  (permCfgEquiv timeAxisPerm l).symm (canonicalSlabCfg l a w U V)

private theorem measurable_nativeSlabCfg (l : ℕ+) (a w : ℕ) :
    Measurable (fun p : Slices l w × Temporal l w => nativeSlabCfg l a w p.1 p.2) :=
  (permCfgEquiv timeAxisPerm l).symm.measurable.comp <|
    (canonicalSplit l).symm.measurable.comp <|
    ((measurable_extendWindow a (w + 1)).comp measurable_fst).prodMk
      ((measurable_extendWindow a w).comp measurable_snd)

private theorem novSliceCfg_canonicalSlabCfg (l : ℕ+) {a w : ℕ}
    (U : Slices l w) (V : Temporal l w) (j : Fin (w + 1)) (h : a + j.val < l.val) :
    novSliceCfg l ⟨a + j.val, h⟩ (canonicalSlabCfg l a w U V) = U j := by
  change ((canonicalSplit l) ((canonicalSplit l).symm _)).1 ⟨a + j.val, h⟩ = _
  rw [MeasurableEquiv.apply_symm_apply]
  exact extendWindow_at U j h

private theorem novTemporalSliceCfg_canonicalSlabCfg (l : ℕ+) {a w : ℕ}
    (U : Slices l w) (V : Temporal l w) (j : Fin w) (h : a + j.val < l.val) :
    novTemporalSliceCfg l ⟨a + j.val, h⟩ (canonicalSlabCfg l a w U V) = V j := by
  change ((canonicalSplit l) ((canonicalSplit l).symm _)).2 ⟨a + j.val, h⟩ = _
  rw [MeasurableEquiv.apply_symm_apply]
  exact extendWindow_at V j h

/-- Every legal configuration of the slab is the restriction of a
configuration on the same periodic native torus. -/
theorem exists_nativeConfig_with_slabSlices (l : ℕ+) {a w : ℕ} (hw : a + w < l.val)
    (U : Fin (w + 1) → SpatialConfig (NovSpatialTorus l))
    (V : Fin w → GaugeGroup (NovSpatialTorus l)) :
    ∃ W : YM.Wilson.Config NovSUtwo l,
      (∀ j : Fin (w + 1), novTime3SliceCfg l ⟨a + j.val, by omega⟩ W = U j) ∧
      (∀ j : Fin w, novTime3TemporalSliceCfg l ⟨a + j.val, by omega⟩ W = V j) := by
  refine ⟨nativeSlabCfg l a w U V, ?_, ?_⟩
  · intro j
    unfold novTime3SliceCfg nativeSlabCfg
    rw [MeasurableEquiv.apply_symm_apply]
    exact novSliceCfg_canonicalSlabCfg l U V j _
  · intro j
    unfold novTime3TemporalSliceCfg nativeSlabCfg
    rw [MeasurableEquiv.apply_symm_apply]
    exact novTemporalSliceCfg_canonicalSlabCfg l U V j _

private theorem novSiteOfTimeSpace3_eq_mkSite (l : ℕ+) (t : Fin l.val)
    (x : SpatialSite l) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    novSiteOfTimeSpace3 l t (spatialSiteEquiv l x) = mkSite x (ZMod.finEquiv l.val t) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  funext i
  fin_cases i
  · simp [novSiteOfTimeSpace3_coords, mkSite, spatialSiteEquiv]
  · simp [novSiteOfTimeSpace3_coords, mkSite, spatialSiteEquiv]
  · simp [novSiteOfTimeSpace3_coords, mkSite, spatialSiteEquiv]
  · change novSiteOfTimeSpace3 l t (spatialSiteEquiv l x) YM.timeAxis =
      mkSite x (ZMod.finEquiv l.val t) YM.timeAxis
    rw [mkSite_timeAxis]
    exact (novSiteOfTimeSpace3_coords l t _).1

private theorem finEquiv_mk_eq_natCast (l : ℕ+) (t : ℕ) (ht : t < l.val) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    ZMod.finEquiv l.val ⟨t, ht⟩ = (t : ZMod l.val) := by
  have aux (m : ℕ) [NeZero m] (hm : t < m) : ZMod.finEquiv m ⟨t, hm⟩ = (t : ZMod m) := by
    cases m with
    | zero => omega
    | succ m =>
      apply Fin.ext
      change t = ((t : ZMod (m + 1))).val
      rw [ZMod.val_natCast_of_lt hm]
  exact aux l.val ht

private theorem extractSlice_eq_of_native {l : ℕ+} {t : ℕ} (ht : t < l.val)
    {U V : YM.Wilson.Config NovSUtwo l}
    (h : novTime3SliceCfg l ⟨t, ht⟩ U = novTime3SliceCfg l ⟨t, ht⟩ V) :
    extractSlice l t U = extractSlice l t V := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  funext ⟨x, i⟩
  have h' := congrFun h (spatialSiteEquiv l x, i)
  simp only [novTime3SliceCfg_apply, novSiteOfTimeSpace3_eq_mkSite, finEquiv_mk_eq_natCast] at h'
  change suTwoEquivSU2Mat (U (mkSite x ((t : ℕ) : ZMod l.val), i.castSucc)) =
    suTwoEquivSU2Mat (V (mkSite x ((t : ℕ) : ZMod l.val), i.castSucc)) at h'
  exact suTwoEquivSU2Mat.injective h'

private theorem temporalLink_eq_of_native {l : ℕ+} {t : ℕ} (ht : t < l.val)
    {U V : YM.Wilson.Config NovSUtwo l}
    (h : novTime3TemporalSliceCfg l ⟨t, ht⟩ U = novTime3TemporalSliceCfg l ⟨t, ht⟩ V)
    (x : SpatialSite l) :
    U (mkSite x ((t : ℕ) : YM.Lattice.Per l), YM.timeAxis) =
      V (mkSite x ((t : ℕ) : YM.Lattice.Per l), YM.timeAxis) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  have h' := congrFun h (spatialSiteEquiv l x)
  simp only [novTime3TemporalSliceCfg_apply, novSiteOfTimeSpace3_eq_mkSite,
    finEquiv_mk_eq_natCast] at h'
  exact suTwoEquivSU2Mat.injective h'

private theorem familyO_eq_of_nativeWindow {C : YM.Family NovSUtwo} (hC : C.Makes)
    {N p a w d : ℕ} (v : C.label d) (x : YM.Lattice.Site (C.side N p))
    (hw : SeamDisjointWindow (C.side N p) a w) (hfit : C.ref d ≤ N)
    (he : WindowEnclosesSlab (C.side N p) a w x (stencilRadius (C.localSection d).stencil))
    {U V : YM.Wilson.Config NovSUtwo (C.side N p)}
    (hS : ∀ j : Fin (w + 1), novTime3SliceCfg (C.side N p) ⟨a + j.val, by have := hw.hi_lt; omega⟩ U =
      novTime3SliceCfg (C.side N p) ⟨a + j.val, by have := hw.hi_lt; omega⟩ V)
    (hT : ∀ j : Fin w, novTime3TemporalSliceCfg (C.side N p) ⟨a + j.val, by have := hw.hi_lt; omega⟩ U =
      novTime3TemporalSliceCfg (C.side N p) ⟨a + j.val, by have := hw.hi_lt; omega⟩ V) :
    C.O N p v x U = C.O N p v x V := by
  have ha := hw.hi_lt
  have h0 : extractSlice (C.side N p) a U = extractSlice (C.side N p) a V := by
    exact extractSlice_eq_of_native (by omega) (hS ⟨0, by omega⟩)
  have hlast : extractSlice (C.side N p) (a + w) U = extractSlice (C.side N p) (a + w) V :=
    extractSlice_eq_of_native ha (hS (Fin.last w))
  have hi : extractInterior (C.side N p) a w U = extractInterior (C.side N p) a w V := by
    apply Prod.ext
    · funext k
      have hj := extractSlice_eq_of_native
        (t := a + (k.val + 1)) (by have := k.isLt; omega)
        (hS ⟨k.val + 1, by have := k.isLt; omega⟩)
      simpa only [extractInterior, Nat.add_comm 1 k.val, Nat.add_assoc] using hj
    · funext j y
      exact temporalLink_eq_of_native (by have := j.isLt; omega) (hT j) y
  rw [← familyO_on_assembleSlab_eq C hC hfit v x hw he U,
    ← familyO_on_assembleSlab_eq C hC hfit v x hw he V, h0, hlast, hi]

private def wordOnSlab (C : YM.Family NovSUtwo) (N p a w : ℕ) {n : ℕ}
    (v : Fin n → C.book.Token) (x : Fin n → YM.Lattice.Site (C.side N p))
    (U : Slices (C.side N p) w) (V : Temporal (C.side N p) w) : ℂ :=
  ∏ i, C.O N p (v i).2 (x i) (nativeSlabCfg (C.side N p) a w U V)

variable {C : YM.Family NovSUtwo} (hC : C.Makes)
variable {N p a w n : ℕ} (v : Fin n → C.book.Token) (x : Fin n → YM.Lattice.Site (C.side N p))
variable (hw : SeamDisjointWindow (C.side N p) a w)
variable (hfit : ∀ i, C.ref (v i).1 ≤ N)
variable (he : ∀ i, WindowEnclosesSlab (C.side N p) a w (x i)
  (stencilRadius (C.localSection (v i).1).stencil))

local notation "ℓ₀" => C.side N p

include hC hfit he in
private theorem wordOnSlab_extract (W : YM.Wilson.Config NovSUtwo ℓ₀) :
    wordOnSlab C N p a w v x
      (fun j : Fin (w + 1) => novTime3SliceCfg ℓ₀ ⟨a + j.val, by have := hw.hi_lt; omega⟩ W)
      (fun j : Fin w => novTime3TemporalSliceCfg ℓ₀ ⟨a + j.val, by have := hw.hi_lt; omega⟩ W) =
    ∏ i, C.O N p (v i).2 (x i) W := by
  let U (j : Fin (w + 1)) := novTime3SliceCfg ℓ₀ ⟨a + j.val, by have := hw.hi_lt; omega⟩ W
  let V (j : Fin w) := novTime3TemporalSliceCfg ℓ₀ ⟨a + j.val, by have := hw.hi_lt; omega⟩ W
  change wordOnSlab C N p a w v x U V = _
  apply Finset.prod_congr rfl
  intro i _
  apply familyO_eq_of_nativeWindow hC (v i).2 (x i) hw (hfit i) (he i)
  · intro j
    change novSliceCfg ℓ₀ _ (permCfgEquiv timeAxisPerm ℓ₀ (nativeSlabCfg ℓ₀ a w U V)) = U j
    rw [nativeSlabCfg, MeasurableEquiv.apply_symm_apply]
    apply novSliceCfg_canonicalSlabCfg
  · intro j
    change novTemporalSliceCfg ℓ₀ _ (permCfgEquiv timeAxisPerm ℓ₀ (nativeSlabCfg ℓ₀ a w U V)) = V j
    rw [nativeSlabCfg, MeasurableEquiv.apply_symm_apply]
    apply novTemporalSliceCfg_canonicalSlabCfg

private def extendSlabGauge (l : ℕ+) (a w : ℕ) (g : Fin (w + 1) → GaugeGroup (NovSpatialTorus l))
    (y : YM.Lattice.Site l) : NovSUtwo.El :=
  let p := siteSplitEquiv l (siteEquiv l y)
  suTwoEquivSU2Mat.symm (extendWindow a (w + 1) g p.1 p.2)

private theorem novSliceGauge_extendSlabGauge (l : ℕ+) {a w : ℕ}
    (g : Fin (w + 1) → GaugeGroup (NovSpatialTorus l)) (j : Fin (w + 1))
    (hj : a + j.val < l.val) :
    novSliceGauge l ⟨a + j.val, hj⟩ (extendSlabGauge l a w g) = g j := by
  funext y
  unfold novSliceGauge extendSlabGauge novSiteOfTimeSpace
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, MulEquiv.apply_symm_apply, extendWindow_at]

include hC hw hfit he in
private theorem wordOnSlab_gauge (g : Fin (w + 1) → GaugeGroup (NovSpatialTorus ℓ₀))
    (U : Slices ℓ₀ w) (V : Temporal ℓ₀ w) :
    wordOnSlab C N p a w v x
      (fun j => gaugeAct (NovSpatialTorus ℓ₀) (g j) (U j))
      (fun j s => g j.castSucc s * V j s * (g j.succ s)⁻¹) =
    wordOnSlab C N p a w v x U V := by
  have ha := hw.hi_lt
  have hl : 3 ≤ (ℓ₀).val := by have := hw.a_pos; have := hw.m_pos; omega
  let g4 := extendSlabGauge ℓ₀ a w g
  let g3 := permGauge (G := NovSUtwo) timeAxisPerm.symm g4
  let W := nativeSlabCfg ℓ₀ a w U V
  let W' := YM.Lattice.gauge g3 W
  have hg : permGauge (G := NovSUtwo) timeAxisPerm g3 = g4 := by
    funext y
    change g4 (permSite timeAxisPerm (permSite timeAxisPerm.symm y)) = g4 y
    exact congrArg g4 ((permSiteEquiv timeAxisPerm ℓ₀).right_inv y)
  have hW' : permCfgEquiv timeAxisPerm ℓ₀ W' = YM.Lattice.gauge g4 (canonicalSlabCfg ℓ₀ a w U V) := by
    unfold W' W
    rw [permCfgEquivG_gauge, hg, nativeSlabCfg, MeasurableEquiv.apply_symm_apply]
  have hS (j : Fin (w + 1)) :
      novTime3SliceCfg ℓ₀ ⟨a + j.val, by omega⟩ W' =
        gaugeAct (NovSpatialTorus ℓ₀) (g j) (U j) := by
    unfold novTime3SliceCfg
    rw [hW', novSliceCfg_gauge ℓ₀ hl, novSliceGauge_extendSlabGauge, novSliceCfg_canonicalSlabCfg]
  have hT (j : Fin w) :
      novTime3TemporalSliceCfg ℓ₀ ⟨a + j.val, by omega⟩ W' =
        fun s => g j.castSucc s * V j s * (g j.succ s)⁻¹ := by
    haveI : NeZero (ℓ₀).val := ⟨(ℓ₀).ne_zero⟩
    have h1val : (1 : Fin (ℓ₀).val).val = 1 := by
      rw [Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    have hsucc : (⟨a + j.val, by omega⟩ : Fin (ℓ₀).val) + 1 = ⟨a + j.succ.val, by omega⟩ := by
      apply Fin.ext
      rw [Fin.val_add, h1val]
      dsimp
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    funext s
    unfold novTime3TemporalSliceCfg
    rw [hW', novTemporalSliceCfg_gauge ℓ₀ hl, hsucc, novTemporalSliceCfg_canonicalSlabCfg]
    have hstart : novSliceGauge ℓ₀ ⟨a + j.val, by omega⟩ g4 = g j.castSucc :=
      novSliceGauge_extendSlabGauge ℓ₀ g j.castSucc (by omega)
    have hend : novSliceGauge ℓ₀ ⟨a + j.succ.val, by omega⟩ g4 = g j.succ :=
      novSliceGauge_extendSlabGauge ℓ₀ g j.succ (by omega)
    rw [hstart, hend]
  have hm := wordOnSlab_extract hC v x hw hfit he W'
  simp_rw [hS, hT] at hm
  rw [hm]
  apply Finset.prod_congr rfl
  intro i _
  exact C.invariant hC N p (v i).1 (v i).2 (x i) g3 W

include hC hw hfit he in
/-- One complex slab mark for the entire finite word. All stencils must lie in
the same seam-disjoint window and all token grades must fit the cutoff. -/
def familyOWordSlabMark : ComplexSlabMark (NovSpatialTorus ℓ₀) w := by
  let F (W : YM.Wilson.Config NovSUtwo ℓ₀) := ∏ i, C.O N p (v i).2 (x i) W
  have hc : Continuous F :=
    continuous_finsetProd _ (fun i _ => C.continuousO N p (v i).1 (v i).2 (x i))
  have hbdd := (isCompact_range hc.norm).bddAbove
  let b := Classical.choose hbdd
  have hb := Classical.choose_spec hbdd
  have hbound (U : Slices ℓ₀ w) (V : Temporal ℓ₀ w) :
      ‖wordOnSlab C N p a w v x U V‖ ≤ max b 0 :=
    (hb ⟨nativeSlabCfg ℓ₀ a w U V, rfl⟩).trans (le_max_left _ _)
  have hmeas : Measurable (fun q : Slices ℓ₀ w × Temporal ℓ₀ w =>
      wordOnSlab C N p a w v x q.1 q.2) :=
    hc.measurable.comp (measurable_nativeSlabCfg ℓ₀ a w)
  refine
    { rePart :=
        { toFun := fun U V => (wordOnSlab C N p a w v x U V).re
          measurable' := Complex.continuous_re.measurable.comp hmeas
          bound := max b 0
          bound_nonneg := le_max_right _ _
          abs_le := fun U V => (Complex.abs_re_le_norm _).trans (hbound U V) }
      imPart :=
        { toFun := fun U V => (wordOnSlab C N p a w v x U V).im
          measurable' := Complex.continuous_im.measurable.comp hmeas
          bound := max b 0
          bound_nonneg := le_max_right _ _
          abs_le := fun U V => (Complex.abs_im_le_norm _).trans (hbound U V) }
      re_gaugeInvariant := fun g U V =>
        congrArg Complex.re (wordOnSlab_gauge hC v x hw hfit he g U V)
      im_gaugeInvariant := fun g U V =>
        congrArg Complex.im (wordOnSlab_gauge hC v x hw hfit he g U V) }

/-- Pullback of the word mark is the literal complex product of insertions
on every configuration of the same native Wilson torus. -/
theorem novTime3ComplexSlabMark_familyOWord (W : YM.Wilson.Config NovSUtwo ℓ₀) :
    novTime3ComplexSlabMark ℓ₀ a hw.hi_lt (familyOWordSlabMark hC v x hw hfit he) W =
      ∏ i, C.O N p (v i).2 (x i) W := by
  have h := wordOnSlab_extract hC v x hw hfit he W
  unfold familyOWordSlabMark novTime3ComplexSlabMark novTime3SlabMark novSlabMark
  apply Complex.ext
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

/-- Conjugating a native `w`-step mark read on the reflected configuration
places its OS adjoint on the reflected window. -/
theorem novTime3ComplexSlabMark_reflect_window (l : ℕ+) {a w : ℕ}
    (hw : SeamDisjointWindow l a w)
    (M : ComplexSlabMark (NovSpatialTorus l) w) (W : YM.Wilson.Config NovSUtwo l) :
    star (novTime3ComplexSlabMark l a hw.hi_lt M (novTime3MirrorLinks W)) =
      novTime3ComplexSlabMark l (l.val - (a + w)) hw.reflected.hi_lt
        (reflectComplexSlabMark (NovSpatialTorus l) M) W := by
  have h := Nat.sub_sub l.val a w
  apply Complex.ext
  · change novTime3SlabMark l a hw.hi_lt M.rePart (novTime3MirrorLinks W) =
      novTime3SlabMark l (l.val - (a + w)) hw.reflected.hi_lt
        (reflectSlabMark (NovSpatialTorus l) M.rePart) W
    simpa only [h] using novTime3SlabMark_novTime3MirrorLinks l M.rePart hw.a_pos hw.hi_lt W
  · change -novTime3SlabMark l a hw.hi_lt M.imPart (novTime3MirrorLinks W) =
      -novTime3SlabMark l (l.val - (a + w)) hw.reflected.hi_lt
        (reflectSlabMark (NovSpatialTorus l) M.imPart) W
    simpa only [h] using congrArg Neg.neg
      (novTime3SlabMark_novTime3MirrorLinks l M.imPart hw.a_pos hw.hi_lt W)

/-- Translate by `k` time slices along November's native axis. -/
def nativeTimeShift (l : ℕ+) (k : Fin l.val) : YM.Lattice.Site l :=
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  permSite timeAxisPerm.symm (timeShiftSite l k)

private theorem permCfgEquiv_translate_nativeTimeShift (l : ℕ+) (k : Fin l.val)
    (W : YM.Wilson.Config NovSUtwo l) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    permCfgEquiv timeAxisPerm l (YM.Lattice.translate (nativeTimeShift l k) W) =
      YM.Lattice.translate (timeShiftSite l k) (permCfgEquiv timeAxisPerm l W) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  funext ⟨x, μ⟩
  rw [permCfgEquivG_apply, permLink_symm_apply]
  change W (permSite timeAxisPerm.symm x + nativeTimeShift l k, timeAxisPerm.symm μ) =
    permCfgEquiv timeAxisPerm l W (x + timeShiftSite l k, μ)
  rw [permCfgEquivG_apply, permLink_symm_apply, permSite_add]
  rfl

theorem novTime3ComplexSlabMark_translate (l : ℕ+) {w b b' k : ℕ}
    (M : ComplexSlabMark (NovSpatialTorus l) w)
    (hb : b + w < l.val) (hb' : b' + w < l.val) (hk : k < l.val)
    (hmod : (b + k) % l.val = b') (W : YM.Wilson.Config NovSUtwo l) :
    novTime3ComplexSlabMark l b hb M (YM.Lattice.translate (nativeTimeShift l ⟨k, hk⟩) W) =
      novTime3ComplexSlabMark l b' hb' M W := by
  apply Complex.ext
  · change novSlabMark l b hb M.rePart _ = novSlabMark l b' hb' M.rePart _
    rw [permCfgEquiv_translate_nativeTimeShift]
    exact novSlabMark_translate l M.rePart hb hb' hk hmod _
  · change novSlabMark l b hb M.imPart _ = novSlabMark l b' hb' M.imPart _
    rw [permCfgEquiv_translate_nativeTimeShift]
    exact novSlabMark_translate l M.imPart hb hb' hk hmod _

private theorem measurable_word_complexSlabMark (l : ℕ+) {w a : ℕ} (ha : a + w < l.val)
    (M : ComplexSlabMark (NovSpatialTorus l) w) :
    Measurable (novTime3ComplexSlabMark l a ha M) := by
  have hRe := (measurable_novSlabMark l M.rePart ha).comp (permCfgEquiv timeAxisPerm l).measurable
  have hIm := (measurable_novSlabMark l M.imPart ha).comp (permCfgEquiv timeAxisPerm l).measurable
  have heq : novTime3ComplexSlabMark l a ha M = fun W =>
      (novTime3SlabMark l a ha M.rePart W : ℂ) +
        (novTime3SlabMark l a ha M.imPart W : ℂ) * Complex.I := by
    funext W
    apply Complex.ext <;> simp [novTime3ComplexSlabMark]
  rw [heq]
  exact (Complex.continuous_ofReal.measurable.comp hRe).add
    ((Complex.continuous_ofReal.measurable.comp hIm).mul measurable_const)

private theorem exists_wordMark_of_core_eq {G : YM.Gauge} (hG : G = NovSUtwo)
    (D : YM.Family G) (hD : D.Makes) (N p : ℕ) {a w n : ℕ}
    (v : Fin n → D.book.Token) (x : Fin n → YM.Lattice.Site (D.side N p))
    (hw : SeamDisjointWindow (D.side N p) a w)
    (hfit : ∀ i, D.ref (v i).1 ≤ N)
    (he : ∀ i, WindowEnclosesSlab (D.side N p) a w (x i)
      (stencilRadius (D.localSection (v i).1).stencil)) :
    ∃ M : ComplexSlabMark (NovSpatialTorus (D.side N p)) w,
      ∀ W : YM.Wilson.Config G (D.side N p),
        novTime3ComplexSlabMark (D.side N p) a hw.hi_lt M (hG ▸ W) =
          ∏ i, D.O N p (v i).2 (x i) W := by
  subst G
  exact ⟨familyOWordSlabMark hD v x hw hfit he,
    novTime3ComplexSlabMark_familyOWord hD v x hw hfit he⟩

theorem cast_novTime3MirrorLinks {G : YM.Gauge} (hG : G = NovSUtwo)
    {l : ℕ+} (W : YM.Wilson.Config G l) :
    (hG ▸ novTime3MirrorLinks W) = novTime3MirrorLinks (hG ▸ W) := by
  subst G
  rfl

/-- The public reflected finite moment is the exact integral of two native
slab marks on the original Wilson law. The first mark is placed on the
reflected left window and evaluated as its OS adjoint. -/
theorem wilsonFamily_reflected_word_moment_eq_slabMarks {g : YangMills.GaugeGroup}
    (hg : g.core = NovSUtwo) (D : YM.Family g.core) (hD : D.Makes) (N p : ℕ)
    {a b u w n : ℕ} (v : Fin n → D.book.Token)
    (x y : Fin n → YM.Lattice.Site (D.side N p))
    (hfit : ∀ i, D.ref (v i).1 ≤ N)
    (hx : SeamDisjointWindow (D.side N p) a u)
    (hy : SeamDisjointWindow (D.side N p) b w)
    (hex : ∀ i, WindowEnclosesSlab (D.side N p) a u (x i)
      (stencilRadius (D.localSection (v i).1).stencil))
    (hey : ∀ i, WindowEnclosesSlab (D.side N p) b w (y i)
      (stencilRadius (D.localSection (v i).1).stencil)) :
    let L := D.side N p
    ∃ (Mx : ComplexSlabMark (NovSpatialTorus L) u) (My : ComplexSlabMark (NovSpatialTorus L) w),
      (YangMills.wilsonFamily D).finiteMoment N p
        (Fin.addCases (fun i => D.book.reflectedToken YM.timeAxis (v i.rev)) v)
        (Fin.addCases (fun i => YangMills.Wilson.timeMirror (x i.rev)) y) =
      ∫ W : YM.Wilson.Config g.core L,
        novTime3ComplexSlabMark L (L.val - (a + u)) hx.reflected.hi_lt
          (reflectComplexSlabMark (NovSpatialTorus L) Mx) (hg ▸ W) *
        novTime3ComplexSlabMark L b hy.hi_lt My (hg ▸ W)
        ∂(YM.Wilson.law g.core L (D.beta N p)) := by
  obtain ⟨Mx, hMx⟩ := exists_wordMark_of_core_eq hg D hD N p v x hx hfit hex
  obtain ⟨My, hMy⟩ := exists_wordMark_of_core_eq hg D hD N p v y hy hfit hey
  refine ⟨Mx, My, ?_⟩
  refine (wilsonFamily_reflected_word_moment_eq D hD N p v x y hfit).trans ?_
  apply integral_congr_ae
  filter_upwards with W
  have hm := novTime3MirrorLinks_eq_timeMirrorLinks (g := g) W
  rw [← hm, ← star_prod, ← hMx, ← hMy, cast_novTime3MirrorLinks,
    novTime3ComplexSlabMark_reflect_window _ hx]

theorem cast_nativeTimeShift_translate {G : YM.Gauge} (hG : G = NovSUtwo)
    (l : ℕ+) (k : Fin l.val) (W : YM.Wilson.Config G l) :
    (hG ▸ YM.Lattice.translate (nativeTimeShift l k) W) =
      YM.Lattice.translate (nativeTimeShift l k) (hG ▸ W) := by
  subst G
  rfl

theorem real_cyclic_window_pair_eq_nativePair (l : ℕ+) (β : ℝ) {w b c d : ℕ}
    (M : ComplexSlabMark (NovSpatialTorus l) w)
    (hc : c + w < l.val) (hb : b + w < l.val) (hd : w + d + w < l.val)
    (hpos : (w + d + c) % l.val = b) :
    (∫ W, novTime3ComplexSlabMark l c hc (reflectComplexSlabMark (NovSpatialTorus l) M) W *
        novTime3ComplexSlabMark l b hb M W ∂(YM.Wilson.law NovSUtwo l β)).re =
      nativeReflectedComplexSlabPair l β M d hd := by
  let F (W : YM.Wilson.Config NovSUtwo l) :=
    novTime3ComplexSlabMark l 0 (by omega) (reflectComplexSlabMark (NovSpatialTorus l) M) W *
      novTime3ComplexSlabMark l (w + d) hd M W
  have hF : Measurable F :=
    (measurable_word_complexSlabMark l (by omega) _).mul (measurable_word_complexSlabMark l hd M)
  let sh := nativeTimeShift l ⟨c, by omega⟩
  have hmp := YM.Wilson.law_translate (G := NovSUtwo) (n := l) β sh
  have hint : (∫ W, F (YM.Lattice.translate sh W) ∂(YM.Wilson.law NovSUtwo l β)) =
      ∫ W, F W ∂(YM.Wilson.law NovSUtwo l β) := by
    rw [← integral_map hmp.measurable.aemeasurable hF.aestronglyMeasurable, hmp.map_eq]
  have hpoint (W : YM.Wilson.Config NovSUtwo l) :
      F (YM.Lattice.translate sh W) =
        novTime3ComplexSlabMark l c hc (reflectComplexSlabMark (NovSpatialTorus l) M) W *
          novTime3ComplexSlabMark l b hb M W := by
    dsimp only [F, sh]
    rw [novTime3ComplexSlabMark_translate l _ _ hc (by omega)
      (by rw [zero_add, Nat.mod_eq_of_lt (by omega)]),
      novTime3ComplexSlabMark_translate l M hd hb (by omega) hpos]
  simp_rw [hpoint] at hint
  exact congrArg Complex.re hint

/-- A supplied pointwise mark realizes every cyclically compatible reflected translate at
its native periodic transfer lag. The right insertion sites must all be the
literal common time translate of the original word. -/
theorem wilsonFamily_reflected_translates_eq_nativeComplexSlabPair_of_mark {g : YangMills.GaugeGroup}
    (hg : g.core = NovSUtwo) (D : YM.Family g.core) (hD : D.Makes) (N p : ℕ)
    {a w n : ℕ} (v : Fin n → D.book.Token)
    (x : Fin n → YM.Lattice.Site (D.side N p))
    (hfit : ∀ i, D.ref (v i).1 ≤ N)
    (hx : SeamDisjointWindow (D.side N p) a w)
    (M : ComplexSlabMark (NovSpatialTorus (D.side N p)) w)
    (hM : ∀ W : YM.Wilson.Config g.core (D.side N p),
      novTime3ComplexSlabMark (D.side N p) a hx.hi_lt M (hg ▸ W) =
        ∏ i, D.O N p (v i).2 (x i) W) :
    let L := D.side N p
    let c := L.val - (a + w)
      ∀ (d : ℕ) (k : Fin L.val) (hd : w + d + w < L.val),
        (a + k.val) % L.val + w < L.val →
        (w + d + c) % L.val = (a + k.val) % L.val →
      ((YangMills.wilsonFamily D).finiteMoment N p
        (Fin.addCases (motive := fun _ => D.book.Token)
          (fun i => D.book.reflectedToken YM.timeAxis (v i.rev)) v)
        (Fin.addCases (motive := fun _ => YM.Lattice.Site L)
          (fun i => YangMills.Wilson.timeMirror (x i.rev))
          (fun i => x i + nativeTimeShift L k))).re =
      nativeReflectedComplexSlabPair L (D.beta N p) M d hd := by
  intro L c d k hd hb hpos
  let b := (a + k.val) % L.val
  let y (i : Fin n) := x i + nativeTimeShift L k
  have hread (W : YM.Wilson.Config g.core L) :
      (∏ i, D.O N p (v i).2 (y i) W) =
        novTime3ComplexSlabMark L b hb M (hg ▸ W) := by
    have hprod : (∏ i, D.O N p (v i).2 (y i) W) =
        ∏ i, D.O N p (v i).2 (x i) (YM.Lattice.translate (nativeTimeShift L k) W) := by
      apply Finset.prod_congr rfl
      intro i _
      exact (familyO_translation D N p (v i).1 (v i).2 (x i) (nativeTimeShift L k) W).symm
    rw [hprod, ← hM, cast_nativeTimeShift_translate hg]
    exact novTime3ComplexSlabMark_translate L M hx.hi_lt hb k.isLt rfl _
  refine (congrArg Complex.re
    (wilsonFamily_reflected_word_moment_eq D hD N p v x y hfit)).trans ?_
  have hpoint (W : YM.Wilson.Config g.core L) :
      (∏ i, star (D.O N p (v i).2 (x i) (YangMills.Wilson.timeMirrorLinks (g := g) W))) *
        (∏ i, D.O N p (v i).2 (y i) W) =
      novTime3ComplexSlabMark L c hx.reflected.hi_lt
          (reflectComplexSlabMark (NovSpatialTorus L) M) (hg ▸ W) *
        novTime3ComplexSlabMark L b hb M (hg ▸ W) := by
    have hm := novTime3MirrorLinks_eq_timeMirrorLinks (g := g) W
    rw [← hm, ← star_prod, ← hM, hread, cast_novTime3MirrorLinks,
      novTime3ComplexSlabMark_reflect_window _ hx]
  simp_rw [hpoint]
  have aux {G : YM.Gauge} (hG : G = NovSUtwo) :
      (∫ W : YM.Wilson.Config G L,
        novTime3ComplexSlabMark L c hx.reflected.hi_lt
            (reflectComplexSlabMark (NovSpatialTorus L) M) (hG ▸ W) *
          novTime3ComplexSlabMark L b hb M (hG ▸ W) ∂(YM.Wilson.law G L (D.beta N p))).re =
        nativeReflectedComplexSlabPair L (D.beta N p) M d hd := by
    subst G
    exact real_cyclic_window_pair_eq_nativePair L _ M hx.reflected.hi_lt hb hd hpos
  exact aux hg

/-- One fixed mark realizes every cyclically compatible reflected translate at
its native periodic transfer lag. The right insertion sites must all be the
literal common time translate of the original word. -/
theorem wilsonFamily_reflected_translates_eq_nativeComplexSlabPair_with_mark {g : YangMills.GaugeGroup}
    (hg : g.core = NovSUtwo) (D : YM.Family g.core) (hD : D.Makes) (N p : ℕ)
    {a w n : ℕ} (v : Fin n → D.book.Token)
    (x : Fin n → YM.Lattice.Site (D.side N p))
    (hfit : ∀ i, D.ref (v i).1 ≤ N)
    (hx : SeamDisjointWindow (D.side N p) a w)
    (hex : ∀ i, WindowEnclosesSlab (D.side N p) a w (x i)
      (stencilRadius (D.localSection (v i).1).stencil)) :
    let L := D.side N p
    let c := L.val - (a + w)
    ∃ M : ComplexSlabMark (NovSpatialTorus L) w,
      (∀ W : YM.Wilson.Config g.core L,
        novTime3ComplexSlabMark L a hx.hi_lt M (hg ▸ W) =
          ∏ i, D.O N p (v i).2 (x i) W) ∧
      ∀ (d : ℕ) (k : Fin L.val) (hd : w + d + w < L.val),
        (a + k.val) % L.val + w < L.val →
        (w + d + c) % L.val = (a + k.val) % L.val →
      ((YangMills.wilsonFamily D).finiteMoment N p
        (Fin.addCases (motive := fun _ => D.book.Token)
          (fun i => D.book.reflectedToken YM.timeAxis (v i.rev)) v)
        (Fin.addCases (motive := fun _ => YM.Lattice.Site L)
          (fun i => YangMills.Wilson.timeMirror (x i.rev))
          (fun i => x i + nativeTimeShift L k))).re =
      nativeReflectedComplexSlabPair L (D.beta N p) M d hd := by
  obtain ⟨M, hM⟩ := exists_wordMark_of_core_eq hg D hD N p v x hx hfit hex
  exact ⟨M, hM, wilsonFamily_reflected_translates_eq_nativeComplexSlabPair_of_mark
    hg D hD N p v x hfit hx M hM⟩

/-- The reflected translate readout after forgetting the pointwise mark equation. -/
theorem wilsonFamily_reflected_translates_eq_nativeComplexSlabPair {g : YangMills.GaugeGroup}
    (hg : g.core = NovSUtwo) (D : YM.Family g.core) (hD : D.Makes) (N p : ℕ)
    {a w n : ℕ} (v : Fin n → D.book.Token)
    (x : Fin n → YM.Lattice.Site (D.side N p))
    (hfit : ∀ i, D.ref (v i).1 ≤ N)
    (hx : SeamDisjointWindow (D.side N p) a w)
    (hex : ∀ i, WindowEnclosesSlab (D.side N p) a w (x i)
      (stencilRadius (D.localSection (v i).1).stencil)) :
    let L := D.side N p
    let c := L.val - (a + w)
    ∃ M : ComplexSlabMark (NovSpatialTorus L) w,
      ∀ (d : ℕ) (k : Fin L.val) (hd : w + d + w < L.val),
        (a + k.val) % L.val + w < L.val →
        (w + d + c) % L.val = (a + k.val) % L.val →
      ((YangMills.wilsonFamily D).finiteMoment N p
        (Fin.addCases (motive := fun _ => D.book.Token)
          (fun i => D.book.reflectedToken YM.timeAxis (v i.rev)) v)
        (Fin.addCases (motive := fun _ => YM.Lattice.Site L)
          (fun i => YangMills.Wilson.timeMirror (x i.rev))
          (fun i => x i + nativeTimeShift L k))).re =
      nativeReflectedComplexSlabPair L (D.beta N p) M d hd := by
  obtain ⟨M, _, hM⟩ := wilsonFamily_reflected_translates_eq_nativeComplexSlabPair_with_mark
    hg D hD N p v x hfit hx hex
  exact ⟨M, hM⟩

/-- The same mark gives the native ray readout at every index of a finite
matched ray segment whose right word is the indicated common translate. -/
theorem wilsonFamily_reflected_translates_eq_nativeComplexSlabRay {g : YangMills.GaugeGroup}
    (hg : g.core = NovSUtwo) (D : YM.Family g.core) (hD : D.Makes) (N p : ℕ)
    {a w n : ℕ} (v : Fin n → D.book.Token)
    (x : Fin n → YM.Lattice.Site (D.side N p))
    (hfit : ∀ i, D.ref (v i).1 ≤ N)
    (hx : SeamDisjointWindow (D.side N p) a w)
    (hex : ∀ i, WindowEnclosesSlab (D.side N p) a w (x i)
      (stencilRadius (D.localSection (v i).1).stencil))
    (d s K : ℕ) (k : ℕ → Fin (D.side N p).val)
    (hspan : w + (d + K * s) + w < (D.side N p).val)
    (hwin : ∀ r ≤ K, (a + (k r).val) % (D.side N p).val + w < (D.side N p).val)
    (hpos : ∀ r ≤ K, (w + (d + r * s) + ((D.side N p).val - (a + w))) % (D.side N p).val =
      (a + (k r).val) % (D.side N p).val) :
    let L := D.side N p
    ∃ M : ComplexSlabMark (NovSpatialTorus L) w, ∀ r ≤ K,
      ((YangMills.wilsonFamily D).finiteMoment N p
        (Fin.addCases (motive := fun _ => D.book.Token)
          (fun i => D.book.reflectedToken YM.timeAxis (v i.rev)) v)
        (Fin.addCases (motive := fun _ => YM.Lattice.Site L)
          (fun i => YangMills.Wilson.timeMirror (x i.rev))
          (fun i => x i + nativeTimeShift L (k r)))).re =
      nativeComplexSlabRay L (D.beta N p) M d s r := by
  obtain ⟨M, hM⟩ := wilsonFamily_reflected_translates_eq_nativeComplexSlabPair
    hg D hD N p v x hfit hx hex
  refine ⟨M, ?_⟩
  intro r hr
  have hm : r * s ≤ K * s := Nat.mul_le_mul_right s hr
  have hlag : w + (d + r * s) + w < (D.side N p).val := by omega
  exact (hM (d + r * s) (k r) hlag (hwin r hr) (hpos r hr)).trans (by
    simp only [nativeComplexSlabRay, dif_pos hlag])

#print axioms familyOWordSlabMark
#print axioms novTime3ComplexSlabMark_familyOWord
#print axioms novTime3ComplexSlabMark_reflect_window
#print axioms wilsonFamily_reflected_word_moment_eq_slabMarks
#print axioms wilsonFamily_reflected_translates_eq_nativeComplexSlabPair_with_mark
#print axioms wilsonFamily_reflected_translates_eq_nativeComplexSlabPair
#print axioms wilsonFamily_reflected_translates_eq_nativeComplexSlabRay

end

end NovemberBridge
