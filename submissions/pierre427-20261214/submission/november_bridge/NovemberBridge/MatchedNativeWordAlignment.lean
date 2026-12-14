import NovemberBridge.WilsonThermalTransitionWindow
import NovemberBridge.ConstantInsertionObstruction
import YM.TraceExtension.Checks.Colors

/-!
# Matched reflected singleton insertions on the native Wilson slab ray

A fixed native token and a strict positive time anchor admit exactly one
snapped stride for every point of a fixed finite segment. The enclosing
slab width depends only on the token's stencil.
-/

set_option autoImplicit false

namespace NovemberBridge

open Filter
open scoped BigOperators Topology

noncomputable section

variable {g : YangMills.GaugeGroup}

def nativeSingletonReflectedPoints (t : ℝ) : YangMills.Points 2 :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun μ =>
    if μ = YM.timeAxis then (if i = 0 then -t else t) else 0

def nativeSingletonReflectionMask (i : Fin 2) : Bool := decide (i = 0)

def timeAnchor (L : ℕ+) (A : ℕ) : YM.Lattice.Site L :=
  fun μ => if μ = YM.timeAxis then (A : ZMod L.val) else 0

theorem nativeTimeShift_eq_timeAnchor (L : ℕ+) (k : Fin L.val) :
    nativeTimeShift L k = timeAnchor L k.val := by
  haveI : NeZero L.val := ⟨L.ne_zero⟩
  have hcast : ZMod.finEquiv L.val k = (k.val : ZMod L.val) := by
    have aux (m : ℕ) [NeZero m] (j : Fin m) : ZMod.finEquiv m j = (j.val : ZMod m) := by
      cases m with
      | zero => exact j.elim0
      | succ m =>
        apply Fin.ext
        change j.val = ((j.val : ZMod (m + 1))).val
        rw [ZMod.val_natCast_of_lt j.isLt]
    exact aux L.val k
  funext μ
  change (if timeAxisPerm μ = timeAxisPerm YM.timeAxis then
    ZMod.finEquiv L.val k else 0) = _
  simp only [timeAnchor, hcast, timeAxisPerm.injective.eq_iff]

private theorem alignedRayNodes_nativeSingleton (C : YangMills.WilsonFamily g) (N p : ℕ)
    {t step : ℝ} (ht : 0 ≤ t) (hstep : 0 ≤ step) (r : ℕ)
    (hfit : r * ⌈step / C.mesh N⌉₊ < (C.period p * C.denominator N).val) :
    let L := C.period p * C.denominator N
    let A := ⌈t / C.mesh N⌉₊
    let x := timeAnchor L A
    alignedRayNodes C N p (nativeSingletonReflectedPoints t) nativeSingletonReflectionMask step r =
      Fin.addCases (motive := fun _ => YM.Lattice.Site L)
        (fun _ : Fin 1 => YangMills.Wilson.timeMirror x)
        (fun _ : Fin 1 => x + nativeTimeShift L ⟨r * ⌈step / C.mesh N⌉₊, hfit⟩) := by
  have hmesh : 0 ≤ C.mesh N := by unfold YangMills.WilsonFamily.mesh; positivity
  have hA := Int.natCast_ceil_eq_ceil (div_nonneg ht hmesh)
  have hs := Int.natCast_ceil_eq_ceil (div_nonneg hstep hmesh)
  let L := C.period p * C.denominator N
  let A := ⌈t / C.mesh N⌉₊
  let s := ⌈step / C.mesh N⌉₊
  let x := timeAnchor L A
  let q : Fin 2 → YM.Lattice.Site L := Fin.addCases (motive := fun _ => YM.Lattice.Site L)
    (fun _ : Fin 1 => YangMills.Wilson.timeMirror x)
    (fun _ : Fin 1 => x + nativeTimeShift L ⟨r * s, hfit⟩)
  change alignedRayNodes C N p (nativeSingletonReflectedPoints t) nativeSingletonReflectionMask step r = q
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have hq : q 0 = YangMills.Wilson.timeMirror x := Fin.addCases_left (0 : Fin 1)
    rw [hq]
    funext μ
    by_cases hμ : μ = YM.timeAxis
    · subst μ
      simp [alignedRayNodes, alignedRayAddress, nativeSingletonReflectedPoints,
        nativeSingletonReflectionMask, YangMills.Wilson.timeMirror, timeAnchor, YM.Lattice.wrap,
        neg_div, Int.floor_neg, ← hA, x, A]
      change ((-(A : ℤ) : ℤ) : ZMod L.val) = -(A : ZMod L.val)
      rw [Int.cast_neg, Int.cast_natCast]
    · simp [alignedRayNodes, alignedRayAddress, nativeSingletonReflectedPoints,
        nativeSingletonReflectionMask, YangMills.Wilson.timeMirror, timeAnchor, YM.Lattice.wrap, hμ, x]
      exact (Int.cast_zero : ((0 : ℤ) : ZMod L.val) = 0)
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    have hq : q (Fin.succ 0) = x + nativeTimeShift L ⟨r * s, hfit⟩ :=
      Fin.addCases_right (0 : Fin 1)
    rw [hq, nativeTimeShift_eq_timeAnchor]
    funext μ
    by_cases hμ : μ = YM.timeAxis
    · subst μ
      simp [alignedRayNodes, alignedRayAddress, nativeSingletonReflectedPoints,
        nativeSingletonReflectionMask, timeAnchor, YM.Lattice.wrap, ← hA, ← hs, x, A, s]
      change ((↑A + (↑r : ℤ) * ↑s : ℤ) : ZMod L.val) =
        (A : ZMod L.val) + (r : ZMod L.val) * (s : ZMod L.val)
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]
    · simp [alignedRayNodes, alignedRayAddress, nativeSingletonReflectedPoints,
        nativeSingletonReflectionMask, timeAnchor, YM.Lattice.wrap, hμ, x]
      exact (Int.cast_zero : ((0 : ℤ) : ZMod L.val) = 0)

/-- A fixed native token and its reflected partner, in the same order as the
negative and positive time slots of `nativeSingletonReflectedPoints`. -/
def nativeSingletonReflectedTokens (D : YM.Family g.core) (v : D.book.Token) :
    Fin 2 → (YangMills.wilsonFamily D).Token :=
  Fin.addCases (motive := fun _ => D.book.Token)
    (fun _ : Fin 1 => D.book.reflectedToken YM.timeAxis v)
    (fun _ : Fin 1 => v)

/-- A native singleton mark retains its grade cutoff and pointwise complex insertion
in the fitted forward slab. This identifies the mark before a spectral budget is chosen. -/
def NativeSingletonLiteralMark (D : YM.Family g.core) (v : D.book.Token)
    (N p : ℕ) (t : ℝ) (w d : ℕ) (F : ComplexSlabMark (NovSpatialTorus (D.side N p)) w) : Prop :=
  let C := YangMills.wilsonFamily D
  let L := D.side N p
  let A := ⌈t / C.mesh N⌉₊
  let R := max 1 (stencilRadius (D.localSection v.1).stencil)
  w = 2 * R ∧ d = 2 * (A - R) ∧ D.ref v.1 ≤ N ∧
    ∃ (hg : g.core = NovSUtwo) (hw : SeamDisjointWindow L (A - R) w),
      ∀ W : YM.Wilson.Config g.core L,
        novTime3ComplexSlabMark L (A - R) hw.hi_lt F (hg ▸ W) =
          D.O N p v.2 (timeAnchor L A) W

/-- The literal singleton mark on an identified matched Wilson family. -/
def TransportedNativeSingletonLiteralMark (D : YM.Family g.core)
    {C : YangMills.WilsonFamily g} (H : YangMills.wilsonFamily D = C) (v : D.book.Token)
    (N p : ℕ) (t : ℝ) (w d : ℕ)
    (F : ComplexSlabMark (NovSpatialTorus (C.period p * C.denominator N)) w) : Prop := by
  subst C
  exact NativeSingletonLiteralMark D v N p t w d F

/-- A transported literal mark retains its exact width and snapped gap. -/
theorem transported_nativeSingleton_geometry (D : YM.Family g.core)
    {C : YangMills.WilsonFamily g} (H : YangMills.wilsonFamily D = C) (v : D.book.Token)
    {N p w d : ℕ} {t : ℝ}
    {F : ComplexSlabMark (NovSpatialTorus (C.period p * C.denominator N)) w}
    (hmark : TransportedNativeSingletonLiteralMark D H v N p t w d F) :
    let R := max 1 (stencilRadius (D.localSection v.1).stencil)
    w = 2*R ∧ d = 2*(⌈t / C.mesh N⌉₊-R) := by
  subst C
  exact ⟨hmark.1, hmark.2.1⟩

theorem nativeSingleton_reflectedMark_at_anchor
    (D : YM.Family g.core) (hD : D.Makes) (v : D.book.Token) (N p A a w : ℕ)
    (hg : g.core = NovSUtwo) (hw : SeamDisjointWindow (D.side N p) a w)
    (hfit : D.ref v.1 ≤ N) (hA : 2*A < (D.side N p).val) (hgeom : 2*a+w = 2*A)
    (F : ComplexSlabMark (NovSpatialTorus (D.side N p)) w)
    (hF : ∀ W : YM.Wilson.Config g.core (D.side N p),
      novTime3ComplexSlabMark (D.side N p) a hw.hi_lt F (hg ▸ W) =
        D.O N p v.2 (timeAnchor (D.side N p) A) W) :
    ∀ W : YM.Wilson.Config g.core (D.side N p),
      novTime3ComplexSlabMark (D.side N p) a hw.hi_lt
        (reflectComplexSlabMark (NovSpatialTorus (D.side N p)) F) (hg ▸ W) =
        D.O N p (D.book.reflectedToken YM.timeAxis v).2 (timeAnchor (D.side N p) A) W := by
  let L := D.side N p
  let c := L.val - (a+w)
  let x := timeAnchor L A
  let M := reflectComplexSlabMark (NovSpatialTorus L) F
  let shift : Fin L.val := ⟨2*A, hA⟩
  have hmod : (c+2*A) % L.val = a := by
    have hwin := hw.hi_lt
    change a+w < L.val at hwin
    have hc : c+2*A = L.val+a := by dsimp [c]; omega
    rw [hc, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hsite : YangMills.Wilson.timeMirror x + nativeTimeShift L shift = x := by
    rw [nativeTimeShift_eq_timeAnchor]
    funext μ
    by_cases hm : μ = YM.timeAxis
    · simp [x, timeAnchor, YangMills.Wilson.timeMirror, hm, shift, Nat.cast_mul]
      ring
    · simp [x, timeAnchor, YangMills.Wilson.timeMirror, hm]
  intro W
  let W' := YM.Lattice.translate (nativeTimeShift L shift) W
  have hShift : novTime3ComplexSlabMark L c hw.reflected.hi_lt M (hg ▸ W') =
      novTime3ComplexSlabMark L a hw.hi_lt M (hg ▸ W) := by
    dsimp only [W']
    rw [cast_nativeTimeShift_translate hg L shift W]
    exact novTime3ComplexSlabMark_translate L M hw.reflected.hi_lt hw.hi_lt hA hmod _
  have hRead := hF (novTime3MirrorLinks W')
  rw [cast_novTime3MirrorLinks hg W', novTime3MirrorLinks_eq_timeMirrorLinks] at hRead
  refine hShift.symm.trans ((novTime3ComplexSlabMark_reflect_window L hw F (hg ▸ W')).symm.trans
    ((congrArg star hRead).trans ?_))
  rw [← familyO_os_adjoint_reflection D hD hfit v.2 x]
  dsimp only [W']
  rw [familyO_translation, hsite]
  rfl

set_option maxHeartbeats 1200000 in
/-- The OS-reflected singleton mark reads the reflected token at the same
positive reference lag, on the same cutoff and with the same fitted width. -/
theorem nativeSingleton_reflectedMark_reference
    (D : YM.Family g.core) (hD : D.Makes) (v : D.book.Token)
    {N p : ℕ} {t step : ℝ} (ht : 0 ≤ t) (hstep : 0 ≤ step) {w d : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus (D.side N p)) w)
    (hmark : NativeSingletonLiteralMark D v N p t w d F)
    (hL : w + d + w < (D.side N p).val) :
    let C := YangMills.wilsonFamily D
    let L := D.side N p
    let adj := D.book.reflectedToken YM.timeAxis v
    (C.finiteMoment N p (nativeSingletonReflectedTokens D adj)
      (alignedRayNodes C N p (nativeSingletonReflectedPoints t)
        nativeSingletonReflectionMask step 0)).re =
      nativeReflectedComplexSlabPair L (D.beta N p)
        (reflectComplexSlabMark (NovSpatialTorus L) F) d hL := by
  let C := YangMills.wilsonFamily D
  let L := D.side N p
  let A := ⌈t / C.mesh N⌉₊
  let R := max 1 (stencilRadius (D.localSection v.1).stencil)
  let a := A - R
  let c := L.val - (a+w)
  let x := timeAnchor L A
  let adj := D.book.reflectedToken YM.timeAxis v
  let M := reflectComplexSlabMark (NovSpatialTorus L) F
  obtain ⟨hw', hd', hfit, hg, hw, hF⟩ := hmark
  change w = 2*R at hw'
  change d = 2*a at hd'
  change SeamDisjointWindow L a w at hw
  change ∀ W, novTime3ComplexSlabMark L a hw.hi_lt F (hg ▸ W) = D.O N p v.2 x W at hF
  change w + d + w < L.val at hL
  have hA : 2*A < L.val := by
    have ha := hw.a_pos
    dsimp [a] at ha hd'
    omega
  have hgeom : 2*a+w = 2*A := by
    have ha := hw.a_pos
    dsimp [a] at ha ⊢
    omega
  have hM := nativeSingleton_reflectedMark_at_anchor D hD v N p A a w hg hw hfit hA hgeom F hF
  let V : Fin 1 → D.book.Token := fun _ => adj
  let X : Fin 1 → YM.Lattice.Site L := fun _ => x
  have hProd (W : YM.Wilson.Config g.core L) :
      novTime3ComplexSlabMark L a hw.hi_lt M (hg ▸ W) = ∏ i, D.O N p (V i).2 (X i) W := by
    simpa only [Finset.univ_unique, Finset.prod_singleton] using hM W
  have hRef := wilsonFamily_reflected_translates_eq_nativeComplexSlabPair_of_mark
    hg D hD N p V X (fun _ => hfit) hw M hProd
  let z : Fin L.val := ⟨0, L.pos⟩
  have hz : (a+z.val) % L.val = a := by
    change (a+0) % L.val = a
    rw [add_zero, Nat.mod_eq_of_lt (by have := hw.hi_lt; omega)]
  have hwpos : (w+d+c) % L.val = (a+z.val) % L.val := by
    have hh := hw.hi_lt
    have hc : w+d+c = L.val+a := by dsimp [c]; omega
    rw [hc, hz, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have heq := hRef d z hL (by rw [hz]; exact hw.hi_lt) hwpos
  have hNode := alignedRayNodes_nativeSingleton C N p ht hstep 0
    (by change 0 * _ < L.val; simpa only [zero_mul] using L.pos)
  simp only [zero_mul] at hNode
  change alignedRayNodes C N p (nativeSingletonReflectedPoints t)
    nativeSingletonReflectionMask step 0 =
    Fin.addCases (motive := fun _ => YM.Lattice.Site L)
      (fun i => YangMills.Wilson.timeMirror (X i.rev))
      (fun i => X i + nativeTimeShift L z) at hNode
  change (C.finiteMoment N p (nativeSingletonReflectedTokens D adj)
    (alignedRayNodes C N p (nativeSingletonReflectedPoints t)
      nativeSingletonReflectionMask step 0)).re =
    nativeReflectedComplexSlabPair L (D.beta N p) M d hL
  rw [hNode]
  exact heq

/-- Exact finite Wilson-law readout for one native token at a reflected
pair of continuum times. The orbital stride is snapped once for the
entire segment. -/
theorem nativeSingleton_exact_snapped_slabRay_with_mark (hg : g.core = NovSUtwo)
    (D : YM.Family g.core) (hD : D.Makes) (v : D.book.Token)
    (N p K : ℕ) {t step : ℝ} (ht : 0 ≤ t) (hstep : 0 ≤ step)
    (hfit : D.ref v.1 ≤ N)
    (hcut :
      let C := YangMills.wilsonFamily D
      let A := ⌈t / C.mesh N⌉₊
      let s := ⌈step / C.mesh N⌉₊
      let R := max 1 (stencilRadius (D.localSection v.1).stencil)
      R < A ∧ 2 * (A + R) + K * s + 2 ≤ (D.side N p).val) :
    let C := YangMills.wilsonFamily D
    let L := D.side N p
    let s := ⌈step / C.mesh N⌉₊
    ∃ (w d : ℕ) (M : ComplexSlabMark (NovSpatialTorus L) w),
      0 < d ∧ w + (d + K * s) + w + 2 ≤ L.val ∧
      NativeSingletonLiteralMark D v N p t w d M ∧
      ∀ r, w + (d + r * s) + w + 2 ≤ L.val →
        (C.finiteMoment N p (nativeSingletonReflectedTokens D v)
          (alignedRayNodes C N p (nativeSingletonReflectedPoints t)
            nativeSingletonReflectionMask step r)).re =
          nativeComplexSlabRay L (D.beta N p) M d s r := by
  let C := YangMills.wilsonFamily D
  let L := D.side N p
  let A := ⌈t / C.mesh N⌉₊
  let s := ⌈step / C.mesh N⌉₊
  let R₀ := stencilRadius (D.localSection v.1).stencil
  let R := max 1 R₀
  let a := A - R
  let w := 2 * R
  let d := 2 * a
  let k (r : ℕ) : Fin L.val := ⟨(r * s) % L.val, Nat.mod_lt _ L.pos⟩
  let V : Fin 1 → D.book.Token := fun _ => v
  let x : Fin 1 → YM.Lattice.Site L := fun _ => timeAnchor L A
  obtain ⟨hRA, hL⟩ : R < A ∧ 2 * (A + R) + K * s + 2 ≤ L.val := hcut
  have hR : 1 ≤ R := le_max_left _ _
  have hR₀ : R₀ ≤ R := le_max_right _ _
  have hspan : w + (d + K * s) + w + 2 ≤ L.val := by
    dsimp [a, w, d]
    omega
  have hw : SeamDisjointWindow L a w := by
    dsimp [a, w]
    exact ⟨by omega, by omega, by omega⟩
  have hx (i : Fin 1) : WindowEnclosesSlab L a w (x i)
      (stencilRadius (D.localSection (V i).1).stencil) := by
    haveI : NeZero L.val := ⟨L.ne_zero⟩
    have hA : A < L.val := by omega
    have hval : (x i YM.timeAxis).val = A := by
      simp [x, timeAnchor, ZMod.val_natCast_of_lt hA]
    change WindowEnclosesSlab L a w (x i) R₀
    exact ⟨by rw [hval]; dsimp [a]; omega, by rw [hval]; dsimp [a, w]; omega⟩
  obtain ⟨M, hM_literal, hM⟩ := wilsonFamily_reflected_translates_eq_nativeComplexSlabPair_with_mark
    hg D hD N p V x (fun _ => hfit) hw hx
  refine ⟨w, d, M, by dsimp [d, a]; omega, hspan,
    ⟨rfl, rfl, hfit, hg, hw, ?_⟩, ?_⟩
  · intro W
    simpa only [Finset.univ_unique, Finset.prod_singleton] using hM_literal W
  intro r hr
  change w + (d + r * s) + w + 2 ≤ L.val at hr
  have hk : r * s < L.val := by omega
  have hkval : (k r).val = r * s := Nat.mod_eq_of_lt hk
  have hright : a + r * s < L.val := by
    dsimp [d, w, a] at hr ⊢
    omega
  have hwin : (a + (k r).val) % L.val + w < L.val := by
    rw [hkval, Nat.mod_eq_of_lt hright]
    dsimp [d, w, a] at hr ⊢
    omega
  have hpos :
      (w + (d + r * s) + (L.val - (a + w))) % L.val = (a + (k r).val) % L.val := by
    rw [hkval]
    have hh := hw.hi_lt
    have heq : w + (d + r * s) + (L.val - (a + w)) = L.val + (a + r * s) := by
      dsimp [d]
      omega
    rw [heq, Nat.add_mod_left]
  have hlag : w + (d + r * s) + w < L.val := by omega
  have hsite := alignedRayNodes_nativeSingleton C N p ht hstep r hk
  have hK : k r = (⟨r * s, hk⟩ : Fin L.val) := Fin.ext hkval
  have hnode : alignedRayNodes C N p (nativeSingletonReflectedPoints t)
      nativeSingletonReflectionMask step r =
      Fin.addCases (motive := fun _ => YM.Lattice.Site L)
        (fun i => YangMills.Wilson.timeMirror (x i.rev))
        (fun i => x i + nativeTimeShift L (k r)) := by
    rw [hK]
    exact hsite
  have hvalue := hM (d + r * s) (k r) hlag hwin hpos
  change (C.finiteMoment N p (nativeSingletonReflectedTokens D v)
    (Fin.addCases (motive := fun _ => YM.Lattice.Site L)
      (fun i => YangMills.Wilson.timeMirror (x i.rev))
      (fun i => x i + nativeTimeShift L (k r)))).re = _ at hvalue
  refine (congrArg (fun nodes => (C.finiteMoment N p (nativeSingletonReflectedTokens D v) nodes).re)
    hnode).trans ?_
  change _ = nativeComplexSlabRay L (D.beta N p) M d s r
  rw [nativeComplexSlabRay, dif_pos hlag]
  exact hvalue

/-- Exact finite Wilson-law readout for one native token at a reflected
pair of continuum times. The orbital stride is snapped once for the
entire segment. -/
private theorem nativeSingleton_exact_snapped_slabRay (hg : g.core = NovSUtwo)
    (D : YM.Family g.core) (hD : D.Makes) (v : D.book.Token)
    (N p K : ℕ) {t step : ℝ} (ht : 0 ≤ t) (hstep : 0 ≤ step)
    (hfit : D.ref v.1 ≤ N)
    (hcut :
      let C := YangMills.wilsonFamily D
      let A := ⌈t / C.mesh N⌉₊
      let s := ⌈step / C.mesh N⌉₊
      let R := max 1 (stencilRadius (D.localSection v.1).stencil)
      R < A ∧ 2 * (A + R) + K * s + 2 ≤ (D.side N p).val) :
    let C := YangMills.wilsonFamily D
    let L := D.side N p
    let s := ⌈step / C.mesh N⌉₊
    ∃ (w d : ℕ) (M : ComplexSlabMark (NovSpatialTorus L) w),
      0 < d ∧ w + (d + K * s) + w + 2 ≤ L.val ∧
      ∀ r ≤ K,
        (C.finiteMoment N p (nativeSingletonReflectedTokens D v)
          (alignedRayNodes C N p (nativeSingletonReflectedPoints t)
            nativeSingletonReflectionMask step r)).re =
          nativeComplexSlabRay L (D.beta N p) M d s r := by
  obtain ⟨w, d, M, hd, hspan, _, hM⟩ :=
    nativeSingleton_exact_snapped_slabRay_with_mark hg D hD v N p K ht hstep hfit hcut
  refine ⟨w, d, M, hd, hspan, fun r hr => hM r ?_⟩
  have hstride := Nat.mul_le_mul_right (⌈step / (YangMills.wilsonFamily D).mesh N⌉₊) hr
  omega

/-- Exact finite Wilson-law readout with the stride included in the witness. -/
theorem nativeSingleton_exact_slabRay (hg : g.core = NovSUtwo)
    (D : YM.Family g.core) (hD : D.Makes) (v : D.book.Token)
    (N p K : ℕ) {t step : ℝ} (ht : 0 ≤ t) (hstep : 0 ≤ step)
    (hfit : D.ref v.1 ≤ N)
    (hcut :
      let C := YangMills.wilsonFamily D
      let A := ⌈t / C.mesh N⌉₊
      let s := ⌈step / C.mesh N⌉₊
      let R := max 1 (stencilRadius (D.localSection v.1).stencil)
      R < A ∧ 2 * (A + R) + K * s + 2 ≤ (D.side N p).val) :
    let C := YangMills.wilsonFamily D
    let L := D.side N p
    ∃ (w d s : ℕ) (M : ComplexSlabMark (NovSpatialTorus L) w),
      0 < d ∧ w + (d + K * s) + w + 2 ≤ L.val ∧
      ∀ r ≤ K,
        (C.finiteMoment N p (nativeSingletonReflectedTokens D v)
          (alignedRayNodes C N p (nativeSingletonReflectedPoints t)
            nativeSingletonReflectionMask step r)).re =
          nativeComplexSlabRay L (D.beta N p) M d s r := by
  obtain ⟨w, d, M, hd, hspan, hM⟩ :=
    nativeSingleton_exact_snapped_slabRay hg D hD v N p K ht hstep hfit hcut
  exact ⟨w, d, _, M, hd, hspan, hM⟩

/-- The exact seam and width inequalities hold eventually along any given
increasing volume sequence and all sufficiently fine meshes at each period. -/
theorem eventually_nativeSingleton_slab_fits (C : YangMills.WilsonFamily g)
    {volumes : ℕ → ℕ} (hVolumes : StrictMono volumes)
    {t step : ℝ} (ht : 0 < t) (hstep : 0 ≤ step) (R K : ℕ) :
    ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      let A := ⌈t / C.mesh N⌉₊
      let s := ⌈step / C.mesh N⌉₊
      R < A ∧ 2 * (A + R) + K * s + 2 ≤ (C.period (volumes j) * C.denominator N).val := by
  have hPeriod : Tendsto (fun j => ((C.period (volumes j)).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (C.periodStrict.comp hVolumes).tendsto_atTop
  have hDen : Tendsto (fun N => ((C.denominator N).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop
  let buffer : ℝ := 2 * R + K + 4
  filter_upwards [hPeriod.eventually (eventually_gt_atTop (2 * t + K * step + buffer))] with j hj
  filter_upwards [hDen.eventually (eventually_gt_atTop ((R : ℝ) / t))] with N hN
  let D : ℝ := (C.denominator N).val
  have hD : 1 ≤ D := by
    have h := (Nat.cast_le (α := ℝ)).mpr (show 1 ≤ (C.denominator N).val from (C.denominator N).pos)
    simpa only [Nat.cast_one] using h
  have hD0 : 0 < D := by linarith
  have harg (x : ℝ) : x / C.mesh N = x * D := by
    unfold YangMills.WilsonFamily.mesh
    rw [div_inv_eq_mul]
  simp only [harg]
  have hRA : (R : ℝ) < (⌈t * D⌉₊ : ℝ) :=
    ((div_lt_iff₀ ht).mp hN).trans_le (by rw [mul_comm D t]; exact Nat.le_ceil _)
  refine ⟨by exact_mod_cast hRA, ?_⟩
  have hA := Nat.ceil_lt_add_one (mul_nonneg ht.le hD0.le)
  have hs := Nat.ceil_lt_add_one (mul_nonneg hstep hD0.le)
  have hBuf : 0 ≤ buffer := by dsimp [buffer]; positivity
  have hdb : buffer ≤ buffer * D := by nlinarith [mul_nonneg hBuf (sub_nonneg.mpr hD)]
  have hp := mul_lt_mul_of_pos_right hj hD0
  have hss := mul_le_mul_of_nonneg_left hs.le (Nat.cast_nonneg (α := ℝ) K)
  have hreal : 2 * ((⌈t * D⌉₊ : ℝ) + R) + K * (⌈step * D⌉₊ : ℝ) + 2 ≤
      ((C.period (volumes j)).val : ℝ) * D := by
    dsimp [buffer] at hdb hp
    nlinarith
  change _ ≤ (C.period (volumes j)).val * (C.denominator N).val
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  exact hreal

theorem nativeSingleton_ray_separated {t step : ℝ} (ht : 0 < t)
    (hstep : 0 ≤ step) (r : ℕ) :
    reflectedRayPoint (nativeSingletonReflectedPoints t) nativeSingletonReflectionMask step r ∈
      YangMills.WilsonFamily.separated 2 := by
  change Function.Injective (fun i : Fin 2 =>
    (reflectedRayPoint (nativeSingletonReflectedPoints t) nativeSingletonReflectionMask step r) i)
  have hleft :
      reflectedRayPoint (nativeSingletonReflectedPoints t) nativeSingletonReflectionMask step r
        0 YM.timeAxis = -t := by
    simp [reflectedRayPoint, nativeSingletonReflectedPoints, nativeSingletonReflectionMask]
  have hright :
      reflectedRayPoint (nativeSingletonReflectedPoints t) nativeSingletonReflectionMask step r
        1 YM.timeAxis = t + r * step := by
    simp [reflectedRayPoint, nativeSingletonReflectedPoints, nativeSingletonReflectionMask]
  have hne :
      reflectedRayPoint (nativeSingletonReflectedPoints t) nativeSingletonReflectionMask step r 0 ≠
      reflectedRayPoint (nativeSingletonReflectedPoints t) nativeSingletonReflectionMask step r 1 := by
    intro h
    have ht' := congrArg (fun x : YangMills.Spacetime => x YM.timeAxis) h
    rw [hleft, hright] at ht'
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hstep]
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hne hij).elim
  · exact (hne hij.symm).elim
  · rfl

private theorem eventually_nativeSingleton_readout (hg : g.core = NovSUtwo)
    (D : YM.Family g.core) (hD : D.Makes) (v : D.book.Token)
    {C : YangMills.WilsonFamily g} (hC : YangMills.wilsonFamily D = C)
    {volumes : ℕ → ℕ} (hVolumes : StrictMono volumes) (hβ : ∀ N p, 0 ≤ C.beta N p)
    {t step : ℝ} (ht : 0 < t) (hstep : 0 ≤ step) (K : ℕ) :
    ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      let p := volumes j
      let L := C.period p * C.denominator N
      let β := C.beta N p
      3 ≤ L.val ∧ 0 ≤ β ∧
      let s := ⌈step / C.mesh N⌉₊
      ∃ (w d : ℕ) (M : ComplexSlabMark (NovSpatialTorus L) w),
        0 < d ∧ w + (d + K * s) + w + 2 ≤ L.val ∧
        TransportedNativeSingletonLiteralMark D hC v N p t w d M ∧
        ∀ r ≤ K,
          (C.finiteMoment N p (hC ▸ nativeSingletonReflectedTokens D v)
            (alignedRayNodes C N p (nativeSingletonReflectedPoints t)
              nativeSingletonReflectionMask step r)).re =
            nativeComplexSlabRay L β M d s r := by
  subst C
  let R := max 1 (stencilRadius (D.localSection v.1).stencil)
  filter_upwards [eventually_nativeSingleton_slab_fits (YangMills.wilsonFamily D)
    hVolumes ht hstep R K] with j hj
  filter_upwards [hj, eventually_ge_atTop (D.ref v.1)] with N hgeom hN
  have hL : 3 ≤ (D.side N (volumes j)).val := by
    obtain ⟨hA, hB⟩ := hgeom
    change _ ≤ ((YangMills.wilsonFamily D).period (volumes j) *
      (YangMills.wilsonFamily D).denominator N).val
    omega
  obtain ⟨w, d, M, hd, hspan, hmark, hread⟩ :=
    nativeSingleton_exact_snapped_slabRay_with_mark hg D hD v N (volumes j) K
      ht.le hstep hN hgeom
  refine ⟨hL, hβ N (volumes j), w, d, M, hd, hspan, hmark, fun r hr => hread r ?_⟩
  have hstride := Nat.mul_le_mul_right (⌈step / (YangMills.wilsonFamily D).mesh N⌉₊) hr
  omega

/-- On the matched run's own refinement, a native reflected singleton obeys
the first-difference inequality at every nonnegative real physical stride.
The fitted stencil and common slab ray are obtained from the actual mesh
and the original Wilson law. -/
theorem matchedNativeSingleton_firstDiff_le {run : YangMills.Wilson.Construction g}
    (matched : YangMills.PerturbativeMatching.MatchedRun run) (hg : g.core = NovSUtwo)
    (D : YM.Family g.core) (hD : D.Makes) (hC : YangMills.wilsonFamily D = run.family)
    (v : D.book.Token) {periods : ℕ → ℕ} (hPeriods : StrictMono periods)
    {t step : ℝ} (ht : 0 < t) (hstep : 0 ≤ step) (k : ℕ) :
    let actor := (run.refine periods hPeriods).hierarchy
    let word : Fin 2 → run.family.Token := hC ▸ nativeSingletonReflectedTokens D v
    let G (r : ℕ) := (actor.correlation none (actor.project ∘ word)
      (reflectedRayPoint (nativeSingletonReflectedPoints t) nativeSingletonReflectionMask step r)).re
    ((k : ℝ) + 1) * (G k - G (k + 1)) ≤ G 0 := by
  have hβ (N p : ℕ) : 0 ≤ run.family.beta N p := by
    obtain ⟨reference, _, _, h⟩ := matched.trajectory.bare
    obtain ⟨hlo, hhi⟩ := h N p
    linarith
  have hv := hPeriods.comp (run.refine periods hPeriods).increasing
  exact matchedAlignedRay_firstDiff_le matched hPeriods (hC ▸ nativeSingletonReflectedTokens D v)
    (nativeSingletonReflectedPoints t) nativeSingletonReflectionMask step
    (nativeSingleton_ray_separated ht hstep) k
    ((eventually_nativeSingleton_readout hg D hD v hC hv hβ ht hstep (k + 1)).mono
      fun _ hj => hj.mono fun _ ⟨hl, hb, w, d, M, hd, hfit, _, hM⟩ =>
        ⟨hl, hb, w, d, _, M, hd, hfit, hM⟩)

/-- The physical band and its initial weight are fixed before choosing
the horizon. On each admissible cylinder one mark supplies all the returns
and the lower bound at each later sampled separation. -/
def NativeSingletonPersistentBand (run : YangMills.Wilson.Construction g)
    (D : YM.Family g.core) (H : YangMills.wilsonFamily D = run.family)
    (v : D.book.Token) (periods : ℕ → ℕ) (hp : StrictMono periods) (t step : ℝ) (k : ℕ) : Prop :=
  let volume := periods ∘ (run.refine periods hp).indices
  let word : Fin 2 → run.family.Token := H ▸ nativeSingletonReflectedTokens D v
  ∃ E U ε : ℝ, 0 < E ∧ E < U ∧ 0 < ε ∧
    ∀ K : ℕ, k < K → ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      let p := volume j
      let L := run.family.period p * run.family.denominator N
      let mesh := run.family.mesh N
      let s := ⌈step / mesh⌉₊
      ∃ (hβ : 0 ≤ run.family.beta N p) (w d : ℕ) (F : ComplexSlabMark (NovSpatialTorus L) w),
        (∀ r ≤ K, (run.family.finiteMoment N p word
          (alignedRayNodes run.family N p (nativeSingletonReflectedPoints t)
            nativeSingletonReflectionMask step r)).re =
            nativeComplexSlabRay L (run.family.beta N p) F d s r) ∧
        (∀ r, k ≤ r → r < K →
          ε * Real.exp (-(2 * step * ((r-k : ℕ) : ℝ) * U)) ≤
            WilsonThermalTransitionWindow.complexHardForwardDissip L hβ F (d+r*s) s
              (Real.exp (-(mesh*E))) -
            WilsonThermalTransitionWindow.complexHardForwardDissip L hβ F (d+r*s) s
              (Real.exp (-(mesh*U)))) ∧
        3 ≤ L.val ∧ 0 < d ∧ w + (d + K * s) + w + 2 ≤ L.val ∧
        TransportedNativeSingletonLiteralMark D H v N p t w d F ∧
        4 * ε ≤ nativeComplexSlabRay L (run.family.beta N p) F d s k -
          nativeComplexSlabRay L (run.family.beta N p) F d s (k+1)

/-- A strict matched drop gives one physical transition band and one lower
coefficient independent of the final observation index. For each finite
horizon the same mark and partition evaluate the whole ray and retain a
positive lower bound at every later index before the horizon. -/
theorem matchedNativeSingleton_persistent_forward_band {run : YangMills.Wilson.Construction g}
    (matched : YangMills.PerturbativeMatching.MatchedRun run) (hg : g.core = NovSUtwo)
    (D : YM.Family g.core) (hD : D.Makes) (hC : YangMills.wilsonFamily D = run.family)
    (v : D.book.Token) {periods : ℕ → ℕ} (hPeriods : StrictMono periods)
    {t step : ℝ} (ht : 0 < t) (hstep : 0 < step) (k : ℕ) (hk : 0 < k) :
    let choice := run.refine periods hPeriods
    let word : Fin 2 → run.family.Token := hC ▸ nativeSingletonReflectedTokens D v
    let point := reflectedRayPoint (nativeSingletonReflectedPoints t) nativeSingletonReflectionMask step
    let G (r : ℕ) := (choice.hierarchy.correlation none (choice.hierarchy.project ∘ word) (point r)).re
    G (k+1) < G k → NativeSingletonPersistentBand run D hC v periods hPeriods t step k := by
  intro choice word point G hdrop
  let volume := periods ∘ choice.indices
  let P (r j : ℕ) := (YangMills.Wilson.periodValue matched.kernels (volume j) word (point r)).re
  let A (r j N : ℕ) := (run.family.finiteMoment N (volume j) word
    (alignedRayNodes run.family N (volume j) (nativeSingletonReflectedPoints t)
      nativeSingletonReflectionMask step r)).re
  let B₀ := max 1 (G 0 + 1)
  let B := max 1 (G k + 1)
  let δ := (G k - G (k+1))/2
  let τ := 2*step
  let lag := (k : ℝ)*step/2
  let E := δ/(2*τ*B)
  let U := max (E+1) (-Real.log (δ/(4*B₀))/lag)
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hB₀ : 0 < B₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hlag : 0 < lag := by dsimp [lag]; positivity
  have hE : 0 < E := div_pos hδ (by positivity)
  have hEU : E < U := (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_left _ _)
  refine ⟨E, U, δ/4, hE, hEU, by positivity, ?_⟩
  intro K hK
  have hreturns (r : ℕ) :
      (∀ᶠ j in atTop, Tendsto (A r j) atTop (𝓝 (P r j))) ∧
        Tendsto (P r) atTop (𝓝 (G r)) := by
    have hr := matchedAlignedRayPointReturns matched hPeriods word
      (nativeSingletonReflectedPoints t) nativeSingletonReflectionMask step r
      (nativeSingleton_ray_separated ht hstep.le r)
    exact ⟨hr.1.mono (fun _ hj => Complex.continuous_re.continuousAt.tendsto.comp hj),
      Complex.continuous_re.continuousAt.tendsto.comp hr.2⟩
  have hβ (N p : ℕ) : 0 ≤ run.family.beta N p := by
    obtain ⟨reference, _, _, h⟩ := matched.trajectory.bare
    obtain ⟨hlo, hhi⟩ := h N p
    linarith
  have hmesh (N : ℕ) : 0 < run.family.mesh N := by
    unfold YangMills.WilsonFamily.mesh
    positivity
  have hstride : Tendsto
      (fun N => run.family.mesh N * (⌈step / run.family.mesh N⌉₊ : ℝ)) atTop (𝓝 step) := by
    convert latticeTimeShift_ceiling_tendsto run.family step using 1
    funext N
    have heq := Int.natCast_ceil_eq_ceil (div_nonneg hstep.le (hmesh N).le)
    rw [mul_comm, ← heq, Int.cast_natCast]
  have hUpper : G 0 < B₀ := (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_right _ _)
  have hLater : G k < B := (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_right _ _)
  have hDrop : δ < G k - G (k+1) := by dsimp [δ]; linarith
  have hlag' : lag < (k : ℝ)*step := by
    dsimp [lag] at hlag ⊢
    linarith
  have hτstep : step < τ := by dsimp [τ]; linarith
  have hshift := (hstride.const_mul (k : ℝ)).eventually_const_lt hlag'
  have hc := eventually_nativeSingleton_readout hg D hD v hC
    (hPeriods.comp choice.increasing) hβ ht hstep.le K
  filter_upwards [hc, (hreturns 0).1, (hreturns k).1, (hreturns (k+1)).1,
    (hreturns 0).2.eventually_lt_const hUpper, (hreturns k).2.eventually_lt_const hLater,
    ((hreturns k).2.sub (hreturns (k+1)).2).eventually_const_lt hDrop] with j
      hj h0 h1 h2 hj0 hj1 hj2
  filter_upwards [hj, h0.eventually_lt_const hj0, h1.eventually_lt_const hj1,
    (h1.sub h2).eventually_const_lt hj2, hstride.eventually_lt_const hτstep,
    hshift] with N ⟨hl, hb, w, d, F, hd, hfit, hmark, hF⟩ hA0 hA1 hA2 hs ht'
  let s := ⌈step / run.family.mesh N⌉₊
  have hb0 := hF 0 (Nat.zero_le _)
  have hb1 := hF k hK.le
  have hb2 := hF (k+1) (Nat.succ_le_of_lt hK)
  change A 0 j N = _ at hb0
  change A k j N = _ at hb1
  change A (k+1) j N = _ at hb2
  rw [hb0] at hA0
  rw [hb1] at hA1
  rw [hb1, hb2] at hA2
  change w + (d + K*s) + w + 2 ≤ (run.family.period (volume j) *
    run.family.denominator N).val at hfit
  have hspan : 2*w + (d+k*s) + s + 2 ≤ (run.family.period (volume j) *
      run.family.denominator N).val := by
    have hKs : (k+1)*s ≤ K*s := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hK)
    rw [Nat.add_mul, one_mul] at hKs
    omega
  have hshift' : lag ≤ run.family.mesh N * ((k*s : ℕ) : ℝ) := by
    push_cast
    rw [← mul_assoc, mul_comm (run.family.mesh N) (k : ℝ), mul_assoc]
    exact ht'.le
  have hband := WilsonThermalTransitionWindow.nativeComplexSlabRay_forwardBand_ge_quarter_of_observed_bounds
    _ hb hl F hd hspan (hmesh N) hτ hlag hB hB₀ hδ hs.le hshift' hA0.le hA1.le hA2.le
  refine ⟨hb, w, d, F, hF, ?_, hl, hd, hfit, hmark, ?_⟩
  swap
  · linarith only [hA2]
  intro r hr hrK
  have hrs := Nat.mul_le_mul_right s hr
  have hrKs : (r+1)*s ≤ K*s := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hrK)
  rw [Nat.add_mul, one_mul] at hrKs
  have hU : 0 < U := hE.trans hEU
  have hFar := Real.exp_pos (-(run.family.mesh N * U))
  have horder : Real.exp (-(run.family.mesh N * U)) ≤ Real.exp (-(run.family.mesh N * E)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hEU.le (hmesh N).le))
  have hrspan : 2*w + (d+r*s) + s + 2 ≤ (run.family.period (volume j) *
      run.family.denominator N).val := by omega
  have hLater := WilsonThermalTransitionWindow.nativeComplexSlab_forwardBand_ge_later
    _ hb hl F (a := d+k*s) (k := d+r*s) (s := s) (by omega) hrspan hFar.le horder
  have hpow : Real.exp (-(2 * step * ((r-k : ℕ) : ℝ) * U)) ≤
      Real.exp (-(run.family.mesh N * U)) ^ ((d+r*s)-(d+k*s)) := by
    have hsub : (d+r*s)-(d+k*s) = (r-k)*s := by rw [Nat.add_sub_add_left, Nat.sub_mul]
    rw [hsub, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    have hscaled := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs.le
      (Nat.cast_nonneg (α := ℝ) (r-k))) hU.le
    dsimp [τ] at hscaled
    nlinarith only [hscaled]
  calc
    _ ≤ Real.exp (-(run.family.mesh N * U)) ^ ((d+r*s)-(d+k*s)) * (δ/4) := by
      rw [mul_comm (δ/4)]
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hband.2.2 (pow_nonneg hFar.le _)).trans hLater

/-- A strict drop of the matched singleton return supplies a fixed occupied
forward energy band at all sufficiently fine meshes of each sufficiently
late selected period. The band concerns the finite periodic transfer data. -/
theorem matchedNativeSingleton_occupied_physical_band {run : YangMills.Wilson.Construction g}
    (matched : YangMills.PerturbativeMatching.MatchedRun run) (hg : g.core = NovSUtwo)
    (D : YM.Family g.core) (hD : D.Makes) (hC : YangMills.wilsonFamily D = run.family)
    (v : D.book.Token) {periods : ℕ → ℕ} (hPeriods : StrictMono periods)
    {t step : ℝ} (ht : 0 < t) (hstep : 0 < step) (k : ℕ) (hk : 0 < k) :
    let choice := run.refine periods hPeriods
    let volume := periods ∘ choice.indices
    let word : Fin 2 → run.family.Token := hC ▸ nativeSingletonReflectedTokens D v
    let point := reflectedRayPoint (nativeSingletonReflectedPoints t) nativeSingletonReflectionMask step
    let G (r : ℕ) := (choice.hierarchy.correlation none (choice.hierarchy.project ∘ word) (point r)).re
    G (k+1) < G k →
      ∃ E U ε : ℝ, 0 < E ∧ E < U ∧ 0 < ε ∧
        ∀ᶠ j in atTop, ∀ᶠ N in atTop,
          let p := volume j
          let L := run.family.period p * run.family.denominator N
          let mesh := run.family.mesh N
          let s := ⌈step / mesh⌉₊
          ∃ (hβ : 0 ≤ run.family.beta N p) (w d : ℕ) (F : ComplexSlabMark (NovSpatialTorus L) w),
            (∀ r ≤ k+1, (run.family.finiteMoment N p word
              (alignedRayNodes run.family N p (nativeSingletonReflectedPoints t)
                nativeSingletonReflectionMask step r)).re =
                nativeComplexSlabRay L (run.family.beta N p) F d s r) ∧
            ε ≤ WilsonThermalTransitionWindow.complexHardForwardDissip L hβ F (d+k*s) s
                (Real.exp (-(mesh*E))) -
              WilsonThermalTransitionWindow.complexHardForwardDissip L hβ F (d+k*s) s
                (Real.exp (-(mesh*U))) := by
  intro choice volume word point G hdrop
  obtain ⟨E, U, ε, hE, hEU, hε, h⟩ :=
    matchedNativeSingleton_persistent_forward_band matched hg D hD hC v hPeriods ht hstep k hk hdrop
  refine ⟨E, U, ε, hE, hEU, hε, ?_⟩
  refine (h (k+1) (Nat.lt_succ_self k)).mono fun j hj => hj.mono fun N ⟨hb, w, d, F, hread, hband, _⟩ =>
    ⟨hb, w, d, F, hread, ?_⟩
  have h₀ := hband k le_rfl (Nat.lt_succ_self k)
  simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one] at h₀
  exact h₀

private theorem exists_nonconstant_gradeFour_basis {G : YM.Gauge} [Nontrivial G.Color]
    (D : YM.Family G) (hD : D.Makes) {N p : ℕ} (hfit : D.ref 4 ≤ N)
    (x : YM.Lattice.Site (D.side N p)) :
    ∃ i : (D.labels.level 4).Index, ∃ U V : YM.Wilson.Config G (D.side N p),
      D.O N p (Pi.single i 1) x U ≠ D.O N p (Pi.single i 1) x V := by
  classical
  by_contra h
  push Not at h
  let v := bareMagCurvSqCoeff D N p
  have hv : ∑ i : (D.labels.level 4).Index, v i • (Pi.single i 1 : D.label 4) = v := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne (Ne.symm hji)]
    · simp
  obtain ⟨U, V, hUV⟩ := familyO_magCurvSq_nonconstant D hD hfit x
  apply hUV
  let L : D.label 4 →ₗ[ℂ] (YM.Wilson.Config G (D.side N p) → ℂ) :=
    IsLinearMap.mk' _ (D.linearO N p 4 x)
  change L v U = L v V
  rw [← hv]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg (v i • ·) (h i U V)

/-- The magnetic stencil forces at least one fixed grade-four native basis
token to be nonconstant on cofinal cutoffs inside cofinal periods. The finite
basis is chosen once and its coefficients do not vary with cutoff or volume. -/
theorem exists_fixed_gradeFour_basis_nonconstant_frequently {G : YM.Gauge} [Nontrivial G.Color]
    (D : YM.Family G) (hD : D.Makes) (volumes : ℕ → ℕ) :
    ∃ i : (D.labels.level 4).Index, ∃ᶠ j in atTop, ∃ᶠ N in atTop,
      ∃ U V : YM.Wilson.Config G (D.side N (volumes j)),
        D.O N (volumes j) (Pi.single i 1) 0 U ≠ D.O N (volumes j) (Pi.single i 1) 0 V := by
  apply frequently_exists.mp
  apply Eventually.frequently
  apply Eventually.of_forall
  intro j
  apply frequently_exists.mp
  apply Eventually.frequently
  exact (eventually_ge_atTop (D.ref 4)).mono fun N hN =>
    exists_nonconstant_gradeFour_basis D hD (p := volumes j) hN 0

/-- One fixed grade-four token of the matched native family has nonconstant
finite Wilson insertions at arbitrarily fine cutoffs in arbitrarily late
chosen periods. Its reflected first differences pass to that same chosen
continuum refinement at every nonnegative real stride. -/
theorem matchedNativeGradeFour_nonconstant_cutoffs_firstDiff {run : YangMills.Wilson.Construction g}
    (matched : YangMills.PerturbativeMatching.MatchedRun run) (hg : g.core = NovSUtwo)
    {periods : ℕ → ℕ} (hPeriods : StrictMono periods) :
    let choice := run.refine periods hPeriods
    let volumes := periods ∘ choice.indices
    ∃ (D : YM.Family g.core) (hC : YangMills.wilsonFamily D = run.family),
    ∃ i : (D.labels.level 4).Index,
      (∃ᶠ j in atTop, ∃ᶠ N in atTop, ∃ U V : YM.Wilson.Config g.core (D.side N (volumes j)),
        D.O N (volumes j) (Pi.single i 1) 0 U ≠ D.O N (volumes j) (Pi.single i 1) 0 V) ∧
      ∀ {t step : ℝ}, 0 < t → 0 ≤ step → ∀ k : ℕ,
        let word : Fin 2 → run.family.Token := hC ▸ nativeSingletonReflectedTokens D ⟨4, Pi.single i 1⟩
        let G (r : ℕ) := (choice.hierarchy.correlation none (choice.hierarchy.project ∘ word)
          (reflectedRayPoint (nativeSingletonReflectedPoints t) nativeSingletonReflectionMask step r)).re
        ((k : ℝ) + 1) * (G k - G (k + 1)) ≤ G 0 := by
  obtain ⟨D, hC, hD, _⟩ := matched.admissible
  have hSimple : g.core.Simple := by
    rw [hg]
    exact YM.Trace.Col.duo
  letI : Nontrivial g.core.Color := hSimple.nontrivial_color
  obtain ⟨i, hi⟩ := exists_fixed_gradeFour_basis_nonconstant_frequently D hD
    (periods ∘ (run.refine periods hPeriods).indices)
  exact ⟨D, hC, i, hi, fun ht hs k => matchedNativeSingleton_firstDiff_le matched hg D hD hC
    ⟨4, Pi.single i 1⟩ hPeriods ht hs k⟩

section TraceSignal

open Set YangMills

private theorem coefficientNorm_le_in_reference_frame {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) (B : Maxwell.Reference g) (frame : B.sector 4 ≃ₗ[ℂ] T.Field 4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : B.sector 4, Matching.coefficientNorm v ≤ K * ‖frame v‖ := by
  classical
  let b := Module.finBasis ℂ (T.Field 4)
  let s := Finset.univ.biUnion (fun i => ((frame.symm (b i)).val).support)
  let L (m : B.toCoordinates.Key →₀ ℕ) : T.Field 4 →L[ℂ] ℂ :=
    ((MvPolynomial.lcoeff ℂ m).comp ((B.sector 4).subtype.comp
      frame.symm.toLinearMap)).toContinuousLinearMap
  refine ⟨∑ m ∈ s, ‖L m‖, Finset.sum_nonneg (fun _ _ => norm_nonneg _), fun v => ?_⟩
  have hsub : v.val.support ⊆ s := by
    intro m hm
    by_contra hms
    have hz (i : Fin (Module.finrank ℂ (T.Field 4))) :
        MvPolynomial.coeff m (frame.symm (b i)).val = 0 :=
      MvPolynomial.notMem_support_iff.mp (fun hh =>
        hms (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hh⟩))
    have hrepr : (∑ i, b.repr (frame v) i • b i) = frame v := b.sum_repr _
    have hp : v = ∑ i, b.repr (frame v) i • frame.symm (b i) := by
      apply frame.injective
      simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
      exact hrepr.symm
    apply (MvPolynomial.mem_support_iff.mp hm)
    rw [hp]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_smul, hz, smul_zero, Finset.sum_const_zero]
  unfold Matching.coefficientNorm
  have hsum := Finset.sum_subset (f := fun m => ‖MvPolynomial.coeff m v.val‖) hsub
    (fun m _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero])
  rw [hsum, Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ => ?_
  have hL : L m (frame v) = MvPolynomial.coeff m v.val := by
    change MvPolynomial.coeff m (frame.symm (frame v)).val = _
    rw [frame.symm_apply_apply]
  rw [← hL]
  exact (L m).le_opNorm (frame v)

private theorem timePair_smul_one (r : ℝ) :
    r • (Hierarchy.timePair 1) = Hierarchy.timePair r := by
  ext i μ
  fin_cases i <;> fin_cases μ <;>
    simp [Hierarchy.timePair, Fin.snoc, Fin.append, Fin.addCases] <;> ring

private theorem split_cutoff_log_scale_tendsto :
    Tendsto (fun r : ℝ => r * (Real.log r⁻¹)^2) (𝓝[>] 0) (𝓝 0) := by
  have h := (_root_.tendsto_log_mul_rpow_nhdsGT_zero (r := (1/2 : ℝ)) (by norm_num)).pow 2
  rw [zero_pow (two_ne_zero)] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hrpos : 0 < r := hr
  have hs : (r ^ (1/2 : ℝ))^2 = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrpos.le]
    norm_num
  rw [mul_pow, hs, Real.log_inv, neg_sq, mul_comm]

variable {run : Wilson.Construction g}

/-- The published perturbative phase agreement moves the leading short-distance
trace coefficient to the Wilson mixture. The inverse-frame loss at both
grade-four slots is absorbed by the available positive phase exponent. -/
theorem matched_unselectedCenteredTrace_shortDistance
    (matched : PerturbativeMatching.MatchedRun run) (periods : ℕ → ℕ) (hp : StrictMono periods) :
    let T := (run.refine periods hp).hierarchy
    Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) •
      T.correlation none (fun _ : Fin 2 => ⟨4, T.centeredTrace⟩) (Hierarchy.timePair r))
      (𝓝[>] 0) (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ)) := by
  let T := (run.refine periods hp).hierarchy
  let A := matched.refinement periods hp
  let d := fun _ : Fin 2 => (4 : ℕ)
  let x := Hierarchy.timePair 1
  let h := T.centeredTrace
  let v (r : ℝ) := (A.measurement.frame r 4).symm h
  let scale := fun r : ℝ => r^8 * (Real.log r⁻¹)^2
  let U := fun r : ℝ => T.correlation none (fun _ : Fin 2 => ⟨4,h⟩) (Hierarchy.timePair r)
  let V := fun r : ℝ => T.traceTwo r
  obtain ⟨K, hK, hnorm⟩ := coefficientNorm_le_in_reference_frame T (maxwellReference g)
    (A.scaling.frame 0 4)
  obtain ⟨L, hL, hframe⟩ := A.frameBounds.inverse 4 1 zero_lt_one
  let m := K * L * ‖h‖
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hx : ({x} : Set (Points 2)) ⊆ WilsonFamily.separated 2 :=
    Set.singleton_subset_iff.mpr (ConstantInsertionObstruction.timePair_separated one_ne_zero)
  have hagree := A.correlations.phaseAgreement 2 0 d {x} isCompact_singleton hx
    3 (by norm_num) (by norm_num)
  have hsmall : Tendsto (fun r => scale r • (U r - V r)) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hlim := split_cutoff_log_scale_tendsto.const_mul (m^2)
    rw [mul_zero] at hlim
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin, hframe, hagree] with r hr hframe hζ
    have hrpos : 0 < r := hr
    have hpv : Matching.coefficientNorm (v r) ≤ m / r^5 := by
      refine (hnorm (v r)).trans ?_
      have h1 := mul_le_mul_of_nonneg_left (hframe h) hK
      change K * ‖A.scaling.frame 0 4 ((A.measurement.frame r 4).symm h)‖ ≤ _ at h1
      apply h1.trans
      push_cast
      rw [show (-(4 : ℝ) - 1) = -(5 : ℝ) by norm_num, Real.rpow_neg hrpos.le]
      rw [show r ^ (5 : ℝ) = r^5 by exact Real.rpow_natCast r 5]
      dsimp [m]
      ring_nf
      exact le_rfl
    have hb := hζ none (some T.selected) 0 (fun _ => v r) x (by simp)
    dsimp only at hb
    rw [norm_iteratedFDeriv_zero] at hb
    change ‖PerturbativeMatching.measuredCorrelation A.measurement none 0
      (fun _ : Fin 2 => (⟨4,v r⟩ : _)) r x -
      PerturbativeMatching.measuredCorrelation A.measurement (some T.selected) 0
      (fun _ : Fin 2 => (⟨4,v r⟩ : _)) r x‖ ≤ _ at hb
    simp only [PerturbativeMatching.measuredCorrelation, zero_add] at hb
    rw [show A.measurement.inputs r (fun _ : Fin 2 => ⟨4,v r⟩) =
        (fun _ : Fin 2 => (⟨4,h⟩ : T.Tag)) by
      funext i
      change Sigma.mk 4 ((A.measurement.frame r 4) (v r)) = _
      rw [LinearEquiv.apply_symm_apply]] at hb
    change ‖T.correlation none (fun _ : Fin 2 => ⟨4,h⟩) (r • x) -
      T.correlation (some T.selected) (fun _ : Fin 2 => ⟨4,h⟩) (r • x)‖ ≤ _ at hb
    dsimp [x] at hb
    rw [timePair_smul_one] at hb
    change ‖U r - V r‖ ≤ r ^ (3 : ℝ) * ∏ i : Fin 2, Matching.coefficientNorm (v r) at hb
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb
    have hr3 : r ^ (3 : ℝ) = r^3 := Real.rpow_natCast r 3
    rw [hr3] at hb
    have hbound := hb.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Matching.coefficientNorm_nonneg _) hpv 2) (by positivity))
    have hscale : 0 ≤ scale r := by dsimp [scale]; positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale]
    refine (mul_le_mul_of_nonneg_left hbound hscale).trans_eq ?_
    dsimp [scale]
    field_simp
  have hsum := hsmall.add A.continuum.trace.shortDistance
  simp only [zero_add] at hsum
  change Tendsto (fun r => scale r • U r) _ _
  refine hsum.congr fun r => ?_
  change scale r • (U r - V r) + scale r • V r = scale r • U r
  rw [← smul_add, sub_add_cancel]


private theorem matched_unselectedCenteredTrace_exists_drop
    (matched : PerturbativeMatching.MatchedRun run) (periods : ℕ → ℕ) (hp : StrictMono periods) :
    let T := (run.refine periods hp).hierarchy
    let U (r : ℝ) :=
      (T.correlation none (fun _ : Fin 2 => ⟨4, T.centeredTrace⟩) (Hierarchy.timePair r)).re
    ∃ r ∈ Ioo (0 : ℝ) 1, U 1 < U r := by
  intro T U
  by_contra! h
  let scale (r : ℝ) := r^8 * (Real.log r⁻¹)^2
  have hlim : Tendsto (fun r => scale r * U r) (𝓝[>] 0)
      (𝓝 (3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4)) := by
    have hre := Complex.continuous_re.continuousAt.tendsto.comp
      (matched_unselectedCenteredTrace_shortDistance matched periods hp)
    simpa only [scale, U, Function.comp_def, Complex.smul_re, smul_eq_mul, Complex.ofReal_re, T] using hre
  have hc : Tendsto (fun r => scale r * U 1) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, scale] using ConstantInsertionObstruction.scale_tendsto.mul_const (U 1)
  apply (matched.refinement periods hp).continuum.trace.amplitudePositive.not_ge
  refine le_of_tendsto_of_tendsto hlim hc ?_
  have hlt : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hlt] with r hr hr1
  exact mul_le_mul_of_nonneg_left (h r ⟨hr, hr1⟩) (by dsimp [scale]; positivity)

private theorem tokenTransport_roundTrip {C E : WilsonFamily g} (H : C = E) (v : E.Token) :
    (H ▸ cast (congrArg WilsonFamily.Token H.symm) v : E.Token) = v := by
  cases H
  rfl

private theorem nativeCoordinate_project_grade {C : WilsonFamily g} (D : YM.Family g.core)
    (H : YangMills.wilsonFamily D = C) (data : Wilson.WilsonData (maxwellReference g) C)
    (coords : PerturbativeMatching.NativeCoordinates D (H.symm ▸ data))
    (T : Hierarchy C) (adjoints : data.AdjointOn T)
    (v : (YangMills.wilsonFamily D).Token) : (T.project (H ▸ v)).1 = v.1 := by
  subst C
  obtain ⟨width, hraw⟩ := coords
  rcases v with ⟨d,u⟩
  let w : Wilson.RawSpace (data.raw.width d) := fun i => u (Fin.cast (width d) i)
  have he : data.raw.token ⟨d,w⟩ = ⟨d,u⟩ := by
    rw [hraw]
    congr 1
  obtain ⟨π, hπ⟩ := adjoints.quotient d
  change (T.project (⟨d,u⟩ : D.book.Token)).1 = d
  rw [← he, hπ]

private theorem nativeReflect_moment_eq_star {C : WilsonFamily g} (D : YM.Family g.core)
    (H : YangMills.wilsonFamily D = C) (hD : D.Makes)
    (data : Wilson.WilsonData (maxwellReference g) C) (v : (YangMills.wilsonFamily D).Token) :
    ∀ᶠ N in atTop, ∀ (m : ℕ) (z : Fin 2 → YangMills.Site (C.period m * C.denominator N)),
      C.finiteMoment N m (H ▸ nativeSingletonReflectedTokens D v) z =
      C.finiteMoment N m (Fin.cons (data.starToken (H ▸ v)) (fun _ : Fin 1 => H ▸ v)) z := by
  subst C
  have href := data.reflection v
  filter_upwards [href, eventually_ge_atTop (D.ref v.1)] with N hstar hfit
  intro m z
  unfold WilsonFamily.finiteMoment
  congr 1
  funext U
  apply Finset.prod_congr rfl
  intro i _
  fin_cases i
  · let y := YangMills.Wilson.timeMirror (z 0)
    have hy : YangMills.Wilson.timeMirror y = z 0 := by
      funext μ
      by_cases hm : μ = YM.timeAxis
      · simpa only [y, YangMills.Wilson.timeMirror, if_pos hm] using (neg_neg (z 0 μ))
      · simp only [y, YangMills.Wilson.timeMirror, if_neg hm]
    change (YangMills.wilsonFamily D).insertion N m (D.book.reflectedToken YM.timeAxis v) (z 0) U =
      (YangMills.wilsonFamily D).insertion N m (data.starToken v) (z 0) U
    rw [← hy, hstar m y U]
    exact familyO_os_adjoint_reflection D hD hfit v.2 y U
  · rfl

private theorem matchedNativeSingleton_eq_centeredTrace_pair
    (matched : PerturbativeMatching.MatchedRun run)
    {periods : ℕ → ℕ} (hp : StrictMono periods)
    (D : YM.Family g.core) (H : YangMills.wilsonFamily D = run.family) (hD : D.Makes)
    (v : (YangMills.wilsonFamily D).Token)
    (hproject : let T := (run.refine periods hp).hierarchy
      T.project (H ▸ v) = ⟨4, T.centeredTrace⟩)
    {r : ℝ} (hr : r ≠ 0) :
    let T := (run.refine periods hp).hierarchy
    let word : Fin 2 → run.family.Token := H ▸ nativeSingletonReflectedTokens D v
    T.correlation none (T.project ∘ word) (Hierarchy.timePair r) =
      T.correlation none (fun _ : Fin 2 => ⟨4, T.centeredTrace⟩) (Hierarchy.timePair r) := by
  intro T t
  let volume := periods ∘ (run.refine periods hp).indices
  let hlim := (matched.refinement periods hp).continuum
  let tstar : Fin 2 → run.family.Token := Fin.cons (matched.lattice.starToken (H ▸ v))
    (fun _ : Fin 1 => H ▸ v)
  have hf := nativeReflect_moment_eq_star D H hD matched.lattice v
  have hz := ConstantInsertionObstruction.timePair_separated hr
  obtain ⟨hInner, hOuter⟩ := matchedRoundedPointReturns matched hp t hz
  obtain ⟨hInner', hOuter'⟩ := matchedRoundedPointReturns matched hp tstar hz
  have hout : ∀ᶠ j in atTop,
      Wilson.periodValue matched.kernels (volume j) t (Hierarchy.timePair r) =
        Wilson.periodValue matched.kernels (volume j) tstar (Hierarchy.timePair r) := by
    filter_upwards [hInner, hInner'] with j hj hj'
    exact tendsto_nhds_unique (hj.congr' (hf.mono fun N hN =>
      hN (volume j) (roundedPointNodes run.family N (volume j) (Hierarchy.timePair r)))) hj'
  have hEq := tendsto_nhds_unique (hOuter.congr' hout) hOuter'
  obtain ⟨phases⟩ := hlim.vacuumSectors
  have hSelf : T.theory.adjointLabel (T.toLabel 4 T.centeredTrace) = T.toLabel 4 T.centeredTrace := by
    rw [← (phases.source T.selected).commonAdjoint]
    exact (phases.source T.selected).centeredAdjoint
  have hlabel : Wilson.WilsonData.physicalLabel T (H ▸ v) = T.toLabel 4 T.centeredTrace := by
    change (fun a : T.Tag => T.toLabel a.1 a.2) (T.project (H ▸ v)) = _
    rw [hproject]
  rw [hEq]
  obtain ⟨M, hM⟩ := hlim.fieldSpace.multilinear none 2 (Hierarchy.timePair r) hz
  rw [hM, hM]
  congr 1
  funext i
  fin_cases i
  · change Wilson.WilsonData.physicalLabel T (matched.lattice.starToken (H ▸ v)) = _
    rw [hlim.adjoints.respects, hlabel, hSelf]
  · exact hlabel

private theorem matched_nativeGradeFourTrace_positive_firstDiff_witness
    (matched : PerturbativeMatching.MatchedRun run) (periods : ℕ → ℕ) (hp : StrictMono periods) :
    let choice := run.refine periods hp
    let volume := periods ∘ choice.indices
    ∃ (D : YM.Family g.core) (H : YangMills.wilsonFamily D = run.family)
      (v : (YangMills.wilsonFamily D).Token), D.Makes ∧ v.1 = 4 ∧
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ ε > 0,
      let t : Fin 2 → run.family.Token := H ▸ nativeSingletonReflectedTokens D v
      let A (r : ℝ) := (choice.hierarchy.correlation none (choice.hierarchy.project ∘ t)
        (Hierarchy.timePair r)).re
      choice.hierarchy.project (H ▸ v) = ⟨4, choice.hierarchy.centeredTrace⟩ ∧
      ε ≤ A r - A 1 ∧
      ∀ᶠ j in atTop, ∀ᶠ N in atTop,
        ε ≤ (run.family.finiteMoment N (volume j) t
            (roundedPointNodes run.family N (volume j) (Hierarchy.timePair r))).re -
          (run.family.finiteMoment N (volume j) t
            (roundedPointNodes run.family N (volume j) (Hierarchy.timePair 1))).re := by
  intro choice volume
  let T := choice.hierarchy
  let hlim := (matched.refinement periods hp).continuum
  obtain ⟨D, H, hD, coords⟩ := matched.admissible
  obtain ⟨p, hpv⟩ := hlim.adjoints.covers ⟨4,T.centeredTrace⟩
  let v : (YangMills.wilsonFamily D).Token := cast (congrArg WilsonFamily.Token H.symm) p
  have hpv' : T.project (H ▸ v) = ⟨4,T.centeredTrace⟩ := by
    change T.project (H ▸ cast (congrArg WilsonFamily.Token H.symm) p) = _
    rw [tokenTransport_roundTrip]
    exact hpv
  have hgrade := nativeCoordinate_project_grade D H matched.lattice coords T hlim.adjoints v
  rw [hpv'] at hgrade
  let t : Fin 2 → run.family.Token := H ▸ nativeSingletonReflectedTokens D v
  let U (r : ℝ) := T.correlation none (fun _ : Fin 2 => ⟨4,T.centeredTrace⟩) (Hierarchy.timePair r)
  have hcorr (r : ℝ) (hr : r ≠ 0) :
      T.correlation none (T.project ∘ t) (Hierarchy.timePair r) = U r :=
    matchedNativeSingleton_eq_centeredTrace_pair matched hp D H hD v hpv' hr
  obtain ⟨r, hr, hdrop⟩ := matched_unselectedCenteredTrace_exists_drop matched periods hp
  let ε := ((U r).re - (U 1).re)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  refine ⟨D, H, v, hD, hgrade.symm, r, hr, ε, hε, hpv', ?_, ?_⟩
  · change ε ≤ (T.correlation none (T.project ∘ t) (Hierarchy.timePair r)).re -
      (T.correlation none (T.project ∘ t) (Hierarchy.timePair 1)).re
    rw [hcorr r hr.1.ne', hcorr 1 one_ne_zero]
    dsimp [ε]
    linarith
  obtain ⟨hIn, hOut⟩ := matchedRoundedPointReturns matched hp t
    (ConstantInsertionObstruction.timePair_separated hr.1.ne')
  obtain ⟨hIn', hOut'⟩ := matchedRoundedPointReturns matched hp t
    (ConstantInsertionObstruction.timePair_separated one_ne_zero)
  change Tendsto _ atTop (𝓝 (T.correlation none (T.project ∘ t) (Hierarchy.timePair r))) at hOut
  change Tendsto _ atTop (𝓝 (T.correlation none (T.project ∘ t) (Hierarchy.timePair 1))) at hOut'
  rw [hcorr r hr.1.ne'] at hOut
  rw [hcorr 1 one_ne_zero] at hOut'
  have hOuter := (Complex.continuous_re.continuousAt.tendsto.comp hOut).sub
    (Complex.continuous_re.continuousAt.tendsto.comp hOut')
  have he : ε < (U r).re - (U 1).re := by dsimp [ε]; linarith
  filter_upwards [hIn, hIn', hOuter.eventually_const_lt he] with j hj hj' hjlt
  have hmesh := (Complex.continuous_re.continuousAt.tendsto.comp hj).sub
    (Complex.continuous_re.continuousAt.tendsto.comp hj')
  exact (hmesh.eventually_const_lt hjlt).mono fun _ hN => hN.le

/-- A fixed actual native grade-four token realizes the centered trace.
The same strict physical first difference is present in the Wilson mixture
and, with a positive uniform margin, at both literal rounded separations on
all sufficiently fine meshes of sufficiently late selected periods. -/
theorem matched_nativeGradeFourTrace_positive_firstDiff
    (matched : PerturbativeMatching.MatchedRun run) (periods : ℕ → ℕ) (hp : StrictMono periods) :
    let choice := run.refine periods hp
    let volume := periods ∘ choice.indices
    ∃ (D : YM.Family g.core) (H : YangMills.wilsonFamily D = run.family)
      (v : (YangMills.wilsonFamily D).Token), v.1 = 4 ∧
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ ε > 0,
      let t : Fin 2 → run.family.Token := H ▸ nativeSingletonReflectedTokens D v
      let A (r : ℝ) := (choice.hierarchy.correlation none (choice.hierarchy.project ∘ t)
        (Hierarchy.timePair r)).re
      choice.hierarchy.project (H ▸ v) = ⟨4, choice.hierarchy.centeredTrace⟩ ∧
      ε ≤ A r - A 1 ∧
      ∀ᶠ j in atTop, ∀ᶠ N in atTop,
        ε ≤ (run.family.finiteMoment N (volume j) t
            (roundedPointNodes run.family N (volume j) (Hierarchy.timePair r))).re -
          (run.family.finiteMoment N (volume j) t
            (roundedPointNodes run.family N (volume j) (Hierarchy.timePair 1))).re := by
  obtain ⟨D, H, v, _, hgrade, rest⟩ :=
    matched_nativeGradeFourTrace_positive_firstDiff_witness matched periods hp
  exact ⟨D, H, v, hgrade, rest⟩


open MeasureTheory

private theorem nativeFiniteMoment_translate {C : WilsonFamily g} (D : YM.Family g.core)
    (H : YangMills.wilsonFamily D = C)
    (N m : ℕ) {n : ℕ} (v : Fin n → C.Token)
    (x : Fin n → Site (C.period m * C.denominator N))
    (b : Site (C.period m * C.denominator N)) :
    C.finiteMoment N m v (fun i => x i + b) = C.finiteMoment N m v x := by
  subst C
  rw [YangMills.moment_eq, YangMills.moment_eq, D.num, D.num]
  let F (U : YM.Wilson.Config g.core (D.side N m)) :=
    ∏ i, D.O N m (v i).2 (x i) U
  have hF : Measurable F := Finset.measurable_prod _ fun i _ =>
    (D.continuousO N m (v i).1 (v i).2 (x i)).measurable
  have hmp := YM.Wilson.law_translate (G := g.core) (n := D.side N m) (D.beta N m) b
  change (∫ U : YM.Wilson.Config g.core (D.side N m),
    (∏ i, D.O N m (v i).2 (x i + b) U) ∂(YM.Wilson.law g.core (D.side N m) (D.beta N m))) =
    ∫ U, F U ∂(YM.Wilson.law g.core (D.side N m) (D.beta N m))
  trans ∫ U, F (YM.Lattice.translate b U) ∂(YM.Wilson.law g.core (D.side N m) (D.beta N m))
  · apply integral_congr_ae
    exact Eventually.of_forall fun U => Finset.prod_congr rfl fun i _ =>
      (D.translation (x i) b (v i).2 U).symm
  · rw [← integral_map hmp.measurable.aemeasurable hF.aestronglyMeasurable, hmp.map_eq]

/-- A common time translate of all slots preserves the unselected matched
point return. The same snapped lattice translation acts on every slot before
the mesh limit and before passage along the chosen period refinement. -/
private theorem matchedNative_correlation_timeTranslate
    (matched : PerturbativeMatching.MatchedRun run)
    (D : YM.Family g.core) (H : YangMills.wilsonFamily D = run.family)
    {periods : ℕ → ℕ} (hp : StrictMono periods)
    {n : ℕ} (v : Fin n → run.family.Token) (z : Points n) (τ : ℝ)
    (hz : z ∈ WilsonFamily.separated n) :
    let T := (run.refine periods hp).hierarchy
    T.correlation none (T.project ∘ v) (reflectedRayPoint z (fun _ => false) τ 1) =
      T.correlation none (T.project ∘ v) z := by
  intro T
  let zs := reflectedRayPoint z (fun _ => false) τ 1
  have hzs : zs ∈ WilsonFamily.separated n := by
    intro i j hij
    apply hz
    ext μ
    have h := congrArg (fun x : Spacetime => x μ) hij
    change z i μ + (if false = false ∧ μ = YM.timeAxis then (↑(1 : ℕ) : ℝ) * τ else 0) =
      z j μ + (if false = false ∧ μ = YM.timeAxis then (↑(1 : ℕ) : ℝ) * τ else 0) at h
    exact add_right_cancel h
  have hzero : reflectedRayPoint z (fun _ => false) τ 0 = z := by
    ext i μ
    simp [reflectedRayPoint]
  have hz₀ : reflectedRayPoint z (fun _ => false) τ 0 ∈ WilsonFamily.separated n := by
    rwa [hzero]
  obtain ⟨hIn₀, hOut₀⟩ := matchedAlignedRayPointReturns matched hp v z (fun _ => false) τ 0 hz₀
  simp only [hzero] at hIn₀ hOut₀
  obtain ⟨hIn₁, hOut₁⟩ := matchedAlignedRayPointReturns matched hp v z (fun _ => false) τ 1 hzs
  have hequal : ∀ᶠ j in atTop,
      Wilson.periodValue matched.kernels (periods ((run.refine periods hp).indices j)) v zs =
      Wilson.periodValue matched.kernels (periods ((run.refine periods hp).indices j)) v z := by
    filter_upwards [hIn₀, hIn₁] with j hj₀ hj₁
    let m := periods ((run.refine periods hp).indices j)
    have hcut (N : ℕ) :
        run.family.finiteMoment N m v (alignedRayNodes run.family N m z (fun _ => false) τ 1) =
          run.family.finiteMoment N m v (alignedRayNodes run.family N m z (fun _ => false) τ 0) := by
      let b : Site (run.family.period m * run.family.denominator N) :=
        fun μ => ((if μ = YM.timeAxis then ⌈τ / run.family.mesh N⌉ else 0 : ℤ) : ZMod _)
      have hnodes : alignedRayNodes run.family N m z (fun _ => false) τ 1 =
          fun i => alignedRayNodes run.family N m z (fun _ => false) τ 0 i + b := by
        funext i μ
        simpa only [b, true_and, Nat.zero_add, Pi.add_apply] using alignedRayNodes_succ run.family N m z
          (fun _ => false) τ 0 i μ
      rw [hnodes]
      exact nativeFiniteMoment_translate D H N m v _ b
    exact tendsto_nhds_unique hj₁ (hj₀.congr (fun N => (hcut N).symm))
  exact tendsto_nhds_unique hOut₁ (hOut₀.congr' (hequal.mono fun _ h => h.symm))

private theorem symmetricTimePair_translate (t s : ℝ) (j : ℕ) :
    reflectedRayPoint (Hierarchy.timePair (2*t+(j:ℝ)*s)) (fun _ => false) ((j:ℝ)*s/2) 1 =
      reflectedRayPoint (nativeSingletonReflectedPoints t) nativeSingletonReflectionMask s j := by
  ext i a
  fin_cases i <;> fin_cases a <;>
    simp [reflectedRayPoint, Hierarchy.timePair, nativeSingletonReflectedPoints,
      nativeSingletonReflectionMask, Fin.snoc, Fin.append, Fin.addCases, YM.timeAxis] <;> ring

private theorem strict_drop_in_positive_index (A : ℝ → ℝ) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hd : A 1 < A r) :
    ∃ t s : ℝ, 0 < t ∧ 0 < s ∧ A (2*t+2*s) < A (2*t+s) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
  let s := (1-r) / (n+1)
  have hn0 : (0 : ℝ) < (n : ℝ)+1 := by positivity
  have hs : 0 < s := div_pos (by linarith [hr.2]) hn0
  have hsr : s < r := by
    apply (div_lt_iff₀ hn0).mpr
    have hh := (div_lt_iff₀ hr.1).mp hn
    nlinarith [hr.1]
  let f (j : ℕ) := A (r + j * s)
  have hf0 : f 0 = A r := by simp [f]
  have hfn : f (n+1) = A 1 := by
    unfold f s
    congr 1
    push_cast
    field_simp
    ring
  have hstep : ∃ j : ℕ, j ≤ n ∧ f (j+1) < f j := by
    by_contra! h
    have all (k : ℕ) (hk : k ≤ n+1) : f 0 ≤ f k := by
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact (ih (by omega)).trans (h k (by omega))
    exact hd.not_ge (hf0 ▸ hfn ▸ all (n+1) le_rfl)
  obtain ⟨j, -, hj⟩ := hstep
  let t := (r + j * s - s)/2
  have ht : 0 < t := by dsimp [t]; linarith [(mul_nonneg (Nat.cast_nonneg j) hs.le)]
  refine ⟨t,s,ht,hs,?_⟩
  have h1 : 2*t+s = r + j*s := by dsimp [t]; ring
  have h2 : 2*t+2*s = r + ((j+1:ℕ):ℝ)*s := by dsimp [t]; push_cast; ring
  rw [h1,h2]
  exact hj

/-- A fixed native singleton's positive forward dissipation between two fixed physical
energies, with the literal reflected-ray/slab readout on the same cutoff. -/
def NativeSingletonOccupiedBand (run : Wilson.Construction g)
    (D : YM.Family g.core) (H : YangMills.wilsonFamily D = run.family)
    (v : (YangMills.wilsonFamily D).Token) (periods : ℕ → ℕ) (hp : StrictMono periods)
    (t step : ℝ) (k : ℕ) : Prop :=
  let choice := run.refine periods hp
  let volume := periods ∘ choice.indices
  let word : Fin 2 → run.family.Token := H ▸ nativeSingletonReflectedTokens D v
  ∃ E U ε : ℝ, 0 < E ∧ E < U ∧ 0 < ε ∧
    ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      let p := volume j
      let L := run.family.period p * run.family.denominator N
      let mesh := run.family.mesh N
      let s := ⌈step / mesh⌉₊
      ∃ (hβ : 0 ≤ run.family.beta N p) (w d : ℕ) (F : ComplexSlabMark (NovSpatialTorus L) w),
        (∀ r ≤ k+1, (run.family.finiteMoment N p word
          (alignedRayNodes run.family N p (nativeSingletonReflectedPoints t)
            nativeSingletonReflectionMask step r)).re =
            nativeComplexSlabRay L (run.family.beta N p) F d s r) ∧
        ε ≤ WilsonThermalTransitionWindow.complexHardForwardDissip L hβ F (d+k*s) s
            (Real.exp (-(mesh*E))) -
          WilsonThermalTransitionWindow.complexHardForwardDissip L hβ F (d+k*s) s
            (Real.exp (-(mesh*U)))

private theorem matched_nativeGradeFourTrace_strict_ray
    (matched : PerturbativeMatching.MatchedRun run)
    {periods : ℕ → ℕ} (hp : StrictMono periods) :
    let choice := run.refine periods hp
      ∃ (D : YM.Family g.core) (H : YangMills.wilsonFamily D = run.family)
      (v : (YangMills.wilsonFamily D).Token),
    D.Makes ∧ v.1 = 4 ∧ choice.hierarchy.project (H ▸ v) = ⟨4, choice.hierarchy.centeredTrace⟩ ∧
    ∃ t step : ℝ, 0 < t ∧ 0 < step ∧
      let word : Fin 2 → run.family.Token := H ▸ nativeSingletonReflectedTokens D v
      let point := reflectedRayPoint (nativeSingletonReflectedPoints t) nativeSingletonReflectionMask step
      let G (r : ℕ) := (choice.hierarchy.correlation none (choice.hierarchy.project ∘ word) (point r)).re
      G 2 < G 1 := by
  intro choice
  obtain ⟨D, H, v, hD, hgrade, r, hr, ε₀, hε₀, hproject, htrace, _⟩ :=
    matched_nativeGradeFourTrace_positive_firstDiff_witness matched periods hp
  let word : Fin 2 → run.family.Token := H ▸ nativeSingletonReflectedTokens D v
  let T := choice.hierarchy
  let A (r : ℝ) :=
    (T.correlation none (T.project ∘ word) (Hierarchy.timePair r)).re
  change ε₀ ≤ A r - A 1 at htrace
  obtain ⟨t, step, ht, hstep, hdrop⟩ :=
    strict_drop_in_positive_index A hr (by linarith)
  let point := reflectedRayPoint (nativeSingletonReflectedPoints t) nativeSingletonReflectionMask step
  let G (r : ℕ) := (T.correlation none (T.project ∘ word) (point r)).re
  have hG (j : ℕ) : G j = A (2*t+j*step) := by
    have hsep := ConstantInsertionObstruction.timePair_separated
      (show 2*t+(j:ℝ)*step ≠ 0 from ne_of_gt (by positivity))
    have h := matchedNative_correlation_timeTranslate matched D H hp word
      (Hierarchy.timePair (2*t+j*step)) ((j:ℝ)*step/2) hsep
    rw [symmetricTimePair_translate] at h
    exact congrArg Complex.re h
  have h12 : G (1+1) < G 1 := by
    rw [hG, hG]
    norm_num
    simpa only [one_mul] using hdrop
  exact ⟨D, H, v, hD, hgrade, hproject, t, step, ht, hstep, h12⟩

/-- The fixed native grade-four Ward trace has a forward transition band
between two strictly positive physical energies. At all sufficiently fine
meshes of every sufficiently late selected period, its exact Wilson
reflected slab return assigns a common positive dissipation to that band. -/
theorem matched_nativeGradeFourTrace_occupied_physical_band
    (matched : PerturbativeMatching.MatchedRun run) (hg : g.core = NovSUtwo)
    {periods : ℕ → ℕ} (hp : StrictMono periods) :
    let choice := run.refine periods hp
      ∃ (D : YM.Family g.core) (H : YangMills.wilsonFamily D = run.family)
      (v : (YangMills.wilsonFamily D).Token),
    D.Makes ∧ v.1 = 4 ∧ choice.hierarchy.project (H ▸ v) = ⟨4, choice.hierarchy.centeredTrace⟩ ∧
    ∃ t step : ℝ, 0 < t ∧ 0 < step ∧
      NativeSingletonOccupiedBand run D H v periods hp t step 1 := by
  obtain ⟨D, H, v, hD, hgrade, hproject, t, step, ht, hstep, h12⟩ :=
    matched_nativeGradeFourTrace_strict_ray matched hp
  exact ⟨D, H, v, hD, hgrade, hproject, t, step, ht, hstep,
    matchedNativeSingleton_occupied_physical_band matched hg D hD H v hp ht hstep 1 (by decide) h12⟩

/-- The occupied finite band and the matched Ward-trace point returns refer
to the same token. Each cylinder in the band witness carries its literal complex
mark, grade fit, vacuum partition, snapped stride and all returns on one horizon.
Thus a finite spectral budget on that mark can be tested on the Ward trace's
own converging moments. -/
theorem matched_nativeGradeFourTrace_literal_thermal_readout
    (matched : PerturbativeMatching.MatchedRun run) (hg : g.core = NovSUtwo)
    {periods : ℕ → ℕ} (hp : StrictMono periods) :
    let choice := run.refine periods hp
    let volume := periods ∘ choice.indices
    let T := choice.hierarchy
    ∃ (D : YM.Family g.core) (H : YangMills.wilsonFamily D = run.family)
      (v : (YangMills.wilsonFamily D).Token),
    D.Makes ∧ v.1 = 4 ∧ T.project (H ▸ v) = ⟨4, T.centeredTrace⟩ ∧
    ∃ t step : ℝ, 0 < t ∧ 0 < step ∧
      NativeSingletonPersistentBand run D H v periods hp t step 1 ∧
      ∀ r : ℕ,
        let word : Fin 2 → run.family.Token := H ▸ nativeSingletonReflectedTokens D v
        let point := reflectedRayPoint (nativeSingletonReflectedPoints t)
          nativeSingletonReflectionMask step r
        let periodReturn j := Wilson.periodValue matched.kernels (volume j) word point
        (∀ᶠ j in atTop, Tendsto (fun N => run.family.finiteMoment N (volume j) word
          (alignedRayNodes run.family N (volume j) (nativeSingletonReflectedPoints t)
            nativeSingletonReflectionMask step r)) atTop (𝓝 (periodReturn j))) ∧
        Tendsto periodReturn atTop (𝓝 (T.correlation none (fun _ : Fin 2 =>
          ⟨4, T.centeredTrace⟩) (Hierarchy.timePair (2*t+r*step)))) := by
  intro choice volume T
  obtain ⟨D, H, v, hD, hgrade, hproject, t, step, ht, hstep, h12⟩ :=
    matched_nativeGradeFourTrace_strict_ray matched hp
  refine ⟨D, H, v, hD, hgrade, hproject, t, step, ht, hstep,
    matchedNativeSingleton_persistent_forward_band matched hg D hD H v hp ht hstep 1
      (by decide) h12, ?_⟩
  intro r word point periodReturn
  let s : ℝ := 2*t+r*step
  have hs : s ≠ 0 := ne_of_gt (by dsimp [s]; positivity)
  have hsep := ConstantInsertionObstruction.timePair_separated hs
  have htranslate := matchedNative_correlation_timeTranslate matched D H hp word
    (Hierarchy.timePair s) ((r : ℝ)*step/2) hsep
  change T.correlation none (T.project ∘ word)
    (reflectedRayPoint (Hierarchy.timePair (2*t+r*step)) (fun _ => false) ((r : ℝ)*step/2) 1) =
    T.correlation none (T.project ∘ word) (Hierarchy.timePair s) at htranslate
  rw [symmetricTimePair_translate] at htranslate
  have hc := matchedNativeSingleton_eq_centeredTrace_pair matched hp D H hD v hproject hs
  obtain ⟨hInner, hOuter⟩ := matchedAlignedRayPointReturns matched hp word
    (nativeSingletonReflectedPoints t) nativeSingletonReflectionMask step r
    (nativeSingleton_ray_separated ht hstep.le r)
  refine ⟨hInner, ?_⟩
  change Tendsto periodReturn atTop (𝓝 (T.correlation none (T.project ∘ word) point)) at hOuter
  rwa [htranslate.trans hc] at hOuter

/-- The fixed matched Ward trace retains a positive forward weight in
one physical energy band at every finite later ray index, with a common
rate and prefactor and the same slab on each admitted cylinder. -/
theorem matched_nativeGradeFourTrace_persistent_forward_band
    (matched : PerturbativeMatching.MatchedRun run) (hg : g.core = NovSUtwo)
    {periods : ℕ → ℕ} (hp : StrictMono periods) :
    let choice := run.refine periods hp
      ∃ (D : YM.Family g.core) (H : YangMills.wilsonFamily D = run.family)
      (v : (YangMills.wilsonFamily D).Token),
    D.Makes ∧ v.1 = 4 ∧ choice.hierarchy.project (H ▸ v) = ⟨4, choice.hierarchy.centeredTrace⟩ ∧
    ∃ t step : ℝ, 0 < t ∧ 0 < step ∧
      NativeSingletonPersistentBand run D H v periods hp t step 1 := by
  obtain ⟨D, H, v, hD, hgrade, hproject, t, step, ht, hstep, h12⟩ :=
    matched_nativeGradeFourTrace_strict_ray matched hp
  exact ⟨D, H, v, hD, hgrade, hproject, t, step, ht, hstep,
    matchedNativeSingleton_persistent_forward_band matched hg D hD H v hp ht hstep 1 (by decide) h12⟩

#print axioms matched_nativeGradeFourTrace_literal_thermal_readout
#print axioms matched_nativeGradeFourTrace_occupied_physical_band

#print axioms matched_unselectedCenteredTrace_shortDistance
#print axioms matched_nativeGradeFourTrace_positive_firstDiff


end TraceSignal

#print axioms alignedRayNodes_nativeSingleton
#print axioms nativeSingleton_reflectedMark_reference
#print axioms nativeSingleton_exact_snapped_slabRay_with_mark
#print axioms nativeSingleton_exact_slabRay
#print axioms eventually_nativeSingleton_slab_fits
#print axioms matchedNativeSingleton_firstDiff_le
#print axioms matchedNativeSingleton_occupied_physical_band
#print axioms exists_fixed_gradeFour_basis_nonconstant_frequently
#print axioms matchedNativeGradeFour_nonconstant_cutoffs_firstDiff

end

end NovemberBridge

#print axioms NovemberBridge.matchedNativeSingleton_persistent_forward_band

#print axioms NovemberBridge.matched_nativeGradeFourTrace_persistent_forward_band
