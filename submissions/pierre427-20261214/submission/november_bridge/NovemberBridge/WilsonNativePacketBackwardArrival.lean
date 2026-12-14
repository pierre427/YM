import NovemberBridge.MatchedNativePacketAlignment
import NovemberBridge.WilsonNativeSlabBackwardArrival

/-! The backward vacuum bound for a separated native future packet.
Reflection uses the packet's exact mesh recentering before taking limits. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace NovemberBridge.WilsonNativePacketBackwardArrival

open Filter
open scoped Topology
open YangMills WilsonNativeSlabBackwardArrival WilsonNativeSlabSignedContrast

variable {g : GaugeGroup} {n : ℕ}

/-- A packet reflected about the middle of its two physical time bounds. -/
def oppositePoints (z : Points n) (lo hi : ℝ) : Points n :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun μ =>
    if μ = YM.timeAxis then lo+hi-z i μ else z i μ

/-- Rounding the original packet and then reflecting its integer addresses
retains the exact OS-reflected mark. The two rounded anchors are added
before reflection. -/
def oppositeAddress (C : WilsonFamily g) (z : Points n) (lo hi : ℝ) (N : ℕ) :
    Fin (n+n) → YM.Lattice.Cover :=
  let A : ℤ := ⌈lo / C.mesh N⌉
  let B : ℤ := ⌈hi / C.mesh N⌉
  let x := YM.Extraction.address (C.mesh N) z
  Fin.addCases (motive := fun _ => YM.Lattice.Cover)
    (fun i μ => if μ = YM.timeAxis then x i.rev μ-A-B else x i.rev μ)
    (fun i μ => if μ = YM.timeAxis then A+B-x i μ else x i μ)

/-- The exact mesh-reflected nodes rather than a second rounding of the
reflected continuum coordinates. -/
def oppositeNodes (C : WilsonFamily g) (z : Points n) (lo hi : ℝ) (N p : ℕ) :
    Fin (n+n) → Site (C.period p * C.denominator N) :=
  fun i => YM.Lattice.wrap _ (oppositeAddress C z lo hi N i)

theorem oppositeNodes_tendsto {C : WilsonFamily g} {p : ℕ} {z : Points n} {lo hi : ℝ}
    (hpatch : nativePacketReflectedPoints (oppositePoints z lo hi) ∈ Wilson.periodPatch C p (n+n)) :
    Tendsto (fun N => Wilson.nodePosition C N p (oppositeNodes C z lo hi N p)) atTop
      (𝓝 (nativePacketReflectedPoints (oppositePoints z lo hi))) := by
  apply wrappedGrid_tendsto hpatch
  refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr fun i => ?_)
  refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr fun μ => ?_)
  change Tendsto (fun N => C.mesh N * (oppositeAddress C z lo hi N i μ : ℝ))
    atTop (𝓝 (nativePacketReflectedPoints (oppositePoints z lo hi) i μ))
  refine Fin.addCases (motive := fun i => Tendsto
    (fun N => C.mesh N * (oppositeAddress C z lo hi N i μ : ℝ)) atTop
    (𝓝 (nativePacketReflectedPoints (oppositePoints z lo hi) i μ))) (fun j => ?_) (fun j => ?_) i
  · have hz := latticeTimeShift_ceiling_tendsto C (z j.rev μ)
    by_cases hμ : μ = YM.timeAxis
    · convert (hz.sub (latticeTimeShift_ceiling_tendsto C lo)).sub
        (latticeTimeShift_ceiling_tendsto C hi) using 1
      · funext N
        simp only [oppositeAddress, Fin.addCases_left, hμ, if_pos, YM.Extraction.address,
          Int.cast_sub]
        ring
      · simp [nativePacketReflectedPoints, oppositePoints, hμ]
        ring
    · simpa [oppositeAddress, nativePacketReflectedPoints, oppositePoints, hμ,
        YM.Extraction.address, mul_comm] using hz
  · have hz := latticeTimeShift_ceiling_tendsto C (z j μ)
    by_cases hμ : μ = YM.timeAxis
    · convert ((latticeTimeShift_ceiling_tendsto C lo).add
        (latticeTimeShift_ceiling_tendsto C hi)).sub hz using 1
      · funext N
        simp only [oppositeAddress, Fin.addCases_right, hμ, if_pos, YM.Extraction.address,
          Int.cast_sub, Int.cast_add]
        ring
      · simp only [nativePacketReflectedPoints, oppositePoints, WithLp.ofLp_toLp,
          Fin.addCases_right, if_pos hμ]
    · simp only [oppositeAddress, nativePacketReflectedPoints, oppositePoints,
        WithLp.ofLp_toLp, Fin.addCases_right, if_neg hμ, YM.Extraction.address]
      simpa only [mul_comm] using hz

private theorem oppositePoints_separated {z : Points n} {lo hi : ℝ}
    (hlo : 0 < lo) (hhi : ∀ i, z i YM.timeAxis ≤ hi)
    (hinj : Function.Injective (fun i : Fin n => z i)) :
    nativePacketReflectedPoints (oppositePoints z lo hi) ∈ WilsonFamily.separated (n+n) := by
  have hInj : Function.Injective (fun i : Fin n => oppositePoints z lo hi i) := by
    intro i j h
    apply hinj
    ext μ
    have hh := congrArg (fun x : Spacetime => x μ) h
    by_cases hμ : μ = YM.timeAxis
    · subst μ
      simpa [oppositePoints] using hh
    · simpa [oppositePoints, hμ] using hh
  have hPos (i : Fin n) : 0 < oppositePoints z lo hi i YM.timeAxis := by
    change 0 < lo+hi-z i YM.timeAxis
    linarith [hhi i]
  have h := nativePacket_ray_separated (oppositePoints z lo hi) hInj hPos
    (step := 0) le_rfl 0
  simpa [reflectedRayPoint] using h

/-- The opposite native packet uses the reflected coefficient at each
pointwise reflected and recentered slot. -/
def oppositeTokens (D : YM.Family g.core) (v : Fin n → D.book.Token) : Fin n → D.book.Token :=
  fun i => D.book.reflectedToken YM.timeAxis (v i)

private theorem oppositeMark_at_recentered_packet
    (D : YM.Family g.core) (hD : D.Makes) (v : Fin n → D.book.Token)
    {N p a w B : ℕ} (hg : g.core = NovSUtwo)
    (hw : SeamDisjointWindow (D.side N p) a w)
    (hB : B < (D.side N p).val) (hRec : B = 2*a+w)
    (x : Fin n → YM.Lattice.Site (D.side N p))
    (hfit : ∀ i, D.ref (v i).1 ≤ N)
    (M : ComplexSlabMark (NovSpatialTorus (D.side N p)) w)
    (hM : ∀ W : YM.Wilson.Config g.core (D.side N p),
      novTime3ComplexSlabMark (D.side N p) a hw.hi_lt M (hg ▸ W) =
        ∏ i, D.O N p (v i).2 (x i) W)
    (W : YM.Wilson.Config g.core (D.side N p)) :
    let L := D.side N p
    let y i := Wilson.timeMirror (x i) + nativeTimeShift L ⟨B, hB⟩
    novTime3ComplexSlabMark L a hw.hi_lt (reflectComplexSlabMark _ M) (hg ▸ W) =
      ∏ i, D.O N p (oppositeTokens D v i).2 (y i) W := by
  intro L y
  let c := L.val-(a+w)
  let k : Fin L.val := ⟨B, hB⟩
  let F := reflectComplexSlabMark (NovSpatialTorus L) M
  let W' := YM.Lattice.translate (nativeTimeShift L k) W
  have hmod : (c+B) % L.val = a := by
    have hh : a+w < L.val := hw.hi_lt
    have heq : c+B = L.val+a := by dsimp [c]; omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hShift : novTime3ComplexSlabMark L c hw.reflected.hi_lt F (hg ▸ W') =
      novTime3ComplexSlabMark L a hw.hi_lt F (hg ▸ W) := by
    dsimp only [W']
    rw [cast_nativeTimeShift_translate hg L k W]
    exact novTime3ComplexSlabMark_translate L F hw.reflected.hi_lt hw.hi_lt hB hmod _
  have hRead := hM (novTime3MirrorLinks W')
  rw [cast_novTime3MirrorLinks hg W', novTime3MirrorLinks_eq_timeMirrorLinks] at hRead
  refine hShift.symm.trans ((novTime3ComplexSlabMark_reflect_window L hw M (hg ▸ W')).symm.trans
    ((congrArg star hRead).trans ?_))
  rw [star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← familyO_os_adjoint_reflection D hD (hfit i) (v i).2 (x i)]
  exact familyO_translation D N p (v i).1 (oppositeTokens D v i).2
    (Wilson.timeMirror (x i)) (nativeTimeShift L k) W

private theorem recenterMirror_coordinate (L A B : ℕ) (x : ℤ) :
    ((x-(A:ℤ)-(B:ℤ) : ℤ) : ZMod L) = -( -(x : ZMod L) + ((A+B : ℕ) : ZMod L)) := by
  push_cast
  ring

private theorem recenter_coordinate (L A B : ℕ) (x : ℤ) :
    (((A:ℤ)+(B:ℤ)-x : ℤ) : ZMod L) = -(x : ZMod L) + ((A+B : ℕ) : ZMod L) := by
  push_cast
  ring

private theorem oppositeNodes_eq_reflected_pair
    (C : WilsonFamily g) (z : Points n) {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    {N p : ℕ} (hL : ⌈lo/C.mesh N⌉₊ + ⌈hi/C.mesh N⌉₊ <
      (C.period p*C.denominator N).val) :
    let L := C.period p * C.denominator N
    let k : Fin L.val := ⟨⌈lo/C.mesh N⌉₊+⌈hi/C.mesh N⌉₊, hL⟩
    let x := roundedPointNodes C N p z
    let y i := Wilson.timeMirror (x i) + nativeTimeShift L k
    oppositeNodes C z lo hi N p =
      Fin.addCases (motive := fun _ => YM.Lattice.Site L)
        (fun i => Wilson.timeMirror (y i.rev)) y := by
  intro L k x y
  have hmesh : 0 < C.mesh N := by unfold WilsonFamily.mesh; positivity
  have hlo' := Int.natCast_ceil_eq_ceil (div_nonneg hlo hmesh.le)
  have hhi' := Int.natCast_ceil_eq_ceil (div_nonneg hhi hmesh.le)
  funext i
  refine Fin.addCases (motive := fun i => oppositeNodes C z lo hi N p i =
    Fin.addCases (motive := fun _ => YM.Lattice.Site L)
      (fun i => Wilson.timeMirror (y i.rev)) y i) (fun j => ?_) (fun j => ?_) i
  · rw [Fin.addCases_left]
    funext μ
    change (oppositeAddress C z lo hi N (j.castAdd n) μ : ZMod L.val) = _
    simp only [oppositeAddress, Fin.addCases_left]
    by_cases hμ : μ = YM.timeAxis
    · simp only [if_pos hμ, x, y, roundedPointNodes, YM.Lattice.wrap, Wilson.timeMirror,
        Pi.add_apply, nativeTimeShift_apply, k, ← hlo', ← hhi']
      exact recenterMirror_coordinate L.val _ _ _
    · simp only [if_neg hμ, x, y, roundedPointNodes, YM.Lattice.wrap, Wilson.timeMirror,
        Pi.add_apply, nativeTimeShift_apply, add_zero]
      rfl
  · rw [Fin.addCases_right]
    funext μ
    change (oppositeAddress C z lo hi N (j.natAdd n) μ : ZMod L.val) = _
    simp only [oppositeAddress, Fin.addCases_right]
    by_cases hμ : μ = YM.timeAxis
    · simp only [if_pos hμ, x, y, roundedPointNodes, YM.Lattice.wrap, Wilson.timeMirror,
        Pi.add_apply, nativeTimeShift_apply, k, ← hlo', ← hhi']
      exact recenter_coordinate L.val _ _ _
    · simp only [if_neg hμ, x, y, roundedPointNodes, YM.Lattice.wrap, Wilson.timeMirror,
        Pi.add_apply, nativeTimeShift_apply, add_zero]
      rfl

/-- In an equal-time packet, reflection and recentering leave the exact
rounded sites fixed. The reflected slab mark therefore represents the
pointwise adjoint packet on the same Wilson cylinder. -/
theorem nativePacket_reflectedMark_literal_of_equal_time
    (D : YM.Family g.core) (hD : D.Makes) (v : Fin n → D.book.Token)
    {N p : ℕ} (z : Points n) {t : ℝ} (ht : 0 ≤ t)
    (hz : ∀ i, z i YM.timeAxis = t)
    {w d : ℕ} (F : ComplexSlabMark (NovSpatialTorus (D.side N p)) w)
    (hmark : NativePacketLiteralMark D v N p z t t w d F)
    (hL : w + d + w < (D.side N p).val) :
    NativePacketLiteralMark D (oppositeTokens D v) N p z t t w d
      (reflectComplexSlabMark _ F) := by
  let C := wilsonFamily D
  let L := D.side N p
  let A := ⌈t / C.mesh N⌉₊
  let R := nativePacketRadius D v
  let a := A - R
  let x : Fin n → YM.Lattice.Site L := roundedPointNodes C N p z
  obtain ⟨hw', hd', hfit, hg, hw, hF⟩ := hmark
  change w = A + R - a at hw'
  change d = 2 * a at hd'
  change SeamDisjointWindow L a w at hw
  change ∀ W, novTime3ComplexSlabMark L a hw.hi_lt F (hg ▸ W) =
    ∏ i, D.O N p (v i).2 (x i) W at hF
  have hRec : A + A = 2 * a + w := by
    have ha := hw.a_pos
    dsimp [a] at ha hw' ⊢
    omega
  change w + d + w < L.val at hL
  have hK : A + A < L.val := by omega
  let K : Fin L.val := ⟨A + A, hK⟩
  have hx (i : Fin n) : Wilson.timeMirror (x i) + nativeTimeShift L K = x i := by
    funext μ
    have hmesh : 0 < C.mesh N := by unfold C WilsonFamily.mesh; positivity
    have hceil := Int.natCast_ceil_eq_ceil (div_nonneg ht hmesh.le)
    by_cases hμ : μ = YM.timeAxis
    · subst μ
      rw [Pi.add_apply, nativeTimeShift_apply, if_pos rfl]
      change -(x i YM.timeAxis) + ((A + A : ℕ) : ZMod L.val) = x i YM.timeAxis
      have hcoord : x i YM.timeAxis = (A : ZMod L.val) := by
        change ((⌈z i YM.timeAxis / C.mesh N⌉ : ℤ) : ZMod L.val) = (A : ZMod L.val)
        rw [hz i, ← hceil, Int.cast_natCast]
      rw [hcoord, Nat.cast_add]
      ring
    · simp [Wilson.timeMirror, nativeTimeShift_apply, hμ]
  refine ⟨hw', hd', hfit, hg, hw, fun W => ?_⟩
  have h := oppositeMark_at_recentered_packet D hD v hg hw hK hRec x hfit F hF W
  change novTime3ComplexSlabMark L a hw.hi_lt (reflectComplexSlabMark _ F) (hg ▸ W) =
    ∏ i, D.O N p (oppositeTokens D v i).2 (Wilson.timeMirror (x i) + nativeTimeShift L K) W at h
  simp_rw [hx] at h
  exact h

/-- Read any fitted offset of an already specified literal packet mark.
The second half of the rounded packet is translated by exactly the lattice
offset used for the separation in the slab ray. -/
theorem nativePacket_literalMark_read_offset
    (D : YM.Family g.core) (hD : D.Makes) (v : Fin n → D.book.Token)
    {N p : ℕ} (z : Points n) {lo hi : ℝ} {w d s r : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus (D.side N p)) w)
    (hmark : NativePacketLiteralMark D v N p z lo hi w d F)
    (hfit : 2 * w + d + r * s + 2 ≤ (D.side N p).val) :
    let C := wilsonFamily D
    let L := D.side N p
    let x : Fin n → YM.Lattice.Site L := roundedPointNodes C N p z
    let k : Fin L.val := ⟨r * s, by change r * s < (D.side N p).val; omega⟩
    (C.finiteMoment N p (nativePacketReflectedTokens D v)
      (Fin.addCases (motive := fun _ => YM.Lattice.Site L)
        (fun i => Wilson.timeMirror (x i.rev)) (fun i => x i + nativeTimeShift L k))).re =
      nativeComplexSlabRay L (D.beta N p) F d s r := by
  intro C L x k
  let a := ⌈lo / C.mesh N⌉₊ - nativePacketRadius D v
  obtain ⟨_, hd, hcut, hg, hw, hF⟩ := hmark
  change d = 2 * a at hd
  change SeamDisjointWindow L a w at hw
  change ∀ W, novTime3ComplexSlabMark L a hw.hi_lt F (hg ▸ W) =
    ∏ i, D.O N p (v i).2 (x i) W at hF
  change 2 * w + d + r * s + 2 ≤ L.val at hfit
  have hLag : w + (d + r * s) + w < L.val := by omega
  have hk : k.val = r * s := rfl
  have hwin : (a + k.val) % L.val + w < L.val := by
    rw [hk, Nat.mod_eq_of_lt (by omega)]
    omega
  have hpos : (w + (d + r * s) + (L.val - (a + w))) % L.val = (a + k.val) % L.val := by
    rw [hk, show w + (d + r * s) + (L.val - (a + w)) = L.val + (a + r * s) by
      have := hw.hi_lt
      omega, Nat.add_mod_left]
  rw [nativeComplexSlabRay, dif_pos hLag]
  exact wilsonFamily_reflected_translates_eq_nativeComplexSlabPair_of_mark
    hg D hD N p v x hcut hw F hF (d + r * s) k hLag hwin hpos

/-- A fitted co-temporal packet and its pointwise adjoint have exact
offset returns on the same finite slab, using reflected marks. -/
theorem nativePacket_reflectedMark_read_offset_of_equal_time
    (D : YM.Family g.core) (hD : D.Makes) (v : Fin n → D.book.Token)
    {N p : ℕ} (z : Points n) {t : ℝ} (ht : 0 ≤ t)
    (hz : ∀ i, z i YM.timeAxis = t)
    {w d s r : ℕ} (F : ComplexSlabMark (NovSpatialTorus (D.side N p)) w)
    (hmark : NativePacketLiteralMark D v N p z t t w d F)
    (hfit : 2 * w + d + r * s + 2 ≤ (D.side N p).val) :
    let C := wilsonFamily D
    let L := D.side N p
    let x : Fin n → YM.Lattice.Site L := roundedPointNodes C N p z
    let k : Fin L.val := ⟨r * s, by change r * s < (D.side N p).val; omega⟩
    (C.finiteMoment N p (nativePacketReflectedTokens D (oppositeTokens D v))
      (Fin.addCases (motive := fun _ => YM.Lattice.Site L)
        (fun i => Wilson.timeMirror (x i.rev)) (fun i => x i + nativeTimeShift L k))).re =
      nativeComplexSlabRay L (D.beta N p) (reflectComplexSlabMark _ F) d s r :=
  nativePacket_literalMark_read_offset D hD (oppositeTokens D v) z (reflectComplexSlabMark _ F)
    (nativePacket_reflectedMark_literal_of_equal_time D hD v z ht hz F hmark (by omega)) hfit

/-- Exact offset returns of the pointwise adjoint at the original aligned
lattice addresses. Both orientations use the same fitted time separation. -/
theorem nativePacket_reflectedMark_aligned_read_offset_of_equal_time
    (D : YM.Family g.core) (hD : D.Makes) (v : Fin n → D.book.Token)
    {N p : ℕ} (z : Points n) {t step : ℝ} (ht : 0 ≤ t) (hstep : 0 ≤ step)
    (hz : ∀ i, z i YM.timeAxis = t)
    {w d r : ℕ} (F : ComplexSlabMark (NovSpatialTorus (D.side N p)) w)
    (hmark : NativePacketLiteralMark D v N p z t t w d F)
    (hfit : 2 * w + d + r * ⌈step / (wilsonFamily D).mesh N⌉₊ + 2 ≤ (D.side N p).val) :
    let C := wilsonFamily D
    let s := ⌈step / C.mesh N⌉₊
    (C.finiteMoment N p (nativePacketReflectedTokens D (oppositeTokens D v))
      (alignedRayNodes C N p (nativePacketReflectedPoints z) nativePacketReflectionMask step r)).re =
      nativeComplexSlabRay (D.side N p) (D.beta N p) (reflectComplexSlabMark _ F) d s r := by
  dsimp only
  have hOffset : r * ⌈step / (wilsonFamily D).mesh N⌉₊ <
      ((wilsonFamily D).period p * (wilsonFamily D).denominator N).val := by
    change r * ⌈step / (wilsonFamily D).mesh N⌉₊ < (D.side N p).val
    omega
  rw [alignedRayNodes_nativePacket (wilsonFamily D) N p z hstep r hOffset]
  exact nativePacket_reflectedMark_read_offset_of_equal_time D hD v z ht hz F hmark hfit

#print axioms nativePacket_reflectedMark_aligned_read_offset_of_equal_time

#print axioms nativePacket_reflectedMark_read_offset_of_equal_time

/-- The reference of the OS-reflected literal mark is the finite Wilson
moment of the same packet reflected and recentered at the exact mesh addresses. -/
theorem nativePacket_reflectedMark_reference
    (D : YM.Family g.core) (hD : D.Makes) (v : Fin n → D.book.Token)
    {N p : ℕ} (z : Points n) {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : lo ≤ hi)
    {w d : ℕ} (F : ComplexSlabMark (NovSpatialTorus (D.side N p)) w)
    (hmark : NativePacketLiteralMark D v N p z lo hi w d F)
    (hL : w+d+w < (D.side N p).val) :
    let C := wilsonFamily D
    let L := D.side N p
    (C.finiteMoment N p (nativePacketReflectedTokens D (oppositeTokens D v))
      (oppositeNodes C z lo hi N p)).re =
      nativeReflectedComplexSlabPair L (D.beta N p) (reflectComplexSlabMark _ F) d hL := by
  intro C L
  let A := ⌈lo/C.mesh N⌉₊
  let B := ⌈hi/C.mesh N⌉₊
  let R := nativePacketRadius D v
  let a := A-R
  let c := L.val-(a+w)
  let x : Fin n → YM.Lattice.Site L := roundedPointNodes C N p z
  obtain ⟨hw', hd', hfit, hg, hw, hF⟩ := hmark
  change w = B+R-a at hw'
  change d = 2*a at hd'
  change SeamDisjointWindow L a w at hw
  change ∀ W, novTime3ComplexSlabMark L a hw.hi_lt F (hg ▸ W) =
    ∏ i, D.O N p (v i).2 (x i) W at hF
  have hmesh : 0 < C.mesh N := by unfold C WilsonFamily.mesh; positivity
  have hAB : A ≤ B := Nat.ceil_mono (div_le_div_of_nonneg_right hhi hmesh.le)
  have hRec : A+B = 2*a+w := by
    have ha := hw.a_pos
    dsimp [a] at ha hw' ⊢
    omega
  change w+d+w < L.val at hL
  have hK : A+B < L.val := by omega
  let k : Fin L.val := ⟨A+B, hK⟩
  let y i := Wilson.timeMirror (x i) + nativeTimeShift L k
  let M := reflectComplexSlabMark (NovSpatialTorus L) F
  have hM (U : YM.Wilson.Config g.core L) :
      novTime3ComplexSlabMark L a hw.hi_lt M (hg ▸ U) =
        ∏ i, D.O N p (oppositeTokens D v i).2 (y i) U :=
    oppositeMark_at_recentered_packet D hD v hg hw hK hRec x hfit F hF U
  let zero : Fin L.val := ⟨0,L.pos⟩
  have hz : (a+zero.val)%L.val = a := by
    have ha := hw.hi_lt
    change (a+0)%L.val = a
    rw [add_zero, Nat.mod_eq_of_lt (by omega)]
  have hpos : (w+d+c)%L.val = (a+zero.val)%L.val := by
    have ha := hw.hi_lt
    have heq : w+d+c = L.val+a := by dsimp [c]; omega
    rw [heq, hz, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hPair : (C.finiteMoment N p (nativePacketReflectedTokens D (oppositeTokens D v))
      (Fin.addCases (motive := fun _ => YM.Lattice.Site L)
        (fun i => Wilson.timeMirror (y i.rev)) (fun i => y i + nativeTimeShift L zero))).re =
      nativeReflectedComplexSlabPair L (D.beta N p) M d hL :=
    wilsonFamily_reflected_translates_eq_nativeComplexSlabPair_of_mark
      hg D hD N p (oppositeTokens D v) y hfit hw M hM d zero hL
      (by rw [hz]; exact hw.hi_lt) hpos
  have hzero : nativeTimeShift L zero = 0 := by
    funext μ
    simp [nativeTimeShift_apply, zero]
  have hn : oppositeNodes C z lo hi N p =
      Fin.addCases (motive := fun _ => YM.Lattice.Site L)
        (fun i => Wilson.timeMirror (y i.rev)) y :=
    oppositeNodes_eq_reflected_pair C z hlo (hlo.trans hhi) (N := N) (p := p) hK
  change (C.finiteMoment N p (nativePacketReflectedTokens D (oppositeTokens D v))
    (oppositeNodes C z lo hi N p)).re = nativeReflectedComplexSlabPair L (D.beta N p) M d hL
  rw [hn]
  simpa only [hzero, add_zero] using hPair

theorem oppositeReference_transport (D : YM.Family g.core) (hD : D.Makes)
    {C : WilsonFamily g} (H : wilsonFamily D = C) (v : Fin n → D.book.Token)
    {N p : ℕ} (z : Points n) {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : lo ≤ hi) {w d : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus (C.period p * C.denominator N)) w)
    (hmark : TransportedNativePacketLiteralMark D H v N p z lo hi w d F)
    (hL : w+d+w < (C.period p * C.denominator N).val) :
    (C.finiteMoment N p (H ▸ nativePacketReflectedTokens D (oppositeTokens D v))
      (oppositeNodes C z lo hi N p)).re =
      nativeReflectedComplexSlabPair (C.period p * C.denominator N) (C.beta N p)
        (reflectComplexSlabMark _ F) d hL := by
  subst C
  exact nativePacket_reflectedMark_reference D hD v z hlo hhi F hmark hL

theorem literal_gap_le_strideMultiple (D : YM.Family g.core)
    {C : WilsonFamily g} (H : wilsonFamily D = C) (v : Fin n → D.book.Token)
    {N p : ℕ} {z : Points n} {lo hi step : ℝ} (hstep : 0 < step) {w d : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus (C.period p * C.denominator N)) w)
    (hmark : TransportedNativePacketLiteralMark D H v N p z lo hi w d F) :
    d ≤ (2*⌈lo/step⌉₊)*⌈step/C.mesh N⌉₊ := by
  subst C
  obtain ⟨_, hd, _⟩ : NativePacketLiteralMark D v N p z lo hi w d F := hmark
  let C := wilsonFamily D
  let a := ⌈lo/C.mesh N⌉₊
  let c := ⌈lo/step⌉₊
  let s := ⌈step/C.mesh N⌉₊
  have hmesh : 0 < C.mesh N := by unfold C WilsonFamily.mesh; positivity
  have hc : lo ≤ (c : ℝ)*step := (div_le_iff₀ hstep).mp (Nat.le_ceil _)
  have ha : a ≤ c*s := by
    apply Nat.ceil_le.mpr
    push_cast
    calc
      lo / C.mesh N ≤ (c*step) / C.mesh N := div_le_div_of_nonneg_right hc hmesh.le
      _ = c*(step/C.mesh N) := by ring
      _ ≤ c*(s : ℝ) := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
  change d = 2*(a-nativePacketRadius D v) at hd
  rw [hd, mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans ha)

theorem eventually_oppositePacket_return_lt
    {run : Wilson.Construction g} (matched : PerturbativeMatching.MatchedRun run)
    {periods : ℕ → ℕ} (hp : StrictMono periods)
    (D : YM.Family g.core) (H : wilsonFamily D = run.family)
    (v : Fin n → D.book.Token) (z : Points n) (hinj : Function.Injective (fun i : Fin n => z i))
    {lo hi : ℝ} (hlo : 0 < lo) (hhi : ∀ i, z i YM.timeAxis ≤ hi) :
    let choice := run.refine periods hp
    let volume := periods ∘ choice.indices
    let word : Fin (n+n) → run.family.Token := H ▸ nativePacketReflectedTokens D (oppositeTokens D v)
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      (run.family.finiteMoment N (volume j) word
        (oppositeNodes run.family z lo hi N (volume j))).re < B := by
  intro choice volume word
  let point := nativePacketReflectedPoints (oppositePoints z lo hi)
  have hSep : point ∈ WilsonFamily.separated (n+n) := oppositePoints_separated hlo hhi hinj
  let C₀ := (choice.hierarchy.correlation none (choice.hierarchy.project ∘ word) point).re
  let B := max 1 (C₀+1)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hBound : C₀ < B := (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_right _ _)
  refine ⟨B, hB, ?_⟩
  have hOuter := (matchedRoundedPointReturns matched hp word hSep).2
  have hR := Complex.continuous_re.continuousAt.tendsto.comp hOuter
  have hPatch := eventually_periodPatch (C := run.family) hSep (hp.comp choice.increasing)
  filter_upwards [hPatch, hR.eventually_lt_const hBound] with j hj hjB
  have hExact := finiteMoment_tendsto_at_fixed_point matched.fixedPeriodLimits word hj
    (fun N => oppositeNodes run.family z lo hi N (volume j)) (oppositeNodes_tendsto hj)
  exact (Complex.continuous_re.continuousAt.tendsto.comp hExact).eventually_lt_const hjB

theorem reflectedRatio_le_of_long_leg {d p s T : ℕ} {x B η : ℝ}
    (hBack : d+T*s ≤ p) (hT : 0 < (T : ℝ)) (hB : 0 < B)
    (hBT : B ≤ (T : ℝ)*η) (hx : x ≤ B) :
    ((s : ℝ)/(((p-d : ℕ) : ℝ)+1))*x ≤ η := by
  let q : ℝ := (s : ℝ)/(((p-d : ℕ) : ℝ)+1)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hRatio : q ≤ 1/(T : ℝ) := by
    apply (div_le_div_iff₀ (by positivity) hT).mpr
    have hMul : (s : ℝ)*(T : ℝ) ≤ ((p-d : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, Nat.cast_le, Nat.mul_comm]
      omega
    linarith
  calc
    _ ≤ q*B := mul_le_mul_of_nonneg_left hx hq
    _ ≤ 1/(T : ℝ)*B := mul_le_mul_of_nonneg_right hRatio hB.le
    _ ≤ η := by
      rw [one_div, inv_mul_eq_div]
      exact (div_le_iff₀ hT).mpr (by linarith only [hBT])

theorem complementary_leg_lower {L w d K₀ T W s r : ℕ}
    (hspan : w+(d+(K₀+T+W)*s)+w+2 ≤ L) (hdW : d ≤ W*s) (hr : r < K₀) :
    d+T*s ≤ L-2*w-(d+(r+1)*s) := by
  have hstepK : (r+1)*s ≤ K₀*s := Nat.mul_le_mul_right s hr
  rw [Nat.add_mul, Nat.add_mul] at hspan
  omega

/-- For any literal packet mark fitting a suitably enlarged horizon, the
backward vacuum contrast is arbitrarily small on the original horizon.
The positive-lag reference is the opposite packet at its exact mesh addresses. -/
theorem eventually_nativePacket_backwardArrival_small
    {run : Wilson.Construction g} (matched : PerturbativeMatching.MatchedRun run)
    {periods : ℕ → ℕ} (hp : StrictMono periods)
    (D : YM.Family g.core) (H : wilsonFamily D = run.family) (hD : D.Makes)
    (v : Fin n → D.book.Token) (z : Points n) (hinj : Function.Injective (fun i : Fin n => z i))
    {lo hi step : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hz : ∀ i, lo ≤ z i YM.timeAxis ∧ z i YM.timeAxis ≤ hi)
    (hstep : 0 < step) (K₀ : ℕ) {η : ℝ} (hη : 0 < η) :
    let choice := run.refine periods hp
    let volume := periods ∘ choice.indices
    ∃ K : ℕ, K₀ ≤ K ∧ ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      let p := volume j
      let L := run.family.period p * run.family.denominator N
      let s := ⌈step / run.family.mesh N⌉₊
      ∀ (hβ : 0 ≤ run.family.beta N p) (w d : ℕ) (F : ComplexSlabMark (NovSpatialTorus L) w),
        3 ≤ L.val → 0 < d → w+(d+K*s)+w+2 ≤ L.val →
        TransportedNativePacketLiteralMark D H v N p z lo hi w d F →
        ∀ r < K₀,
          let A := complexVacuumArrival L hβ F (L.val-2*w-(d+(r+1)*s)) -
            complexVacuumArrival L hβ F (L.val-2*w-(d+r*s))
          d ≤ L.val-2*w-(d+(r+1)*s) ∧ 0 ≤ A ∧ A ≤ η := by
  intro choice volume
  let word : Fin (n+n) → run.family.Token := H ▸ nativePacketReflectedTokens D (oppositeTokens D v)
  let point := nativePacketReflectedPoints (oppositePoints z lo hi)
  have hSep : point ∈ WilsonFamily.separated (n+n) :=
    oppositePoints_separated hlo (fun i => (hz i).2) hinj
  let C₀ := (choice.hierarchy.correlation none (choice.hierarchy.project ∘ word) point).re
  let B := max 1 (C₀+1)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hBound : C₀ < B := (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_right _ _)
  obtain ⟨T, hThreshold⟩ := exists_nat_gt (B/η)
  have hT : 0 < (T : ℝ) := (div_pos hB hη).trans hThreshold
  have hBT : B < (T : ℝ)*η := (div_lt_iff₀ hη).mp hThreshold
  let W := 2*⌈lo/step⌉₊
  let K := K₀+T+W
  refine ⟨K, by dsimp [K]; omega, ?_⟩
  have hVolumes := hp.comp choice.increasing
  have hOuter := (matchedRoundedPointReturns matched hp word hSep).2
  have hR := Complex.continuous_re.continuousAt.tendsto.comp hOuter
  have hPatch := eventually_periodPatch (C := run.family) hSep hVolumes
  filter_upwards [hPatch, hR.eventually_lt_const hBound] with j hj hjB
  have hExact := finiteMoment_tendsto_at_fixed_point matched.fixedPeriodLimits word hj
    (fun N => oppositeNodes run.family z lo hi N (volume j)) (oppositeNodes_tendsto hj)
  have hN := Complex.continuous_re.continuousAt.tendsto.comp hExact
  filter_upwards [hN.eventually_lt_const hjB] with N hNB
  intro p L s hb w d F hl hd hspan hmark r hr
  have hdW : d ≤ W*s := literal_gap_le_strideMultiple D H v hstep F hmark
  have hstepK : (r+1)*s ≤ K₀*s := Nat.mul_le_mul_right s (by omega)
  have hspan' : w+(d+(K₀*s+T*s+W*s))+w+2 ≤ L.val := by
    simpa only [K, Nat.add_mul] using hspan
  let pBack := L.val-2*w-(d+(r+1)*s)
  have hBack : d+T*s ≤ pBack := by dsimp [pBack]; omega
  have hBackEq : pBack+s = L.val-2*w-(d+r*s) := by
    dsimp [pBack]
    rw [Nat.add_mul, one_mul] at hstepK ⊢
    omega
  have hReference := oppositeReference_transport D hD H v z hlo.le hhi F hmark
    (show w+d+w < L.val by omega)
  change (run.family.finiteMoment N p word (oppositeNodes run.family z lo hi N p)).re < B at hNB
  rw [show (run.family.finiteMoment N p word (oppositeNodes run.family z lo hi N p)).re = _
      from hReference] at hNB
  have hArrival := backwardVacuumLoss_le_reflected_reference L hb hl F
    (a := d) (p := pBack) (s := s) hd (by omega) (by omega)
  have hRatio : (s : ℝ) / (((pBack-d : ℕ) : ℝ)+1) ≤ 1/(T : ℝ) := by
    apply (div_le_div_iff₀ (by positivity) hT).mpr
    have hMul : (s : ℝ)*(T : ℝ) ≤ ((pBack-d : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, Nat.cast_le, Nat.mul_comm]
      omega
    linarith
  refine ⟨show d ≤ pBack by omega, ?_⟩
  change 0 ≤ complexVacuumArrival L hb F pBack -
      complexVacuumArrival L hb F (L.val-2*w-(d+r*s)) ∧
    complexVacuumArrival L hb F pBack -
      complexVacuumArrival L hb F (L.val-2*w-(d+r*s)) ≤ η
  rw [← hBackEq]
  refine ⟨hArrival.1, hArrival.2.trans ?_⟩
  calc
    _ ≤ ((s : ℝ) / (((pBack-d : ℕ) : ℝ)+1)) * B :=
      mul_le_mul_of_nonneg_left hNB.le (by positivity)
    _ ≤ 1/(T : ℝ)*B := mul_le_mul_of_nonneg_right hRatio hB.le
    _ ≤ η := by
      rw [one_div, inv_mul_eq_div]
      exact (div_le_iff₀ hT).mpr (by linarith only [hBT])

/-- On any fixed packet ray horizon, arbitrary absolute backward-vacuum
tolerance holds cofinally on the literal fitted mark with the original
normalization. The observed return on this very mark is retained. -/
theorem matched_nativePacket_backwardArrival_small
    {run : Wilson.Construction g} (matched : PerturbativeMatching.MatchedRun run)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (D : YM.Family g.core) (H : wilsonFamily D = run.family) (hD : D.Makes)
    (v : Fin n → D.book.Token) (z : Points n) (hinj : Function.Injective (fun i : Fin n => z i))
    {lo hi step : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hz : ∀ i, lo ≤ z i YM.timeAxis ∧ z i YM.timeAxis ≤ hi)
    (hstep : 0 < step) (K₀ : ℕ) {η : ℝ} (hη : 0 < η) :
    let choice := run.refine periods hp
    let volume := periods ∘ choice.indices
    ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      let p := volume j
      let L := run.family.period p * run.family.denominator N
      let s := ⌈step / run.family.mesh N⌉₊
      let word : Fin (n+n) → run.family.Token := H ▸ nativePacketReflectedTokens D v
      ∃ (hβ : 0 ≤ run.family.beta N p) (w d : ℕ) (F : ComplexSlabMark (NovSpatialTorus L) w),
        3 ≤ L.val ∧ 0 < d ∧ w+(d+K₀*s)+w+2 ≤ L.val ∧
        TransportedNativePacketLiteralMark D H v N p z lo hi w d F ∧
        (∀ r ≤ K₀, (run.family.finiteMoment N p word
          (alignedRayNodes run.family N p (nativePacketReflectedPoints z)
            nativePacketReflectionMask step r)).re =
              nativeComplexSlabRay L (run.family.beta N p) F d s r) ∧
        ∀ r < K₀,
          let A := complexVacuumArrival L hβ F (L.val-2*w-(d+(r+1)*s)) -
            complexVacuumArrival L hβ F (L.val-2*w-(d+r*s))
          d ≤ L.val-2*w-(d+(r+1)*s) ∧ 0 ≤ A ∧ A ≤ η := by
  intro choice volume
  obtain ⟨K, hK, hSmall⟩ :=
    eventually_nativePacket_backwardArrival_small matched hp D H hD v z hinj hlo hhi hz hstep K₀ hη
  have hβ (N p : ℕ) : 0 ≤ run.family.beta N p := by
    obtain ⟨reference, _, _, h⟩ := matched.trajectory.bare
    obtain ⟨hlo', _⟩ := h N p
    linarith
  have hRead := eventually_nativePacket_readout_with_mark hg D hD v H
    (hp.comp choice.increasing) hβ z hlo hhi hstep.le hz K
  filter_upwards [hRead, hSmall] with j hj hS
  filter_upwards [hj, hS] with N hN hBack
  dsimp only [volume, choice] at hN hBack ⊢
  obtain ⟨hl, hb, w, d, F, hd, hspan, hmark, hread⟩ := hN
  have hMul := Nat.mul_le_mul_right (⌈step / run.family.mesh N⌉₊) hK
  exact ⟨hb, w, d, F, hl, hd, by omega, hmark,
    fun r hr => hread r (hr.trans hK), hBack hb w d F hl hd hspan hmark⟩

#print axioms oppositeNodes_tendsto
#print axioms nativePacket_reflectedMark_reference
#print axioms eventually_oppositePacket_return_lt
#print axioms eventually_nativePacket_backwardArrival_small
#print axioms matched_nativePacket_backwardArrival_small

end NovemberBridge.WilsonNativePacketBackwardArrival
