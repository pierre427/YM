import NovemberBridge.MatchedNativeWordAlignment

/-!
# Matched reflected native packets on one Wilson slab ray

An arbitrary finite ordered packet of separated points strictly in the future
half-space has a common seam-disjoint slab readout on the native Wilson family.
The reflected slots reverse the packet and use exact floor rounding. Every
forward slot uses the same snapped time translation.
-/

set_option autoImplicit false

namespace NovemberBridge

open Filter
open scoped Topology

noncomputable section

variable {g : YangMills.GaugeGroup} {n : ℕ}

/-- The reflected list is in reverse order, followed by the original packet. -/
def nativePacketReflectedPoints (z : YangMills.Points n) : YangMills.Points (n + n) :=
  WithLp.toLp 2 <| Fin.addCases (motive := fun _ => YangMills.Spacetime)
    (fun i : Fin n => WithLp.toLp 2 fun a =>
      if a = YM.timeAxis then -z i.rev a else z i.rev a)
    (fun i : Fin n => z i)

def nativePacketReflectionMask : Fin (n + n) → Bool :=
  Fin.addCases (motive := fun _ => Bool) (fun _ : Fin n => true) (fun _ : Fin n => false)

def nativePacketReflectedTokens (D : YM.Family g.core) (v : Fin n → D.book.Token) :
    Fin (n + n) → (YangMills.wilsonFamily D).Token :=
  Fin.addCases (motive := fun _ => D.book.Token)
    (fun i => D.book.reflectedToken YM.timeAxis (v i.rev)) v

theorem nativeTimeShift_apply (L : ℕ+) (k : Fin L.val) (a : Fin 4) :
    nativeTimeShift L k a = if a = YM.timeAxis then (k.val : ZMod L.val) else 0 := by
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
  change (if timeAxisPerm a = timeAxisPerm YM.timeAxis then ZMod.finEquiv L.val k else 0) = _
  simp only [hcast, timeAxisPerm.injective.eq_iff]

theorem alignedRayNodes_nativePacket (C : YangMills.WilsonFamily g) (N p : ℕ)
    (z : YangMills.Points n) {step : ℝ} (hstep : 0 ≤ step) (r : ℕ)
    (hfit : r * ⌈step / C.mesh N⌉₊ < (C.period p * C.denominator N).val) :
    let L := C.period p * C.denominator N
    let x := roundedPointNodes C N p z
    alignedRayNodes C N p (nativePacketReflectedPoints z) nativePacketReflectionMask step r =
      Fin.addCases (motive := fun _ => YM.Lattice.Site L)
        (fun i => YangMills.Wilson.timeMirror (x i.rev))
        (fun i => x i + nativeTimeShift L ⟨r * ⌈step / C.mesh N⌉₊, hfit⟩) := by
  have hmesh : 0 ≤ C.mesh N := by unfold YangMills.WilsonFamily.mesh; positivity
  have hs := Int.natCast_ceil_eq_ceil (div_nonneg hstep hmesh)
  dsimp only
  funext i
  let L := C.period p * C.denominator N
  let x := roundedPointNodes C N p z
  let y := Fin.addCases (motive := fun _ => YM.Lattice.Site L)
    (fun j => YangMills.Wilson.timeMirror (x j.rev))
    (fun j => x j + nativeTimeShift L ⟨r * ⌈step / C.mesh N⌉₊, hfit⟩)
  change alignedRayNodes C N p (nativePacketReflectedPoints z) nativePacketReflectionMask step r i = y i
  refine Fin.addCases
    (motive := fun i => alignedRayNodes C N p (nativePacketReflectedPoints z)
      nativePacketReflectionMask step r i = y i) (fun j => ?_) (fun j => ?_) i
  · rw [show y (j.castAdd n) = YangMills.Wilson.timeMirror (x j.rev) from Fin.addCases_left j]
    funext a
    have hm : nativePacketReflectionMask (j.castAdd n) = true := Fin.addCases_left j
    have hz : nativePacketReflectedPoints z (j.castAdd n) a =
        (if a = YM.timeAxis then -z j.rev a else z j.rev a) := by
      simp only [nativePacketReflectedPoints, WithLp.ofLp_toLp, Fin.addCases_left]
    change ((alignedRayAddress C N (nativePacketReflectedPoints z)
      nativePacketReflectionMask step r (j.castAdd n) a : ℤ) : ZMod L.val) = _
    unfold alignedRayAddress
    rw [hm, hz]
    by_cases ha : a = YM.timeAxis
    · simp [ha, x, YangMills.Wilson.timeMirror, roundedPointNodes, YM.Extraction.address,
        YM.Lattice.wrap, neg_div, Int.floor_neg, L]
      change (((-⌈z j.rev YM.timeAxis / C.mesh N⌉ : ℤ)) : ZMod L.val) =
        -(⌈z j.rev YM.timeAxis / C.mesh N⌉ : ZMod L.val)
      exact Int.cast_neg _
    · simp [ha, x, YangMills.Wilson.timeMirror, roundedPointNodes, YM.Extraction.address,
        YM.Lattice.wrap, L]
  · rw [show y (j.natAdd n) = x j + nativeTimeShift L ⟨r * ⌈step / C.mesh N⌉₊, hfit⟩
        from Fin.addCases_right j]
    funext a
    have hm : nativePacketReflectionMask (j.natAdd n) = false := Fin.addCases_right j
    have hz : nativePacketReflectedPoints z (j.natAdd n) a = z j a := by
      simp only [nativePacketReflectedPoints, WithLp.ofLp_toLp, Fin.addCases_right]
    change ((alignedRayAddress C N (nativePacketReflectedPoints z)
      nativePacketReflectionMask step r (j.natAdd n) a : ℤ) : ZMod L.val) =
      x j a + nativeTimeShift L ⟨r * ⌈step / C.mesh N⌉₊, hfit⟩ a
    unfold alignedRayAddress
    rw [hm, hz, nativeTimeShift_apply]
    by_cases ha : a = YM.timeAxis
    · simp [ha, x, roundedPointNodes, YM.Extraction.address, YM.Lattice.wrap, ← hs, L]
      change ((⌈z j YM.timeAxis / C.mesh N⌉ + (r : ℤ) * ↑⌈step / C.mesh N⌉₊ : ℤ) : ZMod L.val) =
        (⌈z j YM.timeAxis / C.mesh N⌉ : ZMod L.val) + ((r * ⌈step / C.mesh N⌉₊ : ℕ) : ZMod L.val)
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul]
    · simp [ha, x, roundedPointNodes, YM.Extraction.address, YM.Lattice.wrap, L]
      change (⌈z j a / C.mesh N⌉ : ZMod L.val) = (⌈z j a / C.mesh N⌉ : ZMod L.val) + 0
      exact (add_zero _).symm


def nativePacketRadius (D : YM.Family g.core) (v : Fin n → D.book.Token) : ℕ :=
  max 1 (Finset.univ.sup fun i => stencilRadius (D.localSection (v i).1).stencil)

theorem nativePacketRadius_le (D : YM.Family g.core) (v : Fin n → D.book.Token)
    (i : Fin n) : stencilRadius (D.localSection (v i).1).stencil ≤ nativePacketRadius D v :=
  (Finset.le_sup (f := fun j => stencilRadius (D.localSection (v j).1).stencil)
    (Finset.mem_univ i)).trans (le_max_right _ _)

/-- The pointwise native complex packet insertion, with its grade cutoffs
and exact window geometry, on the original Wilson torus. -/
def NativePacketLiteralMark (D : YM.Family g.core) (v : Fin n → D.book.Token)
    (N p : ℕ) (z : YangMills.Points n) (lo hi : ℝ) (w d : ℕ)
    (M : ComplexSlabMark (NovSpatialTorus (D.side N p)) w) : Prop :=
  let C := YangMills.wilsonFamily D
  let L := D.side N p
  let A := ⌈lo / C.mesh N⌉₊
  let B := ⌈hi / C.mesh N⌉₊
  let R := nativePacketRadius D v
  let a := A-R
  w = B+R-a ∧ d = 2*a ∧ (∀ i, D.ref (v i).1 ≤ N) ∧
    ∃ (hg : g.core = NovSUtwo) (hw : SeamDisjointWindow L a w),
      ∀ W : YM.Wilson.Config g.core L,
        novTime3ComplexSlabMark L a hw.hi_lt M (hg ▸ W) =
          ∏ i, D.O N p (v i).2 (roundedPointNodes C N p z i) W

/-- The same literal mark transported to the matched Wilson family. -/
def TransportedNativePacketLiteralMark (D : YM.Family g.core)
    {C : YangMills.WilsonFamily g} (H : YangMills.wilsonFamily D = C)
    (v : Fin n → D.book.Token) (N p : ℕ) (z : YangMills.Points n) (lo hi : ℝ) (w d : ℕ)
    (M : ComplexSlabMark (NovSpatialTorus (C.period p * C.denominator N)) w) : Prop := by
  subst C
  exact NativePacketLiteralMark D v N p z lo hi w d M

/-- Positive time bounds ensure that all fitted insertions have one common
slab representation on the original law, throughout the whole finite ray. -/
theorem nativePacket_exact_slabRay_with_mark (hg : g.core = NovSUtwo)
    (D : YM.Family g.core) (hD : D.Makes) (v : Fin n → D.book.Token)
    (N p K : ℕ) (z : YangMills.Points n) {lo hi step : ℝ}
    (hlo : 0 ≤ lo) (hhi : lo ≤ hi) (hstep : 0 ≤ step)
    (hz : ∀ i, lo ≤ z i YM.timeAxis ∧ z i YM.timeAxis ≤ hi)
    (hfit : ∀ i, D.ref (v i).1 ≤ N)
    (hcut :
      let C := YangMills.wilsonFamily D
      nativePacketRadius D v < ⌈lo / C.mesh N⌉₊ ∧
        2 * (⌈hi / C.mesh N⌉₊ + nativePacketRadius D v) +
          K * ⌈step / C.mesh N⌉₊ + 2 ≤ (D.side N p).val) :
    let C := YangMills.wilsonFamily D
    let L := D.side N p
    let s := ⌈step / C.mesh N⌉₊
    ∃ (w d : ℕ) (M : ComplexSlabMark (NovSpatialTorus L) w),
      0 < d ∧ w + (d + K * s) + w + 2 ≤ L.val ∧
      NativePacketLiteralMark D v N p z lo hi w d M ∧
      ∀ r ≤ K,
        (C.finiteMoment N p (nativePacketReflectedTokens D v)
          (alignedRayNodes C N p (nativePacketReflectedPoints z) nativePacketReflectionMask step r)).re =
          nativeComplexSlabRay L (D.beta N p) M d s r := by
  let C := YangMills.wilsonFamily D
  let L := D.side N p
  let A : ℕ := ⌈lo / C.mesh N⌉₊
  let B : ℕ := ⌈hi / C.mesh N⌉₊
  let s : ℕ := ⌈step / C.mesh N⌉₊
  let R := nativePacketRadius D v
  let a := A - R
  let w := B + R - a
  let d := 2 * a
  let x : Fin n → YM.Lattice.Site L := roundedPointNodes C N p z
  let k (r : ℕ) : Fin L.val := ⟨(r * s) % L.val, Nat.mod_lt _ L.pos⟩
  obtain ⟨hRA, hL⟩ : R < A ∧ 2 * (B + R) + K * s + 2 ≤ L.val := hcut
  have hmesh : 0 < C.mesh N := by unfold YangMills.WilsonFamily.mesh; positivity
  have hAB : A ≤ B := Nat.ceil_mono (div_le_div_of_nonneg_right hhi hmesh.le)
  have hR : 1 ≤ R := le_max_left _ _
  have hwidth : a + w = B + R := by dsimp [a, w]; omega
  have hspan : w + (d + K * s) + w + 2 ≤ L.val := by dsimp [d]; omega
  have hw : SeamDisjointWindow L a w := by
    exact ⟨by dsimp [a]; omega, by dsimp [a, w]; omega, by omega⟩
  have hx (i : Fin n) : WindowEnclosesSlab L a w (x i)
      (stencilRadius (D.localSection (v i).1).stencil) := by
    haveI : NeZero L.val := ⟨L.ne_zero⟩
    let T : ℕ := ⌈z i YM.timeAxis / C.mesh N⌉₊
    have hAT : A ≤ T := Nat.ceil_mono (div_le_div_of_nonneg_right (hz i).1 hmesh.le)
    have hTB : T ≤ B := Nat.ceil_mono (div_le_div_of_nonneg_right (hz i).2 hmesh.le)
    have hT : T < L.val := by omega
    have hcast := Int.natCast_ceil_eq_ceil (div_nonneg (hlo.trans (hz i).1) hmesh.le)
    have hval : (x i YM.timeAxis).val = T := by
      change ((⌈z i YM.timeAxis / C.mesh N⌉ : ℤ) : ZMod L.val).val = T
      rw [← hcast, Int.cast_natCast, ZMod.val_natCast_of_lt hT]
    have hR' : stencilRadius (D.localSection (v i).1).stencil ≤ R := nativePacketRadius_le D v i
    exact ⟨by rw [hval]; dsimp [a]; omega, by rw [hval]; omega⟩
  have hk (r : ℕ) (hr : r ≤ K) : r * s < L.val := by
    have hm := Nat.mul_le_mul_right s hr
    omega
  have hkval (r : ℕ) (hr : r ≤ K) : (k r).val = r * s := Nat.mod_eq_of_lt (hk r hr)
  have hright (r : ℕ) (hr : r ≤ K) : a + r * s < L.val := by
    have hm := Nat.mul_le_mul_right s hr
    omega
  have hwin (r : ℕ) (hr : r ≤ K) : (a + (k r).val) % L.val + w < L.val := by
    rw [hkval r hr, Nat.mod_eq_of_lt (hright r hr)]
    have hm := Nat.mul_le_mul_right s hr
    omega
  have hpos (r : ℕ) (hr : r ≤ K) :
      (w + (d + r * s) + (L.val - (a + w))) % L.val = (a + (k r).val) % L.val := by
    rw [hkval r hr]
    have heq : w + (d + r * s) + (L.val - (a + w)) = L.val + (a + r * s) := by
      have hh := hw.hi_lt
      dsimp [d]
      omega
    rw [heq, Nat.add_mod_left]
  obtain ⟨M, hMark, hM⟩ := wilsonFamily_reflected_translates_eq_nativeComplexSlabPair_with_mark
    hg D hD N p v x hfit hw hx
  refine ⟨w, d, M, by dsimp [d, a]; omega, hspan, ⟨rfl, rfl, hfit, hg, hw, hMark⟩, ?_⟩
  intro r hr
  have hK : k r = (⟨r * s, hk r hr⟩ : Fin L.val) := Fin.ext (hkval r hr)
  have hnode : alignedRayNodes C N p (nativePacketReflectedPoints z) nativePacketReflectionMask step r =
      Fin.addCases (motive := fun _ => YM.Lattice.Site L)
        (fun i => YangMills.Wilson.timeMirror (x i.rev))
        (fun i => x i + nativeTimeShift L (k r)) := by
    rw [hK]
    exact alignedRayNodes_nativePacket C N p z hstep r (hk r hr)
  have hLag : w + (d + r*s) + w < L.val := by
    have hmul := Nat.mul_le_mul_right s hr
    omega
  have hm := hM (d+r*s) (k r) hLag (hwin r hr) (hpos r hr)
  change (C.finiteMoment N p (nativePacketReflectedTokens D v)
    (Fin.addCases (motive := fun _ => YM.Lattice.Site L)
      (fun i => YangMills.Wilson.timeMirror (x i.rev))
      (fun i => x i + nativeTimeShift L (k r)))).re = _ at hm
  refine (congrArg (fun sites => (C.finiteMoment N p (nativePacketReflectedTokens D v) sites).re)
    hnode).trans ?_
  change _ = nativeComplexSlabRay L (D.beta N p) M d s r
  rw [nativeComplexSlabRay, dif_pos hLag]
  exact hm

/-- The native packet ray after forgetting its pointwise mark identity. -/
theorem nativePacket_exact_slabRay (hg : g.core = NovSUtwo)
    (D : YM.Family g.core) (hD : D.Makes) (v : Fin n → D.book.Token)
    (N p K : ℕ) (z : YangMills.Points n) {lo hi step : ℝ}
    (hlo : 0 ≤ lo) (hhi : lo ≤ hi) (hstep : 0 ≤ step)
    (hz : ∀ i, lo ≤ z i YM.timeAxis ∧ z i YM.timeAxis ≤ hi)
    (hfit : ∀ i, D.ref (v i).1 ≤ N)
    (hcut :
      let C := YangMills.wilsonFamily D
      nativePacketRadius D v < ⌈lo / C.mesh N⌉₊ ∧
        2 * (⌈hi / C.mesh N⌉₊ + nativePacketRadius D v) +
          K * ⌈step / C.mesh N⌉₊ + 2 ≤ (D.side N p).val) :
    let C := YangMills.wilsonFamily D
    let L := D.side N p
    let s := ⌈step / C.mesh N⌉₊
    ∃ (w d : ℕ) (M : ComplexSlabMark (NovSpatialTorus L) w),
      0 < d ∧ w + (d + K * s) + w + 2 ≤ L.val ∧
      ∀ r ≤ K,
        (C.finiteMoment N p (nativePacketReflectedTokens D v)
          (alignedRayNodes C N p (nativePacketReflectedPoints z) nativePacketReflectionMask step r)).re =
          nativeComplexSlabRay L (D.beta N p) M d s r := by
  obtain ⟨w, d, M, hd, hspan, _, hread⟩ :=
    nativePacket_exact_slabRay_with_mark hg D hD v N p K z hlo hhi hstep hz hfit hcut
  exact ⟨w, d, M, hd, hspan, hread⟩

theorem nativePacket_ray_separated (z : YangMills.Points n)
    (hz : Function.Injective (fun i : Fin n => z i))
    (hpos : ∀ i, 0 < z i YM.timeAxis)
    {step : ℝ} (hstep : 0 ≤ step) (r : ℕ) :
    reflectedRayPoint (nativePacketReflectedPoints z) nativePacketReflectionMask step r ∈
      YangMills.WilsonFamily.separated (n + n) := by
  let y := reflectedRayPoint (nativePacketReflectedPoints z) nativePacketReflectionMask step r
  have left (i : Fin n) (a : Fin 4) : y (i.castAdd n) a =
      if a = YM.timeAxis then -z i.rev a else z i.rev a := by
    simp [y, reflectedRayPoint, nativePacketReflectedPoints, nativePacketReflectionMask]
  have right (i : Fin n) (a : Fin 4) : y (i.natAdd n) a =
      z i a + if a = YM.timeAxis then (r : ℝ) * step else 0 := by
    simp only [y, reflectedRayPoint, nativePacketReflectedPoints, nativePacketReflectionMask,
      WithLp.ofLp_toLp, Fin.addCases_right, true_and]
  have cross (i j : Fin n) : y (i.castAdd n) ≠ y (j.natAdd n) := by
    intro h
    have he := congrArg (fun x : YangMills.Spacetime => x YM.timeAxis) h
    rw [left, right] at he
    change -z i.rev YM.timeAxis = z j YM.timeAxis + (r : ℝ) * step at he
    linarith [hpos i.rev, hpos j, mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hstep]
  change Function.Injective (fun i : Fin (n + n) => y i)
  intro i j
  refine Fin.addCases (motive := fun i => y i = y j → i = j) (fun a => ?_) (fun a => ?_) i
  · refine Fin.addCases (motive := fun j => y (a.castAdd n) = y j → a.castAdd n = j)
      (fun b h => ?_) (fun b h => (cross a b h).elim) j
    have hab : z a.rev = z b.rev := by
      ext c
      have hc := congrArg (fun x : YangMills.Spacetime => x c) h
      rw [left, left] at hc
      by_cases he : c = YM.timeAxis <;> simpa [he] using hc
    exact congrArg (fun i : Fin n => i.castAdd n) (by simpa using congrArg Fin.rev (hz hab))
  · refine Fin.addCases (motive := fun j => y (a.natAdd n) = y j → a.natAdd n = j)
      (fun b h => (cross b a h.symm).elim) (fun b h => ?_) j
    have hab : z a = z b := by
      ext c
      have hc := congrArg (fun x : YangMills.Spacetime => x c) h
      rw [right, right] at hc
      exact add_right_cancel hc
    exact congrArg (fun i : Fin n => i.natAdd n) (hz hab)

theorem eventually_nativePacket_readout_with_mark (hg : g.core = NovSUtwo)
    (D : YM.Family g.core) (hD : D.Makes) (v : Fin n → D.book.Token)
    {C : YangMills.WilsonFamily g} (hC : YangMills.wilsonFamily D = C)
    {volumes : ℕ → ℕ} (hVolumes : StrictMono volumes) (hβ : ∀ N p, 0 ≤ C.beta N p)
    (z : YangMills.Points n) {lo hi step : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hstep : 0 ≤ step) (hz : ∀ i, lo ≤ z i YM.timeAxis ∧ z i YM.timeAxis ≤ hi) (K : ℕ) :
    ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      let p := volumes j
      let L := C.period p * C.denominator N
      let β := C.beta N p
      3 ≤ L.val ∧ 0 ≤ β ∧
      let s := ⌈step / C.mesh N⌉₊
      ∃ (w d : ℕ) (M : ComplexSlabMark (NovSpatialTorus L) w),
        0 < d ∧ w + (d + K * s) + w + 2 ≤ L.val ∧
        TransportedNativePacketLiteralMark D hC v N p z lo hi w d M ∧
        ∀ r ≤ K,
          (C.finiteMoment N p (hC ▸ nativePacketReflectedTokens D v)
            (alignedRayNodes C N p (nativePacketReflectedPoints z) nativePacketReflectionMask step r)).re =
            nativeComplexSlabRay L β M d s r := by
  subst C
  let C := YangMills.wilsonFamily D
  let R := nativePacketRadius D v
  let N₀ := Finset.univ.sup fun i => D.ref (v i).1
  filter_upwards [eventually_nativeSingleton_slab_fits C hVolumes hlo hstep R K,
    eventually_nativeSingleton_slab_fits C hVolumes (hlo.trans_le hhi) hstep R K] with j hj₁ hj₂
  filter_upwards [hj₁, hj₂, eventually_ge_atTop N₀] with N hgeom₁ hgeom₂ hN
  have hfit (i : Fin n) : D.ref (v i).1 ≤ N :=
    (Finset.le_sup (f := fun j => D.ref (v j).1) (Finset.mem_univ i)).trans hN
  have hL : 3 ≤ (D.side N (volumes j)).val := by
    change 3 ≤ (C.period (volumes j) * C.denominator N).val
    obtain ⟨_, hB⟩ := hgeom₂
    have hR : 1 ≤ R := le_max_left _ _
    omega
  exact ⟨hL, hβ N (volumes j),
    nativePacket_exact_slabRay_with_mark hg D hD v N (volumes j) K z hlo.le hhi hstep hz hfit
      ⟨hgeom₁.1, hgeom₂.2⟩⟩

/-- For any separated native packet strictly in the future half-space, the
finite same-mark Wilson trace and its polynomial first-difference estimate
pass through the actual matched refinement. The time bounds are on the
packet's physical points and do not depend on the period or mesh. -/
theorem matchedNativePacket_firstDiff_le {run : YangMills.Wilson.Construction g}
    (matched : YangMills.PerturbativeMatching.MatchedRun run) (hg : g.core = NovSUtwo)
    (D : YM.Family g.core) (hD : D.Makes) (hC : YangMills.wilsonFamily D = run.family)
    (v : Fin n → D.book.Token) (z : YangMills.Points n)
    (hinj : Function.Injective (fun i : Fin n => z i))
    {periods : ℕ → ℕ} (hPeriods : StrictMono periods) {step : ℝ}
    (hpos : ∀ i, 0 < z i YM.timeAxis) (hstep : 0 ≤ step) (k : ℕ) :
    let actor := (run.refine periods hPeriods).hierarchy
    let word : Fin (n + n) → run.family.Token := hC ▸ nativePacketReflectedTokens D v
    let G (r : ℕ) := (actor.correlation none (actor.project ∘ word)
      (reflectedRayPoint (nativePacketReflectedPoints z) nativePacketReflectionMask step r)).re
    ((k : ℝ) + 1) * (G k - G (k + 1)) ≤ G 0 := by
  have hβ (N p : ℕ) : 0 ≤ run.family.beta N p := by
    obtain ⟨reference, _, _, h⟩ := matched.trajectory.bare
    obtain ⟨hlo', _⟩ := h N p
    linarith
  classical
  let base := (Finset.univ : Finset (Fin n)).image fun i => z i YM.timeAxis
  let times := insert 1 base
  have htimes : times.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let lo := times.min' htimes
  let hi := times.max' htimes
  have hlo : 0 < lo := by
    have hm : lo ∈ times := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hm with h | h
    · rw [h]
      exact zero_lt_one
    · obtain ⟨i, _, hi'⟩ := Finset.mem_image.mp h
      rw [← hi']
      exact hpos i
  have hhi : lo ≤ hi := Finset.le_max' _ _ (Finset.min'_mem _ _)
  have hz (i : Fin n) : lo ≤ z i YM.timeAxis ∧ z i YM.timeAxis ≤ hi := by
    have hm : z i YM.timeAxis ∈ times := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact ⟨Finset.min'_le _ _ hm, Finset.le_max' _ _ hm⟩
  have hread := eventually_nativePacket_readout_with_mark hg D hD v hC
    (hPeriods.comp (run.refine periods hPeriods).increasing) hβ z hlo hhi hstep hz (k + 1)
  exact matchedAlignedRay_firstDiff_le matched hPeriods (hC ▸ nativePacketReflectedTokens D v)
    (nativePacketReflectedPoints z) nativePacketReflectionMask step
    (nativePacket_ray_separated z hinj hpos hstep) k
    (hread.mono fun _ hj => hj.mono fun _ ⟨hl, hb, w, d, M, hd, hfit, _, hM⟩ =>
      ⟨hl, hb, w, d, _, M, hd, hfit, hM⟩)

end

end NovemberBridge

#print axioms NovemberBridge.nativePacket_exact_slabRay

#print axioms NovemberBridge.matchedNativePacket_firstDiff_le
