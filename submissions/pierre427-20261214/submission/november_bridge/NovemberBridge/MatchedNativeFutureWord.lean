import NovemberBridge.MatchedNativePacketAlignment
import NovemberBridge.MatchedFourOffsetEnvelope

/-!
# The native Wilson slab on the canonical reflected future word

This identifies the list of tokens and points in the matched first-difference
criterion with the native packet that has an exact Wilson slab readout.
-/

set_option autoImplicit false

namespace NovemberBridge

open Filter
open scoped NNReal Topology

noncomputable section

private theorem nativePacket_realize_eq_reflectedPair {g : YangMills.GaugeGroup}
    (D : YM.Family g.core) (w : YM.OS.Future D.book YM.timeAxis) (s : ℝ≥0) (k : ℕ) :
    YM.Word.realize (nativePacketReflectedTokens D (YM.Word.tokens w.val))
      (reflectedRayPoint (nativePacketReflectedPoints (YM.Word.positions w.val))
        nativePacketReflectionMask s k) = reflectedPair w (k * s) := by
  unfold YM.Word.realize
  rw [List.ofFn_add]
  change _ = YM.Word.reflect w.val YM.timeAxis ++ (YM.OS.travel w (k * s)).val
  rw [YM.Word.reflectedPoint]
  congr 1
  · have hlen : w.val.reverse.length = w.val.length := List.length_reverse
    conv_rhs =>
      rw [← List.ofFn_get w.val.reverse, List.map_ofFn, List.ofFn_congr hlen]
    congr 1
    funext i
    have hget : w.val.reverse.get (i.cast hlen.symm) = w.val.get i.rev := by
      simp [List.get_eq_getElem, List.getElem_reverse, Fin.rev, Nat.sub_sub, Nat.add_comm]
    apply Prod.ext
    · change reflectedRayPoint (nativePacketReflectedPoints (YM.Word.positions w.val))
        nativePacketReflectionMask s k (i.castAdd w.val.length) =
        (YM.Signed.reflect YM.timeAxis).move (w.val.reverse.get (i.cast hlen.symm)).1
      rw [hget]
      ext a
      rw [YM.Signed.mirrored]
      simp only [reflectedRayPoint, nativePacketReflectedPoints, nativePacketReflectionMask,
        WithLp.ofLp_toLp, Fin.addCases_left, Bool.true_eq_false, false_and, if_false, add_zero]
      rfl
    · change nativePacketReflectedTokens D (YM.Word.tokens w.val) (i.castAdd w.val.length) =
        D.book.reflectedToken YM.timeAxis (w.val.reverse.get (i.cast hlen.symm)).2
      rw [hget]
      exact Fin.addCases_left i
  · change _ = YM.Word.carry w.val (((k * s : ℝ≥0) : ℝ) • YM.basis YM.timeAxis)
    unfold YM.Word.carry
    conv_rhs => rw [← List.ofFn_get w.val, List.map_ofFn]
    congr 1
    funext i
    apply Prod.ext
    · dsimp only [Function.comp_apply]
      ext a
      simp only [reflectedRayPoint, nativePacketReflectedPoints, nativePacketReflectionMask,
        WithLp.ofLp_toLp, Fin.addCases_right, true_and, YM.Word.positions,
        NNReal.coe_mul, NNReal.coe_natCast]
      by_cases ha : a = YM.timeAxis <;> simp [ha]
    · simp only [Function.comp_apply, nativePacketReflectedTokens, Fin.addCases_right, YM.Word.tokens]

private theorem correlation_realize {g : YangMills.GaugeGroup} {C : YangMills.WilsonFamily g}
    {L : YM.Register g.core} (T : YangMills.Hierarchy C) {n : ℕ} (token : L.Token → T.Tag)
    (v : Fin n → L.Token) (x : YangMills.Points n) :
    T.correlation none (token ∘ YM.Word.tokens (YM.Word.realize v x))
      (YM.Word.positions (YM.Word.realize v x)) = T.correlation none (token ∘ v) x := by
  let w := YM.Word.realize v x
  have hn : w.length = n := List.length_ofFn
  have hv : (fun i : Fin w.length => v (Fin.cast hn i)) = YM.Word.tokens w := by
    funext i
    simp [YM.Word.tokens, w, YM.Word.realize, List.get_eq_getElem, Fin.cast]
  have hx : WithLp.toLp 2 (fun i : Fin w.length => x (Fin.cast hn i)) = YM.Word.positions w := by
    ext i a
    simp [YM.Word.positions, YM.Word.realize, w, List.get_eq_getElem, Fin.cast]
  change T.correlation none (token ∘ YM.Word.tokens w) (YM.Word.positions w) = _
  rw [← hv, ← hx]
  have reindex (m : ℕ) (h : m = n) :
      T.correlation none (token ∘ fun i : Fin m => v (Fin.cast h i))
        (WithLp.toLp 2 fun i : Fin m => x (Fin.cast h i)) = T.correlation none (token ∘ v) x := by
    subst m
    rfl
  exact reindex w.length hn


private theorem matchedNativeWord_alignedPoint_readout {g : YangMills.GaugeGroup}
    {C : YM.Family g.core} {p : YM.Extraction.Order} {S : YM.Table C.book}
    (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    {periods : ℕ → ℕ} (hPeriods : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hPeriods).indices)
    (w : YM.OS.Future C.book YM.timeAxis) (s : ℝ≥0) (j : ℕ) :
    let T := (refine periods hPeriods).hierarchy
    (T.correlation none (T.project ∘ nativePacketReflectedTokens C (YM.Word.tokens w.val))
      (reflectedRayPoint (nativePacketReflectedPoints (YM.Word.positions w.val))
        nativePacketReflectionMask s j)).re = unselectedWordGram S w (j * s) := by
  intro T
  let R := NativeRefinementReadout.of_ordered_smearing (F := F) matched rfl hChosen
  rw [final_unselected_gram_eq_correlation F w (j * s), ← R.readout w (j * s)]
  let v := nativePacketReflectedTokens C (YM.Word.tokens w.val)
  let x := reflectedRayPoint (nativePacketReflectedPoints (YM.Word.positions w.val))
    nativePacketReflectionMask s j
  change (T.correlation none (T.project ∘ v) x).re =
    (T.correlation none (T.project ∘ YM.Word.tokens (reflectedPair w (j * s)))
      (YM.Word.positions (reflectedPair w (j * s)))).re
  rw [← nativePacket_realize_eq_reflectedPair C w s j]
  exact (congrArg Complex.re (correlation_realize T (L := C.book) T.project v x)).symm

/-- The literal finite moment using the ray with one snapped lattice stride
for all forward nodes. The period coordinate is the actual Wilson period;
the refinement indices are applied by its consumer. -/
def alignedNativeWordMoment {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    (w : YM.OS.Future C.book YM.timeAxis) (s : ℝ≥0) (j m N : ℕ) : ℝ :=
  let family := YangMills.wilsonFamily C
  (family.finiteMoment N m (nativePacketReflectedTokens C (YM.Word.tokens w.val))
    (alignedRayNodes family N m (nativePacketReflectedPoints (YM.Word.positions w.val))
      nativePacketReflectionMask s j)).re

private theorem finiteMoment_rounded_realize {g : YangMills.GaugeGroup}
    (C : YangMills.WilsonFamily g) {L : YM.Register g.core} (token : L.Token → C.Token)
    {n : ℕ} (v : Fin n → L.Token) (x : YangMills.Points n) (m N : ℕ) :
    let w := YM.Word.realize v x
    C.finiteMoment N m (token ∘ YM.Word.tokens w)
        (roundedPointNodes C N m (YM.Word.positions w)) =
      C.finiteMoment N m (token ∘ v) (roundedPointNodes C N m x) := by
  let w := YM.Word.realize v x
  have hn : w.length = n := List.length_ofFn
  have hv : (fun i : Fin w.length => v (Fin.cast hn i)) = YM.Word.tokens w := by
    funext i
    simp [YM.Word.tokens, w, YM.Word.realize, List.get_eq_getElem, Fin.cast]
  have hx : WithLp.toLp 2 (fun i : Fin w.length => x (Fin.cast hn i)) = YM.Word.positions w := by
    ext i a
    simp [YM.Word.positions, YM.Word.realize, w, List.get_eq_getElem, Fin.cast]
  change C.finiteMoment N m (token ∘ YM.Word.tokens w)
      (roundedPointNodes C N m (YM.Word.positions w)) = _
  rw [← hv, ← hx]
  have reindex (k : ℕ) (h : k = n) :
      C.finiteMoment N m (token ∘ fun i : Fin k => v (Fin.cast h i))
        (roundedPointNodes C N m (WithLp.toLp 2 fun i : Fin k => x (Fin.cast h i))) =
      C.finiteMoment N m (token ∘ v) (roundedPointNodes C N m x) := by
    subst k
    rfl
  exact reindex w.length hn

/-- At each admissible fixed period the slab-aligned and literal reflected
word moments tend to the same period value on the full mesh sequence.
This compares both observables on the same Wilson family at each cutoff. -/
theorem alignedNativeWordMoment_sub_literal_tendsto_at_fixed_period
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    (w : YM.OS.Future C.book YM.timeAxis) (s : ℝ≥0) (j m : ℕ)
    (hpatch : reflectedRayPoint
      (nativePacketReflectedPoints (YM.Word.positions w.val)) nativePacketReflectionMask s j ∈
        YangMills.Wilson.periodPatch (YangMills.wilsonFamily C) m (w.val.length + w.val.length)) :
    Tendsto (fun N => alignedNativeWordMoment w s j m N -
      ((YangMills.wilsonFamily C).finiteMoment N m (id ∘ YM.Word.tokens (reflectedPair w (j * s)))
        (roundedPointNodes (YangMills.wilsonFamily C) N m
          (YM.Word.positions (reflectedPair w (j * s))))).re) atTop (𝓝 0) := by
  let W := YangMills.wilsonFamily C
  let v := nativePacketReflectedTokens C (YM.Word.tokens w.val)
  let z := nativePacketReflectedPoints (YM.Word.positions w.val)
  let x := reflectedRayPoint z nativePacketReflectionMask s j
  have hA := finiteMoment_tendsto_at_fixed_point matched.fixedPeriodLimits v hpatch
    (fun N => alignedRayNodes W N m z nativePacketReflectionMask s j)
    (alignedRayNodes_tendsto hpatch)
  have hL := finiteMoment_tendsto_at_fixed_point matched.fixedPeriodLimits v hpatch
    (fun N => roundedPointNodes W N m x) (roundedPointNodes_tendsto hpatch)
  have heq (N : ℕ) :
      W.finiteMoment N m (id ∘ YM.Word.tokens (reflectedPair w (j * s)))
        (roundedPointNodes W N m (YM.Word.positions (reflectedPair w (j * s)))) =
      W.finiteMoment N m v (roundedPointNodes W N m x) := by
    rw [← nativePacket_realize_eq_reflectedPair C w s j]
    exact finiteMoment_rounded_realize W id v x m N
  have hLiteral : Tendsto (fun N =>
      (W.finiteMoment N m (id ∘ YM.Word.tokens (reflectedPair w (j * s)))
        (roundedPointNodes W N m (YM.Word.positions (reflectedPair w (j * s))))).re)
      atTop (𝓝 (YangMills.Wilson.periodValue matched.kernels m v x).re) :=
    ((Complex.continuous_re.tendsto _).comp hL).congr'
      (Eventually.of_forall fun N => congrArg Complex.re (heq N).symm)
  have hAligned : Tendsto (fun N => alignedNativeWordMoment w s j m N) atTop
      (𝓝 (YangMills.Wilson.periodValue matched.kernels m v x).re) :=
    (Complex.continuous_re.tendsto _).comp hA
  simpa only [sub_self] using hAligned.sub hLiteral

/-- The rounded-versus-aligned error vanishes in the mesh at each
eventually admissible period of the same selected refinement. -/
theorem eventually_alignedNativeWordMoment_sub_literal_tendsto
    {g : YangMills.GaugeGroup} {C : YM.Family g.core} {p : YM.Extraction.Order}
    {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    (w : YM.OS.Future C.book YM.timeAxis) (s : ℝ≥0) (j : ℕ) :
    let R := NativeRefinementReadout.of_ordered_smearing (F := F) matched rfl hChosen
    ∀ᶠ k in atTop, Tendsto (fun N =>
      alignedNativeWordMoment w s j ((periods ∘ (refine periods hp).indices) k) N -
        (finiteReflectedMoment ⟨YangMills.wilsonFamily C, refine⟩ periods hp R.token w (j*s) k N).re)
      atTop (𝓝 0) := by
  intro R
  have hsep := nativePacket_ray_separated (YM.Word.positions w.val) w.property.1
    (fun i => w.property.2 _ (List.get_mem _ _)) s.2 j
  filter_upwards [eventually_periodPatch (C := YangMills.wilsonFamily C) hsep
    (hp.comp (refine periods hp).increasing)] with k hk
  have ht := alignedNativeWordMoment_sub_literal_tendsto_at_fixed_period matched w s j
    ((periods ∘ (refine periods hp).indices) k) hk
  have htoken : R.token = id := rfl
  rw [htoken]
  exact ht

/-- A centered envelope proved on the exact slab-aligned rays applies to
the literal reflected-word moments with the same prefactor and the same
cutoff-dependent center. The rounding contribution vanishes in the mesh
at each eventually admissible fixed period. -/
theorem hasRoundedCenteredEnvelope_of_alignedNativeWord
    {g : YangMills.GaugeGroup} {C : YM.Family g.core} {p : YM.Extraction.Order}
    {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    (s : ℝ≥0) (M : ℝ)
    (hAligned : ∀ w : YM.OS.Future C.book YM.timeAxis,
      ∃ (K : ℝ) (center : ℕ → ℕ → ℝ), ∃ᶠ j : ℕ in atTop,
        ∀ η : ℝ, 0 < η → ∃ᶠ k in atTop, ∃ᶠ N in atTop,
          let A (i : ℕ) := alignedNativeWordMoment w s i
            ((periods ∘ (refine periods hp).indices) k) N
          |A (2 * j) - center k N| + |A (2 * j + 1) - center k N| ≤
            K * Real.exp (-(2 * j * (s : ℝ) * M)) + η) :
    HasRoundedCenteredEnvelope
      (NativeRefinementReadout.of_ordered_smearing (F := F) matched rfl hChosen) s M := by
  let run : YangMills.Wilson.Construction g := ⟨YangMills.wilsonFamily C, refine⟩
  let R := NativeRefinementReadout.of_ordered_smearing (F := F) matched rfl hChosen
  intro w
  obtain ⟨K, center, h⟩ := hAligned w
  refine ⟨K, center, h.mono fun j hj η hη => ?_⟩
  let A (k N i : ℕ) := alignedNativeWordMoment w s i
    ((periods ∘ (refine periods hp).indices) k) N
  let L (k N i : ℕ) := (finiteReflectedMoment run periods hp R.token w (i*s) k N).re
  have hnear : ∀ᶠ k in atTop, ∀ᶠ N in atTop,
      |A k N (2*j) - L k N (2*j)| < η/4 ∧
      |A k N (2*j+1) - L k N (2*j+1)| < η/4 := by
    filter_upwards [eventually_alignedNativeWordMoment_sub_literal_tendsto F matched hp hChosen w s
      (2*j), eventually_alignedNativeWordMoment_sub_literal_tendsto F matched hp hChosen w s
      (2*j+1)] with k h₀ h₁
    filter_upwards [(Metric.tendsto_nhds.mp h₀) (η/4) (by positivity),
      (Metric.tendsto_nhds.mp h₁) (η/4) (by positivity)] with N hN₀ hN₁
    exact ⟨by simpa only [A, L, R, run, Real.dist_eq, sub_zero] using hN₀,
      by simpa only [A, L, R, run, Real.dist_eq, sub_zero] using hN₁⟩
  refine ((hj (η/2) (by positivity)).and_eventually hnear).mono fun k hk =>
    (hk.1.and_eventually hk.2).mono fun N hN => ?_
  have hAl : |A k N (2*j) - center k N| + |A k N (2*j+1) - center k N| ≤
      K * Real.exp (-(2 * j * (s : ℝ) * M)) + η/2 := hN.1
  have h₀ := abs_sub_le (L k N (2*j)) (A k N (2*j)) (center k N)
  have h₁ := abs_sub_le (L k N (2*j+1)) (A k N (2*j+1)) (center k N)
  rw [abs_sub_comm (L k N (2*j)) (A k N (2*j))] at h₀
  rw [abs_sub_comm (L k N (2*j+1)) (A k N (2*j+1))] at h₁
  have hFinal : |L k N (2*j) - center k N| + |L k N (2*j+1) - center k N| ≤
      K * Real.exp (-(2 * j * (s : ℝ) * M)) + η :=
    by linarith [hN.2.1, hN.2.2]
  simpa only [L, run, R, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hFinal

#print axioms hasRoundedCenteredEnvelope_of_alignedNativeWord
#print axioms alignedNativeWordMoment_sub_literal_tendsto_at_fixed_period
#print axioms eventually_alignedNativeWordMoment_sub_literal_tendsto

theorem alignedNativeWordMoment_ordered_limits {g : YangMills.GaugeGroup}
    {C : YM.Family g.core} {p : YM.Extraction.Order} {S : YM.Table C.book}
    (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    {periods : ℕ → ℕ} (hPeriods : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hPeriods).indices)
    (w : YM.OS.Future C.book YM.timeAxis) (s : ℝ≥0) (j : ℕ) :
    let m := periods ∘ (refine periods hPeriods).indices
    ∃ b : ℕ → ℝ,
      (∀ᶠ l in atTop, Tendsto (fun N => alignedNativeWordMoment w s j (m l) N)
        atTop (𝓝 (b l))) ∧ Tendsto b atTop (𝓝 (unselectedWordGram S w (j * s))) := by
  intro m
  let v := nativePacketReflectedTokens C (YM.Word.tokens w.val)
  let z := nativePacketReflectedPoints (YM.Word.positions w.val)
  have hsep := nativePacket_ray_separated (YM.Word.positions w.val) w.property.1
    (fun i => w.property.2 _ (List.get_mem _ _)) s.2 j
  obtain ⟨hInner, hOuter⟩ := matchedAlignedRayPointReturns matched hPeriods v z
    nativePacketReflectionMask s j hsep
  refine ⟨fun l => (YangMills.Wilson.periodValue matched.kernels (m l) v
    (reflectedRayPoint z nativePacketReflectionMask s j)).re, ?_, ?_⟩
  · exact hInner.mono fun _ h => (Complex.continuous_re.tendsto _).comp h
  · rw [← matchedNativeWord_alignedPoint_readout F matched hPeriods hChosen w s j]
    exact (Complex.continuous_re.tendsto _).comp hOuter

/-- Any bound strictly above the continuum return bounds the corresponding
aligned Wilson return eventually at both successive limits. -/
theorem eventually_alignedNativeWordMoment_lt {g : YangMills.GaugeGroup}
    {C : YM.Family g.core} {p : YM.Extraction.Order} {S : YM.Table C.book}
    (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    {periods : ℕ → ℕ} (hPeriods : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hPeriods).indices)
    (w : YM.OS.Future C.book YM.timeAxis) (s : ℝ≥0) (j : ℕ) {B : ℝ}
    (hB : unselectedWordGram S w (j * s) < B) :
    ∀ᶠ l in atTop, ∀ᶠ N in atTop,
      alignedNativeWordMoment w s j ((periods ∘ (refine periods hPeriods).indices) l) N < B := by
  obtain ⟨b, hInner, hOuter⟩ := alignedNativeWordMoment_ordered_limits F matched hPeriods hChosen w s j
  filter_upwards [hInner, hOuter.eventually_lt_const hB] with _ hl hlt
  exact hl.eventually_lt_const hlt

/-- A fixed aligned offset is within any positive tolerance of the
unselected continuum Gram in the ordered period and mesh filters. -/
theorem eventually_alignedNativeWordMoment_abs_sub_lt {g : YangMills.GaugeGroup}
    {C : YM.Family g.core} {p : YM.Extraction.Order} {S : YM.Table C.book}
    (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    (word : YM.OS.Future C.book YM.timeAxis) (step : ℝ≥0) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      |alignedNativeWordMoment word step n ((periods ∘ (refine periods hp).indices) j) N -
        unselectedWordGram S word (n * step)| < ε := by
  obtain ⟨b, hMesh, hPeriod⟩ :=
    alignedNativeWordMoment_ordered_limits F matched hp hChosen word step n
  have hHalf : 0 < ε / 2 := half_pos hε
  filter_upwards [hMesh, (Metric.tendsto_nhds.mp hPeriod) (ε / 2) hHalf] with j hj hb
  filter_upwards [(Metric.tendsto_nhds.mp hj) (ε / 2) hHalf] with N hN
  have h := dist_triangle
    (alignedNativeWordMoment word step n ((periods ∘ (refine periods hp).indices) j) N)
    (b j) (unselectedWordGram S word (n * step))
  simp only [Real.dist_eq] at hb hN h
  linarith

/-- The same-cutoff comparison on the exact slab-aligned ray can be used
in place of the independently rounded four-offset comparison. Both affine
expressions have the same native ordered limit on the given word. -/
theorem alignedNativeWord_fourOffset_iff_unselected {g : YangMills.GaugeGroup}
    {C : YM.Family g.core} {p : YM.Extraction.Order} {S : YM.Table C.book}
    (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    {periods : ℕ → ℕ} (hPeriods : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hPeriods).indices)
    (w : YM.OS.Future C.book YM.timeAxis) (s : ℝ≥0) (M : ℝ) :
    let m := periods ∘ (refine periods hPeriods).indices
    (∀ η : ℝ, 0 < η → ∃ᶠ l in atTop, ∃ᶠ N in atTop,
      let A (j : ℕ) := alignedNativeWordMoment w s j (m l) N
      A 2 - A 3 ≤ Real.exp (-(2 * (s : ℝ) * M)) * (A 0 - A 1) + η) ↔
      unselectedWordGram S w (2 * s) - unselectedWordGram S w (3 * s) ≤
        Real.exp (-(2 * (s : ℝ) * M)) * (unselectedWordGram S w 0 - unselectedWordGram S w s) := by
  intro m
  set q := Real.exp (-(2 * (s : ℝ) * M))
  obtain ⟨b₀, h₀, hb₀⟩ := alignedNativeWordMoment_ordered_limits F matched hPeriods hChosen w s 0
  obtain ⟨b₁, h₁, hb₁⟩ := alignedNativeWordMoment_ordered_limits F matched hPeriods hChosen w s 1
  obtain ⟨b₂, h₂, hb₂⟩ := alignedNativeWordMoment_ordered_limits F matched hPeriods hChosen w s 2
  obtain ⟨b₃, h₃, hb₃⟩ := alignedNativeWordMoment_ordered_limits F matched hPeriods hChosen w s 3
  have hInner := ((h₂.and h₃).and (h₀.and h₁)).mono fun _ h =>
    (h.1.1.sub h.1.2).sub ((h.2.1.sub h.2.2).const_mul q)
  have hOuter := (hb₂.sub hb₃).sub ((hb₀.sub hb₁).const_mul q)
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul] at hOuter
  constructor
  · intro h
    apply sub_nonpos.mp
    refine le_of_ordered_frequently hInner hOuter fun η hη => ?_
    exact (h η hη).mono fun l hl => hl.mono fun N hN => by linarith
  · intro h η hη
    have he := ordered_eventually_of_le hInner hOuter (sub_nonpos.mpr h) η hη
    exact (he.mono fun l hl => (hl.mono fun N hN => by linarith).frequently).frequently

/-- The exact slab-aligned finite criterion on all native words gives the
gap statement through the common unselected continuum word table. -/
theorem matched_invariantMassGap_of_aligned_four_offset {g : YangMills.GaugeGroup}
    {C : YM.Family g.core} {p : YM.Extraction.Order} {S : YM.Table C.book}
    (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    {step : ℝ≥0} {M : ℝ} (hstep : 0 < step) (hM : 0 < M)
    (hcut : ∀ (word : YM.OS.Future C.book YM.timeAxis) (η : ℝ), 0 < η →
      ∃ᶠ j : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
        let J := (periods ∘ (refine periods hp).indices) j
        let A (i : ℕ) := alignedNativeWordMoment word step i J N
        A 2 - A 3 ≤ Real.exp (-(2*(step : ℝ)*M))*(A 0 - A 1) + η) :
    (YangMills.view F.action).HasMassGap M := by
  let R := NativeRefinementReadout.of_ordered_smearing (F := F) matched rfl hChosen
  apply matched_invariantMassGap_of_rounded_four_offset matched R hstep hM
  apply (roundedFourOffsetBound_iff_unselected matched R step M).mpr
  intro word
  exact (alignedNativeWord_fourOffset_iff_unselected F matched hp hChosen word step M).mp (hcut word)

/-- The packet slab estimate applies to the exact reflected native future
word in the November gap criterion. The shared Wilson family and chosen
periods supply the native readout through the existing ordered smearing. -/
theorem matchedNativeFutureWord_firstDiff_le {g : YangMills.GaugeGroup}
    {run : YangMills.Wilson.Construction g} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    (matched : YangMills.PerturbativeMatching.MatchedRun run) (hg : g.core = NovSUtwo)
    (hFamily : run.family = YangMills.wilsonFamily C)
    {periods : ℕ → ℕ} (hPeriods : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (run.refine periods hPeriods).indices)
    (w : YM.OS.Future C.book YM.timeAxis) (s : ℝ≥0) (k : ℕ) :
    ((k : ℝ) + 1) * (unselectedWordGram S w (k * s) -
      unselectedWordGram S w ((k + 1) * s)) ≤ unselectedWordGram S w 0 := by
  cases run with
  | mk family refine =>
    dsimp only at hFamily
    subst family
    let T := (refine periods hPeriods).hierarchy
    let v := YM.Word.tokens w.val
    let z := YM.Word.positions w.val
    let P := reflectedRayPoint (nativePacketReflectedPoints z) nativePacketReflectionMask s
    let G (j : ℕ) := (T.correlation none (T.project ∘ nativePacketReflectedTokens C v) (P j)).re
    have hG (j : ℕ) : G j = unselectedWordGram S w (j * s) :=
      matchedNativeWord_alignedPoint_readout F matched hPeriods hChosen w s j
    have hh := matchedNativePacket_firstDiff_le matched hg C F.room.cutoff rfl v z w.property.1
      hPeriods (fun i => w.property.2 _ (List.get_mem _ _)) (show 0 ≤ (s : ℝ) from s.2) k
    change ((k : ℝ) + 1) * (G k - G (k + 1)) ≤ G 0 at hh
    simpa only [hG, Nat.cast_succ, Nat.cast_zero, zero_mul] using hh

end

end NovemberBridge

#print axioms NovemberBridge.matchedNativeFutureWord_firstDiff_le

#print axioms NovemberBridge.alignedNativeWord_fourOffset_iff_unselected
