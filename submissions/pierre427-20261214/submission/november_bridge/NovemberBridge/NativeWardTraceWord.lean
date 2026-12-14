import NovemberBridge.FamilyTraceFields
import NovemberBridge.NativeWardTraceLowEnergy
import NovemberBridge.MatchedNativeFutureWord

/-! The centered native Ward trace as an actual positive-time singleton. -/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.NativeWardTraceWord

open YM YM.Boundary YM.Spec YM.TraceExtension MeasureTheory Set Filter
open NativeWardTraceLowEnergy
open scoped NNReal Topology

variable {G : YM.Gauge} {C : YM.Family G} {p : YM.Extraction.Order}
  {S : YM.Table C.book} (F : YM.Spec.Final C p S)

/-- The native microscopic representative of the same centered grade-four
label used by the phase trace measure. -/
def nativeWardTraceToken : C.book.Token :=
  ⟨4, S.representative 4 (center F)⟩

private def wardSingleton (token : C.book.Token) (t : ℝ≥0) (ht : 0 < t) :
    YM.OS.Future C.book YM.timeAxis := by
  let w : C.book.Word := [((t : ℝ) • YM.basis YM.timeAxis, token)]
  refine ⟨w, ?_, ?_⟩
  · rw [Word.locations]
    simp [w]
  · intro q hq
    rcases List.mem_singleton.mp hq with rfl
    simpa using ht

/-- A positive time-axis insertion of the native trace. -/
def nativeWardTraceWord (t : ℝ≥0) (ht : 0 < t) : YM.OS.Future C.book YM.timeAxis :=
  wardSingleton (nativeWardTraceToken F) t ht

/-- Keep the positive-time site and replace the native token by its
microscopic time adjoint. -/
def nativeWardAdjointWord (t : ℝ≥0) (ht : 0 < t) : YM.OS.Future C.book YM.timeAxis :=
  wardSingleton (C.book.reflectedToken YM.timeAxis (nativeWardTraceToken F)) t ht

private theorem wardSingleton_time_range (token : C.book.Token) (t : ℝ≥0) (ht : 0 < t) :
    ∀ i : Fin (wardSingleton token t ht).val.length,
      YM.Word.positions (wardSingleton token t ht).val i YM.timeAxis = (t : ℝ) := by
  intro i
  change Fin 1 at i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [wardSingleton, Word.positions, YM.points]

theorem nativeWardTraceWord_time_range (t : ℝ≥0) (ht : 0 < t) :
    ∀ i : Fin (nativeWardTraceWord F t ht).val.length,
      YM.Word.positions (nativeWardTraceWord F t ht).val i YM.timeAxis = (t : ℝ) :=
  wardSingleton_time_range (nativeWardTraceToken F) t ht

theorem nativeWardAdjointWord_time_range (t : ℝ≥0) (ht : 0 < t) :
    ∀ i : Fin (nativeWardAdjointWord F t ht).val.length,
      YM.Word.positions (nativeWardAdjointWord F t ht).val i YM.timeAxis = (t : ℝ) :=
  wardSingleton_time_range (C.book.reflectedToken YM.timeAxis (nativeWardTraceToken F)) t ht

theorem nativeWardTraceToken_class :
    S.classTokens (nativeWardTraceToken F) = ⟨4, center F⟩ :=
  familyTokenClass C S 4 (center F)

/-- Evaluate the centered trace against all exterior words of S. Only the
subtraction coefficient is computed in the selected phase. -/
theorem nativeWardTrace_exterior :
    S.spectra 4 (center F) = fun e =>
      S.read e.point (Fin.cons ⟨4, S.representative 4 (stressTrace F.sector.energy)⟩ e.letter) -
        euclideanVEV S (selected F) (stressTrace F.sector.energy) *
          S.read e.point (Fin.cons ⟨4, S.representative 4 (S.unit 4)⟩ e.letter) := by
  rw [familyFieldReplies C S]
  funext e
  change S.injectFront e.letter e.point 4 (S.representative 4 (center F)) = _
  rw [S.head_read, YM.TraceExtension.center, YM.TraceExtension.theta, centerIn, sub_eq_add_neg, ← neg_smul, map_add, map_smul]
  have split := familyFrontAffine C S e.point e.letter
    (S.representative 4 (stressTrace F.sector.energy)) (S.representative 4 (S.unit 4))
    (-euclideanVEV S (selected F) (stressTrace F.sector.energy))
  rw [neg_mul, ← sub_eq_add_neg] at split
  refine Eq.trans ?_ split
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rw [Fin.cons_succ]; rfl

theorem nativeWardTraceToken_reflected_class :
    S.classTokens (C.book.reflectedToken YM.timeAxis (nativeWardTraceToken F)) =
      ⟨4, center F⟩ := by
  change (⟨4, S.project 4 (C.book.adj 4 YM.timeAxis (S.representative 4 (center F)))⟩ : S.Tag) = _
  have h : S.adj F.room.kernel.spin 4 YM.timeAxis (center F) = center F :=
    trace_adj F.phase.transport.conserved F.phase.transport.spin F.phase.transport.spots
      (selected_respects F) (selected_hierarchy F)
  rw [← S.adj_project (H := F.room.kernel.spin), S.rep, h]

private theorem opposed_coordinate (r : ℝ) (i : Fin 2) (a : YM.Axis) :
    opposed r i a =
      (if i = 0 then -(r / 2) else r / 2) * (YM.basis YM.timeAxis) a := by
  fin_cases i <;> fin_cases a <;>
    simp [opposed, pairH, YM.Bid.bothH, YM.Boundary.place, YM.position, Fin.snoc, Fin.append, Fin.addCases, YM.timeAxis]

private theorem wardSingleton_complexGram_eq_point (T : YM.Table C.book)
    (hT : T.Hierarchy) (hrespects : T.respects S) (token : C.book.Token)
    (hToken : S.classTokens token = ⟨4, center F⟩)
    (hAdjoint : S.classTokens (C.book.reflectedToken YM.timeAxis token) = ⟨4, center F⟩)
    (t : ℝ≥0) (ht : 0 < t) (s : ℝ≥0) :
    let u : ℝ≥0 := t + s / 2
    let w := wardSingleton token t ht
    T.gram YM.timeAxis w.val (YM.OS.travel w s).val =
      S.useAt T (opposed ((2 : ℝ) * u)) (fun _ => ⟨4, center F⟩) := by
  intro u
  let v : Fin 2 → C.book.Token :=
    Fin.cons (C.book.reflectedToken YM.timeAxis token)
      (fun _ => token)
  let x := opposed ((2 : ℝ) * u)
  let w := wardSingleton token t ht
  let y := ((s : ℝ) / 2) • YM.basis YM.timeAxis
  have hu : 0 < u := ht.trans_le (le_add_of_nonneg_right (by positivity))
  have hx : x ∈ YM.conf 2 := by
    have he : x = place (0 : SpacePoints 2) (pairH u) := by
      unfold x opposed
      rw [show (2 * (u : ℝ)) / 2 = u by ring]
    rw [he]
    exact clear (east_pairH hu) _
  have hw : YM.Word.reflect w.val YM.timeAxis ++ (YM.OS.travel w s).val =
      YM.Word.carry (YM.Word.realize v x) y := by
    have hp₀ :
        x 0 + y = (YM.Signed.reflect YM.timeAxis).move ((t : ℝ) • YM.basis YM.timeAxis) := by
      ext a
      rw [YM.Signed.mirrored]
      change x 0 a + ((s : ℝ) / 2) * (YM.basis YM.timeAxis) a = _
      rw [opposed_coordinate]
      simp only [↓reduceIte]
      have hu' : (u : ℝ) = (t : ℝ) + (s : ℝ) / 2 := by simp [u]
      rw [hu']
      by_cases ha : a = YM.timeAxis <;> simp [ha]
    have hp₁ :
        x 1 + y = (t : ℝ) • YM.basis YM.timeAxis + (s : ℝ) • YM.basis YM.timeAxis := by
      ext a
      change x 1 a + ((s : ℝ) / 2) * (YM.basis YM.timeAxis) a =
        (t : ℝ) * (YM.basis YM.timeAxis) a + (s : ℝ) * (YM.basis YM.timeAxis) a
      rw [opposed_coordinate]
      have hu' : (u : ℝ) = (t : ℝ) + (s : ℝ) / 2 := by simp [u]
      rw [hu']
      by_cases ha : a = YM.timeAxis
      · simp [ha]
        ring
      · simp [ha]
    rw [YM.Word.reflectedPoint]
    simp [w, wardSingleton, YM.OS.travel, YM.Word.carry, YM.Word.realize,
      List.ofFn_succ, v, hp₀, hp₁]
  have htags : S.classTokens ∘ v = fun _ => (⟨4, center F⟩ : S.Tag) := by
    funext i
    fin_cases i
    · exact hAdjoint
    · exact hToken
  change T.expect (YM.Word.reflect w.val YM.timeAxis ++ (YM.OS.travel w s).val) =
    S.useAt T x (fun _ => ⟨4, center F⟩)
  rw [hw, YM.OS.invariance hT.translations ((Word.realized v x).mpr hx), T.readAt]
  rw [← S.at_project T hT.laws.toSymmetric hrespects hx v, htags]

private theorem nativeWardTrace_complexGram_eq_point (T : YM.Table C.book)
    (hT : T.Hierarchy) (hrespects : T.respects S) (t : ℝ≥0) (ht : 0 < t) (s : ℝ≥0) :
    let u : ℝ≥0 := t + s / 2
    let w := nativeWardTraceWord F t ht
    T.gram YM.timeAxis w.val (YM.OS.travel w s).val =
      S.useAt T (opposed ((2 : ℝ) * u)) (fun _ => ⟨4, center F⟩) :=
  wardSingleton_complexGram_eq_point F T hT hrespects (nativeWardTraceToken F)
    (nativeWardTraceToken_class F) (nativeWardTraceToken_reflected_class F) t ht s

private theorem nativeWardAdjoint_complexGram_eq_point (T : YM.Table C.book)
    (hT : T.Hierarchy) (hrespects : T.respects S) (t : ℝ≥0) (ht : 0 < t) (s : ℝ≥0) :
    let u : ℝ≥0 := t + s / 2
    let w := nativeWardAdjointWord F t ht
    T.gram YM.timeAxis w.val (YM.OS.travel w s).val =
      S.useAt T (opposed ((2 : ℝ) * u)) (fun _ => ⟨4, center F⟩) := by
  have hDouble : C.book.reflectedToken YM.timeAxis
      (C.book.reflectedToken YM.timeAxis (nativeWardTraceToken F)) = nativeWardTraceToken F := by
    unfold YM.Register.reflectedToken
    simp
  apply wardSingleton_complexGram_eq_point F T hT hrespects
    (C.book.reflectedToken YM.timeAxis (nativeWardTraceToken F))
    (nativeWardTraceToken_reflected_class F) _ t ht s
  rw [hDouble]
  exact nativeWardTraceToken_class F

/-- The co-temporal native adjoint and original packet have the same
separated Gram on the final table. -/
theorem nativeWardAdjoint_gram_eq_trace (t : ℝ≥0) (ht : 0 < t) (s : ℝ≥0) :
    unselectedWordGram S (nativeWardAdjointWord F t ht) s =
      unselectedWordGram S (nativeWardTraceWord F t ht) s := by
  change (S.gram YM.timeAxis (nativeWardAdjointWord F t ht).val
      (YM.OS.travel (nativeWardAdjointWord F t ht) s).val).re =
    (S.gram YM.timeAxis (nativeWardTraceWord F t ht).val
      (YM.OS.travel (nativeWardTraceWord F t ht) s).val).re
  rw [nativeWardAdjoint_complexGram_eq_point F S F.room.kernel (fun _ => le_rfl) t ht s,
    nativeWardTrace_complexGram_eq_point F S F.room.kernel (fun _ => le_rfl) t ht s]

/-- Read the unselected singleton Gram on the same grade-four center. -/
theorem nativeWardTrace_gram_eq_point (t : ℝ≥0) (ht : 0 < t) (s : ℝ≥0) :
    let u : ℝ≥0 := t + s / 2
    unselectedWordGram S (nativeWardTraceWord F t ht) s =
      (S.useAt S (opposed ((2 : ℝ) * u)) (fun _ => ⟨4, center F⟩)).re :=
  congrArg Complex.re
    (nativeWardTrace_complexGram_eq_point F S F.room.kernel (fun _ => le_rfl) t ht s)

/-- The same native representative reads the selected-centered trace in
each character, without recentering the field separately in that character. -/
theorem nativeWardTrace_phaseGram_eq_point (i : F.α.space.X) (t : ℝ≥0) (ht : 0 < t) (s : ℝ≥0) :
    let u : ℝ≥0 := t + s / 2
    unselectedWordGram (F.α.ensemble i) (nativeWardTraceWord F t ht) s =
      (S.useAt (F.α.ensemble i) (opposed ((2 : ℝ) * u)) (fun _ => ⟨4, center F⟩)).re :=
  congrArg Complex.re
    (nativeWardTrace_complexGram_eq_point F (F.α.ensemble i) (F.phase.phase.states i)
      (fun d => (F.phase.phase.retains i d).symm.le) t ht s)

/-- Character dependence of the exact separated centered point moment. -/
theorem nativeWardTrace_phasePoint_continuous (t : ℝ≥0) (ht : 0 < t) (s : ℝ≥0) :
    let u : ℝ≥0 := t + s / 2
    Continuous (fun i : F.α.space.X => S.useAt (F.α.ensemble i)
      (opposed ((2 : ℝ) * u)) (fun _ => ⟨4, center F⟩)) := by
  intro u
  let w := nativeWardTraceWord F t ht
  let q := YM.Word.reflect w.val YM.timeAxis ++ (YM.OS.travel w s).val
  have hq := YM.Word.twoSides w.property (YM.OS.travel w s).property
  have hread (i : F.α.space.X) :
      S.useAt (F.α.ensemble i) (opposed ((2 : ℝ) * u)) (fun _ => ⟨4, center F⟩) =
        (F.α.ensemble i).expect q :=
    (nativeWardTrace_complexGram_eq_point F (F.α.ensemble i) (F.phase.phase.states i)
      (fun d => (F.phase.phase.retains i d).symm.le) t ht s).symm
  simp_rw [hread]
  obtain ⟨z, d, hz⟩ := YM.OS.Spread.Resolution.place_exists hq
  simp_rw [fun i => F.phase.phase.chosen i q hq z d hz]
  exact F.phase.phase.decomposition.weak _

/-- Integrability of the exact character point moment over the probability
phase measure. -/
theorem nativeWardTrace_phasePoint_integrable (t : ℝ≥0) (ht : 0 < t) (s : ℝ≥0) :
    let u : ℝ≥0 := t + s / 2
    Integrable (fun i : F.α.space.X => S.useAt (F.α.ensemble i)
      (opposed ((2 : ℝ) * u)) (fun _ => ⟨4, center F⟩)) F.α.space.μ := by
  letI := F.phase.phase.decomposition.normalized
  exact (nativeWardTrace_phasePoint_continuous F t ht s).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The exact native singleton Gram reads the character average at the
corresponding positive separation, on the same final table. -/
theorem nativeWardTrace_gram_eq_phaseAverage
    (L : YM.EveryPhase.Almanac F) (hL : YM.EveryPhase.Completed F L)
    (t : ℝ≥0) (ht : 0 < t) (s : ℝ≥0) :
    let u : ℝ≥0 := t + s / 2
    unselectedWordGram S (nativeWardTraceWord F t ht) s =
      (∫ i, S.useAt (F.α.ensemble i) (opposed ((2 : ℝ) * u))
        (fun _ => ⟨4, center F⟩) ∂F.α.space.μ).re := by
  intro u
  have hu : 0 < u := ht.trans_le (le_add_of_nonneg_right (by positivity))
  rw [nativeWardTrace_gram_eq_point F t ht s]
  exact congrArg Complex.re (native_tracePhase_average F L hL u hu).symm

/-- The real native singleton Gram is the integral of the real phase
point moment. -/
theorem nativeWardTrace_gram_eq_integral_phasePoint
    (L : YM.EveryPhase.Almanac F) (hL : YM.EveryPhase.Completed F L)
    (t : ℝ≥0) (ht : 0 < t) (s : ℝ≥0) :
    let u : ℝ≥0 := t + s / 2
    unselectedWordGram S (nativeWardTraceWord F t ht) s =
      ∫ i, (S.useAt (F.α.ensemble i) (opposed ((2 : ℝ) * u))
        (fun _ => ⟨4, center F⟩)).re ∂F.α.space.μ := by
  intro u
  rw [nativeWardTrace_gram_eq_phaseAverage F L hL t ht s]
  exact (integral_re (nativeWardTrace_phasePoint_integrable F t ht s)).symm

/-- The literal aligned returns of the same native trace singleton converge
to the native character average in the selected period and full mesh order. -/
theorem eventually_nativeWardTrace_alignedMoment_abs_sub_phaseAverage_lt
    {g : YangMills.GaugeGroup} {D : YM.Family g.core} {p' : YM.Extraction.Order}
    {T : YM.Table D.book} (F' : YM.Spec.Final D p' T)
    (L : YM.EveryPhase.Almanac F') (hL : YM.EveryPhase.Completed F' L)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily D)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily D, refine⟩)
    {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p'.per.choose = periods ∘ (refine periods hp).indices)
    (t : ℝ≥0) (ht : 0 < t) (step : ℝ≥0) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let u : ℝ≥0 := t + n * step / 2
    ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      |alignedNativeWordMoment (nativeWardTraceWord F' t ht) step n
          ((periods ∘ (refine periods hp).indices) j) N -
        (∫ i, T.useAt (F'.α.ensemble i) (opposed ((2 : ℝ) * u))
          (fun _ => ⟨4, center F'⟩) ∂F'.α.space.μ).re| < ε := by
  intro u
  rw [← nativeWardTrace_gram_eq_phaseAverage F' L hL t ht (n * step)]
  exact eventually_alignedNativeWordMoment_abs_sub_lt F' matched hp hChosen
    (nativeWardTraceWord F' t ht) step n hε

#print axioms nativeWardAdjoint_gram_eq_trace
#print axioms nativeWardTrace_gram_eq_point
#print axioms nativeWardTrace_phaseGram_eq_point
#print axioms nativeWardTrace_phasePoint_continuous
#print axioms nativeWardTrace_gram_eq_integral_phasePoint
#print axioms nativeWardTrace_gram_eq_phaseAverage
#print axioms eventually_nativeWardTrace_alignedMoment_abs_sub_phaseAverage_lt

end NovemberBridge.NativeWardTraceWord
