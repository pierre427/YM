import YangMills.PerturbativeMatching
import NovemberBridge.SelectedPhaseGram
import YM.Extraction.Round
import YM.OS.Schwinger


/-!
# Ordered point returns for the pinned November matched Wilson witness

Use the public separated point returns at fixed period, followed by the
matched refinement's separated point limit. The generic-coordinate limit of
the internal seed has a different domain and cannot be applied directly to
reflected diagonal words, whose spatial coordinates coincide in pairs.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge

open Filter Set
open scoped NNReal Topology

variable {g : YangMills.GaugeGroup} {C : YangMills.WilsonFamily g}

/-- The native ceiling-rounding rule applied before projection to the torus. -/
def roundedPointNodes (C : YangMills.WilsonFamily g) (N m : ℕ)
    {n : ℕ} (z : YangMills.Points n) : Fin n → YangMills.Site (C.period m * C.denominator N) :=
  fun i => YM.Lattice.wrap _ (YM.Extraction.address (C.mesh N) z i)

/-- Integer physical time shifts commute with rounding and torus projection.
Choose shift zero on the reflected slots to translate just the future word. -/
theorem roundedPointNodes_integerTimeShift (C : YangMills.WilsonFamily g) (N m : ℕ)
    {n : ℕ} (z : YangMills.Points n) (shift : Fin n → ℤ) :
    let shifted : YangMills.Points n := WithLp.toLp 2 fun i =>
      WithLp.toLp 2 fun a => z i a + if a = YM.timeAxis then (shift i : ℝ) else 0
    ∀ i a, roundedPointNodes C N m shifted i a = roundedPointNodes C N m z i a +
      ((if a = YM.timeAxis then shift i * ((C.denominator N).val : ℤ) else 0 : ℤ) :
        ZMod (C.period m * C.denominator N).val) := by
  classical
  dsimp only [roundedPointNodes, YM.Extraction.address, YM.Lattice.wrap,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, WithLp.ofLp_toLp]
  intro i a
  by_cases ha : a = YM.timeAxis
  · simp only [if_pos ha]
    have hDiv : (z i a + (shift i : ℝ)) / C.mesh N = z i a / C.mesh N +
        ((shift i * ((C.denominator N).val : ℤ) : ℤ) : ℝ) := by
      unfold YangMills.WilsonFamily.mesh
      simp only [div_inv_eq_mul, Int.cast_mul, Int.cast_natCast]
      ring
    rw [hDiv, Int.ceil_add_intCast, Int.cast_add]
  · simp only [if_neg ha, Int.cast_zero, add_zero]

/-- At the current cutoff an integer number of mesh steps commutes exactly
with ceiling rounding on the forward slots. -/
theorem roundedPointNodes_latticeTimeShift (C : YangMills.WilsonFamily g) (N m : ℕ)
    {n : ℕ} (z : YangMills.Points n) (stride : Fin n → ℤ) :
    let shifted : YangMills.Points n := WithLp.toLp 2 fun i =>
      WithLp.toLp 2 fun a => z i a + if a = YM.timeAxis then (stride i : ℝ) * C.mesh N else 0
    ∀ i a, roundedPointNodes C N m shifted i a = roundedPointNodes C N m z i a +
      ((if a = YM.timeAxis then stride i else 0 : ℤ) : ZMod (C.period m * C.denominator N).val) := by
  dsimp only [roundedPointNodes, YM.Extraction.address, YM.Lattice.wrap,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, WithLp.ofLp_toLp]
  intro i a
  by_cases ha : a = YM.timeAxis
  · simp only [if_pos ha]
    have hm : C.mesh N ≠ 0 := by
      unfold YangMills.WilsonFamily.mesh
      exact inv_ne_zero (by exact_mod_cast (C.denominator N).ne_zero)
    rw [add_div, mul_div_cancel_right₀ _ hm, Int.ceil_add_intCast, Int.cast_add]
  · simp only [if_neg ha, Int.cast_zero, add_zero]

/-- A cutoff-dependent integer step converges to the requested physical
increment. The upper error is one mesh spacing for every requested step. -/
theorem latticeTimeShift_ceiling_tendsto (C : YangMills.WilsonFamily g) (t : ℝ) :
    Tendsto (fun N => (⌈t / C.mesh N⌉ : ℝ) * C.mesh N) atTop (𝓝 t) := by
  have hPos (N : ℕ) : 0 < C.mesh N := by
    unfold YangMills.WilsonFamily.mesh
    exact inv_pos.mpr (by exact_mod_cast (C.denominator N).property)
  have hMesh : Tendsto C.mesh atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop)
  have hbounds (N : ℕ) : t ≤ (⌈t / C.mesh N⌉ : ℝ) * C.mesh N ∧
      (⌈t / C.mesh N⌉ : ℝ) * C.mesh N ≤ t + C.mesh N := by
    constructor
    · exact (div_le_iff₀ (hPos N)).mp (Int.le_ceil _)
    · have h := (mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one (t / C.mesh N)).le (hPos N).le)
      rwa [add_mul, div_mul_cancel₀ _ (hPos N).ne', one_mul] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hMesh.const_add t) (fun N => (hbounds N).1) (fun N => (hbounds N).2)

/-- A convergent sequence of grids has the same return after wrapping to the
torus if the target is strictly inside the fundamental period. -/
theorem wrappedGrid_tendsto {m n : ℕ} {z : YangMills.Points n}
    (hz : z ∈ YangMills.Wilson.periodPatch C m n)
    (address : ℕ → Fin n → YM.Lattice.Cover)
    (hGrid : Tendsto (fun N => YM.Extraction.tag (C.mesh N) (address N)) atTop (𝓝 z)) :
    Tendsto (fun N => YangMills.Wilson.nodePosition C N m
      (fun i => YM.Lattice.wrap _ (address N i))) atTop (𝓝 z) := by
  let grid : ℕ → YangMills.Points n := fun N => YM.Extraction.tag (C.mesh N) (address N)
  have hPos (N : ℕ) : 0 < C.mesh N := by
    unfold YangMills.WilsonFamily.mesh
    exact inv_pos.mpr (by exact_mod_cast (C.denominator N).property)
  have hBounds : ∀ᶠ N in atTop, ∀ i a,
      -((C.period m).val / (2 : ℝ)) < grid N i a ∧ grid N i a < (C.period m).val / (2 : ℝ) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro a
    have hcoord : Continuous (fun x : YangMills.Points n => x i a) := by fun_prop
    exact (hcoord.continuousAt.tendsto.comp hGrid).eventually (Ioo_mem_nhds (hz.2 i a).1 (hz.2 i a).2)
  apply hGrid.congr'
  filter_upwards [hBounds] with N hN
  have hSpan : C.mesh N * ((C.period m * C.denominator N).val : ℝ) = (C.period m).val := by
    unfold YangMills.WilsonFamily.mesh
    simp only [PNat.mul_coe, Nat.cast_mul]
    have hne : ((C.denominator N).val : ℝ) ≠ 0 := by exact_mod_cast (C.denominator N).property.ne'
    field_simp
  have hLift (i : Fin n) : YM.Lattice.lift (YM.Lattice.wrap (C.period m * C.denominator N) (address N i)) =
      address N i := by
    apply YM.Lattice.lift_eq_iff.mpr
    refine ⟨rfl, fun a => ?_⟩
    let b : ℤ := address N i a
    let d : ℕ := (C.period m * C.denominator N).val
    have hb := hN i a
    change -((C.period m).val / (2 : ℝ)) < C.mesh N * (b : ℝ) ∧
      C.mesh N * (b : ℝ) < (C.period m).val / (2 : ℝ) at hb
    rw [← hSpan] at hb
    change -(C.mesh N * (d : ℝ) / 2) < C.mesh N * (b : ℝ) ∧
      C.mesh N * (b : ℝ) < C.mesh N * (d : ℝ) / 2 at hb
    change -(d : ℤ) < 2 * b ∧ 2 * b ≤ (d : ℤ)
    constructor
    · have hleft : -(d : ℝ) < 2 * (b : ℝ) := by
        apply (mul_lt_mul_iff_left₀ (hPos N)).mp
        calc
          _ = 2 * (-(C.mesh N * (d : ℝ) / 2)) := by ring
          _ < 2 * (C.mesh N * (b : ℝ)) := mul_lt_mul_of_pos_left hb.1 (by norm_num)
          _ = _ := by ring
      exact_mod_cast hleft
    · have hright : 2 * (b : ℝ) < (d : ℝ) := by
        apply (mul_lt_mul_iff_left₀ (hPos N)).mp
        calc
          _ = 2 * (C.mesh N * (b : ℝ)) := by ring
          _ < 2 * (C.mesh N * (d : ℝ) / 2) := mul_lt_mul_of_pos_left hb.2 (by norm_num)
          _ = _ := by ring
      exact_mod_cast hright.le
  change YM.Extraction.tag (C.mesh N) (address N) =
    YM.Extraction.tag (C.mesh N) (fun i => YM.Lattice.lift (YM.Lattice.wrap (C.period m * C.denominator N) (address N i)))
  simp only [hLift]

/-- The rounded torus nodes approach the target without crossing the seam.
The joint point may share individual coordinate values between distinct slots. -/
theorem roundedPointNodes_tendsto {m n : ℕ} {z : YangMills.Points n}
    (hz : z ∈ YangMills.Wilson.periodPatch C m n) :
    Tendsto (fun N => YangMills.Wilson.nodePosition C N m (roundedPointNodes C N m z))
      atTop (𝓝 z) := by
  let grid : ℕ → YangMills.Points n := fun N =>
    YM.Extraction.tag (C.mesh N) (YM.Extraction.address (C.mesh N) z)
  have hPos (N : ℕ) : 0 < C.mesh N := by
    unfold YangMills.WilsonFamily.mesh
    exact inv_pos.mpr (by exact_mod_cast (C.denominator N).property)
  have hMesh : Tendsto C.mesh atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop)
  have hGrid : Tendsto grid atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun N => YM.Extraction.approximate (hPos N) z) (by simpa using hMesh.const_mul (4 * n : ℝ))
  exact wrappedGrid_tendsto hz (fun N => YM.Extraction.address (C.mesh N) z) hGrid

/-- The original full mesh sequence returns the period value on any sequence
of lattice nodes tending to the separated target inside this period. -/
theorem finiteMoment_tendsto_at_fixed_point
    {F : YangMills.Wilson.PeriodPointTable C} (h : YangMills.Wilson.FixedPointReturns C F)
    {m n : ℕ} (v : Fin n → C.Token) {z : YangMills.Points n}
    (hz : z ∈ YangMills.Wilson.periodPatch C m n)
    (nodes : ∀ N, Fin n → YangMills.Site (C.period m * C.denominator N))
    (hNodes : Tendsto (fun N => YangMills.Wilson.nodePosition C N m (nodes N)) atTop (𝓝 z)) :
    Tendsto (fun N => C.finiteMoment N m v (nodes N)) atTop
      (𝓝 (YangMills.Wilson.periodValue F m v z)) := by
  rw [Metric.tendsto_nhds] at hNodes ⊢
  intro ε hε
  obtain ⟨δ, hδ, hN⟩ := h.fixedPeriod m n v {z} isCompact_singleton
    (singleton_subset_iff.mpr hz) ε hε
  filter_upwards [hN, hNodes δ hδ] with N hReturn hNear
  exact hReturn z (mem_singleton z) (nodes N) hNear

/-- On the exact refinement chosen by the matched run, period values at any
separated point tend to the unselected quotient-field correlation. -/
theorem matchedVolume_point_tendsto {reference : YangMills.PerturbativeMatching.Reference g}
    {lattice : YangMills.Wilson.WilsonData (YangMills.maxwellReference g) C}
    {kernels : YangMills.Wilson.PeriodPointTable C} {periods : ℕ → ℕ}
    {limit : YangMills.Wilson.VolumeChoice C}
    (h : YangMills.PerturbativeMatching.MatchedRefinement reference lattice kernels periods limit)
    {n : ℕ} (v : Fin n → C.Token) {z : YangMills.Points n}
    (hz : z ∈ YangMills.WilsonFamily.separated n) :
    Tendsto (fun k => YangMills.Wilson.periodValue kernels (periods (limit.indices k)) v z)
      atTop (𝓝 (limit.hierarchy.correlation none (limit.hierarchy.project ∘ v) z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hOuter := h.continuum.pointwise n v {z} isCompact_singleton (singleton_subset_iff.mpr hz) ε hε
  filter_upwards [hOuter] with k hk
  exact hk z (mem_singleton z)

/-- A fixed separated configuration eventually fits strictly inside every
period of the chosen increasing volume refinement. -/
theorem eventually_periodPatch {n : ℕ} {z : YangMills.Points n}
    (hz : z ∈ YangMills.WilsonFamily.separated n)
    {volumes : ℕ → ℕ} (hVolumes : StrictMono volumes) :
    ∀ᶠ k in atTop, z ∈ YangMills.Wilson.periodPatch C (volumes k) n := by
  have hPeriod : Tendsto (fun k => ((C.period (volumes k)).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (C.periodStrict.comp hVolumes).tendsto_atTop
  have hAll : ∀ᶠ k in atTop, ∀ i a, 2 * |z i a| < ((C.period (volumes k)).val : ℝ) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro a
    exact hPeriod.eventually (eventually_gt_atTop _)
  filter_upwards [hAll] with k hk
  refine ⟨hz, fun i a => ?_⟩
  have hAbs : |z i a| < (C.period (volumes k)).val / (2 : ℝ) := by linarith [hk i a]
  exact abs_lt.mp hAbs

/-- The matched run supplies both ordered limits at concrete rounded Wilson
nodes. The inner limit uses the full mesh at each sufficiently large period,
and the outer limit uses exactly the refinement selected by the matched run. -/
theorem matchedRoundedPointReturns {run : YangMills.Wilson.Construction g}
    (matched : YangMills.PerturbativeMatching.MatchedRun run)
    {periods : ℕ → ℕ} (hPeriods : StrictMono periods)
    {n : ℕ} (v : Fin n → run.family.Token) {z : YangMills.Points n}
    (hz : z ∈ YangMills.WilsonFamily.separated n) :
    let choice := run.refine periods hPeriods
    let volume := periods ∘ choice.indices
    (∀ᶠ k in atTop,
      Tendsto (fun N => run.family.finiteMoment N (volume k) v
        (roundedPointNodes run.family N (volume k) z)) atTop
        (𝓝 (YangMills.Wilson.periodValue matched.kernels (volume k) v z))) ∧
    Tendsto (fun k => YangMills.Wilson.periodValue matched.kernels (volume k) v z) atTop
      (𝓝 (choice.hierarchy.correlation none (choice.hierarchy.project ∘ v) z)) := by
  let choice := run.refine periods hPeriods
  let volume := periods ∘ choice.indices
  refine ⟨?_, matchedVolume_point_tendsto (matched.refinement periods hPeriods) v hz⟩
  filter_upwards [eventually_periodPatch (C := run.family) hz (hPeriods.comp choice.increasing)] with k hk
  exact finiteMoment_tendsto_at_fixed_point matched.fixedPeriodLimits v hk
    (fun N => roundedPointNodes run.family N (volume k) z) (roundedPointNodes_tendsto hk)

/-- A reflected diagonal future-word pairing is a separated public joint point
at every nonnegative shift, although its spatial coordinates coincide in pairs. -/
theorem reflectedWord_positions_separated {G : YM.Gauge} {L : YM.Register G}
    (w : YM.OS.Future L YM.timeAxis) (t : ℝ≥0) :
    let u := YM.Word.reflect w.val YM.timeAxis ++ (YM.OS.travel w t).val
    YM.Word.positions u ∈ YangMills.WilsonFamily.separated u.length :=
  YM.Word.twoSides w.property (YM.OS.travel w t).property

/-- The real cutoff moment of the ordered reflected word and its translated
copy, evaluated at the concrete rounded Wilson nodes. -/
def roundedReflectedWordMoment {G : YM.Gauge} {L : YM.Register G}
    (encode : L.Token → C.Token) (w : YM.OS.Future L YM.timeAxis) (t : ℝ≥0)
    (N j : ℕ) : ℝ :=
  let q := YM.Word.reflect w.val YM.timeAxis ++ (YM.OS.travel w t).val
  (C.finiteMoment N j (encode ∘ YM.Word.tokens q)
    (roundedPointNodes C N j (YM.Word.positions q))).re

/-- Late comparisons of the literal rounded Wilson moments, with the mesh
error allowed a fixed-period limit that tends to zero along the refinement. -/
def HasRoundedWordRatio {G : YM.Gauge} {L : YM.Register G}
    (volume : ℕ → ℕ) (encode : L.Token → C.Token) (s : ℝ≥0) (M : ℝ) : Prop :=
  ∀ w,
    let D (k : ℕ) (j N : ℕ) :=
      roundedReflectedWordMoment encode w (2 * k * s) N (volume j) -
      roundedReflectedWordMoment encode w ((2 * k + 1) * s) N (volume j)
    ∃ᶠ k : ℕ in atTop, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ∃ eMesh : ℕ → ℝ, Tendsto eMesh atTop (𝓝 (e j)) ∧
        ∀ᶠ N in atTop,
          D (k + 1) j N ≤ Real.exp (-(2 * (s : ℝ) * M)) * D k j N + eMesh N

/-- A uniform comparison at late physical indices can be passed through
the full mesh limit and then the chosen period limit. The signed comparison
error can have a nonzero fixed-period limit and must tend to zero along the
chosen periods. The matching premise identifies the same unselected correlation at the same reflected word
positions, with the stated lattice encoding of its tokens. -/
theorem final_massGap_of_matched_rounded_ratio {run : YangMills.Wilson.Construction g}
    (matched : YangMills.PerturbativeMatching.MatchedRun run)
    {periods : ℕ → ℕ} (hPeriods : StrictMono periods)
    {G : YM.Gauge} {B : YM.Family G} {p : YM.Extraction.Order} {S : YM.Table B.book}
    (F : YM.Spec.Final B p S) (encode : B.book.Token → run.family.Token)
    {s : ℝ≥0} {M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (hmatch : ∀ (w : YM.OS.Future B.book YM.timeAxis) (t : ℝ≥0),
      let q := YM.Word.reflect w.val YM.timeAxis ++ (YM.OS.travel w t).val
      let z := YM.Word.positions q
      (run.refine periods hPeriods).hierarchy.correlation none
        ((run.refine periods hPeriods).hierarchy.project ∘ encode ∘ YM.Word.tokens q) z =
        S.useAt S z (S.classTokens ∘ YM.Word.tokens q))
    (hcut : HasRoundedWordRatio (periods ∘ (run.refine periods hPeriods).indices) encode s M) :
    MassGap (YangMills.view F.action) M := by
  refine final_massGap_of_unselected_word_firstDiff_ratio F hs hM fun w => ?_
  let volume := periods ∘ (run.refine periods hPeriods).indices
  let P (t : ℝ≥0) (j : ℕ) :=
    let q := YM.Word.reflect w.val YM.timeAxis ++ (YM.OS.travel w t).val
    (YangMills.Wilson.periodValue matched.kernels (volume j)
      (encode ∘ YM.Word.tokens q) (YM.Word.positions q)).re
  have hlim (t : ℝ≥0) :
      (∀ᶠ j in atTop, Tendsto (fun N => roundedReflectedWordMoment encode w t N (volume j))
        atTop (𝓝 (P t j))) ∧ Tendsto (P t) atTop (𝓝 (unselectedWordGram S w t)) := by
    let q := YM.Word.reflect w.val YM.timeAxis ++ (YM.OS.travel w t).val
    have h := matchedRoundedPointReturns matched hPeriods (encode ∘ YM.Word.tokens q)
      (reflectedWord_positions_separated w t)
    refine ⟨h.1.mono fun j hj => Complex.continuous_re.continuousAt.tendsto.comp hj, ?_⟩
    rw [final_unselected_gram_eq_correlation F w t, ← hmatch w t]
    exact Complex.continuous_re.continuousAt.tendsto.comp h.2
  have hout (k : ℕ) := (hlim (2 * k * s)).2.sub (hlim ((2 * k + 1) * s)).2
  have hin (k : ℕ) :
      ∀ᶠ j in atTop, Tendsto (fun N =>
        roundedReflectedWordMoment encode w (2 * k * s) N (volume j) -
        roundedReflectedWordMoment encode w ((2 * k + 1) * s) N (volume j))
        atTop (𝓝 (P (2 * k * s) j - P ((2 * k + 1) * s) j)) := by
    filter_upwards [(hlim (2 * k * s)).1, (hlim ((2 * k + 1) * s)).1] with j h₁ h₂
    exact h₁.sub h₂
  refine (hcut w).mono fun k ⟨e, he, hk⟩ => ?_
  have hq : Tendsto (fun _ : ℕ => Real.exp (-(2 * (s : ℝ) * M))) atTop
      (𝓝 (Real.exp (-(2 * (s : ℝ) * M)))) := tendsto_const_nhds
  have hrhs := (hq.mul (hout k)).add he
  simp only [add_zero] at hrhs
  refine le_of_tendsto_of_tendsto (hout (k + 1)) hrhs ?_
  filter_upwards [hk, hin (k + 1), hin k] with j ⟨eMesh, hMesh, hj⟩ hu hv
  exact le_of_tendsto_of_tendsto hu ((hq.mul hv).add hMesh) hj

end NovemberBridge

#print axioms NovemberBridge.roundedPointNodes_integerTimeShift
#print axioms NovemberBridge.roundedPointNodes_tendsto
#print axioms NovemberBridge.finiteMoment_tendsto_at_fixed_point
#print axioms NovemberBridge.matchedVolume_point_tendsto

#print axioms NovemberBridge.matchedRoundedPointReturns
#print axioms NovemberBridge.reflectedWord_positions_separated

#print axioms NovemberBridge.final_massGap_of_matched_rounded_ratio

#print axioms NovemberBridge.roundedPointNodes_latticeTimeShift
#print axioms NovemberBridge.latticeTimeShift_ceiling_tendsto
