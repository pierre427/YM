import NovemberBridge.ConstantInsertionObstruction
import NovemberBridge.MatchedPointReturns
import NovemberBridge.NativeReflectedSlabFirstDifference

/-!
# Reflection-compatible rounding in the November matched point returns

A reflected token uses a floor in the time coordinate. Its partner uses the
existing ceiling. Spatial coordinates use the same rule on both sides.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge

open Filter
open scoped Topology
open ConstantInsertionObstruction (floorNode floorNode_tendsto)

variable {g : YangMills.GaugeGroup} {C : YangMills.WilsonFamily g}

/-- Use floor for time on reflected slots and retain the original ceiling on
the other coordinates. The mask is fixed across all meshes and periods. -/
def reflectionCompatibleNodes (C : YangMills.WilsonFamily g) (N m : ℕ)
    {n : ℕ} (z : YangMills.Points n) (reflected : Fin n → Bool) :
    Fin n → YangMills.Site (C.period m * C.denominator N) :=
  fun i a => if reflected i = true ∧ a = YM.timeAxis then floorNode C N m z i a
    else roundedPointNodes C N m z i a

/-- Reflecting a target and rounding its time coordinate down produces the
exact native time reflection of its ceiling-rounded partner on the torus. -/
theorem reflectionCompatibleNodes_timeMirror (C : YangMills.WilsonFamily g) (N m : ℕ)
    {n : ℕ} (z : YangMills.Points n) (i : Fin n) :
    let zMirror : YangMills.Points n :=
      WithLp.toLp 2 fun j => WithLp.toLp 2 fun a =>
        if a = YM.timeAxis then -z j a else z j a
    reflectionCompatibleNodes C N m zMirror (fun _ => true) i =
      YangMills.Wilson.timeMirror (roundedPointNodes C N m z i) := by
  classical
  intro zMirror
  funext a
  by_cases ha : a = YM.timeAxis
  · simp [reflectionCompatibleNodes, zMirror, YangMills.Wilson.timeMirror, floorNode,
      roundedPointNodes, YM.Lattice.wrap, YM.Extraction.address, ha,
      YangMills.WilsonFamily.mesh, div_inv_eq_mul, neg_mul, Int.floor_neg]
    change ((-⌈z i YM.timeAxis * (C.denominator N).val⌉ : ℤ) : ZMod _) =
      -((⌈z i YM.timeAxis * (C.denominator N).val⌉ : ℤ) : ZMod _)
    exact Int.cast_neg _
  · simp [reflectionCompatibleNodes, zMirror, YangMills.Wilson.timeMirror,
      roundedPointNodes, YM.Lattice.wrap, YM.Extraction.address, ha]

/-- Taking either of the established floor and ceiling returns coordinatewise
preserves convergence at any separated point inside the period. -/
theorem reflectionCompatibleNodes_tendsto {m n : ℕ}
    {z : YangMills.Points n} (hz : z ∈ YangMills.Wilson.periodPatch C m n)
    (reflected : Fin n → Bool) :
    Tendsto (fun N => YangMills.Wilson.nodePosition C N m
      (reflectionCompatibleNodes C N m z reflected)) atTop (𝓝 z) := by
  have hz' : z = WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun a => z i a)) := rfl
  conv_rhs => rw [hz']
  refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr fun i => ?_)
  refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr fun a => ?_)
  have hproj : Continuous (fun x : YangMills.Points n => x i a) := by fun_prop
  by_cases hf : reflected i = true ∧ a = YM.timeAxis
  · simpa only [reflectionCompatibleNodes, if_pos hf, YangMills.Wilson.nodePosition,
      YangMills.WilsonFamily.place, WithLp.ofLp_toLp, Function.comp_def] using
      (hproj.continuousAt.tendsto.comp (floorNode_tendsto C m z hz))
  · simpa only [reflectionCompatibleNodes, if_neg hf, YangMills.Wilson.nodePosition,
      YangMills.WilsonFamily.place, WithLp.ofLp_toLp, Function.comp_def] using
      (hproj.continuousAt.tendsto.comp (roundedPointNodes_tendsto hz))

/-- The exact-reflection lattice nodes have the same matched return, with
the full mesh first and the prescribed period refinement second. -/
theorem matchedReflectionCompatiblePointReturns {run : YangMills.Wilson.Construction g}
    (matched : YangMills.PerturbativeMatching.MatchedRun run)
    {periods : ℕ → ℕ} (hPeriods : StrictMono periods)
    {n : ℕ} (v : Fin n → run.family.Token) {z : YangMills.Points n}
    (hz : z ∈ YangMills.WilsonFamily.separated n) (reflected : Fin n → Bool) :
    let choice := run.refine periods hPeriods
    let volume := periods ∘ choice.indices
    (∀ᶠ k in atTop,
      Tendsto (fun N => run.family.finiteMoment N (volume k) v
        (reflectionCompatibleNodes run.family N (volume k) z reflected)) atTop
        (𝓝 (YangMills.Wilson.periodValue matched.kernels (volume k) v z))) ∧
    Tendsto (fun k => YangMills.Wilson.periodValue matched.kernels (volume k) v z) atTop
      (𝓝 (choice.hierarchy.correlation none (choice.hierarchy.project ∘ v) z)) := by
  let choice := run.refine periods hPeriods
  let volume := periods ∘ choice.indices
  refine ⟨?_, (matchedRoundedPointReturns matched hPeriods v hz).2⟩
  filter_upwards [eventually_periodPatch (C := run.family) hz (hPeriods.comp choice.increasing)] with k hk
  exact finiteMoment_tendsto_at_fixed_point matched.fixedPeriodLimits v hk
    (fun N => reflectionCompatibleNodes run.family N (volume k) z reflected)
    (reflectionCompatibleNodes_tendsto hk reflected)

/-- A continuum ray translates all forward slots by the same multiple of the
physical increment. The reflected slots remain fixed. -/
def reflectedRayPoint {n : ℕ} (z : YangMills.Points n) (reflected : Fin n → Bool)
    (step : ℝ) (r : ℕ) : YangMills.Points n :=
  WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun a =>
    z i a + if reflected i = false ∧ a = YM.timeAxis then (r : ℝ) * step else 0))

/-- Round the base point once and use the same integer mesh step at every
forward slot. Floor rounding retains the native reflection at the base point. -/
def alignedRayAddress (C : YangMills.WilsonFamily g) (N : ℕ) {n : ℕ}
    (z : YangMills.Points n) (reflected : Fin n → Bool) (step : ℝ) (r : ℕ)
    (i : Fin n) (a : Fin 4) : ℤ :=
  (if reflected i = true ∧ a = YM.timeAxis then ⌊z i a / C.mesh N⌋
    else ⌈z i a / C.mesh N⌉) +
  if reflected i = false ∧ a = YM.timeAxis then (r : ℤ) * ⌈step / C.mesh N⌉ else 0

/-- The actual torus nodes of the single mesh-aligned ray. -/
def alignedRayNodes (C : YangMills.WilsonFamily g) (N m : ℕ) {n : ℕ}
    (z : YangMills.Points n) (reflected : Fin n → Bool) (step : ℝ) (r : ℕ) :
    Fin n → YangMills.Site (C.period m * C.denominator N) :=
  fun i => YM.Lattice.wrap _ (alignedRayAddress C N z reflected step r i)

theorem alignedRayNodes_zero (C : YangMills.WilsonFamily g) (N m : ℕ) {n : ℕ}
    (z : YangMills.Points n) (reflected : Fin n → Bool) (step : ℝ) :
    alignedRayNodes C N m z reflected step 0 = reflectionCompatibleNodes C N m z reflected := by
  funext i a
  by_cases h : reflected i = true ∧ a = YM.timeAxis
  · simp [alignedRayNodes, alignedRayAddress, reflectionCompatibleNodes, h, floorNode,
      YM.Lattice.wrap, YangMills.WilsonFamily.mesh, div_inv_eq_mul]
  · simp [alignedRayNodes, alignedRayAddress, reflectionCompatibleNodes, h, roundedPointNodes,
      YM.Lattice.wrap, YM.Extraction.address]

/-- Exact common translation between adjacent lattice points of the ray. -/
theorem alignedRayNodes_succ (C : YangMills.WilsonFamily g) (N m : ℕ) {n : ℕ}
    (z : YangMills.Points n) (reflected : Fin n → Bool) (step : ℝ) (r : ℕ) (i : Fin n)
    (a : Fin 4) :
    alignedRayNodes C N m z reflected step (r + 1) i a =
      alignedRayNodes C N m z reflected step r i a +
        ((if reflected i = false ∧ a = YM.timeAxis then ⌈step / C.mesh N⌉ else 0 : ℤ) :
          ZMod (C.period m * C.denominator N).val) := by
  let increment : ℤ :=
    if reflected i = false ∧ a = YM.timeAxis then ⌈step / C.mesh N⌉ else 0
  have haddress :
      alignedRayAddress C N z reflected step (r + 1) i a =
        alignedRayAddress C N z reflected step r i a + increment := by
    by_cases h : reflected i = false ∧ a = YM.timeAxis
    · simp [alignedRayAddress, increment, h, add_mul, add_assoc]
    · simp [alignedRayAddress, increment, h]
  change ((alignedRayAddress C N z reflected step (r + 1) i a : ℤ) :
    ZMod (C.period m * C.denominator N).val) =
      (alignedRayAddress C N z reflected step r i a : ℤ) + (increment : ℤ)
  rw [haddress, Int.cast_add]

theorem alignedBase_coordinate_tendsto (C : YangMills.WilsonFamily g) (x : ℝ)
    (useFloor : Prop) [Decidable useFloor] :
    Tendsto (fun N =>
      C.mesh N * (((if useFloor then ⌊x / C.mesh N⌋ else ⌈x / C.mesh N⌉) : ℤ) : ℝ))
      atTop (𝓝 x) := by
  have hp (N : ℕ) : 0 < C.mesh N := by
    unfold YangMills.WilsonFamily.mesh
    exact inv_pos.mpr (by exact_mod_cast (C.denominator N).property)
  have hm : Tendsto C.mesh atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_const_nhds.sub hm (a := x)) (by simpa using hm.const_add x)
    (fun N => ?_) (fun N => ?_)
  · by_cases h : useFloor
    · rw [if_pos h]
      have hb := mul_le_mul_of_nonneg_left (Int.lt_floor_add_one (x / C.mesh N)).le (hp N).le
      rw [mul_add, mul_one, mul_comm (C.mesh N) (x / C.mesh N),
        div_mul_cancel₀ _ (hp N).ne'] at hb
      linarith
    · rw [if_neg h]
      have hb := mul_le_mul_of_nonneg_left (Int.le_ceil (x / C.mesh N)) (hp N).le
      rw [mul_comm (C.mesh N) (x / C.mesh N), div_mul_cancel₀ _ (hp N).ne'] at hb
      linarith [(hp N).le]
  · by_cases h : useFloor
    · rw [if_pos h]
      have hb := mul_le_mul_of_nonneg_left (Int.floor_le (x / C.mesh N)) (hp N).le
      rw [mul_comm (C.mesh N) (x / C.mesh N), div_mul_cancel₀ _ (hp N).ne'] at hb
      linarith [(hp N).le]
    · rw [if_neg h]
      have hb := mul_le_mul_of_nonneg_left (Int.ceil_lt_add_one (x / C.mesh N)).le (hp N).le
      rw [mul_add, mul_one, mul_comm (C.mesh N) (x / C.mesh N),
        div_mul_cancel₀ _ (hp N).ne'] at hb
      exact hb

theorem alignedRayNodes_tendsto {m n : ℕ} {z : YangMills.Points n}
    {reflected : Fin n → Bool} {step : ℝ} {r : ℕ}
    (hz : reflectedRayPoint z reflected step r ∈ YangMills.Wilson.periodPatch C m n) :
    Tendsto (fun N => YangMills.Wilson.nodePosition C N m
      (alignedRayNodes C N m z reflected step r)) atTop
      (𝓝 (reflectedRayPoint z reflected step r)) := by
  apply wrappedGrid_tendsto hz
  refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr fun i => ?_)
  refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr fun a => ?_)
  have hbase := alignedBase_coordinate_tendsto C (z i a) (reflected i = true ∧ a = YM.timeAxis)
  by_cases h : reflected i = false ∧ a = YM.timeAxis
  · convert hbase.add ((latticeTimeShift_ceiling_tendsto C step).const_mul (r : ℝ)) using 1
    · funext N
      change C.mesh N * (alignedRayAddress C N z reflected step r i a : ℝ) = _
      simp only [alignedRayAddress, if_pos h, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      ring
    · simp [h]
  · simpa [YM.Extraction.tag, YM.points, alignedRayAddress, reflectedRayPoint, h] using hbase

/-- Exact mesh translations have the same native matched return as independently
rounded points. The period limit uses the original chosen refinement. -/
theorem matchedAlignedRayPointReturns {run : YangMills.Wilson.Construction g}
    (matched : YangMills.PerturbativeMatching.MatchedRun run)
    {periods : ℕ → ℕ} (hPeriods : StrictMono periods)
    {n : ℕ} (v : Fin n → run.family.Token) (z : YangMills.Points n)
    (reflected : Fin n → Bool) (step : ℝ) (r : ℕ)
    (hz : reflectedRayPoint z reflected step r ∈ YangMills.WilsonFamily.separated n) :
    let choice := run.refine periods hPeriods
    let volume := periods ∘ choice.indices
    let zr := reflectedRayPoint z reflected step r
    (∀ᶠ k in atTop,
      Tendsto (fun N => run.family.finiteMoment N (volume k) v
        (alignedRayNodes run.family N (volume k) z reflected step r)) atTop
        (𝓝 (YangMills.Wilson.periodValue matched.kernels (volume k) v zr))) ∧
    Tendsto (fun k => YangMills.Wilson.periodValue matched.kernels (volume k) v zr)
      atTop (𝓝 (choice.hierarchy.correlation none (choice.hierarchy.project ∘ v) zr)) := by
  let choice := run.refine periods hPeriods
  refine ⟨?_, matchedVolume_point_tendsto (matched.refinement periods hPeriods) v hz⟩
  filter_upwards [eventually_periodPatch (C := run.family) hz (hPeriods.comp choice.increasing)] with k hk
  exact finiteMoment_tendsto_at_fixed_point matched.fixedPeriodLimits v hk _
    (alignedRayNodes_tendsto hk)

#print axioms alignedRayNodes_zero
#print axioms alignedRayNodes_succ
#print axioms matchedAlignedRayPointReturns

/-- A single ray of native complex slab pairings on the fixed periodic Wilson law.
The value is used through indices where both slabs fit. -/
def nativeComplexSlabRay (l : ℕ+) (β : ℝ) {w : ℕ}
    (M : ComplexSlabMark (NovSpatialTorus l) w) (d s r : ℕ) : ℝ :=
  if h : w + (d + r * s) + w < l.val then
    nativeReflectedComplexSlabPair l β M (d + r * s) h else 0

private theorem matchedNativeSlab_firstDiff_le {run : YangMills.Wilson.Construction g}
    (matched : YangMills.PerturbativeMatching.MatchedRun run)
    {periods : ℕ → ℕ} (hPeriods : StrictMono periods) {n : ℕ}
    (v : Fin n → run.family.Token) (z : ℕ → YangMills.Points n)
    (nodes : ∀ N m : ℕ, ℕ → Fin n →
      YangMills.Site (run.family.period m * run.family.denominator N))
    (hReturns : ∀ r : ℕ,
      let choice := run.refine periods hPeriods
      let volume := periods ∘ choice.indices
      (∀ᶠ j in atTop, Tendsto (fun N => run.family.finiteMoment N (volume j) v (nodes N (volume j) r))
        atTop (𝓝 (YangMills.Wilson.periodValue matched.kernels (volume j) v (z r)))) ∧
      Tendsto (fun j => YangMills.Wilson.periodValue matched.kernels (volume j) v (z r)) atTop
        (𝓝 (choice.hierarchy.correlation none (choice.hierarchy.project ∘ v) (z r))))
    (k : ℕ)
    (hread :
      let volume := periods ∘ (run.refine periods hPeriods).indices
      ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      let m := volume j
      let l := run.family.period m * run.family.denominator N
      let β := run.family.beta N m
      3 ≤ l.val ∧ 0 ≤ β ∧
      ∃ (w d s : ℕ) (M : ComplexSlabMark (NovSpatialTorus l) w),
        0 < d ∧ w + (d + (k + 1) * s) + w + 2 ≤ l.val ∧
        ∀ r ≤ k + 1,
          (run.family.finiteMoment N m v
            (nodes N m r)).re =
          nativeComplexSlabRay l β M d s r) :
    let actor := (run.refine periods hPeriods).hierarchy
    let G (r : ℕ) := (actor.correlation none (actor.project ∘ v) (z r)).re
    ((k : ℝ) + 1) * (G k - G (k + 1)) ≤ G 0 := by
  let choice := run.refine periods hPeriods
  let volume := periods ∘ choice.indices
  let G (r : ℕ) := (choice.hierarchy.correlation none (choice.hierarchy.project ∘ v) (z r)).re
  let P (r j : ℕ) := (YangMills.Wilson.periodValue matched.kernels (volume j) v (z r)).re
  let F (r j N : ℕ) := (run.family.finiteMoment N (volume j) v
    (nodes N (volume j) r)).re
  have hReal (r : ℕ) :
      (∀ᶠ j in atTop, Tendsto (F r j) atTop (𝓝 (P r j))) ∧
        Tendsto (P r) atTop (𝓝 (G r)) := by
    have hr := hReturns r
    exact ⟨hr.1.mono (fun _ hj => Complex.continuous_re.continuousAt.tendsto.comp hj),
      Complex.continuous_re.continuousAt.tendsto.comp hr.2⟩
  have hcut : ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      ((k : ℝ) + 1) * (F k j N - F (k + 1) j N) ≤ F 0 j N := by
    filter_upwards [hread] with j hj
    let l (N : ℕ) := run.family.period (volume j) * run.family.denominator N
    let β (N : ℕ) := run.family.beta N (volume j)
    change ∀ᶠ N in atTop, 3 ≤ (l N).val ∧ 0 ≤ β N ∧
      ∃ (w d s : ℕ) (M : ComplexSlabMark (NovSpatialTorus (l N)) w),
        0 < d ∧ w + (d + (k + 1) * s) + w + 2 ≤ (l N).val ∧
        ∀ r ≤ k + 1, F r j N = nativeComplexSlabRay (l N) (β N) M d s r at hj
    filter_upwards [hj] with N ⟨hl, hβ, w, d, s, M, hd, hfit, hvalues⟩
    change ((k : ℝ) + 1) * (F k j N - F (k + 1) j N) ≤ F 0 j N
    rw [hvalues k (Nat.le_succ k), hvalues (k + 1) le_rfl, hvalues 0 (Nat.zero_le _)]
    have hks : k * s ≤ (k + 1) * s := Nat.mul_le_mul_right s (Nat.le_succ k)
    have h0 : w + d + w < (l N).val := by
      have := Nat.zero_le ((k + 1) * s)
      omega
    have hk : w + (d + k * s) + w < (l N).val := by
      omega
    have hk' : w + (d + (k + 1) * s) + w < (l N).val := by
      omega
    simpa only [nativeComplexSlabRay, dif_pos h0, dif_pos hk, dif_pos hk',
      Nat.zero_mul, Nat.add_zero] using nativeReflectedComplexSlabPair_firstDiff_le _ hl hβ M hd s k hfit
  change ((k : ℝ) + 1) * (G k - G (k + 1)) ≤ G 0
  refine le_of_tendsto_of_tendsto (((hReal k).2.sub (hReal (k + 1)).2).const_mul _) (hReal 0).2 ?_
  filter_upwards [hcut, (hReal k).1, (hReal (k + 1)).1, (hReal 0).1] with j hcutj hk hk' h0
  exact le_of_tendsto_of_tendsto ((hk.sub hk').const_mul _) h0 hcutj

/-- Transport the actual complex slab estimate to the matched unselected point
correlation. The readout hypothesis identifies a single native slab mark on
the literal lattice side and coupling, through index `k + 1` at that cutoff.
Each fixed index is transported through the mesh limit before the period limit. -/
theorem matchedReflectionCompatible_firstDiff_le {run : YangMills.Wilson.Construction g}
    (matched : YangMills.PerturbativeMatching.MatchedRun run)
    {periods : ℕ → ℕ} (hPeriods : StrictMono periods) {n : ℕ}
    (v : Fin n → run.family.Token) (z : ℕ → YangMills.Points n)
    (hz : ∀ r, z r ∈ YangMills.WilsonFamily.separated n)
    (reflected : Fin n → Bool) (k : ℕ)
    (hread :
      let volume := periods ∘ (run.refine periods hPeriods).indices
      ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      let m := volume j
      let l := run.family.period m * run.family.denominator N
      let β := run.family.beta N m
      3 ≤ l.val ∧ 0 ≤ β ∧
      ∃ (w d s : ℕ) (M : ComplexSlabMark (NovSpatialTorus l) w),
        0 < d ∧ w + (d + (k + 1) * s) + w + 2 ≤ l.val ∧
        ∀ r ≤ k + 1,
          (run.family.finiteMoment N m v
            (reflectionCompatibleNodes run.family N m (z r) reflected)).re =
          nativeComplexSlabRay l β M d s r) :
    let actor := (run.refine periods hPeriods).hierarchy
    let G (r : ℕ) := (actor.correlation none (actor.project ∘ v) (z r)).re
    ((k : ℝ) + 1) * (G k - G (k + 1)) ≤ G 0 := by
  exact matchedNativeSlab_firstDiff_le matched hPeriods v z
    (fun N m r => reflectionCompatibleNodes run.family N m (z r) reflected)
    (fun r => matchedReflectionCompatiblePointReturns matched hPeriods v (hz r) reflected)
    k hread

/-- The marked-transfer first-difference estimate on an exactly translated
lattice ray. The microscopic readout still identifies the marks with the
native tokens. The step can be any real physical increment. -/
theorem matchedAlignedRay_firstDiff_le {run : YangMills.Wilson.Construction g}
    (matched : YangMills.PerturbativeMatching.MatchedRun run)
    {periods : ℕ → ℕ} (hPeriods : StrictMono periods) {n : ℕ}
    (v : Fin n → run.family.Token) (z : YangMills.Points n)
    (reflected : Fin n → Bool) (step : ℝ)
    (hz : ∀ r, reflectedRayPoint z reflected step r ∈ YangMills.WilsonFamily.separated n)
    (k : ℕ)
    (hread :
      let volume := periods ∘ (run.refine periods hPeriods).indices
      ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      let m := volume j
      let l := run.family.period m * run.family.denominator N
      let β := run.family.beta N m
      3 ≤ l.val ∧ 0 ≤ β ∧
      ∃ (w d s : ℕ) (M : ComplexSlabMark (NovSpatialTorus l) w),
        0 < d ∧ w + (d + (k + 1) * s) + w + 2 ≤ l.val ∧
        ∀ r ≤ k + 1,
          (run.family.finiteMoment N m v (alignedRayNodes run.family N m z reflected step r)).re =
            nativeComplexSlabRay l β M d s r) :
    let actor := (run.refine periods hPeriods).hierarchy
    let G (r : ℕ) :=
      (actor.correlation none (actor.project ∘ v) (reflectedRayPoint z reflected step r)).re
    ((k : ℝ) + 1) * (G k - G (k + 1)) ≤ G 0 := by
  exact matchedNativeSlab_firstDiff_le matched hPeriods v (reflectedRayPoint z reflected step)
    (fun N m => alignedRayNodes run.family N m z reflected step)
    (fun r => matchedAlignedRayPointReturns matched hPeriods v z reflected step r (hz r)) k hread

#print axioms matchedAlignedRay_firstDiff_le

#print axioms matchedReflectionCompatible_firstDiff_le

#print axioms reflectionCompatibleNodes_timeMirror
#print axioms matchedReflectionCompatiblePointReturns

end NovemberBridge
