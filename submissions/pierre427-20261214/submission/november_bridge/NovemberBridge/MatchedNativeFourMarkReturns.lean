import NovemberBridge.MatchedNativeWordAlignment

/-!
# Ordered returns for the four-mark Wilson slab

The two marks of each reflected pair retain their original lattice width.
The slab centers approach four distinct nonnegative times with
two equal pair gaps and one fixed positive intermediate gap.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.MatchedNativeFourMarkReturns

open Filter
open scoped Topology

variable {g : YangMills.GaugeGroup}

def fourMarkAnchor (A R h : ℕ) (i : Fin 4) : ℕ :=
  if i.val = 0 then R else if i.val = 1 then R+2*A else if i.val = 2 then 3*R+2*A+h else 3*R+4*A+h

private def targetTime (t u : ℝ) (i : Fin 4) : ℝ :=
  if i.val = 0 then 0 else if i.val = 1 then 2*t else if i.val = 2 then 2*t+u else 4*t+u

/-- Fixed separated physical targets for the four slabs, in their time order. -/
def fourMarkPoints (t u : ℝ) : YangMills.Points 4 :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun a =>
    if a = YM.timeAxis then targetTime t u i else 0

/-- The microscopic center addresses of the original four-slab chain. -/
def fourMarkNodes (C : YangMills.WilsonFamily g) (N p R : ℕ) (t u : ℝ) :
    Fin 4 → YangMills.Site (C.period p * C.denominator N) :=
  fun i => YM.Lattice.wrap _ fun a => if a = YM.timeAxis then
    (fourMarkAnchor ⌈t / C.mesh N⌉₊ R ⌈u / C.mesh N⌉₊ i : ℤ) else 0

theorem fourMarkNodes_apply (C : YangMills.WilsonFamily g) (N p R : ℕ) (t u : ℝ)
    (i : Fin 4) (a : YM.Axis) :
    fourMarkNodes C N p R t u i a =
      if a = YM.timeAxis then
        (fourMarkAnchor ⌈t / C.mesh N⌉₊ R ⌈u / C.mesh N⌉₊ i : ZMod (C.period p * C.denominator N).val)
      else 0 := by
  change Int.cast (if a = YM.timeAxis then
    (fourMarkAnchor ⌈t / C.mesh N⌉₊ R ⌈u / C.mesh N⌉₊ i : ℤ) else 0) = _
  split_ifs
  · exact Int.cast_natCast _
  · exact Int.cast_zero

theorem fourMarkPoints_separated {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    fourMarkPoints t u ∈ YangMills.WilsonFamily.separated 4 := by
  change Function.Injective (fun i : Fin 4 => fourMarkPoints t u i)
  intro i j hij
  have htij := congrArg (fun x : YangMills.Spacetime => x YM.timeAxis) hij
  change targetTime t u i = targetTime t u j at htij
  fin_cases i <;> fin_cases j <;>
    norm_num [targetTime] at htij ⊢ <;> linarith

private theorem tendsto_natCeil_mul_mesh (C : YangMills.WilsonFamily g) {t : ℝ}
    (ht : 0 ≤ t) :
    Tendsto (fun N => C.mesh N * (⌈t / C.mesh N⌉₊ : ℝ)) atTop (𝓝 t) := by
  refine (latticeTimeShift_ceiling_tendsto C t).congr fun N => ?_
  have hmesh : 0 ≤ C.mesh N := by unfold YangMills.WilsonFamily.mesh; positivity
  have heq : (⌈t / C.mesh N⌉ : ℝ) = (⌈t / C.mesh N⌉₊ : ℝ) := by
    exact_mod_cast (Int.natCast_ceil_eq_ceil (div_nonneg ht hmesh)).symm
  rw [heq, mul_comm]

private theorem fourMarkTime_tendsto (C : YangMills.WilsonFamily g) (R : ℕ)
    {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (i : Fin 4) :
    Tendsto (fun N => C.mesh N * (fourMarkAnchor ⌈t / C.mesh N⌉₊ R ⌈u / C.mesh N⌉₊ i : ℝ))
      atTop (𝓝 (targetTime t u i)) := by
  have hmesh : Tendsto C.mesh atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop)
  have hR : Tendsto (fun N => (R : ℝ) * C.mesh N) atTop (𝓝 0) := by
    simpa only [mul_zero] using hmesh.const_mul (R : ℝ)
  have hR3 : Tendsto (fun N => (3*(R : ℝ)) * C.mesh N) atTop (𝓝 0) := by
    simpa only [mul_zero] using hmesh.const_mul (3*(R : ℝ))
  have hA := tendsto_natCeil_mul_mesh C ht
  have hU := tendsto_natCeil_mul_mesh C hu
  fin_cases i
  · convert hR using 1
    · funext N
      simp [fourMarkAnchor, mul_comm]
    · simp [targetTime]
  · convert hR.add (hA.const_mul 2) using 1
    · funext N
      simp [fourMarkAnchor, Nat.cast_add, Nat.cast_mul]
      ring
    · simp [targetTime]
  · convert (hR3.add (hA.const_mul 2)).add hU using 1
    · funext N
      simp [fourMarkAnchor, Nat.cast_add, Nat.cast_mul]
      ring
    · simp [targetTime]
  · convert (hR3.add (hA.const_mul 4)).add hU using 1
    · funext N
      simp [fourMarkAnchor, Nat.cast_add, Nat.cast_mul]
      ring
    · simp [targetTime]

theorem fourMarkNodes_tendsto (C : YangMills.WilsonFamily g) (R : ℕ)
    {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) {p : ℕ}
    (hz : fourMarkPoints t u ∈ YangMills.Wilson.periodPatch C p 4) :
    Tendsto (fun N => YangMills.Wilson.nodePosition C N p (fourMarkNodes C N p R t u))
      atTop (𝓝 (fourMarkPoints t u)) := by
  apply wrappedGrid_tendsto hz
  refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr fun i => ?_)
  refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr fun a => ?_)
  by_cases ha : a = YM.timeAxis
  · simpa [YM.Extraction.tag, YM.points, fourMarkPoints, ha] using fourMarkTime_tendsto C R ht hu i
  · simp [ha]

/-- The four-mark chain remains within the original temporal cylinder on
all sufficiently fine meshes for each sufficiently large period. -/
theorem eventually_fourMark_fits (C : YangMills.WilsonFamily g)
    {volumes : ℕ → ℕ} (hVolumes : StrictMono volumes) (R : ℕ)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      let A := ⌈t / C.mesh N⌉₊
      let h := ⌈u / C.mesh N⌉₊
      R < A ∧ 4*A+4*R+h+2 ≤ (C.period (volumes j) * C.denominator N).val := by
  have h := eventually_nativeSingleton_slab_fits C hVolumes ht
    (show 0 ≤ t+u by linarith) (2*R) 4
  filter_upwards [h] with j hj
  filter_upwards [hj] with N hN
  let A := ⌈t / C.mesh N⌉₊
  let H := ⌈u / C.mesh N⌉₊
  let S := ⌈(t+u) / C.mesh N⌉₊
  have hmesh : 0 ≤ C.mesh N := by unfold YangMills.WilsonFamily.mesh; positivity
  have hAS : A ≤ S := Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hmesh)
  have hHS : H ≤ S := Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hmesh)
  change 2*R < A ∧ 2*(A+2*R)+4*S+2 ≤ _ at hN
  change R < A ∧ 4*A+4*R+H+2 ≤ _
  omega

/-- Both ordered returns exist for any fixed four-token word on these exact
four centers, including the reflected real or imaginary component word. -/
theorem matchedFourMarkPointReturns {run : YangMills.Wilson.Construction g}
    (matched : YangMills.PerturbativeMatching.MatchedRun run)
    {periods : ℕ → ℕ} (hp : StrictMono periods) (R : ℕ)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (word : Fin 4 → run.family.Token) :
    let choice := run.refine periods hp
    let volume := periods ∘ choice.indices
    let z := fourMarkPoints t u
    (∀ᶠ j in atTop, Tendsto (fun N => run.family.finiteMoment N (volume j) word
      (fourMarkNodes run.family N (volume j) R t u)) atTop
      (𝓝 (YangMills.Wilson.periodValue matched.kernels (volume j) word z))) ∧
    Tendsto (fun j => YangMills.Wilson.periodValue matched.kernels (volume j) word z)
      atTop (𝓝 (choice.hierarchy.correlation none (choice.hierarchy.project ∘ word) z)) := by
  intro choice volume z
  have hz := fourMarkPoints_separated ht hu
  refine ⟨?_, matchedVolume_point_tendsto (matched.refinement periods hp) word hz⟩
  filter_upwards [eventually_periodPatch (C := run.family) hz (hp.comp choice.increasing)] with j hj
  exact finiteMoment_tendsto_at_fixed_point matched.fixedPeriodLimits word hj _
    (fourMarkNodes_tendsto run.family R ht.le hu.le hj)

/-- A fixed literal four-token word is bounded in the matched order of
limits on the original volumes and mesh sequence. -/
theorem eventually_norm_nativeFourMarkWord_le {run : YangMills.Wilson.Construction g}
    (matched : YangMills.PerturbativeMatching.MatchedRun run)
    {periods : ℕ → ℕ} (hp : StrictMono periods) (R : ℕ)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (word : Fin 4 → run.family.Token) :
    let choice := run.refine periods hp
    let volume := periods ∘ choice.indices
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      ‖run.family.finiteMoment N (volume j) word (fourMarkNodes run.family N (volume j) R t u)‖ ≤ B := by
  intro choice volume
  let z := fourMarkPoints t u
  let b := ‖choice.hierarchy.correlation none (choice.hierarchy.project ∘ word) z‖
  obtain ⟨hInner, hOuter⟩ := matchedFourMarkPointReturns matched hp R ht hu word
  have hb : 0 ≤ b := norm_nonneg _
  refine ⟨b+1, by linarith, ?_⟩
  filter_upwards [hInner, hOuter.norm.eventually_lt_const (show b < b+1 by linarith)] with j hj hjb
  exact (hj.norm.eventually_lt_const hjb).mono fun _ hN => hN.le

end NovemberBridge.MatchedNativeFourMarkReturns

#print axioms NovemberBridge.MatchedNativeFourMarkReturns.eventually_norm_nativeFourMarkWord_le
