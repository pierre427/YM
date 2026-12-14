import NovemberBridge.WilsonNativeWordFourMark
import NovemberBridge.WilsonNativePacketForwardCertificate
import NovemberBridge.MatchedDelayedSignedGap
import MathIR.YM.SU2WilsonBoxPurity
import MathIR.YM.SU2WilsonBoxCouplingSensitivity
import MathIR.YM.WilsonCubeMomentSurface

/-! The cube partition estimate and the matched four-copy word returns
jointly control the original four-offset Wilson test. -/

set_option autoImplicit false
noncomputable section

namespace NovemberBridge.WilsonMatchedBoxSeed

open Filter MeasureTheory YangMills
open ReflectedSlabTransferTrace WilsonThermalTransitionWindow
open WilsonVacuumFourOffsetCertificate WilsonNativePacketForwardCertificate
open WilsonFourMarkPressure WilsonFourMarkLiteralReadout WilsonNativeWordFourMark
open MathIR.YM.SU2WilsonBoxPurity MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2PeriodicGlueballVacuumWindow
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.BridgeTwoMarkedThermalToVacuum
open scoped NNReal Topology

private theorem defectLogZ_eq_bare_partition
    (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ) :
    MathIR.YM.SU2WilsonBoxCouplingSensitivity.defectLogZ l.val β =
      Real.log (YM.Wilson.partition NovSUtwo l β) := by
  letI : NeZero l.val := ⟨l.ne_zero⟩
  have h₂ : 2 ≤ l.val := by omega
  have hs (i : Fin 4) : 2 ≤ cube l.val i := h₂
  have hz : partition (cube l.val) β = MathIR.YM.CanonicalSU2Wilson.wilsonZ l.val hl β := by
    rw [partition, dif_pos hs]
    change MathIR.YM.SU2WilsonRectangularAllLinks.boxWilsonZ
      l.val l.val l.val l.val h₂ h₂ h₂ h₂ β = _
    unfold MathIR.YM.SU2WilsonRectangularAllLinks.boxWilsonZ
    rw [MathIR.YM.SU2WilsonRectangularAllLinks.box_partition_eq h₂ h₂ h₂ h₂,
      wilsonZ_eq_full4DPeriodicWilsonPartition l hl β]
    rfl
  have hp := (partition_pos hs β).ne'
  rw [MathIR.YM.SU2WilsonBoxCouplingSensitivity.defectLogZ,
    partition_eq_exp_mul_wilsonZ l hl β, ← hz,
    Real.log_mul (Real.exp_pos _).ne' hp, Real.log_exp]
  ring

/-- Native partition contrast, both terms evaluated at exactly the same coupling. -/
def bareContrast (G : YM.Gauge) (l : ℕ+) (β : ℝ) : ℝ :=
  16*Real.log (YM.Wilson.partition G l β) - Real.log (YM.Wilson.partition G (2*l) β)

private theorem bareContrast_eq (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ) :
    bareContrast NovSUtwo l β = cubeDeficit l.val β := by
  have hd : (2*l : ℕ+).val = 2*l.val := rfl
  unfold bareContrast
  rw [← defectLogZ_eq_bare_partition l hl,
    ← defectLogZ_eq_bare_partition (2*l) (by rw [hd]; omega), hd]
  unfold MathIR.YM.SU2WilsonBoxCouplingSensitivity.defectLogZ
  change _ = 16*Real.log (partition (cube l.val) β)-Real.log (partition (cube (2*l.val)) β)
  push_cast
  ring

/-- The actual matched bare partition contrast per site tends to zero
uniformly in period at physical side exactly one. -/
theorem matched_unit_box_pressure {g : GaugeGroup} {run : Wilson.Construction g}
    (matched : PerturbativeMatching.MatchedRun run) (hg : g.core = NovSUtwo)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ p, let W := run.family
      let l := W.denominator N
      W.mesh N * (l.val:ℝ) = 1 ∧ l.val ≤ (W.period p*l).val ∧
      0 ≤ bareContrast g.core l (W.beta N p) ∧
      bareContrast g.core l (W.beta N p) < ε * (l.val:ℝ)^4 := by
  let W := run.family
  let b := Wilson.wilsonOneLoop (maxwellReference g)
  have hb : 0 < b := matched.lattice.positive
  have hrun := matched.lattice.running b hb
  have hden : Tendsto (fun N => ((W.denominator N).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp W.denominatorStrict.tendsto_atTop
  have hlog : Tendsto (fun N => Real.log ((W.denominator N).val:ℝ) / (W.denominator N).val)
      atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hden
  have hrate := hlog.const_mul (4608*b)
  rw [mul_zero] at hrate
  filter_upwards [W.denominatorStrict.tendsto_atTop.eventually_ge_atTop 3,
    hrun, hrate.eventually_lt_const he] with N hL hh hsmall
  intro p
  let l := W.denominator N
  have hl : 3 ≤ l.val := hL
  have hlpos : 0 < (l.val:ℝ) := by exact_mod_cast l.pos
  have hlg : 0 < Real.log (l.val:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < l.val by omega))
  have hβ := hh p
  change |W.beta N p / Real.log (((l.val:ℝ)⁻¹)⁻¹) - 2*b| < b at hβ
  rw [inv_inv, abs_lt] at hβ
  have hβpos : 0 ≤ W.beta N p := by
    have H : 0 < W.beta N p / Real.log (l.val:ℝ) := by linarith
    simpa only [zero_mul] using ((lt_div_iff₀ hlg).1 H).le
  have hβmax : W.beta N p < (3*b)*Real.log (l.val:ℝ) :=
    (div_lt_iff₀ hlg).1 (by linarith)
  change 4608*b * (Real.log (l.val:ℝ) / l.val) < ε at hsmall
  rw [← mul_div_assoc, div_lt_iff₀ hlpos] at hsmall
  change W.mesh N * (l.val:ℝ) = 1 ∧ l.val ≤ (W.period p*l).val ∧ _
  refine ⟨inv_mul_cancel₀ hlpos.ne', Nat.le_mul_of_pos_left _ (W.period p).pos, ?_⟩
  rw [hg, bareContrast_eq l hl]
  refine ⟨cubeDeficit_nonneg (by omega) hβpos,
    (MathIR.YM.WilsonCubeMomentSurface.cubeDeficit_le_surface (by omega) hβpos).trans_lt ?_⟩
  have H : 1536*W.beta N p < ε*l.val := by linarith only [hβmax,hsmall]
  change 1536*W.beta N p*(l.val:ℝ)^3 < ε*(l.val:ℝ)^4
  simpa only [pow_succ (l.val:ℝ) 3, mul_assoc, mul_left_comm, mul_comm] using
    mul_lt_mul_of_pos_right H (pow_pos hlpos 3)

/-- The Haar polynomial error in the unnormalized native partition contrast
vanishes uniformly over the trajectory's periods at physical side one. -/
theorem matched_unit_box_moment_error {g : GaugeGroup} {run : Wilson.Construction g}
    (matched : PerturbativeMatching.MatchedRun run) (hg : g.core = NovSUtwo)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N in atTop, ∀ p, let W := run.family
      let l := W.denominator N
      ∃ h : 2 ≤ l.val,
        |MathIR.YM.WilsonCubeMomentSurface.momentContrast l.val h (W.beta N p) -
          bareContrast g.core l (W.beta N p)| < δ := by
  let W := run.family
  obtain ⟨ref, href, _, hbare⟩ := matched.trajectory.bare
  have H := W.denominatorStrict.tendsto_atTop
  have hdiv : Tendsto (fun N => 16 / (((W.denominator N).val : ℝ)^4)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.comp H))
  filter_upwards [H.eventually_ge_atTop 3, hdiv.eventually_lt_const hd] with N hL hsmall
  intro p
  let l := W.denominator N
  have hl : 3 ≤ l.val := hL
  have hβ : 0 ≤ W.beta N p := by
    apply le_trans _ (hbare N p).1
    unfold Wilson.wilsonBareCenter
    have hlog : 0 ≤ Real.log ((W.denominator N).val : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ l.val by omega))
    have hpos := matched.lattice.positive
    change 0 ≤ (ref + (2 * Wilson.wilsonOneLoop (maxwellReference g)) *
      Real.log ((W.denominator N).val:ℝ))/2
    positivity
  refine ⟨by change 2 ≤ l.val; omega, ?_⟩
  rw [hg, bareContrast_eq l hl]
  exact (MathIR.YM.WilsonCubeMomentSurface.momentContrast_error _ hβ).trans_lt hsmall

/-- Eventually every admissible seed side on every period already has a
first-cut Doeblin trace ceiling at least one. This is a bound on the
certificate's explicit expression, not on the physical excited trace. -/
theorem matched_cube_traceBudget_floor {g : GaugeGroup} {run : Wilson.Construction g}
    (matched : PerturbativeMatching.MatchedRun run) :
    ∀ᶠ N in atTop, ∀ p L : ℕ, 2 ≤ L →
      1 ≤ MathIR.YM.WilsonCubeMomentSurface.traceBudget L
        (24 * run.family.beta N p * (L:ℝ)^3) := by
  let W := run.family
  let b := Wilson.wilsonOneLoop (maxwellReference g)
  have hb : 0 < b := matched.lattice.positive
  obtain ⟨ref, href, _, hbare⟩ := matched.trajectory.bare
  have H : Tendsto (fun N => ((W.denominator N).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp W.denominatorStrict.tendsto_atTop
  filter_upwards [(Real.tendsto_log_atTop.comp H).eventually_ge_atTop (1/b)] with N hN
  change 1/b ≤ Real.log ((W.denominator N).val:ℝ) at hN
  have hprod := (div_le_iff₀ hb).1 hN
  intro p L hL
  apply MathIR.YM.WilsonCubeMomentSurface.cube_traceBudget_floor hL
  refine le_trans ?_ (hbare N p).1
  change 1/24 ≤ (ref + (2*b)*Real.log ((W.denominator N).val:ℝ))/2
  linarith only [href,hprod]

#print axioms matched_cube_traceBudget_floor
#print axioms matched_unit_box_moment_error
#print axioms matched_unit_box_pressure

/-- If two exactly doubled rooted Wilson histories are used to bound the
same-coupling seed by bracketing its target coupling, the bare coupling
mismatch is charged in the original positive partition integrals. -/
theorem cubeDeficit_add_width_le_root_contrast
    (A : YM.RG.History NovSUtwo) (h : A.Selected) (N p q : ℕ)
    (hL : 3 ≤ (A.S.side N p).val)
    (hSides : (A.S.side N q).val = 2 * (A.S.side N p).val)
    (hα : 0 ≤ A.β N p N) {β : ℝ} (hαβ : A.β N p N ≤ β) (hβγ : β ≤ A.β N q N) :
    cubeDeficit (A.S.side N p).val β +
      (96 * ((A.S.side N p).val : ℝ)^4 / (4 * A.β N q N + 1)) *
        (A.β N q N - A.β N p N) ≤
      16 * Real.log (∫ U, (A.rep N p 0).eval U ∂YM.Wilson.prior NovSUtwo _) -
        Real.log (∫ U, (A.rep N q 0).eval U ∂YM.Wilson.prior NovSUtwo _) := by
  have hQ : 3 ≤ (A.S.side N q).val := by omega
  rw [A.partition_eq h N p 0 (Nat.zero_le _), A.partition_eq h N q 0 (Nat.zero_le _),
    ← defectLogZ_eq_bare_partition _ hL, ← defectLogZ_eq_bare_partition _ hQ, hSides]
  exact MathIR.YM.SU2WilsonBoxCouplingSensitivity.cubeDeficit_add_coupling_width_le
    (by omega) hα hαβ hβγ

#print axioms cubeDeficit_add_width_le_root_contrast

private theorem vacuumLowDeficit_eq_zero_of_cap
    {ι : Type*} [DecidableEq ι] (D : SpectralPairData ι)
    {q : ℝ}
    (hCap : ∀ i, i ≠ D.i₀ → D.ρ i ≤ q) (d s : ℕ) :
    vacuumLowDeficit D d s q = 0 := by
  unfold vacuumLowDeficit
  calc
    _ = ∑' _ : ι, (0 : ℝ) := by
      apply tsum_congr
      intro i
      by_cases hi : i = D.i₀
      · simp [hi]
      · have hp := pow_le_pow_left₀ (D.ρ_nonneg i) (hCap i hi) (2*s)
        simp [hi, max_eq_left (sub_nonpos.mpr hp)]
    _ = 0 := tsum_zero

private theorem complexVacuumLowDeficit_eq_zero
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ} (F : ComplexSlabMark (NovSpatialTorus l) w)
    {q : ℝ}
    (hcap : ∀ i : physPosIdx (NovSpatialTorus l) hβ, i ≠ topIdx l hβ → normEig l hβ i ≤ q)
    (d s : ℕ) : complexVacuumLowDeficit l hβ F d s q = 0 := by
  unfold complexVacuumLowDeficit
  rw [vacuumLowDeficit_eq_zero_of_cap _ hcap, vacuumLowDeficit_eq_zero_of_cap _ hcap,
    zero_add, zero_div]

private theorem seed_controls_native_transfer
    (l : ℕ+) {L : ℕ} (hL : 2 ≤ L) (hLl : L ≤ l.val)
    {β a M : ℝ} (hβ : 0 ≤ β) (ha : 0 < a)
    (hM : M ≤ Real.log 2 / (a*L))
    (hSeed : cubeDeficit L β ≤ 1/200) :
    (∀ i : physPosIdx (NovSpatialTorus l) hβ, i ≠ topIdx l hβ →
      normEig l hβ i ≤ Real.exp (-(a*M))) ∧
    normPartition l hβ l.val-1 ≤ Real.exp (-((l.val : ℝ)*a*M/2)) := by
  letI : NeZero l.val := ⟨l.ne_zero⟩
  let S := NovSpatialTorus l
  let V := canonicalPrincipalEigenpair S β
  let E := physExcitationEnergy S hβ V
  have hEig (i : physPosIdx S hβ) : normEig l hβ i = Real.exp (-E i) := by
    rw [← show transferValue S hβ V i = Real.exp (-E i) from rfl, transferValue_eq_ratio]
    rw [normEig, (physEigenval_zero_eq_r0 _ hβ V).1]
  have hi₀ : physZeroIdx S hβ V = topIdx l hβ := rfl
  have hg := physicalGap_of_cubeDeficit_sharp hL hLl hβ ha hSeed V
  have ht := shorter_excZ_of_cubeDeficit_sharp hL hLl le_rfl (by omega : l.val ≤ 2*l.val) hβ hSeed V
  have hth := physZth_eq_normalized_seamGauge S hβ V l.val (hL.trans hLl)
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [hEig]
    apply Real.exp_le_exp.mpr
    have hh := (le_div_iff₀ ha).mp (hM.trans (hg i (by rwa [hi₀])))
    nlinarith only [hh]
  · have hZ : normPartition l hβ l.val = Zth E l.val := by
      unfold normPartition Zth
      apply tsum_congr
      intro i
      rw [hEig, ← Real.exp_nat_mul, mul_neg]
    rw [hZ, Zth_eq_one_add_exc (physZeroIdx S hβ V) (physExcitationEnergy_zero S hβ V) hth.1,
      add_sub_cancel_left]
    have hLa : 0 < a * (L : ℝ) := by positivity
    have hRate : a*M ≤ Real.log 2 / (L : ℝ) := by
      apply (le_div_iff₀ (by positivity : 0 < (L : ℝ))).2
      linarith only [(le_div_iff₀ hLa).1 hM]
    have hs := mul_le_mul_of_nonneg_left hRate (Nat.cast_nonneg l.val : (0 : ℝ) ≤ l.val)
    have hExp : Real.exp (-((l.val : ℝ)*Real.log 2/(2*L))) ≤
        Real.exp (-((l.val : ℝ)*a*M/2)) := by
      apply Real.exp_le_exp.mpr
      have h : (l.val : ℝ)*Real.log 2/(2*L) = (l.val : ℝ)*(Real.log 2/L)/2 := by ring
      rw [h]
      linarith only [hs]
    exact ht.trans hExp

#print axioms seed_controls_native_transfer


private theorem eventually_word_quartet_fits
    {g : GaugeGroup} (W : WilsonFamily g) {volumes : ℕ → ℕ} (hVolumes : StrictMono volumes)
    {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (R : ℕ) :
    ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      4*(⌈t/W.mesh N⌉₊+R)+⌈u/W.mesh N⌉₊+2 ≤
        (W.period (volumes j)*W.denominator N).val := by
  have h := eventually_nativeSingleton_slab_fits W hVolumes
    (show 0 < 2*t by positivity) hu (2*R+1) 1
  filter_upwards [h] with j hj
  filter_upwards [hj] with N hN
  let a := W.mesh N
  have ha : 0 < a := by unfold a WilsonFamily.mesh; positivity
  have hb : (⌈t/a⌉₊ : ℝ) < t/a+1 := Nat.ceil_lt_add_one (by positivity)
  have hc : 2*t/a ≤ (⌈2*t/a⌉₊ : ℝ) := Nat.le_ceil _
  have hh : 2*⌈t/a⌉₊ ≤ ⌈2*t/a⌉₊+1 := by
    have hlt : (2*⌈t/a⌉₊ : ℝ) < (⌈2*t/a⌉₊ : ℝ)+2 := by
      calc
        _ < 2*(t/a+1) := mul_lt_mul_of_pos_left hb (by norm_num)
        _ = 2*t/a+2 := by ring
        _ ≤ _ := add_le_add_left hc _
    have hnat : 2*⌈t/a⌉₊ < ⌈2*t/a⌉₊+2 := by exact_mod_cast hlt
    omega
  have hspan := hN.2
  change 2*(⌈2*t/a⌉₊+(2*R+1))+1*⌈u/a⌉₊+2 ≤ _ at hspan
  change 4*(⌈t/a⌉₊+R)+⌈u/a⌉₊+2 ≤ _
  omega

/-- One same-coupling cube estimate below `1/200` at a bounded physical side suffices for
the actual matched four-offset bound. All four-copy marks are measured on
the original matched cubic cutoff. The seed criterion is the 4D transcription of the 2D
O(4)/O(3) sigma-model finite-volume criterion (OpenAI O(4) preprint, 2026-09-23, Prop. 2.2;
O(3) continuum paper, 2026-10-04, Lemma 8.2, Prop. 8.3). -/
theorem matched_massGap_of_cubeSeed_sharp
    {g : GaugeGroup} {D : YM.Family g.core}
    {o : YM.Extraction.Order} {S : YM.Table D.book} (F : YM.Spec.Final D o S)
    {refine : (q : ℕ → ℕ) → StrictMono q → Wilson.VolumeChoice (wilsonFamily D)}
    (matched : PerturbativeMatching.MatchedRun ⟨wilsonFamily D, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : o.per.choose = periods ∘ (refine periods hp).indices)
    (hβ : ∀ N p, 0 ≤ (wilsonFamily D).beta N p)
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hSeed : ∃ᶠ j in atTop, ∃ᶠ N in atTop,
      let W := wilsonFamily D
      let p := (periods ∘ (refine periods hp).indices) j
      let l := (W.period p*W.denominator N).val
      ∃ L : ℕ, 2 ≤ L ∧ L ≤ l ∧ W.mesh N*(L : ℝ) ≤ ℓ ∧
        cubeDeficit L (W.beta N p) ≤ 1/200) :
    (YangMills.view F.action).HasMassGap (Real.log 2/ℓ) := by
  obtain ⟨step, hstep⟩ : ∃ step : ℝ≥0, 0 < step := ⟨1, one_pos⟩
  let W := wilsonFamily D
  let J := periods ∘ (refine periods hp).indices
  let M := Real.log 2 / ℓ
  have hM : 0 < M := div_pos (Real.log_pos (by norm_num)) hℓ
  apply matched_invariantMassGap_of_native_forward_only_certificates F matched hp hChosen hstep hM
  intro word
  obtain ⟨lo, hi, hlo, hhi, hz⟩ := MatchedDelayedSignedGap.exists_word_time_bounds word
  let z := YM.Word.positions word.val
  let v := YM.Word.tokens word.val
  let R := nativePacketRadius D v
  have hVol : StrictMono J := hp.comp (refine periods hp).increasing
  have hi0 : 0 < hi := hlo.trans_le hhi
  have hbox : ∀ j, lo ≤ z j YM.timeAxis ∧ z j YM.timeAxis ≤ hi := hz
  refine ⟨lo, hi, hlo, hhi, hz, ?_⟩
  intro K hK η hη
  obtain ⟨Bre, hBre, hRe⟩ := eventually_nativeFourMark_packet_le D F.room.cutoff matched hp v z
    word.property.1 hlo hhi zero_lt_one hbox false
  obtain ⟨Bim, hBim, hIm⟩ := eventually_nativeFourMark_packet_le D F.room.cutoff matched hp v z
    word.property.1 hlo hhi zero_lt_one hbox true
  let B := 1 + Real.sqrt Bre + Real.sqrt Bim
  have hB : 0 < B := by dsimp [B]; positivity
  have hcut : 0 < (η/B)^2 := by positivity
  have hT : Tendsto (fun j => ((W.period (J j)).val : ℝ)*M/2) atTop atTop := by
    have h := (tendsto_natCast_atTop_atTop.comp (W.periodStrict.comp hVol).tendsto_atTop).atTop_mul_const
      (show 0 < M/2 by positivity)
    refine h.congr (fun j => ?_)
    change ((W.period (J j)).val : ℝ)*(M/2) = ((W.period (J j)).val : ℝ)*M/2
    ring
  have hSmall := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hT).eventually_lt_const hcut
  have hGeometry := eventually_word_quartet_fits W hVol hi0 zero_le_one R
  have hRead := eventually_nativePacket_readout_with_mark hg D F.room.cutoff v rfl
    hVol hβ z hlo hhi (show 0 ≤ (step : ℝ) by positivity) hbox K
  have hBoth := hGeometry.and (hRead.and (hRe.and hIm))
  refine ((hSeed.and_eventually hBoth).and_eventually hSmall).mono fun j hj => ?_
  have hh := hj.1.2.1.and (hj.1.2.2.1.and (hj.1.2.2.2.1.and hj.1.2.2.2.2))
  refine (hj.1.1.and_eventually hh).mono fun N hN => ?_
  let p := J j
  let l := W.period p*W.denominator N
  let a := W.mesh N
  let β := W.beta N p
  let h := ⌈1/a⌉₊
  obtain ⟨L, hL, hLl, hLℓ, hDef⟩ := hN.1
  obtain ⟨hl, hb, w, d, mark, hd, hspan, hMark, hAligned⟩ := hN.2.2.1
  have ha : 0 < a := by unfold a W WilsonFamily.mesh; positivity
  have hh₁ : 1 ≤ h := by
    have hh' := Nat.le_ceil (1/a)
    by_contra! hzero
    have he : h = 0 := by omega
    change (1/a : ℝ) ≤ (h : ℝ) at hh'
    rw [he, Nat.cast_zero] at hh'
    exact (not_le_of_gt (by positivity : 0 < (1/a : ℝ))) hh'
  have hq₁ : 1 ≤ d := by omega
  let s := ⌈(step : ℝ)/a⌉₊
  have hd₂ : 2 ≤ d := by
    have h := hMark.2.1
    omega
  have hfit : 4*w+2*d+h+2 ≤ l.val := by
    have hh₀ := hN.2.1
    change 4*(⌈hi/a⌉₊+R)+h+2 ≤ l.val at hh₀
    obtain ⟨hw, hd', _, _, hwin, _⟩ := hMark
    change w = ⌈hi/a⌉₊+R-(⌈lo/a⌉₊-R) at hw
    change d = 2*(⌈lo/a⌉₊-R) at hd'
    have ha' := hwin.a_pos
    have hceil : ⌈lo/a⌉₊ ≤ ⌈hi/a⌉₊ :=
      Nat.ceil_mono (div_le_div_of_nonneg_right hhi ha.le)
    omega
  have hM' : M ≤ Real.log 2 / (a*L) := by
    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le (by positivity) hLℓ
  obtain ⟨hc, ht⟩ := seed_controls_native_transfer l hL hLl hb ha hM' hDef
  have hperiod : (l.val : ℝ)*a = ((W.period p).val : ℝ) := by
    unfold l a WilsonFamily.mesh
    norm_num [PNat.mul_coe]
  have hsmall : Real.exp (-((l.val : ℝ)*a*M/2)) ≤ (η/B)^2 := by
    rw [hperiod]
    exact hj.2.le
  have hZ := WilsonMeshFirstThermalPressure.one_le_normPartition_at l hb (hL.trans hLl)
  have hFrac : 1-(normPartition l hb l.val)⁻¹ ≤ (η/B)^2 := by
    have hEq : 1-(normPartition l hb l.val)⁻¹ =
        (normPartition l hb l.val-1)/normPartition l hb l.val := by
      rw [sub_div, div_self (by linarith : normPartition l hb l.val ≠ 0), one_div]
    rw [hEq]
    exact (div_le_self (sub_nonneg.mpr hZ) hZ).trans (ht.trans hsmall)
  have hf : Real.sqrt (1-(normPartition l hb l.val)⁻¹) ≤ η/B :=
    (Real.sqrt_le_sqrt hFrac).trans_eq (Real.sqrt_sq (by positivity))
  have hfit' : 4*w+2*d+h < l.val := by omega
  have hRe' := hN.2.2.2.1 w d mark hfit' hMark
  have hIm' := hN.2.2.2.2 w d mark hfit' hMark
  have hfour : Real.sqrt (nativeFourMark l (β := β) mark.rePart mark.re_gaugeInvariant d h (by omega)) +
      Real.sqrt (nativeFourMark l (β := β) mark.imPart mark.im_gaugeInvariant d h (by omega)) ≤ B :=
    (add_le_add (Real.sqrt_le_sqrt hRe') (Real.sqrt_le_sqrt hIm')).trans (by unfold B; linarith)
  have hOut := complexOutgoingThermalDecrement_le_nativeFourMark l hb hl mark hq₁ hh₁ hfit (d := s)
  have hOut' := hOut.trans (mul_le_mul hf hfour (by positivity) (by positivity))
  have hVac := complexVacuumLowDeficit_eq_zero l hb mark hc d s
  refine ⟨hb, w, d, mark, hl, hd₂, hspan, hMark, fun i hi => hAligned i (hi.trans hK), ?_⟩
  rw [forwardOnlyFourOffsetBudget, hVac, zero_add]
  exact hOut'.trans_eq (div_mul_cancel₀ η hB.ne')

/-- One same-coupling cube estimate at a bounded physical side suffices for
the actual matched four-offset bound.  The `1/30000` form, a corollary of
`matched_massGap_of_cubeSeed_sharp`. -/
theorem matched_massGap_of_cubeSeed
    {g : GaugeGroup} {D : YM.Family g.core}
    {o : YM.Extraction.Order} {S : YM.Table D.book} (F : YM.Spec.Final D o S)
    {refine : (q : ℕ → ℕ) → StrictMono q → Wilson.VolumeChoice (wilsonFamily D)}
    (matched : PerturbativeMatching.MatchedRun ⟨wilsonFamily D, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : o.per.choose = periods ∘ (refine periods hp).indices)
    (hβ : ∀ N p, 0 ≤ (wilsonFamily D).beta N p)
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hSeed : ∃ᶠ j in atTop, ∃ᶠ N in atTop,
      let W := wilsonFamily D
      let p := (periods ∘ (refine periods hp).indices) j
      let l := (W.period p*W.denominator N).val
      ∃ L : ℕ, 2 ≤ L ∧ L ≤ l ∧ W.mesh N*(L : ℝ) ≤ ℓ ∧
        cubeDeficit L (W.beta N p) ≤ 1/30000) :
    (YangMills.view F.action).HasMassGap (Real.log 2/ℓ) :=
  matched_massGap_of_cubeSeed_sharp F matched hg hp hChosen hβ hℓ
    (hSeed.mono fun _ hj => hj.mono fun _ hN => by
      obtain ⟨L, h1, h2, h3, h4⟩ := hN
      exact ⟨L, h1, h2, h3, h4.trans (by norm_num)⟩)

#print axioms matched_massGap_of_cubeSeed
#print axioms matched_massGap_of_cubeSeed_sharp

end NovemberBridge.WilsonMatchedBoxSeed
