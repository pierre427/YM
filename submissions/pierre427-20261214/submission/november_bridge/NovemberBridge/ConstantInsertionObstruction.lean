/-
  NovemberBridge/ConstantInsertionObstruction.lean
  Lean 4.32.0 | scope: exploratory_research

  No configuration-constant witness for the November public target
  ================================================================

  The October public `JointExistence` admits a generalized-free-field witness whose
  insertions ignore the link configuration (hairer/humanise-yang-mills @ bd402a7, G01).
  This module proves that the November public target `Construction.Realizes`
  (OpenAI-YM-20261104 @ c1bb5a5566b2bad9d593980d470439f815895317) admits no witness of
  that kind, for any Maxwell reference.

  A second theorem, `not_realizes_of_washout`, excludes insertions that depend on the
  configuration but whose dependence vanishes in the mesh limit.

  Argument, using only clauses of the pinned public statement:
  1. Lattice step (`blind_of_forget`). `ContinuumLimit.pointwise` with
     `FixedPointReturns.fixedPeriod` ties every unselected continuum correlation of
     microscopic tokens to finite moments of the run's own insertions. If those
     moments forget the sites as the mesh is refined (`MomentsForgetSites`), the
     unselected correlations ignore separated positions. Two hypotheses give this:
     - `forget_of_constant`: the insertions eventually ignore the configuration.
       `WilsonData.translate` then makes the moments exactly site-independent. The
       measure is not used.
     - `forget_of_washout` (`ConfigurationWashout`): at each period and token the
       insertions are bounded uniformly in the mesh, and their oscillation over
       configurations tends to zero. `WilsonData.translate` turns a change of sites
       into a change of configuration. Continuity from `WilsonRegularity` gives
       integrability, and the normalized `wilsonLaw` has total mass at most one
       (`wilsonLaw_univ_le`).
     Structural fields used: `periodStrict`, `denominatorStrict`,
     `VolumeChoice.increasing`.
  2. Phase step (`phase_blind`). `ObservablePhases.Law.trains`, with the continuity,
     normalization and full support in `Reconstructed`, gives equal second moments for
     two phase readings of the same tokens at different sites. Their difference has
     zero mean square, so every phase reading, the selected one included, also
     ignores positions.
  3. Trace step (`traceTest_not_blind`). `TraceTest.shortDistance` needs
     `r^8 log(1/r)^2 * traceTwo r` to tend to `3 dim g / pi^4 > 0`. A position-blind
     `traceTwo` is constant for `r > 0`, so the product tends to `0`.

  The obstruction does not use `WilsonData` raw linearity or `GradedTokens`,
  `ShortDistance.MaxwellLimit`, the Ward laws, the OPE clauses, `WilsonTrajectory`, or
  `TraceTest.excludes`. Both hypotheses are about all tokens. A witness with even one
  token whose configuration dependence survives the limit is not covered. Neither
  theorem assumes the other: constant insertions may be unbounded in the mesh. A
  washout that is not uniform over configurations, or holds only in a weaker norm, is
  not covered. A route whose limit is position-dependent but Gaussian would have to
  be excluded by `TraceTest.excludes` and the OPE clauses, which this module does not
  use. The theorems say nothing about whether the submitted witness carries
  Yang–Mills content beyond these clauses.
-/
import YangMills.Existence
set_option autoImplicit false
noncomputable section
open YangMills YangMills.Wilson Filter MeasureTheory
open scoped Topology

namespace NovemberBridge.ConstantInsertionObstruction
variable {g : GaugeGroup} {C : WilsonFamily g}

/-- Correlations in phase `s` of microscopic tokens do not depend on the separated sites. -/
def PositionBlind (T : Hierarchy C) (s : Option T.Character) : Prop :=
  ∀ (n : ℕ) (v : Fin n → C.Token) (x y : Points n), x ∈ separated n → y ∈ separated n →
    T.correlation s (fun i => T.project (v i)) x = T.correlation s (fun i => T.project (v i)) y

theorem timePair_time (r : ℝ) (i : Fin 2) :
    (Hierarchy.timePair r i) timeAxis = if i = 0 then -(r/2) else r/2 := by
  fin_cases i <;> simp [Hierarchy.timePair, Fin.append, Fin.addCases]

theorem timePair_separated {r : ℝ} (hr : r ≠ 0) : Hierarchy.timePair r ∈ separated 2 := by
  show Function.Injective _
  intro i j hij
  have h := congrArg (fun p : Spacetime => p timeAxis) hij
  simp only at h
  change Hierarchy.timePair r i timeAxis = Hierarchy.timePair r j timeAxis at h
  rw [timePair_time, timePair_time] at h
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> (apply hr; linarith)

theorem scale_tendsto :
    Tendsto (fun r : ℝ => r ^ 8 * (Real.log r⁻¹) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have h := (_root_.tendsto_log_mul_rpow_nhdsGT_zero (r := 4) (by norm_num)).pow 2
  simp only [zero_pow (two_ne_zero)] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have : r ^ (4:ℝ) = r ^ (4:ℕ) := by exact_mod_cast Real.rpow_natCast r 4
  rw [this, Real.log_inv]; ring

/-- The selected centered-trace point return strictly decreases between some
positive separation below one and separation one. -/
theorem traceTest_exists_strict_drop (T : Hierarchy C) (trace : T.TraceTest) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, (T.traceTwo 1).re < (T.traceTwo r).re := by
  by_contra! h
  let scale (r : ℝ) := r ^ 8 * (Real.log r⁻¹) ^ 2
  have hlim : Tendsto (fun r => scale r * (T.traceTwo r).re) (𝓝[>] 0)
      (𝓝 (3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4)) := by
    have hre := Complex.continuous_re.continuousAt.tendsto.comp trace.shortDistance
    simpa only [scale, Function.comp_def, Complex.smul_re, smul_eq_mul, Complex.ofReal_re] using hre
  have hcomparison : Tendsto (fun r => scale r * (T.traceTwo 1).re) (𝓝[>] 0) (𝓝 0) := by
    simpa only [scale, zero_mul] using scale_tendsto.mul_const (T.traceTwo 1).re
  have hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), scale r * (T.traceTwo r).re ≤ scale r * (T.traceTwo 1).re := by
    have hone : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hone] with r hr hr1
    exact mul_le_mul_of_nonneg_left (h r ⟨hr, hr1⟩) (by dsimp [scale]; positivity)
  exact trace.amplitudePositive.not_ge (le_of_tendsto_of_tendsto hlim hcomparison hb)

/-- A trace test is incompatible with a selected-phase correlation that ignores positions. -/
theorem traceTest_not_blind (T : Hierarchy C) (trace : T.TraceTest)
    (cover : Function.Surjective T.project) (blind : PositionBlind T (some T.selected)) : False := by
  obtain ⟨v, hv⟩ := cover ⟨4, T.centeredTrace⟩
  obtain ⟨r, hr, hdrop⟩ := traceTest_exists_strict_drop T trace
  have heq : T.traceTwo r = T.traceTwo 1 := by
    simpa [Hierarchy.traceTwo, hv] using
      blind 2 (fun _ => v) (Hierarchy.timePair r) (Hierarchy.timePair 1)
        (timePair_separated hr.1.ne') (timePair_separated one_ne_zero)
  exact hdrop.ne (congrArg Complex.re heq).symm

variable {B : Maxwell.Reference g}

/-- A token of the same continuum limit represents the centered trace. The
actual Wilson adjoint token has the same physical label, so its reflected
pair has the selected trace's strict decrease at two symmetric separations. -/
theorem continuum_trace_reflected_timePair_strict_drop (D : WilsonData B C)
    {kernels : PeriodPointTable C} {volumes : ℕ → ℕ} (T : Hierarchy C)
    (hlim : ContinuumLimit D kernels volumes T) :
    ∃ (v : C.Token) (r : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 ∧
      let tokens : Fin 2 → C.Token := Fin.cons (D.starToken v) (fun _ : Fin 1 => v)
      let G (x : ℝ) := (T.correlation (some T.selected) (T.project ∘ tokens) (Hierarchy.timePair x)).re
      G 1 < G r := by
  obtain ⟨v, hv⟩ := hlim.adjoints.covers ⟨4, T.centeredTrace⟩
  obtain ⟨phases⟩ := hlim.vacuumSectors
  have hSelf : T.theory.adjointLabel (T.toLabel 4 T.centeredTrace) =
      T.toLabel 4 T.centeredTrace := by
    rw [← (phases.source T.selected).commonAdjoint]
    exact (phases.source T.selected).centeredAdjoint
  have hvLabel : WilsonData.physicalLabel T v = T.toLabel 4 T.centeredTrace := by
    exact congrArg (fun a : T.Tag => T.toLabel a.1 a.2) hv
  have hReflect : WilsonData.physicalLabel T (D.starToken v) = T.toLabel 4 T.centeredTrace := by
    rw [hlim.adjoints.respects, hvLabel, hSelf]
  let tokens : Fin 2 → C.Token := Fin.cons (D.starToken v) (fun _ : Fin 1 => v)
  have hG (x : ℝ) (hx : x ≠ 0) :
      T.correlation (some T.selected) (T.project ∘ tokens) (Hierarchy.timePair x) =
        T.traceTwo x := by
    obtain ⟨moment, hmoment⟩ := hlim.fieldSpace.multilinear (some T.selected) 2
      (Hierarchy.timePair x) (timePair_separated hx)
    unfold Hierarchy.traceTwo
    rw [hmoment, hmoment]
    congr 1
    funext i
    fin_cases i
    · exact hReflect
    · exact hvLabel
  obtain ⟨r, hr, hdrop⟩ := traceTest_exists_strict_drop T hlim.trace
  refine ⟨v, r, hr, ?_⟩
  change (T.correlation (some T.selected) (T.project ∘ tokens) (Hierarchy.timePair 1)).re <
    (T.correlation (some T.selected) (T.project ∘ tokens) (Hierarchy.timePair r)).re
  rw [hG 1 one_ne_zero, hG r hr.1.ne']
  exact hdrop

open ObservablePhases

theorem read_eq_of_length (T : Hierarchy C) (s : Option T.Character) (w : Word C) {n : ℕ}
    (h : w.length = n) :
    read T s w = T.correlation s (fun i : Fin n => T.project (w.get (i.cast h.symm)).2)
      (WithLp.toLp 2 fun i : Fin n => (w.get (i.cast h.symm)).1) := by
  subst h; rfl

theorem sites_separated (w : Word C) (h : (w.map Prod.fst).Nodup) :
    (WithLp.toLp 2 fun i : Fin w.length => (w.get i).1 : Points w.length) ∈ separated w.length := by
  show Function.Injective _
  intro i j hij
  have inj := List.nodup_iff_injective_get.mp h
  have := @inj ⟨i, by simp⟩ ⟨j, by simp⟩ (by simpa using hij)
  exact Fin.ext (by simpa using congrArg Fin.val this)

/-- Blindness transferred to words with the same tokens and distinct sites. -/
theorem read_blind (T : Hierarchy C) (s : Option T.Character) (blind : PositionBlind T s)
    (w w' : Word C) (hw : (w.map Prod.fst).Nodup) (hw' : (w'.map Prod.fst).Nodup)
    (tok : w.map Prod.snd = w'.map Prod.snd) : read T s w = read T s w' := by
  have hl : w'.length = w.length := by
    simpa using (congrArg List.length tok).symm
  rw [read_eq_of_length T s w rfl, read_eq_of_length T s w' hl]
  have htok : ∀ i : Fin w.length, (w'.get (i.cast hl.symm)).2 = (w.get i).2 := by
    intro i
    have hi : i.val < (w.map Prod.snd).length := by simp
    have := List.getElem_of_eq tok hi
    simp only [List.getElem_map] at this
    simpa [List.get_eq_getElem] using this.symm
  simp only [Fin.cast_eq_self, htok]
  apply blind
  · exact sites_separated w hw
  · have := sites_separated w' hw'
    show Function.Injective _
    intro i j hij
    have := @this (i.cast hl.symm) (j.cast hl.symm) hij
    exact Fin.ext (by simpa using congrArg Fin.val this)


theorem train_two (D : WilsonData B C) (a b : SeparatedWord C) (n : ℕ) :
    train D ![a, b] ![false, true] n =
      a.val ++ (reflected D b.val).map
        (fun p => (p.1 + EuclideanSpace.single timeAxis (n:ℝ), p.2)) := by
  have h0 : EuclideanSpace.single timeAxis (0:ℝ) = 0 := by ext; simp
  simp [train, List.ofFn_succ, h0]

/-- The time mirror on continuum sites. -/
def mirror (p : Spacetime) : Spacetime :=
  WithLp.toLp 2 (fun a => if a = timeAxis then -p a else p a)

theorem mirror_injective : Function.Injective mirror := by
  intro p q h
  ext a
  have := congrArg (fun r : Spacetime => r a) h
  by_cases ha : a = timeAxis <;> simpa [mirror, ha] using this

theorem reflected_sites (D : WilsonData B C) (w : Word C) :
    (reflected D w).map Prod.fst = (w.map Prod.fst).reverse.map mirror := by
  simp [reflected, mirror, List.map_reverse, Function.comp_def]

theorem reflected_tokens (D : WilsonData B C) (w : Word C) :
    (reflected D w).map Prod.snd = (w.map Prod.snd).reverse.map D.starToken := by
  simp [reflected, List.map_reverse, Function.comp_def]

theorem train_tokens (D : WilsonData B C) (a b : SeparatedWord C) (n : ℕ) :
    (train D ![a, b] ![false, true] n).map Prod.snd =
      a.val.map Prod.snd ++ (b.val.map Prod.snd).reverse.map D.starToken := by
  rw [train_two, List.map_append, ← reflected_tokens]
  simp [Function.comp_def]

theorem train_nodup (D : WilsonData B C) (a b : SeparatedWord C) :
    ∀ᶠ n : ℕ in atTop, ((train D ![a, b] ![false, true] n).map Prod.fst).Nodup := by
  classical
  let A := a.val.map Prod.fst
  let R := (reflected D b.val).map Prod.fst
  have hR : R.Nodup := by
    simp only [R, reflected_sites]
    exact (List.nodup_reverse.mpr b.prop).map mirror_injective
  have far : ∀ᶠ n : ℕ in atTop, ∀ q ∈ A.toFinset ×ˢ R.toFinset,
      q.1 timeAxis ≠ q.2 timeAxis + n := by
    rw [Filter.eventually_all_finset]
    intro q _
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop
      (q.1 timeAxis - q.2 timeAxis)] with n hn
    intro h; linarith
  filter_upwards [far] with n hn
  rw [train_two, List.map_append, List.map_map]
  refine List.nodup_append.mpr ⟨a.prop, ?_, ?_⟩
  · have : ((reflected D b.val).map (Prod.fst ∘
        fun p : Spacetime × C.Token => (p.1 + EuclideanSpace.single timeAxis (n:ℝ), p.2))) =
        R.map (· + EuclideanSpace.single timeAxis (n:ℝ)) := by
      simp [R, Function.comp_def]
    rw [this]
    exact hR.map (add_left_injective _)
  · intro x hx y hy hxy
    simp only [List.mem_map, Function.comp_apply] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    have hq := hn (x, p.1) (by
      simp only [Finset.mem_product, List.mem_toFinset]
      exact ⟨hx, List.mem_map_of_mem hp⟩)
    apply hq
    have := congrArg (fun r : Spacetime => r timeAxis) hxy
    simpa using this

theorem trains_two (D : WilsonData B C) (T : Hierarchy C) (law : Law D T)
    (a b : SeparatedWord C) :
    Tendsto (fun n => read T none (train D ![a, b] ![false, true] n)) atTop
      (𝓝 (∫ χ, signature T χ a * star (signature T χ b) ∂T.phaseMeasure)) := by
  simpa [Fin.prod_univ_two] using law.trains 2 ![a, b] ![false, true]

/-- With position-blind unselected readings, the second phase moments depend only on tokens. -/
theorem moment_tokens (D : WilsonData B C) (T : Hierarchy C) (law : Law D T)
    (blind : PositionBlind T none) (a b a' b' : SeparatedWord C)
    (ha : a.val.map Prod.snd = a'.val.map Prod.snd)
    (hb : b.val.map Prod.snd = b'.val.map Prod.snd) :
    (∫ χ, signature T χ a * star (signature T χ b) ∂T.phaseMeasure) =
      ∫ χ, signature T χ a' * star (signature T χ b') ∂T.phaseMeasure := by
  refine tendsto_nhds_unique (trains_two D T law a b) ((trains_two D T law a' b').congr' ?_)
  filter_upwards [train_nodup D a b, train_nodup D a' b'] with n h h'
  refine (read_blind T none blind _ _ h h' ?_).symm
  rw [train_tokens, train_tokens, ha, hb]


theorem signature_continuous (T : Hierarchy C) (rec : T.Reconstructed) (a : SeparatedWord C) :
    Continuous fun χ => signature T χ a :=
  rec.characterContinuity _ _ (sites_separated a.val a.prop)

/-- Equal second moments force two continuous phase readings to agree everywhere. -/
theorem signature_eq (D : WilsonData B C) (T : Hierarchy C) (law : Law D T)
    (rec : T.Reconstructed) (blind : PositionBlind T none) (a b : SeparatedWord C)
    (tok : a.val.map Prod.snd = b.val.map Prod.snd) :
    (fun χ => signature T χ a) = fun χ => signature T χ b := by
  haveI := rec.normalized
  haveI := rec.fullSupport
  set X := fun χ => signature T χ a
  set Y := fun χ => signature T χ b
  have hX : Continuous X := signature_continuous T rec a
  have hY : Continuous Y := signature_continuous T rec b
  have int : ∀ f g : T.Character → ℂ, Continuous f → Continuous g →
      Integrable (fun χ => f χ * star (g χ)) T.phaseMeasure := fun f g hf hg =>
    (hf.mul hg.star).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have m1 := moment_tokens D T law blind a b a a rfl tok.symm
  have m2 := moment_tokens D T law blind b a a a tok.symm rfl
  have m3 := moment_tokens D T law blind b b a a tok.symm tok.symm
  let fXX := fun χ => X χ * star (X χ)
  let fXY := fun χ => X χ * star (Y χ)
  let fYX := fun χ => Y χ * star (X χ)
  let fYY := fun χ => Y χ * star (Y χ)
  have expand : (fun χ => (X χ - Y χ) * star (X χ - Y χ)) = (fXX - fXY) - (fYX - fYY) := by
    funext χ; simp only [Pi.sub_apply, fXX, fXY, fYX, fYY, star_sub]; ring
  have zero : ∫ χ, (X χ - Y χ) * star (X χ - Y χ) ∂T.phaseMeasure = 0 := by
    rw [expand, integral_sub' ((int X X hX hX).sub (int X Y hX hY))
        ((int Y X hY hX).sub (int Y Y hY hY)),
      integral_sub' (int X X hX hX) (int X Y hX hY), integral_sub' (int Y X hY hX) (int Y Y hY hY)]
    simp only [X, Y] at m1 m2 m3 ⊢
    rw [m1, m2, m3]; ring
  have real : (fun χ => (X χ - Y χ) * star (X χ - Y χ)) =
      fun χ => ((Complex.normSq (X χ - Y χ) : ℝ) : ℂ) := by
    funext χ; exact Complex.mul_conj _
  rw [real, integral_complex_ofReal, Complex.ofReal_eq_zero] at zero
  have cont : Continuous fun χ => Complex.normSq (X χ - Y χ) :=
    Complex.continuous_normSq.comp (hX.sub hY)
  have ae := (integral_eq_zero_iff_of_nonneg (fun χ => Complex.normSq_nonneg _)
    (cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp zero
  have everywhere := (Continuous.ae_eq_iff_eq T.phaseMeasure cont continuous_const).mp ae
  funext χ
  have h0 : Complex.normSq (X χ - Y χ) = 0 := congrFun everywhere χ
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp h0)

theorem ofFn_nodup {n : ℕ} (x : Points n) (v : Fin n → C.Token) (hx : x ∈ separated n) :
    ((List.ofFn fun i => (x i, v i)).map Prod.fst).Nodup := by
  rw [List.map_ofFn]
  exact List.nodup_ofFn.mpr hx

theorem read_ofFn (T : Hierarchy C) (s : Option T.Character) {n : ℕ} (x : Points n)
    (v : Fin n → C.Token) :
    read T s (List.ofFn fun i => (x i, v i)) = T.correlation s (fun i => T.project (v i)) x := by
  rw [read_eq_of_length T s _ (List.length_ofFn)]
  simp

/-- Position-blind unselected readings and the phase law make every phase reading blind. -/
theorem phase_blind (D : WilsonData B C) (T : Hierarchy C) (law : Law D T)
    (rec : T.Reconstructed) (blind : PositionBlind T none) (χ : T.Character) :
    PositionBlind T (some χ) := by
  intro n v x y hx hy
  let a : SeparatedWord C := ⟨_, ofFn_nodup x v hx⟩
  let b : SeparatedWord C := ⟨_, ofFn_nodup y v hy⟩
  have := congrFun (signature_eq D T law rec blind a b (by simp only [a, b, List.map_ofFn]; rfl)) χ
  simpa [signature, a, b, read_ofFn] using this

theorem denominator_tendsto (C : WilsonFamily g) :
    Tendsto (fun N => ((C.denominator N).val : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop

/-- A floor lattice coordinate approximates a point strictly inside the period. -/
theorem coordinate_tendsto (C : WilsonFamily g) (m : ℕ) (z : ℝ)
    (hlo : -((C.period m).val / (2:ℝ)) < z) (hhi : z < (C.period m).val / (2:ℝ)) :
    Tendsto (fun N => C.mesh N * (ZMod.valMinAbs
      (((⌊z * (C.denominator N).val⌋ : ℤ)) : ZMod (C.period m * C.denominator N).val) : ℝ))
      atTop (𝓝 z) := by
  have hD := denominator_tendsto C
  have floorLim : Tendsto (fun N => C.mesh N * (⌊z * (C.denominator N).val⌋ : ℝ)) atTop (𝓝 z) := by
    have inv : Tendsto (fun N => ((C.denominator N).val : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hD
    have lower : Tendsto (fun N => z - ((C.denominator N).val : ℝ)⁻¹) atTop (𝓝 z) := by
      simpa using tendsto_const_nhds.sub inv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds ?_ ?_
    · intro N
      have hpos : (0:ℝ) < (C.denominator N).val := by exact_mod_cast (C.denominator N).pos
      have := Int.lt_floor_add_one (z * (C.denominator N).val)
      simp only [WilsonFamily.mesh]
      have e : z - ((C.denominator N).val : ℝ)⁻¹ =
          ((C.denominator N).val : ℝ)⁻¹ * (z * (C.denominator N).val - 1) := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hpos.le)
    · intro N
      have hpos : (0:ℝ) < (C.denominator N).val := by exact_mod_cast (C.denominator N).pos
      simp only [WilsonFamily.mesh]
      rw [inv_mul_le_iff₀ hpos, mul_comm]
      exact Int.floor_le _
  refine floorLim.congr' ?_
  have margin : 0 < z + (C.period m).val / (2:ℝ) := by linarith
  filter_upwards [hD.eventually_gt_atTop (1 / (z + (C.period m).val / (2:ℝ))),
    hD.eventually_gt_atTop 0] with N hN hN0
  congr 1
  have hval : ZMod.valMinAbs
      (((⌊z * (C.denominator N).val⌋ : ℤ)) : ZMod (C.period m * C.denominator N).val) =
      ⌊z * (C.denominator N).val⌋ := by
    rw [ZMod.valMinAbs_spec]
    refine ⟨rfl, ?_, ?_⟩
    · have h1 := Int.lt_floor_add_one (z * (C.denominator N).val)
      have h2 : 1 < (z + (C.period m).val / 2) * (C.denominator N).val := by
        rwa [div_lt_iff₀ margin, mul_comm] at hN
      have : (-(((C.period m * C.denominator N).val : ℕ) : ℝ)) <
          ((⌊z * (C.denominator N).val⌋ : ℤ) : ℝ) * 2 := by
        push_cast [PNat.mul_coe]; nlinarith
      exact_mod_cast this
    · have h1 := Int.floor_le (z * (C.denominator N).val)
      have : ((⌊z * (C.denominator N).val⌋ : ℤ) : ℝ) * 2 ≤
          (((C.period m * C.denominator N).val : ℕ) : ℝ) := by
        push_cast [PNat.mul_coe]; nlinarith
      exact_mod_cast this
  rw [hval]


/-- The floor lattice node approximating a configuration. -/
def floorNode (C : WilsonFamily g) (N m : ℕ) {n : ℕ} (z : Points n) :
    Fin n → Site (C.period m * C.denominator N) :=
  fun i a => ((⌊z i a * (C.denominator N).val⌋ : ℤ) : ZMod (C.period m * C.denominator N).val)

theorem floorNode_tendsto (C : WilsonFamily g) (m : ℕ) {n : ℕ} (z : Points n)
    (hz : z ∈ periodPatch C m n) :
    Tendsto (fun N => nodePosition C N m (floorNode C N m z)) atTop (𝓝 z) := by
  have hz' : z = WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun a => z i a)) := rfl
  rw [hz']
  refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr fun i => ?_)
  refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr fun a => ?_)
  exact coordinate_tendsto C m (z i a) (hz.2 i a).1 (hz.2 i a).2


/-- **Hierarchy-level obstruction.** A reconstructed November hierarchy whose unselected
correlations of microscopic tokens ignore separated positions cannot satisfy both the
phase law and the trace test. -/
theorem hierarchy_obstruction (D : WilsonData B C) (T : Hierarchy C)
    (law : Law D T) (rec : T.Reconstructed) (trace : T.TraceTest)
    (blind : PositionBlind T none) : False :=
  traceTest_not_blind T trace rec.represents (phase_blind D T law rec blind T.selected)

/-- The normalized Wilson law has total mass at most one, with no integrability hypothesis. -/
theorem wilsonLaw_univ_le (l : ℕ+) (β : ℝ) (haar : Measure g.image) :
    wilsonLaw g l β haar Set.univ ≤ 1 := by
  unfold wilsonLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  set prior : Measure (Configuration g l) := Measure.pi fun _ => haar
  set d := fun U : Configuration g l => Real.exp (-β * wilsonEnergy U)
  by_cases hi : Integrable d prior
  · rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
      (Eventually.of_forall fun U => div_nonneg (Real.exp_pos _).le
        (integral_nonneg fun V => (Real.exp_pos _).le))]
    rw [integral_div]
    exact ENNReal.ofReal_le_one.mpr (div_self_le_one _)
  · have : ∫ V, d V ∂prior = 0 := integral_undef hi
    show ∫⁻ U, ENNReal.ofReal (d U / ∫ V, d V ∂prior) ∂prior ≤ 1
    simp only [this, div_zero, ENNReal.ofReal_zero, lintegral_zero, zero_le]

instance wilsonLaw_finite (l : ℕ+) (β : ℝ) (haar : Measure g.image) :
    IsFiniteMeasure (wilsonLaw g l β haar) :=
  ⟨lt_of_le_of_lt (wilsonLaw_univ_le l β haar) ENNReal.one_lt_top⟩

theorem norm_prod_sub_prod_le {n : ℕ} (a b : Fin n → ℂ) (K ε : ℝ) (hK : 1 ≤ K)
    (ha : ∀ i, ‖a i‖ ≤ K) (hb : ∀ i, ‖b i‖ ≤ K) (hab : ∀ i, ‖a i - b i‖ ≤ ε) :
    ‖∏ i, a i - ∏ i, b i‖ ≤ n * K ^ n * ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hε : 0 ≤ ε := le_trans (norm_nonneg _) (hab 0)
    have hA : ‖∏ i : Fin n, a i.succ‖ ≤ K ^ n := by
      rw [norm_prod]
      calc ∏ i : Fin n, ‖a i.succ‖ ≤ ∏ _i : Fin n, K :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => ha _)
        _ = K ^ n := by simp
    have ih' := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => ha _) (fun i => hb _)
      (fun i => hab _)
    have hKn : K ^ n ≤ K ^ (n + 1) := pow_le_pow_right₀ hK (Nat.le_succ n)
    have hK0 : 0 ≤ K := by linarith
    calc ‖a 0 * ∏ i : Fin n, a i.succ - b 0 * ∏ i : Fin n, b i.succ‖
        = ‖(a 0 - b 0) * ∏ i : Fin n, a i.succ +
            b 0 * (∏ i : Fin n, a i.succ - ∏ i : Fin n, b i.succ)‖ := by ring_nf
      _ ≤ ‖a 0 - b 0‖ * ‖∏ i : Fin n, a i.succ‖ +
            ‖b 0‖ * ‖∏ i : Fin n, a i.succ - ∏ i : Fin n, b i.succ‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ ε * K ^ n + K * (n * K ^ n * ε) := by
          gcongr
          · exact hab 0
          · exact hb 0
      _ ≤ ((n + 1 : ℕ) : ℝ) * K ^ (n + 1) * ε := by
          push_cast
          have : K * (n * K ^ n * ε) = n * K ^ (n+1) * ε := by ring
          rw [this]
          nlinarith [mul_le_mul_of_nonneg_right hKn hε]



theorem matrix_secondCountable (n : ℕ) :
    SecondCountableTopology (Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin (n+1) → Fin (n+1) → ℂ))

attribute [local instance] matrix_secondCountable

theorem unitary_secondCountable (n : ℕ) : SecondCountableTopology (UnitaryRepresentation n) :=
  TopologicalSpace.Subtype.secondCountableTopology _

attribute [local instance] unitary_secondCountable

theorem image_secondCountable (g : GaugeGroup) : SecondCountableTopology g.image :=
  TopologicalSpace.Subtype.secondCountableTopology _

attribute [local instance] image_secondCountable

/-- Insertions whose dependence on the link configuration washes out as the mesh is
refined, with a bound uniform in the mesh at each period and token. -/
structure ConfigurationWashout (C : WilsonFamily g) : Prop where
  bounded (p : ℕ) (v : C.Token) : ∃ K : ℝ, ∀ᶠ N in atTop, ∀ x U, ‖C.insertion N p v x U‖ ≤ K
  oscillation (p : ℕ) (v : C.Token) (ε : ℝ) : 0 < ε → ∀ᶠ N in atTop, ∀ x U V,
    ‖C.insertion N p v x U - C.insertion N p v x V‖ ≤ ε

theorem wilsonLaw_real_univ_le (l : ℕ+) (β : ℝ) (haar : Measure g.image) :
    (wilsonLaw g l β haar).real Set.univ ≤ 1 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using wilsonLaw_univ_le l β haar)

/-- With washed-out insertions the finite moments forget the sites, uniformly. -/
theorem moment_close (D : WilsonData B C) (W : ConfigurationWashout C) (m : ℕ) {n : ℕ}
    (v : Fin n → C.Token) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ x y : Fin n → Site (C.period m * C.denominator N),
      ‖C.finiteMoment N m v x - C.finiteMoment N m v y‖ ≤ ε := by
  choose Kf hKf using fun i => W.bounded m (v i)
  set K : ℝ := 1 + ∑ i, |Kf i|
  have hK1 : 1 ≤ K := by
    have : 0 ≤ ∑ i, |Kf i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  have hKi : ∀ i, Kf i ≤ K := fun i => by
    have h1 : |Kf i| ≤ ∑ j, |Kf j| :=
      Finset.single_le_sum (f := fun j => |Kf j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := le_abs_self (Kf i)
    linarith
  set ε' : ℝ := ε / (n * K ^ n + 1)
  have hden : 0 < (n : ℝ) * K ^ n + 1 := by positivity
  have hε' : 0 < ε' := div_pos hε hden
  have bound : ∀ᶠ N in atTop, ∀ i x U, ‖C.insertion N m (v i) x U‖ ≤ K := by
    simp only [Filter.eventually_all]
    intro i
    filter_upwards [hKf i] with N hN x U using (hN x U).trans (hKi i)
  have osc : ∀ᶠ N in atTop, ∀ i x U V,
      ‖C.insertion N m (v i) x U - C.insertion N m (v i) x V‖ ≤ ε' := by
    simp only [Filter.eventually_all]
    intro i
    exact W.oscillation m (v i) ε' hε'
  filter_upwards [bound, osc] with N hb ho x y
  have pointwise : ∀ U, ‖∏ i, C.insertion N m (v i) (x i) U -
      ∏ i, C.insertion N m (v i) (y i) U‖ ≤ n * K ^ n * ε' := by
    intro U
    refine norm_prod_sub_prod_le _ _ K ε' hK1 (fun i => hb i _ U) (fun i => hb i _ U) ?_
    intro i
    have hx := D.translate N m (v i) 0 (x i) U
    have hy := D.translate N m (v i) 0 (y i) U
    rw [zero_add] at hx hy
    rw [hx, hy]
    exact ho i 0 _ _
  have integ : ∀ z : Fin n → Site (C.period m * C.denominator N),
      Integrable (fun U => ∏ i, C.insertion N m (v i) (z i) U)
        (wilsonLaw g (C.period m * C.denominator N) (C.beta N m) C.haar) := by
    intro z
    refine Integrable.of_bound ?_ (K ^ n) (Eventually.of_forall fun U => ?_)
    · exact (continuous_finsetProd _ fun i _ =>
        D.regular.continuous N m (v i) (z i)).aestronglyMeasurable
    · rw [norm_prod]
      calc ∏ i, ‖C.insertion N m (v i) (z i) U‖ ≤ ∏ _i : Fin n, K :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hb i _ U)
        _ = K ^ n := by simp
  unfold WilsonFamily.finiteMoment
  rw [← integral_sub (integ x) (integ y)]
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall pointwise)).trans ?_
  have hmass := wilsonLaw_real_univ_le (C.period m * C.denominator N) (C.beta N m) C.haar
  have h0 : 0 ≤ (n : ℝ) * K ^ n * ε' := by positivity
  calc (n : ℝ) * K ^ n * ε' * _ ≤ n * K ^ n * ε' * 1 := mul_le_mul_of_nonneg_left hmass h0
    _ ≤ ε := by
      rw [mul_one]
      have : (n : ℝ) * K ^ n * ε' = ε * ((n * K ^ n) / (n * K ^ n + 1)) := by
        simp only [ε']; field_simp
      rw [this]
      have : (n : ℝ) * K ^ n / (n * K ^ n + 1) ≤ 1 := by
        rw [div_le_one hden]; linarith
      nlinarith

/-- Configuration-independent insertions are also independent of the site. -/
theorem insertion_site (D : WilsonData B C) (N : ℕ)
    (const : ∀ p v x U V, C.insertion N p v x U = C.insertion N p v x V) (p : ℕ)
    (v : C.Token) (x : Site (C.period p * C.denominator N))
    (U : Configuration g (C.period p * C.denominator N)) :
    C.insertion N p v x U = C.insertion N p v 0 U := by
  have h := D.translate N p v 0 x U
  rw [zero_add] at h
  rw [h, const]

theorem finiteMoment_blind (D : WilsonData B C) (N : ℕ)
    (const : ∀ p v x U V, C.insertion N p v x U = C.insertion N p v x V) (m : ℕ) {n : ℕ}
    (v : Fin n → C.Token) (x y : Fin n → Site (C.period m * C.denominator N)) :
    C.finiteMoment N m v x = C.finiteMoment N m v y := by
  unfold WilsonFamily.finiteMoment
  congr 1
  funext U
  simp only [insertion_site D N const m _ (x _) U, insertion_site D N const m _ (y _) U]

/-- Finite Wilson moments whose dependence on the lattice sites vanishes uniformly as the
mesh is refined, at each fixed period and word. -/
def MomentsForgetSites (C : WilsonFamily g) : Prop :=
  ∀ (m n : ℕ) (v : Fin n → C.Token) (ε : ℝ), 0 < ε → ∀ᶠ N in atTop,
    ∀ x y : Fin n → Site (C.period m * C.denominator N),
      ‖C.finiteMoment N m v x - C.finiteMoment N m v y‖ ≤ ε

theorem forget_of_constant (D : WilsonData B C)
    (const : ∀ᶠ N in atTop, ∀ p v x U V, C.insertion N p v x U = C.insertion N p v x V) :
    MomentsForgetSites C := by
  intro m n v ε hε
  filter_upwards [const] with N hN x y
  rw [finiteMoment_blind D N hN m v x y, sub_self, norm_zero]
  exact hε.le

theorem forget_of_washout (D : WilsonData B C) (W : ConfigurationWashout C) :
    MomentsForgetSites C :=
  fun m _ v ε hε => moment_close D W m v ε hε

theorem floor_moment_tendsto {F : PeriodPointTable C} (ret : FixedPointReturns C F) (m : ℕ)
    {n : ℕ} (v : Fin n → C.Token) (z : Points n) (hz : z ∈ periodPatch C m n) :
    Tendsto (fun N => C.finiteMoment N m v (floorNode C N m z)) atTop
      (𝓝 (periodValue F m v z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hev⟩ := ret.fixedPeriod m n v {z} isCompact_singleton
    (Set.singleton_subset_iff.mpr hz) ε hε
  filter_upwards [hev, (floorNode_tendsto C m z hz).eventually (Metric.ball_mem_nhds z hδ)]
    with N hN hnode
  exact hN z rfl _ hnode

theorem periodValue_blind (forget : MomentsForgetSites C)
    {F : PeriodPointTable C} (ret : FixedPointReturns C F) (m : ℕ) {n : ℕ}
    (v : Fin n → C.Token) (z z' : Points n) (hz : z ∈ periodPatch C m n)
    (hz' : z' ∈ periodPatch C m n) : periodValue F m v z = periodValue F m v z' := by
  have hs := floor_moment_tendsto ret m v z hz
  have ht := floor_moment_tendsto ret m v z' hz'
  have hdiff : Tendsto (fun N => C.finiteMoment N m v (floorNode C N m z') -
      C.finiteMoment N m v (floorNode C N m z)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [forget m n v (ε / 2) (half_pos hε)] with N hN
    rw [dist_zero_right]
    exact lt_of_le_of_lt (hN _ _) (half_lt_self hε)
  have := hs.add hdiff
  simp only [add_sub_cancel, add_zero] at this
  exact tendsto_nhds_unique this ht

theorem eventually_mem_periodPatch (C : WilsonFamily g) {vol : ℕ → ℕ} (hvol : StrictMono vol)
    {n : ℕ} (z : Points n) (hz : z ∈ separated n) :
    ∀ᶠ k in atTop, z ∈ periodPatch C (vol k) n := by
  have hP : Tendsto (fun k => ((C.period (vol k)).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (C.periodStrict.tendsto_atTop.comp hvol.tendsto_atTop)
  have all : ∀ᶠ k in atTop, ∀ i a, 2 * |z i a| < ((C.period (vol k)).val : ℝ) := by
    simp only [Filter.eventually_all]
    intro i a
    exact hP.eventually_gt_atTop _
  filter_upwards [all] with k hk
  refine ⟨hz, fun i a => ?_⟩
  have := abs_lt.mp (show |z i a| < ((C.period (vol k)).val : ℝ) / 2 by linarith [hk i a])
  exact ⟨this.1, this.2⟩

theorem pointwise_tendsto {D : WilsonData B C} {F : PeriodPointTable C} {vol : ℕ → ℕ}
    {T : Hierarchy C} (CL : ContinuumLimit D F vol T) {n : ℕ} (v : Fin n → C.Token)
    (z : Points n) (hz : z ∈ separated n) :
    Tendsto (fun k => periodValue F (vol k) v z) atTop
      (𝓝 (T.correlation none (fun i => T.project (v i)) z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [CL.pointwise n v {z} isCompact_singleton
    (Set.singleton_subset_iff.mpr hz) ε hε] with k hk
  exact hk z rfl

/-- **Lattice step.** If the finite moments forget the sites, every unselected continuum
correlation of microscopic tokens is independent of the separated sites. -/
theorem blind_of_forget {D : WilsonData B C} {F : PeriodPointTable C}
    (ret : FixedPointReturns C F) {vol : ℕ → ℕ} (hvol : StrictMono vol) {T : Hierarchy C}
    (CL : ContinuumLimit D F vol T) (forget : MomentsForgetSites C) :
    PositionBlind T none := by
  intro n v x y hx hy
  refine tendsto_nhds_unique (pointwise_tendsto CL v x hx)
    ((pointwise_tendsto CL v y hy).congr' ?_)
  filter_upwards [eventually_mem_periodPatch C hvol x hx,
    eventually_mem_periodPatch C hvol y hy] with k hkx hky
  exact periodValue_blind forget ret (vol k) v y x hky hkx

/-- A November construction whose finite moments forget the sites cannot realize the
public target. -/
theorem not_realizes_of_forget (run : Construction g) (B : Maxwell.Reference g)
    (forget : WilsonData B run.family → MomentsForgetSites run.family) :
    ¬ run.Realizes B := by
  rintro ⟨-, D, F, ret, lim⟩
  have CL := lim id strictMono_id
  exact hierarchy_obstruction D _ CL.phaseCorrelations CL.reconstruction CL.trace
    (blind_of_forget ret (strictMono_id.comp (run.refine id strictMono_id).increasing) CL
      (forget D))

/-- **Main obstruction.** No November construction whose microscopic insertions eventually
(in the mesh index) ignore the link configuration realizes the public target, whatever
Maxwell reference is chosen. -/
theorem not_realizes_of_configuration_constant (run : Construction g) (B : Maxwell.Reference g)
    (const : ∀ᶠ N in atTop, ∀ p v x U V,
      run.family.insertion N p v x U = run.family.insertion N p v x V) :
    ¬ run.Realizes B :=
  not_realizes_of_forget run B fun D => forget_of_constant D const

/-- **Washout obstruction.** No November construction whose insertions stay bounded at
each period and token and whose dependence on the link configuration vanishes uniformly
as the mesh is refined realizes the public target, whatever Maxwell reference is chosen. -/
theorem not_realizes_of_washout (run : Construction g) (B : Maxwell.Reference g)
    (W : ConfigurationWashout run.family) : ¬ run.Realizes B :=
  not_realizes_of_forget run B fun D => forget_of_washout D W

end NovemberBridge.ConstantInsertionObstruction

#print axioms NovemberBridge.ConstantInsertionObstruction.hierarchy_obstruction
#print axioms NovemberBridge.ConstantInsertionObstruction.not_realizes_of_configuration_constant
#print axioms NovemberBridge.ConstantInsertionObstruction.not_realizes_of_washout
#print axioms NovemberBridge.ConstantInsertionObstruction.traceTest_exists_strict_drop
#print axioms NovemberBridge.ConstantInsertionObstruction.continuum_trace_reflected_timePair_strict_drop
