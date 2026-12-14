import NovemberBridge.IRClaimSharpTarget
import NovemberBridge.IRClaimGeneral

/-! # The sharp influence norm bounds the Dobrushin matrix of every torus action

For a local density `g` of range `≤ r` and a torus side `N > 2r`:

* `sharpT g N e e' = Σ_x Σ_{(s, s') : τ_x s = e, τ_x s' = e'} mixOsc g s s'` is the total mixed
  oscillation of the terms of `effAction g N` that read both `e` and `e'`.
* `sharpMat g N e e' = tanh(sharpT g N e e' / 4)` (`e ≠ e'`), `0` on the diagonal.
* `heatBathTV_le_sharpMat`: `heatBathTV (effAction g N) e ω ω' ≤ sharpMat g N e e'` whenever
  `ω, ω'` agree off `e'` (sharp tilt bound `boltzmann_tv_le_tanh_quarter_osc` applied to the
  exact oscillation interval of `u ↦ H(ω[e↦u]) - H(ω'[e↦u])`, centred at its midpoint).
* `sharpMat_row_sum_le`: row sums `≤ influenceNorm g`, for every side `N` (subadditivity of
  `tanh` on `[0, ∞)` and uniqueness of the translate reading `e` through a given support link).
* `dobMat_ne_zero_of_sharpMat_ne_zero`: the sharp matrix has the same range as `dobMat`, so the
  potential/range argument of `IRClaimGeneral` applies verbatim.
* Comparison with the crude norm: `mixOsc_le_two_linkOsc`, `influenceNorm_le_half_dobrushinNorm`
  (`influenceNorm g ≤ dobrushinNorm g / 2`).
* Scaling: `influenceNorm_smulObs_le` (`t ∈ [0, 1]`).

scope: "exploratory_research". classification: formalization of the standard sharp Dobrushin
influence bound for a general finite-range SU(2) action.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.IRSharp

open MeasureTheory Filter
open MathIR.YM.CanonicalStrongCouplingMixing
open MathIR.YM.SU2WilsonPhysicalMixingAndGap (Link4D)
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.YM.SU2HaarWeylPushforward (su2Haar)
open NovemberBridge.TwoChainEndpoint
open NovemberBridge.IRClaimGeneral

/-! ## `tanh` on `[0, ∞)` -/

theorem tanh_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.tanh (x + y) ≤ Real.tanh x + Real.tanh y := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  have hcx : 0 < Real.cosh x := Real.cosh_pos x
  have hcy : 0 < Real.cosh y := Real.cosh_pos y
  have hsx : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.mpr hx
  have hsy : 0 ≤ Real.sinh y := Real.sinh_nonneg_iff.mpr hy
  have hnum_nn : 0 ≤ Real.sinh x * Real.cosh y + Real.cosh x * Real.sinh y := by positivity
  have hden_le : Real.cosh x * Real.cosh y ≤ Real.cosh (x + y) := by
    rw [Real.cosh_add]; nlinarith [mul_nonneg hsx hsy]
  calc Real.sinh (x + y) / Real.cosh (x + y)
      = (Real.sinh x * Real.cosh y + Real.cosh x * Real.sinh y) / Real.cosh (x + y) := by
          rw [Real.sinh_add]
    _ ≤ (Real.sinh x * Real.cosh y + Real.cosh x * Real.sinh y) / (Real.cosh x * Real.cosh y) :=
          div_le_div_of_nonneg_left hnum_nn (mul_pos hcx hcy) hden_le
    _ = Real.sinh x / Real.cosh x + Real.sinh y / Real.cosh y := by
          field_simp

theorem tanh_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.tanh (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.tanh (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have h1 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have h2 : 0 ≤ ∑ i ∈ s, f i :=
        Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      linarith [tanh_add_le h1 h2]

theorem tanh_mono {x y : ℝ} (h : x ≤ y) : Real.tanh x ≤ Real.tanh y :=
  tanh_strictMono.monotone h

theorem tanh_nonneg' {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := tanh_nonneg_of_nonneg hx

/-- `tanh(k x) ≤ k tanh x` for `x ≥ 0`. -/
theorem tanh_nsmul_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : Real.tanh (k * x) ≤ k * Real.tanh x := by
  induction k with
  | zero => simp
  | succ k ih =>
      push_cast
      rw [add_mul, one_mul, add_mul, one_mul]
      exact (tanh_add_le (by positivity) hx).trans (by linarith)

/-! ## Mixed oscillation -/

theorem exists_abs_mixDiff_le (h : LocalObs4D) (s s' : Link4D) :
    ∃ K : ℝ, ∀ ω u v a b, |mixDiff h s s' ω u v a b| ≤ K := by
  obtain ⟨K, -, hK⟩ := exists_abs_le h
  refine ⟨4 * K, fun ω u v a b => ?_⟩
  unfold mixDiff
  have h1 := abs_le.mp (hK (Function.update (Function.update ω s' a) s u))
  have h2 := abs_le.mp (hK (Function.update (Function.update ω s' b) s u))
  have h3 := abs_le.mp (hK (Function.update (Function.update ω s' a) s v))
  have h4 := abs_le.mp (hK (Function.update (Function.update ω s' b) s v))
  rw [abs_le]; constructor <;> linarith

theorem abs_mixDiff_le_mixOsc (h : LocalObs4D) (s s' : Link4D) (ω : Link4D → SU2Mat)
    (u v a b : SU2Mat) : |mixDiff h s s' ω u v a b| ≤ mixOsc h s s' := by
  obtain ⟨K, hK⟩ := exists_abs_mixDiff_le h s s'
  unfold mixOsc
  refine le_ciSup_of_le ?_ ω (le_ciSup_of_le ?_ u (le_ciSup_of_le ?_ v
    (le_ciSup_of_le ?_ a (le_ciSup_of_le ?_ b le_rfl))))
  · refine ⟨K, ?_⟩; rintro _ ⟨ω', rfl⟩
    exact ciSup_le fun u' => ciSup_le fun v' => ciSup_le fun a' => ciSup_le fun b' => hK _ _ _ _ _
  · refine ⟨K, ?_⟩; rintro _ ⟨u', rfl⟩
    exact ciSup_le fun v' => ciSup_le fun a' => ciSup_le fun b' => hK _ _ _ _ _
  · refine ⟨K, ?_⟩; rintro _ ⟨v', rfl⟩
    exact ciSup_le fun a' => ciSup_le fun b' => hK _ _ _ _ _
  · refine ⟨K, ?_⟩; rintro _ ⟨a', rfl⟩
    exact ciSup_le fun b' => hK _ _ _ _ _
  · refine ⟨K, ?_⟩; rintro _ ⟨b', rfl⟩
    exact hK _ _ _ _ _

theorem mixOsc_le_of {h : LocalObs4D} {s s' : Link4D} {B : ℝ}
    (hB : ∀ ω u v a b, |mixDiff h s s' ω u v a b| ≤ B) : mixOsc h s s' ≤ B := by
  unfold mixOsc
  exact ciSup_le fun ω => ciSup_le fun u => ciSup_le fun v => ciSup_le fun a => ciSup_le fun b =>
    hB ω u v a b

theorem mixOsc_nonneg (h : LocalObs4D) (s s' : Link4D) : 0 ≤ mixOsc h s s' :=
  (abs_nonneg _).trans (abs_mixDiff_le_mixOsc h s s' (fun _ => 1) 1 1 1 1)

/-- The mixed oscillation is at most twice the single-link oscillation in the second link. -/
theorem mixOsc_le_two_linkOsc (h : LocalObs4D) (s s' : Link4D) :
    mixOsc h s s' ≤ 2 * linkOsc h s' := by
  classical
  refine mixOsc_le_of fun ω u v a b => ?_
  have key : ∀ w : SU2Mat,
      |h.toFun (Function.update (Function.update ω s' a) s w) -
        h.toFun (Function.update (Function.update ω s' b) s w)| ≤ linkOsc h s' := by
    intro w
    have := abs_sub_le_sum_linkOsc h {s'} (Function.update (Function.update ω s' a) s w)
      (Function.update (Function.update ω s' b) s w) (fun e _ he => by
        have hne : e ≠ s' := by simpa using he
        by_cases hes : e = s
        · subst hes; simp
        · rw [Function.update_of_ne hes, Function.update_of_ne hes, Function.update_of_ne hne,
            Function.update_of_ne hne])
    simpa using this
  unfold mixDiff
  have k1 := abs_le.mp (key u)
  have k2 := abs_le.mp (key v)
  rw [abs_le]; constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

theorem mixOsc_smulObs_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h : LocalObs4D) (s s' : Link4D) :
    mixOsc (smulObs t h) s s' ≤ mixOsc h s s' := by
  refine mixOsc_le_of fun ω u v a b => ?_
  have hm := abs_mixDiff_le_mixOsc h s s' ω u v a b
  have he : mixDiff (smulObs t h) s s' ω u v a b = t * mixDiff h s s' ω u v a b := by
    simp only [mixDiff, smulObs]; ring
  rw [he, abs_mul, abs_of_nonneg ht0]
  nlinarith [abs_nonneg (mixDiff h s s' ω u v a b)]

/-! ## The influence norm -/

theorem influenceRow_nonneg (h : LocalObs4D) (μ : Fin 4) : 0 ≤ influenceRow h μ :=
  Finset.sum_nonneg fun p _ => tanh_nonneg' (by linarith [mixOsc_nonneg h p.1 p.2])

theorem influenceRow_le_influenceNorm (h : LocalObs4D) (μ : Fin 4) :
    influenceRow h μ ≤ influenceNorm h :=
  le_ciSup (Set.finite_range _).bddAbove μ

theorem influenceNorm_nonneg (h : LocalObs4D) : 0 ≤ influenceNorm h :=
  (influenceRow_nonneg h 0).trans (influenceRow_le_influenceNorm h 0)

theorem influenceNorm_le_of {h : LocalObs4D} {B : ℝ} (hB : ∀ μ, influenceRow h μ ≤ B) :
    influenceNorm h ≤ B :=
  ciSup_le hB

theorem influenceNorm_smulObs_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h : LocalObs4D) :
    influenceNorm (smulObs t h) ≤ influenceNorm h := by
  refine influenceNorm_le_of fun μ => le_trans ?_ (influenceRow_le_influenceNorm h μ)
  exact Finset.sum_le_sum fun p _ => tanh_mono (by
    have := mixOsc_smulObs_le ht0 ht1 h p.1 p.2; linarith)

/-- **Comparison with the crude norm**: `influenceNorm h ≤ dobrushinNorm h / 2`. -/
theorem influenceNorm_le_half_dobrushinNorm (h : LocalObs4D) :
    influenceNorm h ≤ dobrushinNorm h / 2 := by
  classical
  refine influenceNorm_le_of fun μ => ?_
  have hstep : ∀ p ∈ pairsDir h μ, Real.tanh (mixOsc h p.1 p.2 / 4) ≤ linkOsc h p.2 / 2 :=
    fun p _ => (tanh_le_self_of_nonneg (by linarith [mixOsc_nonneg h p.1 p.2])).trans
      (by linarith [mixOsc_le_two_linkOsc h p.1 p.2])
  calc influenceRow h μ ≤ ∑ p ∈ pairsDir h μ, linkOsc h p.2 / 2 := Finset.sum_le_sum hstep
    _ ≤ ∑ p ∈ h.supp ×ˢ h.supp, linkOsc h p.2 / 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun p _ _ => by linarith [linkOsc_nonneg h p.2])
    _ = dobrushinNorm h / 2 := by
        rw [Finset.sum_product]
        show ∑ _x ∈ h.supp, ∑ y ∈ h.supp, linkOsc h y / 2 = _
        rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]
        unfold dobrushinNorm; ring

/-! ## Torus geometry -/

theorem intToFin_inj_of_abs_le {N r : ℕ} [NeZero N] (hN : 2 * r < N) {z z' : ℤ}
    (hz : |z| ≤ r) (hz' : |z'| ≤ r) (h : intToFin N z = intToFin N z') : z = z' := by
  have hN0 : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
  have hv := congrArg Fin.val h
  simp only [intToFin] at hv
  have e1 : z % (N : ℤ) = z' % (N : ℤ) := by
    have a1 := Int.emod_nonneg z hN0.ne'
    have a2 := Int.emod_nonneg z' hN0.ne'
    omega
  have d1 := Int.emod_def z N
  have d2 := Int.emod_def z' N
  have hzz := abs_le.mp hz
  have hzz' := abs_le.mp hz'
  have hN' : (2 * r : ℤ) < N := by exact_mod_cast hN
  set k := z / (N : ℤ) - z' / (N : ℤ) with hk
  have hdiff : z - z' = (N : ℤ) * k := by rw [hk, mul_sub]; linarith
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · have : (N : ℤ) * k ≤ -(N : ℤ) := by nlinarith
    linarith
  · rw [hk0, mul_zero] at hdiff; linarith
  · have : (N : ℤ) ≤ (N : ℤ) * k := by nlinarith
    linarith

/-- For `N > 2r`, a term of a range-`r` density reads distinct torus links through distinct
support links. -/
theorem tlink_injOn {g : LocalObs4D} {r N : ℕ} [NeZero N] (hg : SuppInBox g r) (hN : 2 * r < N)
    (x : TorusSite N) {s s' : Link4D} (hs : s ∈ g.supp) (hs' : s' ∈ g.supp)
    (h : tlink N x s = tlink N x s') : s = s' := by
  have h1 := congrArg TorusLink.site h
  have h2 := congrArg TorusLink.dir h
  simp only [tlink] at h1 h2
  refine Link4D.ext (funext fun μ => ?_) h2
  have := congrFun h1 μ
  exact intToFin_inj_of_abs_le hN (hg s hs μ) (hg s' hs' μ) (add_left_cancel this)

/-- The base site of a term is determined by the torus link it reads through a given support
link. -/
theorem tlink_site_inj {N : ℕ} [NeZero N] {x y : TorusSite N} {s : Link4D}
    (h : tlink N x s = tlink N y s) : x = y := by
  have h1 := congrArg TorusLink.site h
  simp only [tlink] at h1
  funext μ
  exact add_right_cancel (congrFun h1 μ)

/-! ## The sharp Dobrushin matrix -/

/-- Total mixed oscillation of the terms of `effAction g N` reading both `e` and `e'`. -/
def sharpT (g : LocalObs4D) (N : ℕ) [NeZero N] (e e' : TorusLink N) : ℝ :=
  ∑ x : TorusSite N, ∑ p ∈ g.supp ×ˢ g.supp,
    if tlink N x p.1 = e ∧ tlink N x p.2 = e' then mixOsc g p.1 p.2 else 0

/-- Sharp Dobrushin matrix of `effAction g N`. -/
def sharpMat (g : LocalObs4D) (N : ℕ) [NeZero N] : Matrix (TorusLink N) (TorusLink N) ℝ :=
  fun e e' => if e = e' then 0 else Real.tanh (sharpT g N e e' / 4)

theorem sharpT_nonneg (g : LocalObs4D) (N : ℕ) [NeZero N] (e e' : TorusLink N) :
    0 ≤ sharpT g N e e' :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun p _ => by
    split_ifs
    · exact mixOsc_nonneg g p.1 p.2
    · exact le_rfl

theorem sharpMat_nonneg (g : LocalObs4D) (N : ℕ) [NeZero N] (e e' : TorusLink N) :
    0 ≤ sharpMat g N e e' := by
  unfold sharpMat
  split_ifs
  · exact le_rfl
  · exact tanh_nonneg' (by linarith [sharpT_nonneg g N e e'])

theorem sharpMat_diag (g : LocalObs4D) (N : ℕ) [NeZero N] (e : TorusLink N) :
    sharpMat g N e e = 0 := by
  simp [sharpMat]

/-- The sharp matrix vanishes where `dobMat` does, so the range argument transfers. -/
theorem dobMat_ne_zero_of_sharpMat_ne_zero (g : LocalObs4D) (N : ℕ) [NeZero N]
    {e e' : TorusLink N} (hC : sharpMat g N e e' ≠ 0) : dobMat g N e e' ≠ 0 := by
  classical
  unfold sharpMat at hC
  split_ifs at hC with heq
  · exact absurd rfl hC
  have hT : sharpT g N e e' ≠ 0 := by
    intro h0; apply hC; rw [h0]; simp
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
  obtain ⟨p, hp, hpx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  split_ifs at hpx with hc
  · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hm : 0 < mixOsc g p.1 p.2 := lt_of_le_of_ne (mixOsc_nonneg g p.1 p.2) (Ne.symm hpx)
    have hl : 0 < linkOsc g p.2 := by linarith [mixOsc_le_two_linkOsc g p.1 p.2]
    have hxA : x ∈ Finset.univ.filter (fun x => e ∈ tsupp g N x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨p.1, hp1, hc.1⟩⟩
    have hosc : 0 < oscAt g N x e' :=
      lt_of_lt_of_le hl (Finset.single_le_sum (f := linkOsc g)
        (fun s _ => linkOsc_nonneg g s) (Finset.mem_filter.mpr ⟨hp2, hc.2⟩))
    have hsum : 0 < ∑ x ∈ Finset.univ.filter (fun x => e ∈ tsupp g N x), oscAt g N x e' :=
      lt_of_lt_of_le hosc (Finset.single_le_sum (f := fun x => oscAt g N x e')
        (fun y _ => oscAt_nonneg g N y e') hxA)
    unfold dobMat
    rw [if_neg heq]
    positivity
  · exact absurd rfl hpx

/-! ## Single-link influence bound -/

/-- Inside one term, the mixed difference in the torus links `e ≠ e'` is the mixed difference of
the density in the support links `s, s'` reading them. -/
theorem term_mixed_eq {g : LocalObs4D} {r N : ℕ} [NeZero N] (hg : SuppInBox g r)
    (hN : 2 * r < N) (x : TorusSite N) {e e' : TorusLink N} {s s' : Link4D}
    (hs : s ∈ g.supp) (hs' : s' ∈ g.supp) (hse : tlink N x s = e) (hse' : tlink N x s' = e')
    (ω : TorusLink N → SU2Mat) (w a : SU2Mat) :
    term g N x (Function.update (Function.update ω e' a) e w) =
      g.toFun (Function.update (Function.update (torusLift N x ω) s' a) s w) := by
  unfold term
  refine g.depends_only _ _ fun t ht => ?_
  simp only [torusLift_eq]
  by_cases hts : t = s
  · subst hts; rw [hse]; simp
  · have hte : tlink N x t ≠ e := fun h => hts (tlink_injOn hg hN x ht hs (h.trans hse.symm))
    rw [Function.update_of_ne hte, Function.update_of_ne hts]
    by_cases hts' : t = s'
    · subst hts'; rw [hse']; simp
    · have hte' : tlink N x t ≠ e' :=
        fun h => hts' (tlink_injOn hg hN x ht hs' (h.trans hse'.symm))
      rw [Function.update_of_ne hte', Function.update_of_ne hts']

/-- One term's contribution to the mixed difference is bounded by its share of `sharpT`. -/
theorem abs_term_mixed_le {g : LocalObs4D} {r N : ℕ} [NeZero N] (hg : SuppInBox g r)
    (hN : 2 * r < N) (x : TorusSite N) {e e' : TorusLink N}
    (ω : TorusLink N → SU2Mat) (u v a b : SU2Mat) :
    |term g N x (Function.update (Function.update ω e' a) e u) -
        term g N x (Function.update (Function.update ω e' b) e u) -
        term g N x (Function.update (Function.update ω e' a) e v) +
        term g N x (Function.update (Function.update ω e' b) e v)| ≤
      ∑ p ∈ g.supp ×ˢ g.supp,
        if tlink N x p.1 = e ∧ tlink N x p.2 = e' then mixOsc g p.1 p.2 else 0 := by
  classical
  have hnn : 0 ≤ ∑ p ∈ g.supp ×ˢ g.supp,
      (if tlink N x p.1 = e ∧ tlink N x p.2 = e' then mixOsc g p.1 p.2 else 0) :=
    Finset.sum_nonneg fun p _ => by
      split_ifs
      · exact mixOsc_nonneg g p.1 p.2
      · exact le_rfl
  by_cases h' : ∃ s' ∈ g.supp, tlink N x s' = e'
  · obtain ⟨s', hs', hse'⟩ := h'
    by_cases h : ∃ s ∈ g.supp, tlink N x s = e
    · obtain ⟨s, hs, hse⟩ := h
      rw [term_mixed_eq hg hN x hs hs' hse hse', term_mixed_eq hg hN x hs hs' hse hse',
        term_mixed_eq hg hN x hs hs' hse hse', term_mixed_eq hg hN x hs hs' hse hse']
      have hm := abs_mixDiff_le_mixOsc g s s' (torusLift N x ω) u v a b
      unfold mixDiff at hm
      refine hm.trans ?_
      have := Finset.single_le_sum (f := fun p : Link4D × Link4D =>
          if tlink N x p.1 = e ∧ tlink N x p.2 = e' then mixOsc g p.1 p.2 else 0)
        (fun p _ => by
          split_ifs
          · exact mixOsc_nonneg g p.1 p.2
          · exact le_rfl)
        (Finset.mem_product.mpr ⟨hs, hs'⟩ : (s, s') ∈ g.supp ×ˢ g.supp)
      simpa [hse, hse'] using this
    · push Not at h
      have hfree : ∀ (w : SU2Mat) (X : TorusLink N → SU2Mat),
          term g N x (Function.update X e w) = term g N x X :=
        fun w X => term_update_of_not_mem g N x h X w
      rw [hfree, hfree, hfree, hfree]
      simpa using hnn
  · push Not at h'
    have hfree : ∀ (w c : SU2Mat),
        term g N x (Function.update (Function.update ω e' c) e w) =
          term g N x (Function.update ω e w) := by
      intro w c
      unfold term
      refine g.depends_only _ _ fun t ht => ?_
      simp only [torusLift_eq]
      by_cases hte : tlink N x t = e
      · rw [hte]; simp
      · rw [Function.update_of_ne hte, Function.update_of_ne hte,
          Function.update_of_ne (h' t ht)]
    rw [hfree, hfree, hfree, hfree]
    simpa using hnn

/-- **Sharp single-link influence bound** for a general local action on a torus of side
`N > 2r`. -/
theorem heatBathTV_le_sharpMat {g : LocalObs4D} {r N : ℕ} [NeZero N] (hg : SuppInBox g r)
    (hN : 2 * r < N) (e e' : TorusLink N) (ω ω' : TorusLink N → SU2Mat)
    (hagree : ∀ z, z ≠ e' → ω z = ω' z) :
    heatBathTV (effAction g N) e ω ω' ≤ sharpMat g N e e' := by
  classical
  have hH := continuous_effAction g N
  obtain ⟨m, M, hHM⟩ := continuous_exists_bounds hH
  have hUc : Continuous (fun u => effAction g N (Function.update ω e u)) :=
    hH.comp (continuous_update_right ω e)
  have hVc : Continuous (fun u => effAction g N (Function.update ω' e u)) :=
    hH.comp (continuous_update_right ω' e)
  by_cases heq : e = e'
  · subst heq
    have hupd : ∀ u : SU2Mat, Function.update ω e u = Function.update ω' e u := by
      intro u; funext z
      by_cases hz : z = e
      · subst hz; simp
      · rw [Function.update_of_ne hz, Function.update_of_ne hz, hagree z hz]
    have hosc : ∀ u : SU2Mat,
        (0 : ℝ) - 0 / 2 ≤ effAction g N (Function.update ω e u) -
            effAction g N (Function.update ω' e u) ∧
        effAction g N (Function.update ω e u) -
            effAction g N (Function.update ω' e u) ≤ (0 : ℝ) + 0 / 2 := by
      intro u; rw [hupd u, sub_self]; norm_num
    have htv := boltzmann_tv_le_tanh_quarter_osc su2Haar (Δ := 0) le_rfl
      hUc.aestronglyMeasurable (fun u => (hHM _).1) (fun u => (hHM _).2)
      hVc.aestronglyMeasurable (fun u => (hHM _).1) (fun u => (hHM _).2) hosc
    simpa [heatBathTV, sharpMat] using htv
  set T := sharpT g N e e'
  have hT0 : 0 ≤ T := sharpT_nonneg g N e e'
  set D : SU2Mat → ℝ := fun u =>
    effAction g N (Function.update ω e u) - effAction g N (Function.update ω' e u)
  have hDc : Continuous D := hUc.sub hVc
  -- `ω = ω[e' ↦ a]`, `ω' = ω[e' ↦ b]`.
  set a := ω e'
  set b := ω' e'
  have hωa : ω = Function.update ω e' a := (Function.update_eq_self e' ω).symm
  have hωb : ω' = Function.update ω e' b := by
    funext z
    by_cases hz : z = e'
    · subst hz; simp [b]
    · rw [Function.update_of_ne hz, hagree z hz]
  have hDD : ∀ u v, |D u - D v| ≤ T := by
    intro u v
    have hexp : D u - D v = ∑ x : TorusSite N,
        (term g N x (Function.update (Function.update ω e' a) e u) -
          term g N x (Function.update (Function.update ω e' b) e u) -
          term g N x (Function.update (Function.update ω e' a) e v) +
          term g N x (Function.update (Function.update ω e' b) e v)) := by
      simp only [D]
      rw [← hωa, ← hωb]
      simp only [effAction_eq_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [hexp]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum fun x _ => abs_term_mixed_le hg hN x ω u v a b
  obtain ⟨u₀, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hDc.continuousOn
  have hosc : ∀ u : SU2Mat,
      (D u₀ + T / 2) - T / 2 ≤ effAction g N (Function.update ω e u) -
          effAction g N (Function.update ω' e u) ∧
      effAction g N (Function.update ω e u) -
          effAction g N (Function.update ω' e u) ≤ (D u₀ + T / 2) + T / 2 := by
    intro u
    have h1 : D u₀ ≤ D u := hmin (Set.mem_univ u)
    have h2 := (abs_le.mp (hDD u u₀)).2
    change (D u₀ + T / 2) - T / 2 ≤ D u ∧ D u ≤ (D u₀ + T / 2) + T / 2
    constructor <;> linarith
  have htv := boltzmann_tv_le_tanh_quarter_osc su2Haar hT0
    hUc.aestronglyMeasurable (fun u => (hHM _).1) (fun u => (hHM _).2)
    hVc.aestronglyMeasurable (fun u => (hHM _).1) (fun u => (hHM _).2) hosc
  have hS : sharpMat g N e e' = Real.tanh (T / 4) := by simp [sharpMat, heq, T]
  rw [hS]
  exact htv

/-! ## Row sums -/

/-- **Sharp row sums**: every row sum of `sharpMat g N` is at most `influenceNorm g`, for every
torus side `N`. -/
theorem sharpMat_row_sum_le (g : LocalObs4D) (N : ℕ) [NeZero N] (e : TorusLink N) :
    ∑ e', sharpMat g N e e' ≤ influenceNorm g := by
  classical
  set F : Link4D × Link4D → ℝ := fun p => Real.tanh (mixOsc g p.1 p.2 / 4)
  have hF0 : ∀ p, 0 ≤ F p := fun p => tanh_nonneg' (by linarith [mixOsc_nonneg g p.1 p.2])
  set I : TorusSite N → Link4D × Link4D → TorusLink N → ℝ := fun x p e' =>
    if tlink N x p.1 = e ∧ tlink N x p.2 = e' then F p else 0
  -- Step 1: subadditivity of `tanh`.
  have h1 : ∀ e', sharpMat g N e e' ≤
      if e = e' then 0 else ∑ x : TorusSite N, ∑ p ∈ g.supp ×ˢ g.supp, I x p e' := by
    intro e'
    unfold sharpMat
    split_ifs with he
    · exact le_rfl
    · unfold sharpT
      rw [Finset.sum_div]
      refine (tanh_sum_le _ _ fun x _ => ?_).trans (Finset.sum_le_sum fun x _ => ?_)
      · rw [Finset.sum_div]
        exact Finset.sum_nonneg fun p _ => by
          split_ifs
          · linarith [mixOsc_nonneg g p.1 p.2]
          · norm_num
      · rw [Finset.sum_div]
        refine (tanh_sum_le _ _ fun p _ => ?_).trans (Finset.sum_le_sum fun p _ => ?_)
        · split_ifs
          · linarith [mixOsc_nonneg g p.1 p.2]
          · norm_num
        · simp only [I]
          split_ifs <;> simp [F]
  -- Step 2: the sum over `e'` keeps at most the term `e' = τ_x p.2 ≠ e`.
  have h2 : ∀ x p, (∑ e' : TorusLink N, if e = e' then 0 else I x p e') ≤
      if tlink N x p.1 = e ∧ tlink N x p.2 ≠ e then F p else 0 := by
    intro x p
    rw [Finset.sum_eq_single (tlink N x p.2)]
    · simp only [I]
      by_cases hc : tlink N x p.1 = e
      · by_cases hc2 : tlink N x p.2 = e
        · simp [hc, hc2]
        · simp [hc, hc2, Ne.symm hc2]
      · simp [hc]
    · intro e' _ hne
      simp only [I]
      split_ifs with h3 h4
      · rfl
      · exact absurd h4.2.symm hne
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Step 3: at most one translate reads `e` through a given support link.
  have h3 : ∀ p, (∑ x : TorusSite N,
      if tlink N x p.1 = e ∧ tlink N x p.2 ≠ e then F p else 0) ≤
      if p.1.dir = e.dir ∧ p.1 ≠ p.2 then F p else 0 := by
    intro p
    by_cases hx : ∃ x₀, tlink N x₀ p.1 = e ∧ tlink N x₀ p.2 ≠ e
    · obtain ⟨x₀, hx₀⟩ := hx
      rw [Finset.sum_eq_single x₀]
      · have hdir : p.1.dir = e.dir := by rw [← hx₀.1]; rfl
        have hne : p.1 ≠ p.2 := fun h => hx₀.2 (by rw [← h]; exact hx₀.1)
        simp [hx₀, hdir, hne]
      · intro x _ hxne
        rw [if_neg]
        rintro ⟨hxe, -⟩
        exact hxne (tlink_site_inj (hxe.trans hx₀.1.symm))
      · intro h; exact absurd (Finset.mem_univ _) h
    · push Not at hx
      rw [Finset.sum_eq_zero fun x _ => if_neg (fun h => h.2 (hx x h.1))]
      split_ifs
      · exact hF0 p
      · exact le_rfl
  calc ∑ e', sharpMat g N e e'
      ≤ ∑ e', (if e = e' then 0 else ∑ x : TorusSite N, ∑ p ∈ g.supp ×ˢ g.supp, I x p e') :=
        Finset.sum_le_sum fun e' _ => h1 e'
    _ = ∑ x : TorusSite N, ∑ p ∈ g.supp ×ˢ g.supp,
          ∑ e' : TorusLink N, (if e = e' then 0 else I x p e') := by
        have hc : ∀ e' : TorusLink N,
            (if e = e' then 0 else ∑ x : TorusSite N, ∑ p ∈ g.supp ×ˢ g.supp, I x p e') =
              ∑ x : TorusSite N, ∑ p ∈ g.supp ×ˢ g.supp, (if e = e' then 0 else I x p e') := by
          intro e'; split_ifs <;> simp
        rw [Finset.sum_congr rfl fun e' _ => hc e', Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ∑ x : TorusSite N, ∑ p ∈ g.supp ×ˢ g.supp,
          (if tlink N x p.1 = e ∧ tlink N x p.2 ≠ e then F p else 0) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun p _ => h2 x p
    _ = ∑ p ∈ g.supp ×ˢ g.supp, ∑ x : TorusSite N,
          (if tlink N x p.1 = e ∧ tlink N x p.2 ≠ e then F p else 0) := Finset.sum_comm
    _ ≤ ∑ p ∈ g.supp ×ˢ g.supp, (if p.1.dir = e.dir ∧ p.1 ≠ p.2 then F p else 0) :=
        Finset.sum_le_sum fun p _ => h3 p
    _ = influenceRow g e.dir := by
        unfold influenceRow pairsDir
        rw [Finset.sum_filter]
    _ ≤ influenceNorm g := influenceRow_le_influenceNorm g e.dir

end NovemberBridge.IRSharp

end

#print axioms NovemberBridge.IRSharp.influenceNorm_le_half_dobrushinNorm
#print axioms NovemberBridge.IRSharp.heatBathTV_le_sharpMat
#print axioms NovemberBridge.IRSharp.sharpMat_row_sum_le
#print axioms NovemberBridge.IRSharp.dobMat_ne_zero_of_sharpMat_ne_zero
