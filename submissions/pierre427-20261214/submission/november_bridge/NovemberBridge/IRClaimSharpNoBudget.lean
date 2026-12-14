import NovemberBridge.IRClaimSharpNoBudgetTarget
import NovemberBridge.IRClaimSharpCore

/-! # The sharp IR claim without the single-link oscillation budget

`IRSharp.irClaimSharp_eventually` needs `Σ_{s ∈ supp h} linkOsc h s ≤ L`, because the
interpolation `t ↦ t·h` has derivative the finite-size difference of the mean of `h` itself.
Here the interpolation starts at the **additive part** of `h` instead of at `0`.

## Decomposition

With the reference configuration `1` (all links the identity),

  `addFun h ω = h(1) + Σ_{e ∈ supp h} (h(1[e ↦ ω e]) - h(1))`,   `intPart h = h - addFun h`.

* `addFun h` is a sum of single-link functions, so every mixed difference of it vanishes
  (`addFun_mix`). Hence the path `interp h t = addFun h + t·intPart h` has
  `mixDiff (interp h t) = t · mixDiff h` (`mixDiff_interp`), and
  `influenceNorm (interp h t) ≤ influenceNorm h` for `t ∈ [0, 1]`; at `t = 0` it is `0`.
* At `t = 0` the deficit is `≤ 0` (`effDeficit_interp_zero_nonpos`; the zero-influence case of
  `effDeficit_le_explicit_sharp`, for `n ≥ 6r+4`).
* The derivative of the deficit along the path is the finite-size difference of the centre
  mean of `intPart h` (`hasDerivAt_log_fvGibbsZ_affine`), which `abs_center_mean_sub_le_sharp`
  bounds by `(Σ linkOsc (intPart h)) · ρ^d / (1 - ρ)`.
* **Oscillation of the interaction part from the influence norm.**
  `linkOsc (intPart h) e ≤ Σ_{e' ∈ supp h, e' ≠ e} mixOsc h e e'` (`linkOsc_intPart_le`: walk from
  the reference configuration to `ω` one support link at a time; each step costs one mixed
  difference). Since `y ≤ tanh y · (1 + y)` (`le_tanh_mul_one_add`, from
  `e^{2y} ≥ 1 + 2y`), a row with `Σ tanh(mixOsc / 4) ≤ ρ < 1` has `Σ mixOsc ≤ 4ρ/(1-ρ)`
  (`sum_le_of_sum_tanh_le`). Summing the four directions:
  `Σ_{e ∈ supp h} linkOsc (intPart h) e ≤ 16 ρ / (1 - ρ)` (`sum_linkOsc_intPart_le`).

  (The audit note proposed `16·artanh ρ` via convexity of `artanh`. That constant is also correct
  and slightly smaller; `16ρ/(1-ρ)` is used here because it needs no `artanh`.)

## Results

* `effDeficit_le_explicit_noBudget`: for `0 ≤ ρ < 1`, `n ≥ 6r + 4`, `SuppInBox h r`,
  `influenceNorm h ≤ ρ`:
  `effDeficit h n ≤ 16 n^4 · (16ρ/(1-ρ)) · ρ^d / (1-ρ)`, `d = (⌊n/2⌋ - r - 1)/(2r+1)`.
* `irClaimSharpNoBudget_eventually`: `∀ r, ∀ ρ < 1, ∀ δ < 1/200, ∃ n₀, ∀ n ≥ n₀,
  IRClaimSharpNoBudget r ρ δ n`.
* `irClaimSharp_of_noBudget`, `uvClaimSharpNoBudget_of_uvClaimSharp`: the budgeted statements
  follow / imply the unbudgeted ones.
* `coreSeed_of_uvClaimSharpNoBudget`, `uniformGap_of_uvClaimSharpNoBudget`: for `ρ < 1` and
  `17 ε < 1/200` there is `n₀` such that `UVClaimSharpNoBudget` at any `n ≥ n₀` gives `CoreSeed`
  and the cutoff-uniform gap. The open leg is exactly: reach `influenceNorm < 1` (with the
  representation clauses), with no oscillation budget.

scope: "exploratory_research". classification: formalization of known high-temperature
(Dobrushin) mathematics; removes a proof artifact.
what_it_does_not_establish:
- Nothing for `influenceNorm ≥ 1`.
- Does NOT prove `UVClaimSharpNoBudget`.
- `n₀` is not explicit beyond the bound in `effDeficit_le_explicit_noBudget`; the small-`n`
  exclusion is needed by the statement (see `SmallTorusExclusions`).
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.IRSharp.NoBudget

open MeasureTheory Filter
open MathIR.YM.CanonicalStrongCouplingMixing
open MathIR.YM.SU2WilsonPhysicalMixingAndGap (Link4D)
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.YM.SU2HaarWeylPushforward (su2Haar)
open NovemberBridge.TwoChainEndpoint
open NovemberBridge.IRClaimGeneral
open NovemberBridge.IRSharp

/-! ## Local densities from continuous functions -/

/-- Every local density is continuous on the full configuration space. -/
theorem continuous_toFun (f : LocalObs4D) : Continuous f.toFun := by
  have : f.toFun = fun ω => f.toFun (extendBox f.supp (fun _ => 1) (fun e => ω e)) :=
    funext (obs_eq_restrict f)
  rw [this]
  exact (f.continuous_restrict _).comp (continuous_pi fun e => continuous_apply _)

/-- A local density from a continuous function that depends only on the links in `S`. -/
def ofContinuous (S : Finset Link4D) (F : (Link4D → SU2Mat) → ℝ)
    (hdep : ∀ ω ω' : Link4D → SU2Mat, (∀ e ∈ S, ω e = ω' e) → F ω = F ω')
    (hF : Continuous F) : LocalObs4D where
  supp := S
  toFun := F
  depends_only := hdep
  continuous_restrict η := hF.comp (continuous_pi fun e => continuous_extendBox_apply S η e)

/-! ## Additive part and interaction part -/

/-- Reference configuration: every link is the identity. -/
def refCfg : Link4D → SU2Mat := fun _ => 1

/-- Additive (single-link) part of `h` relative to the reference configuration. -/
def addFun (h : LocalObs4D) (ω : Link4D → SU2Mat) : ℝ :=
  h.toFun refCfg + ∑ e ∈ h.supp, (h.toFun (Function.update refCfg e (ω e)) - h.toFun refCfg)

theorem addFun_dep (h : LocalObs4D) (ω ω' : Link4D → SU2Mat) (hω : ∀ e ∈ h.supp, ω e = ω' e) :
    addFun h ω = addFun h ω' := by
  unfold addFun
  rw [Finset.sum_congr rfl fun e he => by rw [hω e he]]

theorem continuous_addFun (h : LocalObs4D) : Continuous (addFun h) := by
  unfold addFun
  refine continuous_const.add (continuous_finsetSum _ fun e _ => ?_)
  exact ((continuous_toFun h).comp
    ((continuous_update_right refCfg e).comp (continuous_apply e))).sub continuous_const

/-- The path `addFun h + t·(h - addFun h)`. -/
def interpFun (h : LocalObs4D) (t : ℝ) (ω : Link4D → SU2Mat) : ℝ :=
  addFun h ω + t * (h.toFun ω - addFun h ω)

/-- The interpolating density at parameter `t` (support `supp h`). -/
def interp (h : LocalObs4D) (t : ℝ) : LocalObs4D :=
  ofContinuous h.supp (interpFun h t)
    (fun ω ω' hω => by
      unfold interpFun
      rw [addFun_dep h ω ω' hω, h.depends_only ω ω' hω])
    ((continuous_addFun h).add (continuous_const.mul
      ((continuous_toFun h).sub (continuous_addFun h))))

/-- The interaction part `h - addFun h` (support `supp h`). -/
def intPart (h : LocalObs4D) : LocalObs4D :=
  ofContinuous h.supp (fun ω => h.toFun ω - addFun h ω)
    (fun ω ω' hω => by rw [addFun_dep h ω ω' hω, h.depends_only ω ω' hω])
    ((continuous_toFun h).sub (continuous_addFun h))

theorem suppInBox_interp {h : LocalObs4D} {r : ℕ} (hr : SuppInBox h r) (t : ℝ) :
    SuppInBox (interp h t) r := hr

theorem suppInBox_intPart {h : LocalObs4D} {r : ℕ} (hr : SuppInBox h r) :
    SuppInBox (intPart h) r := hr

/-- Every mixed difference of the additive part vanishes. -/
theorem addFun_mix (h : LocalObs4D) (s s' : Link4D) (ω : Link4D → SU2Mat) (u v a b : SU2Mat) :
    addFun h (Function.update (Function.update ω s' a) s u) -
      addFun h (Function.update (Function.update ω s' b) s u) -
      addFun h (Function.update (Function.update ω s' a) s v) +
      addFun h (Function.update (Function.update ω s' b) s v) = 0 := by
  set W1 := Function.update (Function.update ω s' a) s u
  set W2 := Function.update (Function.update ω s' b) s u
  set W3 := Function.update (Function.update ω s' a) s v
  set W4 := Function.update (Function.update ω s' b) s v
  set c := h.toFun refCfg
  set φ : Link4D → SU2Mat → ℝ := fun e x => h.toFun (Function.update refCfg e x) - c
  have key : ∀ e, φ e (W1 e) - φ e (W2 e) - φ e (W3 e) + φ e (W4 e) = 0 := by
    intro e
    by_cases he : e = s
    · subst he
      simp only [W1, W2, W3, W4, Function.update_self]
      ring
    · simp only [W1, W2, W3, W4, Function.update_of_ne he]
      ring
  have hsum : (∑ e ∈ h.supp, φ e (W1 e)) - (∑ e ∈ h.supp, φ e (W2 e)) -
      (∑ e ∈ h.supp, φ e (W3 e)) + (∑ e ∈ h.supp, φ e (W4 e)) =
      ∑ e ∈ h.supp, (φ e (W1 e) - φ e (W2 e) - φ e (W3 e) + φ e (W4 e)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have h0 : ∑ e ∈ h.supp, (φ e (W1 e) - φ e (W2 e) - φ e (W3 e) + φ e (W4 e)) = 0 :=
    Finset.sum_eq_zero fun e _ => key e
  have hW : ∀ W : Link4D → SU2Mat, addFun h W = c + ∑ e ∈ h.supp, φ e (W e) := fun _ => rfl
  rw [hW W1, hW W2, hW W3, hW W4]
  linarith

theorem mixDiff_interp (h : LocalObs4D) (t : ℝ) (s s' : Link4D) (ω : Link4D → SU2Mat)
    (u v a b : SU2Mat) :
    mixDiff (interp h t) s s' ω u v a b = t * mixDiff h s s' ω u v a b := by
  have hm := addFun_mix h s s' ω u v a b
  simp only [mixDiff, interp, ofContinuous, interpFun]
  linear_combination (1 - t) * hm

theorem mixOsc_interp_le {t : ℝ} (ht0 : 0 ≤ t) (h : LocalObs4D) (s s' : Link4D) :
    mixOsc (interp h t) s s' ≤ t * mixOsc h s s' := by
  refine mixOsc_le_of fun ω u v a b => ?_
  rw [mixDiff_interp, abs_mul, abs_of_nonneg ht0]
  exact mul_le_mul_of_nonneg_left (abs_mixDiff_le_mixOsc h s s' ω u v a b) ht0

theorem influenceNorm_interp_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h : LocalObs4D) :
    influenceNorm (interp h t) ≤ influenceNorm h := by
  refine influenceNorm_le_of fun μ => le_trans ?_ (influenceRow_le_influenceNorm h μ)
  exact Finset.sum_le_sum fun p _ => tanh_mono (by
    have h1 := mixOsc_interp_le ht0 h p.1 p.2
    have h2 := mixOsc_nonneg h p.1 p.2
    nlinarith)

theorem influenceNorm_interp_zero (h : LocalObs4D) : influenceNorm (interp h 0) ≤ 0 := by
  refine influenceNorm_le_of fun μ => ?_
  refine (Finset.sum_eq_zero fun p _ => ?_).le
  have h1 := mixOsc_interp_le le_rfl h p.1 p.2
  have h2 := mixOsc_nonneg (interp h 0) p.1 p.2
  have : mixOsc (interp h 0) p.1 p.2 = 0 := by linarith
  rw [this, zero_div, Real.tanh_zero]

/-! ## The endpoint `t = 0` has no deficit -/

theorem effDeficit_nonpos_of_influenceNorm_zero {r n : ℕ} [NeZero n] [NeZero (2 * n)]
    (hn : 6 * r + 4 ≤ n) {h : LocalObs4D} (hr : SuppInBox h r) (h0 : influenceNorm h ≤ 0) :
    effDeficit h n ≤ 0 := by
  have hexp := effDeficit_le_explicit_sharp (r := r) (n := n) (by omega) (le_refl (0:ℝ)) one_pos
    hr h0 (le_refl (∑ s ∈ h.supp, linkOsc h s))
  have hd : (n / 2 - r - 1) / (2 * r + 1) ≠ 0 := by
    have : 2 * r + 1 ≤ n / 2 - r - 1 := by omega
    exact (Nat.div_pos this (by omega)).ne'
  rw [zero_pow hd] at hexp
  simpa using hexp

theorem effDeficit_interp_zero_nonpos {r n : ℕ} [NeZero n] [NeZero (2 * n)]
    (hn : 6 * r + 4 ≤ n) {h : LocalObs4D} (hr : SuppInBox h r) :
    effDeficit (interp h 0) n ≤ 0 :=
  effDeficit_nonpos_of_influenceNorm_zero hn (suppInBox_interp hr 0) (influenceNorm_interp_zero h)

/-! ## Oscillation of the interaction part -/

/-- Walking the background from `ω'` to `ω` across the links of `S`: the `e`-increment of `h`
changes by at most `Σ_{x ∈ S} mixOsc h e x`. -/
theorem abs_incr_sub_le (h : LocalObs4D) (e : Link4D) (u v : SU2Mat) (S : Finset Link4D) :
    e ∉ S → ∀ ω ω' : Link4D → SU2Mat, (∀ x ∈ h.supp, x ∉ S → x ≠ e → ω x = ω' x) →
      |(h.toFun (Function.update ω e u) - h.toFun (Function.update ω e v)) -
        (h.toFun (Function.update ω' e u) - h.toFun (Function.update ω' e v))| ≤
        ∑ x ∈ S, mixOsc h e x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro _ ω ω' hω
      have k : ∀ w, h.toFun (Function.update ω e w) = h.toFun (Function.update ω' e w) :=
        fun w => h.depends_only _ _ fun x hx => by
          by_cases hxe : x = e
          · subst hxe; simp
          · rw [Function.update_of_ne hxe, Function.update_of_ne hxe]
            exact hω x hx (Finset.notMem_empty x) hxe
      rw [k u, k v]; simp
  | @insert a S ha ih =>
      intro heS ω ω' hω
      have hae : a ≠ e := fun hh => heS (hh ▸ Finset.mem_insert_self a S)
      have heS' : e ∉ S := fun hh => heS (Finset.mem_insert_of_mem hh)
      set ω₁ := Function.update ω a (ω' a) with hω₁
      have h1 : |(h.toFun (Function.update ω e u) - h.toFun (Function.update ω e v)) -
          (h.toFun (Function.update ω₁ e u) - h.toFun (Function.update ω₁ e v))| ≤
          mixOsc h e a := by
        have := abs_mixDiff_le_mixOsc h e a ω u v (ω a) (ω' a)
        unfold mixDiff at this
        rw [Function.update_eq_self] at this
        convert this using 2
        ring
      have h2 := ih heS' ω₁ ω' (fun x hx hxS hxe => by
        by_cases hxa : x = a
        · subst hxa; simp [ω₁]
        · simp only [ω₁, Function.update_of_ne hxa]
          exact hω x hx (by simp [hxa, hxS]) hxe)
      rw [Finset.sum_insert ha]
      calc _ ≤ |(h.toFun (Function.update ω e u) - h.toFun (Function.update ω e v)) -
            (h.toFun (Function.update ω₁ e u) - h.toFun (Function.update ω₁ e v))| +
            |(h.toFun (Function.update ω₁ e u) - h.toFun (Function.update ω₁ e v)) -
            (h.toFun (Function.update ω' e u) - h.toFun (Function.update ω' e v))| :=
            abs_sub_le _ _ _
        _ ≤ _ := add_le_add h1 h2

/-- On a support link, the additive part changes like `h` at the reference configuration. -/
theorem addFun_update (h : LocalObs4D) {e : Link4D} (he : e ∈ h.supp) (ω : Link4D → SU2Mat)
    (w : SU2Mat) :
    addFun h (Function.update ω e w) = h.toFun refCfg +
      (h.toFun (Function.update refCfg e w) - h.toFun refCfg) +
      ∑ x ∈ h.supp.erase e, (h.toFun (Function.update refCfg x (ω x)) - h.toFun refCfg) := by
  unfold addFun
  rw [← Finset.add_sum_erase h.supp _ he, Function.update_self]
  have hs : ∑ x ∈ h.supp.erase e,
      (h.toFun (Function.update refCfg x (Function.update ω e w x)) - h.toFun refCfg) =
      ∑ x ∈ h.supp.erase e, (h.toFun (Function.update refCfg x (ω x)) - h.toFun refCfg) :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hs]
  ring

/-- **Oscillation of the interaction part at a support link** is at most the sum of the mixed
oscillations of `h` with the other support links. -/
theorem linkOsc_intPart_le (h : LocalObs4D) {e : Link4D} (he : e ∈ h.supp) :
    linkOsc (intPart h) e ≤ ∑ x ∈ h.supp.erase e, mixOsc h e x := by
  unfold linkOsc
  refine ciSup_le fun ω => ciSup_le fun u => ciSup_le fun v => ?_
  have hw := abs_incr_sub_le h e u v (h.supp.erase e) (Finset.notMem_erase e h.supp) ω refCfg
    (fun x hx hxS hxe => absurd (Finset.mem_erase.mpr ⟨hxe, hx⟩) hxS)
  have hu := addFun_update h he ω u
  have hv := addFun_update h he ω v
  change |(h.toFun (Function.update ω e u) - addFun h (Function.update ω e u)) -
      (h.toFun (Function.update ω e v) - addFun h (Function.update ω e v))| ≤ _
  rw [hu, hv]
  convert hw using 2
  ring

/-- `y ≤ tanh y · (1 + y)` for every real `y` (equivalently `e^{2y} ≥ 1 + 2y`). -/
theorem le_tanh_mul_one_add (y : ℝ) : y ≤ Real.tanh y * (1 + y) := by
  have hc := Real.cosh_pos y
  rw [Real.tanh_eq_sinh_div_cosh, div_mul_eq_mul_div, le_div_iff₀ hc, Real.sinh_eq,
    Real.cosh_eq]
  have hb : 0 < Real.exp (-y) := Real.exp_pos _
  have hab : Real.exp y = Real.exp (2 * y) * Real.exp (-y) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : 1 + 2 * y ≤ Real.exp (2 * y) := by linarith [Real.add_one_le_exp (2 * y)]
  have h3 := mul_le_mul_of_nonneg_right h2 hb.le
  rw [hab]
  nlinarith [h3]

/-- If `Σ tanh x_i ≤ ρ < 1` with `x_i ≥ 0`, then `Σ x_i ≤ ρ/(1-ρ)`. -/
theorem sum_le_of_sum_tanh_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    {ρ : ℝ} (hρ1 : ρ < 1) (hsum : ∑ i ∈ s, Real.tanh (x i) ≤ ρ) :
    ∑ i ∈ s, x i ≤ ρ / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hi : ∀ i ∈ s, x i ≤ Real.tanh (x i) / (1 - ρ) := by
    intro i hi
    have hti : Real.tanh (x i) ≤ ρ :=
      (Finset.single_le_sum (f := fun j => Real.tanh (x j))
        (fun j hj => tanh_nonneg' (hx j hj)) hi).trans hsum
    have hle := le_tanh_mul_one_add (x i)
    rw [le_div_iff₀ h1ρ]
    nlinarith [mul_le_mul_of_nonneg_right hti (hx i hi)]
  calc ∑ i ∈ s, x i ≤ ∑ i ∈ s, Real.tanh (x i) / (1 - ρ) := Finset.sum_le_sum hi
    _ = (∑ i ∈ s, Real.tanh (x i)) / (1 - ρ) := (Finset.sum_div _ _ _).symm
    _ ≤ ρ / (1 - ρ) := div_le_div_of_nonneg_right hsum h1ρ.le

/-- Sum over support links of the mixed oscillations with the other support links, regrouped by
the direction of the first link. -/
theorem sum_erase_eq_sum_pairsDir (h : LocalObs4D) (f : Link4D → Link4D → ℝ) :
    ∑ e ∈ h.supp, ∑ x ∈ h.supp.erase e, f e x =
      ∑ μ : Fin 4, ∑ p ∈ pairsDir h μ, f p.1 p.2 := by
  classical
  have h1 : ∑ e ∈ h.supp, ∑ x ∈ h.supp.erase e, f e x =
      ∑ p ∈ (h.supp ×ˢ h.supp).filter (fun p => p.1 ≠ p.2), f p.1 p.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_filter, Finset.filter_ne]
  rw [h1, ← Finset.sum_fiberwise ((h.supp ×ˢ h.supp).filter (fun p => p.1 ≠ p.2))
    (fun p => p.1.dir)]
  refine Finset.sum_congr rfl fun μ _ => ?_
  unfold pairsDir
  rw [Finset.filter_filter]
  refine Finset.sum_congr (Finset.filter_congr fun p _ => ?_) fun _ _ => rfl
  exact and_comm

/-- **Total oscillation of the interaction part** is controlled by the influence norm. -/
theorem sum_linkOsc_intPart_le {h : LocalObs4D} {ρ : ℝ} (hρ1 : ρ < 1)
    (hρ : influenceNorm h ≤ ρ) :
    ∑ e ∈ (intPart h).supp, linkOsc (intPart h) e ≤ 16 * ρ / (1 - ρ) := by
  have hrow : ∀ μ, ∑ p ∈ pairsDir h μ, mixOsc h p.1 p.2 ≤ 4 * (ρ / (1 - ρ)) := by
    intro μ
    have hR := (influenceRow_le_influenceNorm h μ).trans hρ
    unfold influenceRow at hR
    have := sum_le_of_sum_tanh_le (pairsDir h μ) (fun p => mixOsc h p.1 p.2 / 4)
      (fun p _ => by have := mixOsc_nonneg h p.1 p.2; positivity) hρ1 hR
    rw [← Finset.sum_div] at this
    linarith
  calc ∑ e ∈ (intPart h).supp, linkOsc (intPart h) e
      ≤ ∑ e ∈ h.supp, ∑ x ∈ h.supp.erase e, mixOsc h e x :=
        Finset.sum_le_sum fun e he => linkOsc_intPart_le h he
    _ = ∑ μ : Fin 4, ∑ p ∈ pairsDir h μ, mixOsc h p.1 p.2 := sum_erase_eq_sum_pairsDir h _
    _ ≤ ∑ _μ : Fin 4, 4 * (ρ / (1 - ρ)) := Finset.sum_le_sum fun μ _ => hrow μ
    _ = 16 * ρ / (1 - ρ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ## Affine coupling derivative and the explicit bound -/

/-- `d/dt log ∫ exp(B + t·A) = E_{B+tA}[A]` for continuous `A, B`. -/
theorem hasDerivAt_log_fvGibbsZ_affine {E : Type*} [Fintype E] {B A : (E → SU2Mat) → ℝ}
    (hB : Continuous B) (hA : Continuous A) (s : ℝ) :
    HasDerivAt (fun t => Real.log (fvGibbsZ (fun ω => B ω + t * A ω)))
      (fvGibbsExp (fun ω => B ω + s * A ω) A) s := by
  have h := MathIR.YM.CompactLaplaceMoments.hasDerivAt_integral_weight_mul_exp
    (productHaar E) (fun ω => Real.exp (B ω)) A (Real.continuous_exp.comp hB) hA s
  have hZ : (fun b : ℝ => ∫ ω, Real.exp (B ω) * Real.exp (b * A ω) ∂productHaar E) =
      fun b => fvGibbsZ (fun ω => B ω + b * A ω) := by
    funext b; simp [fvGibbsZ, tiltZ, Real.exp_add]
  rw [hZ] at h
  have hc : Continuous fun ω => B ω + s * A ω := hB.add (continuous_const.mul hA)
  have hpos : 0 < fvGibbsZ (fun ω => B ω + s * A ω) := by
    obtain ⟨m, M, hM⟩ := continuous_exists_bounds hc
    exact tiltZ_pos (productHaar E) hc.aestronglyMeasurable
      (fun ω => (hM ω).1) (fun ω => (hM ω).2)
  have hl := h.log hpos.ne'
  convert hl using 1
  unfold fvGibbsExp tiltExp tiltDensity
  rw [← integral_div]
  congr 1
  funext ω
  simp only [fvGibbsZ, Real.exp_add]
  ring

theorem effAction_interp (h : LocalObs4D) (t : ℝ) (N : ℕ) [NeZero N]
    (ω : TorusLink N → SU2Mat) :
    effAction (interp h t) N ω = effAction (interp h 0) N ω + t * effAction (intPart h) N ω := by
  unfold effAction
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [interp, intPart, ofContinuous, interpFun]
  ring

theorem effAction_interp_one (h : LocalObs4D) (N : ℕ) [NeZero N] (ω : TorusLink N → SU2Mat) :
    effAction (interp h 1) N ω = effAction h N ω := by
  unfold effAction
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [interp, ofContinuous, interpFun]
  ring

/-- **Explicit sharp IR bound without an oscillation budget.** -/
theorem effDeficit_le_explicit_noBudget {r n : ℕ} [NeZero n] [NeZero (2 * n)]
    (hn : 6 * r + 4 ≤ n) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {h : LocalObs4D}
    (hr : SuppInBox h r) (hρ : influenceNorm h ≤ ρ) :
    effDeficit h n ≤
      16 * (n : ℝ) ^ 4 * (16 * ρ / (1 - ρ)) *
        (ρ ^ ((n / 2 - r - 1) / (2 * r + 1)) / (1 - ρ)) := by
  set L : ℝ := 16 * ρ / (1 - ρ)
  set T : ℝ := ρ ^ ((n / 2 - r - 1) / (2 * r + 1)) / (1 - ρ)
  have hT : 0 ≤ T := div_nonneg (pow_nonneg hρ0 _) (by linarith)
  have hn2 : 2 * r + 2 ≤ n := by omega
  have hnM : n ≤ 2 * n := by omega
  set B₁ := effAction (interp h 0) n
  set A₁ := effAction (intPart h) n
  set B₂ := effAction (interp h 0) (2 * n)
  set A₂ := effAction (intPart h) (2 * n)
  set φ : ℝ → ℝ := fun t => 16 * Real.log (fvGibbsZ (fun ω => B₁ ω + t * A₁ ω)) -
    Real.log (fvGibbsZ (fun ω => B₂ ω + t * A₂ ω))
  set φ' : ℝ → ℝ := fun t => 16 * fvGibbsExp (fun ω => B₁ ω + t * A₁ ω) A₁ -
    fvGibbsExp (fun ω => B₂ ω + t * A₂ ω) A₂
  have hderiv : ∀ t, HasDerivAt φ (φ' t) t := fun t =>
    ((hasDerivAt_log_fvGibbsZ_affine (continuous_effAction _ n) (continuous_effAction _ n)
      t).const_mul 16).sub
      (hasDerivAt_log_fvGibbsZ_affine (continuous_effAction _ (2 * n))
        (continuous_effAction _ (2 * n)) t)
  have hact : ∀ (t : ℝ) (N : ℕ) [NeZero N],
      (fun ω => effAction (interp h 0) N ω + t * effAction (intPart h) N ω) =
        effAction (interp h t) N := fun t N _ => funext fun ω => (effAction_interp h t N ω).symm
  have hosc := sum_linkOsc_intPart_le hρ1 hρ
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖φ' t‖ ≤ 16 * (n : ℝ) ^ 4 * L * T := by
    intro t ht
    have hgρ : influenceNorm (interp h t) ≤ ρ :=
      (influenceNorm_interp_le ht.1 ht.2.le h).trans hρ
    have e1 : fvGibbsExp (fun ω => B₁ ω + t * A₁ ω) A₁ =
        (n : ℝ) ^ 4 * fvGibbsExp (effAction (interp h t) n) (term (intPart h) n (cSite n)) := by
      rw [hact t n]
      exact fvGibbsExp_effAction _ _ n _
    have e2 : fvGibbsExp (fun ω => B₂ ω + t * A₂ ω) A₂ =
        ((2 * n : ℕ) : ℝ) ^ 4 * fvGibbsExp (effAction (interp h t) (2 * n))
          (term (intPart h) (2 * n) (embSite hnM (cSite n))) := by
      rw [hact t (2 * n)]
      exact fvGibbsExp_effAction _ _ (2 * n) _
    have hcmp := abs_center_mean_sub_le_sharp hnM hn2 (suppInBox_interp hr t)
      (suppInBox_intPart hr) hρ0 hρ1 hgρ
    have hφ' : φ' t = 16 * (n : ℝ) ^ 4 *
        (fvGibbsExp (effAction (interp h t) n) (term (intPart h) n (cSite n)) -
          fvGibbsExp (effAction (interp h t) (2 * n))
            (term (intPart h) (2 * n) (embSite hnM (cSite n)))) := by
      simp only [φ']
      rw [e1, e2]
      push_cast; ring
    rw [Real.norm_eq_abs, hφ', abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 16 * (n : ℝ) ^ 4)]
    have := mul_le_mul_of_nonneg_left (hcmp.trans (mul_le_mul_of_nonneg_right hosc hT))
      (by positivity : (0 : ℝ) ≤ 16 * (n : ℝ) ^ 4)
    calc _ ≤ 16 * (n : ℝ) ^ 4 * (L * T) := this
      _ = _ := by ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ => (hderiv t).hasDerivWithinAt) hbound 1 ⟨zero_le_one, le_rfl⟩
  have h0 : φ 0 = effDeficit (interp h 0) n := by
    simp only [φ, zero_mul, add_zero]
    rfl
  have h1 : φ 1 = effDeficit h n := by
    simp only [φ, one_mul]
    have k1 : (fun ω => B₁ ω + A₁ ω) = effAction h n := funext fun ω => by
      have := effAction_interp h 1 n ω
      rw [effAction_interp_one, one_mul] at this
      exact this.symm
    have k2 : (fun ω => B₂ ω + A₂ ω) = effAction h (2 * n) := funext fun ω => by
      have := effAction_interp h 1 (2 * n) ω
      rw [effAction_interp_one, one_mul] at this
      exact this.symm
    rw [k1, k2]
    rfl
  have hD0 := effDeficit_interp_zero_nonpos hn hr
  rw [h0, h1, Real.norm_eq_abs, sub_zero, mul_one] at hmvt
  have := (le_abs_self _).trans hmvt
  linarith

private theorem poly_le'' (k : ℕ) : ((k : ℝ) + 2) ^ 4 ≤ 16 * (k : ℝ) ^ 4 + 256 := by
  rcases lt_or_ge k 2 with hk | hk
  · interval_cases k <;> norm_num
  · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have : (k : ℝ) + 2 ≤ 2 * k := by linarith
    have := pow_le_pow_left₀ (by positivity) this 4
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ k) 4]

/-- **Sharp IR claim without an oscillation budget, eventual form.** For every range `r`, every
`ρ < 1` and every `δ < 1/200` there is `n₀` such that `IRClaimSharpNoBudget r ρ δ n` holds for
every coarse side `n ≥ n₀`. -/
theorem irClaimSharpNoBudget_eventually (r : ℕ) {ρ δ : ℝ} (hρ1 : ρ < 1) (hδ : δ < 1 / 200) :
    ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n] [NeZero (2 * n)], n₀ ≤ n → IRClaimSharpNoBudget r ρ δ n := by
  rcases lt_or_ge ρ 0 with hρneg | hρ0
  · refine ⟨0, fun n _ _ _ h _ hρ => ?_⟩
    exact absurd (hρ.trans hρneg.le) (not_le.mpr (by linarith [influenceNorm_nonneg h]))
  set L : ℝ := 16 * ρ / (1 - ρ)
  have hL0 : 0 ≤ L := div_nonneg (by linarith) (by linarith)
  set R : ℕ := 2 * r + 1
  have hR : 0 < R := by omega
  set K : ℝ := 16 * (2 * (R : ℝ)) ^ 4 * L / (1 - ρ)
  have hK : 0 ≤ K := div_nonneg (by positivity) (by linarith)
  set B : ℕ → ℝ := fun k => K * (((k : ℝ) + 2) ^ 4 * ρ ^ k)
  have hBle : ∀ k, B k ≤ K * (16 * ((k : ℝ) ^ 4 * ρ ^ k) + 256 * ρ ^ k) := by
    intro k
    have := mul_le_mul_of_nonneg_right (poly_le'' k) (pow_nonneg hρ0 k)
    simp only [B]
    refine mul_le_mul_of_nonneg_left ?_ hK
    linarith
  have hB0 : ∀ k, 0 ≤ B k := fun k => by simp only [B]; positivity
  have hlim : Tendsto (fun k : ℕ => K * (16 * ((k : ℝ) ^ 4 * ρ ^ k) + 256 * ρ ^ k)) atTop
      (nhds 0) := by
    have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 4
      (by rw [abs_of_nonneg hρ0]; exact hρ1)
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
    simpa using ((h1.const_mul 16).add (h2.const_mul 256)).const_mul K
  have hBlim : Tendsto B atTop (nhds 0) := squeeze_zero hB0 hBle hlim
  have hε : (0 : ℝ) < 1 / 200 - δ := by linarith
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hBlim.eventually (ge_mem_nhds hε))
  refine ⟨2 * (k₀ * R + r + 1) + 6 * r + 4, fun n _ _ hn h hr hρ => ?_⟩
  have hn6 : 6 * r + 4 ≤ n := by omega
  set d := (n / 2 - r - 1) / R with hd
  have hdk : k₀ ≤ d := (Nat.le_div_iff_mul_le hR).mpr (by omega)
  have hnd : (n : ℝ) ≤ 2 * R * ((d : ℝ) + 2) := by
    have h1 := Nat.lt_div_mul_add (a := n / 2 - r - 1) hR
    rw [← hd] at h1
    have h2 : n ≤ 2 * (d * R) + 4 * R := by
      generalize d * R = P at h1 ⊢
      omega
    have h3 : (n : ℝ) ≤ 2 * ((d : ℝ) * R) + 4 * R := by exact_mod_cast h2
    linarith
  have hexp := effDeficit_le_explicit_noBudget hn6 hρ0 hρ1 hr hρ
  have hBd := hk₀ d hdk
  refine hexp.trans (le_trans ?_ hBd)
  simp only [B, K]
  have hn4 : (n : ℝ) ^ 4 ≤ (2 * R) ^ 4 * ((d : ℝ) + 2) ^ 4 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hnd 4
  have hq : 0 ≤ ρ ^ d / (1 - ρ) := div_nonneg (pow_nonneg hρ0 _) (by linarith)
  have hd' : (n / 2 - r - 1) / (2 * r + 1) = d := rfl
  rw [hd']
  calc 16 * (n : ℝ) ^ 4 * L * (ρ ^ d / (1 - ρ))
      = 16 * L * (ρ ^ d / (1 - ρ)) * (n : ℝ) ^ 4 := by ring
    _ ≤ 16 * L * (ρ ^ d / (1 - ρ)) * ((2 * R) ^ 4 * ((d : ℝ) + 2) ^ 4) :=
        mul_le_mul_of_nonneg_left hn4 (by positivity)
    _ = 16 * (2 * (R : ℝ)) ^ 4 * L / (1 - ρ) * (((d : ℝ) + 2) ^ 4 * ρ ^ d) := by
        field_simp

/-- The unbudgeted claim implies the budgeted one for every `L`. -/
theorem irClaimSharp_of_noBudget {r : ℕ} {ρ δ : ℝ} {n : ℕ} [NeZero n] [NeZero (2 * n)]
    (hIR : IRClaimSharpNoBudget r ρ δ n) (L : ℝ) : IRClaimSharp r ρ L δ n :=
  fun h hr hρ _ => hIR h hr hρ

/-! ## Plug-in: the open leg is `influenceNorm < 1` -/

/-- The budgeted sharp UV claim implies the unbudgeted one. -/
theorem uvClaimSharpNoBudget_of_uvClaimSharp (R : Run) (r : ℕ) {ρ L ε Llo Lhi : ℝ} (n : ℕ)
    [NeZero n] [NeZero (2 * n)] (hUV : UVClaimSharp R r ρ L ε Llo Lhi n) :
    UVClaimSharpNoBudget R r ρ ε Llo Lhi n := by
  filter_upwards [hUV] with N hN
  obtain ⟨M, h, c, hM, hr, hρ, -, hlo, hhi, h1, h2⟩ := hN
  exact ⟨M, h, c, hM, hr, hρ, hlo, hhi, h1, h2⟩

/-- `UVClaimSharpNoBudget ∧ IRClaimSharpNoBudget ∧ 17 ε ≤ δ ⇒ CoreSeed`. -/
theorem coreSeed_of_two_chains_sharpNoBudget (R : Run) {r n : ℕ} [NeZero n] [NeZero (2 * n)]
    {ρ ε δ Llo Lhi : ℝ} (hn : 2 ≤ n) (hεδ : 17 * ε ≤ δ)
    (hUV : UVClaimSharpNoBudget R r ρ ε Llo Lhi n) (hIR : IRClaimSharpNoBudget r ρ δ n) :
    CoreSeed R := by
  have hMn : ∀ M : ℕ, 1 ≤ M → 2 ≤ M * n := fun M hM =>
    hn.trans (Nat.le_mul_of_pos_left n hM)
  refine ⟨Lhi, ?_, ?_⟩
  · obtain ⟨N, M, h, c, hM, -, -, -, hhi, -, -⟩ := hUV.exists
    have h2 : (2 : ℝ) ≤ ((M * n : ℕ) : ℝ) := by exact_mod_cast hMn M hM
    have := R.a_pos N
    nlinarith
  · filter_upwards [hUV] with N hN
    obtain ⟨M, h, c, hM, hr, hρ, -, hhi, h1, h2⟩ := hN
    refine ⟨M * n, hMn M hM, hhi, ?_⟩
    have hT := cubeDeficit_le_effDeficit h1 h2
    have hI := hIR h hr hρ
    linarith

/-- **Unbudgeted sharp UV claim ⇒ core seed.** -/
theorem coreSeed_of_uvClaimSharpNoBudget (R : Run) (r : ℕ) {ρ ε : ℝ} (hρ : ρ < 1)
    (hε : 17 * ε < 1 / 200) :
    ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n] [NeZero (2 * n)], n₀ ≤ n → ∀ Llo Lhi : ℝ,
      UVClaimSharpNoBudget R r ρ ε Llo Lhi n → CoreSeed R := by
  obtain ⟨n₀, hn₀⟩ := irClaimSharpNoBudget_eventually r hρ hε
  refine ⟨max n₀ 2, fun n _ _ hn Llo Lhi hUV => ?_⟩
  exact coreSeed_of_two_chains_sharpNoBudget R (le_of_max_le_right hn) le_rfl hUV
    (hn₀ n (le_of_max_le_left hn))

open MathIR.YM.CanonicalTransferOperatorVacuum MathIR.YM.SU2PhysicalTransferEigenbasis
  MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward in
/-- **Unbudgeted sharp UV claim ⇒ gap uniform in the cutoff.** The open RG leg only has to reach
`influenceNorm < 1` at range `r` (with the representation clauses); no oscillation budget. -/
theorem uniformGap_of_uvClaimSharpNoBudget (R : Run) (r : ℕ) {ρ ε : ℝ} (hρ : ρ < 1)
    (hε : 17 * ε < 1 / 200) :
    ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n] [NeZero (2 * n)], n₀ ≤ n → ∀ Llo Lhi : ℝ,
      UVClaimSharpNoBudget R r ρ ε Llo Lhi n →
      ∃ Lphys : ℝ, 0 < Lphys ∧ ∀ᶠ N in atTop, ∃ L : ℕ, 2 ≤ L ∧ ∃ hβ : 0 ≤ R.β N,
        ∀ (l : ℕ) [NeZero l], L ≤ l →
          ∀ V : PrincipalEigenpair (spatialTorus3D l) (R.β N),
            ∀ k : physPosIdx (spatialTorus3D l) hβ, k ≠ physZeroIdx (spatialTorus3D l) hβ V →
              Real.log 2 / Lphys ≤ physExcitationEnergy (spatialTorus3D l) hβ V k / R.a N := by
  obtain ⟨n₀, hn₀⟩ := coreSeed_of_uvClaimSharpNoBudget R r hρ hε
  exact ⟨n₀, fun n _ _ hn Llo Lhi hUV => uniformGap_of_coreSeed R (hn₀ n hn Llo Lhi hUV)⟩

end NovemberBridge.IRSharp.NoBudget

end

#print axioms NovemberBridge.IRSharp.NoBudget.addFun_mix
#print axioms NovemberBridge.IRSharp.NoBudget.linkOsc_intPart_le
#print axioms NovemberBridge.IRSharp.NoBudget.sum_linkOsc_intPart_le
#print axioms NovemberBridge.IRSharp.NoBudget.effDeficit_nonpos_of_influenceNorm_zero
#print axioms NovemberBridge.IRSharp.NoBudget.effDeficit_le_explicit_noBudget
#print axioms NovemberBridge.IRSharp.NoBudget.irClaimSharpNoBudget_eventually
#print axioms NovemberBridge.IRSharp.NoBudget.uvClaimSharpNoBudget_of_uvClaimSharp
#print axioms NovemberBridge.IRSharp.NoBudget.coreSeed_of_uvClaimSharpNoBudget
#print axioms NovemberBridge.IRSharp.NoBudget.uniformGap_of_uvClaimSharpNoBudget
