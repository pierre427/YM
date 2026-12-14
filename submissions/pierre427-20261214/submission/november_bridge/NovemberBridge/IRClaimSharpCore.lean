import NovemberBridge.IRClaimSharpDobrushin

/-! # The IR claim under the sharp influence norm

Same route as `IRClaimGeneral` (coupling interpolation, translation invariance, Dobrushin
finite-size comparison on the torus of side `2n`, resolvent tail along the block-depth
potential), with the crude matrix `dobMat` replaced by the sharp matrix `sharpMat`
(`IRClaimSharpDobrushin`): row sums `≤ influenceNorm g ≤ ρ < 1`, same range.

* `abs_center_mean_sub_le_sharp`: finite-size comparison of centre means under
  `influenceNorm g ≤ ρ < 1`.
* `effDeficit_le_explicit_sharp`: for `0 ≤ ρ < 1`, `n ≥ 2r+2`, `SuppInBox h r`,
  `influenceNorm h ≤ ρ`, `Σ linkOsc h ≤ L`:
  `effDeficit h n ≤ 16 n^4 · L · ρ^d / (1 - ρ)`, `d = (⌊n/2⌋ - r - 1) / (2r+1)`.
* `irClaimSharp_eventually`: `∀ r, ∀ ρ < 1, ∀ L, ∀ δ < 1/200, ∃ n₀, ∀ n ≥ n₀,
  IRClaimSharp r ρ L δ n`.
* `uvClaimSharp_of_uvClaim`: `UVClaim R r θ ε Llo Lhi n → UVClaimSharp R r (θ/2) θ ε Llo Lhi n`.
* `coreSeed_of_uvClaimSharp`, `uniformGap_of_uvClaimSharp`: for `ρ < 1`, any `L`,
  `17 ε < 1/200`, there is `n₀` with `UVClaimSharp` at any `n ≥ n₀` implying `CoreSeed` and the
  cutoff-uniform gap.

## Honesty notes

* The sharp IR claim carries a bound `L` on `Σ linkOsc h`. The interpolation derivative is the
  finite-size difference of the mean of `h` itself, bounded by `(Σ linkOsc h) ρ^d/(1-ρ)`;
  `influenceNorm` does not control `Σ linkOsc h`. `n₀` depends on `L` only through
  `log L`. Under the crude norm `Σ linkOsc h ≤ dobrushinNorm h`, so the old statement hid this.
  The budget is removed in `NovemberBridge.IRClaimSharpNoBudget`
  (`IRSharp.NoBudget.irClaimSharpNoBudget_eventually`, `uniformGap_of_uvClaimSharpNoBudget`).
* The comparison needs the torus side `2n > 2r` so that a term reads distinct torus links
  through distinct support links; `n ≥ 2r+2` gives it.
* `UVClaimSharp` remains open. The sharp norm moves the IR threshold from `dobrushinNorm < 2`
  to `influenceNorm < 1`; for the Wilson density this is `β < artanh(1/18)` instead of
  `β < 1/384` (`IRClaimSharpWilson`). The RG still has to bring the effective theory into a
  strong-coupling (Dobrushin) regime.

scope: "exploratory_research". classification: formalization of known high-temperature
(Dobrushin) mathematics for a general finite-range SU(2) action, sharp influence constants.
what_it_does_not_establish:
- Nothing for `influenceNorm ≥ 1`.
- Does NOT prove `UVClaim` or `UVClaimSharp`.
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

/-- **Finite-size comparison of the centre mean, sharp version.** -/
theorem abs_center_mean_sub_le_sharp {r n M : ℕ} [NeZero n] [NeZero M] (hnM : n ≤ M)
    (hn : 2 * r + 2 ≤ n) {g f : LocalObs4D} (hg : SuppInBox g r) (hf : SuppInBox f r)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hgρ : influenceNorm g ≤ ρ) :
    |fvGibbsExp (effAction g n) (term f n (cSite n)) -
        fvGibbsExp (effAction g M) (term f M (embSite hnM (cSite n)))| ≤
      (∑ s ∈ f.supp, linkOsc f s) * (ρ ^ ((n / 2 - r - 1) / (2 * r + 1)) / (1 - ρ)) := by
  classical
  set d : ℕ := (n / 2 - r - 1) / (2 * r + 1)
  set T : ℝ := ρ ^ d / (1 - ρ)
  have hT : 0 ≤ T := div_nonneg (pow_nonneg hρ0 _) (by linarith)
  have hrM : 2 * r < M := by omega
  set ρM : (TorusLink M → SU2Mat) → (TorusLink n → SU2Mat) := fun ω => ω ∘ embLink hnM
  have hmp := measurePreserving_comp_injective (embLink hnM) (embLink_injective hnM)
  set H₁ := effAction g M
  set H₂ := effAction g n ∘ ρM
  set cM := embSite hnM (cSite n)
  set F := term f M cM
  have hH₁ : Continuous H₁ := continuous_effAction g M
  have hρMc : Continuous ρM := continuous_pi fun z => continuous_apply (embLink hnM z)
  have hH₂ : Continuous H₂ := (continuous_effAction g n).comp hρMc
  have hF : Continuous F := continuous_term f M cM
  have hFeq : F = term f n (cSite n) ∘ ρM := by
    funext ω; exact term_emb hnM hf (cSite_inner hn) ω
  have hE₂ : fvGibbsExp H₂ F = fvGibbsExp (effAction g n) (term f n (cSite n)) := by
    rw [hFeq]
    exact fvGibbsExp_comp hmp (continuous_effAction g n) (continuous_term f n (cSite n))
  -- Sharp Dobrushin data for `H₁`.
  set C := sharpMat g M
  have hrow : ∀ i, ∑ j, C i j ≤ ρ := fun i => (sharpMat_row_sum_le g M i).trans hgρ
  have hDob : ∀ e e' ω ω', (∀ x, x ≠ e' → ω x = ω' x) → heatBathTV H₁ e ω ω' ≤ C e e' :=
    fun e e' ω ω' h => heatBathTV_le_sharpMat hg hrM e e' ω ω' h
  have hφ : ∀ i j, C i j ≠ 0 → phi n r i ≤ phi n r j + 1 :=
    fun i j h => phi_le_of_dobMat_ne hnM hg (dobMat_ne_zero_of_sharpMat_ne_zero g M h)
  set b : TorusLink M → ℝ := fun e => if Deep n r e then 0 else 1
  have hb : ∀ i, 0 ≤ b i := fun i => by simp only [b]; split_ifs <;> norm_num
  have hb_tv : ∀ (e : TorusLink M) (ω : TorusLink M → SU2Mat),
      boltzmannTV su2Haar (fun u => H₁ (Function.update ω e u))
        (fun u => H₂ (Function.update ω e u)) ≤ b e := by
    intro e ω
    have hU : Continuous fun u => H₁ (Function.update ω e u) :=
      hH₁.comp (continuous_update_right ω e)
    have hV : Continuous fun u => H₂ (Function.update ω e u) :=
      hH₂.comp (continuous_update_right ω e)
    by_cases he : Deep n r e
    · simp only [b, if_pos he]
      obtain ⟨mU, MU, hUM⟩ := continuous_exists_bounds hU
      obtain ⟨mV, MV, hVM⟩ := continuous_exists_bounds hV
      have hosc : ∀ u, (H₁ ω - H₂ ω) - 0 / 2 ≤
          H₁ (Function.update ω e u) - H₂ (Function.update ω e u) ∧
          H₁ (Function.update ω e u) - H₂ (Function.update ω e u) ≤ (H₁ ω - H₂ ω) + 0 / 2 := by
        intro u
        have := deep_diff_update hnM hg he ω u
        simp only [H₁, H₂, ρM, Function.comp_apply] at this ⊢
        rw [this]; simp
      have := boltzmann_tv_le_tanh_quarter_osc su2Haar le_rfl hU.aestronglyMeasurable
        (fun x => (hUM x).1) (fun x => (hUM x).2) hV.aestronglyMeasurable
        (fun x => (hVM x).1) (fun x => (hVM x).2) hosc
      simpa using this
    · simp only [b, if_neg he]
      exact boltzmannTV_le_one hU hV
  have hcmp := dobrushin_comparison_gibbsExp hH₁ hH₂ (sharpMat_nonneg g M) (sharpMat_diag g M)
    hρ0 hρ1 hrow hDob hb hb_tv hF
  rw [hE₂] at hcmp
  rw [abs_sub_comm]
  refine hcmp.trans ?_
  have hterm : ∀ i : TorusLink M,
      coordOsc F i * ∑ j, MathIR.YM.CanonicalStrongCouplingMixing.resolvent C i j * b j ≤
        oscAt f M cM i * T := by
    intro i
    have hco : coordOsc F i ≤ oscAt f M cM i := by
      refine coordOsc_le fun ω u => ?_
      refine abs_term_sub_le_oscAt f M cM fun z hz => ?_
      rw [Function.update_of_ne hz]
    by_cases hi : ∃ s ∈ f.supp, tlink M cM s = i
    · obtain ⟨s, hs, rfl⟩ := hi
      have hφi : d ≤ phi n r (tlink M cM s) :=
        Nat.div_le_div_right (phi0_center hnM hn hf hs)
      have htail : ∑ j, MathIR.YM.CanonicalStrongCouplingMixing.resolvent C (tlink M cM s) j * b j
          ≤ T := by
        have hsplit : ∑ j, MathIR.YM.CanonicalStrongCouplingMixing.resolvent C
            (tlink M cM s) j * b j =
            ∑ j ∈ Finset.univ.filter (fun j => ¬ Deep n r j),
              MathIR.YM.CanonicalStrongCouplingMixing.resolvent C (tlink M cM s) j := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [b]; split_ifs <;> simp
        rw [hsplit]
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
          (resolvent_potential_tail_le (phi n r) (sharpMat_nonneg g M) hρ0 hρ1 hrow
            hφ (tlink M cM s) d)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rw [phi_eq_zero_of_not_deep hj]
          omega
        · intro j _ _
          exact resolvent_nonneg (sharpMat_nonneg g M) _ _
      have hco0 : 0 ≤ coordOsc F (tlink M cM s) := coordOsc_nonneg hF _
      calc _ ≤ coordOsc F (tlink M cM s) * T := mul_le_mul_of_nonneg_left htail hco0
        _ ≤ _ := mul_le_mul_of_nonneg_right hco hT
    · push Not at hi
      have h0 : coordOsc F i = 0 :=
        coordOsc_eq_zero_of_indep hF i fun ω u => term_update_of_not_mem f M cM hi ω u
      rw [h0, zero_mul]
      exact mul_nonneg (oscAt_nonneg f M cM i) hT
  calc _ ≤ ∑ i, oscAt f M cM i * T := Finset.sum_le_sum fun i _ => hterm i
    _ = (∑ s ∈ f.supp, linkOsc f s) * T := by rw [← Finset.sum_mul, sum_oscAt]

/-- **Explicit sharp IR bound.** -/
theorem effDeficit_le_explicit_sharp {r n : ℕ} [NeZero n] [NeZero (2 * n)] (hn : 2 * r + 2 ≤ n)
    {ρ L : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {h : LocalObs4D} (hr : SuppInBox h r)
    (hρ : influenceNorm h ≤ ρ) (hL : ∑ s ∈ h.supp, linkOsc h s ≤ L) :
    effDeficit h n ≤
      16 * (n : ℝ) ^ 4 * L * (ρ ^ ((n / 2 - r - 1) / (2 * r + 1)) / (1 - ρ)) := by
  set T : ℝ := ρ ^ ((n / 2 - r - 1) / (2 * r + 1)) / (1 - ρ)
  have hT : 0 ≤ T := div_nonneg (pow_nonneg hρ0 _) (by linarith)
  have hnM : n ≤ 2 * n := by omega
  set A₁ := effAction h n
  set A₂ := effAction h (2 * n)
  set φ : ℝ → ℝ := fun t => 16 * Real.log (fvGibbsZ (fun ω => t * A₁ ω)) -
    Real.log (fvGibbsZ (fun ω => t * A₂ ω))
  set φ' : ℝ → ℝ := fun t => 16 * fvGibbsExp (fun ω => t * A₁ ω) A₁ -
    fvGibbsExp (fun ω => t * A₂ ω) A₂
  have hderiv : ∀ t, HasDerivAt φ (φ' t) t := fun t =>
    ((hasDerivAt_log_fvGibbsZ_smul (continuous_effAction h n) t).const_mul 16).sub
      (hasDerivAt_log_fvGibbsZ_smul (continuous_effAction h (2 * n)) t)
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖φ' t‖ ≤ 16 * (n : ℝ) ^ 4 * L * T := by
    intro t ht
    have hg : SuppInBox (smulObs t h) r := suppInBox_smulObs t h r hr
    have hgρ : influenceNorm (smulObs t h) ≤ ρ :=
      (influenceNorm_smulObs_le ht.1 ht.2.le h).trans hρ
    have e1 : fvGibbsExp (fun ω => t * A₁ ω) A₁ =
        (n : ℝ) ^ 4 * fvGibbsExp (effAction (smulObs t h) n) (term h n (cSite n)) := by
      rw [smul_effAction_eq]
      exact fvGibbsExp_effAction _ _ n _
    have e2 : fvGibbsExp (fun ω => t * A₂ ω) A₂ =
        ((2 * n : ℕ) : ℝ) ^ 4 * fvGibbsExp (effAction (smulObs t h) (2 * n))
          (term h (2 * n) (embSite hnM (cSite n))) := by
      rw [smul_effAction_eq]
      exact fvGibbsExp_effAction _ _ (2 * n) _
    have hcmp := abs_center_mean_sub_le_sharp hnM hn hg hr hρ0 hρ1 hgρ (f := h)
    have hφ' : φ' t = 16 * (n : ℝ) ^ 4 *
        (fvGibbsExp (effAction (smulObs t h) n) (term h n (cSite n)) -
          fvGibbsExp (effAction (smulObs t h) (2 * n)) (term h (2 * n) (embSite hnM (cSite n)))) := by
      simp only [φ']
      rw [e1, e2]
      push_cast; ring
    rw [Real.norm_eq_abs, hφ', abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 16 * (n : ℝ) ^ 4)]
    have := mul_le_mul_of_nonneg_left (hcmp.trans (mul_le_mul_of_nonneg_right hL hT))
      (by positivity : (0 : ℝ) ≤ 16 * (n : ℝ) ^ 4)
    calc _ ≤ 16 * (n : ℝ) ^ 4 * (L * T) := this
      _ = _ := by ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ => (hderiv t).hasDerivWithinAt) hbound 1 ⟨zero_le_one, le_rfl⟩
  have h0 : φ 0 = 0 := by simp only [φ, fvGibbsZ_zero_mul]; simp
  have h1 : φ 1 = effDeficit h n := by
    rw [effDeficit, effZ_eq, effZ_eq]
  rw [h0, sub_zero, h1, Real.norm_eq_abs, sub_zero, mul_one] at hmvt
  exact (le_abs_self _).trans hmvt

private theorem poly_le' (k : ℕ) : ((k : ℝ) + 2) ^ 4 ≤ 16 * (k : ℝ) ^ 4 + 256 := by
  rcases lt_or_ge k 2 with hk | hk
  · interval_cases k <;> norm_num
  · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have : (k : ℝ) + 2 ≤ 2 * k := by linarith
    have := pow_le_pow_left₀ (by positivity) this 4
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ k) 4]

/-- **Sharp IR claim, eventual form.** For every range `r`, every `ρ < 1`, every oscillation
budget `L` and every `δ < 1/200` there is `n₀` such that `IRClaimSharp r ρ L δ n` holds for every
coarse side `n ≥ n₀`. -/
theorem irClaimSharp_eventually (r : ℕ) {ρ L δ : ℝ} (hρ1 : ρ < 1) (hδ : δ < 1 / 200) :
    ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n] [NeZero (2 * n)], n₀ ≤ n → IRClaimSharp r ρ L δ n := by
  rcases lt_or_ge ρ 0 with hρneg | hρ0
  · refine ⟨0, fun n _ _ _ h _ hρ _ => ?_⟩
    exact absurd (hρ.trans hρneg.le) (not_le.mpr (by linarith [influenceNorm_nonneg h]))
  rcases lt_or_ge L 0 with hLneg | hL0
  · refine ⟨0, fun n _ _ _ h _ _ hL => ?_⟩
    exact absurd (hL.trans hLneg.le) (not_le.mpr (by linarith [sum_linkOsc_nonneg h]))
  set R : ℕ := 2 * r + 1
  have hR : 0 < R := by omega
  set K : ℝ := 16 * (2 * (R : ℝ)) ^ 4 * L / (1 - ρ)
  have hK : 0 ≤ K := div_nonneg (by positivity) (by linarith)
  set B : ℕ → ℝ := fun k => K * (((k : ℝ) + 2) ^ 4 * ρ ^ k)
  have hBle : ∀ k, B k ≤ K * (16 * ((k : ℝ) ^ 4 * ρ ^ k) + 256 * ρ ^ k) := by
    intro k
    have := mul_le_mul_of_nonneg_right (poly_le' k) (pow_nonneg hρ0 k)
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
  refine ⟨2 * (k₀ * R + r + 1) + 2 * r + 2, fun n _ _ hn h hr hρ hL => ?_⟩
  have hn2 : 2 * r + 2 ≤ n := by omega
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
  have hexp := effDeficit_le_explicit_sharp hn2 hρ0 hρ1 hr hρ hL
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

/-! ## Plug-in -/

/-- The crude UV claim implies the sharp one, with `ρ = θ/2` and `L = θ`. -/
theorem uvClaimSharp_of_uvClaim (R : Run) (r : ℕ) {θ ε Llo Lhi : ℝ} (n : ℕ) [NeZero n]
    [NeZero (2 * n)] (hUV : UVClaim R r θ ε Llo Lhi n) :
    UVClaimSharp R r (θ / 2) θ ε Llo Lhi n := by
  filter_upwards [hUV] with N hN
  obtain ⟨M, h, c, hM, hr, hθ, hlo, hhi, h1, h2⟩ := hN
  exact ⟨M, h, c, hM, hr, (influenceNorm_le_half_dobrushinNorm h).trans (by linarith),
    (sum_linkOsc_le_dobrushinNorm h).trans hθ, hlo, hhi, h1, h2⟩

/-- `UVClaimSharp ∧ IRClaimSharp ∧ 17 ε ≤ δ ⇒ CoreSeed`. -/
theorem coreSeed_of_two_chains_sharp (R : Run) {r n : ℕ} [NeZero n] [NeZero (2 * n)]
    {ρ L ε δ Llo Lhi : ℝ} (hn : 2 ≤ n) (hεδ : 17 * ε ≤ δ)
    (hUV : UVClaimSharp R r ρ L ε Llo Lhi n) (hIR : IRClaimSharp r ρ L δ n) : CoreSeed R := by
  have hMn : ∀ M : ℕ, 1 ≤ M → 2 ≤ M * n := fun M hM =>
    hn.trans (Nat.le_mul_of_pos_left n hM)
  refine ⟨Lhi, ?_, ?_⟩
  · obtain ⟨N, M, h, c, hM, -, -, -, -, hhi, -, -⟩ := hUV.exists
    have h2 : (2 : ℝ) ≤ ((M * n : ℕ) : ℝ) := by exact_mod_cast hMn M hM
    have := R.a_pos N
    nlinarith
  · filter_upwards [hUV] with N hN
    obtain ⟨M, h, c, hM, hr, hρ, hL, -, hhi, h1, h2⟩ := hN
    refine ⟨M * n, hMn M hM, hhi, ?_⟩
    have hT := cubeDeficit_le_effDeficit h1 h2
    have hI := hIR h hr hρ hL
    linarith

/-- **Sharp UV claim ⇒ core seed.** -/
theorem coreSeed_of_uvClaimSharp (R : Run) (r : ℕ) {ρ L ε : ℝ} (hρ : ρ < 1)
    (hε : 17 * ε < 1 / 200) :
    ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n] [NeZero (2 * n)], n₀ ≤ n → ∀ Llo Lhi : ℝ,
      UVClaimSharp R r ρ L ε Llo Lhi n → CoreSeed R := by
  obtain ⟨n₀, hn₀⟩ := irClaimSharp_eventually r (L := L) hρ hε
  refine ⟨max n₀ 2, fun n _ _ hn Llo Lhi hUV => ?_⟩
  exact coreSeed_of_two_chains_sharp R (le_of_max_le_right hn) le_rfl hUV
    (hn₀ n (le_of_max_le_left hn))

open MathIR.YM.CanonicalTransferOperatorVacuum MathIR.YM.SU2PhysicalTransferEigenbasis
  MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward in
/-- **Sharp UV claim ⇒ gap uniform in the cutoff.** The open RG leg only has to reach
`influenceNorm < 1` (with any finite oscillation budget `L`). -/
theorem uniformGap_of_uvClaim_sharp (R : Run) (r : ℕ) {ρ L ε : ℝ} (hρ : ρ < 1)
    (hε : 17 * ε < 1 / 200) :
    ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n] [NeZero (2 * n)], n₀ ≤ n → ∀ Llo Lhi : ℝ,
      UVClaimSharp R r ρ L ε Llo Lhi n →
      ∃ Lphys : ℝ, 0 < Lphys ∧ ∀ᶠ N in atTop, ∃ L : ℕ, 2 ≤ L ∧ ∃ hβ : 0 ≤ R.β N,
        ∀ (l : ℕ) [NeZero l], L ≤ l →
          ∀ V : PrincipalEigenpair (spatialTorus3D l) (R.β N),
            ∀ k : physPosIdx (spatialTorus3D l) hβ, k ≠ physZeroIdx (spatialTorus3D l) hβ V →
              Real.log 2 / Lphys ≤ physExcitationEnergy (spatialTorus3D l) hβ V k / R.a N := by
  obtain ⟨n₀, hn₀⟩ := coreSeed_of_uvClaimSharp R r (L := L) hρ hε
  exact ⟨n₀, fun n _ _ hn Llo Lhi hUV => uniformGap_of_coreSeed R (hn₀ n hn Llo Lhi hUV)⟩

end NovemberBridge.IRSharp

end

#print axioms NovemberBridge.IRSharp.abs_center_mean_sub_le_sharp
#print axioms NovemberBridge.IRSharp.effDeficit_le_explicit_sharp
#print axioms NovemberBridge.IRSharp.irClaimSharp_eventually
#print axioms NovemberBridge.IRSharp.uvClaimSharp_of_uvClaim
#print axioms NovemberBridge.IRSharp.coreSeed_of_uvClaimSharp
#print axioms NovemberBridge.IRSharp.uniformGap_of_uvClaim_sharp
