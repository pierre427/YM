import NovemberBridge.IRClaimSharpCore
import NovemberBridge.DobrushinCubeSeedNative

/-! # The sharp influence norm of the Wilson density: `influenceNorm ≤ 18 tanh β`

`wilsonDensity β = β Σ_{o} halfReTr(U_{p(0, o)})`, the sum over the six origin plaquettes
(`DobrushinCubeSeedNative.plaqObs`), with the convention `exp(β · ½ReTr U_p)` of
`TwoChainEndpointTarget.Run`. Summed over translates, `effAction (wilsonDensity β) N` is meant
to be the Wilson action `β Σ_p ½ReTr U_p` on the torus of side `N`. That identity is proved in
`WilsonDensityNativeAction.effAction_wilsonDensity`, and the effective deficit is identified with the
bare `cubeDeficit N β` for `N ≥ 3` in `WilsonDensityNativeAction.effDeficit_wilsonDensity_eq_cubeDeficit`
(native restatement: `WilsonDensityNativeAction.wilson_irClaim_eventually_native`). The support is the 16 links of the six origin plaquettes, all in the box `[-1, 1]^4`
(`suppInBox_wilsonDensity`).

* `mixOsc_wilsonDensity_le`: `mixOsc (wilsonDensity β) s s' ≤ 4 β · #{o : s, s' ∈ p(0, o)}`.
  One plaquette contributes at most `4β` (`halfReTr ∈ [-1, 1]`); a plaquette that misses `s` or
  `s'` contributes nothing to the mixed difference.
* `influenceNorm_wilsonDensity_le`: `influenceNorm (wilsonDensity β) ≤ 18 tanh β` for `β ≥ 0`.
  For a direction `μ`, the ordered pairs `(s, s')` of distinct links of one origin plaquette with
  `s.dir = μ` number `2 · 3 = 6` per plaquette containing direction `μ`, and three plaquettes
  contain `μ`: 18 in all, each with weight `tanh(4β/4) = tanh β`. This is the known sharp
  constant (`CanonicalStrongCouplingMixing.su2_sharp_dobrushin_contraction`).
* `sum_linkOsc_wilsonDensity_le`: `Σ linkOsc ≤ 288 β` (crude; only enters `n₀` through `log`).
* `wilson_irClaim_eventually`: for `0 ≤ β < artanh(1/18)` and `δ < 1/200`, the Wilson effective
  deficit is `≤ 1/200 - δ` at every coarse side `n ≥ n₀(β, δ)`.

Comparison with the crude norm: `dobrushinNorm (wilsonDensity β)` is about `768 β`, so the old
`irClaim_eventually` (`dobrushinNorm < 2`) reaches `β < 1/384 ≈ 0.0026`; the sharp version
reaches `β < artanh(1/18) ≈ 0.0556`, a factor about 21. The `768 β` figure is the docstring
estimate of `TwoChainEndpointTarget`; it is not proved here.

scope: "exploratory_research". classification: explicit evaluation of the sharp influence norm
for the Wilson plaquette density.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.IRSharp

open MeasureTheory Filter
open MathIR.YM.CanonicalStrongCouplingMixing
open MathIR.YM.SU2WilsonPhysicalMixingAndGap (Link4D Plaquette4D plaquetteLinks step4D)
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.YM.SU24DTorusReflectionPositivityAndLargeField (Orient4D)
open MathIR.YM.SU2HaarWeylPushforward (halfReTr_mem_Icc)
open NovemberBridge.TwoChainEndpoint
open NovemberBridge.IRClaimGeneral
open NovemberBridge.DobrushinCubeSeedNative (plaqObs originPlaq)

/-- Support of the Wilson density: the links of the six origin plaquettes. -/
def wilsonSupp : Finset Link4D := Finset.univ.biUnion fun o : Orient4D => (plaqObs o).supp

theorem plaqObs_supp_subset_wilsonSupp (o : Orient4D) : (plaqObs o).supp ⊆ wilsonSupp :=
  Finset.subset_biUnion_of_mem (fun o : Orient4D => (plaqObs o).supp) (Finset.mem_univ o)

/-- **Wilson plaquette density** at coupling `β`: `β Σ_o halfReTr(U_{p(0, o)})`. -/
def wilsonDensity (β : ℝ) : LocalObs4D where
  supp := wilsonSupp
  toFun ω := β * ∑ o : Orient4D, (plaqObs o).toFun ω
  depends_only ω ω' h := by
    congr 1
    refine Finset.sum_congr rfl fun o _ => (plaqObs o).depends_only _ _ fun e he =>
      h e (plaqObs_supp_subset_wilsonSupp o he)
  continuous_restrict η :=
    continuous_const.mul (continuous_finsetSum _ fun o _ =>
      (plaqObs o).continuous_on_box (plaqObs_supp_subset_wilsonSupp o) η)

theorem abs_plaqObs_le (o : Orient4D) (ω : Link4D → SU2Mat) : |(plaqObs o).toFun ω| ≤ 1 := by
  have := halfReTr_mem_Icc (MathIR.YM.CanonicalStrongCouplingMixing.plaqHolonomy4D ω (originPlaq o))
  exact abs_le.mpr ⟨this.1, this.2⟩

/-- The links of an origin plaquette lie in `[0, 1]^4`. -/
theorem suppInBox_plaqObs (o : Orient4D) : SuppInBox (plaqObs o) 1 := by
  intro e he μ
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp he
  rw [abs_le]
  fin_cases k <;>
    simp [plaquetteLinks, originPlaq, step4D, Function.update_apply] <;>
    split_ifs <;> norm_num

theorem suppInBox_wilsonDensity (β : ℝ) : SuppInBox (wilsonDensity β) 1 := by
  intro e he μ
  obtain ⟨o, -, ho⟩ := Finset.mem_biUnion.mp he
  exact suppInBox_plaqObs o e ho μ

/-! ## Mixed oscillation -/

theorem mixDiff_wilsonDensity (β : ℝ) (s s' : Link4D) (ω : Link4D → SU2Mat) (u v a b : SU2Mat) :
    mixDiff (wilsonDensity β) s s' ω u v a b =
      β * ∑ o : Orient4D, mixDiff (plaqObs o) s s' ω u v a b := by
  simp only [mixDiff, wilsonDensity, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

theorem abs_mixDiff_plaqObs_le (o : Orient4D) (s s' : Link4D) (ω : Link4D → SU2Mat)
    (u v a b : SU2Mat) :
    |mixDiff (plaqObs o) s s' ω u v a b| ≤
      if s ∈ (plaqObs o).supp ∧ s' ∈ (plaqObs o).supp then 4 else 0 := by
  classical
  split_ifs with hss
  · unfold mixDiff
    have h1 := abs_le.mp (abs_plaqObs_le o (Function.update (Function.update ω s' a) s u))
    have h2 := abs_le.mp (abs_plaqObs_le o (Function.update (Function.update ω s' b) s u))
    have h3 := abs_le.mp (abs_plaqObs_le o (Function.update (Function.update ω s' a) s v))
    have h4 := abs_le.mp (abs_plaqObs_le o (Function.update (Function.update ω s' b) s v))
    rw [abs_le]; constructor <;> linarith
  · rw [abs_nonpos_iff]
    by_cases hs : s ∈ (plaqObs o).supp
    · have hs' : s' ∉ (plaqObs o).supp := fun h => hss ⟨hs, h⟩
      have key : ∀ w : SU2Mat, (plaqObs o).toFun (Function.update (Function.update ω s' a) s w) =
          (plaqObs o).toFun (Function.update (Function.update ω s' b) s w) := by
        intro w
        refine (plaqObs o).depends_only _ _ fun t ht => ?_
        have hts' : t ≠ s' := fun h => hs' (h ▸ ht)
        by_cases hts : t = s
        · subst hts; simp
        · rw [Function.update_of_ne hts, Function.update_of_ne hts, Function.update_of_ne hts',
            Function.update_of_ne hts']
      unfold mixDiff
      rw [key u, key v]; ring
    · have key : ∀ (c : SU2Mat) (w w' : SU2Mat),
          (plaqObs o).toFun (Function.update (Function.update ω s' c) s w) =
            (plaqObs o).toFun (Function.update (Function.update ω s' c) s w') := by
        intro c w w'
        refine (plaqObs o).depends_only _ _ fun t ht => ?_
        have hts : t ≠ s := fun h => hs (h ▸ ht)
        rw [Function.update_of_ne hts, Function.update_of_ne hts]
      unfold mixDiff
      rw [key a u v, key b u v]; ring

/-- Number of origin plaquettes containing both links. -/
def plaqCount (s s' : Link4D) : ℕ :=
  (Finset.univ.filter fun o : Orient4D => s ∈ (plaqObs o).supp ∧ s' ∈ (plaqObs o).supp).card

theorem mixOsc_wilsonDensity_le {β : ℝ} (hβ : 0 ≤ β) (s s' : Link4D) :
    mixOsc (wilsonDensity β) s s' ≤ 4 * β * plaqCount s s' := by
  classical
  refine mixOsc_le_of fun ω u v a b => ?_
  rw [mixDiff_wilsonDensity, abs_mul, abs_of_nonneg hβ]
  have hsum : |∑ o : Orient4D, mixDiff (plaqObs o) s s' ω u v a b| ≤
      ∑ o : Orient4D, (if s ∈ (plaqObs o).supp ∧ s' ∈ (plaqObs o).supp then (4 : ℝ) else 0) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun o _ => abs_mixDiff_plaqObs_le o s s' ω u v a b)
  have hcount : ∑ o : Orient4D,
      (if s ∈ (plaqObs o).supp ∧ s' ∈ (plaqObs o).supp then (4 : ℝ) else 0) =
      4 * plaqCount s s' := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, plaqCount]; ring
  rw [hcount] at hsum
  calc β * |∑ o : Orient4D, mixDiff (plaqObs o) s s' ω u v a b|
      ≤ β * (4 * plaqCount s s') := mul_le_mul_of_nonneg_left hsum hβ
    _ = 4 * β * plaqCount s s' := by ring

/-! ## Counting -/

/-- Direction of the `k`-th link of an origin plaquette. -/
def linkDir (o : Orient4D) (k : Fin 4) : Fin 4 :=
  if k = 0 ∨ k = 2 then o.1.1 else o.1.2

theorem plaquetteLinks_dir (o : Orient4D) (k : Fin 4) :
    (plaquetteLinks (originPlaq o) k).dir = linkDir o k := by
  fin_cases k <;> rfl

/-- The combinatorial count: `Σ_o #{(k, k') : k ≠ k', dir k = μ} = 18`. -/
theorem count_dir_pairs (μ : Fin 4) :
    ∑ o : Orient4D, ((Finset.univ : Finset (Fin 4 × Fin 4)).filter
      (fun kk => linkDir o kk.1 = μ ∧ kk.1 ≠ kk.2)).card = 18 := by
  revert μ
  decide

theorem card_pairs_plaq_le (o : Orient4D) (μ : Fin 4) :
    (((plaqObs o).supp ×ˢ (plaqObs o).supp).filter
      (fun p : Link4D × Link4D => p.1.dir = μ ∧ p.1 ≠ p.2)).card ≤
    ((Finset.univ : Finset (Fin 4 × Fin 4)).filter
      (fun kk => linkDir o kk.1 = μ ∧ kk.1 ≠ kk.2)).card := by
  classical
  refine (Finset.card_le_card ?_).trans (Finset.card_image_le
    (f := fun kk : Fin 4 × Fin 4 =>
      (plaquetteLinks (originPlaq o) kk.1, plaquetteLinks (originPlaq o) kk.2)))
  intro p hp
  obtain ⟨hp12, hdir, hne⟩ := Finset.mem_filter.mp hp
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp12
  obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h1
  obtain ⟨k', -, hk'⟩ := Finset.mem_image.mp h2
  refine Finset.mem_image.mpr ⟨(k, k'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
  · rw [← plaquetteLinks_dir, hk]; exact hdir
  · intro hkk
    apply hne
    rw [← hk, ← hk']
    simp only at hkk
    rw [hkk]
  · ext <;> simp [hk, hk']

/-- **Wilson sharp constant.** `influenceNorm (wilsonDensity β) ≤ 18 tanh β` for `β ≥ 0`. -/
theorem influenceNorm_wilsonDensity_le {β : ℝ} (hβ : 0 ≤ β) :
    influenceNorm (wilsonDensity β) ≤ 18 * Real.tanh β := by
  classical
  refine influenceNorm_le_of fun μ => ?_
  have ht0 : 0 ≤ Real.tanh β := tanh_nonneg' hβ
  have hstep : ∀ p ∈ pairsDir (wilsonDensity β) μ,
      Real.tanh (mixOsc (wilsonDensity β) p.1 p.2 / 4) ≤ (plaqCount p.1 p.2 : ℝ) * Real.tanh β := by
    intro p _
    refine (tanh_mono ?_).trans (tanh_nsmul_le (plaqCount p.1 p.2) hβ)
    have := mixOsc_wilsonDensity_le hβ p.1 p.2
    linarith
  -- Exchange the sums over pairs and plaquettes.
  have hswap : ∑ p ∈ pairsDir (wilsonDensity β) μ, plaqCount p.1 p.2 =
      ∑ o : Orient4D, ((pairsDir (wilsonDensity β) μ).filter
        (fun p => p.1 ∈ (plaqObs o).supp ∧ p.2 ∈ (plaqObs o).supp)).card := by
    simp only [plaqCount, Finset.card_filter]
    exact Finset.sum_comm
  have hsub : ∀ o : Orient4D, ((pairsDir (wilsonDensity β) μ).filter
        (fun p => p.1 ∈ (plaqObs o).supp ∧ p.2 ∈ (plaqObs o).supp)).card ≤
      (((plaqObs o).supp ×ˢ (plaqObs o).supp).filter
        (fun p : Link4D × Link4D => p.1.dir = μ ∧ p.1 ≠ p.2)).card := by
    intro o
    refine Finset.card_le_card fun p hp => ?_
    obtain ⟨hpd, h1, h2⟩ := Finset.mem_filter.mp hp
    obtain ⟨-, hd⟩ := Finset.mem_filter.mp hpd
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hd⟩
  have hcount : ∑ p ∈ pairsDir (wilsonDensity β) μ, plaqCount p.1 p.2 ≤ 18 := by
    rw [hswap, ← count_dir_pairs μ]
    exact Finset.sum_le_sum fun o _ => (hsub o).trans (card_pairs_plaq_le o μ)
  calc influenceRow (wilsonDensity β) μ
      ≤ ∑ p ∈ pairsDir (wilsonDensity β) μ, (plaqCount p.1 p.2 : ℝ) * Real.tanh β :=
        Finset.sum_le_sum hstep
    _ = ((∑ p ∈ pairsDir (wilsonDensity β) μ, plaqCount p.1 p.2 : ℕ) : ℝ) * Real.tanh β := by
        rw [← Finset.sum_mul]; push_cast; rfl
    _ ≤ 18 * Real.tanh β := by
        refine mul_le_mul_of_nonneg_right ?_ ht0
        exact_mod_cast hcount

/-! ## Single-link oscillation budget -/

theorem card_wilsonSupp_le : wilsonSupp.card ≤ 24 := by
  refine Finset.card_biUnion_le.trans ?_
  have : ∀ o : Orient4D, (plaqObs o).supp.card ≤ 4 := fun o =>
    Finset.card_image_le.trans (by simp)
  refine (Finset.sum_le_sum fun o _ => this o).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have : Fintype.card Orient4D = 6 := by decide
  omega

theorem abs_wilsonDensity_le {β : ℝ} (hβ : 0 ≤ β) (ω : Link4D → SU2Mat) :
    |(wilsonDensity β).toFun ω| ≤ 6 * β := by
  change |β * ∑ o : Orient4D, (plaqObs o).toFun ω| ≤ 6 * β
  rw [abs_mul, abs_of_nonneg hβ]
  have h := (Finset.abs_sum_le_sum_abs (fun o : Orient4D => (plaqObs o).toFun ω) Finset.univ).trans
    (Finset.sum_le_sum fun o _ => abs_plaqObs_le o ω)
  have hc : Fintype.card Orient4D = 6 := by decide
  simp only [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul] at h
  norm_num at h
  nlinarith

theorem sum_linkOsc_wilsonDensity_le {β : ℝ} (hβ : 0 ≤ β) :
    ∑ s ∈ (wilsonDensity β).supp, linkOsc (wilsonDensity β) s ≤ 288 * β := by
  have hl : ∀ s, linkOsc (wilsonDensity β) s ≤ 12 * β := by
    intro s
    unfold linkOsc
    refine ciSup_le fun ω => ciSup_le fun u => ciSup_le fun v => ?_
    have h1 := abs_le.mp (abs_wilsonDensity_le hβ (Function.update ω s u))
    have h2 := abs_le.mp (abs_wilsonDensity_le hβ (Function.update ω s v))
    rw [abs_le]; constructor <;> linarith
  calc ∑ s ∈ (wilsonDensity β).supp, linkOsc (wilsonDensity β) s
      ≤ ∑ _s ∈ (wilsonDensity β).supp, 12 * β := Finset.sum_le_sum fun s _ => hl s
    _ = wilsonSupp.card * (12 * β) := by rw [Finset.sum_const, nsmul_eq_mul]; rfl
    _ ≤ 24 * (12 * β) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast card_wilsonSupp_le
    _ = 288 * β := by ring

/-! ## The Wilson IR statement in the sharp window -/

/-- **Wilson density, sharp window.** For `0 ≤ β < artanh(1/18)` and `δ < 1/200`, the effective
cube deficit of the Wilson density is at most `1/200 - δ` on every coarse side `n ≥ n₀`. -/
theorem wilson_irClaim_eventually {β δ : ℝ} (hβ0 : 0 ≤ β) (hβ : β < su2SharpDobrushinThreshold)
    (hδ : δ < 1 / 200) :
    ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n] [NeZero (2 * n)], n₀ ≤ n →
      effDeficit (wilsonDensity β) n ≤ 1 / 200 - δ := by
  obtain ⟨-, hρ1⟩ := su2_sharp_dobrushin_contraction hβ0 hβ
  obtain ⟨n₀, hn₀⟩ := irClaimSharp_eventually 1 (L := 288 * β) hρ1 hδ
  exact ⟨n₀, fun n _ _ hn => hn₀ n hn (wilsonDensity β) (suppInBox_wilsonDensity β)
    (influenceNorm_wilsonDensity_le hβ0) (sum_linkOsc_wilsonDensity_le hβ0)⟩

end NovemberBridge.IRSharp

end

#print axioms NovemberBridge.IRSharp.mixOsc_wilsonDensity_le
#print axioms NovemberBridge.IRSharp.count_dir_pairs
#print axioms NovemberBridge.IRSharp.influenceNorm_wilsonDensity_le
#print axioms NovemberBridge.IRSharp.sum_linkOsc_wilsonDensity_le
#print axioms NovemberBridge.IRSharp.wilson_irClaim_eventually
