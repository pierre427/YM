import NovemberBridge.IRClaimGeneralDobrushin

/-! # The IR claim for every finite-range local action with `dobrushinNorm < 2`

This file proves `TwoChainEndpointTarget.IRClaim` in the quantifier form

  `∀ r, ∀ θ < 2, ∀ δ < 1/200, ∃ n₀, ∀ n ≥ n₀, IRClaim r θ δ n`        (`irClaim_eventually`)

with the explicit finite-size bound (`effDeficit_le_explicit`): for `0 ≤ θ < 2`,
`n ≥ 2r+2`, `SuppInBox h r`, `dobrushinNorm h ≤ θ`,

  `effDeficit h n ≤ 16 n^4 · θ · ρ^d / (1 - ρ)`,  `ρ = θ/2`,  `d = (⌊n/2⌋ - r - 1) / (2r+1)`.

`n₀(r, θ, δ)` is any `n ≥ 2r+2` beyond which this right side stays `≤ 1/200 - δ`; it exists
because the right side is at most `16 (4r+2)^4 θ (d+2)^4 ρ^d / (1-ρ) → 0`.

## Route

1. Coupling derivative (`hasDerivAt_log_fvGibbsZ_smul`). With `A_N = effAction h N`,
   `φ(t) = 16 log Z(t A_n) - log Z(t A_{2n})` has `φ(0) = 0`, `φ(1) = effDeficit h n`, and
   `φ'(t) = 16 E_t[A_n] - E_t[A_{2n}] = 16 n^4 (E^n_t[h_c] - E^{2n}_t[h_c])` by translation
   invariance (`fvGibbsExp_effAction`), since `(2n)^4 = 16 n^4`.
2. Finite-size comparison (`abs_center_mean_sub_le`), on ONE link set `TorusLink M` (`M = 2n`):
   `H₁ = effAction g M` and `H₂ = effAction g n ∘ ρ`, where `ρ` restricts a configuration to the
   corner block `[0, n)^4`, identified with `TorusLink n`. Restriction preserves product Haar
   (`measurePreserving_comp_injective`), so `E_{H₂}` is the `n`-torus Gibbs mean. Away from the
   block faces the two actions agree up to a constant (`deep_diff_update`), so their single-link
   conditionals coincide (`b_e = 0`); elsewhere `b_e ≤ 1`. `dobrushin_comparison_gibbsExp`
   (`CanonicalStrongCouplingMixing`) with the general Dobrushin matrix `dobMat` (row sums
   `≤ θ/2`) and the resolvent tail along a block-depth potential gives
   `|E^n[h_c] - E^M[h_c]| ≤ (Σ_s linkOsc h s) · ρ^d / (1 - ρ)` at the block centre `c`.
3. Integrate (`norm_image_sub_le_of_norm_deriv_le_segment'`), using
   `Σ_s linkOsc h s ≤ dobrushinNorm h ≤ θ` and `dobrushinNorm (t h) ≤ dobrushinNorm h`.

No box boundary conditions or DLR equations are needed: the two tori are compared on a common
configuration space.

## Plug-in

`coreSeed_of_uvClaim` / `uniformGap_of_uvClaim`: for `θ < 2` and `17 ε < 1/200` there is
`n₀(r, θ, ε)` such that, for every run and every coarse side `n ≥ n₀`, `UVClaim R r θ ε Llo Lhi n`
alone implies `CoreSeed R` and the cutoff-uniform gap. `UVClaim` is then the only open hypothesis.

## Honesty notes

* `θ₀ = 2` does not depend on `r`. The norm `dobrushinNorm h = |supp h| · Σ linkOsc` is crude:
  for the Wilson density it is about `768 β` (`TwoChainEndpointTarget`), so `θ < 2` is a strongly
  coupled effective theory. This file does not move the difficulty of `UVClaim` (ii).
* `n₀` grows like `r · log(1/(1/200 - δ)) / log(2/θ)` up to logarithmic factors in `r`.

scope: "exploratory_research". classification: formalization of known high-temperature
(Dobrushin) mathematics for a general finite-range SU(2) action.
what_it_does_not_establish:
- Nothing for `θ ≥ 2`.
- Does NOT prove `UVClaim`.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.IRClaimGeneral

open MeasureTheory Filter
open MathIR.YM.CanonicalStrongCouplingMixing
open MathIR.YM.SU2WilsonPhysicalMixingAndGap (Link4D)
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.YM.SU2HaarWeylPushforward (su2Haar)
open NovemberBridge.TwoChainEndpoint

/-! ## Modular arithmetic of the lift -/

theorem val_add_intToFin (K : ℕ) [NeZero K] (a : Fin K) (z : ℤ) :
    (((a + intToFin K z : Fin K) : ℕ) : ℤ) = ((a : ℤ) + z) % K := by
  rw [Fin.val_add]
  simp only [intToFin]
  push_cast
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne K))]
  rw [Int.add_emod_emod]

theorem emod_cases {a K : ℤ} (_hK : 0 < K) (h1 : -K ≤ a) (h2 : a < 2 * K) :
    (0 ≤ a ∧ a < K ∧ a % K = a) ∨ (a < 0 ∧ a % K = a + K) ∨ (K ≤ a ∧ a % K = a - K) := by
  rcases lt_or_ge a 0 with ha | ha
  · right; left
    refine ⟨ha, ?_⟩
    have : (a + K) % K = a + K := Int.emod_eq_of_lt (by omega) (by omega)
    rw [← this, Int.add_emod_right]
  · rcases lt_or_ge a K with hb | hb
    · left; exact ⟨ha, hb, Int.emod_eq_of_lt ha hb⟩
    · right; right
      refine ⟨hb, ?_⟩
      have : (a - K) % K = a - K := Int.emod_eq_of_lt (by omega) (by omega)
      rw [← this, Int.sub_emod_right]

/-- No wrap-around when the shifted coordinate stays in `[0, K)`. -/
theorem val_add_intToFin_of_mem (K : ℕ) [NeZero K] (a : Fin K) (z : ℤ)
    (h0 : 0 ≤ (a : ℤ) + z) (h1 : (a : ℤ) + z < K) :
    (((a + intToFin K z : Fin K) : ℕ) : ℤ) = (a : ℤ) + z := by
  rw [val_add_intToFin, Int.emod_eq_of_lt h0 h1]

/-- A coordinate read deep inside the block `[0, n)` comes from a term whose base coordinate is
at least `r` away from the block faces, without wrap-around. -/
theorem coord_inner {K n r : ℕ} [NeZero K] (hnK : n ≤ K) (a : Fin K) {z : ℤ} (hz : |z| ≤ r)
    {v : ℕ} (hv : ((a + intToFin K z : Fin K) : ℕ) = v) (hv1 : 2 * r + 1 ≤ v)
    (hv2 : v + 2 * r + 2 ≤ n) :
    (a : ℤ) + z = v ∧ r ≤ (a : ℕ) ∧ (a : ℕ) + r < n := by
  have h := val_add_intToFin K a z
  rw [hv] at h
  have hz' := abs_le.mp hz
  have ha := a.isLt
  have hK : (0 : ℤ) < K := by exact_mod_cast NeZero.pos K
  rcases emod_cases (a := (a : ℤ) + z) hK (by omega) (by omega) with
    ⟨_, _, he⟩ | ⟨_, he⟩ | ⟨_, he⟩
  · rw [he] at h
    refine ⟨h.symm, ?_, ?_⟩ <;> omega
  · rw [he] at h; omega
  · rw [he] at h; omega

/-! ## The corner block -/

/-- The corner block `[0, n)^4` of the torus of side `M ≥ n`. -/
def embSite {n M : ℕ} (hnM : n ≤ M) (y : TorusSite n) : TorusSite M :=
  fun μ => Fin.castLE hnM (y μ)

def embLink {n M : ℕ} (hnM : n ≤ M) (z : TorusLink n) : TorusLink M :=
  ⟨embSite hnM z.site, z.dir⟩

theorem embLink_injective {n M : ℕ} (hnM : n ≤ M) : Function.Injective (embLink hnM) := by
  intro z z' h
  have h1 := congrArg TorusLink.site h
  have h2 := congrArg TorusLink.dir h
  refine TorusLink.ext ?_ h2
  funext μ
  have := congrFun h1 μ
  simp only [embLink, embSite] at this
  exact Fin.castLE_injective hnM this

/-- Base sites whose terms (range `r`) do not reach the block faces. -/
def Inner (n r : ℕ) {K : ℕ} (x : TorusSite K) : Prop :=
  ∀ μ, r ≤ (x μ : ℕ) ∧ (x μ : ℕ) + r < n

instance (n r K : ℕ) (x : TorusSite K) : Decidable (Inner n r x) := by
  unfold Inner; infer_instance

/-- Links at depth `≥ 2r+1` inside the block. -/
def Deep (n r : ℕ) {K : ℕ} (e : TorusLink K) : Prop :=
  ∀ μ, 2 * r + 1 ≤ (e.site μ : ℕ) ∧ (e.site μ : ℕ) + 2 * r + 2 ≤ n

instance (n r K : ℕ) (e : TorusLink K) : Decidable (Deep n r e) := by
  unfold Deep; infer_instance

/-- An inner term of the block reads the same links in the `n`-torus and in the `M`-torus. -/
theorem tlink_emb {n M r : ℕ} [NeZero n] [NeZero M] (hnM : n ≤ M) {y : TorusSite n}
    (hy : Inner n r y) {s : Link4D} (hs : ∀ μ, |s.site μ| ≤ (r : ℤ)) :
    tlink M (embSite hnM y) s = embLink hnM (tlink n y s) := by
  refine TorusLink.ext ?_ rfl
  funext μ
  apply Fin.ext
  have hz := abs_le.mp (hs μ)
  have hyμ := hy μ
  have h1 := val_add_intToFin_of_mem M (embSite hnM y μ) (s.site μ)
    (by simp [embSite]; omega) (by simp [embSite]; omega)
  have h2 := val_add_intToFin_of_mem n (y μ) (s.site μ) (by omega) (by omega)
  simp only [tlink, embLink, embSite, Fin.val_castLE] at h1 h2 ⊢
  omega

theorem term_emb {n M r : ℕ} [NeZero n] [NeZero M] (hnM : n ≤ M) {f : LocalObs4D}
    (hf : SuppInBox f r) {y : TorusSite n} (hy : Inner n r y) (ω : TorusLink M → SU2Mat) :
    term f M (embSite hnM y) ω = term f n y (ω ∘ embLink hnM) :=
  f.depends_only _ _ fun s hs => by
    simp only [torusLift_eq, Function.comp_apply]
    rw [tlink_emb hnM hy (hf s hs)]

/-- Terms at non-inner base sites of the `M`-torus do not read deep links. -/
theorem tlink_ne_of_not_inner {n M r : ℕ} [NeZero M] (hnM : n ≤ M) {f : LocalObs4D}
    (hf : SuppInBox f r) {x : TorusSite M} (hx : ¬ Inner n r x) {e : TorusLink M}
    (he : Deep n r e) : ∀ s ∈ f.supp, tlink M x s ≠ e := by
  intro s hs hse
  apply hx
  intro μ
  have hv : ((x μ + intToFin M (s.site μ) : Fin M) : ℕ) = (e.site μ : ℕ) := by
    rw [← hse]; rfl
  have := coord_inner hnM (x μ) (hf s hs μ) hv (he μ).1 (he μ).2
  exact ⟨this.2.1, this.2.2⟩

/-- Terms at non-inner base sites of the `n`-torus do not read deep links. -/
theorem embLink_tlink_ne_of_not_inner {n M r : ℕ} [NeZero n] (hnM : n ≤ M) {f : LocalObs4D}
    (hf : SuppInBox f r) {y : TorusSite n} (hy : ¬ Inner n r y) {e : TorusLink M}
    (he : Deep n r e) : ∀ s ∈ f.supp, embLink hnM (tlink n y s) ≠ e := by
  intro s hs hse
  apply hy
  intro μ
  have hv : ((y μ + intToFin n (s.site μ) : Fin n) : ℕ) = (e.site μ : ℕ) := by
    rw [← hse]; simp [embLink, embSite, tlink]
  have := coord_inner le_rfl (y μ) (hf s hs μ) hv (he μ).1 (he μ).2
  exact ⟨this.2.1, this.2.2⟩

/-- Retraction of a corner-block site of the `M`-torus. -/
def retSite {n M : ℕ} [NeZero n] (x : TorusSite M) : TorusSite n :=
  fun μ => ⟨(x μ : ℕ) % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-- The two actions differ by the non-inner terms only. -/
theorem diff_eq {n M r : ℕ} [NeZero n] [NeZero M] (hnM : n ≤ M) {g : LocalObs4D}
    (hg : SuppInBox g r) (ω : TorusLink M → SU2Mat) :
    effAction g M ω - effAction g n (ω ∘ embLink hnM) =
      (∑ x ∈ Finset.univ.filter (fun x : TorusSite M => ¬ Inner n r x), term g M x ω) -
        ∑ y ∈ Finset.univ.filter (fun y : TorusSite n => ¬ Inner n r y),
          term g n y (ω ∘ embLink hnM) := by
  rw [effAction_eq_sum, effAction_eq_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : TorusSite M => Inner n r x),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : TorusSite n => Inner n r y)]
  have hin : ∑ x ∈ Finset.univ.filter (fun x : TorusSite M => Inner n r x), term g M x ω =
      ∑ y ∈ Finset.univ.filter (fun y : TorusSite n => Inner n r y),
        term g n y (ω ∘ embLink hnM) := by
    symm
    refine Finset.sum_nbij' (embSite hnM) retSite ?_ ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      intro μ
      simpa [embSite] using hy μ
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro μ
      have := hx μ
      simp only [retSite]
      rw [Nat.mod_eq_of_lt (by omega)]
      exact this
    · intro y _
      funext μ
      apply Fin.ext
      simp [retSite, embSite, Nat.mod_eq_of_lt (y μ).isLt]
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      funext μ
      apply Fin.ext
      have := hx μ
      simp only [embSite, retSite, Fin.val_castLE]
      exact Nat.mod_eq_of_lt (by omega)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact (term_emb hnM hg hy ω).symm
  rw [hin]
  ring

/-- **Away from the block faces the two actions agree up to a constant.** -/
theorem deep_diff_update {n M r : ℕ} [NeZero n] [NeZero M] (hnM : n ≤ M) {g : LocalObs4D}
    (hg : SuppInBox g r) {e : TorusLink M} (he : Deep n r e) (ω : TorusLink M → SU2Mat)
    (u : SU2Mat) :
    effAction g M (Function.update ω e u) - effAction g n (Function.update ω e u ∘ embLink hnM) =
      effAction g M ω - effAction g n (ω ∘ embLink hnM) := by
  rw [diff_eq hnM hg, diff_eq hnM hg]
  congr 1
  · refine Finset.sum_congr rfl fun x hx => ?_
    exact term_update_of_not_mem g M x
      (tlink_ne_of_not_inner hnM hg (Finset.mem_filter.mp hx).2 he) ω u
  · refine Finset.sum_congr rfl fun y hy => ?_
    refine g.depends_only _ _ fun s hs => ?_
    simp only [torusLift_eq, Function.comp_apply]
    rw [Function.update_of_ne
      (embLink_tlink_ne_of_not_inner hnM hg (Finset.mem_filter.mp hy).2 he s hs)]

/-! ## Block-depth potential -/

/-- Depth of a coordinate value in the block `[0, n)`. -/
def dep (n a : ℕ) : ℕ := min a (n - 1 - a)

/-- Depth of a link in the block. -/
def phi0 (n : ℕ) {K : ℕ} (e : TorusLink K) : ℕ :=
  min (min (dep n (e.site 0 : ℕ)) (dep n (e.site 1 : ℕ)))
    (min (dep n (e.site 2 : ℕ)) (dep n (e.site 3 : ℕ)))

theorem phi0_le_dep (n : ℕ) {K : ℕ} (e : TorusLink K) (μ : Fin 4) :
    phi0 n e ≤ dep n (e.site μ : ℕ) := by
  unfold phi0
  fin_cases μ <;> simp

theorem dep_lip {n v w k : ℕ} (h1 : v ≤ w + k) (h2 : w ≤ v + k) : dep n v ≤ dep n w + k := by
  unfold dep; omega

theorem dep_le_of_coord {n M r : ℕ} [NeZero M] (hnM : n ≤ M) (a : Fin M) {z z' : ℤ}
    (hz : |z| ≤ r) (hz' : |z'| ≤ r) :
    dep n ((a + intToFin M z : Fin M) : ℕ) ≤ dep n ((a + intToFin M z' : Fin M) : ℕ) + 2 * r := by
  set v := ((a + intToFin M z : Fin M) : ℕ) with hv
  set w := ((a + intToFin M z' : Fin M) : ℕ) with hw'
  by_cases hd : dep n v ≤ 2 * r
  · omega
  · have hv1 : 2 * r + 1 ≤ v := by unfold dep at hd; omega
    have hv2 : v + 2 * r + 2 ≤ n := by unfold dep at hd; omega
    obtain ⟨h1, h2, h3⟩ := coord_inner hnM a hz hv.symm hv1 hv2
    have hz1 := abs_le.mp hz
    have hz2 := abs_le.mp hz'
    have hw := val_add_intToFin_of_mem M a z' (by omega) (by omega)
    rw [← hw'] at hw
    have l1 : v ≤ w + 2 * r := by omega
    have l2 : w ≤ v + 2 * r := by omega
    exact dep_lip l1 l2

/-- Along a nonzero Dobrushin entry, the block depth drops by at most `2r`. -/
theorem phi0_le_of_dobMat_ne {n M r : ℕ} [NeZero M] (hnM : n ≤ M) {g : LocalObs4D}
    (hg : SuppInBox g r) {e e' : TorusLink M} (hC : dobMat g M e e' ≠ 0) :
    phi0 n e ≤ phi0 n e' + 2 * r := by
  classical
  unfold dobMat at hC
  split_ifs at hC with heq
  · exact absurd rfl hC
  obtain ⟨x, hx, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hC)
  obtain ⟨s, hs, hse⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).2
  obtain ⟨s', hs', hse'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxne
  have hse'' := (Finset.mem_filter.mp hs').2
  have hcoord : ∀ μ, dep n (e.site μ : ℕ) ≤ dep n (e'.site μ : ℕ) + 2 * r := by
    intro μ
    rw [← hse, ← hse'']
    exact dep_le_of_coord hnM (x μ) (hg s hs μ) (hg s' (Finset.mem_filter.mp hs').1 μ)
  have h0 := hcoord 0
  have h1 := hcoord 1
  have h2 := hcoord 2
  have h3 := hcoord 3
  unfold phi0
  omega

/-- The scaled potential. -/
def phi (n r : ℕ) {K : ℕ} (e : TorusLink K) : ℕ := phi0 n e / (2 * r + 1)

theorem phi_le_of_dobMat_ne {n M r : ℕ} [NeZero M] (hnM : n ≤ M) {g : LocalObs4D}
    (hg : SuppInBox g r) {e e' : TorusLink M} (hC : dobMat g M e e' ≠ 0) :
    phi n r e ≤ phi n r e' + 1 := by
  have h := phi0_le_of_dobMat_ne hnM hg hC
  unfold phi
  rw [← Nat.add_div_right _ (by omega : 0 < 2 * r + 1)]
  exact Nat.div_le_div_right (by omega)

theorem phi_eq_zero_of_not_deep {n r K : ℕ} {e : TorusLink K} (he : ¬ Deep n r e) :
    phi n r e = 0 := by
  unfold phi
  apply Nat.div_eq_of_lt
  unfold Deep at he
  push Not at he
  obtain ⟨μ, hμ⟩ := he
  have := phi0_le_dep n e μ
  unfold dep at this
  by_cases h1 : 2 * r + 1 ≤ (e.site μ : ℕ)
  · have := hμ h1; omega
  · omega

/-- The block centre. -/
def cSite (n : ℕ) [NeZero n] : TorusSite n :=
  fun _ => ⟨n / 2, Nat.div_lt_self (NeZero.pos n) (by norm_num)⟩

theorem cSite_inner {n r : ℕ} [NeZero n] (hn : 2 * r + 2 ≤ n) : Inner n r (cSite n) := by
  intro μ
  simp only [cSite]
  omega

/-- Links read by the centre term are at block depth `≥ ⌊n/2⌋ - r - 1`. -/
theorem phi0_center {n M r : ℕ} [NeZero n] [NeZero M] (hnM : n ≤ M) (hn : 2 * r + 2 ≤ n)
    {f : LocalObs4D} (hf : SuppInBox f r) {s : Link4D} (hs : s ∈ f.supp) :
    n / 2 - r - 1 ≤ phi0 n (tlink M (embSite hnM (cSite n)) s) := by
  have hc : ∀ μ, n / 2 - r - 1 ≤ dep n ((tlink M (embSite hnM (cSite n)) s).site μ : ℕ) := by
    intro μ
    have hz := abs_le.mp (hf s hs μ)
    have hval : ((embSite hnM (cSite n) μ : Fin M) : ℕ) = n / 2 := by simp [embSite, cSite]
    have h := val_add_intToFin_of_mem M (embSite hnM (cSite n) μ) (s.site μ)
      (by rw [hval]; omega) (by rw [hval]; omega)
    rw [hval] at h
    show n / 2 - r - 1 ≤ dep n ((embSite hnM (cSite n) μ + intToFin M (s.site μ) : Fin M) : ℕ)
    unfold dep
    omega
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  unfold phi0
  omega

/-! ## Finite-size comparison -/

instance (M : ℕ) [NeZero M] : Nonempty (TorusLink M) := ⟨⟨fun _ => 0, 0⟩⟩

theorem boltzmannTV_le_one {U V : SU2Mat → ℝ} (hU : Continuous U) (hV : Continuous V) :
    boltzmannTV su2Haar U V ≤ 1 := by
  obtain ⟨mU, MU, hUM⟩ := continuous_exists_bounds hU
  obtain ⟨mV, MV, hVM⟩ := continuous_exists_bounds hV
  set Δ := 2 * (|mU| + |MU| + |mV| + |MV|)
  have hΔ : 0 ≤ Δ := by positivity
  have hosc : ∀ x, (0 : ℝ) - Δ / 2 ≤ U x - V x ∧ U x - V x ≤ 0 + Δ / 2 := by
    intro x
    have a1 := hUM x
    have a2 := hVM x
    constructor <;> linarith [le_abs_self mU, neg_abs_le mU, le_abs_self MU, neg_abs_le MU,
      le_abs_self mV, neg_abs_le mV, le_abs_self MV, neg_abs_le MV]
  exact (boltzmann_tv_le_tanh_quarter_osc su2Haar hΔ hU.aestronglyMeasurable
    (fun x => (hUM x).1) (fun x => (hUM x).2) hV.aestronglyMeasurable
    (fun x => (hVM x).1) (fun x => (hVM x).2) hosc).trans (Real.tanh_lt_one _).le

/-- **Finite-size comparison of the centre mean.** For a general local action `g` of range
`≤ r` with `dobrushinNorm g ≤ θ < 2`, the means of a local observable `f` (range `≤ r`) at the
block centre on the tori of sides `n ≤ M` differ by at most `(Σ linkOsc f) ρ^d / (1-ρ)`. -/
theorem abs_center_mean_sub_le {r n M : ℕ} [NeZero n] [NeZero M] (hnM : n ≤ M)
    (hn : 2 * r + 2 ≤ n) {g f : LocalObs4D} (hg : SuppInBox g r) (hf : SuppInBox f r)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ < 2) (hgθ : dobrushinNorm g ≤ θ) :
    |fvGibbsExp (effAction g n) (term f n (cSite n)) -
        fvGibbsExp (effAction g M) (term f M (embSite hnM (cSite n)))| ≤
      (∑ s ∈ f.supp, linkOsc f s) * ((θ / 2) ^ ((n / 2 - r - 1) / (2 * r + 1)) / (1 - θ / 2)) := by
  classical
  set ρ : ℝ := θ / 2 with hρ
  set d : ℕ := (n / 2 - r - 1) / (2 * r + 1)
  set T : ℝ := ρ ^ d / (1 - ρ)
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have hT : 0 ≤ T := div_nonneg (pow_nonneg hρ0 _) (by linarith)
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
  -- Dobrushin data for `H₁`.
  set C := dobMat g M
  have hrow : ∀ i, ∑ j, C i j ≤ ρ := fun i =>
    (dobMat_row_sum_le g M i).trans (by rw [hρ]; linarith)
  have hDob : ∀ e e' ω ω', (∀ x, x ≠ e' → ω x = ω' x) → heatBathTV H₁ e ω ω' ≤ C e e' :=
    fun e e' ω ω' h => heatBathTV_le_dobMat g M e e' ω ω' h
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
  have hcmp := dobrushin_comparison_gibbsExp hH₁ hH₂ (dobMat_nonneg g M) (dobMat_diag g M)
    hρ0 hρ1 hrow hDob hb hb_tv hF
  rw [hE₂] at hcmp
  rw [abs_sub_comm]
  refine hcmp.trans ?_
  -- Bound the comparison sum.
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
          (resolvent_potential_tail_le (phi n r) (dobMat_nonneg g M) hρ0 hρ1 hrow
            (fun i j h => phi_le_of_dobMat_ne hnM hg h) (tlink M cM s) d)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rw [phi_eq_zero_of_not_deep hj]
          omega
        · intro j _ _
          exact resolvent_nonneg (dobMat_nonneg g M) _ _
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

/-! ## Integration: the explicit deficit bound -/

theorem effZ_eq (h : LocalObs4D) (N : ℕ) [NeZero N] :
    effZ h N = fvGibbsZ (fun ω => (1 : ℝ) * effAction h N ω) := by
  simp [effZ]

theorem smul_effAction_eq (t : ℝ) (h : LocalObs4D) (N : ℕ) [NeZero N] :
    (fun ω => t * effAction h N ω) = effAction (smulObs t h) N := by
  funext ω; rw [effAction_smulObs]

/-- **Explicit IR bound.** For `0 ≤ θ < 2`, `n ≥ 2r+2`, every local density `h` of range `≤ r`
with `dobrushinNorm h ≤ θ` has
`effDeficit h n ≤ 16 n^4 θ ρ^d/(1-ρ)`, `ρ = θ/2`, `d = (⌊n/2⌋ - r - 1)/(2r+1)`. -/
theorem effDeficit_le_explicit {r n : ℕ} [NeZero n] [NeZero (2 * n)] (hn : 2 * r + 2 ≤ n)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ < 2) {h : LocalObs4D} (hr : SuppInBox h r)
    (hθ : dobrushinNorm h ≤ θ) :
    effDeficit h n ≤
      16 * (n : ℝ) ^ 4 * θ * ((θ / 2) ^ ((n / 2 - r - 1) / (2 * r + 1)) / (1 - θ / 2)) := by
  set T : ℝ := (θ / 2) ^ ((n / 2 - r - 1) / (2 * r + 1)) / (1 - θ / 2)
  have hT : 0 ≤ T := div_nonneg (pow_nonneg (by positivity) _) (by linarith)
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
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖φ' t‖ ≤ 16 * (n : ℝ) ^ 4 * θ * T := by
    intro t ht
    have hg : SuppInBox (smulObs t h) r := suppInBox_smulObs t h r hr
    have hgθ : dobrushinNorm (smulObs t h) ≤ θ :=
      (dobrushinNorm_smulObs_le ht.1 ht.2.le h).trans hθ
    have e1 : fvGibbsExp (fun ω => t * A₁ ω) A₁ =
        (n : ℝ) ^ 4 * fvGibbsExp (effAction (smulObs t h) n) (term h n (cSite n)) := by
      rw [smul_effAction_eq]
      exact fvGibbsExp_effAction _ _ n _
    have e2 : fvGibbsExp (fun ω => t * A₂ ω) A₂ =
        ((2 * n : ℕ) : ℝ) ^ 4 * fvGibbsExp (effAction (smulObs t h) (2 * n))
          (term h (2 * n) (embSite hnM (cSite n))) := by
      rw [smul_effAction_eq]
      exact fvGibbsExp_effAction _ _ (2 * n) _
    have hcmp := abs_center_mean_sub_le hnM hn hg hr hθ0 hθ2 hgθ (f := h)
    have hL := (sum_linkOsc_le_dobrushinNorm h).trans hθ
    have hφ' : φ' t = 16 * (n : ℝ) ^ 4 *
        (fvGibbsExp (effAction (smulObs t h) n) (term h n (cSite n)) -
          fvGibbsExp (effAction (smulObs t h) (2 * n)) (term h (2 * n) (embSite hnM (cSite n)))) := by
      simp only [φ']
      rw [e1, e2]
      push_cast; ring
    rw [Real.norm_eq_abs, hφ', abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 16 * (n : ℝ) ^ 4)]
    have := mul_le_mul_of_nonneg_left (hcmp.trans (mul_le_mul_of_nonneg_right hL hT))
      (by positivity : (0 : ℝ) ≤ 16 * (n : ℝ) ^ 4)
    calc _ ≤ 16 * (n : ℝ) ^ 4 * (θ * T) := this
      _ = _ := by ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ => (hderiv t).hasDerivWithinAt) hbound 1 ⟨zero_le_one, le_rfl⟩
  have h0 : φ 0 = 0 := by simp only [φ, fvGibbsZ_zero_mul]; simp
  have h1 : φ 1 = effDeficit h n := by
    rw [effDeficit, effZ_eq, effZ_eq]
  rw [h0, sub_zero, h1, Real.norm_eq_abs, sub_zero, mul_one] at hmvt
  exact (le_abs_self _).trans hmvt

/-! ## The IR claim -/

private theorem poly_le (k : ℕ) : ((k : ℝ) + 2) ^ 4 ≤ 16 * (k : ℝ) ^ 4 + 256 := by
  rcases lt_or_ge k 2 with hk | hk
  · interval_cases k <;> norm_num
  · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have : (k : ℝ) + 2 ≤ 2 * k := by linarith
    have := pow_le_pow_left₀ (by positivity) this 4
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ k) 4]

/-- **IR claim, eventual form.** For every range `r`, every `θ < 2` and every `δ < 1/200` there is
`n₀` such that `IRClaim r θ δ n` holds for every coarse side `n ≥ n₀`. -/
theorem irClaim_eventually (r : ℕ) {θ δ : ℝ} (hθ2 : θ < 2) (hδ : δ < 1 / 200) :
    ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n] [NeZero (2 * n)], n₀ ≤ n → IRClaim r θ δ n := by
  rcases lt_or_ge θ 0 with hθneg | hθ0
  · refine ⟨0, fun n _ _ _ h _ hθ => ?_⟩
    exact absurd (hθ.trans hθneg.le) (not_le.mpr (by linarith [dobrushinNorm_nonneg h]))
  set ρ : ℝ := θ / 2 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  set R : ℕ := 2 * r + 1
  have hR : 0 < R := by omega
  set K : ℝ := 16 * (2 * (R : ℝ)) ^ 4 * θ / (1 - ρ)
  have hK : 0 ≤ K := div_nonneg (by positivity) (by linarith)
  set B : ℕ → ℝ := fun k => K * (((k : ℝ) + 2) ^ 4 * ρ ^ k)
  have hBle : ∀ k, B k ≤ K * (16 * ((k : ℝ) ^ 4 * ρ ^ k) + 256 * ρ ^ k) := by
    intro k
    have := mul_le_mul_of_nonneg_right (poly_le k) (pow_nonneg hρ0 k)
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
  refine ⟨2 * (k₀ * R + r + 1) + 2 * r + 2, fun n _ _ hn h hr hθ => ?_⟩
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
  have hexp := effDeficit_le_explicit hn2 hθ0 hθ2 hr hθ
  have hBd := hk₀ d hdk
  refine hexp.trans (le_trans ?_ hBd)
  simp only [B, K]
  have hn4 : (n : ℝ) ^ 4 ≤ (2 * R) ^ 4 * ((d : ℝ) + 2) ^ 4 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hnd 4
  have hq : 0 ≤ ρ ^ d / (1 - ρ) := div_nonneg (pow_nonneg hρ0 _) (by linarith)
  have hd' : (n / 2 - r - 1) / (2 * r + 1) = d := rfl
  rw [hd', ← hρ]
  calc 16 * (n : ℝ) ^ 4 * θ * (ρ ^ d / (1 - ρ))
      = 16 * θ * (ρ ^ d / (1 - ρ)) * (n : ℝ) ^ 4 := by ring
    _ ≤ 16 * θ * (ρ ^ d / (1 - ρ)) * ((2 * R) ^ 4 * ((d : ℝ) + 2) ^ 4) :=
        mul_le_mul_of_nonneg_left hn4 (by positivity)
    _ = 16 * (2 * (R : ℝ)) ^ 4 * θ / (1 - ρ) * (((d : ℝ) + 2) ^ 4 * ρ ^ d) := by
        field_simp

/-! ## Plug-in: `UVClaim` is the only open hypothesis -/

/-- **UV claim ⇒ core seed.** For `θ < 2` and `17 ε < 1/200` there is a coarse side `n₀` such
that, along any run, `UVClaim` at any `n ≥ n₀` implies `CoreSeed`. -/
theorem coreSeed_of_uvClaim (R : Run) (r : ℕ) {θ ε : ℝ} (hθ : θ < 2)
    (hε : 17 * ε < 1 / 200) :
    ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n] [NeZero (2 * n)], n₀ ≤ n → ∀ Llo Lhi : ℝ,
      UVClaim R r θ ε Llo Lhi n → CoreSeed R := by
  obtain ⟨n₀, hn₀⟩ := irClaim_eventually r hθ hε
  refine ⟨max n₀ 2, fun n _ _ hn Llo Lhi hUV => ?_⟩
  exact coreSeed_of_two_chains R (le_of_max_le_right hn) le_rfl hUV
    (hn₀ n (le_of_max_le_left hn))

open MathIR.YM.CanonicalTransferOperatorVacuum MathIR.YM.SU2PhysicalTransferEigenbasis
  MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward in
/-- **UV claim ⇒ gap uniform in the cutoff**, with the IR claim discharged. -/
theorem uniformGap_of_uvClaim (R : Run) (r : ℕ) {θ ε : ℝ} (hθ : θ < 2)
    (hε : 17 * ε < 1 / 200) :
    ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n] [NeZero (2 * n)], n₀ ≤ n → ∀ Llo Lhi : ℝ,
      UVClaim R r θ ε Llo Lhi n →
      ∃ Lphys : ℝ, 0 < Lphys ∧ ∀ᶠ N in atTop, ∃ L : ℕ, 2 ≤ L ∧ ∃ hβ : 0 ≤ R.β N,
        ∀ (l : ℕ) [NeZero l], L ≤ l →
          ∀ V : PrincipalEigenpair (spatialTorus3D l) (R.β N),
            ∀ k : physPosIdx (spatialTorus3D l) hβ, k ≠ physZeroIdx (spatialTorus3D l) hβ V →
              Real.log 2 / Lphys ≤ physExcitationEnergy (spatialTorus3D l) hβ V k / R.a N := by
  obtain ⟨n₀, hn₀⟩ := coreSeed_of_uvClaim R r hθ hε
  exact ⟨n₀, fun n _ _ hn Llo Lhi hUV => uniformGap_of_coreSeed R (hn₀ n hn Llo Lhi hUV)⟩

end NovemberBridge.IRClaimGeneral

end

#print axioms NovemberBridge.IRClaimGeneral.abs_center_mean_sub_le
#print axioms NovemberBridge.IRClaimGeneral.effDeficit_le_explicit
#print axioms NovemberBridge.IRClaimGeneral.irClaim_eventually
#print axioms NovemberBridge.IRClaimGeneral.coreSeed_of_uvClaim
#print axioms NovemberBridge.IRClaimGeneral.uniformGap_of_uvClaim
