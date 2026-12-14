import NovemberBridge.BidirectionalLoopTarget
import NovemberBridge.ReverseMiddleArrow

/-! # Two-sided (bidirectional) three-region loop

Definitions and open Props are in `NovemberBridge.BidirectionalLoopTarget`.

## (a) Squeeze (proved, abstract)

On a complete lattice, for monotone `F` (forward turn, upper bounds) and `G` (reverse turn,
lower bounds) and a true value `x`:

* `le_gfp_of_upperSound`: `UpperSound F x ⇒ x ≤ gfp F`. `lfp_le_of_lowerSound`:
  `LowerSound G x ⇒ lfp G ≤ x` (Tarski: `OrderHom.le_gfp`, `OrderHom.lfp_le`).
* `squeeze`: if moreover `gfp F ≤ lfp G`, then `x = gfp F = lfp G`. `squeeze_unique`: every
  value sound for both is that one. No induction is started from either end.
* `lfp_le_gfp_of_sound`: consistency filter. If some `x` is sound for both, `lfp G ≤ gfp F`;
  so `gfp F < lfp G` means the two propagations are incompatible.
* A fixed point of the turn (`H x = x`, the loop closes at `x`) is sound both ways
  (`upperSound_of_fixed`, `lowerSound_of_fixed`), hence `lfp H ≤ x ≤ gfp H`
  (`fixed_mem_lfp_gfp`); `squeeze_single`: if `gfp H ≤ lfp H` the fixed point is unique.
* Contraction on `ℝ` (Banach form, no monotonicity needed): `le_of_upperSound_contraction`,
  `ge_of_lowerSound_contraction`, `squeeze_contraction`: with Lipschitz constants `< 1` and fixed
  points `p` (forward) and `q` (backward), sound propagation gives `q ≤ x ≤ p`, and `p ≤ q`
  determines `x = p = q`.
* `concreteHolonomy_lipschitz`: the concrete turn `κ ↦ 1/200 - δ + 17 · fUV (fB κ)` is
  `17 c`-Lipschitz when `fUV ∘ fB` is `c`-Lipschitz. So it is a contraction iff the RG part
  contracts by better than `1/17`.

**Non-vacuity filters.** `flat_no_squeeze`: the flat turn (`id`) is sound at every `x`, but
`gfp id = ⊤`, `lfp id = ⊥`, so on a nontrivial lattice the meeting condition fails: the squeeze
says nothing. `upperSound_const_iff`, `gfp_const`, `lfp_const`: a constant turn `p` is sound iff
`x ≤ p` already; then the squeeze only restates its hypotheses. The content of a squeeze is in
the soundness of non-constant legs, not in the order theory.

## (b) Two-ended continuity (proved)

* `all_of_two_ends`: `P` on `[0, β₁]`, `P` on `[β₂, ∞)`, and one step `δ₀ > 0` used only from
  couplings in `[β₁, β₂]` to couplings `≤ β₂` ⇒ `P` on `[0, ∞)`. `all_of_overlap`: if
  `β₂ ≤ β₁` no step is needed.
* `goodB_budget_strongEnd`: grounded strong end. On `[0, firstCrossing 4 κ]` the side-4 cube
  has deficit `≤ κ`, so `GoodB (budget Λ) κ` holds there whenever `4 ≤ Λ`.
* `goodB_all_of_two_ends_arrow`: monotone budget, proved Lipschitz feedback, sharp IR, margin;
  low end on `[0, β₁]`, high end on `[β₂, ∞)`, and the reverse arrow **only on `[β₁, β₂]`** ⇒
  `GoodB (budget Λ) κs` on `[0, ∞)`.
* `goodB_all_of_weakBase_twoLoop`: the same with the two-loop cap, the grounded strong end
  (`β₁ = firstCrossing 4 κs`) and the open `WeakCouplingBaseTwoLoop`.

**What (b) buys.** Compared with `ReverseMiddle.bootstrap_budget_of_reverseMiddleArrow`, the
reverse arrow is needed on one compact interval `[firstCrossing 4 κs, β₂]` instead of on
`[0, ∞)`, with one step `δ₀` and finitely many turns. The price is the weak-end hypothesis,
which (c) shows is not a perturbative base case.

## (c) Weak-coupling base case (proved negative result + target)

* `no_weakCoupling_base_fixedSide`: for every `Lmax` there is `β₀` with
  `1/200 < cubeDeficit L β` for all `β ≥ β₀` and all `2 ≤ L ≤ Lmax`
  (from `fixedSideDivergence`). `not_goodB_of_bounded_sides`,
  `no_weakCoupling_base_constBudget`: so no admissibility with bounded sides has a weak-coupling
  base at any `κ ≤ 1/200`.
* `weakBase_forces_unbounded_budget`: a weak-coupling base `∀ β ≥ β₂, GoodB (budget Λ) κ β`
  with `κ ≤ 1/200` forces `Λ` to be unbounded on `[β₂, ∞)`.
* `twoLoopCap_eventually_gt`, `twoLoopCap_unbounded`: the two-loop cap passes this filter
  (`twoLoopRate β ≥ exp((57π²/1331) β)`, `exp_le_twoLoopRate`).
* `goodB_of_rcAt`, `weakBase_of_rcAlongCap`: the renormalisation condition along the cap
  implies the weak-coupling base. `rcTarget_clause_iff`: the clause inside main's
  `WilsonCubeSeedRCTarget.RCTarget` is `RCAt` with `Adm β L := L ≤ l ∧ a L ≤ ℓ`. The converse
  `GoodB ⇒ RCAt` is not claimed: it would need monotonicity of `cubeDeficit L` in `β`.

Verdict: at fixed side the weak-coupling base case is false (theorem). Along the two-loop cap it
is an open crossover statement (`WeakCouplingBaseTwoLoop`), implied by `RCAlongCap`.

scope: "exploratory_research". classification: proved abstract lemmas + proved obstruction +
composition with open Props.
what_it_does_not_establish:
- Does NOT prove `WeakCouplingBaseTwoLoop`, `RCAlongCap` or `ReverseMiddleArrowOn`.
- Does NOT prove soundness of any concrete leg as a bound-propagation map.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.Bidirectional

open Filter Topology
open MathIR.YM.SU2WilsonBoxPurity MathIR.YM.CanonicalStrongCouplingMixing
open MathIR.YM.SU2WilsonCubeDeficitSchedule
open NovemberBridge.TwoChainEndpoint NovemberBridge.ThreeRegionLoop NovemberBridge.ReverseMiddle
open NovemberBridge.IRSharp NovemberBridge.TwoLoopBudget

/-! ## (a) Squeeze on a complete lattice -/

section Lattice

variable {α : Type*} [CompleteLattice α]

theorem loopHolonomyHom_apply (fB fUV fA fIR : α →o α) (x : α) :
    loopHolonomyHom fB fUV fA fIR x = fIR (fA (fUV (fB x))) := rfl

theorem backwardHolonomyHom_apply (gIR gA gUV gB : α →o α) (x : α) :
    backwardHolonomyHom gIR gA gUV gB x = gB (gUV (gA (gIR x))) := rfl

/-- Sound upper propagation: `x ≤ gfp F`. -/
theorem le_gfp_of_upperSound {F : α →o α} {x : α} (h : UpperSound F x) : x ≤ F.gfp :=
  F.le_gfp (h x le_rfl)

/-- Sound lower propagation: `lfp G ≤ x`. -/
theorem lfp_le_of_lowerSound {G : α →o α} {x : α} (h : LowerSound G x) : G.lfp ≤ x :=
  G.lfp_le (h x le_rfl)

/-- Consistency filter: a value sound for both forces `lfp G ≤ gfp F`. -/
theorem lfp_le_gfp_of_sound {F G : α →o α} {x : α} (hF : UpperSound F x)
    (hG : LowerSound G x) : G.lfp ≤ F.gfp :=
  (lfp_le_of_lowerSound hG).trans (le_gfp_of_upperSound hF)

/-- **Squeeze.** Sound forward and backward propagation that meet determine the value. -/
theorem squeeze {F G : α →o α} {x : α} (hF : UpperSound F x) (hG : LowerSound G x)
    (hmeet : F.gfp ≤ G.lfp) : x = F.gfp ∧ x = G.lfp := by
  have h1 := le_gfp_of_upperSound hF
  have h2 := lfp_le_of_lowerSound hG
  exact ⟨le_antisymm h1 (hmeet.trans h2), le_antisymm (h1.trans hmeet) h2⟩

/-- Under the meeting condition, every value sound for both propagations is the same. -/
theorem squeeze_unique {F G : α →o α} (hmeet : F.gfp ≤ G.lfp) {x y : α}
    (hFx : UpperSound F x) (hGx : LowerSound G x) (hFy : UpperSound F y)
    (hGy : LowerSound G y) : x = y :=
  (squeeze hFx hGx hmeet).1.trans (squeeze hFy hGy hmeet).1.symm

/-- A fixed point of a monotone turn is sound for upper propagation. -/
theorem upperSound_of_fixed {H : α →o α} {x : α} (hx : H x = x) : UpperSound H x :=
  fun u hu => calc x = H x := hx.symm
    _ ≤ H u := H.mono hu

/-- A fixed point of a monotone turn is sound for lower propagation. -/
theorem lowerSound_of_fixed {H : α →o α} {x : α} (hx : H x = x) : LowerSound H x :=
  fun l hl => calc H l ≤ H x := H.mono hl
    _ = x := hx

/-- Tarski: a closing value of the loop lies between `lfp` and `gfp` of the turn. -/
theorem fixed_mem_lfp_gfp {H : α →o α} {x : α} (hx : H x = x) : H.lfp ≤ x ∧ x ≤ H.gfp :=
  ⟨OrderHom.lfp_le_fixed H hx, le_gfp_of_upperSound (upperSound_of_fixed hx)⟩

/-- One turn, both directions: if `gfp H ≤ lfp H` the closing value is unique. -/
theorem squeeze_single {H : α →o α} (hmeet : H.gfp ≤ H.lfp) {x : α} (hx : H x = x) :
    x = H.lfp :=
  (squeeze (upperSound_of_fixed hx) (lowerSound_of_fixed hx) hmeet).2

/-! ### Non-vacuity filters -/

theorem gfp_id : (OrderHom.id : α →o α).gfp = ⊤ :=
  top_unique ((OrderHom.id : α →o α).le_gfp (le_refl (⊤ : α)))

theorem lfp_id : (OrderHom.id : α →o α).lfp = ⊥ :=
  bot_unique ((OrderHom.id : α →o α).lfp_le (le_refl (⊥ : α)))

theorem upperSound_id (x : α) : UpperSound (OrderHom.id : α →o α) x := fun _ h => h

theorem lowerSound_id (x : α) : LowerSound (OrderHom.id : α →o α) x := fun _ h => h

/-- **Flat loop: no squeeze.** The identity turn is sound everywhere, but its meeting condition
`⊤ ≤ ⊥` fails on any nontrivial lattice. -/
theorem flat_no_squeeze [Nontrivial α] :
    ¬ ((OrderHom.id : α →o α).gfp ≤ (OrderHom.id : α →o α).lfp) := by
  rw [gfp_id, lfp_id]
  exact fun h => top_ne_bot (le_bot_iff.mp h)

/-- A constant turn is sound iff the bound is already known. -/
theorem upperSound_const_iff (p x : α) : UpperSound (OrderHom.const α p) x ↔ x ≤ p :=
  ⟨fun h => h x le_rfl, fun h _ _ => h⟩

theorem lowerSound_const_iff (q x : α) : LowerSound (OrderHom.const α q) x ↔ q ≤ x :=
  ⟨fun h => h x le_rfl, fun h _ _ => h⟩

theorem gfp_const (p : α) : (OrderHom.const α p).gfp = p :=
  le_antisymm (OrderHom.gfp_le _ fun _ hb => hb) (OrderHom.le_gfp _ le_rfl)

theorem lfp_const (p : α) : (OrderHom.const α p).lfp = p :=
  le_antisymm (OrderHom.lfp_le _ le_rfl) (OrderHom.le_lfp _ fun _ hb => hb)

end Lattice

/-- Composite of monotone legs is monotone (real-valued `ThreeRegionLoop.loopHolonomy`). -/
theorem loopHolonomy_monotone {fB fUV fA fIR : ℝ → ℝ} (h1 : Monotone fB) (h2 : Monotone fUV)
    (h3 : Monotone fA) (h4 : Monotone fIR) : Monotone (loopHolonomy fB fUV fA fIR) :=
  fun _ _ hab => h4 (h3 (h2 (h1 hab)))

/-! ### Contraction (Banach) form on `ℝ` -/

/-- Sound upper propagation by a contraction with fixed point `p` gives `x ≤ p`. -/
theorem le_of_upperSound_contraction {F : ℝ → ℝ} {c p x : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hLip : ∀ u v, |F u - F v| ≤ c * |u - v|) (hp : F p = p) (hS : UpperSound F x) : x ≤ p := by
  have hiter : ∀ k : ℕ, x ≤ F^[k] x := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact hS _ ih
  have hdist : ∀ k : ℕ, |F^[k] x - p| ≤ c ^ k * |x - p| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      calc |F (F^[k] x) - p| = |F (F^[k] x) - F p| := by rw [hp]
        _ ≤ c * |F^[k] x - p| := hLip _ _
        _ ≤ c * (c ^ k * |x - p|) := mul_le_mul_of_nonneg_left ih hc0
        _ = c ^ (k + 1) * |x - p| := by ring
  have hb : ∀ k : ℕ, x ≤ p + c ^ k * |x - p| := fun k => by
    have h1 := hiter k
    have h2 := le_abs_self (F^[k] x - p)
    linarith [hdist k]
  have ht : Tendsto (fun k : ℕ => p + c ^ k * |x - p|) atTop (𝓝 (p + 0 * |x - p|)) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const _)
  have := ge_of_tendsto' ht hb
  simpa using this

/-- Sound lower propagation by a contraction with fixed point `q` gives `q ≤ x`. -/
theorem ge_of_lowerSound_contraction {G : ℝ → ℝ} {c q x : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hLip : ∀ u v, |G u - G v| ≤ c * |u - v|) (hq : G q = q) (hS : LowerSound G x) : q ≤ x := by
  have hLip' : ∀ u v, |(fun w => -G (-w)) u - (fun w => -G (-w)) v| ≤ c * |u - v| := by
    intro u v
    have := hLip (-u) (-v)
    rw [show -G (-u) - -G (-v) = -(G (-u) - G (-v)) by ring, abs_neg]
    rwa [show -u - -v = -(u - v) by ring, abs_neg] at this
  have hS' : UpperSound (fun w => -G (-w)) (-x) := by
    intro u hu
    have := hS (-u) (by linarith)
    simp only
    linarith
  have := le_of_upperSound_contraction hc0 hc1 hLip' (p := -q) (by simp [hq]) hS'
  linarith

/-- **Squeeze, contraction form.** Forward fixed point `p`, backward fixed point `q`:
sound propagation gives `q ≤ x ≤ p`; if `p ≤ q`, then `x = p = q`. -/
theorem squeeze_contraction {F G : ℝ → ℝ} {c c' p q x : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hc0' : 0 ≤ c') (hc1' : c' < 1) (hF : ∀ u v, |F u - F v| ≤ c * |u - v|)
    (hG : ∀ u v, |G u - G v| ≤ c' * |u - v|) (hp : F p = p) (hq : G q = q)
    (hSF : UpperSound F x) (hSG : LowerSound G x) :
    q ≤ x ∧ x ≤ p ∧ (p ≤ q → x = p ∧ x = q) := by
  have h1 := le_of_upperSound_contraction hc0 hc1 hF hp hSF
  have h2 := ge_of_lowerSound_contraction hc0' hc1' hG hq hSG
  exact ⟨h2, h1, fun h => ⟨by linarith, by linarith⟩⟩

/-- The concrete turn `κ ↦ 1/200 - δ + 17 · fUV (fB κ)` is `17 c`-Lipschitz if `fUV ∘ fB` is
`c`-Lipschitz. -/
theorem concreteHolonomy_lipschitz {fB fUV : ℝ → ℝ} {c δ : ℝ}
    (hg : ∀ u v, |fUV (fB u) - fUV (fB v)| ≤ c * |u - v|) (u v : ℝ) :
    |loopHolonomy fB fUV id (fun ε => 1/200 - δ + 17 * ε) u -
        loopHolonomy fB fUV id (fun ε => 1/200 - δ + 17 * ε) v| ≤ 17 * c * |u - v| := by
  unfold loopHolonomy
  simp only [id]
  rw [show 1/200 - δ + 17 * fUV (fB u) - (1/200 - δ + 17 * fUV (fB v)) =
      17 * (fUV (fB u) - fUV (fB v)) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 17)]
  linarith [hg u v]

/-! ## (b) Two-ended continuity in β -/

/-- **Two ends plus a step on the gap.** -/
theorem all_of_two_ends {P : ℝ → Prop} {β₁ β₂ δ₀ : ℝ} (hβ₁ : 0 ≤ β₁) (hδ₀ : 0 < δ₀)
    (hlow : ∀ β, 0 ≤ β → β ≤ β₁ → P β) (hhigh : ∀ β, β₂ ≤ β → P β)
    (hstep : ∀ c, β₁ ≤ c → c ≤ β₂ → P c → ∀ b, c ≤ b → b ≤ c + δ₀ → b ≤ β₂ → P b) :
    ∀ β, 0 ≤ β → P β := by
  intro β hβ
  rcases le_or_gt β₂ β with h | h
  · exact hhigh β h
  have key : ∀ k : ℕ, ∀ b, 0 ≤ b → b ≤ β₁ + k * δ₀ → b ≤ β₂ → P b := by
    intro k
    induction k with
    | zero =>
      intro b hb0 hb _
      simp only [Nat.cast_zero, zero_mul, add_zero] at hb
      exact hlow b hb0 hb
    | succ k ih =>
      intro b hb0 hbk hb2
      by_cases hk : b ≤ β₁ + k * δ₀
      · exact ih b hb0 hk hb2
      · have hk' := not_le.mp hk
        have hkδ : (0:ℝ) ≤ k * δ₀ := by positivity
        have hc0 : 0 ≤ β₁ + k * δ₀ := by linarith
        have hc2 : β₁ + k * δ₀ ≤ β₂ := by linarith
        refine hstep _ (by linarith) hc2 (ih _ hc0 le_rfl hc2) b hk'.le ?_ hb2
        push_cast at hbk
        linarith
  obtain ⟨k, hk⟩ := exists_nat_ge ((β - β₁) / δ₀)
  rw [div_le_iff₀ hδ₀] at hk
  exact key k β hβ (by linarith) h.le

/-- If the two ends overlap, no step is needed. -/
theorem all_of_overlap {P : ℝ → Prop} {β₁ β₂ : ℝ} (hov : β₂ ≤ β₁)
    (hlow : ∀ β, 0 ≤ β → β ≤ β₁ → P β) (hhigh : ∀ β, β₂ ≤ β → P β) : ∀ β, 0 ≤ β → P β := by
  intro β hβ
  rcases le_or_gt β β₁ with h | h
  · exact hlow β hβ h
  · exact hhigh β (by linarith)

/-- **Grounded strong end.** On `[0, firstCrossing 4 κ]` the side-4 cube has deficit `≤ κ`. -/
theorem goodB_budget_strongEnd {Λ : ℝ → ℝ} (hΛ : ∀ β, 4 ≤ Λ β) {κ : ℝ} (hκ : 0 < κ) :
    ∀ β, 0 ≤ β → β ≤ firstCrossing 4 κ → GoodB (budget Λ) κ β := by
  intro β hβ hle
  refine ⟨4, by norm_num, ⟨⟨2, rfl⟩, le_rfl, by push_cast; exact hΛ β⟩, ?_⟩
  exact (firstCrossing_spec (by norm_num) hκ).2.2 β hβ hle

/-- **Two-ended budgeted loop.** Strong end on `[0, β₁]`, weak end on `[β₂, ∞)`, proved feedback,
sharp IR, margin, and the reverse arrow only on `[β₁, β₂]`. -/
theorem goodB_all_of_two_ends_arrow {Λ : ℝ → ℝ} (hΛ : Monotone Λ) (hΛ0 : 4 ≤ Λ 0)
    {κs κw : ℝ} {r n : ℕ} [NeZero n] [NeZero (2 * n)] {ρ ε δ β₁ β₂ : ℝ} (hn : 2 ≤ n)
    (hβ₁ : 0 ≤ β₁) (hκ : κs < κw) (hmargin : 1/200 - δ + 17 * ε ≤ κs)
    (hlow : ∀ β, 0 ≤ β → β ≤ β₁ → GoodB (budget Λ) κs β)
    (hhigh : ∀ β, β₂ ≤ β → GoodB (budget Λ) κs β)
    (hRMA : ReverseMiddleArrowOn (budget Λ) κw r ρ ε n (Set.Icc β₁ β₂))
    (hIR : IRClaimSharpNoBudget r ρ δ n) : ∀ β, 0 ≤ β → GoodB (budget Λ) κs β := by
  obtain ⟨δ₀, hδ₀, hle⟩ := locallyUniformStep_budget hΛ (by linarith) hκ β₂
  refine all_of_two_ends hβ₁ hδ₀ hlow hhigh ?_
  intro c hc1 hc2 hc b hcb hbc hb2
  have hc0 : 0 ≤ c := hβ₁.trans hc1
  have hδc := hle c hc0 hc2
  have hw := feedbackLeg_budget (κs := κs) (κw := κw) hΛ c hc0 hc b hcb
    (by dsimp only at hδc ⊢; linarith)
  exact goodB_mono hmargin (goodB_of_goodASharp_IR hn (hRMA b ⟨hc1.trans hcb, hb2⟩ hw) hIR)

/-- **Two-ended loop along the two-loop cap.** Grounded strong end at `β₁ = firstCrossing 4 κs`,
open weak-coupling base, reverse arrow on the compact gap only. -/
theorem goodB_all_of_weakBase_twoLoop {A : ℝ} (hA : 0 ≤ A) {κs κw : ℝ} {r n : ℕ} [NeZero n]
    [NeZero (2 * n)] {ρ ε δ β₂ : ℝ} (hn : 2 ≤ n) (hκs : 0 < κs) (hκ : κs < κw)
    (hmargin : 1/200 - δ + 17 * ε ≤ κs) (hweak : WeakCouplingBaseTwoLoop A κs β₂)
    (hRMA : ReverseMiddleArrowOn (budget (twoLoopCap A)) κw r ρ ε n
      (Set.Icc (firstCrossing 4 κs) β₂))
    (hIR : IRClaimSharpNoBudget r ρ δ n) :
    ∀ β, 0 ≤ β → GoodB (budget (twoLoopCap A)) κs β :=
  goodB_all_of_two_ends_arrow (twoLoopCap_monotone hA) (four_le_twoLoopCap A 0) hn
    (firstCrossing_spec (by norm_num) hκs).1.le hκ hmargin
    (goodB_budget_strongEnd (four_le_twoLoopCap A) hκs) hweak hRMA hIR

/-! ## (c) The weak-coupling base case -/

/-- **No weak-coupling base at fixed side.** For every bound `Lmax` on the side, the cube deficit
exceeds `1/200` at every side `2 ≤ L ≤ Lmax` for all large `β`. -/
theorem no_weakCoupling_base_fixedSide (Lmax : ℕ) :
    ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → ∀ L : ℕ, 2 ≤ L → L ≤ Lmax → 1/200 < cubeDeficit L β := by
  have h : ∀ᶠ β in atTop, ∀ L : Fin (Lmax + 1), 2 ≤ (L : ℕ) → 1/200 < cubeDeficit L β := by
    rw [Filter.eventually_all]
    intro L
    by_cases hL : 2 ≤ (L : ℕ)
    · exact ((MathIR.YM.SU2WilsonBoxCubeDeficitDivergence.fixedSideDivergence L hL).eventually_gt_atTop
        (1/200)).mono fun β hβ _ => hβ
    · exact Filter.Eventually.of_forall fun β h => absurd h hL
  obtain ⟨β₀, hβ₀⟩ := Filter.eventually_atTop.mp h
  exact ⟨β₀, fun β hβ L hL hLm => hβ₀ β hβ ⟨L, Nat.lt_succ_of_le hLm⟩ hL⟩

/-- Any admissibility with bounded sides has no weak-coupling base at `κ ≤ 1/200`. -/
theorem not_goodB_of_bounded_sides {Adm : Admissible} {Lmax : ℕ}
    (hAdm : ∀ β L, Adm β L → L ≤ Lmax) :
    ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → ∀ κ, κ ≤ 1/200 → ¬ GoodB Adm κ β := by
  obtain ⟨β₀, hβ₀⟩ := no_weakCoupling_base_fixedSide Lmax
  refine ⟨β₀, fun β hβ κ hκ hB => ?_⟩
  obtain ⟨L, hL, hA, hD⟩ := hB
  linarith [hβ₀ β hβ L hL (hAdm β L hA)]

/-- A constant budget has no weak-coupling base. -/
theorem no_weakCoupling_base_constBudget (Λ₀ : ℝ) :
    ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → ∀ κ, κ ≤ 1/200 → ¬ GoodB (budget fun _ => Λ₀) κ β :=
  not_goodB_of_bounded_sides (Lmax := ⌈Λ₀⌉₊) fun _ L ⟨_, _, hL⟩ => by
    exact_mod_cast hL.trans (Nat.le_ceil Λ₀)

/-- **A weak-coupling base forces an unbounded budget.** -/
theorem weakBase_forces_unbounded_budget {Λ : ℝ → ℝ} {κ β₂ : ℝ} (hκ : κ ≤ 1/200)
    (h : ∀ β, β₂ ≤ β → GoodB (budget Λ) κ β) : ∀ C : ℝ, ∃ β, β₂ ≤ β ∧ C < Λ β := by
  intro C
  by_contra hcon
  have hcon' : ∀ β, β₂ ≤ β → Λ β ≤ C := fun β hβ => not_lt.mp fun hlt => hcon ⟨β, hβ, hlt⟩
  obtain ⟨β₀, hβ₀⟩ := no_weakCoupling_base_fixedSide ⌈C⌉₊
  obtain ⟨L, hL, ⟨-, -, hLΛ⟩, hD⟩ := h (max β₀ β₂) (le_max_right _ _)
  have hLC : L ≤ ⌈C⌉₊ := by
    have := (hLΛ.trans (hcon' _ (le_max_right _ _))).trans (Nat.le_ceil C)
    exact_mod_cast this
  linarith [hβ₀ (max β₀ β₂) (le_max_left _ _) L hL hLC]

theorem kOne_sub_pTwo_mul_cTwo : kOne - pTwo * cTwo = 57 * Real.pi ^ 2 / 1331 := by
  unfold kOne pTwo cTwo; ring

/-- `twoLoopRate β ≥ exp((57π²/1331) β)` for `β > 0`. -/
theorem exp_le_twoLoopRate {β : ℝ} (hβ : 0 < β) :
    Real.exp ((kOne - pTwo * cTwo) * β) ≤ twoLoopRate β := by
  unfold twoLoopRate
  apply Real.exp_le_exp.mpr
  have h1 := Real.log_le_sub_one_of_pos (mul_pos cTwo_pos hβ)
  have h2 := pTwo_pos
  have h3 := mul_le_mul_of_nonneg_left h1 h2.le
  nlinarith

/-- The two-loop cap eventually exceeds every constant. -/
theorem twoLoopCap_eventually_gt {A : ℝ} (hA : 0 < A) (C : ℝ) :
    ∀ᶠ β in atTop, C < twoLoopCap A β := by
  have hs : 0 < kOne - pTwo * cTwo := by rw [kOne_sub_pTwo_mul_cTwo]; positivity
  have ht : Tendsto (fun β : ℝ => A * Real.exp ((kOne - pTwo * cTwo) * β)) atTop atTop :=
    Tendsto.const_mul_atTop hA (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hs))
  filter_upwards [ht.eventually_gt_atTop C, eventually_ge_atTop (1 : ℝ)] with β h1 h2
  rw [twoLoopCap_of_one_le h2]
  exact lt_max_of_lt_right (h1.trans_le
    (mul_le_mul_of_nonneg_left (exp_le_twoLoopRate (by linarith)) hA.le))

/-- The two-loop cap passes the necessary condition of `weakBase_forces_unbounded_budget`. -/
theorem twoLoopCap_unbounded {A : ℝ} (hA : 0 < A) (β₂ C : ℝ) :
    ∃ β, β₂ ≤ β ∧ C < twoLoopCap A β :=
  ((twoLoopCap_eventually_gt hA C).and (eventually_ge_atTop β₂)).exists.imp
    fun _ h => ⟨h.2, h.1⟩

/-- The renormalisation condition at a coupling gives node B there. -/
theorem goodB_of_rcAt {Adm : Admissible} {t β : ℝ} (ht : 0 < t) (hβ : 0 ≤ β)
    (h : RCAt Adm t β) : GoodB Adm t β := by
  obtain ⟨L, hL, hA, hle⟩ := h
  exact ⟨L, hL, hA, (firstCrossing_spec hL ht).2.2 β hβ hle⟩

/-- **RC along the cap ⇒ weak-coupling base along the cap.** -/
theorem weakBase_of_rcAlongCap {A t β₂ : ℝ} (ht : 0 < t) (hβ₂ : 0 ≤ β₂)
    (h : RCAlongCap A t β₂) : WeakCouplingBaseTwoLoop A t β₂ :=
  fun β hβ => goodB_of_rcAt ht (hβ₂.trans hβ) (h β hβ)

/-- The clause inside main's `WilsonCubeSeedRCTarget.RCTarget` (at one period/cutoff, with torus
period `l`, mesh `a` and physical side `ℓ`) is `RCAt` for the admissibility
`L ≤ l ∧ a L ≤ ℓ`. -/
theorem rcTarget_clause_iff {l : ℕ} {a ℓ t β : ℝ} :
    (∃ L : ℕ, 2 ≤ L ∧ L ≤ l ∧ a * (L : ℝ) ≤ ℓ ∧ β ≤ firstCrossing L t) ↔
      RCAt (fun _ L => L ≤ l ∧ a * (L : ℝ) ≤ ℓ) t β := by
  constructor
  · rintro ⟨L, h1, h2, h3, h4⟩; exact ⟨L, h1, ⟨h2, h3⟩, h4⟩
  · rintro ⟨L, h1, ⟨h2, h3⟩, h4⟩; exact ⟨L, h1, h2, h3, h4⟩

end NovemberBridge.Bidirectional

end

#print axioms NovemberBridge.Bidirectional.le_gfp_of_upperSound
#print axioms NovemberBridge.Bidirectional.lfp_le_of_lowerSound
#print axioms NovemberBridge.Bidirectional.lfp_le_gfp_of_sound
#print axioms NovemberBridge.Bidirectional.squeeze
#print axioms NovemberBridge.Bidirectional.squeeze_unique
#print axioms NovemberBridge.Bidirectional.upperSound_of_fixed
#print axioms NovemberBridge.Bidirectional.lowerSound_of_fixed
#print axioms NovemberBridge.Bidirectional.fixed_mem_lfp_gfp
#print axioms NovemberBridge.Bidirectional.squeeze_single
#print axioms NovemberBridge.Bidirectional.gfp_id
#print axioms NovemberBridge.Bidirectional.lfp_id
#print axioms NovemberBridge.Bidirectional.flat_no_squeeze
#print axioms NovemberBridge.Bidirectional.upperSound_const_iff
#print axioms NovemberBridge.Bidirectional.lowerSound_const_iff
#print axioms NovemberBridge.Bidirectional.gfp_const
#print axioms NovemberBridge.Bidirectional.lfp_const
#print axioms NovemberBridge.Bidirectional.loopHolonomy_monotone
#print axioms NovemberBridge.Bidirectional.le_of_upperSound_contraction
#print axioms NovemberBridge.Bidirectional.ge_of_lowerSound_contraction
#print axioms NovemberBridge.Bidirectional.squeeze_contraction
#print axioms NovemberBridge.Bidirectional.concreteHolonomy_lipschitz
#print axioms NovemberBridge.Bidirectional.all_of_two_ends
#print axioms NovemberBridge.Bidirectional.all_of_overlap
#print axioms NovemberBridge.Bidirectional.goodB_budget_strongEnd
#print axioms NovemberBridge.Bidirectional.goodB_all_of_two_ends_arrow
#print axioms NovemberBridge.Bidirectional.goodB_all_of_weakBase_twoLoop
#print axioms NovemberBridge.Bidirectional.no_weakCoupling_base_fixedSide
#print axioms NovemberBridge.Bidirectional.not_goodB_of_bounded_sides
#print axioms NovemberBridge.Bidirectional.no_weakCoupling_base_constBudget
#print axioms NovemberBridge.Bidirectional.weakBase_forces_unbounded_budget
#print axioms NovemberBridge.Bidirectional.kOne_sub_pTwo_mul_cTwo
#print axioms NovemberBridge.Bidirectional.exp_le_twoLoopRate
#print axioms NovemberBridge.Bidirectional.twoLoopCap_eventually_gt
#print axioms NovemberBridge.Bidirectional.twoLoopCap_unbounded
#print axioms NovemberBridge.Bidirectional.goodB_of_rcAt
#print axioms NovemberBridge.Bidirectional.weakBase_of_rcAlongCap
#print axioms NovemberBridge.Bidirectional.rcTarget_clause_iff
