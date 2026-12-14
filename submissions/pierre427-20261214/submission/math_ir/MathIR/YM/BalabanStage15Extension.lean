/-
  MathIR/YM/BalabanStage15Extension.lean
  --------------------------------------
  Bałaban programme, Stage 15 (bridge round 2, 2026-12-02).  Toolchain: the `math_ir` package's
  `leanprover/lean4:v4.32.0`, Mathlib.
  Imports (not edited): `BalabanStage14PrescribedLocal` (hence Stages 2–12) and
  `BalabanCollarPlaqToBERegularityBridge` (for `CollarCoarseSmall`).
  Report: `ym_bridge_round2/BALABAN_STAGE15_REPORT.md`.

  Goal: the EXTERIOR-MEASURABLE EXTENSION LEMMA that Stage 14's `condLaw5_bigT_good_le` needs,
  with the target block's OWN plaquettes excluded from the hypothesis.

  Kernel-checked (axioms `propext, Classical.choice, Quot.sound` at most):
  A. (exterior regularity) `reg_cross_ext`: in a block `b` with tree links `1`, every crossing
     link `b → b + e_α` is within `‖v(b,α) − 1‖ + (d−1)(s−1)·s·t` of `1`, using ONLY plaquettes
     based in `b`: the internal ones and the face-straddling ones whose link in `b + e_α` is an
     axial-TREE link (it is `1`, so the neighbour block's own links never enter).  Stage 10's
     `reg_cross_loc` instead uses the neighbour's internal links (constant `(d−1)(s−1)(1+2(d−1)(s−1))`).
  B. (the extension lemma) `ExtShell v q θ₁`: every plaquette based in a collar block `b ≠ q`
     that touches `b` but does NOT touch `q` has `1 − ½tr U_p ≤ θ₁`.  It is a set of exteriors of
     `q`; its defining plaquettes are blind to the block (`pdev_mergeV_of_not_tch`,
     `mem_extShell_iff`).  `exists_fill_of_extShell`: under `CollarCoarseSmall κ q v`, every
     `e ∈ ExtShell v q θ₁` carries the filling `a0 ≡ 1` with
     `T_q(a0 ∪ e ∪ v) ≤ thetaExt d s κ θ₁ = 32 d² s^d (2κ + (d−1)(s−1)s√(2θ₁))²`.
  C. (composition) `condLaw5_bigT_le_shell`: `P_v(T_q > θ) ≤ lfBound(β, θ, thetaExt κ θ₁) +
     Σ_{b ∈ collar, b ≠ q} P_v(T_b > θ₁)`, with at most `3^d − 1` summands (`card_shellBlocks_le`):
     the one-step recursion, fully kernel-checked, remainder on NEIGHBOURING blocks only.
  D. (region DLR) `condLaw5_DLR_region`: the DLR identity for the free links of ANY set `R` of
     blocks (two blocks, a block plus its collar, …) given the free links outside `R`.
  HEADLINE `stage15_extension`.

  classification: derived_lemma.  Classical.
  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - The recursion `M(θ) ≤ lfBound(θ, C θ₁) + (3^d−1) M(θ₁)` is NOT closed: iterating it loses a
    factor `3^d − 1` per step (see the report); no contour sum, no region large-field bound, no
    small-field (Gaussian/cluster) treatment of intermediate blocks (R2).
  - The extension constant is a crude worst case (`C_ext ≈ 5.9·10⁵` at `d = 4, s = 2`, `κ = 0`);
    a single-threshold Peierls argument needs `c_ov·C_ext < 1`.  The report argues [written, not
    kernel-checked] that no extension lemma whose exterior hypothesis is a PLAQUETTE THRESHOLD can
    meet it in the regime `κ ≳ c·s²·√θ₁`; at smaller `κ`, and for holonomy/flux-type exterior
    hypotheses, the question is left open (report §1.3).
  - `CollarCoarseSmall κ q v` is a hypothesis on the prescribed coarse field (link-level, not
    gauge-covariant); it is not derived.
  - No RG step, no UV stability, no mass gap.
  - Does NOT verify `src/mlx2/` inference runtime code (`scope: "mlx2_runtime"` is separate).
-/
import MathIR.YM.BalabanStage14PrescribedLocal
import MathIR.YM.BalabanCollarPlaqToBERegularityBridge

set_option maxHeartbeats 1000000
set_option autoImplicit false

open scoped BigOperators ENNReal Matrix
open Finset Filter Topology
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.BalabanStage15

open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage4Regularity
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage6
open MathIR.YM.BalabanStage7
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage9
open MathIR.YM.BalabanStage10
open MathIR.YM.BalabanStage11
open MathIR.YM.BalabanStage12
open MathIR.YM.BalabanStage14
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar

variable {d s N : ℕ} [NeZero s] [NeZero N]

/-! ## Part A. Geometry of links and the exterior regularity -/

omit [NeZero s] [NeZero N] in
theorem linkPos_zero (x : Site d s N) (μ ν : Fin d) : linkPos x μ ν 0 = (x, μ) := rfl
omit [NeZero s] [NeZero N] in
theorem linkPos_one (x : Site d s N) (μ ν : Fin d) : linkPos x μ ν 1 = (x + unitVec μ, ν) := rfl
omit [NeZero s] [NeZero N] in
theorem linkPos_two (x : Site d s N) (μ ν : Fin d) : linkPos x μ ν 2 = (x + unitVec ν, μ) := rfl
omit [NeZero s] [NeZero N] in
theorem linkPos_three (x : Site d s N) (μ ν : Fin d) : linkPos x μ ν 3 = (x, ν) := rfl

/-- An axis link sits on the block axis. -/
theorem cell_eq_of_isAx {b : Block d N} {r : Cell d s} {α : Fin d}
    (h : IsAx ((siteEquiv s N d (b, r), α) : Link d s N)) : r = lineCell α ⟨s - 1, last_lt⟩ := by
  obtain ⟨⟨b', α'⟩, hb⟩ := h
  simp only [axLink, Prod.mk.injEq] at hb
  obtain ⟨h1, rfl⟩ := hb
  have := (siteEquiv s N d).injective h1
  simp only [Prod.mk.injEq] at this
  exact this.2.symm

/-- A link based in `b` that is not one of `b`'s free links is a tree link or an axis link. -/
theorem mem_Bset_iff (b : Block d N) (ℓ : Link d s N) :
    ℓ ∈ Bset d s N b ↔ IsFree ℓ ∧ blk ℓ.1 = b := by
  simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- An internal link of `b` (`r_μ + 1 < s`) that is not a free link of `b` is `1` under any
configuration with tree links `1`. -/
theorem eq_one_of_internal_not_mem (W : Link d s N → SU2) (hT : ∀ ℓ, IsTree ℓ → W ℓ = 1)
    {b : Block d N} {r : Cell d s} {μ : Fin d} (hμ : (r μ).val + 1 < s)
    (h : ((siteEquiv s N d (b, r), μ) : Link d s N) ∉ Bset d s N b) :
    W (siteEquiv s N d (b, r), μ) = 1 := by
  rw [mem_Bset_iff, blk_siteEquiv] at h
  have hnf : ¬ IsFree ((siteEquiv s N d (b, r), μ) : Link d s N) := fun hf => h ⟨hf, rfl⟩
  by_cases hx : IsAx ((siteEquiv s N d (b, r), μ) : Link d s N)
  · have hr := cell_eq_of_isAx hx
    rw [hr] at hμ
    simp [lineCell] at hμ
    omega
  · exact hT _ (by by_contra ht; exact hnf ⟨ht, hx⟩)

omit [NeZero s] [NeZero N] in
/-- `qd(U_p, 1) ≤ √(2θ)` from `1 − ½ tr U_p ≤ θ`. -/
theorem qd_plaqT_le_of_pdev_le (W : Link d s N → SU2) (x : Site d s N) (μ ν : Fin d) {θ : ℝ}
    (h : pdev W x μ ν ≤ θ) : qd (plaqT W x μ ν) SU2.one ≤ Real.sqrt (2 * θ) := by
  have hsq : qd (plaqT W x μ ν) SU2.one ^ 2 ≤ 2 * θ := by
    rw [qd_one_sq]
    simp only [chord]
    simp only [pdev, SU2.halfTr] at h
    linarith
  have hnn : 0 ≤ qd (plaqT W x μ ν) SU2.one := qd_nonneg _ _
  calc qd (plaqT W x μ ν) SU2.one
      = Real.sqrt (qd (plaqT W x μ ν) SU2.one ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt (2 * θ) := Real.sqrt_le_sqrt hsq

omit [NeZero s] [NeZero N] in
/-- A plaquette whose four links are `1` is `1`. -/
theorem qd_plaqT_eq_zero_of_links (W : Link d s N → SU2) (x : Site d s N) (μ ν : Fin d)
    (h : ∀ k, W (linkPos x μ ν k) = 1) : qd (plaqT W x μ ν) SU2.one = 0 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  rw [linkPos_zero] at h0; rw [linkPos_one] at h1; rw [linkPos_two] at h2
  rw [linkPos_three] at h3
  rw [plaqT_unfold, h0, h1, h2, h3]
  simp only [← BalabanStage4Regularity.one_def, SU2.one_mul, SU2.mul_one]
  rw [show SU2.inv SU2.one = SU2.one by ext <;> simp [SU2.inv, SU2.one], SU2.mul_one, qd_self]

omit [NeZero s] [NeZero N] in
theorem qd_plaqT_diag (W : Link d s N → SU2) (x : Site d s N) (μ : Fin d) :
    qd (plaqT W x μ μ) SU2.one = 0 := by
  have : plaqT W x μ μ = SU2.one := by
    simp only [plaqT, BalabanStage4Regularity.mul_def, BalabanStage4Regularity.inv_def,
      BalabanStage4Regularity.one_def]; group
  rw [this, qd_self]

/-- **EXTERIOR CROSSING REGULARITY.**  In a block `b` with tree links `1`, a crossing link
`(r, α)` (`r_α = s − 1`) obeys `‖W − 1‖ ≤ ‖W(axLink(b,α)) − 1‖ + (∑_{j≠α} r_j) · s · t`, using only
plaquettes based in `b`: the internal ones (`hI`) and the face-straddling ones in the plane
`(κ, α)` whose `κ`-link in `b + e_α` is an axial-tree link (`hS`).  The neighbour block's free
links never enter. -/
theorem reg_cross_ext (W : Link d s N → SU2) (hT : ∀ ℓ, IsTree ℓ → W ℓ = 1) {t : ℝ}
    (ht : 0 ≤ t) (b : Block d N) (α : Fin d)
    (hI : ∀ (r : Cell d s) (κ μ : Fin d), (r κ).val + 1 < s → (r μ).val + 1 < s →
      qd (plaqT W (siteEquiv s N d (b, r)) κ μ) SU2.one ≤ t)
    (hS : ∀ (r : Cell d s) (κ : Fin d), κ ≠ α → (r α).val + 1 = s → (r κ).val + 1 < s →
      (∀ j < κ, j ≠ α → (r j).val = 0) →
      qd (plaqT W (siteEquiv s N d (b, r)) κ α) SU2.one ≤ t) :
    ∀ (n : ℕ) (r : Cell d s), (r α).val + 1 = s →
      ∑ j ∈ Finset.univ.filter (· ≠ α), (r j).val = n →
      qd (W (siteEquiv s N d (b, r), α)) SU2.one ≤
        qd (W (axLink (b, α))) SU2.one + n * (s * t) := by
  have hg := gaugeFix_of_tree W hT
  intro n
  induction n with
  | zero =>
    intro r hα hsum
    have hr : r = lineCell α ⟨s - 1, last_lt⟩ := by
      funext j
      by_cases hj : j = α
      · subst hj; ext; simp [lineCell]; omega
      · have := (Finset.sum_eq_zero_iff.mp hsum) j (by simp [hj])
        ext; simp [lineCell, Function.update_of_ne hj, this]
    rw [hr]; simp [axLink]
  | succ n ih =>
    intro r hα hsum
    set T := Finset.univ.filter fun j : Fin d => j ≠ α ∧ (r j).val ≠ 0 with hTdef
    have hTne : T.Nonempty := by
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty] at hcon
      have : ∑ j ∈ Finset.univ.filter (· ≠ α), (r j).val = 0 :=
        Finset.sum_eq_zero fun j hj => by
          by_contra hne
          have : j ∈ T := by
            simp only [hTdef, Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2, hne⟩
          rw [hcon] at this; simp at this
      omega
    set κ := T.min' hTne with hκ
    have hκT : κ ∈ T := Finset.min'_mem T hTne
    simp only [hTdef, Finset.mem_filter] at hκT
    obtain ⟨-, hκα, hκ0⟩ := hκT
    have hmin : ∀ j < κ, j ≠ α → (r j).val = 0 := by
      intro j hj hjα
      by_contra hne
      have : κ ≤ j := Finset.min'_le T j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjα, hne⟩)
      exact absurd hj (not_lt.mpr this)
    set r' := cellPred r κ with hr'
    have hr'α : r' α = r α := cellPred_val_ne (Ne.symm hκα)
    have hr'κ : (r' κ).val + 1 = (r κ).val := by rw [hr', cellPred_val_self]; omega
    have hr'κs : (r' κ).val + 1 < s := by rw [hr'κ]; exact (r κ).isLt
    have hr'αs : (r' α).val + 1 = s := by rw [hr'α]; exact hα
    have hsum' : ∑ j ∈ Finset.univ.filter (· ≠ α), (r' j).val = n := by
      have := sum_cellPred r κ (Finset.univ.filter (· ≠ α)) (by simp [hκα]) hκ0
      rw [show cellPred r κ = r' from rfl] at this
      omega
    have hmin' : ∀ j < κ, j ≠ α → (r' j).val = 0 := fun j hj hjα => by
      rw [hr', cellPred_val_ne (ne_of_lt hj)]; exact hmin j hj hjα
    have hIH := ih r' hr'αs hsum'
    set x' := siteEquiv s N d (b, r') with hx'
    have hxκ : x' + unitVec κ = siteEquiv s N d (b, r) := by
      rw [hx', ← siteEquiv_update b r' κ (r κ) (by omega), hr', update_cellPred]
    have hxα : x' + unitVec α = siteEquiv s N d (b + Pi.single α 1, Function.update r' α 0) :=
      siteEquiv_cross b r' α hr'αs
    -- the neighbour's link is an axial-tree link
    have hC : W (x' + unitVec α, κ) = 1 := by
      rw [hxα]
      refine hT _ ((isTree_siteEquiv _ _ _).mpr ⟨fun j hj => ?_, ?_⟩)
      · by_cases hjα : j = α
        · subst hjα; simp
        · rw [Function.update_of_ne hjα]; exact hmin' j hj hjα
      · rw [Function.update_of_ne hκα]; exact hr'κs
    -- the in-block link `(r', κ)` by internal regularity: at most `s − 1` steps
    have hAint := reg_internal W b hI κ _ r' hr'κs rfl
    rw [hg] at hAint
    have hn' : ∑ j ∈ Finset.univ.filter (· < κ), (r' j).val ≤ s - 1 := by
      calc ∑ j ∈ Finset.univ.filter (· < κ), (r' j).val
          ≤ ∑ j ∈ Finset.univ.filter (· < κ), (if j = α then s - 1 else 0) :=
            Finset.sum_le_sum fun j hj => by
              split_ifs with hjα
              · have := (r' j).isLt; omega
              · rw [hmin' j (Finset.mem_filter.mp hj).2 hjα]
        _ ≤ s - 1 := by
            rw [Finset.sum_ite_eq']; split_ifs <;> omega
    have hs1 : (((s - 1 : ℕ) : ℝ)) = (s : ℝ) - 1 := by
      have := NeZero.pos s; push_cast [Nat.cast_sub (by omega : 1 ≤ s)]; ring
    have hA : qd (W (x', κ)) SU2.one ≤ ((s : ℝ) - 1) * t := by
      refine hAint.trans ?_
      rw [← hs1]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn') ht
    have hstep := qd_plaq_step (W (x', κ)) (W (x' + unitVec κ, α)) (W (x' + unitVec α, κ))
      (W (x', α))
    rw [← plaqT_unfold, hxκ, hC, ← BalabanStage4Regularity.one_def, qd_self] at hstep
    have hP := hS r' κ hκα hr'αs hr'κs hmin'
    have htri := qd_triangle (W (siteEquiv s N d (b, r), α)) (W (x', α)) SU2.one
    push_cast
    nlinarith

/-! ## Part B. The exterior shell event and the extension lemma -/

/-- **THE EXTERIOR SHELL EVENT** (a set of exteriors of `q`): every plaquette based in a collar
block `b ≠ q`, touching `b` (it has a free link based in `b`) and NOT touching `q` (no free link
of `q`), has Wilson deviation `1 − ½ tr U_p ≤ θ₁`.  The block filling `fun _ => 1` in the
definition is a dummy: `mem_extShell_iff` shows any filling gives the same set. -/
def ExtShell (v : Block d N × Fin d → SU2) (q : Block d N) (θ₁ : ℝ) : Set (EL d s N q → SU2) :=
  {e | ∀ (y : Site d s N) (κ μ : Fin d), InCollar q (blk y) → blk y ≠ q →
    Tch (blk y) y κ μ → ¬ Tch q y κ μ → pdev (mergeV v q (fun _ => 1) e) y κ μ ≤ θ₁}

/-- A plaquette that does not touch `q` does not see `q`'s block configuration. -/
theorem pdev_mergeV_of_not_tch (v : Block d N × Fin d → SU2) (q : Block d N)
    (a a' : BL d s N q → SU2) (e : EL d s N q → SU2) (y : Site d s N) (κ μ : Fin d)
    (h : ¬ Tch q y κ μ) : pdev (mergeV v q a e) y κ μ = pdev (mergeV v q a' e) y κ μ := by
  unfold pdev
  rw [plaqT_congr _ _ y κ μ fun k => mergeV_off v q a a' e _ (fun hk => h ⟨k, hk⟩)]

/-- **STRUCTURAL EXTERIOR-MEASURABILITY.**  Membership in `ExtShell` is the same statement about
the ACTUAL configuration `a ∪ e ∪ v` for every block filling `a`: the event mentions no
plaquette touching `q`, so it cannot see the block. -/
theorem mem_extShell_iff (v : Block d N × Fin d → SU2) (q : Block d N) (θ₁ : ℝ)
    (a : BL d s N q → SU2) (e : EL d s N q → SU2) :
    e ∈ ExtShell v q θ₁ ↔ ∀ (y : Site d s N) (κ μ : Fin d), InCollar q (blk y) → blk y ≠ q →
      Tch (blk y) y κ μ → ¬ Tch q y κ μ → pdev (mergeV v q a e) y κ μ ≤ θ₁ := by
  simp only [ExtShell, Set.mem_setOf_eq]
  refine forall_congr' fun y => forall_congr' fun κ => forall_congr' fun μ => ?_
  refine imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
    imp_congr_right fun h => ?_
  rw [pdev_mergeV_of_not_tch v q (fun _ => 1) a e y κ μ h]

theorem measurableSet_extShell (v : Block d N × Fin d → SU2) (q : Block d N) (θ₁ : ℝ) :
    MeasurableSet (ExtShell (s := s) v q θ₁) := by
  have hm : ∀ (y : Site d s N) (κ μ : Fin d),
      Measurable fun e : EL d s N q → SU2 => pdev (mergeV v q (fun _ => 1) e) y κ μ :=
    fun y κ μ => by
      have h1 : Measurable fun e : EL d s N q → SU2 =>
          (((fun _ => (1 : SU2)) : BL d s N q → SU2), e) :=
        Measurable.prodMk (measurable_const (a := ((fun _ => (1 : SU2)) : BL d s N q → SU2)))
          measurable_id
      have h2 := (measurable_mergeV (d := d) (s := s) (N := N) v q).comp h1
      exact (continuous_pdev y κ μ).measurable.comp h2
  have hset : ExtShell (s := s) v q θ₁ = ⋂ (y : Site d s N) (κ : Fin d) (μ : Fin d),
      {e : EL d s N q → SU2 | InCollar q (blk y) → blk y ≠ q → Tch (blk y) y κ μ →
        ¬ Tch q y κ μ → pdev (mergeV v q (fun _ => 1) e) y κ μ ≤ θ₁} := by
    ext e; simp only [ExtShell, Set.mem_setOf_eq, Set.mem_iInter]
  rw [hset]
  refine MeasurableSet.iInter fun y => MeasurableSet.iInter fun κ => MeasurableSet.iInter fun μ => ?_
  by_cases hP : InCollar q (blk y) ∧ blk y ≠ q ∧ Tch (blk y) y κ μ ∧ ¬ Tch q y κ μ
  · have : {e : EL d s N q → SU2 | InCollar q (blk y) → blk y ≠ q → Tch (blk y) y κ μ →
        ¬ Tch q y κ μ → pdev (mergeV v q (fun _ => 1) e) y κ μ ≤ θ₁} =
        {e | pdev (mergeV v q (fun _ => 1) e) y κ μ ≤ θ₁} := by
      ext e; simp only [Set.mem_setOf_eq]
      exact ⟨fun h => h hP.1 hP.2.1 hP.2.2.1 hP.2.2.2, fun h _ _ _ _ => h⟩
    rw [this]
    exact measurableSet_le (hm y κ μ) measurable_const
  · have : {e : EL d s N q → SU2 | InCollar q (blk y) → blk y ≠ q → Tch (blk y) y κ μ →
        ¬ Tch q y κ μ → pdev (mergeV v q (fun _ => 1) e) y κ μ ≤ θ₁} = Set.univ := by
      ext e; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hP
    rw [this]; exact MeasurableSet.univ

/-- The link-level radius certified on `ExtShell`: `κ + (d−1)(s−1)·s·√(2θ₁)`. -/
noncomputable def extEps (d s : ℕ) (κ θ₁ : ℝ) : ℝ :=
  κ + (regLen d s : ℝ) * s * Real.sqrt (2 * θ₁)

/-- **THE EXTENSION CONSTANT** `θ₀(κ, θ₁) = 32 d² s^d (2κ + (d−1)(s−1)·s·√(2θ₁))²`. -/
noncomputable def thetaExt (d s : ℕ) (κ θ₁ : ℝ) : ℝ := thetaBE d s κ (extEps d s κ θ₁)

theorem thetaExt_eq (d s : ℕ) (κ θ₁ : ℝ) : thetaExt d s κ θ₁ =
    32 * (d : ℝ) ^ 2 * (s : ℝ) ^ d * (2 * κ + (regLen d s : ℝ) * s * Real.sqrt (2 * θ₁)) ^ 2 := by
  unfold thetaExt thetaBE extEps; ring

omit [NeZero s] [NeZero N] in
theorem extEps_nonneg {κ θ₁ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ extEps d s κ θ₁ := by
  unfold extEps; positivity

/-- `CollarCoarseSmall` (collar-wide coarse smallness) implies Stage 12's `LocSmall`. -/
theorem locSmall_of_collar {κ : ℝ} {q : Block d N} {v : Block d N × Fin d → SU2}
    (hv : MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v) :
    LocSmall (s := s) κ q v := by
  rintro ⟨b, μ⟩ h
  have := h.inCollar
  simp only [axLink, blk_siteEquiv] at this
  exact hv b μ this

/-- Internal plaquettes of a block `b ≠ q` never touch `q`. -/
theorem not_tch_internal {q b : Block d N} (hbq : b ≠ q) {r : Cell d s} {κ μ : Fin d}
    (hκ : (r κ).val + 1 < s) (hμ : (r μ).val + 1 < s) :
    ¬ Tch q (siteEquiv s N d (b, r)) κ μ := by
  rintro ⟨k, hk⟩
  have hb := ((mem_Bset_iff q _).mp hk).2
  apply hbq
  rw [← hb]
  fin_cases k
  · simp [linkPos_zero]
  · show b = blk (siteEquiv s N d (b, r) + unitVec κ)
    rw [← siteEquiv_update b r κ ⟨(r κ).val + 1, hκ⟩ rfl, blk_siteEquiv]
  · show b = blk (siteEquiv s N d (b, r) + unitVec μ)
    rw [← siteEquiv_update b r μ ⟨(r μ).val + 1, hμ⟩ rfl, blk_siteEquiv]
  · simp [linkPos_three]

/-- Plaquette bound for the internal plaquettes of a collar block `b ≠ q`, on `ExtShell`. -/
theorem qd_internal_le_of_extShell {θ₁ : ℝ} {q b : Block d N}
    {v : Block d N × Fin d → SU2} {e : EL d s N q → SU2} (he : e ∈ ExtShell v q θ₁)
    (hcol : InCollar q b) (hbq : b ≠ q) (r : Cell d s) (κ μ : Fin d)
    (hκ : (r κ).val + 1 < s) (hμ : (r μ).val + 1 < s) :
    qd (plaqT (mergeV v q (fun _ => 1) e) (siteEquiv s N d (b, r)) κ μ) SU2.one ≤
      Real.sqrt (2 * θ₁) := by
  set W := mergeV v q (fun _ => 1) e with hW
  have hT : ∀ ℓ, IsTree ℓ → W ℓ = 1 := fun ℓ h => mergeV_tree v q _ e h
  have ht : 0 ≤ Real.sqrt (2 * θ₁) := Real.sqrt_nonneg _
  by_cases hκμ : κ = μ
  · subst hκμ; rw [qd_plaqT_diag]; exact ht
  set y := siteEquiv s N d (b, r) with hy
  by_cases hTb : Tch (blk y) y κ μ
  · exact qd_plaqT_le_of_pdev_le W y κ μ (he y κ μ (by rw [hy, blk_siteEquiv]; exact hcol)
      (by rw [hy, blk_siteEquiv]; exact hbq) hTb (not_tch_internal hbq hκ hμ))
  · rw [qd_plaqT_eq_zero_of_links W y κ μ ?_]; · exact ht
    intro k
    have hk : linkPos y κ μ k ∉ Bset d s N b := fun hk => hTb ⟨k, by rw [hy, blk_siteEquiv]; exact hk⟩
    fin_cases k
    · exact eq_one_of_internal_not_mem W hT hκ hk
    · have e1 : y + unitVec κ = siteEquiv s N d (b, Function.update r κ ⟨(r κ).val + 1, hκ⟩) :=
        (siteEquiv_update b r κ _ rfl).symm
      change W (y + unitVec κ, μ) = 1
      change (y + unitVec κ, μ) ∉ Bset d s N b at hk
      rw [e1] at hk ⊢
      exact eq_one_of_internal_not_mem W hT (by rw [Function.update_of_ne (Ne.symm hκμ)]; exact hμ) hk
    · have e2 : y + unitVec μ = siteEquiv s N d (b, Function.update r μ ⟨(r μ).val + 1, hμ⟩) :=
        (siteEquiv_update b r μ _ rfl).symm
      change W (y + unitVec μ, κ) = 1
      change (y + unitVec μ, κ) ∉ Bset d s N b at hk
      rw [e2] at hk ⊢
      exact eq_one_of_internal_not_mem W hT (by rw [Function.update_of_ne hκμ]; exact hκ) hk
    · exact eq_one_of_internal_not_mem W hT hμ hk

/-- Plaquette bound for the face-straddling plaquettes of a collar block `b ≠ q` used by
`reg_cross_ext`, on `ExtShell`.  Such a plaquette always touches `b` (its crossing link at `r`
is a free link of `b`) and never touches `q` (its only link outside `b` is a tree link). -/
theorem qd_straddle_le_of_extShell {θ₁ : ℝ} {q b : Block d N}
    {v : Block d N × Fin d → SU2} {e : EL d s N q → SU2} (he : e ∈ ExtShell v q θ₁)
    (hcol : InCollar q b) (hbq : b ≠ q) (α : Fin d) (r : Cell d s) (κ : Fin d) (hκα : κ ≠ α)
    (hα : (r α).val + 1 = s) (hκ : (r κ).val + 1 < s) (hmin : ∀ j < κ, j ≠ α → (r j).val = 0) :
    qd (plaqT (mergeV v q (fun _ => 1) e) (siteEquiv s N d (b, r)) κ α) SU2.one ≤
      Real.sqrt (2 * θ₁) := by
  set y := siteEquiv s N d (b, r) with hy
  have e1 : y + unitVec κ = siteEquiv s N d (b, Function.update r κ ⟨(r κ).val + 1, hκ⟩) :=
    (siteEquiv_update b r κ _ rfl).symm
  have e2 : y + unitVec α = siteEquiv s N d (b + Pi.single α 1, Function.update r α 0) :=
    siteEquiv_cross b r α hα
  have htree : IsTree ((y + unitVec α, κ) : Link d s N) := by
    rw [e2]
    refine (isTree_siteEquiv _ _ _).mpr ⟨fun j hj => ?_, ?_⟩
    · by_cases hjα : j = α
      · subst hjα; simp
      · rw [Function.update_of_ne hjα]; exact hmin j hj hjα
    · rw [Function.update_of_ne hκα]; exact hκ
  have hnq : ¬ Tch q y κ α := by
    rintro ⟨k, hk⟩
    have hk' := (mem_Bset_iff q _).mp hk
    fin_cases k
    · exact hbq (by simpa [linkPos_zero, hy] using hk'.2)
    · apply hbq
      have := hk'.2
      change blk (y + unitVec κ) = q at this
      rwa [e1, blk_siteEquiv] at this
    · exact hk'.1.1 htree
    · exact hbq (by simpa [linkPos_three, hy] using hk'.2)
  have hTb : Tch (blk y) y κ α := by
    refine ⟨1, ?_⟩
    rw [linkPos_one, mem_Bset_iff, hy, blk_siteEquiv, e1, blk_siteEquiv]
    refine ⟨⟨fun ht => ?_, fun hx => ?_⟩, rfl⟩
    · have := ((isTree_siteEquiv _ _ _).mp ht).2
      rw [Function.update_of_ne (Ne.symm hκα)] at this; omega
    · have := congrFun (cell_eq_of_isAx hx) κ
      simp [lineCell, Function.update_of_ne hκα] at this
  exact qd_plaqT_le_of_pdev_le _ y κ α (he y κ α (by rw [hy, blk_siteEquiv]; exact hcol)
    (by rw [hy, blk_siteEquiv]; exact hbq) hTb hnq)

/-- **EXTERIOR REGULARITY.**  On `ExtShell v q θ₁`, with every coarse link of the collar within
`κ` of `1`, every exterior free link based in the collar is within `extEps κ θ₁` of `1`; in
particular `e ∈ BE (extEps κ θ₁) q`.  No plaquette touching `q` is used. -/
theorem mem_BE_of_extShell {κ θ₁ : ℝ} (hκ : 0 ≤ κ) {q : Block d N}
    {v : Block d N × Fin d → SU2}
    (hv : MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v)
    {e : EL d s N q → SU2} (he : e ∈ ExtShell v q θ₁) : e ∈ BE (extEps d s κ θ₁) q := by
  intro c hc
  set W := mergeV v q (fun _ => 1) e with hW
  have hT : ∀ ℓ, IsTree ℓ → W ℓ = 1 := fun ℓ h => mergeV_tree v q _ e h
  set t := Real.sqrt (2 * θ₁) with htdef
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hcol : InCollar q (blk c.1.1.1.1) := hc.inCollar
  have hbq : blk c.1.1.1.1 ≠ q := c.2
  set b := blk c.1.1.1.1 with hbdef
  set α := c.1.1.1.2 with hα
  set r := cellOf c.1.1.1.1 with hr
  have hℓ : c.1.1.1 = ((siteEquiv s N d (b, r), α) : Link d s N) := by
    rw [hbdef, hr, siteEquiv_blk_cellOf]
  have hec : e c = W (siteEquiv s N d (b, r), α) := by
    rw [← hℓ]; exact (mergeV_ext v q _ e c).symm
  rw [hec]
  have hI : ∀ (r : Cell d s) (κ μ : Fin d), (r κ).val + 1 < s → (r μ).val + 1 < s →
      qd (plaqT W (siteEquiv s N d (b, r)) κ μ) SU2.one ≤ t :=
    fun r κ μ hκ hμ => qd_internal_le_of_extShell he hcol hbq r κ μ hκ hμ
  have hS : ∀ (r : Cell d s) (κ : Fin d), κ ≠ α → (r α).val + 1 = s → (r κ).val + 1 < s →
      (∀ j < κ, j ≠ α → (r j).val = 0) →
      qd (plaqT W (siteEquiv s N d (b, r)) κ α) SU2.one ≤ t :=
    fun r κ hκα hα hκ hmin => qd_straddle_le_of_extShell he hcol hbq α r κ hκα hα hκ hmin
  have hR : (0 : ℝ) ≤ regLen d s := Nat.cast_nonneg _
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast NeZero.pos s
  unfold extEps
  rcases Nat.lt_or_ge ((r α).val + 1) s with h | h
  · have h1 := reg_internal_le W b ht hI r α h
    rw [gaugeFix_of_tree W hT] at h1
    have : (regLen d s : ℝ) * t ≤ (regLen d s : ℝ) * s * t := by
      have := mul_le_mul_of_nonneg_left hs1 (mul_nonneg hR ht)
      nlinarith
    linarith
  · have hrα : (r α).val + 1 = s := by have := (r α).isLt; omega
    have h1 := reg_cross_ext W hT ht b α hI hS _ r hrα rfl
    have hax : W (axLink (b, α)) = v (b, α) := mergeV_axLink v q _ e (b, α)
    rw [hax] at h1
    have hvb := hv b α hcol
    have h2 : ((∑ j ∈ Finset.univ.filter (· ≠ α), (r j).val : ℕ) : ℝ) ≤ regLen d s := by
      exact_mod_cast sum_lt_le_regLen r α
    have h3 : ((∑ j ∈ Finset.univ.filter (· ≠ α), (r j).val : ℕ) : ℝ) * (s * t) ≤
        (regLen d s : ℝ) * s * t := by
      have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ s * t)
      linarith
    linarith

/-- **THE EXTERIOR-MEASURABLE EXTENSION LEMMA.**  For every coarse field `v` whose collar coarse
links are within `κ` of `1`, every torus size `N`, and every exterior `e ∈ ExtShell v q θ₁`
(exterior plaquettes `≤ θ₁`, no plaquette touching `q` involved), the filling `a0 ≡ 1` of `q`'s
free links has `T_q(a0 ∪ e ∪ v) ≤ thetaExt d s κ θ₁ = 32 d² s^d (2κ + (d−1)(s−1)s√(2θ₁))²`. -/
theorem exists_fill_of_extShell {κ θ₁ : ℝ} (hκ : 0 ≤ κ) {q : Block d N}
    {v : Block d N × Fin d → SU2}
    (hv : MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v)
    {e : EL d s N q → SU2} (he : e ∈ ExtShell v q θ₁) :
    Tloc q (mergeV v q (fun _ => 1) e) ≤ thetaExt d s κ θ₁ :=
  Tloc_one_le_of_BE hκ (extEps_nonneg hκ) (locSmall_of_collar hv) (mem_BE_of_extShell hκ hv he)

/-! ## Part C. Composition with Stage 14: the one-step recursion on neighbouring blocks -/

/-- The shell blocks of `q`: collar blocks other than `q` (at most `3^d − 1` of them). -/
noncomputable def shellBlocks (q : Block d N) : Finset (Block d N) :=
  Finset.univ.filter fun b => InCollar q b ∧ b ≠ q

theorem mem_shellBlocks {q b : Block d N} : b ∈ shellBlocks q ↔ InCollar q b ∧ b ≠ q := by
  simp [shellBlocks]

/-- **N-uniform shell size**: `|shellBlocks q| ≤ 3^d − 1`. -/
theorem card_shellBlocks_le (q : Block d N) : (shellBlocks q).card ≤ 3 ^ d - 1 := by
  have hsub : shellBlocks q ⊆
      (Finset.univ.erase (fun _ : Fin d => (1 : Fin 3))).image (fun w => q + off w) := by
    intro b hb
    obtain ⟨hcol, hbq⟩ := mem_shellBlocks.mp hb
    obtain ⟨w, rfl⟩ := exists_off hcol
    refine Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
    rintro rfl
    apply hbq
    funext i
    simp [off]
  calc (shellBlocks q).card
      ≤ ((Finset.univ.erase (fun _ : Fin d => (1 : Fin 3))).image (fun w => q + off w)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.erase (fun _ : Fin d => (1 : Fin 3))).card := Finset.card_image_le
    _ = 3 ^ d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; simp

/-- **Deterministic remainder.**  If the exterior fails the shell event, then for EVERY block
filling some shell block `b` has `T_b > θ₁` (the failing plaquette touches its base block). -/
theorem mergeV_mem_bigT_of_not_extShell (v : Block d N × Fin d → SU2) (q : Block d N) (θ₁ : ℝ)
    (a : BL d s N q → SU2) {e : EL d s N q → SU2} (he : e ∉ ExtShell v q θ₁) :
    ∃ b ∈ shellBlocks q, mergeV v q a e ∈ BigT (s := s) b θ₁ := by
  rw [mem_extShell_iff v q θ₁ a e] at he
  push Not at he
  obtain ⟨y, κ, μ, h1, h2, h3, _, h5⟩ := he
  refine ⟨blk y, mem_shellBlocks.mpr ⟨h1, h2⟩, ?_⟩
  exact lt_of_lt_of_le h5 (halfTr_le_Tloc (blk y) _ y κ μ h3)

/-- **The remainder is a probability of NEIGHBOURING blocks' local actions**:
`P_v(ext ∉ ExtShell) ≤ Σ_{b ∈ shellBlocks q} P_v(T_b > θ₁)`, any `v`, any `N`. -/
theorem condLaw5_extShell_compl_le (β : ℝ) (v : Block d N × Fin d → SU2) (q : Block d N)
    (θ₁ : ℝ) :
    condLaw5 β v (extOf q ⁻¹' (ExtShell (s := s) v q θ₁)ᶜ) ≤
      ∑ b ∈ shellBlocks q, condLaw5 β v (BigT (s := s) b θ₁) := by
  set E := extOf (s := s) q ⁻¹' (ExtShell (s := s) v q θ₁)ᶜ with hEdef
  set U := ⋃ b ∈ shellBlocks q, BigT (s := s) b θ₁ with hUdef
  have hE : MeasurableSet E := measurable_extOf q (measurableSet_extShell v q θ₁).compl
  have hU : MeasurableSet U := Finset.measurableSet_biUnion _ fun b _ => measurableSet_bigT b θ₁
  refine le_trans ?_ (measure_biUnion_finset_le _ _)
  rw [← lintegral_indicator_one hE, ← lintegral_indicator_one hU,
    condLaw5_DLR_v β v q _ (measurable_one.indicator hE),
    condLaw5_DLR_v β v q _ (measurable_one.indicator hU)]
  refine lintegral_mono fun W => lintegral_mono fun a => ?_
  by_cases hW : extOf q W ∈ ExtShell v q θ₁
  · have : mergeV v q a (extOf q W) ∉ E := by
      simp only [hEdef, Set.mem_preimage, extOf_mergeV, Set.mem_compl_iff, not_not]; exact hW
    rw [Set.indicator_of_notMem this]; exact zero_le
  · obtain ⟨b, hb, hmem⟩ := mergeV_mem_bigT_of_not_extShell v q θ₁ a hW
    have : mergeV v q a (extOf q W) ∈ U := Set.mem_biUnion hb hmem
    rw [Set.indicator_of_mem this]
    exact Set.indicator_le_self' (fun _ _ => zero_le) _

/-- **THE ONE-STEP RECURSION (fully kernel-checked).**  For every `v` whose collar coarse links
are within `κ` of `1`, every `N`, and all thresholds `θ, θ₁`:
`P_v(T_q > θ) ≤ lfBound(β, θ, thetaExt κ θ₁) + Σ_{b ∈ shellBlocks q} P_v(T_b > θ₁)`. -/
theorem condLaw5_bigT_le_shell {β θ θ₁ κ : ℝ} (hβ : 1 ≤ β) (hκ : 0 ≤ κ)
    (v : Block d N × Fin d → SU2) (q : Block d N)
    (hv : MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v) :
    condLaw5 β v (BigT (s := s) q θ) ≤
      ENNReal.ofReal (lfBound d s β θ (thetaExt d s κ θ₁)) +
        ∑ b ∈ shellBlocks q, condLaw5 β v (BigT (s := s) b θ₁) :=
  (condLaw5_bigT_le hβ v q (measurableSet_extShell v q θ₁)
    (fun _ he => ⟨fun _ => 1, exists_fill_of_extShell hκ hv he⟩)).trans
    (add_le_add_right (condLaw5_extShell_compl_le β v q θ₁) _)

omit [NeZero N] in
/-- Global link smallness of the coarse field gives collar smallness at every block. -/
theorem collarCoarseSmall_of_forall {κ : ℝ} {v : Block d N × Fin d → SU2}
    (hv : ∀ qμ, qd (v qμ) SU2.one ≤ κ) (q : Block d N) :
    MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v :=
  fun b μ _ => hv (b, μ)

/-- **THE RECURSION FOR THE WORST BLOCK.**  With `M(θ) = sup_b P_v(T_b > θ)` and every coarse link
within `κ` of `1`: `M(θ) ≤ lfBound(β, θ, thetaExt κ θ₁) + (3^d − 1) · M(θ₁)`, every `N`. -/
theorem iSup_bigT_le_shell {β θ θ₁ κ : ℝ} (hβ : 1 ≤ β) (hκ : 0 ≤ κ)
    (v : Block d N × Fin d → SU2) (hv : ∀ qμ, qd (v qμ) SU2.one ≤ κ) :
    (⨆ q : Block d N, condLaw5 β v (BigT (s := s) q θ)) ≤
      ENNReal.ofReal (lfBound d s β θ (thetaExt d s κ θ₁)) +
        ((3 ^ d - 1 : ℕ) : ℝ≥0∞) * ⨆ b : Block d N, condLaw5 β v (BigT (s := s) b θ₁) := by
  refine iSup_le fun q => (condLaw5_bigT_le_shell (θ₁ := θ₁) hβ hκ v q
    (collarCoarseSmall_of_forall hv q)).trans ?_
  gcongr
  calc ∑ b ∈ shellBlocks q, condLaw5 β v (BigT (s := s) b θ₁)
      ≤ ∑ _b ∈ shellBlocks q, ⨆ b' : Block d N, condLaw5 β v (BigT (s := s) b' θ₁) :=
        Finset.sum_le_sum fun b _ => le_iSup (fun b' => condLaw5 β v (BigT (s := s) b' θ₁)) b
    _ = ((shellBlocks q).card : ℝ≥0∞) * ⨆ b' : Block d N, condLaw5 β v (BigT (s := s) b' θ₁) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr; exact_mod_cast card_shellBlocks_le q

/-! ### Non-vacuity of the hypothesis class -/

omit [NeZero s] [NeZero N] in
/-- A field with every link within `κ` of `1` has every plaquette deviation `≤ 8κ²`. -/
theorem pdev_le_of_links {κ : ℝ} (W : Link d s N → SU2) (hW : ∀ ℓ, qd (W ℓ) SU2.one ≤ κ)
    (x : Site d s N) (μ ν : Fin d) : pdev W x μ ν ≤ 8 * κ ^ 2 := by
  have h1 := MathIR.YM.BalabanStage11.qd_plaqT_le W (fun _ => SU2.one) (κ := κ) (fun ℓ => hW ℓ) x μ ν
  have h0 : qd (plaqT (fun _ : Link d s N => SU2.one) x μ ν) SU2.one = 0 :=
    qd_plaqT_eq_zero_of_links _ x μ ν fun _ => BalabanStage4Regularity.one_def
  have htri := qd_triangle (plaqT W x μ ν) (plaqT (fun _ : Link d s N => SU2.one) x μ ν) SU2.one
  have hq : qd (plaqT W x μ ν) SU2.one ≤ 4 * κ := by linarith
  have hnn := qd_nonneg (plaqT W x μ ν) SU2.one
  have hsq := pow_le_pow_left₀ hnn hq 2
  rw [qd_one_sq] at hsq
  simp only [chord] at hsq
  simp only [pdev, SU2.halfTr]
  nlinarith

/-- **NON-VACUITY.**  For `d ≥ 2` and every `κ > 0` there is a coarse field `v` that is NOT pure
gauge, has every coarse link within `κ` of `1` (hence `CollarCoarseSmall κ q v` at every `q`), and
whose exterior `e ≡ 1` lies in `ExtShell v q (8κ²)` at every block `q`, every `N`. -/
theorem extShell_nonvacuous (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) :
    ∃ v : Block d N × Fin d → SU2, ¬ IsPureGauge v ∧ (∀ qμ, qd (v qμ) SU2.one ≤ κ) ∧
      ∀ q : Block d N, (fun _ => (1 : SU2)) ∈ ExtShell (s := s) v q (8 * κ ^ 2) := by
  obtain ⟨hsmall, _, h3⟩ := homSmall_curved (N := N) hd hκ
  obtain ⟨_, hnp, _⟩ := h3 (fun _ => SU2.one)
  have hcg : cgauge (fun _ => SU2.one) (constV (N := N) (gCurv hd κ)) = constV (gCurv hd κ) := by
    funext qμ
    simp only [cgauge, SU2.one_mul]
    rw [show SU2.inv SU2.one = SU2.one by ext <;> simp [SU2.inv, SU2.one], SU2.mul_one]
  rw [hcg] at hnp
  refine ⟨constV (gCurv hd κ), hnp, fun qμ => hsmall qμ.2, fun q => ?_⟩
  intro y κ' μ' _ _ _ _
  refine pdev_le_of_links _ (fun ℓ => ?_) y κ' μ'
  by_cases hx : IsAx ℓ
  · obtain ⟨qμ, rfl⟩ := hx
    rw [mergeV_axLink]; exact hsmall qμ.2
  by_cases ht : IsTree ℓ
  · rw [mergeV_tree _ _ _ _ ht, ← BalabanStage4Regularity.one_def, qd_self]; exact hκ.le
  have hf : IsFree ℓ := ⟨ht, hx⟩
  by_cases hb : blk ℓ.1 = q
  · rw [mergeV_block _ q _ _ ⟨⟨⟨ℓ, hf.1⟩, hf.2⟩, hb⟩, ← BalabanStage4Regularity.one_def, qd_self]
    exact hκ.le
  · rw [mergeV_ext _ q _ _ ⟨⟨⟨ℓ, hf.1⟩, hf.2⟩, hb⟩, ← BalabanStage4Regularity.one_def, qd_self]
    exact hκ.le

/-! ## Part D. The region DLR: the smallest prerequisite for a region (contour) argument

Stage 12's `condLaw5_DLR_v` conditions ONE block's free links on everything else.  A contour
(Peierls) argument over a connected set `X` of bad blocks needs the same identity for the free
links of the whole region `X ∪ ∂X`.  Here: the DLR identity for the free links based in ANY finite
set `R` of blocks (two adjacent blocks, a block plus its collar, …), at any coarse field `v`. -/

/-- Free links based in the region `R`. -/
abbrev RL (d s N : ℕ) [NeZero s] [NeZero N] (R : Finset (Block d N)) :=
  {c : FL d s N // blk c.1.1.1 ∈ R}

/-- Free links based outside the region `R`. -/
abbrev XL (d s N : ℕ) [NeZero s] [NeZero N] (R : Finset (Block d N)) :=
  {c : FL d s N // blk c.1.1.1 ∉ R}

/-- Split free-link variables into region and exterior. -/
noncomputable def eSplitR (R : Finset (Block d N)) :
    (FL d s N → SU2) ≃ᵐ (RL d s N R → SU2) × (XL d s N R → SU2) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ => SU2) fun c : FL d s N => blk c.1.1.1 ∈ R

/-- Region configuration `a` glued to exterior `e`, tree links `1`, axis links `v`. -/
noncomputable def mergeR (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (a : RL d s N R → SU2) (e : XL d s N R → SU2) : Link d s N → SU2 :=
  setAx v (freeCfg ((eSplitR R).symm (a, e)))

/-- The exterior (free links outside `R`) of a configuration. -/
def extR (R : Finset (Block d N)) (W : Link d s N → SU2) : XL d s N R → SU2 := fun c => W c.1.1.1

theorem measurable_extR (R : Finset (Block d N)) : Measurable (extR (s := s) R) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem measurable_mergeR (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) :
    Measurable fun z : (RL d s N R → SU2) × (XL d s N R → SU2) => mergeR v R z.1 z.2 :=
  (measurable_setAx_const v).comp (measurable_freeCfg.comp (eSplitR R).symm.measurable)

theorem measurable_mergeR_left (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (e : XL d s N R → SU2) : Measurable fun a : RL d s N R → SU2 => mergeR v R a e :=
  (measurable_mergeR v R).comp (measurable_id.prodMk measurable_const)

theorem measurable_boltz_mergeR (β : ℝ) (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (e : XL d s N R → SU2) : Measurable fun a : RL d s N R → SU2 => boltz β (mergeR v R a e) :=
  (measurable_boltz β).comp (measurable_mergeR_left v R e)

theorem extR_mergeR (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) (a : RL d s N R → SU2)
    (e : XL d s N R → SU2) : extR R (mergeR v R a e) = e := by
  funext c
  simp only [extR, mergeR]
  rw [setAx_of_not v _ c.1.2, freeCfg_free _ ⟨c.1.1.2, c.1.2⟩]
  simp [eSplitR, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, c.2]

/-- Region normaliser. -/
noncomputable def specZR (β : ℝ) (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (e : XL d s N R → SU2) : ℝ≥0∞ :=
  ∫⁻ a, boltz β (mergeR v R a e) ∂prodHaar (RL d s N R)

theorem specZR_ne (β : ℝ) (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (e : XL d s N R → SU2) : specZR β v R e ≠ 0 ∧ specZR β v R e ≠ ⊤ := by
  constructor
  · refine (lt_of_lt_of_le ?_ (lintegral_mono fun a => (boltz_bounds β (mergeR v R a e)).1)).ne'
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  · refine (lt_of_le_of_lt (lintegral_mono fun a => (boltz_bounds β (mergeR v R a e)).2) ?_).ne
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top

/-- **The region specification kernel** at coarse field `v`:
`γ^v_R(e)(da) = Z_R(v,e)⁻¹ e^{−β S(a ∪ e ∪ v)} ∏_{ℓ free in R} dHaar(a_ℓ)`. -/
noncomputable def specKR (β : ℝ) (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (e : XL d s N R → SU2) : Measure (RL d s N R → SU2) :=
  (specZR β v R e)⁻¹ • (prodHaar (RL d s N R)).withDensity fun a => boltz β (mergeR v R a e)

theorem lintegral_specKR (β : ℝ) (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (e : XL d s N R → SU2) (F : (RL d s N R → SU2) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ a, F a ∂specKR β v R e =
      (specZR β v R e)⁻¹ * ∫⁻ a, boltz β (mergeR v R a e) * F a ∂prodHaar (RL d s N R) := by
  rw [specKR, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_boltz_mergeR β v R e) hF, smul_eq_mul]
  rfl

/-- The region kernel is a probability measure. -/
theorem specKR_univ (β : ℝ) (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (e : XL d s N R → SU2) : specKR β v R e Set.univ = 1 := by
  have h := lintegral_specKR β v R e (fun _ => 1) measurable_const
  simp only [lintegral_const, mul_one] at h
  rw [show ∫⁻ a, boltz β (mergeR v R a e) ∂prodHaar (RL d s N R) = specZR β v R e from rfl,
    ENNReal.inv_mul_cancel (specZR_ne β v R e).1 (specZR_ne β v R e).2, one_mul] at h
  exact h

/-- **REGION DLR at an arbitrary coarse field `v`.**  For every finite set `R` of blocks, the
region kernel `γ^v_R(e)` is a version of the conditional law of the free links based in `R`
given the free links outside `R` under `condLaw5 β v`:
`E_v[F] = E_v[ ∫ F(a ∪ ext_R W ∪ v) dγ^v_R(ext_R W)(a) ]`.  This is the TOWER identity; the
conditional-law reading (`γ^v_R` is a version of the conditional law given `ext_R`) follows by
applying it to `F · (G ∘ extR R)` and using `extR_mergeR`, which is `condLaw5_DLR_region_cond`
below.  `R = {q}` is Stage 12's one-block DLR up to the identification `RL {q} ≃ BL q`;
`R = {q, q'}` is the two-block DLR; `R = shellBlocks q ∪ {q}` the block-plus-collar DLR. -/
theorem condLaw5_DLR_region (β : ℝ) (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (F : (Link d s N → SU2) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ W, F W ∂condLaw5 β v =
      ∫⁻ W, (∫⁻ a, F (mergeR v R a (extR R W)) ∂specKR β v R (extR R W)) ∂condLaw5 β v := by
  obtain ⟨H, hHdef⟩ : ∃ H : (XL d s N R → SU2) → ℝ≥0∞,
      H = fun e => ∫⁻ a, F (mergeR v R a e) ∂specKR β v R e := ⟨_, rfl⟩
  have hbF : Measurable fun z : (RL d s N R → SU2) × (XL d s N R → SU2) =>
      boltz β (mergeR v R z.1 z.2) * F (mergeR v R z.1 z.2) :=
    ((measurable_boltz β).comp (measurable_mergeR v R)).mul (hF.comp (measurable_mergeR v R))
  have hb : Measurable fun z : (RL d s N R → SU2) × (XL d s N R → SU2) =>
      boltz β (mergeR v R z.1 z.2) :=
    (measurable_boltz β).comp (measurable_mergeR v R)
  have hHe : ∀ e, H e = (specZR β v R e)⁻¹ *
      ∫⁻ a, boltz β (mergeR v R a e) * F (mergeR v R a e) ∂prodHaar (RL d s N R) := fun e => by
    rw [hHdef]
    exact lintegral_specKR β v R e _ (hF.comp (measurable_mergeR_left v R e))
  have hZm : Measurable fun e => specZR β v R e :=
    Measurable.lintegral_prod_left' (μ := prodHaar (RL d s N R)) hb
  have hH : Measurable H := by
    have : H = fun e => (specZR β v R e)⁻¹ *
        ∫⁻ a, boltz β (mergeR v R a e) * F (mergeR v R a e) ∂prodHaar (RL d s N R) := funext hHe
    rw [this]
    exact hZm.inv.mul (Measurable.lintegral_prod_left' (μ := prodHaar (RL d s N R)) hbF)
  have hext : ∀ b : FL d s N → SU2, extR R (setAx v (freeCfg b)) = ((eSplitR R) b).2 := by
    intro b; funext c
    simp only [extR, eSplitR, MeasurableEquiv.piEquivPiSubtypeProd_apply]
    rw [setAx_of_not v _ c.1.2]
    exact freeCfg_free b ⟨c.1.1.2, c.1.2⟩
  have hmerge : ∀ b : FL d s N → SU2,
      mergeR v R ((eSplitR R) b).1 ((eSplitR R) b).2 = setAx v (freeCfg b) := by
    intro b
    simp only [mergeR, Prod.mk.eta, MeasurableEquiv.symm_apply_apply]
  have hmp : MeasurePreserving (eSplitR R) (Measure.pi fun _ : FL d s N => su2Haar)
      ((prodHaar (RL d s N R)).prod (prodHaar (XL d s N R))) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : FL d s N => su2Haar)
      (fun c : FL d s N => blk c.1.1.1 ∈ R)
  have hL : ∫⁻ b, boltz β (setAx v (freeCfg b)) * F (setAx v (freeCfg b))
        ∂Measure.pi (fun _ : FL d s N => su2Haar) =
      ∫⁻ e, ∫⁻ a, boltz β (mergeR v R a e) * F (mergeR v R a e) ∂prodHaar (RL d s N R)
        ∂prodHaar (XL d s N R) := by
    have h1 := hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding (eSplitR R))
      (fun z => boltz β (mergeR v R z.1 z.2) * F (mergeR v R z.1 z.2))
    simp only [hmerge] at h1
    rw [h1, lintegral_prod_symm _ hbF.aemeasurable]
  have hR : ∫⁻ b, boltz β (setAx v (freeCfg b)) * H (extR R (setAx v (freeCfg b)))
        ∂Measure.pi (fun _ : FL d s N => su2Haar) =
      ∫⁻ e, ∫⁻ a, boltz β (mergeR v R a e) * F (mergeR v R a e) ∂prodHaar (RL d s N R)
        ∂prodHaar (XL d s N R) := by
    have hbH : Measurable fun z : (RL d s N R → SU2) × (XL d s N R → SU2) =>
        boltz β (mergeR v R z.1 z.2) * H z.2 := hb.mul (hH.comp measurable_snd)
    have h1 := hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding (eSplitR R))
      (fun z => boltz β (mergeR v R z.1 z.2) * H z.2)
    simp only [hmerge] at h1
    simp only [hext]
    rw [h1, lintegral_prod_symm _ hbH.aemeasurable]
    refine lintegral_congr fun e => ?_
    simp only []
    rw [lintegral_mul_const _ (measurable_boltz_mergeR β v R e), hHe e]
    have hZ := specZR_ne β v R e
    rw [show (∫⁻ a, boltz β (mergeR v R a e) ∂prodHaar (RL d s N R)) = specZR β v R e from rfl]
    have hc := ENNReal.mul_inv_cancel hZ.1 hZ.2
    calc _ = (specZR β v R e * (specZR β v R e)⁻¹) *
          ∫⁻ a, boltz β (mergeR v R a e) * F (mergeR v R a e) ∂prodHaar (RL d s N R) := by ring
      _ = _ := by rw [hc, one_mul]
  have hRHS : (fun W => ∫⁻ a, F (mergeR v R a (extR R W)) ∂specKR β v R (extR R W)) =
      fun W => H (extR R W) := by rw [hHdef]
  rw [hRHS, lintegral_condLaw5_FL_v β v F hF,
    lintegral_condLaw5_FL_v β v (fun W => H (extR R W)) (hH.comp (measurable_extR R)), hL]
  congr 1
  rw [← hR]

/-- **Conditional-law form of the region DLR.**  For every measurable `F` and every measurable
function `G` of the exterior `ext_R W`:
`E_v[F · G(ext_R)] = E_v[(∫ F(a ∪ ext_R W ∪ v) dγ^v_R(ext_R W)(a)) · G(ext_R W)]`,
i.e. `γ^v_R(ext_R W)` is a version of the conditional law of the region's free links given the
exterior free links. -/
theorem condLaw5_DLR_region_cond (β : ℝ) (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (F : (Link d s N → SU2) → ℝ≥0∞) (hF : Measurable F)
    (G : (XL d s N R → SU2) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ W, F W * G (extR R W) ∂condLaw5 β v =
      ∫⁻ W, (∫⁻ a, F (mergeR v R a (extR R W)) ∂specKR β v R (extR R W)) * G (extR R W)
        ∂condLaw5 β v := by
  have hm : Measurable fun W : Link d s N → SU2 => F W * G (extR R W) :=
    hF.mul (hG.comp (measurable_extR R))
  rw [condLaw5_DLR_region β v R (fun W => F W * G (extR R W)) hm]
  refine lintegral_congr fun W => ?_
  simp only [extR_mergeR]
  exact lintegral_mul_const _ (hF.comp (measurable_mergeR_left v R _))

/-- The region-exterior event does not see the region: membership in `extR R ⁻¹' G` is
independent of the region configuration. -/
theorem mem_extR_indep (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (G : Set (XL d s N R → SU2)) (a a' : RL d s N R → SU2) (e : XL d s N R → SU2) :
    mergeR v R a e ∈ extR R ⁻¹' G ↔ mergeR v R a' e ∈ extR R ⁻¹' G := by
  simp only [Set.mem_preimage, extR_mergeR]

/-- **Two-block DLR** (the smallest instance beyond Stage 12): `R = {q, q'}`. -/
theorem condLaw5_DLR_twoBlock (β : ℝ) (v : Block d N × Fin d → SU2) (q q' : Block d N)
    (F : (Link d s N → SU2) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ W, F W ∂condLaw5 β v =
      ∫⁻ W, (∫⁻ a, F (mergeR v {q, q'} a (extR {q, q'} W)) ∂specKR β v {q, q'} (extR {q, q'} W))
        ∂condLaw5 β v :=
  condLaw5_DLR_region β v {q, q'} F hF

/-! ## Headline -/

/-- **HEADLINE (Stage 15).**  For `d ≥ 2`, every torus size `L`:
1. (exterior regularity) on `ExtShell v q θ₁`, with collar coarse links within `κ` of `1`, the
   exterior lies in Stage 12's `BE (κ + (d−1)(s−1)s√(2θ₁)) q`;
2. (THE EXTENSION LEMMA) the filling `a0 ≡ 1` then has `T_q(a0 ∪ e ∪ v) ≤ thetaExt d s κ θ₁`;
3. (closed form) `thetaExt d s κ θ₁ = 32 d² s^d (2κ + (d−1)(s−1)s√(2θ₁))²`;
4. (structural exterior-measurability) `ExtShell` is measurable and membership is the same
   statement about the actual configuration for EVERY block filling `a`;
5. (composition, one-step recursion) `P_v(T_q > θ) ≤ lfBound(β, θ, thetaExt κ θ₁) +
   Σ_{b ∈ shellBlocks q} P_v(T_b > θ₁)`;
6. (N-uniform shell) `|shellBlocks q| ≤ 3^d − 1`;
7. (worst-block recursion) `sup_q P_v(T_q > θ) ≤ lfBound + (3^d − 1)·sup_b P_v(T_b > θ₁)`;
8. (non-vacuity) for every `κ > 0` a non-pure-gauge `v` with all coarse links within `κ` of `1`
   has `e ≡ 1 ∈ ExtShell v q (8κ²)` at every block;
9. (region DLR) the DLR identity for the free links of any finite set of blocks. -/
theorem stage15_extension (hd : 2 ≤ d) :
    (∀ (L : ℕ) [NeZero L] {κ θ₁ : ℝ}, 0 ≤ κ → ∀ (q : Block d L) (v : Block d L × Fin d → SU2),
      MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v →
      ∀ e ∈ ExtShell (s := s) v q θ₁, e ∈ BE (extEps d s κ θ₁) q) ∧
    (∀ (L : ℕ) [NeZero L] {κ θ₁ : ℝ}, 0 ≤ κ → ∀ (q : Block d L) (v : Block d L × Fin d → SU2),
      MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v →
      ∀ e ∈ ExtShell (s := s) v q θ₁, Tloc q (mergeV v q (fun _ => 1) e) ≤ thetaExt d s κ θ₁) ∧
    (∀ κ θ₁ : ℝ, thetaExt d s κ θ₁ =
      32 * (d : ℝ) ^ 2 * (s : ℝ) ^ d * (2 * κ + (regLen d s : ℝ) * s * Real.sqrt (2 * θ₁)) ^ 2) ∧
    (∀ (L : ℕ) [NeZero L] (v : Block d L × Fin d → SU2) (q : Block d L) (θ₁ : ℝ),
      MeasurableSet (ExtShell (s := s) v q θ₁) ∧
      ∀ (a : BL d s L q → SU2) (e : EL d s L q → SU2),
        e ∈ ExtShell v q θ₁ ↔ ∀ (y : Site d s L) (κ μ : Fin d), InCollar q (blk y) → blk y ≠ q →
          Tch (blk y) y κ μ → ¬ Tch q y κ μ → pdev (mergeV v q a e) y κ μ ≤ θ₁) ∧
    (∀ (L : ℕ) [NeZero L] {β θ θ₁ κ : ℝ}, 1 ≤ β → 0 ≤ κ → ∀ (v : Block d L × Fin d → SU2)
      (q : Block d L), MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v →
        condLaw5 β v (BigT (s := s) q θ) ≤
          ENNReal.ofReal (lfBound d s β θ (thetaExt d s κ θ₁)) +
            ∑ b ∈ shellBlocks q, condLaw5 β v (BigT (s := s) b θ₁)) ∧
    (∀ (L : ℕ) [NeZero L] (q : Block d L), (shellBlocks q).card ≤ 3 ^ d - 1) ∧
    (∀ (L : ℕ) [NeZero L] {β θ θ₁ κ : ℝ}, 1 ≤ β → 0 ≤ κ → ∀ v : Block d L × Fin d → SU2,
      (∀ qμ, qd (v qμ) SU2.one ≤ κ) →
        (⨆ q : Block d L, condLaw5 β v (BigT (s := s) q θ)) ≤
          ENNReal.ofReal (lfBound d s β θ (thetaExt d s κ θ₁)) +
            ((3 ^ d - 1 : ℕ) : ℝ≥0∞) * ⨆ b : Block d L, condLaw5 β v (BigT (s := s) b θ₁)) ∧
    (∀ (L : ℕ) [NeZero L] {κ : ℝ}, 0 < κ → ∃ v : Block d L × Fin d → SU2, ¬ IsPureGauge v ∧
      (∀ qμ, qd (v qμ) SU2.one ≤ κ) ∧
      ∀ q : Block d L, (fun _ => (1 : SU2)) ∈ ExtShell (s := s) v q (8 * κ ^ 2)) ∧
    (∀ (L : ℕ) [NeZero L] (β : ℝ) (v : Block d L × Fin d → SU2) (R : Finset (Block d L))
      (F : (Link d s L → SU2) → ℝ≥0∞), Measurable F →
        ∫⁻ W, F W ∂condLaw5 β v =
          ∫⁻ W, (∫⁻ a, F (mergeR v R a (extR R W)) ∂specKR β v R (extR R W)) ∂condLaw5 β v) :=
  ⟨fun _ _ _ _ hκ _ _ hv _ he => mem_BE_of_extShell hκ hv he,
    fun _ _ _ _ hκ _ _ hv _ he => exists_fill_of_extShell hκ hv he,
    fun κ θ₁ => thetaExt_eq d s κ θ₁,
    fun _ _ v q θ₁ => ⟨measurableSet_extShell v q θ₁, fun a e => mem_extShell_iff v q θ₁ a e⟩,
    fun _ _ _ _ _ _ hβ hκ v q hv => condLaw5_bigT_le_shell hβ hκ v q hv,
    fun _ _ q => card_shellBlocks_le q,
    fun _ _ _ _ _ _ hβ hκ v hv => iSup_bigT_le_shell hβ hκ v hv,
    fun _ _ _ hκ => extShell_nonvacuous hd hκ,
    fun _ _ β v R F hF => condLaw5_DLR_region β v R F hF⟩

end MathIR.YM.BalabanStage15

#print axioms MathIR.YM.BalabanStage15.linkPos_zero
#print axioms MathIR.YM.BalabanStage15.cell_eq_of_isAx
#print axioms MathIR.YM.BalabanStage15.eq_one_of_internal_not_mem
#print axioms MathIR.YM.BalabanStage15.qd_plaqT_le_of_pdev_le
#print axioms MathIR.YM.BalabanStage15.qd_plaqT_eq_zero_of_links
#print axioms MathIR.YM.BalabanStage15.qd_plaqT_diag
#print axioms MathIR.YM.BalabanStage15.reg_cross_ext
#print axioms MathIR.YM.BalabanStage15.pdev_mergeV_of_not_tch
#print axioms MathIR.YM.BalabanStage15.mem_extShell_iff
#print axioms MathIR.YM.BalabanStage15.measurableSet_extShell
#print axioms MathIR.YM.BalabanStage15.thetaExt_eq
#print axioms MathIR.YM.BalabanStage15.locSmall_of_collar
#print axioms MathIR.YM.BalabanStage15.not_tch_internal
#print axioms MathIR.YM.BalabanStage15.qd_internal_le_of_extShell
#print axioms MathIR.YM.BalabanStage15.qd_straddle_le_of_extShell
#print axioms MathIR.YM.BalabanStage15.mem_BE_of_extShell
#print axioms MathIR.YM.BalabanStage15.exists_fill_of_extShell
#print axioms MathIR.YM.BalabanStage15.card_shellBlocks_le
#print axioms MathIR.YM.BalabanStage15.mergeV_mem_bigT_of_not_extShell
#print axioms MathIR.YM.BalabanStage15.condLaw5_extShell_compl_le
#print axioms MathIR.YM.BalabanStage15.condLaw5_bigT_le_shell
#print axioms MathIR.YM.BalabanStage15.iSup_bigT_le_shell
#print axioms MathIR.YM.BalabanStage15.pdev_le_of_links
#print axioms MathIR.YM.BalabanStage15.extShell_nonvacuous
#print axioms MathIR.YM.BalabanStage15.extR_mergeR
#print axioms MathIR.YM.BalabanStage15.specZR_ne
#print axioms MathIR.YM.BalabanStage15.specKR_univ
#print axioms MathIR.YM.BalabanStage15.condLaw5_DLR_region
#print axioms MathIR.YM.BalabanStage15.condLaw5_DLR_region_cond
#print axioms MathIR.YM.BalabanStage15.mem_extR_indep
#print axioms MathIR.YM.BalabanStage15.condLaw5_DLR_twoBlock
#print axioms MathIR.YM.BalabanStage15.stage15_extension
