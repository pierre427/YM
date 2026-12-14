/-
  MathIR/YM/BalabanStage17BackgroundField.lean
  --------------------------------------------
  Bałaban programme, Stage 17 (bridge round 2, 2026-12-02): an ADDITIVE (action-based,
  background-field-type) exterior certificate for the intermediate band of R2.
  Toolchain: the `math_ir` package's `leanprover/lean4:v4.32.0`, Mathlib.
  Imports (not edited): `BalabanStage16SmallField` (hence Stages 2–16).
  Report: `ym_bridge_round2/BALABAN_STAGE17_REPORT.md`.

  Everything is on the SAME prescribed conditional law `condLaw5 β v` as Stages 14–16.  Nothing is
  transferred to any other measure.

  Kernel-checked (axioms `propext, Classical.choice, Quot.sound` at most):
  A. (additive regularity, Cauchy–Schwarz on DISTINCT cells) `reg_internal_add`, `reg_cross_add`,
     `link_le_bAct`: in a block `b` with tree links `1`, every link `(r, α)` based in `b` obeys
     `‖W − 1‖ ≤ ‖v(b,α) − 1‖ + √(2 (d−1)(s−1) s · A_b)`, where `A_b = bAct W b P` is the ADDITIVE
     action `Σ (1 − ½ tr U_p)` of the plaquettes based in `b`, touching `b`, not excluded by `P`.
     The axial and crossing paths visit distinct cells (`belowSet`, `crossSet`), so the path sum of
     plaquette radii is bounded by √(path length × Σ of squares) without repetition.
  B. (one-block certificate) `AddShell v q θ` (every collar block `b ≠ q` has `A_b ≤ θ`, counting
     only plaquettes NOT touching `q`; exterior-measurable, `mem_addShell_iff`).
     `exists_fill_of_addShell`: `T_q(1 ∪ e ∪ v) ≤ thetaAdd d s κ θ = 32 d² s^d (2κ + √(2(d−1)(s−1)sθ))²`.
     Residue `A_b ≤ T_b` (`bAct_le_Tloc`), sharp recursion `condLaw5_bigT_le_addShell_sharp`.
  C. (region) `RAddShell v R θ`, region extension `Tloc_mergeR_one_le_add`, the generic contour step
     for ANY exterior-measurable certified event (`specKR_allBad_le_of_cert`,
     `condLaw5_allBad_cert_le`), and the two-threshold bound `condLaw5_allBad_add_le` with the SAME
     residue as Stage 16 (`Σ_{b ∈ outerShell R} P_v(T_b > θ_S)`).
  D. (comparison) `thetaExt_zero_eq_mul`: at `κ = 0`, `C_ext = (d−1)(s−1)s · C_bf`, with
     `C_bf = 64 d² s^d (d−1)(s−1)s` (`thetaAdd_zero`); `constants_d4_s2`: `C_bf = 98,304`,
     `C_ext = 589,824`; `thetaAdd_le_thetaExt`; `certRate_add_le_regionRate`.  Event inclusions
     `RAddShell θ ⊆ RShell θ ⊆ RAddShell (d² s^d θ)`.  Non-vacuity `addShell_nonvacuous`.
  HEADLINE `stage17_background_field`.

  classification: derived_lemma.  Classical.
  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").  Route-specific (R) in the necessity audit's classification.

  what_it_does_not_establish:
  - The intermediate band does NOT close.  The two-threshold condition becomes
    `θ_L > 3·C_bf·θ_S + O(n log β / β)` (`294,912 θ_S` at `d = 4, s = 2, κ = 0`, against Stage 16's
    `1,769,472 θ_S`), and the residue is still `P_v(T_b > θ_S)` for neighbouring blocks.  Any
    deterministic constant `≥ 1` leaves the fluctuation-floor obstruction of Stage 16 in place
    (report §4).
  - The certificate is the filling `1` in block-axial gauge, not the true minimiser; no Gaussian
    background-field covariance, no `K_q⁻¹ h(e)` quadratic form, no cluster expansion.
  - The `κ`-floor (`θ_L > 384 d² s^d κ²`) is unchanged; `CollarCoarseSmall κ` is link-level, not
    gauge-covariant.  No holonomy/flux hypothesis (route C) is used.
  - The frequency of the premise (`P_v(RAddShell^c)`) is only related to neighbours' tails; no
    bound making it small is proved.
  - No RG step, no UV stability, no mass gap.
  - Does NOT verify `src/mlx2/` inference runtime code (`scope: "mlx2_runtime"` is separate).
-/
import MathIR.YM.BalabanStage16SmallField

set_option maxHeartbeats 1000000
set_option autoImplicit false

open scoped BigOperators ENNReal Matrix
open Finset Filter Topology
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.BalabanStage17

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
open MathIR.YM.BalabanStage15
open MathIR.YM.BalabanStage16
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar

variable {d s N : ℕ} [NeZero s] [NeZero N]

/-! ## Part A. Additive (Cauchy–Schwarz) regularity along axial paths with distinct cells -/

/-- Two-term Cauchy–Schwarz: `x² ≤ mA, y² ≤ nB ⇒ (x+y)² ≤ (m+n)(A+B)`. -/
theorem cs_two {x y A B m n : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hxA : x ^ 2 ≤ m * A) (hyB : y ^ 2 ≤ n * B) :
    (x + y) ^ 2 ≤ (m + n) * (A + B) := by
  rcases hm.eq_or_lt with hm0 | hm'
  · subst hm0
    have hx0 : x = 0 := by nlinarith
    subst hx0; nlinarith
  rcases hn.eq_or_lt with hn0 | hn'
  · subst hn0
    have hy0 : y = 0 := by nlinarith
    subst hy0; nlinarith
  have h1 : 0 ≤ (m + n) * n * (m * A - x ^ 2) := mul_nonneg (by positivity) (by linarith)
  have h2 : 0 ≤ (m + n) * m * (n * B - y ^ 2) := mul_nonneg (by positivity) (by linarith)
  have key : m * n * (x + y) ^ 2 ≤ m * n * ((m + n) * (A + B)) := by
    nlinarith [sq_nonneg (n * x - m * y)]
  exact le_of_mul_le_mul_left key (mul_pos hm' hn')

/-- Cells strictly below `r` along the `μ`-axial path: componentwise `≤ r`, equal to `r` in every
coordinate `≥ μ`, and different from `r`. -/
noncomputable def belowSet (r : Cell d s) (μ : Fin d) : Finset (Cell d s) := by
  classical
  exact Finset.univ.filter fun c => (∀ j, c j ≤ r j) ∧ (∀ j, μ ≤ j → c j = r j) ∧ c ≠ r

omit [NeZero s] in
theorem mem_belowSet {r c : Cell d s} {μ : Fin d} :
    c ∈ belowSet r μ ↔ (∀ j, c j ≤ r j) ∧ (∀ j, μ ≤ j → c j = r j) ∧ c ≠ r := by
  classical
  simp [belowSet]

/-- Cells used by the crossing path of `(r, α)`: componentwise `≤ r` and of strictly smaller
transverse level `∑_{j ≠ α} c_j`. -/
noncomputable def crossSet (r : Cell d s) (α : Fin d) : Finset (Cell d s) := by
  classical
  exact Finset.univ.filter fun c => (∀ j, c j ≤ r j) ∧
    ∑ j ∈ Finset.univ.filter (· ≠ α), (c j).val < ∑ j ∈ Finset.univ.filter (· ≠ α), (r j).val

omit [NeZero s] in
theorem mem_crossSet {r c : Cell d s} {α : Fin d} :
    c ∈ crossSet r α ↔ (∀ j, c j ≤ r j) ∧
      ∑ j ∈ Finset.univ.filter (· ≠ α), (c j).val < ∑ j ∈ Finset.univ.filter (· ≠ α), (r j).val := by
  classical
  simp [crossSet]

omit [NeZero s] in
theorem cellPred_le (r : Cell d s) (κ : Fin d) (j : Fin d) : cellPred r κ j ≤ r j := by
  by_cases h : j = κ
  · subst h; rw [Fin.le_iff_val_le_val, cellPred_val_self]; omega
  · rw [cellPred_val_ne h]

/-- **ADDITIVE INTERNAL REGULARITY.**  If every internal plaquette at cell `r` of block `q` obeys
`‖U_p − 1‖² ≤ G r` (`G ≥ 0`), then in the block-axial gauge the in-block link `(r, μ)` obeys
`‖W − 1‖² ≤ (∑_{j<μ} r_j) · ∑_{c ∈ belowSet r μ} G c`: the axial path visits DISTINCT cells, so
Cauchy–Schwarz turns the path sum into a sum of the cell weights without repetition. -/
theorem reg_internal_add (U : Link d s N → SU2) (q : Block d N) (G : Cell d s → ℝ)
    (hG : ∀ c, 0 ≤ G c)
    (hP : ∀ (r : Cell d s) (κ μ : Fin d), (r κ).val + 1 < s → (r μ).val + 1 < s →
      qd (plaqT U (siteEquiv s N d (q, r)) κ μ) SU2.one ^ 2 ≤ G r)
    (μ : Fin d) : ∀ (n : ℕ) (r : Cell d s), (r μ).val + 1 < s →
      ∑ j ∈ Finset.univ.filter (· < μ), (r j).val = n →
      qd (gaugeT (axGauge U) U (siteEquiv s N d (q, r), μ)) SU2.one ^ 2 ≤
        n * ∑ c ∈ belowSet r μ, G c := by
  intro n
  induction n with
  | zero =>
    intro r hμ hsum
    have hz : ∀ j < μ, (r j).val = 0 := fun j hj =>
      (Finset.sum_eq_zero_iff.mp hsum) j (by simp [hj])
    rw [tree_link U q r μ hz hμ, qd_self]; simp
  | succ n ih =>
    intro r hμ hsum
    set T := Finset.univ.filter fun j : Fin d => j < μ ∧ (r j).val ≠ 0 with hT
    have hTne : T.Nonempty := by
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty] at hcon
      have : ∑ j ∈ Finset.univ.filter (· < μ), (r j).val = 0 :=
        Finset.sum_eq_zero fun j hj => by
          by_contra hne
          have : j ∈ T := by simp only [hT, Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2, hne⟩
          rw [hcon] at this; simp at this
      omega
    set κ := T.min' hTne with hκ
    have hκT : κ ∈ T := Finset.min'_mem T hTne
    simp only [hT, Finset.mem_filter] at hκT
    obtain ⟨-, hκμ, hκ0⟩ := hκT
    have hmin : ∀ j < κ, (r j).val = 0 := by
      intro j hj
      by_contra hne
      have : κ ≤ j := Finset.min'_le T j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hj hκμ, hne⟩)
      exact absurd hj (not_lt.mpr this)
    set r' := cellPred r κ with hr'
    have hκne : κ ≠ μ := ne_of_lt hκμ
    have hr'μ : r' μ = r μ := cellPred_val_ne (Ne.symm hκne)
    have hr'κ : (r' κ).val + 1 = (r κ).val := by rw [hr', cellPred_val_self]; omega
    have hr'κs : (r' κ).val + 1 < s := by rw [hr'κ]; exact (r κ).isLt
    have hr'μs : (r' μ).val + 1 < s := by rw [hr'μ]; exact hμ
    have hsum' : ∑ j ∈ Finset.univ.filter (· < μ), (r' j).val = n := by
      have := sum_cellPred r κ (Finset.univ.filter (· < μ)) (by simp [hκμ]) hκ0
      rw [show cellPred r κ = r' from rfl] at this
      omega
    have hIH := ih r' hr'μs hsum'
    set x' := siteEquiv s N d (q, r') with hx'
    have hxκ : x' + unitVec κ = siteEquiv s N d (q, r) := by
      rw [hx', ← siteEquiv_update q r' κ (r κ) (by omega), hr', update_cellPred]
    set rμ := Function.update r' μ ⟨(r' μ).val + 1, hr'μs⟩ with hrμ
    have hxμ : x' + unitVec μ = siteEquiv s N d (q, rμ) := by
      rw [hx', ← siteEquiv_update q r' μ ⟨(r' μ).val + 1, hr'μs⟩ rfl]
    have hA : gaugeT (axGauge U) U (x', κ) = SU2.one := by
      refine tree_link U q r' κ (fun j hj => ?_) hr'κs
      rw [hr', cellPred_val_ne (ne_of_lt hj)]; exact hmin j hj
    have hC : gaugeT (axGauge U) U (x' + unitVec μ, κ) = SU2.one := by
      rw [hxμ]
      refine tree_link U q rμ κ (fun j hj => ?_) ?_
      · rw [hrμ, Function.update_of_ne (ne_of_lt (lt_trans hj hκμ)), hr',
          cellPred_val_ne (ne_of_lt hj)]
        exact hmin j hj
      · rw [hrμ, Function.update_of_ne hκne]; exact hr'κs
    have hstep := qd_plaq_step (gaugeT (axGauge U) U (x', κ))
      (gaugeT (axGauge U) U (x' + unitVec κ, μ)) (gaugeT (axGauge U) U (x' + unitVec μ, κ))
      (gaugeT (axGauge U) U (x', μ))
    rw [← plaqT_unfold, qd_plaqT_gaugeT, hA, hC, qd_self, hxκ] at hstep
    have hp := hP r' κ μ hr'κs hr'μs
    have htri := qd_triangle (gaugeT (axGauge U) U (siteEquiv s N d (q, r), μ))
      (gaugeT (axGauge U) U (x', μ)) SU2.one
    -- the cell sum: belowSet r' ∪ {r'} ⊆ belowSet r, disjointly
    have hnot : r' ∉ belowSet r' μ := fun h => (mem_belowSet.mp h).2.2 rfl
    have hsub : insert r' (belowSet r' μ) ⊆ belowSet r μ := by
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · refine mem_belowSet.mpr ⟨cellPred_le r κ, fun j hj => ?_, fun h => ?_⟩
        · exact cellPred_val_ne (fun h => absurd (h ▸ hj) (not_le.mpr hκμ))
        · have : (r' κ).val = (r κ).val := by rw [h]
          omega
      · obtain ⟨h1, h2, h3⟩ := mem_belowSet.mp hc
        refine mem_belowSet.mpr ⟨fun j => (h1 j).trans (cellPred_le r κ j), fun j hj => ?_,
          fun h => ?_⟩
        · rw [h2 j hj]; exact cellPred_val_ne (fun h => absurd (h ▸ hj) (not_le.mpr hκμ))
        · have := h1 κ
          rw [h, Fin.le_iff_val_le_val] at this
          omega
    have hsumle : G r' + ∑ c ∈ belowSet r' μ, G c ≤ ∑ c ∈ belowSet r μ, G c := by
      rw [← Finset.sum_insert hnot]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => hG c
    have hS0 : 0 ≤ ∑ c ∈ belowSet r' μ, G c := Finset.sum_nonneg fun c _ => hG c
    have hcs := cs_two (qd_nonneg _ _) (qd_nonneg _ _) (Nat.cast_nonneg n) zero_le_one hS0 (hG r')
      hIH (by rw [one_mul]; exact hp)
    have hX : qd (gaugeT (axGauge U) U (siteEquiv s N d (q, r), μ)) SU2.one ≤
        qd (gaugeT (axGauge U) U (x', μ)) SU2.one + qd (plaqT U x' κ μ) SU2.one := by linarith
    have hX2 := pow_le_pow_left₀ (qd_nonneg _ _) hX 2
    push_cast
    nlinarith

/-- **ADDITIVE EXTERIOR CROSSING REGULARITY.**  In a block `b` with tree links `1`, if every
internal and every used face-straddling plaquette at cell `r` obeys `‖U_p − 1‖² ≤ G r`
(`G ≥ 0`), then the crossing link `(r, α)` (`r_α = s − 1`) obeys
`‖W − 1‖ ≤ ‖W(axLink(b,α)) − 1‖ + z` with `z² ≤ (∑_{j≠α} r_j)·s·∑_{c ∈ crossSet r α} G c`.
All cells visited (straddle cells and the internal sub-paths) are distinct. -/
theorem reg_cross_add (W : Link d s N → SU2) (hT : ∀ ℓ, IsTree ℓ → W ℓ = 1) (b : Block d N)
    (α : Fin d) (G : Cell d s → ℝ) (hG : ∀ c, 0 ≤ G c)
    (hI : ∀ (r : Cell d s) (κ μ : Fin d), (r κ).val + 1 < s → (r μ).val + 1 < s →
      qd (plaqT W (siteEquiv s N d (b, r)) κ μ) SU2.one ^ 2 ≤ G r)
    (hS : ∀ (r : Cell d s) (κ : Fin d), κ ≠ α → (r α).val + 1 = s → (r κ).val + 1 < s →
      (∀ j < κ, j ≠ α → (r j).val = 0) →
      qd (plaqT W (siteEquiv s N d (b, r)) κ α) SU2.one ^ 2 ≤ G r) :
    ∀ (n : ℕ) (r : Cell d s), (r α).val + 1 = s →
      ∑ j ∈ Finset.univ.filter (· ≠ α), (r j).val = n →
      ∃ z : ℝ, 0 ≤ z ∧ z ^ 2 ≤ ((n : ℝ) * s) * ∑ c ∈ crossSet r α, G c ∧
        qd (W (siteEquiv s N d (b, r), α)) SU2.one ≤ qd (W (axLink (b, α))) SU2.one + z := by
  have hg := gaugeFix_of_tree W hT
  intro n
  induction n with
  | zero =>
    intro r hα hsum
    refine ⟨0, le_rfl, by simp, ?_⟩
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
    obtain ⟨z', hz'0, hz'2, hz'⟩ := ih r' hr'αs hsum'
    set x' := siteEquiv s N d (b, r') with hx'
    have hxκ : x' + unitVec κ = siteEquiv s N d (b, r) := by
      rw [hx', ← siteEquiv_update b r' κ (r κ) (by omega), hr', update_cellPred]
    have hxα : x' + unitVec α = siteEquiv s N d (b + Pi.single α 1, Function.update r' α 0) :=
      siteEquiv_cross b r' α hr'αs
    have hC : W (x' + unitVec α, κ) = 1 := by
      rw [hxα]
      refine hT _ ((isTree_siteEquiv _ _ _).mpr ⟨fun j hj => ?_, ?_⟩)
      · by_cases hjα : j = α
        · subst hjα; simp
        · rw [Function.update_of_ne hjα]; exact hmin' j hj hjα
      · rw [Function.update_of_ne hκα]; exact hr'κs
    -- the in-block link `(r', κ)`: additive internal regularity, at most `s − 1` steps
    have hAint := reg_internal_add W b G hG hI κ _ r' hr'κs rfl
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
    have hBnn : 0 ≤ ∑ c ∈ belowSet r' κ, G c := Finset.sum_nonneg fun c _ => hG c
    have hs1nn : (0 : ℝ) ≤ (s : ℝ) - 1 := by
      have : (1 : ℝ) ≤ s := by exact_mod_cast NeZero.pos s
      linarith
    have hA : qd (W (x', κ)) SU2.one ^ 2 ≤ ((s : ℝ) - 1) * ∑ c ∈ belowSet r' κ, G c := by
      refine hAint.trans ?_
      rw [← hs1]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn') hBnn
    have hstep := qd_plaq_step (W (x', κ)) (W (x' + unitVec κ, α)) (W (x' + unitVec α, κ))
      (W (x', α))
    rw [← plaqT_unfold, hxκ, hC, ← BalabanStage4Regularity.one_def, qd_self] at hstep
    have hP := hS r' κ hκα hr'αs hr'κs hmin'
    have htri := qd_triangle (W (siteEquiv s N d (b, r), α)) (W (x', α)) SU2.one
    -- the step block: `a + p` with `(a + p)² ≤ s · (Σ_{belowSet r' κ} G + G r')`
    have hw := cs_two (qd_nonneg (W (x', κ)) SU2.one)
      (qd_nonneg (plaqT W x' κ α) SU2.one) hs1nn zero_le_one hBnn (hG r') hA
      (by rw [one_mul]; exact hP)
    -- the cell sets
    have hlev_le : ∀ c : Cell d s, (∀ j, c j ≤ r' j) →
        ∑ j ∈ Finset.univ.filter (· ≠ α), (c j).val ≤
          ∑ j ∈ Finset.univ.filter (· ≠ α), (r' j).val :=
      fun c hc => Finset.sum_le_sum fun j _ => Fin.le_iff_val_le_val.mp (hc j)
    have hlev_below : ∀ c ∈ belowSet r' κ,
        ∑ j ∈ Finset.univ.filter (· ≠ α), (c j).val =
          ∑ j ∈ Finset.univ.filter (· ≠ α), (r' j).val := by
      intro c hc
      obtain ⟨h1, h2, -⟩ := mem_belowSet.mp hc
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjα : j ≠ α := (Finset.mem_filter.mp hj).2
      rcases lt_or_ge j κ with hjk | hjk
      · have h0 := hmin' j hjk hjα
        have := Fin.le_iff_val_le_val.mp (h1 j)
        omega
      · rw [h2 j hjk]
    have hdisj : Disjoint (crossSet r' α) (insert r' (belowSet r' κ)) := by
      rw [Finset.disjoint_left]
      intro c hc hc'
      have hlt := (mem_crossSet.mp hc).2
      rcases Finset.mem_insert.mp hc' with rfl | hc'
      · exact lt_irrefl _ hlt
      · rw [hlev_below c hc'] at hlt; exact lt_irrefl _ hlt
    have hnot : r' ∉ belowSet r' κ := fun h => (mem_belowSet.mp h).2.2 rfl
    have hsub : crossSet r' α ∪ insert r' (belowSet r' κ) ⊆ crossSet r α := by
      intro c hc
      have hr'r : ∀ j, r' j ≤ r j := cellPred_le r κ
      rcases Finset.mem_union.mp hc with hc | hc
      · obtain ⟨h1, h2⟩ := mem_crossSet.mp hc
        exact mem_crossSet.mpr ⟨fun j => (h1 j).trans (hr'r j), by omega⟩
      · rcases Finset.mem_insert.mp hc with rfl | hc
        · exact mem_crossSet.mpr ⟨hr'r, by omega⟩
        · obtain ⟨h1, -, -⟩ := mem_belowSet.mp hc
          have := hlev_le c h1
          exact mem_crossSet.mpr ⟨fun j => (h1 j).trans (hr'r j), by omega⟩
    have hsumle : ∑ c ∈ crossSet r' α, G c + (∑ c ∈ belowSet r' κ, G c + G r') ≤
        ∑ c ∈ crossSet r α, G c := by
      have hins : ∑ c ∈ belowSet r' κ, G c + G r' = ∑ c ∈ insert r' (belowSet r' κ), G c := by
        rw [Finset.sum_insert hnot]; ring
      rw [hins, ← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => hG c
    have hCnn : 0 ≤ ∑ c ∈ crossSet r' α, G c := Finset.sum_nonneg fun c _ => hG c
    have hap : 0 ≤ qd (W (x', κ)) SU2.one + qd (plaqT W x' κ α) SU2.one :=
      add_nonneg (qd_nonneg _ _) (qd_nonneg _ _)
    have hns : (0 : ℝ) ≤ (n : ℝ) * s := by positivity
    have hz := cs_two hz'0 hap hns (by linarith) hCnn (add_nonneg hBnn (hG r')) hz'2 hw
    refine ⟨z' + (qd (W (x', κ)) SU2.one + qd (plaqT W x' κ α) SU2.one), add_nonneg hz'0 hap,
      ?_, ?_⟩
    · refine hz.trans ?_
      have he : (n : ℝ) * s + ((s : ℝ) - 1 + 1) = ((n + 1 : ℕ) : ℝ) * s := by push_cast; ring
      rw [he]
      exact mul_le_mul_of_nonneg_left hsumle (by positivity)
    · linarith

/-! ## Part B. The additive (action-based) shell certificate for one block -/

/-- The additive action of the plaquettes based at cell `c` of block `b`, in planes `κ < μ`,
touching `b` and not excluded by `P` (`P` = "touches the target block / region"). -/
noncomputable def cellAct (W : Link d s N → SU2) (b : Block d N)
    (P : Site d s N → Fin d → Fin d → Prop) (c : Cell d s) : ℝ := by
  classical
  exact ∑ κ : Fin d, ∑ μ : Fin d,
    if κ < μ ∧ Tch b (siteEquiv s N d (b, c)) κ μ ∧ ¬ P (siteEquiv s N d (b, c)) κ μ then
      pdev W (siteEquiv s N d (b, c)) κ μ else 0

/-- **THE ADDITIVE SHELL ACTION OF BLOCK `b`** (relative to the excluded plaquettes `P`):
`A_b = ∑` of `1 − ½ tr U_p` over the plaquettes based in `b`, touching `b`, not in `P`. -/
noncomputable def bAct (W : Link d s N → SU2) (b : Block d N)
    (P : Site d s N → Fin d → Fin d → Prop) : ℝ :=
  ∑ c : Cell d s, cellAct W b P c

theorem cellAct_nonneg (W : Link d s N → SU2) (b : Block d N)
    (P : Site d s N → Fin d → Fin d → Prop) (c : Cell d s) : 0 ≤ cellAct W b P c := by
  unfold cellAct
  refine Finset.sum_nonneg fun κ _ => Finset.sum_nonneg fun μ _ => ?_
  split_ifs
  · exact pdev_nonneg _ _ _ _
  · exact le_rfl

theorem bAct_nonneg (W : Link d s N → SU2) (b : Block d N)
    (P : Site d s N → Fin d → Fin d → Prop) : 0 ≤ bAct W b P :=
  Finset.sum_nonneg fun c _ => cellAct_nonneg W b P c

omit [NeZero s] [NeZero N] in
theorem qd_sq_eq_two_pdev (W : Link d s N → SU2) (x : Site d s N) (μ ν : Fin d) :
    qd (plaqT W x μ ν) SU2.one ^ 2 = 2 * pdev W x μ ν := by
  rw [qd_one_sq]; simp only [chord, pdev, SU2.halfTr]

/-- One counted plaquette is bounded by its cell action (either orientation). -/
theorem qd_sq_le_cellAct (W : Link d s N → SU2) (b : Block d N)
    (P : Site d s N → Fin d → Fin d → Prop) (hPs : ∀ y κ μ, P y μ κ → P y κ μ)
    (c : Cell d s) (κ μ : Fin d) (hT : Tch b (siteEquiv s N d (b, c)) κ μ)
    (hP : ¬ P (siteEquiv s N d (b, c)) κ μ) :
    qd (plaqT W (siteEquiv s N d (b, c)) κ μ) SU2.one ^ 2 ≤ 2 * cellAct W b P c := by
  classical
  set y := siteEquiv s N d (b, c) with hy
  have hnn : ∀ κ' μ' : Fin d, 0 ≤ (if κ' < μ' ∧ Tch b y κ' μ' ∧ ¬ P y κ' μ' then
      pdev W y κ' μ' else 0) := fun κ' μ' => by
    split_ifs
    · exact pdev_nonneg _ _ _ _
    · exact le_rfl
  have hone : ∀ κ' μ' : Fin d, κ' < μ' → Tch b y κ' μ' → ¬ P y κ' μ' →
      pdev W y κ' μ' ≤ cellAct W b P c := by
    intro κ' μ' hlt hT' hP'
    have h1 : (if κ' < μ' ∧ Tch b y κ' μ' ∧ ¬ P y κ' μ' then pdev W y κ' μ' else 0) ≤
        ∑ μ'' : Fin d, (if κ' < μ'' ∧ Tch b y κ' μ'' ∧ ¬ P y κ' μ'' then pdev W y κ' μ'' else 0) :=
      Finset.single_le_sum (f := fun μ'' => if κ' < μ'' ∧ Tch b y κ' μ'' ∧ ¬ P y κ' μ'' then
        pdev W y κ' μ'' else 0) (fun μ'' _ => hnn κ' μ'') (Finset.mem_univ μ')
    have h2 : ∑ μ'' : Fin d, (if κ' < μ'' ∧ Tch b y κ' μ'' ∧ ¬ P y κ' μ'' then
        pdev W y κ' μ'' else 0) ≤ cellAct W b P c := by
      unfold cellAct
      rw [← hy]
      convert Finset.single_le_sum (f := fun κ'' => ∑ μ'' : Fin d,
        (if κ'' < μ'' ∧ Tch b y κ'' μ'' ∧ ¬ P y κ'' μ'' then pdev W y κ'' μ'' else 0))
        (fun κ'' _ => Finset.sum_nonneg fun μ'' _ => hnn κ'' μ'') (Finset.mem_univ κ')
    rw [if_pos ⟨hlt, hT', hP'⟩] at h1
    linarith
  rw [qd_sq_eq_two_pdev]
  rcases lt_trichotomy κ μ with h | h | h
  · linarith [hone κ μ h hT hP]
  · subst h
    have : pdev W y κ κ = 0 := by
      have h0 := qd_plaqT_diag W y κ
      have := qd_sq_eq_two_pdev W y κ κ
      rw [h0] at this; linarith
    nlinarith [cellAct_nonneg W b P c, this]
  · have hT' : Tch b y μ κ := Tch_swap b y μ κ hT
    have hP' : ¬ P y μ κ := fun h' => hP (hPs y κ μ h')
    have := hone μ κ h hT' hP'
    rw [pdev_swap] at this
    linarith

/-- An internal plaquette of `b` that does not touch `b` is trivial (tree links `1`). -/
theorem qd_internal_eq_zero (W : Link d s N → SU2) (hT : ∀ ℓ, IsTree ℓ → W ℓ = 1)
    (b : Block d N) (r : Cell d s) (κ μ : Fin d) (hκ : (r κ).val + 1 < s)
    (hμ : (r μ).val + 1 < s) (hTb : ¬ Tch b (siteEquiv s N d (b, r)) κ μ) :
    qd (plaqT W (siteEquiv s N d (b, r)) κ μ) SU2.one = 0 := by
  by_cases hκμ : κ = μ
  · subst hκμ; exact qd_plaqT_diag W _ κ
  set y := siteEquiv s N d (b, r) with hy
  refine qd_plaqT_eq_zero_of_links W y κ μ ?_
  intro k
  have hk : linkPos y κ μ k ∉ Bset d s N b := fun hk => hTb ⟨k, hk⟩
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

/-- The face-straddling plaquettes used by the crossing path touch their base block `b` … -/
theorem straddle_tch (b : Block d N) (α : Fin d) (r : Cell d s) (κ : Fin d) (hκα : κ ≠ α)
    (hα : (r α).val + 1 = s) (hκ : (r κ).val + 1 < s) : Tch b (siteEquiv s N d (b, r)) κ α := by
  set y := siteEquiv s N d (b, r) with hy
  have e1 : y + unitVec κ = siteEquiv s N d (b, Function.update r κ ⟨(r κ).val + 1, hκ⟩) :=
    (siteEquiv_update b r κ _ rfl).symm
  refine ⟨1, ?_⟩
  rw [linkPos_one, mem_Bset_iff, e1, blk_siteEquiv]
  refine ⟨⟨fun ht => ?_, fun hx => ?_⟩, rfl⟩
  · have := ((isTree_siteEquiv _ _ _).mp ht).2
    rw [Function.update_of_ne (Ne.symm hκα)] at this; omega
  · have := congrFun (cell_eq_of_isAx hx) κ
    simp [lineCell, Function.update_of_ne hκα] at this

/-- … and touch no other block (their only link outside `b` is an axial-tree link). -/
theorem straddle_not_tch {b q : Block d N} (hbq : b ≠ q) (α : Fin d) (r : Cell d s) (κ : Fin d)
    (hκα : κ ≠ α) (hα : (r α).val + 1 = s) (hκ : (r κ).val + 1 < s)
    (hmin : ∀ j < κ, j ≠ α → (r j).val = 0) : ¬ Tch q (siteEquiv s N d (b, r)) κ α := by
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

/-- **ADDITIVE LINK REGULARITY.**  In a block `b` with tree links `1`, if the excluded set `P`
is symmetric and contains no internal plaquette of `b` and no used straddling plaquette, every
link `(r, α)` based in `b` obeys
`‖W − 1‖ ≤ ‖W(axLink(b,α)) − 1‖ + √(2 (d−1)(s−1) s · A_b)`, `A_b = bAct W b P`. -/
theorem link_le_bAct (W : Link d s N → SU2) (hT : ∀ ℓ, IsTree ℓ → W ℓ = 1) (b : Block d N)
    (P : Site d s N → Fin d → Fin d → Prop) (hPs : ∀ y κ μ, P y μ κ → P y κ μ)
    (hPint : ∀ (r : Cell d s) (κ μ : Fin d), (r κ).val + 1 < s → (r μ).val + 1 < s →
      ¬ P (siteEquiv s N d (b, r)) κ μ)
    (hPstr : ∀ (α : Fin d) (r : Cell d s) (κ : Fin d), κ ≠ α → (r α).val + 1 = s →
      (r κ).val + 1 < s → (∀ j < κ, j ≠ α → (r j).val = 0) → ¬ P (siteEquiv s N d (b, r)) κ α)
    (r : Cell d s) (α : Fin d) :
    qd (W (siteEquiv s N d (b, r), α)) SU2.one ≤
      qd (W (axLink (b, α))) SU2.one + Real.sqrt (2 * regLen d s * s * bAct W b P) := by
  set G : Cell d s → ℝ := fun c => 2 * cellAct W b P c with hGdef
  have hG : ∀ c, 0 ≤ G c := fun c => mul_nonneg zero_le_two (cellAct_nonneg W b P c)
  have hI : ∀ (r : Cell d s) (κ μ : Fin d), (r κ).val + 1 < s → (r μ).val + 1 < s →
      qd (plaqT W (siteEquiv s N d (b, r)) κ μ) SU2.one ^ 2 ≤ G r := by
    intro r κ μ hκ hμ
    by_cases hTb : Tch b (siteEquiv s N d (b, r)) κ μ
    · exact qd_sq_le_cellAct W b P hPs r κ μ hTb (hPint r κ μ hκ hμ)
    · rw [qd_internal_eq_zero W hT b r κ μ hκ hμ hTb]
      have := hG r; nlinarith
  have hS : ∀ (r : Cell d s) (κ : Fin d), κ ≠ α → (r α).val + 1 = s → (r κ).val + 1 < s →
      (∀ j < κ, j ≠ α → (r j).val = 0) →
      qd (plaqT W (siteEquiv s N d (b, r)) κ α) SU2.one ^ 2 ≤ G r :=
    fun r κ hκα hα hκ hmin => qd_sq_le_cellAct W b P hPs r κ α (straddle_tch b α r κ hκα hα hκ)
      (hPstr α r κ hκα hα hκ hmin)
  have hsumG : ∑ c, G c = 2 * bAct W b P := by
    simp only [hGdef, bAct, Finset.mul_sum]
  have hRnn : (0 : ℝ) ≤ regLen d s := Nat.cast_nonneg _
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast NeZero.pos s
  have hSall : 0 ≤ ∑ c, G c := Finset.sum_nonneg fun c _ => hG c
  have harg : (regLen d s : ℝ) * s * ∑ c, G c = 2 * regLen d s * s * bAct W b P := by
    rw [hsumG]; ring
  have hax := qd_nonneg (W (axLink (b, α))) SU2.one
  rcases Nat.lt_or_ge ((r α).val + 1) s with h | h
  · have h1 := reg_internal_add W b G hG hI α _ r h rfl
    rw [gaugeFix_of_tree W hT] at h1
    have hn : ((∑ j ∈ Finset.univ.filter (· < α), (r j).val : ℕ) : ℝ) ≤ regLen d s := by
      exact_mod_cast (sum_filter_lt_le r α).trans (sum_lt_le_regLen r α)
    have hsub : ∑ c ∈ belowSet r α, G c ≤ ∑ c, G c :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ => hG c
    have h2 : qd (W (siteEquiv s N d (b, r), α)) SU2.one ^ 2 ≤ (regLen d s : ℝ) * s * ∑ c, G c := by
      refine h1.trans ?_
      calc ((∑ j ∈ Finset.univ.filter (· < α), (r j).val : ℕ) : ℝ) * ∑ c ∈ belowSet r α, G c
          ≤ (regLen d s : ℝ) * ∑ c, G c := mul_le_mul hn hsub
            (Finset.sum_nonneg fun c _ => hG c) hRnn
        _ ≤ (regLen d s : ℝ) * s * ∑ c, G c := by
            have := mul_le_mul_of_nonneg_left hs1 (mul_nonneg hRnn hSall)
            nlinarith
    rw [harg] at h2
    have h3 := Real.abs_le_sqrt h2
    rw [abs_of_nonneg (qd_nonneg _ _)] at h3
    linarith
  · have hrα : (r α).val + 1 = s := by have := (r α).isLt; omega
    obtain ⟨z, hz0, hz2, hz⟩ := reg_cross_add W hT b α G hG hI hS _ r hrα rfl
    have hn : ((∑ j ∈ Finset.univ.filter (· ≠ α), (r j).val : ℕ) : ℝ) ≤ regLen d s := by
      exact_mod_cast sum_lt_le_regLen r α
    have hsub : ∑ c ∈ crossSet r α, G c ≤ ∑ c, G c :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ => hG c
    have h2 : z ^ 2 ≤ (regLen d s : ℝ) * s * ∑ c, G c := by
      refine hz2.trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_right hn (by positivity)) hsub
        (Finset.sum_nonneg fun c _ => hG c) (by positivity)
    rw [harg] at h2
    have h3 := Real.abs_le_sqrt h2
    rw [abs_of_nonneg hz0] at h3
    linarith

/-- The additive shell action never exceeds the neighbour's full local action. -/
theorem bAct_le_Tloc (W : Link d s N → SU2) (b : Block d N)
    (P : Site d s N → Fin d → Fin d → Prop) : bAct W b P ≤ Tloc b W := by
  classical
  set F : Site d s N → ℝ := fun x => ∑ μ : Fin d, ∑ ν : Fin d,
    if Tch b x μ ν then (if μ < ν then 1 - SU2.halfTr (plaqT W x μ ν) else 0) else 0 with hF
  have hFnn : ∀ x, 0 ≤ F x := fun x => Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => by
    split_ifs
    · exact pdev_nonneg W x μ ν
    · exact le_rfl
    · exact le_rfl
  have hcell : ∀ c, cellAct W b P c ≤ F (siteEquiv s N d (b, c)) := by
    intro c
    unfold cellAct
    refine Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun μ _ => ?_
    by_cases h1 : κ < μ ∧ Tch b (siteEquiv s N d (b, c)) κ μ ∧ ¬ P (siteEquiv s N d (b, c)) κ μ
    · rw [if_pos h1, if_pos h1.2.1, if_pos h1.1]; exact le_rfl
    · rw [if_neg h1]
      split_ifs
      · exact pdev_nonneg W _ κ μ
      · exact le_rfl
      · exact le_rfl
  have hemb : Function.Injective fun c : Cell d s => siteEquiv s N d (b, c) := by
    intro c c' h
    have := (siteEquiv s N d).injective h
    simpa using this
  have hT : Tloc b W = ∑ x, F x := rfl
  rw [hT]
  calc bAct W b P ≤ ∑ c : Cell d s, F (siteEquiv s N d (b, c)) := Finset.sum_le_sum fun c _ => hcell c
    _ = ∑ x ∈ Finset.univ.map ⟨_, hemb⟩, F x := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ x, F x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun x _ _ => hFnn x

/-- Exterior blindness: `A_b` only sees plaquettes outside `P`. -/
theorem bAct_congr (W W' : Link d s N → SU2) (b : Block d N)
    (P : Site d s N → Fin d → Fin d → Prop)
    (h : ∀ y κ μ, ¬ P y κ μ → pdev W y κ μ = pdev W' y κ μ) : bAct W b P = bAct W' b P := by
  unfold bAct cellAct
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun κ _ =>
    Finset.sum_congr rfl fun μ _ => ?_
  split_ifs with h1
  · exact h _ _ _ h1.2.2
  · rfl

theorem continuous_bAct (b : Block d N) (P : Site d s N → Fin d → Fin d → Prop) :
    Continuous fun W : Link d s N → SU2 => bAct W b P := by
  classical
  unfold bAct cellAct
  refine continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun κ _ =>
    continuous_finsetSum _ fun μ _ => ?_
  exact continuous_if_const _ (fun _ => continuous_pdev _ _ _) (fun _ => continuous_const)

/-- **THE ADDITIVE SHELL EVENT** (a set of exteriors of `q`): every collar block `b ≠ q` has
additive shell action `A_b ≤ θ`, counting only plaquettes based in `b`, touching `b`, and NOT
touching `q`.  The dummy filling is irrelevant (`mem_addShell_iff`). -/
def AddShell (v : Block d N × Fin d → SU2) (q : Block d N) (θ : ℝ) : Set (EL d s N q → SU2) :=
  {e | ∀ b ∈ shellBlocks q, bAct (mergeV v q (fun _ => 1) e) b (Tch q) ≤ θ}

theorem bAct_mergeV_indep (v : Block d N × Fin d → SU2) (q : Block d N)
    (a a' : BL d s N q → SU2) (e : EL d s N q → SU2) (b : Block d N) :
    bAct (mergeV v q a e) b (Tch q) = bAct (mergeV v q a' e) b (Tch q) :=
  bAct_congr _ _ b _ fun y κ μ h => pdev_mergeV_of_not_tch v q a a' e y κ μ h

theorem mem_addShell_iff (v : Block d N × Fin d → SU2) (q : Block d N) (θ : ℝ)
    (a : BL d s N q → SU2) (e : EL d s N q → SU2) :
    e ∈ AddShell v q θ ↔ ∀ b ∈ shellBlocks q, bAct (mergeV v q a e) b (Tch q) ≤ θ := by
  simp only [AddShell, Set.mem_setOf_eq, bAct_mergeV_indep v q (fun _ => 1) a e]

theorem measurableSet_addShell (v : Block d N × Fin d → SU2) (q : Block d N) (θ : ℝ) :
    MeasurableSet (AddShell (s := s) v q θ) := by
  have h1 : Measurable fun e : EL d s N q → SU2 =>
      (((fun _ => (1 : SU2)) : BL d s N q → SU2), e) :=
    Measurable.prodMk (measurable_const (a := ((fun _ => (1 : SU2)) : BL d s N q → SU2)))
      measurable_id
  have h2 := (measurable_mergeV (d := d) (s := s) (N := N) v q).comp h1
  have hm : ∀ b, Measurable fun e : EL d s N q → SU2 => bAct (mergeV v q (fun _ => 1) e) b (Tch q) :=
    fun b => (continuous_bAct b (Tch q)).measurable.comp h2
  have hset : AddShell (s := s) v q θ = ⋂ b ∈ shellBlocks q,
      {e : EL d s N q → SU2 | bAct (mergeV v q (fun _ => 1) e) b (Tch q) ≤ θ} := by
    ext e; simp only [AddShell, Set.mem_setOf_eq, Set.mem_iInter]
  rw [hset]
  exact Finset.measurableSet_biInter _ fun b _ => measurableSet_le (hm b) measurable_const

/-- The link radius certified on `AddShell`: `κ + √(2 (d−1)(s−1) s θ)`. -/
noncomputable def addEps (d s : ℕ) (κ θ : ℝ) : ℝ :=
  κ + Real.sqrt (2 * regLen d s * s * θ)

/-- **THE BACKGROUND-FIELD (ADDITIVE) EXTENSION CONSTANT**
`θ_bf(κ, θ) = 32 d² s^d (2κ + √(2 (d−1)(s−1) s θ))²`. -/
noncomputable def thetaAdd (d s : ℕ) (κ θ : ℝ) : ℝ := thetaBE d s κ (addEps d s κ θ)

theorem thetaAdd_eq (d s : ℕ) (κ θ : ℝ) : thetaAdd d s κ θ =
    32 * (d : ℝ) ^ 2 * (s : ℝ) ^ d * (2 * κ + Real.sqrt (2 * regLen d s * s * θ)) ^ 2 := by
  unfold thetaAdd thetaBE addEps; ring

omit [NeZero s] [NeZero N] in
theorem addEps_nonneg {κ θ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ addEps d s κ θ := by
  unfold addEps; positivity

/-- **ADDITIVE EXTERIOR REGULARITY (one block).** -/
theorem mem_BE_of_addShell {κ θ : ℝ} {q : Block d N}
    {v : Block d N × Fin d → SU2}
    (hv : MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v)
    {e : EL d s N q → SU2} (he : e ∈ AddShell v q θ) : e ∈ BE (addEps d s κ θ) q := by
  intro c hc
  set W := mergeV v q (fun _ => 1) e with hW
  have hT : ∀ ℓ, IsTree ℓ → W ℓ = 1 := fun ℓ h => mergeV_tree v q _ e h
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
  have h1 := link_le_bAct W hT b (Tch q) (fun y κ μ h => Tch_swap q y κ μ h)
    (fun r κ μ hκ hμ => not_tch_internal hbq hκ hμ)
    (fun α r κ hκα hα hκ hmin => straddle_not_tch hbq α r κ hκα hα hκ hmin) r α
  have hax : W (axLink (b, α)) = v (b, α) := mergeV_axLink v q _ e (b, α)
  rw [hax] at h1
  have hvb := hv b α hcol
  have hA : bAct W b (Tch q) ≤ θ := he b (mem_shellBlocks.mpr ⟨hcol, hbq⟩)
  have hsq : Real.sqrt (2 * regLen d s * s * bAct W b (Tch q)) ≤
      Real.sqrt (2 * regLen d s * s * θ) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hA (by positivity))
  unfold addEps
  linarith

/-- **THE BACKGROUND-FIELD (ADDITIVE) EXTENSION LEMMA, one block.**  For every coarse field `v`
with collar coarse links within `κ` of `1`, every `N`, and every exterior whose collar blocks
`b ≠ q` all have additive shell action `A_b ≤ θ`, the filling `a0 ≡ 1` has
`T_q ≤ thetaAdd d s κ θ = 32 d² s^d (2κ + √(2 (d−1)(s−1) s θ))²`. -/
theorem exists_fill_of_addShell {κ θ : ℝ} (hκ : 0 ≤ κ) {q : Block d N}
    {v : Block d N × Fin d → SU2}
    (hv : MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v)
    {e : EL d s N q → SU2} (he : e ∈ AddShell v q θ) :
    Tloc q (mergeV v q (fun _ => 1) e) ≤ thetaAdd d s κ θ :=
  Tloc_one_le_of_BE hκ (addEps_nonneg hκ) (locSmall_of_collar hv) (mem_BE_of_addShell hv he)

/-- **Deterministic residue.**  If the exterior fails `AddShell`, then for EVERY block filling some
shell block `b` has `T_b > θ` (since `A_b ≤ T_b`). -/
theorem mergeV_mem_bigT_of_not_addShell (v : Block d N × Fin d → SU2) (q : Block d N) (θ : ℝ)
    (a : BL d s N q → SU2) {e : EL d s N q → SU2} (he : e ∉ AddShell v q θ) :
    ∃ b ∈ shellBlocks q, mergeV v q a e ∈ BigT (s := s) b θ := by
  rw [mem_addShell_iff v q θ a e] at he
  push Not at he
  obtain ⟨b, hb, hlt⟩ := he
  exact ⟨b, hb, lt_of_lt_of_le hlt (bAct_le_Tloc _ b _)⟩

/-- `P_v(ext ∉ AddShell(θ₁)) ≤ Σ_{b ∈ shellBlocks q} P_v(T_b > θ₁)` (the premise's frequency is a
separate statement from the premise; it is bounded here by the neighbours' tails only). -/
theorem condLaw5_addShell_compl_le (β : ℝ) (v : Block d N × Fin d → SU2) (q : Block d N)
    (θ₁ : ℝ) :
    condLaw5 β v (extOf q ⁻¹' (AddShell (s := s) v q θ₁)ᶜ) ≤
      ∑ b ∈ shellBlocks q, condLaw5 β v (BigT (s := s) b θ₁) := by
  set E := extOf (s := s) q ⁻¹' (AddShell (s := s) v q θ₁)ᶜ with hEdef
  set U := ⋃ b ∈ shellBlocks q, BigT (s := s) b θ₁ with hUdef
  have hE : MeasurableSet E := measurable_extOf q (measurableSet_addShell v q θ₁).compl
  have hU : MeasurableSet U := Finset.measurableSet_biUnion _ fun b _ => measurableSet_bigT b θ₁
  refine le_trans ?_ (measure_biUnion_finset_le _ _)
  rw [← lintegral_indicator_one hE, ← lintegral_indicator_one hU,
    condLaw5_DLR_v β v q _ (measurable_one.indicator hE),
    condLaw5_DLR_v β v q _ (measurable_one.indicator hU)]
  refine lintegral_mono fun W => lintegral_mono fun a => ?_
  by_cases hW : extOf q W ∈ AddShell v q θ₁
  · have : mergeV v q a (extOf q W) ∉ E := by
      simp only [hEdef, Set.mem_preimage, extOf_mergeV, Set.mem_compl_iff, not_not]; exact hW
    rw [Set.indicator_of_notMem this]; exact zero_le
  · obtain ⟨b, hb, hmem⟩ := mergeV_mem_bigT_of_not_addShell v q θ₁ a hW
    have : mergeV v q a (extOf q W) ∈ U := Set.mem_biUnion hb hmem
    rw [Set.indicator_of_mem this]
    exact Set.indicator_le_self' (fun _ _ => zero_le) _

/-- **THE SHARP ONE-STEP RECURSION WITH THE BACKGROUND-FIELD CONSTANT**:
`P_v(T_q > θ_bf(κ,θ₁) + t) ≤ e^{−βt} entLink^{d s^d} + Σ_{b ∈ shellBlocks q} P_v(T_b > θ₁)`. -/
theorem condLaw5_bigT_le_addShell_sharp (hs : 2 ≤ s) (hd : 1 ≤ d) {β t θ₁ κ : ℝ} (hβ : 0 < β)
    (hκ : 0 ≤ κ) (v : Block d N × Fin d → SU2) (q : Block d N)
    (hv : MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v) :
    condLaw5 β v (BigT (s := s) q (thetaAdd d s κ θ₁ + t)) ≤
      ENNReal.ofReal (sharpBound d s β t) +
        ∑ b ∈ shellBlocks q, condLaw5 β v (BigT (s := s) b θ₁) :=
  (condLaw5_bigT_le_sharp hs hd hβ v q (measurableSet_addShell v q θ₁)
    (fun _ he => ⟨fun _ => 1, exists_fill_of_addShell hκ hv he⟩)).trans
    (add_le_add_right (condLaw5_addShell_compl_le β v q θ₁) _)

/-! ## Part C. The region version and the two-threshold contour step -/

/-- **THE ADDITIVE REGION SHELL EVENT** (a set of exteriors of `R`): every block `b ∉ R` adjacent
to `R` (`b ∈ outerShell R`) has additive shell action `A_b ≤ θ`, counting only plaquettes based
in `b`, touching `b`, and touching NO block of `R`. -/
def RAddShell (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) (θ : ℝ) :
    Set (XL d s N R → SU2) :=
  {e | ∀ b ∈ outerShell R, bAct (mergeR v R (fun _ => 1) e) b (TchR R) ≤ θ}

theorem TchR_swap' (R : Finset (Block d N)) (y : Site d s N) (κ μ : Fin d) :
    TchR R y μ κ → TchR R y κ μ := by
  rintro ⟨q, hq, h⟩
  exact ⟨q, hq, Tch_swap q y κ μ h⟩

theorem bAct_mergeR_indep (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (a a' : RL d s N R → SU2) (e : XL d s N R → SU2) (b : Block d N) :
    bAct (mergeR v R a e) b (TchR R) = bAct (mergeR v R a' e) b (TchR R) :=
  bAct_congr _ _ b _ fun y κ μ h => by
    unfold pdev; rw [plaqT_mergeR_of_not_tchR v R a a' e h]

/-- Structural exterior-measurability: the region filling is irrelevant. -/
theorem mem_RAddShell_iff (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) (θ : ℝ)
    (a : RL d s N R → SU2) (e : XL d s N R → SU2) :
    e ∈ RAddShell v R θ ↔ ∀ b ∈ outerShell R, bAct (mergeR v R a e) b (TchR R) ≤ θ := by
  simp only [RAddShell, Set.mem_setOf_eq, bAct_mergeR_indep v R (fun _ => 1) a e]

theorem measurableSet_RAddShell (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) (θ : ℝ) :
    MeasurableSet (RAddShell (s := s) v R θ) := by
  have h2 := (measurable_mergeR (d := d) (s := s) (N := N) v R).comp
    ((measurable_const (a := ((fun _ => (1 : SU2)) : RL d s N R → SU2))).prodMk measurable_id)
  have hm : ∀ b, Measurable fun e : XL d s N R → SU2 =>
      bAct (mergeR v R (fun _ => 1) e) b (TchR R) :=
    fun b => (continuous_bAct b (TchR R)).measurable.comp h2
  have hset : RAddShell (s := s) v R θ = ⋂ b ∈ outerShell R,
      {e : XL d s N R → SU2 | bAct (mergeR v R (fun _ => 1) e) b (TchR R) ≤ θ} := by
    ext e; simp only [RAddShell, Set.mem_setOf_eq, Set.mem_iInter]
  rw [hset]
  exact Finset.measurableSet_biInter _ fun b _ => measurableSet_le (hm b) measurable_const

theorem mem_outerShell {R : Finset (Block d N)} {b : Block d N} :
    b ∈ outerShell R ↔ b ∉ R ∧ ∃ q ∈ R, InCollar q b := by
  simp [outerShell]

/-- **ADDITIVE REGION EXTERIOR REGULARITY.** -/
theorem mem_BE_of_RAddShell {κ θ : ℝ} (hκ : 0 ≤ κ) {R : Finset (Block d N)}
    {v : Block d N × Fin d → SU2}
    (hv : ∀ q ∈ R, MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v)
    {e : XL d s N R → SU2} (he : e ∈ RAddShell v R θ) {q : Block d N} (hq : q ∈ R) :
    extOf q (mergeR v R (fun _ => 1) e) ∈ BE (addEps d s κ θ) q := by
  intro c hc
  set W := mergeR v R (fun _ => 1) e with hW
  have hT : ∀ ℓ, IsTree ℓ → W ℓ = 1 := fun ℓ h => mergeR_tree v R _ e h
  have hε := addEps_nonneg (d := d) (s := s) (θ := θ) hκ
  by_cases hbR : blk c.1.1.1.1 ∈ R
  · have h1 : extOf q W c = 1 := mergeR_block v R (fun _ => 1) e ⟨c.1, hbR⟩
    rw [h1, ← BalabanStage4Regularity.one_def, qd_self]; exact hε
  have hcol : InCollar q (blk c.1.1.1.1) := hc.inCollar
  set b := blk c.1.1.1.1 with hbdef
  set α := c.1.1.1.2 with hα
  set r := cellOf c.1.1.1.1 with hr
  have hℓ : c.1.1.1 = ((siteEquiv s N d (b, r), α) : Link d s N) := by
    rw [hbdef, hr, siteEquiv_blk_cellOf]
  have hec : extOf q W c = W (siteEquiv s N d (b, r), α) := by
    rw [← hℓ]; rfl
  rw [hec]
  have hne : ∀ q' ∈ R, b ≠ q' := fun q' hq' h => hbR (by rw [h]; exact hq')
  have h1 := link_le_bAct W hT b (TchR R) (TchR_swap' R)
    (fun r κ μ hκ hμ => by
      rintro ⟨q', hq', h⟩
      exact not_tch_internal (hne q' hq') hκ hμ h)
    (fun α r κ hκα hα hκ hmin => by
      rintro ⟨q', hq', h⟩
      exact straddle_not_tch (hne q' hq') α r κ hκα hα hκ hmin h) r α
  have hax : W (axLink (b, α)) = v (b, α) := mergeR_axLink v R _ e (b, α)
  rw [hax] at h1
  have hvb := hv q hq b α hcol
  have hA : bAct W b (TchR R) ≤ θ := he b (mem_outerShell.mpr ⟨hbR, q, hq, hcol⟩)
  have hsq : Real.sqrt (2 * regLen d s * s * bAct W b (TchR R)) ≤
      Real.sqrt (2 * regLen d s * s * θ) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hA (by positivity))
  unfold addEps
  linarith

/-- **THE BACKGROUND-FIELD (ADDITIVE) REGION EXTENSION LEMMA.**  On `RAddShell v R θ`, filling the
whole region with `1` gives every `q ∈ R` local action `T_q ≤ thetaAdd d s κ θ`. -/
theorem Tloc_mergeR_one_le_add {κ θ : ℝ} (hκ : 0 ≤ κ) {R : Finset (Block d N)}
    {v : Block d N × Fin d → SU2}
    (hv : ∀ q ∈ R, MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v)
    {e : XL d s N R → SU2} (he : e ∈ RAddShell v R θ) {q : Block d N} (hq : q ∈ R) :
    Tloc q (mergeR v R (fun _ => 1) e) ≤ thetaAdd d s κ θ := by
  rw [← mergeV_extOf_mergeR_one v e hq]
  exact Tloc_one_le_of_BE hκ (addEps_nonneg hκ) (locSmall_of_collar (hv q hq))
    (mem_BE_of_RAddShell hκ hv he hq)

/-- The per-block rate of a certificate at level `θ₀`: `e^{−β(θ_L/3 − θ₀)} entLink^{d s^d}`. -/
noncomputable def certRate (d s : ℕ) (β θL θ₀ : ℝ) : ℝ :=
  Real.exp (-(β * (θL / 3 - θ₀))) * entLink d β ^ (d * s ^ d)

theorem tailBound_cert_eq (d s : ℕ) (β θL θ₀ : ℝ) (n : ℕ) :
    tailBound d β (n * (θL / 3 - θ₀)) (n * (d * s ^ d)) = certRate d s β θL θ₀ ^ n := by
  unfold tailBound certRate
  rw [mul_pow, ← Real.exp_nat_mul, pow_mul']
  ring_nf

/-- Stage 16's `regionRate` is `certRate` at the plaquette-threshold constant. -/
theorem regionRate_eq_certRate (d s : ℕ) (β κ θL θS : ℝ) :
    regionRate d s β κ θL θS = certRate d s β θL (thetaExt d s κ θS) := rfl

/-- **GENERIC CONTOUR KERNEL STEP**: any exterior carrying a region certificate at level `θ₀`. -/
theorem specKR_allBad_le_of_cert (hs : 2 ≤ s) (hd : 1 ≤ d) {β θL θ₀ : ℝ} (hβ : 0 < β)
    {R : Finset (Block d N)} (hR : R.Nonempty) (v : Block d N × Fin d → SU2)
    (e : XL d s N R → SU2) (hcert : ∀ q ∈ R, Tloc q (mergeR v R (fun _ => 1) e) ≤ θ₀) :
    specKR β v R e {a | ∀ q ∈ R, θL < Tloc q (mergeR v R a e)} ≤
      ENNReal.ofReal (certRate d s β θL θ₀ ^ R.card) := by
  rw [← tailBound_cert_eq]
  refine le_trans (measure_mono ?_) (specKR_tail_sharp hs hd hβ v R e (fun _ => 1))
  intro a ha
  simp only [Set.mem_setOf_eq] at ha ⊢
  have h1 : (R.card : ℝ) * θL < ∑ q ∈ R, Tloc q (mergeR v R a e) := by
    have := Finset.sum_lt_sum_of_nonempty hR ha
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have h2 := sum_Tloc_le_TR R (mergeR v R a e)
  have h3 : ∑ q ∈ R, Tloc q (mergeR v R (fun _ => 1) e) ≤ R.card * θ₀ := by
    have := Finset.sum_le_sum fun q hq => hcert q hq
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have h4 := TR_le_sum_Tloc R (mergeR v R (fun _ => 1) e)
  rw [wilsonDev_splitR R (mergeR v R a e), wilsonDev_splitR R (mergeR v R (fun _ => 1) e),
    FR_mergeR v R a (fun _ => 1) e]
  nlinarith

/-- **GENERIC (INTEGRATED) CONTOUR STEP** on any exterior-measurable certified event `G`. -/
theorem condLaw5_allBad_cert_le (hs : 2 ≤ s) (hd : 1 ≤ d) {β θL θ₀ : ℝ} (hβ : 0 < β)
    {R : Finset (Block d N)} (hR : R.Nonempty) (v : Block d N × Fin d → SU2)
    {G : Set (XL d s N R → SU2)} (hGm : MeasurableSet G)
    (hcert : ∀ e ∈ G, ∀ q ∈ R, Tloc q (mergeR v R (fun _ => 1) e) ≤ θ₀) :
    condLaw5 β v ((⋂ q ∈ R, BigT (s := s) q θL) ∩ extR R ⁻¹' G) ≤
      ENNReal.ofReal (certRate d s β θL θ₀ ^ R.card) * condLaw5 β v (extR R ⁻¹' G) := by
  set A := ⋂ q ∈ R, BigT (s := s) q θL with hAdef
  have hAm : MeasurableSet A := Finset.measurableSet_biInter _ fun q _ => measurableSet_bigT q θL
  have hGm' : MeasurableSet (extR (s := s) R ⁻¹' G) := measurable_extR R hGm
  have hFm : Measurable (A.indicator (1 : (Link d s N → SU2) → ℝ≥0∞)) :=
    measurable_one.indicator hAm
  have hGi : Measurable (G.indicator (1 : (XL d s N R → SU2) → ℝ≥0∞)) :=
    measurable_one.indicator hGm
  have hprod : ∀ W, (A ∩ extR R ⁻¹' G).indicator 1 W =
      A.indicator (1 : (Link d s N → SU2) → ℝ≥0∞) W * G.indicator 1 (extR R W) := by
    intro W
    by_cases h1 : W ∈ A <;> by_cases h2 : extR R W ∈ G <;>
      simp [Set.indicator, h1, h2]
  rw [← lintegral_indicator_one ((hAm.inter hGm')), lintegral_congr hprod,
    condLaw5_DLR_region_cond β v R _ hFm _ hGi, ← lintegral_indicator_one hGm',
    ← lintegral_const_mul _ (measurable_one.indicator hGm')]
  refine lintegral_mono fun W => ?_
  by_cases hW : extR R W ∈ G
  · have hW' : G.indicator (1 : (XL d s N R → SU2) → ℝ≥0∞) (extR R W) = 1 :=
      Set.indicator_of_mem hW _
    have hW'' : (extR (s := s) R ⁻¹' G).indicator (1 : (Link d s N → SU2) → ℝ≥0∞) W = 1 :=
      Set.indicator_of_mem (show W ∈ extR R ⁻¹' G from hW) _
    simp only [hW', hW'', mul_one]
    set S := {a : RL d s N R → SU2 | ∀ q ∈ R, θL < Tloc q (mergeR v R a (extR R W))} with hSdef
    have hSm : MeasurableSet S := by
      have : S = ⋂ q ∈ R, {a : RL d s N R → SU2 | θL < Tloc q (mergeR v R a (extR R W))} := by
        ext a; simp [hSdef]
      rw [this]
      exact Finset.measurableSet_biInter _ fun q _ => measurableSet_lt measurable_const
        ((continuous_Tloc q).measurable.comp (measurable_mergeR_left v R _))
    have hpt : ∀ a, A.indicator (1 : (Link d s N → SU2) → ℝ≥0∞) (mergeR v R a (extR R W)) =
        S.indicator 1 a := by
      intro a
      by_cases ha : a ∈ S
      · rw [Set.indicator_of_mem ha, Set.indicator_of_mem]
        · rfl
        rw [hAdef]
        exact Set.mem_iInter₂.mpr fun q hq =>
          show mergeR v R a (extR R W) ∈ BigT (s := s) q θL from ha q hq
      · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem]
        intro hA
        apply ha
        show ∀ q ∈ R, θL < Tloc q (mergeR v R a (extR R W))
        intro q hq
        exact Set.mem_iInter₂.mp (show _ ∈ A from hA) q hq
    rw [lintegral_congr hpt, lintegral_indicator_one hSm]
    exact specKR_allBad_le_of_cert hs hd hβ hR v _ (hcert _ hW)
  · have hW' : G.indicator (1 : (XL d s N R → SU2) → ℝ≥0∞) (extR R W) = 0 :=
      Set.indicator_of_notMem hW _
    simp [hW']

/-- **Residue of the additive region event.**  If the exterior fails `RAddShell(θ_S)`, then for
EVERY region filling some `b ∈ outerShell R` has `T_b > θ_S`. -/
theorem mergeR_mem_bigT_of_not_RAddShell (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (θS : ℝ) (a : RL d s N R → SU2) {e : XL d s N R → SU2} (he : e ∉ RAddShell v R θS) :
    ∃ b ∈ outerShell R, mergeR v R a e ∈ BigT (s := s) b θS := by
  rw [mem_RAddShell_iff v R θS a e] at he
  push Not at he
  obtain ⟨b, hb, hlt⟩ := he
  exact ⟨b, hb, lt_of_lt_of_le hlt (bAct_le_Tloc _ b _)⟩

theorem condLaw5_RAddShell_compl_le (β : ℝ) (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (θS : ℝ) :
    condLaw5 β v (extR R ⁻¹' (RAddShell (s := s) v R θS)ᶜ) ≤
      ∑ b ∈ outerShell R, condLaw5 β v (BigT (s := s) b θS) := by
  set E := extR (s := s) R ⁻¹' (RAddShell (s := s) v R θS)ᶜ with hEdef
  set U := ⋃ b ∈ outerShell R, BigT (s := s) b θS with hUdef
  have hE : MeasurableSet E := measurable_extR R (measurableSet_RAddShell v R θS).compl
  have hU : MeasurableSet U := Finset.measurableSet_biUnion _ fun b _ => measurableSet_bigT b θS
  refine le_trans ?_ (measure_biUnion_finset_le _ _)
  rw [← lintegral_indicator_one hE, ← lintegral_indicator_one hU,
    condLaw5_DLR_region β v R _ (measurable_one.indicator hE),
    condLaw5_DLR_region β v R _ (measurable_one.indicator hU)]
  refine lintegral_mono fun W => lintegral_mono fun a => ?_
  by_cases hW : extR R W ∈ RAddShell v R θS
  · have : mergeR v R a (extR R W) ∉ E := by
      simp only [hEdef, Set.mem_preimage, extR_mergeR, Set.mem_compl_iff, not_not]; exact hW
    rw [Set.indicator_of_notMem this]; exact zero_le
  · obtain ⟨b, hb, hmem⟩ := mergeR_mem_bigT_of_not_RAddShell v R θS a hW
    have : mergeR v R a (extR R W) ∈ U := Set.mem_biUnion hb hmem
    rw [Set.indicator_of_mem this]
    exact Set.indicator_le_self' (fun _ _ => zero_le) _

/-- **THE TWO-THRESHOLD CONTOUR STEP WITH THE BACKGROUND-FIELD CONSTANT** (premise kept separate
from its frequency): for every nonempty `R`, collar-small `v`, every `N`,
`P_v(every q ∈ R has T_q > θ_L, ext_R ∈ RAddShell(θ_S)) ≤ ρ_bf^{|R|} · P_v(ext_R ∈ RAddShell)`,
`ρ_bf = e^{−β(θ_L/3 − thetaAdd(κ, θ_S))} entLink^{d s^d}`. -/
theorem condLaw5_allBad_RAddShell_le (hs : 2 ≤ s) (hd : 1 ≤ d) {β κ θL θS : ℝ} (hβ : 0 < β)
    (hκ : 0 ≤ κ) {R : Finset (Block d N)} (hR : R.Nonempty) {v : Block d N × Fin d → SU2}
    (hv : ∀ q ∈ R, MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v) :
    condLaw5 β v ((⋂ q ∈ R, BigT (s := s) q θL) ∩ extR R ⁻¹' RAddShell v R θS) ≤
      ENNReal.ofReal (certRate d s β θL (thetaAdd d s κ θS) ^ R.card) *
        condLaw5 β v (extR R ⁻¹' RAddShell (s := s) v R θS) :=
  condLaw5_allBad_cert_le hs hd hβ hR v (measurableSet_RAddShell v R θS)
    fun _ he _ hq => Tloc_mergeR_one_le_add hκ hv he hq

/-- **THE TWO-THRESHOLD REGION BOUND WITH THE BACKGROUND-FIELD CONSTANT**:
`P_v(every q ∈ R has T_q > θ_L) ≤ ρ_bf^{|R|} + Σ_{b ∈ outerShell R} P_v(T_b > θ_S)`. -/
theorem condLaw5_allBad_add_le (hs : 2 ≤ s) (hd : 1 ≤ d) {β κ θL θS : ℝ} (hβ : 0 < β)
    (hκ : 0 ≤ κ) {R : Finset (Block d N)} (hR : R.Nonempty) {v : Block d N × Fin d → SU2}
    (hv : ∀ q ∈ R, MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v) :
    condLaw5 β v (⋂ q ∈ R, BigT (s := s) q θL) ≤
      ENNReal.ofReal (certRate d s β θL (thetaAdd d s κ θS) ^ R.card) +
        ∑ b ∈ outerShell R, condLaw5 β v (BigT (s := s) b θS) := by
  set A := ⋂ q ∈ R, BigT (s := s) q θL
  set B := extR (s := s) R ⁻¹' RAddShell v R θS
  have hsplit : A ⊆ (A ∩ B) ∪ extR R ⁻¹' (RAddShell (s := s) v R θS)ᶜ := by
    intro W hW
    by_cases hB : W ∈ B
    · exact Or.inl ⟨hW, hB⟩
    · exact Or.inr hB
  refine (measure_mono hsplit).trans ((measure_union_le _ _).trans ?_)
  gcongr
  · refine (condLaw5_allBad_RAddShell_le hs hd hβ hκ hR hv).trans ?_
    calc ENNReal.ofReal (certRate d s β θL (thetaAdd d s κ θS) ^ R.card) * condLaw5 β v B
        ≤ ENNReal.ofReal (certRate d s β θL (thetaAdd d s κ θS) ^ R.card) * 1 := by
          gcongr; exact prob_le_one
      _ = _ := mul_one _
  · exact condLaw5_RAddShell_compl_le β v R θS

/-! ## Part D. Comparison with the plaquette-threshold constant, event inclusions, non-vacuity -/

/-- At `κ = 0` the background-field constant is LINEAR: `thetaAdd d s 0 θ = C_bf θ` with
`C_bf = 64 d² s^d (d−1)(s−1) s`. -/
theorem thetaAdd_zero (d s : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    thetaAdd d s 0 θ = 64 * (d : ℝ) ^ 2 * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) * θ := by
  rw [thetaAdd_eq, mul_zero, zero_add, Real.sq_sqrt (by positivity)]; ring

/-- The plaquette-threshold constant at `κ = 0`: `C_ext = 64 d² s^d ((d−1)(s−1) s)²`. -/
theorem thetaExt_zero (d s : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    thetaExt d s 0 θ = 64 * (d : ℝ) ^ 2 * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) ^ 2 * θ := by
  rw [thetaExt_eq, mul_zero, zero_add, mul_pow, Real.sq_sqrt (by positivity)]; ring

/-- **`C_ext = (d−1)(s−1)s · C_bf`**: the plaquette-threshold constant is exactly `(d−1)(s−1)s`
times the background-field constant at `κ = 0`. -/
theorem thetaExt_zero_eq_mul (d s : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    thetaExt d s 0 θ = ((regLen d s : ℝ) * s) * thetaAdd d s 0 θ := by
  rw [thetaExt_zero d s hθ, thetaAdd_zero d s hθ]; ring

/-- `thetaAdd ≤ thetaExt` for all `κ, θ ≥ 0`. -/
theorem thetaAdd_le_thetaExt (d s : ℕ) {κ θ : ℝ} (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) :
    thetaAdd d s κ θ ≤ thetaExt d s κ θ := by
  rw [thetaAdd_eq, thetaExt_eq]
  set m : ℝ := (regLen d s : ℝ) * s with hm
  have hm0 : 0 ≤ m := by positivity
  have hmm : m ≤ m ^ 2 := by
    have : ((regLen d s * s : ℕ) : ℝ) ≤ ((regLen d s * s : ℕ) : ℝ) ^ 2 := by
      have := Nat.le_mul_self (regLen d s * s)
      rw [sq]; exact_mod_cast this
    simpa [hm] using this
  have hsq : Real.sqrt (2 * regLen d s * s * θ) ≤ (regLen d s : ℝ) * s * Real.sqrt (2 * θ) := by
    rw [show (regLen d s : ℝ) * s * Real.sqrt (2 * θ) = Real.sqrt ((m) ^ 2 * (2 * θ)) by
      rw [Real.sqrt_mul (sq_nonneg m) (2 * θ), Real.sqrt_sq hm0]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h0 : 0 ≤ 2 * κ + Real.sqrt (2 * regLen d s * s * θ) := by positivity
  have h1 := pow_le_pow_left₀ h0 (by linarith : 2 * κ + Real.sqrt (2 * regLen d s * s * θ) ≤
    2 * κ + (regLen d s : ℝ) * s * Real.sqrt (2 * θ)) 2
  have hc : (0 : ℝ) ≤ 32 * (d : ℝ) ^ 2 * (s : ℝ) ^ d := by positivity
  exact mul_le_mul_of_nonneg_left h1 hc

/-- **The diagnostic constants at `d = 4, s = 2`**: `C_bf = 98,304` against `C_ext = 589,824`. -/
theorem constants_d4_s2 {θ : ℝ} (hθ : 0 ≤ θ) :
    thetaAdd 4 2 0 θ = 98304 * θ ∧ thetaExt 4 2 0 θ = 589824 * θ := by
  refine ⟨?_, ?_⟩
  · rw [thetaAdd_zero 4 2 hθ]; norm_num [regLen]
  · rw [thetaExt_zero 4 2 hθ]; norm_num [regLen]

/-- A plaquette counted in `A_b` has deviation at most `A_b` (`pdev ≤ cellAct ≤ bAct`). -/
theorem pdev_le_bAct (W : Link d s N → SU2) (b : Block d N)
    (P : Site d s N → Fin d → Fin d → Prop) (hPs : ∀ y κ μ, P y μ κ → P y κ μ)
    (c : Cell d s) (κ μ : Fin d) (hT : Tch b (siteEquiv s N d (b, c)) κ μ)
    (hP : ¬ P (siteEquiv s N d (b, c)) κ μ) :
    pdev W (siteEquiv s N d (b, c)) κ μ ≤ bAct W b P := by
  have h1 := qd_sq_le_cellAct W b P hPs c κ μ hT hP
  rw [qd_sq_eq_two_pdev] at h1
  have h2 : cellAct W b P c ≤ bAct W b P :=
    Finset.single_le_sum (f := fun c => cellAct W b P c) (fun c _ => cellAct_nonneg W b P c)
      (Finset.mem_univ c)
  linarith

/-- **The additive premise is the STRONGER one**: `RAddShell v R θ ⊆ RShell v R θ`. -/
theorem RAddShell_sub_RShell (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) (θ : ℝ) :
    RAddShell (s := s) v R θ ⊆ RShell v R θ := by
  intro e he y κ μ h1 h2 h3 h4
  set b := blk y with hb
  have hy : siteEquiv s N d (b, cellOf y) = y := siteEquiv_blk_cellOf y
  have hA := he b (mem_outerShell.mpr ⟨h1, h2⟩)
  have := pdev_le_bAct (mergeR v R (fun _ => 1) e) b (TchR R) (TchR_swap' R) (cellOf y) κ μ
    (by rw [hy]; exact h3) (by rw [hy]; exact h4)
  rw [hy] at this
  linarith

/-- … and the plaquette-threshold premise implies the additive one at `d² s^d θ`. -/
theorem RShell_sub_RAddShell (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) {θ : ℝ}
    (hθ : 0 ≤ θ) : RShell (s := s) v R θ ⊆ RAddShell v R ((d : ℝ) ^ 2 * (s : ℝ) ^ d * θ) := by
  classical
  intro e he b hb
  obtain ⟨hbR, hcol⟩ := mem_outerShell.mp hb
  calc bAct (mergeR v R (fun _ => 1) e) b (TchR R)
      ≤ ∑ _c : Cell d s, ∑ _κ : Fin d, ∑ _μ : Fin d, θ := by
        unfold bAct cellAct
        refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun κ _ =>
          Finset.sum_le_sum fun μ _ => ?_
        split_ifs with h
        · exact he _ κ μ (by rw [blk_siteEquiv]; exact hbR) (by rw [blk_siteEquiv]; exact hcol)
            (by rw [blk_siteEquiv]; exact h.2.1) h.2.2
        · exact hθ
    _ = (d : ℝ) ^ 2 * (s : ℝ) ^ d * θ := by
        simp [Finset.sum_const, Finset.card_univ]; ring

/-- One-block analogue: `ExtShell v q θ ⊆ AddShell v q (d² s^d θ)`. -/
theorem ExtShell_sub_AddShell (v : Block d N × Fin d → SU2) (q : Block d N) {θ : ℝ}
    (hθ : 0 ≤ θ) : ExtShell (s := s) v q θ ⊆ AddShell v q ((d : ℝ) ^ 2 * (s : ℝ) ^ d * θ) := by
  classical
  intro e he b hb
  obtain ⟨hcol, hbq⟩ := mem_shellBlocks.mp hb
  calc bAct (mergeV v q (fun _ => 1) e) b (Tch q)
      ≤ ∑ _c : Cell d s, ∑ _κ : Fin d, ∑ _μ : Fin d, θ := by
        unfold bAct cellAct
        refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun κ _ =>
          Finset.sum_le_sum fun μ _ => ?_
        split_ifs with h
        · exact he _ κ μ (by rw [blk_siteEquiv]; exact hcol) (by rw [blk_siteEquiv]; exact hbq)
            (by rw [blk_siteEquiv]; exact h.2.1) h.2.2
        · exact hθ
    _ = (d : ℝ) ^ 2 * (s : ℝ) ^ d * θ := by
        simp [Finset.sum_const, Finset.card_univ]; ring

/-- **NON-VACUITY.**  For `d ≥ 2`, every `κ > 0` and every `N` there is a non-pure-gauge coarse
field with every coarse link within `κ` of `1` for which `e ≡ 1` lies in `AddShell v q (8 d² s^d κ²)`
for every block `q` and in `RAddShell v R (8 d² s^d κ²)` for every set of blocks `R`. -/
theorem addShell_nonvacuous (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) :
    ∃ v : Block d N × Fin d → SU2, ¬ IsPureGauge v ∧ (∀ qμ, qd (v qμ) SU2.one ≤ κ) ∧
      (∀ q : Block d N, (fun _ => (1 : SU2)) ∈
        AddShell (s := s) v q ((d : ℝ) ^ 2 * (s : ℝ) ^ d * (8 * κ ^ 2))) ∧
      ∀ R : Finset (Block d N), (fun _ => (1 : SU2)) ∈
        RAddShell (s := s) v R ((d : ℝ) ^ 2 * (s : ℝ) ^ d * (8 * κ ^ 2)) := by
  obtain ⟨hsmall, _, h3⟩ := homSmall_curved (N := N) hd hκ
  obtain ⟨_, hnp, _⟩ := h3 (fun _ => SU2.one)
  have hcg : cgauge (fun _ => SU2.one) (constV (N := N) (gCurv hd κ)) = constV (gCurv hd κ) := by
    funext qμ
    simp only [cgauge, SU2.one_mul]
    rw [show SU2.inv SU2.one = SU2.one by ext <;> simp [SU2.inv, SU2.one], SU2.mul_one]
  rw [hcg] at hnp
  have h8 : (0 : ℝ) ≤ 8 * κ ^ 2 := by positivity
  refine ⟨constV (gCurv hd κ), hnp, fun qμ => hsmall qμ.2, fun q => ?_, fun R => ?_⟩
  · refine ExtShell_sub_AddShell _ q h8 ?_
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
  · refine RShell_sub_RAddShell _ R h8 ?_
    intro y κ' μ' _ _ _ _
    refine pdev_le_of_links _ (fun ℓ => ?_) y κ' μ'
    by_cases hx : IsAx ℓ
    · obtain ⟨qμ, rfl⟩ := hx
      rw [mergeR_axLink]; exact hsmall qμ.2
    by_cases ht : IsTree ℓ
    · rw [mergeR_tree _ _ _ _ ht, ← BalabanStage4Regularity.one_def, qd_self]; exact hκ.le
    have hf : IsFree ℓ := ⟨ht, hx⟩
    by_cases hb : blk ℓ.1 ∈ R
    · rw [mergeR_block _ R _ _ ⟨⟨⟨ℓ, hf.1⟩, hf.2⟩, hb⟩, ← BalabanStage4Regularity.one_def, qd_self]
      exact hκ.le
    · rw [mergeR_ext _ R _ _ ⟨⟨⟨ℓ, hf.1⟩, hf.2⟩, hb⟩, ← BalabanStage4Regularity.one_def, qd_self]
      exact hκ.le

/-- The background-field rate is never worse than Stage 16's plaquette-threshold rate. -/
theorem certRate_add_le_regionRate (d s : ℕ) {β κ θL θS : ℝ} (hβ : 0 ≤ β) (hκ : 0 ≤ κ)
    (hθS : 0 ≤ θS) : certRate d s β θL (thetaAdd d s κ θS) ≤ regionRate d s β κ θL θS := by
  rw [regionRate_eq_certRate]
  unfold certRate
  have h := thetaAdd_le_thetaExt d s hκ hθS
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) ?_
  exact pow_nonneg (le_trans zero_le_one (one_le_entLink d β)) _

/-! ## Headline -/

/-- **STAGE 17 HEADLINE: the additive (background-field) exterior certificate.**  For every
`d ≥ 2`, `s ≥ 2`, every torus size `L`, every prescribed coarse field `v` (collar-small where
stated) and the SAME conditional law `condLaw5 β v`:
1. one-block extension on the additive shell event, constant `thetaAdd`;
2. region extension on the additive region shell event;
3. closed form `thetaAdd = 32 d² s^d (2κ + √(2(d−1)(s−1)s θ))²`;
4. at `κ = 0`: `thetaAdd = 64 d² s^d (d−1)(s−1)s · θ` and `thetaExt = (d−1)(s−1)s · thetaAdd`;
5. `thetaAdd ≤ thetaExt` for `κ, θ ≥ 0`;
6. structural exterior-measurability of `RAddShell`;
7. `RAddShell θ ⊆ RShell θ` and `RShell θ ⊆ RAddShell (d² s^d θ)`;
8. the sharp one-block recursion with `thetaAdd`;
9. the two-threshold contour step on the premise `RAddShell(θ_S)` (premise kept separate);
10. the two-threshold region bound with the same residue as Stage 16;
11. the background-field rate is `≤` Stage 16's `regionRate`;
12. non-vacuity. -/
theorem stage17_background_field (hs : 2 ≤ s) (hd : 2 ≤ d) :
    (∀ (L : ℕ) [NeZero L] {κ θ : ℝ}, 0 ≤ κ → ∀ (q : Block d L) (v : Block d L × Fin d → SU2),
      MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v →
      ∀ e ∈ AddShell (s := s) v q θ, Tloc q (mergeV v q (fun _ => 1) e) ≤ thetaAdd d s κ θ) ∧
    (∀ (L : ℕ) [NeZero L] {κ θ : ℝ}, 0 ≤ κ → ∀ (R : Finset (Block d L))
      (v : Block d L × Fin d → SU2),
      (∀ q ∈ R, MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v) →
      ∀ e ∈ RAddShell (s := s) v R θ, ∀ q ∈ R,
        Tloc q (mergeR v R (fun _ => 1) e) ≤ thetaAdd d s κ θ) ∧
    (∀ κ θ : ℝ, thetaAdd d s κ θ =
      32 * (d : ℝ) ^ 2 * (s : ℝ) ^ d * (2 * κ + Real.sqrt (2 * regLen d s * s * θ)) ^ 2) ∧
    (∀ θ : ℝ, 0 ≤ θ →
      thetaAdd d s 0 θ = 64 * (d : ℝ) ^ 2 * (s : ℝ) ^ d * ((regLen d s : ℝ) * s) * θ ∧
      thetaExt d s 0 θ = ((regLen d s : ℝ) * s) * thetaAdd d s 0 θ) ∧
    (∀ κ θ : ℝ, 0 ≤ κ → 0 ≤ θ → thetaAdd d s κ θ ≤ thetaExt d s κ θ) ∧
    (∀ (L : ℕ) [NeZero L] (v : Block d L × Fin d → SU2) (R : Finset (Block d L)) (θ : ℝ),
      MeasurableSet (RAddShell (s := s) v R θ) ∧
      ∀ (a : RL d s L R → SU2) (e : XL d s L R → SU2),
        e ∈ RAddShell v R θ ↔ ∀ b ∈ outerShell R, bAct (mergeR v R a e) b (TchR R) ≤ θ) ∧
    (∀ (L : ℕ) [NeZero L] (v : Block d L × Fin d → SU2) (R : Finset (Block d L)) (θ : ℝ),
      RAddShell (s := s) v R θ ⊆ RShell v R θ ∧
      (0 ≤ θ → RShell (s := s) v R θ ⊆ RAddShell v R ((d : ℝ) ^ 2 * (s : ℝ) ^ d * θ))) ∧
    (∀ (L : ℕ) [NeZero L] {β t θ₁ κ : ℝ}, 0 < β → 0 ≤ κ → ∀ (v : Block d L × Fin d → SU2)
      (q : Block d L), MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v →
        condLaw5 β v (BigT (s := s) q (thetaAdd d s κ θ₁ + t)) ≤
          ENNReal.ofReal (sharpBound d s β t) +
            ∑ b ∈ shellBlocks q, condLaw5 β v (BigT (s := s) b θ₁)) ∧
    (∀ (L : ℕ) [NeZero L] {β κ θL θS : ℝ}, 0 < β → 0 ≤ κ → ∀ (R : Finset (Block d L)),
      R.Nonempty → ∀ v : Block d L × Fin d → SU2,
      (∀ q ∈ R, MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v) →
        condLaw5 β v ((⋂ q ∈ R, BigT (s := s) q θL) ∩ extR R ⁻¹' RAddShell v R θS) ≤
          ENNReal.ofReal (certRate d s β θL (thetaAdd d s κ θS) ^ R.card) *
            condLaw5 β v (extR R ⁻¹' RAddShell (s := s) v R θS)) ∧
    (∀ (L : ℕ) [NeZero L] {β κ θL θS : ℝ}, 0 < β → 0 ≤ κ → ∀ (R : Finset (Block d L)),
      R.Nonempty → ∀ v : Block d L × Fin d → SU2,
      (∀ q ∈ R, MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v) →
        condLaw5 β v (⋂ q ∈ R, BigT (s := s) q θL) ≤
          ENNReal.ofReal (certRate d s β θL (thetaAdd d s κ θS) ^ R.card) +
            ∑ b ∈ outerShell R, condLaw5 β v (BigT (s := s) b θS)) ∧
    (∀ β κ θL θS : ℝ, 0 ≤ β → 0 ≤ κ → 0 ≤ θS →
      certRate d s β θL (thetaAdd d s κ θS) ≤ regionRate d s β κ θL θS) ∧
    (∀ (L : ℕ) [NeZero L] {κ : ℝ}, 0 < κ → ∃ v : Block d L × Fin d → SU2, ¬ IsPureGauge v ∧
      (∀ qμ, qd (v qμ) SU2.one ≤ κ) ∧
      (∀ q : Block d L, (fun _ => (1 : SU2)) ∈
        AddShell (s := s) v q ((d : ℝ) ^ 2 * (s : ℝ) ^ d * (8 * κ ^ 2))) ∧
      ∀ R : Finset (Block d L), (fun _ => (1 : SU2)) ∈
        RAddShell (s := s) v R ((d : ℝ) ^ 2 * (s : ℝ) ^ d * (8 * κ ^ 2))) := by
  have hd1 : 1 ≤ d := by omega
  refine ⟨fun L _ κ θ hκ q v hv e he => exists_fill_of_addShell hκ hv he,
    fun L _ κ θ hκ R v hv e he q hq => Tloc_mergeR_one_le_add hκ hv he hq,
    fun κ θ => thetaAdd_eq d s κ θ,
    fun θ hθ => ⟨thetaAdd_zero d s hθ, thetaExt_zero_eq_mul d s hθ⟩,
    fun κ θ hκ hθ => thetaAdd_le_thetaExt d s hκ hθ,
    fun L _ v R θ => ⟨measurableSet_RAddShell v R θ, fun a e => mem_RAddShell_iff v R θ a e⟩,
    fun L _ v R θ => ⟨RAddShell_sub_RShell v R θ, fun hθ => RShell_sub_RAddShell v R hθ⟩,
    fun L _ β t θ₁ κ hβ hκ v q hv => condLaw5_bigT_le_addShell_sharp hs hd1 hβ hκ v q hv,
    fun L _ β κ θL θS hβ hκ R hR v hv => condLaw5_allBad_RAddShell_le hs hd1 hβ hκ hR hv,
    fun L _ β κ θL θS hβ hκ R hR v hv => condLaw5_allBad_add_le hs hd1 hβ hκ hR hv,
    fun β κ θL θS hβ hκ hθS => certRate_add_le_regionRate d s hβ hκ hθS,
    fun L _ κ hκ => addShell_nonvacuous hd hκ⟩

end MathIR.YM.BalabanStage17

#print axioms MathIR.YM.BalabanStage17.cs_two
#print axioms MathIR.YM.BalabanStage17.mem_belowSet
#print axioms MathIR.YM.BalabanStage17.mem_crossSet
#print axioms MathIR.YM.BalabanStage17.cellPred_le
#print axioms MathIR.YM.BalabanStage17.reg_internal_add
#print axioms MathIR.YM.BalabanStage17.reg_cross_add
#print axioms MathIR.YM.BalabanStage17.cellAct_nonneg
#print axioms MathIR.YM.BalabanStage17.bAct_nonneg
#print axioms MathIR.YM.BalabanStage17.qd_sq_eq_two_pdev
#print axioms MathIR.YM.BalabanStage17.qd_sq_le_cellAct
#print axioms MathIR.YM.BalabanStage17.qd_internal_eq_zero
#print axioms MathIR.YM.BalabanStage17.straddle_tch
#print axioms MathIR.YM.BalabanStage17.straddle_not_tch
#print axioms MathIR.YM.BalabanStage17.link_le_bAct
#print axioms MathIR.YM.BalabanStage17.bAct_le_Tloc
#print axioms MathIR.YM.BalabanStage17.bAct_congr
#print axioms MathIR.YM.BalabanStage17.continuous_bAct
#print axioms MathIR.YM.BalabanStage17.bAct_mergeV_indep
#print axioms MathIR.YM.BalabanStage17.mem_addShell_iff
#print axioms MathIR.YM.BalabanStage17.measurableSet_addShell
#print axioms MathIR.YM.BalabanStage17.thetaAdd_eq
#print axioms MathIR.YM.BalabanStage17.addEps_nonneg
#print axioms MathIR.YM.BalabanStage17.mem_BE_of_addShell
#print axioms MathIR.YM.BalabanStage17.exists_fill_of_addShell
#print axioms MathIR.YM.BalabanStage17.mergeV_mem_bigT_of_not_addShell
#print axioms MathIR.YM.BalabanStage17.condLaw5_addShell_compl_le
#print axioms MathIR.YM.BalabanStage17.condLaw5_bigT_le_addShell_sharp
#print axioms MathIR.YM.BalabanStage17.TchR_swap'
#print axioms MathIR.YM.BalabanStage17.bAct_mergeR_indep
#print axioms MathIR.YM.BalabanStage17.mem_RAddShell_iff
#print axioms MathIR.YM.BalabanStage17.measurableSet_RAddShell
#print axioms MathIR.YM.BalabanStage17.mem_outerShell
#print axioms MathIR.YM.BalabanStage17.mem_BE_of_RAddShell
#print axioms MathIR.YM.BalabanStage17.Tloc_mergeR_one_le_add
#print axioms MathIR.YM.BalabanStage17.tailBound_cert_eq
#print axioms MathIR.YM.BalabanStage17.regionRate_eq_certRate
#print axioms MathIR.YM.BalabanStage17.specKR_allBad_le_of_cert
#print axioms MathIR.YM.BalabanStage17.condLaw5_allBad_cert_le
#print axioms MathIR.YM.BalabanStage17.mergeR_mem_bigT_of_not_RAddShell
#print axioms MathIR.YM.BalabanStage17.condLaw5_RAddShell_compl_le
#print axioms MathIR.YM.BalabanStage17.condLaw5_allBad_RAddShell_le
#print axioms MathIR.YM.BalabanStage17.condLaw5_allBad_add_le
#print axioms MathIR.YM.BalabanStage17.thetaAdd_zero
#print axioms MathIR.YM.BalabanStage17.thetaExt_zero
#print axioms MathIR.YM.BalabanStage17.thetaExt_zero_eq_mul
#print axioms MathIR.YM.BalabanStage17.thetaAdd_le_thetaExt
#print axioms MathIR.YM.BalabanStage17.constants_d4_s2
#print axioms MathIR.YM.BalabanStage17.pdev_le_bAct
#print axioms MathIR.YM.BalabanStage17.RAddShell_sub_RShell
#print axioms MathIR.YM.BalabanStage17.RShell_sub_RAddShell
#print axioms MathIR.YM.BalabanStage17.ExtShell_sub_AddShell
#print axioms MathIR.YM.BalabanStage17.addShell_nonvacuous
#print axioms MathIR.YM.BalabanStage17.certRate_add_le_regionRate
#print axioms MathIR.YM.BalabanStage17.stage17_background_field
