/-
  MathIR/YM/BalabanStage5CoarseConditional.lean
  ---------------------------------------------
  Bałaban programme, Stage 5 (bridge round 2, 2026-12-02).  `leanprover/lean4:v4.32.0`, Mathlib.
  Imports (not edited): `BalabanStage4Regularity` (hence Stage 3) and
  `SU2ProductHaarTransferAndGaugeFixBridge` (hence `SU2ProductHaarWilsonMeasure`: the actual
  normalised Haar measure `su2Haar` on the SAME quaternion `SU2` that Stages 3–4 use).
  Report: `ym_bridge_round2/BALABAN_STAGE5_REPORT.md`.

  Kernel-checked (axioms `propext, Classical.choice, Quot.sound` only):
  1. The Wilson Gibbs measure on the torus `(ℤ/sNℤ)^d`, block side `s`, quaternion `SU(2)`
     links: `wilsonGibbs β = Z⁻¹ exp(−β ∑_{x,μ<ν}(1 − ½tr U_p)) ∏ dHaar` (equivalently
     `∝ exp(β ∑_p ½ tr U_p) ∏ dHaar`; the constant `e^{−β·#plaq}` cancels), a probability measure.
  2. Exact block-axial gauge fixing with Faddeev–Popov factor 1.  `axGauge U` depends only on
     the in-block tree links (`axG_congr`) and is continuous; with `Φ U = U^{axGauge U}`:
     `map_gaugeFix_prodHaar` (`Φ_* prodHaar = fixedHaar`: tree links `1`, the other links
     independent Haar, NO Jacobian) and the headline `map_gaugeFix_wilsonGibbs`
     (`Φ_* wilsonGibbs β = fixedGibbs β`, the Wilson weight on `fixedHaar`); gauge-invariant
     observables agree (`lintegral_wilsonGibbs_of_gaugeInv`); the law of the coarse field `V` is
     unchanged (`map_coarseV_wilsonGibbs`).  Re-proved on the torus types (the generic
     `integral_prodHaar_maximalTree_reduction` covers only gauge-invariant integrands, and
     `H ∘ Φ` is not gauge invariant: residual corner gauge).
  3. THE COARSE-CONDITIONED MARGINAL.  On configurations with tree links `1` the coarse field is
     the vector of axis-link values (`coarseV_of_tree`, generalising `cross_axis_eq_coarse`).
     `condLaw5 β v` = tree links `1`, axis links `v`, remaining links
     `Z(v)⁻¹ exp(−β ∑(1 − ½tr U_p)) ∏ dHaar` (`lintegral_condLaw5`, exact formula); it is a
     probability measure on the fibre `{V = v}` (`condLaw5_coarseV`, `condLaw5_tree`).  The
     disintegration `fixedGibbs_disintegration` and the headline
     `wilsonGibbs_coarse_conditional`: for every measurable `f ≥ 0`,
     `E_β[f(V(U), Φ U)] = E_β[∫ f(V(U), W) dκ_β(V(U))(W)]`;
     `wilsonGibbs_condExp_gaugeInv`: `E_β[F | V] = ∫ F dκ_β(V)` for gauge-invariant `F`.
  4. Pinning Stage 3's bridge.  `fluctCoord` (inverse of Stage 3's chart on the upper hemisphere,
     `fluctCoord_Ufine`) and `stage5FluctLaw U β` (pushforward of the exact marginal; faithful only
     off the chart-failure event `lowerHemi U`, since `chartInv` folds `q ~ −q`:
     `fluctCoord_flip`, `fluctCoord_antipode`, review witnesses).  OBSTRUCTION
     `stage3_bridge_not_pinnable` (any `s ≥ 1`): NO `WilsonBackgroundBridge` has
     `condLaw = stage5FluctLaw`.  The cause is the HARD coarse constraint (axis coordinates are
     deterministic), so Stage 3's soft-conditioned bridge cannot carry any hard-conditioned law in
     any gauge; this confirms Stage 3's disclosed design, it is not a verdict on Feynman gauge.
     Restated bridge `CoarseConditionedBridge`: law pinned definitionally to `stage5FluctLaw`,
     reference pinned to the axial Gaussian `axRef` (free coordinates `N(0, K⁻¹)`, `K = s² dᵀd`
     restricted to free links, `axialK_posSemidef`; pinned coordinates exact, `axRef_pinned`,
     `stage5FluctLaw_pinned`), guards `β > 0`, `K` positive definite, background in axial gauge
     (`tree_gauge`, so pinned coordinates are `0`, `pinnedCoord_zero`; achievable by
     `gaugeFix_background`), chart-failure mass `≤ εL` (`hemi`); `expect_le` and
     `expect_le_config` (configuration observables, sign-sensitive ones included).

  classification: derived_lemma (measure theory, gauge fixing, disintegration, obstruction) +
  interface_definition (`CoarseConditionedBridge`).  Classical.
  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - `CoarseConditionedBridge` is a HYPOTHESIS: no instance is constructed and no estimate on the
    interacting law is proved.  Its scalar `r` is free, so on a bounded box SOME finite `δ`
    generically exists; content requires an explicit target `δ(β), εL(β) → 0` ([conjecture]).  Its `δ` must absorb the cubic and higher Wilson terms, the Haar
    Jacobian in the gnomonic chart, the background-curvature terms (`K` is the `U ≡ 1` curl form,
    no transporters) and the linear term at a non-critical background.  With no free links
    (`s = 1` or `d = 1`) both laws are the same point mass and the bridge holds trivially, which
    is correct (nothing fluctuates); `exists_free` shows free links exist for `s, d ≥ 2`.
    Positive definiteness of `K` (a closed 1-form vanishing on tree and axis links is `0`; an easy
    Stage 6 lemma) and decay of `K⁻¹` are NOT proved; Stage 3's Feynman-gauge coercivity/decay do not apply to `K`.
  - The conditional law is constructed and proved to satisfy the disintegration identity; its
    a.e.-uniqueness (standard Borel) is not formalised.
  - The coarse field is Stage 4's straight-path `coarseLink`, not Bałaban's averaged `Q(U)`;
    conditioning is in the block-axial gauge (gauge-fixed configuration given `V`), which is
    exact (FP = 1) but has the factor-`s` and crossing-link losses of Stage 4.
  - Single scale; no induction, no large-field control, no mass gap.
  - Does NOT verify `src/mlx2/` inference runtime code (`scope: "mlx2_runtime"` is separate).
-/
import MathIR.YM.BalabanStage4Regularity
import MathIR.YM.SU2ProductHaarTransferAndGaugeFixBridge

set_option maxHeartbeats 400000
set_option autoImplicit false

open scoped BigOperators ENNReal Matrix
open Finset
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.BalabanStage5CoarseConditional

open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage4Regularity
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU2ProductHaarTransferAndGaugeFix

variable {d s N : ℕ} [NeZero s] [NeZero N]

/-! ## 1. Tree links of the block-axial gauge -/

theorem cellOf_siteEquiv (q : Block d N) (r : Cell d s) :
    cellOf (siteEquiv s N d (q, r)) = r := by
  simp [cellOf]

theorem siteEquiv_blk_cellOf (x : Site d s N) : siteEquiv s N d (blk x, cellOf x) = x := by
  simp [blk, cellOf]

/-- In-block tree links of the block-axial gauge: `(x, ν)` with in-block position `r` is a tree
link iff `r_j = 0` for all `j < ν` and `r_ν + 1 < s` (the link stays inside the block). -/
def IsTree (ℓ : Link d s N) : Prop :=
  (∀ j < ℓ.2, (cellOf ℓ.1 j).val = 0) ∧ (cellOf ℓ.1 ℓ.2).val + 1 < s

noncomputable instance : DecidablePred (IsTree (d := d) (s := s) (N := N)) :=
  Classical.decPred _

theorem isTree_siteEquiv (q : Block d N) (r : Cell d s) (ν : Fin d) :
    IsTree (siteEquiv s N d (q, r), ν) ↔ (∀ j < ν, (r j).val = 0) ∧ (r ν).val + 1 < s := by
  simp [IsTree, cellOf_siteEquiv]

/-- The link used in one step of the `axG` recursion is a tree link. -/
theorem isTree_axG_step (q : Block d N) (r : Cell d s) (h : ∃ j, (r j).val ≠ 0) :
    IsTree (siteEquiv s N d (q, cellPred r (firstNZ r h)), firstNZ r h) := by
  rw [isTree_siteEquiv]
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [cellPred_val_ne (ne_of_lt hj)]
    by_contra hne
    exact absurd (firstNZ_le r h hne) (not_le.mpr hj)
  · rw [cellPred_val_self]
    have := firstNZ_spec r h
    have := (r (firstNZ r h)).isLt
    omega

/-- **`axG` depends only on tree links.** -/
theorem axG_congr {U U' : Link d s N → SU2} (hUU : ∀ ℓ, IsTree ℓ → U ℓ = U' ℓ) (q : Block d N) :
    ∀ n (r : Cell d s), ∑ j, (r j).val = n → axG U q r = axG U' q r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro r hr
    rw [axG.eq_def U q r, axG.eq_def U' q r]
    by_cases h : ∃ j, (r j).val ≠ 0
    · rw [dif_pos h, dif_pos h]
      have hlt : ∑ j, (cellPred r (firstNZ r h) j).val < n := by
        have := sum_cellPred r (firstNZ r h) Finset.univ (Finset.mem_univ _) (firstNZ_spec r h)
        omega
      rw [ih _ hlt _ rfl, hUU _ (isTree_axG_step q r h)]
    · rw [dif_neg h, dif_neg h]

theorem axGauge_congr {U U' : Link d s N → SU2} (hUU : ∀ ℓ, IsTree ℓ → U ℓ = U' ℓ) :
    axGauge U = axGauge U' := by
  funext x
  exact axG_congr hUU _ _ _ rfl

theorem continuous_axG (q : Block d N) :
    ∀ n (r : Cell d s), ∑ j, (r j).val = n → Continuous fun U : Link d s N → SU2 => axG U q r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro r hr
    by_cases h : ∃ j, (r j).val ≠ 0
    · have e : (fun U : Link d s N → SU2 => axG U q r) = fun U =>
          axG U q (cellPred r (firstNZ r h)) *
            U (siteEquiv s N d (q, cellPred r (firstNZ r h)), firstNZ r h) := by
        funext U; rw [axG.eq_def, dif_pos h]; rfl
      have hlt : ∑ j, (cellPred r (firstNZ r h) j).val < n := by
        have := sum_cellPred r (firstNZ r h) Finset.univ (Finset.mem_univ _) (firstNZ_spec r h)
        omega
      rw [e]
      exact (ih _ hlt _ rfl).mul (continuous_apply _)
    · have e : (fun U : Link d s N → SU2 => axG U q r) = fun _ => SU2.one := by
        funext U; rw [axG.eq_def, dif_neg h]
      rw [e]; exact continuous_const

theorem continuous_axGauge (x : Site d s N) :
    Continuous fun U : Link d s N → SU2 => axGauge U x :=
  continuous_axG _ _ _ rfl

/-! ## 2. The gauge-fixing map and the exact maximal-tree reduction on the torus -/

/-- The block-axial gauge fixing `Φ(U) = U^{axGauge U}`. -/
noncomputable def gaugeFix (U : Link d s N → SU2) : Link d s N → SU2 := gaugeT (axGauge U) U

theorem continuous_gaugeFix : Continuous (gaugeFix (d := d) (s := s) (N := N)) := by
  refine continuous_pi fun ℓ => ?_
  show Continuous fun U : Link d s N → SU2 =>
    axGauge U ℓ.1 * U ℓ * (axGauge U (ℓ.1 + unitVec ℓ.2))⁻¹
  exact ((continuous_axGauge _).mul (continuous_apply _)).mul (continuous_axGauge _).inv

theorem measurable_gaugeFix : Measurable (gaugeFix (d := d) (s := s) (N := N)) :=
  continuous_gaugeFix.measurable

theorem gaugeFix_tree (U : Link d s N → SU2) {ℓ : Link d s N} (h : IsTree ℓ) :
    gaugeFix U ℓ = 1 := by
  obtain ⟨x, ν⟩ := ℓ
  have := tree_link U (blk x) (cellOf x) ν h.1 h.2
  rw [siteEquiv_blk_cellOf] at this
  exact this

/-- Non-tree link coordinates. -/
abbrev NT (d s N : ℕ) [NeZero s] [NeZero N] := {ℓ : Link d s N // ¬ IsTree ℓ}

/-- Configuration with all tree links `1` and non-tree links `c`. -/
noncomputable def comb (c : NT d s N → SU2) : Link d s N → SU2 :=
  combineTreeNonTree IsTree (fun _ => 1) c

theorem comb_tree (c : NT d s N → SU2) {ℓ : Link d s N} (h : IsTree ℓ) : comb c ℓ = 1 := by
  simp [comb, combineTreeNonTree, h]

theorem comb_nt (c : NT d s N → SU2) {ℓ : Link d s N} (h : ¬ IsTree ℓ) : comb c ℓ = c ⟨ℓ, h⟩ := by
  simp [comb, combineTreeNonTree, h]

theorem measurable_comb : Measurable (comb (d := d) (s := s) (N := N)) := by
  refine measurable_pi_lambda _ fun ℓ => ?_
  by_cases h : IsTree ℓ
  · simp only [comb_tree _ h]; exact measurable_const
  · simp only [comb_nt _ h]; exact measurable_pi_apply _

/-- Splitting a full configuration into tree and non-tree coordinates. -/
noncomputable def eSplit : (Link d s N → SU2) ≃ᵐ
    (({ℓ : Link d s N // IsTree ℓ} → SU2) × (NT d s N → SU2)) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link d s N => SU2) IsTree

theorem eSplit_symm_apply (a : {ℓ : Link d s N // IsTree ℓ} → SU2) (c : NT d s N → SU2) :
    eSplit.symm (a, c) = combineTreeNonTree IsTree a c := by
  funext ℓ
  by_cases h : IsTree ℓ <;> simp [eSplit, combineTreeNonTree, h]

theorem measurePreserving_eSplit :
    MeasurePreserving (eSplit (d := d) (s := s) (N := N)) (prodHaar (Link d s N))
      ((prodHaar {ℓ : Link d s N // IsTree ℓ}).prod (prodHaar (NT d s N))) := by
  unfold prodHaar eSplit
  exact measurePreserving_piEquivPiSubtypeProd (fun _ : Link d s N => su2Haar) IsTree

/-- Left/right multiplication of the non-tree links by the gauge transformation `g`. -/
def ntShift (g : Site d s N → SU2) (c : NT d s N → SU2) : NT d s N → SU2 :=
  gaugeTransform (fun ℓ : NT d s N => ℓ.1.1) (fun ℓ : NT d s N => ℓ.1.1 + unitVec ℓ.1.2) g c

/-- **Pointwise maximal-tree reduction.** -/
theorem gaugeFix_combine (a : {ℓ : Link d s N // IsTree ℓ} → SU2) (c : NT d s N → SU2) :
    gaugeFix (combineTreeNonTree IsTree a c) =
      comb (ntShift (axGauge (combineTreeNonTree IsTree a (fun _ => 1))) c) := by
  funext ℓ
  by_cases h : IsTree ℓ
  · rw [gaugeFix_tree _ h, comb_tree _ h]
  · rw [comb_nt _ h]
    have hg : axGauge (combineTreeNonTree IsTree a c) =
        axGauge (combineTreeNonTree IsTree a (fun _ => 1)) :=
      axGauge_congr fun ℓ' h' => by simp [combineTreeNonTree, h']
    simp only [gaugeFix, gaugeT, hg, ntShift, gaugeTransform]
    simp [combineTreeNonTree, h, SU2.mul_assoc]

/-- **Exact axial gauge fixing of product Haar (Faddeev–Popov factor `1`).** For every measurable
`f ≥ 0`, `∫ f(U^{axGauge U}) dHaar(U) = ∫ f(tree links = 1, non-tree links = c) dHaar(c)`. -/
theorem lintegral_gaugeFix_prodHaar (f : (Link d s N → SU2) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ U, f (gaugeFix U) ∂prodHaar (Link d s N) = ∫⁻ c, f (comb c) ∂prodHaar (NT d s N) := by
  have hmp := (measurePreserving_eSplit (d := d) (s := s) (N := N)).symm
  rw [← hmp.map_eq, lintegral_map (f := fun U => f (gaugeFix U)) (hf.comp measurable_gaugeFix)
    eSplit.symm.measurable,
    lintegral_prod (fun z => f (gaugeFix (eSplit.symm z)))
      ((hf.comp measurable_gaugeFix).comp eSplit.symm.measurable).aemeasurable]
  have hinner : ∀ a : {ℓ : Link d s N // IsTree ℓ} → SU2,
      ∫⁻ c, f (gaugeFix (eSplit.symm (a, c))) ∂prodHaar (NT d s N) =
        ∫⁻ c, f (comb c) ∂prodHaar (NT d s N) := by
    intro a
    simp_rw [eSplit_symm_apply, gaugeFix_combine]
    exact (measurePreserving_gaugeTransform (src := fun ℓ : NT d s N => ℓ.1.1)
      (dst := fun ℓ : NT d s N => ℓ.1.1 + unitVec ℓ.1.2) _).lintegral_comp
      (hf.comp measurable_comb)
  simp_rw [hinner]
  rw [lintegral_const, measure_univ, mul_one]

/-! ## 3. The Wilson Gibbs measure on the torus and its axial gauge fixing -/

theorem continuous_su2mul {X : Type*} [TopologicalSpace X] {f g : X → SU2} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => SU2.mul (f x) (g x) :=
  hf.mul hg

theorem continuous_su2inv {X : Type*} [TopologicalSpace X] {f : X → SU2} (hf : Continuous f) :
    Continuous fun x => SU2.inv (f x) :=
  hf.inv

omit [NeZero s] [NeZero N] in
theorem continuous_plaqT (x : Site d s N) (μ ν : Fin d) :
    Continuous fun U : Link d s N → SU2 => plaqT U x μ ν := by
  unfold plaqT
  exact continuous_su2mul (continuous_su2mul (continuous_su2mul (continuous_apply _)
    (continuous_apply _)) (continuous_su2inv (continuous_apply _)))
    (continuous_su2inv (continuous_apply _))

theorem continuous_wilsonDev : Continuous (wilsonDev (d := d) (s := s) (N := N)) := by
  unfold wilsonDev
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun μ _ =>
    continuous_finsetSum _ fun ν _ => ?_
  by_cases h : μ < ν
  · simp only [h, if_true]
    exact continuous_const.sub (continuous_a0.comp (continuous_plaqT x μ ν))
  · simp only [h, if_false]; exact continuous_const

omit [NeZero s] [NeZero N] in
theorem wilsonDev_term_bounds (U : Link d s N → SU2) (x : Site d s N) (μ ν : Fin d) :
    0 ≤ (if μ < ν then 1 - SU2.halfTr (plaqT U x μ ν) else 0) ∧
      (if μ < ν then 1 - SU2.halfTr (plaqT U x μ ν) else 0) ≤ 2 := by
  have h := abs_le.mp (SU2.abs_halfTr_le_one (plaqT U x μ ν))
  split_ifs <;> constructor <;> linarith [h.1, h.2]

/-- `wilsonDev ≤ wdMax`: each of the `|Λ| d²` terms lies in `[0, 2]`. -/
noncomputable def wdMax (d s N : ℕ) [NeZero s] [NeZero N] : ℝ :=
  2 * ((Fintype.card (Site d s N) : ℝ) * d * d)

theorem wilsonDev_nonneg (U : Link d s N → SU2) : 0 ≤ wilsonDev U :=
  sum_nonneg fun x _ => sum_nonneg fun μ _ => sum_nonneg fun ν _ =>
    (wilsonDev_term_bounds U x μ ν).1

theorem wilsonDev_le (U : Link d s N → SU2) : wilsonDev U ≤ wdMax d s N := by
  unfold wilsonDev wdMax
  calc _ ≤ ∑ _x : Site d s N, ∑ _μ : Fin d, ∑ _ν : Fin d, (2 : ℝ) :=
        sum_le_sum fun x _ => sum_le_sum fun μ _ => sum_le_sum fun ν _ =>
          (wilsonDev_term_bounds U x μ ν).2
    _ = _ := by simp [Finset.sum_const, Finset.card_univ]; ring

/-- **Boltzmann weight** `exp(−β ∑_{x,μ<ν} (1 − ½ tr U_p))`.  Since
`∑(1 − ½tr U_p) = #plaquettes − ∑ ½tr U_p`, this is `e^{−β·#plaq} · exp(β ∑_p ½ tr U_p)`, so the
normalised measure is the standard Wilson measure `∝ exp(β ∑_p ½ Re tr U_p) ∏ dHaar` (the constant
cancels). -/
noncomputable def boltz (β : ℝ) (U : Link d s N → SU2) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(β * wilsonDev U)))

theorem measurable_boltz (β : ℝ) : Measurable (boltz (d := d) (s := s) (N := N) β) :=
  ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul continuous_wilsonDev).neg).measurable

theorem boltz_gaugeT (β : ℝ) (g : Site d s N → SU2) (U : Link d s N → SU2) :
    boltz β (gaugeT g U) = boltz β U := by
  simp [boltz, wilsonDev_gaugeT]

theorem boltz_gaugeFix (β : ℝ) (U : Link d s N → SU2) : boltz β (gaugeFix U) = boltz β U :=
  boltz_gaugeT β _ U

theorem boltz_bounds (β : ℝ) (U : Link d s N → SU2) :
    ENNReal.ofReal (Real.exp (-(|β| * wdMax d s N))) ≤ boltz β U ∧
      boltz β U ≤ ENNReal.ofReal (Real.exp (|β| * wdMax d s N)) := by
  have h0 := wilsonDev_nonneg U
  have h1 := wilsonDev_le U
  have hab : |β * wilsonDev U| ≤ |β| * wdMax d s N := by
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg β)
  have := abs_le.mp hab
  constructor <;> refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_) <;> linarith [this.1, this.2]

theorem lintegral_boltz_ne (P : Measure (Link d s N → SU2)) [IsProbabilityMeasure P] (β : ℝ) :
    ∫⁻ U, boltz β U ∂P ≠ 0 ∧ ∫⁻ U, boltz β U ∂P ≠ ⊤ := by
  constructor
  · refine (lt_of_lt_of_le ?_ (lintegral_mono fun U => (boltz_bounds β U).1)).ne'
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  · refine (lt_of_le_of_lt (lintegral_mono fun U => (boltz_bounds β U).2) ?_).ne
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top

/-- Normalised Boltzmann measure over a base measure `P` on configurations. -/
noncomputable def gibbsOn (P : Measure (Link d s N → SU2)) (β : ℝ) : Measure (Link d s N → SU2) :=
  (∫⁻ U, boltz β U ∂P)⁻¹ • P.withDensity (boltz β)

theorem lintegral_gibbsOn (P : Measure (Link d s N → SU2)) (β : ℝ)
    (f : (Link d s N → SU2) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ U, f U ∂gibbsOn P β = (∫⁻ U, boltz β U ∂P)⁻¹ * ∫⁻ U, boltz β U * f U ∂P := by
  rw [gibbsOn, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ (measurable_boltz β) hf]
  rfl

theorem isProbabilityMeasure_gibbsOn (P : Measure (Link d s N → SU2)) [IsProbabilityMeasure P]
    (β : ℝ) : IsProbabilityMeasure (gibbsOn P β) := by
  constructor
  have h := lintegral_gibbsOn P β (fun _ => 1) measurable_const
  simp only [lintegral_const, one_mul, mul_one] at h
  rw [h]
  exact ENNReal.inv_mul_cancel (lintegral_boltz_ne P β).1 (lintegral_boltz_ne P β).2

/-- **The Wilson Gibbs measure** on the torus `(ℤ/sNℤ)^d`, quaternion `SU(2)` links:
`dμ_β(U) = Z⁻¹ exp(−β ∑_{x,μ<ν}(1 − ½ tr U_p)) ∏_ℓ dHaar(U_ℓ)`, with the repository's actual
normalised Haar measure `su2Haar` (`prodHaar`). -/
noncomputable def wilsonGibbs (β : ℝ) : Measure (Link d s N → SU2) :=
  gibbsOn (prodHaar (Link d s N)) β

instance (β : ℝ) : IsProbabilityMeasure (wilsonGibbs (d := d) (s := s) (N := N) β) :=
  isProbabilityMeasure_gibbsOn _ β

/-- **Axial-gauge-fixed Haar measure**: tree links `= 1`, non-tree links independent Haar. -/
noncomputable def fixedHaar : Measure (Link d s N → SU2) :=
  Measure.map comb (prodHaar (NT d s N))

instance : IsProbabilityMeasure (fixedHaar (d := d) (s := s) (N := N)) :=
  Measure.isProbabilityMeasure_map measurable_comb.aemeasurable

theorem lintegral_fixedHaar (f : (Link d s N → SU2) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ W, f W ∂fixedHaar = ∫⁻ c, f (comb c) ∂prodHaar (NT d s N) :=
  lintegral_map hf measurable_comb

/-- **Gauge fixing pushes product Haar to the axial-gauge-fixed Haar measure** (no Jacobian:
Faddeev–Popov factor `1`). -/
theorem map_gaugeFix_prodHaar :
    Measure.map gaugeFix (prodHaar (Link d s N)) = fixedHaar (d := d) (s := s) (N := N) :=
  Measure.ext_of_lintegral _ fun f hf => by
    rw [lintegral_map hf measurable_gaugeFix, lintegral_gaugeFix_prodHaar f hf,
      lintegral_fixedHaar f hf]

/-- **The axial-gauge-fixed Wilson measure** (tree links `1`, Wilson weight on the rest). -/
noncomputable def fixedGibbs (β : ℝ) : Measure (Link d s N → SU2) := gibbsOn fixedHaar β

instance (β : ℝ) : IsProbabilityMeasure (fixedGibbs (d := d) (s := s) (N := N) β) :=
  isProbabilityMeasure_gibbsOn _ β

theorem lintegral_gaugeFix_wilsonGibbs (β : ℝ) (f : (Link d s N → SU2) → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ U, f (gaugeFix U) ∂wilsonGibbs β = ∫⁻ W, f W ∂fixedGibbs β := by
  rw [wilsonGibbs, fixedGibbs,
    lintegral_gibbsOn _ _ (fun U => f (gaugeFix U)) (hf.comp measurable_gaugeFix),
    lintegral_gibbsOn _ _ _ hf]
  have hZ : ∫⁻ U, boltz β U ∂prodHaar (Link d s N) =
      ∫⁻ W, boltz β W ∂(fixedHaar (d := d) (s := s) (N := N)) := by
    rw [lintegral_fixedHaar _ (measurable_boltz β),
      ← lintegral_gaugeFix_prodHaar _ (measurable_boltz β)]
    simp_rw [boltz_gaugeFix]
  have hN : ∫⁻ U, boltz β U * f (gaugeFix U) ∂prodHaar (Link d s N) =
      ∫⁻ W, boltz β W * f W ∂(fixedHaar (d := d) (s := s) (N := N)) := by
    rw [lintegral_fixedHaar (fun W => boltz β W * f W) ((measurable_boltz β).mul hf),
      ← lintegral_gaugeFix_prodHaar (fun W => boltz β W * f W) ((measurable_boltz β).mul hf)]
    simp_rw [boltz_gaugeFix]
  rw [hZ, hN]

/-- **HEADLINE (gauge fixing preserves the Wilson measure).** The block-axial gauge fixing
`U ↦ U^{axGauge U}` pushes the Wilson Gibbs measure forward to the axial-gauge-fixed Wilson
measure (tree links `= 1`, Wilson weight times product Haar on the non-tree links, same
normalisation). -/
theorem map_gaugeFix_wilsonGibbs (β : ℝ) :
    Measure.map gaugeFix (wilsonGibbs (d := d) (s := s) (N := N) β) = fixedGibbs β :=
  Measure.ext_of_lintegral _ fun f hf => by
    rw [lintegral_map hf measurable_gaugeFix, lintegral_gaugeFix_wilsonGibbs β f hf]

/-- Gauge-invariant observables have the same expectation in the axial-gauge-fixed measure. -/
theorem lintegral_wilsonGibbs_of_gaugeInv (β : ℝ) (F : (Link d s N → SU2) → ℝ≥0∞)
    (hF : Measurable F) (hinv : ∀ (g : Site d s N → SU2) U, F (gaugeT g U) = F U) :
    ∫⁻ U, F U ∂wilsonGibbs β = ∫⁻ W, F W ∂fixedGibbs β := by
  rw [← lintegral_gaugeFix_wilsonGibbs β F hF]
  simp only [gaugeFix, hinv]

/-! ## 4. The coarse field -/

/-- The coarse field `V = coarseLink U` (Stage 4), uncurried: `V(q,μ)`. -/
def coarseV (U : Link d s N → SU2) : Block d N × Fin d → SU2 := fun qμ => coarseLink U qμ.1 qμ.2

omit [NeZero s] [NeZero N] in
theorem continuous_holLine (x : Site d s N) (μ : Fin d) :
    ∀ t, Continuous fun U : Link d s N → SU2 => holLine U x μ t
  | 0 => continuous_const
  | t + 1 => (continuous_holLine x μ t).mul (continuous_apply _)

theorem measurable_coarseV : Measurable (coarseV (d := d) (s := s) (N := N)) :=
  (continuous_pi fun _ => continuous_holLine _ _ _).measurable

theorem coarseV_gaugeFix (U : Link d s N → SU2) : coarseV (gaugeFix U) = coarseV U :=
  funext fun qμ => coarseLink_axGauge U qμ.1 qμ.2

/-- The law of the coarse field is the same before and after gauge fixing. -/
theorem map_coarseV_wilsonGibbs (β : ℝ) :
    Measure.map coarseV (wilsonGibbs (d := d) (s := s) (N := N) β) =
      Measure.map coarseV (fixedGibbs (d := d) (s := s) (N := N) β) := by
  rw [← map_gaugeFix_wilsonGibbs (d := d) (s := s) (N := N) β, Measure.map_map measurable_coarseV measurable_gaugeFix]
  congr 1
  funext U
  exact (coarseV_gaugeFix U).symm

/-! ## 5. Axis links: in axial gauge the coarse field IS a set of fine link coordinates -/

theorem last_lt : s - 1 < s := by have := NeZero.pos s; omega

/-- The designated fine link carrying `V(q,μ)` in block-axial gauge: the crossing link on the
axis of block `q` in direction `μ` (Stage 4, `cross_axis_eq_coarse`). -/
def axLink (qμ : Block d N × Fin d) : Link d s N :=
  (siteEquiv s N d (qμ.1, lineCell qμ.2 ⟨s - 1, last_lt⟩), qμ.2)

theorem axLink_injective : Function.Injective (axLink (d := d) (s := s) (N := N)) := by
  rintro ⟨q, μ⟩ ⟨q', μ'⟩ h
  simp only [axLink, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  have := (siteEquiv s N d).injective h1
  simp only [Prod.mk.injEq] at this
  rw [this.1]

theorem axLink_not_tree (qμ : Block d N × Fin d) : ¬ IsTree (axLink (s := s) qμ) := by
  rintro ⟨-, h⟩
  simp only [axLink, cellOf_siteEquiv, lineCell, Function.update_self] at h
  have := NeZero.pos s
  omega

/-- Axis links. -/
def IsAx (ℓ : Link d s N) : Prop := ∃ qμ, axLink qμ = ℓ

noncomputable instance : DecidablePred (IsAx (d := d) (s := s) (N := N)) := Classical.decPred _

theorem not_isAx_of_tree {ℓ : Link d s N} (h : IsTree ℓ) : ¬ IsAx ℓ := by
  rintro ⟨qμ, rfl⟩; exact axLink_not_tree qμ h

/-- Overwrite the axis links of `W` by the coarse-field values `v`. -/
noncomputable def setAx (v : Block d N × Fin d → SU2) (W : Link d s N → SU2) : Link d s N → SU2 :=
  Function.extend axLink v W

theorem setAx_axLink (v : Block d N × Fin d → SU2) (W : Link d s N → SU2)
    (qμ : Block d N × Fin d) : setAx v W (axLink qμ) = v qμ :=
  axLink_injective.extend_apply v W qμ

theorem setAx_of_not (v : Block d N × Fin d → SU2) (W : Link d s N → SU2) {ℓ : Link d s N}
    (h : ¬ IsAx ℓ) : setAx v W ℓ = W ℓ :=
  Function.extend_apply' v W ℓ h

theorem setAx_of_tree (v : Block d N × Fin d → SU2) (W : Link d s N → SU2) {ℓ : Link d s N}
    (h : IsTree ℓ) : setAx v W ℓ = W ℓ :=
  setAx_of_not v W (not_isAx_of_tree h)

theorem measurable_setAx :
    Measurable fun p : (Block d N × Fin d → SU2) × (Link d s N → SU2) => setAx p.1 p.2 := by
  refine measurable_pi_lambda _ fun ℓ => ?_
  by_cases h : IsAx ℓ
  · obtain ⟨qμ, rfl⟩ := h
    simp only [setAx_axLink]
    exact (measurable_pi_apply qμ).comp measurable_fst
  · simp only [setAx_of_not _ _ h]
    exact (measurable_pi_apply ℓ).comp measurable_snd

theorem measurable_setAx_const (v : Block d N × Fin d → SU2) :
    Measurable (setAx (s := s) v) :=
  measurable_setAx.comp (measurable_const.prodMk measurable_id)

theorem holLine_axis_of_tree (W : Link d s N → SU2) (hW : ∀ ℓ, IsTree ℓ → W ℓ = 1)
    (q : Block d N) (μ : Fin d) :
    ∀ t, t + 1 ≤ s → holLine W (corner q) μ t = SU2.one := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    simp only [holLine]
    rw [ih (by omega), ← siteEquiv_lineCell q μ t (by omega)]
    rw [hW _ ((isTree_siteEquiv _ _ _).mpr ⟨fun j hj => by
      simp [lineCell, Function.update_of_ne (ne_of_lt hj)], by simp [lineCell]; omega⟩)]
    exact SU2.one_mul _

/-- **On configurations with all tree links `1`, the coarse field is the vector of axis-link
values.** -/
theorem coarseV_of_tree (W : Link d s N → SU2) (hW : ∀ ℓ, IsTree ℓ → W ℓ = 1) :
    coarseV W = fun qμ => W (axLink qμ) := by
  funext ⟨q, μ⟩
  have hs := NeZero.pos s
  show holLine W (corner q) μ s = W (axLink (q, μ))
  rw [congrArg (holLine W (corner q) μ) (show s = (s - 1) + 1 by omega)]
  simp only [holLine]
  rw [holLine_axis_of_tree W hW q μ (s - 1) (by omega), SU2.one_mul]
  simp only [axLink]
  rw [siteEquiv_lineCell]

theorem setAx_comb_tree (v : Block d N × Fin d → SU2) (c : NT d s N → SU2) :
    ∀ ℓ, IsTree ℓ → setAx v (comb c) ℓ = 1 := fun _ h => by
  rw [setAx_of_tree _ _ h, comb_tree _ h]

theorem coarseV_setAx_comb (v : Block d N × Fin d → SU2) (c : NT d s N → SU2) :
    coarseV (setAx v (comb c)) = v := by
  rw [coarseV_of_tree _ (setAx_comb_tree v c)]
  funext qμ; exact setAx_axLink _ _ _

/-! ## 6. THE COARSE-CONDITIONED WILSON MARGINAL -/

theorem lintegral_boltz_comp_ne (P : Measure (Link d s N → SU2)) [IsProbabilityMeasure P] (β : ℝ)
    (φ : (Link d s N → SU2) → Link d s N → SU2) :
    ∫⁻ U, boltz β (φ U) ∂P ≠ 0 ∧ ∫⁻ U, boltz β (φ U) ∂P ≠ ⊤ := by
  constructor
  · refine (lt_of_lt_of_le ?_ (lintegral_mono fun U => (boltz_bounds β (φ U)).1)).ne'
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  · refine (lt_of_le_of_lt (lintegral_mono fun U => (boltz_bounds β (φ U)).2) ?_).ne
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top

/-- Normaliser of the conditional law: `Z(v) = ∫ exp(−β S(tree = 1, axis = v, rest)) dHaar(rest)`. -/
noncomputable def condZ (β : ℝ) (v : Block d N × Fin d → SU2) : ℝ≥0∞ :=
  ∫⁻ W, boltz β (setAx v W) ∂(fixedHaar (d := d) (s := s) (N := N))

theorem condZ_ne (β : ℝ) (v : Block d N × Fin d → SU2) :
    condZ (d := d) (s := s) (N := N) β v ≠ 0 ∧ condZ (d := d) (s := s) (N := N) β v ≠ ⊤ :=
  lintegral_boltz_comp_ne _ β _

/-- **The coarse-conditioned Wilson marginal** `κ_β(v)`: the normalised restricted Boltzmann
weight.  Tree links are `1`, the axis links carry the prescribed coarse field `v`, and the
remaining links are distributed as `Z(v)⁻¹ exp(−β ∑_p (1 − ½tr U_p)) ∏ dHaar`.  (The base
`fixedHaar` also samples the axis coordinates, which `setAx v` overwrites; they integrate out.) -/
noncomputable def condLaw5 (β : ℝ) (v : Block d N × Fin d → SU2) : Measure (Link d s N → SU2) :=
  (condZ (d := d) (s := s) (N := N) β v)⁻¹ • Measure.map (setAx v)
    ((fixedHaar (d := d) (s := s) (N := N)).withDensity fun W => boltz β (setAx v W))

/-- **Exact formula for the conditional law.** -/
theorem lintegral_condLaw5 (β : ℝ) (v : Block d N × Fin d → SU2)
    (F : (Link d s N → SU2) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ W, F W ∂condLaw5 β v =
      (condZ (d := d) (s := s) (N := N) β v)⁻¹ *
        ∫⁻ c, boltz β (setAx v (comb c)) * F (setAx v (comb c)) ∂prodHaar (NT d s N) := by
  have h1 : Measurable fun W : Link d s N → SU2 => boltz β (setAx v W) :=
    (measurable_boltz β).comp (measurable_setAx_const v)
  have h2 : Measurable fun W : Link d s N → SU2 => F (setAx v W) :=
    hF.comp (measurable_setAx_const v)
  rw [condLaw5, lintegral_smul_measure, lintegral_map hF (measurable_setAx_const v),
    lintegral_withDensity_eq_lintegral_mul _ h1 h2]
  rw [lintegral_fixedHaar _ (h1.mul h2)]
  rfl

theorem condZ_eq (β : ℝ) (v : Block d N × Fin d → SU2) :
    condZ (d := d) (s := s) (N := N) β v =
      ∫⁻ c, boltz β (setAx v (comb c)) ∂prodHaar (NT d s N) :=
  lintegral_fixedHaar _ ((measurable_boltz β).comp (measurable_setAx_const v))

instance (β : ℝ) (v : Block d N × Fin d → SU2) :
    IsProbabilityMeasure (condLaw5 (d := d) (s := s) (N := N) β v) := by
  constructor
  have h := lintegral_condLaw5 (d := d) (s := s) (N := N) β v (fun _ => 1) measurable_const
  simp only [lintegral_const, one_mul, mul_one] at h
  rw [h, ← condZ_eq]
  exact ENNReal.inv_mul_cancel (condZ_ne β v).1 (condZ_ne β v).2

/-- The conditional law lives on the fibre: `V(W) = v` for `κ_β(v)`-a.e. `W`. -/
theorem condLaw5_coarseV (β : ℝ) (v : Block d N × Fin d → SU2) :
    condLaw5 β v {W : Link d s N → SU2 | coarseV W ≠ v} = 0 := by
  have hS : MeasurableSet {W : Link d s N → SU2 | coarseV W ≠ v} :=
    (measurable_coarseV (measurableSet_singleton v)).compl
  rw [← lintegral_indicator_one hS, lintegral_condLaw5 β v _ (measurable_one.indicator hS)]
  have : ∀ c : NT d s N → SU2, boltz β (setAx v (comb c)) *
      Set.indicator {W : Link d s N → SU2 | coarseV W ≠ v} 1 (setAx v (comb c)) = 0 := by
    intro c
    rw [Set.indicator_of_notMem (by simp [coarseV_setAx_comb]), mul_zero]
  simp_rw [this, lintegral_zero, mul_zero]

/-- The conditional law is in block-axial gauge: tree links are `1` everywhere on its support. -/
theorem condLaw5_tree (β : ℝ) (v : Block d N × Fin d → SU2) (ℓ : Link d s N) (h : IsTree ℓ) :
    condLaw5 β v {W : Link d s N → SU2 | W ℓ ≠ 1} = 0 := by
  have hS : MeasurableSet {W : Link d s N → SU2 | W ℓ ≠ 1} :=
    ((measurable_pi_apply ℓ) (measurableSet_singleton 1)).compl
  rw [← lintegral_indicator_one hS, lintegral_condLaw5 β v _ (measurable_one.indicator hS)]
  have : ∀ c : NT d s N → SU2, boltz β (setAx v (comb c)) *
      Set.indicator {W : Link d s N → SU2 | W ℓ ≠ 1} 1 (setAx v (comb c)) = 0 := by
    intro c
    rw [Set.indicator_of_notMem (by simp [setAx_comb_tree v c ℓ h]), mul_zero]
  simp_rw [this, lintegral_zero, mul_zero]

/-! ## 7. The disintegration: product-measure resampling of the axis coordinates -/

/-- Splitting the non-tree coordinates into axis coordinates and the rest. -/
noncomputable def eAx : (NT d s N → SU2) ≃ᵐ
    (({c : NT d s N // IsAx c.1} → SU2) × ({c : NT d s N // ¬ IsAx c.1} → SU2)) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : NT d s N => SU2) (fun c => IsAx c.1)

theorem eAx_symm_apply (a : {c : NT d s N // IsAx c.1} → SU2)
    (r : {c : NT d s N // ¬ IsAx c.1} → SU2) (c : NT d s N) :
    eAx.symm (a, r) c = if h : IsAx c.1 then a ⟨c, h⟩ else r ⟨c, h⟩ := by
  by_cases h : IsAx c.1 <;> simp [eAx, h]

theorem measurePreserving_eAx :
    MeasurePreserving (eAx (d := d) (s := s) (N := N)) (prodHaar (NT d s N))
      ((prodHaar {c : NT d s N // IsAx c.1}).prod (prodHaar {c : NT d s N // ¬ IsAx c.1})) := by
  unfold prodHaar eAx
  exact measurePreserving_piEquivPiSubtypeProd (fun _ : NT d s N => su2Haar) (fun c => IsAx c.1)

/-- Coarse field read off the axis coordinates. -/
def axT (a : {c : NT d s N // IsAx c.1} → SU2) : Block d N × Fin d → SU2 :=
  fun qμ => a ⟨⟨axLink qμ, axLink_not_tree qμ⟩, ⟨qμ, rfl⟩⟩

theorem coarseV_comb_eAx (a : {c : NT d s N // IsAx c.1} → SU2)
    (r : {c : NT d s N // ¬ IsAx c.1} → SU2) :
    coarseV (comb (eAx.symm (a, r))) = axT a := by
  rw [coarseV_of_tree _ (fun ℓ h => comb_tree _ h)]
  funext qμ
  rw [comb_nt _ (axLink_not_tree qμ), eAx_symm_apply, dif_pos ⟨qμ, rfl⟩]
  rfl

theorem setAx_comb_eAx (a a' : {c : NT d s N // IsAx c.1} → SU2)
    (r' : {c : NT d s N // ¬ IsAx c.1} → SU2) :
    setAx (axT a) (comb (eAx.symm (a', r'))) = comb (eAx.symm (a, r')) := by
  funext ℓ
  by_cases ht : IsTree ℓ
  · rw [setAx_of_tree _ _ ht, comb_tree _ ht, comb_tree _ ht]
  · by_cases hx : IsAx ℓ
    · obtain ⟨qμ, rfl⟩ := hx
      rw [setAx_axLink, comb_nt _ ht, eAx_symm_apply, dif_pos ⟨qμ, rfl⟩]
      rfl
    · rw [setAx_of_not _ _ hx, comb_nt _ ht, comb_nt _ ht, eAx_symm_apply, eAx_symm_apply,
        dif_neg hx, dif_neg hx]

/-- Parametric integral `v ↦ ∫ G(v, setAx v (comb c)) dHaar(c)`. -/
noncomputable def resampleInt (G : (Block d N × Fin d → SU2) × (Link d s N → SU2) → ℝ≥0∞)
    (v : Block d N × Fin d → SU2) : ℝ≥0∞ :=
  ∫⁻ c, G (v, setAx v (comb c)) ∂prodHaar (NT d s N)

theorem measurable_resampleInt (G : (Block d N × Fin d → SU2) × (Link d s N → SU2) → ℝ≥0∞)
    (hG : Measurable G) : Measurable (resampleInt G) := by
  have hm : Measurable fun p : (Block d N × Fin d → SU2) × (NT d s N → SU2) =>
      G (p.1, setAx p.1 (comb p.2)) :=
    hG.comp (measurable_fst.prodMk (measurable_setAx.comp
      (measurable_fst.prodMk (measurable_comb.comp measurable_snd))))
  exact hm.lintegral_prod_right'

/-- **Resampling identity.** Under the axial-gauge-fixed Haar measure, the axis coordinates are
independent Haar variables independent of the rest; so integrating `G(V(W), W)` equals first
reading `v = V(W)` and then re-drawing every non-axis coordinate. -/
theorem lintegral_resample (G : (Block d N × Fin d → SU2) × (Link d s N → SU2) → ℝ≥0∞)
    (hG : Measurable G) :
    ∫⁻ c, G (coarseV (comb c), comb c) ∂prodHaar (NT d s N) =
      ∫⁻ c, resampleInt G (coarseV (comb c)) ∂prodHaar (NT d s N) := by
  have hmp := (measurePreserving_eAx (d := d) (s := s) (N := N)).symm
  have hemb := (eAx (d := d) (s := s) (N := N)).symm.measurableEmbedding
  rw [← hmp.lintegral_comp_emb hemb, ← hmp.lintegral_comp_emb hemb]
  have hL : Measurable fun z : ({c : NT d s N // IsAx c.1} → SU2) ×
      ({c : NT d s N // ¬ IsAx c.1} → SU2) =>
      G (coarseV (comb (eAx.symm z)), comb (eAx.symm z)) :=
    hG.comp ((measurable_coarseV.comp (measurable_comb.comp eAx.symm.measurable)).prodMk
      (measurable_comb.comp eAx.symm.measurable))
  have hR : Measurable fun z : ({c : NT d s N // IsAx c.1} → SU2) ×
      ({c : NT d s N // ¬ IsAx c.1} → SU2) =>
      resampleInt G (coarseV (comb (eAx.symm z))) :=
    (measurable_resampleInt G hG).comp
      (measurable_coarseV.comp (measurable_comb.comp eAx.symm.measurable))
  rw [lintegral_prod _ hL.aemeasurable, lintegral_prod _ hR.aemeasurable]
  refine lintegral_congr fun a => ?_
  simp only [coarseV_comb_eAx]
  rw [lintegral_const, measure_univ, mul_one, resampleInt, ← hmp.lintegral_comp_emb hemb]
  have hI : Measurable fun z : ({c : NT d s N // IsAx c.1} → SU2) ×
      ({c : NT d s N // ¬ IsAx c.1} → SU2) =>
      G (axT a, setAx (axT a) (comb (eAx.symm z))) :=
    hG.comp (measurable_const.prodMk (measurable_setAx_const _ |>.comp
      (measurable_comb.comp eAx.symm.measurable)))
  rw [lintegral_prod _ hI.aemeasurable]
  simp only [setAx_comb_eAx]
  rw [lintegral_const, measure_univ, mul_one]

theorem measurable_condZ (β : ℝ) :
    Measurable (condZ (d := d) (s := s) (N := N) β) := by
  have : (condZ (d := d) (s := s) (N := N) β) = resampleInt (s := s) fun p => boltz β p.2 := by
    funext v; rw [condZ_eq]; rfl
  rw [this]
  exact measurable_resampleInt _ ((measurable_boltz β).comp measurable_snd)

/-- The conditional expectation `v ↦ ∫ f(v, ·) dκ_β(v)` in closed form. -/
theorem lintegral_condLaw5_eq_resample (β : ℝ)
    (f : (Block d N × Fin d → SU2) × (Link d s N → SU2) → ℝ≥0∞) (hf : Measurable f)
    (v : Block d N × Fin d → SU2) :
    ∫⁻ W, f (v, W) ∂condLaw5 β v =
      (condZ (d := d) (s := s) (N := N) β v)⁻¹ * resampleInt (fun p => boltz β p.2 * f p) v :=
  lintegral_condLaw5 β v _ (hf.comp (measurable_const.prodMk measurable_id))

theorem measurable_condExp (β : ℝ)
    (f : (Block d N × Fin d → SU2) × (Link d s N → SU2) → ℝ≥0∞) (hf : Measurable f) :
    Measurable fun v : Block d N × Fin d → SU2 => ∫⁻ W, f (v, W) ∂condLaw5 β v := by
  simp_rw [lintegral_condLaw5_eq_resample β f hf]
  exact (measurable_condZ β).inv.mul
    (measurable_resampleInt _ (((measurable_boltz β).comp measurable_snd).mul hf))

/-- **HEADLINE (exact disintegration of the axial-gauge-fixed Wilson measure along the coarse
field).** For every measurable `f ≥ 0`,
`E[f(V(W), W)] = E[ ∫ f(V(W), W') dκ_β(V(W))(W') ]`: `κ_β` is a regular conditional law of
`W` given the coarse field `V(W)` under `fixedGibbs β`. -/
theorem fixedGibbs_disintegration (β : ℝ)
    (f : (Block d N × Fin d → SU2) × (Link d s N → SU2) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ W, f (coarseV W, W) ∂fixedGibbs β =
      ∫⁻ W, (∫⁻ W', f (coarseV W, W') ∂condLaw5 (s := s) β (coarseV W)) ∂fixedGibbs (d := d) (s := s) (N := N) β := by
  have hfc : Measurable fun W : Link d s N → SU2 => f (coarseV W, W) :=
    hf.comp (measurable_coarseV.prodMk measurable_id)
  have hgc : Measurable fun W : Link d s N → SU2 =>
      ∫⁻ W', f (coarseV W, W') ∂condLaw5 (s := s) β (coarseV W) :=
    (measurable_condExp β f hf).comp measurable_coarseV
  rw [fixedGibbs, lintegral_gibbsOn _ _ _ hfc, lintegral_gibbsOn _ _ _ hgc]
  congr 1
  rw [lintegral_fixedHaar (fun W => boltz β W * f (coarseV W, W)) ((measurable_boltz β).mul hfc),
    lintegral_fixedHaar (fun W => boltz β W *
      ∫⁻ W', f (coarseV W, W') ∂condLaw5 (s := s) β (coarseV W)) ((measurable_boltz β).mul hgc)]
  simp_rw [lintegral_condLaw5_eq_resample β f hf]
  -- left side
  have hL := lintegral_resample (fun p => boltz β p.2 * f p)
    (((measurable_boltz β).comp measurable_snd).mul hf)
  -- right side
  set Φ : (Block d N × Fin d → SU2) → ℝ≥0∞ := fun v =>
    (condZ (d := d) (s := s) (N := N) β v)⁻¹ * resampleInt (fun p => boltz β p.2 * f p) v with hΦ
  have hΦm : Measurable Φ := (measurable_condZ (s := s) β).inv.mul
    (measurable_resampleInt _ (((measurable_boltz β).comp measurable_snd).mul hf))
  have hR := lintegral_resample
    (fun p : (Block d N × Fin d → SU2) × (Link d s N → SU2) => boltz β p.2 * Φ p.1)
    (((measurable_boltz β).comp measurable_snd).mul (hΦm.comp measurable_fst))
  simp only at hL hR
  rw [hL, hR]
  refine lintegral_congr fun c => ?_
  set v := coarseV (comb c)
  have e : resampleInt (s := s) (fun p => boltz β p.2 * Φ p.1) v =
      condZ (d := d) (s := s) (N := N) β v * Φ v := by
    rw [resampleInt]
    simp only
    rw [lintegral_mul_const (f := fun c : NT d s N → SU2 => boltz β (setAx v (comb c))) _
      ((measurable_boltz β).comp ((measurable_setAx_const v).comp measurable_comb)), ← condZ_eq]
  rw [e, hΦ]
  simp only
  rw [← mul_assoc, ENNReal.mul_inv_cancel (condZ_ne (s := s) β v).1 (condZ_ne (s := s) β v).2,
    one_mul]

/-- **HEADLINE (the coarse-conditioned Wilson marginal).**  Under the actual Wilson Gibbs
measure, `κ_β(V(U))` is the conditional law of the axial-gauge-fixed configuration
`U^{axGauge U}` given the coarse field `V(U)`: for every measurable `f ≥ 0`,
`E_β[f(V(U), U^{axGauge U})] = E_β[∫ f(V(U), W') dκ_β(V(U))(W')]`. -/
theorem wilsonGibbs_coarse_conditional (β : ℝ)
    (f : (Block d N × Fin d → SU2) × (Link d s N → SU2) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ U, f (coarseV U, gaugeFix U) ∂wilsonGibbs β =
      ∫⁻ U, (∫⁻ W', f (coarseV U, W') ∂condLaw5 (s := s) β (coarseV U)) ∂wilsonGibbs (d := d) (s := s) (N := N) β := by
  have hfc : Measurable fun W : Link d s N → SU2 => f (coarseV W, W) :=
    hf.comp (measurable_coarseV.prodMk measurable_id)
  have hgc : Measurable fun W : Link d s N → SU2 =>
      ∫⁻ W', f (coarseV W, W') ∂condLaw5 (s := s) β (coarseV W) :=
    (measurable_condExp β f hf).comp measurable_coarseV
  have e1 : ∫⁻ U, f (coarseV U, gaugeFix U) ∂wilsonGibbs (d := d) (s := s) (N := N) β =
      ∫⁻ U, (fun W => f (coarseV W, W)) (gaugeFix U) ∂wilsonGibbs β :=
    lintegral_congr fun U => by
      show f (coarseV U, gaugeFix U) = f (coarseV (gaugeFix U), gaugeFix U)
      rw [coarseV_gaugeFix]
  have e2 : ∫⁻ U, (∫⁻ W', f (coarseV U, W') ∂condLaw5 (s := s) β (coarseV U))
        ∂wilsonGibbs (d := d) (s := s) (N := N) β =
      ∫⁻ U, (fun W => ∫⁻ W', f (coarseV W, W') ∂condLaw5 (s := s) β (coarseV W)) (gaugeFix U)
        ∂wilsonGibbs β :=
    lintegral_congr fun U => by
      show _ = ∫⁻ W', f (coarseV (gaugeFix U), W') ∂condLaw5 (s := s) β (coarseV (gaugeFix U))
      rw [coarseV_gaugeFix]
  rw [e1, e2, lintegral_gaugeFix_wilsonGibbs β _ hfc, lintegral_gaugeFix_wilsonGibbs β _ hgc]
  exact fixedGibbs_disintegration β f hf

/-- **Conditional expectation of gauge-invariant observables given the coarse field.** For every
measurable gauge-invariant `F ≥ 0` and measurable `h ≥ 0` of the coarse field,
`E_β[h(V) F] = E_β[h(V) · ∫ F dκ_β(V)]`, i.e. `E_β[F | V] = ∫ F dκ_β(V)`. -/
theorem wilsonGibbs_condExp_gaugeInv (β : ℝ) (h : (Block d N × Fin d → SU2) → ℝ≥0∞)
    (hh : Measurable h) (F : (Link d s N → SU2) → ℝ≥0∞) (hF : Measurable F)
    (hinv : ∀ (g : Site d s N → SU2) U, F (gaugeT g U) = F U) :
    ∫⁻ U, h (coarseV U) * F U ∂wilsonGibbs β =
      ∫⁻ U, h (coarseV U) * (∫⁻ W', F W' ∂condLaw5 (s := s) β (coarseV U)) ∂wilsonGibbs (d := d) (s := s) (N := N) β := by
  have := wilsonGibbs_coarse_conditional β (fun p => h p.1 * F p.2)
    ((hh.comp measurable_fst).mul (hF.comp measurable_snd))
  simp only [gaugeFix, hinv] at this
  rw [this]
  refine lintegral_congr fun U => ?_
  exact lintegral_const_mul _ hF

/-! ## 8. Pinning Stage 3's bridge: fluctuation coordinates, an obstruction, a restated bridge -/

/-- Inverse of the gnomonic chart `chartQ` on the OPEN UPPER HEMISPHERE `a0 > 0`:
`q ↦ (a1, a2, a3)/a0`.  Off it, it is NOT an inverse: it identifies `q` and `−q`
(`chartInv_negQ`) and sends `a0 = 0` to `0`.  So `fluctCoord` is faithful only on configurations
with every `W_ℓ U_ℓ⁻¹` in the upper hemisphere; the complement (`lowerHemi`) must be treated as
large field (the `hemi` field of `CoarseConditionedBridge`). -/
noncomputable def chartInv (q : SU2) : Fin 3 → ℝ := ![q.a1 / q.a0, q.a2 / q.a0, q.a3 / q.a0]

theorem chartInv_chartQ (v : Fin 3 → ℝ) : chartInv (chartQ v) = v := by
  have hpos : 0 < Real.sqrt (1 + ∑ α, v α ^ 2) := Real.sqrt_pos.mpr (by positivity)
  funext α
  fin_cases α <;> simp [chartInv, chartQ] <;> exact div_mul_cancel₀ _ hpos.ne'

theorem measurable_chartInv : Measurable chartInv := by
  refine measurable_pi_lambda _ fun α => ?_
  fin_cases α
  · exact SU2.measurable_a1.div SU2.measurable_a0
  · exact SU2.measurable_a2.div SU2.measurable_a0
  · exact SU2.measurable_a3.div SU2.measurable_a0

/-- **Stage 3's block-unit fluctuation coordinates of a configuration `W` around the background
`U`**: `Ã(ℓ,α) = (√β/s) · chartInv(W_ℓ U_ℓ⁻¹)_α`, the inverse of Stage 3's
`W = Ufine U (1/√β) (s Ã)` (`fluctCoord_Ufine`). -/
noncomputable def fluctCoord (U : Link d s N → SU2) (β : ℝ) (W : Link d s N → SU2) :
    EuclideanSpace ℝ (AdjForm d s N) :=
  WithLp.toLp 2 fun p => Real.sqrt β / s * chartInv (SU2.mul (W p.1) (SU2.inv (U p.1))) p.2

omit [NeZero N] in
theorem fluctCoord_Ufine (U : Link d s N → SU2) {β : ℝ} (hβ : 0 < β) (At : AdjForm d s N → ℝ) :
    fluctCoord U β (Ufine U (1 / Real.sqrt β) fun p => (s : ℝ) * At p) = WithLp.toLp 2 At := by
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  unfold fluctCoord
  congr 1
  funext p
  simp only [Ufine]
  rw [SU2.mul_assoc, SU2.mul_inv_cancel, SU2.mul_one, chartInv_chartQ]
  field_simp

theorem measurable_fluctCoord (U : Link d s N → SU2) (β : ℝ) :
    Measurable (fluctCoord U β) := by
  have h : Measurable fun W : Link d s N → SU2 => fun p : AdjForm d s N =>
      Real.sqrt β / s * chartInv (SU2.mul (W p.1) (SU2.inv (U p.1))) p.2 := by
    refine measurable_pi_lambda _ fun p => measurable_const.mul ?_
    have hm0 : Measurable ((fun q : SU2 × SU2 => SU2.mul q.1 q.2) ∘
        fun W : Link d s N → SU2 => (W p.1, SU2.inv (U p.1))) :=
      SU2.measurable_mul.comp ((measurable_pi_apply p.1).prodMk measurable_const)
    have hm : Measurable fun W : Link d s N → SU2 => SU2.mul (W p.1) (SU2.inv (U p.1)) := hm0
    exact (measurable_pi_apply p.2).comp (measurable_chartInv.comp hm)
  exact (PiLp.continuous_toLp 2 _).measurable.comp h

/-- The pushforward of the exact coarse-conditioned Wilson marginal `κ_β(V(U))` through Stage 3's
fluctuation coordinates at background `U`.  It is a faithful image of `κ_β` only on the
upper-hemisphere event `(lowerHemi U)ᶜ`: `fluctCoord` forgets per-link signs (`fluctCoord_flip`)
and sends the antipode of the background to `0` (`fluctCoord_antipode`). -/
noncomputable def stage5FluctLaw (U : Link d s N → SU2) (β : ℝ) :
    Measure (EuclideanSpace ℝ (AdjForm d s N)) :=
  Measure.map (fluctCoord U β) (condLaw5 β (coarseV U))

instance (U : Link d s N → SU2) (β : ℝ) : IsProbabilityMeasure (stage5FluctLaw U β) :=
  Measure.isProbabilityMeasure_map (measurable_fluctCoord U β).aemeasurable

/-! ### 8a. The gnomonic chart folds the lower hemisphere (review witnesses, disclosed) -/

/-- `−q`. -/
def negQ (q : SU2) : SU2 := ⟨-q.a0, -q.a1, -q.a2, -q.a3, by have := q.norm_sq; nlinarith [this]⟩

theorem chartInv_negQ (q : SU2) : chartInv (negQ q) = chartInv q := by
  funext α; fin_cases α <;> simp [chartInv, negQ, neg_div_neg_eq]

theorem mul_negQ (q r : SU2) : SU2.mul (negQ q) r = negQ (SU2.mul q r) := by
  cases q; cases r; simp only [SU2.mul, negQ, SU2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

omit [NeZero s] [NeZero N] in
/-- Flipping any link `W ℓ ↦ −W ℓ` leaves `fluctCoord` unchanged. -/
theorem fluctCoord_flip (U W : Link d s N → SU2) (β : ℝ) (ℓ : Link d s N) :
    fluctCoord U β (Function.update W ℓ (negQ (W ℓ))) = fluctCoord U β W := by
  unfold fluctCoord; congr 1; funext p
  by_cases h : p.1 = ℓ
  · subst h; simp [mul_negQ, chartInv_negQ]
  · simp [Function.update_of_ne h]

omit [NeZero s] [NeZero N] in
/-- The antipode of the background (a maximal large field) has coordinates `0`, inside every box. -/
theorem fluctCoord_antipode (U : Link d s N → SU2) (β : ℝ) :
    fluctCoord U β (fun ℓ => negQ (U ℓ)) = 0 := by
  unfold fluctCoord
  have : ∀ ℓ, SU2.mul (negQ (U ℓ)) (SU2.inv (U ℓ)) = negQ SU2.one := fun ℓ => by
    rw [mul_negQ, SU2.mul_inv_cancel]
  ext p; simp only [this, PiLp.zero_apply]
  have h0 : chartInv (negQ SU2.one) = 0 := by
    funext α; fin_cases α <;> simp [chartInv, negQ, SU2.one]
  rw [h0]; simp

/-- **Lower-hemisphere (chart-failure) event**: some link has `W_ℓ U_ℓ⁻¹` with `a0 ≤ 0`.  It is part
of the large field; on its complement `fluctCoord` is injective (`chartInv` inverts `chartQ`). -/
def lowerHemi (U : Link d s N → SU2) : Set (Link d s N → SU2) :=
  {W | ∃ ℓ, (SU2.mul (W ℓ) (SU2.inv (U ℓ))).a0 ≤ 0}

theorem measurableSet_lowerHemi (U : Link d s N → SU2) : MeasurableSet (lowerHemi U) := by
  have : lowerHemi U = ⋃ ℓ, {W : Link d s N → SU2 | (SU2.mul (W ℓ) (SU2.inv (U ℓ))).a0 ≤ 0} := by
    ext W; simp [lowerHemi]
  rw [this]
  refine MeasurableSet.iUnion fun ℓ => measurableSet_le ?_ measurable_const
  have hm0 : Measurable ((fun q : SU2 × SU2 => SU2.mul q.1 q.2) ∘
      fun W : Link d s N → SU2 => (W ℓ, SU2.inv (U ℓ))) :=
    SU2.measurable_mul.comp ((measurable_pi_apply ℓ).prodMk measurable_const)
  exact SU2.measurable_a0.comp hm0

/-- A non-degenerate centred Gaussian gives zero mass to every coordinate hyperplane. -/
theorem refGauss_hyperplane (U : Link d s N → SU2) {a : ℝ} (hH : (oneFormOp (adT U) a).PosDef)
    (i : AdjForm d s N) (c : ℝ) :
    refGauss U a {A | A.ofLp i = c} = 0 := by
  have hG : (refCov U a).PosDef := hH.inv
  have hmap : (refGauss U a).map (fun x : EuclideanSpace ℝ (AdjForm d s N) => x.ofLp i) =
      gaussianReal 0 (refCov U a i i).toNNReal := by
    simpa [refGauss] using
      (measurePreserving_eval_multivariateGaussian (μ := 0) hG.posSemidef (i := i)).map_eq
  have hv : (refCov U a i i).toNNReal ≠ 0 := by
    simpa [Real.toNNReal_eq_zero, not_le] using hG.diag_pos (i := i)
  have hmeas : Measurable fun x : EuclideanSpace ℝ (AdjForm d s N) => x.ofLp i := by fun_prop
  have h0 : gaussianReal 0 (refCov U a i i).toNNReal {c} = 0 :=
    gaussianReal_absolutelyContinuous 0 hv (Real.volume_singleton)
  rw [← h0, ← hmap, Measure.map_apply hmeas (measurableSet_singleton c)]
  rfl

/-! ### 8b. The restated bridge: exact law, axial reference on the free coordinates -/

/-- Free links: neither in-block tree links nor axis links.  Exactly these fluctuate under
`κ_β(v)`. -/
def IsFree (ℓ : Link d s N) : Prop := ¬ IsTree ℓ ∧ ¬ IsAx ℓ

noncomputable instance : DecidablePred (IsFree (d := d) (s := s) (N := N)) := Classical.decPred _

/-- Free fluctuation coordinates. -/
abbrev FreeIdx (d s N : ℕ) [NeZero s] [NeZero N] := {p : AdjForm d s N // IsFree p.1}

/-- Non-vacuity: for `s ≥ 2`, `d ≥ 2` free links exist (for `s = 1` or `d = 1` every link is a
tree or axis link and the conditional law is a point mass, as it must be). -/
theorem exists_free (hs : 2 ≤ s) (hd : 2 ≤ d) : ∃ ℓ : Link d s N, IsFree ℓ := by
  set j0 : Fin d := ⟨0, by omega⟩
  set ν : Fin d := ⟨1, hd⟩
  set r : Cell d s := Function.update 0 j0 ⟨1, hs⟩
  have hr0 : (r j0).val = 1 := by simp [r]
  refine ⟨(siteEquiv s N d (0, r), ν), ?_, ?_⟩
  · rw [isTree_siteEquiv]
    rintro ⟨h, -⟩
    have := h j0 (by simp [j0, ν, Fin.lt_def])
    omega
  · rintro ⟨⟨q, μ⟩, h⟩
    simp only [axLink, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have h2 := congrArg Prod.snd ((siteEquiv s N d).injective h1)
    have h3 := congrArg (fun r : Cell d s => (r j0).val) h2
    have hne : j0 ≠ ν := by simp [j0, ν, Fin.ext_iff]
    simp [lineCell, Function.update_of_ne hne, hr0] at h3

/-- Lattice curl `(dA)_p = A(x,μ) + A(x+e_μ,ν) − A(x+e_ν,μ) − A(x,ν)` (`μ < ν`), colour-diagonal. -/
noncomputable def curlMat : Matrix ((Site d s N × Fin d × Fin d) × Fin 3) (AdjForm d s N) ℝ :=
  fun P q => if P.2 = q.2 ∧ P.1.2.1 < P.1.2.2 then
    ((if q.1 = (P.1.1, P.1.2.1) then 1 else 0) +
      (if q.1 = (P.1.1 + unitVec P.1.2.1, P.1.2.2) then 1 else 0) -
      (if q.1 = (P.1.1 + unitVec P.1.2.2, P.1.2.1) then 1 else 0) -
      (if q.1 = (P.1.1, P.1.2.2) then 1 else 0)) else 0

/-- **The axial reference precision** on the free coordinates, block units:
`K = s² (dᵀd)` restricted to the free coordinates (tree and axis coordinates are pinned).  This
is the quadratic part `½ s²‖dÃ‖²` of `β(1 − ½tr U_p)` at `U ≡ 1` ([written]); it has NO
gauge-fixing term (the axial gauge is exact, FP = 1) and NO soft block term (the coarse
constraint is exact). -/
noncomputable def axialK : Matrix (FreeIdx d s N) (FreeIdx d s N) ℝ :=
  Matrix.submatrix (((s : ℝ) ^ 2) • ((curlMat (d := d) (s := s) (N := N))ᵀ * curlMat))
    Subtype.val Subtype.val

theorem axialK_posSemidef : (axialK (d := d) (s := s) (N := N)).PosSemidef := by
  unfold axialK
  refine Matrix.PosSemidef.submatrix ?_ _
  refine Matrix.PosSemidef.smul ?_ (by positivity)
  have := Matrix.posSemidef_conjTranspose_mul_self (curlMat (d := d) (s := s) (N := N))
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this

/-- Values of the pinned (non-free) coordinates under `κ_β(V(U))`. -/
noncomputable def pinnedCoord (U : Link d s N → SU2) (β : ℝ) : AdjForm d s N → ℝ :=
  (fluctCoord U β (setAx (coarseV U) fun _ => 1)).ofLp

/-- Free coordinates `y`, pinned coordinates `c0`. -/
noncomputable def embedFree (c0 : AdjForm d s N → ℝ) (y : EuclideanSpace ℝ (FreeIdx d s N)) :
    EuclideanSpace ℝ (AdjForm d s N) :=
  WithLp.toLp 2 fun p => if h : IsFree p.1 then y.ofLp ⟨p, h⟩ else c0 p

theorem measurable_embedFree (c0 : AdjForm d s N → ℝ) : Measurable (embedFree c0) := by
  have h : Measurable fun y : EuclideanSpace ℝ (FreeIdx d s N) => fun p : AdjForm d s N =>
      if h : IsFree p.1 then y.ofLp ⟨p, h⟩ else c0 p := by
    refine measurable_pi_lambda _ fun p => ?_
    by_cases h : IsFree p.1
    · simp only [h, dif_pos]; fun_prop
    · simp only [h, dif_neg, not_false_eq_true]; exact measurable_const
  exact (PiLp.continuous_toLp 2 _).measurable.comp h

/-- **The axial reference law**: free coordinates `~ N(0, K⁻¹)`, pinned coordinates at their exact
values.  Every ingredient is a definition; no free parameter. -/
noncomputable def axRef (U : Link d s N → SU2) (β : ℝ) :
    Measure (EuclideanSpace ℝ (AdjForm d s N)) :=
  Measure.map (embedFree (pinnedCoord U β)) (multivariateGaussian 0 (axialK⁻¹))

instance (U : Link d s N → SU2) (β : ℝ) : IsProbabilityMeasure (axRef U β) :=
  Measure.isProbabilityMeasure_map (measurable_embedFree _).aemeasurable

theorem setAx_comb_nonfree (v : Block d N × Fin d → SU2) (c : NT d s N → SU2) {ℓ : Link d s N}
    (h : ¬ IsFree ℓ) : setAx v (comb c) ℓ = setAx v (fun _ => 1) ℓ := by
  by_cases ht : IsTree ℓ
  · rw [setAx_of_tree _ _ ht, setAx_of_tree _ _ ht, comb_tree _ ht]
  · have hx : IsAx ℓ := by
      by_contra hx; exact h ⟨ht, hx⟩
    obtain ⟨qμ, rfl⟩ := hx
    rw [setAx_axLink, setAx_axLink]

/-- The exact law and the axial reference share their pinned coordinates (a necessary condition
for the restated bridge's density field; it is what the Stage 3 bridge violates). -/
theorem stage5FluctLaw_pinned (U : Link d s N → SU2) (β : ℝ) (p : AdjForm d s N)
    (hp : ¬ IsFree p.1) :
    stage5FluctLaw U β {A | A.ofLp p ≠ pinnedCoord U β p} = 0 := by
  have hS : MeasurableSet {A : EuclideanSpace ℝ (AdjForm d s N) | A.ofLp p ≠ pinnedCoord U β p} :=
    (measurableSet_eq_fun (by fun_prop) measurable_const).compl
  rw [stage5FluctLaw, Measure.map_apply (measurable_fluctCoord U β) hS]
  have hT : MeasurableSet ((fluctCoord U β) ⁻¹'
      {A : EuclideanSpace ℝ (AdjForm d s N) | A.ofLp p ≠ pinnedCoord U β p}) :=
    measurable_fluctCoord U β hS
  rw [← lintegral_indicator_one hT, lintegral_condLaw5 β _ _ (measurable_one.indicator hT)]
  have : ∀ c : NT d s N → SU2, boltz β (setAx (coarseV U) (comb c)) *
      Set.indicator ((fluctCoord U β) ⁻¹'
        {A : EuclideanSpace ℝ (AdjForm d s N) | A.ofLp p ≠ pinnedCoord U β p}) 1
        (setAx (coarseV U) (comb c)) = 0 := by
    intro c
    rw [Set.indicator_of_notMem, mul_zero]
    simp [pinnedCoord, fluctCoord, setAx_comb_nonfree (coarseV U) c hp]
  simp_rw [this, lintegral_zero, mul_zero]

theorem axRef_pinned (U : Link d s N → SU2) (β : ℝ) (p : AdjForm d s N) (hp : ¬ IsFree p.1) :
    axRef U β {A | A.ofLp p ≠ pinnedCoord U β p} = 0 := by
  have hS : MeasurableSet {A : EuclideanSpace ℝ (AdjForm d s N) | A.ofLp p ≠ pinnedCoord U β p} :=
    (measurableSet_eq_fun (by fun_prop) measurable_const).compl
  rw [axRef, Measure.map_apply (measurable_embedFree _) hS]
  convert measure_empty (μ := multivariateGaussian 0 (axialK (d := d) (s := s) (N := N))⁻¹)
  ext y
  simp [embedFree, hp]

/-- **OBSTRUCTION (hard vs soft conditioning).** For every `s ≥ 1`, no Stage 3
`WilsonBackgroundBridge` has `condLaw = stage5FluctLaw U β`.  The cause is the HARD coarse
constraint, not the gauge: every axis coordinate is deterministic under any law conditioned exactly
on `V` (`stage5FluctLaw_pinned`), while Stage 3's law is absolutely continuous w.r.t. a
non-degenerate Gaussian (`refGauss_hyperplane`).  So Stage 3's bridge cannot carry any
hard-conditioned law, in any gauge.  This confirms the soft-vs-hard design difference Stage 3
already disclosed (its law is not the exact conditional); it is not a defect of Feynman gauge and not
an argument for axial gauge.  (Proof adapted from an argument in an external independent review; no declaration of that name exists in this repo.) -/
theorem stage3_bridge_not_pinnable [NeZero d] (U : Link d s N → SU2) {β a p δ εL : ℝ}
    (B : WilsonBackgroundBridge U β a p δ εL) : B.condLaw ≠ stage5FluctLaw U β := by
  intro hB
  set qμ : Block d N × Fin d := (0, 0)
  set i : AdjForm d s N := (axLink qμ, 0)
  have hnf : ¬ IsFree i.1 := fun h => h.2 ⟨qμ, rfl⟩
  set S : Set (EuclideanSpace ℝ (AdjForm d s N)) := {A | A.ofLp i = pinnedCoord U β i}
  have hSm : MeasurableSet S := measurableSet_eq_fun (by fun_prop) measurable_const
  have hcond : B.condLaw S = 0 := by
    rw [B.density]
    exact withDensity_absolutelyContinuous _ _ (refGauss_hyperplane U B.H_posDef i _)
  have hc : stage5FluctLaw U β Sᶜ = 0 := by
    have := stage5FluctLaw_pinned U β i hnf
    convert this using 2
    ext A; simp [S]
  have h1 : stage5FluctLaw U β S = 1 := (prob_compl_eq_zero_iff hSm).mp hc
  rw [hB] at hcond; rw [hcond] at h1; exact zero_ne_one h1

/-- **With a background in block-axial gauge every pinned coordinate is `0`** (tree links of `U`
are `1`, axis links of `U` are `V(U)` by `coarseV_of_tree`). -/
theorem pinnedCoord_zero (U : Link d s N → SU2) (hU : ∀ ℓ, IsTree ℓ → U ℓ = 1) (β : ℝ)
    (p : AdjForm d s N) (hp : ¬ IsFree p.1) : pinnedCoord U β p = 0 := by
  have hW : setAx (coarseV U) (fun _ => 1) p.1 = U p.1 := by
    by_cases ht : IsTree p.1
    · rw [setAx_of_tree _ _ ht, hU _ ht]
    · have hx : IsAx p.1 := by by_contra hx; exact hp ⟨ht, hx⟩
      obtain ⟨qμ, hq⟩ := hx
      rw [← hq, setAx_axLink, coarseV_of_tree U hU]
  have h0 : chartInv SU2.one = 0 := by funext α; fin_cases α <;> simp [chartInv, SU2.one]
  simp [pinnedCoord, fluctCoord, hW, SU2.mul_inv_cancel, h0]

/-- The guard `tree_gauge` is always achievable without changing the coarse field: use the
gauge-fixed background `gaugeFix U` (`coarseV (gaugeFix U) = coarseV U`). -/
theorem gaugeFix_background (U : Link d s N → SU2) :
    (∀ ℓ, IsTree ℓ → gaugeFix U ℓ = 1) ∧ coarseV (gaugeFix U) = coarseV U :=
  ⟨fun _ h => gaugeFix_tree U h, coarseV_gaugeFix U⟩

/-- **THE RESTATED BRIDGE (Stage 5).**  Its law is DEFINITIONALLY the pushforward
`stage5FluctLaw U β` of the exact coarse-conditioned Wilson marginal `κ_β(V(U))` through Stage 3's
fluctuation coordinates (not a field); its reference is the pinned axial Gaussian `axRef U β`.
Fields:
- guards `β > 0`, `K` positive definite (otherwise `N(0, K⁻¹)` degenerates);
- `tree_gauge`: the background is in block-axial gauge, so every pinned coordinate is `0`
  (`pinnedCoord_zero`) and the free coordinates are centred for a non-gauge reason; always
  achievable with `gaugeFix U` (`gaugeFix_background`);
- `hemi`: the chart-failure event `lowerHemi U` (where `fluctCoord` folds `q ~ −q`, including the
  antipode of the background, `fluctCoord_antipode`) has `κ_β`-mass `≤ εL`; it is large field;
- `cmp`: the comparison estimate (`GaussianComparisonBridge`): density `w = r e^{−V}`, `|V| ≤ δ` on
  the small-field box, large-field masses `≤ εL` on both sides.
Vacuity: both measures are pinned (the generic box witness needs a free `μ`), and the pinned
coordinates agree (`stage5FluctLaw_pinned`, `axRef_pinned`).  But `r` is free and `V = log(r/w)` on
the box, so for a bounded box some finite `δ` generically exists: the bridge says something only
with an explicit target `δ(β)`, `εL(β)` → 0 as `β → ∞` at fixed `p`, which is the [conjecture].
No instance is constructed. -/
structure CoarseConditionedBridge (U : Link d s N → SU2) (β p δ εL : ℝ) where
  β_pos : 0 < β
  K_posDef : (axialK (d := d) (s := s) (N := N)).PosDef
  tree_gauge : ∀ ℓ, IsTree ℓ → U ℓ = 1
  hemi : (condLaw5 (s := s) β (coarseV U) (lowerHemi U)).toReal ≤ εL
  cmp : GaussianComparisonBridge (stage5FluctLaw U β) (axRef U β) (smallField p) δ εL

/-- **Bridge ⇒ the exact coarse-conditioned expectations are axial-Gaussian up to
`K(θ(δ,εL) + 2εL)`.** -/
theorem CoarseConditionedBridge.expect_le {U : Link d s N → SU2} {β p δ εL : ℝ}
    (B : CoarseConditionedBridge U β p δ εL) (hε : εL < 1)
    (F : EuclideanSpace ℝ (AdjForm d s N) → ℝ) (hF : Measurable F) {K : ℝ} (hK : 0 ≤ K)
    (hFK : ∀ A, |F A| ≤ K) :
    |∫ A, F A ∂stage5FluctLaw U β - ∫ A, F A ∂axRef U β| ≤ K * (bridgeTheta δ εL + 2 * εL) :=
  B.cmp.expect_le hε F hF hK hFK

/-- **Bridge ⇒ comparison for observables of the configuration itself**, including sign-sensitive
Wilson observables: if `G` agrees with `F ∘ fluctCoord` off the chart-failure event, then
`|E_κ G − E_ref F| ≤ K(θ(δ,εL) + 2εL) + 2KεL`. -/
theorem CoarseConditionedBridge.expect_le_config {U : Link d s N → SU2} {β p δ εL : ℝ}
    (B : CoarseConditionedBridge U β p δ εL) (hε : εL < 1)
    (G : (Link d s N → SU2) → ℝ) (hG : Measurable G)
    (F : EuclideanSpace ℝ (AdjForm d s N) → ℝ) (hF : Measurable F) {K : ℝ} (hK : 0 ≤ K)
    (hGK : ∀ W, |G W| ≤ K) (hFK : ∀ A, |F A| ≤ K)
    (hGF : ∀ W, W ∉ lowerHemi U → G W = F (fluctCoord U β W)) :
    |∫ W, G W ∂condLaw5 (s := s) β (coarseV U) - ∫ A, F A ∂axRef U β| ≤
      K * (bridgeTheta δ εL + 2 * εL) + 2 * K * εL := by
  set κ := condLaw5 (s := s) β (coarseV U)
  have hfc := measurable_fluctCoord U β
  have hFc : Measurable fun W => F (fluctCoord U β W) := hF.comp hfc
  have hmap : ∫ A, F A ∂stage5FluctLaw U β = ∫ W, F (fluctCoord U β W) ∂κ :=
    integral_map hfc.aemeasurable hF.aestronglyMeasurable
  have hb := B.expect_le hε F hF hK hFK
  rw [hmap] at hb
  have hGi : Integrable G κ := (integrable_const K).mono' hG.aestronglyMeasurable
    (Filter.Eventually.of_forall fun W => by simpa [Real.norm_eq_abs] using hGK W)
  have hFi : Integrable (fun W => F (fluctCoord U β W)) κ :=
    (integrable_const K).mono' hFc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun W => by simpa [Real.norm_eq_abs] using hFK _)
  have hdiff : |∫ W, G W ∂κ - ∫ W, F (fluctCoord U β W) ∂κ| ≤ 2 * K * εL := by
    rw [← integral_sub hGi hFi]
    refine (abs_integral_le_integral_abs).trans ?_
    have hle : ∀ W, |G W - F (fluctCoord U β W)| ≤ (lowerHemi U).indicator (fun _ => 2 * K) W := by
      intro W
      by_cases hW : W ∈ lowerHemi U
      · rw [Set.indicator_of_mem hW]
        refine (abs_sub _ _).trans ?_
        linarith [hGK W, hFK (fluctCoord U β W)]
      · rw [Set.indicator_of_notMem hW, hGF W hW, sub_self, abs_zero]
    refine (integral_mono (hGi.sub hFi).abs ((integrable_const (2 * K)).indicator
      (measurableSet_lowerHemi U)) hle).trans ?_
    rw [integral_indicator_const _ (measurableSet_lowerHemi U), smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left B.hemi (by linarith)
  calc |∫ W, G W ∂κ - ∫ A, F A ∂axRef U β|
      ≤ |∫ W, G W ∂κ - ∫ W, F (fluctCoord U β W) ∂κ| +
          |∫ W, F (fluctCoord U β W) ∂κ - ∫ A, F A ∂axRef U β| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- The bridge's law is the exact one: conditional expectations of gauge-invariant observables of
the Wilson measure given the coarse field are integrals against it (composition of
`wilsonGibbs_condExp_gaugeInv` with `fluctCoord`). -/
theorem stage5FluctLaw_lintegral (U : Link d s N → SU2) (β : ℝ)
    (G : EuclideanSpace ℝ (AdjForm d s N) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ A, G A ∂stage5FluctLaw U β = ∫⁻ W, G (fluctCoord U β W) ∂condLaw5 β (coarseV U) :=
  lintegral_map hG (measurable_fluctCoord U β)

end MathIR.YM.BalabanStage5CoarseConditional

#print axioms MathIR.YM.BalabanStage5CoarseConditional.axG_congr
#print axioms MathIR.YM.BalabanStage5CoarseConditional.continuous_axG
#print axioms MathIR.YM.BalabanStage5CoarseConditional.gaugeFix_tree
#print axioms MathIR.YM.BalabanStage5CoarseConditional.gaugeFix_combine
#print axioms MathIR.YM.BalabanStage5CoarseConditional.lintegral_gaugeFix_prodHaar
#print axioms MathIR.YM.BalabanStage5CoarseConditional.map_gaugeFix_prodHaar
#print axioms MathIR.YM.BalabanStage5CoarseConditional.isProbabilityMeasure_gibbsOn
#print axioms MathIR.YM.BalabanStage5CoarseConditional.lintegral_gaugeFix_wilsonGibbs
#print axioms MathIR.YM.BalabanStage5CoarseConditional.map_gaugeFix_wilsonGibbs
#print axioms MathIR.YM.BalabanStage5CoarseConditional.lintegral_wilsonGibbs_of_gaugeInv
#print axioms MathIR.YM.BalabanStage5CoarseConditional.map_coarseV_wilsonGibbs
#print axioms MathIR.YM.BalabanStage5CoarseConditional.axLink_injective
#print axioms MathIR.YM.BalabanStage5CoarseConditional.axLink_not_tree
#print axioms MathIR.YM.BalabanStage5CoarseConditional.coarseV_of_tree
#print axioms MathIR.YM.BalabanStage5CoarseConditional.coarseV_setAx_comb
#print axioms MathIR.YM.BalabanStage5CoarseConditional.lintegral_condLaw5
#print axioms MathIR.YM.BalabanStage5CoarseConditional.condLaw5_coarseV
#print axioms MathIR.YM.BalabanStage5CoarseConditional.condLaw5_tree
#print axioms MathIR.YM.BalabanStage5CoarseConditional.lintegral_resample
#print axioms MathIR.YM.BalabanStage5CoarseConditional.fixedGibbs_disintegration
#print axioms MathIR.YM.BalabanStage5CoarseConditional.wilsonGibbs_coarse_conditional
#print axioms MathIR.YM.BalabanStage5CoarseConditional.wilsonGibbs_condExp_gaugeInv
#print axioms MathIR.YM.BalabanStage5CoarseConditional.chartInv_chartQ
#print axioms MathIR.YM.BalabanStage5CoarseConditional.fluctCoord_Ufine
#print axioms MathIR.YM.BalabanStage5CoarseConditional.measurable_fluctCoord
#print axioms MathIR.YM.BalabanStage5CoarseConditional.refGauss_hyperplane
#print axioms MathIR.YM.BalabanStage5CoarseConditional.stage3_bridge_not_pinnable
#print axioms MathIR.YM.BalabanStage5CoarseConditional.exists_free
#print axioms MathIR.YM.BalabanStage5CoarseConditional.axialK_posSemidef
#print axioms MathIR.YM.BalabanStage5CoarseConditional.stage5FluctLaw_pinned
#print axioms MathIR.YM.BalabanStage5CoarseConditional.axRef_pinned
#print axioms MathIR.YM.BalabanStage5CoarseConditional.CoarseConditionedBridge.expect_le
#print axioms MathIR.YM.BalabanStage5CoarseConditional.stage5FluctLaw_lintegral
#print axioms MathIR.YM.BalabanStage5CoarseConditional.fluctCoord_flip
#print axioms MathIR.YM.BalabanStage5CoarseConditional.fluctCoord_antipode
#print axioms MathIR.YM.BalabanStage5CoarseConditional.measurableSet_lowerHemi
#print axioms MathIR.YM.BalabanStage5CoarseConditional.pinnedCoord_zero
#print axioms MathIR.YM.BalabanStage5CoarseConditional.gaugeFix_background
#print axioms MathIR.YM.BalabanStage5CoarseConditional.CoarseConditionedBridge.expect_le_config
