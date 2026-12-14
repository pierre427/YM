/-
  MathIR/YM/BalabanStage12Bootstrap.lean
  --------------------------------------
  Bałaban programme, Stage 12 (bridge round 2, 2026-12-02).  Toolchain: the `math_ir` package's
  `leanprover/lean4:v4.32.0`, Mathlib.
  Imports (not edited): `BalabanStage11CoarseGauge` (hence Stages 2–10).
  Report: `ym_bridge_round2/BALABAN_STAGE12_REPORT.md`.

  Goal: the BOOTSTRAP step for a NON-pure-gauge coarse field.  For one block `q`, a local
  one-plaquette mean bound for the coarse-conditioned law `condLaw5 β v`, restricted to a
  boundary-good event on the exterior, for ANY coarse field `v` whose axis links on the plaquettes
  touching `q` are small (up to a coarse gauge).  The bound is a closed form in `(d, s, β, κ, ε)`,
  uniform in the torus size `N`, and depends on `v` only through `v` on the touching plaquettes.

  Kernel-checked (axioms `propext, Classical.choice, Quot.sound` at most):
  A. `mergeV`, `specKV`: the one-block kernel at coarse field `v` (axis links set to `v`).
     `condLaw5_DLR_v`: DLR consistency of `specKV` with `condLaw5 β v` for EVERY `v` (Stage 8's
     `condLaw5_DLR` is the case `v ≡ 1`; `specKV_one`).  `specKV_eq_Tloc`: the far plaquettes
     cancel; `specKV_local`: the kernel depends on `(v, e)` only through the touching plaquettes.
  B. `specKV_Tloc_le` (`β > 0`, `δ > 0`, `ρ ≥ 0`): local Gibbs inequality plus a small-field ball lower bound on
     the block normaliser: `E_{specKV β v q e}[T_q] ≤ 8(δ+ρ)²·4d|q| + 4|q| log(⌈4/δ⌉+1)/β` whenever
     every non-block link of a touching plaquette is within `ρ` of `1`.
  C. `TouchLink`, `LocSmall`, `BE`, `goodSet`; `qd_touch_le`: on `BE ε q`, with `LocSmall κ q v`,
     every non-block link of a touching plaquette is within `κ + ε` of `1`.
     `specKV_pdev_le` (conditional form), `lintegral_pdev_good_le` (integrated form, restricted to B),
     `lintegral_pdev_good_gauge` (after a coarse gauge).  HEADLINE `stage12_bootstrap`.
  D. Non-vacuity: `GCol_subset_BE`, `good_prob_one_ge`, `good_prob_pureGauge_ge` (the good event
     has N-uniform probability `≥ 1 − η(β)` for pure-gauge `v`, via Stage 10/11);
     `locSmall_of_smallCoarse` and `exists_locSmall_not_pureGauge` (the hypothesis class contains
     non-pure-gauge fields with nonzero coarse curvature).

  classification: derived_lemma.  Classical.
  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - NO probability bound on the good event `BE ε q` for a non-pure-gauge `v`.  The bootstrap
    step is conditional: `E[pdev_p · 1_B] ≤ P(B) · bound`.  The missing half is a lower bound on
    `P(B)` for small-curvature `v` (report §A, R1′).
  - Single block `q` only (the region `R` of the report is one block plus its touching
    plaquettes); no region DLR for a union of blocks.
  - The smallness hypothesis is on the coarse LINKS near `q` after a coarse gauge, not on coarse
    plaquettes; the dependence on `κ` and `ε` is quadratic.
  - No RG step, no repeated blocking, no UV stability, no mass gap.  Uniqueness of
    conditional-law versions is not formalised.
  - Does NOT verify `src/mlx2/` inference runtime code (`scope: "mlx2_runtime"` is separate).
-/
import MathIR.YM.BalabanStage11CoarseGauge

set_option maxHeartbeats 1000000
set_option autoImplicit false

open scoped BigOperators ENNReal Matrix
open Finset
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.BalabanStage12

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
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar

variable {d s N : ℕ} [NeZero s] [NeZero N]

/-! ## Part A. The one-block kernel at a general coarse field, and DLR -/

theorem setAx_setAx (v w : Block d N × Fin d → SU2) (W : Link d s N → SU2) :
    setAx v (setAx w W) = setAx v W := by
  funext ℓ
  by_cases h : IsAx ℓ
  · obtain ⟨qμ, rfl⟩ := h; rw [setAx_axLink, setAx_axLink]
  · rw [setAx_of_not _ _ h, setAx_of_not _ _ h, setAx_of_not _ _ h]

theorem setAx_comb_eq_freeCfg_v (v : Block d N × Fin d → SU2) (c : NT d s N → SU2) :
    setAx v (comb c) = setAx v (freeCfg (eNT c).1) := by
  rw [← setAx_comb_eq_freeCfg, setAx_setAx]

/-- Block configuration `a` glued to exterior `e`, tree links `1`, axis links `v`. -/
noncomputable def mergeV (v : Block d N × Fin d → SU2) (q : Block d N) (a : BL d s N q → SU2)
    (e : EL d s N q → SU2) : Link d s N → SU2 :=
  setAx v (merge q a e)

theorem measurable_mergeV (v : Block d N × Fin d → SU2) (q : Block d N) :
    Measurable fun z : (BL d s N q → SU2) × (EL d s N q → SU2) => mergeV v q z.1 z.2 :=
  (measurable_setAx_const v).comp (measurable_merge q)

theorem measurable_mergeV_left (v : Block d N × Fin d → SU2) (q : Block d N) (e : EL d s N q → SU2) :
    Measurable fun a : BL d s N q → SU2 => mergeV v q a e :=
  (measurable_setAx_const v).comp (measurable_merge_left q e)

theorem measurable_boltz_mergeV (β : ℝ) (v : Block d N × Fin d → SU2) (q : Block d N)
    (e : EL d s N q → SU2) : Measurable fun a : BL d s N q → SU2 => boltz β (mergeV v q a e) :=
  (measurable_boltz β).comp (measurable_mergeV_left v q e)

theorem mergeV_one (q : Block d N) (a : BL d s N q → SU2) (e : EL d s N q → SU2) :
    mergeV (fun _ => 1) q a e = merge q a e := by
  rw [mergeV, merge, freeCfg, setAx_setAx]

/-- Block normaliser at coarse field `v` and exterior `e`. -/
noncomputable def specZV (β : ℝ) (v : Block d N × Fin d → SU2) (q : Block d N)
    (e : EL d s N q → SU2) : ℝ≥0∞ :=
  ∫⁻ a, boltz β (mergeV v q a e) ∂prodHaar (BL d s N q)

theorem specZV_ne (β : ℝ) (v : Block d N × Fin d → SU2) (q : Block d N) (e : EL d s N q → SU2) :
    specZV β v q e ≠ 0 ∧ specZV β v q e ≠ ⊤ := by
  constructor
  · refine (lt_of_lt_of_le ?_ (lintegral_mono fun a => (boltz_bounds β (mergeV v q a e)).1)).ne'
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  · refine (lt_of_le_of_lt (lintegral_mono fun a => (boltz_bounds β (mergeV v q a e)).2) ?_).ne
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top

/-- **The one-block specification kernel at coarse field `v`**:
`γ^v_q(e)(da) = Z_q(v,e)⁻¹ e^{−β S(a ∪ e ∪ v)} ∏_{ℓ ∈ q} dHaar(a_ℓ)`. -/
noncomputable def specKV (β : ℝ) (v : Block d N × Fin d → SU2) (q : Block d N)
    (e : EL d s N q → SU2) : Measure (BL d s N q → SU2) :=
  (specZV β v q e)⁻¹ • (prodHaar (BL d s N q)).withDensity fun a => boltz β (mergeV v q a e)

theorem lintegral_specKV (β : ℝ) (v : Block d N × Fin d → SU2) (q : Block d N)
    (e : EL d s N q → SU2) (F : (BL d s N q → SU2) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ a, F a ∂specKV β v q e =
      (specZV β v q e)⁻¹ * ∫⁻ a, boltz β (mergeV v q a e) * F a ∂prodHaar (BL d s N q) := by
  rw [specKV, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_boltz_mergeV β v q e) hF, smul_eq_mul]
  rfl

instance (β : ℝ) (v : Block d N × Fin d → SU2) (q : Block d N) (e : EL d s N q → SU2) :
    IsProbabilityMeasure (specKV β v q e) := by
  constructor
  have h := lintegral_specKV β v q e (fun _ => 1) measurable_const
  simp only [mul_one] at h
  rw [← lintegral_one, h]
  exact ENNReal.inv_mul_cancel (specZV_ne β v q e).1 (specZV_ne β v q e).2

/-- At `v ≡ 1` the kernel is Stage 8's `specK`. -/
theorem specKV_one (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) :
    specKV β (fun _ => 1) q e = specK β q e := by
  unfold specKV specZV specK specZE
  simp only [mergeV_one]

/-- The conditional law at coarse field `v`, written over the free links. -/
theorem lintegral_condLaw5_FL_v (β : ℝ) (v : Block d N × Fin d → SU2)
    (F : (Link d s N → SU2) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ W, F W ∂condLaw5 β v =
      (condZ (d := d) (s := s) (N := N) β v)⁻¹ *
        ∫⁻ b, boltz β (setAx v (freeCfg b)) * F (setAx v (freeCfg b))
          ∂Measure.pi (fun _ : FL d s N => su2Haar) := by
  rw [lintegral_condLaw5 β _ F hF]
  congr 1
  simp_rw [setAx_comb_eq_freeCfg_v]
  set G' : (FL d s N → SU2) → ℝ≥0∞ :=
    fun a => boltz β (setAx v (freeCfg a)) * F (setAx v (freeCfg a)) with hG'def
  have hG' : Measurable G' :=
    ((measurable_boltz β).comp ((measurable_setAx_const v).comp measurable_freeCfg)).mul
      (hF.comp ((measurable_setAx_const v).comp measurable_freeCfg))
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : NT d s N => su2Haar)
    (fun c : NT d s N => ¬ IsAx c.1)
  have h1 := hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) (fun z => G' z.1)
  rw [lintegral_prod (fun z : (FL d s N → SU2) × ({c : NT d s N // ¬ ¬ IsAx c.1} → SU2) => G' z.1)
    (hG'.comp measurable_fst).aemeasurable] at h1
  simp only [lintegral_const, measure_univ, mul_one] at h1
  exact h1

/-- `setAx` does not touch free links, so it does not change the exterior. -/
theorem extOf_setAx (q : Block d N) (v : Block d N × Fin d → SU2) (W : Link d s N → SU2) :
    extOf q (setAx v W) = extOf q W := by
  funext c
  exact setAx_of_not v W c.1.2

theorem extOf_mergeV (v : Block d N × Fin d → SU2) (q : Block d N) (a : BL d s N q → SU2)
    (e : EL d s N q → SU2) : extOf q (mergeV v q a e) = e := by
  rw [mergeV, extOf_setAx]
  funext c
  simp only [extOf, merge]
  rw [freeCfg_free _ ⟨c.1.1.2, c.1.2⟩]
  simp [eSplitB, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, c.2]

/-- **DLR consistency at an arbitrary coarse field `v`.**  The one-block kernel family
`γ^v_q(e)` is a version (determined for a.e. `e` only) of the conditional law of block `q`'s free
links given the exterior under `condLaw5 β v`:
`E_v[F] = E_v[ ∫ F(a ∪ ext W ∪ v) dγ^v_q(ext W)(a) ]`. -/
theorem condLaw5_DLR_v (β : ℝ) (v : Block d N × Fin d → SU2) (q : Block d N)
    (F : (Link d s N → SU2) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ W, F W ∂condLaw5 β v =
      ∫⁻ W, (∫⁻ a, F (mergeV v q a (extOf q W)) ∂specKV β v q (extOf q W)) ∂condLaw5 β v := by
  obtain ⟨H, hHdef⟩ : ∃ H : (EL d s N q → SU2) → ℝ≥0∞,
      H = fun e => ∫⁻ a, F (mergeV v q a e) ∂specKV β v q e := ⟨_, rfl⟩
  have hbF : Measurable fun z : (BL d s N q → SU2) × (EL d s N q → SU2) =>
      boltz β (mergeV v q z.1 z.2) * F (mergeV v q z.1 z.2) :=
    ((measurable_boltz β).comp (measurable_mergeV v q)).mul (hF.comp (measurable_mergeV v q))
  have hb : Measurable fun z : (BL d s N q → SU2) × (EL d s N q → SU2) =>
      boltz β (mergeV v q z.1 z.2) :=
    (measurable_boltz β).comp (measurable_mergeV v q)
  have hHe : ∀ e, H e = (specZV β v q e)⁻¹ *
      ∫⁻ a, boltz β (mergeV v q a e) * F (mergeV v q a e) ∂prodHaar (BL d s N q) := fun e => by
    rw [hHdef]
    exact lintegral_specKV β v q e _ (hF.comp (measurable_mergeV_left v q e))
  have hZm : Measurable fun e => specZV β v q e :=
    Measurable.lintegral_prod_left' (μ := prodHaar (BL d s N q)) hb
  have hH : Measurable H := by
    have : H = fun e => (specZV β v q e)⁻¹ *
        ∫⁻ a, boltz β (mergeV v q a e) * F (mergeV v q a e) ∂prodHaar (BL d s N q) := funext hHe
    rw [this]
    exact hZm.inv.mul (Measurable.lintegral_prod_left' (μ := prodHaar (BL d s N q)) hbF)
  have hext : ∀ b : FL d s N → SU2, extOf q (setAx v (freeCfg b)) = ((eSplitB q) b).2 := by
    intro b; rw [extOf_setAx]; funext c
    simp only [extOf, eSplitB, MeasurableEquiv.piEquivPiSubtypeProd_apply]
    exact freeCfg_free b ⟨c.1.1.2, c.1.2⟩
  have hmerge : ∀ b : FL d s N → SU2,
      mergeV v q ((eSplitB q) b).1 ((eSplitB q) b).2 = setAx v (freeCfg b) := by
    intro b
    simp only [mergeV, merge, Prod.mk.eta, MeasurableEquiv.symm_apply_apply]
  have hmp : MeasurePreserving (eSplitB q) (Measure.pi fun _ : FL d s N => su2Haar)
      ((prodHaar (BL d s N q)).prod (prodHaar (EL d s N q))) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : FL d s N => su2Haar)
      (fun c : FL d s N => blk c.1.1.1 = q)
  have hL : ∫⁻ b, boltz β (setAx v (freeCfg b)) * F (setAx v (freeCfg b))
        ∂Measure.pi (fun _ : FL d s N => su2Haar) =
      ∫⁻ e, ∫⁻ a, boltz β (mergeV v q a e) * F (mergeV v q a e) ∂prodHaar (BL d s N q)
        ∂prodHaar (EL d s N q) := by
    have h1 := hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding (eSplitB q))
      (fun z => boltz β (mergeV v q z.1 z.2) * F (mergeV v q z.1 z.2))
    simp only [hmerge] at h1
    rw [h1, lintegral_prod_symm _ hbF.aemeasurable]
  have hR : ∫⁻ b, boltz β (setAx v (freeCfg b)) * H (extOf q (setAx v (freeCfg b)))
        ∂Measure.pi (fun _ : FL d s N => su2Haar) =
      ∫⁻ e, ∫⁻ a, boltz β (mergeV v q a e) * F (mergeV v q a e) ∂prodHaar (BL d s N q)
        ∂prodHaar (EL d s N q) := by
    have hbH : Measurable fun z : (BL d s N q → SU2) × (EL d s N q → SU2) =>
        boltz β (mergeV v q z.1 z.2) * H z.2 := hb.mul (hH.comp measurable_snd)
    have h1 := hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding (eSplitB q))
      (fun z => boltz β (mergeV v q z.1 z.2) * H z.2)
    simp only [hmerge] at h1
    simp only [hext]
    rw [h1, lintegral_prod_symm _ hbH.aemeasurable]
    refine lintegral_congr fun e => ?_
    simp only []
    rw [lintegral_mul_const _ (measurable_boltz_mergeV β v q e), hHe e]
    have hZ := specZV_ne β v q e
    rw [show (∫⁻ a, boltz β (mergeV v q a e) ∂prodHaar (BL d s N q)) = specZV β v q e from rfl]
    have hc := ENNReal.mul_inv_cancel hZ.1 hZ.2
    calc _ = (specZV β v q e * (specZV β v q e)⁻¹) *
          ∫⁻ a, boltz β (mergeV v q a e) * F (mergeV v q a e) ∂prodHaar (BL d s N q) := by ring
      _ = _ := by rw [hc, one_mul]
  have hRHS : (fun W => ∫⁻ a, F (mergeV v q a (extOf q W)) ∂specKV β v q (extOf q W)) =
      fun W => H (extOf q W) := by rw [hHdef]
  rw [hRHS, lintegral_condLaw5_FL_v β v F hF,
    lintegral_condLaw5_FL_v β v (fun W => H (extOf q W)) (hH.comp (measurable_extOf q)), hL]
  congr 1
  rw [← hR]

/-! ## Part B. Link values of `mergeV`, locality, and the far factor -/

theorem mergeV_axLink (v : Block d N × Fin d → SU2) (q : Block d N) (a : BL d s N q → SU2)
    (e : EL d s N q → SU2) (qμ : Block d N × Fin d) : mergeV v q a e (axLink qμ) = v qμ :=
  setAx_axLink _ _ _

theorem mergeV_tree (v : Block d N × Fin d → SU2) (q : Block d N) (a : BL d s N q → SU2)
    (e : EL d s N q → SU2) {ℓ : Link d s N} (h : IsTree ℓ) : mergeV v q a e ℓ = 1 := by
  rw [mergeV, setAx_of_tree _ _ h, merge, freeCfg_tree _ ℓ h]

theorem mergeV_block (v : Block d N × Fin d → SU2) (q : Block d N) (a : BL d s N q → SU2)
    (e : EL d s N q → SU2) (c : BL d s N q) : mergeV v q a e c.1.1.1 = a c := by
  rw [mergeV, setAx_of_not _ _ c.1.2, merge_block]

theorem mergeV_ext (v : Block d N × Fin d → SU2) (q : Block d N) (a : BL d s N q → SU2)
    (e : EL d s N q → SU2) (c : EL d s N q) : mergeV v q a e c.1.1.1 = e c := by
  have := congrFun (extOf_mergeV v q a e) c
  simpa [extOf] using this

theorem mergeV_off (v : Block d N × Fin d → SU2) (q : Block d N) (a a' : BL d s N q → SU2)
    (e : EL d s N q → SU2) (ℓ : Link d s N) (h : ℓ ∉ Bset d s N q) :
    mergeV v q a e ℓ = mergeV v q a' e ℓ := by
  by_cases hx : IsAx ℓ
  · obtain ⟨qμ, rfl⟩ := hx; rw [mergeV_axLink, mergeV_axLink]
  · rw [mergeV, mergeV, setAx_of_not _ _ hx, setAx_of_not _ _ hx]
    exact merge_off q a a' e ℓ h

theorem Ffar_nonneg (q : Block d N) (W : Link d s N → SU2) : 0 ≤ Ffar q W :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => by
    by_cases h : Tch q x μ ν
    · rw [if_pos h]
    · rw [if_neg h]; exact (wilsonDev_term_bounds W x μ ν).1

theorem Tloc_le_wdMax (q : Block d N) (W : Link d s N → SU2) : Tloc q W ≤ wdMax d s N := by
  have := wilsonDev_split q W
  have := Ffar_nonneg q W
  have := wilsonDev_le W
  linarith

theorem Ffar_mergeV (v : Block d N × Fin d → SU2) (q : Block d N) (a a' : BL d s N q → SU2)
    (e : EL d s N q → SU2) : Ffar q (mergeV v q a e) = Ffar q (mergeV v q a' e) := by
  unfold Ffar
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ =>
    Finset.sum_congr rfl fun ν _ => ?_
  by_cases h : Tch q x μ ν
  · simp [h]
  · have hx : ∀ k, linkPos x μ ν k ∉ Bset d s N q := fun k hk => h ⟨k, hk⟩
    simp only [h, if_false, plaqT_congr (mergeV v q a e) (mergeV v q a' e) x μ ν
      (fun k => mergeV_off v q a a' e _ (hx k))]

/-- The kernel at coarse field `v` depends on `(v, e)` only through the action of the plaquettes
touching the block: the far factor cancels against the normaliser. -/
theorem specKV_eq_Tloc (β : ℝ) (v : Block d N × Fin d → SU2) (q : Block d N) (e : EL d s N q → SU2) :
    specKV β v q e =
      (∫⁻ a, ENNReal.ofReal (Real.exp (-(β * Tloc q (mergeV v q a e)))) ∂prodHaar (BL d s N q))⁻¹ •
        (prodHaar (BL d s N q)).withDensity
          fun a => ENNReal.ofReal (Real.exp (-(β * Tloc q (mergeV v q a e)))) := by
  obtain ⟨g, hg⟩ : ∃ g : (BL d s N q → SU2) → ℝ≥0∞,
      g = fun a => ENNReal.ofReal (Real.exp (-(β * Tloc q (mergeV v q a e)))) := ⟨_, rfl⟩
  rw [← hg]
  have hgm : Measurable g := by
    rw [hg]
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((continuous_Tloc q).measurable.comp (measurable_mergeV_left v q e)).const_mul β).neg)
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0∞,
      C = ENNReal.ofReal (Real.exp (-(β * Ffar q (mergeV v q (fun _ => 1) e)))) := ⟨_, rfl⟩
  have hC0 : C ≠ 0 := by rw [hC]; exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hCt : C ≠ ⊤ := by rw [hC]; exact ENNReal.ofReal_ne_top
  have hb : (fun a => boltz β (mergeV v q a e)) = C • g := by
    funext a
    show boltz β (mergeV v q a e) = C * g a
    rw [hg, hC, boltz, wilsonDev_split q, Ffar_mergeV v q a (fun _ => 1) e, mul_comm,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  have hZ : specZV β v q e = C * ∫⁻ a, g a ∂prodHaar (BL d s N q) := by
    rw [specZV, hb]
    exact lintegral_const_mul C hgm
  rw [specKV, hb, withDensity_smul C hgm, hZ, smul_smul]
  congr 1
  rw [ENNReal.mul_inv (Or.inl hC0) (Or.inl hCt), mul_comm C⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel hC0 hCt, mul_one]

/-- An exterior link of a plaquette touching block `q` (or a link of such a plaquette). -/
def TouchLink (q : Block d N) (ℓ : Link d s N) : Prop :=
  ∃ x μ ν k, Tch q x μ ν ∧ linkPos x μ ν k = ℓ

/-- Touching links lie in the `3^d` collar blocks of `q` (an `N`-independent set). -/
theorem TouchLink.inCollar {q : Block d N} {ℓ : Link d s N} (h : TouchLink q ℓ) :
    InCollar q (blk ℓ.1) := by
  obtain ⟨x, μ, ν, k, ⟨k0, hk0⟩, rfl⟩ := h
  have hq : blk (linkPos x μ ν k0).1 = q := by
    simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hk0; exact hk0.2
  exact collar_of_plaq q x μ ν k0 k hq

/-- **Locality of the kernel in `(v, e)`.**  If two coarse fields agree on the axis links of the
plaquettes touching `q`, and two exteriors agree on the touching exterior links, the local actions,
hence the kernels, coincide. -/
theorem Tloc_mergeV_congr (q : Block d N) (v v' : Block d N × Fin d → SU2)
    (e e' : EL d s N q → SU2) (hv : ∀ qμ, TouchLink q (axLink (s := s) qμ) → v qμ = v' qμ)
    (he : ∀ c : EL d s N q, TouchLink q c.1.1.1 → e c = e' c) (a : BL d s N q → SU2) :
    Tloc q (mergeV v q a e) = Tloc q (mergeV v' q a e') := by
  unfold Tloc
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ =>
    Finset.sum_congr rfl fun ν _ => ?_
  by_cases hT : Tch q x μ ν
  · simp only [if_pos hT]
    rw [plaqT_congr (mergeV v q a e) (mergeV v' q a e') x μ ν fun k => ?_]
    have hTL : TouchLink q (linkPos x μ ν k) := ⟨x, μ, ν, k, hT, rfl⟩
    set ℓ := linkPos x μ ν k
    by_cases hx : IsAx ℓ
    · obtain ⟨qμ, hqμ⟩ := hx
      rw [← hqμ, mergeV_axLink, mergeV_axLink]
      exact hv qμ (hqμ ▸ hTL)
    by_cases ht : IsTree ℓ
    · rw [mergeV_tree _ _ _ _ ht, mergeV_tree _ _ _ _ ht]
    have hf : IsFree ℓ := ⟨ht, hx⟩
    by_cases hb : blk ℓ.1 = q
    · exact (mergeV_block v q a e ⟨⟨⟨ℓ, hf.1⟩, hf.2⟩, hb⟩).trans
        (mergeV_block v' q a e' ⟨⟨⟨ℓ, hf.1⟩, hf.2⟩, hb⟩).symm
    · exact ((mergeV_ext v q a e ⟨⟨⟨ℓ, hf.1⟩, hf.2⟩, hb⟩).trans
        (he ⟨⟨⟨ℓ, hf.1⟩, hf.2⟩, hb⟩ hTL)).trans
        (mergeV_ext v' q a e' ⟨⟨⟨ℓ, hf.1⟩, hf.2⟩, hb⟩).symm
  · simp only [if_neg hT]

theorem specKV_local (β : ℝ) (q : Block d N) (v v' : Block d N × Fin d → SU2)
    (e e' : EL d s N q → SU2) (hv : ∀ qμ, TouchLink q (axLink (s := s) qμ) → v qμ = v' qμ)
    (he : ∀ c : EL d s N q, TouchLink q c.1.1.1 → e c = e' c) :
    specKV β v q e = specKV β v' q e' := by
  rw [specKV_eq_Tloc, specKV_eq_Tloc]
  simp only [Tloc_mergeV_congr q v v' e e' hv he]

/-! ## Part C. Local Gibbs inequality and the small-field ball -/

/-- On the block ball of radius `δ`, if every non-block link of a touching plaquette is within
`ρ` of `1`, the local action is at most `8(δ+ρ)² · 4d|q|`. -/
theorem Tloc_le_ball {δ ρ : ℝ} (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) (v : Block d N × Fin d → SU2)
    (q : Block d N) (e : EL d s N q → SU2) (a : BL d s N q → SU2)
    (ha : ∀ c, qd (a c) SU2.one ≤ δ)
    (hout : ∀ ℓ, TouchLink q ℓ → ℓ ∉ Bset d s N q → qd (mergeV v q a e ℓ) SU2.one ≤ ρ) :
    Tloc q (mergeV v q a e) ≤ 8 * (δ + ρ) ^ 2 * (4 * d * Fintype.card (BL d s N q)) := by
  set W := mergeV v q a e with hWdef
  have h := sum_touch_le (Bset d s N q)
    (fun x μ ν => if Tch q x μ ν then (if μ < ν then 1 - SU2.halfTr (plaqT W x μ ν) else 0) else 0)
    (M := 8 * (δ + ρ) ^ 2) (by positivity) (fun x μ ν => by
      by_cases hT : Tch q x μ ν
      · simp only [if_pos hT]
        split_ifs
        · have hl : ∀ k, qd (W (linkPos x μ ν k)) SU2.one ≤ δ + ρ := by
            intro k
            by_cases hk : linkPos x μ ν k ∈ Bset d s N q
            · simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hk
              rw [hWdef, mergeV_block v q a e ⟨⟨⟨linkPos x μ ν k, hk.1.1⟩, hk.1.2⟩, hk.2⟩]
              linarith [ha ⟨⟨⟨linkPos x μ ν k, hk.1.1⟩, hk.1.2⟩, hk.2⟩]
            · linarith [hout _ ⟨x, μ, ν, k, hT, rfl⟩ hk]
          have l0 := hl 0; have l1 := hl 1; have l2 := hl 2; have l3 := hl 3
          simp only [linkPos, plaqPos, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at l0 l1 l2 l3
          have hq := qd_plaqT_le_sum W x μ ν
          have h4 : qd (plaqT W x μ ν) SU2.one ≤ 4 * (δ + ρ) := by linarith
          have h16 := pow_le_pow_left₀ (qd_nonneg _ _) h4 2
          rw [qd_one_sq] at h16
          simp only [chord] at h16; simp only [SU2.halfTr]; nlinarith
        · positivity
      · simp only [if_neg hT]; positivity)
    (fun x μ ν hk => by
      have hT : ¬ Tch q x μ ν := fun ⟨k, hk'⟩ => hk k hk'
      simp only [if_neg hT])
  rw [card_Bset] at h
  exact h

open MathIR.YM.BalabanSmallFieldHaarBallVolume in
/-- **Local mean bound for the block kernel at coarse field `v` (local Gibbs + small-field ball).**
If every non-block link of a plaquette touching `q` is within `ρ` of `1` (whatever the block
configuration), then for every `δ > 0`
`E_{specKV β v q e}[T_q] ≤ 8(δ+ρ)²·4d|q| + 4|q| log(⌈4/δ⌉+1)/β`.  No condition on `N`. -/
theorem specKV_Tloc_le {β δ ρ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hρ : 0 ≤ ρ)
    (v : Block d N × Fin d → SU2) (q : Block d N) (e : EL d s N q → SU2)
    (hout : ∀ a : BL d s N q → SU2, ∀ ℓ, TouchLink q ℓ → ℓ ∉ Bset d s N q →
      qd (mergeV v q a e ℓ) SU2.one ≤ ρ) :
    ∫⁻ a, ENNReal.ofReal (Tloc q (mergeV v q a e)) ∂specKV β v q e ≤
      ENNReal.ofReal (8 * (δ + ρ) ^ 2 * (4 * d * Fintype.card (BL d s N q)) +
        Fintype.card (BL d s N q) * (4 * Real.log (Nat.ceil (4 / δ) + 1)) / β) := by
  set μ := prodHaar (BL d s N q) with hμ
  set n : ℝ := (Fintype.card (BL d s N q) : ℝ) with hn
  set Mb : ℝ := 8 * (δ + ρ) ^ 2 * (4 * d * n) with hMb
  set X : ℝ := Nat.ceil (4 / δ) + 1 with hX
  set g : (BL d s N q → SU2) → ℝ := fun a => Tloc q (mergeV v q a e) with hgdef
  have hg : Measurable g := (continuous_Tloc q).measurable.comp (measurable_mergeV_left v q e)
  have h0 : ∀ a, 0 ≤ g a := fun a => Tloc_nonneg q _
  have hM : ∀ a, g a ≤ wdMax d s N := fun a => Tloc_le_wdMax q _
  set Z := ∫ a, Real.exp (-(β * g a)) ∂μ with hZdef
  set I := ∫ a, Real.exp (-(β * g a)) * g a ∂μ with hIdef
  have hum : Measurable fun a => Real.exp (-(β * g a)) := Real.measurable_exp.comp (hg.const_mul β).neg
  have hui : Integrable (fun a => Real.exp (-(β * g a))) μ :=
    Integrable.of_bound hum.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [h0 a]))
  have hugi : Integrable (fun a => Real.exp (-(β * g a)) * g a) μ :=
    Integrable.of_bound (hum.mul hg).aestronglyMeasurable (wdMax d s N)
      (Filter.Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (h0 a))]
        have : Real.exp (-(β * g a)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [h0 a])
        nlinarith [h0 a, hM a, Real.exp_pos (-(β * g a))])
  -- lower bound on the block normaliser from the small-field ball
  have hX1 : (1 : ℝ) ≤ X := by
    have : (0 : ℝ) ≤ Nat.ceil (4 / δ) := Nat.cast_nonneg _
    rw [hX]; linarith
  have hball := prodHaar_configBall_ge (BL d s N q) hδ
  have hmeas := measurableSet_configBall (BL d s N q) δ
  have hpt : ∀ a, (configBall (BL d s N q) δ).indicator (fun _ => Real.exp (-(β * Mb))) a ≤
      Real.exp (-(β * g a)) := by
    intro a
    by_cases ha : a ∈ configBall (BL d s N q) δ
    · rw [Set.indicator_of_mem ha]
      refine Real.exp_le_exp.mpr ?_
      have hlink : ∀ c, qd (a c) SU2.one ≤ δ := by
        intro c
        have := (mem_configBall_iff δ a).mp ha c
        rw [mem_su2Ball_iff, su2DistSq_one_eq] at this
        exact (pow_le_pow_iff_left₀ (qd_nonneg _ _) hδ.le (by norm_num)).mp this
      have := Tloc_le_ball hδ.le hρ v q e a hlink (hout a)
      have : g a ≤ Mb := this
      nlinarith
    · rw [Set.indicator_of_notMem ha]; exact (Real.exp_pos _).le
  have hZge : Real.exp (-(β * Mb)) * (1 / X ^ 4) ^ Fintype.card (BL d s N q) ≤ Z := by
    have h1 := integral_mono ((integrable_const _).indicator hmeas) hui hpt
    rw [integral_indicator_const _ hmeas, smul_eq_mul, measureReal_def] at h1
    have h2 := mul_le_mul_of_nonneg_left hball (Real.exp_pos (-(β * Mb))).le
    rw [hX]
    nlinarith [Real.exp_pos (-(β * Mb))]
  have hbv : 0 < (1 / X ^ 4) ^ Fintype.card (BL d s N q) := by positivity
  have hZpos : 0 < Z := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hbv) hZge
  -- Gibbs
  have hgi := gibbs_ineq μ hg h0 hM hβ.le
  have hIZ : Z⁻¹ * I ≤ -Real.log Z / β := by
    rw [le_div_iff₀ hβ]
    have : Z⁻¹ * I * β = Z⁻¹ * (β * I) := by ring
    rw [this]
    have h2 : Z⁻¹ * (β * I) ≤ Z⁻¹ * (-(Z * Real.log Z)) :=
      mul_le_mul_of_nonneg_left hgi (inv_pos.mpr hZpos).le
    have h3 : Z⁻¹ * (-(Z * Real.log Z)) = -Real.log Z := by field_simp
    linarith
  have hlogZ : -Real.log Z ≤ β * Mb + n * (4 * Real.log X) := by
    have h1 := Real.log_le_log (mul_pos (Real.exp_pos _) hbv) hZge
    rw [Real.log_mul (Real.exp_pos _).ne' hbv.ne', Real.log_exp, Real.log_pow, one_div,
      Real.log_inv, Real.log_pow] at h1
    rw [hn]; push_cast at h1 ⊢; linarith
  have hfinal : Z⁻¹ * I ≤ Mb + n * (4 * Real.log X) / β := by
    have : -Real.log Z / β ≤ (β * Mb + n * (4 * Real.log X)) / β :=
      div_le_div_of_nonneg_right hlogZ hβ.le
    rw [add_div, mul_div_cancel_left₀ _ hβ.ne'] at this
    linarith
  -- the lintegral is `I / Z`
  have hZl : ∫⁻ a, ENNReal.ofReal (Real.exp (-(β * g a))) ∂μ = ENNReal.ofReal Z := by
    rw [hZdef, ofReal_integral_eq_lintegral_ofReal hui
      (Filter.Eventually.of_forall fun a => (Real.exp_pos _).le)]
  have hIl : ∫⁻ a, ENNReal.ofReal (Real.exp (-(β * g a))) * ENNReal.ofReal (g a) ∂μ =
      ENNReal.ofReal I := by
    rw [hIdef, ofReal_integral_eq_lintegral_ofReal hugi
      (Filter.Eventually.of_forall fun a => mul_nonneg (Real.exp_pos _).le (h0 a))]
    refine lintegral_congr fun a => ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hgm' : Measurable fun a => ENNReal.ofReal (Real.exp (-(β * g a))) :=
    ENNReal.measurable_ofReal.comp hum
  have hgl : Measurable fun a => ENNReal.ofReal (g a) := ENNReal.measurable_ofReal.comp hg
  rw [specKV_eq_Tloc, lintegral_smul_measure]
  show (∫⁻ a, ENNReal.ofReal (Real.exp (-(β * g a))) ∂μ)⁻¹ •
    ∫⁻ a, ENNReal.ofReal (g a) ∂μ.withDensity (fun a => ENNReal.ofReal (Real.exp (-(β * g a)))) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul _ hgm' hgl, smul_eq_mul]
  show (∫⁻ a, ENNReal.ofReal (Real.exp (-(β * g a))) ∂μ)⁻¹ *
    ∫⁻ a, ENNReal.ofReal (Real.exp (-(β * g a))) * ENNReal.ofReal (g a) ∂μ ≤ _
  rw [hZl, hIl, ← ENNReal.ofReal_inv_of_pos hZpos, ← ENNReal.ofReal_mul (inv_pos.mpr hZpos).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hMb] at hfinal
  rw [hX] at hfinal
  convert hfinal using 2

/-! ## Part D. The boundary-good event and the bootstrap bound -/

/-- **Local smallness of the coarse field near `q`**: every axis link lying on a plaquette that
touches block `q` is within `κ` of `1`.  It depends on `v` only near `q`. -/
def LocSmall (κ : ℝ) (q : Block d N) (v : Block d N × Fin d → SU2) : Prop :=
  ∀ qμ, TouchLink q (axLink (s := s) qμ) → qd (v qμ) SU2.one ≤ κ

/-- **The boundary-good event** on the exterior of block `q`: every exterior free link lying on a
plaquette that touches `q` is within `ε` of `1`.  It constrains at most `3^d·d·s^d` links. -/
def BE (ε : ℝ) (q : Block d N) : Set (EL d s N q → SU2) :=
  {e | ∀ c : EL d s N q, TouchLink q c.1.1.1 → qd (e c) SU2.one ≤ ε}

/-- The good event as a set of configurations. -/
def goodSet (ε : ℝ) (q : Block d N) : Set (Link d s N → SU2) := {W | extOf q W ∈ BE ε q}

/-- The good event after undoing a coarse gauge `h` (links measured relative to the background
`h(blk x) h(blk(x+e_μ))⁻¹`), for each representative `h`. -/
def goodSetG (ε : ℝ) (q : Block d N) (h : Block d N → SU2) : Set (Link d s N → SU2) :=
  {W | extOf q (gaugeT (liftG (ginv h)) W) ∈ BE ε q}

theorem measurableSet_qd_le {q : Block d N} (c : EL d s N q) (ε : ℝ) :
    MeasurableSet {e : EL d s N q → SU2 | qd (e c) SU2.one ≤ ε} := by
  have : {e : EL d s N q → SU2 | qd (e c) SU2.one ≤ ε} =
      {e | Real.sqrt (2 * (1 - (e c).a0)) ≤ ε} := by
    ext e; simp only [Set.mem_setOf_eq, qd_one_eq, chord]
  rw [this]
  exact measurableSet_le (Real.continuous_sqrt.measurable.comp (measurable_const.mul
    (measurable_const.sub (SU2.measurable_a0.comp (measurable_pi_apply c))))) measurable_const

theorem measurableSet_BE (ε : ℝ) (q : Block d N) : MeasurableSet (BE (s := s) ε q) := by
  have : BE (s := s) ε q = ⋂ c : EL d s N q,
      {e | TouchLink q c.1.1.1 → qd (e c) SU2.one ≤ ε} := by
    ext e; simp [BE]
  rw [this]
  refine MeasurableSet.iInter fun c => ?_
  by_cases hc : TouchLink q c.1.1.1
  · have : {e : EL d s N q → SU2 | TouchLink q c.1.1.1 → qd (e c) SU2.one ≤ ε} =
        {e | qd (e c) SU2.one ≤ ε} := by ext e; simp [hc]
    rw [this]; exact measurableSet_qd_le c ε
  · have : {e : EL d s N q → SU2 | TouchLink q c.1.1.1 → qd (e c) SU2.one ≤ ε} = Set.univ := by
      ext e; simp [hc]
    rw [this]; exact MeasurableSet.univ

theorem measurableSet_goodSet (ε : ℝ) (q : Block d N) : MeasurableSet (goodSet (s := s) ε q) :=
  measurable_extOf q (measurableSet_BE ε q)

/-- On the good event, with `v` locally small, every non-block link of a touching plaquette is
within `κ + ε` of `1`, for every block configuration. -/
theorem qd_touch_le {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 ≤ ε) {q : Block d N}
    {v : Block d N × Fin d → SU2} (hv : LocSmall (s := s) κ q v) {e : EL d s N q → SU2}
    (he : e ∈ BE ε q) (a : BL d s N q → SU2) (ℓ : Link d s N) (hℓ : TouchLink q ℓ)
    (hB : ℓ ∉ Bset d s N q) : qd (mergeV v q a e ℓ) SU2.one ≤ κ + ε := by
  by_cases hx : IsAx ℓ
  · obtain ⟨qμ, rfl⟩ := hx
    rw [mergeV_axLink]; linarith [hv qμ hℓ]
  by_cases ht : IsTree ℓ
  · rw [mergeV_tree _ _ _ _ ht, ← BalabanStage4Regularity.one_def, qd_self]; linarith
  have hf : IsFree ℓ := ⟨ht, hx⟩
  have hb : ¬ blk ℓ.1 = q := fun hb => hB (by
    simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hf, hb⟩)
  rw [mergeV_ext v q a e ⟨⟨⟨ℓ, hf.1⟩, hf.2⟩, hb⟩]
  linarith [he ⟨⟨⟨ℓ, hf.1⟩, hf.2⟩, hb⟩ hℓ]

/-- **The explicit local constant** (`ρ = κ + ε`):
`locBound d s β ρ = (64 d² s^d + 4 d s^d log(6√β))/β + 64 d² s^d ρ²`. -/
noncomputable def locBound (d s : ℕ) (β ρ : ℝ) : ℝ :=
  (64 * (d : ℝ) ^ 2 * (s : ℝ) ^ d + 4 * d * (s : ℝ) ^ d * Real.log (6 * Real.sqrt β)) / β +
    64 * (d : ℝ) ^ 2 * (s : ℝ) ^ d * ρ ^ 2

theorem locBound_ge {β ρ : ℝ} (hβ : 1 ≤ β) (q : Block d N) :
    8 * (1 / Real.sqrt β + ρ) ^ 2 * (4 * d * Fintype.card (BL d s N q)) +
        Fintype.card (BL d s N q) * (4 * Real.log (Nat.ceil (4 / (1 / Real.sqrt β)) + 1)) / β ≤
      locBound d s β ρ := by
  have hβ0 : 0 < β := by linarith
  have hsq : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
  have hsq1 : 1 ≤ Real.sqrt β := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hβ
  have hn := card_BL_le (d := d) (s := s) (N := N) q
  set n : ℝ := (Fintype.card (BL d s N q) : ℝ) with hndef
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hs0 : (0 : ℝ) ≤ (s : ℝ) ^ d := by positivity
  have e2 : 4 / (1 / Real.sqrt β) = 4 * Real.sqrt β := by field_simp
  rw [e2]
  set X : ℝ := Nat.ceil (4 * Real.sqrt β) + 1 with hX
  have hX1 : 1 ≤ X := by
    have : (0 : ℝ) ≤ Nat.ceil (4 * Real.sqrt β) := Nat.cast_nonneg _
    linarith
  have hX6 : X ≤ 6 * Real.sqrt β := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * Real.sqrt β by positivity)
    linarith
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hlog6 : Real.log X ≤ Real.log (6 * Real.sqrt β) := Real.log_le_log (by linarith) hX6
  -- quadratic part
  have hδ2 : (1 / Real.sqrt β) ^ 2 = 1 / β := by rw [div_pow, Real.sq_sqrt hβ0.le, one_pow]
  have hq1 : (1 / Real.sqrt β + ρ) ^ 2 ≤ 2 * (1 / β) + 2 * ρ ^ 2 := by
    nlinarith [sq_nonneg (1 / Real.sqrt β - ρ)]
  have hA : 8 * (1 / Real.sqrt β + ρ) ^ 2 * (4 * d * n) ≤
      64 * (d : ℝ) ^ 2 * (s : ℝ) ^ d / β + 64 * (d : ℝ) ^ 2 * (s : ℝ) ^ d * ρ ^ 2 := by
    have h1 : 8 * (1 / Real.sqrt β + ρ) ^ 2 * (4 * d * n) ≤
        8 * (2 * (1 / β) + 2 * ρ ^ 2) * (4 * d * n) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : 8 * (2 * (1 / β) + 2 * ρ ^ 2) * (4 * d * n) ≤
        8 * (2 * (1 / β) + 2 * ρ ^ 2) * (4 * d * (d * (s : ℝ) ^ d)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (by positivity)) (by positivity)
    have e : 8 * (2 * (1 / β) + 2 * ρ ^ 2) * (4 * d * (d * (s : ℝ) ^ d)) =
        64 * (d : ℝ) ^ 2 * (s : ℝ) ^ d / β + 64 * (d : ℝ) ^ 2 * (s : ℝ) ^ d * ρ ^ 2 := by
      field_simp; ring
    linarith
  have hB : n * (4 * Real.log X) / β ≤ 4 * d * (s : ℝ) ^ d * Real.log (6 * Real.sqrt β) / β := by
    refine div_le_div_of_nonneg_right ?_ hβ0.le
    have h1 : n * (4 * Real.log X) ≤ (d * (s : ℝ) ^ d) * (4 * Real.log X) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    have h2 : (d * (s : ℝ) ^ d) * (4 * Real.log X) ≤ (d * (s : ℝ) ^ d) * (4 * Real.log (6 * Real.sqrt β)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  unfold locBound
  rw [add_div]
  linarith

/-- **Conditional form (one block, any coarse field).**  For every exterior `e` in the good event
and every coarse field `v` that is `κ`-small on the plaquettes touching `q`, every touching
plaquette has, under the block kernel at `(v, e)`,
`E[1 − ½ tr U_p] ≤ locBound d s β (κ + ε)`.  Uniform in `N`. -/
theorem specKV_pdev_le {β κ ε : ℝ} (hβ : 1 ≤ β) (hκ : 0 ≤ κ) (hε : 0 ≤ ε) {q : Block d N}
    {v : Block d N × Fin d → SU2} (hv : LocSmall (s := s) κ q v) {e : EL d s N q → SU2}
    (he : e ∈ BE ε q) {x : Site d s N} {μ ν : Fin d} (hT : Tch q x μ ν) :
    ∫⁻ a, ENNReal.ofReal (pdev (mergeV v q a e) x μ ν) ∂specKV β v q e ≤
      ENNReal.ofReal (locBound d s β (κ + ε)) := by
  have hβ0 : 0 < β := by linarith
  have hδ : 0 < 1 / Real.sqrt β := one_div_pos.mpr (Real.sqrt_pos.mpr hβ0)
  refine le_trans (lintegral_mono fun a => ENNReal.ofReal_le_ofReal
    (halfTr_le_Tloc q (mergeV v q a e) x μ ν hT)) ?_
  refine le_trans (specKV_Tloc_le hβ0 hδ (by linarith) v q e
    (fun a ℓ hℓ hB => qd_touch_le hκ hε hv he a ℓ hℓ hB)) ?_
  exact ENNReal.ofReal_le_ofReal (locBound_ge hβ q)

/-- **THE BOOTSTRAP STEP (integrated form, restricted to B).**  For every coarse field `v` that is `κ`-small on
the plaquettes touching `q`, every torus size `N`, and every plaquette touching `q`:
`E_{condLaw5 β v}[pdev_p · 1_{B}] ≤ P(B) · locBound d s β (κ + ε)`, `B = goodSet ε q`. -/
theorem lintegral_pdev_good_le {β κ ε : ℝ} (hβ : 1 ≤ β) (hκ : 0 ≤ κ) (hε : 0 ≤ ε) {q : Block d N}
    {v : Block d N × Fin d → SU2} (hv : LocSmall (s := s) κ q v) {x : Site d s N} {μ ν : Fin d}
    (hT : Tch q x μ ν) :
    ∫⁻ W, (goodSet (s := s) ε q).indicator (fun W => ENNReal.ofReal (pdev W x μ ν)) W ∂condLaw5 β v ≤
      condLaw5 β v (goodSet (s := s) ε q) * ENNReal.ofReal (locBound d s β (κ + ε)) := by
  have hmF : Measurable fun W : Link d s N → SU2 =>
      (goodSet ε q).indicator (fun W => ENNReal.ofReal (pdev W x μ ν)) W :=
    (ENNReal.measurable_ofReal.comp (continuous_pdev x μ ν).measurable).indicator
      (measurableSet_goodSet ε q)
  rw [condLaw5_DLR_v β v q _ hmF]
  have hin : ∀ W : Link d s N → SU2,
      ∫⁻ a, (goodSet ε q).indicator (fun W => ENNReal.ofReal (pdev W x μ ν))
          (mergeV v q a (extOf q W)) ∂specKV β v q (extOf q W) ≤
        (goodSet ε q).indicator (fun _ => ENNReal.ofReal (locBound d s β (κ + ε))) W := by
    intro W
    by_cases hW : W ∈ goodSet ε q
    · rw [Set.indicator_of_mem hW]
      have hmem : ∀ a, mergeV v q a (extOf q W) ∈ goodSet ε q := fun a => by
        show extOf q (mergeV v q a (extOf q W)) ∈ BE ε q
        rw [extOf_mergeV]; exact hW
      simp only [Set.indicator_of_mem (hmem _)]
      exact specKV_pdev_le hβ hκ hε hv hW hT
    · rw [Set.indicator_of_notMem hW]
      have hmem : ∀ a, mergeV v q a (extOf q W) ∉ goodSet ε q := fun a => by
        show extOf q (mergeV v q a (extOf q W)) ∉ BE ε q
        rw [extOf_mergeV]; exact hW
      simp only [Set.indicator_of_notMem (hmem _), lintegral_zero, le_refl]
  refine le_trans (lintegral_mono hin) ?_
  rw [lintegral_indicator_const (measurableSet_goodSet ε q), mul_comm]

/-- **The bootstrap step after a coarse gauge.**  If `v = v'^h` with `v'` `κ`-small near `q`, the
same bound holds for `condLaw5 β v` on the gauge-centred good event `goodSetG ε q h`. -/
theorem lintegral_pdev_good_gauge {β κ ε : ℝ} (hβ : 1 ≤ β) (hκ : 0 ≤ κ) (hε : 0 ≤ ε)
    {q : Block d N} (h : Block d N → SU2) {v' : Block d N × Fin d → SU2}
    (hv : LocSmall (s := s) κ q v') {x : Site d s N} {μ ν : Fin d} (hT : Tch q x μ ν) :
    ∫⁻ W, (goodSetG (s := s) ε q h).indicator (fun W => ENNReal.ofReal (pdev W x μ ν)) W
        ∂condLaw5 β (cgauge h v') ≤
      condLaw5 β (cgauge h v') (goodSetG (s := s) ε q h) * ENNReal.ofReal (locBound d s β (κ + ε)) := by
  have hpre : gaugeT (liftG h) ⁻¹' goodSetG (s := s) ε q h = goodSet ε q := by
    ext W; simp only [Set.mem_preimage, goodSetG, goodSet, Set.mem_setOf_eq, gaugeT_ginv_gaugeT]
  rw [lintegral_condLaw5_cgauge, condLaw5_cgauge_apply, hpre]
  have hpt : ∀ W : Link d s N → SU2,
      (goodSetG ε q h).indicator (fun W => ENNReal.ofReal (pdev W x μ ν)) (gaugeT (liftG h) W) =
        (goodSet ε q).indicator (fun W => ENNReal.ofReal (pdev W x μ ν)) W := by
    intro W
    have hiff : gaugeT (liftG h) W ∈ goodSetG (s := s) ε q h ↔ W ∈ goodSet ε q := by
      rw [← Set.mem_preimage, hpre]
    by_cases hW : W ∈ goodSet ε q
    · rw [Set.indicator_of_mem (hiff.mpr hW), Set.indicator_of_mem hW, pdev_gaugeT]
    · rw [Set.indicator_of_notMem (fun h' => hW (hiff.mp h')), Set.indicator_of_notMem hW]
  simp_rw [hpt]
  exact lintegral_pdev_good_le hβ hκ hε hv hT

/-! ## Part E. Non-vacuity -/

/-- Every block has a touching plaquette with distinct directions (`s, d ≥ 2`). -/
theorem exists_tch (hs : 2 ≤ s) (hd : 2 ≤ d) (q : Block d N) :
    ∃ (x : Site d s N) (μ ν : Fin d), μ < ν ∧ Tch q x μ ν := by
  set j0 : Fin d := ⟨0, by omega⟩
  set ν : Fin d := ⟨1, hd⟩
  set r : Cell d s := Function.update 0 j0 ⟨1, hs⟩
  have hr0 : (r j0).val = 1 := by simp [r]
  have hfree : IsFree ((siteEquiv s N d (q, r), ν) : Link d s N) := by
    refine ⟨?_, ?_⟩
    · rw [isTree_siteEquiv]
      rintro ⟨h, -⟩
      have := h j0 (by simp [j0, ν, Fin.lt_def])
      omega
    · rintro ⟨⟨q', μ⟩, h⟩
      simp only [axLink, Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      have h2 := congrArg Prod.snd ((siteEquiv s N d).injective h1)
      have h3 := congrArg (fun r : Cell d s => (r j0).val) h2
      have hne : j0 ≠ ν := by simp [j0, ν, Fin.ext_iff]
      simp [lineCell, Function.update_of_ne hne, hr0] at h3
  have hblk : blk (siteEquiv s N d (q, r)) = q := by simp [blk]
  refine ⟨siteEquiv s N d (q, r), j0, ν, by simp [j0, ν, Fin.lt_def], ⟨3, ?_⟩⟩
  simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [linkPos, plaqPos, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
  exact ⟨hfree, hblk⟩

/-- Stage 10's collar set lies inside the good event with `ε = √(6 s² p²/β)`. -/
theorem GCol_subset_BE {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (q : Block d N) :
    GCol β p q ⊆ BE (s := s) (Real.sqrt (6 * ((s : ℝ) ^ 2 * p ^ 2 / β))) q := by
  intro e he c hc
  have hcol : InCollar q (blk c.1.1.1.1) := hc.inCollar
  have := qd_ext_le hβ q (patchE_mem hp q he) c
  simpa [patchE, if_pos hcol] using this

/-- **N-uniform probability of the good event at `v ≡ 1`** (Stage 10). -/
theorem good_prob_one_ge (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hβ : 1 ≤ β) (hp : 0 < p)
    (hsp : (s : ℝ) ^ 2 * p ^ 2 ≤ β) (q : Block d N) :
    1 - etaCol d s β p ≤ (condLaw5 β (fun _ => 1)
      (goodSet (s := s) (Real.sqrt (6 * ((s : ℝ) ^ 2 * p ^ 2 / β))) q)).toReal := by
  refine (collar_prob_ge hs hd hβ hp hsp q).trans ?_
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun W hW => ?_)
  exact GCol_subset_BE (by linarith) hp.le q hW

/-- **N-uniform probability of the gauge-centred good event for every pure-gauge field.** -/
theorem good_prob_pureGauge_ge (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hβ : 1 ≤ β) (hp : 0 < p)
    (hsp : (s : ℝ) ^ 2 * p ^ 2 ≤ β) (q : Block d N) (h : Block d N → SU2) :
    1 - etaCol d s β p ≤ (condLaw5 β (cgauge h (fun _ => 1))
      (goodSetG (s := s) (Real.sqrt (6 * ((s : ℝ) ^ 2 * p ^ 2 / β))) q h)).toReal := by
  rw [condLaw5_cgauge_apply]
  have hpre : gaugeT (liftG h) ⁻¹' goodSetG (s := s) (Real.sqrt (6 * ((s : ℝ) ^ 2 * p ^ 2 / β))) q h =
      goodSet (Real.sqrt (6 * ((s : ℝ) ^ 2 * p ^ 2 / β))) q := by
    ext W; simp only [Set.mem_preimage, goodSetG, goodSet, Set.mem_setOf_eq, gaugeT_ginv_gaugeT]
  rw [hpre]
  exact good_prob_one_ge hs hd hβ hp hsp q

/-- `SmallCoarse κ v` (Stage 11) gives local smallness near every block, after the same gauge. -/
theorem locSmall_of_smallCoarse {κ : ℝ} {v : Block d N × Fin d → SU2}
    (hv : SmallCoarse κ v) :
    ∃ (h : Block d N → SU2) (v' : Block d N × Fin d → SU2), v = cgauge h v' ∧
      ∀ q, LocSmall (s := s) κ q v' := by
  obtain ⟨h, v', hv', rfl⟩ := hv
  exact ⟨h, v', rfl, fun q qμ _ => hv' qμ⟩

/-- **The hypothesis class contains non-pure-gauge fields** with nonzero coarse curvature. -/
theorem exists_locSmall_not_pureGauge (hd : 2 ≤ d) (hN : 2 ≤ N) {κ : ℝ} (hκ : 0 < κ) :
    ∃ v : Block d N × Fin d → SU2, (∀ q, LocSmall (s := s) κ q v) ∧
      (∃ q μ ν, cplaq v q μ ν ≠ SU2.one) ∧ ¬ IsPureGauge v := by
  obtain ⟨v, hv, hc, hp⟩ := exists_smallCurv_not_pureGauge (N := N) hd hN hκ
  exact ⟨v, fun q qμ _ => hv qμ, hc, hp⟩

/-! ## Part F. Pins, and the separate boundary-typicality term -/

/-- **The kernel respects every pin.**  Every configuration `a ∪ e ∪ v` used by `specKV` (in
particular every point of the small-field ball on the block links) has all tree links `1`, all
axis links `v`, and coarse field exactly `v`: the ball only moves the block's free links. -/
theorem mergeV_pins (v : Block d N × Fin d → SU2) (q : Block d N) (a : BL d s N q → SU2)
    (e : EL d s N q → SU2) :
    (∀ ℓ, IsTree ℓ → mergeV v q a e ℓ = 1) ∧ (∀ qμ, mergeV v q a e (axLink qμ) = v qμ) ∧
      coarseV (mergeV v q a e) = v := by
  refine ⟨fun ℓ h => mergeV_tree v q a e h, fun qμ => mergeV_axLink v q a e qμ, ?_⟩
  rw [coarseV_of_tree _ fun ℓ h => mergeV_tree v q a e h]
  funext qμ; exact mergeV_axLink v q a e qμ

omit [NeZero s] [NeZero N] in
theorem pdev_le_two (W : Link d s N → SU2) (x : Site d s N) (μ ν : Fin d) : pdev W x μ ν ≤ 2 := by
  have h := abs_le.mp (SU2.abs_halfTr_le_one (plaqT W x μ ν))
  unfold pdev; linarith [h.1]

/-- **The two terms, kept separate**, for ANY measurable event `B`:
`E[pdev_p] ≤ E[pdev_p · 1_B] + 2·P(Bᶜ)`.  With `B = goodSet` or `goodSetG` the first term is the
bootstrap term; the second is boundary typicality, which this module does NOT bound for
non-pure-gauge `v`. -/
theorem lintegral_pdev_split (β : ℝ) (v : Block d N × Fin d → SU2) {B : Set (Link d s N → SU2)}
    (hB : MeasurableSet B) (x : Site d s N) (μ ν : Fin d) :
    ∫⁻ W, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 β v ≤
      ∫⁻ W, B.indicator (fun W => ENNReal.ofReal (pdev W x μ ν)) W ∂condLaw5 β v +
        2 * condLaw5 β v Bᶜ := by
  have hpt : ∀ W : Link d s N → SU2, ENNReal.ofReal (pdev W x μ ν) ≤
      B.indicator (fun W => ENNReal.ofReal (pdev W x μ ν)) W +
        Bᶜ.indicator (fun _ => (2 : ℝ≥0∞)) W := by
    intro W
    by_cases hW : W ∈ B
    · rw [Set.indicator_of_mem hW]; exact le_self_add
    · rw [Set.indicator_of_notMem hW, Set.indicator_of_mem (show W ∈ Bᶜ from hW), zero_add]
      calc ENNReal.ofReal (pdev W x μ ν) ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (pdev_le_two W x μ ν)
        _ = 2 := by simp
  refine le_trans (lintegral_mono hpt) ?_
  have hm : Measurable fun W : Link d s N → SU2 =>
      B.indicator (fun W => ENNReal.ofReal (pdev W x μ ν)) W :=
    (ENNReal.measurable_ofReal.comp (continuous_pdev x μ ν).measurable).indicator hB
  rw [lintegral_add_left hm, lintegral_indicator_const hB.compl]

theorem measurableSet_goodSetG (ε : ℝ) (q : Block d N) (h : Block d N → SU2) :
    MeasurableSet (goodSetG (s := s) ε q h) :=
  measurable_gaugeT_lift (ginv h) (measurableSet_goodSet ε q)

theorem locSmall_one (q : Block d N) : LocSmall (s := s) 0 q (fun _ => 1) :=
  fun _ _ => le_of_eq (qd_self _)

/-- **End-to-end pure-gauge chain** (the non-vacuity instance composed): for every pure-gauge
field `1^h`, every `N`, every plaquette touching `q`, with `ε = √(6s²p²/β)`:
`E_{condLaw5 β 1^h}[pdev_p] ≤ locBound d s β ε + 2·etaCol d s β p`. -/
theorem lintegral_pdev_pureGauge_chain (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hβ : 1 ≤ β)
    (hp : 0 < p) (hsp : (s : ℝ) ^ 2 * p ^ 2 ≤ β) (q : Block d N) (h : Block d N → SU2)
    {x : Site d s N} {μ ν : Fin d} (hT : Tch q x μ ν) :
    ∫⁻ W, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 β (cgauge h (fun _ => 1)) ≤
      ENNReal.ofReal (locBound d s β (Real.sqrt (6 * ((s : ℝ) ^ 2 * p ^ 2 / β)))) +
        2 * ENNReal.ofReal (etaCol d s β p) := by
  set ε := Real.sqrt (6 * ((s : ℝ) ^ 2 * p ^ 2 / β)) with hε
  set G := goodSetG (s := s) ε q h with hG
  set P := condLaw5 (s := s) β (cgauge h (fun _ => 1)) with hP
  have hGm : MeasurableSet G := measurableSet_goodSetG ε q h
  have h1 := lintegral_pdev_split β (cgauge h (fun _ => 1)) hGm x μ ν
  have h2 := lintegral_pdev_good_gauge (ε := ε) hβ le_rfl (Real.sqrt_nonneg _) h (locSmall_one q) hT
  rw [zero_add] at h2
  have h3 : P G * ENNReal.ofReal (locBound d s β ε) ≤ ENNReal.ofReal (locBound d s β ε) := by
    calc P G * ENNReal.ofReal (locBound d s β ε) ≤ 1 * ENNReal.ofReal (locBound d s β ε) :=
          by gcongr; exact prob_le_one
      _ = _ := one_mul _
  have h4 : P Gᶜ ≤ ENNReal.ofReal (etaCol d s β p) := by
    have hpr := good_prob_pureGauge_ge hs hd hβ hp hsp q h
    rw [prob_compl_eq_one_sub hGm]
    have hne : P G ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hne] at hpr ⊢
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg] at hpr
    calc 1 - ENNReal.ofReal (P G).toReal = ENNReal.ofReal (1 - (P G).toReal) := by
          rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (etaCol d s β p) := ENNReal.ofReal_le_ofReal (by linarith)
  calc _ ≤ _ := h1
    _ ≤ ENNReal.ofReal (locBound d s β ε) + 2 * ENNReal.ofReal (etaCol d s β p) :=
        add_le_add (h2.trans h3) (by gcongr)

/-- Restriction of a configuration to block `q`'s free links. -/
def blkOf (q : Block d N) (W : Link d s N → SU2) : BL d s N q → SU2 := fun c => W c.1.1.1

theorem measurable_blkOf (q : Block d N) : Measurable (blkOf (d := d) (s := s) (N := N) q) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem blkOf_mergeV (v : Block d N × Fin d → SU2) (q : Block d N) (a : BL d s N q → SU2)
    (e : EL d s N q → SU2) : blkOf q (mergeV v q a e) = a := by
  funext c; exact mergeV_block v q a e c

/-- **`specKV` is the conditional law of the block given the exterior** (product test functions):
`E_v[G(block) H(ext)] = E_v[H(ext) ∫ G dγ^v_q(ext)]` for all measurable `G, H ≥ 0`. -/
theorem condLaw5_cond_v (β : ℝ) (v : Block d N × Fin d → SU2) (q : Block d N)
    (G : (BL d s N q → SU2) → ℝ≥0∞) (hG : Measurable G)
    (H : (EL d s N q → SU2) → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ W, G (blkOf q W) * H (extOf q W) ∂condLaw5 β v =
      ∫⁻ W, H (extOf q W) * ∫⁻ a, G a ∂specKV β v q (extOf q W) ∂condLaw5 β v := by
  have hm : Measurable fun W : Link d s N → SU2 => G (blkOf q W) * H (extOf q W) :=
    (hG.comp (measurable_blkOf q)).mul (hH.comp (measurable_extOf q))
  rw [condLaw5_DLR_v β v q (fun W => G (blkOf q W) * H (extOf q W)) hm]
  refine lintegral_congr fun W => ?_
  simp only [blkOf_mergeV, extOf_mergeV]
  rw [lintegral_mul_const _ hG, mul_comm]

/-! ## Headline -/

/-- **STAGE 12 HEADLINE: the one-block bootstrap step for an arbitrary coarse field.**
(1) DLR at every coarse field `v` (every torus size).
(2) Conditional form: given a good exterior, every plaquette touching `q` has kernel mean
    `≤ locBound d s β (κ+ε)`, for every `v` that is `κ`-small near `q`.
(3) Integrated form (restricted to B), after a coarse gauge: `E[pdev_p 1_B] ≤ P(B)·locBound`.
(4) The boundary-typicality term is separate: `E[pdev_p] ≤ E[pdev_p 1_B] + 2 P(Bᶜ)`, any
    measurable `B`.
(4′) Composed pure-gauge chain: `E[pdev_p] ≤ locBound(ε) + 2η(β)` with `ε = √(6s²p²/β)`.
(5) Non-vacuity: `P(B) ≥ 1 − η(β)` uniformly in `N` for every pure-gauge `v` (with
    `ε = √(6s²p²/β)`); touching plaquettes exist; the class of `v` contains non-pure-gauge fields
    with nonzero coarse curvature.  `locBound` is free of `N`. -/
theorem stage12_bootstrap (hs : 2 ≤ s) (hd : 2 ≤ d) :
    (∀ (L : ℕ) [NeZero L] (β : ℝ) (v : Block d L × Fin d → SU2) (q : Block d L)
      (F : (Link d s L → SU2) → ℝ≥0∞), Measurable F →
      ∫⁻ W, F W ∂condLaw5 β v =
        ∫⁻ W, (∫⁻ a, F (mergeV v q a (extOf q W)) ∂specKV β v q (extOf q W)) ∂condLaw5 β v) ∧
    (∀ (L : ℕ) [NeZero L] {β κ ε : ℝ}, 1 ≤ β → 0 ≤ κ → 0 ≤ ε →
      ∀ (q : Block d L) (v : Block d L × Fin d → SU2), LocSmall (s := s) κ q v →
      ∀ e ∈ BE (s := s) ε q, ∀ (x : Site d s L) (μ ν : Fin d), Tch q x μ ν →
        ∫⁻ a, ENNReal.ofReal (pdev (mergeV v q a e) x μ ν) ∂specKV β v q e ≤
          ENNReal.ofReal (locBound d s β (κ + ε))) ∧
    (∀ (L : ℕ) [NeZero L] {β κ ε : ℝ}, 1 ≤ β → 0 ≤ κ → 0 ≤ ε →
      ∀ (q : Block d L) (h : Block d L → SU2) (v' : Block d L × Fin d → SU2),
      LocSmall (s := s) κ q v' → ∀ (x : Site d s L) (μ ν : Fin d), Tch q x μ ν →
        ∫⁻ W, (goodSetG (s := s) ε q h).indicator (fun W => ENNReal.ofReal (pdev W x μ ν)) W
            ∂condLaw5 β (cgauge h v') ≤
          condLaw5 β (cgauge h v') (goodSetG (s := s) ε q h) *
            ENNReal.ofReal (locBound d s β (κ + ε))) ∧
    (∀ (L : ℕ) [NeZero L] (β : ℝ) (v : Block d L × Fin d → SU2) (B : Set (Link d s L → SU2)),
      MeasurableSet B → ∀ (x : Site d s L) (μ ν : Fin d),
      ∫⁻ W, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 β v ≤
        ∫⁻ W, B.indicator (fun W => ENNReal.ofReal (pdev W x μ ν)) W ∂condLaw5 β v +
          2 * condLaw5 β v Bᶜ) ∧
    (∀ (L : ℕ) [NeZero L] {β p : ℝ}, 1 ≤ β → 0 < p → (s : ℝ) ^ 2 * p ^ 2 ≤ β →
      ∀ (q : Block d L) (h : Block d L → SU2) (x : Site d s L) (μ ν : Fin d), Tch q x μ ν →
        ∫⁻ W, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 β (cgauge h (fun _ => 1)) ≤
          ENNReal.ofReal (locBound d s β (Real.sqrt (6 * ((s : ℝ) ^ 2 * p ^ 2 / β)))) +
            2 * ENNReal.ofReal (etaCol d s β p)) ∧
    (∀ (L : ℕ) [NeZero L] {β p : ℝ}, 1 ≤ β → 0 < p → (s : ℝ) ^ 2 * p ^ 2 ≤ β →
      ∀ (q : Block d L) (h : Block d L → SU2),
        1 - etaCol d s β p ≤ (condLaw5 β (cgauge h (fun _ => 1))
          (goodSetG (s := s) (Real.sqrt (6 * ((s : ℝ) ^ 2 * p ^ 2 / β))) q h)).toReal) ∧
    (∀ (L : ℕ) [NeZero L] (q : Block d L), ∃ (x : Site d s L) (μ ν : Fin d), μ < ν ∧ Tch q x μ ν) ∧
    (∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ {κ : ℝ}, 0 < κ →
      ∃ v : Block d L × Fin d → SU2, (∀ q, LocSmall (s := s) κ q v) ∧
        (∃ q μ ν, cplaq v q μ ν ≠ SU2.one) ∧ ¬ IsPureGauge v) :=
  ⟨fun _ _ β v q F hF => condLaw5_DLR_v β v q F hF,
   fun _ _ _ _ _ hβ hκ hε _ _ hv _ he _ _ _ hT => specKV_pdev_le hβ hκ hε hv he hT,
   fun _ _ _ _ _ hβ hκ hε _ h _ hv _ _ _ hT => lintegral_pdev_good_gauge hβ hκ hε h hv hT,
   fun _ _ β v _ hB x μ ν => lintegral_pdev_split β v hB x μ ν,
   fun _ _ _ _ hβ hp hsp q h _ _ _ hT => lintegral_pdev_pureGauge_chain hs hd hβ hp hsp q h hT,
   fun _ _ _ _ hβ hp hsp q h => good_prob_pureGauge_ge hs hd hβ hp hsp q h,
   fun _ _ q => exists_tch hs hd q,
   fun _ _ hL _ hκ => exists_locSmall_not_pureGauge hd hL hκ⟩

end MathIR.YM.BalabanStage12

#print axioms MathIR.YM.BalabanStage12.condLaw5_DLR_v
#print axioms MathIR.YM.BalabanStage12.specKV_one
#print axioms MathIR.YM.BalabanStage12.specKV_eq_Tloc
#print axioms MathIR.YM.BalabanStage12.specKV_local
#print axioms MathIR.YM.BalabanStage12.Tloc_le_ball
#print axioms MathIR.YM.BalabanStage12.specKV_Tloc_le
#print axioms MathIR.YM.BalabanStage12.qd_touch_le
#print axioms MathIR.YM.BalabanStage12.locBound_ge
#print axioms MathIR.YM.BalabanStage12.specKV_pdev_le
#print axioms MathIR.YM.BalabanStage12.lintegral_pdev_good_le
#print axioms MathIR.YM.BalabanStage12.lintegral_pdev_good_gauge
#print axioms MathIR.YM.BalabanStage12.mergeV_pins
#print axioms MathIR.YM.BalabanStage12.lintegral_pdev_split
#print axioms MathIR.YM.BalabanStage12.exists_tch
#print axioms MathIR.YM.BalabanStage12.GCol_subset_BE
#print axioms MathIR.YM.BalabanStage12.good_prob_one_ge
#print axioms MathIR.YM.BalabanStage12.good_prob_pureGauge_ge
#print axioms MathIR.YM.BalabanStage12.TouchLink.inCollar
#print axioms MathIR.YM.BalabanStage12.measurableSet_BE
#print axioms MathIR.YM.BalabanStage12.locSmall_of_smallCoarse
#print axioms MathIR.YM.BalabanStage12.exists_locSmall_not_pureGauge
#print axioms MathIR.YM.BalabanStage12.measurableSet_goodSetG
#print axioms MathIR.YM.BalabanStage12.locSmall_one
#print axioms MathIR.YM.BalabanStage12.lintegral_pdev_pureGauge_chain
#print axioms MathIR.YM.BalabanStage12.condLaw5_cond_v
#print axioms MathIR.YM.BalabanStage12.stage12_bootstrap
