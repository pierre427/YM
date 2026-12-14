/-
  MathIR/YM/BalabanStage14PrescribedLocal.lean
  --------------------------------------------
  Bałaban programme, Stage 14 (bridge round 2, 2026-12-02).  Toolchain: the `math_ir` package's
  `leanprover/lean4:v4.32.0`, Mathlib.
  Imports (not edited): `BalabanStage12Bootstrap` (hence Stages 2–11) and
  `BalabanTypicalCoarseFieldCollarMarkovBridge` (for `BadColPlaq`).
  Report: `ym_bridge_round2/BALABAN_STAGE14_REPORT.md`.

  Goal: R1′ for a PRESCRIBED coarse field `v` (no averaging over `v`), uniformly in the torus
  size `N`: `P_{condLaw5 β v}(bad near q) ≤ η′`.

  Kernel-checked (axioms `propext, Classical.choice, Quot.sound` at most):
  A. (prescribed `v`, CLOSED for a symmetric class)  `HomSmall κ v`: `v` is a coarse gauge
     transform of a CONSTANT coarse field with values within `κ` of `1`.  `condLaw5 β (constV g)`
     is block-translation invariant (`lintegral_condLaw5_shW_const`), so Stage 11's global Gibbs
     bound transfers to every single plaquette: `E_v[pdev_p] ≤ curvBound d s β κ`
     (`lintegral_pdev_homSmall_le`), and `P_v(BadColPlaq q θ) ≤ collarCard·curvBound/θ`
     (`badColPlaq_homSmall_le`).  The class contains non-pure-gauge fields whose coarse
     plaquette is `≠ 1` at EVERY block (`homSmall_curved`).
  B. (ANY `v`, the local large-field step on an EXTERIOR-measurable good event)
     `specKV_tail_le` / `specKV_tail_le_lf`: the block kernel puts mass
     `≤ lfBound d s β θ θ₀ = exp(−β(θ − 2θ₀) + 64 d² s^d)(6√β)^{4 d s^d}` on `{T_q > θ}` whenever
     some block filling `a0` has `T_q(a0 ∪ e ∪ v) ≤ θ₀`.  `condLaw5_bigT_good_le`: integrated
     form on `extOf q ⁻¹' G`; `condLaw5_bigT_le`: the one-step recursion
     `P_v(T_q > θ) ≤ lfBound + P_v(ext ∉ G)` with the remainder kept SEPARATE;
     `mem_extGood_block_indep`: the good event does not see the block.  Concrete certificate:
     Stage 12's `BE ε q` with `LocSmall κ q v` (`Tloc_one_le_of_BE`).  Closure for `v ≡ 1`
     (`condLaw5_bigT_one_le`).  HEADLINE `stage14_prescribed_local`.
  The centred Haar ball and plaquette-perturbation lemmas are restated from the unmerged Stage 13
  module (`BalabanStage13TypicalLocal.lean`), which has no build artifact on this tree.

  classification: derived_lemma.  Classical.
  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - NO bound for an INHOMOGENEOUS prescribed `v`: part A uses block-translation invariance (up to
    a coarse gauge) and so avoids, rather than solves, obstruction (iii).
  - Part B leaves the exterior remainder `P_v(ext ∉ G)` open.  No shell recursion, contour sum or
    extension (filling) lemma is proved; the report explains why the naive recursion and the
    single-threshold contour argument do not close.
  - Part A's dependence on `κ` is linear (Lipschitz comparison), not the coarse curvature itself.
  - No region DLR for unions of blocks, no RG step, no UV stability, no mass gap.
  - Does NOT verify `src/mlx2/` inference runtime code (`scope: "mlx2_runtime"` is separate).
-/
import MathIR.YM.BalabanStage12Bootstrap
import MathIR.YM.BalabanTypicalCoarseFieldCollarMarkovBridge

set_option maxHeartbeats 1000000
set_option autoImplicit false

open scoped BigOperators ENNReal Matrix
open Finset Filter Topology
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.BalabanStage14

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
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar

variable {d s N : ℕ} [NeZero s] [NeZero N]

/-! ## Part A. Block-translation-invariant coarse fields (gauge orbits of constant fields) -/

/-- The constant coarse field with value `g μ` on every direction-`μ` coarse link. -/
def constV (g : Fin d → SU2) : Block d N × Fin d → SU2 := fun qμ => g qμ.2

theorem setAx_comb_shift_const (g : Fin d → SU2) (b : Block d N) (c : NT d s N → SU2) :
    shW b (setAx (constV g) (comb c)) = setAx (constV g) (comb fun n => c (shNT b n)) := by
  funext ℓ
  simp only [shW]
  by_cases hA : IsAx ℓ
  · obtain ⟨qμ, rfl⟩ := hA
    rw [setAx_axLink, axLink_shL, setAx_axLink]
    rfl
  · have hA' : ¬ IsAx (shL b ℓ) := fun h => hA ((isAx_shL b ℓ).mp h)
    rw [setAx_of_not _ _ hA, setAx_of_not _ _ hA']
    by_cases hT : IsTree ℓ
    · have hT' := (isTree_shL b ℓ).mpr hT
      rw [comb_tree _ hT, comb_tree _ hT']
    · have hT' : ¬ IsTree (shL b ℓ) := fun h => hT ((isTree_shL b ℓ).mp h)
      rw [comb_nt _ hT, comb_nt _ hT']
      rfl

/-- **Block-translation invariance of `condLaw5 β v` for a CONSTANT coarse field `v`.** -/
theorem lintegral_condLaw5_shW_const (β : ℝ) (g : Fin d → SU2) (b : Block d N)
    (F : (Link d s N → SU2) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ W, F (shW b W) ∂condLaw5 β (constV g) = ∫⁻ W, F W ∂condLaw5 β (constV g) := by
  rw [lintegral_condLaw5 β _ (fun W => F (shW b W)) (hF.comp (measurable_shW b)),
    lintegral_condLaw5 β _ F hF]
  congr 1
  set G : (NT d s N → SU2) → ℝ≥0∞ := fun c =>
    boltz β (setAx (constV g) (comb c)) * F (setAx (constV g) (comb c))
  have hG : Measurable G :=
    ((measurable_boltz β).comp ((measurable_setAx_const _).comp measurable_comb)).mul
      (hF.comp ((measurable_setAx_const _).comp measurable_comb))
  have hpt : ∀ c : NT d s N → SU2,
      boltz β (setAx (constV g) (comb c)) * F (shW b (setAx (constV g) (comb c))) =
        G (fun n => c (shNT b n)) := by
    intro c
    simp only [G]
    rw [← setAx_comb_shift_const, boltz, boltz, wilsonDev_shW]
  simp_rw [hpt]
  exact (measurePreserving_shNT b).lintegral_comp hG

theorem lintegral_pdev_orbit_const (β : ℝ) (g : Fin d → SU2) (x : Site d s N) {μ ν : Fin d}
    (hμν : μ < ν) :
    (N ^ d : ℝ≥0∞) * ∫⁻ W : Link d s N → SU2, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 β (constV g) ≤
      ∫⁻ W : Link d s N → SU2, ENNReal.ofReal (wilsonDev W) ∂condLaw5 β (constV g) := by
  have hm : Measurable fun W : Link d s N → SU2 => ENNReal.ofReal (pdev W x μ ν) :=
    ENNReal.measurable_ofReal.comp (continuous_pdev x μ ν).measurable
  have hb : ∀ b : Block d N, ∫⁻ W : Link d s N → SU2, ENNReal.ofReal (pdev W (x + tB b) μ ν)
      ∂condLaw5 β (constV g) =
      ∫⁻ W : Link d s N → SU2, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 β (constV g) := by
    intro b
    have := lintegral_condLaw5_shW_const β g b (fun W => ENNReal.ofReal (pdev W x μ ν)) hm
    simp only [pdev, plaqT_shW] at this
    exact this
  calc (N ^ d : ℝ≥0∞) * ∫⁻ W : Link d s N → SU2, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 β (constV g)
      = ∑ b : Block d N, ∫⁻ W : Link d s N → SU2, ENNReal.ofReal (pdev W (x + tB b) μ ν)
          ∂condLaw5 β (constV g) := by
        simp only [hb, Finset.sum_const, Finset.card_univ, card_block, nsmul_eq_mul]
        push_cast; ring
    _ = ∫⁻ W : Link d s N → SU2, ∑ b : Block d N, ENNReal.ofReal (pdev W (x + tB b) μ ν)
          ∂condLaw5 β (constV g) :=
        (lintegral_finsetSum _ fun b _ =>
          ENNReal.measurable_ofReal.comp (continuous_pdev _ μ ν).measurable).symm
    _ ≤ _ := by
        refine lintegral_mono fun W => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => pdev_nonneg W _ μ ν]
        exact ENNReal.ofReal_le_ofReal (orbit_pdev_le W x hμν)

/-- **ONE-PLAQUETTE MEAN BOUND FOR A PRESCRIBED CONSTANT COARSE FIELD, UNIFORM IN `N`.**
If every `g μ` is within chordal distance `κ` of `1`, then for every torus size, every base point
and every orientation, `E_{condLaw5 β (constV g)}[1 − ½ tr U_p] ≤ curvBound d s β κ`. -/
theorem lintegral_pdev_const_le {β κ : ℝ} (hβ : 1 ≤ β) (hκ : 0 ≤ κ) {g : Fin d → SU2}
    (hg : ∀ μ, qd (g μ) 1 ≤ κ) (x : Site d s N) (μ ν : Fin d) :
    ∫⁻ W : Link d s N → SU2, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 β (constV g) ≤
      ENNReal.ofReal (curvBound d s β κ) := by
  have key : ∀ μ ν : Fin d, μ < ν →
      ∫⁻ W : Link d s N → SU2, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 β (constV g) ≤
        ENNReal.ofReal (curvBound d s β κ) := by
    intro μ ν hμν
    have h1 := (lintegral_pdev_orbit_const (d := d) (s := s) (N := N) β g x hμν).trans
      (lintegral_wilsonDev_small (s := s) hβ hκ (v := constV g) fun qμ => hg qμ.2)
    have hN : (0 : ℝ) < (N : ℝ) ^ d := by have := NeZero.pos N; positivity
    have h3 : ENNReal.ofReal ((N : ℝ) ^ d * curvBound d s β κ) =
        (N ^ d : ℝ≥0∞) * ENNReal.ofReal (curvBound d s β κ) := by
      rw [ENNReal.ofReal_mul hN.le]; norm_cast
    have h4 := h1.trans h3.le
    have hN0 : (N ^ d : ℝ≥0∞) ≠ 0 := by
      have := NeZero.ne N; exact pow_ne_zero _ (by exact_mod_cast this)
    have hNt : (N ^ d : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top N)
    exact (ENNReal.mul_le_mul_iff_right hN0 hNt).mp h4
  rcases lt_trichotomy μ ν with h | h | h
  · exact key μ ν h
  · subst h; simp only [pdev_diag, ENNReal.ofReal_zero, lintegral_zero]; exact zero_le
  · have := key ν μ h
    simpa only [pdev_swap] using this

/-- **The explicit class**: coarse gauge transforms of constant coarse fields whose values are
within `κ` of `1`.  Every such field is block-translation invariant up to a coarse gauge (only
this direction is proved; the converse is not claimed: e.g. magnetic-translation-type fields,
whose block shifts are gauge transforms of themselves, may also be invariant up to gauge).  The
mechanism of Part A would extend to any `v` whose block shifts stay in its gauge orbit and which
is link-small up to gauge; that extension is not formalised.  The class lies inside
`SmallCoarse κ`. -/
def HomSmall (κ : ℝ) (v : Block d N × Fin d → SU2) : Prop :=
  ∃ (h : Block d N → SU2) (g : Fin d → SU2), (∀ μ, qd (g μ) 1 ≤ κ) ∧ v = cgauge h (constV g)

omit [NeZero N] in
theorem homSmall_smallCoarse {κ : ℝ} {v : Block d N × Fin d → SU2} (hv : HomSmall κ v) :
    SmallCoarse κ v := by
  obtain ⟨h, g, hg, rfl⟩ := hv
  exact ⟨h, constV g, fun qμ => hg qμ.2, rfl⟩

/-- **R1 FOR EVERY `v ∈ HomSmall κ`, UNIFORM IN `N`.** -/
theorem lintegral_pdev_homSmall_le {β κ : ℝ} (hβ : 1 ≤ β) (hκ : 0 ≤ κ)
    {v : Block d N × Fin d → SU2} (hv : HomSmall κ v) (x : Site d s N) (μ ν : Fin d) :
    ∫⁻ W : Link d s N → SU2, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 β v ≤
      ENNReal.ofReal (curvBound d s β κ) := by
  obtain ⟨h, g, hg, rfl⟩ := hv
  rw [lintegral_condLaw5_cgauge]
  simp_rw [MathIR.YM.BalabanStage11.pdev_gaugeT]
  exact lintegral_pdev_const_le hβ hκ hg x μ ν

omit [NeZero s] [NeZero N] in
theorem curvBound_nonneg {β κ : ℝ} (hβ : 1 ≤ β) (hκ : 0 ≤ κ) : 0 ≤ curvBound d s β κ := by
  unfold curvBound meanDevBound
  have : 0 ≤ Real.log (6 * Real.sqrt β) := Real.log_nonneg (by
    have : 1 ≤ Real.sqrt β := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hβ
    linarith)
  have : (0 : ℝ) < β := by linarith
  positivity

/-- **R1′ (plaquette form) FOR EVERY `v ∈ HomSmall κ`, UNIFORM IN `N`.**
`P_{condLaw5 β v}(BadColPlaq q θ) ≤ collarCard d s · curvBound d s β κ / θ`. -/
theorem badColPlaq_homSmall_le {β κ θ : ℝ} (hβ : 1 ≤ β) (hκ : 0 ≤ κ) (hθ : 0 < θ)
    {v : Block d N × Fin d → SU2} (hv : HomSmall κ v) (q : Block d N) :
    condLaw5 β v (MathIR.YM.BalabanTypicalCoarseFieldCollarMarkov.BadColPlaq d s N q θ) ≤
      ENNReal.ofReal (collarCard d s * (curvBound d s β κ / θ)) := by
  set μ := condLaw5 (d := d) (s := s) (N := N) β v
  set A : CIdx d s → Set (Link d s N → SU2) :=
    fun i => {W | θ < pdev W (siteI q i) i.2.2.2.2.1 i.2.2.2.2.2}
  have hAi : ∀ i, μ (A i) ≤ ENNReal.ofReal (curvBound d s β κ / θ) := by
    intro i
    have hf : AEMeasurable (fun W : Link d s N → SU2 =>
        ENNReal.ofReal (pdev W (siteI q i) i.2.2.2.2.1 i.2.2.2.2.2)) μ :=
      (ENNReal.measurable_ofReal.comp (continuous_pdev _ _ _).measurable).aemeasurable
    have hmk := meas_ge_le_lintegral_div hf (ε := ENNReal.ofReal θ)
      (ENNReal.ofReal_pos.mpr hθ).ne' ENNReal.ofReal_ne_top
    have hsub' : A i ⊆ {W | ENNReal.ofReal θ ≤
        ENNReal.ofReal (pdev W (siteI q i) i.2.2.2.2.1 i.2.2.2.2.2)} :=
      fun W hW => ENNReal.ofReal_le_ofReal (le_of_lt hW)
    refine (measure_mono hsub').trans (hmk.trans ?_)
    rw [ENNReal.ofReal_div_of_pos hθ]
    exact ENNReal.div_le_div_right (lintegral_pdev_homSmall_le hβ hκ hv _ _ _) _
  have heq : MathIR.YM.BalabanTypicalCoarseFieldCollarMarkov.BadColPlaq d s N q θ = ⋃ i, A i := rfl
  rw [heq]
  refine (measure_iUnion_fintype_le μ A).trans ?_
  refine (Finset.sum_le_sum fun i _ => hAi i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, card_CIdx, nsmul_eq_mul,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

/-! ### Non-vacuity: the class contains curved, non-pure-gauge fields for every `κ > 0` -/

/-- A small rotation about the second axis, `((1−t²)/(1+t²), 0, 2t/(1+t²), 0)`. -/
noncomputable def rotJ (t : ℝ) : SU2 :=
  ⟨(1 - t ^ 2) / (1 + t ^ 2), 0, 2 * t / (1 + t ^ 2), 0, by
    have : (0 : ℝ) < 1 + t ^ 2 := by positivity
    field_simp; ring⟩

theorem qd_rotJ_le {t : ℝ} (ht : 0 ≤ t) : qd (rotJ t) 1 ≤ 2 * t := by
  have hD : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hsq : qd (rotJ t) 1 ^ 2 = 4 * t ^ 2 / (1 + t ^ 2) := by
    rw [qd_sq]
    show ((1 - t ^ 2) / (1 + t ^ 2) - 1) ^ 2 + (0 - 0) ^ 2 + (2 * t / (1 + t ^ 2) - 0) ^ 2 +
      (0 - 0) ^ 2 = _
    field_simp; ring
  have hle : 4 * t ^ 2 / (1 + t ^ 2) ≤ 4 * t ^ 2 :=
    div_le_self (by positivity) (by nlinarith [sq_nonneg t])
  have h0 := qd_nonneg (rotJ t) 1
  nlinarith [hsq, hle]

/-- `rotT t` and `rotJ t` do not commute for `t > 0` (their product's `k`-component flips sign). -/
theorem rotT_rotJ_ne {t : ℝ} (ht : 0 < t) : SU2.mul (rotT t) (rotJ t) ≠ SU2.mul (rotJ t) (rotT t) := by
  intro h
  have h3 := congrArg SU2.a3 h
  simp only [SU2.mul, rotT, rotJ] at h3
  have hD : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have : 2 * t / (1 + t ^ 2) = 0 := by nlinarith [h3]
  rw [div_eq_zero_iff] at this
  rcases this with h1 | h1 <;> linarith

omit [NeZero N] in
theorem cplaq_const (g : Fin d → SU2) (q : Block d N) (μ ν : Fin d) :
    cplaq (constV g) q μ ν = SU2.mul (SU2.mul (SU2.mul (g μ) (g ν)) (SU2.inv (g μ))) (SU2.inv (g ν)) :=
  rfl

/-- The curved test field: `rotT(κ/2)` on direction `μ0`, `rotJ(κ/2)` on direction `μ1`. -/
noncomputable def gCurv (hd : 2 ≤ d) (κ : ℝ) : Fin d → SU2 := fun μ =>
  if μ = ⟨0, by omega⟩ then rotT (κ / 2) else if μ = ⟨1, by omega⟩ then rotJ (κ / 2) else SU2.one

omit [NeZero N] in
/-- **Non-vacuity.**  For `d ≥ 2` and every `κ > 0`: the constant field `gCurv` has every value
within `κ` of `1`; its coarse plaquette in the `(0,1)` plane is `≠ 1` at EVERY block; hence every
coarse gauge transform of it is in `HomSmall κ` and is NOT pure gauge. -/
theorem homSmall_curved (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) :
    (∀ μ, qd (gCurv hd κ μ) 1 ≤ κ) ∧
      (∀ q : Block d N, cplaq (constV (gCurv hd κ)) q ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ SU2.one) ∧
      (∀ h : Block d N → SU2, HomSmall κ (cgauge h (constV (gCurv hd κ))) ∧
        ¬ IsPureGauge (cgauge h (constV (gCurv hd κ))) ∧
        ∀ q : Block d N, cplaq (cgauge h (constV (gCurv hd κ))) q ⟨0, by omega⟩ ⟨1, by omega⟩ ≠
          SU2.one) := by
  have hk2 : 0 ≤ κ / 2 := by linarith
  have hsmall : ∀ μ, qd (gCurv hd κ μ) 1 ≤ κ := by
    intro μ
    simp only [gCurv]
    split_ifs
    · have := qd_rotT_le hk2; linarith
    · have := qd_rotJ_le hk2; linarith
    · show qd SU2.one SU2.one ≤ κ
      rw [qd_self]; exact hκ.le
  have h01 : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  have hcurv : ∀ q : Block d N, cplaq (constV (gCurv hd κ)) q ⟨0, by omega⟩ ⟨1, by omega⟩ ≠
      SU2.one := by
    intro q hc
    rw [cplaq_const] at hc
    have g0 : gCurv hd κ ⟨0, by omega⟩ = rotT (κ / 2) := by simp [gCurv]
    have g1 : gCurv hd κ ⟨1, by omega⟩ = rotJ (κ / 2) := by simp [gCurv, h01]
    rw [g0, g1] at hc
    apply rotT_rotJ_ne (t := κ / 2) (by linarith)
    simp only [← SU2Haar.mul_def, ← SU2Haar.inv_def, ← SU2Haar.one_def] at hc ⊢
    have := congrArg (· * rotJ (κ / 2) * rotT (κ / 2)) hc
    simp only [one_mul] at this
    rw [← this]; group
  refine ⟨hsmall, hcurv, fun h => ⟨⟨h, gCurv hd κ, hsmall, rfl⟩, ?_, ?_⟩⟩
  · intro hp
    apply hcurv 0
    have h1 := cplaq_pureGauge hp 0 ⟨0, by omega⟩ ⟨1, by omega⟩
    rw [cplaq_cgauge] at h1
    simp only [← SU2Haar.mul_def, ← SU2Haar.inv_def, ← SU2Haar.one_def] at h1 ⊢
    set c := cplaq (constV (gCurv hd κ)) (0 : Block d N) ⟨0, by omega⟩ ⟨1, by omega⟩
    calc c = (h 0)⁻¹ * (h 0 * c * (h 0)⁻¹) * h 0 := by group
      _ = (h 0)⁻¹ * 1 * h 0 := by rw [h1]
      _ = 1 := by group
  · intro q hc
    apply hcurv q
    rw [cplaq_cgauge] at hc
    simp only [← SU2Haar.mul_def, ← SU2Haar.inv_def, ← SU2Haar.one_def] at hc ⊢
    set c := cplaq (constV (gCurv hd κ)) q ⟨0, by omega⟩ ⟨1, by omega⟩
    calc c = (h q)⁻¹ * (h q * c * (h q)⁻¹) * h q := by group
      _ = (h q)⁻¹ * 1 * h q := by rw [hc]
      _ = 1 := by group

/-! ## Part B. The local large-field step for a GENERAL coarse field, on an exterior event

Centred Haar ball and plaquette perturbation: restated from the (unmerged) Stage 13 module
`BalabanStage13TypicalLocal.lean` (same statements and proofs), since that module has no build
artifact on this tree. -/

/-- Left translation of a block configuration by `a0⁻¹`. -/
noncomputable def shiftInv {q : Block d N} (a0 : BL d s N q → SU2) (a : BL d s N q → SU2) :
    BL d s N q → SU2 := fun c => (a0 c)⁻¹ * a c

theorem measurePreserving_shiftInv {q : Block d N} (a0 : BL d s N q → SU2) :
    MeasurePreserving (shiftInv a0) (prodHaar (BL d s N q)) (prodHaar (BL d s N q)) :=
  measurePreserving_pi (fun _ => su2Haar) (fun _ => su2Haar)
    (fun c => measurePreserving_mul_left (a0 c)⁻¹)

/-- The Haar ball of radius `δ` centred at the block configuration `a0`. -/
def nearBall {q : Block d N} (a0 : BL d s N q → SU2) (δ : ℝ) : Set (BL d s N q → SU2) :=
  shiftInv a0 ⁻¹' MathIR.YM.BalabanSmallFieldHaarBallVolume.configBall (BL d s N q) δ

theorem measurableSet_nearBall {q : Block d N} (a0 : BL d s N q → SU2) (δ : ℝ) :
    MeasurableSet (nearBall a0 δ) :=
  (measurePreserving_shiftInv a0).measurable
    (MathIR.YM.BalabanSmallFieldHaarBallVolume.measurableSet_configBall _ δ)

theorem mem_nearBall {q : Block d N} (a0 : BL d s N q → SU2) {δ : ℝ} (hδ : 0 ≤ δ)
    (a : BL d s N q → SU2) : a ∈ nearBall a0 δ ↔ ∀ c, qd (a c) (a0 c) ≤ δ := by
  open MathIR.YM.BalabanSmallFieldHaarBallVolume in
  simp only [nearBall, Set.mem_preimage, mem_configBall_iff, mem_su2Ball_iff, su2DistSq_one_eq,
    shiftInv]
  refine forall_congr' fun c => ?_
  have heq : qd ((a0 c)⁻¹ * a c) SU2.one = qd (a c) (a0 c) := by
    rw [← qd_mul_left (a c) (a0 c) (a0 c)⁻¹, BalabanStage4Regularity.mul_def,
      BalabanStage4Regularity.mul_def, inv_mul_cancel, BalabanStage4Regularity.one_def]
  rw [heq]
  exact pow_le_pow_iff_left₀ (qd_nonneg _ _) hδ (by norm_num)

open MathIR.YM.BalabanSmallFieldHaarBallVolume in
theorem prodHaar_nearBall_ge {q : Block d N} (a0 : BL d s N q → SU2) {δ : ℝ} (hδ : 0 < δ) :
    (1 / ((Nat.ceil (4 / δ) + 1 : ℝ) ^ 4)) ^ Fintype.card (BL d s N q) ≤
      (prodHaar (BL d s N q) (nearBall a0 δ)).toReal := by
  rw [nearBall, (measurePreserving_shiftInv a0).measure_preimage
    (measurableSet_configBall _ δ).nullMeasurableSet]
  exact prodHaar_configBall_ge _ hδ

/-- Plaquette perturbation: block links within `δ` of `a0` ⇒ the local action at most doubles,
up to `16δ²` per touching plaquette. -/
theorem Tloc_mergeV_near {δ : ℝ} (hδ : 0 ≤ δ) (v : Block d N × Fin d → SU2) (q : Block d N)
    (e : EL d s N q → SU2) (a a0 : BL d s N q → SU2) (ha : ∀ c, qd (a c) (a0 c) ≤ δ) :
    Tloc q (mergeV v q a e) ≤
      2 * Tloc q (mergeV v q a0 e) + 16 * δ ^ 2 * (4 * d * Fintype.card (BL d s N q)) := by
  set W := mergeV v q a e with hWdef
  set W0 := mergeV v q a0 e with hW0def
  have hl : ∀ ℓ, qd (W ℓ) (W0 ℓ) ≤ δ := by
    intro ℓ
    by_cases hk : ℓ ∈ Bset d s N q
    · simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [hWdef, hW0def, mergeV_block v q a e ⟨⟨⟨ℓ, hk.1.1⟩, hk.1.2⟩, hk.2⟩,
        mergeV_block v q a0 e ⟨⟨⟨ℓ, hk.1.1⟩, hk.1.2⟩, hk.2⟩]
      exact ha _
    · rw [hWdef, hW0def, mergeV_off v q a a0 e ℓ hk, qd_self]; exact hδ
  have hterm : ∀ x μ ν, (1 - SU2.halfTr (plaqT W x μ ν)) ≤
      2 * (1 - SU2.halfTr (plaqT W0 x μ ν)) + 16 * δ ^ 2 := by
    intro x μ ν
    have hp := MathIR.YM.BalabanStage11.qd_plaqT_le W W0 hl x μ ν
    have htri := qd_triangle (plaqT W x μ ν) (plaqT W0 x μ ν) SU2.one
    have hA := qd_one_sq (plaqT W x μ ν)
    have hB := qd_one_sq (plaqT W0 x μ ν)
    have hA0 := qd_nonneg (plaqT W x μ ν) SU2.one
    have hB0 := qd_nonneg (plaqT W0 x μ ν) SU2.one
    simp only [chord] at hA hB
    simp only [SU2.halfTr]
    have h1 : qd (plaqT W x μ ν) SU2.one ≤ qd (plaqT W0 x μ ν) SU2.one + 4 * δ := by linarith
    have h2 := pow_le_pow_left₀ hA0 h1 2
    nlinarith [sq_nonneg (qd (plaqT W0 x μ ν) SU2.one - 4 * δ)]
  have h := sum_touch_le (Bset d s N q)
    (fun x μ ν => if Tch q x μ ν then (if μ < ν then
      (1 - SU2.halfTr (plaqT W x μ ν)) - 2 * (1 - SU2.halfTr (plaqT W0 x μ ν)) else 0) else 0)
    (M := 16 * δ ^ 2) (by positivity) (fun x μ ν => by
      by_cases hT : Tch q x μ ν
      · simp only [if_pos hT]
        split_ifs
        · linarith [hterm x μ ν]
        · positivity
      · simp only [if_neg hT]; positivity)
    (fun x μ ν hk => by
      have hT : ¬ Tch q x μ ν := fun ⟨k, hk'⟩ => hk k hk'
      simp only [if_neg hT])
  rw [card_Bset] at h
  have hsplit : Tloc q W - 2 * Tloc q W0 =
      ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d, (if Tch q x μ ν then (if μ < ν then
        (1 - SU2.halfTr (plaqT W x μ ν)) - 2 * (1 - SU2.halfTr (plaqT W0 x μ ν)) else 0) else 0) := by
    simp only [Tloc, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun ν _ => ?_
    split_ifs <;> ring
  linarith

/-- **LOCAL LARGE-FIELD TAIL OF THE BLOCK KERNEL, ANY coarse field `v`, ANY exterior `e`.**
For every block configuration `a0` (the certificate), every `δ > 0`, `β ≥ 0`, `θ`:
`γ^v_q(e){T_q > θ} ≤ exp(−β(θ − 2T_q(a0 ∪ e ∪ v) − 16δ²·4d|q|)) · (⌈4/δ⌉+1)^{4|q|}`.
Numerator: `e^{−βT} ≤ e^{−βθ}` on the event; denominator: the Haar ball centred at `a0`. -/
theorem specKV_tail_le {β δ θ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) (v : Block d N × Fin d → SU2)
    (q : Block d N) (e : EL d s N q → SU2) (a0 : BL d s N q → SU2) :
    specKV β v q e {a | θ < Tloc q (mergeV v q a e)} ≤
      ENNReal.ofReal (Real.exp (-(β * (θ - (2 * Tloc q (mergeV v q a0 e) +
          16 * δ ^ 2 * (4 * d * Fintype.card (BL d s N q)))))) *
        ((Nat.ceil (4 / δ) + 1 : ℝ) ^ 4) ^ Fintype.card (BL d s N q)) := by
  set μ := prodHaar (BL d s N q) with hμ
  set n := Fintype.card (BL d s N q) with hn
  set Mb : ℝ := 2 * Tloc q (mergeV v q a0 e) + 16 * δ ^ 2 * (4 * d * (n : ℝ)) with hMb
  set X : ℝ := (Nat.ceil (4 / δ) + 1 : ℝ) with hX
  set T : (BL d s N q → SU2) → ℝ := fun a => Tloc q (mergeV v q a e) with hT
  have hTm : Measurable T := (continuous_Tloc q).measurable.comp (measurable_mergeV_left v q e)
  set f : (BL d s N q → SU2) → ℝ≥0∞ := fun a => ENNReal.ofReal (Real.exp (-(β * T a))) with hf
  have hfm : Measurable f :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hTm.const_mul β).neg)
  set S := {a : BL d s N q → SU2 | θ < T a} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_const hTm
  have hX1 : (1 : ℝ) ≤ X := by
    have : (0 : ℝ) ≤ Nat.ceil (4 / δ) := Nat.cast_nonneg _
    rw [hX]; linarith
  set V : ℝ := (1 / X ^ 4) ^ n with hV
  have hVpos : 0 < V := by positivity
  -- numerator
  have hnum : ∫⁻ a in S, f a ∂μ ≤ ENNReal.ofReal (Real.exp (-(β * θ))) := by
    calc ∫⁻ a in S, f a ∂μ ≤ ∫⁻ _ in S, ENNReal.ofReal (Real.exp (-(β * θ))) ∂μ := by
          refine setLIntegral_mono measurable_const fun a ha => ?_
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have : θ < T a := ha
          nlinarith
      _ = ENNReal.ofReal (Real.exp (-(β * θ))) * μ S := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (Real.exp (-(β * θ))) * 1 := by gcongr; exact prob_le_one
      _ = _ := mul_one _
  -- denominator
  have hball : ENNReal.ofReal V ≤ μ (nearBall a0 δ) := by
    have h := prodHaar_nearBall_ge (d := d) (s := s) (N := N) a0 hδ
    calc ENNReal.ofReal V ≤ ENNReal.ofReal (μ (nearBall a0 δ)).toReal := ENNReal.ofReal_le_ofReal h
      _ = _ := ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hden : ENNReal.ofReal (Real.exp (-(β * Mb))) * ENNReal.ofReal V ≤ ∫⁻ a, f a ∂μ := by
    calc ENNReal.ofReal (Real.exp (-(β * Mb))) * ENNReal.ofReal V
        ≤ ENNReal.ofReal (Real.exp (-(β * Mb))) * μ (nearBall a0 δ) := by gcongr
      _ = ∫⁻ a, (nearBall a0 δ).indicator (fun _ => ENNReal.ofReal (Real.exp (-(β * Mb)))) a ∂μ :=
          (lintegral_indicator_const (measurableSet_nearBall a0 δ) _).symm
      _ ≤ ∫⁻ a, f a ∂μ := by
          refine lintegral_mono fun a => ?_
          by_cases ha : a ∈ nearBall a0 δ
          · rw [Set.indicator_of_mem ha]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
            have hlink := (mem_nearBall a0 hδ.le a).mp ha
            have h2 : T a ≤ Mb := Tloc_mergeV_near hδ.le v q e a a0 hlink
            nlinarith
          · rw [Set.indicator_of_notMem ha]; exact zero_le
  have hLpos : 0 < Real.exp (-(β * Mb)) * V := mul_pos (Real.exp_pos _) hVpos
  have hL : ENNReal.ofReal (Real.exp (-(β * Mb)) * V) ≤ ∫⁻ a, f a ∂μ := by
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]; exact hden
  -- assemble
  have hK : specKV β v q e S = (∫⁻ a, f a ∂μ)⁻¹ * ∫⁻ a in S, f a ∂μ := by
    rw [specKV_eq_Tloc, Measure.smul_apply, withDensity_apply _ hSm, smul_eq_mul]
  rw [hK]
  calc (∫⁻ a, f a ∂μ)⁻¹ * ∫⁻ a in S, f a ∂μ
      ≤ (ENNReal.ofReal (Real.exp (-(β * Mb)) * V))⁻¹ * ENNReal.ofReal (Real.exp (-(β * θ))) :=
        mul_le_mul' (ENNReal.inv_le_inv.mpr hL) hnum
    _ = ENNReal.ofReal ((Real.exp (-(β * Mb)) * V)⁻¹ * Real.exp (-(β * θ))) := by
        rw [ENNReal.ofReal_mul (inv_pos.mpr hLpos).le, ENNReal.ofReal_inv_of_pos hLpos]
    _ = _ := by
        congr 1
        have hV' : V⁻¹ = (X ^ 4) ^ n := by rw [hV, one_div, inv_pow, inv_inv]
        have he : Real.exp (-(β * (θ - Mb))) = Real.exp (-(β * θ)) * (Real.exp (-(β * Mb)))⁻¹ := by
          rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
        rw [mul_inv, hV', he]; ring

/-- **The explicit N-free large-field constant** (`δ = β^{−1/2}`):
`lfBound d s β θ θ₀ = exp(−β(θ − 2θ₀) + 64 d² s^d) · (6√β)^{4 d s^d}`. -/
noncomputable def lfBound (d s : ℕ) (β θ θ₀ : ℝ) : ℝ :=
  Real.exp (-(β * (θ - 2 * θ₀)) + 64 * (d : ℝ) ^ 2 * (s : ℝ) ^ d) *
    (6 * Real.sqrt β) ^ (4 * d * s ^ d)

/-- **The tail bound with the explicit constant**: any certificate `a0` with
`T_q(a0 ∪ e ∪ v) ≤ θ₀` gives `γ^v_q(e){T_q > θ} ≤ lfBound d s β θ θ₀`, uniformly in `N`. -/
theorem specKV_tail_le_lf {β θ θ₀ : ℝ} (hβ : 1 ≤ β) (v : Block d N × Fin d → SU2)
    (q : Block d N) (e : EL d s N q → SU2) (a0 : BL d s N q → SU2)
    (ha0 : Tloc q (mergeV v q a0 e) ≤ θ₀) :
    specKV β v q e {a | θ < Tloc q (mergeV v q a e)} ≤ ENNReal.ofReal (lfBound d s β θ θ₀) := by
  have hβ0 : 0 < β := by linarith
  have hsq : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
  have hsq1 : 1 ≤ Real.sqrt β := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hβ
  have hδ : 0 < 1 / Real.sqrt β := one_div_pos.mpr hsq
  refine (specKV_tail_le hβ0.le hδ v q e a0 (θ := θ)).trans (ENNReal.ofReal_le_ofReal ?_)
  set n := Fintype.card (BL d s N q) with hn
  have hnR : (n : ℝ) ≤ d * (s : ℝ) ^ d := card_BL_le q
  have hnN : n ≤ d * s ^ d := card_BL_le_nat q
  have e2 : 4 / (1 / Real.sqrt β) = 4 * Real.sqrt β := by field_simp
  rw [e2]
  set X : ℝ := Nat.ceil (4 * Real.sqrt β) + 1 with hX
  have hX1 : 1 ≤ X := by
    have : (0 : ℝ) ≤ Nat.ceil (4 * Real.sqrt β) := Nat.cast_nonneg _
    linarith
  have hX6 : X ≤ 6 * Real.sqrt β := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * Real.sqrt β by positivity)
    linarith
  have hδ2 : (1 / Real.sqrt β) ^ 2 = 1 / β := by rw [div_pow, Real.sq_sqrt hβ0.le, one_pow]
  -- exponent
  have hexp : -(β * (θ - (2 * Tloc q (mergeV v q a0 e) +
      16 * (1 / Real.sqrt β) ^ 2 * (4 * d * (n : ℝ))))) ≤
      -(β * (θ - 2 * θ₀)) + 64 * (d : ℝ) ^ 2 * (s : ℝ) ^ d := by
    rw [hδ2]
    have k1 : β * (16 * (1 / β) * (4 * d * (n : ℝ))) = 64 * d * (n : ℝ) := by field_simp; ring
    have k2 : 64 * (d : ℝ) * (n : ℝ) ≤ 64 * (d : ℝ) ^ 2 * (s : ℝ) ^ d := by
      have := mul_le_mul_of_nonneg_left hnR (show (0 : ℝ) ≤ 64 * d by positivity)
      nlinarith
    nlinarith
  have hpow : (X ^ 4) ^ n ≤ (6 * Real.sqrt β) ^ (4 * d * s ^ d) := by
    rw [← pow_mul]
    calc X ^ (4 * n) ≤ (6 * Real.sqrt β) ^ (4 * n) :=
          pow_le_pow_left₀ (by linarith) hX6 _
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by
          have : 4 * n ≤ 4 * (d * s ^ d) := Nat.mul_le_mul_left 4 hnN
          calc 4 * n ≤ 4 * (d * s ^ d) := this
            _ = 4 * d * s ^ d := by ring)
  unfold lfBound
  exact mul_le_mul (Real.exp_le_exp.mpr hexp) hpow (by positivity) (Real.exp_pos _).le

/-- The local-action event `{T_q > θ}` (it contains every configuration in which some plaquette
touching `q` deviates by more than `θ`). -/
def BigT (q : Block d N) (θ : ℝ) : Set (Link d s N → SU2) := {W | θ < Tloc q W}

theorem measurableSet_bigT (q : Block d N) (θ : ℝ) : MeasurableSet (BigT (s := s) q θ) :=
  measurableSet_lt measurable_const (continuous_Tloc q).measurable

/-- **From `BadColPlaq` to `BigT`.**  `BadColPlaq q θ` ranges over the collar plaquettes of the
`3^d` blocks around `q`, not only over plaquettes touching `q`.  Each bad collar plaquette either
touches SOME block `q'` (has a free link in `q'`), and then `T_{q'} > θ` (same threshold, since
`pdev_p ≤ T_{q'}` for `p` touching `q'`), or it has NO free link at all (its deviation is then a
deterministic function of the coarse field, not controlled by Part B). -/
theorem badColPlaq_subset_bigT (q : Block d N) (θ : ℝ) {W : Link d s N → SU2}
    (hW : W ∈ MathIR.YM.BalabanTypicalCoarseFieldCollarMarkov.BadColPlaq d s N q θ) :
    ∃ i : CIdx d s,
      (∃ q' : Block d N, Tch q' (siteI q i) i.2.2.2.2.1 i.2.2.2.2.2 ∧ W ∈ BigT (s := s) q' θ) ∨
      ((∀ q' : Block d N, ¬ Tch q' (siteI q i) i.2.2.2.2.1 i.2.2.2.2.2) ∧
        θ < pdev W (siteI q i) i.2.2.2.2.1 i.2.2.2.2.2) := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hW
  refine ⟨i, ?_⟩
  by_cases h : ∃ q' : Block d N, Tch q' (siteI q i) i.2.2.2.2.1 i.2.2.2.2.2
  · obtain ⟨q', hT⟩ := h
    exact Or.inl ⟨q', hT, lt_of_lt_of_le hi (halfTr_le_Tloc q' W _ _ _ hT)⟩
  · exact Or.inr ⟨fun q' hq' => h ⟨q', hq'⟩, hi⟩

/-- **EXTERIOR-MEASURABILITY.**  The good event `extOf q ⁻¹' G` does not see the block: changing
the block configuration never changes membership.  So it cannot contain the observable. -/
theorem mem_extGood_block_indep (v : Block d N × Fin d → SU2) (q : Block d N)
    (G : Set (EL d s N q → SU2)) (a a' : BL d s N q → SU2) (e : EL d s N q → SU2) :
    mergeV v q a e ∈ extOf q ⁻¹' G ↔ mergeV v q a' e ∈ extOf q ⁻¹' G := by
  simp only [Set.mem_preimage, extOf_mergeV]

/-- **(PROVED) LOCAL LARGE-FIELD BOUND ON AN EXTERIOR-MEASURABLE GOOD EVENT, ANY `v`, ANY `N`.**
Let `G` be a measurable set of exteriors of block `q` on which a block filling of local action
`≤ θ₀` exists (a frustration certificate).  Then
`P_v(T_q > θ, ext ∈ G) ≤ lfBound d s β θ θ₀ · P_v(ext ∈ G)`. -/
theorem condLaw5_bigT_good_le {β θ θ₀ : ℝ} (hβ : 1 ≤ β) (v : Block d N × Fin d → SU2)
    (q : Block d N) {G : Set (EL d s N q → SU2)} (hG : MeasurableSet G)
    (hcert : ∀ e ∈ G, ∃ a0 : BL d s N q → SU2, Tloc q (mergeV v q a0 e) ≤ θ₀) :
    condLaw5 β v (BigT (s := s) q θ ∩ extOf q ⁻¹' G) ≤
      ENNReal.ofReal (lfBound d s β θ θ₀) * condLaw5 β v (extOf q ⁻¹' G) := by
  set E := BigT (s := s) q θ ∩ extOf q ⁻¹' G
  have hGm : MeasurableSet (extOf (s := s) q ⁻¹' G) := measurable_extOf q hG
  have hEm : MeasurableSet E := (measurableSet_bigT q θ).inter hGm
  have hF : Measurable (E.indicator (1 : (Link d s N → SU2) → ℝ≥0∞)) := measurable_one.indicator hEm
  rw [← lintegral_indicator_one hEm, condLaw5_DLR_v β v q _ hF,
    ← lintegral_indicator_const hGm]
  refine lintegral_mono fun W => ?_
  by_cases hW : extOf q W ∈ G
  · rw [Set.indicator_of_mem (show W ∈ extOf q ⁻¹' G from hW)]
    obtain ⟨a0, ha0⟩ := hcert _ hW
    have hpt : ∀ a, E.indicator (1 : (Link d s N → SU2) → ℝ≥0∞) (mergeV v q a (extOf q W)) ≤
        {a | θ < Tloc q (mergeV v q a (extOf q W))}.indicator 1 a := by
      intro a
      by_cases ha : θ < Tloc q (mergeV v q a (extOf q W))
      · rw [Set.indicator_of_mem (show a ∈ {a | θ < Tloc q (mergeV v q a (extOf q W))} from ha)]
        exact Set.indicator_le_self' (fun _ _ => zero_le) _
      · have : mergeV v q a (extOf q W) ∉ E := fun h => ha h.1
        rw [Set.indicator_of_notMem this]; exact zero_le
    refine (lintegral_mono hpt).trans ?_
    have hSm : MeasurableSet {a : BL d s N q → SU2 | θ < Tloc q (mergeV v q a (extOf q W))} :=
      measurableSet_lt measurable_const
        ((continuous_Tloc q).measurable.comp (measurable_mergeV_left v q _))
    rw [lintegral_indicator_one hSm]
    exact specKV_tail_le_lf hβ v q _ a0 ha0
  · rw [Set.indicator_of_notMem (show W ∉ extOf q ⁻¹' G from hW)]
    have : ∀ a, mergeV v q a (extOf q W) ∉ E := fun a h => hW (by
      have := h.2; simpa [Set.mem_preimage, extOf_mergeV] using this)
    simp only [Set.indicator_of_notMem (this _), lintegral_zero, le_refl]

/-- **The one-step recursion** (what the proved bound gives, with the remainder kept separate):
`P_v(T_q > θ) ≤ lfBound d s β θ θ₀ + P_v(ext ∉ G)`. -/
theorem condLaw5_bigT_le {β θ θ₀ : ℝ} (hβ : 1 ≤ β) (v : Block d N × Fin d → SU2)
    (q : Block d N) {G : Set (EL d s N q → SU2)} (hG : MeasurableSet G)
    (hcert : ∀ e ∈ G, ∃ a0 : BL d s N q → SU2, Tloc q (mergeV v q a0 e) ≤ θ₀) :
    condLaw5 β v (BigT (s := s) q θ) ≤
      ENNReal.ofReal (lfBound d s β θ θ₀) + condLaw5 β v (extOf q ⁻¹' Gᶜ) := by
  set B := extOf (s := s) q ⁻¹' G
  have hsplit : BigT (s := s) q θ ⊆ (BigT (s := s) q θ ∩ B) ∪ extOf q ⁻¹' Gᶜ := by
    intro W hW
    by_cases hB : W ∈ B
    · exact Or.inl ⟨hW, hB⟩
    · exact Or.inr hB
  refine (measure_mono hsplit).trans ((measure_union_le _ _).trans ?_)
  gcongr
  refine (condLaw5_bigT_good_le hβ v q hG hcert).trans ?_
  calc ENNReal.ofReal (lfBound d s β θ θ₀) * condLaw5 β v B
      ≤ ENNReal.ofReal (lfBound d s β θ θ₀) * 1 := by gcongr; exact prob_le_one
    _ = _ := mul_one _

/-- The same with the remainder routed through ANY event `R` that contains the bad exterior
(for instance a shell-plaquette event, via a deterministic regularity hypothesis `hReg`). -/
theorem condLaw5_bigT_le_of_reg {β θ θ₀ : ℝ} (hβ : 1 ≤ β) (v : Block d N × Fin d → SU2)
    (q : Block d N) {G : Set (EL d s N q → SU2)} (hG : MeasurableSet G)
    (hcert : ∀ e ∈ G, ∃ a0 : BL d s N q → SU2, Tloc q (mergeV v q a0 e) ≤ θ₀)
    (R : Set (Link d s N → SU2)) (hReg : ∀ W, extOf q W ∉ G → W ∈ R) :
    condLaw5 β v (BigT (s := s) q θ) ≤ ENNReal.ofReal (lfBound d s β θ θ₀) + condLaw5 β v R := by
  refine (condLaw5_bigT_le hβ v q hG hcert).trans ?_
  gcongr
  exact fun W hW => hReg W hW

/-- Trivial per-`v` mean bound (restated locally from the unmerged Stage 13 module, for the
`{T_q > θ}` event): `E_v[pdev_p] ≤ θ + 2 P_v(T_q > θ)` for every plaquette touching `q`. -/
theorem lintegral_pdev_le_bigT (β θ : ℝ) (v : Block d N × Fin d → SU2)
    (q : Block d N) {x : Site d s N} {μ ν : Fin d} (hT : Tch q x μ ν) :
    ∫⁻ W, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 β v ≤
      ENNReal.ofReal θ + 2 * condLaw5 β v (BigT (s := s) q θ) := by
  set B := BigT (s := s) q θ
  have hBm : MeasurableSet B := measurableSet_bigT q θ
  have hpt : ∀ W : Link d s N → SU2, ENNReal.ofReal (pdev W x μ ν) ≤
      Bᶜ.indicator (fun _ => ENNReal.ofReal θ) W + B.indicator (fun _ => (2 : ℝ≥0∞)) W := by
    intro W
    by_cases hW : W ∈ B
    · rw [Set.indicator_of_mem hW, Set.indicator_of_notMem (show W ∉ Bᶜ from fun h => h hW),
        zero_add]
      calc ENNReal.ofReal (pdev W x μ ν) ≤ ENNReal.ofReal 2 :=
            ENNReal.ofReal_le_ofReal (pdev_le_two W x μ ν)
        _ = 2 := by simp
    · rw [Set.indicator_of_notMem hW, Set.indicator_of_mem (show W ∈ Bᶜ from hW), add_zero]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : pdev W x μ ν ≤ Tloc q W := halfTr_le_Tloc q W x μ ν hT
      have h2 : ¬ θ < Tloc q W := hW
      linarith
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left (measurable_const.indicator hBm.compl),
    lintegral_indicator_const hBm.compl, lintegral_indicator_const hBm]
  gcongr
  calc ENNReal.ofReal θ * condLaw5 β v Bᶜ ≤ ENNReal.ofReal θ * 1 := by gcongr; exact prob_le_one
    _ = _ := mul_one _

/-- **Mean bound for a prescribed `v` with the remainder kept separate**:
`E_v[pdev_p] ≤ θ + 2·lfBound(β, θ, θ₀) + 2·P_v(ext ∉ G)`. -/
theorem lintegral_pdev_le_good {β θ θ₀ : ℝ} (hβ : 1 ≤ β) (v : Block d N × Fin d → SU2)
    (q : Block d N) {G : Set (EL d s N q → SU2)} (hG : MeasurableSet G)
    (hcert : ∀ e ∈ G, ∃ a0 : BL d s N q → SU2, Tloc q (mergeV v q a0 e) ≤ θ₀)
    {x : Site d s N} {μ ν : Fin d} (hT : Tch q x μ ν) :
    ∫⁻ W, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 β v ≤
      ENNReal.ofReal θ + 2 * (ENNReal.ofReal (lfBound d s β θ θ₀) +
        condLaw5 β v (extOf q ⁻¹' Gᶜ)) := by
  refine (lintegral_pdev_le_bigT β θ v q hT).trans ?_
  gcongr
  exact condLaw5_bigT_le hβ v q hG hcert

/-! ### The concrete exterior event: Stage 12's `BE ε q` with `LocSmall κ q v` -/

/-- The certified frustration on `BE ε q` for a `κ`-locally-small `v`: `32 d² s^d (κ+ε)²`. -/
noncomputable def thetaBE (d s : ℕ) (κ ε : ℝ) : ℝ := 32 * (d : ℝ) ^ 2 * (s : ℝ) ^ d * (κ + ε) ^ 2

/-- On `BE ε q` with `LocSmall κ q v`, the trivial filling `a0 ≡ 1` has `T_q ≤ thetaBE`.
NOT gauge-covariant: a `HomSmall` field `cgauge h (constV g)` with a large coarse gauge `h` fails
`LocSmall`, and no gauge-adjusted certificate (cf. Stage 12's `goodSetG`) is provided here. -/
theorem Tloc_one_le_of_BE {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 ≤ ε) {q : Block d N}
    {v : Block d N × Fin d → SU2} (hv : LocSmall (s := s) κ q v) {e : EL d s N q → SU2}
    (he : e ∈ BE ε q) : Tloc q (mergeV v q (fun _ => 1) e) ≤ thetaBE d s κ ε := by
  have h := Tloc_le_ball (δ := 0) le_rfl (by linarith) v q e (fun _ => 1)
    (fun c => by
      show qd (1 : SU2) SU2.one ≤ 0
      rw [BalabanStage4Regularity.one_def, qd_self])
    (fun ℓ hℓ hB => qd_touch_le hκ hε hv he _ ℓ hℓ hB)
  have hn : (Fintype.card (BL d s N q) : ℝ) ≤ d * (s : ℝ) ^ d := card_BL_le q
  refine h.trans ?_
  unfold thetaBE
  have : 0 ≤ (κ + ε) ^ 2 := sq_nonneg _
  rw [zero_add]
  have k := mul_le_mul_of_nonneg_left hn (show (0 : ℝ) ≤ 8 * (κ + ε) ^ 2 * (4 * d) by positivity)
  nlinarith [k]

/-- **The local large-field step on Stage 12's good event**, any `κ`-locally-small `v`, any `N`:
`P_v(T_q > θ, W ∈ goodSet ε q) ≤ lfBound(β, θ, thetaBE κ ε) · P_v(goodSet ε q)`. -/
theorem condLaw5_bigT_goodSet_le {β θ κ ε : ℝ} (hβ : 1 ≤ β) (hκ : 0 ≤ κ) (hε : 0 ≤ ε)
    {q : Block d N} {v : Block d N × Fin d → SU2} (hv : LocSmall (s := s) κ q v) :
    condLaw5 β v (BigT (s := s) q θ ∩ goodSet (s := s) ε q) ≤
      ENNReal.ofReal (lfBound d s β θ (thetaBE d s κ ε)) * condLaw5 β v (goodSet (s := s) ε q) :=
  condLaw5_bigT_good_le hβ v q (measurableSet_BE ε q)
    fun _ he => ⟨fun _ => 1, Tloc_one_le_of_BE hκ hε hv he⟩

/-- **Closure in the pure-gauge case** (non-vacuity of the chain: there the exterior remainder is
controlled by Stage 10/12's translation-averaged estimate): for `v ≡ 1`,
`P(T_q > θ) ≤ lfBound(β, θ, thetaBE 0 ε) + etaCol(β, p)`, `ε = √(6 s²p²/β)`, every `N`. -/
theorem condLaw5_bigT_one_le (hs : 2 ≤ s) (hd : 2 ≤ d) {β p θ : ℝ} (hβ : 1 ≤ β) (hp : 0 < p)
    (hsp : (s : ℝ) ^ 2 * p ^ 2 ≤ β) (q : Block d N) :
    (condLaw5 β (fun _ => 1) (BigT (s := s) q θ)).toReal ≤
      lfBound d s β θ (thetaBE d s 0 (Real.sqrt (6 * ((s : ℝ) ^ 2 * p ^ 2 / β)))) +
        etaCol d s β p := by
  set ε := Real.sqrt (6 * ((s : ℝ) ^ 2 * p ^ 2 / β))
  have hε : 0 ≤ ε := Real.sqrt_nonneg _
  have hv : LocSmall (s := s) 0 q (fun _ => (1 : SU2)) := fun qμ _ => by
    show qd (1 : SU2) SU2.one ≤ 0
    rw [BalabanStage4Regularity.one_def, qd_self]
  have h1 := condLaw5_bigT_le hβ (fun _ => (1 : SU2)) q (measurableSet_BE (s := s) ε q)
    (θ := θ) fun e he => ⟨fun _ => 1, Tloc_one_le_of_BE le_rfl hε hv he⟩
  have hgood : 1 - etaCol d s β p ≤
      (condLaw5 β (fun _ => (1 : SU2)) (goodSet (s := s) ε q)).toReal :=
    good_prob_one_ge (d := d) (s := s) (N := N) hs hd hβ hp hsp q
  have hcompl : (condLaw5 β (fun _ => (1 : SU2)) (extOf q ⁻¹' (BE (s := s) ε q)ᶜ)).toReal ≤
      etaCol d s β p := by
    have hm : MeasurableSet (goodSet (s := s) ε q) := measurableSet_goodSet ε q
    have hc : (condLaw5 β (fun _ => (1 : SU2)) (goodSet (s := s) ε q)ᶜ).toReal =
        1 - (condLaw5 β (fun _ => (1 : SU2)) (goodSet (s := s) ε q)).toReal := by
      rw [prob_compl_eq_one_sub hm, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
        ENNReal.toReal_one]
    change (condLaw5 β (fun _ => (1 : SU2)) (goodSet (s := s) ε q)ᶜ).toReal ≤ _
    rw [hc]; linarith
  have hlf : 0 ≤ lfBound d s β θ (thetaBE d s 0 ε) := by unfold lfBound; positivity
  have hne : condLaw5 β (fun _ => (1 : SU2)) (extOf q ⁻¹' (BE (s := s) ε q)ᶜ) ≠ ⊤ :=
    measure_ne_top _ _
  calc (condLaw5 β (fun _ => 1) (BigT (s := s) q θ)).toReal
      ≤ (ENNReal.ofReal (lfBound d s β θ (thetaBE d s 0 ε)) +
          condLaw5 β (fun _ => (1 : SU2)) (extOf q ⁻¹' (BE (s := s) ε q)ᶜ)).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hne⟩) h1
    _ = lfBound d s β θ (thetaBE d s 0 ε) +
          (condLaw5 β (fun _ => (1 : SU2)) (extOf q ⁻¹' (BE (s := s) ε q)ᶜ)).toReal := by
        rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hne, ENNReal.toReal_ofReal hlf]
    _ ≤ _ := by linarith

/-! ## Headline -/

/-- **HEADLINE (Stage 14).**  For `s, d ≥ 2`, every torus size `L`:
1. (prescribed `v`, PROVED) every `v ∈ HomSmall κ` (a coarse gauge transform of a constant
   coarse field with values within `κ` of `1`) has `E_v[pdev_p] ≤ curvBound d s β κ` for EVERY
   plaquette;
2. (prescribed `v`, PROVED) and `P_v(BadColPlaq q θ) ≤ collarCard · curvBound / θ`;
3. (non-vacuity) for every `κ > 0` the class contains fields that are NOT pure gauge and whose
   coarse plaquette is `≠ 1` at every block;
4. (local large-field step, ANY `v`, PROVED) on any measurable exterior event `G` carrying a
   filling certificate of local action `≤ θ₀`: `P_v(T_q > θ, ext ∈ G) ≤ lfBound · P_v(ext ∈ G)`;
5. (the one-step recursion, remainder SEPARATE) `P_v(T_q > θ) ≤ lfBound + P_v(ext ∉ G)`;
6. (mean form) `E_v[pdev_p] ≤ θ + 2 lfBound + 2 P_v(ext ∉ G)` for `p` touching `q`;
7. (exterior measurability) membership in `extOf q ⁻¹' G` does not depend on the block;
8. (concrete certificate) Stage 12's `BE ε q` with `LocSmall κ q v` certifies `θ₀ = thetaBE`;
9. (closure in the symmetric case) for `v ≡ 1`, `P(T_q > θ) ≤ lfBound + etaCol`. -/
theorem stage14_prescribed_local (hs : 2 ≤ s) (hd : 2 ≤ d) :
    (∀ (L : ℕ) [NeZero L] {β κ : ℝ}, 1 ≤ β → 0 ≤ κ → ∀ v : Block d L × Fin d → SU2,
      HomSmall κ v → ∀ (x : Site d s L) (μ ν : Fin d),
        ∫⁻ W, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 β v ≤ ENNReal.ofReal (curvBound d s β κ)) ∧
    (∀ (L : ℕ) [NeZero L] {β κ θ : ℝ}, 1 ≤ β → 0 ≤ κ → 0 < θ → ∀ v : Block d L × Fin d → SU2,
      HomSmall κ v → ∀ q : Block d L,
        condLaw5 β v (MathIR.YM.BalabanTypicalCoarseFieldCollarMarkov.BadColPlaq d s L q θ) ≤
          ENNReal.ofReal (collarCard d s * (curvBound d s β κ / θ))) ∧
    (∀ (L : ℕ) [NeZero L] {κ : ℝ}, 0 < κ → ∃ v : Block d L × Fin d → SU2, HomSmall κ v ∧
      ¬ IsPureGauge v ∧ ∀ q : Block d L, cplaq v q ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ SU2.one) ∧
    (∀ (L : ℕ) [NeZero L] {β θ θ₀ : ℝ}, 1 ≤ β → ∀ (v : Block d L × Fin d → SU2) (q : Block d L)
      (G : Set (EL d s L q → SU2)), MeasurableSet G →
      (∀ e ∈ G, ∃ a0 : BL d s L q → SU2, Tloc q (mergeV v q a0 e) ≤ θ₀) →
        condLaw5 β v (BigT (s := s) q θ ∩ extOf q ⁻¹' G) ≤
          ENNReal.ofReal (lfBound d s β θ θ₀) * condLaw5 β v (extOf q ⁻¹' G)) ∧
    (∀ (L : ℕ) [NeZero L] {β θ θ₀ : ℝ}, 1 ≤ β → ∀ (v : Block d L × Fin d → SU2) (q : Block d L)
      (G : Set (EL d s L q → SU2)), MeasurableSet G →
      (∀ e ∈ G, ∃ a0 : BL d s L q → SU2, Tloc q (mergeV v q a0 e) ≤ θ₀) →
        condLaw5 β v (BigT (s := s) q θ) ≤
          ENNReal.ofReal (lfBound d s β θ θ₀) + condLaw5 β v (extOf q ⁻¹' Gᶜ)) ∧
    (∀ (L : ℕ) [NeZero L] {β θ θ₀ : ℝ}, 1 ≤ β → ∀ (v : Block d L × Fin d → SU2) (q : Block d L)
      (G : Set (EL d s L q → SU2)), MeasurableSet G →
      (∀ e ∈ G, ∃ a0 : BL d s L q → SU2, Tloc q (mergeV v q a0 e) ≤ θ₀) →
      ∀ (x : Site d s L) (μ ν : Fin d), Tch q x μ ν →
        ∫⁻ W, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 β v ≤
          ENNReal.ofReal θ + 2 * (ENNReal.ofReal (lfBound d s β θ θ₀) +
            condLaw5 β v (extOf q ⁻¹' Gᶜ))) ∧
    (∀ (L : ℕ) [NeZero L] (v : Block d L × Fin d → SU2) (q : Block d L)
      (G : Set (EL d s L q → SU2)) (a a' : BL d s L q → SU2) (e : EL d s L q → SU2),
        mergeV v q a e ∈ extOf q ⁻¹' G ↔ mergeV v q a' e ∈ extOf q ⁻¹' G) ∧
    (∀ (L : ℕ) [NeZero L] {κ ε : ℝ}, 0 ≤ κ → 0 ≤ ε → ∀ (q : Block d L)
      (v : Block d L × Fin d → SU2), LocSmall (s := s) κ q v → ∀ e ∈ BE (s := s) ε q,
        Tloc q (mergeV v q (fun _ => 1) e) ≤ thetaBE d s κ ε) ∧
    (∀ (L : ℕ) [NeZero L] {β p θ : ℝ}, 1 ≤ β → 0 < p → (s : ℝ) ^ 2 * p ^ 2 ≤ β →
      ∀ q : Block d L,
        (condLaw5 β (fun _ => 1) (BigT (s := s) q θ)).toReal ≤
          lfBound d s β θ (thetaBE d s 0 (Real.sqrt (6 * ((s : ℝ) ^ 2 * p ^ 2 / β)))) +
            etaCol d s β p) := by
  refine ⟨fun L _ β κ hβ hκ v hv x μ ν => lintegral_pdev_homSmall_le hβ hκ hv x μ ν,
    fun L _ β κ θ hβ hκ hθ v hv q => badColPlaq_homSmall_le hβ hκ hθ hv q,
    fun L _ κ hκ => ?_,
    fun L _ β θ θ₀ hβ v q G hG hc => condLaw5_bigT_good_le hβ v q hG hc,
    fun L _ β θ θ₀ hβ v q G hG hc => condLaw5_bigT_le hβ v q hG hc,
    fun L _ β θ θ₀ hβ v q G hG hc x μ ν hT => lintegral_pdev_le_good hβ v q hG hc hT,
    fun L _ v q G a a' e => mem_extGood_block_indep v q G a a' e,
    fun L _ κ ε hκ hε q v hv e he => Tloc_one_le_of_BE hκ hε hv he,
    fun L _ β p θ hβ hp hsp q => condLaw5_bigT_one_le hs hd hβ hp hsp q⟩
  obtain ⟨_, _, h3⟩ := homSmall_curved (N := L) hd hκ
  obtain ⟨hH, hnp, hc⟩ := h3 (fun _ => SU2.one)
  exact ⟨_, hH, hnp, hc⟩

end MathIR.YM.BalabanStage14

#print axioms MathIR.YM.BalabanStage14.setAx_comb_shift_const
#print axioms MathIR.YM.BalabanStage14.lintegral_condLaw5_shW_const
#print axioms MathIR.YM.BalabanStage14.lintegral_pdev_orbit_const
#print axioms MathIR.YM.BalabanStage14.lintegral_pdev_const_le
#print axioms MathIR.YM.BalabanStage14.homSmall_smallCoarse
#print axioms MathIR.YM.BalabanStage14.lintegral_pdev_homSmall_le
#print axioms MathIR.YM.BalabanStage14.curvBound_nonneg
#print axioms MathIR.YM.BalabanStage14.badColPlaq_homSmall_le
#print axioms MathIR.YM.BalabanStage14.qd_rotJ_le
#print axioms MathIR.YM.BalabanStage14.rotT_rotJ_ne
#print axioms MathIR.YM.BalabanStage14.cplaq_const
#print axioms MathIR.YM.BalabanStage14.homSmall_curved
#print axioms MathIR.YM.BalabanStage14.measurePreserving_shiftInv
#print axioms MathIR.YM.BalabanStage14.mem_nearBall
#print axioms MathIR.YM.BalabanStage14.prodHaar_nearBall_ge
#print axioms MathIR.YM.BalabanStage14.Tloc_mergeV_near
#print axioms MathIR.YM.BalabanStage14.specKV_tail_le
#print axioms MathIR.YM.BalabanStage14.specKV_tail_le_lf
#print axioms MathIR.YM.BalabanStage14.measurableSet_bigT
#print axioms MathIR.YM.BalabanStage14.badColPlaq_subset_bigT
#print axioms MathIR.YM.BalabanStage14.mem_extGood_block_indep
#print axioms MathIR.YM.BalabanStage14.condLaw5_bigT_good_le
#print axioms MathIR.YM.BalabanStage14.condLaw5_bigT_le
#print axioms MathIR.YM.BalabanStage14.condLaw5_bigT_le_of_reg
#print axioms MathIR.YM.BalabanStage14.lintegral_pdev_le_bigT
#print axioms MathIR.YM.BalabanStage14.lintegral_pdev_le_good
#print axioms MathIR.YM.BalabanStage14.Tloc_one_le_of_BE
#print axioms MathIR.YM.BalabanStage14.condLaw5_bigT_goodSet_le
#print axioms MathIR.YM.BalabanStage14.condLaw5_bigT_one_le
#print axioms MathIR.YM.BalabanStage14.stage14_prescribed_local
