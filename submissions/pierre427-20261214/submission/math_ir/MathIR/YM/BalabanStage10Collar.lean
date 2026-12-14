/-
  MathIR/YM/BalabanStage10Collar.lean
  -----------------------------------
  Bałaban programme, Stage 10 (bridge round 2, 2026-12-02).  Toolchain: the `math_ir` package's
  `leanprover/lean4:v4.32.0`, Mathlib.
  Imports (not edited): `BalabanStage9ExteriorBridge` (hence Stages 2–8).
  Report: `ym_bridge_round2/BALABAN_STAGE10_REPORT.md`.

  Goal: replace Stage 9's exterior set `G_p(q)` (EVERY exterior link small, probability not
  N-uniform) by a COLLAR set `G_col(q)` that constrains only the exterior links based in the
  `3^d` blocks at `ℓ^∞`-distance `≤ 1` from `q`, and prove (a) the local bridge on it and
  (b) an N-uniform lower bound on its probability under `condLaw5 β 1`.

  Kernel-checked (axioms `propext, Classical.choice, Quot.sound` only):
  A. `lintegral_condLaw5_shW`: `condLaw5 β 1` is invariant under translation by whole blocks
     (tree links, axis links, Wilson action and product Haar are all block-periodic).
  B. `gibbs_ineq`, `lintegral_wilsonDev_le`: Gibbs' inequality (relative entropy `≥ 0`) gives
     `E_{condLaw5 β 1}[S] ≤ −log Z(1)/β`.
  C. `lintegral_pdev_le`: translation averaging over the `N^d` block translates and Stage 6's
     `Zlow` give, for EVERY plaquette and EVERY torus size,
     `E[1 − ½ tr U_p] ≤ meanDevBound d s β = (8 s^d d² + 4 d s^d log(6√β))/β` (`β ≥ 1`).
  D. `reg_cross_loc`, `qd_link_le_local`: BLOCK-LOCAL nonabelian regularity: for `W` with tree
     and axis links `1`, `‖W_ℓ − 1‖ ≤ regConst · max ‖U_p − 1‖` over plaquettes based in
     `blk ℓ` or `blk ℓ + e_{ℓ.2}`.  `small_of_qd`: chord bound ⇒ chart bound.
  E. `GCol`, `collar_prob_ge`: `P(ext W ∈ G_col(q)) ≥ 1 − etaCol d s β p` (union bound over
     `collarCard d s = 2·3^d d³ s^d` plaquette events, Markov, C, D).
  F. `collar_prob_uniform`, `collar_prob_eps`: along `p = β^{1/8}`, `etaCol → 0` and ONE
     β-threshold serves every torus size and every block.
  G. `specK_patchE`, `hE_patchE`, `localBridgeE_of_patchE`, `localBridge_collar`: `specK β q e`
     and `h(e)` depend on `e` only through the collar, so Stage 9's bridge at the patched
     exterior (`1` off the collar) IS the bridge at `e`; same constants.  `condLaw5_DLR_GCol`,
     `one_mem_GCol`, `GCol_ne_ExtSmall`.  HEADLINE `stage10_collar_bridge`.

  classification: derived_lemma.  Classical.
  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - The law is `condLaw5 β 1` (block-axial gauge, coarse field `≡ 1`: the conditional Wilson
    law given trivial coarse links), not the full Wilson measure and not a non-trivial coarse
    field.  The N-uniformity uses block-translation invariance, which holds because the coarse
    field is constant; a non-constant coarse field breaks it.
  - The Markov bound is weak: `η(β) ≈ C(d,s) (log β) β^{−1/4}`; for `d = 4, s = 2`,
    `η ≤ 0.8` only near `β ≈ 10^{50}` (numerical, report).  The bridge itself still needs
    Stage 9's `β ≳ 10^{254}`.
  - No independence or decay between blocks; single block, single scale.  No RG step, no
    induction, no UV stability, no mass gap.
  - Uniqueness of conditional-law versions is not formalised (as in Stage 9).
  - Does NOT verify `src/mlx2/` inference runtime code (`scope: "mlx2_runtime"` is separate).
-/
import MathIR.YM.BalabanStage9ExteriorBridge

set_option maxHeartbeats 1000000
set_option autoImplicit false

open scoped BigOperators ENNReal Matrix
open Finset
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.BalabanStage10

open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage4Regularity
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage6
open MathIR.YM.BalabanStage7
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage9
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar

variable {d s N : ℕ} [NeZero s] [NeZero N]

/-! ## Part A. Block translations and the invariance of `condLaw5 β 1` -/

/-- The fine-lattice vector of a block translation, `s·b`. -/
def tB (b : Block d N) : Site d s N := fun i => ((s * (b i).val : ℕ) : ZMod (s * N))

theorem coordEquiv_add (q b : ZMod N) (r : Fin s) :
    coordEquiv s N (q, r) + ((s * b.val : ℕ) : ZMod (s * N)) = coordEquiv s N (q + b, r) := by
  rw [coordEquiv_apply, coordEquiv_apply, ZMod.val_add]
  have h := Nat.div_add_mod (q.val + b.val) N
  have : ((s * q.val + r.val : ℕ) : ZMod (s * N)) + ((s * b.val : ℕ) : ZMod (s * N)) =
      ((s * ((q.val + b.val) % N) + r.val + s * N * ((q.val + b.val) / N) : ℕ) : ZMod (s * N)) := by
    rw [← Nat.cast_add]
    congr 1
    have : s * (q.val + b.val) = s * (N * ((q.val + b.val) / N) + (q.val + b.val) % N) := by rw [h]
    nlinarith [this]
  rw [this]
  push_cast
  rw [show ((s : ZMod (s * N)) * (N : ZMod (s * N))) = 0 by
    rw [← Nat.cast_mul, ZMod.natCast_self], zero_mul, add_zero]

theorem siteEquiv_add_tB (q b : Block d N) (r : Cell d s) :
    siteEquiv s N d (q, r) + tB b = siteEquiv s N d (q + b, r) := by
  funext i
  simp only [Pi.add_apply, siteEquiv, Equiv.coe_fn_mk, tB]
  exact coordEquiv_add (q i) (b i) (r i)

theorem cellOf_add_tB (x : Site d s N) (b : Block d N) : cellOf (x + tB b) = cellOf x := by
  conv_lhs => rw [← siteEquiv_blk_cellOf x]
  rw [siteEquiv_add_tB, cellOf_siteEquiv]

theorem blk_add_tB (x : Site d s N) (b : Block d N) : blk (x + tB b) = blk x + b := by
  conv_lhs => rw [← siteEquiv_blk_cellOf x]
  rw [siteEquiv_add_tB, blk_siteEquiv]

theorem tB_add_injective (x : Site d s N) : Function.Injective fun b : Block d N => x + tB b := by
  intro b b' h
  have := congrArg blk h
  simp only [blk_add_tB] at this
  exact add_left_cancel this

/-- Link translation by a block vector. -/
def shL (b : Block d N) : Link d s N ≃ Link d s N :=
  Equiv.prodCongr (Equiv.addRight (tB b)) (Equiv.refl _)

omit [NeZero s] [NeZero N] in
@[simp] theorem shL_apply (b : Block d N) (ℓ : Link d s N) : shL b ℓ = (ℓ.1 + tB b, ℓ.2) := rfl

theorem isTree_shL (b : Block d N) (ℓ : Link d s N) : IsTree (shL b ℓ) ↔ IsTree ℓ := by
  simp only [IsTree, shL_apply, cellOf_add_tB]

theorem axLink_shL (b : Block d N) (qμ : Block d N × Fin d) :
    shL b (axLink (s := s) qμ) = axLink (qμ.1 + b, qμ.2) := by
  simp only [shL_apply, axLink, siteEquiv_add_tB]

theorem isAx_shL (b : Block d N) (ℓ : Link d s N) : IsAx (shL b ℓ) ↔ IsAx ℓ := by
  constructor
  · rintro ⟨⟨q, μ⟩, h⟩
    refine ⟨(q - b, μ), (shL b).injective ?_⟩
    rw [axLink_shL, ← h]; simp
  · rintro ⟨qμ, rfl⟩
    exact ⟨_, (axLink_shL b qμ).symm⟩

/-- Translated configuration `(W ∘ τ_b)(ℓ) = W(ℓ + s b)`. -/
def shW (b : Block d N) (W : Link d s N → SU2) : Link d s N → SU2 := fun ℓ => W (shL b ℓ)

omit [NeZero s] [NeZero N] in
theorem measurable_shW (b : Block d N) : Measurable (shW (s := s) b) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

omit [NeZero s] [NeZero N] in
theorem plaqT_shW (b : Block d N) (W : Link d s N → SU2) (x : Site d s N) (μ ν : Fin d) :
    plaqT (shW b W) x μ ν = plaqT W (x + tB b) μ ν := by
  simp only [plaqT, shW, shL_apply, add_right_comm x (unitVec _) (tB b)]

theorem wilsonDev_shW (b : Block d N) (W : Link d s N → SU2) :
    wilsonDev (shW b W) = wilsonDev W := by
  unfold wilsonDev
  simp only [plaqT_shW]
  exact Fintype.sum_equiv (Equiv.addRight (tB b)) _ _ (fun x => rfl)

/-- The induced relabelling of the non-tree links. -/
def shNT (b : Block d N) : NT d s N ≃ NT d s N where
  toFun c := ⟨shL b c.1, fun h => c.2 ((isTree_shL b c.1).mp h)⟩
  invFun c := ⟨(shL b).symm c.1, fun h => c.2 (by
    have := (isTree_shL b ((shL b).symm c.1)).mpr h; simpa using this)⟩
  left_inv c := Subtype.ext ((shL b).symm_apply_apply c.1)
  right_inv c := Subtype.ext ((shL b).apply_symm_apply c.1)

theorem setAx_comb_shift (b : Block d N) (c : NT d s N → SU2) :
    shW b (setAx (fun _ => (1 : SU2)) (comb c)) =
      setAx (fun _ => (1 : SU2)) (comb fun n => c (shNT b n)) := by
  funext ℓ
  simp only [shW]
  by_cases hA : IsAx ℓ
  · obtain ⟨qμ, rfl⟩ := hA
    rw [setAx_axLink, axLink_shL, setAx_axLink]
  · have hA' : ¬ IsAx (shL b ℓ) := fun h => hA ((isAx_shL b ℓ).mp h)
    rw [setAx_of_not _ _ hA, setAx_of_not _ _ hA']
    by_cases hT : IsTree ℓ
    · have hT' := (isTree_shL b ℓ).mpr hT
      rw [comb_tree _ hT, comb_tree _ hT']
    · have hT' : ¬ IsTree (shL b ℓ) := fun h => hT ((isTree_shL b ℓ).mp h)
      rw [comb_nt _ hT, comb_nt _ hT']
      rfl

theorem measurePreserving_shNT (b : Block d N) :
    MeasurePreserving (fun c : NT d s N → SU2 => fun n => c (shNT b n))
      (prodHaar (NT d s N)) (prodHaar (NT d s N)) := by
  have h := measurePreserving_piCongrLeft (fun _ : NT d s N => su2Haar) (shNT b).symm
  unfold prodHaar
  convert h using 1
  funext c n
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

/-- **Block-translation invariance of the coarse-conditioned law at coarse field `1`.**  The
pinned set (tree links and axis links) is invariant under translation by whole blocks, and so
are the Wilson action and product Haar measure. -/
theorem lintegral_condLaw5_shW (β : ℝ) (b : Block d N) (F : (Link d s N → SU2) → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ W, F (shW b W) ∂condLaw5 β (fun _ => 1) = ∫⁻ W, F W ∂condLaw5 β (fun _ => 1) := by
  rw [lintegral_condLaw5 β _ (fun W => F (shW b W)) (hF.comp (measurable_shW b)),
    lintegral_condLaw5 β _ F hF]
  congr 1
  set G : (NT d s N → SU2) → ℝ≥0∞ := fun c =>
    boltz β (setAx (fun _ => (1 : SU2)) (comb c)) * F (setAx (fun _ => (1 : SU2)) (comb c))
  have hG : Measurable G :=
    ((measurable_boltz β).comp ((measurable_setAx_const _).comp measurable_comb)).mul
      (hF.comp ((measurable_setAx_const _).comp measurable_comb))
  have hpt : ∀ c : NT d s N → SU2,
      boltz β (setAx (fun _ => (1 : SU2)) (comb c)) * F (shW b (setAx (fun _ => 1) (comb c))) =
        G (fun n => c (shNT b n)) := by
    intro c
    simp only [G]
    rw [← setAx_comb_shift, boltz, boltz, wilsonDev_shW]
  simp_rw [hpt]
  exact (measurePreserving_shNT b).lintegral_comp hG

/-! ## Part B. Gibbs' inequality: the mean Wilson action under `condLaw5 β 1` -/

/-- Pointwise form of `u log(u/Z) ≥ u − Z`. -/
theorem gibbs_pointwise {u Z : ℝ} (hu : 0 < u) (hZ : 0 < Z) :
    u - Z ≤ u * Real.log u - u * Real.log Z := by
  have h := Real.log_le_sub_one_of_pos (div_pos hZ hu)
  rw [Real.log_div hZ.ne' hu.ne'] at h
  have := mul_le_mul_of_nonneg_left h hu.le
  have e : u * (Z / u - 1) = Z - u := by field_simp
  rw [e] at this
  linarith

/-- **Gibbs' inequality** (relative entropy `≥ 0`) for the tilted measure `e^{−βg} μ / Z`:
`β ∫ g e^{−βg} dμ ≤ −Z log Z`, `Z = ∫ e^{−βg} dμ`. -/
theorem gibbs_ineq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg : Measurable g) {M : ℝ} (h0 : ∀ ω, 0 ≤ g ω) (hM : ∀ ω, g ω ≤ M) {β : ℝ}
    (hβ : 0 ≤ β) :
    β * ∫ ω, Real.exp (-(β * g ω)) * g ω ∂μ ≤
      -((∫ ω, Real.exp (-(β * g ω)) ∂μ) * Real.log (∫ ω, Real.exp (-(β * g ω)) ∂μ)) := by
  set u : Ω → ℝ := fun ω => Real.exp (-(β * g ω)) with hu
  have hum : Measurable u := Real.measurable_exp.comp (hg.const_mul β).neg
  have hu0 : ∀ ω, 0 < u ω := fun ω => Real.exp_pos _
  have hu1 : ∀ ω, u ω ≤ 1 := fun ω => Real.exp_le_one_iff.mpr (by nlinarith [h0 ω])
  have hui : Integrable u μ := Integrable.of_bound hum.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (hu0 ω)]; exact hu1 ω)
  have hugi : Integrable (fun ω => u ω * g ω) μ :=
    Integrable.of_bound (hum.mul hg).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hu0 ω).le (h0 ω))]
        nlinarith [hu0 ω, hu1 ω, h0 ω, hM ω])
  set Z := ∫ ω, u ω ∂μ
  have hZ : 0 < Z := by
    have : ∫ ω, Real.exp (-(β * M)) ∂μ ≤ Z :=
      integral_mono (integrable_const _) hui fun ω =>
        Real.exp_le_exp.mpr (by nlinarith [hM ω])
    simp only [integral_const, probReal_univ, one_smul] at this
    exact lt_of_lt_of_le (Real.exp_pos _) this
  have hpt : ∀ ω, u ω - Z ≤ -(β * (u ω * g ω)) - u ω * Real.log Z := by
    intro ω
    have := gibbs_pointwise (hu0 ω) hZ
    have hl : Real.log (u ω) = -(β * g ω) := Real.log_exp _
    rw [hl] at this
    linarith
  have hint := integral_mono (f := fun ω => u ω - Z)
    (g := fun ω => -(β * (u ω * g ω)) - u ω * Real.log Z) (hui.sub (integrable_const Z))
    (((hugi.const_mul β).neg).sub (hui.mul_const (Real.log Z))) hpt
  have e1 : ∫ ω, (-(β * (u ω * g ω)) - u ω * Real.log Z) ∂μ =
      -(β * ∫ ω, u ω * g ω ∂μ) - Z * Real.log Z := by
    rw [integral_sub, integral_neg, integral_const_mul, integral_mul_const]
    · exact (hugi.const_mul β).neg
    · exact hui.mul_const _
  have e2 : ∫ ω, (u ω - Z) ∂μ = 0 := by
    rw [integral_sub hui (integrable_const Z), integral_const]
    simp [Z]
  rw [e1, e2] at hint
  show β * ∫ ω, u ω * g ω ∂μ ≤ -(Z * Real.log Z)
  linarith

/-- The gauge-fixed configuration with coarse field `1` built from the non-tree variables. -/
noncomputable def cfg1 (c : NT d s N → SU2) : Link d s N → SU2 :=
  setAx (fun _ => (1 : SU2)) (comb c)

theorem measurable_cfg1 : Measurable (cfg1 (d := d) (s := s) (N := N)) :=
  (measurable_setAx_const _).comp measurable_comb

theorem condZ_one_eq_ofReal (β : ℝ) :
    condZ (d := d) (s := s) (N := N) β (fun _ => 1) =
      ENNReal.ofReal (∫ c, Real.exp (-(β * wilsonDev (cfg1 c))) ∂prodHaar (NT d s N)) := by
  have hg : Measurable fun c : NT d s N → SU2 => wilsonDev (cfg1 c) :=
    continuous_wilsonDev.measurable.comp measurable_cfg1
  rw [condZ_eq, ofReal_integral_eq_lintegral_ofReal]
  · rfl
  · exact Integrable.of_bound (Real.measurable_exp.comp (hg.const_mul β).neg).aestronglyMeasurable
      (Real.exp (|β| * wdMax d s N)) (Filter.Eventually.of_forall fun c => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.mpr ?_
        have h0 := wilsonDev_nonneg (cfg1 c)
        have h1 := wilsonDev_le (cfg1 c)
        have : |β * wilsonDev (cfg1 c)| ≤ |β| * wdMax d s N := by
          rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg β)
        linarith [neg_abs_le (β * wilsonDev (cfg1 c))])
  · exact Filter.Eventually.of_forall fun c => (Real.exp_pos _).le

/-- **Mean action under the coarse-conditioned law** (Gibbs' inequality):
`E_{condLaw5 β 1}[S] ≤ −log Z(1) / β`. -/
theorem lintegral_wilsonDev_le {β : ℝ} (hβ : 0 < β) :
    ∫⁻ W : Link d s N → SU2, ENNReal.ofReal (wilsonDev W) ∂condLaw5 β (fun _ => 1) ≤
      ENNReal.ofReal (-Real.log (condZ (d := d) (s := s) (N := N) β (fun _ => 1)).toReal / β) := by
  set g : (NT d s N → SU2) → ℝ := fun c => wilsonDev (cfg1 c) with hgdef
  have hg : Measurable g := continuous_wilsonDev.measurable.comp measurable_cfg1
  have h0 : ∀ c, 0 ≤ g c := fun c => wilsonDev_nonneg _
  have hM : ∀ c, g c ≤ wdMax d s N := fun c => wilsonDev_le _
  set Z := ∫ c, Real.exp (-(β * g c)) ∂prodHaar (NT d s N) with hZdef
  set I := ∫ c, Real.exp (-(β * g c)) * g c ∂prodHaar (NT d s N) with hIdef
  have hZe : condZ (d := d) (s := s) (N := N) β (fun _ => 1) = ENNReal.ofReal Z :=
    condZ_one_eq_ofReal β
  have hZpos : 0 < Z := by
    have := (condZ_ne (d := d) (s := s) (N := N) β (fun _ => 1)).1
    rw [hZe] at this
    exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr this)
  have hgi := gibbs_ineq (prodHaar (NT d s N)) hg h0 hM hβ.le
  have hI : ∫⁻ c, boltz β (cfg1 c) * ENNReal.ofReal (wilsonDev (cfg1 c)) ∂prodHaar (NT d s N) =
      ENNReal.ofReal I := by
    rw [hIdef, ofReal_integral_eq_lintegral_ofReal]
    · refine lintegral_congr fun c => ?_
      rw [boltz, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    · exact Integrable.of_bound ((Real.measurable_exp.comp (hg.const_mul β).neg).mul hg).aestronglyMeasurable
        (wdMax d s N) (Filter.Eventually.of_forall fun c => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (h0 c))]
          have : Real.exp (-(β * g c)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [h0 c])
          nlinarith [h0 c, hM c, Real.exp_pos (-(β * g c))])
    · exact Filter.Eventually.of_forall fun c => mul_nonneg (Real.exp_pos _).le (h0 c)
  rw [lintegral_condLaw5 β _ (fun W => ENNReal.ofReal (wilsonDev W))
    (ENNReal.measurable_ofReal.comp continuous_wilsonDev.measurable)]
  show (condZ β fun _ => 1)⁻¹ * ∫⁻ c, boltz β (cfg1 c) * ENNReal.ofReal (wilsonDev (cfg1 c))
    ∂prodHaar (NT d s N) ≤ _
  rw [hI, hZe, ENNReal.toReal_ofReal hZpos.le, ← ENNReal.ofReal_inv_of_pos hZpos,
    ← ENNReal.ofReal_mul (inv_pos.mpr hZpos).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ hβ]
  have : Z⁻¹ * I * β = Z⁻¹ * (β * I) := by ring
  rw [this]
  have h2 : Z⁻¹ * (β * I) ≤ Z⁻¹ * (-(Z * Real.log Z)) :=
    mul_le_mul_of_nonneg_left hgi (inv_pos.mpr hZpos).le
  have h3 : Z⁻¹ * (-(Z * Real.log Z)) = -Real.log Z := by field_simp
  linarith

/-! ## Part C. One plaquette: the mean deviation is `≤ E[S]/N^d` (translation averaging) -/

/-- Deviation of one plaquette from the identity, `1 − ½ tr U_p`. -/
noncomputable def pdev (W : Link d s N → SU2) (x : Site d s N) (μ ν : Fin d) : ℝ :=
  1 - SU2.halfTr (plaqT W x μ ν)

omit [NeZero s] [NeZero N] in
theorem pdev_nonneg (W : Link d s N → SU2) (x : Site d s N) (μ ν : Fin d) : 0 ≤ pdev W x μ ν := by
  have h := abs_le.mp (SU2.abs_halfTr_le_one (plaqT W x μ ν))
  unfold pdev; linarith [h.2]

omit [NeZero s] [NeZero N] in
theorem continuous_pdev (x : Site d s N) (μ ν : Fin d) :
    Continuous fun W : Link d s N → SU2 => pdev W x μ ν := by
  have := continuous_plaqT (d := d) (s := s) (N := N) x μ ν
  unfold pdev SU2.halfTr
  exact continuous_const.sub (continuous_a0.comp this)

theorem orbit_pdev_le (W : Link d s N → SU2) (x : Site d s N) {μ ν : Fin d} (hμν : μ < ν) :
    ∑ b : Block d N, pdev W (x + tB b) μ ν ≤ wilsonDev W := by
  classical
  have h1 : ∑ b : Block d N, pdev W (x + tB b) μ ν =
      ∑ y ∈ Finset.univ.image (fun b : Block d N => x + tB b), pdev W y μ ν :=
    (Finset.sum_image (f := fun y => pdev W y μ ν) (s := Finset.univ)
      fun b _ b' _ h => tB_add_injective x h).symm
  have h2 : ∑ y ∈ Finset.univ.image (fun b : Block d N => x + tB b), pdev W y μ ν ≤
      ∑ y, pdev W y μ ν :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun y _ _ => pdev_nonneg W y μ ν)
  have h3 : ∑ y, pdev W y μ ν ≤ wilsonDev W := by
    unfold wilsonDev
    refine Finset.sum_le_sum fun y _ => ?_
    have k1 : pdev W y μ ν = (fun ν' => if μ < ν' then 1 - SU2.halfTr (plaqT W y μ ν') else 0) ν := by
      simp [pdev, hμν]
    rw [k1]
    refine (Finset.single_le_sum (fun ν' _ => (wilsonDev_term_bounds W y μ ν').1)
      (Finset.mem_univ ν)).trans ?_
    exact Finset.single_le_sum (f := fun μ' => ∑ ν' : Fin d,
        (if μ' < ν' then 1 - SU2.halfTr (plaqT W y μ' ν') else 0))
      (fun μ' _ => Finset.sum_nonneg fun ν' _ => (wilsonDev_term_bounds W y μ' ν').1)
      (Finset.mem_univ μ)
  linarith

theorem card_block : Fintype.card (Block d N) = N ^ d := by
  simp [Block, ZMod.card]

theorem lintegral_pdev_orbit (β : ℝ) (x : Site d s N) {μ ν : Fin d} (hμν : μ < ν) :
    (N ^ d : ℝ≥0∞) * ∫⁻ W : Link d s N → SU2, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 β (fun _ => 1) ≤
      ∫⁻ W : Link d s N → SU2, ENNReal.ofReal (wilsonDev W) ∂condLaw5 β (fun _ => 1) := by
  have hm : Measurable fun W : Link d s N → SU2 => ENNReal.ofReal (pdev W x μ ν) :=
    ENNReal.measurable_ofReal.comp (continuous_pdev x μ ν).measurable
  have hb : ∀ b : Block d N, ∫⁻ W : Link d s N → SU2, ENNReal.ofReal (pdev W (x + tB b) μ ν) ∂condLaw5 β (fun _ => 1) =
      ∫⁻ W : Link d s N → SU2, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 β (fun _ => 1) := by
    intro b
    have := lintegral_condLaw5_shW β b (fun W => ENNReal.ofReal (pdev W x μ ν)) hm
    simp only [pdev, plaqT_shW] at this
    exact this
  calc (N ^ d : ℝ≥0∞) * ∫⁻ W : Link d s N → SU2, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 β (fun _ => 1)
      = ∑ b : Block d N, ∫⁻ W : Link d s N → SU2, ENNReal.ofReal (pdev W (x + tB b) μ ν) ∂condLaw5 β (fun _ => 1) := by
        simp only [hb, Finset.sum_const, Finset.card_univ, card_block, nsmul_eq_mul]
        push_cast; ring
    _ = ∫⁻ W : Link d s N → SU2, ∑ b : Block d N, ENNReal.ofReal (pdev W (x + tB b) μ ν) ∂condLaw5 β (fun _ => 1) :=
        (lintegral_finsetSum _ fun b _ =>
          ENNReal.measurable_ofReal.comp (continuous_pdev _ μ ν).measurable).symm
    _ ≤ _ := by
        refine lintegral_mono fun W => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => pdev_nonneg W _ μ ν]
        exact ENNReal.ofReal_le_ofReal (orbit_pdev_le W x hμν)

omit [NeZero s] [NeZero N] in
theorem pdev_diag (W : Link d s N → SU2) (x : Site d s N) (μ : Fin d) : pdev W x μ μ = 0 := by
  have : plaqT W x μ μ = SU2.one := by
    simp only [plaqT, BalabanStage4Regularity.mul_def, BalabanStage4Regularity.inv_def,
      BalabanStage4Regularity.one_def]; group
  simp [pdev, this, SU2.halfTr, SU2.one]

omit [NeZero s] [NeZero N] in
theorem pdev_swap (W : Link d s N → SU2) (x : Site d s N) (μ ν : Fin d) :
    pdev W x ν μ = pdev W x μ ν := by
  have hinv : plaqT W x ν μ = SU2.inv (plaqT W x μ ν) := by
    simp only [plaqT, BalabanStage4Regularity.mul_def, BalabanStage4Regularity.inv_def]; group
  simp [pdev, hinv, SU2.halfTr, SU2.inv]

/-- The `N`-free mean-deviation bound `(8 s^d d² + 4 d s^d log(6√β))/β`. -/
noncomputable def meanDevBound (d s : ℕ) (β : ℝ) : ℝ :=
  (8 * (s : ℝ) ^ d * d ^ 2 + 4 * d * (s : ℝ) ^ d * Real.log (6 * Real.sqrt β)) / β

theorem card_site : Fintype.card (Site d s N) = s ^ d * N ^ d := by
  simp [Site, ZMod.card, mul_pow]

theorem card_NT_le : Fintype.card (NT d s N) ≤ s ^ d * N ^ d * d := by
  calc Fintype.card (NT d s N) ≤ Fintype.card (Link d s N) := Fintype.card_subtype_le _
    _ = _ := by simp [Link, ZMod.card, mul_pow]

/-- `−log Zlow ≤ N^d · β · meanDevBound` for `β ≥ 1`. -/
theorem neg_log_Zlow_le {β : ℝ} (hβ : 1 ≤ β) :
    -Real.log (Zlow d s N β) ≤ (N : ℝ) ^ d * (β * meanDevBound d s β) := by
  have hβ0 : 0 < β := by linarith
  have hsq : 1 ≤ Real.sqrt β := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hβ
  set c : ℝ := Nat.ceil (4 * Real.sqrt β) + 1 with hc
  have hc1 : 1 ≤ c := by rw [hc]; have := Nat.cast_nonneg (α := ℝ) (Nat.ceil (4 * Real.sqrt β)); linarith
  have hc6 : c ≤ 6 * Real.sqrt β := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * Real.sqrt β by positivity)
    rw [hc]; linarith
  have hlogc0 : 0 ≤ Real.log c := Real.log_nonneg hc1
  have hlogc : Real.log c ≤ Real.log (6 * Real.sqrt β) :=
    Real.log_le_log (by linarith) hc6
  have hZ : Real.log (Zlow d s N β) =
      -(8 * ((Fintype.card (Site d s N) : ℝ) * d * d)) -
        4 * (Fintype.card (NT d s N) : ℝ) * Real.log c := by
    unfold Zlow
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow,
      one_div, Real.log_inv, Real.log_pow]
    rw [← hc]; push_cast; ring
  rw [hZ]
  have hS : (Fintype.card (Site d s N) : ℝ) = (s : ℝ) ^ d * (N : ℝ) ^ d := by
    rw [card_site]; push_cast; ring
  have hNT : (Fintype.card (NT d s N) : ℝ) ≤ (s : ℝ) ^ d * (N : ℝ) ^ d * d := by
    exact_mod_cast card_NT_le
  have hmd : β * meanDevBound d s β =
      8 * (s : ℝ) ^ d * d ^ 2 + 4 * d * (s : ℝ) ^ d * Real.log (6 * Real.sqrt β) := by
    unfold meanDevBound; field_simp
  rw [hmd, hS]
  have hl6 : 0 ≤ Real.log (6 * Real.sqrt β) := le_trans hlogc0 hlogc
  have k1 : (Fintype.card (NT d s N) : ℝ) * Real.log c ≤
      (s : ℝ) ^ d * (N : ℝ) ^ d * d * Real.log (6 * Real.sqrt β) :=
    mul_le_mul hNT hlogc hlogc0 (by positivity)
  nlinarith [k1]

/-- **ONE-PLAQUETTE MEAN DEVIATION, UNIFORM IN `N`.**  Under the coarse-conditioned law at coarse
field `1`, every plaquette (every base point, every orientation) has
`E[1 − ½ tr U_p] ≤ meanDevBound d s β = (8 s^d d² + 4 d s^d log(6√β))/β`, for every torus size. -/
theorem lintegral_pdev_le {β : ℝ} (hβ : 1 ≤ β) (x : Site d s N) (μ ν : Fin d) :
    ∫⁻ W : Link d s N → SU2, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 β (fun _ => 1) ≤
      ENNReal.ofReal (meanDevBound d s β) := by
  have hβ0 : 0 < β := by linarith
  have key : ∀ μ ν : Fin d, μ < ν →
      ∫⁻ W : Link d s N → SU2, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 β (fun _ => 1) ≤
        ENNReal.ofReal (meanDevBound d s β) := by
    intro μ ν hμν
    have h1 := (lintegral_pdev_orbit (d := d) (s := s) (N := N) β x hμν).trans
      (lintegral_wilsonDev_le hβ0)
    have hZ : Zlow d s N β ≤ (condZ (d := d) (s := s) (N := N) β (fun _ => 1)).toReal :=
      Zlow_le_condZ hβ0
    have h2 : -Real.log (condZ (d := d) (s := s) (N := N) β (fun _ => 1)).toReal / β ≤
        (N : ℝ) ^ d * meanDevBound d s β := by
      rw [div_le_iff₀ hβ0]
      have := Real.log_le_log (Zlow_pos β) hZ
      have := neg_log_Zlow_le (d := d) (s := s) (N := N) hβ
      nlinarith
    have hN : (0 : ℝ) < (N : ℝ) ^ d := by have := NeZero.pos N; positivity
    have h3 : ENNReal.ofReal ((N : ℝ) ^ d * meanDevBound d s β) =
        (N ^ d : ℝ≥0∞) * ENNReal.ofReal (meanDevBound d s β) := by
      rw [ENNReal.ofReal_mul hN.le]; norm_cast
    have h4 := h1.trans ((ENNReal.ofReal_le_ofReal h2).trans h3.le)
    have hN0 : (N ^ d : ℝ≥0∞) ≠ 0 := by
      have := NeZero.ne N; exact pow_ne_zero _ (by exact_mod_cast this)
    have hNt : (N ^ d : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top N)
    exact (ENNReal.mul_le_mul_iff_right hN0 hNt).mp h4
  rcases lt_trichotomy μ ν with h | h | h
  · exact key μ ν h
  · subst h; simp only [pdev_diag, ENNReal.ofReal_zero, lintegral_zero]; exact zero_le
  · have := key ν μ h
    simpa only [pdev_swap] using this

/-! ## Part D. Block-local nonabelian regularity -/

/-- **Regularity for crossing links, block-local form.**  Same as Stage 4's `reg_cross`, but the
plaquette hypothesis is only on plaquettes based in block `q` or in its forward neighbour
`q + e_μ`. -/
theorem reg_cross_loc (U : Link d s N → SU2) {εp : ℝ} (hεp : 0 ≤ εp) (q : Block d N) (μ : Fin d)
    (hP : ∀ x : Site d s N, (blk x = q ∨ blk x = q + Pi.single μ 1) → ∀ κ ν : Fin d,
      qd (plaqT U x κ ν) SU2.one ≤ εp) :
    ∀ (n : ℕ) (r : Cell d s), (r μ).val + 1 = s →
      ∑ j ∈ Finset.univ.filter (· ≠ μ), (r j).val = n →
      qd (gaugeT (axGauge U) U (siteEquiv s N d (q, r), μ)) SU2.one ≤
        qd (coarseLink U q μ) SU2.one + n * ((1 + 2 * regLen d s) * εp) := by
  have hint : ∀ (q' : Block d N), (q' = q ∨ q' = q + Pi.single μ 1) → ∀ (r : Cell d s) (κ : Fin d),
      (r κ).val + 1 < s →
      qd (gaugeT (axGauge U) U (siteEquiv s N d (q', r), κ)) SU2.one ≤ regLen d s * εp :=
    fun q' hq' r κ h => reg_internal_le U q' hεp
      (fun r κ μ' _ _ => hP _ (by rw [blk_siteEquiv]; exact hq') κ μ') r κ h
  intro n
  induction n with
  | zero =>
    intro r hμ hsum
    have hr : r = lineCell μ ⟨s - 1, by have := NeZero.pos s; omega⟩ := by
      funext j
      by_cases hj : j = μ
      · subst hj; ext; simp [lineCell]; omega
      · have := (Finset.sum_eq_zero_iff.mp hsum) j (by simp [hj])
        ext; simp [lineCell, Function.update_of_ne hj, this]
    rw [hr, cross_axis_eq_coarse]; simp
  | succ n ih =>
    intro r hμ hsum
    obtain ⟨κ, hκF, hκ0⟩ : ∃ κ ∈ Finset.univ.filter (· ≠ μ), (r κ).val ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [Finset.sum_eq_zero hcon] at hsum; omega
    have hκne : κ ≠ μ := by simpa using hκF
    set r' := cellPred r κ with hr'
    have hr'μ : r' μ = r μ := cellPred_val_ne (Ne.symm hκne)
    have hr'κ : (r' κ).val + 1 = (r κ).val := by rw [hr', cellPred_val_self]; omega
    have hr'κs : (r' κ).val + 1 < s := by rw [hr'κ]; exact (r κ).isLt
    have hsum' : ∑ j ∈ Finset.univ.filter (· ≠ μ), (r' j).val = n := by
      have := sum_cellPred r κ _ hκF hκ0
      rw [show cellPred r κ = r' from rfl] at this
      omega
    have hIH := ih r' (by rw [hr'μ]; exact hμ) hsum'
    set x' := siteEquiv s N d (q, r') with hx'
    have hxκ : x' + unitVec κ = siteEquiv s N d (q, r) := by
      rw [hx', ← siteEquiv_update q r' κ (r κ) (by omega), hr', update_cellPred]
    have hxμ : x' + unitVec μ =
        siteEquiv s N d (q + Pi.single μ 1, Function.update r' μ 0) :=
      siteEquiv_cross q r' μ (by rw [hr'μ]; exact hμ)
    have hA := hint q (Or.inl rfl) r' κ hr'κs
    have hC : qd (gaugeT (axGauge U) U (x' + unitVec μ, κ)) SU2.one ≤ regLen d s * εp := by
      rw [hxμ]; refine hint _ (Or.inr rfl) _ κ ?_
      rw [Function.update_of_ne hκne]; exact hr'κs
    have hstep := qd_plaq_step (gaugeT (axGauge U) U (x', κ))
      (gaugeT (axGauge U) U (x' + unitVec κ, μ)) (gaugeT (axGauge U) U (x' + unitVec μ, κ))
      (gaugeT (axGauge U) U (x', μ))
    rw [← plaqT_unfold, qd_plaqT_gaugeT, hxκ] at hstep
    have hp := hP x' (Or.inl (by rw [hx', blk_siteEquiv])) κ μ
    have htri := qd_triangle (gaugeT (axGauge U) U (siteEquiv s N d (q, r), μ))
      (gaugeT (axGauge U) U (x', μ)) SU2.one
    push_cast
    nlinarith

/-- **BLOCK-LOCAL NONABELIAN REGULARITY.**  Let `W` be in block-axial gauge with coarse field `1`
(tree links and axis links `1`; this holds a.s. under `condLaw5 β 1`).  If every plaquette based
in the block of `ℓ` or in the forward neighbour block `blk ℓ + e_{ℓ.2}` satisfies
`‖U_p − 1‖ ≤ t`, then `‖W_ℓ − 1‖ ≤ regConst d s · t`.  No other plaquette enters; the
tree/axis gauge hypotheses `hT`, `hA` are stated torus-wide but used only on these two blocks. -/
theorem qd_link_le_local (W : Link d s N → SU2) (hT : ∀ ℓ, IsTree ℓ → W ℓ = 1)
    (hA : ∀ qμ, W (axLink qμ) = 1) {t : ℝ} (ht : 0 ≤ t) (ℓ : Link d s N)
    (hP : ∀ y : Site d s N, (blk y = blk ℓ.1 ∨ blk y = blk ℓ.1 + Pi.single ℓ.2 1) →
      ∀ κ ν : Fin d, qd (plaqT W y κ ν) SU2.one ≤ t) :
    qd (W ℓ) SU2.one ≤ regConst d s * t := by
  obtain ⟨x, μ⟩ := ℓ
  obtain ⟨⟨q, r⟩, rfl⟩ := (siteEquiv s N d).surjective x
  simp only [blk_siteEquiv] at hP
  have hg := gaugeFix_of_tree W hT
  have hr := (r μ).isLt
  rcases Nat.lt_or_ge ((r μ).val + 1) s with h | h
  · have := reg_internal_le W q ht
      (fun r κ μ' _ _ => hP _ (Or.inl (by rw [blk_siteEquiv])) κ μ') r μ h
    rw [hg] at this
    have h3 : (regLen d s : ℝ) * t ≤ regConst d s * t := by
      refine mul_le_mul_of_nonneg_right ?_ ht
      unfold regConst; push_cast; nlinarith [(regLen d s).cast_nonneg (α := ℝ)]
    linarith
  · have h1 := reg_cross_loc W ht q μ hP _ r (by omega) rfl
    rw [hg] at h1
    have hV : qd (coarseLink W q μ) SU2.one = 0 := by
      have := congrFun (coarseV_of_tree W hT) (q, μ)
      simp only [coarseV] at this
      rw [this, hA]; exact qd_self _
    have h2 : ((∑ j ∈ Finset.univ.filter (· ≠ μ), (r j).val : ℕ) : ℝ) ≤ regLen d s := by
      exact_mod_cast sum_lt_le_regLen r μ
    have h4 : 0 ≤ (1 + 2 * (regLen d s : ℝ)) * t := by positivity
    have h5 : ((∑ j ∈ Finset.univ.filter (· ≠ μ), (r j).val : ℕ) : ℝ) * ((1 + 2 * regLen d s) * t) ≤
        regConst d s * t :=
      calc _ ≤ (regLen d s : ℝ) * ((1 + 2 * regLen d s) * t) := mul_le_mul_of_nonneg_right h2 h4
        _ = _ := by unfold regConst; push_cast; ring
    rw [hV, zero_add] at h1
    linarith

/-- A link within chordal distance `s p/(2√β)` of `1` (with `s p ≤ 2√β`) is in the open upper
hemisphere and has block-unit chart coordinates `≤ p`. -/
theorem small_of_qd {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (hsp : (s : ℝ) * p ≤ 2 * Real.sqrt β)
    (u : SU2) (h : qd u SU2.one ≤ (s : ℝ) * p / (2 * Real.sqrt β)) :
    0 < u.a0 ∧ ∀ α, |Real.sqrt β / s * chartInv u α| ≤ p := by
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  set τ := (s : ℝ) * p / (2 * Real.sqrt β) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hτ1 : τ ≤ 1 := by rw [hτ, div_le_one (by positivity)]; exact hsp
  have hc : chord u ≤ τ ^ 2 := chord_le_of_qd h
  simp only [chord] at hc
  have hn := u.norm_sq
  have ha0 : 1 / 2 ≤ u.a0 := by nlinarith
  have hcomp : ∀ a : ℝ, a ^ 2 + u.a0 ^ 2 ≤ 1 → |Real.sqrt β / s * (a / u.a0)| ≤ p := by
    intro a ha
    have ha2 : a ^ 2 ≤ τ ^ 2 := by nlinarith
    have haτ : |a| ≤ τ := by
      rw [← Real.sqrt_sq_eq_abs, show τ = Real.sqrt (τ ^ 2) by rw [Real.sqrt_sq hτ0]]
      exact Real.sqrt_le_sqrt ha2
    have e : |Real.sqrt β / s * (a / u.a0)| = Real.sqrt β * |a| / (s * u.a0) := by
      rw [abs_mul, abs_div, abs_div, abs_of_pos hsβ, abs_of_pos hs,
        abs_of_pos (show (0 : ℝ) < u.a0 by linarith)]; ring
    rw [e, div_le_iff₀ (by nlinarith)]
    have : Real.sqrt β * τ = (s : ℝ) * p / 2 := by rw [hτ]; field_simp
    have k1 := mul_le_mul_of_nonneg_left haτ hsβ.le
    have k2 : (s : ℝ) * p / 2 ≤ p * (s * u.a0) := by nlinarith [mul_nonneg hp hs.le]
    linarith
  refine ⟨by linarith, fun α => ?_⟩
  fin_cases α
  · simpa [chartInv] using hcomp u.a1 (by nlinarith [sq_nonneg u.a2, sq_nonneg u.a3])
  · simpa [chartInv] using hcomp u.a2 (by nlinarith [sq_nonneg u.a1, sq_nonneg u.a3])
  · simpa [chartInv] using hcomp u.a3 (by nlinarith [sq_nonneg u.a1, sq_nonneg u.a2])

/-! ## Part E. The collar set and its N-uniform probability -/

/-- Block `b` is in the collar of block `q`: `b − q ∈ {−1, 0, 1}^d` (the `3^d` blocks at
`ℓ^∞`-distance `≤ 1`). -/
def InCollar (q b : Block d N) : Prop := ∀ i, b i - q i = 0 ∨ b i - q i = 1 ∨ b i - q i = -1

/-- **THE COLLAR EXTERIOR SET** `G_col(q)`: every exterior free link based in a collar block of
`q` has `a₀ > 0` and block-unit chart coordinates `≤ p`.  Links based outside the collar are
unconstrained.  At most `3^d · d · s^d` links are constrained, independently of `N`. -/
def GCol (β p : ℝ) (q : Block d N) : Set (EL d s N q → SU2) :=
  {e | ∀ c : EL d s N q, InCollar q (blk c.1.1.1.1) →
    0 < (e c).a0 ∧ ∀ α, |Real.sqrt β / s * chartInv (e c) α| ≤ p}

theorem extSmall_subset_GCol (β p : ℝ) (q : Block d N) :
    ExtSmall (d := d) (s := s) (N := N) β p q ⊆ GCol β p q :=
  fun _ he c _ => he c

/-- Null sets of the coarse-conditioned law: anything avoided by every gauge-fixed
configuration with coarse field `1`. -/
theorem condLaw5_one_null (β : ℝ) {S : Set (Link d s N → SU2)} (hS : MeasurableSet S)
    (h : ∀ c, cfg1 c ∉ S) : condLaw5 β (fun _ => (1 : SU2)) S = 0 := by
  rw [← lintegral_indicator_one hS, lintegral_condLaw5 β _ _ (measurable_one.indicator hS)]
  have : ∀ c : NT d s N → SU2, boltz β (setAx (fun _ => (1 : SU2)) (comb c)) *
      S.indicator 1 (setAx (fun _ => (1 : SU2)) (comb c)) = 0 := fun c => by
    rw [Set.indicator_of_notMem (show setAx (fun _ => (1 : SU2)) (comb c) ∉ S from h c), mul_zero]
  simp_rw [this, lintegral_zero, mul_zero]

/-- Almost surely under `condLaw5 β 1`: tree links and axis links are `1`. -/
theorem ae_gauge (β : ℝ) :
    ∀ᵐ W ∂condLaw5 (d := d) (s := s) (N := N) β (fun _ => 1),
      (∀ ℓ, IsTree ℓ → W ℓ = 1) ∧ ∀ qμ, W (axLink qμ) = 1 := by
  refine (ae_all_iff.mpr fun ℓ => ?_).and (ae_all_iff.mpr fun qμ => ?_)
  · by_cases h : IsTree ℓ
    · have hS : MeasurableSet {W : Link d s N → SU2 | W ℓ ≠ 1} :=
        ((measurable_pi_apply ℓ) (measurableSet_singleton 1)).compl
      have := condLaw5_one_null β hS fun c => by
        simp [cfg1, setAx_comb_tree _ c ℓ h]
      exact ae_iff.mpr (by simpa [h] using this)
    · exact Filter.Eventually.of_forall fun W h' => absurd h' h
  · have hS : MeasurableSet {W : Link d s N → SU2 | W (axLink qμ) ≠ 1} :=
      ((measurable_pi_apply _) (measurableSet_singleton 1)).compl
    have := condLaw5_one_null β hS fun c => by
      simp [cfg1, setAx_axLink]
    exact ae_iff.mpr (by simpa using this)

theorem blk_add_unitVec (x : Site d s N) (μ : Fin d) :
    blk (x + unitVec μ) = blk x ∨ blk (x + unitVec μ) = blk x + Pi.single μ 1 := by
  obtain ⟨⟨q, r⟩, rfl⟩ := (siteEquiv s N d).surjective x
  rcases Nat.lt_or_ge ((r μ).val + 1) s with h | h
  · left
    rw [← siteEquiv_update q r μ ⟨(r μ).val + 1, h⟩ rfl, blk_siteEquiv, blk_siteEquiv]
  · right
    have := (r μ).isLt
    rw [siteEquiv_cross q r μ (by omega), blk_siteEquiv, blk_siteEquiv]

/-- The block offset `w − 1 ∈ {−1, 0, 1}^d` coded by `w : Fin d → Fin 3`. -/
def off (w : Fin d → Fin 3) : Block d N := fun i => (((w i).val : ℕ) : ZMod N) - 1

omit [NeZero N] in
theorem exists_off {q b : Block d N} (h : InCollar q b) : ∃ w : Fin d → Fin 3, b = q + off w := by
  classical
  refine ⟨fun i => if b i - q i = 0 then 1 else if b i - q i = 1 then 2 else 0, ?_⟩
  funext i
  have hb : b i = q i + (b i - q i) := by ring
  simp only [Pi.add_apply, off]
  split_ifs with h0 h1
  · rw [hb, h0]; simp
  · rw [hb, h1, show ((2 : Fin 3) : ℕ) = 2 from rfl]; push_cast; ring
  · rcases h i with h' | h' | h'
    · exact absurd h' h0
    · exact absurd h' h1
    · rw [hb, h', show ((0 : Fin 3) : ℕ) = 0 from rfl]; push_cast; ring

/-- The `N`-free index set of the union bound: collar offset, link direction, which of the two
blocks, in-block position, plaquette orientation. -/
abbrev CIdx (d s : ℕ) := (Fin d → Fin 3) × Fin d × Bool × Cell d s × Fin d × Fin d

/-- The number of collar plaquette events, `3^d · d · 2 · s^d · d · d`. -/
def collarCard (d s : ℕ) : ℕ := 3 ^ d * d * 2 * s ^ d * d * d

omit [NeZero s] in
theorem card_CIdx : Fintype.card (CIdx d s) = collarCard d s := by
  simp [CIdx, collarCard, Fintype.card_prod]; ring

/-- The plaquette base point of an index. -/
noncomputable def siteI (q : Block d N) (i : CIdx d s) : Site d s N :=
  siteEquiv s N d (q + off i.1 + (if i.2.2.1 then Pi.single i.2.1 1 else 0), i.2.2.2.1)

/-- The plaquette threshold: `θ = (τ/R)²/2`, `τ = s p/(2√β)`, `R = regConst d s`. -/
noncomputable def plaqThr (d s : ℕ) (β p : ℝ) : ℝ :=
  ((s : ℝ) * p / (2 * Real.sqrt β) / regConst d s) ^ 2 / 2

/-- **The N-free failure probability of the collar set**:
`η(β, p) = collarCard d s · meanDevBound d s β / plaqThr d s β p`. -/
noncomputable def etaCol (d s : ℕ) (β p : ℝ) : ℝ :=
  collarCard d s * (meanDevBound d s β / plaqThr d s β p)

/-- Outside the collar set, some collar plaquette deviates by more than `θ`. -/
theorem bad_subset (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p)
    (hsp : (s : ℝ) * p ≤ 2 * Real.sqrt β) (q : Block d N) (W : Link d s N → SU2)
    (hT : ∀ ℓ, IsTree ℓ → W ℓ = 1) (hA : ∀ qμ, W (axLink qμ) = 1)
    (hW : extOf q W ∉ GCol β p q) :
    ∃ i : CIdx d s, plaqThr d s β p < pdev W (siteI q i) i.2.2.2.2.1 i.2.2.2.2.2 := by
  have hR : (0 : ℝ) < regConst d s := by have := regConst_pos hs hd; linarith
  simp only [GCol, Set.mem_setOf_eq, not_forall] at hW
  obtain ⟨c, hcol, hc⟩ := hW
  set ℓ := c.1.1.1 with hℓ
  set τ := (s : ℝ) * p / (2 * Real.sqrt β) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hq : ¬ qd (W ℓ) SU2.one ≤ τ := fun h => hc (small_of_qd hβ hp hsp _ h)
  set t := τ / regConst d s with htdef
  have ht0 : 0 ≤ t := by positivity
  have hloc : ¬ ∀ y : Site d s N, (blk y = blk ℓ.1 ∨ blk y = blk ℓ.1 + Pi.single ℓ.2 1) →
      ∀ κ ν : Fin d, qd (plaqT W y κ ν) SU2.one ≤ t := by
    intro hall
    have := qd_link_le_local W hT hA ht0 ℓ hall
    rw [htdef, mul_div_cancel₀ _ hR.ne'] at this
    exact hq this
  push Not at hloc
  obtain ⟨y, hy, κ, ν, hyq⟩ := hloc
  obtain ⟨w, hw⟩ := exists_off hcol
  refine ⟨(w, ℓ.2, decide (blk y = blk ℓ.1 + Pi.single ℓ.2 1), cellOf y, κ, ν), ?_⟩
  have hsite : siteI q (w, ℓ.2, decide (blk y = blk ℓ.1 + Pi.single ℓ.2 1), cellOf y, κ, ν) = y := by
    simp only [siteI]
    conv_rhs => rw [← siteEquiv_blk_cellOf y]
    congr 2
    by_cases h2 : blk y = blk ℓ.1 + Pi.single ℓ.2 1
    · simp only [h2, decide_true, if_true]; rw [← hw]
    · have h1 : blk y = blk ℓ.1 := hy.resolve_right h2
      simp only [h2, decide_false]; rw [h1, ← hw]; simp
  simp only [hsite]
  by_contra hle
  push Not at hle
  have h1 := qd_le_sqrt_halfTr (plaqT W y κ ν)
  have h2 : Real.sqrt (2 * (1 - SU2.halfTr (plaqT W y κ ν))) ≤ t := by
    rw [show t = Real.sqrt (t ^ 2) by rw [Real.sqrt_sq ht0]]
    refine Real.sqrt_le_sqrt ?_
    have : pdev W y κ ν ≤ t ^ 2 / 2 := by
      have e : plaqThr d s β p = t ^ 2 / 2 := rfl
      rw [← e]; exact hle
    unfold pdev at this; linarith
  linarith

theorem plaqThr_pos (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hβ : 0 < β) (hp : 0 < p) :
    0 < plaqThr d s β p := by
  have hR : (0 : ℝ) < regConst d s := by have := regConst_pos hs hd; linarith
  have hs0 : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  unfold plaqThr
  have : 0 < (s : ℝ) * p / (2 * Real.sqrt β) / regConst d s := by
    have := Real.sqrt_pos.mpr hβ; positivity
  positivity

/-- **(b) THE COLLAR SET HAS N-UNIFORM PROBABILITY.**  For `s, d ≥ 2`, `β ≥ 1`, `p > 0`,
`s²p² ≤ β`, every torus size `N` and every block `q`:
`P_{condLaw5 β 1}(ext W ∈ G_col(q)) ≥ 1 − η(β,p)`, with `η = etaCol d s β p` a closed-form
function of `(d, s, β, p)` only.  Proof: a.s. gauge structure, block-local regularity, union
bound over `collarCard d s` collar plaquettes, Markov, and the translation-averaged Gibbs bound
`E[1 − ½ tr U_p] ≤ meanDevBound d s β`. -/
theorem collar_prob_ge (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hβ : 1 ≤ β) (hp : 0 < p)
    (hsp : (s : ℝ) ^ 2 * p ^ 2 ≤ β) (q : Block d N) :
    1 - etaCol d s β p ≤
      (condLaw5 β (fun _ => 1) {W : Link d s N → SU2 | extOf q W ∈ GCol β p q}).toReal := by
  have hβ0 : 0 < β := by linarith
  have hs0 : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hsp' : (s : ℝ) * p ≤ 2 * Real.sqrt β := by
    have : (s : ℝ) * p ≤ Real.sqrt β := by
      rw [show (s : ℝ) * p = Real.sqrt (((s : ℝ) * p) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (by rw [mul_pow]; exact hsp)
    linarith [Real.sqrt_nonneg β]
  set μ := condLaw5 (d := d) (s := s) (N := N) β (fun _ => 1)
  set θ := plaqThr d s β p
  have hθ := plaqThr_pos hs hd hβ0 hp
  set A : CIdx d s → Set (Link d s N → SU2) :=
    fun i => {W | θ < pdev W (siteI q i) i.2.2.2.2.1 i.2.2.2.2.2}
  set S := {W : Link d s N → SU2 | extOf q W ∈ GCol β p q}
  have hsub : Sᶜ ≤ᵐ[μ] ⋃ i, A i := by
    filter_upwards [ae_gauge β] with W hW hWS
    obtain ⟨i, hi⟩ := bad_subset hs hd hβ0 hp.le hsp' q W hW.1 hW.2 hWS
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have hAi : ∀ i, μ (A i) ≤ ENNReal.ofReal (meanDevBound d s β / θ) := by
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
    exact ENNReal.div_le_div_right (lintegral_pdev_le hβ _ _ _) _
  have hbad : μ Sᶜ ≤ ENNReal.ofReal (etaCol d s β p) := by
    refine (measure_mono_ae hsub).trans ((measure_iUnion_fintype_le μ A).trans ?_)
    refine (Finset.sum_le_sum fun i _ => hAi i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, card_CIdx, nsmul_eq_mul, etaCol,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have hbadR : μ.real Sᶜ ≤ etaCol d s β p := by
    have h0 : 0 ≤ etaCol d s β p := by
      unfold etaCol meanDevBound
      have : 0 ≤ Real.log (6 * Real.sqrt β) := Real.log_nonneg (by
        have : 1 ≤ Real.sqrt β := by
          rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hβ
        linarith)
      positivity
    exact ENNReal.toReal_le_of_le_ofReal h0 hbad
  have h1 : (1 : ℝ) ≤ μ.real S + μ.real Sᶜ := by
    calc (1 : ℝ) = μ.real Set.univ := by simp
      _ = μ.real (S ∪ Sᶜ) := by rw [Set.union_compl_self]
      _ ≤ _ := measureReal_union_le _ _
  show 1 - etaCol d s β p ≤ μ.real S
  linarith

/-! ## Part F. The N-uniform limit of the collar probability -/

open Filter Topology

/-- Closed form of `η` along `p = β^{1/8}`. -/
theorem etaCol_eq (hs : 2 ≤ s) (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β) :
    etaCol d s β (β ^ (1 / 8 : ℝ)) =
      (collarCard d s * (8 * (regConst d s : ℝ) ^ 2 / (s : ℝ) ^ 2) *
          (8 * (s : ℝ) ^ d * d ^ 2 + 4 * d * (s : ℝ) ^ d * Real.log 6)) * (β ^ (1 / 4 : ℝ))⁻¹ +
        (collarCard d s * (8 * (regConst d s : ℝ) ^ 2 / (s : ℝ) ^ 2) * (2 * d * (s : ℝ) ^ d)) *
          (Real.log β / β ^ (1 / 4 : ℝ)) := by
  have hR : (0 : ℝ) < regConst d s := by have := regConst_pos hs hd; linarith
  have hs0 : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
  have hsqp : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hp2 : (β ^ (1 / 8 : ℝ)) ^ 2 = β ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le]; norm_num
  have hu : 0 < β ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hβ _
  have hlog : Real.log (6 * Real.sqrt β) = Real.log 6 + Real.log β / 2 := by
    rw [Real.log_mul (by norm_num) hsqp.ne', Real.log_sqrt hβ.le]
  unfold etaCol meanDevBound plaqThr
  rw [div_pow, div_pow, mul_pow, mul_pow, hp2, hsq, hlog]
  field_simp
  ring

theorem tendsto_etaCol (hs : 2 ≤ s) (hd : 2 ≤ d) :
    Tendsto (fun β : ℝ => etaCol d s β (β ^ (1 / 8 : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun β : ℝ => (β ^ (1 / 4 : ℝ))⁻¹) atTop (𝓝 0) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).inv_tendsto_atTop
  have h2 : Tendsto (fun β : ℝ => Real.log β / β ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
  have h := (h1.const_mul (collarCard d s * (8 * (regConst d s : ℝ) ^ 2 / (s : ℝ) ^ 2) *
      (8 * (s : ℝ) ^ d * d ^ 2 + 4 * d * (s : ℝ) ^ d * Real.log 6))).add
    (h2.const_mul (collarCard d s * (8 * (regConst d s : ℝ) ^ 2 / (s : ℝ) ^ 2) *
      (2 * d * (s : ℝ) ^ d)))
  rw [mul_zero, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  exact (etaCol_eq hs hd hβ).symm

/-- **(b), N-UNIFORM FORM.**  One β-threshold for every torus size `L` and every block `q`:
`P_{condLaw5 β 1}(ext W ∈ G_col(q)) ≥ 1 − η(β)` with `η(β) = etaCol d s β β^{1/8} → 0`. -/
theorem collar_prob_uniform (hs : 2 ≤ s) (hd : 2 ≤ d) :
    Tendsto (fun β : ℝ => etaCol d s β (β ^ (1 / 8 : ℝ))) atTop (𝓝 0) ∧
    ∀ᶠ β : ℝ in atTop, ∀ (L : ℕ) [NeZero L] (q : Block d L),
      1 - etaCol d s β (β ^ (1 / 8 : ℝ)) ≤
        (condLaw5 β (fun _ => 1)
          {W : Link d s L → SU2 | extOf q W ∈ GCol β (β ^ (1 / 8 : ℝ)) q}).toReal := by
  refine ⟨tendsto_etaCol hs hd, ?_⟩
  filter_upwards [eventually_spβ (s := s), eventually_ge_atTop (1 : ℝ)] with β hspβ hβ
  intro L _ q
  have hp : 0 < β ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hsq : 0 ≤ (s : ℝ) ^ 2 * (β ^ (1 / 8 : ℝ)) ^ 2 := by positivity
  exact collar_prob_ge hs hd hβ hp (by linarith) q

/-- Explicit `ε`–`β₀` form: for every `ε > 0` there is `β₀` such that for all `β ≥ β₀`, all
torus sizes and all blocks, `P(ext W ∈ G_col(q)) ≥ 1 − ε`. -/
theorem collar_prob_eps (hs : 2 ≤ s) (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (L : ℕ) [NeZero L] (q : Block d L),
      1 - ε ≤ (condLaw5 β (fun _ => 1)
        {W : Link d s L → SU2 | extOf q W ∈ GCol β (β ^ (1 / 8 : ℝ)) q}).toReal := by
  obtain ⟨h1, h2⟩ := collar_prob_uniform (d := d) (s := s) hs hd
  have h3 := h1.eventually (gt_mem_nhds hε)
  obtain ⟨β₀, hβ₀⟩ := (h2.and h3).exists_forall_of_atTop
  exact ⟨β₀, fun β hβ L _ q => by
    have := (hβ₀ β hβ).1 L q
    linarith [(hβ₀ β hβ).2]⟩

/-! ## Part G. (a) The local bridge on the collar set -/

/-- Base block of each link of a plaquette: `blk x + v` with `v ∈ {0,1}^d`. -/
theorem linkPos_blk (x : Site d s N) (μ ν : Fin d) (k : Fin 4) :
    ∃ v : Block d N, (∀ i, v i = 0 ∨ v i = 1) ∧ blk (linkPos x μ ν k).1 = blk x + v := by
  have h01 : ∀ κ : Fin d, ∀ i, (Pi.single κ (1 : ZMod N) : Block d N) i = 0 ∨
      (Pi.single κ (1 : ZMod N) : Block d N) i = 1 := by
    intro κ i
    by_cases h : i = κ
    · subst h; right; simp
    · left; simp [h]
  have hstep : ∀ κ : Fin d, ∃ v : Block d N, (∀ i, v i = 0 ∨ v i = 1) ∧
      blk (x + unitVec κ) = blk x + v := by
    intro κ
    rcases blk_add_unitVec x κ with h | h
    · exact ⟨0, fun i => Or.inl rfl, by rw [h, add_zero]⟩
    · exact ⟨_, h01 κ, h⟩
  fin_cases k
  · exact ⟨0, fun i => Or.inl rfl, by simp [linkPos, plaqPos]⟩
  · simpa [linkPos, plaqPos] using hstep μ
  · simpa [linkPos, plaqPos] using hstep ν
  · exact ⟨0, fun i => Or.inl rfl, by simp [linkPos, plaqPos]⟩

/-- **Collar geometry.**  If one link of a plaquette is based in block `q`, every link of that
plaquette is based in a collar block of `q`. -/
theorem collar_of_plaq (q : Block d N) (x : Site d s N) (μ ν : Fin d) (k k' : Fin 4)
    (h : blk (linkPos x μ ν k).1 = q) : InCollar q (blk (linkPos x μ ν k').1) := by
  obtain ⟨v, hv, hk⟩ := linkPos_blk x μ ν k
  obtain ⟨v', hv', hk'⟩ := linkPos_blk x μ ν k'
  intro i
  rw [hk', ← h, hk]
  have : (blk x + v') i - (blk x + v) i = v' i - v i := by simp only [Pi.add_apply]; ring
  rw [this]
  rcases hv i with a | a <;> rcases hv' i with b | b <;> rw [a, b] <;> simp

noncomputable instance (q b : Block d N) : Decidable (InCollar q b) := Classical.propDecidable _

/-- Replace every exterior link outside the collar by `1`. -/
noncomputable def patchE (q : Block d N) (e : EL d s N q → SU2) : EL d s N q → SU2 :=
  fun c => if InCollar q (blk c.1.1.1.1) then e c else 1

theorem patchE_mem {β p : ℝ} (hp : 0 ≤ p) (q : Block d N) {e : EL d s N q → SU2}
    (he : e ∈ GCol β p q) : patchE q e ∈ ExtSmall β p q := by
  intro c
  by_cases hc : InCollar q (blk c.1.1.1.1)
  · simp only [patchE, if_pos hc]; exact he c hc
  · simp only [patchE, if_neg hc]
    exact one_mem_ExtSmall (d := d) (s := s) (N := N) (β := β) hp q c

theorem merge_patchE (q : Block d N) (a : BL d s N q → SU2) (e : EL d s N q → SU2)
    (ℓ : Link d s N) (h : InCollar q (blk ℓ.1)) :
    merge q a e ℓ = merge q a (patchE q e) ℓ := by
  by_cases hf : IsFree ℓ
  · rw [merge, merge, freeCfg_free _ hf, freeCfg_free _ hf]
    by_cases hb : blk ℓ.1 = q
    · simp only [eSplitB, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
      rw [dif_pos hb, dif_pos hb]
    · simp only [eSplitB, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
      rw [dif_neg hb, dif_neg hb]
      simp only [patchE]
      exact (if_pos h).symm
  · rw [merge, merge, freeCfg_nonfree _ hf, freeCfg_nonfree _ hf]

theorem Tloc_patchE (q : Block d N) (a : BL d s N q → SU2) (e : EL d s N q → SU2) :
    Tloc q (merge q a e) = Tloc q (merge q a (patchE q e)) := by
  unfold Tloc
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ =>
    Finset.sum_congr rfl fun ν _ => ?_
  split_ifs with hT hμν <;> try rfl
  obtain ⟨k, hk⟩ := hT
  have hq : blk (linkPos x μ ν k).1 = q := by
    simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hk; exact hk.2
  rw [plaqT_congr (merge q a e) (merge q a (patchE q e)) x μ ν
    (fun k' => merge_patchE q a e _ (collar_of_plaq q x μ ν k k' hq))]

theorem continuous_Tloc (q : Block d N) : Continuous (Tloc (s := s) q) := by
  unfold Tloc
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun μ _ =>
    continuous_finsetSum _ fun ν _ => ?_
  split_ifs
  · exact continuous_const.sub (continuous_a0.comp (continuous_plaqT x μ ν))
  · exact continuous_const
  · exact continuous_const

/-- The one-block kernel depends on the exterior only through the action of the plaquettes
touching the block (the far factor cancels against the normaliser). -/
theorem specK_eq_Tloc (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) :
    specK β q e =
      (∫⁻ a, ENNReal.ofReal (Real.exp (-(β * Tloc q (merge q a e)))) ∂prodHaar (BL d s N q))⁻¹ •
        (prodHaar (BL d s N q)).withDensity
          fun a => ENNReal.ofReal (Real.exp (-(β * Tloc q (merge q a e)))) := by
  obtain ⟨g, hg⟩ : ∃ g : (BL d s N q → SU2) → ℝ≥0∞,
      g = fun a => ENNReal.ofReal (Real.exp (-(β * Tloc q (merge q a e)))) := ⟨_, rfl⟩
  rw [← hg]
  have hgm : Measurable g := by
    rw [hg]
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((continuous_Tloc q).measurable.comp (measurable_merge_left q e)).const_mul β).neg)
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0∞,
      C = ENNReal.ofReal (Real.exp (-(β * Ffar q (merge q (fun _ => 1) e)))) := ⟨_, rfl⟩
  have hC0 : C ≠ 0 := by rw [hC]; exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hCt : C ≠ ⊤ := by rw [hC]; exact ENNReal.ofReal_ne_top
  have hb : (fun a => boltz β (merge q a e)) = C • g := by
    funext a
    show boltz β (merge q a e) = C * g a
    rw [hg, hC, boltz, wilsonDev_split q, Ffar_merge q a (fun _ => 1) e, mul_comm,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  have hZ : specZE β q e = C * ∫⁻ a, g a ∂prodHaar (BL d s N q) := by
    rw [specZE, hb]
    exact lintegral_const_mul C hgm
  rw [specK, hb, withDensity_smul C hgm, hZ, smul_smul]
  congr 1
  rw [ENNReal.mul_inv (Or.inl hC0) (Or.inl hCt), mul_comm C⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel hC0 hCt, mul_one]

theorem specK_patchE (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) :
    specK β q e = specK β q (patchE q e) := by
  rw [specK_eq_Tloc, specK_eq_Tloc]
  simp only [Tloc_patchE q _ e]

omit [NeZero s] [NeZero N] in
/-- A nonzero curl entry sits on one of the four links of its plaquette. -/
theorem curlMat_ne_zero {P : (Site d s N × Fin d × Fin d) × Fin 3} {a : AdjForm d s N}
    (h : curlMat (d := d) (s := s) (N := N) P a ≠ 0) :
    ∃ k, a.1 = linkPos P.1.1 P.1.2.1 P.1.2.2 k := by
  by_contra hk
  push Not at hk
  have h0 := hk 0; have h1 := hk 1; have h2 := hk 2; have h3 := hk 3
  simp only [linkPos, plaqPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3
  apply h
  unfold curlMat
  simp [h0, h1, h2, h3]

/-- The linear term `h(e) = −(K ũ(e))|_q` depends on the exterior only through the collar. -/
theorem hE_patchE (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) :
    hE β q e = hE β q (patchE q e) := by
  funext i
  simp only [hE, Matrix.mulVec, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hb : blk j.1.1.1 = q
  · simp only [extU, dif_pos hb]
  by_cases hc : InCollar q (blk j.1.1.1)
  · simp only [extU, dif_neg hb]
    congr 3
    simp only [patchE]
    exact (if_pos hc).symm
  · have hK : axialK (d := d) (s := s) (N := N) i.1 j = 0 := by
      rw [axialK_apply]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun P _ => ?_)
      by_contra hne
      obtain ⟨k, hk⟩ := curlMat_ne_zero (left_ne_zero_of_mul hne)
      obtain ⟨k', hk'⟩ := curlMat_ne_zero (right_ne_zero_of_mul hne)
      have hq : blk (linkPos P.1.1 P.1.2.1 P.1.2.2 k).1 = q := by rw [← hk]; exact i.2
      have := collar_of_plaq q P.1.1 P.1.2.1 P.1.2.2 k k' hq
      rw [← hk'] at this
      exact hc this
    rw [hK, zero_mul, zero_mul]

theorem mE_patchE (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) :
    mE β q e = mE β q (patchE q e) := by
  unfold mE; rw [hE_patchE]

/-- **Transfer of the bridge.**  A `LocalBridgeE` at the patched exterior is a `LocalBridgeE` at
the original exterior: every field depends on `e` only through `specK β q e` and `h(e)`, and
both depend only on the collar. -/
theorem localBridgeE_of_patchE {β P δ εL : ℝ} (q : Block d N) (e : EL d s N q → SU2)
    (h : LocalBridgeE d s N q β (patchE q e) P δ εL) : LocalBridgeE d s N q β e P δ εL := by
  have hspec := specK_patchE β q e
  have hloc : locLawE β q e = locLawE β q (patchE q e) := by unfold locLawE; rw [hspec]
  have hgau : gaussE β q e = gaussE β q (patchE q e) := by unfold gaussE; rw [mE_patchE]
  exact {
    β_pos := h.β_pos
    K_coercive := h.K_coercive
    mean := Kq_mE β q e
    hemi := by rw [hspec]; exact h.hemi
    cmp := by rw [hloc, hgau]; exact h.cmp }

/-- **(a) THE LOCAL BRIDGE ON THE COLLAR SET.**  For `s, d ≥ 2` there is ONE β-threshold such
that for every larger `β`, every torus size `L`, every block `q`, and EVERY exterior
`e ∈ G_col(q)` (only the `≤ 3^d d s^d` collar links constrained), with `p = β^{1/8}`: the block's
kernel `specK β q e` satisfies Stage 9's `LocalBridgeE` with the same constants
(`A p`, `δ_E`, `ε_E`), and `|m(e)_i| ≤ M p`. -/
theorem localBridge_collar (hs : 2 ≤ s) (hd : 2 ≤ d) :
    ∀ᶠ β : ℝ in atTop, ∀ (L : ℕ) [NeZero L] (q : Block d L) (e : EL d s L q → SU2),
      e ∈ GCol β (β ^ (1 / 8 : ℝ)) q →
      LocalBridgeE d s L q β e (boxScale d s * β ^ (1 / 8 : ℝ))
          (deltaE d s β (boxScale d s * β ^ (1 / 8 : ℝ))) (epsE d s β (β ^ (1 / 8 : ℝ))) ∧
        ∀ i, |mE β q e i| ≤ meanConst d s * β ^ (1 / 8 : ℝ) := by
  filter_upwards [(localBridge_uniform (d := d) (s := s) hs hd).1, eventually_gt_atTop (0 : ℝ)]
    with β hβ hβ0
  intro L _ q e he
  have hp : 0 ≤ β ^ (1 / 8 : ℝ) := Real.rpow_nonneg hβ0.le _
  obtain ⟨hb, hm⟩ := hβ L q (patchE q e) (patchE_mem hp q he)
  refine ⟨localBridgeE_of_patchE q e hb, fun i => ?_⟩
  rw [mE_patchE]; exact hm i

/-! ### DLR on the collar set and non-vacuity -/

theorem measurableSet_GCol (β p : ℝ) (q : Block d N) :
    MeasurableSet (GCol (d := d) (s := s) (N := N) β p q) := by
  have : GCol (d := d) (s := s) (N := N) β p q = ⋂ c, {e : EL d s N q → SU2 |
      InCollar q (blk c.1.1.1.1) → 0 < (e c).a0 ∧
        ∀ α, |Real.sqrt β / s * chartInv (e c) α| ≤ p} := by
    ext e; simp [GCol]
  rw [this]
  refine MeasurableSet.iInter fun c => ?_
  by_cases hc : InCollar q (blk c.1.1.1.1)
  · have h2 : {e : EL d s N q → SU2 | InCollar q (blk c.1.1.1.1) → 0 < (e c).a0 ∧
        ∀ α, |Real.sqrt β / s * chartInv (e c) α| ≤ p} = {e : EL d s N q → SU2 | 0 < (e c).a0} ∩
        ⋂ α, {e : EL d s N q → SU2 | |Real.sqrt β / s * chartInv (e c) α| ≤ p} := by
      ext e; simp [hc]
    rw [h2]
    refine (measurableSet_lt measurable_const (SU2.measurable_a0.comp (measurable_pi_apply c))).inter
      (MeasurableSet.iInter fun α => measurableSet_le ?_ measurable_const)
    exact continuous_abs.measurable.comp (measurable_const.mul
      ((measurable_pi_apply α).comp (measurable_chartInv.comp (measurable_pi_apply c))))
  · have h2 : {e : EL d s N q → SU2 | InCollar q (blk c.1.1.1.1) → 0 < (e c).a0 ∧
        ∀ α, |Real.sqrt β / s * chartInv (e c) α| ≤ p} = Set.univ := by
      ext e; simp [hc]
    rw [h2]; exact MeasurableSet.univ

/-- **DLR on the collar set.**  For every measurable `F ≥ 0`,
`E[1_{G_col}(ext W) F(W)] = E[1_{G_col}(ext W) ∫ F(a ∪ ext W) dspecK(ext W)(a)]` under
`condLaw5 β 1`. -/
theorem condLaw5_DLR_GCol (β p : ℝ) (q : Block d N) (F : (Link d s N → SU2) → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ W, (GCol β p q).indicator (fun _ => (1 : ℝ≥0∞)) (extOf q W) * F W
        ∂condLaw5 β (fun _ => 1) =
      ∫⁻ W, (GCol β p q).indicator (fun _ => (1 : ℝ≥0∞)) (extOf q W) *
        ∫⁻ a, F (merge q a (extOf q W)) ∂specK β q (extOf q W) ∂condLaw5 β (fun _ => 1) := by
  have hG := measurableSet_GCol (d := d) (s := s) (N := N) β p q
  have hI : Measurable fun W : Link d s N → SU2 =>
      (GCol β p q).indicator (fun _ => (1 : ℝ≥0∞)) (extOf q W) :=
    (measurable_const.indicator hG).comp (measurable_extOf q)
  rw [condLaw5_DLR β q (fun W => (GCol β p q).indicator (fun _ => (1 : ℝ≥0∞)) (extOf q W) * F W)
    (hI.mul hF)]
  refine lintegral_congr fun W => ?_
  simp only [extOf_merge]
  exact lintegral_const_mul _
    (show Measurable fun a => F (merge q a (extOf q W)) from hF.comp (measurable_merge_left q _))

/-- Non-vacuity: the trivial exterior is in `G_col(q)`. -/
theorem one_mem_GCol {β p : ℝ} (hp : 0 ≤ p) (q : Block d N) :
    (fun _ => (1 : SU2)) ∈ GCol (d := d) (s := s) (N := N) β p q :=
  extSmall_subset_GCol β p q (one_mem_ExtSmall hp q)

/-- Non-vacuity: `G_col` is strictly larger than Stage 9's `G` once some exterior link is
outside the collar (possible only for `N ≥ 4`; for `N ≤ 3` the collar covers the torus and
`G_col = G_p`): an exterior equal to `−1` (lower hemisphere) off the collar and `1` on it is
in `G_col(q)` but not in `G_p(q)`. -/
theorem GCol_ne_ExtSmall {β p : ℝ} (hp : 0 ≤ p) (q : Block d N) (c₀ : EL d s N q)
    (hc₀ : ¬ InCollar q (blk c₀.1.1.1.1)) :
    ∃ e, e ∈ GCol (d := d) (s := s) (N := N) β p q ∧ e ∉ ExtSmall β p q := by
  refine ⟨fun c => if InCollar q (blk c.1.1.1.1) then 1 else BalabanStage4Regularity.negOne, fun c hc => ?_, fun h => ?_⟩
  · simp only [if_pos hc]
    exact one_mem_ExtSmall (d := d) (s := s) (N := N) (β := β) hp q c
  · have := (h c₀).1
    simp only [if_neg hc₀] at this
    simp [BalabanStage4Regularity.negOne] at this
    linarith

/-! ### The Stage 10 headline -/

/-- **HEADLINE (Stage 10): an N-uniform local bridge on an N-uniformly typical exterior set.**
For `s, d ≥ 2`:
1. one β-threshold such that for every larger `β`, every torus size, every block `q` and every
   exterior in the collar set `G_col(q)` (`p = β^{1/8}`), Stage 9's `LocalBridgeE` holds with
   `δ_E, ε_E` (functions of `(d,s,β)` only) and `|m(e)_i| ≤ M p`;
2. `δ_E → 0`, `ε_E → 0`;
3. `η(β) = etaCol d s β β^{1/8} → 0`, and one β-threshold such that for every larger `β`, every
   torus size and every block, `P_{condLaw5 β 1}(ext W ∈ G_col(q)) ≥ 1 − η(β)`. -/
theorem stage10_collar_bridge (hs : 2 ≤ s) (hd : 2 ≤ d) :
    (∀ᶠ β : ℝ in atTop, ∀ (L : ℕ) [NeZero L] (q : Block d L) (e : EL d s L q → SU2),
      e ∈ GCol β (β ^ (1 / 8 : ℝ)) q →
      LocalBridgeE d s L q β e (boxScale d s * β ^ (1 / 8 : ℝ))
          (deltaE d s β (boxScale d s * β ^ (1 / 8 : ℝ))) (epsE d s β (β ^ (1 / 8 : ℝ))) ∧
        ∀ i, |mE β q e i| ≤ meanConst d s * β ^ (1 / 8 : ℝ)) ∧
    Tendsto (fun β : ℝ => deltaE d s β (boxScale d s * β ^ (1 / 8 : ℝ))) atTop (𝓝 0) ∧
    Tendsto (fun β : ℝ => epsE d s β (β ^ (1 / 8 : ℝ))) atTop (𝓝 0) ∧
    Tendsto (fun β : ℝ => etaCol d s β (β ^ (1 / 8 : ℝ))) atTop (𝓝 0) ∧
    (∀ᶠ β : ℝ in atTop, ∀ (L : ℕ) [NeZero L] (q : Block d L),
      1 - etaCol d s β (β ^ (1 / 8 : ℝ)) ≤
        (condLaw5 β (fun _ => 1)
          {W : Link d s L → SU2 | extOf q W ∈ GCol β (β ^ (1 / 8 : ℝ)) q}).toReal) :=
  ⟨localBridge_collar hs hd, tendsto_deltaE hs hd, tendsto_epsE hs hd,
    (collar_prob_uniform hs hd).1, (collar_prob_uniform hs hd).2⟩

/-! ## Axiom audit -/

#print axioms MathIR.YM.BalabanStage10.coordEquiv_add
#print axioms MathIR.YM.BalabanStage10.siteEquiv_add_tB
#print axioms MathIR.YM.BalabanStage10.cellOf_add_tB
#print axioms MathIR.YM.BalabanStage10.blk_add_tB
#print axioms MathIR.YM.BalabanStage10.tB_add_injective
#print axioms MathIR.YM.BalabanStage10.shL_apply
#print axioms MathIR.YM.BalabanStage10.isTree_shL
#print axioms MathIR.YM.BalabanStage10.axLink_shL
#print axioms MathIR.YM.BalabanStage10.isAx_shL
#print axioms MathIR.YM.BalabanStage10.measurable_shW
#print axioms MathIR.YM.BalabanStage10.plaqT_shW
#print axioms MathIR.YM.BalabanStage10.wilsonDev_shW
#print axioms MathIR.YM.BalabanStage10.setAx_comb_shift
#print axioms MathIR.YM.BalabanStage10.measurePreserving_shNT
#print axioms MathIR.YM.BalabanStage10.lintegral_condLaw5_shW
#print axioms MathIR.YM.BalabanStage10.gibbs_pointwise
#print axioms MathIR.YM.BalabanStage10.gibbs_ineq
#print axioms MathIR.YM.BalabanStage10.measurable_cfg1
#print axioms MathIR.YM.BalabanStage10.condZ_one_eq_ofReal
#print axioms MathIR.YM.BalabanStage10.lintegral_wilsonDev_le
#print axioms MathIR.YM.BalabanStage10.pdev_nonneg
#print axioms MathIR.YM.BalabanStage10.continuous_pdev
#print axioms MathIR.YM.BalabanStage10.orbit_pdev_le
#print axioms MathIR.YM.BalabanStage10.card_block
#print axioms MathIR.YM.BalabanStage10.lintegral_pdev_orbit
#print axioms MathIR.YM.BalabanStage10.pdev_diag
#print axioms MathIR.YM.BalabanStage10.pdev_swap
#print axioms MathIR.YM.BalabanStage10.card_site
#print axioms MathIR.YM.BalabanStage10.card_NT_le
#print axioms MathIR.YM.BalabanStage10.neg_log_Zlow_le
#print axioms MathIR.YM.BalabanStage10.lintegral_pdev_le
#print axioms MathIR.YM.BalabanStage10.reg_cross_loc
#print axioms MathIR.YM.BalabanStage10.qd_link_le_local
#print axioms MathIR.YM.BalabanStage10.small_of_qd
#print axioms MathIR.YM.BalabanStage10.extSmall_subset_GCol
#print axioms MathIR.YM.BalabanStage10.condLaw5_one_null
#print axioms MathIR.YM.BalabanStage10.ae_gauge
#print axioms MathIR.YM.BalabanStage10.blk_add_unitVec
#print axioms MathIR.YM.BalabanStage10.exists_off
#print axioms MathIR.YM.BalabanStage10.card_CIdx
#print axioms MathIR.YM.BalabanStage10.bad_subset
#print axioms MathIR.YM.BalabanStage10.plaqThr_pos
#print axioms MathIR.YM.BalabanStage10.collar_prob_ge
#print axioms MathIR.YM.BalabanStage10.etaCol_eq
#print axioms MathIR.YM.BalabanStage10.tendsto_etaCol
#print axioms MathIR.YM.BalabanStage10.collar_prob_uniform
#print axioms MathIR.YM.BalabanStage10.collar_prob_eps
#print axioms MathIR.YM.BalabanStage10.linkPos_blk
#print axioms MathIR.YM.BalabanStage10.collar_of_plaq
#print axioms MathIR.YM.BalabanStage10.patchE_mem
#print axioms MathIR.YM.BalabanStage10.merge_patchE
#print axioms MathIR.YM.BalabanStage10.Tloc_patchE
#print axioms MathIR.YM.BalabanStage10.continuous_Tloc
#print axioms MathIR.YM.BalabanStage10.specK_eq_Tloc
#print axioms MathIR.YM.BalabanStage10.specK_patchE
#print axioms MathIR.YM.BalabanStage10.curlMat_ne_zero
#print axioms MathIR.YM.BalabanStage10.hE_patchE
#print axioms MathIR.YM.BalabanStage10.mE_patchE
#print axioms MathIR.YM.BalabanStage10.localBridgeE_of_patchE
#print axioms MathIR.YM.BalabanStage10.localBridge_collar
#print axioms MathIR.YM.BalabanStage10.measurableSet_GCol
#print axioms MathIR.YM.BalabanStage10.condLaw5_DLR_GCol
#print axioms MathIR.YM.BalabanStage10.one_mem_GCol
#print axioms MathIR.YM.BalabanStage10.GCol_ne_ExtSmall
#print axioms MathIR.YM.BalabanStage10.stage10_collar_bridge

end MathIR.YM.BalabanStage10
