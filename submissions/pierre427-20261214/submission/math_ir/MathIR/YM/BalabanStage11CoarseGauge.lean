/-
  MathIR/YM/BalabanStage11CoarseGauge.lean
  ----------------------------------------
  Bałaban programme, Stage 11 (bridge round 2, 2026-12-02).  Toolchain: the `math_ir` package's
  `leanprover/lean4:v4.32.0`, Mathlib.
  Imports (not edited): `BalabanStage10Collar` (hence Stages 2–9).
  Report: `ym_bridge_round2/BALABAN_STAGE11_REPORT.md`.

  Goal: extend Stage 10 (coarse field `v ≡ 1`) to non-constant coarse fields `v`.  Three claims,
  kept separate:
  (i)   Stage 10's identity-law results (not restated; used as black boxes).
  (ii)  EXACT pure-gauge pushforward.  Hypothesis: `v = cgauge h 1` ("v is a coarse gauge
        transform of the identity"), NOT "all coarse plaquettes are 1".
  (iii) small NONZERO coarse curvature: a volume-averaged, N-uniform estimate only.

  Kernel-checked (axioms `propext, Classical.choice, Quot.sound` at most):
  A. `gaugeT_setAx_comb`, `lintegral_condLaw5_gauge`, `map_gauge_condLaw5`, `condZ_cgauge`:
     for EVERY coarse field `v` and coarse gauge `h`, the block-constant fine gauge map
     `W ↦ W^{liftG h}` pushes `condLaw5 β v` forward to `condLaw5 β v^h` (block-constant gauge
     maps preserve the block-axial gauge; product Haar and the Wilson action are invariant).
  B. (ii) `lintegral_condLaw5_pureGauge`, `lintegral_pdev_pureGauge`, `GColV`,
     `collar_prob_pureGauge_uniform`, `condLaw5_DLR_pureGauge`, `localBridge_pureGauge`,
     `exists_nonconst_pureGauge`; HEADLINE `stage11_pureGauge`.
  B2. `cplaq_pureGauge`, `polyC_pureGauge`: a pure-gauge field has trivial coarse plaquettes
     AND trivial coarse Polyakov loops.
  B3. `map_zmul_condLaw5`, `map_zmul_condLaw5_one`: CENTRE symmetry (the `Z₂` slab flip) is a
     second exact pushforward (measure identities only; that Stage 10's collar/DLR/bridge transfer
     to the flipped law, and that every flat `±1`-loop field is in the orbit of `1`, is [written],
     not formalised).  `flat_not_centralGauge`: a flat field with NON-central Polyakov loop
     `rotT t` is not in `CentralGauge`, which contains `1` and is closed under both maps, so it
     is reached by neither.
  C. (iii) `wilsonDev_le_of_qd`, `condZ_ge_of_small`, `lintegral_wilsonDev_le_v`,
     `lintegral_wilsonDev_small(Coarse)`, `sum_lintegral_pdev_smallCoarse`,
     `sum_prob_pdev_smallCoarse`, `exists_smallCurv_not_pureGauge`; HEADLINE
     `stage11_smallCurvature`.

  classification: derived_lemma.  Classical.
  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - For small NONZERO curvature, no per-plaquette (local) bound and no per-block collar
    probability: only the average over the `N^d` block translates of a plaquette is bounded.
    The exact missing inequality is stated in the report (§5).
  - The small class `SmallCoarse κ` is "links within κ of 1 up to a coarse gauge"; it is linear in
    κ (Lipschitz comparison), so it is useful only for `κ ≪ β^{−3/4}`.  Small plaquette curvature
    does NOT imply membership with an N-independent κ (axial gauge accumulates curvature; Polyakov
    loops cannot be gauged away).
  - The local bridge for pure gauge is Stage 9/10's bridge at the gauge-undone exterior; no new
    Gaussian is built.  No RG step, no repeated blocking, no UV stability, no mass gap.
  - Does NOT verify `src/mlx2/` inference runtime code (`scope: "mlx2_runtime"` is separate).
-/
import MathIR.YM.BalabanStage10Collar

set_option maxHeartbeats 1000000
set_option autoImplicit false

open scoped BigOperators ENNReal Matrix
open Finset
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.BalabanStage11

open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage4Regularity
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage6
open MathIR.YM.BalabanStage7
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage9
open MathIR.YM.BalabanStage10
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar

variable {d s N : ℕ} [NeZero s] [NeZero N]

/-! ## Part A. Coarse gauge transformations and the covariance of `condLaw5` -/

/-- The fine lift of a coarse gauge transformation: constant on every block. -/
def liftG (h : Block d N → SU2) : Site d s N → SU2 := fun x => h (blk x)

/-- The coarse gauge action on a coarse field, `v^h(q,μ) = h(q) v(q,μ) h(q+e_μ)⁻¹`. -/
def cgauge (h : Block d N → SU2) (v : Block d N × Fin d → SU2) : Block d N × Fin d → SU2 :=
  fun qμ => SU2.mul (SU2.mul (h qμ.1) (v qμ)) (SU2.inv (h (qμ.1 + Pi.single qμ.2 1)))

/-- Tree links stay inside their block. -/
theorem blk_tree {ℓ : Link d s N} (h : IsTree ℓ) : blk (ℓ.1 + unitVec ℓ.2) = blk ℓ.1 := by
  obtain ⟨x, μ⟩ := ℓ
  obtain ⟨⟨q, r⟩, rfl⟩ := (siteEquiv s N d).surjective x
  have h2 : (r μ).val + 1 < s := by
    have := h.2; simpa only [cellOf_siteEquiv] using this
  show blk (siteEquiv s N d (q, r) + unitVec μ) = blk (siteEquiv s N d (q, r))
  rw [← siteEquiv_update q r μ ⟨(r μ).val + 1, h2⟩ rfl, blk_siteEquiv, blk_siteEquiv]

theorem blk_axLink (qμ : Block d N × Fin d) : blk (axLink (s := s) qμ).1 = qμ.1 := by
  simp [axLink]

/-- The axis link of `(q, μ)` ends in the block `q + e_μ`. -/
theorem blk_axLink_end (qμ : Block d N × Fin d) :
    blk ((axLink (s := s) qμ).1 + unitVec (axLink (s := s) qμ).2) = qμ.1 + Pi.single qμ.2 1 := by
  obtain ⟨q, μ⟩ := qμ
  have hs := NeZero.pos s
  have hc : ((lineCell μ (⟨s - 1, last_lt⟩ : Fin s)) μ).val + 1 = s := by
    simp only [lineCell, Function.update_self]; omega
  simp only [axLink]
  rw [siteEquiv_cross q _ μ hc, blk_siteEquiv]

/-- **Pointwise covariance.**  A block-constant gauge transformation maps the gauge-fixed
configuration (tree `1`, axis `v`, rest `c`) to the gauge-fixed configuration with axis `v^h`
and rest `c^h`: block-constant transformations preserve the block-axial gauge. -/
theorem gaugeT_setAx_comb (h : Block d N → SU2) (v : Block d N × Fin d → SU2)
    (c : NT d s N → SU2) :
    gaugeT (liftG h) (setAx v (comb c)) = setAx (cgauge h v) (comb (ntShift (liftG h) c)) := by
  funext ℓ
  by_cases hA : IsAx ℓ
  · obtain ⟨qμ, rfl⟩ := hA
    simp only [gaugeT, liftG, setAx_axLink]
    rw [blk_axLink, blk_axLink_end]
    rfl
  · simp only [gaugeT]
    rw [setAx_of_not _ _ hA, setAx_of_not _ _ hA]
    by_cases hT : IsTree ℓ
    · rw [comb_tree _ hT, comb_tree _ hT]
      simp only [liftG]
      rw [blk_tree hT]
      exact (congrArg (fun z => SU2.mul z _) (SU2.mul_one _)).trans (SU2.mul_inv_cancel _)
    · rw [comb_nt _ hT, comb_nt _ hT]
      simp only [ntShift, gaugeTransform, SU2.mul_assoc]

/-- Pointwise inverse of a coarse gauge transformation. -/
def ginv (h : Block d N → SU2) : Block d N → SU2 := fun b => SU2.inv (h b)

theorem measurable_gaugeT_lift (h : Block d N → SU2) :
    Measurable (gaugeT (s := s) (liftG h)) :=
  (continuous_pi fun ℓ => continuous_su2mul (continuous_su2mul continuous_const
    (continuous_apply ℓ)) continuous_const).measurable

theorem gaugeT_ginv_gaugeT (h : Block d N → SU2) (W : Link d s N → SU2) :
    gaugeT (liftG (ginv h)) (gaugeT (liftG h) W) = W := by
  funext ℓ
  simp only [gaugeT, liftG, ginv]
  simp only [← SU2Haar.mul_def, ← SU2Haar.inv_def]
  group

theorem gaugeT_gaugeT_ginv (h : Block d N → SU2) (W : Link d s N → SU2) :
    gaugeT (liftG h) (gaugeT (liftG (ginv h)) W) = W := by
  funext ℓ
  simp only [gaugeT, liftG, ginv]
  simp only [← SU2Haar.mul_def, ← SU2Haar.inv_def]
  group

/-- The gauge map as a measurable equivalence. -/
noncomputable def gEq (h : Block d N → SU2) : (Link d s N → SU2) ≃ᵐ (Link d s N → SU2) where
  toFun := gaugeT (liftG h)
  invFun := gaugeT (liftG (ginv h))
  left_inv W := gaugeT_ginv_gaugeT h W
  right_inv W := gaugeT_gaugeT_ginv h W
  measurable_toFun := measurable_gaugeT_lift h
  measurable_invFun := measurable_gaugeT_lift (ginv h)

theorem coe_gEq (h : Block d N → SU2) : ⇑(gEq (s := s) h) = gaugeT (liftG h) := rfl

/-- Change of variables on the non-tree links. -/
theorem lintegral_gauge_comb (h : Block d N → SU2) (v : Block d N × Fin d → SU2)
    (G : (Link d s N → SU2) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ c, G (gaugeT (liftG h) (setAx v (comb c))) ∂prodHaar (NT d s N) =
      ∫⁻ c, G (setAx (cgauge h v) (comb c)) ∂prodHaar (NT d s N) := by
  simp_rw [gaugeT_setAx_comb]
  exact (measurePreserving_gaugeTransform (src := fun ℓ : NT d s N => ℓ.1.1)
    (dst := fun ℓ : NT d s N => ℓ.1.1 + unitVec ℓ.1.2) (liftG h)).lintegral_comp
    (hG.comp ((measurable_setAx_const (s := s) (cgauge h v)).comp
      (measurable_comb (d := d) (s := s) (N := N))))

/-- The normaliser is coarse-gauge invariant: `Z(v^h) = Z(v)`. -/
theorem condZ_cgauge (β : ℝ) (h : Block d N → SU2) (v : Block d N × Fin d → SU2) :
    condZ (d := d) (s := s) (N := N) β (cgauge h v) = condZ (d := d) (s := s) (N := N) β v := by
  rw [condZ_eq, condZ_eq]
  have : ∀ c : NT d s N → SU2, boltz β (setAx v (comb c)) =
      boltz β (gaugeT (liftG h) (setAx v (comb c))) := fun c => (boltz_gaugeT β _ _).symm
  simp_rw [this]
  exact (lintegral_gauge_comb h v _ (measurable_boltz β)).symm

/-- **COARSE GAUGE COVARIANCE OF THE CONDITIONAL LAW** (lintegral form). For every coarse field
`v`, every coarse gauge transformation `h` and every measurable `F ≥ 0`,
`E_{condLaw5 β v}[F(W^{h})] = E_{condLaw5 β v^h}[F]`. -/
theorem lintegral_condLaw5_gauge (β : ℝ) (h : Block d N → SU2) (v : Block d N × Fin d → SU2)
    (F : (Link d s N → SU2) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ W, F (gaugeT (liftG h) W) ∂condLaw5 β v = ∫⁻ W, F W ∂condLaw5 β (cgauge h v) := by
  rw [lintegral_condLaw5 β v (fun W => F (gaugeT (liftG h) W)) (hF.comp (measurable_gaugeT_lift h)),
    lintegral_condLaw5 β _ F hF, condZ_cgauge]
  congr 1
  have : ∀ c : NT d s N → SU2, boltz β (setAx v (comb c)) * F (gaugeT (liftG h) (setAx v (comb c))) =
      (fun W => boltz β W * F W) (gaugeT (liftG h) (setAx v (comb c))) := fun c => by
    simp only [boltz_gaugeT]
  simp_rw [this]
  exact lintegral_gauge_comb h v _ ((measurable_boltz β).mul hF)

/-- **COARSE GAUGE COVARIANCE** (measure form): the pushforward of `condLaw5 β v` under the
block-constant gauge map `W ↦ W^{liftG h}` is `condLaw5 β v^h`. -/
theorem map_gauge_condLaw5 (β : ℝ) (h : Block d N → SU2) (v : Block d N × Fin d → SU2) :
    Measure.map (gaugeT (liftG h)) (condLaw5 (s := s) β v) = condLaw5 β (cgauge h v) := by
  ext S hS
  rw [Measure.map_apply (measurable_gaugeT_lift h) hS,
    ← lintegral_indicator_one (measurable_gaugeT_lift h hS), ← lintegral_indicator_one hS,
    ← lintegral_condLaw5_gauge β h v _ (measurable_one.indicator hS)]
  rfl

/-- Transfer for ARBITRARY (not necessarily measurable) `F`. -/
theorem lintegral_condLaw5_cgauge (β : ℝ) (h : Block d N → SU2) (v : Block d N × Fin d → SU2)
    (F : (Link d s N → SU2) → ℝ≥0∞) :
    ∫⁻ W, F W ∂condLaw5 β (cgauge h v) = ∫⁻ W, F (gaugeT (liftG h) W) ∂condLaw5 (s := s) β v := by
  rw [← map_gauge_condLaw5, ← coe_gEq, lintegral_map_equiv]

theorem condLaw5_cgauge_apply (β : ℝ) (h : Block d N → SU2) (v : Block d N × Fin d → SU2)
    (S : Set (Link d s N → SU2)) :
    condLaw5 β (cgauge h v) S = condLaw5 β v (gaugeT (liftG h) ⁻¹' S) := by
  rw [← map_gauge_condLaw5, ← coe_gEq, MeasurableEquiv.map_apply]

/-! ## Part B. The exact pure-gauge pushforward

Claim (ii) of the report.  HYPOTHESIS: `v` is a coarse gauge transform of the identity,
`v = cgauge h 1`.  This is NOT the same as "all coarse plaquettes are `1`": see Part B2. -/

/-- `v` is pure gauge: a coarse gauge transform of the constant field `1`. -/
def IsPureGauge (v : Block d N × Fin d → SU2) : Prop :=
  ∃ h : Block d N → SU2, v = cgauge h (fun _ => 1)

/-- **PURE-GAUGE PUSHFORWARD.**  `condLaw5 β (1^h)` is the image of `condLaw5 β 1` under the
block-constant gauge map `W ↦ W^{liftG h}`; for every (not necessarily measurable) `F ≥ 0`. -/
theorem lintegral_condLaw5_pureGauge (β : ℝ) (h : Block d N → SU2)
    (F : (Link d s N → SU2) → ℝ≥0∞) :
    ∫⁻ W, F W ∂condLaw5 β (cgauge h (fun _ => 1)) =
      ∫⁻ W, F (gaugeT (liftG h) W) ∂condLaw5 (s := s) β (fun _ => 1) :=
  lintegral_condLaw5_cgauge β h _ F

theorem map_condLaw5_pureGauge (β : ℝ) (h : Block d N → SU2) :
    Measure.map (gaugeT (liftG h)) (condLaw5 (s := s) β (fun _ => 1)) =
      condLaw5 β (cgauge h (fun _ => 1)) :=
  map_gauge_condLaw5 β h _

omit [NeZero s] [NeZero N] in
theorem pdev_gaugeT (g : Site d s N → SU2) (W : Link d s N → SU2) (x : Site d s N) (μ ν : Fin d) :
    pdev (gaugeT g W) x μ ν = pdev W x μ ν := by
  unfold pdev; rw [plaqT_gaugeT, halfTr_conj]

/-- **One-plaquette mean bound for every pure-gauge coarse field**, every torus size, every
plaquette: the Stage 10 constant, unchanged. -/
theorem lintegral_pdev_pureGauge {β : ℝ} (hβ : 1 ≤ β) {v : Block d N × Fin d → SU2}
    (hv : IsPureGauge v) (x : Site d s N) (μ ν : Fin d) :
    ∫⁻ W : Link d s N → SU2, ENNReal.ofReal (pdev W x μ ν) ∂condLaw5 β v ≤
      ENNReal.ofReal (meanDevBound d s β) := by
  obtain ⟨h, rfl⟩ := hv
  rw [lintegral_condLaw5_pureGauge]
  simp_rw [pdev_gaugeT]
  exact lintegral_pdev_le hβ x μ ν

/-- **The background-centred collar set** for the pure-gauge field `1^h`, FOR EACH
REPRESENTATIVE `h`: after undoing the block-constant gauge `h` (i.e. measuring every link
relative to the background `h(blk x) h(blk (x+e_μ))⁻¹`), the exterior is in Stage 10's
`G_col(q)`.  It depends on `h`, not only on `v = 1^h`: replacing `h` by `h·c` (constant `c`)
conjugates the chart, and `G_col`'s `ℓ^∞` chart box is not conjugation invariant. -/
def GColV (β p : ℝ) (q : Block d N) (h : Block d N → SU2) : Set (Link d s N → SU2) :=
  {W | extOf q (gaugeT (liftG (ginv h)) W) ∈ GCol β p q}

/-- Explicit form of the relative link: `h(b)⁻¹ W_ℓ h(b')`. -/
theorem gaugeT_ginv_apply (h : Block d N → SU2) (W : Link d s N → SU2) (ℓ : Link d s N) :
    gaugeT (liftG (ginv h)) W ℓ =
      SU2.mul (SU2.mul (SU2.inv (h (blk ℓ.1))) (W ℓ)) (h (blk (ℓ.1 + unitVec ℓ.2))) := by
  simp only [gaugeT, liftG, ginv]
  simp only [← SU2Haar.mul_def, ← SU2Haar.inv_def, inv_inv]

theorem condLaw5_pureGauge_GColV (β p : ℝ) (q : Block d N) (h : Block d N → SU2) :
    condLaw5 β (cgauge h (fun _ => 1)) (GColV (s := s) β p q h) =
      condLaw5 β (fun _ => 1) {W : Link d s N → SU2 | extOf q W ∈ GCol β p q} := by
  rw [condLaw5_cgauge_apply]
  congr 1
  ext W
  simp only [Set.mem_preimage, GColV, Set.mem_setOf_eq, gaugeT_ginv_gaugeT]

/-- Non-asymptotic N-uniform collar probability for every pure-gauge coarse field. -/
theorem collar_prob_pureGauge_ge (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hβ : 1 ≤ β) (hp : 0 < p)
    (hsp : (s : ℝ) ^ 2 * p ^ 2 ≤ β) (q : Block d N) (h : Block d N → SU2) :
    1 - etaCol d s β p ≤ (condLaw5 β (cgauge h (fun _ => 1)) (GColV (s := s) β p q h)).toReal := by
  rw [condLaw5_pureGauge_GColV]
  exact collar_prob_ge hs hd hβ hp hsp q

open Filter Topology in
/-- **N-UNIFORM COLLAR PROBABILITY FOR PURE-GAUGE COARSE FIELDS.**  One β-threshold for every
torus size `L`, every block `q` and every coarse gauge `h`. -/
theorem collar_prob_pureGauge_uniform (hs : 2 ≤ s) (hd : 2 ≤ d) :
    Tendsto (fun β : ℝ => etaCol d s β (β ^ (1 / 8 : ℝ))) atTop (𝓝 0) ∧
    ∀ᶠ β : ℝ in atTop, ∀ (L : ℕ) [NeZero L] (q : Block d L) (h : Block d L → SU2),
      1 - etaCol d s β (β ^ (1 / 8 : ℝ)) ≤
        (condLaw5 β (cgauge h (fun _ => 1)) (GColV (s := s) β (β ^ (1 / 8 : ℝ)) q h)).toReal := by
  obtain ⟨h1, h2⟩ := collar_prob_uniform (d := d) (s := s) hs hd
  refine ⟨h1, h2.mono fun β hβ L _ q h => ?_⟩
  rw [condLaw5_pureGauge_GColV]
  exact hβ L q

/-- **DLR for pure-gauge coarse fields.**  The conditional law of block `q` given the exterior
under `condLaw5 β 1^h` is the gauge image of Stage 8's `specK` at the gauge-undone exterior. -/
theorem condLaw5_DLR_pureGauge (β : ℝ) (q : Block d N) (h : Block d N → SU2)
    (F : (Link d s N → SU2) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ W, F W ∂condLaw5 β (cgauge h (fun _ => 1)) =
      ∫⁻ W, (∫⁻ a, F (gaugeT (liftG h) (merge q a (extOf q (gaugeT (liftG (ginv h)) W))))
        ∂specK β q (extOf q (gaugeT (liftG (ginv h)) W))) ∂condLaw5 β (cgauge h (fun _ => 1)) := by
  rw [lintegral_condLaw5_pureGauge, lintegral_condLaw5_pureGauge]
  simp only [gaugeT_ginv_gaugeT]
  exact condLaw5_DLR β q _ (hF.comp (measurable_gaugeT_lift h))

open Filter Topology in
/-- **Local bridge on the background-centred collar** (pure gauge): at every `W ∈ GColV`, Stage
9's `LocalBridgeE` holds at the gauge-undone exterior, with Stage 10's constants. -/
theorem localBridge_pureGauge (hs : 2 ≤ s) (hd : 2 ≤ d) :
    ∀ᶠ β : ℝ in atTop, ∀ (L : ℕ) [NeZero L] (q : Block d L) (h : Block d L → SU2)
      (W : Link d s L → SU2), W ∈ GColV β (β ^ (1 / 8 : ℝ)) q h →
      LocalBridgeE d s L q β (extOf q (gaugeT (liftG (ginv h)) W)) (boxScale d s * β ^ (1 / 8 : ℝ))
          (deltaE d s β (boxScale d s * β ^ (1 / 8 : ℝ))) (epsE d s β (β ^ (1 / 8 : ℝ))) ∧
        ∀ i, |mE β q (extOf q (gaugeT (liftG (ginv h)) W)) i| ≤ meanConst d s * β ^ (1 / 8 : ℝ) := by
  filter_upwards [localBridge_collar (d := d) (s := s) hs hd] with β hβ
  intro L _ q h W hW
  exact hβ L q _ hW

/-- Non-vacuity: the background configuration `1^{liftG h}` is in `GColV`. -/
theorem bg_mem_GColV {β p : ℝ} (hp : 0 ≤ p) (q : Block d N) (h : Block d N → SU2) :
    gaugeT (liftG h) (fun _ => (1 : SU2)) ∈ GColV (s := s) β p q h := by
  show extOf q (gaugeT (liftG (ginv h)) (gaugeT (liftG h) fun _ => (1 : SU2))) ∈ GCol β p q
  rw [gaugeT_ginv_gaugeT]
  exact one_mem_GCol hp q

omit [NeZero N] in
theorem one_ne_zero_zmod (hN : 2 ≤ N) : (1 : ZMod N) ≠ 0 := by
  haveI : Fact (1 < N) := ⟨by omega⟩
  exact one_ne_zero

theorem negOne_ne_one : BalabanStage4Regularity.negOne ≠ SU2.one := by
  intro h
  have := congrArg SU2.a0 h
  simp [BalabanStage4Regularity.negOne, SU2.one] at this
  norm_num at this

omit [NeZero N] in
/-- **Non-vacuity: a NON-CONSTANT pure-gauge coarse field** (`d, N ≥ 2`): `h = −1` at block
`0`, `1` elsewhere.  Then `v(0, e₀) = −1` while `v(e₁, e₀) = 1`. -/
theorem exists_nonconst_pureGauge (hd : 2 ≤ d) (hN : 2 ≤ N) :
    ∃ v : Block d N × Fin d → SU2, IsPureGauge v ∧
      ∃ a b : Block d N × Fin d, v a ≠ v b := by
  classical
  set μ0 : Fin d := ⟨0, by omega⟩
  set μ1 : Fin d := ⟨1, by omega⟩
  have h01 : μ1 ≠ μ0 := by simp [μ0, μ1, Fin.ext_iff]
  set h0 : Block d N → SU2 := fun b => if b = 0 then BalabanStage4Regularity.negOne else SU2.one
  have h1 := one_ne_zero_zmod hN
  have e1 : (Pi.single μ0 (1 : ZMod N) : Block d N) ≠ 0 := by
    intro h; have := congrFun h μ0; simp at this; exact h1 this
  have e2 : (Pi.single μ1 (1 : ZMod N) : Block d N) ≠ 0 := by
    intro h; have := congrFun h μ1; simp at this; exact h1 this
  have e3 : (Pi.single μ1 (1 : ZMod N) : Block d N) + Pi.single μ0 1 ≠ 0 := by
    intro h; have := congrFun h μ1; simp [Pi.single_eq_of_ne h01] at this; exact h1 this
  refine ⟨cgauge h0 (fun _ => 1), ⟨h0, rfl⟩, (0, μ0), (Pi.single μ1 1, μ0), ?_⟩
  simp only [cgauge, h0, zero_add, if_pos rfl, if_neg e1, if_neg e2, if_neg e3]
  intro h
  apply negOne_ne_one
  simpa [← SU2Haar.mul_def, ← SU2Haar.inv_def, ← SU2Haar.one_def] using h

/-! ## Part B2. Coarse curvature and the Polyakov obstruction

Pure gauge ⇒ every coarse plaquette and every coarse Polyakov loop is `1`.  Flatness alone does
not give pure gauge.  Central (`±1`) Polyakov loops are handled by the centre flip of Part B3; a
flat field with a NON-central Polyakov loop (`flat_not_centralGauge`) is reached by neither
symmetry. -/

/-- Coarse plaquette holonomy. -/
def cplaq (v : Block d N × Fin d → SU2) (q : Block d N) (μ ν : Fin d) : SU2 :=
  SU2.mul (SU2.mul (SU2.mul (v (q, μ)) (v (q + Pi.single μ 1, ν)))
    (SU2.inv (v (q + Pi.single ν 1, μ)))) (SU2.inv (v (q, ν)))

omit [NeZero N] in
theorem cplaq_cgauge (h : Block d N → SU2) (v : Block d N × Fin d → SU2) (q : Block d N)
    (μ ν : Fin d) :
    cplaq (cgauge h v) q μ ν = SU2.mul (SU2.mul (h q) (cplaq v q μ ν)) (SU2.inv (h q)) := by
  simp only [cplaq, cgauge]
  rw [show q + Pi.single ν 1 + Pi.single μ 1 = q + Pi.single μ 1 + Pi.single ν 1 by abel]
  simp only [← SU2Haar.mul_def, ← SU2Haar.inv_def]
  group

omit [NeZero N] in
theorem cplaq_pureGauge {v : Block d N × Fin d → SU2} (hv : IsPureGauge v) (q : Block d N)
    (μ ν : Fin d) : cplaq v q μ ν = SU2.one := by
  obtain ⟨h, rfl⟩ := hv
  rw [cplaq_cgauge]
  simp only [cplaq, ← SU2Haar.mul_def, ← SU2Haar.inv_def, ← SU2Haar.one_def]
  group

/-- Coarse straight transport (Polyakov loop at `t = N`). -/
def polyC (v : Block d N × Fin d → SU2) (q : Block d N) (μ : Fin d) : ℕ → SU2
  | 0 => SU2.one
  | t + 1 => SU2.mul (polyC v q μ t) (v (q + t • Pi.single μ 1, μ))

omit [NeZero N] in
theorem polyC_cgauge (h : Block d N → SU2) (v : Block d N × Fin d → SU2) (q : Block d N)
    (μ : Fin d) (t : ℕ) :
    polyC (cgauge h v) q μ t =
      SU2.mul (SU2.mul (h q) (polyC v q μ t)) (SU2.inv (h (q + t • Pi.single μ 1))) := by
  induction t with
  | zero =>
    simp only [polyC, zero_smul, add_zero, ← SU2Haar.mul_def, ← SU2Haar.inv_def,
      ← SU2Haar.one_def]
    group
  | succ t ih =>
    simp only [polyC, ih, cgauge, succ_nsmul]
    rw [← add_assoc]
    simp only [← SU2Haar.mul_def, ← SU2Haar.inv_def]
    group

omit [NeZero N] in
theorem polyC_one (q : Block d N) (μ : Fin d) (t : ℕ) :
    polyC (fun _ => SU2.one) q μ t = SU2.one := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [polyC, ih, SU2.mul_one]

omit [NeZero N] in
theorem nsmul_single_self (μ : Fin d) : (N • Pi.single μ (1 : ZMod N) : Block d N) = 0 := by
  funext i
  by_cases hi : i = μ
  · subst hi; simp
  · simp [Pi.single_eq_of_ne hi]

omit [NeZero N] in
/-- Pure gauge ⇒ every coarse Polyakov loop is `1`. -/
theorem polyC_pureGauge {v : Block d N × Fin d → SU2} (hv : IsPureGauge v) (q : Block d N)
    (μ : Fin d) : polyC v q μ N = SU2.one := by
  obtain ⟨h, rfl⟩ := hv
  rw [polyC_cgauge, nsmul_single_self, add_zero]
  have : polyC (fun _ : Block d N × Fin d => (1 : SU2)) q μ N = SU2.one := polyC_one q μ N
  rw [this, SU2.mul_one, SU2.mul_inv_cancel]

/-- A small rotation `r_t = ((1−t²)/(1+t²), 2t/(1+t²), 0, 0)` (rational parametrisation). -/
noncomputable def rotT (t : ℝ) : SU2 :=
  ⟨(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2), 0, 0, by
    have : (0 : ℝ) < 1 + t ^ 2 := by positivity
    field_simp; ring⟩

theorem qd_rotT_le {t : ℝ} (ht : 0 ≤ t) : qd (rotT t) 1 ≤ 2 * t := by
  have hD : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hsq : qd (rotT t) 1 ^ 2 = 4 * t ^ 2 / (1 + t ^ 2) := by
    rw [qd_sq]
    show ((1 - t ^ 2) / (1 + t ^ 2) - 1) ^ 2 + (2 * t / (1 + t ^ 2) - 0) ^ 2 + (0 - 0) ^ 2 +
      (0 - 0) ^ 2 = _
    field_simp; ring
  have hle : 4 * t ^ 2 / (1 + t ^ 2) ≤ 4 * t ^ 2 :=
    div_le_self (by positivity) (by nlinarith [sq_nonneg t])
  have h0 := qd_nonneg (rotT t) 1
  nlinarith [hsq, hle]

theorem rotT_ne_one {t : ℝ} (ht : 0 < t) : rotT t ≠ SU2.one := by
  intro h
  have := congrArg SU2.a1 h
  simp only [rotT, SU2.one] at this
  have hD : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [div_eq_zero_iff] at this
  rcases this with h1 | h1 <;> linarith

/-- The twisted flat field with holonomy `r`: `r` on the direction-`μ0` coarse links of the slice
`q_{μ0} = 0`, `1` elsewhere. -/
noncomputable def vTwist (r : SU2) (μ0 : Fin d) : Block d N × Fin d → SU2 := fun qμ =>
  if qμ.2 = μ0 ∧ qμ.1 μ0 = 0 then r else SU2.one

theorem negOne_central (x : SU2) :
    SU2.mul BalabanStage4Regularity.negOne x = SU2.mul x BalabanStage4Regularity.negOne := by
  cases x; simp only [SU2.mul, BalabanStage4Regularity.negOne, SU2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

omit [NeZero N] in
/-- The values of `vTwist r` (`1` and `r`) commute with each other (no centrality needed). -/
theorem vTwist_comm (r : SU2) (μ0 : Fin d) (a b : Block d N × Fin d) :
    SU2.mul (vTwist r μ0 a) (vTwist r μ0 b) = SU2.mul (vTwist r μ0 b) (vTwist r μ0 a) := by
  unfold vTwist
  split_ifs <;> simp only [SU2.mul_one, SU2.one_mul]

omit [NeZero N] in
theorem vTwist_shift (r : SU2) (μ0 : Fin d) (q : Block d N) {μ ν : Fin d} (h : ν ≠ μ) :
    vTwist r μ0 (q + Pi.single ν 1, μ) = vTwist r μ0 (q, μ) := by
  unfold vTwist
  by_cases hμ : μ = μ0
  · subst hμ
    simp [Pi.single_eq_of_ne' h]
  · simp [hμ]

omit [NeZero N] in
/-- **The twisted field is flat** for EVERY holonomy `r`: every coarse plaquette is `1`. -/
theorem cplaq_vTwist (r : SU2) (μ0 : Fin d) (q : Block d N) (μ ν : Fin d) :
    cplaq (vTwist (N := N) r μ0) q μ ν = SU2.one := by
  unfold cplaq
  by_cases hμν : μ = ν
  · subst hμν
    simp only [← SU2Haar.mul_def, ← SU2Haar.inv_def, ← SU2Haar.one_def]
    group
  · rw [vTwist_shift r μ0 q hμν, vTwist_shift r μ0 q (Ne.symm hμν)]
    have hc := vTwist_comm r μ0 (q, μ) (q, ν)
    simp only [← SU2Haar.mul_def, ← SU2Haar.inv_def, ← SU2Haar.one_def] at hc ⊢
    rw [hc]
    group

omit [NeZero N] in
theorem polyC_vTwist (r : SU2) (μ0 : Fin d) :
    ∀ t, 1 ≤ t → t ≤ N → polyC (vTwist (N := N) r μ0) 0 μ0 t = r := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro _ htN
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [polyC, vTwist, SU2.one_mul]
    · rw [polyC, ih ht (by omega)]
      have hne : ((t : ℕ) : ZMod N) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hdvd
        exact absurd (Nat.le_of_dvd ht hdvd) (by omega)
      have : vTwist (N := N) r μ0 (0 + t • Pi.single μ0 1, μ0) = SU2.one := by
        unfold vTwist
        simp [hne]
      rw [this, SU2.mul_one]

/-! ## Part B3. Centre symmetry: the `Z₂` slab flip

Multiplying every fine direction-`μ0` link that crosses from block-slab `0` into slab `1` by the
central element `−1` preserves product Haar, every plaquette (each plaquette contains `0` or `2`
such links) and the block-axial gauge (no tree link crosses a block face).  It maps
`condLaw5 β v` to `condLaw5 β v'`, where `v'` is `v` with its slab-`0` direction-`μ0` axis
links multiplied by `−1`.  Only these measure identities are kernel-checked.  [written, not
formalised:] flat fields with central (`±1`) holonomies should be reached from `v ≡ 1` by gauge
plus centre symmetry, and Stage 10 should transfer to them; no flip-centred collar set, collar
probability, DLR or bridge is stated here (Stage 10's `GCol` needs `a₀ > 0`, while flipped links
have `a₀ < 0`, so the transfer is not a mere relabelling). -/

theorem blk_apply (x : Site d s N) (i : Fin d) :
    blk x i = ((coordEquiv s N).symm (x i)).1 := rfl

theorem cellOf_apply (x : Site d s N) (i : Fin d) :
    cellOf x i = ((coordEquiv s N).symm (x i)).2 := rfl

/-- The fine link `ℓ` is a direction-`μ0` crossing link out of slab `0`. -/
def zFlip (μ0 : Fin d) (ℓ : Link d s N) : Prop :=
  ℓ.2 = μ0 ∧ blk ℓ.1 μ0 = 0 ∧ (cellOf ℓ.1 μ0).val + 1 = s

noncomputable instance (μ0 : Fin d) : DecidablePred (zFlip (d := d) (s := s) (N := N) μ0) :=
  Classical.decPred _

/-- The central sign of a link. -/
noncomputable def sgn (μ0 : Fin d) (ℓ : Link d s N) : SU2 :=
  if zFlip μ0 ℓ then BalabanStage4Regularity.negOne else SU2.one

/-- The slab flip. -/
noncomputable def zmul (μ0 : Fin d) (W : Link d s N → SU2) : Link d s N → SU2 :=
  fun ℓ => SU2.mul (sgn μ0 ℓ) (W ℓ)

theorem sgn_central (μ0 : Fin d) (ℓ : Link d s N) (x : SU2) :
    sgn μ0 ℓ * x = x * sgn μ0 ℓ := by
  unfold sgn; split_ifs
  · exact negOne_central x
  · show SU2.mul SU2.one x = SU2.mul x SU2.one; rw [SU2.one_mul, SU2.mul_one]

theorem sgn_dir {μ0 : Fin d} {ℓ : Link d s N} (h : ℓ.2 ≠ μ0) : sgn μ0 ℓ = 1 := by
  unfold sgn; rw [if_neg (fun hz => h hz.1)]; rfl

theorem sgn_shift (μ0 : Fin d) (x : Site d s N) {μ ν : Fin d} (hν : ν ≠ μ0) :
    sgn μ0 (x + unitVec ν, μ) = sgn μ0 (x, μ) := by
  have h1 : (x + unitVec ν : Site d s N) μ0 = x μ0 := by
    simp [unitVec, Pi.single_eq_of_ne' hν]
  have hiff : zFlip μ0 (x + unitVec ν, μ) ↔ zFlip μ0 (x, μ) := by
    simp only [zFlip, blk_apply, cellOf_apply, h1]
  unfold sgn
  by_cases hz : zFlip μ0 (x, μ)
  · rw [if_pos (hiff.mpr hz), if_pos hz]
  · rw [if_neg (mt hiff.mp hz), if_neg hz]

theorem sgn_tree (μ0 : Fin d) {ℓ : Link d s N} (h : IsTree ℓ) : sgn μ0 ℓ = SU2.one := by
  unfold sgn
  rw [if_neg]
  rintro ⟨h1, -, h3⟩
  have := h.2
  rw [h1] at this
  omega

theorem sgn_axLink (μ0 : Fin d) (qμ : Block d N × Fin d) :
    sgn (s := s) μ0 (axLink qμ) = vTwist BalabanStage4Regularity.negOne μ0 qμ := by
  obtain ⟨q, μ⟩ := qμ
  have hs := NeZero.pos s
  have hb : blk (axLink (s := s) (q, μ)).1 = q := blk_axLink _
  have hc : cellOf (axLink (s := s) (q, μ)).1 = lineCell μ ⟨s - 1, last_lt⟩ := by
    simp [axLink, cellOf_siteEquiv]
  have hiff : zFlip μ0 (axLink (s := s) (q, μ)) ↔ (μ = μ0 ∧ q μ0 = 0) := by
    unfold zFlip
    rw [hb, hc]
    show (μ = μ0 ∧ q μ0 = 0 ∧ _) ↔ _
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
    · rintro ⟨rfl, h2⟩
      refine ⟨rfl, h2, ?_⟩
      simp only [lineCell, Function.update_self]
      omega
  unfold sgn vTwist
  by_cases hz : μ = μ0 ∧ q μ0 = 0
  · rw [if_pos (hiff.mpr hz), if_pos hz]
  · rw [if_neg (mt hiff.mp hz), if_neg hz]

theorem group_L1 (S a b c e : SU2) (hS : ∀ y, S * y = y * S) :
    S * a * b * (S * c)⁻¹ * e⁻¹ = a * b * c⁻¹ * e⁻¹ := by
  calc S * a * b * (S * c)⁻¹ * e⁻¹ = (S * (a * b * c⁻¹)) * S⁻¹ * e⁻¹ := by group
    _ = ((a * b * c⁻¹) * S) * S⁻¹ * e⁻¹ := by rw [hS]
    _ = a * b * c⁻¹ * e⁻¹ := by group

theorem group_L2 (S a b c e : SU2) (hS : ∀ y, S * y = y * S) :
    a * (S * b) * c⁻¹ * (S * e)⁻¹ = a * b * c⁻¹ * e⁻¹ := by
  calc a * (S * b) * c⁻¹ * (S * e)⁻¹ = a * (S * (b * c⁻¹ * e⁻¹)) * S⁻¹ := by group
    _ = a * ((b * c⁻¹ * e⁻¹) * S) * S⁻¹ := by rw [hS]
    _ = a * b * c⁻¹ * e⁻¹ := by group

/-- Every plaquette is invariant under the slab flip. -/
theorem plaqT_zmul (μ0 : Fin d) (W : Link d s N → SU2) (x : Site d s N) (μ ν : Fin d) :
    plaqT (zmul μ0 W) x μ ν = plaqT W x μ ν := by
  unfold plaqT zmul
  simp only [← SU2Haar.mul_def, ← SU2Haar.inv_def]
  by_cases hμν : μ = ν
  · subst hμν; group
  by_cases hμ : μ = μ0
  · subst hμ
    have hν : ν ≠ μ := Ne.symm hμν
    rw [sgn_dir (ℓ := (x + unitVec μ, ν)) hν, sgn_dir (ℓ := (x, ν)) hν, sgn_shift μ x hν, one_mul,
      one_mul]
    exact group_L1 _ _ _ _ _ (sgn_central μ (x, μ))
  · by_cases hν : ν = μ0
    · subst hν
      rw [sgn_dir (ℓ := (x, μ)) hμ, sgn_dir (ℓ := (x + unitVec ν, μ)) hμ, sgn_shift ν x hμ,
        one_mul, one_mul]
      exact group_L2 _ _ _ _ _ (sgn_central ν (x, ν))
    · rw [sgn_dir (ℓ := (x, μ)) hμ, sgn_dir (ℓ := (x + unitVec ν, μ)) hμ,
        sgn_dir (ℓ := (x + unitVec μ, ν)) hν, sgn_dir (ℓ := (x, ν)) hν]
      simp only [one_mul]

theorem wilsonDev_zmul (μ0 : Fin d) (W : Link d s N → SU2) :
    wilsonDev (zmul μ0 W) = wilsonDev W := by
  unfold wilsonDev; simp_rw [plaqT_zmul]

theorem measurable_zmul (μ0 : Fin d) : Measurable (zmul (s := s) (N := N) μ0) :=
  (continuous_pi fun ℓ => continuous_su2mul continuous_const (continuous_apply ℓ)).measurable

theorem zmul_zmul (μ0 : Fin d) (W : Link d s N → SU2) : zmul μ0 (zmul μ0 W) = W := by
  funext ℓ
  simp only [zmul, sgn]
  split_ifs
  · rw [← SU2.mul_assoc]
    have : SU2.mul BalabanStage4Regularity.negOne BalabanStage4Regularity.negOne = SU2.one := by
      ext <;> simp [SU2.mul, BalabanStage4Regularity.negOne, SU2.one]
    rw [this, SU2.one_mul]
  · rw [SU2.one_mul, SU2.one_mul]

/-- The coarse action of the slab flip. -/
noncomputable def zv (μ0 : Fin d) (v : Block d N × Fin d → SU2) : Block d N × Fin d → SU2 :=
  fun qμ => SU2.mul (vTwist BalabanStage4Regularity.negOne μ0 qμ) (v qμ)

theorem zmul_setAx_comb (μ0 : Fin d) (v : Block d N × Fin d → SU2) (c : NT d s N → SU2) :
    zmul μ0 (setAx v (comb c)) =
      setAx (zv μ0 v) (comb fun n => SU2.mul (sgn μ0 n.1) (c n)) := by
  funext ℓ
  simp only [zmul]
  by_cases hA : IsAx ℓ
  · obtain ⟨qμ, rfl⟩ := hA
    rw [setAx_axLink, setAx_axLink, sgn_axLink]; rfl
  · rw [setAx_of_not _ _ hA, setAx_of_not _ _ hA]
    by_cases hT : IsTree ℓ
    · rw [comb_tree _ hT, comb_tree _ hT, sgn_tree μ0 hT, SU2.one_mul]
    · rw [comb_nt _ hT, comb_nt _ hT]

theorem measurePreserving_sgnNT (μ0 : Fin d) :
    MeasurePreserving (fun c : NT d s N → SU2 => fun n => SU2.mul (sgn μ0 n.1) (c n))
      (prodHaar (NT d s N)) (prodHaar (NT d s N)) := by
  unfold prodHaar
  exact measurePreserving_pi (fun _ : NT d s N => su2Haar) (fun _ : NT d s N => su2Haar)
    (fun n => measurePreserving_mul_left (sgn μ0 n.1))

/-- **CENTRE-FLIP COVARIANCE** (lintegral form), for every coarse field `v`. -/
theorem lintegral_condLaw5_zmul (β : ℝ) (μ0 : Fin d) (v : Block d N × Fin d → SU2)
    (F : (Link d s N → SU2) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ W, F (zmul μ0 W) ∂condLaw5 β v = ∫⁻ W, F W ∂condLaw5 β (zv μ0 v) := by
  have hG : ∀ G : (Link d s N → SU2) → ℝ≥0∞, Measurable G →
      ∫⁻ c, G (zmul μ0 (setAx v (comb c))) ∂prodHaar (NT d s N) =
        ∫⁻ c, G (setAx (zv μ0 v) (comb c)) ∂prodHaar (NT d s N) := fun G hGm => by
    simp_rw [zmul_setAx_comb]
    exact (measurePreserving_sgnNT μ0).lintegral_comp
      (hGm.comp ((measurable_setAx_const (s := s) (zv μ0 v)).comp
        (measurable_comb (d := d) (s := s) (N := N))))
  have hZ : condZ (d := d) (s := s) (N := N) β (zv μ0 v) = condZ (d := d) (s := s) (N := N) β v := by
    rw [condZ_eq, condZ_eq]
    have : ∀ c : NT d s N → SU2, boltz β (setAx v (comb c)) =
        boltz β (zmul μ0 (setAx v (comb c))) := fun c => by simp only [boltz, wilsonDev_zmul]
    simp_rw [this]
    exact (hG _ (measurable_boltz β)).symm
  rw [lintegral_condLaw5 β v (fun W => F (zmul μ0 W)) (hF.comp (measurable_zmul μ0)),
    lintegral_condLaw5 β _ F hF, hZ]
  congr 1
  have : ∀ c : NT d s N → SU2, boltz β (setAx v (comb c)) * F (zmul μ0 (setAx v (comb c))) =
      (fun W => boltz β W * F W) (zmul μ0 (setAx v (comb c))) := fun c => by
    simp only [boltz, wilsonDev_zmul]
  simp_rw [this]
  exact hG _ ((measurable_boltz β).mul hF)

/-- The slab flip as a measurable equivalence (an involution). -/
noncomputable def zEq (μ0 : Fin d) : (Link d s N → SU2) ≃ᵐ (Link d s N → SU2) where
  toFun := zmul μ0
  invFun := zmul μ0
  left_inv W := zmul_zmul μ0 W
  right_inv W := zmul_zmul μ0 W
  measurable_toFun := measurable_zmul μ0
  measurable_invFun := measurable_zmul μ0

/-- **CENTRE-FLIP COVARIANCE** (measure form). -/
theorem map_zmul_condLaw5 (β : ℝ) (μ0 : Fin d) (v : Block d N × Fin d → SU2) :
    Measure.map (zmul μ0) (condLaw5 (s := s) β v) = condLaw5 β (zv μ0 v) := by
  ext S hS
  rw [Measure.map_apply (measurable_zmul μ0) hS,
    ← lintegral_indicator_one (measurable_zmul μ0 hS), ← lintegral_indicator_one hS,
    ← lintegral_condLaw5_zmul β μ0 v _ (measurable_one.indicator hS)]
  rfl

omit [NeZero N] in
theorem zv_one (μ0 : Fin d) :
    zv μ0 (fun _ => (1 : SU2)) = vTwist (N := N) BalabanStage4Regularity.negOne μ0 := by
  funext qμ; exact SU2.mul_one _

/-- **The central twist is the centre-flip image of the identity law**: `condLaw5 β (vTwist (−1))`
is the pushforward of `condLaw5 β 1` (a measure identity).  That Stage 10's collar, DLR and bridge
transfer to it is [written], not formalised here. -/
theorem map_zmul_condLaw5_one (β : ℝ) (μ0 : Fin d) :
    Measure.map (zmul μ0) (condLaw5 (s := s) β (fun _ => 1)) =
      condLaw5 β (vTwist (N := N) BalabanStage4Regularity.negOne μ0) := by
  rw [map_zmul_condLaw5, zv_one]

/-! ### The class reached by gauge plus centre symmetry, and a genuine obstruction -/

/-- Coarse fields that are a coarse gauge transform of a `±1`-valued field. -/
def CentralGauge (v : Block d N × Fin d → SU2) : Prop :=
  ∃ (h : Block d N → SU2) (w : Block d N × Fin d → SU2),
    (∀ qμ, w qμ = SU2.one ∨ w qμ = BalabanStage4Regularity.negOne) ∧ v = cgauge h w

omit [NeZero N] in
theorem centralGauge_one : CentralGauge (fun _ : Block d N × Fin d => (1 : SU2)) := by
  refine ⟨fun _ => 1, fun _ => 1, fun _ => Or.inl rfl, ?_⟩
  funext qμ; simp only [cgauge, ← SU2Haar.mul_def, ← SU2Haar.inv_def]; group

omit [NeZero N] in
theorem centralGauge_cgauge {v : Block d N × Fin d → SU2} (hv : CentralGauge v)
    (h : Block d N → SU2) : CentralGauge (cgauge h v) := by
  obtain ⟨h', w, hw, rfl⟩ := hv
  refine ⟨fun b => h b * h' b, w, hw, ?_⟩
  funext qμ; simp only [cgauge, ← SU2Haar.mul_def, ← SU2Haar.inv_def]; group

omit [NeZero N] in
theorem vTwist_neg_central (μ0 : Fin d) (qμ : Block d N × Fin d) (x : SU2) :
    vTwist BalabanStage4Regularity.negOne μ0 qμ * x = x * vTwist BalabanStage4Regularity.negOne μ0 qμ := by
  unfold vTwist; split_ifs
  · exact negOne_central x
  · show SU2.mul SU2.one x = SU2.mul x SU2.one; rw [SU2.one_mul, SU2.mul_one]

omit [NeZero N] in
theorem centralGauge_zv {v : Block d N × Fin d → SU2} (hv : CentralGauge v) (μ0 : Fin d) :
    CentralGauge (zv μ0 v) := by
  obtain ⟨h, w, hw, rfl⟩ := hv
  refine ⟨h, zv μ0 w, fun qμ => ?_, ?_⟩
  · simp only [zv, vTwist]
    split_ifs
    · rcases hw qμ with h1 | h1 <;> rw [h1]
      · right; exact SU2.mul_one _
      · left; ext <;> simp [SU2.mul, BalabanStage4Regularity.negOne, SU2.one]
    · rw [SU2.one_mul]; exact hw qμ
  · funext qμ
    have hc := vTwist_neg_central (N := N) μ0 qμ (h qμ.1)
    simp only [zv, cgauge, ← SU2Haar.mul_def, ← SU2Haar.inv_def] at hc ⊢
    rw [← mul_assoc, ← mul_assoc, hc, mul_assoc (h qμ.1)]

omit [NeZero N] in
theorem polyC_central {w : Block d N × Fin d → SU2}
    (hw : ∀ qμ, w qμ = SU2.one ∨ w qμ = BalabanStage4Regularity.negOne) (q : Block d N) (μ : Fin d) :
    ∀ t, polyC w q μ t = SU2.one ∨ polyC w q μ t = BalabanStage4Regularity.negOne := by
  intro t
  induction t with
  | zero => left; rfl
  | succ t ih =>
    simp only [polyC]
    have hn : SU2.mul BalabanStage4Regularity.negOne BalabanStage4Regularity.negOne = SU2.one := by
      ext <;> simp [SU2.mul, BalabanStage4Regularity.negOne, SU2.one]
    rcases ih with h1 | h1 <;> rcases hw (q + t • Pi.single μ 1, μ) with h2 | h2 <;>
      rw [h1, h2]
    · left; exact SU2.mul_one _
    · right; exact SU2.one_mul _
    · right; exact SU2.mul_one _
    · left; exact hn

omit [NeZero N] in
/-- Every coarse Polyakov loop of a `CentralGauge` field is `±1`. -/
theorem polyC_centralGauge {v : Block d N × Fin d → SU2} (hv : CentralGauge v) (q : Block d N)
    (μ : Fin d) : polyC v q μ N = SU2.one ∨ polyC v q μ N = BalabanStage4Regularity.negOne := by
  obtain ⟨h, w, hw, rfl⟩ := hv
  rw [polyC_cgauge, nsmul_single_self, add_zero]
  rcases polyC_central hw q μ N with h1 | h1 <;> rw [h1]
  · left; rw [SU2.mul_one, SU2.mul_inv_cancel]
  · right
    rw [← negOne_central, SU2.mul_assoc, SU2.mul_inv_cancel, SU2.mul_one]

theorem rotT_ne_negOne {t : ℝ} (ht : 0 < t) : rotT t ≠ BalabanStage4Regularity.negOne := by
  intro h
  have := congrArg SU2.a1 h
  simp only [rotT, BalabanStage4Regularity.negOne] at this
  have hD : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [div_eq_zero_iff] at this
  rcases this with h1 | h1 <;> linarith

/-- **POLYAKOV OBSTRUCTION (non-central holonomy).**  For every `d ≥ 1`, every `N` and every
`t > 0`, the coarse field `vTwist (rotT t) μ0` is FLAT (every coarse plaquette `= 1`), and its
Polyakov loop `rotT t ∉ {1, −1}`, so it is not reachable from `v ≡ 1` by coarse gauge
transformations and centre flips (the reachable set is contained in `CentralGauge`, which
contains `1` and is closed under both: `centralGauge_one`, `centralGauge_cgauge`,
`centralGauge_zv`; the containment is strict).  In particular it is not pure gauge.  (The `−1`
twist, by contrast, IS the centre image of `1` as a measure: `map_zmul_condLaw5_one`.) -/
theorem flat_not_centralGauge (μ0 : Fin d) {t : ℝ} (ht : 0 < t) :
    (∀ q μ ν, cplaq (vTwist (N := N) (rotT t) μ0) q μ ν = SU2.one) ∧
      ¬ CentralGauge (vTwist (N := N) (rotT t) μ0) ∧ ¬ IsPureGauge (vTwist (N := N) (rotT t) μ0) := by
  have hP := polyC_vTwist (N := N) (rotT t) μ0 N (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)) le_rfl
  refine ⟨cplaq_vTwist _ μ0, fun hv => ?_, fun hv => ?_⟩
  · rcases polyC_centralGauge hv 0 μ0 with h1 | h1 <;> rw [hP] at h1
    · exact rotT_ne_one ht h1
    · exact rotT_ne_negOne ht h1
  · have h1 := polyC_pureGauge hv 0 μ0
    rw [hP] at h1
    exact rotT_ne_one ht h1

/-! ## Part C. Small NONZERO coarse curvature: an N-uniform VOLUME-AVERAGED bound

Claim (iii) of the report.  For a coarse field within link distance `κ` of `1` (up to a coarse
gauge), Gibbs' inequality and a Lipschitz comparison of the action give
`E_{condLaw5 β v}[S] ≤ N^d (meanDevBound + 4 s^d d² κ)`.  Without block-translation invariance
this controls only the AVERAGE over the `N^d` block translates of a plaquette, not each one. -/

omit [NeZero s] [NeZero N] in
theorem abs_a0_sub_le (p q : SU2) : |p.a0 - q.a0| ≤ qd p q := by
  have h := qd_sq p q
  have h0 := qd_nonneg p q
  have hsq : (p.a0 - q.a0) ^ 2 ≤ qd p q ^ 2 := by
    nlinarith [sq_nonneg (p.a1 - q.a1), sq_nonneg (p.a2 - q.a2), sq_nonneg (p.a3 - q.a3)]
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq h0] at this

omit [NeZero s] [NeZero N] in
theorem qd_mul_le (a a' b b' : SU2) : qd (SU2.mul a b) (SU2.mul a' b') ≤ qd a a' + qd b b' := by
  have := qd_triangle (SU2.mul a b) (SU2.mul a' b) (SU2.mul a' b')
  rwa [qd_mul_right, qd_mul_left] at this

omit [NeZero s] [NeZero N] in
theorem qd_inv (a a' : SU2) : qd (SU2.inv a) (SU2.inv a') = qd a a' :=
  qd_eq_of_sq (by rw [qd_sq, qd_sq]; simp only [SU2.inv]; ring)

omit [NeZero s] [NeZero N] in
/-- Plaquettes are 4-Lipschitz in the links (bi-invariant chordal metric). -/
theorem qd_plaqT_le (U U' : Link d s N → SU2) {κ : ℝ} (h : ∀ ℓ, qd (U ℓ) (U' ℓ) ≤ κ)
    (x : Site d s N) (μ ν : Fin d) : qd (plaqT U x μ ν) (plaqT U' x μ ν) ≤ 4 * κ := by
  unfold plaqT
  have h1 := qd_mul_le (SU2.mul (SU2.mul (U (x, μ)) (U (x + unitVec μ, ν))) (SU2.inv (U (x + unitVec ν, μ))))
    (SU2.mul (SU2.mul (U' (x, μ)) (U' (x + unitVec μ, ν))) (SU2.inv (U' (x + unitVec ν, μ))))
    (SU2.inv (U (x, ν))) (SU2.inv (U' (x, ν)))
  have h2 := qd_mul_le (SU2.mul (U (x, μ)) (U (x + unitVec μ, ν))) (SU2.mul (U' (x, μ)) (U' (x + unitVec μ, ν)))
    (SU2.inv (U (x + unitVec ν, μ))) (SU2.inv (U' (x + unitVec ν, μ)))
  have h3 := qd_mul_le (U (x, μ)) (U' (x, μ)) (U (x + unitVec μ, ν)) (U' (x + unitVec μ, ν))
  rw [qd_inv] at h1 h2
  linarith [h (x, μ), h (x + unitVec μ, ν), h (x + unitVec ν, μ), h (x, ν)]

/-- **Lipschitz comparison of the Wilson action.** -/
theorem wilsonDev_le_of_qd (U U' : Link d s N → SU2) {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ ℓ, qd (U ℓ) (U' ℓ) ≤ κ) :
    wilsonDev U ≤ wilsonDev U' + (Fintype.card (Site d s N) * d * d : ℝ) * (4 * κ) := by
  have hterm : ∀ (x : Site d s N) (μ ν : Fin d),
      (if μ < ν then 1 - SU2.halfTr (plaqT U x μ ν) else 0) ≤
        (if μ < ν then 1 - SU2.halfTr (plaqT U' x μ ν) else 0) + 4 * κ := by
    intro x μ ν
    split_ifs
    · have h1 := abs_le.mp (abs_a0_sub_le (plaqT U' x μ ν) (plaqT U x μ ν))
      have h2 := qd_plaqT_le U U' h x μ ν
      rw [qd_comm] at h2
      simp only [SU2.halfTr]
      linarith [h1.2]
    · linarith
  unfold wilsonDev
  calc ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d,
        (if μ < ν then 1 - SU2.halfTr (plaqT U x μ ν) else 0)
      ≤ ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d,
        ((if μ < ν then 1 - SU2.halfTr (plaqT U' x μ ν) else 0) + 4 * κ) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ =>
          hterm x μ ν
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring

/-- Links of the gauge-fixed configurations with axis `v` and axis `1` differ only on the axis. -/
theorem qd_setAx_le {κ : ℝ} (hκ : 0 ≤ κ) {v : Block d N × Fin d → SU2}
    (hv : ∀ qμ, qd (v qμ) 1 ≤ κ) (W : Link d s N → SU2) (ℓ : Link d s N) :
    qd (setAx v W ℓ) (setAx (fun _ => (1 : SU2)) W ℓ) ≤ κ := by
  by_cases hA : IsAx ℓ
  · obtain ⟨qμ, rfl⟩ := hA
    rw [setAx_axLink, setAx_axLink]; exact hv qμ
  · rw [setAx_of_not _ _ hA, setAx_of_not _ _ hA, qd_self]; exact hκ

/-- Explicit action-comparison constant `Δ = 4κ · |Λ| · d²`. -/
noncomputable def actGap (d s N : ℕ) [NeZero s] [NeZero N] (κ : ℝ) : ℝ :=
  (Fintype.card (Site d s N) * d * d : ℝ) * (4 * κ)

/-- **Normaliser comparison**: `Z(v) ≥ e^{−βΔ} Z(1)`. -/
theorem condZ_ge_of_small {β κ : ℝ} (hβ : 0 ≤ β) (hκ : 0 ≤ κ) {v : Block d N × Fin d → SU2}
    (hv : ∀ qμ, qd (v qμ) 1 ≤ κ) :
    ENNReal.ofReal (Real.exp (-(β * actGap d s N κ))) *
        condZ (d := d) (s := s) (N := N) β (fun _ => 1) ≤ condZ (d := d) (s := s) (N := N) β v := by
  rw [condZ_eq, condZ_eq, ← lintegral_const_mul (ENNReal.ofReal _)
    (show Measurable fun c : NT d s N → SU2 => boltz β (setAx (fun _ => (1 : SU2)) (comb c)) from
      (measurable_boltz β).comp ((measurable_setAx_const _).comp measurable_comb))]
  refine lintegral_mono fun c => ?_
  simp only [boltz]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have := wilsonDev_le_of_qd _ _ hκ (qd_setAx_le (s := s) hκ hv (comb c))
  unfold actGap
  nlinarith [this]

theorem condZ_eq_ofReal (β : ℝ) (v : Block d N × Fin d → SU2) :
    condZ (d := d) (s := s) (N := N) β v =
      ENNReal.ofReal (∫ c, Real.exp (-(β * wilsonDev (setAx v (comb c)))) ∂prodHaar (NT d s N)) := by
  have hg : Measurable fun c : NT d s N → SU2 => wilsonDev (setAx v (comb c)) :=
    continuous_wilsonDev.measurable.comp ((measurable_setAx_const _).comp measurable_comb)
  rw [condZ_eq, ofReal_integral_eq_lintegral_ofReal]
  · rfl
  · exact Integrable.of_bound (Real.measurable_exp.comp (hg.const_mul β).neg).aestronglyMeasurable
      (Real.exp (|β| * wdMax d s N)) (Filter.Eventually.of_forall fun c => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.mpr ?_
        have h0 := wilsonDev_nonneg (setAx v (comb c))
        have h1 := wilsonDev_le (setAx v (comb c))
        have : |β * wilsonDev (setAx v (comb c))| ≤ |β| * wdMax d s N := by
          rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg β)
        linarith [neg_abs_le (β * wilsonDev (setAx v (comb c)))])
  · exact Filter.Eventually.of_forall fun c => (Real.exp_pos _).le

/-- **Gibbs' inequality for every coarse field**: `E_{condLaw5 β v}[S] ≤ −log Z(v)/β`. -/
theorem lintegral_wilsonDev_le_v {β : ℝ} (hβ : 0 < β) (v : Block d N × Fin d → SU2) :
    ∫⁻ W : Link d s N → SU2, ENNReal.ofReal (wilsonDev W) ∂condLaw5 β v ≤
      ENNReal.ofReal (-Real.log (condZ (d := d) (s := s) (N := N) β v).toReal / β) := by
  set g : (NT d s N → SU2) → ℝ := fun c => wilsonDev (setAx v (comb c)) with hgdef
  have hg : Measurable g :=
    continuous_wilsonDev.measurable.comp ((measurable_setAx_const _).comp measurable_comb)
  have h0 : ∀ c, 0 ≤ g c := fun c => wilsonDev_nonneg _
  have hM : ∀ c, g c ≤ wdMax d s N := fun c => wilsonDev_le _
  set Z := ∫ c, Real.exp (-(β * g c)) ∂prodHaar (NT d s N) with hZdef
  set I := ∫ c, Real.exp (-(β * g c)) * g c ∂prodHaar (NT d s N) with hIdef
  have hZe : condZ (d := d) (s := s) (N := N) β v = ENNReal.ofReal Z := condZ_eq_ofReal β v
  have hZpos : 0 < Z := by
    have := (condZ_ne (d := d) (s := s) (N := N) β v).1
    rw [hZe] at this
    exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr this)
  have hgi := gibbs_ineq (prodHaar (NT d s N)) hg h0 hM hβ.le
  have hI : ∫⁻ c, boltz β (setAx v (comb c)) * ENNReal.ofReal (wilsonDev (setAx v (comb c)))
      ∂prodHaar (NT d s N) = ENNReal.ofReal I := by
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
    (ENNReal.measurable_ofReal.comp continuous_wilsonDev.measurable), hI, hZe,
    ENNReal.toReal_ofReal hZpos.le, ← ENNReal.ofReal_inv_of_pos hZpos,
    ← ENNReal.ofReal_mul (inv_pos.mpr hZpos).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ hβ]
  have : Z⁻¹ * I * β = Z⁻¹ * (β * I) := by ring
  rw [this]
  have h2 : Z⁻¹ * (β * I) ≤ Z⁻¹ * (-(Z * Real.log Z)) :=
    mul_le_mul_of_nonneg_left hgi (inv_pos.mpr hZpos).le
  have h3 : Z⁻¹ * (-(Z * Real.log Z)) = -Real.log Z := by field_simp
  linarith

/-- The per-site mean-action constant for link-small coarse fields. -/
noncomputable def curvBound (d s : ℕ) (β κ : ℝ) : ℝ :=
  meanDevBound d s β + 4 * (s : ℝ) ^ d * (d : ℝ) ^ 2 * κ

/-- **MEAN ACTION FOR A LINK-SMALL COARSE FIELD, N-UNIFORM PER VOLUME.**  If every coarse link
is within chordal distance `κ` of `1`, then for every torus size
`E_{condLaw5 β v}[S] ≤ N^d · (meanDevBound d s β + 4 s^d d² κ)` (`β ≥ 1`). -/
theorem lintegral_wilsonDev_small {β κ : ℝ} (hβ : 1 ≤ β) (hκ : 0 ≤ κ)
    {v : Block d N × Fin d → SU2} (hv : ∀ qμ, qd (v qμ) 1 ≤ κ) :
    ∫⁻ W : Link d s N → SU2, ENNReal.ofReal (wilsonDev W) ∂condLaw5 β v ≤
      ENNReal.ofReal ((N : ℝ) ^ d * curvBound d s β κ) := by
  have hβ0 : 0 < β := by linarith
  refine (lintegral_wilsonDev_le_v hβ0 v).trans (ENNReal.ofReal_le_ofReal ?_)
  set Δ := actGap d s N κ
  have hZ1 : Zlow d s N β ≤ (condZ (d := d) (s := s) (N := N) β (fun _ => 1)).toReal :=
    Zlow_le_condZ hβ0
  have hcmp := condZ_ge_of_small (d := d) (s := s) (N := N) hβ0.le hκ hv
  have hZv : Real.exp (-(β * Δ)) * Zlow d s N β ≤ (condZ (d := d) (s := s) (N := N) β v).toReal := by
    have := ENNReal.toReal_mono (condZ_ne β v).2 hcmp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
    exact (mul_le_mul_of_nonneg_left hZ1 (Real.exp_pos _).le).trans this
  have hpos : 0 < Real.exp (-(β * Δ)) * Zlow d s N β := mul_pos (Real.exp_pos _) (Zlow_pos β)
  have hlog := Real.log_le_log hpos hZv
  rw [Real.log_mul (Real.exp_pos _).ne' (Zlow_pos β).ne', Real.log_exp] at hlog
  have hZl := neg_log_Zlow_le (d := d) (s := s) (N := N) hβ
  have hΔ : Δ = (N : ℝ) ^ d * (4 * (s : ℝ) ^ d * (d : ℝ) ^ 2 * κ) := by
    simp only [Δ, actGap, card_site]; push_cast; ring
  rw [div_le_iff₀ hβ0]
  unfold curvBound
  rw [hΔ] at hlog
  nlinarith [hlog, hZl]

/-- Coarse fields that are, up to a coarse gauge, within link distance `κ` of `1`. -/
def SmallCoarse (κ : ℝ) (v : Block d N × Fin d → SU2) : Prop :=
  ∃ (h : Block d N → SU2) (v' : Block d N × Fin d → SU2), (∀ qμ, qd (v' qμ) 1 ≤ κ) ∧ v = cgauge h v'

omit [NeZero N] in
theorem pureGauge_smallCoarse {v : Block d N × Fin d → SU2} (hv : IsPureGauge v) :
    SmallCoarse 0 v := by
  obtain ⟨h, rfl⟩ := hv
  exact ⟨h, fun _ => 1, fun _ => (qd_self _).le, rfl⟩

/-- The mean-action bound on the gauge-invariant class `SmallCoarse κ`. -/
theorem lintegral_wilsonDev_smallCoarse {β κ : ℝ} (hβ : 1 ≤ β) (hκ : 0 ≤ κ)
    {v : Block d N × Fin d → SU2} (hv : SmallCoarse κ v) :
    ∫⁻ W : Link d s N → SU2, ENNReal.ofReal (wilsonDev W) ∂condLaw5 β v ≤
      ENNReal.ofReal ((N : ℝ) ^ d * curvBound d s β κ) := by
  obtain ⟨h, v', hv', rfl⟩ := hv
  rw [lintegral_condLaw5_cgauge]
  simp_rw [wilsonDev_gaugeT]
  exact lintegral_wilsonDev_small hβ hκ hv'

/-- **VOLUME-AVERAGED ONE-PLAQUETTE BOUND (small coarse curvature).**  For `μ < ν`, every base
point `x`, every torus size, and every `v ∈ SmallCoarse κ`, the SUM over the `N^d` block
translates of `E[1 − ½ tr U_p]` is `≤ N^d · curvBound`: the AVERAGE is `≤ curvBound d s β κ`. -/
theorem sum_lintegral_pdev_smallCoarse {β κ : ℝ} (hβ : 1 ≤ β) (hκ : 0 ≤ κ)
    {v : Block d N × Fin d → SU2} (hv : SmallCoarse κ v) (x : Site d s N) {μ ν : Fin d}
    (hμν : μ < ν) :
    ∑ b : Block d N, ∫⁻ W : Link d s N → SU2, ENNReal.ofReal (pdev W (x + tB b) μ ν) ∂condLaw5 β v ≤
      ENNReal.ofReal ((N : ℝ) ^ d * curvBound d s β κ) := by
  rw [← lintegral_finsetSum (μ := condLaw5 β v) Finset.univ
    (f := fun b (W : Link d s N → SU2) => ENNReal.ofReal (pdev W (x + tB b) μ ν))
    (fun b _ => ENNReal.measurable_ofReal.comp (continuous_pdev _ μ ν).measurable)]
  refine le_trans (lintegral_mono fun W => ?_) (lintegral_wilsonDev_smallCoarse hβ hκ hv)
  rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => pdev_nonneg W _ μ ν]
  exact ENNReal.ofReal_le_ofReal (orbit_pdev_le W x hμν)

/-- **Averaged Markov form**: `∑_b P(dev of the b-th translate ≥ θ) ≤ N^d · curvBound / θ`, so the
expected FRACTION of block translates where the plaquette is `θ`-bad is `≤ curvBound/θ`. -/
theorem sum_prob_pdev_smallCoarse {β κ θ : ℝ} (hβ : 1 ≤ β) (hκ : 0 ≤ κ) (hθ : 0 < θ)
    {v : Block d N × Fin d → SU2} (hv : SmallCoarse κ v) (x : Site d s N) {μ ν : Fin d}
    (hμν : μ < ν) :
    ∑ b : Block d N, condLaw5 β v
        {W : Link d s N → SU2 | ENNReal.ofReal θ ≤ ENNReal.ofReal (pdev W (x + tB b) μ ν)} ≤
      ENNReal.ofReal ((N : ℝ) ^ d * curvBound d s β κ) / ENNReal.ofReal θ := by
  have hθ0 : ENNReal.ofReal θ ≠ 0 := by simpa using hθ
  calc ∑ b : Block d N, condLaw5 β v
        {W : Link d s N → SU2 | ENNReal.ofReal θ ≤ ENNReal.ofReal (pdev W (x + tB b) μ ν)}
      ≤ ∑ b : Block d N, (∫⁻ W : Link d s N → SU2, ENNReal.ofReal (pdev W (x + tB b) μ ν)
          ∂condLaw5 β v) / ENNReal.ofReal θ :=
        Finset.sum_le_sum fun b _ => meas_ge_le_lintegral_div
          (ENNReal.measurable_ofReal.comp (continuous_pdev _ μ ν).measurable).aemeasurable
          hθ0 ENNReal.ofReal_ne_top
    _ = (∑ b : Block d N, ∫⁻ W : Link d s N → SU2, ENNReal.ofReal (pdev W (x + tB b) μ ν)
          ∂condLaw5 β v) / ENNReal.ofReal θ := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ _ := by
        gcongr
        exact sum_lintegral_pdev_smallCoarse hβ hκ hv x hμν

omit [NeZero N] in
/-- **Non-vacuity of claim (iii)**: for every `κ > 0` (`d, N ≥ 2`) there is a coarse field
with every link within `κ` of `1`, a NONZERO coarse curvature, and hence NOT pure gauge. -/
theorem exists_smallCurv_not_pureGauge (hd : 2 ≤ d) (hN : 2 ≤ N) {κ : ℝ} (hκ : 0 < κ) :
    ∃ v : Block d N × Fin d → SU2, (∀ qμ, qd (v qμ) 1 ≤ κ) ∧
      (∃ q μ ν, cplaq v q μ ν ≠ SU2.one) ∧ ¬ IsPureGauge v := by
  classical
  set μ0 : Fin d := ⟨0, by omega⟩
  set μ1 : Fin d := ⟨1, by omega⟩
  have h01 : μ1 ≠ μ0 := by simp [μ0, μ1, Fin.ext_iff]
  have h1 := one_ne_zero_zmod hN
  have e2 : (Pi.single μ1 (1 : ZMod N) : Block d N) ≠ 0 := by
    intro h; have := congrFun h μ1; simp at this; exact h1 this
  set v : Block d N × Fin d → SU2 := fun qμ => if qμ = (0, μ0) then rotT (κ / 2) else SU2.one
  have hsmall : ∀ qμ, qd (v qμ) 1 ≤ κ := by
    intro qμ
    simp only [v]
    split_ifs
    · have := qd_rotT_le (t := κ / 2) (by linarith); linarith
    · show qd SU2.one SU2.one ≤ κ
      rw [qd_self]; exact hκ.le
  have hc : cplaq v 0 μ0 μ1 = rotT (κ / 2) := by
    have n1 : ((0 : Block d N) + Pi.single μ0 1, μ1) ≠ (0, μ0) := by
      simp [Prod.ext_iff, h01]
    have n2 : ((0 : Block d N) + Pi.single μ1 1, μ0) ≠ (0, μ0) := by
      simp [Prod.ext_iff, e2]
    have n3 : ((0 : Block d N), μ1) ≠ (0, μ0) := by simp [Prod.ext_iff, h01]
    simp only [cplaq, v, if_pos rfl, if_neg n1, if_neg n2, if_neg n3]
    simp only [← SU2Haar.mul_def, ← SU2Haar.inv_def, ← SU2Haar.one_def, inv_one, mul_one]
  have hne : cplaq v 0 μ0 μ1 ≠ SU2.one := by
    rw [hc]; exact rotT_ne_one (by linarith)
  exact ⟨v, hsmall, ⟨0, μ0, μ1, hne⟩, fun hp => hne (cplaq_pureGauge hp 0 μ0 μ1)⟩

/-! ## Headlines (claims (ii) and (iii) kept separate; claim (i) is Stage 10's `stage10_collar_bridge`) -/

open Filter Topology in
/-- **HEADLINE (ii), PURE-GAUGE PUSHFORWARD.**  For `s, d ≥ 2`:
1. for every torus size, every `β` and every coarse gauge `h`, `condLaw5 β (1^h)` is the
   pushforward of `condLaw5 β 1` by the block-constant gauge map `g = W ↦ W^{liftG h}`;
2. DLR at `v = 1^h`: the block kernel under `condLaw5 β 1^h` is the pushforward of
   `specK β q e'` (`e'` = the gauge-undone exterior) by `a ↦ g(merge q a e')`.  So the bridge of
   item 4 describes the ACTUAL block of the law at `v`, in background-rotated chart coordinates.
   As in Stage 8, `specK` is one version of the conditional law (determined for a.e. exterior);
   uniqueness of versions is not formalised;
3. `η(β) → 0`, and ONE β-threshold such that for every larger `β`, every torus size `L`, every
   block `q` and every representative `h`: `P_{condLaw5 β 1^h}(W ∈ GColV(q,h)) ≥ 1 − η(β)`;
4. ONE β-threshold such that for every larger `β`, every `L, q, h` and every `W ∈ GColV(q,h)`,
   Stage 9's `LocalBridgeE` holds at the gauge-undone exterior with Stage 10's constants. -/
theorem stage11_pureGauge (hs : 2 ≤ s) (hd : 2 ≤ d) :
    (∀ (L : ℕ) [NeZero L] (β : ℝ) (h : Block d L → SU2),
      Measure.map (gaugeT (liftG h)) (condLaw5 (s := s) β (fun _ => 1)) =
        condLaw5 β (cgauge h (fun _ => 1))) ∧
    (∀ (L : ℕ) [NeZero L] (β : ℝ) (q : Block d L) (h : Block d L → SU2)
      (F : (Link d s L → SU2) → ℝ≥0∞), Measurable F →
      ∫⁻ W, F W ∂condLaw5 β (cgauge h (fun _ => 1)) =
        ∫⁻ W, (∫⁻ a, F (gaugeT (liftG h) (merge q a (extOf q (gaugeT (liftG (ginv h)) W))))
          ∂specK β q (extOf q (gaugeT (liftG (ginv h)) W))) ∂condLaw5 β (cgauge h (fun _ => 1))) ∧
    Tendsto (fun β : ℝ => etaCol d s β (β ^ (1 / 8 : ℝ))) atTop (𝓝 0) ∧
    (∀ᶠ β : ℝ in atTop, ∀ (L : ℕ) [NeZero L] (q : Block d L) (h : Block d L → SU2),
      1 - etaCol d s β (β ^ (1 / 8 : ℝ)) ≤
        (condLaw5 β (cgauge h (fun _ => 1)) (GColV (s := s) β (β ^ (1 / 8 : ℝ)) q h)).toReal) ∧
    (∀ᶠ β : ℝ in atTop, ∀ (L : ℕ) [NeZero L] (q : Block d L) (h : Block d L → SU2)
      (W : Link d s L → SU2), W ∈ GColV β (β ^ (1 / 8 : ℝ)) q h →
      LocalBridgeE d s L q β (extOf q (gaugeT (liftG (ginv h)) W)) (boxScale d s * β ^ (1 / 8 : ℝ))
          (deltaE d s β (boxScale d s * β ^ (1 / 8 : ℝ))) (epsE d s β (β ^ (1 / 8 : ℝ))) ∧
        ∀ i, |mE β q (extOf q (gaugeT (liftG (ginv h)) W)) i| ≤ meanConst d s * β ^ (1 / 8 : ℝ)) :=
  ⟨fun _ _ β h => map_condLaw5_pureGauge β h,
    fun _ _ β q h F hF => condLaw5_DLR_pureGauge β q h F hF,
    (collar_prob_pureGauge_uniform hs hd).1,
    (collar_prob_pureGauge_uniform hs hd).2, localBridge_pureGauge hs hd⟩

/-- **HEADLINE (iii), SMALL NONZERO COARSE CURVATURE (volume-averaged only).**  For every torus
size `L`, every `β ≥ 1`, `κ ≥ 0`, every `v ∈ SmallCoarse κ` (links within `κ` of `1` up to a
coarse gauge), every base point and every `μ < ν`:
`(1/L^d) ∑_b E[1 − ½ tr U_{x + s b}] ≤ meanDevBound d s β + 4 s^d d² κ`, written multiplied out.
Non-vacuity: for `d, L ≥ 2` and every `κ > 0` the class contains fields with nonzero coarse
curvature (so not pure gauge). -/
theorem stage11_smallCurvature (hd : 2 ≤ d) :
    (∀ (L : ℕ) [NeZero L] {β κ : ℝ}, 1 ≤ β → 0 ≤ κ → ∀ (v : Block d L × Fin d → SU2),
      SmallCoarse κ v → ∀ (x : Site d s L) {μ ν : Fin d}, μ < ν →
      ∑ b : Block d L, ∫⁻ W : Link d s L → SU2, ENNReal.ofReal (pdev W (x + tB b) μ ν)
          ∂condLaw5 β v ≤ ENNReal.ofReal ((L : ℝ) ^ d * curvBound d s β κ)) ∧
    (∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ {κ : ℝ}, 0 < κ →
      ∃ v : Block d L × Fin d → SU2, SmallCoarse κ v ∧
        (∃ q μ ν, cplaq v q μ ν ≠ SU2.one) ∧ ¬ IsPureGauge v) := by
  refine ⟨fun L _ β κ hβ hκ v hv x μ ν hμν => sum_lintegral_pdev_smallCoarse hβ hκ hv x hμν,
    fun L _ hL κ hκ => ?_⟩
  obtain ⟨v, hv, hc, hp⟩ := exists_smallCurv_not_pureGauge (N := L) hd hL hκ
  refine ⟨v, ⟨fun _ => 1, v, hv, ?_⟩, hc, hp⟩
  funext qμ
  simp only [cgauge, ← SU2Haar.mul_def, ← SU2Haar.inv_def]
  group

end MathIR.YM.BalabanStage11

#print axioms MathIR.YM.BalabanStage11.blk_tree
#print axioms MathIR.YM.BalabanStage11.blk_axLink
#print axioms MathIR.YM.BalabanStage11.blk_axLink_end
#print axioms MathIR.YM.BalabanStage11.gaugeT_setAx_comb
#print axioms MathIR.YM.BalabanStage11.measurable_gaugeT_lift
#print axioms MathIR.YM.BalabanStage11.gaugeT_ginv_gaugeT
#print axioms MathIR.YM.BalabanStage11.gaugeT_gaugeT_ginv
#print axioms MathIR.YM.BalabanStage11.coe_gEq
#print axioms MathIR.YM.BalabanStage11.lintegral_gauge_comb
#print axioms MathIR.YM.BalabanStage11.condZ_cgauge
#print axioms MathIR.YM.BalabanStage11.lintegral_condLaw5_gauge
#print axioms MathIR.YM.BalabanStage11.map_gauge_condLaw5
#print axioms MathIR.YM.BalabanStage11.lintegral_condLaw5_cgauge
#print axioms MathIR.YM.BalabanStage11.condLaw5_cgauge_apply
#print axioms MathIR.YM.BalabanStage11.lintegral_condLaw5_pureGauge
#print axioms MathIR.YM.BalabanStage11.map_condLaw5_pureGauge
#print axioms MathIR.YM.BalabanStage11.pdev_gaugeT
#print axioms MathIR.YM.BalabanStage11.lintegral_pdev_pureGauge
#print axioms MathIR.YM.BalabanStage11.gaugeT_ginv_apply
#print axioms MathIR.YM.BalabanStage11.condLaw5_pureGauge_GColV
#print axioms MathIR.YM.BalabanStage11.collar_prob_pureGauge_ge
#print axioms MathIR.YM.BalabanStage11.collar_prob_pureGauge_uniform
#print axioms MathIR.YM.BalabanStage11.condLaw5_DLR_pureGauge
#print axioms MathIR.YM.BalabanStage11.localBridge_pureGauge
#print axioms MathIR.YM.BalabanStage11.bg_mem_GColV
#print axioms MathIR.YM.BalabanStage11.one_ne_zero_zmod
#print axioms MathIR.YM.BalabanStage11.negOne_ne_one
#print axioms MathIR.YM.BalabanStage11.exists_nonconst_pureGauge
#print axioms MathIR.YM.BalabanStage11.cplaq_cgauge
#print axioms MathIR.YM.BalabanStage11.cplaq_pureGauge
#print axioms MathIR.YM.BalabanStage11.polyC_cgauge
#print axioms MathIR.YM.BalabanStage11.polyC_one
#print axioms MathIR.YM.BalabanStage11.nsmul_single_self
#print axioms MathIR.YM.BalabanStage11.polyC_pureGauge
#print axioms MathIR.YM.BalabanStage11.qd_rotT_le
#print axioms MathIR.YM.BalabanStage11.rotT_ne_one
#print axioms MathIR.YM.BalabanStage11.negOne_central
#print axioms MathIR.YM.BalabanStage11.vTwist_comm
#print axioms MathIR.YM.BalabanStage11.vTwist_shift
#print axioms MathIR.YM.BalabanStage11.cplaq_vTwist
#print axioms MathIR.YM.BalabanStage11.polyC_vTwist
#print axioms MathIR.YM.BalabanStage11.blk_apply
#print axioms MathIR.YM.BalabanStage11.cellOf_apply
#print axioms MathIR.YM.BalabanStage11.sgn_central
#print axioms MathIR.YM.BalabanStage11.sgn_dir
#print axioms MathIR.YM.BalabanStage11.sgn_shift
#print axioms MathIR.YM.BalabanStage11.sgn_tree
#print axioms MathIR.YM.BalabanStage11.sgn_axLink
#print axioms MathIR.YM.BalabanStage11.group_L1
#print axioms MathIR.YM.BalabanStage11.group_L2
#print axioms MathIR.YM.BalabanStage11.plaqT_zmul
#print axioms MathIR.YM.BalabanStage11.wilsonDev_zmul
#print axioms MathIR.YM.BalabanStage11.measurable_zmul
#print axioms MathIR.YM.BalabanStage11.zmul_zmul
#print axioms MathIR.YM.BalabanStage11.zmul_setAx_comb
#print axioms MathIR.YM.BalabanStage11.measurePreserving_sgnNT
#print axioms MathIR.YM.BalabanStage11.lintegral_condLaw5_zmul
#print axioms MathIR.YM.BalabanStage11.map_zmul_condLaw5
#print axioms MathIR.YM.BalabanStage11.zv_one
#print axioms MathIR.YM.BalabanStage11.map_zmul_condLaw5_one
#print axioms MathIR.YM.BalabanStage11.centralGauge_one
#print axioms MathIR.YM.BalabanStage11.centralGauge_cgauge
#print axioms MathIR.YM.BalabanStage11.vTwist_neg_central
#print axioms MathIR.YM.BalabanStage11.centralGauge_zv
#print axioms MathIR.YM.BalabanStage11.polyC_central
#print axioms MathIR.YM.BalabanStage11.polyC_centralGauge
#print axioms MathIR.YM.BalabanStage11.rotT_ne_negOne
#print axioms MathIR.YM.BalabanStage11.flat_not_centralGauge
#print axioms MathIR.YM.BalabanStage11.abs_a0_sub_le
#print axioms MathIR.YM.BalabanStage11.qd_mul_le
#print axioms MathIR.YM.BalabanStage11.qd_inv
#print axioms MathIR.YM.BalabanStage11.qd_plaqT_le
#print axioms MathIR.YM.BalabanStage11.wilsonDev_le_of_qd
#print axioms MathIR.YM.BalabanStage11.qd_setAx_le
#print axioms MathIR.YM.BalabanStage11.condZ_ge_of_small
#print axioms MathIR.YM.BalabanStage11.condZ_eq_ofReal
#print axioms MathIR.YM.BalabanStage11.lintegral_wilsonDev_le_v
#print axioms MathIR.YM.BalabanStage11.lintegral_wilsonDev_small
#print axioms MathIR.YM.BalabanStage11.pureGauge_smallCoarse
#print axioms MathIR.YM.BalabanStage11.lintegral_wilsonDev_smallCoarse
#print axioms MathIR.YM.BalabanStage11.sum_lintegral_pdev_smallCoarse
#print axioms MathIR.YM.BalabanStage11.sum_prob_pdev_smallCoarse
#print axioms MathIR.YM.BalabanStage11.exists_smallCurv_not_pureGauge
#print axioms MathIR.YM.BalabanStage11.stage11_pureGauge
#print axioms MathIR.YM.BalabanStage11.stage11_smallCurvature
