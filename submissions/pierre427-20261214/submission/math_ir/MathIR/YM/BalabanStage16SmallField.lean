/-
  MathIR/YM/BalabanStage16SmallField.lean
  ---------------------------------------
  Bałaban programme, Stage 16 (bridge round 2, 2026-12-02): the R2 small-field step.
  Toolchain: the `math_ir` package's `leanprover/lean4:v4.32.0`, Mathlib.
  Imports (not edited): `BalabanStage15Extension` (hence Stages 2–15).
  Report: `ym_bridge_round2/BALABAN_STAGE16_REPORT.md`.

  Kernel-checked (axioms `propext, Classical.choice, Quot.sound` at most):
  A. (SU(2) symmetrisation, no derivatives) `a0_mul_sym`: `Re(XgY) + Re(Xg⁻¹Y) = 2 Re(g) Re(XY)`.
     Hence the Wilson action is SYMMETRIC-QUADRATIC in every link (`wilsonDev_update_sym`,
     constant `4d`), and Fubini over the links with the pair `g, g⁻¹` gives the NORMALISER LOWER
     BOUND `∫ e^{−βS} dHaar^n ≥ e^{−βS(a0)} ζ(4dβ)^n` centred at ANY configuration `a0`
     (`lintegral_exp_ge`), with `ζ(t) = ∫ e^{−t(1 − Re g)} dHaar ≥ e^{−1/2}(⌈4√t⌉+1)^{−4}`.
  B. (SHARP CONDITIONAL TAIL: the fluctuation half of R2, closed up to an O(n ln β/β) entropy
     shift; relative to a certificate, no typical-value estimate) `specKV_tail_sharp`, `specKR_tail_sharp`:
     for every coarse field `v`, every exterior, every certificate `a0` and every `N`,
     `γ(T > T(a0) + t) ≤ e^{−βt} entLink(d,β)^{#links}`, with the certificate at factor `1`
     (Stage 14's `lfBound` has `2 T(a0)`, a `64 d² s^d` shift and `(6√β)^{4ds^d}`).
  C. (integration) `condLaw5_bigT_good_sharp`, `condLaw5_bigT_le_shell_sharp`: the sharp
     version of Stage 14's local bound and Stage 15's one-step recursion.
  D. (TWO-THRESHOLD REGION BOUND) `RShell v R θ_S` (exterior plaquettes next to the region,
     touching no block of `R`), the REGION EXTENSION LEMMA `Tloc_mergeR_one_le`, and
     `condLaw5_allBad_RShell_le` / `condLaw5_allBad_le`:
     `P_v(every q ∈ R has T_q > θ_L, ext ∈ RShell(θ_S)) ≤ ρ^{|R|} P_v(ext ∈ RShell)`,
     `ρ = e^{−β(θ_L/3 − θ₀(κ,θ_S))} entLink^{d s^d}` (a plaquette touches at most 3 blocks); the
     residue is a block outside `R`, adjacent to `R` (`InCollar`), with `T_b > θ_S`
     (`mergeR_mem_bigT_of_not_RShell`).  The reading `θ_S < T_b ≤ θ_L` holds only when `R` is a
     cluster that is MAXIMAL under `InCollar` (*-)adjacency; that cluster sum is not formalised.
  HEADLINE `stage16_small_field`.

  classification: derived_lemma.  Classical.
  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - The deterministic half of R2 is NOT improved: the background scale is still Stage 15's
    `θ₀(κ, θ_S) = 32 d² s^d (2κ + (d−1)(s−1)s√(2θ_S))²` (`5.9·10⁵ θ_S` at `d = 4, s = 2, κ = 0`).
    The two-threshold bound needs `θ_L > 4 θ₀(κ, θ_S) + O(d s^d log β / β)`; the blocks with
    `θ_S < T ≤ θ_L` (the intermediate band) are neither penalised nor certified.
  - No connected-set (lattice-animal) sum is formalised; the Peierls sum over clusters is written
    in the report only.  No Gaussian/background-field covariance, no cluster expansion.
  - `CollarCoarseSmall κ` is link-level (not gauge-covariant), as in Stage 15.
  - No RG step, no UV stability, no mass gap.
  - Does NOT verify `src/mlx2/` inference runtime code (`scope: "mlx2_runtime"` is separate).
-/
import MathIR.YM.BalabanStage15Extension
import MathIR.YM.BalabanStage9CovarianceComparison
import MathIR.YM.BalabanStage9ExteriorResponse

set_option maxHeartbeats 1000000
set_option autoImplicit false

open scoped BigOperators ENNReal Matrix
open Finset Filter Topology
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.BalabanStage16

open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage4Regularity
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage6
open MathIR.YM.BalabanStage7
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage8RestrictedPrecisionDecay
open MathIR.YM.BalabanStage9
open MathIR.YM.BalabanStage9CovarianceComparison
open MathIR.YM.BalabanStage9ExteriorResponse
open MathIR.YM.BalabanStage10
open MathIR.YM.BalabanStage11
open MathIR.YM.BalabanStage12
open MathIR.YM.BalabanStage14
open MathIR.YM.BalabanStage15
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar

/-! ## Part A. The SU(2) symmetrisation identity and the abstract normaliser bound -/

/-- **SU(2) symmetrisation.**  `Re(X g Y) + Re(X g⁻¹ Y) = 2 Re(g) Re(X Y)`: the quaternion
`g + g⁻¹ = 2 Re(g)` is real, and the product is bilinear. -/
theorem a0_mul_sym (X Y g : SU2) :
    (X * g * Y).a0 + (X * g⁻¹ * Y).a0 = 2 * g.a0 * (X * Y).a0 := by
  simp only [SU2Haar.mul_def, SU2Haar.inv_def, SU2.mul, SU2.inv]; ring

theorem a0_le_one (u : SU2) : u.a0 ≤ 1 := by
  nlinarith [u.norm_sq, sq_nonneg u.a1, sq_nonneg u.a2, sq_nonneg u.a3, sq_nonneg (u.a0 - 1)]

/-- The symmetrised plaquette deviation exceeds the unperturbed one by at most `1 − Re g`. -/
theorem pdev_sym_le (X Y g : SU2) :
    (1 - (X * g * Y).a0) + (1 - (X * g⁻¹ * Y).a0) ≤ 2 * (1 - (X * Y).a0) + 2 * (1 - g.a0) := by
  have h := a0_mul_sym X Y g
  have h1 := a0_le_one (X * Y)
  have h2 := a0_le_one g
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

section Abstract

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Symmetric quadratic upper bound** of a function of `ι`-indexed SU(2) variables: replacing one
coordinate `x_i` by `x_i g` and by `x_i g⁻¹`, the average of the two values exceeds `Φ x` by at
most `c (1 − Re g)`.  No critical point, no derivative: the linear term cancels in the pair. -/
def SymmQuad (c : ℝ) (Φ : (ι → SU2) → ℝ) : Prop :=
  ∀ (x : ι → SU2) (i : ι) (g : SU2),
    Φ (Function.update x i (x i * g)) + Φ (Function.update x i (x i * g⁻¹)) ≤
      2 * Φ x + 2 * c * (1 - g.a0)

/-- The one-link partition function `ζ(t) = ∫ exp(−t (1 − Re g)) dHaar(g)`. -/
noncomputable def zetaH (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ g, ENNReal.ofReal (Real.exp (-(t * (1 - g.a0)))) ∂su2Haar

theorem measurable_expw (t : ℝ) :
    Measurable fun g : SU2 => ENNReal.ofReal (Real.exp (-(t * (1 - g.a0)))) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((measurable_const.sub SU2.measurable_a0).const_mul t).neg)

theorem exp_add_exp_ge (u v : ℝ) : 2 * Real.exp ((u + v) / 2) ≤ Real.exp u + Real.exp v := by
  have hu : Real.exp u = Real.exp (u / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  have hv : Real.exp v = Real.exp (v / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  have huv : Real.exp ((u + v) / 2) = Real.exp (u / 2) * Real.exp (v / 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [hu, hv, huv]
  nlinarith [sq_nonneg (Real.exp (u / 2) - Real.exp (v / 2))]

omit [Fintype ι] in
/-- **One coordinate.**  Integrating out `x_i` against Haar costs at most a factor `ζ(βc)`. -/
theorem lintegral_update_ge {β c : ℝ} (hβ : 0 ≤ β) {Φ : (ι → SU2) → ℝ} (hΦ : Measurable Φ)
    (hS : SymmQuad c Φ) (x : ι → SU2) (i : ι) :
    ENNReal.ofReal (Real.exp (-(β * Φ x))) * zetaH (β * c) ≤
      ∫⁻ t, ENNReal.ofReal (Real.exp (-(β * Φ (Function.update x i t)))) ∂su2Haar := by
  set G : SU2 → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (-(β * Φ (Function.update x i t))))
    with hGdef
  have hGm : Measurable G :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((hΦ.comp (measurable_update x)).const_mul β).neg)
  have hL : ∫⁻ g, G (x i * g) ∂su2Haar = ∫⁻ t, G t ∂su2Haar :=
    (measurePreserving_mul_left (x i)).lintegral_comp hGm
  have hGL : Measurable fun g : SU2 => G (x i * g) := hGm.comp (continuous_const_mul (x i)).measurable
  have hI : ∫⁻ g, G (x i * g⁻¹) ∂su2Haar = ∫⁻ g, G (x i * g) ∂su2Haar :=
    measurePreserving_inv.lintegral_comp (f := fun g => G (x i * g)) hGL
  have hGI : Measurable fun g : SU2 => G (x i * g⁻¹) := hGL.comp continuous_inv.measurable
  set A : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(β * Φ x))) with hA
  have hpt : ∀ g : SU2, 2 * (A * ENNReal.ofReal (Real.exp (-(β * c * (1 - g.a0))))) ≤
      G (x i * g) + G (x i * g⁻¹) := by
    intro g
    have hs := hS x i g
    have hmon : -(β * Φ x) + -(β * c * (1 - g.a0)) ≤
        (-(β * Φ (Function.update x i (x i * g))) + -(β * Φ (Function.update x i (x i * g⁻¹)))) / 2 := by
      have : β * (Φ (Function.update x i (x i * g)) + Φ (Function.update x i (x i * g⁻¹))) ≤
          β * (2 * Φ x + 2 * c * (1 - g.a0)) := mul_le_mul_of_nonneg_left hs hβ
      nlinarith
    have hreal : 2 * (Real.exp (-(β * Φ x)) * Real.exp (-(β * c * (1 - g.a0)))) ≤
        Real.exp (-(β * Φ (Function.update x i (x i * g)))) +
          Real.exp (-(β * Φ (Function.update x i (x i * g⁻¹)))) := by
      rw [← Real.exp_add]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmon) (by norm_num)).trans
        (exp_add_exp_ge _ _)
    simp only [hGdef, hA]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add (Real.exp_pos _).le
      (Real.exp_pos _).le, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hreal
  have h2 : 2 * (A * zetaH (β * c)) ≤ 2 * ∫⁻ t, G t ∂su2Haar := by
    calc 2 * (A * zetaH (β * c))
        = ∫⁻ g, 2 * (A * ENNReal.ofReal (Real.exp (-(β * c * (1 - g.a0))))) ∂su2Haar := by
          rw [lintegral_const_mul 2 ((measurable_expw (β * c)).const_mul A),
            lintegral_const_mul A (measurable_expw (β * c))]
          rfl
      _ ≤ ∫⁻ g, (G (x i * g) + G (x i * g⁻¹)) ∂su2Haar := lintegral_mono hpt
      _ = ∫⁻ g, G (x i * g) ∂su2Haar + ∫⁻ g, G (x i * g⁻¹) ∂su2Haar := lintegral_add_left hGL _
      _ = 2 * ∫⁻ t, G t ∂su2Haar := by rw [hI, hL, two_mul]
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h2

omit [Fintype ι] in
/-- **Iterated over a set of coordinates** (lmarginal induction). -/
theorem lmarginal_ge {β c : ℝ} (hβ : 0 ≤ β) {Φ : (ι → SU2) → ℝ} (hΦ : Measurable Φ)
    (hS : SymmQuad c Φ) (S : Finset ι) (x : ι → SU2) :
    ENNReal.ofReal (Real.exp (-(β * Φ x))) * zetaH (β * c) ^ S.card ≤
      (∫⋯∫⁻_S, (fun y => ENNReal.ofReal (Real.exp (-(β * Φ y)))) ∂(fun _ : ι => su2Haar)) x := by
  have hFm : Measurable fun y : ι → SU2 => ENNReal.ofReal (Real.exp (-(β * Φ y))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hΦ.const_mul β).neg)
  induction S using Finset.induction_on generalizing x with
  | empty => simp
  | insert i S hi ih =>
    rw [lmarginal_insert _ hFm hi x, Finset.card_insert_of_notMem hi, pow_succ]
    have hGm : Measurable fun t : SU2 =>
        ENNReal.ofReal (Real.exp (-(β * Φ (Function.update x i t)))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((hΦ.comp (measurable_update x)).const_mul β).neg)
    calc ENNReal.ofReal (Real.exp (-(β * Φ x))) * (zetaH (β * c) ^ S.card * zetaH (β * c))
        = (ENNReal.ofReal (Real.exp (-(β * Φ x))) * zetaH (β * c)) * zetaH (β * c) ^ S.card := by
          ring
      _ ≤ (∫⁻ t, ENNReal.ofReal (Real.exp (-(β * Φ (Function.update x i t)))) ∂su2Haar) *
            zetaH (β * c) ^ S.card := by gcongr; exact lintegral_update_ge hβ hΦ hS x i
      _ = ∫⁻ t, ENNReal.ofReal (Real.exp (-(β * Φ (Function.update x i t)))) *
            zetaH (β * c) ^ S.card ∂su2Haar := (lintegral_mul_const _ hGm).symm
      _ ≤ _ := lintegral_mono fun t => ih (Function.update x i t)

/-- **THE NORMALISER LOWER BOUND.**  For every `x₀`:
`∫ exp(−βΦ) dHaar^ι ≥ exp(−βΦ(x₀)) · ζ(βc)^{|ι|}`.  Centred at ANY configuration, with the
factor `1` on `Φ(x₀)` (no doubling). -/
theorem lintegral_exp_ge {β c : ℝ} (hβ : 0 ≤ β) {Φ : (ι → SU2) → ℝ} (hΦ : Measurable Φ)
    (hS : SymmQuad c Φ) (x0 : ι → SU2) :
    ENNReal.ofReal (Real.exp (-(β * Φ x0))) * zetaH (β * c) ^ Fintype.card ι ≤
      ∫⁻ y, ENNReal.ofReal (Real.exp (-(β * Φ y))) ∂prodHaar ι := by
  rw [prodHaar, lintegral_eq_lmarginal_univ x0, ← Finset.card_univ]
  exact lmarginal_ge hβ hΦ hS Finset.univ x0

/-- **THE ABSTRACT SHARP TAIL.**  For the Gibbs measure `∝ exp(−βΦ) dHaar^ι`, every `x₀` and every
`t`: `P(Φ > Φ(x₀) + t) ≤ e^{−βt} · ζ(βc)^{−|ι|}`. -/
theorem gibbs_tail_le {β c t : ℝ} (hβ : 0 ≤ β) {Φ : (ι → SU2) → ℝ} (hΦ : Measurable Φ)
    (hS : SymmQuad c Φ) (x0 : ι → SU2) :
    ((∫⁻ y, ENNReal.ofReal (Real.exp (-(β * Φ y))) ∂prodHaar ι)⁻¹ •
        (prodHaar ι).withDensity fun y => ENNReal.ofReal (Real.exp (-(β * Φ y))))
        {y | Φ x0 + t < Φ y} ≤
      ENNReal.ofReal (Real.exp (-(β * t))) * (zetaH (β * c) ^ Fintype.card ι)⁻¹ := by
  set Z := ∫⁻ y, ENNReal.ofReal (Real.exp (-(β * Φ y))) ∂prodHaar ι with hZ
  set A : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(β * Φ x0))) with hA
  set E : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(β * t))) with hE
  set K : ℝ≥0∞ := zetaH (β * c) ^ Fintype.card ι with hK
  set S := {y : ι → SU2 | Φ x0 + t < Φ y} with hSdef
  have hSm : MeasurableSet S := measurableSet_lt measurable_const hΦ
  have hA0 : A ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hAt : A ≠ ⊤ := ENNReal.ofReal_ne_top
  have hnum : ∫⁻ y in S, ENNReal.ofReal (Real.exp (-(β * Φ y))) ∂prodHaar ι ≤ A * E := by
    calc ∫⁻ y in S, ENNReal.ofReal (Real.exp (-(β * Φ y))) ∂prodHaar ι
        ≤ ∫⁻ _ in S, A * E ∂prodHaar ι := by
          refine setLIntegral_mono measurable_const fun y hy => ?_
          rw [hA, hE, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have : Φ x0 + t < Φ y := hy
          nlinarith
      _ = A * E * prodHaar ι S := setLIntegral_const _ _
      _ ≤ A * E * 1 := by gcongr; exact prob_le_one
      _ = A * E := mul_one _
  have hden : A * K ≤ Z := lintegral_exp_ge hβ hΦ hS x0
  rw [Measure.smul_apply, withDensity_apply _ hSm, smul_eq_mul]
  calc Z⁻¹ * ∫⁻ y in S, ENNReal.ofReal (Real.exp (-(β * Φ y))) ∂prodHaar ι
      ≤ (A * K)⁻¹ * (A * E) := by gcongr
    _ = E * K⁻¹ := by
        rw [ENNReal.mul_inv (Or.inl hA0) (Or.inl hAt)]
        calc A⁻¹ * K⁻¹ * (A * E) = (A⁻¹ * A) * (E * K⁻¹) := by ring
          _ = E * K⁻¹ := by rw [ENNReal.inv_mul_cancel hA0 hAt, one_mul]

end Abstract

open MathIR.YM.BalabanSmallFieldHaarBallVolume MathIR.YM.BalabanBackgroundFieldFluctuationRG in
/-- **Explicit one-link partition function.**  `ζ(t) ≥ e^{−tδ²/2} / (⌈4/δ⌉+1)⁴` for `t ≥ 0`,
`δ > 0` (the Haar ball of chordal radius `δ`). -/
theorem zetaH_ge {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) :
    ENNReal.ofReal (Real.exp (-(t * (δ ^ 2 / 2))) / (Nat.ceil (4 / δ) + 1 : ℝ) ^ 4) ≤ zetaH t := by
  set B := su2Ball δ with hB
  have hBm : MeasurableSet B := measurableSet_su2Ball δ
  have hball := su2Haar_su2Ball_ge hδ
  have hX : (0 : ℝ) < (Nat.ceil (4 / δ) + 1 : ℝ) ^ 4 := by positivity
  calc ENNReal.ofReal (Real.exp (-(t * (δ ^ 2 / 2))) / (Nat.ceil (4 / δ) + 1 : ℝ) ^ 4)
      = ENNReal.ofReal (Real.exp (-(t * (δ ^ 2 / 2)))) *
          ENNReal.ofReal (1 / (Nat.ceil (4 / δ) + 1 : ℝ) ^ 4) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; ring_nf
    _ ≤ ENNReal.ofReal (Real.exp (-(t * (δ ^ 2 / 2)))) * su2Haar B := by
        gcongr
        calc ENNReal.ofReal (1 / (Nat.ceil (4 / δ) + 1 : ℝ) ^ 4)
            ≤ ENNReal.ofReal (su2Haar B).toReal := ENNReal.ofReal_le_ofReal hball
          _ = su2Haar B := ENNReal.ofReal_toReal (measure_ne_top _ _)
    _ = ∫⁻ _ in B, ENNReal.ofReal (Real.exp (-(t * (δ ^ 2 / 2)))) ∂su2Haar :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ g in B, ENNReal.ofReal (Real.exp (-(t * (1 - g.a0)))) ∂su2Haar := by
        refine setLIntegral_mono (measurable_expw t) fun g hg => ?_
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have h1 : su2DistSq g 1 ≤ δ ^ 2 := hg
        rw [su2DistSq_one_eq, qd_one_sq] at h1
        simp only [chord] at h1
        have : 1 - g.a0 ≤ δ ^ 2 / 2 := by linarith
        nlinarith
    _ ≤ zetaH t := setLIntegral_le_lintegral _ _

/-! ## Part B. The Wilson action is symmetric-quadratic in each free link -/

variable {d s N : ℕ} [NeZero s] [NeZero N]

omit [NeZero s] in
/-- For `s ≥ 2` a unit vector of the fine torus is non-zero (fine side `s N ≥ 2`). -/
theorem unitVec_ne_zero (hs : 2 ≤ s) (μ : Fin d) : (unitVec μ : Site d s N) ≠ 0 := by
  intro h
  have h1 := congrFun h μ
  simp only [unitVec, Pi.single_eq_same, Pi.zero_apply] at h1
  haveI : Fact (1 < s * N) := ⟨by have := NeZero.pos N; nlinarith⟩
  exact one_ne_zero h1

omit [NeZero s] in
/-- **Per plaquette.**  Right-multiplying one link by `g` and by `g⁻¹`: the two plaquette
deviations average to at most the old one plus `(1 − Re g)` times the number of times the link
occurs in the plaquette (`0` or `1` for `μ ≠ ν`, `s ≥ 2`). -/
theorem pdev_update_sym (hs : 2 ≤ s) (W : Link d s N → SU2) (ℓ : Link d s N) (g : SU2)
    (x : Site d s N) {μ ν : Fin d} (hμν : μ ≠ ν) :
    (1 - (plaqT (Function.update W ℓ (W ℓ * g)) x μ ν).a0) +
        (1 - (plaqT (Function.update W ℓ (W ℓ * g⁻¹)) x μ ν).a0) ≤
      2 * (1 - (plaqT W x μ ν).a0) +
        2 * (1 - g.a0) * ∑ k : Fin 4, (if ℓ = linkPos x μ ν k then (1 : ℝ) else 0) := by
  have hg := a0_le_one g
  have hsum0 : 0 ≤ ∑ k : Fin 4, (if ℓ = linkPos x μ ν k then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hsum1 : ∀ k : Fin 4, ℓ = linkPos x μ ν k →
      1 ≤ ∑ k : Fin 4, (if ℓ = linkPos x μ ν k then (1 : ℝ) else 0) := by
    intro k hk
    have := Finset.single_le_sum (f := fun k' : Fin 4 => if ℓ = linkPos x μ ν k' then (1 : ℝ) else 0)
      (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ k)
    simpa [hk] using this
  have eμ := unitVec_ne_zero (d := d) (N := N) hs μ
  have eν := unitVec_ne_zero (d := d) (N := N) hs ν
  have d01 : ((x, μ) : Link d s N) ≠ (x + unitVec μ, ν) := fun h => hμν (congrArg Prod.snd h)
  have d02 : ((x, μ) : Link d s N) ≠ (x + unitVec ν, μ) := fun h =>
    eν (add_eq_left.mp (congrArg Prod.fst h).symm)
  have d03 : ((x, μ) : Link d s N) ≠ (x, ν) := fun h => hμν (congrArg Prod.snd h)
  have d12 : ((x + unitVec μ, ν) : Link d s N) ≠ (x + unitVec ν, μ) := fun h =>
    hμν (congrArg Prod.snd h).symm
  have d13 : ((x + unitVec μ, ν) : Link d s N) ≠ (x, ν) := fun h =>
    eμ (add_eq_left.mp (congrArg Prod.fst h))
  have d23 : ((x + unitVec ν, μ) : Link d s N) ≠ (x, ν) := fun h => hμν (congrArg Prod.snd h)
  obtain ⟨A, hA⟩ : ∃ A, A = W (x, μ) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = W (x + unitVec μ, ν) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = W (x + unitVec ν, μ) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = W (x, ν) := ⟨_, rfl⟩
  have hP : plaqT W x μ ν = A * B * C⁻¹ * D⁻¹ := by
    simp only [plaqT, ← SU2Haar.mul_def, ← SU2Haar.inv_def, ← hA, ← hB, ← hC, ← hD]
  by_cases h0 : ℓ = (x, μ)
  · subst h0
    have key : ∀ g' : SU2, plaqT (Function.update W (x, μ) (A * g')) x μ ν =
        A * g' * (B * C⁻¹ * D⁻¹) := by
      intro g'
      simp only [plaqT, ← SU2Haar.mul_def, ← SU2Haar.inv_def, Function.update_self,
        Function.update_of_ne d01.symm, Function.update_of_ne d02.symm,
        Function.update_of_ne d03.symm]
      simp only [← hB, ← hC, ← hD]
      group
    rw [← hA]
    rw [key, key, hP]
    have h := pdev_sym_le A (B * C⁻¹ * D⁻¹) g
    have h1 := hsum1 0 rfl
    have e : A * B * C⁻¹ * D⁻¹ = A * (B * C⁻¹ * D⁻¹) := by group
    rw [e]; nlinarith
  by_cases h1 : ℓ = (x + unitVec μ, ν)
  · subst h1
    have key : ∀ g' : SU2, plaqT (Function.update W (x + unitVec μ, ν) (B * g')) x μ ν =
        A * B * g' * (C⁻¹ * D⁻¹) := by
      intro g'
      simp only [plaqT, ← SU2Haar.mul_def, ← SU2Haar.inv_def, Function.update_self,
        Function.update_of_ne d01, Function.update_of_ne d12.symm,
        Function.update_of_ne d13.symm]
      simp only [← hA, ← hC, ← hD]
      group
    rw [← hB]
    rw [key, key, hP]
    have h := pdev_sym_le (A * B) (C⁻¹ * D⁻¹) g
    have h1 := hsum1 1 rfl
    have e : A * B * C⁻¹ * D⁻¹ = A * B * (C⁻¹ * D⁻¹) := by group
    rw [e]; nlinarith
  by_cases h2 : ℓ = (x + unitVec ν, μ)
  · subst h2
    have key : ∀ g' : SU2, plaqT (Function.update W (x + unitVec ν, μ) (C * g')) x μ ν =
        A * B * g'⁻¹ * (C⁻¹ * D⁻¹) := by
      intro g'
      simp only [plaqT, ← SU2Haar.mul_def, ← SU2Haar.inv_def, Function.update_self,
        Function.update_of_ne d02, Function.update_of_ne d12,
        Function.update_of_ne d23.symm]
      simp only [← hA, ← hB, ← hD]
      group
    rw [← hC]
    rw [key, key, hP, inv_inv]
    have h := pdev_sym_le (A * B) (C⁻¹ * D⁻¹) g
    have h1 := hsum1 2 rfl
    have e : A * B * C⁻¹ * D⁻¹ = A * B * (C⁻¹ * D⁻¹) := by group
    rw [e]; nlinarith
  by_cases h3 : ℓ = (x, ν)
  · subst h3
    have key : ∀ g' : SU2, plaqT (Function.update W (x, ν) (D * g')) x μ ν =
        A * B * C⁻¹ * g'⁻¹ * D⁻¹ := by
      intro g'
      simp only [plaqT, ← SU2Haar.mul_def, ← SU2Haar.inv_def, Function.update_self,
        Function.update_of_ne d03, Function.update_of_ne d13,
        Function.update_of_ne d23]
      simp only [← hA, ← hB, ← hC]
      group
    rw [← hD]
    rw [key, key, hP, inv_inv]
    have h := pdev_sym_le (A * B * C⁻¹) D⁻¹ g
    have h1 := hsum1 3 rfl
    nlinarith
  · have hc : ∀ g' : SU2, plaqT (Function.update W ℓ g') x μ ν = plaqT W x μ ν := by
      intro g'
      refine plaqT_congr _ _ x μ ν fun k => ?_
      fin_cases k
      · exact Function.update_of_ne (Ne.symm h0) _ _
      · exact Function.update_of_ne (Ne.symm h1) _ _
      · exact Function.update_of_ne (Ne.symm h2) _ _
      · exact Function.update_of_ne (Ne.symm h3) _ _
    rw [hc, hc]
    nlinarith [mul_nonneg (sub_nonneg.mpr hg) hsum0]

/-- **The Wilson action is symmetric-quadratic in each link**, with constant `4d`
(each link lies in at most `4d` of the ordered plaquette slots; the true count is `2(d−1)`). -/
theorem wilsonDev_update_sym (hs : 2 ≤ s) (W : Link d s N → SU2) (ℓ : Link d s N) (g : SU2) :
    wilsonDev (Function.update W ℓ (W ℓ * g)) + wilsonDev (Function.update W ℓ (W ℓ * g⁻¹)) ≤
      2 * wilsonDev W + 2 * (4 * d : ℝ) * (1 - g.a0) := by
  have hg := a0_le_one g
  set I : Site d s N → Fin d → Fin d → ℝ :=
    fun x μ ν => ∑ k : Fin 4, (if ℓ = linkPos x μ ν k then (1 : ℝ) else 0) with hI
  have hpt : ∀ x μ ν,
      (if μ < ν then 1 - SU2.halfTr (plaqT (Function.update W ℓ (W ℓ * g)) x μ ν) else 0) +
        (if μ < ν then 1 - SU2.halfTr (plaqT (Function.update W ℓ (W ℓ * g⁻¹)) x μ ν) else 0) ≤
      2 * (if μ < ν then 1 - SU2.halfTr (plaqT W x μ ν) else 0) + 2 * (1 - g.a0) * I x μ ν := by
    intro x μ ν
    have hI0 : 0 ≤ I x μ ν := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    split_ifs with h
    · simp only [SU2.halfTr]
      exact pdev_update_sym hs W ℓ g x (ne_of_lt h)
    · nlinarith [mul_nonneg (sub_nonneg.mpr hg) hI0]
  have hcount : ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d, I x μ ν ≤ 4 * d := by
    simp only [hI, Fin.sum_univ_four, Finset.sum_add_distrib]
    linarith [sum_linkPos_le ℓ 0, sum_linkPos_le ℓ 1, sum_linkPos_le ℓ 2, sum_linkPos_le ℓ 3]
  calc wilsonDev (Function.update W ℓ (W ℓ * g)) + wilsonDev (Function.update W ℓ (W ℓ * g⁻¹))
      = ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d,
          ((if μ < ν then 1 - SU2.halfTr (plaqT (Function.update W ℓ (W ℓ * g)) x μ ν) else 0) +
          (if μ < ν then 1 - SU2.halfTr (plaqT (Function.update W ℓ (W ℓ * g⁻¹)) x μ ν) else 0)) := by
        simp only [wilsonDev, ← Finset.sum_add_distrib]
    _ ≤ ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d,
          (2 * (if μ < ν then 1 - SU2.halfTr (plaqT W x μ ν) else 0) + 2 * (1 - g.a0) * I x μ ν) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ =>
          hpt x μ ν
    _ = 2 * wilsonDev W + 2 * (1 - g.a0) * ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d, I x μ ν := by
        simp only [wilsonDev, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 * wilsonDev W + 2 * (1 - g.a0) * (4 * d) := by
        gcongr
    _ = _ := by ring

/-- Updating one free link of the block updates that link of the merged configuration. -/
theorem mergeV_update (v : Block d N × Fin d → SU2) (q : Block d N) (a : BL d s N q → SU2)
    (e : EL d s N q → SU2) (i : BL d s N q) (h : SU2) :
    mergeV v q (Function.update a i h) e = Function.update (mergeV v q a e) i.1.1.1 h := by
  funext ℓ
  by_cases hℓ : ℓ = i.1.1.1
  · subst hℓ; rw [Function.update_self, mergeV_block, Function.update_self]
  · rw [Function.update_of_ne hℓ]
    by_cases hk : ℓ ∈ Bset d s N q
    · rw [mem_Bset_iff] at hk
      set c : BL d s N q := ⟨⟨⟨ℓ, hk.1.1⟩, hk.1.2⟩, hk.2⟩ with hc
      have hci : c ≠ i := fun h => hℓ (by rw [← h])
      rw [show ℓ = c.1.1.1 from rfl, mergeV_block, mergeV_block, Function.update_of_ne hci]
    · exact mergeV_off v q _ _ e ℓ hk

/-- The block action `a ↦ S(a ∪ e ∪ v)` is symmetric-quadratic with constant `4d`. -/
theorem symmQuad_mergeV (hs : 2 ≤ s) (v : Block d N × Fin d → SU2) (q : Block d N)
    (e : EL d s N q → SU2) :
    SymmQuad (4 * d : ℝ) fun a : BL d s N q → SU2 => wilsonDev (mergeV v q a e) := by
  intro a i g
  simp only [mergeV_update]
  have h := wilsonDev_update_sym hs (mergeV v q a e) i.1.1.1 g
  rw [mergeV_block] at h
  linarith

/-- Region analogue of `mergeV_block`. -/
theorem mergeR_block (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (a : RL d s N R → SU2) (e : XL d s N R → SU2) (c : RL d s N R) :
    mergeR v R a e c.1.1.1 = a c := by
  simp only [mergeR]
  rw [setAx_of_not v _ c.1.2, freeCfg_free _ ⟨c.1.1.2, c.1.2⟩]
  simp [eSplitR, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, c.2]

/-- Region analogue of `mergeV_off`. -/
theorem mergeR_off (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (a a' : RL d s N R → SU2) (e : XL d s N R → SU2) (ℓ : Link d s N)
    (h : ¬ (IsFree ℓ ∧ blk ℓ.1 ∈ R)) : mergeR v R a e ℓ = mergeR v R a' e ℓ := by
  by_cases hx : IsAx ℓ
  · obtain ⟨qμ, rfl⟩ := hx; simp only [mergeR, setAx_axLink]
  simp only [mergeR]
  rw [setAx_of_not _ _ hx, setAx_of_not _ _ hx]
  by_cases ht : IsTree ℓ
  · rw [freeCfg_tree _ ℓ ht, freeCfg_tree _ ℓ ht]
  have hf : IsFree ℓ := ⟨ht, hx⟩
  have hb : blk ℓ.1 ∉ R := fun hb => h ⟨hf, hb⟩
  rw [freeCfg_free _ hf, freeCfg_free _ hf]
  simp [eSplitR, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hb]

theorem mergeR_update (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (a : RL d s N R → SU2) (e : XL d s N R → SU2) (i : RL d s N R) (h : SU2) :
    mergeR v R (Function.update a i h) e = Function.update (mergeR v R a e) i.1.1.1 h := by
  funext ℓ
  by_cases hℓ : ℓ = i.1.1.1
  · subst hℓ; rw [Function.update_self, mergeR_block, Function.update_self]
  · rw [Function.update_of_ne hℓ]
    by_cases hk : IsFree ℓ ∧ blk ℓ.1 ∈ R
    · set c : RL d s N R := ⟨⟨⟨ℓ, hk.1.1⟩, hk.1.2⟩, hk.2⟩ with hc
      have hci : c ≠ i := fun h => hℓ (by rw [← h])
      rw [show ℓ = c.1.1.1 from rfl, mergeR_block, mergeR_block, Function.update_of_ne hci]
    · exact mergeR_off v R _ _ e ℓ hk

/-- The region action `a ↦ S(a ∪ e ∪ v)` is symmetric-quadratic with constant `4d`. -/
theorem symmQuad_mergeR (hs : 2 ≤ s) (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (e : XL d s N R → SU2) :
    SymmQuad (4 * d : ℝ) fun a : RL d s N R → SU2 => wilsonDev (mergeR v R a e) := by
  intro a i g
  simp only [mergeR_update]
  have h := wilsonDev_update_sym hs (mergeR v R a e) i.1.1.1 g
  rw [mergeR_block] at h
  linarith

/-! ## Part C. The sharp conditional tail (factor 1 on the certificate) and its integration -/

/-- Per-link entropy factor `e^{1/2} (⌈4√(4dβ)⌉ + 1)⁴`. -/
noncomputable def entLink (d : ℕ) (β : ℝ) : ℝ :=
  Real.exp (1 / 2) * ((Nat.ceil (4 * Real.sqrt (4 * d * β)) : ℝ) + 1) ^ 4

theorem one_le_entLink (d : ℕ) (β : ℝ) : 1 ≤ entLink d β := by
  unfold entLink
  have h1 : 1 ≤ Real.exp (1 / 2) := Real.one_le_exp (by norm_num)
  have h2 : (1 : ℝ) ≤ ((Nat.ceil (4 * Real.sqrt (4 * d * β)) : ℝ) + 1) ^ 4 :=
    one_le_pow₀ (by have := (Nat.cast_nonneg (α := ℝ) (Nat.ceil (4 * Real.sqrt (4 * d * β)))); linarith)
  nlinarith

/-- **`ζ(4dβ)⁻¹ ≤ entLink d β`** (Haar ball of chordal radius `δ = (4dβ)^{−1/2}`). -/
theorem zetaH_inv_le {β : ℝ} (hd : 1 ≤ d) (hβ : 0 < β) :
    (zetaH (β * (4 * d)))⁻¹ ≤ ENNReal.ofReal (entLink d β) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : 0 < 4 * (d : ℝ) * β := by positivity
  set r := Real.sqrt (4 * d * β) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hpos
  have hrr : r ^ 2 = 4 * d * β := Real.sq_sqrt hpos.le
  have hδ : 0 < 1 / r := by positivity
  have h := zetaH_ge (t := β * (4 * d)) (by positivity) hδ
  have e1 : β * (4 * d) * ((1 / r) ^ 2 / 2) = 1 / 2 := by
    field_simp; nlinarith [hrr]
  have e2 : 4 / (1 / r) = 4 * r := by field_simp
  rw [e1, e2] at h
  have hE : 0 < entLink d β := lt_of_lt_of_le one_pos (one_le_entLink d β)
  have e3 : Real.exp (-(1 / 2)) / ((Nat.ceil (4 * r) : ℝ) + 1) ^ 4 = (entLink d β)⁻¹ := by
    unfold entLink
    rw [← hr, Real.exp_neg]; field_simp
  rw [e3] at h
  calc (zetaH (β * (4 * d)))⁻¹ ≤ (ENNReal.ofReal (entLink d β)⁻¹)⁻¹ := ENNReal.inv_le_inv.mpr h
    _ = ENNReal.ofReal (entLink d β) := by
        rw [ENNReal.ofReal_inv_of_pos hE, inv_inv]

/-- The explicit, N-uniform sharp tail for a set of `n` free links:
`e^{−βt} · entLink(d, β)^n`. -/
noncomputable def tailBound (d : ℕ) (β t : ℝ) (n : ℕ) : ℝ := Real.exp (-(β * t)) * entLink d β ^ n

/-- The one-block sharp tail: `n = d s^d ≥ |q|`. -/
noncomputable def sharpBound (d s : ℕ) (β t : ℝ) : ℝ := tailBound d β t (d * s ^ d)

theorem tail_ent_le {β t : ℝ} (hd : 1 ≤ d) (hβ : 0 < β) {n m : ℕ} (hnm : n ≤ m) :
    ENNReal.ofReal (Real.exp (-(β * t))) * (zetaH (β * (4 * d)) ^ n)⁻¹ ≤
      ENNReal.ofReal (tailBound d β t m) := by
  have hE1 := one_le_entLink d β
  rw [ENNReal.inv_pow, tailBound, ENNReal.ofReal_mul (Real.exp_pos _).le]
  gcongr
  calc (zetaH (β * (4 * d)))⁻¹ ^ n ≤ ENNReal.ofReal (entLink d β) ^ n := by
        gcongr; exact zetaH_inv_le hd hβ
    _ = ENNReal.ofReal (entLink d β ^ n) := (ENNReal.ofReal_pow (by linarith) n).symm
    _ ≤ ENNReal.ofReal (entLink d β ^ m) := ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hE1 hnm)

/-- **THE SHARP ONE-BLOCK CONDITIONAL TAIL, any `v`, any exterior `e`, any certificate `a0`.**
`γ^v_q(e){T_q > T_q(a0 ∪ e ∪ v) + t} ≤ e^{−βt} · entLink(d,β)^{d s^d}`.  The certificate enters
with factor `1` (Stage 14's `specKV_tail_le` has `2 T_q(a0)` and a `64 d² s^d` shift). -/
theorem specKV_tail_sharp (hs : 2 ≤ s) (hd : 1 ≤ d) {β t : ℝ} (hβ : 0 < β)
    (v : Block d N × Fin d → SU2) (q : Block d N) (e : EL d s N q → SU2) (a0 : BL d s N q → SU2) :
    specKV β v q e {a | Tloc q (mergeV v q a0 e) + t < Tloc q (mergeV v q a e)} ≤
      ENNReal.ofReal (sharpBound d s β t) := by
  set Φ : (BL d s N q → SU2) → ℝ := fun a => wilsonDev (mergeV v q a e) with hΦdef
  have hΦ : Measurable Φ := continuous_wilsonDev.measurable.comp (measurable_mergeV_left v q e)
  have hset : {a | Tloc q (mergeV v q a0 e) + t < Tloc q (mergeV v q a e)} =
      {a | Φ a0 + t < Φ a} := by
    ext a
    simp only [Set.mem_setOf_eq, hΦdef]
    rw [wilsonDev_split q (mergeV v q a e), wilsonDev_split q (mergeV v q a0 e),
      Ffar_mergeV v q a a0 e]
    constructor <;> intro h <;> linarith
  have hK : specKV β v q e = ((∫⁻ y, ENNReal.ofReal (Real.exp (-(β * Φ y))) ∂prodHaar (BL d s N q))⁻¹ •
      (prodHaar (BL d s N q)).withDensity fun y => ENNReal.ofReal (Real.exp (-(β * Φ y)))) := rfl
  rw [hset, hK]
  exact (gibbs_tail_le hβ.le hΦ (symmQuad_mergeV hs v q e) a0).trans
    (tail_ent_le hd hβ (card_BL_le_nat q))

/-- The region has at most `|R| · d s^d` free links (N-uniform). -/
theorem card_RL_le (R : Finset (Block d N)) :
    Fintype.card (RL d s N R) ≤ R.card * (d * s ^ d) := by
  classical
  have h1 : Fintype.card (RL d s N R) =
      (Finset.univ.filter fun c : FL d s N => blk c.1.1.1 ∈ R).card := by
    convert Fintype.card_subtype (fun c : FL d s N => blk c.1.1.1 ∈ R)
  rw [h1, Finset.card_eq_sum_card_fiberwise (f := fun c : FL d s N => blk c.1.1.1) (t := R)
    (fun c hc => by simpa using hc)]
  calc ∑ q ∈ R, ((Finset.univ.filter fun c : FL d s N => blk c.1.1.1 ∈ R).filter
          fun c => blk c.1.1.1 = q).card
      ≤ ∑ _q ∈ R, d * s ^ d := by
        refine Finset.sum_le_sum fun q _ => ?_
        calc ((Finset.univ.filter fun c : FL d s N => blk c.1.1.1 ∈ R).filter
              fun c => blk c.1.1.1 = q).card
            ≤ (Finset.univ.filter fun c : FL d s N => blk c.1.1.1 = q).card := by
              refine Finset.card_le_card fun c hc => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
              exact hc.2
          _ = Fintype.card (BL d s N q) := by
              convert (Fintype.card_subtype (fun c : FL d s N => blk c.1.1.1 = q)).symm
          _ ≤ d * s ^ d := card_BL_le_nat q
    _ = R.card * (d * s ^ d) := by rw [Finset.sum_const, smul_eq_mul]

/-- **THE SHARP REGION CONDITIONAL TAIL, any `v`, any region `R`, any exterior, any certificate.**
`γ^v_R(e){S(a ∪ e ∪ v) > S(a0 ∪ e ∪ v) + t} ≤ e^{−βt} · entLink(d,β)^{|R| d s^d}`. -/
theorem specKR_tail_sharp (hs : 2 ≤ s) (hd : 1 ≤ d) {β t : ℝ} (hβ : 0 < β)
    (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) (e : XL d s N R → SU2)
    (a0 : RL d s N R → SU2) :
    specKR β v R e {a | wilsonDev (mergeR v R a0 e) + t < wilsonDev (mergeR v R a e)} ≤
      ENNReal.ofReal (tailBound d β t (R.card * (d * s ^ d))) := by
  set Φ : (RL d s N R → SU2) → ℝ := fun a => wilsonDev (mergeR v R a e) with hΦdef
  have hΦ : Measurable Φ := continuous_wilsonDev.measurable.comp (measurable_mergeR_left v R e)
  have hK : specKR β v R e = ((∫⁻ y, ENNReal.ofReal (Real.exp (-(β * Φ y))) ∂prodHaar (RL d s N R))⁻¹ •
      (prodHaar (RL d s N R)).withDensity fun y => ENNReal.ofReal (Real.exp (-(β * Φ y)))) := rfl
  rw [hK]
  exact (gibbs_tail_le hβ.le hΦ (symmQuad_mergeR hs v R e) a0).trans
    (tail_ent_le hd hβ (card_RL_le R))

/-- **(Integrated) SHARP LOCAL BOUND ON AN EXTERIOR-MEASURABLE CERTIFIED EVENT.**  If every
exterior in `G` carries a filling with `T_q ≤ θ₀`, then
`P_v(T_q > θ₀ + t, ext ∈ G) ≤ sharpBound(β, t) · P_v(ext ∈ G)`, any `v`, any `N`. -/
theorem condLaw5_bigT_good_sharp (hs : 2 ≤ s) (hd : 1 ≤ d) {β θ₀ t : ℝ} (hβ : 0 < β)
    (v : Block d N × Fin d → SU2) (q : Block d N) {G : Set (EL d s N q → SU2)}
    (hG : MeasurableSet G)
    (hcert : ∀ e ∈ G, ∃ a0 : BL d s N q → SU2, Tloc q (mergeV v q a0 e) ≤ θ₀) :
    condLaw5 β v (BigT (s := s) q (θ₀ + t) ∩ extOf q ⁻¹' G) ≤
      ENNReal.ofReal (sharpBound d s β t) * condLaw5 β v (extOf q ⁻¹' G) := by
  set E := BigT (s := s) q (θ₀ + t) ∩ extOf q ⁻¹' G
  have hGm : MeasurableSet (extOf (s := s) q ⁻¹' G) := measurable_extOf q hG
  have hEm : MeasurableSet E := (measurableSet_bigT q _).inter hGm
  have hF : Measurable (E.indicator (1 : (Link d s N → SU2) → ℝ≥0∞)) := measurable_one.indicator hEm
  rw [← lintegral_indicator_one hEm, condLaw5_DLR_v β v q _ hF,
    ← lintegral_indicator_const hGm]
  refine lintegral_mono fun W => ?_
  by_cases hW : extOf q W ∈ G
  · rw [Set.indicator_of_mem (show W ∈ extOf q ⁻¹' G from hW)]
    obtain ⟨a0, ha0⟩ := hcert _ hW
    set S := {a : BL d s N q → SU2 |
      Tloc q (mergeV v q a0 (extOf q W)) + t < Tloc q (mergeV v q a (extOf q W))} with hSdef
    have hSm : MeasurableSet S :=
      measurableSet_lt measurable_const
        ((continuous_Tloc q).measurable.comp (measurable_mergeV_left v q _))
    have hpt : ∀ a, E.indicator (1 : (Link d s N → SU2) → ℝ≥0∞) (mergeV v q a (extOf q W)) ≤
        S.indicator 1 a := by
      intro a
      by_cases ha : θ₀ + t < Tloc q (mergeV v q a (extOf q W))
      · have : a ∈ S := by
          show Tloc q (mergeV v q a0 (extOf q W)) + t < Tloc q (mergeV v q a (extOf q W))
          linarith
        rw [Set.indicator_of_mem this]
        exact Set.indicator_le_self' (fun _ _ => zero_le) _
      · have : mergeV v q a (extOf q W) ∉ E := fun h => ha h.1
        rw [Set.indicator_of_notMem this]; exact zero_le
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_indicator_one hSm]
    exact specKV_tail_sharp hs hd hβ v q _ a0
  · rw [Set.indicator_of_notMem (show W ∉ extOf q ⁻¹' G from hW)]
    have : ∀ a, mergeV v q a (extOf q W) ∉ E := fun a h => hW (by
      have := h.2; simpa [Set.mem_preimage, extOf_mergeV] using this)
    simp only [Set.indicator_of_notMem (this _), lintegral_zero, le_refl]

/-- The sharp one-step bound with the exterior remainder kept separate. -/
theorem condLaw5_bigT_le_sharp (hs : 2 ≤ s) (hd : 1 ≤ d) {β θ₀ t : ℝ} (hβ : 0 < β)
    (v : Block d N × Fin d → SU2) (q : Block d N) {G : Set (EL d s N q → SU2)}
    (hG : MeasurableSet G)
    (hcert : ∀ e ∈ G, ∃ a0 : BL d s N q → SU2, Tloc q (mergeV v q a0 e) ≤ θ₀) :
    condLaw5 β v (BigT (s := s) q (θ₀ + t)) ≤
      ENNReal.ofReal (sharpBound d s β t) + condLaw5 β v (extOf q ⁻¹' Gᶜ) := by
  set B := extOf (s := s) q ⁻¹' G
  have hsplit : BigT (s := s) q (θ₀ + t) ⊆ (BigT (s := s) q (θ₀ + t) ∩ B) ∪ extOf q ⁻¹' Gᶜ := by
    intro W hW
    by_cases hB : W ∈ B
    · exact Or.inl ⟨hW, hB⟩
    · exact Or.inr hB
  refine (measure_mono hsplit).trans ((measure_union_le _ _).trans ?_)
  gcongr
  refine (condLaw5_bigT_good_sharp hs hd hβ v q hG hcert).trans ?_
  calc ENNReal.ofReal (sharpBound d s β t) * condLaw5 β v B
      ≤ ENNReal.ofReal (sharpBound d s β t) * 1 := by gcongr; exact prob_le_one
    _ = _ := mul_one _

/-- **THE SHARP ONE-STEP RECURSION** (Stage 15's composition with the sharp tail):
`P_v(T_q > θ₀(κ,θ₁) + t) ≤ e^{−βt}·entLink^{d s^d} + Σ_{b ∈ shellBlocks q} P_v(T_b > θ₁)`. -/
theorem condLaw5_bigT_le_shell_sharp (hs : 2 ≤ s) (hd : 1 ≤ d) {β t θ₁ κ : ℝ} (hβ : 0 < β)
    (hκ : 0 ≤ κ) (v : Block d N × Fin d → SU2) (q : Block d N)
    (hv : MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v) :
    condLaw5 β v (BigT (s := s) q (thetaExt d s κ θ₁ + t)) ≤
      ENNReal.ofReal (sharpBound d s β t) +
        ∑ b ∈ shellBlocks q, condLaw5 β v (BigT (s := s) b θ₁) :=
  (condLaw5_bigT_le_sharp hs hd hβ v q (measurableSet_extShell v q θ₁)
    (fun _ he => ⟨fun _ => 1, exists_fill_of_extShell hκ hv he⟩)).trans
    (add_le_add_right (condLaw5_extShell_compl_le β v q θ₁) _)

/-- Worst-block form of the sharp recursion. -/
theorem iSup_bigT_le_shell_sharp (hs : 2 ≤ s) (hd : 1 ≤ d) {β t θ₁ κ : ℝ} (hβ : 0 < β)
    (hκ : 0 ≤ κ) (v : Block d N × Fin d → SU2) (hv : ∀ qμ, qd (v qμ) SU2.one ≤ κ) :
    (⨆ q : Block d N, condLaw5 β v (BigT (s := s) q (thetaExt d s κ θ₁ + t))) ≤
      ENNReal.ofReal (sharpBound d s β t) +
        ((3 ^ d - 1 : ℕ) : ℝ≥0∞) * ⨆ b : Block d N, condLaw5 β v (BigT (s := s) b θ₁) := by
  refine iSup_le fun q => (condLaw5_bigT_le_shell_sharp hs hd hβ hκ v q
    (collarCoarseSmall_of_forall hv q)).trans ?_
  gcongr
  calc ∑ b ∈ shellBlocks q, condLaw5 β v (BigT (s := s) b θ₁)
      ≤ ∑ _b ∈ shellBlocks q, ⨆ b' : Block d N, condLaw5 β v (BigT (s := s) b' θ₁) :=
        Finset.sum_le_sum fun b _ => le_iSup (fun b' => condLaw5 β v (BigT (s := s) b' θ₁)) b
    _ = ((shellBlocks q).card : ℝ≥0∞) * ⨆ b' : Block d N, condLaw5 β v (BigT (s := s) b' θ₁) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr; exact_mod_cast card_shellBlocks_le q

/-! ## Part D. The two-threshold region bound (contour step on a set of blocks) -/

/-- A plaquette touches the region `R` (it has a free link based in some block of `R`). -/
def TchR (R : Finset (Block d N)) (x : Site d s N) (μ ν : Fin d) : Prop := ∃ q ∈ R, Tch q x μ ν

noncomputable instance (R : Finset (Block d N)) (x : Site d s N) (μ ν : Fin d) :
    Decidable (TchR R x μ ν) := Classical.propDecidable _

/-- Wilson action of the plaquettes touching the region `R`. -/
noncomputable def TR (R : Finset (Block d N)) (W : Link d s N → SU2) : ℝ :=
  ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d,
    if TchR R x μ ν then (if μ < ν then 1 - SU2.halfTr (plaqT W x μ ν) else 0) else 0

/-- Wilson action of the plaquettes not touching `R`. -/
noncomputable def FR (R : Finset (Block d N)) (W : Link d s N → SU2) : ℝ :=
  ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d,
    if TchR R x μ ν then 0 else (if μ < ν then 1 - SU2.halfTr (plaqT W x μ ν) else 0)

theorem wilsonDev_splitR (R : Finset (Block d N)) (W : Link d s N → SU2) :
    wilsonDev W = TR R W + FR R W := by
  simp only [wilsonDev, TR, FR, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ =>
    Finset.sum_congr rfl fun ν _ => ?_
  split_ifs <;> simp

/-- A free link based in `R` makes every plaquette containing it touch `R`. -/
theorem links_off_of_not_tchR {R : Finset (Block d N)} {x : Site d s N} {μ ν : Fin d}
    (h : ¬ TchR R x μ ν) (k : Fin 4) : ¬ (IsFree (linkPos x μ ν k) ∧ blk (linkPos x μ ν k).1 ∈ R) :=
  fun hk => h ⟨_, hk.2, k, (mem_Bset_iff _ _).mpr ⟨hk.1, rfl⟩⟩

/-- The axial quadratic action restricted to the plaquettes that touch the updated region. -/
noncomputable def regionalChartQuadratic (R : Finset (Block d N))
    (A : AdjForm d s N → ℝ) : ℝ :=
  ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d,
    if TchR R x μ ν then
      (s : ℝ) ^ 2 / 2 * ∑ α : Fin 3, ((curlMat (d := d) (s := s) (N := N)) *ᵥ A) ((x, μ, ν), α) ^ 2
    else 0

/-- A volume-independent cubic error for the actual Wilson regional action
whenever the plaquettes touching the region are in the specified chart. -/
theorem abs_beta_TR_sub_regionalChartQuadratic_le
    {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β)
    (R : Finset (Block d N)) (W : Link d s N → SU2) (A : AdjForm d s N → ℝ)
    (hA : ∀ q, |A q| ≤ p)
    (hChart : ∀ x μ ν, TchR R x μ ν → ∀ i, W (linkPos x μ ν i) = fineCfg β A (linkPos x μ ν i)) :
    |β * TR R W - regionalChartQuadratic R A| ≤
      (42 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β)) * (4 * d * (Fintype.card (RL d s N R))) := by
  classical
  let E : Finset (Link d s N) := Finset.univ.filter fun l => IsFree l ∧ blk l.1 ∈ R
  let C := 42 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β)
  let g (x : Site d s N) (μ ν : Fin d) := if TchR R x μ ν then C else 0
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCard : E.card = Fintype.card (RL d s N R) := by
    rw [← Fintype.card_coe E]
    apply Fintype.card_congr
    exact
      { toFun := fun l =>
          let h := (Finset.mem_filter.mp l.2).2
          ⟨⟨⟨l.1, h.1.1⟩, h.1.2⟩, h.2⟩
        invFun := fun l => ⟨l.1.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨l.1.1.2, l.1.2⟩, l.2⟩⟩⟩
        left_inv := fun l => Subtype.ext rfl
        right_inv := fun l => Subtype.ext (Subtype.ext (Subtype.ext rfl)) }
  have hZero (x : Site d s N) (μ ν : Fin d) (h : ∀ i, linkPos x μ ν i ∉ E) : g x μ ν = 0 := by
    unfold g
    split
    · rename_i ht
      obtain ⟨q, hq, i, hi⟩ := ht
      obtain ⟨hf, hb⟩ := (mem_Bset_iff q (linkPos x μ ν i)).mp hi
      exact (h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, hb ▸ hq⟩)).elim
    · rfl
  calc
    _ ≤ ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d, g x μ ν := by
      simp only [TR, regionalChartQuadratic, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
      by_cases ht : TchR R x μ ν
      · simp only [g, if_pos ht, plaqT_congr W (fineCfg β A) x μ ν (hChart x μ ν ht)]
        simpa only [Finset.mul_sum] using plaq_term_le hβ hp hpβ A hA x μ ν
      · simp [g, ht]
    _ ≤ C * (4 * d * E.card) :=
      sum_touch_le E g hC (fun x μ ν => by unfold g; split; exact le_rfl; exact hC) hZero
    _ = _ := by rw [hCard]

/-- When two axial charts have the same frozen coordinates, the regional
quadratic difference is exactly the full axial precision difference. -/
theorem regionalChartQuadratic_sub_eq_axialK_sub
    (R : Finset (Block d N)) (y z : FreeIdx d s N → ℝ)
    (hExt : ∀ i : FreeIdx d s N, blk i.1.1.1 ∉ R → y i = z i) :
    regionalChartQuadratic R (ext0 y) - regionalChartQuadratic R (ext0 z) =
      (y ⬝ᵥ (axialK *ᵥ y)) / 2 - (z ⬝ᵥ (axialK *ᵥ z)) / 2 := by
  have hOff (x : Site d s N) (μ ν : Fin d) (h : ¬ TchR R x μ ν) (k : Fin 4) (α : Fin 3) :
      ext0 y (linkPos x μ ν k, α) = ext0 z (linkPos x μ ν k, α) := by
    unfold ext0
    split
    · rename_i hf
      exact hExt _ (fun hb => links_off_of_not_tchR h k ⟨hf, hb⟩)
    · rfl
  have hCurl (x : Site d s N) (μ ν : Fin d) (h : ¬ TchR R x μ ν) (α : Fin 3) :
      (curlMat *ᵥ ext0 y) ((x, μ, ν), α) = (curlMat *ᵥ ext0 z) ((x, μ, ν), α) := by
    have e0 := hOff x μ ν h 0 α
    have e1 := hOff x μ ν h 1 α
    have e2 := hOff x μ ν h 2 α
    have e3 := hOff x μ ν h 3 α
    simp only [linkPos_zero, linkPos_one, linkPos_two, linkPos_three] at e0 e1 e2 e3
    rw [curlMat_mulVec, curlMat_mulVec, e0, e1, e2, e3]
  have hQuadratic (u : FreeIdx d s N → ℝ) :
      (u ⬝ᵥ (axialK *ᵥ u)) / 2 = ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d,
        (s : ℝ) ^ 2 / 2 * ∑ α : Fin 3, (curlMat *ᵥ ext0 u) ((x, μ, ν), α) ^ 2 := by
    rw [axialK_quad]
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
    simp only [Finset.sum_div, div_mul_eq_mul_div]
  rw [hQuadratic, hQuadratic]
  unfold regionalChartQuadratic
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  by_cases h : TchR R x μ ν
  · simp [h]
  · simp [h, hCurl x μ ν h]

/-- For two exact Wilson fillings with the same exterior chart, the
change of normalized action is within the sum of their regional Taylor
errors of the axial Gaussian energy change. -/
theorem abs_beta_TR_diff_sub_axialK_diff_le
    {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β)
    (R : Finset (Block d N)) (W W' : Link d s N → SU2) (y z : FreeIdx d s N → ℝ)
    (hy : ∀ q, |ext0 y q| ≤ p) (hz : ∀ q, |ext0 z q| ≤ p)
    (hExt : ∀ i : FreeIdx d s N, blk i.1.1.1 ∉ R → y i = z i)
    (hW : ∀ x μ ν, TchR R x μ ν → ∀ i, W (linkPos x μ ν i) = fineCfg β (ext0 y) (linkPos x μ ν i))
    (hW' : ∀ x μ ν, TchR R x μ ν → ∀ i, W' (linkPos x μ ν i) = fineCfg β (ext0 z) (linkPos x μ ν i)) :
    |β * (TR R W - TR R W') - ((y ⬝ᵥ (axialK *ᵥ y)) / 2 - (z ⬝ᵥ (axialK *ᵥ z)) / 2)| ≤
      84 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) * (4 * d * (Fintype.card (RL d s N R))) := by
  rw [← regionalChartQuadratic_sub_eq_axialK_sub R y z hExt]
  have hEq : β * (TR R W - TR R W') -
      (regionalChartQuadratic R (ext0 y) - regionalChartQuadratic R (ext0 z)) =
      (β * TR R W - regionalChartQuadratic R (ext0 y)) -
      (β * TR R W' - regionalChartQuadratic R (ext0 z)) := by ring
  rw [hEq]
  refine (abs_sub _ _).trans ?_
  have h₁ := abs_beta_TR_sub_regionalChartQuadratic_le hβ hp hpβ R W (ext0 y) hy hW
  have h₂ := abs_beta_TR_sub_regionalChartQuadratic_le hβ hp hpβ R W' (ext0 z) hz hW'
  linarith only [h₁, h₂]

omit [NeZero s] in
private theorem injective_linkPos_of_ne (hs : 2 ≤ s) (x : Site d s N)
    {μ ν : Fin d} (hμν : μ ≠ ν) : Function.Injective (linkPos x μ ν) := by
  intro i j hij
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
  all_goals try rfl
  all_goals
    exfalso
    simp only [linkPos_zero, linkPos_one, linkPos_two, linkPos_three, Prod.mk.injEq] at hij
    first
    | exact hμν hij.2
    | exact hμν hij.2.symm
    | exact unitVec_ne_zero hs ν (add_left_cancel (hij.1.trans (add_zero x).symm))
    | exact unitVec_ne_zero hs ν (add_left_cancel (hij.1.symm.trans (add_zero x).symm))
    | exact unitVec_ne_zero hs μ (add_left_cancel (hij.1.trans (add_zero x).symm))
    | exact unitVec_ne_zero hs μ (add_left_cancel (hij.1.symm.trans (add_zero x).symm))

/-- The Wilson link field obtained by applying the gnomonic chart without a scale factor. -/
noncomputable def unscaledChartField (A : AdjForm d s N → ℝ) : Link d s N → SU2 :=
  fun l => chartQ (fun i => A (l, i))

/-- Signed chart coordinates of the four geometrically ordered slots of a torus plaquette. -/
def signedPlaquetteChartSlots (A : AdjForm d s N → ℝ) (x : Site d s N) (μ ν : Fin d) :
    Fin 4 → Fin 3 → ℝ :=
  fun k i => if k < 2 then A (linkPos x μ ν k, i) else -A (linkPos x μ ν k, i)

omit [NeZero s] [NeZero N] in
private theorem plaqChartSignedHalfTr_slots_eq (A : AdjForm d s N → ℝ)
    (x : Site d s N) (μ ν : Fin d) :
    plaqChartSignedHalfTr (signedPlaquetteChartSlots A x μ ν) =
      SU2.halfTr (plaqT (unscaledChartField A) x μ ν) := by
  have hNeg (v : Fin 3 → ℝ) : chartQ (-v) = SU2.inv (chartQ v) := by
    ext <;> simp [chartQ, SU2.inv, Pi.neg_apply, neg_div]
  unfold plaqChartSignedHalfTr plaqT unscaledChartField
  have h0 : signedPlaquetteChartSlots A x μ ν 0 = fun i => A ((x, μ), i) := rfl
  have h1 : signedPlaquetteChartSlots A x μ ν 1 = fun i => A ((x + unitVec μ, ν), i) := rfl
  have h2 : signedPlaquetteChartSlots A x μ ν 2 = -(fun i => A ((x + unitVec ν, μ), i)) := rfl
  have h3 : signedPlaquetteChartSlots A x μ ν 3 = -(fun i => A ((x, ν), i)) := rfl
  rw [h0, h1, h2, h3, hNeg, hNeg]

/-- Sign of a plaquette slot in the native loop orientation. -/
def plaquetteSlotSign (k : Fin 4) : ℝ := if k < 2 then 1 else -1

omit [NeZero s] in
private theorem signedPlaquetteChartSlots_update (hs : 2 ≤ s) (A : AdjForm d s N → ℝ)
    (x : Site d s N) (μ ν : Fin d) (hμν : μ ≠ ν) (k : Fin 4) (i : Fin 3) (t : ℝ) :
    signedPlaquetteChartSlots (Function.update A (linkPos x μ ν k, i) t) x μ ν =
      Function.update (signedPlaquetteChartSlots A x μ ν) k
        (Function.update (signedPlaquetteChartSlots A x μ ν k) i (plaquetteSlotSign k * t)) := by
  funext j r
  by_cases hj : j = k
  · subst j
    rw [Function.update_self]
    by_cases hr : r = i
    · subst r
      simp only [signedPlaquetteChartSlots, plaquetteSlotSign, Function.update_self]
      split <;> simp
    · rw [Function.update_of_ne hr]
      have hp : (linkPos x μ ν k, r) ≠ (linkPos x μ ν k, i) := fun h => hr (congrArg Prod.snd h)
      simp only [signedPlaquetteChartSlots, Function.update_of_ne hp]
  · rw [Function.update_of_ne hj]
    have hp : (linkPos x μ ν j, r) ≠ (linkPos x μ ν k, i) :=
      fun h => by
        have hlink : linkPos x μ ν j = linkPos x μ ν k :=
          (Prod.mk.inj h).1
        exact hj (injective_linkPos_of_ne hs x hμν hlink)
    simp only [signedPlaquetteChartSlots, Function.update_of_ne hp]

omit [NeZero s] in
/-- A native link-coordinate Wilson score directly compared with the signed
axial curl of its plaquette. Distinct plaquette slots follow from the fine torus width. -/
theorem abs_deriv_unscaledChart_plaquette_add_signed_curl_le (hs : 2 ≤ s)
    (A : AdjForm d s N → ℝ) (x : Site d s N) {μ ν : Fin d} (hμν : μ ≠ ν)
    (k : Fin 4) (i : Fin 3) {η : ℝ} (hη : η ≤ 1 / 12)
    (hA : ∀ j r, |A (linkPos x μ ν j, r)| ≤ η) :
    |deriv (fun t => SU2.halfTr (plaqT (unscaledChartField
      (Function.update A (linkPos x μ ν k, i) t)) x μ ν)) (A (linkPos x μ ν k, i)) +
      plaquetteSlotSign k * ∑ j : Fin 4, signedPlaquetteChartSlots A x μ ν j i| ≤ 12 * η ^ 2 := by
  let w := signedPlaquetteChartSlots A x μ ν
  let a := A (linkPos x μ ν k, i)
  let σ := plaquetteSlotSign k
  let F (z : ℝ) := plaqChartSignedHalfTr (Function.update w k (Function.update (w k) i z))
  have hW (j : Fin 4) (r : Fin 3) : |w j r| ≤ η := by
    dsimp only [w, signedPlaquetteChartSlots]
    split <;> simpa only [abs_neg] using hA j r
  have hσa : σ * a = w k i := by
    dsimp only [σ, a, w, plaquetteSlotSign, signedPlaquetteChartSlots]
    split <;> simp
  have hF : HasDerivAt F (deriv F (w k i)) (σ * a) := by
    rw [hσa]
    exact (differentiableAt_plaqChartSignedHalfTr_update_slot w k i).hasDerivAt
  have h := hF.comp a (hasDerivAt_const_mul σ)
  have hFun : (fun t => SU2.halfTr (plaqT (unscaledChartField
      (Function.update A (linkPos x μ ν k, i) t)) x μ ν)) = fun t => F (σ * t) := by
    funext t
    rw [← plaqChartSignedHalfTr_slots_eq, signedPlaquetteChartSlots_update hs A x μ ν hμν k i]
  rw [hFun]
  change |deriv (fun t => F (σ * t)) a + σ * ∑ j : Fin 4, w j i| ≤ _
  rw [show deriv (fun t => F (σ * t)) a = deriv F (w k i) * σ from h.deriv]
  rw [mul_comm (deriv F (w k i)) σ, ← mul_add, abs_mul]
  have hsAbs : |σ| = 1 := by dsimp only [σ, plaquetteSlotSign]; split <;> simp
  rw [hsAbs, one_mul]
  exact abs_deriv_plaqChartSignedHalfTr_add_axial_le w hη hW k i

omit [NeZero s] [NeZero N] in
private theorem unscaledChart_plaquette_update_of_not_mem
    (A : AdjForm d s N → ℝ) (l : Link d s N) (i : Fin 3) (x : Site d s N) (μ ν : Fin d)
    (h : ∀ k, linkPos x μ ν k ≠ l) :
    (fun t => SU2.halfTr (plaqT (unscaledChartField (Function.update A (l, i) t)) x μ ν)) =
      fun _ => SU2.halfTr (plaqT (unscaledChartField A) x μ ν) := by
  funext t
  congr 1
  refine plaqT_congr _ _ x μ ν fun k => ?_
  unfold unscaledChartField
  congr 1
  funext r
  exact Function.update_of_ne (fun hEq => h k (Prod.mk.inj hEq).1) _ _

omit [NeZero s] in
private theorem differentiableAt_unscaledChart_plaquette_update
    (hs : 2 ≤ s) (A : AdjForm d s N → ℝ) (l : Link d s N) (i : Fin 3)
    (x : Site d s N) {μ ν : Fin d} (hμν : μ ≠ ν) :
    DifferentiableAt ℝ
      (fun t => SU2.halfTr (plaqT (unscaledChartField (Function.update A (l, i) t)) x μ ν))
      (A (l, i)) := by
  by_cases h : ∃ k, linkPos x μ ν k = l
  · obtain ⟨k, rfl⟩ := h
    let w := signedPlaquetteChartSlots A x μ ν
    let σ := plaquetteSlotSign k
    let F (z : ℝ) := plaqChartSignedHalfTr (Function.update w k (Function.update (w k) i z))
    have hσ : σ * A (linkPos x μ ν k, i) = w k i := by
      dsimp only [σ, w, plaquetteSlotSign, signedPlaquetteChartSlots]
      split <;> simp
    have hF : DifferentiableAt ℝ F (σ * A (linkPos x μ ν k, i)) := by
      rw [hσ]
      exact differentiableAt_plaqChartSignedHalfTr_update_slot w k i
    have hfun : (fun t => SU2.halfTr (plaqT (unscaledChartField
      (Function.update A (linkPos x μ ν k, i) t)) x μ ν)) = fun t => F (σ * t) := by
      funext t
      rw [← plaqChartSignedHalfTr_slots_eq, signedPlaquetteChartSlots_update hs A x μ ν hμν k i]
    rw [hfun]
    exact hF.comp _ (hasDerivAt_const_mul σ).differentiableAt
  · rw [unscaledChart_plaquette_update_of_not_mem A l i x μ ν (fun k he => h ⟨k, he⟩)]
    exact differentiableAt_const _

private noncomputable def plaquetteAxialLinkScore (A : AdjForm d s N → ℝ)
    (x : Site d s N) (μ ν : Fin d) (l : Link d s N) (i : Fin 3) : ℝ := by
  classical
  exact ∑ k : Fin 4, if linkPos x μ ν k = l then
    plaquetteSlotSign k * ∑ j : Fin 4, signedPlaquetteChartSlots A x μ ν j i else 0

/-- The signed axial link score summed over the actual oriented plaquettes touching the region. -/
noncomputable def regionalAxialLinkScore (R : Finset (Block d N)) (A : AdjForm d s N → ℝ)
    (l : Link d s N) (i : Fin 3) : ℝ :=
  ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d,
    if TchR R x μ ν then if μ < ν then plaquetteAxialLinkScore A x μ ν l i else 0 else 0

/-- The exact regional Wilson action derivative in a native link coordinate
differs from the axial score by at most the one-link plaquette count
times the local quadratic score error. Only incident slots require the chart cap. -/
theorem abs_deriv_TR_unscaledChartField_sub_axialLinkScore_le (hs : 2 ≤ s)
    (R : Finset (Block d N)) (A : AdjForm d s N → ℝ) (l : Link d s N) (i : Fin 3)
    {η : ℝ} (hη : η ≤ 1 / 12)
    (hA : ∀ x μ ν, TchR R x μ ν → μ < ν → (∃ k, linkPos x μ ν k = l) →
      ∀ j r, |A (linkPos x μ ν j, r)| ≤ η) :
    |deriv (fun t => TR R (unscaledChartField (Function.update A (l, i) t))) (A (l, i)) -
      regionalAxialLinkScore R A l i| ≤ (12 * η ^ 2) * (4 * d) := by
  classical
  let a := A (l, i)
  let f (x : Site d s N) (μ ν : Fin d) (t : ℝ) :=
    if TchR R x μ ν then
      if μ < ν then 1 - SU2.halfTr (plaqT (unscaledChartField (Function.update A (l, i) t)) x μ ν)
      else 0
    else 0
  let g (x : Site d s N) (μ ν : Fin d) :=
    if TchR R x μ ν then if μ < ν then plaquetteAxialLinkScore A x μ ν l i else 0 else 0
  have hf (x : Site d s N) (μ ν : Fin d) : DifferentiableAt ℝ (f x μ ν) a := by
    by_cases ht : TchR R x μ ν <;> by_cases hn : μ < ν
    · simp only [f, ht, hn, if_true]
      exact (differentiableAt_const _).sub
        (differentiableAt_unscaledChart_plaquette_update hs A l i x (ne_of_lt hn))
    all_goals simp [f, ht, hn, differentiableAt_const]
  have hWhole : deriv (fun t => TR R (unscaledChartField (Function.update A (l, i) t))) a =
      ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d, deriv (f x μ ν) a := by
    have h (x : Site d s N) (μ : Fin d) :
        DifferentiableAt ℝ (fun t => ∑ ν : Fin d, f x μ ν t) a :=
      (HasDerivAt.fun_sum fun ν _ => (hf x μ ν).hasDerivAt).differentiableAt
    have h' (x : Site d s N) : DifferentiableAt ℝ (fun t => ∑ μ : Fin d, ∑ ν : Fin d, f x μ ν t) a :=
      (HasDerivAt.fun_sum fun μ _ => (h x μ).hasDerivAt).differentiableAt
    change deriv (fun t => ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d, f x μ ν t) a = _
    rw [deriv_fun_sum (fun x _ => h' x)]
    exact Finset.sum_congr rfl fun x _ => (deriv_fun_sum (fun μ _ => h x μ)).trans
      (Finset.sum_congr rfl fun μ _ => deriv_fun_sum (fun ν _ => hf x μ ν))
  have hAbsent (x : Site d s N) (μ ν : Fin d) (h : ∀ k, linkPos x μ ν k ≠ l) :
      deriv (f x μ ν) a - g x μ ν = 0 := by
    have hf₀ := unscaledChart_plaquette_update_of_not_mem A l i x μ ν h
    have hg₀ : plaquetteAxialLinkScore A x μ ν l i = 0 := by
      simp [plaquetteAxialLinkScore, h]
    by_cases ht : TchR R x μ ν <;> by_cases hn : μ < ν
    · simp only [f, g, ht, hn, if_true, hg₀]
      have hf' : (fun t => 1 - SU2.halfTr (plaqT (unscaledChartField
        (Function.update A (l, i) t)) x μ ν)) = fun _ => 1 - SU2.halfTr (plaqT (unscaledChartField A) x μ ν) := by
        funext t
        rw [congrFun hf₀ t]
      simp [hf']
    all_goals simp [f, g, ht, hn]
  have hTerm (x : Site d s N) (μ ν : Fin d) :
      |deriv (f x μ ν) a - g x μ ν| ≤ 12 * η ^ 2 := by
    by_cases ht : TchR R x μ ν <;> by_cases hn : μ < ν
    · by_cases hOcc : ∃ k, linkPos x μ ν k = l
      · obtain ⟨k, rfl⟩ := hOcc
        have hi := injective_linkPos_of_ne hs x (ne_of_lt hn)
        have hgEq : plaquetteAxialLinkScore A x μ ν (linkPos x μ ν k) i =
            plaquetteSlotSign k * ∑ j : Fin 4, signedPlaquetteChartSlots A x μ ν j i := by
          unfold plaquetteAxialLinkScore
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hj
            simp [show linkPos x μ ν j ≠ linkPos x μ ν k from fun he => hj (hi he)]
          · simp
        simp only [f, g, ht, hn, if_true, hgEq]
        rw [deriv_const_sub, show -(deriv
          (fun t => (plaqT (unscaledChartField (Function.update A (linkPos x μ ν k, i) t)) x μ ν).halfTr) a) -
            plaquetteSlotSign k * ∑ j : Fin 4, signedPlaquetteChartSlots A x μ ν j i =
          -(deriv (fun t => (plaqT (unscaledChartField
            (Function.update A (linkPos x μ ν k, i) t)) x μ ν).halfTr) a +
              plaquetteSlotSign k * ∑ j : Fin 4, signedPlaquetteChartSlots A x μ ν j i) by ring,
          abs_neg]
        exact abs_deriv_unscaledChart_plaquette_add_signed_curl_le hs A x (ne_of_lt hn) k i hη
          (hA x μ ν ht hn ⟨k, rfl⟩)
      · rw [hAbsent x μ ν (fun k hk => hOcc ⟨k, hk⟩), abs_zero]
        positivity
    all_goals simp [f, g, ht, hn]; positivity
  change |deriv (fun t => TR R (unscaledChartField (Function.update A (l, i) t))) a -
      ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d, g x μ ν| ≤ _
  rw [hWhole]
  simp only [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d, |deriv (f x μ ν) a - g x μ ν| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (12 * η ^ 2) * (4 * d * ({l} : Finset (Link d s N)).card) := by
      apply sum_touch_le {l} _ (by positivity) hTerm
      intro x μ ν h
      rw [hAbsent x μ ν (fun k hk => h k (Finset.mem_singleton.mpr hk)), abs_zero]
    _ = _ := by simp

private theorem differentiableAt_TR_unscaledChartField_update (hs : 2 ≤ s)
    (R : Finset (Block d N)) (A : AdjForm d s N → ℝ) (l : Link d s N) (i : Fin 3) :
    DifferentiableAt ℝ (fun t => TR R (unscaledChartField (Function.update A (l, i) t))) (A (l, i)) := by
  unfold TR
  refine DifferentiableAt.fun_sum fun x _ => ?_
  refine DifferentiableAt.fun_sum fun μ _ => ?_
  refine DifferentiableAt.fun_sum fun ν _ => ?_
  by_cases ht : TchR R x μ ν <;> by_cases hn : μ < ν
  · simp only [ht, hn, if_true]
    exact (differentiableAt_const _).sub
      (differentiableAt_unscaledChart_plaquette_update hs A l i x (ne_of_lt hn))
  all_goals simp only [ht, hn, if_true, if_false]; exact differentiableAt_const _

private theorem regionalAxialLinkScore_mul (R : Finset (Block d N))
    (A : AdjForm d s N → ℝ) (l : Link d s N) (i : Fin 3) (t : ℝ) :
    regionalAxialLinkScore R (fun q => t * A q) l i = t * regionalAxialLinkScore R A l i := by
  classical
  simp only [regionalAxialLinkScore, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  by_cases ht : TchR R x μ ν <;> by_cases hn : μ < ν
  · simp only [ht, hn, if_true, plaquetteAxialLinkScore, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold signedPlaquetteChartSlots
      split <;> ring
    · simp
  all_goals simp [ht, hn]

omit [NeZero s] [NeZero N] in
private theorem fineCfg_update_eq_unscaledChartField (β : ℝ) (A : AdjForm d s N → ℝ)
    (l : Link d s N) (i : Fin 3) (t : ℝ) :
    fineCfg β (Function.update A (l, i) t) =
      unscaledChartField
        (Function.update (fun q => ((s : ℝ) / Real.sqrt β) * A q) (l, i) (((s : ℝ) / Real.sqrt β) * t)) := by
  funext k
  rw [fineCfg_apply]
  unfold unscaledChartField
  congr 1
  funext j
  by_cases h : (k, j) = (l, i)
  · rw [h]
    simp only [Function.update_self]
    ring
  · simp only [Function.update_of_ne h]
    ring

/-- On the native low-temperature chart, the exact scaled regional Wilson
score has a volume-independent error of order beta to the power minus one half. -/
theorem abs_deriv_beta_TR_fineCfg_sub_axialLinkScore_le (hs : 2 ≤ s)
    {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β)
    (R : Finset (Block d N)) (A : AdjForm d s N → ℝ) (l : Link d s N) (i : Fin 3)
    (hA : ∀ x μ ν, TchR R x μ ν → μ < ν → (∃ k, linkPos x μ ν k = l) →
      ∀ j r, |A (linkPos x μ ν j, r)| ≤ p) :
    |deriv (fun t => β * TR R (fineCfg β (Function.update A (l, i) t))) (A (l, i)) -
      (s : ℝ) ^ 2 * regionalAxialLinkScore R A l i| ≤
      48 * (d : ℝ) * (s : ℝ) ^ 3 * p ^ 2 / Real.sqrt β := by
  let τ := (s : ℝ) / Real.sqrt β
  let B (q : AdjForm d s N) := τ * A q
  let F (t : ℝ) := TR R (unscaledChartField (Function.update B (l, i) t))
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have hη : τ * p ≤ 1 / 12 := by
    have hSq : (τ * p) ^ 2 ≤ (1 / 12) ^ 2 := by
      have hS := Real.sq_sqrt hβ.le
      dsimp only [τ]
      rw [mul_pow, div_pow, hS]
      rw [show (s : ℝ) ^ 2 / β * p ^ 2 = ((s : ℝ) ^ 2 * p ^ 2) / β by ring]
      rw [div_le_iff₀ hβ]
      nlinarith only [hpβ]
    exact (pow_le_pow_iff_left₀ (mul_nonneg hτ hp) (by norm_num) (by decide : (2 : ℕ) ≠ 0)).mp hSq
  have hF : HasDerivAt F (deriv F (B (l, i))) (τ * A (l, i)) :=
    (differentiableAt_TR_unscaledChartField_update hs R B l i).hasDerivAt
  have hDeriv := (hF.comp (A (l, i)) (hasDerivAt_const_mul τ)).const_mul β
  have hFunction : (fun t => β * TR R (fineCfg β (Function.update A (l, i) t))) =
      fun t => β * F (τ * t) := by
    exact funext fun t =>
      congrArg (fun W => β * TR R W) (fineCfg_update_eq_unscaledChartField β A l i t)
  rw [hFunction]
  rw [show deriv (fun t => β * F (τ * t)) (A (l, i)) = β * (deriv F (B (l, i)) * τ) from hDeriv.deriv]
  have hScale : β * τ ^ 2 = (s : ℝ) ^ 2 := by
    dsimp only [τ]
    rw [div_pow, Real.sq_sqrt hβ.le]
    field_simp
  have hResp := abs_deriv_TR_unscaledChartField_sub_axialLinkScore_le hs R B l i hη
    (fun x μ ν ht hn hk j r => by
      change |τ * A (linkPos x μ ν j, r)| ≤ τ * p
      rw [abs_mul, abs_of_nonneg hτ]
      exact mul_le_mul_of_nonneg_left (hA x μ ν ht hn hk j r) hτ)
  change |deriv F (B (l, i)) - regionalAxialLinkScore R (fun q => τ * A q) l i| ≤ _ at hResp
  rw [regionalAxialLinkScore_mul] at hResp
  rw [← hScale, show β * (deriv F (B (l, i)) * τ) -
      β * τ ^ 2 * regionalAxialLinkScore R A l i =
    (β * τ) * (deriv F (B (l, i)) - τ * regionalAxialLinkScore R A l i) by ring,
    abs_mul, abs_of_nonneg (mul_nonneg hβ.le hτ)]
  apply (mul_le_mul_of_nonneg_left hResp (mul_nonneg hβ.le hτ)).trans_eq
  dsimp only [τ]
  have hS := Real.sq_sqrt hβ.le
  field_simp [(Real.sqrt_pos.mpr hβ).ne']
  rw [hS]
  ring

private theorem regionalAxialLinkScore_add (R : Finset (Block d N))
    (A B : AdjForm d s N → ℝ) (l : Link d s N) (i : Fin 3) :
    regionalAxialLinkScore R (A + B) l i =
      regionalAxialLinkScore R A l i + regionalAxialLinkScore R B l i := by
  classical
  simp only [regionalAxialLinkScore, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  by_cases ht : TchR R x μ ν <;> by_cases hn : μ < ν
  · simp only [ht, hn, if_true, plaquetteAxialLinkScore, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · simp only [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold signedPlaquetteChartSlots
      split <;> simp [Pi.add_apply, add_comm]
    · simp
  all_goals simp [ht, hn]

private theorem differentiableAt_TR_fineCfg_update (hs : 2 ≤ s) (β : ℝ)
    (R : Finset (Block d N)) (A : AdjForm d s N → ℝ) (l : Link d s N) (i : Fin 3) (a : ℝ) :
    DifferentiableAt ℝ (fun t => β * TR R (fineCfg β (Function.update A (l, i) t))) a := by
  classical
  let τ := (s : ℝ) / Real.sqrt β
  let B (q : AdjForm d s N) := τ * A q
  let F (t : ℝ) := TR R (unscaledChartField (Function.update B (l, i) t))
  have hFunction : (fun t => β * TR R (fineCfg β (Function.update A (l, i) t))) =
      fun t => β * F (τ * t) := by
    exact funext fun t =>
      congrArg (fun W => β * TR R W) (fineCfg_update_eq_unscaledChartField β A l i t)
  rw [hFunction]
  have hF : DifferentiableAt ℝ F (τ * a) := by
    dsimp only [F]
    simpa only [Function.update_self, Function.update_idem] using
      differentiableAt_TR_unscaledChartField_update hs R (Function.update B (l, i) (τ * a)) l i
  exact (hF.comp a (hasDerivAt_const_mul τ).differentiableAt).const_mul β

/-- The change in the two fillings' relative Wilson actions along one
common exterior coordinate is approximated by the centered axial score,
with an error linear in the actual displacement. -/
theorem abs_centered_TR_fineCfg_step_sub_axial_le (hs : 2 ≤ s)
    {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β)
    (R : Finset (Block d N)) (A B : AdjForm d s N → ℝ) (l : Link d s N) (i : Fin 3)
    (u v : ℝ) (hu : |u| ≤ p) (hv : |v| ≤ p)
    (hA : ∀ x μ ν, TchR R x μ ν → μ < ν → (∃ k, linkPos x μ ν k = l) →
      ∀ j r, |A (linkPos x μ ν j, r)| ≤ p)
    (hB : ∀ x μ ν, TchR R x μ ν → μ < ν → (∃ k, linkPos x μ ν k = l) →
      ∀ j r, |B (linkPos x μ ν j, r)| ≤ p) :
    let F (t : ℝ) := β * TR R (fineCfg β (Function.update A (l, i) t)) -
      β * TR R (fineCfg β (Function.update B (l, i) t))
    let G := (s : ℝ) ^ 2 * (regionalAxialLinkScore R (Function.update A (l, i) 0) l i -
      regionalAxialLinkScore R (Function.update B (l, i) 0) l i)
    |F u - F v - G * (u - v)| ≤ (96 * (d : ℝ) * (s : ℝ) ^ 3 * p ^ 2 / Real.sqrt β) * |u - v| := by
  classical
  let FA (t : ℝ) := β * TR R (fineCfg β (Function.update A (l, i) t))
  let FB (t : ℝ) := β * TR R (fineCfg β (Function.update B (l, i) t))
  let GA (M : AdjForm d s N → ℝ) := regionalAxialLinkScore R M l i
  let G := (s : ℝ) ^ 2 * (GA (Function.update A (l, i) 0) - GA (Function.update B (l, i) 0))
  let E := 48 * (d : ℝ) * (s : ℝ) ^ 3 * p ^ 2 / Real.sqrt β
  let H (t : ℝ) := FA t - FB t - G * t
  have hS (M : AdjForm d s N → ℝ) (t : ℝ) :
      Function.update M (l, i) t = Function.update M (l, i) 0 + Function.update (fun _ => 0) (l, i) t := by
    funext q
    by_cases h : q = (l, i)
    · rw [h]; simp
    · simp [Function.update_of_ne h]
  have hG (t : ℝ) : (s : ℝ) ^ 2 * GA (Function.update A (l, i) t) -
      (s : ℝ) ^ 2 * GA (Function.update B (l, i) t) = G := by
    dsimp only [G, GA]
    rw [hS A t, hS B t, regionalAxialLinkScore_add, regionalAxialLinkScore_add]
    ring
  have hFA (t : ℝ) : DifferentiableAt ℝ FA t := differentiableAt_TR_fineCfg_update hs β R A l i t
  have hFB (t : ℝ) : DifferentiableAt ℝ FB t := differentiableAt_TR_fineCfg_update hs β R B l i t
  have hDiff (t : ℝ) : DifferentiableAt ℝ H t :=
    ((hFA t).sub (hFB t)).sub (hasDerivAt_const_mul G).differentiableAt
  have hErr (M : AdjForm d s N → ℝ) (t : ℝ) (ht : |t| ≤ p)
      (hM : ∀ x μ ν, TchR R x μ ν → μ < ν → (∃ k, linkPos x μ ν k = l) →
        ∀ j r, |M (linkPos x μ ν j, r)| ≤ p) :
      |deriv (fun z => β * TR R (fineCfg β (Function.update M (l, i) z))) t -
        (s : ℝ) ^ 2 * GA (Function.update M (l, i) t)| ≤ E := by
    have hBound (x : Site d s N) (μ ν : Fin d) (hr : TchR R x μ ν) (hn : μ < ν)
        (hl : ∃ k, linkPos x μ ν k = l) (j : Fin 4) (r : Fin 3) :
        |Function.update M (l, i) t (linkPos x μ ν j, r)| ≤ p := by
      by_cases hq : (linkPos x μ ν j, r) = (l, i)
      · simpa [hq] using ht
      · simpa [Function.update_of_ne hq] using hM x μ ν hr hn hl j r
    simpa only [Function.update_self, Function.update_idem] using
      abs_deriv_beta_TR_fineCfg_sub_axialLinkScore_le hs hβ hp hpβ R (Function.update M (l, i) t) l i hBound
  have hD (t : ℝ) (ht : t ∈ Set.Icc (-p) p) : ‖deriv H t‖ ≤ 2 * E := by
    have h1 := hErr A t (abs_le.mpr ht) hA
    have h2 := hErr B t (abs_le.mpr ht) hB
    change |deriv FA t - (s : ℝ) ^ 2 * GA (Function.update A (l, i) t)| ≤ E at h1
    change |deriv FB t - (s : ℝ) ^ 2 * GA (Function.update B (l, i) t)| ≤ E at h2
    change |deriv ((FA - FB) - fun z => G * z) t| ≤ _
    rw [deriv_sub ((hFA t).sub (hFB t)) (hasDerivAt_const_mul G).differentiableAt,
      deriv_sub (hFA t) (hFB t), (hasDerivAt_const_mul G (x := t)).deriv, ← hG]
    change |deriv FA t - deriv FB t -
      ((s : ℝ) ^ 2 * GA (Function.update A (l, i) t) -
        (s : ℝ) ^ 2 * GA (Function.update B (l, i) t))| ≤ _
    rw [show deriv FA t - deriv FB t -
      ((s : ℝ) ^ 2 * GA (Function.update A (l, i) t) -
        (s : ℝ) ^ 2 * GA (Function.update B (l, i) t)) =
      (deriv FA t - (s : ℝ) ^ 2 * GA (Function.update A (l, i) t)) -
      (deriv FB t - (s : ℝ) ^ 2 * GA (Function.update B (l, i) t)) by ring]
    exact (abs_sub _ _).trans (by linarith only [h1, h2])
  have hM :=
    (convex_Icc (-p) p).norm_image_sub_le_of_norm_deriv_le (fun t _ => hDiff t) hD
      (show v ∈ Set.Icc (-p) p from abs_le.mp hv) (show u ∈ Set.Icc (-p) p from abs_le.mp hu)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hM
  change |FA u - FB u - (FA v - FB v) - G * (u - v)| ≤ _
  have hEq : FA u - FB u - (FA v - FB v) - G * (u - v) = H u - H v := by dsimp only [H]; ring
  have hScale : 2 * E = 96 * (d : ℝ) * (s : ℝ) ^ 3 * p ^ 2 / Real.sqrt β := by dsimp only [E]; ring
  rwa [hEq, ← hScale]

private theorem signedPlaquetteChartSlots_sum_eq_curlMat (A : AdjForm d s N → ℝ)
    (x : Site d s N) (μ ν : Fin d) (h : μ < ν) (i : Fin 3) :
    (∑ k : Fin 4, signedPlaquetteChartSlots A x μ ν k i) =
      (curlMat *ᵥ A) ((x, μ, ν), i) := by
  rw [Fin.sum_univ_four, curlMat_mulVec, if_pos h]
  change A ((x, μ), i) + A ((x + unitVec μ, ν), i) +
    -A ((x + unitVec ν, μ), i) + -A ((x, ν), i) = _
  ring

private theorem plaquetteAxialLinkScore_eq_curlMat (A : AdjForm d s N → ℝ)
    (x : Site d s N) (μ ν : Fin d) (h : μ < ν) (l : Link d s N) (i : Fin 3) :
    plaquetteAxialLinkScore A x μ ν l i =
      curlMat ((x, μ, ν), i) (l, i) * (curlMat *ᵥ A) ((x, μ, ν), i) := by
  rw [plaquetteAxialLinkScore, ← signedPlaquetteChartSlots_sum_eq_curlMat A x μ ν h i]
  have he (k : Fin 4) :
      (if linkPos x μ ν k = l then plaquetteSlotSign k * ∑ j : Fin 4, signedPlaquetteChartSlots A x μ ν j i else 0) =
        (if linkPos x μ ν k = l then plaquetteSlotSign k else 0) * ∑ j : Fin 4, signedPlaquetteChartSlots A x μ ν j i := by
    split <;> simp
  simp_rw [he]
  rw [← Finset.sum_mul]
  congr 1
  rw [Fin.sum_univ_four]
  simp only [curlMat, h, and_self, if_true, linkPos_zero, linkPos_one, linkPos_two, linkPos_three]
  change ((if (x, μ) = l then (1 : ℝ) else 0) + (if (x + unitVec μ, ν) = l then 1 else 0) +
      (if (x + unitVec ν, μ) = l then -1 else 0) + (if (x, ν) = l then -1 else 0)) = _
  simp only [@eq_comm (Link d s N) l]
  split_ifs <;> norm_num

/-- When the free chart vector vanishes on the frozen region, its regional
axial link score is the corresponding row of the full precision. -/
theorem regionalAxialLinkScore_ext0_eq_axialK (R : Finset (Block d N))
    (y : FreeIdx d s N → ℝ) (j : FreeIdx d s N)
    (hy : ∀ k : FreeIdx d s N, blk k.1.1.1 ∉ R → y k = 0) :
    (s : ℝ) ^ 2 * regionalAxialLinkScore R (ext0 y) j.1.1 j.1.2 =
      (axialK *ᵥ y) j := by
  have hAway (x : Site d s N) (μ ν : Fin d) (h : ¬ TchR R x μ ν) (i : Fin 3) :
      (curlMat *ᵥ ext0 y) ((x, μ, ν), i) = 0 := by
    have hO (k : Fin 4) : ext0 y (linkPos x μ ν k, i) = 0 := by
      unfold ext0
      split
      · rename_i hf
        exact hy _ (fun hb => h ⟨_, hb, k, (mem_Bset_iff _ _).mpr ⟨hf, rfl⟩⟩)
      · rfl
    have e0 := hO 0
    have e1 := hO 1
    have e2 := hO 2
    have e3 := hO 3
    simp only [linkPos_zero, linkPos_one, linkPos_two, linkPos_three] at e0 e1 e2 e3
    simp [curlMat_mulVec, e0, e1, e2, e3]
  rw [axialK_eq, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, curlFree_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul]
  congr 1
  simp only [regionalAxialLinkScore, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    curlFree, Matrix.submatrix_apply, id_eq]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  by_cases ht : TchR R x μ ν <;> by_cases hn : μ < ν
  · rw [if_pos ht, if_pos hn, plaquetteAxialLinkScore_eq_curlMat _ _ _ _ hn]
    rw [Finset.sum_eq_single j.1.2]
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    · intro k _ hk
      simp [curlMat, hk]
    · simp
  · simp [ht, hn, curlMat]
  · have he := hAway x μ ν ht
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at he
    simp [ht, he]
  · simp [ht, hn, curlMat]

/-- The difference of two regional axial link scores is exactly the
full axial precision row when their frozen chart coordinates agree. -/
theorem regionalAxialLinkScore_ext0_sub_eq_axialK (R : Finset (Block d N))
    (y z : FreeIdx d s N → ℝ) (j : FreeIdx d s N)
    (hExt : ∀ k : FreeIdx d s N, blk k.1.1.1 ∉ R → y k = z k) :
    (s : ℝ) ^ 2 * (regionalAxialLinkScore R (ext0 y) j.1.1 j.1.2 -
      regionalAxialLinkScore R (ext0 z) j.1.1 j.1.2) = (axialK *ᵥ (y - z)) j := by
  have hExtZero (k : FreeIdx d s N) (hk : blk k.1.1.1 ∉ R) : (y - z) k = 0 := by
    simp [hExt k hk]
  have he : ext0 y = ext0 (y - z) + ext0 z := by
    funext q
    simp only [ext0, Pi.add_apply]
    split_ifs <;> simp
  nth_rw 1 [he]
  rw [regionalAxialLinkScore_add, add_sub_cancel_right]
  exact regionalAxialLinkScore_ext0_eq_axialK R (y - z) j hExtZero

private theorem ext0_update_free (y : FreeIdx d s N → ℝ) (j : FreeIdx d s N) (t : ℝ) :
    ext0 (Function.update y j t) = Function.update (ext0 y) j.1 t := by
  classical
  funext q
  by_cases h : q = j.1
  · subst q
    simp [ext0, j.2]
  · rw [Function.update_of_ne h]
    unfold ext0
    split
    · rw [Function.update_of_ne (fun eq => h (congrArg Subtype.val eq))]
    · rfl

/-- For two fillings sharing their frozen chart data, the centered Wilson
action increment is approximated by the mixed axial precision row. The
link-coordinate error is local and proportional to the exterior displacement. -/
theorem abs_centered_TR_free_step_sub_axialK_le (hs : 2 ≤ s)
    {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β)
    (R : Finset (Block d N)) (y z : FreeIdx d s N → ℝ) (j : FreeIdx d s N)
    (hExt : ∀ k : FreeIdx d s N, blk k.1.1.1 ∉ R → y k = z k) (hj : blk j.1.1.1 ∉ R)
    (u v : ℝ) (hu : |u| ≤ p) (hv : |v| ≤ p)
    (hy : ∀ x μ ν, TchR R x μ ν → μ < ν → (∃ k, linkPos x μ ν k = j.1.1) →
      ∀ k r, |ext0 y (linkPos x μ ν k, r)| ≤ p)
    (hz : ∀ x μ ν, TchR R x μ ν → μ < ν → (∃ k, linkPos x μ ν k = j.1.1) →
      ∀ k r, |ext0 z (linkPos x μ ν k, r)| ≤ p) :
    let F (t : ℝ) := β * TR R (fineCfg β (ext0 (Function.update y j t))) -
      β * TR R (fineCfg β (ext0 (Function.update z j t)))
    |F u - F v - (axialK *ᵥ (y - z)) j * (u - v)| ≤
      (96 * (d : ℝ) * (s : ℝ) ^ 3 * p ^ 2 / Real.sqrt β) * |u - v| := by
  classical
  have hExt' (k : FreeIdx d s N) (hk : blk k.1.1.1 ∉ R) :
      Function.update y j 0 k = Function.update z j 0 k := by
    by_cases he : k = j
    · subst k
      simp
    · simp [Function.update_of_ne he, hExt k hk]
  have hDiff : Function.update y j 0 - Function.update z j 0 = y - z := by
    funext k
    by_cases hk : k = j
    · subst k
      simp [hExt j hj]
    · simp [Function.update_of_ne hk]
  have h := regionalAxialLinkScore_ext0_sub_eq_axialK R _ _ j hExt'
  rw [hDiff, ext0_update_free, ext0_update_free] at h
  simpa only [h, ext0_update_free] using
    abs_centered_TR_fineCfg_step_sub_axial_le hs hβ hp hpβ R (ext0 y) (ext0 z)
      j.1.1 j.1.2 u v hu hv hy hz

theorem plaqT_mergeR_of_not_tchR (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (a a' : RL d s N R → SU2) (e : XL d s N R → SU2) {x : Site d s N} {μ ν : Fin d}
    (h : ¬ TchR R x μ ν) : plaqT (mergeR v R a e) x μ ν = plaqT (mergeR v R a' e) x μ ν :=
  plaqT_congr _ _ x μ ν fun k => mergeR_off v R a a' e _ (links_off_of_not_tchR h k)

theorem FR_mergeR (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (a a' : RL d s N R → SU2) (e : XL d s N R → SU2) :
    FR R (mergeR v R a e) = FR R (mergeR v R a' e) := by
  unfold FR
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ =>
    Finset.sum_congr rfl fun ν _ => ?_
  by_cases h : TchR R x μ ν
  · simp [h]
  · simp only [h, if_false, plaqT_mergeR_of_not_tchR v R a a' e h]

omit [NeZero s] [NeZero N] in
theorem term_nonneg (W : Link d s N → SU2) (x : Site d s N) (μ ν : Fin d) :
    0 ≤ (if μ < ν then 1 - SU2.halfTr (plaqT W x μ ν) else 0) := by
  split_ifs
  · have h := abs_le.mp (SU2.abs_halfTr_le_one (plaqT W x μ ν)); linarith [h.2]
  · exact le_rfl

/-- A plaquette touches at most `3` blocks: its links are based at `x`, `x + e_μ`, `x + e_ν`. -/
theorem card_filter_tch_le (R : Finset (Block d N)) (x : Site d s N) (μ ν : Fin d) :
    (R.filter fun q => Tch q x μ ν).card ≤ 3 := by
  classical
  have hsub : (R.filter fun q => Tch q x μ ν) ⊆
      {blk x, blk (x + unitVec μ), blk (x + unitVec ν)} := by
    intro q hq
    obtain ⟨_, k, hk⟩ := Finset.mem_filter.mp hq
    have hb := ((mem_Bset_iff _ _).mp hk).2
    fin_cases k
    · change blk x = q at hb; simp [← hb]
    · change blk (x + unitVec μ) = q at hb; simp [← hb]
    · change blk (x + unitVec ν) = q at hb; simp [← hb]
    · change blk x = q at hb; simp [← hb]
  exact (Finset.card_le_card hsub).trans Finset.card_le_three

theorem sum_Tloc_eq (R : Finset (Block d N)) (W : Link d s N → SU2) :
    ∑ q ∈ R, Tloc q W = ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d, ∑ q ∈ R,
      (if Tch q x μ ν then (if μ < ν then 1 - SU2.halfTr (plaqT W x μ ν) else 0) else 0) := by
  simp only [Tloc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_comm]

/-- **Overlap.**  `Σ_{q ∈ R} T_q ≤ 3 · T_R` (a plaquette touches at most `3` blocks). -/
theorem sum_Tloc_le_TR (R : Finset (Block d N)) (W : Link d s N → SU2) :
    ∑ q ∈ R, Tloc q W ≤ 3 * TR R W := by
  rw [sum_Tloc_eq, TR, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ν _ => ?_
  set t := (if μ < ν then 1 - SU2.halfTr (plaqT W x μ ν) else 0) with ht
  have ht0 : 0 ≤ t := term_nonneg W x μ ν
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  by_cases h : TchR R x μ ν
  · rw [if_pos h]
    have := card_filter_tch_le R x μ ν
    have : ((R.filter fun q => Tch q x μ ν).card : ℝ) ≤ 3 := by exact_mod_cast this
    nlinarith
  · rw [if_neg h]
    have : R.filter (fun q => Tch q x μ ν) = ∅ := by
      ext q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact fun hq hT => h ⟨q, hq, hT⟩
    rw [this]; simp

/-- `T_R ≤ Σ_{q ∈ R} T_q`. -/
theorem TR_le_sum_Tloc (R : Finset (Block d N)) (W : Link d s N → SU2) :
    TR R W ≤ ∑ q ∈ R, Tloc q W := by
  rw [sum_Tloc_eq, TR]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
  have ht0 := term_nonneg W x μ ν
  set t := (if μ < ν then 1 - SU2.halfTr (plaqT W x μ ν) else 0) with ht
  have hnn : ∀ q' : Block d N, 0 ≤ (if Tch q' x μ ν then t else 0) := fun q' => by
    split_ifs
    · exact ht0
    · exact le_rfl
  by_cases h : TchR R x μ ν
  · rw [if_pos h]
    obtain ⟨q, hq, hT⟩ := h
    have := Finset.single_le_sum (f := fun q' => if Tch q' x μ ν then t else 0)
      (fun q' _ => hnn q') hq
    simpa [hT] using this
  · rw [if_neg h]
    exact Finset.sum_nonneg fun q _ => hnn q

/-- **THE REGION SHELL EVENT** (a set of exteriors of `R`): every plaquette based in a block
`b ∉ R` adjacent to `R`, touching `b` and touching NO block of `R`, has deviation `≤ θ`. -/
def RShell (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) (θ : ℝ) :
    Set (XL d s N R → SU2) :=
  {e | ∀ (y : Site d s N) (κ μ : Fin d), blk y ∉ R → (∃ q ∈ R, InCollar q (blk y)) →
    Tch (blk y) y κ μ → ¬ TchR R y κ μ → pdev (mergeR v R (fun _ => 1) e) y κ μ ≤ θ}

/-- **Structural exterior-measurability**: the region filling is irrelevant. -/
theorem mem_RShell_iff (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) (θ : ℝ)
    (a : RL d s N R → SU2) (e : XL d s N R → SU2) :
    e ∈ RShell v R θ ↔ ∀ (y : Site d s N) (κ μ : Fin d), blk y ∉ R →
      (∃ q ∈ R, InCollar q (blk y)) → Tch (blk y) y κ μ → ¬ TchR R y κ μ →
        pdev (mergeR v R a e) y κ μ ≤ θ := by
  simp only [RShell, Set.mem_setOf_eq]
  refine forall_congr' fun y => forall_congr' fun κ => forall_congr' fun μ => ?_
  refine imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
    imp_congr_right fun h => ?_
  unfold pdev
  rw [plaqT_mergeR_of_not_tchR v R (fun _ => 1) a e h]

theorem measurableSet_RShell (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) (θ : ℝ) :
    MeasurableSet (RShell (s := s) v R θ) := by
  have hm : ∀ (y : Site d s N) (κ μ : Fin d),
      Measurable fun e : XL d s N R → SU2 => pdev (mergeR v R (fun _ => 1) e) y κ μ :=
    fun y κ μ => (continuous_pdev y κ μ).measurable.comp
      ((measurable_mergeR v R).comp (measurable_const.prodMk measurable_id))
  have hset : RShell (s := s) v R θ = ⋂ (y : Site d s N) (κ : Fin d) (μ : Fin d),
      {e : XL d s N R → SU2 | blk y ∉ R → (∃ q ∈ R, InCollar q (blk y)) → Tch (blk y) y κ μ →
        ¬ TchR R y κ μ → pdev (mergeR v R (fun _ => 1) e) y κ μ ≤ θ} := by
    ext e; simp only [RShell, Set.mem_setOf_eq, Set.mem_iInter]
  rw [hset]
  refine MeasurableSet.iInter fun y => MeasurableSet.iInter fun κ => MeasurableSet.iInter fun μ => ?_
  by_cases hP : blk y ∉ R ∧ (∃ q ∈ R, InCollar q (blk y)) ∧ Tch (blk y) y κ μ ∧ ¬ TchR R y κ μ
  · have : {e : XL d s N R → SU2 | blk y ∉ R → (∃ q ∈ R, InCollar q (blk y)) →
        Tch (blk y) y κ μ → ¬ TchR R y κ μ → pdev (mergeR v R (fun _ => 1) e) y κ μ ≤ θ} =
        {e | pdev (mergeR v R (fun _ => 1) e) y κ μ ≤ θ} := by
      ext e; simp only [Set.mem_setOf_eq]
      exact ⟨fun h => h hP.1 hP.2.1 hP.2.2.1 hP.2.2.2, fun h _ _ _ _ => h⟩
    rw [this]
    exact measurableSet_le (hm y κ μ) measurable_const
  · have : {e : XL d s N R → SU2 | blk y ∉ R → (∃ q ∈ R, InCollar q (blk y)) →
        Tch (blk y) y κ μ → ¬ TchR R y κ μ → pdev (mergeR v R (fun _ => 1) e) y κ μ ≤ θ} =
        Set.univ := by
      ext e; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hP
    rw [this]; exact MeasurableSet.univ

theorem mergeR_tree (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) (a : RL d s N R → SU2)
    (e : XL d s N R → SU2) {ℓ : Link d s N} (h : IsTree ℓ) : mergeR v R a e ℓ = 1 := by
  simp only [mergeR]; rw [setAx_of_tree _ _ h, freeCfg_tree _ ℓ h]

theorem mergeR_axLink (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (a : RL d s N R → SU2) (e : XL d s N R → SU2) (qμ : Block d N × Fin d) :
    mergeR v R a e (axLink qμ) = v qμ := by
  simp only [mergeR, setAx_axLink]

/-- With the region filled by `1`, the block-`q` merge of the induced exterior is the same
configuration (for `q ∈ R`). -/
theorem mergeV_extOf_mergeR_one (v : Block d N × Fin d → SU2) {R : Finset (Block d N)}
    (e : XL d s N R → SU2) {q : Block d N} (hq : q ∈ R) :
    mergeV v q (fun _ => 1) (extOf q (mergeR v R (fun _ => 1) e)) = mergeR v R (fun _ => 1) e := by
  funext ℓ
  by_cases hx : IsAx ℓ
  · obtain ⟨qμ, rfl⟩ := hx; rw [mergeV_axLink, mergeR_axLink]
  by_cases ht : IsTree ℓ
  · rw [mergeV_tree _ _ _ _ ht, mergeR_tree _ _ _ _ ht]
  have hf : IsFree ℓ := ⟨ht, hx⟩
  by_cases hb : blk ℓ.1 = q
  · rw [mergeV_block _ q _ _ ⟨⟨⟨ℓ, hf.1⟩, hf.2⟩, hb⟩]
    have := mergeR_block v R (fun _ => 1) e ⟨⟨⟨ℓ, hf.1⟩, hf.2⟩, by rw [hb]; exact hq⟩
    exact this.symm
  · rw [mergeV_ext _ q _ _ ⟨⟨⟨ℓ, hf.1⟩, hf.2⟩, hb⟩]; rfl

/-- Internal plaquettes of a block `b ∉ R` next to `R`, on `RShell`. -/
theorem qd_internal_le_of_RShell {θ : ℝ} {R : Finset (Block d N)}
    {v : Block d N × Fin d → SU2} {e : XL d s N R → SU2} (he : e ∈ RShell v R θ)
    {b : Block d N} (hbR : b ∉ R) (hcol : ∃ q ∈ R, InCollar q b) (r : Cell d s) (κ μ : Fin d)
    (hκ : (r κ).val + 1 < s) (hμ : (r μ).val + 1 < s) :
    qd (plaqT (mergeR v R (fun _ => 1) e) (siteEquiv s N d (b, r)) κ μ) SU2.one ≤
      Real.sqrt (2 * θ) := by
  set W := mergeR v R (fun _ => 1) e with hW
  have hT : ∀ ℓ, IsTree ℓ → W ℓ = 1 := fun ℓ h => mergeR_tree v R _ e h
  have ht : 0 ≤ Real.sqrt (2 * θ) := Real.sqrt_nonneg _
  by_cases hκμ : κ = μ
  · subst hκμ; rw [qd_plaqT_diag]; exact ht
  set y := siteEquiv s N d (b, r) with hy
  have hby : blk y = b := by rw [hy, blk_siteEquiv]
  by_cases hTb : Tch (blk y) y κ μ
  · refine qd_plaqT_le_of_pdev_le W y κ μ (he y κ μ (by rw [hby]; exact hbR)
      (by rw [hby]; exact hcol) hTb ?_)
    rintro ⟨q', hq', hT'⟩
    exact not_tch_internal (fun h => hbR (by rw [h]; exact hq')) hκ hμ hT'
  · rw [qd_plaqT_eq_zero_of_links W y κ μ ?_]; · exact ht
    intro k
    have hk : linkPos y κ μ k ∉ Bset d s N b := fun hk => hTb ⟨k, by rw [hby]; exact hk⟩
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

/-- Face-straddling plaquettes of a block `b ∉ R` next to `R`, on `RShell`. -/
theorem qd_straddle_le_of_RShell {θ : ℝ} {R : Finset (Block d N)}
    {v : Block d N × Fin d → SU2} {e : XL d s N R → SU2} (he : e ∈ RShell v R θ)
    {b : Block d N} (hbR : b ∉ R) (hcol : ∃ q ∈ R, InCollar q b) (α : Fin d) (r : Cell d s)
    (κ : Fin d) (hκα : κ ≠ α) (hα : (r α).val + 1 = s) (hκ : (r κ).val + 1 < s)
    (hmin : ∀ j < κ, j ≠ α → (r j).val = 0) :
    qd (plaqT (mergeR v R (fun _ => 1) e) (siteEquiv s N d (b, r)) κ α) SU2.one ≤
      Real.sqrt (2 * θ) := by
  set y := siteEquiv s N d (b, r) with hy
  have hby : blk y = b := by rw [hy, blk_siteEquiv]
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
  have hnq : ¬ TchR R y κ α := by
    rintro ⟨q, hq, k, hk⟩
    have hbq : b ≠ q := fun h => hbR (by rw [h]; exact hq)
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
  exact qd_plaqT_le_of_pdev_le _ y κ α (he y κ α (by rw [hby]; exact hbR)
    (by rw [hby]; exact hcol) hTb hnq)

/-- **REGION EXTERIOR REGULARITY.**  On `RShell v R θ`, with collar coarse links within `κ` at
every block of `R`, the exterior of each `q ∈ R` (region filled with `1`) lies in `BE`. -/
theorem mem_BE_of_RShell {κ θ : ℝ} (hκ : 0 ≤ κ) {R : Finset (Block d N)}
    {v : Block d N × Fin d → SU2}
    (hv : ∀ q ∈ R, MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v)
    {e : XL d s N R → SU2} (he : e ∈ RShell v R θ) {q : Block d N} (hq : q ∈ R) :
    extOf q (mergeR v R (fun _ => 1) e) ∈ BE (extEps d s κ θ) q := by
  intro c hc
  set W := mergeR v R (fun _ => 1) e with hW
  have hT : ∀ ℓ, IsTree ℓ → W ℓ = 1 := fun ℓ h => mergeR_tree v R _ e h
  have hε := extEps_nonneg (d := d) (s := s) (θ₁ := θ) hκ
  by_cases hbR : blk c.1.1.1.1 ∈ R
  · have h1 : extOf q W c = 1 := mergeR_block v R (fun _ => 1) e ⟨c.1, hbR⟩
    rw [h1, ← BalabanStage4Regularity.one_def, qd_self]; exact hε
  set t := Real.sqrt (2 * θ) with htdef
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hcol : InCollar q (blk c.1.1.1.1) := hc.inCollar
  set b := blk c.1.1.1.1 with hbdef
  have hcolR : ∃ q' ∈ R, InCollar q' b := ⟨q, hq, hcol⟩
  set α := c.1.1.1.2 with hα
  set r := cellOf c.1.1.1.1 with hr
  have hℓ : c.1.1.1 = ((siteEquiv s N d (b, r), α) : Link d s N) := by
    rw [hbdef, hr, siteEquiv_blk_cellOf]
  have hec : extOf q W c = W (siteEquiv s N d (b, r), α) := by
    rw [← hℓ]; rfl
  rw [hec]
  have hI : ∀ (r : Cell d s) (κ μ : Fin d), (r κ).val + 1 < s → (r μ).val + 1 < s →
      qd (plaqT W (siteEquiv s N d (b, r)) κ μ) SU2.one ≤ t :=
    fun r κ μ hκ hμ => qd_internal_le_of_RShell he hbR hcolR r κ μ hκ hμ
  have hS : ∀ (r : Cell d s) (κ : Fin d), κ ≠ α → (r α).val + 1 = s → (r κ).val + 1 < s →
      (∀ j < κ, j ≠ α → (r j).val = 0) →
      qd (plaqT W (siteEquiv s N d (b, r)) κ α) SU2.one ≤ t :=
    fun r κ hκα hα hκ hmin => qd_straddle_le_of_RShell he hbR hcolR α r κ hκα hα hκ hmin
  have hRl : (0 : ℝ) ≤ regLen d s := Nat.cast_nonneg _
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast NeZero.pos s
  unfold extEps
  rcases Nat.lt_or_ge ((r α).val + 1) s with h | h
  · have h1 := reg_internal_le W b ht hI r α h
    rw [gaugeFix_of_tree W hT] at h1
    have : (regLen d s : ℝ) * t ≤ (regLen d s : ℝ) * s * t := by
      have := mul_le_mul_of_nonneg_left hs1 (mul_nonneg hRl ht)
      nlinarith
    linarith
  · have hrα : (r α).val + 1 = s := by have := (r α).isLt; omega
    have h1 := reg_cross_ext W hT ht b α hI hS _ r hrα rfl
    have hax : W (axLink (b, α)) = v (b, α) := mergeR_axLink v R _ e (b, α)
    rw [hax] at h1
    have hvb := hv q hq b α hcol
    have h2 : ((∑ j ∈ Finset.univ.filter (· ≠ α), (r j).val : ℕ) : ℝ) ≤ regLen d s := by
      exact_mod_cast sum_lt_le_regLen r α
    have h3 : ((∑ j ∈ Finset.univ.filter (· ≠ α), (r j).val : ℕ) : ℝ) * (s * t) ≤
        (regLen d s : ℝ) * s * t := by
      have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ s * t)
      linarith
    linarith

/-- **THE REGION EXTENSION LEMMA.**  On `RShell v R θ`, filling the whole region with `1` gives
every block `q ∈ R` local action `T_q ≤ thetaExt d s κ θ`. -/
theorem Tloc_mergeR_one_le {κ θ : ℝ} (hκ : 0 ≤ κ) {R : Finset (Block d N)}
    {v : Block d N × Fin d → SU2}
    (hv : ∀ q ∈ R, MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v)
    {e : XL d s N R → SU2} (he : e ∈ RShell v R θ) {q : Block d N} (hq : q ∈ R) :
    Tloc q (mergeR v R (fun _ => 1) e) ≤ thetaExt d s κ θ := by
  rw [← mergeV_extOf_mergeR_one v e hq]
  exact Tloc_one_le_of_BE hκ (extEps_nonneg hκ) (locSmall_of_collar (hv q hq))
    (mem_BE_of_RShell hκ hv he hq)

/-- The per-block two-threshold rate `ρ = e^{−β(θ_L/3 − θ₀(κ,θ_S))} · entLink^{d s^d}`. -/
noncomputable def regionRate (d s : ℕ) (β κ θL θS : ℝ) : ℝ :=
  Real.exp (-(β * (θL / 3 - thetaExt d s κ θS))) * entLink d β ^ (d * s ^ d)

theorem tailBound_region_eq (d s : ℕ) (β κ θL θS : ℝ) (n : ℕ) :
    tailBound d β (n * (θL / 3 - thetaExt d s κ θS)) (n * (d * s ^ d)) =
      regionRate d s β κ θL θS ^ n := by
  unfold tailBound regionRate
  rw [mul_pow, ← Real.exp_nat_mul, pow_mul']
  ring_nf

/-- **THE TWO-THRESHOLD REGION KERNEL BOUND.**  For every nonempty set `R` of blocks, every
exterior `e ∈ RShell v R θ_S`, and collar-small `v`:
`γ^v_R(e){every q ∈ R has T_q > θ_L} ≤ ρ(β, κ, θ_L, θ_S)^{|R|}`. -/
theorem specKR_allBad_le (hs : 2 ≤ s) (hd : 1 ≤ d) {β κ θL θS : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ)
    {R : Finset (Block d N)} (hR : R.Nonempty) {v : Block d N × Fin d → SU2}
    (hv : ∀ q ∈ R, MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v)
    {e : XL d s N R → SU2} (he : e ∈ RShell v R θS) :
    specKR β v R e {a | ∀ q ∈ R, θL < Tloc q (mergeR v R a e)} ≤
      ENNReal.ofReal (regionRate d s β κ θL θS ^ R.card) := by
  rw [← tailBound_region_eq]
  refine le_trans (measure_mono ?_) (specKR_tail_sharp hs hd hβ v R e (fun _ => 1))
  intro a ha
  simp only [Set.mem_setOf_eq] at ha ⊢
  have h1 : (R.card : ℝ) * θL < ∑ q ∈ R, Tloc q (mergeR v R a e) := by
    have := Finset.sum_lt_sum_of_nonempty hR ha
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have h2 := sum_Tloc_le_TR R (mergeR v R a e)
  have h3 : ∑ q ∈ R, Tloc q (mergeR v R (fun _ => 1) e) ≤ R.card * thetaExt d s κ θS := by
    have := Finset.sum_le_sum fun q hq => Tloc_mergeR_one_le (s := s) hκ hv he hq
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have h4 := TR_le_sum_Tloc R (mergeR v R (fun _ => 1) e)
  rw [wilsonDev_splitR R (mergeR v R a e), wilsonDev_splitR R (mergeR v R (fun _ => 1) e),
    FR_mergeR v R a (fun _ => 1) e]
  nlinarith

/-- **(Integrated) TWO-THRESHOLD CONTOUR STEP.**  For every nonempty `R`, every collar-small `v`,
every `N`:  `P_v(every q ∈ R has T_q > θ_L, ext_R ∈ RShell(θ_S)) ≤ ρ^{|R|} · P_v(ext_R ∈ RShell)`. -/
theorem condLaw5_allBad_RShell_le (hs : 2 ≤ s) (hd : 1 ≤ d) {β κ θL θS : ℝ} (hβ : 0 < β)
    (hκ : 0 ≤ κ) {R : Finset (Block d N)} (hR : R.Nonempty) {v : Block d N × Fin d → SU2}
    (hv : ∀ q ∈ R, MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v) :
    condLaw5 β v ((⋂ q ∈ R, BigT (s := s) q θL) ∩ extR R ⁻¹' RShell v R θS) ≤
      ENNReal.ofReal (regionRate d s β κ θL θS ^ R.card) *
        condLaw5 β v (extR R ⁻¹' RShell (s := s) v R θS) := by
  set A := ⋂ q ∈ R, BigT (s := s) q θL with hAdef
  have hAm : MeasurableSet A := Finset.measurableSet_biInter _ fun q _ => measurableSet_bigT q θL
  have hGm := measurableSet_RShell (s := s) v R θS
  have hGm' : MeasurableSet (extR (s := s) R ⁻¹' RShell v R θS) := measurable_extR R hGm
  have hFm : Measurable (A.indicator (1 : (Link d s N → SU2) → ℝ≥0∞)) :=
    measurable_one.indicator hAm
  have hGi : Measurable ((RShell (s := s) v R θS).indicator (1 : (XL d s N R → SU2) → ℝ≥0∞)) :=
    measurable_one.indicator hGm
  have hprod : ∀ W, (A ∩ extR R ⁻¹' RShell v R θS).indicator 1 W =
      A.indicator (1 : (Link d s N → SU2) → ℝ≥0∞) W *
        (RShell (s := s) v R θS).indicator 1 (extR R W) := by
    intro W
    by_cases h1 : W ∈ A <;> by_cases h2 : extR R W ∈ RShell (s := s) v R θS <;>
      simp [Set.indicator, h1, h2]
  rw [← lintegral_indicator_one ((hAm.inter hGm')), lintegral_congr hprod,
    condLaw5_DLR_region_cond β v R _ hFm _ hGi, ← lintegral_indicator_one hGm',
    ← lintegral_const_mul _ (measurable_one.indicator hGm')]
  refine lintegral_mono fun W => ?_
  by_cases hW : extR R W ∈ RShell (s := s) v R θS
  · have hW' : (RShell (s := s) v R θS).indicator (1 : (XL d s N R → SU2) → ℝ≥0∞) (extR R W) = 1 :=
      Set.indicator_of_mem hW _
    have hW'' : (extR (s := s) R ⁻¹' RShell v R θS).indicator (1 : (Link d s N → SU2) → ℝ≥0∞) W = 1 :=
      Set.indicator_of_mem (show W ∈ extR R ⁻¹' RShell v R θS from hW) _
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
    exact specKR_allBad_le hs hd hβ hκ hR hv hW
  · have hW' : (RShell (s := s) v R θS).indicator (1 : (XL d s N R → SU2) → ℝ≥0∞) (extR R W) = 0 :=
      Set.indicator_of_notMem hW _
    simp [hW']

/-- The blocks outside `R` adjacent to `R` (at most `|R|(3^d − 1)` of them). -/
noncomputable def outerShell (R : Finset (Block d N)) : Finset (Block d N) :=
  Finset.univ.filter fun b => b ∉ R ∧ ∃ q ∈ R, InCollar q b

theorem card_outerShell_le (R : Finset (Block d N)) :
    (outerShell R).card ≤ R.card * (3 ^ d - 1) := by
  classical
  have hsub : outerShell R ⊆ R.biUnion shellBlocks := by
    intro b hb
    simp only [outerShell, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    obtain ⟨hbR, q, hq, hcol⟩ := hb
    exact Finset.mem_biUnion.mpr ⟨q, hq, mem_shellBlocks.mpr ⟨hcol, fun h => hbR (by rw [h]; exact hq)⟩⟩
  calc (outerShell R).card ≤ (R.biUnion shellBlocks).card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ R, (shellBlocks q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ R, (3 ^ d - 1) := Finset.sum_le_sum fun q _ => card_shellBlocks_le q
    _ = R.card * (3 ^ d - 1) := by rw [Finset.sum_const, smul_eq_mul]

/-- **The R2 residue is an intermediate block next to `R`.**  If the exterior fails `RShell`, then
for EVERY region filling some block `b ∉ R` adjacent to `R` (`InCollar`) has `T_b > θ_S`.  (Only
if `R` is a set of blocks with `T > θ_L` that is MAXIMAL under `InCollar` (*-)adjacency does that
`b` also satisfy `T_b ≤ θ_L`, i.e. lie in the intermediate band; this is not formalised.) -/
theorem mergeR_mem_bigT_of_not_RShell (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (θS : ℝ) (a : RL d s N R → SU2) {e : XL d s N R → SU2} (he : e ∉ RShell v R θS) :
    ∃ b ∈ outerShell R, mergeR v R a e ∈ BigT (s := s) b θS := by
  rw [mem_RShell_iff v R θS a e] at he
  push Not at he
  obtain ⟨y, κ, μ, h1, h2, h3, _, h5⟩ := he
  refine ⟨blk y, ?_, ?_⟩
  · simp only [outerShell, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h1, h2⟩
  · exact lt_of_lt_of_le h5 (halfTr_le_Tloc (blk y) _ y κ μ h3)

/-- `P_v(ext_R ∉ RShell(θ_S)) ≤ Σ_{b ∈ outerShell R} P_v(T_b > θ_S)`. -/
theorem condLaw5_RShell_compl_le (β : ℝ) (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (θS : ℝ) :
    condLaw5 β v (extR R ⁻¹' (RShell (s := s) v R θS)ᶜ) ≤
      ∑ b ∈ outerShell R, condLaw5 β v (BigT (s := s) b θS) := by
  set E := extR (s := s) R ⁻¹' (RShell (s := s) v R θS)ᶜ with hEdef
  set U := ⋃ b ∈ outerShell R, BigT (s := s) b θS with hUdef
  have hE : MeasurableSet E := measurable_extR R (measurableSet_RShell v R θS).compl
  have hU : MeasurableSet U := Finset.measurableSet_biUnion _ fun b _ => measurableSet_bigT b θS
  refine le_trans ?_ (measure_biUnion_finset_le _ _)
  rw [← lintegral_indicator_one hE, ← lintegral_indicator_one hU,
    condLaw5_DLR_region β v R _ (measurable_one.indicator hE),
    condLaw5_DLR_region β v R _ (measurable_one.indicator hU)]
  refine lintegral_mono fun W => lintegral_mono fun a => ?_
  by_cases hW : extR R W ∈ RShell v R θS
  · have : mergeR v R a (extR R W) ∉ E := by
      simp only [hEdef, Set.mem_preimage, extR_mergeR, Set.mem_compl_iff, not_not]; exact hW
    rw [Set.indicator_of_notMem this]; exact zero_le
  · obtain ⟨b, hb, hmem⟩ := mergeR_mem_bigT_of_not_RShell v R θS a hW
    have : mergeR v R a (extR R W) ∈ U := Set.mem_biUnion hb hmem
    rw [Set.indicator_of_mem this]
    exact Set.indicator_le_self' (fun _ _ => zero_le) _

/-- **THE TWO-THRESHOLD REGION BOUND.**  For every nonempty `R`, collar-small `v`, every `N`:
`P_v(every q ∈ R has T_q > θ_L) ≤ ρ(β,κ,θ_L,θ_S)^{|R|} + Σ_{b ∈ outerShell R} P_v(T_b > θ_S)`. -/
theorem condLaw5_allBad_le (hs : 2 ≤ s) (hd : 1 ≤ d) {β κ θL θS : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ)
    {R : Finset (Block d N)} (hR : R.Nonempty) {v : Block d N × Fin d → SU2}
    (hv : ∀ q ∈ R, MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v) :
    condLaw5 β v (⋂ q ∈ R, BigT (s := s) q θL) ≤
      ENNReal.ofReal (regionRate d s β κ θL θS ^ R.card) +
        ∑ b ∈ outerShell R, condLaw5 β v (BigT (s := s) b θS) := by
  set A := ⋂ q ∈ R, BigT (s := s) q θL
  set B := extR (s := s) R ⁻¹' RShell v R θS
  have hsplit : A ⊆ (A ∩ B) ∪ extR R ⁻¹' (RShell (s := s) v R θS)ᶜ := by
    intro W hW
    by_cases hB : W ∈ B
    · exact Or.inl ⟨hW, hB⟩
    · exact Or.inr hB
  refine (measure_mono hsplit).trans ((measure_union_le _ _).trans ?_)
  gcongr
  · refine (condLaw5_allBad_RShell_le hs hd hβ hκ hR hv).trans ?_
    calc ENNReal.ofReal (regionRate d s β κ θL θS ^ R.card) * condLaw5 β v B
        ≤ ENNReal.ofReal (regionRate d s β κ θL θS ^ R.card) * 1 := by gcongr; exact prob_le_one
      _ = _ := mul_one _
  · exact condLaw5_RShell_compl_le β v R θS

/-! ### Non-vacuity -/

theorem mergeR_ext (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) (a : RL d s N R → SU2)
    (e : XL d s N R → SU2) (c : XL d s N R) : mergeR v R a e c.1.1.1 = e c := by
  have := congrFun (extR_mergeR v R a e) c
  simpa [extR] using this

/-- The real log density of the exact regional Wilson specification relative to product Haar. -/
noncomputable def specKRLogDensity (β : ℝ) (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (e : XL d s N R → SU2) (a : RL d s N R → SU2) : ℝ :=
  -(β * wilsonDev (mergeR v R a e)) - Real.log (specZR β v R e).toReal

private theorem ofReal_exp_specKRLogDensity_eq (β : ℝ) (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (e : XL d s N R → SU2) (a : RL d s N R → SU2) :
    ENNReal.ofReal (Real.exp (specKRLogDensity β v R e a)) =
      (specZR β v R e)⁻¹ * boltz β (mergeR v R a e) := by
  let Z := specZR β v R e
  have hZ := specZR_ne β v R e
  have hz : 0 < Z.toReal := ENNReal.toReal_pos hZ.1 hZ.2
  unfold specKRLogDensity boltz
  change ENNReal.ofReal (Real.exp (-(β * wilsonDev (mergeR v R a e)) - Real.log Z.toReal)) = _
  rw [Real.exp_sub, div_eq_mul_inv, Real.exp_log hz,
    ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_inv_of_pos hz,
    ENNReal.ofReal_toReal hZ.2, mul_comm]

theorem specKR_eq_withDensity_exp_logDensity (β : ℝ) (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (e : XL d s N R → SU2) :
    specKR β v R e = (prodHaar (RL d s N R)).withDensity
      (fun a => ENNReal.ofReal (Real.exp (specKRLogDensity β v R e a))) := by
  simp_rw [ofReal_exp_specKRLogDensity_eq]
  unfold specKR
  exact (withDensity_smul _ (measurable_boltz_mergeR β v R e)).symm

/-- A ratio of filling likelihoods cancels the regional normalizer and every plaquette
outside the touching region, at any fixed exterior. -/
theorem specKRLogDensity_sub_eq_beta_TR_sub (β : ℝ) (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (e : XL d s N R → SU2)
    (a b : RL d s N R → SU2) :
    specKRLogDensity β v R e a - specKRLogDensity β v R e b =
      -(β * TR R (mergeR v R a e) - β * TR R (mergeR v R b e)) := by
  unfold specKRLogDensity
  rw [wilsonDev_splitR, wilsonDev_splitR, FR_mergeR v R a b e]
  ring

/-- Chart values on the active free links of a region. -/
noncomputable def regionalChartFilling (β : ℝ) (R : Finset (Block d N))
    (y : FreeIdx d s N → ℝ) : RL d s N R → SU2 :=
  fun c => fineCfg β (ext0 y) c.1.1.1

/-- Chart values on the frozen free links of a region. -/
noncomputable def regionalChartExterior (β : ℝ) (R : Finset (Block d N))
    (y : FreeIdx d s N → ℝ) : XL d s N R → SU2 :=
  fun c => fineCfg β (ext0 y) c.1.1.1

private theorem fineCfg_ext0_eq_one_of_not_free (β : ℝ) (y : FreeIdx d s N → ℝ)
    (l : Link d s N) (h : ¬ IsFree l) :
    fineCfg β (ext0 y) l = 1 := by
  have hz : (fun i : Fin 3 => 1 / Real.sqrt β * ((s : ℝ) * ext0 y (l, i))) = 0 := by
    funext i
    simp [ext0, h]
  rw [fineCfg_apply, hz, chartQ_zero]
  rfl

theorem mergeR_regionalChartFilling_exterior (β : ℝ) (R : Finset (Block d N))
    (y : FreeIdx d s N → ℝ) :
    mergeR (fun _ => 1) R (regionalChartFilling β R y) (regionalChartExterior β R y) =
      fineCfg β (ext0 y) := by
  funext l
  by_cases ht : IsTree l
  · rw [mergeR_tree _ _ _ _ ht, fineCfg_ext0_eq_one_of_not_free β y l (fun hf => hf.1 ht)]
  by_cases hx : IsAx l
  · obtain ⟨q, rfl⟩ := hx
    rw [mergeR_axLink, fineCfg_ext0_eq_one_of_not_free β y _ (fun hf => hf.2 ⟨q, rfl⟩)]
  by_cases hR : blk l.1 ∈ R
  · let c : RL d s N R := ⟨⟨⟨l, ht⟩, hx⟩, hR⟩
    change mergeR (fun _ => 1) R (regionalChartFilling β R y) (regionalChartExterior β R y) c.1.1.1 = _
    rw [mergeR_block]
    rfl
  · let c : XL d s N R := ⟨⟨⟨l, ht⟩, hx⟩, hR⟩
    change mergeR (fun _ => 1) R (regionalChartFilling β R y) (regionalChartExterior β R y) c.1.1.1 = _
    rw [mergeR_ext]
    rfl


/-- The touching Wilson action has a global chordal variation bound for
any fillings. Only plaquettes incident to the changed links contribute. -/
theorem abs_TR_sub_le_of_link_changes (R : Finset (Block d N))
    (E : Finset (Link d s N)) (U V : Link d s N → SU2)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hOff : ∀ l ∉ E, U l = V l) (hClose : ∀ l, qd (U l) (V l) ≤ κ) :
    |TR R U - TR R V| ≤ (4 * κ) * (4 * d * E.card) := by
  have hOne (U V : Link d s N → SU2)
      (hOff : ∀ l ∉ E, U l = V l) (hClose : ∀ l, qd (U l) (V l) ≤ κ) :
      TR R U - TR R V ≤ (4 * κ) * (4 * d * E.card) := by
    let P (W : Link d s N → SU2) (x : Site d s N) (μ ν : Fin d) :=
      if TchR R x μ ν then (if μ < ν then 1 - SU2.halfTr (plaqT W x μ ν) else 0) else 0
    have hP (x : Site d s N) (μ ν : Fin d) : P U x μ ν - P V x μ ν ≤ 4 * κ := by
      by_cases hT : TchR R x μ ν <;> by_cases hμν : μ < ν
      · simp only [P, if_pos hT, if_pos hμν, SU2.halfTr]
        have hTr := (abs_le.mp (abs_a0_sub_le (plaqT V x μ ν) (plaqT U x μ ν))).2
        rw [qd_comm] at hTr
        linarith [MathIR.YM.BalabanStage11.qd_plaqT_le U V hClose x μ ν]
      · simpa [P, hT, hμν] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hκ
      · simpa [P, hT] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hκ
      · simpa [P, hT] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hκ
    have h0 (x : Site d s N) (μ ν : Fin d) (hFar : ∀ k, linkPos x μ ν k ∉ E) :
        P U x μ ν - P V x μ ν = 0 := by
      simp only [P, plaqT_congr U V x μ ν (fun k => hOff _ (hFar k)), sub_self]
    simp only [TR, ← Finset.sum_sub_distrib]
    exact sum_touch_le E (fun x μ ν => P U x μ ν - P V x μ ν) (by positivity) hP h0
  have hSymm := hOne V U (fun l h => (hOff l h).symm)
    (fun l => by rw [qd_comm]; exact hClose l)
  exact abs_le.mpr ⟨by linarith only [hSymm], hOne U V hOff hClose⟩

private theorem mergeR_eq_or_exterior (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (a : RL d s N R → SU2) (e e' : XL d s N R → SU2) (l : Link d s N) :
    mergeR v R a e l = mergeR v R a e' l ∨
      ∃ c : XL d s N R, c.1.1.1 = l ∧ mergeR v R a e l = e c ∧ mergeR v R a e' l = e' c := by
  by_cases hAx : IsAx l
  · obtain ⟨qμ, rfl⟩ := hAx
    exact Or.inl ((mergeR_axLink v R a e qμ).trans (mergeR_axLink v R a e' qμ).symm)
  by_cases hTree : IsTree l
  · exact Or.inl ((mergeR_tree v R a e hTree).trans (mergeR_tree v R a e' hTree).symm)
  let c : FL d s N := ⟨⟨l, hTree⟩, hAx⟩
  by_cases hR : blk l.1 ∈ R
  · exact Or.inl ((mergeR_block v R a e ⟨c, hR⟩).trans (mergeR_block v R a e' ⟨c, hR⟩).symm)
  · exact Or.inr ⟨⟨c, hR⟩, rfl, mergeR_ext v R a e ⟨c, hR⟩, mergeR_ext v R a e' ⟨c, hR⟩⟩

/-- The full, normalized Wilson log likelihood has bounded oscillation when
frozen links change, without restricting the active filling to a chart. -/
theorem abs_specKRLogDensity_exterior_log_ratio_osc_le
    {β : ℝ} (hβ : 0 ≤ β) (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (E : Finset (Link d s N)) (e e' : XL d s N R → SU2)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hOff : ∀ c : XL d s N R, c.1.1.1 ∉ E → e' c = e c)
    (hClose : ∀ c : XL d s N R, qd (e' c) (e c) ≤ κ)
    (a b : RL d s N R → SU2) :
    |(specKRLogDensity β v R e' a - specKRLogDensity β v R e a) -
      (specKRLogDensity β v R e' b - specKRLogDensity β v R e b)| ≤
      2 * β * ((4 * κ) * (4 * d * E.card)) := by
  have hTR (a : RL d s N R → SU2) :
      |TR R (mergeR v R a e') - TR R (mergeR v R a e)| ≤ (4 * κ) * (4 * d * E.card) := by
    refine abs_TR_sub_le_of_link_changes R E _ _ hκ ?_ ?_
    · intro l hl
      rcases mergeR_eq_or_exterior v R a e' e l with h | ⟨c, hc, h₁, h₂⟩
      · exact h
      · rw [h₁, h₂]
        exact hOff c (by rwa [hc])
    · intro l
      rcases mergeR_eq_or_exterior v R a e' e l with h | ⟨c, _, h₁, h₂⟩
      · rw [h, qd_self]
        exact hκ
      · rw [h₁, h₂]
        exact hClose c
  rw [show (specKRLogDensity β v R e' a - specKRLogDensity β v R e a) -
      (specKRLogDensity β v R e' b - specKRLogDensity β v R e b) =
      (specKRLogDensity β v R e' a - specKRLogDensity β v R e' b) -
        (specKRLogDensity β v R e a - specKRLogDensity β v R e b) by ring,
    specKRLogDensity_sub_eq_beta_TR_sub, specKRLogDensity_sub_eq_beta_TR_sub]
  rw [show -(β * TR R (mergeR v R a e') - β * TR R (mergeR v R b e')) -
      -(β * TR R (mergeR v R a e) - β * TR R (mergeR v R b e)) =
      -(β * ((TR R (mergeR v R a e') - TR R (mergeR v R a e)) -
        (TR R (mergeR v R b e') - TR R (mergeR v R b e)))) by ring,
    abs_neg, abs_mul, abs_of_nonneg hβ]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hTR a) (hTR b))) hβ).trans_eq ?_
  ring

#print axioms abs_TR_sub_le_of_link_changes
#print axioms abs_specKRLogDensity_exterior_log_ratio_osc_le

theorem regionalChartExterior_eq_of_agree (β : ℝ) (R : Finset (Block d N))
    (y z : FreeIdx d s N → ℝ)
    (hExt : ∀ k : FreeIdx d s N, blk k.1.1.1 ∉ R → y k = z k) :
    regionalChartExterior β R y = regionalChartExterior β R z := by
  funext c
  apply fineCfg_congr
  intro i
  simp only [ext0]
  split
  · exact hExt _ c.2
  · rfl

theorem regionalChartFilling_eq_of_agree (β : ℝ) (R : Finset (Block d N))
    (y z : FreeIdx d s N → ℝ)
    (hIn : ∀ k : FreeIdx d s N, blk k.1.1.1 ∈ R → y k = z k) :
    regionalChartFilling β R y = regionalChartFilling β R z := by
  funext c
  apply fineCfg_congr
  intro i
  simp only [ext0]
  split
  · exact hIn _ c.2
  · rfl

/-- For two fillings sharing the frozen chart coordinates, the change of
their exact regional Wilson log likelihood ratio is controlled by the
mixed axial precision row, with a displacement-proportional error. -/
theorem abs_specKRLogDensity_step_add_axialK_le (hs : 2 ≤ s)
    {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β)
    (R : Finset (Block d N)) (y z : FreeIdx d s N → ℝ) (j : FreeIdx d s N)
    (hExt : ∀ k : FreeIdx d s N, blk k.1.1.1 ∉ R → y k = z k) (hj : blk j.1.1.1 ∉ R)
    (u v : ℝ) (hu : |u| ≤ p) (hv : |v| ≤ p)
    (hy : ∀ x μ ν, TchR R x μ ν → μ < ν → (∃ k, linkPos x μ ν k = j.1.1) →
      ∀ k r, |ext0 y (linkPos x μ ν k, r)| ≤ p)
    (hz : ∀ x μ ν, TchR R x μ ν → μ < ν → (∃ k, linkPos x μ ν k = j.1.1) →
      ∀ k r, |ext0 z (linkPos x μ ν k, r)| ≤ p) :
    let e (t : ℝ) := regionalChartExterior β R (Function.update y j t)
    let a := regionalChartFilling β R y
    let b := regionalChartFilling β R z
    let F (t : ℝ) := specKRLogDensity β (fun _ => 1) R (e t) a -
      specKRLogDensity β (fun _ => 1) R (e t) b
    |F u - F v + (axialK *ᵥ (y - z)) j * (u - v)| ≤
      (96 * (d : ℝ) * (s : ℝ) ^ 3 * p ^ 2 / Real.sqrt β) * |u - v| := by
  classical
  let e (t : ℝ) := regionalChartExterior β R (Function.update y j t)
  let F (t : ℝ) := specKRLogDensity β (fun _ => 1) R (e t) (regionalChartFilling β R y) -
    specKRLogDensity β (fun _ => 1) R (e t) (regionalChartFilling β R z)
  let A (t : ℝ) := β * TR R (fineCfg β (ext0 (Function.update y j t))) -
    β * TR R (fineCfg β (ext0 (Function.update z j t)))
  have hFill (w : FreeIdx d s N → ℝ) (t : ℝ) :
      regionalChartFilling β R (Function.update w j t) = regionalChartFilling β R w := by
    refine regionalChartFilling_eq_of_agree β R _ _ fun k hk => ?_
    have hkne : k ≠ j := fun he => hj (by simpa only [he] using hk)
    exact Function.update_of_ne hkne _ _
  have hExterior (t : ℝ) :
      e t = regionalChartExterior β R (Function.update z j t) := by
    refine regionalChartExterior_eq_of_agree β R _ _ fun k hk => ?_
    by_cases he : k = j
    · subst k
      simp
    · simp [Function.update_of_ne he, hExt k hk]
  have hF (t : ℝ) : F t = -A t := by
    unfold F A
    rw [specKRLogDensity_sub_eq_beta_TR_sub, ← hFill y t]
    change -(β * TR R (mergeR (fun _ => 1) R (regionalChartFilling β R (Function.update y j t)) (e t)) -
      β * TR R (mergeR (fun _ => 1) R (regionalChartFilling β R z) (e t))) = _
    rw [show mergeR (fun _ => 1) R (regionalChartFilling β R (Function.update y j t)) (e t) =
      fineCfg β (ext0 (Function.update y j t)) from mergeR_regionalChartFilling_exterior β R _]
    rw [hExterior t, ← hFill z t, mergeR_regionalChartFilling_exterior]
  change |F u - F v + (axialK *ᵥ (y - z)) j * (u - v)| ≤ _
  rw [hF, hF, show -A u - -A v + (axialK *ᵥ (y - z)) j * (u - v) =
    -(A u - A v - (axialK *ᵥ (y - z)) j * (u - v)) by ring, abs_neg]
  exact abs_centered_TR_free_step_sub_axialK_le hs hβ hp hpβ R y z j hExt hj u v hu hv hy hz

/-- The product upper-hemisphere chart of the free filling coordinates. -/
def upperGnomonicChart {ι : Type*} : Set (ι → SU2) := {a | ∀ j, 0 < (a j).a0}

theorem measurableSet_upperGnomonicChart {ι : Type*} [Finite ι] :
    MeasurableSet (upperGnomonicChart (ι := ι)) := by
  have h : upperGnomonicChart (ι := ι) = ⋂ j : ι, {a : ι → SU2 | 0 < (a j).a0} := by ext; simp [upperGnomonicChart]
  rw [h]
  exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const
    (SU2.measurable_a0.comp (measurable_pi_apply j))

private theorem liftAll_mem_upperGnomonicChart_iff {ι : Type*} (σ : ι → Bool) (v : ι → Fin 3 → ℝ) :
    liftAll σ v ∈ upperGnomonicChart ↔ σ = fun _ => true := by
  have hChart (w : Fin 3 → ℝ) : 0 < (chartQ w).a0 := by
    change 0 < 1 / Real.sqrt (1 + ∑ i, w i ^ 2)
    positivity
  have hLift (j : ι) : 0 < (liftAll σ v j).a0 ↔ σ j = true := by
    cases h : σ j
    · simp only [liftAll, lift, h, Bool.false_eq_true, if_false, negQ]
      exact ⟨fun h₀ => (not_lt_of_ge (neg_nonpos.mpr (hChart _).le)) h₀, False.elim⟩
    · simp [liftAll, lift, h, hChart]
  change (∀ j, 0 < (liftAll σ v j).a0) ↔ _
  simp only [hLift]
  exact ⟨funext, fun h j => congrFun h j⟩

/-- On the upper chart only the all-positive term in the product Haar fold contributes. -/
private theorem lintegral_pi_su2Haar_upperGnomonicChart {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → SU2) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ a in upperGnomonicChart, f a ∂Measure.pi (fun _ : ι => su2Haar) =
      ∫⁻ v, f (fun j => chartQ (v j)) * gnomDensPi v := by
  rw [← lintegral_indicator measurableSet_upperGnomonicChart,
    lintegral_pi_su2Haar_chart _ (hf.indicator measurableSet_upperGnomonicChart)]
  apply lintegral_congr
  intro v
  congr 1
  rw [Finset.sum_eq_single (fun _ : ι => true)]
  · rw [Set.indicator_of_mem ((liftAll_mem_upperGnomonicChart_iff _ _).mpr rfl)]
    rfl
  · intro σ _ hσ
    rw [Set.indicator_of_notMem (fun h => hσ ((liftAll_mem_upperGnomonicChart_iff _ _).mp h))]
  · simp

/-- The exact Wilson law on the all-upper regional chart has the physical
Boltzmann density times the product gnomonic Haar factor. Its normalizer
is still the full regional Wilson partition, including the other lifts. -/
theorem lintegral_specKR_upperGnomonicChart (β : ℝ) (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (e : XL d s N R → SU2)
    (f : (RL d s N R → SU2) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ a in upperGnomonicChart, f a ∂specKR β v R e =
      (specZR β v R e)⁻¹ *
        ∫⁻ w, (boltz β (mergeR v R (fun j => chartQ (w j)) e) *
          f (fun j => chartQ (w j))) * gnomDensPi w := by
  classical
  let U : Set (RL d s N R → SU2) := upperGnomonicChart
  have hU : MeasurableSet U := measurableSet_upperGnomonicChart
  have hF : Measurable (U.indicator f) := hf.indicator hU
  have hW := measurable_boltz_mergeR β v R e
  change (∫⁻ a in U, f a ∂specKR β v R e) = _
  rw [← lintegral_indicator hU, lintegral_specKR β v R e _ hF]
  congr 1
  have he (a : RL d s N R → SU2) :
      boltz β (mergeR v R a e) * U.indicator f a =
        U.indicator (fun x => boltz β (mergeR v R x e) * f x) a := by
    by_cases h : a ∈ U <;> simp [h]
  simp_rw [he]
  rw [lintegral_indicator hU]
  exact lintegral_pi_su2Haar_upperGnomonicChart _ (hW.mul hf)

/-- The exact regional Wilson subprobability in upper-hemisphere chart coordinates. -/
noncomputable def specKRUpperChartMeasure (β : ℝ) (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (e : XL d s N R → SU2) : Measure (RL d s N R → Fin 3 → ℝ) :=
  (specZR β v R e)⁻¹ • volume.withDensity fun w =>
    boltz β (mergeR v R (fun j => chartQ (w j)) e) * gnomDensPi w

/-- Pushing the chart measure forward recovers the restriction of the very
same exact regional Wilson law to the upper hemisphere on every free link. -/
theorem map_specKRUpperChartMeasure (β : ℝ) (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (e : XL d s N R → SU2) :
    (specKRUpperChartMeasure β v R e).map (fun w j => chartQ (w j)) =
      (specKR β v R e).restrict upperGnomonicChart := by
  let chart (w : RL d s N R → Fin 3 → ℝ) (j : RL d s N R) := chartQ (w j)
  have hChart : Measurable chart := measurable_liftAll (fun _ => true)
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply hChart hS, specKRUpperChartMeasure, Measure.smul_apply, smul_eq_mul]
  rw [withDensity_apply _ (hChart hS), ← lintegral_indicator_one hS]
  let P := S.indicator (fun _ : RL d s N R → SU2 => (1 : ℝ≥0∞))
  have hP : Measurable P := measurable_const.indicator hS
  change _ = ∫⁻ a in upperGnomonicChart, P a ∂specKR β v R e
  rw [lintegral_specKR_upperGnomonicChart β v R e P hP]
  congr 1
  rw [← lintegral_indicator (hChart hS)]
  refine lintegral_congr fun w => ?_
  by_cases h : chart w ∈ S <;> simp [P, chart] at h ⊢ <;> simp [h]

private theorem log_gnomDens_zero_sub (w : Fin 3 → ℝ) :
    Real.log (gnomDens 0) - Real.log (gnomDens w) =
      2 * Real.log (1 + ∑ i : Fin 3, w i ^ 2) := by
  have hpi : (0 : ℝ) < 2 * Real.pi ^ 2 := by positivity
  have hw : 0 < 1 + ∑ i : Fin 3, w i ^ 2 := by positivity
  unfold gnomDens
  simp only [Pi.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero, add_zero,
    one_pow, inv_one, mul_one]
  rw [Real.log_mul (inv_ne_zero hpi.ne') (inv_ne_zero (pow_ne_zero _ hw.ne'))]
  simp only [Real.log_inv, Real.log_pow, Nat.cast_ofNat]
  ring

/-- The exact product Haar log-Jacobian loss on a gnomonic box is bounded
by six times the number of charted links times the squared radius. -/
theorem log_gnomDensPi_zero_sub_bounds {ι : Type*} [Fintype ι]
    (w : ι → Fin 3 → ℝ) {η : ℝ} (hw : ∀ j i, |w j i| ≤ η) :
    let L := Real.log ((gnomDensPi (0 : ι → Fin 3 → ℝ)).toReal) - Real.log (gnomDensPi w).toReal
    0 ≤ L ∧ L ≤ 6 * (Fintype.card ι : ℝ) * η ^ 2 := by
  have hP (w' : ι → Fin 3 → ℝ) : Real.log (gnomDensPi w').toReal =
      ∑ j, Real.log (gnomDens (w' j)) := by
    unfold gnomDensPi
    rw [ENNReal.toReal_prod]
    simp_rw [ENNReal.toReal_ofReal (gnomDens_pos _).le]
    exact Real.log_prod (fun j _ => (gnomDens_pos (w' j)).ne')
  dsimp only
  rw [hP, hP, ← Finset.sum_sub_distrib]
  simp only [Pi.zero_apply, log_gnomDens_zero_sub]
  have h₀ (j : ι) : 0 ≤ ∑ i : Fin 3, w j i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₁ (j : ι) : 0 ≤ Real.log (1 + ∑ i : Fin 3, w j i ^ 2) :=
    Real.log_nonneg (le_add_of_nonneg_right (h₀ j))
  have hb (j : ι) : Real.log (1 + ∑ i : Fin 3, w j i ^ 2) ≤ 3 * η ^ 2 := by
    have hx : 0 < 1 + ∑ i : Fin 3, w j i ^ 2 := by linarith only [h₀ j]
    have h := Real.log_le_sub_one_of_pos hx
    linarith only [h, MathIR.YM.BalabanStage6.sumsq_le (hw j)]
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (by norm_num) (h₁ j)
  · calc
      _ ≤ ∑ _j : ι, 6 * η ^ 2 :=
        Finset.sum_le_sum fun j _ => by linarith only [hb j]
      _ = _ := by simp [nsmul_eq_mul]; ring

/-- The log density in the product upper chart, including the exact Haar Jacobian. -/
noncomputable def specKRUpperChartLogDensity (β : ℝ) (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (e : XL d s N R → SU2)
    (w : RL d s N R → Fin 3 → ℝ) : ℝ :=
  specKRLogDensity β v R e (fun j => chartQ (w j)) + Real.log (gnomDensPi w).toReal

/-- The upper-chart expression is the log density of the exact chart subprobability
relative to product Lebesgue measure. -/
theorem specKRUpperChartMeasure_eq_withDensity_exp_logDensity (β : ℝ)
    (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) (e : XL d s N R → SU2) :
    specKRUpperChartMeasure β v R e =
      volume.withDensity (fun w => ENNReal.ofReal (Real.exp (specKRUpperChartLogDensity β v R e w))) := by
  let chart (w : RL d s N R → Fin 3 → ℝ) (j : RL d s N R) := chartQ (w j)
  have hChart : Measurable chart := measurable_liftAll (fun _ => true)
  have hm : Measurable (fun w => boltz β (mergeR v R (chart w) e) * gnomDensPi w) :=
    ((measurable_boltz_mergeR β v R e).comp hChart).mul measurable_gnomDensPi
  unfold specKRUpperChartMeasure
  rw [← withDensity_smul _ hm]
  congr 1
  funext w
  have hJtop : gnomDensPi w ≠ ⊤ := ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  have hJzero : gnomDensPi w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ =>
    (ENNReal.ofReal_pos.mpr (gnomDens_pos (w j))).ne'
  have hJpos := ENNReal.toReal_pos hJzero hJtop
  unfold specKRUpperChartLogDensity
  rw [Real.exp_add, Real.exp_log hJpos, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_toReal hJtop, ofReal_exp_specKRLogDensity_eq, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- The regional upper-chart log density ratio is approximated by the
difference of the full axial quadratic energies at the same frozen chart.
The Jacobian correction counts only the free charted links of the region. -/
theorem abs_specKRUpperChartLogDensity_sub_add_axialK_le
    {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β)
    (R : Finset (Block d N)) (y z : FreeIdx d s N → ℝ)
    (hy : ∀ q, |ext0 y q| ≤ p) (hz : ∀ q, |ext0 z q| ≤ p)
    (hExt : ∀ k : FreeIdx d s N, blk k.1.1.1 ∉ R → y k = z k) :
    let w (u : FreeIdx d s N → ℝ) (c : RL d s N R) (i : Fin 3) :=
      1 / Real.sqrt β * ((s : ℝ) * ext0 u (c.1.1.1, i))
    let e := regionalChartExterior β R y
    |specKRUpperChartLogDensity β (fun _ => 1) R e (w y) -
      specKRUpperChartLogDensity β (fun _ => 1) R e (w z) +
      ((y ⬝ᵥ (axialK *ᵥ y)) / 2 - (z ⬝ᵥ (axialK *ᵥ z)) / 2)| ≤
      84 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) * (4 * d * Fintype.card (RL d s N R)) +
        6 * (Fintype.card (RL d s N R) : ℝ) * ((s : ℝ) * p / Real.sqrt β) ^ 2 := by
  let w (u : FreeIdx d s N → ℝ) (c : RL d s N R) (i : Fin 3) :=
    1 / Real.sqrt β * ((s : ℝ) * ext0 u (c.1.1.1, i))
  let e := regionalChartExterior β R y
  let J (v : RL d s N R → Fin 3 → ℝ) := Real.log (gnomDensPi v).toReal
  let η := (s : ℝ) * p / Real.sqrt β
  let A (u : FreeIdx d s N → ℝ) := β * TR R (fineCfg β (ext0 u))
  let Q (u : FreeIdx d s N → ℝ) := (u ⬝ᵥ (axialK *ᵥ u)) / 2
  have hCap (u : FreeIdx d s N → ℝ) (hu : ∀ q, |ext0 u q| ≤ p) (c : RL d s N R) (i : Fin 3) :
      |w u c i| ≤ η := by
    simp only [w, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s : ℝ)),
      abs_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt β)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hu _) (by positivity))
      (by positivity)).trans_eq ?_
    dsimp only [η]
    ring
  have hJ : |J (w y) - J (w z)| ≤ 6 * (Fintype.card (RL d s N R) : ℝ) * η ^ 2 := by
    have h₁ := log_gnomDensPi_zero_sub_bounds (w y) (hCap y hy)
    have h₂ := log_gnomDensPi_zero_sub_bounds (w z) (hCap z hz)
    change 0 ≤ J 0 - J (w y) ∧ J 0 - J (w y) ≤ _ at h₁
    change 0 ≤ J 0 - J (w z) ∧ J 0 - J (w z) ≤ _ at h₂
    exact abs_le.mpr ⟨by linarith only [h₁.2, h₂.1], by linarith only [h₁.1, h₂.2]⟩
  have hFill (u : FreeIdx d s N → ℝ) :
      (fun c => chartQ (w u c)) = regionalChartFilling β R u := by
    funext c
    exact (fineCfg_apply β (ext0 u) c.1.1.1).symm
  have hA : |(A y - A z) - (Q y - Q z)| ≤
      84 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) * (4 * d * Fintype.card (RL d s N R)) := by
    have h := abs_beta_TR_diff_sub_axialK_diff_le hβ hp hpβ R
      (fineCfg β (ext0 y)) (fineCfg β (ext0 z)) y z hy hz hExt
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    refine h.trans_eq' ?_
    dsimp only [A, Q]
    congr 1
    ring
  have hLaw :
      specKRLogDensity β (fun _ => 1) R e (regionalChartFilling β R y) -
        specKRLogDensity β (fun _ => 1) R e (regionalChartFilling β R z) = -(A y - A z) := by
    rw [specKRLogDensity_sub_eq_beta_TR_sub]
    change -(β * TR R (mergeR (fun _ => 1) R (regionalChartFilling β R y) (regionalChartExterior β R y)) -
      β * TR R (mergeR (fun _ => 1) R (regionalChartFilling β R z) (regionalChartExterior β R y))) = _
    rw [mergeR_regionalChartFilling_exterior, regionalChartExterior_eq_of_agree β R y z hExt,
      mergeR_regionalChartFilling_exterior]
  change |specKRUpperChartLogDensity β (fun _ => 1) R e (w y) -
    specKRUpperChartLogDensity β (fun _ => 1) R e (w z) + (Q y - Q z)| ≤ _
  unfold specKRUpperChartLogDensity
  rw [hFill y, hFill z]
  have he :
      specKRLogDensity β (fun _ => 1) R e (regionalChartFilling β R y) +
        J (w y) - (specKRLogDensity β (fun _ => 1) R e (regionalChartFilling β R z) + J (w z)) +
        (Q y - Q z) = -((A y - A z) - (Q y - Q z)) + (J (w y) - J (w z)) := by
    linarith only [hLaw]
  change |specKRLogDensity β (fun _ => 1) R e (regionalChartFilling β R y) +
    J (w y) - (specKRLogDensity β (fun _ => 1) R e (regionalChartFilling β R z) + J (w z)) +
    (Q y - Q z)| ≤ _
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (by simpa only [abs_neg] using hA) hJ)

/-- Free axial coordinates over the active links of the chosen region. -/
abbrev RegionalFreeCoord (R : Finset (Block d N)) :=
  {i : FreeIdx d s N // blk i.1.1.1 ∈ R}

/-- Regroup the active coordinates by free link and color. -/
def regionalFreeCoordEquiv (R : Finset (Block d N)) : RegionalFreeCoord (s := s) R ≃ RL d s N R × Fin 3 where
  toFun i := (⟨⟨⟨i.1.1.1, i.1.2.1⟩, i.1.2.2⟩, i.2⟩, i.1.1.2)
  invFun c := ⟨⟨(c.1.1.1.1, c.2), ⟨c.1.1.1.2, c.1.1.2⟩⟩, c.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The regional Euclidean coordinates regrouped per free link. -/
noncomputable def regionalChartEquiv (R : Finset (Block d N)) :
    EuclideanSpace ℝ (RegionalFreeCoord (s := s) R) ≃ᵐ (RL d s N R → Fin 3 → ℝ) :=
  ((MeasurableEquiv.toLp 2 (RegionalFreeCoord (s := s) R → ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (regionalFreeCoordEquiv R))).trans
    (MeasurableEquiv.curry _ _ ℝ)

theorem regionalChartEquiv_apply (R : Finset (Block d N))
    (y : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)) (c : RL d s N R) (i : Fin 3) :
    regionalChartEquiv R y c i = y.ofLp ((regionalFreeCoordEquiv R).symm (c, i)) := by
  simp only [regionalChartEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_curry,
    Function.curry_apply]
  rw [MeasurableEquiv.coe_piCongrLeft]
  rw [← Equiv.apply_symm_apply (regionalFreeCoordEquiv R) (c, i), Equiv.piCongrLeft_apply_apply]
  rfl

theorem measurePreserving_regionalChartEquiv (R : Finset (Block d N)) :
    MeasurePreserving (regionalChartEquiv (s := s) R) volume volume :=
  (measurePreserving_curry _ _).comp
    ((volume_measurePreserving_piCongrLeft (fun _ => ℝ) (regionalFreeCoordEquiv R)).comp
      (PiLp.volume_preserving_ofLp _))

private theorem map_withDensity_regionalChart_rescale (R : Finset (Block d N)) {τ : ℝ} (hτ : 0 < τ)
    (h : (RL d s N R → Fin 3 → ℝ) → ℝ≥0∞) (hh : Measurable h) :
    (volume.withDensity h).map (fun w => τ⁻¹ • (regionalChartEquiv R).symm w) =
      volume.withDensity (fun y =>
        ENNReal.ofReal (τ ^ Fintype.card (RegionalFreeCoord (s := s) R)) *
          h (regionalChartEquiv R (τ • y))) := by
  let J := regionalChartEquiv (s := s) R
  let E := EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)
  let C := ENNReal.ofReal (τ ^ Fintype.card (RegionalFreeCoord (s := s) R))
  let T (w : RL d s N R → Fin 3 → ℝ) : E := τ⁻¹ • J.symm w
  have hT : Measurable T := (measurable_const_smul τ⁻¹).comp J.symm.measurable
  refine Measure.ext fun S hS => ?_
  change Measure.map T (volume.withDensity h) S = (volume.withDensity (fun y => C * h (J (τ • y)))) S
  rw [Measure.map_apply hT hS, withDensity_apply _ (hT hS), withDensity_apply _ hS,
    ← lintegral_indicator (hT hS), ← lintegral_indicator hS]
  let K (y : E) : ℝ≥0∞ := S.indicator (fun y => h (J (τ • y))) y
  have hK : Measurable K := ((hh.comp J.measurable).comp (measurable_const_smul τ)).indicator hS
  have hComp (w : RL d s N R → Fin 3 → ℝ) : (T ⁻¹' S).indicator h w = K (T w) := by
    have hJT : J (τ • T w) = w := by
      dsimp only [T]
      rw [smul_smul, mul_inv_cancel₀ hτ.ne', one_smul, J.apply_symm_apply]
    change (T ⁻¹' S).indicator h w = S.indicator (fun y => h (J (τ • y))) (T w)
    by_cases hw : T w ∈ S
    · rw [Set.indicator_of_mem (show w ∈ T ⁻¹' S from hw), Set.indicator_of_mem hw, hJT]
    · rw [Set.indicator_of_notMem (show w ∉ T ⁻¹' S from hw), Set.indicator_of_notMem hw]
  simp_rw [hComp]
  have hvol : MeasurePreserving J (volume : Measure E) volume := measurePreserving_regionalChartEquiv R
  have hInt : (∫⁻ w, K (T w)) = ∫⁻ x : E, K (T (J x)) :=
    (hvol.lintegral_comp (hK.comp hT)).symm
  rw [hInt]
  have hSimpl (x : E) : T (J x) = τ⁻¹ • x := by simp [T]
  simp_rw [hSimpl]
  rw [lintegral_smul_euclid (inv_ne_zero hτ.ne') K hK]
  have hScale : ENNReal.ofReal |((τ⁻¹) ^ Fintype.card (RegionalFreeCoord (s := s) R))⁻¹| = C := by
    dsimp only [C]
    rw [inv_pow, inv_inv, abs_of_nonneg (pow_nonneg hτ.le _)]
  rw [hScale, ← lintegral_const_mul C hK]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ S <;> simp [K, hy]

/-- The very same upper-chart Wilson subprobability expressed in the
block-scaled Euclidean coordinates used by the principal Gaussian. -/
noncomputable def specKRBlockChartMeasure (β : ℝ) (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (e : XL d s N R → SU2) :
    Measure (EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)) :=
  (specKRUpperChartMeasure β v R e).map
    (fun w => (((s : ℝ) / Real.sqrt β)⁻¹) • (regionalChartEquiv R).symm w)

/-- The scale Jacobian is constant. In particular it cancels from every
same-exterior likelihood ratio on the common Gaussian chart. -/
theorem specKRBlockChartMeasure_eq_withDensity {β : ℝ} (hβ : 0 < β)
    (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) (e : XL d s N R → SU2) :
    let τ := (s : ℝ) / Real.sqrt β
    specKRBlockChartMeasure β v R e = volume.withDensity (fun y =>
      ENNReal.ofReal (τ ^ Fintype.card (RegionalFreeCoord (s := s) R)) *
        (specZR β v R e)⁻¹ *
          (boltz β (mergeR v R (fun j => chartQ (regionalChartEquiv R (τ • y) j)) e) *
          gnomDensPi (regionalChartEquiv R (τ • y)))) := by
  let τ := (s : ℝ) / Real.sqrt β
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hτ : 0 < τ := div_pos hs (Real.sqrt_pos.mpr hβ)
  let Q (w : RL d s N R → Fin 3 → ℝ) :=
    boltz β (mergeR v R (fun j => chartQ (w j)) e) * gnomDensPi w
  have hQ : Measurable Q :=
    ((measurable_boltz_mergeR β v R e).comp (measurable_liftAll (fun _ => true))).mul measurable_gnomDensPi
  dsimp only
  unfold specKRBlockChartMeasure specKRUpperChartMeasure
  have hQ' : Measurable ((specZR β v R e)⁻¹ • Q) :=
    measurable_const.smul hQ
  rw [← withDensity_smul _ hQ]
  rw [map_withDensity_regionalChart_rescale R hτ _ hQ']
  congr 1
  funext y
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rfl

/-- The active chart coordinates inserted into the full free vector with its frozen exterior. -/
noncomputable def regionalFullAxialField (R : Finset (Block d N)) (e : FreeIdx d s N → ℝ)
    (y : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)) : FreeIdx d s N → ℝ :=
  axialPrincipalZeroExtend (fun k => blk k.1.1.1 ∈ R) y.ofLp + e

/-- The real log density on block units includes the constant dilation Jacobian. -/
noncomputable def specKRBlockChartLogDensity (β : ℝ) (v : Block d N × Fin d → SU2)
    (R : Finset (Block d N)) (e : XL d s N R → SU2)
    (y : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)) : ℝ :=
  let τ := (s : ℝ) / Real.sqrt β
  Real.log (τ ^ Fintype.card (RegionalFreeCoord (s := s) R)) +
    specKRUpperChartLogDensity β v R e (regionalChartEquiv R (τ • y))

set_option maxHeartbeats 1200000 in
theorem specKRBlockChartMeasure_eq_withDensity_exp_logDensity {β : ℝ} (hβ : 0 < β)
    (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) (e : XL d s N R → SU2) :
    specKRBlockChartMeasure β v R e = volume.withDensity fun y =>
      ENNReal.ofReal (Real.exp (specKRBlockChartLogDensity β v R e y)) := by
  let τ := (s : ℝ) / Real.sqrt β
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hτ : 0 < τ := div_pos hs (Real.sqrt_pos.mpr hβ)
  have h := specKRBlockChartMeasure_eq_withDensity hβ v R e
  dsimp only at h
  rw [h]
  congr 1
  funext y
  have hJ : 0 < τ ^ Fintype.card (RegionalFreeCoord (s := s) R) := pow_pos hτ _
  let w := regionalChartEquiv R (τ • y)
  have hExp : ENNReal.ofReal (Real.exp (specKRUpperChartLogDensity β v R e w)) =
      (specZR β v R e)⁻¹ *
        (boltz β (mergeR v R (fun j => chartQ (w j)) e) * MathIR.YM.BalabanStage7.gnomDensPi w) := by
    -- Both densities are equal pointwise by the defining normalization and Haar product factor.
    unfold specKRUpperChartLogDensity specKRLogDensity
    have hZ := specZR_ne β v R e
    have hz := ENNReal.toReal_pos hZ.1 hZ.2
    have hWtop : MathIR.YM.BalabanStage7.gnomDensPi w ≠ ⊤ :=
      ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
    have hWzero : MathIR.YM.BalabanStage7.gnomDensPi w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ =>
      (ENNReal.ofReal_pos.mpr (MathIR.YM.BalabanStage7.gnomDens_pos (w j))).ne'
    have hW := ENNReal.toReal_pos hWzero hWtop
    rw [Real.exp_add, Real.exp_log hW, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal hWtop]
    unfold boltz
    rw [Real.exp_sub, div_eq_mul_inv, Real.exp_log hz, ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_inv_of_pos hz, ENNReal.ofReal_toReal hZ.2]
    ac_rfl
  change _ = ENNReal.ofReal (Real.exp
    (Real.log (τ ^ Fintype.card (RegionalFreeCoord (s := s) R)) + specKRUpperChartLogDensity β v R e w))
  rw [Real.exp_add, Real.exp_log hJ, ENNReal.ofReal_mul hJ.le, hExp]
  simp [mul_assoc, τ, w]

private theorem regionalChartEquiv_scaled_eq_fullAxialField (β : ℝ) (R : Finset (Block d N))
    (e : FreeIdx d s N → ℝ) (he : ∀ j : RegionalFreeCoord (s := s) R, e j.1 = 0)
    (y : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)) :
    regionalChartEquiv R (((s : ℝ) / Real.sqrt β) • y) =
      fun c i => (1 / Real.sqrt β) * ((s : ℝ) * ext0 (regionalFullAxialField R e y) (c.1.1.1, i)) := by
  funext c i
  rw [regionalChartEquiv_apply]
  let j := (regionalFreeCoordEquiv R).symm (c, i)
  change (((s : ℝ) / Real.sqrt β) • y.ofLp) j =
    (1 / Real.sqrt β) * ((s : ℝ) * ext0 (regionalFullAxialField R e y) j.1.1)
  have h : ext0 (regionalFullAxialField R e y) j.1.1 = y.ofLp j := by
    have hj := j.1.2
    simp only [ext0, dif_pos hj, regionalFullAxialField, Pi.add_apply, axialPrincipalZeroExtend,
      dif_pos j.2, he j, add_zero]
  rw [h]
  change ((s : ℝ) / Real.sqrt β) * y.ofLp j = _
  ring

private theorem regionalFullAxialField_agree_off (R : Finset (Block d N)) (e : FreeIdx d s N → ℝ)
    (y : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)) (k : FreeIdx d s N)
    (hk : blk k.1.1.1 ∉ R) :
    regionalFullAxialField R e y k = e k := by
  simp [regionalFullAxialField, axialPrincipalZeroExtend, hk]

/-- The exact Wilson and shifted Gaussian log density ratios are now on
the same block-scaled Lebesgue chart, with the same fixed exterior. -/
theorem abs_specKRBlockChartLogDensity_ratio_sub_axialGaussian_ratio_le
    {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β)
    (R : Finset (Block d N)) (e : FreeIdx d s N → ℝ)
    (he : ∀ j : RegionalFreeCoord (s := s) R, e j.1 = 0)
    (y z : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R))
    (hy : ∀ q, |ext0 (regionalFullAxialField R e y) q| ≤ p)
    (hz : ∀ q, |ext0 (regionalFullAxialField R e z) q| ≤ p) :
    let eR := regionalChartExterior β R e
    let W := specKRBlockChartLogDensity β (fun _ => 1) R eR
    let G (a : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)) :=
      axialPrincipalGaussianLogDensity (fun k => blk k.1.1.1 ∈ R) e a.ofLp
    |(W y - G y) - (W z - G z)| ≤
      84 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) * (4 * d * Fintype.card (RL d s N R)) +
        6 * (Fintype.card (RL d s N R) : ℝ) * ((s : ℝ) * p / Real.sqrt β) ^ 2 := by
  let Y := regionalFullAxialField R e y
  let Z := regionalFullAxialField R e z
  let W := specKRBlockChartLogDensity β (fun _ => 1) R (regionalChartExterior β R e)
  let G (a : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)) :=
    axialPrincipalGaussianLogDensity (fun k => blk k.1.1.1 ∈ R) e a.ofLp
  have hY (k : FreeIdx d s N) (hk : blk k.1.1.1 ∉ R) : Y k = e k :=
    regionalFullAxialField_agree_off R e y k hk
  have hZ (k : FreeIdx d s N) (hk : blk k.1.1.1 ∉ R) : Z k = e k :=
    regionalFullAxialField_agree_off R e z k hk
  have hRatio := abs_specKRUpperChartLogDensity_sub_add_axialK_le hβ hp hpβ R Y Z hy hz
    (fun k hk => (hY k hk).trans (hZ k hk).symm)
  dsimp only at hRatio
  rw [regionalChartExterior_eq_of_agree β R Y e hY,
    ← regionalChartEquiv_scaled_eq_fullAxialField β R e he y,
    ← regionalChartEquiv_scaled_eq_fullAxialField β R e he z] at hRatio
  have hG : G y - G z =
      -((Y ⬝ᵥ (axialK *ᵥ Y)) / 2 - (Z ⬝ᵥ (axialK *ᵥ Z)) / 2) := by
    have h := axialPrincipalGaussianLogDensity_sub_eq_axial_energy
      (fun k => blk k.1.1.1 ∈ R) e y.ofLp z.ofLp
    dsimp only [Y, Z, regionalFullAxialField]
    dsimp only at h
    convert h using 1
    ring
  change |(W y - G y) - (W z - G z)| ≤ _
  rw [show W y - G y - (W z - G z) = (W y - W z) - (G y - G z) by ring, hG]
  have hW : W y - W z =
      specKRUpperChartLogDensity β (fun _ => 1) R (regionalChartExterior β R e)
        (regionalChartEquiv R (((s : ℝ) / Real.sqrt β) • y)) -
      specKRUpperChartLogDensity β (fun _ => 1) R (regionalChartExterior β R e)
        (regionalChartEquiv R (((s : ℝ) / Real.sqrt β) • z)) := by
    dsimp only [W, specKRBlockChartLogDensity]
    ring
  simpa only [hW, sub_neg_eq_add] using hRatio

/-- A bound on the oscillation of the log density ratio on a common
restriction controls the exact conditional probabilities after normalization. -/
private theorem cond_withDensity_exp_apply_le_of_log_ratio_osc
    {X : Type*} [MeasurableSpace X] (ρ : Measure X) (f g : X → ℝ)
    (hf : Measurable f) (hg : Measurable g) (S : Set X) (hS : MeasurableSet S)
    (ε : ℝ) (hOsc : ∀ x ∈ S, ∀ y ∈ S, (f x - g x) - (f y - g y) ≤ ε)
    (A : Set X) (hA : MeasurableSet A)
    (hμ : (ρ.withDensity fun x => ENNReal.ofReal (Real.exp (f x))) S ≠ 0)
    (hν : (ρ.withDensity fun x => ENNReal.ofReal (Real.exp (g x))) S ≠ 0)
    (hμT : (ρ.withDensity fun x => ENNReal.ofReal (Real.exp (f x))) S ≠ ⊤)
    (hνT : (ρ.withDensity fun x => ENNReal.ofReal (Real.exp (g x))) S ≠ ⊤) :
    (cond (ρ.withDensity fun x => ENNReal.ofReal (Real.exp (f x))) S) A ≤
      ENNReal.ofReal (Real.exp ε) * (cond (ρ.withDensity fun x => ENNReal.ofReal (Real.exp (g x))) S) A := by
  let w (x : X) := ENNReal.ofReal (Real.exp (f x))
  let v (x : X) := ENNReal.ofReal (Real.exp (g x))
  let μ := ρ.withDensity w
  let ν := ρ.withDensity v
  let C := ENNReal.ofReal (Real.exp ε)
  have hw : Measurable w := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hf)
  have hv : Measurable v := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hg)
  have hPoint (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ S) : w x * v y ≤ (C * v x) * w y := by
    dsimp only [w, v, C]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [hOsc x hx y hy]))
  have hOne (x : X) (hx : x ∈ S) : w x * ν S ≤ (C * v x) * μ S := by
    change w x * (ρ.withDensity v) S ≤ (C * v x) * (ρ.withDensity w) S
    rw [withDensity_apply _ hS, withDensity_apply _ hS, ← lintegral_const_mul _ hv,
      ← lintegral_const_mul _ hw]
    exact lintegral_mono_ae ((ae_restrict_mem hS).mono fun y hy => hPoint x hx y hy)
  have hTwo : μ (S ∩ A) * ν S ≤ (C * ν (S ∩ A)) * μ S := by
    change (ρ.withDensity w) (S ∩ A) * ν S ≤ (C * (ρ.withDensity v) (S ∩ A)) * μ S
    rw [withDensity_apply _ (hS.inter hA), withDensity_apply _ (hS.inter hA),
      ← lintegral_mul_const _ hw, ← lintegral_const_mul C hv]
    have hvC : Measurable (fun x => C * v x) := measurable_const.mul hv
    rw [← lintegral_mul_const (μ S) hvC]
    exact lintegral_mono_ae ((ae_restrict_mem (hS.inter hA)).mono fun x hx => hOne x hx.1)
  change cond μ S A ≤ C * cond ν S A
  rw [cond_apply' hA μ, cond_apply' hA ν]
  have hLeft : (μ S)⁻¹ * (ν S)⁻¹ * (μ (S ∩ A) * ν S) = (μ S)⁻¹ * μ (S ∩ A) := by
    calc
      _ = ((ν S)⁻¹ * ν S) * ((μ S)⁻¹ * μ (S ∩ A)) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel hν hνT, one_mul]
  have hRight : (μ S)⁻¹ * (ν S)⁻¹ * (C * ν (S ∩ A) * μ S) =
      C * ((ν S)⁻¹ * ν (S ∩ A)) := by
    calc
      _ = ((μ S)⁻¹ * μ S) * (C * ((ν S)⁻¹ * ν (S ∩ A))) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel hμ hμT, one_mul]
  rw [← hLeft, ← hRight]
  exact mul_le_mul_right hTwo _


/-- Exact full regional Wilson laws with nearby frozen links mutually
dominate one another. The comparison includes all active fillings. -/
theorem specKR_two_sided_measure_le_of_exterior_link_changes
    {β : ℝ} (hβ : 0 ≤ β) (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (E : Finset (Link d s N)) (e e' : XL d s N R → SU2)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hOff : ∀ c : XL d s N R, c.1.1.1 ∉ E → e' c = e c)
    (hClose : ∀ c : XL d s N R, qd (e' c) (e c) ≤ κ) :
    let D := 2 * β * ((4 * κ) * (4 * d * E.card))
    let μ := specKR β v R e
    let ν := specKR β v R e'
    ν ≤ ENNReal.ofReal (Real.exp D) • μ ∧ μ ≤ ENNReal.ofReal (Real.exp D) • ν := by
  let X := RL d s N R → SU2
  let ρ := prodHaar (RL d s N R)
  let D := 2 * β * ((4 * κ) * (4 * d * E.card))
  have hMeas (z : XL d s N R → SU2) : Measurable (specKRLogDensity β v R z) :=
    ((measurable_const.mul (continuous_wilsonDev.measurable.comp
      (measurable_mergeR_left v R z))).neg).sub_const _
  have hNorm (z : XL d s N R → SU2) :
      (ρ.withDensity fun x => ENNReal.ofReal (Real.exp (specKRLogDensity β v R z x))) Set.univ = 1 := by
    rw [← specKR_eq_withDensity_exp_logDensity, specKR_univ]
  have hBound (z z' : XL d s N R → SU2)
      (hOsc : ∀ x y : X,
        (specKRLogDensity β v R z' x - specKRLogDensity β v R z x) -
          (specKRLogDensity β v R z' y - specKRLogDensity β v R z y) ≤ D) :
      specKR β v R z' ≤ ENNReal.ofReal (Real.exp D) • specKR β v R z := by
    refine Measure.le_iff.mpr fun B hB => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    have h := cond_withDensity_exp_apply_le_of_log_ratio_osc ρ
      (specKRLogDensity β v R z') (specKRLogDensity β v R z)
      (hMeas z') (hMeas z) Set.univ MeasurableSet.univ D (fun x _ y _ => hOsc x y) B hB
      (by rw [hNorm]; exact one_ne_zero) (by rw [hNorm]; exact one_ne_zero)
      (by rw [hNorm]; exact ENNReal.one_ne_top) (by rw [hNorm]; exact ENNReal.one_ne_top)
    rw [← specKR_eq_withDensity_exp_logDensity, ← specKR_eq_withDensity_exp_logDensity] at h
    letI : IsProbabilityMeasure (specKR β v R z) := ⟨specKR_univ β v R z⟩
    letI : IsProbabilityMeasure (specKR β v R z') := ⟨specKR_univ β v R z'⟩
    simpa only [cond_univ] using h
  refine ⟨hBound e e' (fun x y => ?_), hBound e' e (fun x y => ?_)⟩
  · exact (abs_le.mp (abs_specKRLogDensity_exterior_log_ratio_osc_le hβ v R E e e' hκ hOff hClose x y)).2
  · exact (abs_le.mp (abs_specKRLogDensity_exterior_log_ratio_osc_le hβ v R E e' e hκ
      (fun c hc => (hOff c hc).symm) (fun c => by rw [qd_comm]; exact hClose c) x y)).2

/-- On the exact full Wilson law, passing from a capped response to the
full response costs only the baseline omitted mass times a frozen-link
likelihood change. The capped law retains its displaced mass factor. -/
theorem abs_integral_specKR_increment_le_cond_increment_add_tail_of_exterior_link_changes
    {β : ℝ} (hβ : 0 ≤ β) (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (E : Finset (Link d s N)) (e e' : XL d s N R → SU2)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hOff : ∀ c : XL d s N R, c.1.1.1 ∉ E → e' c = e c)
    (hClose : ∀ c : XL d s N R, qd (e' c) (e c) ≤ κ)
    (S : Set (RL d s N R → SU2)) (hS : MeasurableSet S) (hPos : specKR β v R e S ≠ 0)
    (F : (RL d s N R → SU2) → ℝ) (hF : Measurable F) {B : ℝ} (hFcap : ∀ x, |F x| ≤ B) :
    let μ := specKR β v R e
    let ν := specKR β v R e'
    let D := 2 * β * ((4 * κ) * (4 * d * E.card))
    |(∫ x, F x ∂ν) - ∫ x, F x ∂μ| ≤
      ν.real S * |(∫ x, F x ∂(cond ν S)) - ∫ x, F x ∂(cond μ S)| +
        (Real.exp D - 1) * (2 * B * μ.real Sᶜ) := by
  let μ := specKR β v R e
  let ν := specKR β v R e'
  let D := 2 * β * ((4 * κ) * (4 * d * E.card))
  let A := Real.exp D
  letI : IsProbabilityMeasure μ := ⟨specKR_univ β v R e⟩
  letI : IsProbabilityMeasure ν := ⟨specKR_univ β v R e'⟩
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hA : 1 ≤ A := Real.one_le_exp_iff.mpr hD
  have hComp := specKR_two_sided_measure_le_of_exterior_link_changes hβ v R E e e' hκ hOff hClose
  have hν₀ : ν S ≠ 0 := by
    intro hZero
    have h := Measure.le_iff.mp hComp.2 S hS
    rw [Measure.smul_apply, smul_eq_mul, hZero, mul_zero] at h
    exact hPos (le_zero_iff.mp h)
  have hμR : μ.real S ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hPos, measure_ne_top _ _⟩
  have hνR : ν.real S ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hν₀, measure_ne_top _ _⟩
  exact abs_integral_increment_le_cond_increment_add_tail_of_two_sided_measure_le hA
    hComp.1 hComp.2 hS hμR hνR hF hFcap

#print axioms specKR_two_sided_measure_le_of_exterior_link_changes
#print axioms abs_integral_specKR_increment_le_cond_increment_add_tail_of_exterior_link_changes

private theorem measurable_specKRBlockChartLogDensity (β : ℝ)
    (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) (e : XL d s N R → SU2) :
    Measurable (specKRBlockChartLogDensity β v R e) := by
  let Q (w : RL d s N R → Fin 3 → ℝ) (j : RL d s N R) := chartQ (w j)
  have hQ : Measurable Q := measurable_liftAll (fun _ => true)
  have hW : Measurable (fun w => wilsonDev (mergeR v R (Q w) e)) :=
    (continuous_wilsonDev.measurable.comp (measurable_mergeR_left v R e)).comp hQ
  let τ := (s : ℝ) / Real.sqrt β
  have hT : Measurable (fun y : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R) =>
      regionalChartEquiv R (τ • y)) :=
    (regionalChartEquiv R).measurable.comp (measurable_const_smul τ)
  have hJ : Measurable (fun w : RL d s N R → Fin 3 → ℝ => (gnomDensPi w).toReal) :=
    measurable_gnomDensPi.ennreal_toReal
  have hG := Real.measurable_log.comp hJ
  exact measurable_const.add
    (((((measurable_const.mul hW).neg).sub measurable_const).add hG).comp hT)

private theorem measurable_regionalGaussianLogDensity (R : Finset (Block d N)) (e : FreeIdx d s N → ℝ) :
    Measurable (fun y : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R) =>
      axialPrincipalGaussianLogDensity (fun k => blk k.1.1.1 ∈ R) e y.ofLp) := by
  let P := axialKPrincipal (fun k : FreeIdx d s N => blk k.1.1.1 ∈ R)
  let m := WithLp.toLp 2 (axialPrincipalMean (fun k : FreeIdx d s N => blk k.1.1.1 ∈ R) e)
  change Measurable (fun y => Real.log (gaussPDFMat P⁻¹ (y - m)))
  have hm : Measurable (fun y : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R) => y - m) :=
    measurable_id.sub_const m
  exact Real.measurable_log.comp ((measurable_gaussPDFMat P⁻¹).comp hm)

private theorem regionalGaussian_eq_withDensity_exp_logDensity
    (R : Finset (Block d N)) (e : FreeIdx d s N → ℝ) :
    axialPrincipalGaussian (fun k : FreeIdx d s N => blk k.1.1.1 ∈ R) e =
      volume.withDensity (fun y : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R) =>
        ENNReal.ofReal (Real.exp (axialPrincipalGaussianLogDensity (fun k => blk k.1.1.1 ∈ R) e y.ofLp))) := by
  rw [axialPrincipalGaussian_eq_withDensity]
  congr 1
  funext y
  unfold axialPrincipalGaussianLogDensity
  rw [Real.exp_log (gaussPDFMat_pos _ (axialKPrincipal_posDef _).inv _)]
  rfl

private theorem specKRBlockChartMeasure_univ_le_one (β : ℝ)
    (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) (e : XL d s N R → SU2) :
    specKRBlockChartMeasure β v R e Set.univ ≤ 1 := by
  have hScale : Measurable (fun w : RL d s N R → Fin 3 → ℝ =>
      (((s : ℝ) / Real.sqrt β)⁻¹) • (regionalChartEquiv R).symm w) :=
    (measurable_const_smul _).comp (regionalChartEquiv R).symm.measurable
  have hMap := map_specKRUpperChartMeasure β v R e
  have hUpper := congrArg (fun m : Measure (RL d s N R → SU2) => m Set.univ) hMap
  rw [Measure.map_apply (show Measurable (fun (w : RL d s N R → Fin 3 → ℝ) j => chartQ (w j))
    from measurable_liftAll (fun _ => true)) MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hUpper
  rw [specKRBlockChartMeasure, Measure.map_apply hScale MeasurableSet.univ, Set.preimage_univ,
    hUpper, ← specKR_univ β v R e]
  exact measure_mono (Set.subset_univ _)

private theorem withDensity_exp_ne_zero_of_measure_ne_zero {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) (k : X → ℝ) (hk : Measurable k) {S : Set X} (hS : ρ S ≠ 0) :
    (ρ.withDensity fun x => ENNReal.ofReal (Real.exp (k x))) S ≠ 0 := by
  let w (x : X) := ENNReal.ofReal (Real.exp (k x))
  have hw : Measurable w := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hk)
  intro h
  have hZero := (withDensity_apply_eq_zero (μ := ρ) (s := S) hw).mp h
  have hFull : {x | w x ≠ 0} = Set.univ := by
    ext x
    simp [w, Real.exp_pos]
  rw [hFull, Set.univ_inter] at hZero
  exact hS hZero

set_option maxHeartbeats 1500000 in
/-- The regional Wilson and axial Gaussian conditional probabilities on
any common capped chart differ by at most the exponential of the
volume-dependent action and Haar error. This compares the actual normalized
conditionals of the exact two measures in the same Euclidean coordinates. -/
theorem cond_specKRBlockChart_axialPrincipalGaussian_comparison
    {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β)
    (R : Finset (Block d N)) (e : FreeIdx d s N → ℝ)
    (he : ∀ j : RegionalFreeCoord (s := s) R, e j.1 = 0)
    (S A : Set (EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)))
    (hS : MeasurableSet S) (hA : MeasurableSet A)
    (hChart : ∀ y ∈ S, ∀ q, |ext0 (regionalFullAxialField R e y) q| ≤ p)
    (hVol : volume S ≠ 0) :
    let μ := specKRBlockChartMeasure β (fun _ => 1) R (regionalChartExterior β R e)
    let ν := axialPrincipalGaussian (fun k : FreeIdx d s N => blk k.1.1.1 ∈ R) e
    let E := 84 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) * (4 * d * Fintype.card (RL d s N R)) +
      6 * (Fintype.card (RL d s N R) : ℝ) * ((s : ℝ) * p / Real.sqrt β) ^ 2
    cond μ S A ≤ ENNReal.ofReal (Real.exp E) * cond ν S A ∧
      cond ν S A ≤ ENNReal.ofReal (Real.exp E) * cond μ S A := by
  let eR := regionalChartExterior β R e
  let μ := specKRBlockChartMeasure β (fun _ => 1) R eR
  let ν := axialPrincipalGaussian (fun k : FreeIdx d s N => blk k.1.1.1 ∈ R) e
  let f := specKRBlockChartLogDensity β (fun _ => 1) R eR
  let g (y : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)) :=
    axialPrincipalGaussianLogDensity (fun k => blk k.1.1.1 ∈ R) e y.ofLp
  let E := 84 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) * (4 * d * Fintype.card (RL d s N R)) +
    6 * (Fintype.card (RL d s N R) : ℝ) * ((s : ℝ) * p / Real.sqrt β) ^ 2
  have hμ := specKRBlockChartMeasure_eq_withDensity_exp_logDensity hβ (fun _ => 1) R eR
  have hν := regionalGaussian_eq_withDensity_exp_logDensity R e
  have hf := measurable_specKRBlockChartLogDensity β (fun _ => 1) R eR
  have hg := measurable_regionalGaussianLogDensity R e
  have hNonzero (k : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R) → ℝ) (hk : Measurable k) :
      (volume.withDensity fun x => ENNReal.ofReal (Real.exp (k x))) S ≠ 0 :=
    withDensity_exp_ne_zero_of_measure_ne_zero volume k hk hVol
  have hμT : μ S ≠ ⊤ := ne_of_lt
    (((measure_mono (Set.subset_univ S)).trans (specKRBlockChartMeasure_univ_le_one β _ R eR)).trans_lt ENNReal.one_lt_top)
  letI : IsProbabilityMeasure ν := by
    unfold ν axialPrincipalGaussian
    infer_instance
  change cond μ S A ≤ ENNReal.ofReal (Real.exp E) * cond ν S A ∧
    cond ν S A ≤ ENNReal.ofReal (Real.exp E) * cond μ S A
  rw [show μ = _ from hμ, show ν = _ from hν]
  have hμTf : (volume.withDensity fun x => ENNReal.ofReal (Real.exp (f x))) S ≠ ⊤ := by
    rw [← hμ]
    exact hμT
  have hνTg : (volume.withDensity fun x => ENNReal.ofReal (Real.exp (g x))) S ≠ ⊤ := by
    rw [← hν]
    exact measure_ne_top ν S
  have hOsc (y : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)) (hy : y ∈ S)
      (z : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)) (hz : z ∈ S) :
      (f y - g y) - (f z - g z) ≤ E :=
    (le_abs_self _).trans
      (abs_specKRBlockChartLogDensity_ratio_sub_axialGaussian_ratio_le hβ hp hpβ R e he y z
        (hChart y hy) (hChart z hz))
  have hOsc' (y : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)) (hy : y ∈ S)
      (z : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)) (hz : z ∈ S) :
      (g y - f y) - (g z - f z) ≤ E := by
    linarith only [hOsc z hz y hy]
  exact ⟨cond_withDensity_exp_apply_le_of_log_ratio_osc volume f g hf hg S hS E hOsc A hA
      (hNonzero f hf) (hNonzero g hg) hμTf hνTg,
    cond_withDensity_exp_apply_le_of_log_ratio_osc volume g f hg hf S hS E hOsc' A hA
      (hNonzero g hg) (hNonzero f hf) hνTg hμTf⟩

/-- A sufficiently small physical chord places the link in the upper chart
and bounds every gnomonic coordinate by twice the chord cap. -/
theorem chartInv_bound_of_qd_one_le (q : SU2) {δ : ℝ} (hδ : δ ≤ 1)
    (hq : qd q SU2.one ≤ δ) :
    1 / 2 ≤ q.a0 ∧ ∀ i : Fin 3, |chartInv q i| ≤ 2 * δ := by
  have hδ₀ : 0 ≤ δ := (qd_nonneg _ _).trans hq
  have hqd₂ : qd q SU2.one ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (qd_nonneg q SU2.one) (hq.trans hδ) 2
    simpa using h
  have ha₀ : (1 / 2 : ℝ) ≤ q.a0 := by
    rw [qd_one_sq, chord] at hqd₂
    linarith
  have ha : 0 < q.a0 := lt_of_lt_of_le (by norm_num) ha₀
  have hc₁ : |q.a1| ≤ qd q SU2.one := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (qd_nonneg _ _)
    rw [sq_abs, qd_sq]
    simp only [SU2.one, sub_zero]
    nlinarith only [sq_nonneg (q.a0 - 1), sq_nonneg q.a2, sq_nonneg q.a3]
  have hc₂ : |q.a2| ≤ qd q SU2.one := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (qd_nonneg _ _)
    rw [sq_abs, qd_sq]
    simp only [SU2.one, sub_zero]
    nlinarith only [sq_nonneg (q.a0 - 1), sq_nonneg q.a1, sq_nonneg q.a3]
  have hc₃ : |q.a3| ≤ qd q SU2.one := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (qd_nonneg _ _)
    rw [sq_abs, qd_sq]
    simp only [SU2.one, sub_zero]
    nlinarith only [sq_nonneg (q.a0 - 1), sq_nonneg q.a1, sq_nonneg q.a2]
  have hDiv (x : ℝ) (hx : |x| ≤ qd q SU2.one) : |x / q.a0| ≤ 2 * δ := by
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
    have hMul := mul_le_mul_of_nonneg_left ha₀ (by positivity : 0 ≤ 2 * δ)
    linarith only [hx, hq, hMul]
  refine ⟨ha₀, ?_⟩
  intro i
  fin_cases i
  · exact hDiv _ hc₁
  · exact hDiv _ hc₂
  · exact hDiv _ hc₃

/-- A physical cutoff on the free links excludes loss into the lower folds
or out of the upper chart box only through a hot link. -/
def upperGnomonicFillingBox {ι : Type*} (r : ℝ) : Set (ι → SU2) :=
  {a | ∀ j, 0 < (a j).a0 ∧ ∀ i, |chartInv (a j) i| ≤ r}

theorem measurableSet_upperGnomonicFillingBox {ι : Type*} [Finite ι] (r : ℝ) :
    MeasurableSet (upperGnomonicFillingBox (ι := ι) r) := by
  have h : upperGnomonicFillingBox (ι := ι) r =
      ⋂ j : ι, {a : ι → SU2 | 0 < (a j).a0} ∩ ⋂ i : Fin 3, {a : ι → SU2 | |chartInv (a j) i| ≤ r} :=
    by ext; simp [upperGnomonicFillingBox]
  rw [h]
  refine MeasurableSet.iInter fun j => (measurableSet_lt measurable_const
    (SU2.measurable_a0.comp (measurable_pi_apply j))).inter ?_
  refine MeasurableSet.iInter fun i => measurableSet_le ?_ measurable_const
  exact ((measurable_pi_apply i).comp (measurable_chartInv.comp (measurable_pi_apply j))).abs

theorem measure_compl_upperGnomonicFillingBox_le_sum_chord_tails {ι : Type*} [Fintype ι]
    (μ : Measure (ι → SU2)) {δ : ℝ} (hδ : δ ≤ 1) :
    μ (upperGnomonicFillingBox (2 * δ))ᶜ ≤
      ∑ j : ι, μ {a | δ < qd (a j) SU2.one} := by
  classical
  have hSub : (upperGnomonicFillingBox (ι := ι) (2 * δ))ᶜ ⊆
      ⋃ j ∈ (Finset.univ : Finset ι), {a | δ < qd (a j) SU2.one} := by
    intro a ha
    by_contra! h
    apply ha
    intro j
    have hj := chartInv_bound_of_qd_one_le (a j) hδ
      (le_of_not_gt fun hj => h (Set.mem_biUnion (Finset.mem_univ j) hj))
    exact ⟨lt_of_lt_of_le (by norm_num) hj.1, hj.2⟩
  exact (measure_mono hSub).trans (measure_biUnion_finset_le _ _)

/-- The actual SU(2) filling in the all-upper lift of the block-scaled chart. -/
noncomputable def regionalBlockChartLift (β : ℝ) (R : Finset (Block d N))
    (y : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)) : RL d s N R → SU2 :=
  fun c => chartQ (regionalChartEquiv R (((s : ℝ) / Real.sqrt β) • y) c)

theorem measurable_regionalBlockChartLift (β : ℝ) (R : Finset (Block d N)) :
    Measurable (regionalBlockChartLift (s := s) β R) :=
  (measurable_liftAll (fun _ => true)).comp
    ((regionalChartEquiv R).measurable.comp (measurable_const_smul _))

/-- Lifting the Wilson block chart gives exactly the upper restriction
of the same original regional kernel. -/
theorem map_regionalBlockChartLift_specKRBlockChartMeasure {β : ℝ} (hβ : 0 < β)
    (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) (e : XL d s N R → SU2) :
    (specKRBlockChartMeasure β v R e).map (regionalBlockChartLift β R) =
      (specKR β v R e).restrict upperGnomonicChart := by
  let τ := (s : ℝ) / Real.sqrt β
  let J := regionalChartEquiv (s := s) R
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hτ : 0 < τ := div_pos hs (Real.sqrt_pos.mpr hβ)
  let T (w : RL d s N R → Fin 3 → ℝ) := τ⁻¹ • J.symm w
  have hT : Measurable T := (measurable_const_smul _).comp J.symm.measurable
  change ((specKRUpperChartMeasure β v R e).map T).map (regionalBlockChartLift β R) = _
  rw [Measure.map_map (measurable_regionalBlockChartLift β R) hT]
  have hComp : regionalBlockChartLift β R ∘ T = fun w c => chartQ (w c) := by
    funext w c
    change chartQ (J (τ • (τ⁻¹ • J.symm w)) c) = _
    rw [smul_smul, mul_inv_cancel₀ hτ.ne', one_smul, J.apply_symm_apply]
  rw [hComp, map_specKRUpperChartMeasure]

/-- The common coordinate box for the Wilson and principal Gaussian laws. -/
def regionalEuclideanBox (R : Finset (Block d N)) (p : ℝ) :
    Set (EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)) :=
  {y | ∀ i, |y.ofLp i| ≤ p}

theorem measurableSet_regionalEuclideanBox (R : Finset (Block d N)) (p : ℝ) :
    MeasurableSet (regionalEuclideanBox (s := s) R p) := by
  have h : regionalEuclideanBox (s := s) R p =
      ⋂ i : RegionalFreeCoord (s := s) R,
        {y : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R) | |y.ofLp i| ≤ p} := by
    ext y
    simp [regionalEuclideanBox]
  rw [h]
  refine MeasurableSet.iInter fun i => measurableSet_le ?_ measurable_const
  exact ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (RegionalFreeCoord (s := s) R → ℝ))).abs

theorem preimage_regionalBlockChartLift_upperGnomonicFillingBox {β : ℝ} (hβ : 0 < β)
    (R : Finset (Block d N)) (p : ℝ) :
    regionalBlockChartLift β R ⁻¹' upperGnomonicFillingBox (((s : ℝ) / Real.sqrt β) * p) =
      regionalEuclideanBox (s := s) R p := by
  let τ := (s : ℝ) / Real.sqrt β
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hτ : 0 < τ := div_pos hs (Real.sqrt_pos.mpr hβ)
  ext y
  have hPos (c : RL d s N R) : 0 < (regionalBlockChartLift β R y c).a0 := by
    change 0 < 1 / Real.sqrt (1 + ∑ i, (regionalChartEquiv R (τ • y) c i) ^ 2)
    positivity
  have hCoord (c : RL d s N R) (i : Fin 3) :
      chartInv (regionalBlockChartLift β R y c) i =
        τ * y.ofLp ((regionalFreeCoordEquiv R).symm (c, i)) := by
    change chartInv (chartQ (regionalChartEquiv R (τ • y) c)) i = _
    rw [chartInv_chartQ, regionalChartEquiv_apply]
    rfl
  change (∀ c, 0 < (regionalBlockChartLift β R y c).a0 ∧
    ∀ i, |chartInv (regionalBlockChartLift β R y c) i| ≤ τ * p) ↔ ∀ j, |y.ofLp j| ≤ p
  constructor
  · intro h j
    have hcap := (h ((regionalFreeCoordEquiv R) j).1).2 ((regionalFreeCoordEquiv R) j).2
    rw [hCoord, abs_mul, abs_of_pos hτ, Prod.eta, Equiv.symm_apply_apply] at hcap
    exact (mul_le_mul_iff_right₀ hτ).mp hcap
  · intro h c
    refine ⟨hPos c, fun i => ?_⟩
    rw [hCoord, abs_mul, abs_of_pos hτ]
    exact mul_le_mul_of_nonneg_left (h _) hτ.le

/-- The common Euclidean box captures exactly the mass of the physical
upper-chart filling box under the original Wilson regional law. -/
theorem specKRBlockChartMeasure_box_eq_specKR_fillingBox {β : ℝ} (hβ : 0 < β)
    (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) (e : XL d s N R → SU2) (p : ℝ) :
    specKRBlockChartMeasure β v R e (regionalEuclideanBox R p) =
      specKR β v R e (upperGnomonicFillingBox (((s : ℝ) / Real.sqrt β) * p)) := by
  let B := upperGnomonicFillingBox (ι := RL d s N R) (((s : ℝ) / Real.sqrt β) * p)
  have hB : MeasurableSet B := measurableSet_upperGnomonicFillingBox _
  have h := congrArg (fun μ : Measure (RL d s N R → SU2) => μ B)
    (map_regionalBlockChartLift_specKRBlockChartMeasure hβ v R e)
  rw [Measure.map_apply (measurable_regionalBlockChartLift β R) hB,
    Measure.restrict_apply hB] at h
  have hs : B ⊆ upperGnomonicChart := fun _ h j => (h j).1
  rwa [preimage_regionalBlockChartLift_upperGnomonicFillingBox hβ,
    Set.inter_eq_left.mpr hs] at h

/-- The normalized exact regional chart law on the coordinate box lifts to
the same original Wilson law conditioned on the corresponding filling box. -/
theorem map_cond_specKRBlockChartMeasure_box_eq_cond_specKR_fillingBox {β : ℝ} (hβ : 0 < β)
    (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) (e : XL d s N R → SU2) (p : ℝ) :
    (cond (specKRBlockChartMeasure β v R e) (regionalEuclideanBox R p)).map (regionalBlockChartLift β R) =
      cond (specKR β v R e) (upperGnomonicFillingBox (((s : ℝ) / Real.sqrt β) * p)) := by
  let C := specKRBlockChartMeasure β v R e
  let μ := specKR β v R e
  let B := upperGnomonicFillingBox (ι := RL d s N R) (((s : ℝ) / Real.sqrt β) * p)
  let f := regionalBlockChartLift (s := s) β R
  have hf : Measurable f := measurable_regionalBlockChartLift β R
  have hB : MeasurableSet B := measurableSet_upperGnomonicFillingBox _
  have hSub : B ⊆ upperGnomonicChart := fun _ h j => (h j).1
  have hPre : f ⁻¹' B = regionalEuclideanBox R p :=
    preimage_regionalBlockChartLift_upperGnomonicFillingBox hβ R p
  have hMap : C.map f = μ.restrict upperGnomonicChart :=
    map_regionalBlockChartLift_specKRBlockChartMeasure hβ v R e
  have hMass : C (regionalEuclideanBox R p) = μ B :=
    specKRBlockChartMeasure_box_eq_specKR_fillingBox hβ v R e p
  change (cond C (regionalEuclideanBox R p)).map f = cond μ B
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul, hMass,
    ← hPre, ← Measure.restrict_map hf hB, hMap, Measure.restrict_restrict_of_subset hSub]

#print axioms map_cond_specKRBlockChartMeasure_box_eq_cond_specKR_fillingBox


/-- In the exact full Wilson response, the successful filling-box term is
the chart response under the same protocol. The omitted mass is multiplied
by a likelihood-change cost, even for arbitrarily small exterior changes. -/
theorem abs_integral_specKR_increment_le_boxChart_increment_add_tail
    {β p : ℝ} (hβ : 0 < β) (hp : 0 < p)
    (v : Block d N × Fin d → SU2) (R : Finset (Block d N))
    (E : Finset (Link d s N)) (e e' : XL d s N R → SU2)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hOff : ∀ c : XL d s N R, c.1.1.1 ∉ E → e' c = e c)
    (hClose : ∀ c : XL d s N R, qd (e' c) (e c) ≤ κ)
    (F : (RL d s N R → SU2) → ℝ) (hF : Measurable F) {B : ℝ} (hFcap : ∀ x, |F x| ≤ B) :
    let μ := specKR β v R e
    let ν := specKR β v R e'
    let S := upperGnomonicFillingBox (ι := RL d s N R) (((s : ℝ) / Real.sqrt β) * p)
    let C (z : XL d s N R → SU2) := cond (specKRBlockChartMeasure β v R z) (regionalEuclideanBox R p)
    let L := regionalBlockChartLift (s := s) β R
    let D := 2 * β * ((4 * κ) * (4 * d * E.card))
    |(∫ x, F x ∂ν) - ∫ x, F x ∂μ| ≤
      ν.real S * |(∫ y, F (L y) ∂(C e')) - ∫ y, F (L y) ∂(C e)| +
        (Real.exp D - 1) * (2 * B * μ.real Sᶜ) := by
  let μ := specKR β v R e
  let S := upperGnomonicFillingBox (ι := RL d s N R) (((s : ℝ) / Real.sqrt β) * p)
  have hMS : MeasurableSet S := measurableSet_upperGnomonicFillingBox _
  have hVol : volume (regionalEuclideanBox (s := s) R p) ≠ 0 :=
    (volume_coordinate_box_pos hp).ne'
  have hPos : μ S ≠ 0 := by
    change specKR β v R e S ≠ 0
    rw [← specKRBlockChartMeasure_box_eq_specKR_fillingBox hβ v R e p,
      specKRBlockChartMeasure_eq_withDensity_exp_logDensity hβ]
    exact withDensity_exp_ne_zero_of_measure_ne_zero volume _
      (measurable_specKRBlockChartLogDensity β v R e) hVol
  have h := abs_integral_specKR_increment_le_cond_increment_add_tail_of_exterior_link_changes
    hβ.le v R E e e' hκ hOff hClose S hMS hPos F hF hFcap
  have hIntegral (z : XL d s N R → SU2) :
      (∫ x, F x ∂(cond (specKR β v R z) S)) =
        ∫ y, F (regionalBlockChartLift β R y) ∂(cond (specKRBlockChartMeasure β v R z) (regionalEuclideanBox R p)) := by
    rw [← map_cond_specKRBlockChartMeasure_box_eq_cond_specKR_fillingBox hβ v R z p]
    exact integral_map (measurable_regionalBlockChartLift β R).aemeasurable hF.aestronglyMeasurable
  dsimp only at h
  rw [hIntegral e, hIntegral e'] at h
  exact h

#print axioms abs_integral_specKR_increment_le_boxChart_increment_add_tail

/-- The only lost mass in the block chart box is bounded by a sum of hot-link
events under the exact regional Wilson kernel, including all lower folds. -/
theorem one_sub_specKRBlockChartMeasure_box_le_sum_chord_tails {β δ p : ℝ} (hβ : 0 < β)
    (v : Block d N × Fin d → SU2) (R : Finset (Block d N)) (e : XL d s N R → SU2)
    (hδ : δ ≤ 1) (hCap : 2 * δ ≤ ((s : ℝ) / Real.sqrt β) * p) :
    1 - specKRBlockChartMeasure β v R e (regionalEuclideanBox R p) ≤
      ∑ j : RL d s N R, specKR β v R e {a | δ < qd (a j) SU2.one} := by
  let μ := specKR β v R e
  letI : IsProbabilityMeasure μ := ⟨specKR_univ β v R e⟩
  let B := upperGnomonicFillingBox (ι := RL d s N R) (((s : ℝ) / Real.sqrt β) * p)
  have hB : MeasurableSet B := measurableSet_upperGnomonicFillingBox _
  rw [specKRBlockChartMeasure_box_eq_specKR_fillingBox hβ]
  change 1 - μ B ≤ _
  rw [← measure_univ (μ := μ), ← measure_compl hB (measure_ne_top μ _)]
  have hSub : upperGnomonicFillingBox (ι := RL d s N R) (2 * δ) ⊆ B := by
    intro a ha j
    exact ⟨(ha j).1, fun i => ((ha j).2 i).trans hCap⟩
  exact (measure_mono (Set.compl_subset_compl.mpr hSub)).trans
    (measure_compl_upperGnomonicFillingBox_le_sum_chord_tails μ hδ)

private theorem axialPrincipalGaussian_mixed_update (p : FreeIdx d s N → Prop) [DecidablePred p]
    (e : FreeIdx d s N → ℝ) (y z : Subtype p → ℝ) (j : FreeIdx d s N) (u v : ℝ) :
    let G (t : ℝ) := axialPrincipalGaussianLogDensity p (Function.update e j t) y -
      axialPrincipalGaussianLogDensity p (Function.update e j t) z
    G u - G v =
      -((axialK *ᵥ (axialPrincipalZeroExtend p y - axialPrincipalZeroExtend p z)) j * (u - v)) := by
  classical
  dsimp only
  let Y := axialPrincipalZeroExtend p y
  let Z := axialPrincipalZeroExtend p z
  let U := Function.update e j u
  let V := Function.update e j v
  have hDiff : U - V = fun k => if k = j then u - v else 0 := by
    funext k
    by_cases hk : k = j
    · subst k
      simp [U, V]
    · simp [U, V, hk]
  have hA : (Y - Z) ⬝ᵥ (axialK *ᵥ (U - V)) = (axialK *ᵥ (Y - Z)) j * (u - v) := by
    rw [dot_mulVec_symm _ axialK_transpose, hDiff, dotProduct]
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro k _ hk
      simp [hk]
    · simp
  rw [axialPrincipalGaussianLogDensity_sub_eq_axial_energy, axialPrincipalGaussianLogDensity_sub_eq_axial_energy]
  change -(1 / 2 * ((Y + U) ⬝ᵥ (axialK *ᵥ (Y + U))) -
    1 / 2 * ((Z + U) ⬝ᵥ (axialK *ᵥ (Z + U)))) -
    -(1 / 2 * ((Y + V) ⬝ᵥ (axialK *ᵥ (Y + V))) -
      1 / 2 * ((Z + V) ⬝ᵥ (axialK *ᵥ (Z + V)))) = _
  rw [← hA]
  simp only [quad_add _ axialK_transpose, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
  ring

/-- Centering at the zero active field removes the irrelevant exterior
normalizer. On a free-coordinate cap the exact score is linear in the
change of the exterior coordinate, uniformly in the torus size. -/
theorem abs_centered_axialPrincipalGaussian_exteriorLogTilt_le
    (q : FreeIdx d s N → Prop) [DecidablePred q]
    (e : FreeIdx d s N → ℝ) (y : Subtype q → ℝ)
    (j : FreeIdx d s N) (u v : ℝ) {p : ℝ} (hp : 0 ≤ p) (hy : ∀ k, |y k| ≤ p) :
    let G (t : ℝ) := axialPrincipalGaussianLogDensity q (Function.update e j t) y -
      axialPrincipalGaussianLogDensity q (Function.update e j t) 0
    |G u - G v| ≤ (16 * d * (s : ℝ) ^ 2) * p * |u - v| := by
  dsimp only
  rw [axialPrincipalGaussian_mixed_update q e y 0 j u v, abs_neg, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply abs_axialK_mulVec_le_of_cap _ j hp
  intro k
  by_cases hk : q k
  · simpa [axialPrincipalZeroExtend, hk] using hy ⟨k, hk⟩
  · simpa [axialPrincipalZeroExtend, hk] using hp

#print axioms abs_centered_axialPrincipalGaussian_exteriorLogTilt_le

set_option maxHeartbeats 1500000 in
/-- Along one exterior free coordinate, the change of a centered Wilson log
density ratio follows the actual principal Gaussian log tilt, up to a
controlled error proportional to the exterior displacement. -/
theorem abs_specKRBlockChart_mixed_update_sub_axialPrincipalGaussian_le
    (hs : 2 ≤ s) {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β)
    (R : Finset (Block d N)) (e : FreeIdx d s N → ℝ)
    (he : ∀ j : RegionalFreeCoord (s := s) R, e j.1 = 0)
    (y z : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)) (j : FreeIdx d s N)
    (hj : blk j.1.1.1 ∉ R) (u v : ℝ) (hu : |u| ≤ p) (hv : |v| ≤ p)
    (hy : ∀ x μ ν, TchR R x μ ν → μ < ν → (∃ k, linkPos x μ ν k = j.1.1) →
      ∀ k r, |ext0 (regionalFullAxialField R e y) (linkPos x μ ν k, r)| ≤ p)
    (hz : ∀ x μ ν, TchR R x μ ν → μ < ν → (∃ k, linkPos x μ ν k = j.1.1) →
      ∀ k r, |ext0 (regionalFullAxialField R e z) (linkPos x μ ν k, r)| ≤ p) :
    let W (t : ℝ) := specKRBlockChartLogDensity β (fun _ => 1) R
        (regionalChartExterior β R (Function.update e j t)) y -
      specKRBlockChartLogDensity β (fun _ => 1) R
        (regionalChartExterior β R (Function.update e j t)) z
    let G (t : ℝ) := axialPrincipalGaussianLogDensity (fun k => blk k.1.1.1 ∈ R)
        (Function.update e j t) y.ofLp -
      axialPrincipalGaussianLogDensity (fun k => blk k.1.1.1 ∈ R)
        (Function.update e j t) z.ofLp
    |(W u - W v) - (G u - G v)| ≤
      (96 * (d : ℝ) * (s : ℝ) ^ 3 * p ^ 2 / Real.sqrt β) * |u - v| := by
  classical
  let Y := regionalFullAxialField R e y
  let Z := regionalFullAxialField R e z
  let τ := (s : ℝ) / Real.sqrt β
  let wy := regionalChartEquiv R (τ • y)
  let wz := regionalChartEquiv R (τ • z)
  let E (t : ℝ) := regionalChartExterior β R (Function.update e j t)
  let Kf (t : ℝ) (a : RL d s N R → SU2) := specKRLogDensity β (fun _ => 1) R (E t) a
  let F (t : ℝ) := Kf t (regionalChartFilling β R Y) - Kf t (regionalChartFilling β R Z)
  have hY (k : FreeIdx d s N) (hk : blk k.1.1.1 ∉ R) : Y k = e k := by
    simp [Y, regionalFullAxialField, axialPrincipalZeroExtend, hk]
  have hZ (k : FreeIdx d s N) (hk : blk k.1.1.1 ∉ R) : Z k = e k := by
    simp [Z, regionalFullAxialField, axialPrincipalZeroExtend, hk]
  have hE (t : ℝ) : regionalChartExterior β R (Function.update Y j t) = E t := by
    refine regionalChartExterior_eq_of_agree β R _ _ fun k hk => ?_
    by_cases hh : k = j
    · subst k
      simp
    · simp [Function.update_of_ne hh, hY k hk]
  have hFillY : (fun c => chartQ (wy c)) = regionalChartFilling β R Y := by
    dsimp only [wy, τ]
    rw [regionalChartEquiv_scaled_eq_fullAxialField β R e he y]
    funext c
    exact (fineCfg_apply β (ext0 Y) c.1.1.1).symm
  have hFillZ : (fun c => chartQ (wz c)) = regionalChartFilling β R Z := by
    dsimp only [wz, τ]
    rw [regionalChartEquiv_scaled_eq_fullAxialField β R e he z]
    funext c
    exact (fineCfg_apply β (ext0 Z) c.1.1.1).symm
  have hG := axialPrincipalGaussian_mixed_update (fun k => blk k.1.1.1 ∈ R) e y.ofLp z.ofLp j u v
  dsimp only at hG
  have hD : Y - Z = axialPrincipalZeroExtend (fun k => blk k.1.1.1 ∈ R) y.ofLp -
      axialPrincipalZeroExtend (fun k => blk k.1.1.1 ∈ R) z.ofLp := by
    dsimp only [Y, Z, regionalFullAxialField]
    abel
  rw [← hD] at hG
  have h := abs_specKRLogDensity_step_add_axialK_le hs hβ hp hpβ R Y Z j
    (fun k hk => (hY k hk).trans (hZ k hk).symm) hj u v hu hv hy hz
  dsimp only at h
  rw [hE u, hE v] at h
  dsimp only
  rw [hG]
  let J (w : RL d s N R → Fin 3 → ℝ) := Real.log (gnomDensPi w).toReal
  let C := Real.log (τ ^ Fintype.card (RegionalFreeCoord (s := s) R))
  have hW (t : ℝ) :
      specKRBlockChartLogDensity β (fun _ => 1) R (E t) y -
        specKRBlockChartLogDensity β (fun _ => 1) R (E t) z = F t + J wy - J wz := by
    unfold specKRBlockChartLogDensity specKRUpperChartLogDensity
    dsimp only
    change C + (Kf t (fun c => chartQ (wy c)) + J wy) -
      (C + (Kf t (fun c => chartQ (wz c)) + J wz)) = _
    rw [hFillY, hFillZ]
    dsimp only [F]
    ring
  change |(specKRBlockChartLogDensity β (fun _ => 1) R (E u) y -
      specKRBlockChartLogDensity β (fun _ => 1) R (E u) z) -
    (specKRBlockChartLogDensity β (fun _ => 1) R (E v) y -
      specKRBlockChartLogDensity β (fun _ => 1) R (E v) z) -
    -((axialK *ᵥ (Y - Z)) j * (u - v))| ≤ _
  rw [hW, hW, show F u + J wy - J wz - (F v + J wy - J wz) -
      -((axialK *ᵥ (Y - Z)) j * (u - v)) =
    F u - F v + (axialK *ᵥ (Y - Z)) j * (u - v) by ring]
  exact h

/-- The unnormalized tilt of the baseline exact Wilson chart for a change in
one exterior coordinate. Its weight is the exact principal Gaussian
likelihood ratio for that exterior change. -/
noncomputable def specKRBlockChartAxialExteriorTilt
    (β : ℝ) (R : Finset (Block d N)) (e : FreeIdx d s N → ℝ) (j : FreeIdx d s N) (u v : ℝ) :
    Measure (EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)) :=
  let Wv := specKRBlockChartLogDensity β (fun _ => 1) R (regionalChartExterior β R (Function.update e j v))
  let G (t : ℝ) (a : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)) :=
    axialPrincipalGaussianLogDensity (fun k => blk k.1.1.1 ∈ R) (Function.update e j t) a.ofLp
  volume.withDensity (fun a => ENNReal.ofReal (Real.exp (Wv a + G u a - G v a)))

set_option maxHeartbeats 1500000 in
/-- On a common measurable chart set, the two exact conditional Wilson updates
can be compared by tilting the baseline one with the exact Gaussian exterior
likelihood ratio. The residual error is proportional to the exterior displacement. -/
theorem cond_specKRBlockChart_axialExteriorTilt_comparison
    (hs : 2 ≤ s) {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β)
    (R : Finset (Block d N)) (e : FreeIdx d s N → ℝ)
    (he : ∀ j : RegionalFreeCoord (s := s) R, e j.1 = 0)
    (j : FreeIdx d s N) (hj : blk j.1.1.1 ∉ R)
    (u v : ℝ) (hu : |u| ≤ p) (hv : |v| ≤ p)
    (S A : Set (EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)))
    (hS : MeasurableSet S) (hA : MeasurableSet A) (hVol : volume S ≠ 0)
    (hChart : ∀ y ∈ S, ∀ x μ ν, TchR R x μ ν → μ < ν → (∃ k, linkPos x μ ν k = j.1.1) →
      ∀ k r, |ext0 (regionalFullAxialField R e y) (linkPos x μ ν k, r)| ≤ p) :
    let μ := specKRBlockChartMeasure β (fun _ => 1) R (regionalChartExterior β R (Function.update e j u))
    let ν := specKRBlockChartAxialExteriorTilt β R e j u v
    let E := (96 * (d : ℝ) * (s : ℝ) ^ 3 * p ^ 2 / Real.sqrt β) * |u - v|
    cond μ S A ≤ ENNReal.ofReal (Real.exp E) * cond ν S A ∧
      cond ν S A ≤ ENNReal.ofReal (Real.exp E) * cond μ S A := by
  classical
  let X := EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)
  let U := regionalChartExterior β R (Function.update e j u)
  let V := regionalChartExterior β R (Function.update e j v)
  let μ := specKRBlockChartMeasure β (fun _ => 1) R U
  let ν := specKRBlockChartAxialExteriorTilt β R e j u v
  let f := specKRBlockChartLogDensity β (fun _ => 1) R U
  let fv := specKRBlockChartLogDensity β (fun _ => 1) R V
  let G (t : ℝ) (a : X) :=
    axialPrincipalGaussianLogDensity (fun k => blk k.1.1.1 ∈ R) (Function.update e j t) a.ofLp
  let g (a : X) := fv a + G u a - G v a
  let E := (96 * (d : ℝ) * (s : ℝ) ^ 3 * p ^ 2 / Real.sqrt β) * |u - v|
  have hf : Measurable f := measurable_specKRBlockChartLogDensity β _ R U
  have hfv : Measurable fv := measurable_specKRBlockChartLogDensity β _ R V
  have hG (t : ℝ) : Measurable (G t) := measurable_regionalGaussianLogDensity R _
  have hg : Measurable g := (hfv.add (hG u)).sub (hG v)
  let w (x : X) := ENNReal.ofReal (Real.exp (f x))
  let wt (x : X) := ENNReal.ofReal (Real.exp (g x))
  have hw : Measurable w := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hf)
  have hwt : Measurable wt := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hg)
  have hμ : μ = volume.withDensity w := specKRBlockChartMeasure_eq_withDensity_exp_logDensity hβ _ R U
  have hν : ν = volume.withDensity wt := rfl
  have hOsc (a : X) (ha : a ∈ S) (b : X) (hb : b ∈ S) :
      |(f a - g a) - (f b - g b)| ≤ E := by
    have h := abs_specKRBlockChart_mixed_update_sub_axialPrincipalGaussian_le hs hβ hp hpβ
      R e he a b j hj u v hu hv (hChart a ha) (hChart b hb)
    dsimp only at h
    change |(f a - f b) - (fv a - fv b) - ((G u a - G u b) - (G v a - G v b))| ≤ E at h
    convert h using 1
    dsimp only [g]
    ring
  have hμT : μ S ≠ ⊤ := ne_of_lt
    (((measure_mono (Set.subset_univ S)).trans (specKRBlockChartMeasure_univ_le_one β _ R U)).trans_lt ENNReal.one_lt_top)
  have hNonempty : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h => hVol (by simp [h])
  obtain ⟨a₀, ha₀⟩ := hNonempty
  let B := E - (f a₀ - g a₀)
  have hEnvelope (a : X) (ha : a ∈ S) : wt a ≤ ENNReal.ofReal (Real.exp B) * w a := by
    dsimp only [wt, w]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    have hh := (abs_le.mp (hOsc a ha a₀ ha₀)).1
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    dsimp only [B]
    linarith only [hh]
  have hνT : ν S ≠ ⊤ := by
    have hEnv : ν S ≤ ENNReal.ofReal (Real.exp B) * μ S := by
      rw [hν, hμ, withDensity_apply _ hS, withDensity_apply _ hS,
        ← lintegral_const_mul _ hw]
      exact lintegral_mono_ae ((ae_restrict_mem hS).mono fun a ha => hEnvelope a ha)
    exact ne_of_lt (hEnv.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hμT)))
  change cond μ S A ≤ ENNReal.ofReal (Real.exp E) * cond ν S A ∧
    cond ν S A ≤ ENNReal.ofReal (Real.exp E) * cond μ S A
  rw [hμ, hν]
  have hμT' : (volume.withDensity w) S ≠ ⊤ := by rwa [← hμ]
  have hνT' : (volume.withDensity wt) S ≠ ⊤ := by rwa [← hν]
  exact ⟨cond_withDensity_exp_apply_le_of_log_ratio_osc volume f g hf hg S hS E
      (fun a ha b hb => (abs_le.mp (hOsc a ha b hb)).2) A hA
      (withDensity_exp_ne_zero_of_measure_ne_zero volume f hf hVol)
      (withDensity_exp_ne_zero_of_measure_ne_zero volume g hg hVol) hμT' hνT',
    cond_withDensity_exp_apply_le_of_log_ratio_osc volume g f hg hf S hS E
      (fun a ha b hb => by linarith only [(abs_le.mp (hOsc a ha b hb)).1]) A hA
      (withDensity_exp_ne_zero_of_measure_ne_zero volume g hg hVol)
      (withDensity_exp_ne_zero_of_measure_ne_zero volume f hf hVol) hνT' hμT'⟩

/-- The conditional expectation discrepancy between the displaced Wilson
update and the Gaussian likelihood tilt of its baseline scales with the
exterior displacement and the reference first absolute moment of the test. -/
theorem abs_integral_sub_cond_specKRBlockChart_axialExteriorTilt_le
    (hs : 2 ≤ s) {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β)
    (R : Finset (Block d N)) (e : FreeIdx d s N → ℝ)
    (he : ∀ j : RegionalFreeCoord (s := s) R, e j.1 = 0)
    (j : FreeIdx d s N) (hj : blk j.1.1.1 ∉ R)
    (u v : ℝ) (hu : |u| ≤ p) (hv : |v| ≤ p)
    (S : Set (EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)))
    (hS : MeasurableSet S) (hVol : volume S ≠ 0)
    (hChart : ∀ y ∈ S, ∀ x μ ν, TchR R x μ ν → μ < ν → (∃ k, linkPos x μ ν k = j.1.1) →
      ∀ k r, |ext0 (regionalFullAxialField R e y) (linkPos x μ ν k, r)| ≤ p)
    (F : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R) → ℝ)
    (hF : Integrable F (cond (specKRBlockChartAxialExteriorTilt β R e j u v) S)) :
    let μ := cond (specKRBlockChartMeasure β (fun _ => 1) R
      (regionalChartExterior β R (Function.update e j u))) S
    let ν := cond (specKRBlockChartAxialExteriorTilt β R e j u v) S
    let E := (96 * (d : ℝ) * (s : ℝ) ^ 3 * p ^ 2 / Real.sqrt β) * |u - v|
    |(∫ y, F y ∂μ) - ∫ y, F y ∂ν| ≤ (Real.exp E - 1) * ∫ y, |F y| ∂ν := by
  let μ := cond (specKRBlockChartMeasure β (fun _ => 1) R
    (regionalChartExterior β R (Function.update e j u))) S
  let ν := cond (specKRBlockChartAxialExteriorTilt β R e j u v) S
  let E := (96 * (d : ℝ) * (s : ℝ) ^ 3 * p ^ 2 / Real.sqrt β) * |u - v|
  let C := Real.exp E
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hC : 1 ≤ C := Real.one_le_exp_iff.mpr hE
  have hComp (A : Set (EuclideanSpace ℝ (RegionalFreeCoord (s := s) R))) (hA : MeasurableSet A) :
      μ A ≤ ENNReal.ofReal C * ν A ∧ ν A ≤ ENNReal.ofReal C * μ A :=
    cond_specKRBlockChart_axialExteriorTilt_comparison hs hβ hp hpβ R e he j hj u v hu hv S A hS hA hVol hChart
  have hμ : μ ≤ ENNReal.ofReal C • ν := Measure.le_iff.mpr fun A hA => (hComp A hA).1
  have hν : ν ≤ ENNReal.ofReal C • μ := Measure.le_iff.mpr fun A hA => (hComp A hA).2
  exact abs_integral_sub_le_of_two_sided_measure_le hC hμ hν hF

/-- Conditional Wilson and Gaussian chart covariances differ by the
log-likelihood error times moments of the reference observable and score. -/
theorem abs_covariance_sub_cond_specKRBlockChart_axialGaussian_le
    {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β)
    (R : Finset (Block d N)) (e : FreeIdx d s N → ℝ)
    (he : ∀ j : RegionalFreeCoord (s := s) R, e j.1 = 0)
    (S : Set (EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)))
    (hS : MeasurableSet S) (hVol : volume S ≠ 0)
    (hChart : ∀ y ∈ S, ∀ q, |ext0 (regionalFullAxialField R e y) q| ≤ p)
    (F G : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R) → ℝ)
    (hF : MemLp F 2 (cond (axialPrincipalGaussian (fun k => blk k.1.1.1 ∈ R) e) S))
    (hG : MemLp G 2 (cond (axialPrincipalGaussian (fun k => blk k.1.1.1 ∈ R) e) S)) :
    let μ := cond (specKRBlockChartMeasure β (fun _ => 1) R (regionalChartExterior β R e)) S
    let ν := cond (axialPrincipalGaussian (fun k => blk k.1.1.1 ∈ R) e) S
    let E := 84 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) * (4 * d * Fintype.card (RL d s N R)) +
      6 * (Fintype.card (RL d s N R) : ℝ) * ((s : ℝ) * p / Real.sqrt β) ^ 2
    let C := Real.exp E
    |covariance F G μ - covariance F G ν| ≤ (C - 1) *
      ((∫ y, |F y * G y| ∂ν) + (C + 1) * (∫ y, |F y| ∂ν) * (∫ y, |G y| ∂ν)) := by
  let eR := regionalChartExterior β R e
  let μ₀ := specKRBlockChartMeasure β (fun _ => 1) R eR
  let ν₀ := axialPrincipalGaussian (fun k : FreeIdx d s N => blk k.1.1.1 ∈ R) e
  let μ := cond μ₀ S
  let ν := cond ν₀ S
  let E := 84 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) * (4 * d * Fintype.card (RL d s N R)) +
    6 * (Fintype.card (RL d s N R) : ℝ) * ((s : ℝ) * p / Real.sqrt β) ^ 2
  let C := Real.exp E
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hC : 1 ≤ C := Real.one_le_exp_iff.mpr hE
  have hμ₀ : μ₀ S ≠ 0 := by
    unfold μ₀
    rw [specKRBlockChartMeasure_eq_withDensity_exp_logDensity hβ]
    exact withDensity_exp_ne_zero_of_measure_ne_zero volume _
      (measurable_specKRBlockChartLogDensity β _ R _) hVol
  have hμT : μ₀ S ≠ ⊤ := ne_of_lt
    (((measure_mono (Set.subset_univ S)).trans (specKRBlockChartMeasure_univ_le_one β _ R eR)).trans_lt ENNReal.one_lt_top)
  have hν₀ : ν₀ S ≠ 0 := by
    unfold ν₀
    rw [regionalGaussian_eq_withDensity_exp_logDensity]
    exact withDensity_exp_ne_zero_of_measure_ne_zero volume _
      (measurable_regionalGaussianLogDensity R _) hVol
  letI : IsProbabilityMeasure ν₀ := by
    unfold ν₀ axialPrincipalGaussian
    infer_instance
  letI : IsProbabilityMeasure μ := cond_isProbabilityMeasure_of_finite hμ₀ hμT
  letI : IsProbabilityMeasure ν := cond_isProbabilityMeasure hν₀
  have hComp (A : Set (EuclideanSpace ℝ (RegionalFreeCoord (s := s) R))) (hA : MeasurableSet A) :
      μ A ≤ ENNReal.ofReal C * ν A ∧ ν A ≤ ENNReal.ofReal C * μ A :=
    cond_specKRBlockChart_axialPrincipalGaussian_comparison hβ hp hpβ R e he S A hS hA hChart hVol
  have hμ : μ ≤ ENNReal.ofReal C • ν := Measure.le_iff.mpr fun A hA => (hComp A hA).1
  have hν : ν ≤ ENNReal.ofReal C • μ := Measure.le_iff.mpr fun A hA => (hComp A hA).2
  exact abs_covariance_sub_le_of_two_sided_measure_le hC hμ hν hF hG

/-- On one common cap, the normalized likelihood tilt reproduces both the
auxiliary Wilson law and the displaced principal Gaussian law exactly. -/
theorem cond_specKRBlockChart_axialExteriorTilt_eq_tilted_and_gaussian
    {β : ℝ} (hβ : 0 < β) (R : Finset (Block d N)) (e : FreeIdx d s N → ℝ)
    (j : FreeIdx d s N) (u v : ℝ)
    (S : Set (EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)))
    (hS : MeasurableSet S) (hVol : volume S ≠ 0)
    (hExp : let G (t : ℝ) (a : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)) :=
          axialPrincipalGaussianLogDensity (fun k => blk k.1.1.1 ∈ R) (Function.update e j t) a.ofLp
        let W := specKRBlockChartMeasure β (fun _ => 1) R
          (regionalChartExterior β R (Function.update e j v))
        let Q := axialPrincipalGaussian (fun k => blk k.1.1.1 ∈ R) (Function.update e j v)
        Integrable (fun x => Real.exp (G u x - G v x)) (cond W S) ∧
          Integrable (fun x => Real.exp (G u x - G v x)) (cond Q S)) :
    let G (t : ℝ) (a : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)) :=
      axialPrincipalGaussianLogDensity (fun k => blk k.1.1.1 ∈ R) (Function.update e j t) a.ofLp
    let W := specKRBlockChartMeasure β (fun _ => 1) R
      (regionalChartExterior β R (Function.update e j v))
    let Q (t : ℝ) := axialPrincipalGaussian (fun k => blk k.1.1.1 ∈ R) (Function.update e j t)
    let ell (a : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)) := G u a - G v a
    (cond W S).tilted ell = cond (specKRBlockChartAxialExteriorTilt β R e j u v) S ∧
      (cond (Q v) S).tilted ell = cond (Q u) S := by
  let X := EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)
  let eR := regionalChartExterior β R (Function.update e j v)
  let W := specKRBlockChartMeasure β (fun _ => 1) R eR
  let L := specKRBlockChartLogDensity β (fun _ => 1) R eR
  let Q (t : ℝ) := axialPrincipalGaussian (fun k => blk k.1.1.1 ∈ R) (Function.update e j t)
  let G (t : ℝ) (a : X) :=
    axialPrincipalGaussianLogDensity (fun k => blk k.1.1.1 ∈ R) (Function.update e j t) a.ofLp
  let ell (a : X) := G u a - G v a
  have hL : Measurable L := measurable_specKRBlockChartLogDensity β _ R eR
  have hG (t : ℝ) : Measurable (G t) := measurable_regionalGaussianLogDensity R _
  have hell : Measurable ell := (hG u).sub (hG v)
  have hW : W = volume.withDensity (fun x => ENNReal.ofReal (Real.exp (L x))) :=
    specKRBlockChartMeasure_eq_withDensity_exp_logDensity hβ _ R eR
  have hQ (t : ℝ) : Q t = volume.withDensity (fun x => ENNReal.ofReal (Real.exp (G t x))) :=
    regionalGaussian_eq_withDensity_exp_logDensity _ _
  have hW₀ : W S ≠ 0 := by
    rw [hW]
    exact withDensity_exp_ne_zero_of_measure_ne_zero volume L hL hVol
  have hWT : W S ≠ ⊤ := ne_of_lt
    (((measure_mono (Set.subset_univ S)).trans (specKRBlockChartMeasure_univ_le_one β _ R eR)).trans_lt ENNReal.one_lt_top)
  have hQ₀ : Q v S ≠ 0 := by
    rw [hQ]
    exact withDensity_exp_ne_zero_of_measure_ne_zero volume (G v) (hG v) hVol
  letI : IsProbabilityMeasure (Q v) := by unfold Q axialPrincipalGaussian; infer_instance
  have hQT : Q v S ≠ ⊤ := measure_ne_top _ _
  change (cond W S).tilted ell = _ ∧ (cond (Q v) S).tilted ell = _
  constructor
  · rw [tilted_cond_eq_cond_withDensity_exp hS hW₀ hWT hell hExp.1]
    rw [hW, withDensity_exp_add_eq volume hL hell]
    have hSum (a : X) : L a + ell a = L a + G u a - G v a := by dsimp [ell]; ring
    simp_rw [hSum]
    rfl
  · rw [tilted_cond_eq_cond_withDensity_exp hS hQ₀ hQT hell hExp.2]
    rw [hQ v, withDensity_exp_add_eq volume (hG v) hell]
    change ProbabilityTheory.cond _ S = ProbabilityTheory.cond (Q u) S
    rw [hQ u]
    have hSum (a : X) : G v a + ell a = G u a := by dsimp [ell]; ring
    simp_rw [hSum]

#print axioms cond_specKRBlockChart_axialExteriorTilt_eq_tilted_and_gaussian

/-- For a one-coordinate exterior displacement, compare the exact Gaussian
conditional response with that of the auxiliary Wilson law on the same cap.
The error is proportional to the displacement and a reference first moment. -/
private theorem cond_specKRBlockChart_axialExteriorTilt_increment_and_domination
    {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β)
    (R : Finset (Block d N)) (e : FreeIdx d s N → ℝ)
    (j : FreeIdx d s N) (u v : ℝ)
    (he : ∀ k : RegionalFreeCoord (s := s) R, Function.update e j v k.1 = 0)
    (S : Set (EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)))
    (hS : MeasurableSet S) (hVol : volume S ≠ 0)
    (hChart : ∀ y ∈ S, ∀ k, |ext0 (regionalFullAxialField R (Function.update e j v) y) k| ≤ p)
    (hSmall : (16 * d * (s : ℝ) ^ 2) * p * |u - v| ≤ 1 / 4)
    (F : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R) → ℝ)
    (hF : MemLp F 2 (cond (axialPrincipalGaussian (fun k => blk k.1.1.1 ∈ R) (Function.update e j v)) S)) :
    let W := cond (specKRBlockChartMeasure β (fun _ => 1) R
      (regionalChartExterior β R (Function.update e j v))) S
    let Wt := cond (specKRBlockChartAxialExteriorTilt β R e j u v) S
    let Q (t : ℝ) := cond (axialPrincipalGaussian (fun k => blk k.1.1.1 ∈ R) (Function.update e j t)) S
    let A := Real.exp (84 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) * (4 * d * Fintype.card (RL d s N R)) +
      6 * (Fintype.card (RL d s N R) : ℝ) * ((s : ℝ) * p / Real.sqrt β) ^ 2)
    let τ := (16 * d * (s : ℝ) ^ 2) * p * |u - v|
    |((∫ y, F y ∂Wt) - ∫ y, F y ∂W) - ((∫ y, F y ∂(Q u)) - ∫ y, F y ∂(Q v))| ≤
      (A - 1) * (4 * (A + 4) * τ) * (∫ y, |F y| ∂(Q v)) ∧
      Wt ≤ ENNReal.ofReal (Real.exp (2 * τ) * A) • Q v := by
  let X := EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)
  let ev := Function.update e j v
  let eR := regionalChartExterior β R ev
  let W₀ := specKRBlockChartMeasure β (fun _ => 1) R eR
  let W := cond W₀ S
  let Q₀ (t : ℝ) := axialPrincipalGaussian (fun k => blk k.1.1.1 ∈ R) (Function.update e j t)
  let Q (t : ℝ) := cond (Q₀ t) S
  let G (t : ℝ) (y : X) := axialPrincipalGaussianLogDensity
    (fun k => blk k.1.1.1 ∈ R) (Function.update e j t) y.ofLp
  let raw (y : X) := G u y - G v y
  let ell (y : X) := raw y - raw 0
  let E := 84 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) * (4 * d * Fintype.card (RL d s N R)) +
    6 * (Fintype.card (RL d s N R) : ℝ) * ((s : ℝ) * p / Real.sqrt β) ^ 2
  let A := Real.exp E
  let τ := (16 * d * (s : ℝ) ^ 2) * p * |u - v|
  have hA : 1 ≤ A := Real.one_le_exp_iff.mpr (by dsimp [E]; positivity)
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have hW₀ : W₀ S ≠ 0 := by
    unfold W₀
    rw [specKRBlockChartMeasure_eq_withDensity_exp_logDensity hβ]
    exact withDensity_exp_ne_zero_of_measure_ne_zero volume _
      (measurable_specKRBlockChartLogDensity β _ R _) hVol
  have hWT : W₀ S ≠ ⊤ := ne_of_lt
    (((measure_mono (Set.subset_univ S)).trans (specKRBlockChartMeasure_univ_le_one β _ R eR)).trans_lt ENNReal.one_lt_top)
  have hQ₀ : Q₀ v S ≠ 0 := by
    change axialPrincipalGaussian (fun k => blk k.1.1.1 ∈ R) ev S ≠ 0
    rw [regionalGaussian_eq_withDensity_exp_logDensity]
    exact withDensity_exp_ne_zero_of_measure_ne_zero volume _
      (measurable_regionalGaussianLogDensity R _) hVol
  letI : IsProbabilityMeasure (Q₀ v) := by unfold Q₀ axialPrincipalGaussian; infer_instance
  letI : IsProbabilityMeasure W := cond_isProbabilityMeasure_of_finite hW₀ hWT
  letI : IsProbabilityMeasure (Q v) := cond_isProbabilityMeasure hQ₀
  have hComp (B : Set X) (hB : MeasurableSet B) :
      W B ≤ ENNReal.ofReal A * Q v B ∧ Q v B ≤ ENNReal.ofReal A * W B :=
    cond_specKRBlockChart_axialPrincipalGaussian_comparison hβ hp hpβ R ev he S B hS hB hChart hVol
  have hWQ : W ≤ ENNReal.ofReal A • Q v := Measure.le_iff.mpr fun B hB => (hComp B hB).1
  have hQW : Q v ≤ ENNReal.ofReal A • W := Measure.le_iff.mpr fun B hB => (hComp B hB).2
  have hRaw : Measurable raw := (measurable_regionalGaussianLogDensity R _).sub
    (measurable_regionalGaussianLogDensity R _)
  have hEll : Measurable ell := hRaw.sub measurable_const
  have hCap (y : X) (hy : y ∈ S) : |ell y| ≤ τ := by
    have hCoord (k : RegionalFreeCoord (s := s) R) : |y.ofLp k| ≤ p := by
      have hk := hChart y hy k.1.1
      simpa only [ext0, dif_pos k.1.2, regionalFullAxialField, Pi.add_apply,
        axialPrincipalZeroExtend, dif_pos k.2, he k, add_zero] using hk
    have h := abs_centered_axialPrincipalGaussian_exteriorLogTilt_le
      (fun k => blk k.1.1.1 ∈ R) e y.ofLp j u v hp hCoord
    convert h using 1
    · congr 1
      dsimp [ell, raw, G]
      try simp only [WithLp.ofLp_zero]
      ring
  have hExp {ρ : Measure X} [IsFiniteMeasure (cond ρ S)] :
      Integrable (fun y => Real.exp (raw y)) (cond ρ S) := by
    refine Integrable.of_bound (Real.measurable_exp.comp hRaw).aestronglyMeasurable
      (Real.exp (τ + raw 0)) (ae_cond_of_forall_mem hS fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    have h := (abs_le.mp (hCap y hy)).2
    dsimp [ell] at h
    linarith only [h]
  have hIds := cond_specKRBlockChart_axialExteriorTilt_eq_tilted_and_gaussian hβ R e j u v S hS hVol
    ⟨hExp (ρ := W₀), hExp (ρ := Q₀ v)⟩
  have hShift {ρ : Measure X} [IsProbabilityMeasure ρ] : ρ.tilted raw = ρ.tilted ell := by
    have hh := tilted_add_constant_of_probability (μ := ρ) ell (raw 0)
    have hFun : (fun y => ell y + raw 0) = raw := by
      funext y
      dsimp [ell]
      ring
    rwa [hFun] at hh
  have hStep := abs_tilted_integral_increment_sub_le_of_logScore_cap
    hA hWQ hQW hF hEll.aemeasurable hτ hSmall (ae_cond_of_forall_mem hS hCap)
  change W.tilted raw = _ ∧ (Q v).tilted raw = Q u at hIds
  rw [← hShift, ← hShift, hIds.1, hIds.2] at hStep
  refine ⟨hStep, ?_⟩
  rw [← hIds.1, hShift, ENNReal.ofReal_mul (Real.exp_nonneg _), ← smul_smul]
  refine (tilted_le_smul_of_abs_logScore_le hEll.aemeasurable (ae_cond_of_forall_mem hS hCap)).trans ?_
  refine Measure.le_iff.mpr fun B hB => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  have h := Measure.le_iff.mp hWQ B hB
  exact mul_le_mul_of_nonneg_left h zero_le

/-- The exact capped Wilson exterior response differs from the displaced
principal Gaussian response by an explicit error that vanishes with the
change of the exterior coordinate. Both responses use the same chart cap. -/
theorem abs_cond_specKRBlockChart_exterior_increment_sub_gaussian_le
    (hs : 2 ≤ s) {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β)
    (R : Finset (Block d N)) (e : FreeIdx d s N → ℝ)
    (j : FreeIdx d s N) (hj : blk j.1.1.1 ∉ R) (u v : ℝ)
    (hu : |u| ≤ p) (hv : |v| ≤ p)
    (he : ∀ k : RegionalFreeCoord (s := s) R, Function.update e j v k.1 = 0)
    (S : Set (EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)))
    (hS : MeasurableSet S) (hVol : volume S ≠ 0)
    (hChart : ∀ y ∈ S, ∀ k, |ext0 (regionalFullAxialField R (Function.update e j v) y) k| ≤ p)
    (hSmall : (16 * d * (s : ℝ) ^ 2) * p * |u - v| ≤ 1 / 4)
    (F : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R) → ℝ)
    (hF : MemLp F 2 (cond (axialPrincipalGaussian (fun k => blk k.1.1.1 ∈ R) (Function.update e j v)) S)) :
    let W (t : ℝ) := cond (specKRBlockChartMeasure β (fun _ => 1) R
      (regionalChartExterior β R (Function.update e j t))) S
    let Q (t : ℝ) := cond (axialPrincipalGaussian (fun k => blk k.1.1.1 ∈ R) (Function.update e j t)) S
    let A := Real.exp (84 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) * (4 * d * Fintype.card (RL d s N R)) +
      6 * (Fintype.card (RL d s N R) : ℝ) * ((s : ℝ) * p / Real.sqrt β) ^ 2)
    let τ := (16 * d * (s : ℝ) ^ 2) * p * |u - v|
    let D := (96 * (d : ℝ) * (s : ℝ) ^ 3 * p ^ 2 / Real.sqrt β) * |u - v|
    |((∫ y, F y ∂(W u)) - ∫ y, F y ∂(W v)) - ((∫ y, F y ∂(Q u)) - ∫ y, F y ∂(Q v))| ≤
      ((Real.exp D - 1) * (Real.exp (2 * τ) * A) + (A - 1) * (4 * (A + 4) * τ)) *
        ∫ y, |F y| ∂(Q v) := by
  let ev := Function.update e j v
  let W (t : ℝ) := cond (specKRBlockChartMeasure β (fun _ => 1) R
    (regionalChartExterior β R (Function.update e j t))) S
  let Q (t : ℝ) := cond (axialPrincipalGaussian (fun k => blk k.1.1.1 ∈ R) (Function.update e j t)) S
  let Wt := cond (specKRBlockChartAxialExteriorTilt β R e j u v) S
  let A := Real.exp (84 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) * (4 * d * Fintype.card (RL d s N R)) +
    6 * (Fintype.card (RL d s N R) : ℝ) * ((s : ℝ) * p / Real.sqrt β) ^ 2)
  let τ := (16 * d * (s : ℝ) ^ 2) * p * |u - v|
  let D := (96 * (d : ℝ) * (s : ℝ) ^ 3 * p ^ 2 / Real.sqrt β) * |u - v|
  let C := Real.exp (2 * τ) * A
  let M := ∫ y, |F y| ∂(Q v)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 ≤ C := by dsimp [C, A]; positivity
  letI : IsFiniteMeasure (Q v) := by unfold Q; infer_instance
  have h := cond_specKRBlockChart_axialExteriorTilt_increment_and_domination hβ hp hpβ R e j u v
    he S hS hVol hChart hSmall F hF
  have hDom : Wt ≤ ENNReal.ofReal C • Q v := h.2
  have hfν : Integrable F (Q v) := hF.integrable (by norm_num)
  have hFWt : Integrable F Wt := (hfν.smul_measure ENNReal.ofReal_ne_top).mono_measure hDom
  have hMt : (∫ y, |F y| ∂Wt) ≤ C * M := by
    have hb := integral_mono_measure hDom (Filter.Eventually.of_forall fun y => abs_nonneg (F y))
      (hfν.abs.smul_measure ENNReal.ofReal_ne_top)
    simpa only [M, integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul] using hb
  have hw : specKRBlockChartAxialExteriorTilt β R ev j u v = specKRBlockChartAxialExteriorTilt β R e j u v := by
    unfold specKRBlockChartAxialExteriorTilt ev
    simp only [Function.update_idem]
  have hStep : |(∫ y, F y ∂(W u)) - ∫ y, F y ∂Wt| ≤
      (Real.exp D - 1) * ∫ y, |F y| ∂Wt := by
    have hh := abs_integral_sub_cond_specKRBlockChart_axialExteriorTilt_le hs hβ hp hpβ R ev he j hj u v hu hv
      S hS hVol (fun y hy _ _ _ _ _ _ k r => hChart y hy _) F (by rw [hw]; exact hFWt)
    dsimp only at hh
    simpa only [hw, ev, Function.update_idem] using hh
  have hStep' := hStep.trans (mul_le_mul_of_nonneg_left hMt
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hD)))
  let wu := ∫ y, F y ∂(W u)
  let wv := ∫ y, F y ∂(W v)
  let wt := ∫ y, F y ∂Wt
  let qu := ∫ y, F y ∂(Q u)
  let qv := ∫ y, F y ∂(Q v)
  change |(wu - wv) - (qu - qv)| ≤ _
  rw [show (wu - wv) - (qu - qv) = (wu - wt) + ((wt - wv) - (qu - qv)) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hStep' h.1).trans_eq (by
    change (Real.exp D - 1) * (C * M) + (A - 1) * (4 * (A + 4) * τ) * M =
      ((Real.exp D - 1) * C + (A - 1) * (4 * (A + 4) * τ)) * M
    ring))

#print axioms abs_cond_specKRBlockChart_exterior_increment_sub_gaussian_le


/-- Removing a common chart cutoff from the exact principal Gaussian
response costs an endpoint tail times the full response and a baseline
tail times the centered likelihood second moment. -/
theorem abs_cond_axialPrincipalGaussian_increment_sub_full_le
    (R : Finset (Block d N)) (e : FreeIdx d s N → ℝ)
    (j : FreeIdx d s N) (u v : ℝ)
    (S : Set (EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)))
    (hS : MeasurableSet S) (hVol : volume S ≠ 0)
    (F : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R) → ℝ)
    (hF : Measurable F) {B : ℝ} (hB : ∀ y, |F y| ≤ B) :
    let q := fun k : FreeIdx d s N => blk k.1.1.1 ∈ R
    let Q (t : ℝ) := axialPrincipalGaussian q (Function.update e j t)
    let b := axialPrincipalMean q (Function.update e j u) - axialPrincipalMean q (Function.update e j v)
    let J := b ⬝ᵥ (axialKPrincipal q *ᵥ b)
    let Δ := (∫ y, F y ∂(Q u)) - ∫ y, F y ∂(Q v)
    let ΔS := (∫ y, F y ∂(cond (Q u) S)) - ∫ y, F y ∂(cond (Q v) S)
    |ΔS - Δ| ≤ (((1 - (Q u).real S) * |Δ|) +
      2 * B * (Real.sqrt (Real.exp J - 1) * Real.sqrt ((Q v).real Sᶜ))) / (Q u).real S := by
  let X := EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)
  let q := fun k : FreeIdx d s N => blk k.1.1.1 ∈ R
  let Q (t : ℝ) := axialPrincipalGaussian q (Function.update e j t)
  let G (t : ℝ) (y : X) := axialPrincipalGaussianLogDensity q (Function.update e j t) y.ofLp
  let w (y : X) := Real.exp (G u y - G v y)
  let b := axialPrincipalMean q (Function.update e j u) - axialPrincipalMean q (Function.update e j v)
  let J := b ⬝ᵥ (axialKPrincipal q *ᵥ b)
  letI (t : ℝ) : IsProbabilityMeasure (Q t) := by unfold Q axialPrincipalGaussian; infer_instance
  have hMass (t : ℝ) : (Q t).real S ≠ 0 := by
    refine ENNReal.toReal_ne_zero.mpr ⟨?_, measure_ne_top _ _⟩
    change axialPrincipalGaussian (fun k => blk k.1.1.1 ∈ R) (Function.update e j t) S ≠ 0
    rw [regionalGaussian_eq_withDensity_exp_logDensity]
    exact withDensity_exp_ne_zero_of_measure_ne_zero volume _
      (measurable_regionalGaussianLogDensity R _) hVol
  have hG (t : ℝ) : Measurable (G t) := measurable_regionalGaussianLogDensity R _
  have hw : Measurable w := Real.measurable_exp.comp ((hG u).sub (hG v))
  have hw₀ (y : X) : 0 ≤ w y := Real.exp_nonneg _
  have hQ := axialPrincipalGaussian_likelihood_secondMoment q e j u v
  change Q u = (Q v).withDensity (fun y => ENNReal.ofReal (w y)) ∧ Integrable w (Q v) ∧
    Integrable (fun y => (w y - 1) ^ 2) (Q v) ∧
    (∫ y, (w y - 1) ^ 2 ∂(Q v)) = Real.exp J - 1 at hQ
  have hTail := setIntegral_abs_le_sqrt_sq_integral_mul_sqrt_mass (Q v) Sᶜ
    (hw.sub_const 1) hQ.2.2.1
  rw [hQ.2.2.2] at hTail
  have hStep := abs_cond_increment_sub_increment_le_of_density hS (hMass v) (hMass u)
    hF hB hw hw₀ hQ.1 hQ.2.1
  have hB₀ : 0 ≤ B := (abs_nonneg (F 0)).trans (hB 0)
  exact hStep.trans (div_le_div_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left hTail (by positivity : (0 : ℝ) ≤ 2 * B)) _)
    measureReal_nonneg)

#print axioms abs_cond_axialPrincipalGaussian_increment_sub_full_le


/-- A one-coordinate response of the exact capped Wilson law is bounded
by the spatially decaying principal Gaussian response, a likelihood-weighted
Gaussian cutoff error, and the common-chart Wilson comparison error. -/
theorem abs_cond_specKRBlockChart_exterior_increment_le_spatial
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ}
    (hβ : 0 < β) (hp : 0 ≤ p) (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β)
    (R : Finset (Block d N)) (e : FreeIdx d s N → ℝ)
    (j : FreeIdx d s N) (hj : blk j.1.1.1 ∉ R) (u v : ℝ)
    (hu : |u| ≤ p) (hv : |v| ≤ p)
    (he : ∀ k : RegionalFreeCoord (s := s) R, Function.update e j v k.1 = 0)
    (S : Set (EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)))
    (hS : MeasurableSet S) (hVol : volume S ≠ 0)
    (hChart : ∀ y ∈ S, ∀ k, |ext0 (regionalFullAxialField R (Function.update e j v) y) k| ≤ p)
    (hSmall : (16 * d * (s : ℝ) ^ 2) * p * |u - v| ≤ 1 / 4)
    (F : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R) → ℝ)
    (hF : Measurable F) {B : ℝ} (hB : ∀ y, |F y| ≤ B)
    (L : RegionalFreeCoord (s := s) R → ℝ) (hL : ∀ k, 0 ≤ L k)
    (hLip : ∀ y z : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R),
      |F y - F z| ≤ ∑ k, L k * |y.ofLp k - z.ofLp k|) :
    let q := fun k : FreeIdx d s N => blk k.1.1.1 ∈ R
    let Q (t : ℝ) := axialPrincipalGaussian q (Function.update e j t)
    let W (t : ℝ) := cond (specKRBlockChartMeasure β (fun _ => 1) R
      (regionalChartExterior β R (Function.update e j t))) S
    let A := Real.exp (84 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) * (4 * d * Fintype.card (RL d s N R)) +
      6 * (Fintype.card (RL d s N R) : ℝ) * ((s : ℝ) * p / Real.sqrt β) ^ 2)
    let C := (16 * d * (s : ℝ) ^ 2)
    let τ := C * p * |u - v|
    let D := (96 * (d : ℝ) * (s : ℝ) ^ 3 * p ^ 2 / Real.sqrt β) * |u - v|
    let G := (2 / coercLoc d s) * C *
      ∑ k, L k * Real.exp (-(blockCTRate d s * ((tdist k.1.1.1.1 j.1.1.1 - 2) / s)))
    |(∫ y, F y ∂(W u)) - ∫ y, F y ∂(W v)| ≤
      ((Real.exp D - 1) * (Real.exp (2 * τ) * A) + (A - 1) * (4 * (A + 4) * τ)) * B +
      ((G + 2 * B * (Real.sqrt (C * Real.exp (C * (u - v) ^ 2)) *
        Real.sqrt ((Q v).real Sᶜ))) * |u - v|) / (Q u).real S := by
  let q := fun k : FreeIdx d s N => blk k.1.1.1 ∈ R
  let Q (t : ℝ) := axialPrincipalGaussian q (Function.update e j t)
  let W (t : ℝ) := cond (specKRBlockChartMeasure β (fun _ => 1) R
    (regionalChartExterior β R (Function.update e j t))) S
  let A := Real.exp (84 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) * (4 * d * Fintype.card (RL d s N R)) +
    6 * (Fintype.card (RL d s N R) : ℝ) * ((s : ℝ) * p / Real.sqrt β) ^ 2)
  let C := (16 * d * (s : ℝ) ^ 2)
  let τ := C * p * |u - v|
  let D := (96 * (d : ℝ) * (s : ℝ) ^ 3 * p ^ 2 / Real.sqrt β) * |u - v|
  let G := (2 / coercLoc d s) * C *
    ∑ k, L k * Real.exp (-(blockCTRate d s * ((tdist k.1.1.1.1 j.1.1.1 - 2) / s)))
  let b := axialPrincipalMean q (Function.update e j u) - axialPrincipalMean q (Function.update e j v)
  let J := b ⬝ᵥ (axialKPrincipal q *ᵥ b)
  let Δ := (∫ y, F y ∂(Q u)) - ∫ y, F y ∂(Q v)
  let ΔS := (∫ y, F y ∂(cond (Q u) S)) - ∫ y, F y ∂(cond (Q v) S)
  let ΔW := (∫ y, F y ∂(W u)) - ∫ y, F y ∂(W v)
  let M := (Q u).real S
  let T := Real.sqrt ((Q v).real Sᶜ)
  let Rw := (Real.exp D - 1) * (Real.exp (2 * τ) * A) + (A - 1) * (4 * (A + 4) * τ)
  letI (t : ℝ) : IsProbabilityMeasure (Q t) := by unfold Q axialPrincipalGaussian; infer_instance
  have hMass (t : ℝ) : Q t S ≠ 0 := by
    change axialPrincipalGaussian (fun k => blk k.1.1.1 ∈ R) (Function.update e j t) S ≠ 0
    rw [regionalGaussian_eq_withDensity_exp_logDensity]
    exact withDensity_exp_ne_zero_of_measure_ne_zero volume _
      (measurable_regionalGaussianLogDensity R _) hVol
  letI : IsProbabilityMeasure (cond (Q v) S) := cond_isProbabilityMeasure (hMass v)
  have hM : 0 < M := lt_of_le_of_ne measureReal_nonneg
    (ENNReal.toReal_ne_zero.mpr ⟨hMass u, measure_ne_top _ _⟩).symm
  have F₂ : MemLp F 2 (cond (Q v) S) :=
    MemLp.of_bound hF.aestronglyMeasurable B (Filter.Eventually.of_forall fun y => by
      simpa only [Real.norm_eq_abs] using hB y)
  have hB₀ : 0 ≤ B := (abs_nonneg (F 0)).trans (hB 0)
  have hMean : (∫ y, |F y| ∂(cond (Q v) S)) ≤ B := by
    have h := integral_mono (F₂.integrable (by norm_num)).abs (integrable_const B) hB
    simpa only [integral_const, probReal_univ, one_smul] using h
  have hRw : 0 ≤ Rw := by
    have hD₀ : 0 ≤ D := by dsimp [D]; positivity
    have hA₁ : 1 ≤ A := Real.one_le_exp_iff.mpr (by positivity)
    have hτ₀ : 0 ≤ τ := by dsimp [τ, C]; positivity
    dsimp only [Rw]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hD₀)) (by positivity))
      (mul_nonneg (sub_nonneg.mpr hA₁) (by positivity))
  have hWilson : |ΔW - ΔS| ≤ Rw * B :=
    (abs_cond_specKRBlockChart_exterior_increment_sub_gaussian_le hs hβ hp hpβ R e j hj u v hu hv
      he S hS hVol hChart hSmall F F₂).trans (mul_le_mul_of_nonneg_left hMean hRw)
  have hCut : |ΔS - Δ| ≤ ((1 - M) * |Δ| + 2 * B * (Real.sqrt (Real.exp J - 1) * T)) / M :=
    abs_cond_axialPrincipalGaussian_increment_sub_full_le R e j u v S hS hVol F hF hB
  have hGauss : |Δ| ≤ G * |u - v| :=
    abs_integral_axialPrincipalGaussian_step_le_exponential hs hd q e j u v F hF hB L hL hLip
  have hTail : Real.sqrt (Real.exp J - 1) ≤ |u - v| * Real.sqrt (C * Real.exp (C * (u - v) ^ 2)) :=
    sqrt_axialPrincipalGaussian_likelihood_variance_le q e j u v
  have hCapped : |ΔS| ≤ ((G + 2 * B * (Real.sqrt (C * Real.exp (C * (u - v) ^ 2)) * T)) * |u - v|) / M := by
    calc
      |ΔS| = |(ΔS - Δ) + Δ| := by rw [sub_add_cancel]
      _ ≤ |ΔS - Δ| + |Δ| := abs_add_le _ _
      _ ≤ ((1 - M) * |Δ| + 2 * B * (Real.sqrt (Real.exp J - 1) * T)) / M + |Δ| :=
        add_le_add hCut le_rfl
      _ = (|Δ| + 2 * B * (Real.sqrt (Real.exp J - 1) * T)) / M := by
        (field_simp [hM.ne']; ring)
      _ ≤ _ := by
        refine div_le_div_of_nonneg_right ?_ hM.le
        have hT : 0 ≤ T := Real.sqrt_nonneg _
        have hTail' : 2 * B * (Real.sqrt (Real.exp J - 1) * T) ≤
            2 * B * ((|u - v| * Real.sqrt (C * Real.exp (C * (u - v) ^ 2))) * T) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTail hT) (by positivity)
        exact (add_le_add hGauss hTail').trans_eq (by ring)
  change |ΔW| ≤ _
  rw [show ΔW = (ΔW - ΔS) + ΔS by ring]
  exact (abs_add_le _ _).trans (add_le_add hWilson hCapped)

#print axioms abs_cond_specKRBlockChart_exterior_increment_le_spatial


/-- On the full coordinate box, certified Gaussian mean margins give an
explicit cutoff remainder in the one-coordinate Wilson spatial estimate. -/
theorem abs_cond_specKRBlockChart_exterior_increment_le_coordinate_box
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β p r : ℝ}
    (hβ : 0 < β) (hp : 0 < p) (hr : 0 ≤ r) (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β)
    (R : Finset (Block d N)) (e : FreeIdx d s N → ℝ)
    (j : FreeIdx d s N) (hj : blk j.1.1.1 ∉ R) (u v : ℝ)
    (hu : |u| ≤ p) (hv : |v| ≤ p)
    (he : ∀ k : RegionalFreeCoord (s := s) R, Function.update e j v k.1 = 0)
    (hExterior : ∀ k : FreeIdx d s N, blk k.1.1.1 ∉ R → |Function.update e j v k| ≤ p)
    (hMean : ∀ t ∈ ({u, v} : Set ℝ), ∀ k : RegionalFreeCoord (s := s) R,
      |axialPrincipalMean (fun i => blk i.1.1.1 ∈ R) (Function.update e j t) k| + r ≤ p)
    (hSmall : (16 * d * (s : ℝ) ^ 2) * p * |u - v| ≤ 1 / 4)
    (hε : (Fintype.card (RegionalFreeCoord (s := s) R) : ℝ) *
      (2 * Real.exp (-(coercLoc d s * r ^ 2 / 2))) < 1)
    (F : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R) → ℝ)
    (hF : Measurable F) {B : ℝ} (hB : ∀ y, |F y| ≤ B)
    (L : RegionalFreeCoord (s := s) R → ℝ) (hL : ∀ k, 0 ≤ L k)
    (hLip : ∀ y z : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R),
      |F y - F z| ≤ ∑ k, L k * |y.ofLp k - z.ofLp k|) :
    let S := {y : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R) | ∀ k, |y.ofLp k| ≤ p}
    let W (t : ℝ) := cond (specKRBlockChartMeasure β (fun _ => 1) R
      (regionalChartExterior β R (Function.update e j t))) S
    let A := Real.exp (84 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) * (4 * d * Fintype.card (RL d s N R)) +
      6 * (Fintype.card (RL d s N R) : ℝ) * ((s : ℝ) * p / Real.sqrt β) ^ 2)
    let C := (16 * d * (s : ℝ) ^ 2)
    let τ := C * p * |u - v|
    let D := (96 * (d : ℝ) * (s : ℝ) ^ 3 * p ^ 2 / Real.sqrt β) * |u - v|
    let G := (2 / coercLoc d s) * C *
      ∑ k, L k * Real.exp (-(blockCTRate d s * ((tdist k.1.1.1.1 j.1.1.1 - 2) / s)))
    let ε := (Fintype.card (RegionalFreeCoord (s := s) R) : ℝ) *
      (2 * Real.exp (-(coercLoc d s * r ^ 2 / 2)))
    |(∫ y, F y ∂(W u)) - ∫ y, F y ∂(W v)| ≤
      ((Real.exp D - 1) * (Real.exp (2 * τ) * A) + (A - 1) * (4 * (A + 4) * τ)) * B +
      ((G + 2 * B * (Real.sqrt (C * Real.exp (C * (u - v) ^ 2)) * Real.sqrt ε)) * |u - v|) / (1 - ε) := by
  let q := fun k : FreeIdx d s N => blk k.1.1.1 ∈ R
  let X := EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)
  let S : Set X := {y | ∀ k, |y.ofLp k| ≤ p}
  let Q (t : ℝ) := axialPrincipalGaussian q (Function.update e j t)
  let C := (16 * d * (s : ℝ) ^ 2)
  let G := (2 / coercLoc d s) * C *
    ∑ k, L k * Real.exp (-(blockCTRate d s * ((tdist k.1.1.1.1 j.1.1.1 - 2) / s)))
  let ε := (Fintype.card (RegionalFreeCoord (s := s) R) : ℝ) *
    (2 * Real.exp (-(coercLoc d s * r ^ 2 / 2)))
  let K := Real.sqrt (C * Real.exp (C * (u - v) ^ 2))
  have hS : MeasurableSet S := measurable_coordinate_box p
  have hVol : volume S ≠ 0 := (volume_coordinate_box_pos hp).ne'
  have hChart : ∀ y ∈ S, ∀ a, |ext0 (regionalFullAxialField R (Function.update e j v) y) a| ≤ p := by
    intro y hy a
    by_cases ha : IsFree a.1
    · let k : FreeIdx d s N := ⟨a, ha⟩
      rw [ext0, dif_pos ha]
      change |regionalFullAxialField R (Function.update e j v) y k| ≤ p
      by_cases hk : blk k.1.1.1 ∈ R
      · simpa only [regionalFullAxialField, Pi.add_apply, axialPrincipalZeroExtend,
          dif_pos hk, he ⟨k, hk⟩, add_zero] using (hy ⟨k, hk⟩)
      · simpa only [regionalFullAxialField, Pi.add_apply, axialPrincipalZeroExtend,
          dif_neg hk, zero_add] using hExterior k hk
    · simpa only [ext0, dif_neg ha, abs_zero] using hp.le
  have hU : 1 - ε ≤ (Q u).real S :=
    (axialPrincipalGaussian_real_coordinate_box_bounds hs hd q (Function.update e j u) hr
      (hMean u (by simp))).2
  have hV : (Q v).real Sᶜ ≤ ε :=
    (axialPrincipalGaussian_real_coordinate_box_bounds hs hd q (Function.update e j v) hr
      (hMean v (by simp))).1
  have hB₀ : 0 ≤ B := (abs_nonneg (F 0)).trans (hB 0)
  have hG₀ : 0 ≤ G := by
    dsimp [G, C]
    exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (coercLoc_pos hs hd).le) (by positivity))
      (Finset.sum_nonneg fun k _ => mul_nonneg (hL k) (Real.exp_nonneg _))
  have hDen : 0 < 1 - ε := sub_pos.mpr hε
  have hTail : (G + 2 * B * (K * Real.sqrt ((Q v).real Sᶜ))) * |u - v| /
      (Q u).real S ≤ (G + 2 * B * (K * Real.sqrt ε)) * |u - v| / (1 - ε) := by
    have hK : 0 ≤ K := Real.sqrt_nonneg _
    have hTu := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hV) hK
    have hTv := add_le_add (le_refl G) (mul_le_mul_of_nonneg_left hTu (show 0 ≤ 2 * B by positivity))
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hTv (abs_nonneg _))
      (hDen.le.trans hU)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) hDen hU
  exact (abs_cond_specKRBlockChart_exterior_increment_le_spatial hs hd hβ hp.le hpβ R e j hj u v hu hv
    he S hS hVol hChart hSmall F hF hB L hL hLip).trans (add_le_add le_rfl hTail)

#print axioms abs_cond_specKRBlockChart_exterior_increment_le_coordinate_box

/-- A polynomial cap factor times exterior displacement bounds the
common-chart error on the small-exponent range. -/
theorem abs_cond_specKRBlockChart_exterior_increment_le_coordinate_box_polynomial
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β p r : ℝ}
    (hβ : 1 ≤ β) (hp : 1 ≤ p) (hr : 0 ≤ r) (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β)
    (R : Finset (Block d N)) (e : FreeIdx d s N → ℝ)
    (j : FreeIdx d s N) (hj : blk j.1.1.1 ∉ R) (u v : ℝ)
    (hu : |u| ≤ p) (hv : |v| ≤ p)
    (he : ∀ k : RegionalFreeCoord (s := s) R, Function.update e j v k.1 = 0)
    (hExterior : ∀ k : FreeIdx d s N, blk k.1.1.1 ∉ R → |Function.update e j v k| ≤ p)
    (hMean : ∀ t ∈ ({u, v} : Set ℝ), ∀ k : RegionalFreeCoord (s := s) R,
      |axialPrincipalMean (fun i => blk i.1.1.1 ∈ R) (Function.update e j t) k| + r ≤ p)
    (hSmall : (16 * d * (s : ℝ) ^ 2) * p * |u - v| ≤ 1 / 4)
    (hε : (Fintype.card (RegionalFreeCoord (s := s) R) : ℝ) *
      (2 * Real.exp (-(coercLoc d s * r ^ 2 / 2))) < 1)
    (F : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R) → ℝ)
    (hF : Measurable F) {B : ℝ} (hB : ∀ y, |F y| ≤ B)
    (L : RegionalFreeCoord (s := s) R → ℝ) (hL : ∀ k, 0 ≤ L k)
    (hLip : ∀ y z : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R),
      |F y - F z| ≤ ∑ k, L k * |y.ofLp k - z.ofLp k|) :
    let S := {y : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R) | ∀ k, |y.ofLp k| ≤ p}
    let W (t : ℝ) := cond (specKRBlockChartMeasure β (fun _ => 1) R
      (regionalChartExterior β R (Function.update e j t))) S
    let E := 84 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) * (4 * d * Fintype.card (RL d s N R)) +
      6 * (Fintype.card (RL d s N R) : ℝ) * ((s : ℝ) * p / Real.sqrt β) ^ 2
    let C := (16 * d * (s : ℝ) ^ 2)
    let D := (96 * (d : ℝ) * (s : ℝ) ^ 3 * p ^ 2 / Real.sqrt β) * |u - v|
    let G := (2 / coercLoc d s) * C *
      ∑ k, L k * Real.exp (-(blockCTRate d s * ((tdist k.1.1.1.1 j.1.1.1 - 2) / s)))
    let ε := (Fintype.card (RegionalFreeCoord (s := s) R) : ℝ) *
      (2 * Real.exp (-(coercLoc d s * r ^ 2 / 2)))
    let n := (Fintype.card (RL d s N R) : ℝ)
    let K := 96 * Real.exp 1^3 * (d : ℝ) * (s : ℝ)^3 +
      64 * Real.exp 1 * (Real.exp 1 + 4) * (d : ℝ) * (s : ℝ)^2 * n *
        (336 * (d : ℝ) * (s : ℝ)^3 + 6 * (s : ℝ)^2)
    D ≤ 1 → E ≤ 1 →
    |(∫ y, F y ∂(W u)) - ∫ y, F y ∂(W v)| ≤
      K * (p^4 / Real.sqrt β * |u - v|) * B +
      ((G + 2 * B * (Real.sqrt (C * Real.exp (C * (u - v) ^ 2)) * Real.sqrt ε)) * |u - v|) / (1 - ε) := by

  dsimp only
  intro hD hE
  have hCoef :=
    wilsonChartComparisonCoefficient_le_displacement (β := β) (p := p)
      (d := (d : ℝ)) (s := (s : ℝ)) (n := (Fintype.card (RL d s N R) : ℝ))
      (δ := |u - v|) hβ hp (by positivity) (by positivity) (by positivity) (abs_nonneg _)
      hD hE (by linarith only [hSmall])
  have hB₀ : 0 ≤ B := (abs_nonneg (F 0)).trans (hB 0)
  have hOld := abs_cond_specKRBlockChart_exterior_increment_le_coordinate_box hs hd
    (zero_lt_one.trans_le hβ) (zero_lt_one.trans_le hp) hr hpβ R e j hj u v hu hv he
    hExterior hMean hSmall hε F hF hB L hL hLip
  exact hOld.trans (add_le_add (mul_le_mul_of_nonneg_right hCoef hB₀) le_rfl)

#print axioms abs_cond_specKRBlockChart_exterior_increment_le_coordinate_box_polynomial


/-- The exact capped Wilson expectation is Lipschitz on an admissible
exterior interval. The auxiliary mesh size controls the proof steps,
and the full displacement need not satisfy the small-step condition. -/
theorem abs_cond_specKRBlockChart_exterior_interval_le
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β p r η : ℝ}
    (hβ : 0 < β) (hp : 0 < p) (hr : 0 ≤ r) (hη : 0 < η)
    (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β)
    (R : Finset (Block d N)) (e : FreeIdx d s N → ℝ)
    (j : FreeIdx d s N) (hj : blk j.1.1.1 ∉ R) (a b : ℝ) (hab : a ≤ b)
    (ha : |a| ≤ p) (hb : |b| ≤ p)
    (he : ∀ k : RegionalFreeCoord (s := s) R, e k.1 = 0)
    (hExterior : ∀ k : FreeIdx d s N, blk k.1.1.1 ∉ R → k ≠ j → |e k| ≤ p)
    (hMean : ∀ t ∈ ({a, b} : Set ℝ), ∀ k : RegionalFreeCoord (s := s) R,
      |axialPrincipalMean (fun i => blk i.1.1.1 ∈ R) (Function.update e j t) k| + r ≤ p)
    (hSmall : (16 * d * (s : ℝ) ^ 2) * p * η ≤ 1 / 4)
    (hε : (Fintype.card (RegionalFreeCoord (s := s) R) : ℝ) *
      (2 * Real.exp (-(coercLoc d s * r ^ 2 / 2))) < 1)
    (F : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R) → ℝ)
    (hF : Measurable F) {B : ℝ} (hB : ∀ y, |F y| ≤ B)
    (L : RegionalFreeCoord (s := s) R → ℝ) (hL : ∀ k, 0 ≤ L k)
    (hLip : ∀ y z : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R),
      |F y - F z| ≤ ∑ k, L k * |y.ofLp k - z.ofLp k|) :
    let S := {y : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R) | ∀ k, |y.ofLp k| ≤ p}
    let W (t : ℝ) := cond (specKRBlockChartMeasure β (fun _ => 1) R
      (regionalChartExterior β R (Function.update e j t))) S
    let A := Real.exp (84 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) * (4 * d * Fintype.card (RL d s N R)) +
      6 * (Fintype.card (RL d s N R) : ℝ) * ((s : ℝ) * p / Real.sqrt β) ^ 2)
    let C := (16 * d * (s : ℝ) ^ 2)
    let α := 96 * (d : ℝ) * (s : ℝ) ^ 3 * p ^ 2 / Real.sqrt β
    let G := (2 / coercLoc d s) * C *
      ∑ k, L k * Real.exp (-(blockCTRate d s * ((tdist k.1.1.1.1 j.1.1.1 - 2) / s)))
    let ε := (Fintype.card (RegionalFreeCoord (s := s) R) : ℝ) *
      (2 * Real.exp (-(coercLoc d s * r ^ 2 / 2)))
    let D := α * Real.exp (α * η) * (Real.exp (2 * (C * p * η)) * A) +
      (A - 1) * (4 * (A + 4) * (C * p))
    let H := (G + 2 * B * (Real.sqrt (C * Real.exp (C * η ^ 2)) * Real.sqrt ε)) / (1 - ε)
    |(∫ y, F y ∂(W b)) - ∫ y, F y ∂(W a)| ≤ (D * B + H) * (b - a) := by
  let q := fun k : FreeIdx d s N => blk k.1.1.1 ∈ R
  let X := EuclideanSpace ℝ (RegionalFreeCoord (s := s) R)
  let S : Set X := {y | ∀ k, |y.ofLp k| ≤ p}
  let W (t : ℝ) := cond (specKRBlockChartMeasure β (fun _ => 1) R
    (regionalChartExterior β R (Function.update e j t))) S
  let m (t : ℝ) := ∫ y, F y ∂(W t)
  let A := Real.exp (84 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) * (4 * d * Fintype.card (RL d s N R)) +
    6 * (Fintype.card (RL d s N R) : ℝ) * ((s : ℝ) * p / Real.sqrt β) ^ 2)
  let C := (16 * d * (s : ℝ) ^ 2)
  let α := 96 * (d : ℝ) * (s : ℝ) ^ 3 * p ^ 2 / Real.sqrt β
  let G := (2 / coercLoc d s) * C *
    ∑ k, L k * Real.exp (-(blockCTRate d s * ((tdist k.1.1.1.1 j.1.1.1 - 2) / s)))
  let ε := (Fintype.card (RegionalFreeCoord (s := s) R) : ℝ) *
    (2 * Real.exp (-(coercLoc d s * r ^ 2 / 2)))
  let D := α * Real.exp (α * η) * (Real.exp (2 * (C * p * η)) * A) +
    (A - 1) * (4 * (A + 4) * (C * p))
  let H := (G + 2 * B * (Real.sqrt (C * Real.exp (C * η ^ 2)) * Real.sqrt ε)) / (1 - ε)
  have hCap (x : ℝ) (hx : x ∈ Set.Icc a b) : |x| ≤ p :=
    abs_le.mpr ⟨(abs_le.mp ha).1.trans hx.1, hx.2.trans (abs_le.mp hb).2⟩
  have hActive (x : ℝ) (k : RegionalFreeCoord (s := s) R) : Function.update e j x k.1 = 0 := by
    have hk : k.1 ≠ j := fun h => hj (h ▸ k.2)
    rw [Function.update_of_ne hk, he k]
  have hFrozen (x : ℝ) (hx : x ∈ Set.Icc a b) (k : FreeIdx d s N) (hk : blk k.1.1.1 ∉ R) :
      |Function.update e j x k| ≤ p := by
    by_cases h : k = j
    · subst k
      simpa only [Function.update_self] using hCap x hx
    · simpa only [Function.update_of_ne h] using hExterior k hk h
  have hMeans (x : ℝ) (hx : x ∈ Set.Icc a b) (k : RegionalFreeCoord (s := s) R) :
      |axialPrincipalMean q (Function.update e j x) k| + r ≤ p :=
    axialPrincipalMean_abs_add_le_on_exterior_interval q e j hx k (hMean a (by simp) k) (hMean b (by simp) k)
  have hB₀ : 0 ≤ B := (abs_nonneg (F 0)).trans (hB 0)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hDen : 0 < 1 - ε := sub_pos.mpr hε
  change |m b - m a| ≤ (D * B + H) * (b - a)
  refine abs_sub_le_of_uniform_small_interval_steps hab hη m ?_
  intro x hx y hy hxy
  let δ := |x - y|
  have hδ₀ : 0 ≤ δ := abs_nonneg _
  have hδ : δ ≤ η := hxy
  have hCp : 0 ≤ C * p := mul_nonneg hC hp.le
  have hτ : C * p * δ ≤ C * p * η := mul_le_mul_of_nonneg_left hδ hCp
  have hMu : ∀ t ∈ ({x, y} : Set ℝ), ∀ k : RegionalFreeCoord (s := s) R,
      |axialPrincipalMean q (Function.update e j t) k| + r ≤ p := by
    intro t ht k
    rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ht : t = x ∨ t = y) with h | h
    · rw [h]
      exact hMeans x hx k
    · rw [h]
      exact hMeans y hy k
  have h := abs_cond_specKRBlockChart_exterior_increment_le_coordinate_box hs hd hβ hp hr hpβ R e j hj
    x y (hCap x hx) (hCap y hy) (hActive y) (hFrozen y hy) hMu (hτ.trans hSmall)
    hε F hF hB L hL hLip
  have hδExp : Real.exp (α * δ) - 1 ≤ α * δ * Real.exp (α * η) := by
    have hExpr := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(α * δ))) (Real.exp_nonneg (α * δ))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hExpr
    calc
      _ ≤ α * δ * Real.exp (α * δ) := by linarith only [hExpr]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hδ hα)) (mul_nonneg hα hδ₀)
  have hτExp : Real.exp (2 * (C * p * δ)) * A ≤ Real.exp (2 * (C * p * η)) * A :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ (by norm_num)))
      (Real.exp_nonneg _)
  have hWilson :
      ((Real.exp (α * δ) - 1) * (Real.exp (2 * (C * p * δ)) * A) +
        (A - 1) * (4 * (A + 4) * (C * p * δ))) * B ≤ D * B * δ := by
    have hPos := mul_nonneg (Real.exp_nonneg (2 * (C * p * δ))) (show 0 ≤ A by positivity)
    have hProd := mul_le_mul hδExp hτExp hPos (show 0 ≤ α * δ * Real.exp (α * η) by positivity)
    calc
      _ ≤ (α * δ * Real.exp (α * η) * (Real.exp (2 * (C * p * η)) * A) +
          (A - 1) * (4 * (A + 4) * (C * p * δ))) * B :=
        mul_le_mul_of_nonneg_right (add_le_add hProd le_rfl) hB₀
      _ = _ := by dsimp only [D]; ring
  have hK :
      Real.sqrt (C * Real.exp (C * (x - y) ^ 2)) ≤ Real.sqrt (C * Real.exp (C * η ^ 2)) := by
    have hsquare : (x - y) ^ 2 ≤ η ^ 2 := by
      rw [← sq_abs (x - y)]
      exact (sq_le_sq₀ hδ₀ hη.le).mpr hδ
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsquare hC)) hC)
  have hGauss :
      ((G + 2 * B * (Real.sqrt (C * Real.exp (C * (x - y) ^ 2)) * Real.sqrt ε)) * δ) / (1 - ε) ≤
        H * δ := by
    have hh := mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg ε)
    have hh' := add_le_add (le_refl G) (mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * B by positivity))
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh' hδ₀) hDen.le).trans_eq
      (by dsimp only [H]; ring)
  exact h.trans ((add_le_add hWilson hGauss).trans_eq (by ring))

#print axioms abs_cond_specKRBlockChart_exterior_interval_le
/-- On an admissible exterior interval, the common-chart remainder has
a polynomial weak-coupling slope. Only the proof mesh must be small. -/
theorem abs_cond_specKRBlockChart_exterior_interval_le_polynomial
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β p r η : ℝ}
    (hβ : 1 ≤ β) (hp : 1 ≤ p) (hr : 0 ≤ r) (hη : 0 < η)
    (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β)
    (R : Finset (Block d N)) (e : FreeIdx d s N → ℝ)
    (j : FreeIdx d s N) (hj : blk j.1.1.1 ∉ R) (a b : ℝ) (hab : a ≤ b)
    (ha : |a| ≤ p) (hb : |b| ≤ p)
    (he : ∀ k : RegionalFreeCoord (s := s) R, e k.1 = 0)
    (hExterior : ∀ k : FreeIdx d s N, blk k.1.1.1 ∉ R → k ≠ j → |e k| ≤ p)
    (hMean : ∀ t ∈ ({a, b} : Set ℝ), ∀ k : RegionalFreeCoord (s := s) R,
      |axialPrincipalMean (fun i => blk i.1.1.1 ∈ R) (Function.update e j t) k| + r ≤ p)
    (hSmall : (16 * d * (s : ℝ) ^ 2) * p * η ≤ 1 / 4)
    (hε : (Fintype.card (RegionalFreeCoord (s := s) R) : ℝ) *
      (2 * Real.exp (-(coercLoc d s * r ^ 2 / 2))) < 1)
    (F : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R) → ℝ)
    (hF : Measurable F) {B : ℝ} (hB : ∀ y, |F y| ≤ B)
    (L : RegionalFreeCoord (s := s) R → ℝ) (hL : ∀ k, 0 ≤ L k)
    (hLip : ∀ y z : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R),
      |F y - F z| ≤ ∑ k, L k * |y.ofLp k - z.ofLp k|) :
    let S := {y : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R) | ∀ k, |y.ofLp k| ≤ p}
    let W (t : ℝ) := cond (specKRBlockChartMeasure β (fun _ => 1) R
      (regionalChartExterior β R (Function.update e j t))) S
    let E := 84 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) * (4 * d * Fintype.card (RL d s N R)) +
      6 * (Fintype.card (RL d s N R) : ℝ) * ((s : ℝ) * p / Real.sqrt β) ^ 2
    let C := (16 * d * (s : ℝ) ^ 2)
    let α := 96 * (d : ℝ) * (s : ℝ) ^ 3 * p ^ 2 / Real.sqrt β
    let G := (2 / coercLoc d s) * C *
      ∑ k, L k * Real.exp (-(blockCTRate d s * ((tdist k.1.1.1.1 j.1.1.1 - 2) / s)))
    let ε := (Fintype.card (RegionalFreeCoord (s := s) R) : ℝ) *
      (2 * Real.exp (-(coercLoc d s * r ^ 2 / 2)))
    let n := (Fintype.card (RL d s N R) : ℝ)
    let K := 96 * Real.exp 1^3 * (d : ℝ) * (s : ℝ)^3 +
      64 * Real.exp 1 * (Real.exp 1 + 4) * (d : ℝ) * (s : ℝ)^2 * n *
        (336 * (d : ℝ) * (s : ℝ)^3 + 6 * (s : ℝ)^2)
    let H := (G + 2 * B * (Real.sqrt (C * Real.exp (C * η ^ 2)) * Real.sqrt ε)) / (1 - ε)
    α * η ≤ 1 → E ≤ 1 →
    |(∫ y, F y ∂(W b)) - ∫ y, F y ∂(W a)| ≤
      (Real.exp 1 * K * (p^4 / Real.sqrt β) * B + H) * (b - a) := by
  dsimp only
  intro hD hE
  have hCoef :=
    wilsonChartIntervalCoefficient_le_displacement (β := β) (p := p)
      (d := (d : ℝ)) (s := (s : ℝ)) (n := (Fintype.card (RL d s N R) : ℝ))
      hβ hp (by positivity) (by positivity) (by positivity) hη hD hE
      (by linarith only [hSmall])
  have hB₀ : 0 ≤ B := (abs_nonneg (F 0)).trans (hB 0)
  have hOld := abs_cond_specKRBlockChart_exterior_interval_le hs hd
    (zero_lt_one.trans_le hβ) (zero_lt_one.trans_le hp) hr hη hpβ R e j hj a b hab ha hb
    he hExterior hMean hSmall hε F hF hB L hL hLip
  exact hOld.trans (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right hCoef hB₀) le_rfl) (sub_nonneg.mpr hab))

#print axioms abs_cond_specKRBlockChart_exterior_interval_le_polynomial


/-- The response of the exact common-box Wilson law to several frozen
exterior changes is bounded by the sum of their coordinate responses.
A single weighted envelope certifies all intermediate mean margins. -/
theorem abs_cond_specKRBlockChart_exterior_hybrid_le
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β p r η : ℝ}
    (hβ : 0 < β) (hp : 0 < p) (hr : 0 ≤ r) (hη : 0 < η)
    (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β)
    (R : Finset (Block d N)) (e e' ρ : FreeIdx d s N → ℝ)
    (he : ∀ k : RegionalFreeCoord (s := s) R, e k.1 = 0)
    (he' : ∀ k : RegionalFreeCoord (s := s) R, e' k.1 = 0)
    (hExterior : ∀ k : FreeIdx d s N, blk k.1.1.1 ∉ R → |e k| ≤ p ∧ |e' k| ≤ p)
    (hDelta : ∀ k, |e' k - e k| ≤ ρ k)
    (hMargin : ∀ i : RegionalFreeCoord (s := s) R,
      |axialPrincipalMean (fun k => blk k.1.1.1 ∈ R) e i| +
        (∑ j, |axialPrincipalResponse (fun k => blk k.1.1.1 ∈ R) i j| * ρ j) + r ≤ p)
    (hSmall : (16 * d * (s : ℝ) ^ 2) * p * η ≤ 1 / 4)
    (hε : (Fintype.card (RegionalFreeCoord (s := s) R) : ℝ) *
      (2 * Real.exp (-(coercLoc d s * r ^ 2 / 2))) < 1)
    (F : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R) → ℝ)
    (hF : Measurable F) {B : ℝ} (hB : ∀ y, |F y| ≤ B)
    (L : RegionalFreeCoord (s := s) R → ℝ) (hL : ∀ k, 0 ≤ L k)
    (hLip : ∀ y z : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R),
      |F y - F z| ≤ ∑ k, L k * |y.ofLp k - z.ofLp k|) :
    let S := {y : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R) | ∀ k, |y.ofLp k| ≤ p}
    let W (z : FreeIdx d s N → ℝ) := cond (specKRBlockChartMeasure β (fun _ => 1) R
      (regionalChartExterior β R z)) S
    let A := Real.exp (84 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) * (4 * d * Fintype.card (RL d s N R)) +
      6 * (Fintype.card (RL d s N R) : ℝ) * ((s : ℝ) * p / Real.sqrt β) ^ 2)
    let C := (16 * d * (s : ℝ) ^ 2)
    let α := 96 * (d : ℝ) * (s : ℝ) ^ 3 * p ^ 2 / Real.sqrt β
    let G (j : FreeIdx d s N) := (2 / coercLoc d s) * C *
      ∑ k, L k * Real.exp (-(blockCTRate d s * ((tdist k.1.1.1.1 j.1.1.1 - 2) / s)))
    let ε := (Fintype.card (RegionalFreeCoord (s := s) R) : ℝ) *
      (2 * Real.exp (-(coercLoc d s * r ^ 2 / 2)))
    let D := α * Real.exp (α * η) * (Real.exp (2 * (C * p * η)) * A) +
      (A - 1) * (4 * (A + 4) * (C * p))
    let H (j : FreeIdx d s N) :=
      (G j + 2 * B * (Real.sqrt (C * Real.exp (C * η ^ 2)) * Real.sqrt ε)) / (1 - ε)
    |(∫ y, F y ∂(W e')) - ∫ y, F y ∂(W e)| ≤
      ∑ j, (D * B + H j) * |e' j - e j| := by
  let q := fun k : FreeIdx d s N => blk k.1.1.1 ∈ R
  let S := {y : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R) | ∀ k, |y.ofLp k| ≤ p}
  let W (z : FreeIdx d s N → ℝ) := cond (specKRBlockChartMeasure β (fun _ => 1) R
    (regionalChartExterior β R z)) S
  let f (z : FreeIdx d s N → ℝ) := ∫ y, F y ∂(W z)
  let A := Real.exp (84 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) * (4 * d * Fintype.card (RL d s N R)) +
    6 * (Fintype.card (RL d s N R) : ℝ) * ((s : ℝ) * p / Real.sqrt β) ^ 2)
  let C := (16 * d * (s : ℝ) ^ 2)
  let α := 96 * (d : ℝ) * (s : ℝ) ^ 3 * p ^ 2 / Real.sqrt β
  let G (j : FreeIdx d s N) := (2 / coercLoc d s) * C *
    ∑ k, L k * Real.exp (-(blockCTRate d s * ((tdist k.1.1.1.1 j.1.1.1 - 2) / s)))
  let ε := (Fintype.card (RegionalFreeCoord (s := s) R) : ℝ) *
    (2 * Real.exp (-(coercLoc d s * r ^ 2 / 2)))
  let D := α * Real.exp (α * η) * (Real.exp (2 * (C * p * η)) * A) +
    (A - 1) * (4 * (A + 4) * (C * p))
  let H (j : FreeIdx d s N) :=
    (G j + 2 * B * (Real.sqrt (C * Real.exp (C * η ^ 2)) * Real.sqrt ε)) / (1 - ε)
  change |f e' - f e| ≤ ∑ j, (D * B + H j) * |e' j - e j|
  refine abs_sub_le_sum_coordinate_replacements f e e' (fun j => D * B + H j) ?_
  intro j z hHybrid hzj
  by_cases hj : blk j.1.1.1 ∈ R
  · have hEq : e' j = e j := (he' ⟨j, hj⟩).trans (he ⟨j, hj⟩).symm
    have hId : Function.update z j (e' j) = z := by
      rw [hEq, ← hzj, Function.update_eq_self]
    rw [hId, hEq]
    simp
  · have hz k : |z k - e k| ≤ ρ k := by
      rcases hHybrid k with h | h
      · rw [h, sub_self, abs_zero]
        exact (abs_nonneg _).trans (hDelta k)
      · rw [h]
        exact hDelta k
    have hUpd (t : ℝ) (ht : t = e j ∨ t = e' j) (k : FreeIdx d s N) :
        |Function.update z j t k - e k| ≤ ρ k := by
      by_cases hk : k = j
      · subst k
        rw [Function.update_self]
        rcases ht with ht | ht
        · rw [ht, sub_self, abs_zero]
          exact (abs_nonneg _).trans (hDelta j)
        · rw [ht]
          exact hDelta j
      · rw [Function.update_of_ne hk]
        exact hz k
    have hZ (k : RegionalFreeCoord (s := s) R) : z k.1 = 0 :=
      (hHybrid k.1).elim (fun h => h.trans (he k)) (fun h => h.trans (he' k))
    have hExt (k : FreeIdx d s N) (hk : blk k.1.1.1 ∉ R) (hkj : k ≠ j) : |z k| ≤ p := by
      rcases hHybrid k with h | h
      · rw [h]
        exact (hExterior k hk).1
      · rw [h]
        exact (hExterior k hk).2
    have hMean (t : ℝ) (ht : t = e j ∨ t = e' j) (i : RegionalFreeCoord (s := s) R) :
        |axialPrincipalMean q (Function.update z j t) i| + r ≤ p :=
      axialPrincipalMean_margin_of_exterior_envelope q e (Function.update z j t) ρ i (hUpd t ht) (hMargin i)
    have hStart : Function.update z j (e j) = z := by rw [← hzj, Function.update_eq_self]
    rcases le_total (e j) (e' j) with h | h
    · have hh := abs_cond_specKRBlockChart_exterior_interval_le hs hd hβ hp hr hη hpβ R z j hj
        (e j) (e' j) h (hExterior j hj).1 (hExterior j hj).2 hZ hExt
        (fun t ht => hMean t (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ht))
        hSmall hε F hF hB L hL hLip
      dsimp only at hh
      rw [hStart] at hh
      simpa only [abs_of_nonneg (sub_nonneg.mpr h)] using hh
    · have hh := abs_cond_specKRBlockChart_exterior_interval_le hs hd hβ hp hr hη hpβ R z j hj
        (e' j) (e j) h (hExterior j hj).2 (hExterior j hj).1 hZ hExt
        (fun t ht => hMean t (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm] using ht))
        hSmall hε F hF hB L hL hLip
      dsimp only at hh
      rw [hStart] at hh
      rw [abs_sub_comm]
      simpa only [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] using hh

#print axioms abs_cond_specKRBlockChart_exterior_hybrid_le

/-- The exact common-box response along hybrid exteriors retains a
polynomial weak-coupling slope for its chart error. -/
theorem abs_cond_specKRBlockChart_exterior_hybrid_le_polynomial
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β p r η : ℝ}
    (hβ : 1 ≤ β) (hp : 1 ≤ p) (hr : 0 ≤ r) (hη : 0 < η)
    (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β)
    (R : Finset (Block d N)) (e e' ρ : FreeIdx d s N → ℝ)
    (he : ∀ k : RegionalFreeCoord (s := s) R, e k.1 = 0)
    (he' : ∀ k : RegionalFreeCoord (s := s) R, e' k.1 = 0)
    (hExterior : ∀ k : FreeIdx d s N, blk k.1.1.1 ∉ R → |e k| ≤ p ∧ |e' k| ≤ p)
    (hDelta : ∀ k, |e' k - e k| ≤ ρ k)
    (hMargin : ∀ i : RegionalFreeCoord (s := s) R,
      |axialPrincipalMean (fun k => blk k.1.1.1 ∈ R) e i| +
        (∑ j, |axialPrincipalResponse (fun k => blk k.1.1.1 ∈ R) i j| * ρ j) + r ≤ p)
    (hSmall : (16 * d * (s : ℝ) ^ 2) * p * η ≤ 1 / 4)
    (hε : (Fintype.card (RegionalFreeCoord (s := s) R) : ℝ) *
      (2 * Real.exp (-(coercLoc d s * r ^ 2 / 2))) < 1)
    (F : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R) → ℝ)
    (hF : Measurable F) {B : ℝ} (hB : ∀ y, |F y| ≤ B)
    (L : RegionalFreeCoord (s := s) R → ℝ) (hL : ∀ k, 0 ≤ L k)
    (hLip : ∀ y z : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R),
      |F y - F z| ≤ ∑ k, L k * |y.ofLp k - z.ofLp k|) :
    let S := {y : EuclideanSpace ℝ (RegionalFreeCoord (s := s) R) | ∀ k, |y.ofLp k| ≤ p}
    let W (z : FreeIdx d s N → ℝ) := cond (specKRBlockChartMeasure β (fun _ => 1) R
      (regionalChartExterior β R z)) S
    let E := 84 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) * (4 * d * Fintype.card (RL d s N R)) +
      6 * (Fintype.card (RL d s N R) : ℝ) * ((s : ℝ) * p / Real.sqrt β) ^ 2
    let C := (16 * d * (s : ℝ) ^ 2)
    let α := 96 * (d : ℝ) * (s : ℝ) ^ 3 * p ^ 2 / Real.sqrt β
    let G (j : FreeIdx d s N) := (2 / coercLoc d s) * C *
      ∑ k, L k * Real.exp (-(blockCTRate d s * ((tdist k.1.1.1.1 j.1.1.1 - 2) / s)))
    let ε := (Fintype.card (RegionalFreeCoord (s := s) R) : ℝ) *
      (2 * Real.exp (-(coercLoc d s * r ^ 2 / 2)))
    let n := (Fintype.card (RL d s N R) : ℝ)
    let K := 96 * Real.exp 1^3 * (d : ℝ) * (s : ℝ)^3 +
      64 * Real.exp 1 * (Real.exp 1 + 4) * (d : ℝ) * (s : ℝ)^2 * n *
        (336 * (d : ℝ) * (s : ℝ)^3 + 6 * (s : ℝ)^2)
    let H (j : FreeIdx d s N) :=
      (G j + 2 * B * (Real.sqrt (C * Real.exp (C * η ^ 2)) * Real.sqrt ε)) / (1 - ε)
    α * η ≤ 1 → E ≤ 1 →
    |(∫ y, F y ∂(W e')) - ∫ y, F y ∂(W e)| ≤
      ∑ j, (Real.exp 1 * K * (p^4 / Real.sqrt β) * B + H j) * |e' j - e j| := by
  dsimp only
  intro hD hE
  have hCoef :=
    wilsonChartIntervalCoefficient_le_displacement (β := β) (p := p)
      (d := (d : ℝ)) (s := (s : ℝ)) (n := (Fintype.card (RL d s N R) : ℝ))
      hβ hp (by positivity) (by positivity) (by positivity) hη hD hE
      (by linarith only [hSmall])
  have hB₀ : 0 ≤ B := (abs_nonneg (F 0)).trans (hB 0)
  have hOld := abs_cond_specKRBlockChart_exterior_hybrid_le hs hd
    (zero_lt_one.trans_le hβ) (zero_lt_one.trans_le hp) hr hη hpβ R e e' ρ he he'
    hExterior hDelta hMargin hSmall hε F hF hB L hL hLip
  refine hOld.trans (Finset.sum_le_sum fun j _ => ?_)
  exact mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right hCoef hB₀) le_rfl) (abs_nonneg _)

#print axioms abs_cond_specKRBlockChart_exterior_hybrid_le_polynomial

/-- **NON-VACUITY.**  For `d ≥ 2`, every `κ > 0` and every `N` there is a coarse field `v` that is
not pure gauge, has every coarse link within `κ` of `1` (so it is collar-small at every block),
and for which the exterior `e ≡ 1` lies in `RShell v R (8κ²)` for EVERY set of blocks `R`. -/
theorem RShell_nonvacuous (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) :
    ∃ v : Block d N × Fin d → SU2, ¬ IsPureGauge v ∧ (∀ qμ, qd (v qμ) SU2.one ≤ κ) ∧
      ∀ R : Finset (Block d N), (fun _ => (1 : SU2)) ∈ RShell (s := s) v R (8 * κ ^ 2) := by
  obtain ⟨hsmall, _, h3⟩ := homSmall_curved (N := N) hd hκ
  obtain ⟨_, hnp, _⟩ := h3 (fun _ => SU2.one)
  have hcg : cgauge (fun _ => SU2.one) (constV (N := N) (gCurv hd κ)) = constV (gCurv hd κ) := by
    funext qμ
    simp only [cgauge, SU2.one_mul]
    rw [show SU2.inv SU2.one = SU2.one by ext <;> simp [SU2.inv, SU2.one], SU2.mul_one]
  rw [hcg] at hnp
  refine ⟨constV (gCurv hd κ), hnp, fun qμ => hsmall qμ.2, fun R => ?_⟩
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

/-! ## Headline -/

/-- **HEADLINE (Stage 16).**  For `s ≥ 2`, `d ≥ 2`, every torus size `L`:
1. (symmetric-quadratic action) for every region `R` and exterior `e`, `a ↦ S(a ∪ e ∪ v)` satisfies
   `S(a·g at one link) + S(a·g⁻¹ at that link) ≤ 2 S(a) + 2·4d·(1 − Re g)`;
2. (SHARP ONE-BLOCK CONDITIONAL TAIL) for every `v`, every exterior `e` and every certificate `a0`:
   `γ^v_q(e){T_q > T_q(a0 ∪ e ∪ v) + t} ≤ e^{−βt} · entLink(d,β)^{d s^d}`;
3. (SHARP REGION CONDITIONAL TAIL) the same for any finite set `R` of blocks, with the full
   action and exponent `|R| d s^d`;
4. (integrated sharp local bound) `P_v(T_q > θ₀ + t, ext ∈ G) ≤ sharpBound(β,t) · P_v(ext ∈ G)`
   for every measurable exterior event `G` certified at `θ₀`;
5. (sharp recursion) `P_v(T_q > θ₀(κ,θ₁) + t) ≤ sharpBound(β,t) + Σ_{shell} P_v(T_b > θ₁)`;
6. (REGION EXTENSION LEMMA) on `RShell v R θ`, the filling `1` of the whole region gives every
   `q ∈ R` local action `≤ θ₀(κ,θ)`;
7. (exterior-measurability) `RShell` is measurable and blind to the region filling;
8. (TWO-THRESHOLD CONTOUR STEP) `P_v(∀ q ∈ R, T_q > θ_L; ext_R ∈ RShell(θ_S)) ≤
   ρ(β,κ,θ_L,θ_S)^{|R|} · P_v(ext_R ∈ RShell(θ_S))`;
9. (with its residue) `P_v(∀ q ∈ R, T_q > θ_L) ≤ ρ^{|R|} + Σ_{b ∈ outerShell R} P_v(T_b > θ_S)`;
10. (N-uniform counts) `|RL R| ≤ |R| d s^d`, `|outerShell R| ≤ |R|(3^d − 1)`;
11. (closed form) `ρ = exp(−β(θ_L/3 − 32 d² s^d (2κ + (d−1)(s−1) s √(2θ_S))²)) · entLink^{d s^d}`;
12. (non-vacuity) a non-pure-gauge `v` with all coarse links within `κ` has `e ≡ 1 ∈ RShell(8κ²)`
    for every `R`. -/
theorem stage16_small_field (hs : 2 ≤ s) (hd : 2 ≤ d) :
    (∀ (L : ℕ) [NeZero L] (v : Block d L × Fin d → SU2) (R : Finset (Block d L))
      (e : XL d s L R → SU2),
        SymmQuad (4 * d : ℝ) fun a : RL d s L R → SU2 => wilsonDev (mergeR v R a e)) ∧
    (∀ (L : ℕ) [NeZero L] {β t : ℝ}, 0 < β → ∀ (v : Block d L × Fin d → SU2) (q : Block d L)
      (e : EL d s L q → SU2) (a0 : BL d s L q → SU2),
        specKV β v q e {a | Tloc q (mergeV v q a0 e) + t < Tloc q (mergeV v q a e)} ≤
          ENNReal.ofReal (sharpBound d s β t)) ∧
    (∀ (L : ℕ) [NeZero L] {β t : ℝ}, 0 < β → ∀ (v : Block d L × Fin d → SU2)
      (R : Finset (Block d L)) (e : XL d s L R → SU2) (a0 : RL d s L R → SU2),
        specKR β v R e {a | wilsonDev (mergeR v R a0 e) + t < wilsonDev (mergeR v R a e)} ≤
          ENNReal.ofReal (tailBound d β t (R.card * (d * s ^ d)))) ∧
    (∀ (L : ℕ) [NeZero L] {β θ₀ t : ℝ}, 0 < β → ∀ (v : Block d L × Fin d → SU2) (q : Block d L)
      (G : Set (EL d s L q → SU2)), MeasurableSet G →
      (∀ e ∈ G, ∃ a0 : BL d s L q → SU2, Tloc q (mergeV v q a0 e) ≤ θ₀) →
        condLaw5 β v (BigT (s := s) q (θ₀ + t) ∩ extOf q ⁻¹' G) ≤
          ENNReal.ofReal (sharpBound d s β t) * condLaw5 β v (extOf q ⁻¹' G)) ∧
    (∀ (L : ℕ) [NeZero L] {β t θ₁ κ : ℝ}, 0 < β → 0 ≤ κ → ∀ (v : Block d L × Fin d → SU2)
      (q : Block d L), MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v →
        condLaw5 β v (BigT (s := s) q (thetaExt d s κ θ₁ + t)) ≤
          ENNReal.ofReal (sharpBound d s β t) +
            ∑ b ∈ shellBlocks q, condLaw5 β v (BigT (s := s) b θ₁)) ∧
    (∀ (L : ℕ) [NeZero L] {κ θ : ℝ}, 0 ≤ κ → ∀ (R : Finset (Block d L))
      (v : Block d L × Fin d → SU2),
      (∀ q ∈ R, MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v) →
      ∀ e ∈ RShell (s := s) v R θ, ∀ q ∈ R,
        Tloc q (mergeR v R (fun _ => 1) e) ≤ thetaExt d s κ θ) ∧
    (∀ (L : ℕ) [NeZero L] (v : Block d L × Fin d → SU2) (R : Finset (Block d L)) (θ : ℝ),
      MeasurableSet (RShell (s := s) v R θ) ∧
      ∀ (a : RL d s L R → SU2) (e : XL d s L R → SU2),
        e ∈ RShell v R θ ↔ ∀ (y : Site d s L) (κ μ : Fin d), blk y ∉ R →
          (∃ q ∈ R, InCollar q (blk y)) → Tch (blk y) y κ μ → ¬ TchR R y κ μ →
            pdev (mergeR v R a e) y κ μ ≤ θ) ∧
    (∀ (L : ℕ) [NeZero L] {β κ θL θS : ℝ}, 0 < β → 0 ≤ κ → ∀ (R : Finset (Block d L)),
      R.Nonempty → ∀ v : Block d L × Fin d → SU2,
      (∀ q ∈ R, MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v) →
        condLaw5 β v ((⋂ q ∈ R, BigT (s := s) q θL) ∩ extR R ⁻¹' RShell v R θS) ≤
          ENNReal.ofReal (regionRate d s β κ θL θS ^ R.card) *
            condLaw5 β v (extR R ⁻¹' RShell (s := s) v R θS)) ∧
    (∀ (L : ℕ) [NeZero L] {β κ θL θS : ℝ}, 0 < β → 0 ≤ κ → ∀ (R : Finset (Block d L)),
      R.Nonempty → ∀ v : Block d L × Fin d → SU2,
      (∀ q ∈ R, MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v) →
        condLaw5 β v (⋂ q ∈ R, BigT (s := s) q θL) ≤
          ENNReal.ofReal (regionRate d s β κ θL θS ^ R.card) +
            ∑ b ∈ outerShell R, condLaw5 β v (BigT (s := s) b θS)) ∧
    (∀ (L : ℕ) [NeZero L] (R : Finset (Block d L)),
      Fintype.card (RL d s L R) ≤ R.card * (d * s ^ d) ∧
        (outerShell R).card ≤ R.card * (3 ^ d - 1)) ∧
    (∀ β κ θL θS : ℝ, regionRate d s β κ θL θS =
      Real.exp (-(β * (θL / 3 - 32 * (d : ℝ) ^ 2 * (s : ℝ) ^ d *
        (2 * κ + (regLen d s : ℝ) * s * Real.sqrt (2 * θS)) ^ 2))) *
      (Real.exp (1 / 2) * ((Nat.ceil (4 * Real.sqrt (4 * d * β)) : ℝ) + 1) ^ 4) ^ (d * s ^ d)) ∧
    (∀ (L : ℕ) [NeZero L] {κ : ℝ}, 0 < κ → ∃ v : Block d L × Fin d → SU2, ¬ IsPureGauge v ∧
      (∀ qμ, qd (v qμ) SU2.one ≤ κ) ∧
      ∀ R : Finset (Block d L), (fun _ => (1 : SU2)) ∈ RShell (s := s) v R (8 * κ ^ 2)) := by
  have hd1 : 1 ≤ d := by omega
  refine ⟨fun _ _ v R e => symmQuad_mergeR hs v R e,
    fun _ _ _ _ hβ v q e a0 => specKV_tail_sharp hs hd1 hβ v q e a0,
    fun _ _ _ _ hβ v R e a0 => specKR_tail_sharp hs hd1 hβ v R e a0,
    fun _ _ _ _ _ hβ v q _ hG hcert => condLaw5_bigT_good_sharp hs hd1 hβ v q hG hcert,
    fun _ _ _ _ _ _ hβ hκ v q hv => condLaw5_bigT_le_shell_sharp hs hd1 hβ hκ v q hv,
    fun _ _ _ _ hκ R v hv e he q hq => Tloc_mergeR_one_le hκ hv he hq,
    fun _ _ v R θ => ⟨measurableSet_RShell v R θ, fun a e => mem_RShell_iff v R θ a e⟩,
    fun _ _ _ _ _ _ hβ hκ R hR v hv => condLaw5_allBad_RShell_le hs hd1 hβ hκ hR hv,
    fun _ _ _ _ _ _ hβ hκ R hR v hv => condLaw5_allBad_le hs hd1 hβ hκ hR hv,
    fun _ _ R => ⟨card_RL_le R, card_outerShell_le R⟩,
    fun β κ θL θS => by unfold regionRate entLink; rw [thetaExt_eq],
    fun _ _ _ hκ => RShell_nonvacuous hd hκ⟩

end MathIR.YM.BalabanStage16

#print axioms MathIR.YM.BalabanStage16.a0_mul_sym
#print axioms MathIR.YM.BalabanStage16.a0_le_one
#print axioms MathIR.YM.BalabanStage16.pdev_sym_le
#print axioms MathIR.YM.BalabanStage16.measurable_expw
#print axioms MathIR.YM.BalabanStage16.exp_add_exp_ge
#print axioms MathIR.YM.BalabanStage16.lintegral_update_ge
#print axioms MathIR.YM.BalabanStage16.lmarginal_ge
#print axioms MathIR.YM.BalabanStage16.lintegral_exp_ge
#print axioms MathIR.YM.BalabanStage16.gibbs_tail_le
#print axioms MathIR.YM.BalabanStage16.zetaH_ge
#print axioms MathIR.YM.BalabanStage16.unitVec_ne_zero
#print axioms MathIR.YM.BalabanStage16.pdev_update_sym
#print axioms MathIR.YM.BalabanStage16.wilsonDev_update_sym
#print axioms MathIR.YM.BalabanStage16.mergeV_update
#print axioms MathIR.YM.BalabanStage16.symmQuad_mergeV
#print axioms MathIR.YM.BalabanStage16.mergeR_block
#print axioms MathIR.YM.BalabanStage16.mergeR_off
#print axioms MathIR.YM.BalabanStage16.mergeR_update
#print axioms MathIR.YM.BalabanStage16.symmQuad_mergeR
#print axioms MathIR.YM.BalabanStage16.one_le_entLink
#print axioms MathIR.YM.BalabanStage16.zetaH_inv_le
#print axioms MathIR.YM.BalabanStage16.tail_ent_le
#print axioms MathIR.YM.BalabanStage16.specKV_tail_sharp
#print axioms MathIR.YM.BalabanStage16.card_RL_le
#print axioms MathIR.YM.BalabanStage16.specKR_tail_sharp
#print axioms MathIR.YM.BalabanStage16.condLaw5_bigT_good_sharp
#print axioms MathIR.YM.BalabanStage16.condLaw5_bigT_le_sharp
#print axioms MathIR.YM.BalabanStage16.condLaw5_bigT_le_shell_sharp
#print axioms MathIR.YM.BalabanStage16.iSup_bigT_le_shell_sharp
#print axioms MathIR.YM.BalabanStage16.wilsonDev_splitR
#print axioms MathIR.YM.BalabanStage16.abs_beta_TR_sub_regionalChartQuadratic_le
#print axioms MathIR.YM.BalabanStage16.abs_beta_TR_diff_sub_axialK_diff_le
#print axioms MathIR.YM.BalabanStage16.abs_deriv_unscaledChart_plaquette_add_signed_curl_le
#print axioms MathIR.YM.BalabanStage16.abs_deriv_TR_unscaledChartField_sub_axialLinkScore_le
#print axioms MathIR.YM.BalabanStage16.abs_deriv_beta_TR_fineCfg_sub_axialLinkScore_le
#print axioms MathIR.YM.BalabanStage16.abs_centered_TR_fineCfg_step_sub_axial_le
#print axioms MathIR.YM.BalabanStage16.regionalAxialLinkScore_ext0_sub_eq_axialK
#print axioms MathIR.YM.BalabanStage16.abs_centered_TR_free_step_sub_axialK_le
#print axioms MathIR.YM.BalabanStage16.specKR_eq_withDensity_exp_logDensity
#print axioms MathIR.YM.BalabanStage16.abs_specKRLogDensity_step_add_axialK_le
#print axioms MathIR.YM.BalabanStage16.lintegral_specKR_upperGnomonicChart
#print axioms MathIR.YM.BalabanStage16.map_specKRUpperChartMeasure
#print axioms MathIR.YM.BalabanStage16.specKRUpperChartMeasure_eq_withDensity_exp_logDensity
#print axioms MathIR.YM.BalabanStage16.abs_specKRUpperChartLogDensity_sub_add_axialK_le
#print axioms MathIR.YM.BalabanStage16.measurePreserving_regionalChartEquiv
#print axioms MathIR.YM.BalabanStage16.specKRBlockChartMeasure_eq_withDensity
#print axioms MathIR.YM.BalabanStage16.specKRBlockChartMeasure_eq_withDensity_exp_logDensity
#print axioms MathIR.YM.BalabanStage16.abs_specKRBlockChartLogDensity_ratio_sub_axialGaussian_ratio_le
#print axioms MathIR.YM.BalabanStage16.cond_specKRBlockChart_axialPrincipalGaussian_comparison
#print axioms MathIR.YM.BalabanStage16.abs_specKRBlockChart_mixed_update_sub_axialPrincipalGaussian_le
#print axioms MathIR.YM.BalabanStage16.cond_specKRBlockChart_axialExteriorTilt_comparison
#print axioms MathIR.YM.BalabanStage16.specKRBlockChartMeasure_box_eq_specKR_fillingBox
#print axioms MathIR.YM.BalabanStage16.one_sub_specKRBlockChartMeasure_box_le_sum_chord_tails
#print axioms MathIR.YM.BalabanStage16.links_off_of_not_tchR
#print axioms MathIR.YM.BalabanStage16.plaqT_mergeR_of_not_tchR
#print axioms MathIR.YM.BalabanStage16.FR_mergeR
#print axioms MathIR.YM.BalabanStage16.term_nonneg
#print axioms MathIR.YM.BalabanStage16.card_filter_tch_le
#print axioms MathIR.YM.BalabanStage16.sum_Tloc_eq
#print axioms MathIR.YM.BalabanStage16.sum_Tloc_le_TR
#print axioms MathIR.YM.BalabanStage16.TR_le_sum_Tloc
#print axioms MathIR.YM.BalabanStage16.mem_RShell_iff
#print axioms MathIR.YM.BalabanStage16.measurableSet_RShell
#print axioms MathIR.YM.BalabanStage16.mergeR_tree
#print axioms MathIR.YM.BalabanStage16.mergeR_axLink
#print axioms MathIR.YM.BalabanStage16.mergeV_extOf_mergeR_one
#print axioms MathIR.YM.BalabanStage16.qd_internal_le_of_RShell
#print axioms MathIR.YM.BalabanStage16.qd_straddle_le_of_RShell
#print axioms MathIR.YM.BalabanStage16.mem_BE_of_RShell
#print axioms MathIR.YM.BalabanStage16.Tloc_mergeR_one_le
#print axioms MathIR.YM.BalabanStage16.tailBound_region_eq
#print axioms MathIR.YM.BalabanStage16.specKR_allBad_le
#print axioms MathIR.YM.BalabanStage16.condLaw5_allBad_RShell_le
#print axioms MathIR.YM.BalabanStage16.card_outerShell_le
#print axioms MathIR.YM.BalabanStage16.mergeR_mem_bigT_of_not_RShell
#print axioms MathIR.YM.BalabanStage16.condLaw5_RShell_compl_le
#print axioms MathIR.YM.BalabanStage16.condLaw5_allBad_le
#print axioms MathIR.YM.BalabanStage16.mergeR_ext
#print axioms MathIR.YM.BalabanStage16.RShell_nonvacuous
#print axioms MathIR.YM.BalabanStage16.stage16_small_field
