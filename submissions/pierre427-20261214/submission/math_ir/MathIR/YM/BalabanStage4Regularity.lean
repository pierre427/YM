/-
  MathIR/YM/BalabanStage4Regularity.lean
  --------------------------------------
  Bałaban programme, Stage 4 (bridge round 2, 2026-12-02).  `leanprover/lean4:v4.32.0`, Mathlib.
  Builds on `BalabanStage3BackgroundField` (imported, not edited).
  Report: `ym_bridge_round2/BALABAN_STAGE4_REPORT.md`.

  Kernel-checked (axioms `propext, Classical.choice, Quot.sound` only):
  1. `large_field_ref` DISCHARGED.  `mvGauss_box_complement`: for any PSD covariance `S` with
     `S i i ≤ σ²`, `N(0,S)` gives the complement of the box `{|A_i| ≤ p}` mass
     `≤ 2·n·e^{−p²/(2σ²)}` (Chernoff via `mgf_gaussianReal`, two tails, union bound over the
     `n` coordinates).  `refGauss_large_field`: under Stage 3's hypotheses,
     `refGauss U a ((smallField p)ᶜ) ≤ largeFieldBound = 2·(3d(sN)^d)·e^{−p² m/2}`,
     `m = bgCoerc d a ε` (from `G_U(p,p) ≤ 1/m`, `inv_diag_le_of_coercive`: coercivity `m`
     bounds the diagonal of the inverse).
     `WilsonBackgroundBridge.ofSmallLinks` is a constructor that FILLS `large_field_ref` and
     the guard `H_posDef` (the Stage 3 structure itself is not edited).
  2. THE REGULARITY LEMMA (Bałaban), on the actual torus `(ℤ/sNℤ)^d`, blocks of side `s`,
     actual quaternion `SU2`.  `axGauge U` is an explicit block-axial (maximal-tree) gauge
     transformation (`axG`, recursion on the first nonzero in-block coordinate), equal to `1`
     at every block corner.  With `W = gaugeT (axGauge U) U`:
     - `tree_link`: every in-block tree link of `W` is `1`;
     - `reg_internal_le` (block-local): if every plaquette INSIDE block `q` obeys
       `‖U_p − 1‖ ≤ εp` (gauge invariant), every link inside the block obeys
       `‖W_ℓ − 1‖ ≤ (d−1)(s−1)·εp` (path length × εp; telescoping of plaquettes);
     - `reg_cross_le`: a link crossing from block `q` to `q + e_μ` obeys
       `‖W_ℓ − 1‖ ≤ ‖V(q,μ) − 1‖ + (d−1)(s−1)(1 + 2(d−1)(s−1))·εp`, where `V(q,μ)` is the
       gauge-COVARIANT coarse link (`coarseLink`, straight parallel transport between block
       corners, `coarseLink_gaugeT`);
     - headline `balaban_regularity`: all plaquettes `≤ εp` and all coarse links `≤ εc` ⇒ every
       link of `W` obeys `‖W_ℓ − 1‖ ≤ εc + regConst d s · εp`;
     - `balaban_stage4_coercive`: hence Stage 3's `bgOp_coercive`, decay and positive
       definiteness hold for `W` under the plaquette + coarse-link condition.  The plaquette
       condition is gauge invariant; the coarse-link condition is fine-gauge-invariant only UP
       TO the residual coarse gauge: `V` is coarse-gauge COVARIANT (`coarseLink_gaugeT`), so
       `‖V − 1‖` changes under a gauge transformation that is nontrivial at block corners, and
       the hypothesis is gauge-DEPENDENT at the coarse scale (it is invariant under gauge
       transformations equal to `1` at every corner, `smallCoarse_gaugeT_of_corner_one`);
       `wilsonDev_gaugeT`: `W` has the same Wilson action;
     - `pureGauge_beats_stage3` (non-vacuity): for `s ≥ 2` there is a pure gauge with
       `SmallPlaq 0 ∧ SmallCoarse 0` but `¬ SmallLinks ε` for every `|ε| < 2s`, so the
       headline covers configurations outside Stage 3's hypothesis.
  3. Concrete gauge-covariant block map: `coarseLink U q μ = ∏_{t<s} U(c_q + t e_μ, μ)` with
     `coarseLink_gaugeT` (transforms by the gauge transformation at the block corners) and
     `coarseLink_axGauge` (the block-axial gauge leaves it unchanged) and
     `cross_axis_eq_coarse` (in block-axial gauge the coarse link IS the fine crossing link on the
     block axis).

  classification: derived_lemma.  Classical.
  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - The regularity lemma does NOT give global small links from small plaquettes alone: on the
    torus that is false (flat connections with nontrivial Polyakov loops).  The remaining input is
    smallness of the coarse field `V(q,μ)`, a condition on the next-scale variables.  It is
    coarse-gauge COVARIANT, not invariant: gauge-dependent at the coarse scale.
  - Factor-`s` losses (both from the axial gauge putting a whole holonomy on one fine link):
    the hypothesis `s (εc + regConst·εp) ≤ ε` of `smallLinks_axGauge` needs (a) `εc ≤ ε/s`,
    while a smooth background of block-unit size `ε` has `‖V − 1‖ ≈ ε`, so `SmallCoarse` fails
    by a factor `s` in the target regime; and (b) crossing links cost `≈ 2(d−1)²F` at block-unit
    curvature `F` (`εp = F/s²`) against the needed `ε/s`.  Uniform in `N`, NOT uniform in `s`;
    harmless only for a fixed small block side.
  - The coarse map is the simplest covariant one (straight path from the block corner), not
    Bałaban's averaged / non-linear `Q(U)`; Stage 3's chart-hemisphere conditioning is NOT
    replaced in Lean (the conditional law given `V` is not constructed); see the report.
  - The Faddeev–Popov determinant, the curvature terms of the true Hessian and `quad_approx`
    remain open.  The bridge is still a hypothesis; only its `large_field_ref` field is now a
    theorem.  `large_field_cond` (the Wilson-side tail) is NOT discharged.
  - `largeFieldBound` is extensive (`∝ 3d(sN)^d`): it is `< 1` only once
    `p² > (4/m)·log(6d(sN)^d)`.
  - Single scale; no induction, no mass gap.
  - Does NOT verify `src/mlx2/` inference runtime code (`scope: "mlx2_runtime"` is separate).
-/
import MathIR.YM.BalabanStage3BackgroundField


open scoped BigOperators
open Finset
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.BalabanStage4Regularity

open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.SU2WilsonMeasureAndGauge

/-! ## 1. Discharging `large_field_ref`: Gaussian tails -/

/-- One-sided Gaussian tail (Chernoff): if `X` has law `N(0,v)` with `v ≤ σ²`, then
`P(X ≥ p) ≤ e^{−p²/(2σ²)}` for `p ≥ 0`. -/
theorem gauss_upper_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {v : NNReal} (hX : P.map X = gaussianReal 0 v) {σ2 p : ℝ} (hσ : 0 < σ2)
    (hv : (v : ℝ) ≤ σ2) (hp : 0 ≤ p) :
    P.real {ω | p ≤ X ω} ≤ Real.exp (-(p ^ 2 / (2 * σ2))) := by
  set t := p / σ2 with ht
  have ht0 : 0 ≤ t := div_nonneg hp hσ.le
  have hint : Integrable (fun ω => Real.exp (t * X ω)) P := by
    rw [← mgf_pos_iff, mgf_gaussianReal hX]; exact Real.exp_pos _
  refine (measure_ge_le_exp_mul_mgf p ht0 hint).trans ?_
  rw [mgf_gaussianReal hX, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hvt : (v : ℝ) * t ^ 2 ≤ σ2 * t ^ 2 := mul_le_mul_of_nonneg_right hv (sq_nonneg t)
  have e : -t * p + σ2 * t ^ 2 / 2 = -(p ^ 2 / (2 * σ2)) := by
    rw [ht]; field_simp; ring
  nlinarith

/-- Two-sided Gaussian tail: `P(|X| > p) ≤ 2 e^{−p²/(2σ²)}`. -/
theorem gauss_two_sided_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hXm : Measurable X) {v : NNReal}
    (hX : P.map X = gaussianReal 0 v) {σ2 p : ℝ} (hσ : 0 < σ2) (hv : (v : ℝ) ≤ σ2) (hp : 0 ≤ p) :
    P.real {ω | p < |X ω|} ≤ 2 * Real.exp (-(p ^ 2 / (2 * σ2))) := by
  have hneg : P.map (fun ω => -X ω) = gaussianReal 0 v := by
    have : (fun ω => -X ω) = (fun x : ℝ => -x) ∘ X := rfl
    rw [this, ← Measure.map_map measurable_neg hXm, hX, gaussianReal_map_neg, neg_zero]
  have h1 := gauss_upper_tail hX hσ hv hp
  have h2 := gauss_upper_tail hneg hσ hv hp
  have hsub : {ω | p < |X ω|} ⊆ {ω | p ≤ X ω} ∪ {ω | p ≤ -X ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω
    rcases le_or_gt 0 (X ω) with h | h
    · left; rw [abs_of_nonneg h] at hω; exact hω.le
    · right; rw [abs_of_neg h] at hω; exact hω.le
  calc P.real {ω | p < |X ω|} ≤ P.real ({ω | p ≤ X ω} ∪ {ω | p ≤ -X ω}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | p ≤ X ω} + P.real {ω | p ≤ -X ω} := measureReal_union_le _ _
    _ ≤ _ := by linarith

/-- **Box complement of a multivariate Gaussian.** For PSD `S` with diagonal `≤ σ²`,
`N(0,S)({A : ∃ i, |A_i| > p}) ≤ 2 n e^{−p²/(2σ²)}`, `n` the number of coordinates. -/
theorem mvGauss_box_complement {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ)
    (hS : S.PosSemidef) {σ2 p : ℝ} (hσ : 0 < σ2) (hdiag : ∀ i, S i i ≤ σ2) (hp : 0 ≤ p) :
    (multivariateGaussian 0 S).real {A : EuclideanSpace ℝ ι | ∀ i, |A.ofLp i| ≤ p}ᶜ ≤
      2 * (Fintype.card ι : ℝ) * Real.exp (-(p ^ 2 / (2 * σ2))) := by
  have hc : {A : EuclideanSpace ℝ ι | ∀ i, |A.ofLp i| ≤ p}ᶜ = ⋃ i, {A | p < |A.ofLp i|} := by
    ext A; simp
  rw [hc]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  have hi : ∀ i, (multivariateGaussian 0 S).real {A : EuclideanSpace ℝ ι | p < |A.ofLp i|} ≤
      2 * Real.exp (-(p ^ 2 / (2 * σ2))) := by
    intro i
    have hmap : (multivariateGaussian 0 S).map (fun x : EuclideanSpace ℝ ι => x.ofLp i) =
        gaussianReal 0 (S i i).toNNReal := by
      simpa using (measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)).map_eq
    refine gauss_two_sided_tail (by fun_prop) hmap hσ ?_ hp
    rw [Real.coe_toNNReal _ (hS.diag_nonneg)]; exact hdiag i
  calc ∑ i, (multivariateGaussian 0 S).real {A : EuclideanSpace ℝ ι | p < |A.ofLp i|}
      ≤ ∑ _i : ι, 2 * Real.exp (-(p ^ 2 / (2 * σ2))) := Finset.sum_le_sum fun i _ => hi i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

variable {d s N : ℕ} [NeZero s] [NeZero N]

omit [NeZero s] [NeZero N] in
theorem tdist_self (x : Site d s N) : tdist x x = 0 := by
  simp [tdist, cdist]

/-- Number of adjoint 1-form coordinates: `|AdjForm d s N| = (sN)^d · d · 3`. -/
theorem card_adjForm : Fintype.card (AdjForm d s N) = (s * N) ^ d * d * 3 := by
  simp [AdjForm, Link, Site, Fintype.card_prod, ZMod.card]

/-- **Diagonal of the inverse of a coercive matrix**: if `⟨f, H f⟩ ≥ m‖f‖²` (`m > 0`) and `H` is
invertible, then `(H⁻¹)_{ii} ≤ 1/m`.  (With `x = H⁻¹ e_i`: `m x_i² ≤ m‖x‖² ≤ ⟨x, Hx⟩ = x_i`.) -/
theorem inv_diag_le_of_coercive {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ)
    (hdet : IsUnit H.det) {m : ℝ} (hm : 0 < m)
    (hco : ∀ f : ι → ℝ, m * ∑ p, f p ^ 2 ≤ ∑ p, f p * H.mulVec f p) (i : ι) :
    H⁻¹ i i ≤ 1 / m := by
  set x := H⁻¹.mulVec (Pi.single i 1) with hxdef
  have hx : H.mulVec x = Pi.single i 1 := by
    rw [hxdef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hxi : x i = H⁻¹ i i := by
    simp [hxdef]
  have hq : ∑ p, x p * H.mulVec x p = x i := by
    rw [hx]; simp [Pi.single_apply]
  have h1 := hco x
  rw [hq] at h1
  have h2 : x i ^ 2 ≤ ∑ p, x p ^ 2 :=
    Finset.single_le_sum (f := fun p => x p ^ 2) (fun p _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← hxi]
  rcases le_or_gt (x i) 0 with h | h
  · exact h.trans (by positivity)
  · rw [le_div_iff₀ hm]
    nlinarith

/-- The explicit large-field bound for the reference Gaussian:
`2 · (3d(sN)^d) · e^{−p² m / 2}` (from `σ² = 1/m`, `inv_diag_le_of_coercive`). -/
noncomputable def largeFieldBound (d s N : ℕ) (m p : ℝ) : ℝ :=
  2 * ((s * N : ℕ) ^ d * d * 3 : ℕ) * Real.exp (-(p ^ 2 * m / 2))

/-- **`large_field_ref` is a theorem.** Under Stage 3's small-link hypotheses, the reference
Gaussian `refGauss U a = N(0, G_U)` puts mass `≤ largeFieldBound d s N m p` outside the
small-field box, `m = bgCoerc d a ε`. -/
theorem refGauss_large_field [NeZero d] (U : Link d s N → SU2) {a ε p : ℝ} (ha : 0 < a)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hU : SmallLinks U ε) (hm : 0 < bgCoerc d a ε) (hp : 0 ≤ p) :
    (refGauss U a (smallField (d := d) (s := s) (N := N) p)ᶜ).toReal ≤
      largeFieldBound d s N (bgCoerc d a ε) p := by
  obtain ⟨hco, hdet, -, hpsd⟩ := balaban_stage3_oneForm_propagator U ha hε0 hε1 hU hm
  have hσ : 0 < 1 / bgCoerc d a ε := by positivity
  have hdiag : ∀ i, refCov U a i i ≤ 1 / bgCoerc d a ε :=
    inv_diag_le_of_coercive _ hdet hm hco
  have h := mvGauss_box_complement (refCov U a) hpsd hσ hdiag hp
  have e1 : p ^ 2 / (2 * (1 / bgCoerc d a ε)) = p ^ 2 * bgCoerc d a ε / 2 := by
    field_simp
  rw [e1, card_adjForm] at h
  exact h

/-- **Constructor filling `large_field_ref` and `H_posDef`.** Every field of Stage 3's
`WilsonBackgroundBridge` that is a statement about the REFERENCE Gaussian or the operator is
now supplied by a theorem under `SmallLinks`; the caller supplies only the Wilson-side data
(`condLaw`, its density, `quad_approx`, `large_field_cond`) and `εL ≥ largeFieldBound`. -/
noncomputable def WilsonBackgroundBridge.ofSmallLinks [NeZero d] (U : Link d s N → SU2)
    {β a p δ εL ε : ℝ} (hβ : 0 < β) (ha : 0 < a) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hU : SmallLinks U ε) (hm : 0 < bgCoerc d a ε) (hp : 0 ≤ p)
    (hεL : largeFieldBound d s N (bgCoerc d a ε) p ≤ εL)
    (condLaw : Measure (EuclideanSpace ℝ (AdjForm d s N))) (condLaw_prob : IsProbabilityMeasure condLaw)
    (w : EuclideanSpace ℝ (AdjForm d s N) → ℝ) (w_meas : Measurable w) (w_nonneg : ∀ A, 0 ≤ w A)
    (density : condLaw = (refGauss U a).withDensity fun A => ENNReal.ofReal (w A)) (r : ℝ)
    (density_formula : ∀ A : EuclideanSpace ℝ (AdjForm d s N),
      w A = r * Real.exp (condLogDensity U β a A.ofLp + halfQF U a A.ofLp))
    (quad_approx : ∀ A ∈ smallField (d := d) (s := s) (N := N) p,
      |condLogDensity U β a A.ofLp - condLogDensity U β a 0 + halfQF U a A.ofLp| ≤ δ)
    (large_field_cond : (condLaw (smallField p)ᶜ).toReal ≤ εL) :
    WilsonBackgroundBridge U β a p δ εL where
  β_pos := hβ
  a_pos := ha
  H_posDef := oneFormOp_posDef_of_smallLinks U ha hε0 hε1 hU hm
  condLaw := condLaw
  condLaw_prob := condLaw_prob
  w := w
  w_meas := w_meas
  w_nonneg := w_nonneg
  density := density
  r := r
  density_formula := density_formula
  quad_approx := quad_approx
  large_field_cond := large_field_cond
  large_field_ref := (refGauss_large_field U ha hε0 hε1 hU hm hp).trans hεL

/-! ## 2. The chordal metric on the quaternion `SU(2)` -/

/-- `SU(2) ⊂ ℝ⁴` as a point of Euclidean `ℝ⁴`. -/
noncomputable def E4 (q : SU2) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 q.toVec4

/-- Chordal distance `qd p q = ‖p − q‖_{ℝ⁴}`; `qd p 1 = √chord p` (`qd_one_eq`). -/
noncomputable def qd (p q : SU2) : ℝ := dist (E4 p) (E4 q)

theorem qd_sq (p q : SU2) :
    qd p q ^ 2 = (p.a0 - q.a0) ^ 2 + (p.a1 - q.a1) ^ 2 + (p.a2 - q.a2) ^ 2 + (p.a3 - q.a3) ^ 2 := by
  unfold qd; rw [EuclideanSpace.dist_sq_eq]
  simp [E4, SU2.toVec4, Fin.sum_univ_four, Real.dist_eq, sq_abs]

theorem qd_nonneg (p q : SU2) : 0 ≤ qd p q := dist_nonneg
theorem qd_comm (p q : SU2) : qd p q = qd q p := dist_comm _ _
theorem qd_triangle (p q r : SU2) : qd p r ≤ qd p q + qd q r := dist_triangle _ _ _
theorem qd_self (p : SU2) : qd p p = 0 := dist_self _

theorem qd_eq_of_sq {a b c e : SU2} (h : qd a b ^ 2 = qd c e ^ 2) : qd a b = qd c e := by
  have := qd_nonneg a b; have := qd_nonneg c e
  nlinarith [sq_nonneg (qd a b - qd c e), sq_nonneg (qd a b + qd c e)]

/-- Right invariance (four-square identity). -/
theorem qd_mul_right (p q r : SU2) : qd (SU2.mul p r) (SU2.mul q r) = qd p q := by
  refine qd_eq_of_sq ?_
  rw [qd_sq, qd_sq]
  simp only [SU2.mul]
  linear_combination ((p.a0 - q.a0) ^ 2 + (p.a1 - q.a1) ^ 2 + (p.a2 - q.a2) ^ 2 +
    (p.a3 - q.a3) ^ 2) * r.norm_sq

/-- Left invariance. -/
theorem qd_mul_left (p q r : SU2) : qd (SU2.mul r p) (SU2.mul r q) = qd p q := by
  refine qd_eq_of_sq ?_
  rw [qd_sq, qd_sq]
  simp only [SU2.mul]
  linear_combination ((p.a0 - q.a0) ^ 2 + (p.a1 - q.a1) ^ 2 + (p.a2 - q.a2) ^ 2 +
    (p.a3 - q.a3) ^ 2) * r.norm_sq

theorem qd_one_sq (p : SU2) : qd p SU2.one ^ 2 = chord p := by
  rw [qd_sq]; simp only [SU2.one, chord]; linear_combination p.norm_sq

theorem qd_one_eq (p : SU2) : qd p SU2.one = Real.sqrt (chord p) := by
  rw [← qd_one_sq, Real.sqrt_sq (qd_nonneg _ _)]

theorem chord_le_of_qd {p : SU2} {e : ℝ} (h : qd p SU2.one ≤ e) : chord p ≤ e ^ 2 := by
  rw [← qd_one_sq]; exact pow_le_pow_left₀ (qd_nonneg _ _) h 2

theorem qd_le_of_chord {p : SU2} {e : ℝ} (he : 0 ≤ e) (h : chord p ≤ e ^ 2) :
    qd p SU2.one ≤ e := by
  rw [qd_one_eq]; exact Real.sqrt_le_sqrt h |>.trans (by rw [Real.sqrt_sq he])

theorem qd_inv_one (p : SU2) : qd (SU2.inv p) SU2.one = qd p SU2.one := by
  rw [← qd_mul_left (SU2.inv p) SU2.one p, SU2.mul_inv_cancel, SU2.mul_one, qd_comm]

/-- Conjugation invariance of the distance to `1` (gauge invariance of plaquette smallness). -/
theorem qd_conj_one (g p : SU2) :
    qd (SU2.mul (SU2.mul g p) (SU2.inv g)) SU2.one = qd p SU2.one := by
  rw [← qd_mul_right _ _ g, SU2.mul_assoc, SU2.inv_mul_cancel, SU2.mul_one, SU2.one_mul,
    ← SU2.mul_one g, SU2.mul_assoc, SU2.one_mul, qd_mul_left]

/-- **One plaquette step.** If `P = A B C⁻¹ D⁻¹` then `‖B − D‖ ≤ ‖P − 1‖ + ‖A − 1‖ + ‖C − 1‖`. -/
theorem qd_plaq_step (A B C D : SU2) :
    qd B D ≤ qd (SU2.mul (SU2.mul (SU2.mul A B) (SU2.inv C)) (SU2.inv D)) SU2.one +
      qd A SU2.one + qd C SU2.one := by
  have h1 : qd (SU2.mul (SU2.mul (SU2.mul A B) (SU2.inv C)) (SU2.inv D)) SU2.one =
      qd (SU2.mul (SU2.mul A B) (SU2.inv C)) D := by
    rw [← qd_mul_right _ _ D, SU2.mul_assoc _ (SU2.inv D), SU2.inv_mul_cancel, SU2.mul_one,
      SU2.one_mul]
  have h2 : qd (SU2.mul (SU2.mul A B) (SU2.inv C)) (SU2.mul B (SU2.inv C)) = qd A SU2.one := by
    have := qd_mul_right A SU2.one (SU2.mul B (SU2.inv C))
    rwa [SU2.one_mul, ← SU2.mul_assoc] at this
  have h3 : qd (SU2.mul B (SU2.inv C)) B = qd C SU2.one := by
    rw [← SU2.mul_one B, SU2.mul_assoc, SU2.one_mul, qd_mul_left, qd_inv_one]
  have t1 := qd_triangle B (SU2.mul B (SU2.inv C)) D
  have t2 := qd_triangle (SU2.mul B (SU2.inv C)) (SU2.mul (SU2.mul A B) (SU2.inv C)) D
  have c1 := qd_comm B (SU2.mul B (SU2.inv C))
  have c2 := qd_comm (SU2.mul B (SU2.inv C)) (SU2.mul (SU2.mul A B) (SU2.inv C))
  linarith

/-! ## 3. Gauge transformations on the torus -/

/-- The quaternion `SU2` as a group (used only as a LOCAL instance, for the `group` tactic). -/
@[reducible] def su2Group : Group SU2 where
  mul := SU2.mul
  one := SU2.one
  inv := SU2.inv
  mul_assoc := SU2.mul_assoc
  one_mul := SU2.one_mul
  mul_one := SU2.mul_one
  inv_mul_cancel := SU2.inv_mul_cancel

attribute [local instance] su2Group

theorem mul_def (p q : SU2) : SU2.mul p q = p * q := rfl
theorem inv_def (p : SU2) : SU2.inv p = p⁻¹ := rfl
theorem one_def : SU2.one = 1 := rfl

/-- Gauge transformation `U^g(x,μ) = g(x) U(x,μ) g(x+e_μ)⁻¹`. -/
def gaugeT (g : Site d s N → SU2) (U : Link d s N → SU2) : Link d s N → SU2 :=
  fun ℓ => SU2.mul (SU2.mul (g ℓ.1) (U ℓ)) (SU2.inv (g (ℓ.1 + unitVec ℓ.2)))

omit [NeZero s] [NeZero N] in
/-- Plaquettes transform by conjugation. -/
theorem plaqT_gaugeT (g : Site d s N → SU2) (U : Link d s N → SU2) (x : Site d s N)
    (μ ν : Fin d) :
    plaqT (gaugeT g U) x μ ν = SU2.mul (SU2.mul (g x) (plaqT U x μ ν)) (SU2.inv (g x)) := by
  simp only [plaqT, gaugeT, mul_def, inv_def]
  rw [show x + unitVec ν + unitVec μ = x + unitVec μ + unitVec ν by abel]
  group

omit [NeZero s] [NeZero N] in
/-- Plaquette smallness is gauge invariant. -/
theorem qd_plaqT_gaugeT (g : Site d s N → SU2) (U : Link d s N → SU2) (x : Site d s N)
    (μ ν : Fin d) : qd (plaqT (gaugeT g U) x μ ν) SU2.one = qd (plaqT U x μ ν) SU2.one := by
  rw [plaqT_gaugeT, qd_conj_one]

theorem halfTr_conj (g p : SU2) : SU2.halfTr (SU2.mul (SU2.mul g p) (SU2.inv g)) = SU2.halfTr p := by
  simp only [SU2.halfTr, SU2.mul, SU2.inv]
  linear_combination p.a0 * g.norm_sq

/-- The Wilson action is gauge invariant. -/
theorem wilsonDev_gaugeT (g : Site d s N → SU2) (U : Link d s N → SU2) :
    wilsonDev (gaugeT g U) = wilsonDev U := by
  unfold wilsonDev
  simp_rw [plaqT_gaugeT, halfTr_conj]

/-- Parallel transport along the straight path `x, x+e_μ, …, x+t e_μ`. -/
def holLine (U : Link d s N → SU2) (x : Site d s N) (μ : Fin d) : ℕ → SU2
  | 0 => SU2.one
  | t + 1 => SU2.mul (holLine U x μ t) (U (x + t • unitVec μ, μ))

omit [NeZero s] [NeZero N] in
/-- Covariance of straight transports: `hol(U^g) = g(x) · hol(U) · g(x + t e_μ)⁻¹`. -/
theorem holLine_gaugeT (g : Site d s N → SU2) (U : Link d s N → SU2) (x : Site d s N)
    (μ : Fin d) (t : ℕ) :
    holLine (gaugeT g U) x μ t =
      SU2.mul (SU2.mul (g x) (holLine U x μ t)) (SU2.inv (g (x + t • unitVec μ))) := by
  induction t with
  | zero => simp only [holLine, zero_smul, add_zero, mul_def, inv_def, one_def]; group
  | succ t ih =>
    simp only [holLine, ih, gaugeT, mul_def, inv_def, succ_nsmul]
    rw [← add_assoc]
    group

/-! ## 4. The coarse field (concrete gauge-covariant block map) -/

/-- Corner of block `q`: the site `s q`. -/
def corner (q : Block d N) : Site d s N := siteEquiv s N d (q, 0)

/-- **Coarse link** of block `q` in direction `μ`: straight parallel transport from the corner of
`q` to the corner of `q + e_μ` (`s` fine links). -/
def coarseLink (U : Link d s N → SU2) (q : Block d N) (μ : Fin d) : SU2 :=
  holLine U (corner q) μ s

/-- In-block position on the axis through the corner. -/
def lineCell (μ : Fin d) (t : Fin s) : Cell d s := Function.update 0 μ t

theorem siteEquiv_lineCell (q : Block d N) (μ : Fin d) (t : ℕ) (ht : t < s) :
    siteEquiv s N d (q, lineCell μ ⟨t, ht⟩) = corner q + t • unitVec μ := by
  induction t with
  | zero =>
    simp only [zero_smul, add_zero, corner, lineCell]
    congr 2
    exact Function.update_eq_self_iff.mpr rfl
  | succ t ih =>
    have ht' : t < s := by omega
    rw [succ_nsmul, ← add_assoc, ← ih ht']
    rw [← siteEquiv_update q (lineCell μ ⟨t, ht'⟩) μ ⟨t + 1, ht⟩ (by simp [lineCell])]
    congr 2
    simp [lineCell]

/-- Crossing a block face: `x + e_μ` lands in block `q + e_μ` at in-block coordinate `0`. -/
theorem siteEquiv_cross (q : Block d N) (r : Cell d s) (μ : Fin d) (h : (r μ).val + 1 = s) :
    siteEquiv s N d (q, r) + unitVec μ =
      siteEquiv s N d (q + Pi.single μ 1, Function.update r μ 0) := by
  funext j
  by_cases hj : j = μ
  · subst hj
    simp only [siteEquiv, Equiv.coe_fn_mk, Pi.add_apply, unitVec, Pi.single_eq_same,
      Function.update_self, coordEquiv_apply, Fin.val_zero, add_zero]
    have hN := NeZero.pos N
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod, ← Nat.mul_mod_mul_left,
      ZMod.natCast_mod]
    push_cast
    have : ((r j).val : ZMod (s * N)) + 1 = (s : ZMod (s * N)) := by
      have := congrArg (fun n : ℕ => (n : ZMod (s * N))) h
      push_cast at this; exact this
    rw [add_assoc, this]; ring
  · simp [siteEquiv, Function.update_of_ne hj, unitVec, Pi.single_eq_of_ne hj]

theorem corner_add_s (q : Block d N) (μ : Fin d) :
    corner (s := s) q + s • unitVec μ = corner (q + Pi.single μ 1) := by
  have hs := NeZero.pos s
  have e : s • unitVec (L := s) (N := N) μ = (s - 1) • unitVec μ + unitVec μ := by
    rw [← succ_nsmul]; congr 1; omega
  rw [e, ← add_assoc]
  rw [← siteEquiv_lineCell q μ (s - 1) (by omega), siteEquiv_cross _ _ _ (by simp [lineCell]; omega)]
  unfold corner
  congr 2
  funext j
  by_cases hj : j = μ
  · subst hj; simp
  · simp [lineCell, Function.update_of_ne hj]

/-- **Gauge covariance of the coarse field**: it transforms by the gauge transformation at the
block corners, `V^g(q,μ) = g(c_q) V(q,μ) g(c_{q+e_μ})⁻¹` (a coarse gauge transformation). -/
theorem coarseLink_gaugeT (g : Site d s N → SU2) (U : Link d s N → SU2) (q : Block d N)
    (μ : Fin d) :
    coarseLink (gaugeT g U) q μ =
      SU2.mul (SU2.mul (g (corner q)) (coarseLink U q μ)) (SU2.inv (g (corner (q + Pi.single μ 1)))) := by
  unfold coarseLink
  rw [holLine_gaugeT, corner_add_s]

/-! ## 5. The block-axial (maximal-tree) gauge -/

/-- Decrement coordinate `κ` of an in-block position. -/
def cellPred (r : Cell d s) (κ : Fin d) : Cell d s :=
  Function.update r κ ⟨(r κ).val - 1, lt_of_le_of_lt (Nat.sub_le _ _) (r κ).isLt⟩

omit [NeZero s] in
theorem cellPred_val_ne {r : Cell d s} {κ j : Fin d} (h : j ≠ κ) : cellPred r κ j = r j := by
  simp [cellPred, Function.update_of_ne h]

omit [NeZero s] in
theorem cellPred_val_self (r : Cell d s) (κ : Fin d) : (cellPred r κ κ).val = (r κ).val - 1 := by
  simp [cellPred]

omit [NeZero s] in
theorem sum_cellPred (r : Cell d s) (κ : Fin d) (F : Finset (Fin d)) (hκ : κ ∈ F)
    (h : (r κ).val ≠ 0) : ∑ j ∈ F, (cellPred r κ j).val + 1 = ∑ j ∈ F, (r j).val := by
  rw [← Finset.add_sum_erase F _ hκ, ← Finset.add_sum_erase F _ hκ, cellPred_val_self]
  have : ∑ j ∈ F.erase κ, (cellPred r κ j).val = ∑ j ∈ F.erase κ, (r j).val :=
    Finset.sum_congr rfl fun j hj => by rw [cellPred_val_ne (Finset.ne_of_mem_erase hj)]
  rw [this]; omega

omit [NeZero s] in
/-- `update (cellPred r κ) κ (r κ) = r`. -/
theorem update_cellPred (r : Cell d s) (κ : Fin d) : Function.update (cellPred r κ) κ (r κ) = r := by
  simp [cellPred]

/-- First nonzero coordinate of an in-block position. -/
noncomputable def firstNZ (r : Cell d s) (h : ∃ j, (r j).val ≠ 0) : Fin d :=
  (Finset.univ.filter fun j => (r j).val ≠ 0).min'
    (by obtain ⟨j, hj⟩ := h; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)

omit [NeZero s] in
theorem firstNZ_spec (r : Cell d s) (h : ∃ j, (r j).val ≠ 0) : (r (firstNZ r h)).val ≠ 0 := by
  unfold firstNZ
  exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun j : Fin d => (r j).val ≠ 0) _)).2

omit [NeZero s] in
theorem firstNZ_le (r : Cell d s) (h : ∃ j, (r j).val ≠ 0) {j : Fin d} (hj : (r j).val ≠ 0) :
    firstNZ r h ≤ j := by
  unfold firstNZ
  exact Finset.min'_le (Finset.univ.filter fun j : Fin d => (r j).val ≠ 0) j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

/-- The block-axial gauge function inside block `q`: `axG(0) = 1`, and
`axG(r) = axG(r − e_κ) · U(r − e_κ, κ)` with `κ` the first nonzero coordinate of `r`.  It is the
parallel transport from the block corner along the axial maximal tree. -/
noncomputable def axG (U : Link d s N → SU2) (q : Block d N) (r : Cell d s) : SU2 :=
  if h : ∃ j, (r j).val ≠ 0 then
    SU2.mul (axG U q (cellPred r (firstNZ r h)))
      (U (siteEquiv s N d (q, cellPred r (firstNZ r h)), firstNZ r h))
  else SU2.one
termination_by ∑ j, (r j).val
decreasing_by
  have := sum_cellPred r (firstNZ r h) Finset.univ (Finset.mem_univ _) (firstNZ_spec r h)
  omega

theorem axG_zero (U : Link d s N → SU2) (q : Block d N) : axG U q 0 = SU2.one := by
  rw [axG]; rw [dif_neg]; push Not; intro j; simp

/-- Tree step: if all coordinates before `ν` vanish, `axG(r + e_ν) = axG(r) · U(r, ν)`. -/
theorem axG_succ (U : Link d s N → SU2) (q : Block d N) (r : Cell d s) (ν : Fin d)
    (hz : ∀ j < ν, (r j).val = 0) (hν : (r ν).val + 1 < s) :
    axG U q (Function.update r ν ⟨(r ν).val + 1, hν⟩) =
      SU2.mul (axG U q r) (U (siteEquiv s N d (q, r), ν)) := by
  set r' := Function.update r ν ⟨(r ν).val + 1, hν⟩ with hr'
  have hne : ∃ j, (r' j).val ≠ 0 := ⟨ν, by simp [r']⟩
  have hz' : ∀ j < ν, (r' j).val = 0 := fun j hj => by
    rw [hr', Function.update_of_ne (ne_of_lt hj)]; exact hz j hj
  have hf : firstNZ r' hne = ν := by
    refine le_antisymm (firstNZ_le r' hne (by simp [r'])) ?_
    by_contra hlt
    push Not at hlt
    exact firstNZ_spec r' hne (hz' _ hlt)
  have hp : cellPred r' ν = r := by
    funext j
    by_cases hj : j = ν
    · subst hj; ext; simp [cellPred, r']
    · rw [cellPred_val_ne hj, hr', Function.update_of_ne hj]
  rw [axG, dif_pos hne, hf, hp]

/-- In-block position of a site. -/
noncomputable def cellOf (x : Site d s N) : Cell d s := ((siteEquiv s N d).symm x).2

/-- **The block-axial gauge transformation on the torus**: `g(x) = axG(blk x, cellOf x)`. -/
noncomputable def axGauge (U : Link d s N → SU2) : Site d s N → SU2 :=
  fun x => axG U (blk x) (cellOf x)

theorem axGauge_site (U : Link d s N → SU2) (q : Block d N) (r : Cell d s) :
    axGauge U (siteEquiv s N d (q, r)) = axG U q r := by
  simp [axGauge, blk, cellOf]

theorem axGauge_corner (U : Link d s N → SU2) (q : Block d N) :
    axGauge U (corner q) = SU2.one := by
  rw [corner, axGauge_site, axG_zero]

/-- The coarse field is untouched by the block-axial gauge. -/
theorem coarseLink_axGauge (U : Link d s N → SU2) (q : Block d N) (μ : Fin d) :
    coarseLink (gaugeT (axGauge U) U) q μ = coarseLink U q μ := by
  rw [coarseLink_gaugeT, axGauge_corner, axGauge_corner, SU2.one_mul,
    show SU2.inv SU2.one = SU2.one by ext <;> simp [SU2.inv, SU2.one], SU2.mul_one]

/-- **Axial gauge condition**: every in-block tree link `(r, ν)` (all coordinates before `ν`
vanish) of `W = U^{axGauge U}` is the identity. -/
theorem tree_link (U : Link d s N → SU2) (q : Block d N) (r : Cell d s) (ν : Fin d)
    (hz : ∀ j < ν, (r j).val = 0) (hν : (r ν).val + 1 < s) :
    gaugeT (axGauge U) U (siteEquiv s N d (q, r), ν) = SU2.one := by
  simp only [gaugeT]
  rw [← siteEquiv_update q r ν ⟨(r ν).val + 1, hν⟩ rfl, axGauge_site, axGauge_site,
    axG_succ U q r ν hz hν]
  exact SU2.mul_inv_cancel _

/-! ## 6. The regularity lemma -/

omit [NeZero s] [NeZero N] in
/-- Plaquette identity used in the telescoping: `plaqT W x κ μ = A B C⁻¹ D⁻¹`. -/
theorem plaqT_unfold (W : Link d s N → SU2) (x : Site d s N) (κ μ : Fin d) :
    plaqT W x κ μ = SU2.mul (SU2.mul (SU2.mul (W (x, κ)) (W (x + unitVec κ, μ)))
      (SU2.inv (W (x + unitVec μ, κ)))) (SU2.inv (W (x, μ))) := rfl

/-- **Regularity lemma inside one block (induction form).** If every plaquette inside block `q`
has `‖U_p − 1‖ ≤ εp`, then in the block-axial gauge every in-block link `(r, μ)` obeys
`‖W_{(r,μ)} − 1‖ ≤ (∑_{j<μ} r_j) · εp`. -/
theorem reg_internal (U : Link d s N → SU2) (q : Block d N) {εp : ℝ}
    (hP : ∀ (r : Cell d s) (κ μ : Fin d), (r κ).val + 1 < s → (r μ).val + 1 < s →
      qd (plaqT U (siteEquiv s N d (q, r)) κ μ) SU2.one ≤ εp)
    (μ : Fin d) : ∀ (n : ℕ) (r : Cell d s), (r μ).val + 1 < s →
      ∑ j ∈ Finset.univ.filter (· < μ), (r j).val = n →
      qd (gaugeT (axGauge U) U (siteEquiv s N d (q, r), μ)) SU2.one ≤ n * εp := by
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
    -- the four links of the plaquette at `r'` in the plane `(κ, μ)`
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
    push_cast
    linarith

/-- `(d−1)(s−1)`: the length of the longest axial-tree path inside a block, minus the last
coordinate. -/
def regLen (d s : ℕ) : ℕ := (d - 1) * (s - 1)

omit [NeZero s] in
theorem sum_lt_le_regLen (r : Cell d s) (μ : Fin d) :
    ∑ j ∈ Finset.univ.filter (· ≠ μ), (r j).val ≤ regLen d s := by
  have hcard : (Finset.univ.filter fun j : Fin d => j ≠ μ).card = d - 1 := by
    rw [Finset.filter_ne' Finset.univ μ, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  calc ∑ j ∈ Finset.univ.filter (· ≠ μ), (r j).val
      ≤ ∑ _j ∈ Finset.univ.filter (· ≠ μ), (s - 1) :=
        Finset.sum_le_sum fun j _ => by have := (r j).isLt; omega
    _ = regLen d s := by rw [Finset.sum_const, hcard, smul_eq_mul, regLen]

omit [NeZero s] in
theorem sum_filter_lt_le (r : Cell d s) (μ : Fin d) :
    ∑ j ∈ Finset.univ.filter (· < μ), (r j).val ≤ ∑ j ∈ Finset.univ.filter (· ≠ μ), (r j).val :=
  Finset.sum_le_sum_of_subset (fun j => by simp only [Finset.mem_filter]; exact fun h => ⟨h.1, ne_of_lt h.2⟩)

/-- **Regularity lemma inside one block (Bałaban), explicit constant.** If every plaquette inside
block `q` obeys `‖U_p − 1‖ ≤ εp` (gauge invariant), then in the block-axial gauge every link
inside the block obeys `‖W_ℓ − 1‖ ≤ (d−1)(s−1) · εp`. -/
theorem reg_internal_le (U : Link d s N → SU2) (q : Block d N) {εp : ℝ} (hεp : 0 ≤ εp)
    (hP : ∀ (r : Cell d s) (κ μ : Fin d), (r κ).val + 1 < s → (r μ).val + 1 < s →
      qd (plaqT U (siteEquiv s N d (q, r)) κ μ) SU2.one ≤ εp)
    (r : Cell d s) (μ : Fin d) (hμ : (r μ).val + 1 < s) :
    qd (gaugeT (axGauge U) U (siteEquiv s N d (q, r), μ)) SU2.one ≤ regLen d s * εp := by
  refine (reg_internal U q hP μ _ r hμ rfl).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hεp
  exact_mod_cast (sum_filter_lt_le r μ).trans (sum_lt_le_regLen r μ)

/-- In temporal gauge, register an ordinary spatial block using the axial frame of its
    left end slice. A bound on its internal spatial plaquettes at time zero and on the
    temporal plaquette chords along an internal link controls that link at time `n`.
    The same spatial frame is used at every time. -/
theorem reg_internal_le_in_left_axial_frame
    (U : ℕ → Link 3 s N → SU2) (q : Block 3 N) {εp εt : ℝ}
    (hεp : 0 ≤ εp)
    (hP : ∀ (r : Cell 3 s) (κ μ : Fin 3), (r κ).val + 1 < s → (r μ).val + 1 < s →
      qd (plaqT (U 0) (siteEquiv s N 3 (q, r)) κ μ) SU2.one ≤ εp)
    (r : Cell 3 s) (μ : Fin 3) (hμ : (r μ).val + 1 < s) (n : ℕ)
    (hT : ∀ k < n,
      qd (U (k + 1) (siteEquiv s N 3 (q, r), μ)) (U k (siteEquiv s N 3 (q, r), μ)) ≤ εt) :
    qd (gaugeT (axGauge (U 0)) (U n) (siteEquiv s N 3 (q, r), μ)) SU2.one ≤
      regLen 3 s * εp + (n : ℝ) * εt := by
  induction n with
  | zero => simpa using reg_internal_le (U 0) q hεp hP r μ hμ
  | succ n ih =>
    let e : Link 3 s N := (siteEquiv s N 3 (q, r), μ)
    let g := axGauge (U 0)
    have hstep : qd (gaugeT g (U (n + 1)) e) (gaugeT g (U n) e) ≤ εt := by
      simpa only [gaugeT, qd_mul_right, qd_mul_left, e] using hT n (Nat.lt_succ_self n)
    have hprev := ih (fun k hk => hT k (Nat.lt_succ_of_lt hk))
    have hdist := qd_triangle (gaugeT g (U (n + 1)) e) (gaugeT g (U n) e) SU2.one
    simp only [Nat.cast_succ]
    change qd (gaugeT g (U (n + 1)) e) SU2.one ≤ _
    linarith

/-- On the block axis, the axial-gauge transport from the corner is trivial up to the last
in-block link. -/
theorem holLine_axial_axis (U : Link d s N → SU2) (q : Block d N) (μ : Fin d) :
    ∀ t, t + 1 ≤ s → holLine (gaugeT (axGauge U) U) (corner q) μ t = SU2.one := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    simp only [holLine]
    rw [ih (by omega), ← siteEquiv_lineCell q μ t (by omega)]
    rw [tree_link U q _ μ (fun j hj => by simp [lineCell, Function.update_of_ne (ne_of_lt hj)])
      (by simp [lineCell]; omega)]
    exact SU2.one_mul _

/-- **In block-axial gauge the coarse link is the fine crossing link on the block axis.** -/
theorem cross_axis_eq_coarse (U : Link d s N → SU2) (q : Block d N) (μ : Fin d) :
    gaugeT (axGauge U) U (siteEquiv s N d (q, lineCell μ ⟨s - 1, by have := NeZero.pos s; omega⟩), μ) =
      coarseLink U q μ := by
  have hs := NeZero.pos s
  rw [← coarseLink_axGauge U q μ]
  unfold coarseLink
  rw [congrArg (holLine (gaugeT (axGauge U) U) (corner q) μ) (show s = (s - 1) + 1 by omega)]
  simp only [holLine]
  rw [holLine_axial_axis U q μ (s - 1) (by omega), SU2.one_mul, siteEquiv_lineCell]

/-- **Regularity for links crossing a block face (induction form).** For a link `(r, μ)` with
`r_μ = s − 1` (it leaves block `q` towards `q + e_μ`):
`‖W − 1‖ ≤ ‖V(q,μ) − 1‖ + (∑_{j≠μ} r_j)(1 + 2(d−1)(s−1)) εp`. -/
theorem reg_cross (U : Link d s N → SU2) {εp : ℝ} (hεp : 0 ≤ εp)
    (hP : ∀ (x : Site d s N) (κ μ : Fin d), qd (plaqT U x κ μ) SU2.one ≤ εp)
    (q : Block d N) (μ : Fin d) : ∀ (n : ℕ) (r : Cell d s), (r μ).val + 1 = s →
      ∑ j ∈ Finset.univ.filter (· ≠ μ), (r j).val = n →
      qd (gaugeT (axGauge U) U (siteEquiv s N d (q, r), μ)) SU2.one ≤
        qd (coarseLink U q μ) SU2.one + n * ((1 + 2 * regLen d s) * εp) := by
  have hint : ∀ (q' : Block d N) (r : Cell d s) (κ : Fin d), (r κ).val + 1 < s →
      qd (gaugeT (axGauge U) U (siteEquiv s N d (q', r), κ)) SU2.one ≤ regLen d s * εp :=
    fun q' r κ h => reg_internal_le U q' hεp (fun r κ μ _ _ => hP _ κ μ) r κ h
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
    have hA := hint q r' κ hr'κs
    have hC : qd (gaugeT (axGauge U) U (x' + unitVec μ, κ)) SU2.one ≤ regLen d s * εp := by
      rw [hxμ]; refine hint _ _ κ ?_
      rw [Function.update_of_ne hκne]; exact hr'κs
    have hstep := qd_plaq_step (gaugeT (axGauge U) U (x', κ))
      (gaugeT (axGauge U) U (x' + unitVec κ, μ)) (gaugeT (axGauge U) U (x' + unitVec μ, κ))
      (gaugeT (axGauge U) U (x', μ))
    rw [← plaqT_unfold, qd_plaqT_gaugeT, hxκ] at hstep
    have hp := hP x' κ μ
    have htri := qd_triangle (gaugeT (axGauge U) U (siteEquiv s N d (q, r), μ))
      (gaugeT (axGauge U) U (x', μ)) SU2.one
    push_cast
    nlinarith

/-- `regConst d s = (d−1)(s−1)(1 + 2(d−1)(s−1))`. -/
def regConst (d s : ℕ) : ℕ := regLen d s * (1 + 2 * regLen d s)

/-- Crossing links, explicit constant. -/
theorem reg_cross_le (U : Link d s N → SU2) {εp : ℝ} (hεp : 0 ≤ εp)
    (hP : ∀ (x : Site d s N) (κ μ : Fin d), qd (plaqT U x κ μ) SU2.one ≤ εp)
    (q : Block d N) (r : Cell d s) (μ : Fin d) (hμ : (r μ).val + 1 = s) :
    qd (gaugeT (axGauge U) U (siteEquiv s N d (q, r), μ)) SU2.one ≤
      qd (coarseLink U q μ) SU2.one + regConst d s * εp := by
  refine (reg_cross U hεp hP q μ _ r hμ rfl).trans ?_
  have h1 : ((∑ j ∈ Finset.univ.filter (· ≠ μ), (r j).val : ℕ) : ℝ) ≤ regLen d s := by
    exact_mod_cast sum_lt_le_regLen r μ
  have h2 : 0 ≤ (1 + 2 * (regLen d s : ℝ)) * εp := by positivity
  have : ((∑ j ∈ Finset.univ.filter (· ≠ μ), (r j).val : ℕ) : ℝ) * ((1 + 2 * regLen d s) * εp) ≤
      regConst d s * εp :=
    calc _ ≤ (regLen d s : ℝ) * ((1 + 2 * regLen d s) * εp) := mul_le_mul_of_nonneg_right h1 h2
      _ = _ := by unfold regConst; push_cast; ring
  linarith

/-- **THE REGULARITY LEMMA (Bałaban), global form on the torus.** If every plaquette obeys
`‖U_p − 1‖ ≤ εp` and every coarse link obeys `‖V(q,μ) − 1‖ ≤ εc`, then in the block-axial gauge
`W = U^{axGauge U}` every link obeys `‖W_ℓ − 1‖ ≤ εc + regConst d s · εp`.  The plaquette
hypothesis is gauge invariant (`qd_plaqT_gaugeT`).  The coarse hypothesis is only coarse-gauge
COVARIANT (`coarseLink_gaugeT`): it is invariant under gauge transformations that are `1` at all
block corners, but gauge-dependent at the coarse scale. -/
theorem balaban_regularity (U : Link d s N → SU2) {εp εc : ℝ} (hεp : 0 ≤ εp) (hεc : 0 ≤ εc)
    (hP : ∀ (x : Site d s N) (κ μ : Fin d), qd (plaqT U x κ μ) SU2.one ≤ εp)
    (hV : ∀ (q : Block d N) (μ : Fin d), qd (coarseLink U q μ) SU2.one ≤ εc)
    (ℓ : Link d s N) :
    qd (gaugeT (axGauge U) U ℓ) SU2.one ≤ εc + regConst d s * εp := by
  obtain ⟨x, μ⟩ := ℓ
  obtain ⟨⟨q, r⟩, rfl⟩ := (siteEquiv s N d).surjective x
  have hr := (r μ).isLt
  rcases Nat.lt_or_ge ((r μ).val + 1) s with h | h
  · have := reg_internal_le U q hεp (fun r κ μ _ _ => hP _ κ μ) r μ h
    have h3 : (regLen d s : ℝ) * εp ≤ regConst d s * εp := by
      refine mul_le_mul_of_nonneg_right ?_ hεp
      unfold regConst; push_cast; nlinarith [(regLen d s).cast_nonneg (α := ℝ)]
    linarith
  · have := reg_cross_le U hεp hP q r μ (by omega)
    linarith [hV q μ]

/-- Gauge-invariant form of the plaquette condition, in Stage 3's `chord` units. -/
def SmallPlaq (U : Link d s N → SU2) (εp : ℝ) : Prop :=
  ∀ (x : Site d s N) (κ μ : Fin d), chord (plaqT U x κ μ) ≤ εp ^ 2

omit [NeZero s] [NeZero N] in
theorem smallPlaq_gaugeT (g : Site d s N → SU2) {U : Link d s N → SU2} {εp : ℝ}
    (h : SmallPlaq U εp) : SmallPlaq (gaugeT g U) εp := fun x κ μ => by
  rw [← qd_one_sq, qd_plaqT_gaugeT, qd_one_sq]; exact h x κ μ

/-- Small coarse field, in `chord` units. -/
def SmallCoarse (U : Link d s N → SU2) (εc : ℝ) : Prop :=
  ∀ (q : Block d N) (μ : Fin d), chord (coarseLink U q μ) ≤ εc ^ 2

/-- **Small plaquettes + small coarse field ⇒ Stage 3's `SmallLinks` in the block-axial gauge.**
If `s (εc + regConst d s · εp) ≤ ε`, then `SmallLinks (U^{axGauge U}) ε`. -/
theorem smallLinks_axGauge (U : Link d s N → SU2) {εp εc ε : ℝ} (hεp : 0 ≤ εp) (hεc : 0 ≤ εc)
    (hP : SmallPlaq U εp) (hV : SmallCoarse U εc)
    (hε : (s : ℝ) * (εc + regConst d s * εp) ≤ ε) :
    SmallLinks (gaugeT (axGauge U) U) ε := by
  intro ℓ
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hq := balaban_regularity U hεp hεc (fun x κ μ => qd_le_of_chord hεp (hP x κ μ))
    (fun q μ => qd_le_of_chord hεc (hV q μ)) ℓ
  refine (chord_le_of_qd hq).trans ?_
  have hB : 0 ≤ εc + regConst d s * εp := by positivity
  have : εc + regConst d s * εp ≤ ε / s := by rw [le_div_iff₀ hs]; linarith
  exact pow_le_pow_left₀ hB this 2

/-- **Stage 4 headline: Stage 3's background propagator under the GAUGE-INVARIANT small-plaquette
condition** (plus the coarse-field condition), after the explicit block-axial gauge
transformation.  With `W = U^{axGauge U}` (same Wilson action, `wilsonDev_gaugeT`): the 1-form
background operator for `W` is `m`-coercive (`m = bgCoerc d a ε`), invertible, its inverse
decays as `(2/m) e^{−η |x−y|₁/s}`, `G_W` is PSD, `H_W` is positive definite, and the reference
Gaussian `N(0, G_W)` has large-field mass `≤ largeFieldBound d s N m p`. -/
theorem balaban_stage4_coercive [NeZero d] (U : Link d s N → SU2) {a ε εp εc p : ℝ}
    (ha : 0 < a) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hm : 0 < bgCoerc d a ε)
    (hεp : 0 ≤ εp) (hεc : 0 ≤ εc) (hP : SmallPlaq U εp) (hV : SmallCoarse U εc)
    (hε : (s : ℝ) * (εc + regConst d s * εp) ≤ ε) (hp : 0 ≤ p) :
    let W := gaugeT (axGauge U) U
    (∀ A : AdjForm d s N → ℝ, bgCoerc d a ε * ∑ p, A p ^ 2 ≤
        ∑ p, A p * (oneFormOp (adT W) a).mulVec A p) ∧
      IsUnit (oneFormOp (adT W) a).det ∧
      (∀ p q : AdjForm d s N, |refCov W a p q| ≤
        (2 / bgCoerc d a ε) * Real.exp (-(bgRate d a (bgCoerc d a ε) * (tdist p.1.1 q.1.1 / s)))) ∧
      (refCov W a).PosSemidef ∧ (oneFormOp (adT W) a).PosDef ∧
      (refGauss W a (smallField (d := d) (s := s) (N := N) p)ᶜ).toReal ≤
        largeFieldBound d s N (bgCoerc d a ε) p ∧
      wilsonDev W = wilsonDev U := by
  intro W
  have hU : SmallLinks W ε := smallLinks_axGauge U hεp hεc hP hV hε
  obtain ⟨h1, h2, h3, h4⟩ := balaban_stage3_oneForm_propagator W ha hε0 hε1 hU hm
  exact ⟨h1, h2, h3, h4, oneFormOp_posDef_of_smallLinks W ha hε0 hε1 hU hm,
    refGauss_large_field W ha hε0 hε1 hU hm hp, wilsonDev_gaugeT _ U⟩

/-! ## 7. Non-vacuity witnesses -/

omit [NeZero s] [NeZero N] in
/-- The vacuum satisfies both small-field conditions with `εp = εc = 0`. -/
theorem smallPlaq_one : SmallPlaq (fun _ : Link d s N => SU2.one) 0 := fun x κ μ => by
  simp [plaqT, chord, SU2.mul, SU2.inv, SU2.one]

theorem smallCoarse_one : SmallCoarse (fun _ : Link d s N => SU2.one) 0 := by
  intro q μ
  have : ∀ t, holLine (fun _ : Link d s N => SU2.one) (corner q) μ t = SU2.one := by
    intro t; induction t with
    | zero => rfl
    | succ t ih => simp only [holLine, ih]; exact SU2.one_mul _
  rw [coarseLink, this]; simp [chord, SU2.one]

/-- **The coarse condition is not implied by the plaquette condition**: a pure gauge
`U = 1^h` has all plaquettes `= 1`, but coarse links `h(c_q) h(c_{q+e_μ})⁻¹`, which are
arbitrary.  (So `SmallCoarse` is a genuine hypothesis, not a consequence of `SmallPlaq`.) -/
theorem coarseLink_pureGauge (h : Site d s N → SU2) (q : Block d N) (μ : Fin d) :
    coarseLink (gaugeT h fun _ => SU2.one) q μ =
      SU2.mul (h (corner q)) (SU2.inv (h (corner (q + Pi.single μ 1)))) := by
  rw [coarseLink_gaugeT]
  have : ∀ t, holLine (fun _ : Link d s N => SU2.one) (corner q) μ t = SU2.one := by
    intro t; induction t with
    | zero => rfl
    | succ t ih => simp only [holLine, ih]; exact SU2.one_mul _
  rw [coarseLink, this, SU2.mul_one]

omit [NeZero s] [NeZero N] in
theorem smallPlaq_pureGauge (h : Site d s N → SU2) : SmallPlaq (gaugeT h fun _ => SU2.one) 0 :=
  smallPlaq_gaugeT h smallPlaq_one

/-- `SmallCoarse` is invariant under gauge transformations equal to `1` at every block corner
(and only coarse-gauge COVARIANT in general, `coarseLink_gaugeT`). -/
theorem smallCoarse_gaugeT_of_corner_one (g : Site d s N → SU2)
    (hg : ∀ q : Block d N, g (corner q) = SU2.one) {U : Link d s N → SU2} {εc : ℝ} :
    SmallCoarse (gaugeT g U) εc ↔ SmallCoarse U εc := by
  have hinv : SU2.inv SU2.one = SU2.one := by ext <;> simp [SU2.inv, SU2.one]
  have key : ∀ q μ, coarseLink (gaugeT g U) q μ = coarseLink U q μ := fun q μ => by
    rw [coarseLink_gaugeT, hg, hg, SU2.one_mul, hinv, SU2.mul_one]
  constructor
  · intro h q μ; rw [← key]; exact h q μ
  · intro h q μ; rw [key]; exact h q μ

/-- The element `−1 ∈ SU(2)` (`chord = 4`). -/
def negOne : SU2 := ⟨-1, 0, 0, 0, by norm_num⟩

/-- **Non-vacuity: the Stage 4 headline beats Stage 3.**  For block side `s ≥ 2` there is a pure
gauge configuration `1^h`, with `h = 1` at every block corner and `h = −1` at the site
`c_0 + e_μ` inside block `0`, that satisfies `SmallPlaq 0` and `SmallCoarse 0` (so
`balaban_stage4_coercive` applies to it with `εp = εc = 0`) but violates Stage 3's
`SmallLinks ε` for every `|ε| < 2s`. -/
theorem pureGauge_beats_stage3 [NeZero d] (hs : 2 ≤ s) :
    ∃ h : Site d s N → SU2, (∀ q : Block d N, h (corner q) = SU2.one) ∧
      SmallPlaq (gaugeT h fun _ => SU2.one) 0 ∧ SmallCoarse (gaugeT h fun _ => SU2.one) 0 ∧
      ∀ ε : ℝ, |ε| < 2 * s → ¬ SmallLinks (gaugeT h fun _ => SU2.one) ε := by
  classical
  let μ : Fin d := ⟨0, NeZero.pos d⟩
  let x1 : Site d s N := siteEquiv s N d (0, lineCell μ ⟨1, by omega⟩)
  let h : Site d s N → SU2 := fun x => if x = x1 then negOne else SU2.one
  have hc : ∀ q : Block d N, corner (s := s) q ≠ x1 := by
    intro q hq
    have := congrArg (fun p => p.2 μ) ((siteEquiv s N d).injective hq)
    simp only [lineCell, Function.update_self, Pi.zero_apply] at this
    exact absurd (congrArg Fin.val this) (by simp)
  have hcorner : ∀ q : Block d N, h (corner q) = SU2.one := fun q => by simp [h, hc q]
  refine ⟨h, hcorner, smallPlaq_pureGauge h, ?_, ?_⟩
  · intro q ν
    rw [coarseLink_pureGauge, hcorner, hcorner]
    simp [chord, SU2.mul, SU2.inv, SU2.one]
  · intro ε hε hU
    have hx1 : corner (s := s) (0 : Block d N) + unitVec μ = x1 := by
      have := siteEquiv_lineCell (s := s) (N := N) (0 : Block d N) μ 1 (by omega)
      rw [one_nsmul] at this; exact this.symm
    have hl := hU (corner 0, μ)
    simp only [gaugeT, hx1, hcorner] at hl
    have : chord (SU2.mul (SU2.mul SU2.one SU2.one) (SU2.inv (h x1))) = 4 := by
      simp [h, chord, SU2.mul, SU2.inv, SU2.one, negOne]; norm_num
    rw [this] at hl
    have hspos : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
    have habs : |ε / s| < 2 := by
      rw [abs_div, abs_of_pos hspos, div_lt_iff₀ hspos]; linarith
    have : (ε / s) ^ 2 < 4 := by
      have := sq_abs (ε / s); nlinarith [abs_nonneg (ε / s)]
    linarith

end MathIR.YM.BalabanStage4Regularity

#print axioms MathIR.YM.BalabanStage4Regularity.gauss_upper_tail
#print axioms MathIR.YM.BalabanStage4Regularity.gauss_two_sided_tail
#print axioms MathIR.YM.BalabanStage4Regularity.mvGauss_box_complement
#print axioms MathIR.YM.BalabanStage4Regularity.card_adjForm
#print axioms MathIR.YM.BalabanStage4Regularity.refGauss_large_field
#print axioms MathIR.YM.BalabanStage4Regularity.WilsonBackgroundBridge.ofSmallLinks
#print axioms MathIR.YM.BalabanStage4Regularity.qd_mul_right
#print axioms MathIR.YM.BalabanStage4Regularity.qd_mul_left
#print axioms MathIR.YM.BalabanStage4Regularity.qd_conj_one
#print axioms MathIR.YM.BalabanStage4Regularity.qd_plaq_step
#print axioms MathIR.YM.BalabanStage4Regularity.plaqT_gaugeT
#print axioms MathIR.YM.BalabanStage4Regularity.qd_plaqT_gaugeT
#print axioms MathIR.YM.BalabanStage4Regularity.wilsonDev_gaugeT
#print axioms MathIR.YM.BalabanStage4Regularity.holLine_gaugeT
#print axioms MathIR.YM.BalabanStage4Regularity.siteEquiv_cross
#print axioms MathIR.YM.BalabanStage4Regularity.corner_add_s
#print axioms MathIR.YM.BalabanStage4Regularity.coarseLink_gaugeT
#print axioms MathIR.YM.BalabanStage4Regularity.axG_succ
#print axioms MathIR.YM.BalabanStage4Regularity.axGauge_corner
#print axioms MathIR.YM.BalabanStage4Regularity.coarseLink_axGauge
#print axioms MathIR.YM.BalabanStage4Regularity.tree_link
#print axioms MathIR.YM.BalabanStage4Regularity.reg_internal
#print axioms MathIR.YM.BalabanStage4Regularity.reg_internal_le
#print axioms MathIR.YM.BalabanStage4Regularity.reg_internal_le_in_left_axial_frame
#print axioms MathIR.YM.BalabanStage4Regularity.cross_axis_eq_coarse
#print axioms MathIR.YM.BalabanStage4Regularity.reg_cross
#print axioms MathIR.YM.BalabanStage4Regularity.reg_cross_le
#print axioms MathIR.YM.BalabanStage4Regularity.balaban_regularity
#print axioms MathIR.YM.BalabanStage4Regularity.smallPlaq_gaugeT
#print axioms MathIR.YM.BalabanStage4Regularity.smallLinks_axGauge
#print axioms MathIR.YM.BalabanStage4Regularity.balaban_stage4_coercive
#print axioms MathIR.YM.BalabanStage4Regularity.smallPlaq_one
#print axioms MathIR.YM.BalabanStage4Regularity.smallCoarse_one
#print axioms MathIR.YM.BalabanStage4Regularity.coarseLink_pureGauge
#print axioms MathIR.YM.BalabanStage4Regularity.smallPlaq_pureGauge
#print axioms MathIR.YM.BalabanStage4Regularity.inv_diag_le_of_coercive
#print axioms MathIR.YM.BalabanStage4Regularity.smallCoarse_gaugeT_of_corner_one
#print axioms MathIR.YM.BalabanStage4Regularity.pureGauge_beats_stage3
