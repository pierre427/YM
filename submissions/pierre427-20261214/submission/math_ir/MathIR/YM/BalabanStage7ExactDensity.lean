/-
  MathIR/YM/BalabanStage7ExactDensity.lean
  ----------------------------------------
  Bałaban programme, Stage 7 (bridge round 2, 2026-12-02).  Toolchain: the `math_ir` package's
  `leanprover/lean4:v4.32.0`, Mathlib.
  Imports (not edited): `BalabanStage6AxialBridge` (hence Stages 3–5) and Mathlib's Gamma integrals.
  Report: `ym_bridge_round2/BALABAN_STAGE7_REPORT.md`.

  Kernel-checked (axioms `propext, Classical.choice, Quot.sound` only):
  1. STEP 1, Haar in the gnomonic chart.  `su2Haar_eq_projGauss`: the actual `su2Haar` is the
     radial projection of the standard Gaussian on `ℝ⁴` (left quaternion multiplication is a
     linear isometry `qL`; Haar uniqueness).  `cauchy3`: the 3-D Cauchy computation.
     `gnomonicHaarDensity : GnomonicHaarDensity` (Stage 6's deferred Prop, now a theorem);
     `gnomonicHaarDensity_lower` (lower hemisphere via `q ↦ −q`); `su2Haar_equator` (`a0 = 0` is
     null); `lintegral_su2Haar_chart` (both hemispheres); `pi_su2Haar_eq_sum` /
     `lintegral_pi_su2Haar_chart` (product over links, sum over the `2^|ι|` sign lifts).
  2. STEP 2, Gaussian densities.  `lintegral_pi_prod`, `pi_withDensity` (finite products),
     `stdGaussian_eq_withDensity`, `map_linear_withDensity`, and
     `multivariateGaussian_eq_withDensity`: for `S` positive definite,
     `multivariateGaussian 0 S` has density `(2π)^{-n/2} (det S)^{-1/2} e^{−½⟨y,S⁻¹y⟩}`.
  3. STEP 3, the exact density at the trivial background.  `lintegral_stage5FluctLaw`,
     `stage5FluctLaw_oneCfg_eq`: the exact law is `embedFree 0` of an explicit Lebesgue density
     `mExact` (product change of variables over all free links, fold sum over hemisphere signs,
     block rescaling).  `stage5FluctLaw_density` (the `density` field), `wExact_eq`
     (`w = r e^{−V}` everywhere), `VExact_bound` (`|V| ≤ δ₇` on the box, `144 s²p² ≤ β`), and
     `exactAxialDensity : ExactAxialDensity d s N β p (delta7 d s N β p)`, with
     `δ₇ = δ₆ + δ_fold`, `δ_fold = log(1 + 2^{|FL|} e^{−β/regConst² + quadBd(β,p)})`.
  4. STEP 4, the instance.  `bridgeAt` (explicit, every admissible `β, p`) and the headline
     `coarseConditionedBridge_instance` (`s, d ≥ 2`; for all large `β`, `p = β^{1/8}`, a
     `CoarseConditionedBridge oneCfg β p δ₇ eps6` exists, and `δ₇ → 0`, `eps6 → 0`);
     `coarseConditionedBridge_instance_s2`.

  classification: derived_lemma.  Classical.
  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - Trivial background only (`oneCfg`, coarse field `1`), fixed `N`, one scale.  No covariant
    `K_U`, no non-critical background, no RG induction, no mass gap, no continuum limit.
  - The constants are those of Stage 6, N-dependent and astronomically weak (report §6): the
    bridge is non-vacuous only for enormous `β`.  `δ_fold` is negligible there but not uniform in
    the volume (`2^{|FL|}`, `|Λ| d²` in `quadBd`).
  - `εL` is Stage 6's `eps6` unchanged; `εL → 0` only along `p(β) → ∞`.
  - Does NOT verify `src/mlx2/` inference runtime code (`scope: "mlx2_runtime"` is separate).
-/
import MathIR.YM.BalabanStage6AxialBridge
import Mathlib.MeasureTheory.Integral.Gamma

set_option maxHeartbeats 1000000
set_option autoImplicit false

open scoped BigOperators ENNReal Matrix
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.BalabanStage7

/-! ## Generic finite-product and Gaussian lemmas; Step 1 (Haar in the gnomonic chart) -/

open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage5CoarseConditional

/-- Tonelli for a product of one-variable functions over a finite product measure. -/
theorem lintegral_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, Nonempty (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, SigmaFinite (μ i)] (f : ∀ i, X i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, f i y ∂μ i := by
  have hF : Measurable fun x : (∀ i, X i) => ∏ i, f i (x i) :=
    Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
  have key : ∀ (S : Finset ι) (x : ∀ i, X i),
      (∫⋯∫⁻_S, (fun x => ∏ i, f i (x i)) ∂μ) x =
        (∏ i ∈ S, ∫⁻ y, f i y ∂μ i) * ∏ i ∈ Sᶜ, f i (x i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro x; simp
    | insert i S hi ih =>
      intro x
      rw [lmarginal_insert _ hF hi]
      simp_rw [ih]
      have hiS : i ∈ Sᶜ := Finset.mem_compl.mpr hi
      have e : ∀ xi : X i, ∏ j ∈ Sᶜ, f j (Function.update x i xi j) =
          f i xi * ∏ j ∈ Sᶜ.erase i, f j (x j) := by
        intro xi
        rw [← Finset.mul_prod_erase _ _ hiS, Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      simp_rw [e]
      rw [lintegral_const_mul _ ((hf i).mul_const _), lintegral_mul_const _ (hf i),
        Finset.prod_insert hi, Finset.compl_insert]
      ring
  rw [lintegral_eq_lmarginal_univ (fun i => Classical.arbitrary (X i)), key, Finset.compl_univ,
    Finset.prod_empty, mul_one]

/-- Product of densities: `Π_i (μ_i.withDensity f_i) = (Π_i μ_i).withDensity (∏ f_i(x_i))`. -/
theorem pi_withDensity {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, Nonempty (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, SigmaFinite (μ i)] (f : ∀ i, X i → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    Measure.pi (fun i => (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity fun x => ∏ i, f i (x i) := by
  refine Measure.pi_eq fun S hS => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS), ← lintegral_indicator (MeasurableSet.univ_pi hS)]
  have e : (Set.univ.pi S).indicator (fun x : (∀ i, X i) => ∏ i, f i (x i)) =
      fun x => ∏ i, (S i).indicator (f i) (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi S
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [e, lintegral_pi_prod μ _ fun i => (hf i).indicator (hS i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hS i), lintegral_indicator (hS i)]
/-- The gnomonic Haar density `h(v) = (2π²)⁻¹ (1+|v|²)⁻²` (`= GnomonicHaarDensity`'s integrand). -/
noncomputable def gnomDens (v : Fin 3 → ℝ) : ℝ :=
  (2 * Real.pi ^ 2)⁻¹ * ((1 + ∑ α, v α ^ 2) ^ 2)⁻¹

theorem gnomDens_pos (v : Fin 3 → ℝ) : 0 < gnomDens v := by unfold gnomDens; positivity

theorem measurable_gnomDens : Measurable gnomDens := by unfold gnomDens; fun_prop

/-- The radial integral: `∫_{t>0} t³ e^{−b t²} dt = 1/(2b²)`. -/
theorem integral_cube_gauss {b : ℝ} (hb : 0 < b) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ 3 * Real.exp (-b * t ^ 2) = 1 / (2 * b ^ 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 3) (b := b) (by norm_num) (by norm_num) hb
  have e : ∫ t in Set.Ioi (0 : ℝ), t ^ 3 * Real.exp (-b * t ^ 2) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ (3 : ℝ) * Real.exp (-b * t ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast]
  rw [e, h]
  have hG : Real.Gamma ((3 + 1) / 2) = 1 := by
    rw [show ((3 : ℝ) + 1) / 2 = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; simp
  rw [hG, show (-(3 + 1) / 2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  field_simp

/-- The fibre integral of the 4-D Gaussian along a ray: for every `v`,
`∫_{t>0} φ(t) t³ φ₃(t v) dt = (2π²)⁻¹(1+|v|²)⁻²`, `φ` the standard normal density. -/
theorem lintegral_ray (v : Fin 3 → ℝ) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (gaussianPDFReal 0 1 t * t ^ 3 *
      ∏ i, gaussianPDFReal 0 1 (t * v i)) = ENNReal.ofReal (gnomDens v) := by
  set b : ℝ := (1 + ∑ α, v α ^ 2) / 2 with hbdef
  have hb : 0 < b := by positivity
  have e : ∀ t : ℝ, gaussianPDFReal 0 1 t * t ^ 3 * ∏ i, gaussianPDFReal 0 1 (t * v i) =
      (2 * Real.pi) ⁻¹ ^ 2 * (t ^ 3 * Real.exp (-b * t ^ 2)) := by
    intro t
    simp only [gaussianPDFReal_def, Fin.prod_univ_three, NNReal.coe_one, mul_one, sub_zero]
    have hs : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    have hsp : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hexp : Real.exp (-t ^ 2 / 2) * (Real.exp (-(t * v 0) ^ 2 / 2) *
        Real.exp (-(t * v 1) ^ 2 / 2) * Real.exp (-(t * v 2) ^ 2 / 2)) = Real.exp (-b * t ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hbdef, Fin.sum_univ_three]; congr 1; ring
    calc _ = ((Real.sqrt (2 * Real.pi)) ^ 2) ⁻¹ ^ 2 * t ^ 3 * (Real.exp (-t ^ 2 / 2) *
        (Real.exp (-(t * v 0) ^ 2 / 2) * Real.exp (-(t * v 1) ^ 2 / 2) *
          Real.exp (-(t * v 2) ^ 2 / 2))) := by field_simp
      _ = _ := by rw [hexp, hs]; ring
  simp_rw [e]
  have hI := integral_cube_gauss hb
  have hint : IntegrableOn (fun t => (2 * Real.pi) ⁻¹ ^ 2 * (t ^ 3 * Real.exp (-b * t ^ 2)))
      (Set.Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [integral_const_mul, hI]; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint, integral_const_mul, hI]
  · congr 1
    unfold gnomDens
    rw [hbdef]; field_simp
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    have : (0 : ℝ) < t := ht
    positivity


/-- The standard Gaussian on `Fin n → ℝ` has the product density. -/
theorem pi_gaussianReal_eq (n : ℕ) :
    Measure.pi (fun _ : Fin n => gaussianReal 0 1) =
      volume.withDensity fun y : Fin n → ℝ => ∏ i, ENNReal.ofReal (gaussianPDFReal 0 1 (y i)) := by
  have hg : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  haveI : SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 1)) := by
    rw [← hg]; infer_instance
  simp_rw [hg]
  rw [pi_withDensity (fun _ => volume) (fun _ => gaussianPDF 0 1) fun _ => measurable_gaussianPDF 0 1]
  rfl

/-- Lebesgue scaling on `ℝ³`: `∫ F = t³ ∫ F(t·)` for `t > 0`. -/
theorem lintegral_scale3 {t : ℝ} (ht : 0 < t) (F : (Fin 3 → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ y, F y = ENNReal.ofReal (t ^ 3) * ∫⁻ v, F (t • v) := by
  have hm := Measure.map_addHaar_smul (volume : Measure (Fin 3 → ℝ)) ht.ne'
  rw [Module.finrank_fin_fun] at hm
  have : ∫⁻ v, F (t • v) = ENNReal.ofReal |(t ^ 3)⁻¹| * ∫⁻ y, F y := by
    rw [← lintegral_map hF (measurable_const_smul t), hm, lintegral_smul_measure, smul_eq_mul]
  rw [this, ← mul_assoc, abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- **3-D Cauchy law** (the gnomonic projection of a 4-D standard Gaussian): for `(t, y)` with
`t ~ N(0,1)`, `y ~ N(0, I₃)` independent, the law of `y/t` on `{t > 0}` has density
`(2π²)⁻¹(1+|v|²)⁻²`. -/
theorem cauchy3 (A : Set (Fin 3 → ℝ)) (hA : MeasurableSet A) :
    ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin 3 => gaussianReal 0 1))
        {z | 0 < z.1 ∧ z.1⁻¹ • z.2 ∈ A} = ∫⁻ v in A, ENNReal.ofReal (gnomDens v) := by
  have hS : MeasurableSet {z : ℝ × (Fin 3 → ℝ) | 0 < z.1 ∧ z.1⁻¹ • z.2 ∈ A} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (hA.preimage (measurable_fst.inv.smul measurable_snd))
  set F : ℝ → (Fin 3 → ℝ) → ℝ :=
    fun t v => gaussianPDFReal 0 1 t * t ^ 3 * ∏ i, gaussianPDFReal 0 1 (t * v i) with hFdef
  have hFm : Measurable (Function.uncurry F) := by
    simp only [hFdef]
    refine ((measurable_gaussianPDFReal 0 1).comp measurable_fst).mul
      (measurable_fst.pow_const 3) |>.mul (Finset.measurable_prod _ fun i _ => ?_)
    exact (measurable_gaussianPDFReal 0 1).comp
      (measurable_fst.mul ((measurable_pi_apply i).comp measurable_snd))
  set K : ℝ → (Fin 3 → ℝ) → ℝ≥0∞ :=
    fun t v => (Set.Ioi (0 : ℝ) ×ˢ A).indicator (fun z => ENNReal.ofReal (Function.uncurry F z))
      (t, v) with hKdef
  have hKm : Measurable (Function.uncurry K) :=
    (ENNReal.measurable_ofReal.comp hFm).indicator (measurableSet_Ioi.prod hA)
  rw [Measure.prod_apply hS, pi_gaussianReal_eq 3,
    gaussianReal_of_var_ne_zero 0 one_ne_zero]
  have hin : ∀ t : ℝ, (volume.withDensity fun y : Fin 3 → ℝ =>
      ∏ i, ENNReal.ofReal (gaussianPDFReal 0 1 (y i))) (Prod.mk t ⁻¹'
        {z : ℝ × (Fin 3 → ℝ) | 0 < z.1 ∧ z.1⁻¹ • z.2 ∈ A}) * gaussianPDF 0 1 t =
      ∫⁻ v, K t v := by
    intro t
    by_cases ht : 0 < t
    · have hpre : Prod.mk t ⁻¹' {z : ℝ × (Fin 3 → ℝ) | 0 < z.1 ∧ z.1⁻¹ • z.2 ∈ A} =
          (fun y => t⁻¹ • y) ⁻¹' A := by ext y; simp [ht]
      have hprod : Measurable fun a : Fin 3 → ℝ => ∏ i, ENNReal.ofReal (gaussianPDFReal 0 1 (a i)) :=
        Finset.measurable_prod _ fun i _ => ENNReal.measurable_ofReal.comp
          ((measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i))
      have hAt : MeasurableSet ((fun y : Fin 3 → ℝ => t⁻¹ • y) ⁻¹' A) :=
        hA.preimage (measurable_const_smul _)
      have hcomp : Measurable fun v : Fin 3 → ℝ => ((fun y => t⁻¹ • y) ⁻¹' A).indicator
          (fun a => ∏ i, ENNReal.ofReal (gaussianPDFReal 0 1 (a i))) (t • v) :=
        (hprod.indicator hAt).comp (measurable_const_smul t)
      rw [hpre, withDensity_apply _ hAt, ← lintegral_indicator hAt,
        lintegral_scale3 ht _ (hprod.indicator hAt), mul_comm, ← mul_assoc, gaussianPDF_def,
        ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
        ← lintegral_const_mul _ hcomp]
      refine lintegral_congr fun v => ?_
      have hmem1 : t • v ∈ (fun y : Fin 3 → ℝ => t⁻¹ • y) ⁻¹' A ↔ v ∈ A := by
        simp [Set.mem_preimage, inv_smul_smul₀ ht.ne']
      have hmem2 : (t, v) ∈ Set.Ioi (0 : ℝ) ×ˢ A ↔ v ∈ A := by simp [ht]
      simp only [hKdef]
      by_cases hv : v ∈ A
      · rw [Set.indicator_of_mem (hmem1.mpr hv), Set.indicator_of_mem (hmem2.mpr hv)]
        simp only [hFdef, Function.uncurry_apply_pair, Pi.smul_apply, smul_eq_mul]
        have hXY : 0 ≤ gaussianPDFReal 0 1 t * t ^ 3 := by
          have := gaussianPDFReal_nonneg 0 1 t; positivity
        rw [ENNReal.ofReal_mul hXY, ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _]
      · rw [Set.indicator_of_notMem (mt hmem1.mp hv), Set.indicator_of_notMem (mt hmem2.mp hv),
          mul_zero]
    · have hpre : Prod.mk t ⁻¹' {z : ℝ × (Fin 3 → ℝ) | 0 < z.1 ∧ z.1⁻¹ • z.2 ∈ A} = ∅ := by
        ext y; simp [ht]
      rw [hpre, measure_empty, zero_mul]
      symm
      refine lintegral_eq_zero_iff hKm.of_uncurry_left |>.mpr (Filter.Eventually.of_forall fun v => ?_)
      simp [hKdef, ht]
  have hmeas : Measurable fun x : ℝ => (volume.withDensity fun y : Fin 3 → ℝ =>
      ∏ i, ENNReal.ofReal (gaussianPDFReal 0 1 (y i))) (Prod.mk x ⁻¹'
        {z : ℝ × (Fin 3 → ℝ) | 0 < z.1 ∧ z.1⁻¹ • z.2 ∈ A}) := measurable_measure_prodMk_left hS
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hmeas]
  simp_rw [Pi.mul_apply, mul_comm (gaussianPDF 0 1 _), hin]
  rw [lintegral_lintegral_swap hKm.aemeasurable, ← lintegral_indicator hA]
  refine lintegral_congr fun v => ?_
  by_cases hv : v ∈ A
  · rw [Set.indicator_of_mem hv, ← lintegral_ray v, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · simp [hKdef, Set.indicator, ht, hv, hFdef]
    · simp [hKdef, Set.indicator, ht]
  · rw [Set.indicator_of_notMem hv]
    refine lintegral_eq_zero_iff (hKm.comp (measurable_id.prodMk measurable_const)) |>.mpr
      (Filter.Eventually.of_forall fun t => ?_)
    simp [hKdef, hv]


/-- A map into `SU2` is measurable as soon as its `ℝ⁴` coordinates are. -/
theorem measurable_su2_of_toVec4 {α : Type*} [MeasurableSpace α] {f : α → SU2}
    (h : Measurable (SU2.toVec4 ∘ f)) : Measurable f := by
  rintro _ ⟨t, ht, rfl⟩; exact h ht

theorem toVec4_mk (a b c e : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 = 1) :
    SU2.toVec4 ⟨a, b, c, e, h⟩ = ![a, b, c, e] := rfl

theorem measurable_negQ : Measurable negQ := by
  refine measurable_su2_of_toVec4 ?_
  have : SU2.toVec4 ∘ negQ = fun q => -SU2.toVec4 q := by
    funext q; funext i; fin_cases i <;> rfl
  rw [this]; exact SU2.measurable_toVec4.neg

theorem measurable_chartQ : Measurable chartQ := by
  refine measurable_su2_of_toVec4 ?_
  refine measurable_pi_lambda _ fun i => ?_
  fin_cases i <;> simp [SU2.toVec4, chartQ] <;> fun_prop

/-- Coordinates to `SU2` (default `1` off the unit sphere). -/
noncomputable def mkSU2 (v : Fin 4 → ℝ) : SU2 :=
  if h : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1 then ⟨v 0, v 1, v 2, v 3, h⟩ else SU2.one

theorem measurable_mkSU2 : Measurable mkSU2 := by
  refine measurable_su2_of_toVec4 ?_
  set Sph : Set (Fin 4 → ℝ) := {v | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1}
  have hS : MeasurableSet Sph := measurableSet_eq_fun (by fun_prop) measurable_const
  have : SU2.toVec4 ∘ mkSU2 = Sph.piecewise id (fun _ => SU2.toVec4 SU2.one) := by
    funext v
    by_cases h : v ∈ Sph
    · simp only [Function.comp_apply, Set.piecewise_eq_of_mem _ _ _ h, id, mkSU2]
      rw [dif_pos (show v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1 from h)]
      funext i; fin_cases i <;> rfl
    · simp only [Function.comp_apply, Set.piecewise_eq_of_notMem _ _ _ h, mkSU2]
      rw [dif_neg (show ¬ (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1) from h)]
  rw [this]
  exact Measurable.piecewise hS measurable_id measurable_const

/-- `ℝ⁴` as a Euclidean space. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

theorem norm_sq_E4 (x : E4) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_four]
  simp [Real.norm_eq_abs, sq_abs]

/-- Radial projection `ℝ⁴ ∖ 0 → S³ = SU2` (`0 ↦ 1`). -/
noncomputable def nrm (x : E4) : SU2 := mkSU2 fun i => x i / ‖x‖

theorem measurable_nrm : Measurable nrm :=
  measurable_mkSU2.comp (measurable_pi_lambda _ fun i =>
    ((PiLp.continuous_apply 2 _ i).measurable).div continuous_norm.measurable)

theorem nrm_unit {x : E4} (hx : x ≠ 0) :
    (x 0 / ‖x‖) ^ 2 + (x 1 / ‖x‖) ^ 2 + (x 2 / ‖x‖) ^ 2 + (x 3 / ‖x‖) ^ 2 = 1 := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [div_pow, div_pow, div_pow, div_pow, ← add_div, ← add_div, ← add_div, ← norm_sq_E4,
    div_self (by positivity)]

theorem nrm_of_ne {x : E4} (hx : x ≠ 0) :
    nrm x = ⟨x 0 / ‖x‖, x 1 / ‖x‖, x 2 / ‖x‖, x 3 / ‖x‖, nrm_unit hx⟩ := by
  simp only [nrm, mkSU2]; rw [dif_pos (nrm_unit hx)]

/-- Left quaternion multiplication by `g` on `ℝ⁴`, as a function. -/
noncomputable def qLf (g : SU2) (x : E4) : E4 :=
  WithLp.toLp 2 ![g.a0 * x 0 - g.a1 * x 1 - g.a2 * x 2 - g.a3 * x 3,
    g.a0 * x 1 + g.a1 * x 0 - g.a2 * x 3 + g.a3 * x 2,
    g.a0 * x 2 + g.a2 * x 0 - g.a3 * x 1 + g.a1 * x 3,
    g.a0 * x 3 + g.a3 * x 0 - g.a1 * x 2 + g.a2 * x 1]

theorem qLf_norm (g : SU2) (x : E4) : ‖qLf g x‖ = ‖x‖ := by
  have h := g.norm_sq
  have hsq : ‖qLf g x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_E4, norm_sq_E4]
    simp only [qLf]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have e : ∀ a b c e' x0 x1 x2 x3 : ℝ,
        (a * x0 - b * x1 - c * x2 - e' * x3) ^ 2 + (a * x1 + b * x0 - c * x3 + e' * x2) ^ 2 +
          (a * x2 + c * x0 - e' * x1 + b * x3) ^ 2 + (a * x3 + e' * x0 - b * x2 + c * x1) ^ 2 =
        (a ^ 2 + b ^ 2 + c ^ 2 + e' ^ 2) * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := by intros; ring
    rw [e, h, one_mul]
  have := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  exact this

/-- Left quaternion multiplication as a linear isometry equivalence of `ℝ⁴`. -/
noncomputable def qL (g : SU2) : E4 ≃ₗᵢ[ℝ] E4 :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := qLf g
      map_add' := by
        intro x y; ext i; fin_cases i <;> simp [qLf] <;> ring
      map_smul' := by
        intro c x; ext i; fin_cases i <;> simp [qLf] <;> ring
      norm_map' := qLf_norm g } rfl

theorem qL_apply (g : SU2) (x : E4) : qL g x = qLf g x := rfl

/-- Equivariance: `nrm (g x) = g · nrm x` for `x ≠ 0`. -/
theorem nrm_qL (g : SU2) {x : E4} (hx : x ≠ 0) : nrm (qL g x) = g * nrm x := by
  have hx' : qL g x ≠ 0 := by
    intro h; apply hx; rw [← norm_eq_zero, ← (qL g).norm_map, h, norm_zero]
  rw [nrm_of_ne hx', nrm_of_ne hx, mul_def]
  have hn : ‖qL g x‖ = ‖x‖ := (qL g).norm_map x
  ext <;> simp only [SU2.mul, hn] <;>
    simp only [qL_apply, qLf, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> ring

/-- The standard Gaussian on `ℝ⁴`. -/
noncomputable abbrev γ4 : Measure E4 := stdGaussian E4

theorem γ4_eq : γ4 = (Measure.pi fun _ : Fin 4 => gaussianReal 0 1).map (WithLp.toLp 2) :=
  (map_pi_eq_stdGaussian (ι := Fin 4)).symm

/-- The 4-D Gaussian splits as `N(0,1) ⊗ N(0,I₃)` along `x ↦ (x₀, (x₁,x₂,x₃))`. -/
theorem γ4_split (T : Set (ℝ × (Fin 3 → ℝ))) (hT : MeasurableSet T) :
    γ4 ((fun x : E4 => (x 0, fun j : Fin 3 => x j.succ)) ⁻¹' T) =
      ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin 3 => gaussianReal 0 1)) T := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin 4 => gaussianReal 0 1) 0
  have hm : Measurable fun x : E4 => (x 0, fun j : Fin 3 => x j.succ) := by fun_prop
  rw [γ4_eq, Measure.map_apply (PiLp.continuous_toLp 2 _).measurable (hT.preimage hm),
    ← hmp.measure_preimage hT.nullMeasurableSet]
  rfl

theorem γ4_coord_zero : γ4 {x : E4 | x 0 = 0} = 0 := by
  have h := γ4_split ({0} ×ˢ Set.univ) ((measurableSet_singleton 0).prod MeasurableSet.univ)
  have e : (fun x : E4 => (x 0, fun j : Fin 3 => x j.succ)) ⁻¹' ({0} ×ˢ Set.univ) =
      {x : E4 | x 0 = 0} := by ext x; simp
  rw [e] at h
  rw [h, Measure.prod_prod, (nullSingletonClass_gaussianReal one_ne_zero).measure_singleton,
    zero_mul]

theorem γ4_zero : γ4 {0} = 0 :=
  measure_mono_null (fun x (hx : x = 0) => by simp [hx]) γ4_coord_zero

/-- The Gaussian projection `nrm_* N(0, I₄)`. -/
noncomputable def projGauss : Measure SU2 := γ4.map nrm

instance : IsProbabilityMeasure projGauss :=
  Measure.isProbabilityMeasure_map measurable_nrm.aemeasurable

instance : Measure.IsMulLeftInvariant projGauss := by
  constructor
  intro g
  unfold projGauss
  have hmul : Measurable fun q : SU2 => g * q := measurable_const_mul g
  rw [Measure.map_map hmul measurable_nrm]
  have hae : (fun x => g * nrm x) =ᵐ[γ4] fun x => nrm (qL g x) := by
    have : ∀ᵐ x ∂γ4, x ≠ 0 := by
      rw [ae_iff]; simpa using γ4_zero
    filter_upwards [this] with x hx
    exact (nrm_qL g hx).symm
  rw [show ((fun q : SU2 => g * q) ∘ nrm) = fun x => g * nrm x from rfl, Measure.map_congr hae,
    show (fun x => nrm (qL g x)) = nrm ∘ qL g from rfl,
    ← Measure.map_map measurable_nrm (qL g).continuous.measurable, stdGaussian_map]

/-- **Haar on `SU(2)` is the Gaussian projection**: `su2Haar = (x ↦ x/|x|)_* N(0, I₄)`. -/
theorem su2Haar_eq_projGauss : su2Haar = projGauss :=
  (eq_su2Haar_of_isProbabilityMeasure_isMulLeftInvariant projGauss).symm


theorem nrm_zero : nrm 0 = SU2.one := by
  simp only [nrm, mkSU2, norm_zero, div_zero]
  rw [dif_neg]; simp

/-- **The gnomonic Haar density (Stage 6's `GnomonicHaarDensity`), PROVED.** -/
theorem gnomonicHaarDensity : BalabanStage6.GnomonicHaarDensity := by
  unfold BalabanStage6.GnomonicHaarDensity
  set U : Set SU2 := {q | 0 < q.a0} with hU
  have hUm : MeasurableSet U := measurableSet_lt measurable_const SU2.measurable_a0
  set P : Set E4 := {x | 0 < x 0} with hP
  have hPm : MeasurableSet P := measurableSet_lt measurable_const (by fun_prop)
  have hpre : nrm ⁻¹' U = P ∪ {0} := by
    ext x
    by_cases hx : x = 0
    · subst hx; simp [hU, hP, nrm_zero, SU2.one]
    · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      simp only [Set.mem_preimage, hU, Set.mem_setOf_eq, nrm_of_ne hx, Set.mem_union, hP,
        Set.mem_singleton_iff, hx, or_false]
      exact div_pos_iff_of_pos_right hn
  set ratio : E4 → Fin 3 → ℝ := fun x => (x 0)⁻¹ • fun j : Fin 3 => x j.succ with hratio
  have hrm : Measurable ratio := by
    simp only [hratio]
    exact ((by fun_prop : Measurable fun x : E4 => x 0).inv).smul (by fun_prop)
  have hchart : ∀ x ∈ P, chartInv (nrm x) = ratio x := by
    intro x hx
    have hx0 : 0 < x 0 := hx
    have hne : x ≠ 0 := by rintro rfl; simp at hx0
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hne
    rw [nrm_of_ne hne]
    funext j
    fin_cases j <;> simp [chartInv, hratio] <;> field_simp
  rw [su2Haar_eq_projGauss, projGauss, Measure.restrict_map measurable_nrm hUm,
    Measure.map_map measurable_chartInv measurable_nrm, hpre,
    Measure.restrict_congr_set (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr γ4_zero)),
    Measure.map_congr (f := chartInv ∘ nrm) (g := ratio) ((ae_restrict_iff' hPm).mpr
      (Filter.Eventually.of_forall fun x hx => hchart x hx))]
  ext A hA
  rw [Measure.map_apply hrm hA, Measure.restrict_apply (hA.preimage hrm), withDensity_apply _ hA]
  have hT : MeasurableSet {z : ℝ × (Fin 3 → ℝ) | 0 < z.1 ∧ z.1⁻¹ • z.2 ∈ A} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (hA.preimage (measurable_fst.inv.smul measurable_snd))
  have e : ratio ⁻¹' A ∩ P = (fun x : E4 => (x 0, fun j : Fin 3 => x j.succ)) ⁻¹'
      {z : ℝ × (Fin 3 → ℝ) | 0 < z.1 ∧ z.1⁻¹ • z.2 ∈ A} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, hP, hratio]; tauto
  rw [e, γ4_split _ hT, cauchy3 A hA]
  rfl

theorem gnomonicHaarDensity' :
    Measure.map chartInv (su2Haar.restrict {q : SU2 | 0 < q.a0}) =
      volume.withDensity fun v : Fin 3 → ℝ => ENNReal.ofReal (gnomDens v) :=
  gnomonicHaarDensity

theorem negQ_eq_mul (q : SU2) : negQ q = negQ SU2.one * q := by
  rw [mul_def, mul_negQ, SU2.one_mul]

theorem negQ_negQ (q : SU2) : negQ (negQ q) = q := by ext <;> simp [negQ]

theorem map_negQ_su2Haar : su2Haar.map negQ = su2Haar := by
  have h := map_mul_left_eq_self su2Haar (negQ SU2.one)
  rwa [show (fun q : SU2 => negQ SU2.one * q) = negQ from funext fun q => (negQ_eq_mul q).symm] at h

theorem chartQ_chartInv {q : SU2} (hq : 0 < q.a0) : chartQ (chartInv q) = q := by
  have hn := q.norm_sq
  have hsum : 1 + ∑ α, chartInv q α ^ 2 = (1 / q.a0) ^ 2 := by
    simp only [chartInv, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp; linarith
  have hs : Real.sqrt (1 + ∑ α, chartInv q α ^ 2) = 1 / q.a0 := by
    rw [hsum, Real.sqrt_sq (by positivity)]
  ext <;> simp only [chartQ, hs] <;> simp [chartInv] <;> field_simp

/-- The equator `{a0 = 0}` is Haar-null. -/
theorem su2Haar_equator : su2Haar {q : SU2 | q.a0 = 0} = 0 := by
  rw [su2Haar_eq_projGauss, projGauss,
    Measure.map_apply measurable_nrm (measurableSet_eq_fun SU2.measurable_a0 measurable_const)]
  refine measure_mono_null (fun x hx => ?_) γ4_coord_zero
  simp only [Set.mem_preimage, Set.mem_setOf_eq] at hx ⊢
  by_cases h0 : x = 0
  · rw [h0, nrm_zero] at hx; simp [SU2.one] at hx
  · rw [nrm_of_ne h0] at hx
    simpa [norm_ne_zero_iff.mpr h0] using hx

/-- Lower-hemisphere version: the gnomonic image of Haar restricted to `{a0 < 0}` has the same
density (via `q ↦ −q`, left multiplication by the central element `−1`). -/
theorem gnomonicHaarDensity_lower :
    Measure.map chartInv (su2Haar.restrict {q : SU2 | q.a0 < 0}) =
      volume.withDensity fun v : Fin 3 → ℝ => ENNReal.ofReal (gnomDens v) := by
  have hL : MeasurableSet {q : SU2 | q.a0 < 0} := measurableSet_lt SU2.measurable_a0 measurable_const
  have hpre : negQ ⁻¹' {q : SU2 | q.a0 < 0} = {q : SU2 | 0 < q.a0} := by
    ext q; simp [negQ]
  conv_lhs => rw [← map_negQ_su2Haar, Measure.restrict_map measurable_negQ hL, hpre,
    Measure.map_map measurable_chartInv measurable_negQ]
  rw [show chartInv ∘ negQ = chartInv from funext chartInv_negQ]
  exact gnomonicHaarDensity'

/-- Sign lift: `true ↦ Q(v)` (upper hemisphere), `false ↦ −Q(v)` (lower hemisphere). -/
noncomputable def lift (b : Bool) (v : Fin 3 → ℝ) : SU2 := if b then chartQ v else negQ (chartQ v)

theorem measurable_lift (b : Bool) : Measurable (lift b) := by
  cases b
  · exact measurable_negQ.comp measurable_chartQ
  · exact measurable_chartQ

/-- **Single-link Haar integral in the gnomonic chart, both hemispheres**:
`∫ f dHaar = ∫_{ℝ³} (f(Q v) + f(−Q v)) (2π²)⁻¹(1+|v|²)⁻² dv`. -/
theorem lintegral_su2Haar_chart (f : SU2 → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ q, f q ∂su2Haar = ∫⁻ v, (∑ b : Bool, f (lift b v)) * ENNReal.ofReal (gnomDens v) := by
  have hUm : MeasurableSet {q : SU2 | 0 < q.a0} := measurableSet_lt measurable_const SU2.measurable_a0
  have hLm : MeasurableSet {q : SU2 | q.a0 < 0} := measurableSet_lt SU2.measurable_a0 measurable_const
  have hcompl : ({q : SU2 | 0 < q.a0}ᶜ : Set SU2) =ᵐ[su2Haar] {q : SU2 | q.a0 < 0} := by
    have e : ({q : SU2 | 0 < q.a0}ᶜ : Set SU2) = {q : SU2 | q.a0 < 0} ∪ {q : SU2 | q.a0 = 0} := by
      ext q; simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_union, not_lt]
      constructor
      · intro h; rcases h.lt_or_eq with h | h; exacts [Or.inl h, Or.inr h]
      · rintro (h | h); exacts [h.le, h.le]
    rw [e]; exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr su2Haar_equator)
  have hdens : Measurable fun v : Fin 3 → ℝ => ENNReal.ofReal (gnomDens v) :=
    ENNReal.measurable_ofReal.comp measurable_gnomDens
  have hU : ∫⁻ q in {q : SU2 | 0 < q.a0}, f q ∂su2Haar =
      ∫⁻ v, f (chartQ v) * ENNReal.ofReal (gnomDens v) := by
    have hm := lintegral_map (hf.comp measurable_chartQ) measurable_chartInv
      (μ := su2Haar.restrict {q : SU2 | 0 < q.a0})
    rw [gnomonicHaarDensity', lintegral_withDensity_eq_lintegral_mul _ hdens
      (hf.comp measurable_chartQ)] at hm
    rw [setLIntegral_congr_fun hUm (g := fun q => f (chartQ (chartInv q)))
      (fun q hq => by simp only [chartQ_chartInv (show 0 < q.a0 from hq)])]
    rw [show (∫⁻ x in {q : SU2 | 0 < q.a0}, f (chartQ (chartInv x)) ∂su2Haar) =
      ∫⁻ x, (f ∘ chartQ) (chartInv x) ∂(su2Haar.restrict {q : SU2 | 0 < q.a0}) from rfl, ← hm]
    simp only [Pi.mul_apply, Function.comp_apply, mul_comm]
  have hL : ∫⁻ q in {q : SU2 | q.a0 < 0}, f q ∂su2Haar =
      ∫⁻ v, f (negQ (chartQ v)) * ENNReal.ofReal (gnomDens v) := by
    have hq : ∀ q ∈ {q : SU2 | q.a0 < 0}, f q = f (negQ (chartQ (chartInv q))) := by
      intro q hq
      have h1 : 0 < (negQ q).a0 := by simp [negQ]; exact hq
      rw [← chartInv_negQ q, chartQ_chartInv h1, negQ_negQ]
    have hm := lintegral_map ((hf.comp measurable_negQ).comp measurable_chartQ) measurable_chartInv
      (μ := su2Haar.restrict {q : SU2 | q.a0 < 0})
    rw [gnomonicHaarDensity_lower, lintegral_withDensity_eq_lintegral_mul _ hdens
      ((hf.comp measurable_negQ).comp measurable_chartQ)] at hm
    rw [setLIntegral_congr_fun hLm hq]
    rw [show (∫⁻ x in {q : SU2 | q.a0 < 0}, f (negQ (chartQ (chartInv x))) ∂su2Haar) =
      ∫⁻ x, ((f ∘ negQ) ∘ chartQ) (chartInv x) ∂(su2Haar.restrict {q : SU2 | q.a0 < 0}) from rfl,
      ← hm]
    simp only [Pi.mul_apply, Function.comp_apply, mul_comm]
  have hm1 : Measurable fun v => f (chartQ v) * ENNReal.ofReal (gnomDens v) :=
    (hf.comp measurable_chartQ).mul hdens
  rw [← lintegral_add_compl f hUm, setLIntegral_congr hcompl, hU, hL, ← lintegral_add_left hm1]
  refine lintegral_congr fun v => ?_
  simp [lift, add_mul]

theorem su2Haar_apply_chart {S : Set SU2} (hS : MeasurableSet S) :
    su2Haar S = ∑ b : Bool, ∫⁻ v, S.indicator 1 (lift b v) * ENNReal.ofReal (gnomDens v) := by
  rw [← lintegral_indicator_one hS, lintegral_su2Haar_chart _ (measurable_one.indicator hS),
    ← lintegral_finsetSum]
  · refine lintegral_congr fun v => ?_
    rw [Finset.sum_mul]
  · intro b _
    exact ((measurable_one.indicator hS).comp (measurable_lift b)).mul
      (ENNReal.measurable_ofReal.comp measurable_gnomDens)

/-- All-links sign lift. -/
noncomputable def liftAll {ι : Type*} (σ : ι → Bool) (v : ι → Fin 3 → ℝ) : ι → SU2 :=
  fun i => lift (σ i) (v i)

theorem measurable_liftAll {ι : Type*} (σ : ι → Bool) : Measurable (liftAll (ι := ι) σ) :=
  measurable_pi_lambda _ fun i => (measurable_lift (σ i)).comp (measurable_pi_apply i)

/-- Product gnomonic density on `(ℝ³)^ι`. -/
noncomputable def gnomDensPi {ι : Type*} [Fintype ι] (v : ι → Fin 3 → ℝ) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (gnomDens (v i))

theorem measurable_gnomDensPi {ι : Type*} [Fintype ι] : Measurable (gnomDensPi (ι := ι)) :=
  Finset.measurable_prod _ fun i _ =>
    ENNReal.measurable_ofReal.comp (measurable_gnomDens.comp (measurable_pi_apply i))

/-- **Product Haar measure in gnomonic coordinates, with the chart fold**: `Haar^ι` is the sum
over sign patterns `σ ∈ {±}^ι` of the pushforwards of `∏ᵢ (2π²)⁻¹(1+|vᵢ|²)⁻² dv` under the
lift `v ↦ (σᵢ Q(vᵢ))ᵢ`. -/
theorem pi_su2Haar_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measure.pi (fun _ : ι => su2Haar) =
      ∑ σ : ι → Bool, (volume.withDensity (gnomDensPi (ι := ι))).map (liftAll σ) := by
  refine Measure.pi_eq fun S hS => ?_
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp_rw [su2Haar_apply_chart (hS _)]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Measure.map_apply (measurable_liftAll σ) (MeasurableSet.univ_pi hS),
    withDensity_apply _ ((MeasurableSet.univ_pi hS).preimage (measurable_liftAll σ)),
    ← lintegral_indicator ((MeasurableSet.univ_pi hS).preimage (measurable_liftAll σ))]
  rw [← lintegral_pi_prod (fun _ : ι => (volume : Measure (Fin 3 → ℝ)))
    (fun i v => (S i).indicator 1 (lift (σ i) v) * ENNReal.ofReal (gnomDens v))
    (fun i => ((measurable_one.indicator (hS i)).comp (measurable_lift (σ i))).mul
      (ENNReal.measurable_ofReal.comp measurable_gnomDens))]
  refine lintegral_congr fun v => ?_
  rw [Finset.prod_mul_distrib]
  by_cases hv : v ∈ liftAll σ ⁻¹' Set.univ.pi S
  · rw [Set.indicator_of_mem hv]
    have : ∀ i, lift (σ i) (v i) ∈ S i := fun i => hv i (Set.mem_univ i)
    simp [gnomDensPi, Set.indicator_of_mem (this _)]
  · rw [Set.indicator_of_notMem hv]
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hv
    obtain ⟨i, hi⟩ := hv
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [liftAll] at hi; simp [hi]), zero_mul]

/-- **Multi-link Haar integral in gnomonic coordinates** (the product change of variables over
`ι`, with the fold sum over the `2^|ι|` sign lifts). -/
theorem lintegral_pi_su2Haar_chart {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → SU2) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ c, F c ∂Measure.pi (fun _ : ι => su2Haar) =
      ∫⁻ v, (∑ σ : ι → Bool, F (liftAll σ v)) * gnomDensPi v := by
  rw [pi_su2Haar_eq_sum, lintegral_finsetSum_measure]
  have e : ∀ σ : ι → Bool, ∫⁻ c, F c ∂(volume.withDensity (gnomDensPi (ι := ι))).map (liftAll σ) =
      ∫⁻ v, gnomDensPi v * F (liftAll σ v) := by
    intro σ
    rw [lintegral_map hF (measurable_liftAll _)]
    exact lintegral_withDensity_eq_lintegral_mul _ measurable_gnomDensPi
      (hF.comp (measurable_liftAll σ))
  simp_rw [e]
  rw [← lintegral_finsetSum (f := fun σ v => gnomDensPi v * F (liftAll σ v)) Finset.univ
    fun σ _ => measurable_gnomDensPi.mul (hF.comp (measurable_liftAll σ))]
  refine lintegral_congr fun v => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun σ _ => mul_comm _ _

/-! ## Step 2: Lebesgue density of Mathlib's `stdGaussian` / `multivariateGaussian` -/

section GaussDensity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pi_gaussianReal_eq_ι :
    Measure.pi (fun _ : ι => gaussianReal 0 1) =
      volume.withDensity fun y : ι → ℝ => ∏ i, ENNReal.ofReal (gaussianPDFReal 0 1 (y i)) := by
  have hg : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  haveI : SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 1)) := by
    rw [← hg]; infer_instance
  simp_rw [hg]
  rw [pi_withDensity (fun _ => volume) (fun _ => gaussianPDF 0 1) fun _ => measurable_gaussianPDF 0 1]
  rfl

/-- **Lebesgue density of `stdGaussian` on `EuclideanSpace ℝ ι`**: `∏ᵢ φ(xᵢ)`. -/
theorem stdGaussian_eq_withDensity :
    stdGaussian (EuclideanSpace ℝ ι) =
      volume.withDensity fun x : EuclideanSpace ℝ ι =>
        ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i)) := by
  rw [← map_pi_eq_stdGaussian, pi_gaussianReal_eq_ι]
  ext s hs
  have hm : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
    (PiLp.continuous_toLp 2 _).measurable
  rw [Measure.map_apply hm hs, withDensity_apply _ (hs.preimage hm), withDensity_apply _ hs]
  have hmp := PiLp.volume_preserving_toLp ι
  rw [← hmp.setLIntegral_comp_preimage hs]
  · refine setLIntegral_congr_fun (hs.preimage hm) fun y _ => ?_
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _]
  · exact ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ =>
      (measurable_gaussianPDFReal 0 1).comp (by fun_prop))

omit [DecidableEq ι] in
/-- Linear change of variables for a density: `A_*(f dx) = |det A|⁻¹ f(A⁻¹ y) dy`. -/
theorem map_linear_withDensity (A B : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (hBA : ∀ x, B (A x) = x) (hdet : LinearMap.det A ≠ 0)
    (g : EuclideanSpace ℝ ι → ℝ≥0∞) (hg : Measurable g) :
    (volume.withDensity g).map A =
      volume.withDensity fun y => ENNReal.ofReal |LinearMap.det A|⁻¹ * g (B y) := by
  have hAm : Measurable A := A.continuous_of_finiteDimensional.measurable
  have hBm : Measurable B := B.continuous_of_finiteDimensional.measurable
  have hvol := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (EuclideanSpace ℝ ι)) hdet
  ext s hs
  rw [Measure.map_apply hAm hs, withDensity_apply _ (hs.preimage hAm), withDensity_apply _ hs,
    ← lintegral_indicator (hs.preimage hAm), ← lintegral_indicator hs]
  have hF : Measurable (s.indicator fun y => ENNReal.ofReal |LinearMap.det A|⁻¹ * g (B y)) :=
    (measurable_const.mul (hg.comp hBm)).indicator hs
  have key : ∫⁻ y, s.indicator (fun y => ENNReal.ofReal |LinearMap.det A|⁻¹ * g (B y)) y =
      ENNReal.ofReal |LinearMap.det A| *
        ∫⁻ x, s.indicator (fun y => ENNReal.ofReal |LinearMap.det A|⁻¹ * g (B y)) (A x) := by
    rw [← lintegral_map hF hAm, hvol, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul (abs_nonneg _), abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr hdet),
      ENNReal.ofReal_one, one_mul]
  have hFA : Measurable fun x => s.indicator
      (fun y => ENNReal.ofReal |LinearMap.det A|⁻¹ * g (B y)) (A x) := hF.comp hAm
  rw [key, ← lintegral_const_mul _ hFA]
  refine lintegral_congr fun x => ?_
  by_cases hx : A x ∈ s
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ A ⁻¹' s from hx), hBA, ← mul_assoc,
      ← ENNReal.ofReal_mul (abs_nonneg _), mul_inv_cancel₀ (abs_ne_zero.mpr hdet),
      ENNReal.ofReal_one, one_mul]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x ∉ A ⁻¹' s from hx), mul_zero]

/-- The standard non-degenerate Gaussian density on `EuclideanSpace ℝ ι`:
`(2π)^{-n/2} (det S)^{-1/2} exp(−½ ⟨y, S⁻¹ y⟩)`. -/
noncomputable def gaussPDFMat (S : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι * (Real.sqrt S.det)⁻¹ *
    Real.exp (-(1 / 2) * (y.ofLp ⬝ᵥ S⁻¹ *ᵥ y.ofLp))

theorem gaussPDFMat_pos (S : Matrix ι ι ℝ) (hS : S.PosDef) (y : EuclideanSpace ℝ ι) :
    0 < gaussPDFMat S y := by
  have := hS.det_pos
  unfold gaussPDFMat; positivity

theorem measurable_gaussPDFMat (S : Matrix ι ι ℝ) : Measurable (gaussPDFMat S) := by
  unfold gaussPDFMat
  refine measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul ?_))
  have h : Continuous fun y : EuclideanSpace ℝ ι => y.ofLp ⬝ᵥ S⁻¹ *ᵥ y.ofLp := by
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  exact h.measurable

open scoped MatrixOrder in
/-- **Lebesgue density of Mathlib's `multivariateGaussian` with positive-definite covariance**
(the standard formula; absent from Mathlib). -/
theorem multivariateGaussian_eq_withDensity {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    multivariateGaussian 0 S =
      volume.withDensity fun y => ENNReal.ofReal (gaussPDFMat S y) := by
  set R := CFC.sqrt S with hRdef
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S (Matrix.nonneg_iff_posSemidef.mpr hS.posSemidef)
  have hRT : Rᵀ = R := by
    have h := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hdetSq : R.det ^ 2 = S.det := by rw [sq, ← Matrix.det_mul, hRR]
  have hdetR : R.det ≠ 0 := by
    intro h; have := hS.det_pos; rw [← hdetSq, h] at this; simp at this
  have hunit : IsUnit R.det := isUnit_iff_ne_zero.mpr hdetR
  set A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanLin R with hA
  set B : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanLin R⁻¹ with hB
  have hBA : ∀ x, B (A x) = x := by
    intro x
    apply (WithLp.ofLp_injective 2)
    change R⁻¹ *ᵥ (R *ᵥ x.ofLp) = x.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R hunit, Matrix.one_mulVec]
  have hdetA : LinearMap.det A = R.det := by
    rw [hA, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  have hmap : multivariateGaussian 0 S = (stdGaussian (EuclideanSpace ℝ ι)).map A := by
    rw [multivariateGaussian]
    congr 1
    funext x
    rw [zero_add]
    rfl
  have hg : Measurable fun x : EuclideanSpace ℝ ι =>
      ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x.ofLp i)) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ =>
      (measurable_gaussianPDFReal 0 1).comp (by fun_prop))
  rw [hmap, stdGaussian_eq_withDensity, map_linear_withDensity A B hBA (by rw [hdetA]; exact hdetR)
    _ hg]
  congr 1
  funext y
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hsq : ∑ i, (B y) i ^ 2 = y.ofLp ⬝ᵥ S⁻¹ *ᵥ y.ofLp := by
    have e1 : ∑ i, (B y) i ^ 2 = (R⁻¹ *ᵥ y.ofLp) ⬝ᵥ (R⁻¹ *ᵥ y.ofLp) := by
      simp only [hB, dotProduct, sq]; rfl
    have hRiT : (R⁻¹)ᵀ = R⁻¹ := by rw [Matrix.transpose_nonsing_inv, hRT]
    rw [e1, ← hRR, Matrix.mul_inv_rev, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hRiT, dotProduct_comm]
  have hprod : ∏ i, gaussianPDFReal 0 1 ((B y) i) =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι * Real.exp (-(1 / 2) * ∑ i, (B y) i ^ 2) := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
      Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have habs : |LinearMap.det A|⁻¹ = (Real.sqrt S.det)⁻¹ := by
    rw [hdetA, ← hdetSq, Real.sqrt_sq_eq_abs]
  rw [hprod, hsq, habs, gaussPDFMat]
  ring

end GaussDensity

/-! ## Step 3: the exact free-coordinate density at the trivial background -/

/-- Currying preserves Lebesgue measure on finite products. -/
theorem measurePreserving_curry (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ ℝ) volume volume := by
  refine MeasurePreserving.symm _ ⟨(MeasurableEquiv.curry ι κ ℝ).symm.measurable, ?_⟩
  refine (Measure.pi_eq fun S hS => ?_).symm
  rw [MeasurableEquiv.map_apply]
  have e : (MeasurableEquiv.curry ι κ ℝ).symm ⁻¹' Set.univ.pi S =
      Set.univ.pi fun i => Set.univ.pi fun j => S (i, j) := by
    ext f; simp [MeasurableEquiv.coe_curry_symm, Function.uncurry]
  rw [e, volume_pi, Measure.pi_pi]
  simp_rw [volume_pi, Measure.pi_pi]
  rw [← Fintype.prod_prod_type']

section Exact

open MathIR.YM.BalabanStage1BlockPropagator MathIR.YM.BalabanStage4Regularity
open MathIR.YM.BalabanStage6

variable {d s N : ℕ} [NeZero s] [NeZero N]

/-- Free links, as non-tree links that are not axis links. -/
abbrev FL (d s N : ℕ) [NeZero s] [NeZero N] := {c : NT d s N // ¬ IsAx c.1}

noncomputable local instance : DecidablePred fun c : NT d s N => ¬ IsAx c.1 := Classical.decPred _

/-- Split non-tree link variables into free and axis parts. -/
noncomputable def eNT : (NT d s N → SU2) ≃ᵐ
    (FL d s N → SU2) × ({c : NT d s N // ¬ ¬ IsAx c.1} → SU2) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ => SU2) fun c : NT d s N => ¬ IsAx c.1

/-- The fibre configuration with free-link variables `a` (tree links `1`, axis links `1`). -/
noncomputable def freeCfg (a : FL d s N → SU2) : Link d s N → SU2 :=
  setAx (fun _ => (1 : SU2)) (comb (eNT.symm (a, fun _ => 1)))

theorem measurable_freeCfg : Measurable (freeCfg (d := d) (s := s) (N := N)) :=
  (measurable_setAx_const _).comp (measurable_comb.comp
    (eNT.symm.measurable.comp (measurable_id.prodMk measurable_const)))

theorem freeCfg_free (a : FL d s N → SU2) {ℓ : Link d s N} (h : IsFree ℓ) :
    freeCfg a ℓ = a ⟨⟨ℓ, h.1⟩, h.2⟩ := by
  rw [freeCfg, setAx_of_not _ _ h.2, comb_nt _ h.1]
  simp [eNT, MeasurableEquiv.piEquivPiSubtypeProd, h.2]

theorem freeCfg_tree (a : FL d s N → SU2) : ∀ ℓ : Link d s N, IsTree ℓ → freeCfg a ℓ = 1 :=
  fun ℓ h => by rw [freeCfg, setAx_of_tree _ _ h, comb_tree _ h]

theorem freeCfg_ax (a : FL d s N → SU2) : ∀ qμ, freeCfg a (axLink (s := s) qμ) = 1 :=
  fun qμ => by rw [freeCfg, setAx_axLink]

theorem freeCfg_nonfree (a : FL d s N → SU2) {ℓ : Link d s N} (h : ¬ IsFree ℓ) :
    freeCfg a ℓ = 1 := by
  by_cases ht : IsTree ℓ
  · exact freeCfg_tree a ℓ ht
  · have hx : IsAx ℓ := by by_contra hx; exact h ⟨ht, hx⟩
    obtain ⟨qμ, rfl⟩ := hx
    exact freeCfg_ax a qμ

theorem setAx_comb_eq_freeCfg (c : NT d s N → SU2) :
    setAx (fun _ => (1 : SU2)) (comb c) = freeCfg (eNT c).1 := by
  funext ℓ
  by_cases h : IsFree ℓ
  · rw [freeCfg_free _ h, setAx_of_not _ _ h.2, comb_nt _ h.1]; rfl
  · rw [freeCfg_nonfree _ h, setAx_comb_nonfree _ _ h]
    by_cases ht : IsTree ℓ
    · rw [setAx_of_tree _ _ ht]
    · have hx : IsAx ℓ := by by_contra hx; exact h ⟨ht, hx⟩
      obtain ⟨qμ, rfl⟩ := hx
      rw [setAx_axLink]

/-- Free coordinates as (free link, colour). -/
def eqvFree : FreeIdx d s N ≃ FL d s N × Fin 3 where
  toFun p := (⟨⟨p.1.1, p.2.1⟩, p.2.2⟩, p.1.2)
  invFun q := ⟨(q.1.1.1, q.2), ⟨q.1.1.2, q.1.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Free coordinates, regrouped per free link (a measure-preserving equivalence). -/
noncomputable def Jfree : EuclideanSpace ℝ (FreeIdx d s N) ≃ᵐ (FL d s N → Fin 3 → ℝ) :=
  ((MeasurableEquiv.toLp 2 (FreeIdx d s N → ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eqvFree)).trans (MeasurableEquiv.curry _ _ ℝ)

theorem Jfree_apply (y : EuclideanSpace ℝ (FreeIdx d s N)) (c : FL d s N) (α : Fin 3) :
    Jfree y c α = y.ofLp ⟨(c.1.1, α), ⟨c.1.2, c.2⟩⟩ := by
  simp only [Jfree, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_curry, Function.curry_apply]
  rw [MeasurableEquiv.coe_piCongrLeft]
  have : ((c, α) : FL d s N × Fin 3) = eqvFree ⟨(c.1.1, α), ⟨c.1.2, c.2⟩⟩ := rfl
  rw [this, Equiv.piCongrLeft_apply_apply]
  rfl

theorem measurePreserving_Jfree :
    MeasurePreserving (Jfree (d := d) (s := s) (N := N)) volume volume :=
  (measurePreserving_curry _ _).comp ((volume_measurePreserving_piCongrLeft (fun _ => ℝ) eqvFree).comp
    (PiLp.volume_preserving_ofLp _))

theorem lintegral_smul_euclid {ι : Type*} [Fintype ι] {r : ℝ} (hr : r ≠ 0)
    (K : EuclideanSpace ℝ ι → ℝ≥0∞) (hK : Measurable K) :
    ∫⁻ y, K (r • y) = ENNReal.ofReal |(r ^ Fintype.card ι)⁻¹| * ∫⁻ x, K x := by
  have hm := Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ ι)) hr
  rw [finrank_euclideanSpace] at hm
  rw [← lintegral_map hK (measurable_const_smul r), hm, lintegral_smul_measure, smul_eq_mul]

theorem chartInv_one : chartInv (1 : SU2) = 0 := by
  rw [SU2ProductHaarWilsonMeasure.SU2Haar.one_def]
  funext α; fin_cases α <;> simp [chartInv, SU2.one]

theorem chartInv_lift (b : Bool) (v : Fin 3 → ℝ) : chartInv (lift b v) = v := by
  cases b
  · simp [lift, chartInv_negQ, chartInv_chartQ]
  · simp [lift, chartInv_chartQ]

/-- Gnomonic link variables of the fluctuation coordinate `x` (block units): `v = (s/√β) x`. -/
noncomputable def vX (β : ℝ) (x : EuclideanSpace ℝ (FreeIdx d s N)) : FL d s N → Fin 3 → ℝ :=
  Jfree (((s : ℝ) / Real.sqrt β) • x)

theorem measurable_vX (β : ℝ) : Measurable (vX (d := d) (s := s) (N := N) β) :=
  Jfree.measurable.comp (measurable_const_smul _)

/-- The fibre configuration with chart coordinates `x` and hemisphere signs `σ`. -/
noncomputable def cfgσ (β : ℝ) (σ : FL d s N → Bool) (x : EuclideanSpace ℝ (FreeIdx d s N)) :
    Link d s N → SU2 :=
  freeCfg (liftAll σ (vX β x))

theorem measurable_cfgσ (β : ℝ) (σ : FL d s N → Bool) :
    Measurable (cfgσ (d := d) (s := s) (N := N) β σ) :=
  measurable_freeCfg.comp ((measurable_liftAll σ).comp (measurable_vX β))

theorem fluctCoord_cfgσ {β : ℝ} (hβ : 0 < β) (σ : FL d s N → Bool)
    (x : EuclideanSpace ℝ (FreeIdx d s N)) :
    fluctCoord oneCfg β (cfgσ β σ x) = embedFree 0 x := by
  have hsβ : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hs : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
  unfold fluctCoord embedFree
  congr 1
  funext p
  rw [mul_inv_oneCfg]
  by_cases h : IsFree p.1
  · rw [dif_pos h, cfgσ, freeCfg_free _ h]
    simp only [liftAll, chartInv_lift, vX, Jfree_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
  · rw [dif_neg h, cfgσ, freeCfg_nonfree _ h, chartInv_one]
    simp

/-- Jacobian of the block-unit rescaling `v = (s/√β) x` on all free coordinates. -/
noncomputable def jacX (d s N : ℕ) [NeZero s] [NeZero N] (β : ℝ) : ℝ :=
  ((s : ℝ) / Real.sqrt β) ^ Fintype.card (FreeIdx d s N)

/-- The fold sum over hemisphere sign patterns, `∑_σ exp(−β S(W_σ(x)))`. -/
noncomputable def foldSum (β : ℝ) (x : EuclideanSpace ℝ (FreeIdx d s N)) : ℝ :=
  ∑ σ : FL d s N → Bool, Real.exp (-(β * wilsonDev (cfgσ β σ x)))

/-- **The exact free-coordinate density** of `stage5FluctLaw oneCfg β` (w.r.t. Lebesgue):
`Z⁻¹ (s/√β)^{|Free|} ∑_σ e^{−β S(W_σ(x))} ∏_ℓ (2π²)⁻¹(1+|v_ℓ|²)⁻²`, `v = (s/√β) x`. -/
noncomputable def mExact (β : ℝ) (x : EuclideanSpace ℝ (FreeIdx d s N)) : ℝ :=
  (condZ (d := d) (s := s) (N := N) β (fun _ => 1)).toReal⁻¹ * jacX d s N β * foldSum β x *
    ∏ c, gnomDens (vX β x c)

theorem measurable_foldSum (β : ℝ) : Measurable (foldSum (d := d) (s := s) (N := N) β) :=
  Finset.measurable_sum _ fun σ _ => Real.measurable_exp.comp
    ((measurable_const.mul (continuous_wilsonDev.measurable.comp (measurable_cfgσ β σ))).neg)

theorem measurable_mExact (β : ℝ) : Measurable (mExact (d := d) (s := s) (N := N) β) :=
  (measurable_const.mul (measurable_foldSum β)).mul (Finset.measurable_prod _ fun c _ =>
    measurable_gnomDens.comp ((measurable_pi_apply c).comp (measurable_vX β)))

theorem condZ_toReal_pos (β : ℝ) :
    0 < (condZ (d := d) (s := s) (N := N) β (fun _ => 1)).toReal :=
  ENNReal.toReal_pos (condZ_ne β _).1 (condZ_ne β _).2

/-- **The exact law as an explicit Lebesgue integral** (product change of variables over all free
links, Haar density in the gnomonic chart, fold sum over hemisphere lifts, block rescaling). -/
theorem lintegral_stage5FluctLaw {β : ℝ} (hβ : 0 < β)
    (F : EuclideanSpace ℝ (AdjForm d s N) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, F z ∂stage5FluctLaw oneCfg β =
      ∫⁻ x, F (embedFree 0 x) * ENNReal.ofReal (mExact β x) := by
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  set G' : (FL d s N → SU2) → ℝ≥0∞ :=
    fun a => boltz β (freeCfg a) * F (fluctCoord oneCfg β (freeCfg a)) with hG'def
  have hG' : Measurable G' :=
    ((measurable_boltz β).comp measurable_freeCfg).mul
      (hF.comp ((measurable_fluctCoord _ β).comp measurable_freeCfg))
  have hc := lintegral_condLaw5 (d := d) (s := s) (N := N) β (fun _ => 1)
    (fun W => F (fluctCoord oneCfg β W)) (hF.comp (measurable_fluctCoord _ _))
  rw [stage5FluctLaw, lintegral_map hF (measurable_fluctCoord _ _), coarseV_oneCfg, hc]
  simp_rw [setAx_comb_eq_freeCfg]
  -- integrate out the axis-link variables
  have step1 : ∫⁻ c, boltz β (freeCfg (eNT c).1) * F (fluctCoord oneCfg β (freeCfg (eNT c).1))
      ∂prodHaar (NT d s N) = ∫⁻ a, G' a ∂Measure.pi (fun _ : FL d s N => su2Haar) := by
    have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : NT d s N => su2Haar)
      (fun c : NT d s N => ¬ IsAx c.1)
    have h1 := hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
      (fun z => G' z.1)
    rw [lintegral_prod (fun z : (FL d s N → SU2) × ({c : NT d s N // ¬ ¬ IsAx c.1} → SU2) => G' z.1)
      (hG'.comp measurable_fst).aemeasurable] at h1
    simp only [lintegral_const, measure_univ, mul_one] at h1
    exact h1
  rw [step1, lintegral_pi_su2Haar_chart G' hG']
  -- regroup to the Euclidean free coordinates
  have hH : Measurable fun v : FL d s N → Fin 3 → ℝ =>
      (∑ σ : FL d s N → Bool, G' (liftAll σ v)) * gnomDensPi v :=
    (Finset.measurable_sum _ fun σ _ => hG'.comp (measurable_liftAll σ)).mul measurable_gnomDensPi
  rw [← (measurePreserving_Jfree (d := d) (s := s) (N := N)).lintegral_comp_emb
    Jfree.measurableEmbedding]
  -- block rescaling `x = (√β/s) y`
  set r : ℝ := Real.sqrt β / s with hr
  have hr0 : 0 < r := div_pos hsβ hs
  set K : EuclideanSpace ℝ (FreeIdx d s N) → ℝ≥0∞ := fun x =>
    (∑ σ : FL d s N → Bool, G' (liftAll σ (vX β x))) * gnomDensPi (vX β x) with hKdef
  have hK : Measurable K := hH.comp (measurable_vX β)
  have hJ : ∀ y : EuclideanSpace ℝ (FreeIdx d s N), Jfree y = vX β (r • y) := by
    intro y
    simp only [vX, smul_smul, hr]
    rw [div_mul_div_comm, mul_comm (s : ℝ), div_self (by positivity), one_smul]
  have hJK : ∀ y : EuclideanSpace ℝ (FreeIdx d s N), (∑ σ : FL d s N → Bool, G' (liftAll σ (Jfree y))) * gnomDensPi (Jfree y) =
      K (r • y) := fun y => by rw [hJ y]
  simp_rw [hJK]
  have hcK : Measurable fun a => ENNReal.ofReal |(r ^ Fintype.card (FreeIdx d s N))⁻¹| * K a :=
    measurable_const.mul hK
  rw [lintegral_smul_euclid hr0.ne' K hK, ← lintegral_const_mul _ hK,
    ← lintegral_const_mul _ hcK]
  refine lintegral_congr fun x => ?_
  have hjac : ENNReal.ofReal |(r ^ Fintype.card (FreeIdx d s N))⁻¹| =
      ENNReal.ofReal (jacX d s N β) := by
    congr 1
    rw [abs_of_pos (by positivity), ← inv_pow, hr, inv_div]; rfl
  have hZ : (condZ (d := d) (s := s) (N := N) β (fun _ => 1))⁻¹ =
      ENNReal.ofReal (condZ (d := d) (s := s) (N := N) β (fun _ => 1)).toReal⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (condZ_toReal_pos β), ENNReal.ofReal_toReal (condZ_ne β _).2]
  have hG'x : ∀ σ, G' (liftAll σ (vX β x)) =
      ENNReal.ofReal (Real.exp (-(β * wilsonDev (cfgσ β σ x)))) * F (embedFree 0 x) := by
    intro σ
    simp only [hG'def, boltz]
    rw [show freeCfg (liftAll σ (vX β x)) = cfgσ β σ x from rfl, fluctCoord_cfgσ hβ]
  simp only [hKdef, hG'x, hjac, hZ, ← Finset.sum_mul, gnomDensPi]
  have hsplit : ∀ a b c e : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      ENNReal.ofReal (a * b * c * e) =
        ENNReal.ofReal a * ENNReal.ofReal b * ENNReal.ofReal c * ENNReal.ofReal e := by
    intro a b c e ha hb hc
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul ha]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ => (Real.exp_pos _).le),
    ← ENNReal.ofReal_prod_of_nonneg (fun c _ => (gnomDens_pos _).le), mExact, foldSum,
    hsplit _ _ _ _ (inv_nonneg.mpr (condZ_toReal_pos β).le) (by unfold jacX; positivity)
      (Finset.sum_nonneg fun σ _ => (Real.exp_pos _).le)]
  ring

theorem stage5FluctLaw_oneCfg_eq {β : ℝ} (hβ : 0 < β) :
    stage5FluctLaw (oneCfg (d := d) (s := s) (N := N)) β =
      (volume.withDensity fun x => ENNReal.ofReal (mExact β x)).map (embedFree 0) := by
  ext T hT
  rw [← lintegral_indicator_one hT, lintegral_stage5FluctLaw hβ _ (measurable_one.indicator hT),
    Measure.map_apply (measurable_embedFree 0) hT,
    withDensity_apply _ (hT.preimage (measurable_embedFree 0)),
    ← lintegral_indicator (hT.preimage (measurable_embedFree 0))]
  refine lintegral_congr fun x => ?_
  by_cases hx : embedFree 0 x ∈ T
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ embedFree 0 ⁻¹' T from hx)]
    simp
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x ∉ embedFree 0 ⁻¹' T from hx)]
    simp

theorem axialK_inv_posDef : ((axialK (d := d) (s := s) (N := N))⁻¹).PosDef := axialK_posDef.inv

theorem axialK_inv_inv : ((axialK (d := d) (s := s) (N := N))⁻¹)⁻¹ = axialK :=
  Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr axialK_posDef.det_pos.ne')

theorem axRef_oneCfg_eq (β : ℝ) :
    axRef (oneCfg (d := d) (s := s) (N := N)) β =
      (volume.withDensity fun x => ENNReal.ofReal (gaussPDFMat (axialK⁻¹) x)).map (embedFree 0) := by
  rw [axRef_eq _ oneCfg_tree β, multivariateGaussian_eq_withDensity axialK_inv_posDef]

/-- Free part of a full fluctuation vector. -/
noncomputable def projFree (z : EuclideanSpace ℝ (AdjForm d s N)) : EuclideanSpace ℝ (FreeIdx d s N) :=
  WithLp.toLp 2 fun i => z.ofLp i.1

theorem measurable_projFree : Measurable (projFree (d := d) (s := s) (N := N)) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (by fun_prop)

theorem projFree_embedFree (c0 : AdjForm d s N → ℝ) (x : EuclideanSpace ℝ (FreeIdx d s N)) :
    projFree (embedFree c0 x) = x := by
  simp only [projFree, embedFree]
  congr 1
  funext i
  rw [dif_pos i.2]

/-- **The exact density** of the exact law w.r.t. the axial Gaussian. -/
noncomputable def wExact (β : ℝ) (z : EuclideanSpace ℝ (AdjForm d s N)) : ℝ :=
  mExact β (projFree z) / gaussPDFMat ((axialK (d := d) (s := s) (N := N))⁻¹) (projFree z)

theorem measurable_wExact (β : ℝ) : Measurable (wExact (d := d) (s := s) (N := N) β) :=
  ((measurable_mExact β).comp measurable_projFree).div
    ((measurable_gaussPDFMat _).comp measurable_projFree)

theorem mExact_nonneg (β : ℝ) (x : EuclideanSpace ℝ (FreeIdx d s N)) : 0 ≤ mExact β x := by
  have := condZ_toReal_pos (d := d) (s := s) (N := N) β
  unfold mExact jacX foldSum
  refine mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ => (Real.exp_pos _).le))
    (Finset.prod_nonneg fun c _ => (gnomDens_pos _).le)

theorem wExact_nonneg (β : ℝ) (z : EuclideanSpace ℝ (AdjForm d s N)) : 0 ≤ wExact β z :=
  div_nonneg (mExact_nonneg β _) (gaussPDFMat_pos _ axialK_inv_posDef _).le

/-- `(map E μ).withDensity f = map E (μ.withDensity (f ∘ E))`. -/
theorem withDensity_map_eq {α β' : Type*} [MeasurableSpace α] [MeasurableSpace β'] (μ : Measure α)
    {E : α → β'} (hE : Measurable E) {f : β' → ℝ≥0∞} (hf : Measurable f) :
    (μ.map E).withDensity f = (μ.withDensity (f ∘ E)).map E := by
  ext T hT
  rw [withDensity_apply _ hT, Measure.map_apply hE hT, withDensity_apply _ (hT.preimage hE),
    setLIntegral_map hT hf hE]
  rfl

/-- **The `density` field of `ExactAxialDensity`, proved**: the exact law is the axial Gaussian
with density `wExact`. -/
theorem stage5FluctLaw_density {β : ℝ} (hβ : 0 < β) :
    stage5FluctLaw (oneCfg (d := d) (s := s) (N := N)) β =
      (axRef oneCfg β).withDensity fun z => ENNReal.ofReal (wExact β z) := by
  have hw : Measurable fun z => ENNReal.ofReal (wExact (d := d) (s := s) (N := N) β z) :=
    ENNReal.measurable_ofReal.comp (measurable_wExact β)
  have hg : Measurable fun x => ENNReal.ofReal
      (gaussPDFMat ((axialK (d := d) (s := s) (N := N))⁻¹) x) :=
    ENNReal.measurable_ofReal.comp (measurable_gaussPDFMat _)
  rw [stage5FluctLaw_oneCfg_eq hβ, axRef_oneCfg_eq, withDensity_map_eq _ (measurable_embedFree 0) hw,
    ← withDensity_mul _ hg (hw.comp (measurable_embedFree 0))]
  congr 2
  funext x
  simp only [Pi.mul_apply, Function.comp_apply, wExact, projFree_embedFree]
  rw [← ENNReal.ofReal_mul (gaussPDFMat_pos _ axialK_inv_posDef _).le,
    mul_div_cancel₀ _ (gaussPDFMat_pos _ axialK_inv_posDef _).ne']

/-- The all-upper-hemisphere sign pattern. -/
def allTrue : FL d s N → Bool := fun _ => true

/-- Haar-Jacobian part: `2 ∑_ℓ log(1 + |v_ℓ|²)` (`= −logHaarJac` restricted to free links). -/
noncomputable def haarLog (β : ℝ) (y : EuclideanSpace ℝ (FreeIdx d s N)) : ℝ :=
  2 * ∑ c, Real.log (1 + ∑ α, vX β y c α ^ 2)

/-- Relative fold sum `∑_σ exp(−β (S(W_σ) − S(W_+)))` (the `σ = +` term is `1`). -/
noncomputable def foldRel (β : ℝ) (y : EuclideanSpace ℝ (FreeIdx d s N)) : ℝ :=
  ∑ σ : FL d s N → Bool,
    Real.exp (-(β * (wilsonDev (cfgσ β σ y) - wilsonDev (cfgσ β allTrue y))))

theorem foldRel_pos (β : ℝ) (y : EuclideanSpace ℝ (FreeIdx d s N)) : 0 < foldRel β y :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- **The log-density remainder** `V = β S(W_+) − ½⟨y,Ky⟩ + 2∑ log(1+|v|²) − log(fold)`. -/
noncomputable def VExact (β : ℝ) (z : EuclideanSpace ℝ (AdjForm d s N)) : ℝ :=
  β * wilsonDev (cfgσ β allTrue (projFree z)) -
    (1 / 2) * ((projFree z).ofLp ⬝ᵥ (axialK (d := d) (s := s) (N := N)) *ᵥ (projFree z).ofLp) +
    haarLog β (projFree z) - Real.log (foldRel β (projFree z))

/-- Normalisation of `N(0, K⁻¹)`: `(2π)^{-|Free|/2} (det K⁻¹)^{-1/2}`. -/
noncomputable def gaussConst (d s N : ℕ) [NeZero s] [NeZero N] : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card (FreeIdx d s N) *
    (Real.sqrt ((axialK (d := d) (s := s) (N := N))⁻¹.det))⁻¹

theorem gaussConst_pos : 0 < gaussConst d s N := by
  have := axialK_inv_posDef (d := d) (s := s) (N := N) |>.det_pos
  unfold gaussConst; positivity

/-- **The constant `r`** (free, as in the bridge): `Z⁻¹ (s/√β)^{|Free|} (2π²)^{-|FL|} / c_K`. -/
noncomputable def rExact (d s N : ℕ) [NeZero s] [NeZero N] (β : ℝ) : ℝ :=
  (condZ (d := d) (s := s) (N := N) β (fun _ => 1)).toReal⁻¹ * jacX d s N β *
    ((2 * Real.pi ^ 2)⁻¹) ^ Fintype.card (FL d s N) / gaussConst d s N

theorem foldSum_eq (β : ℝ) (y : EuclideanSpace ℝ (FreeIdx d s N)) :
    foldSum β y = Real.exp (-(β * wilsonDev (cfgσ β allTrue y))) * foldRel β y := by
  rw [foldSum, foldRel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Real.exp_add]; congr 1; ring

theorem prod_gnomDens_eq (β : ℝ) (y : EuclideanSpace ℝ (FreeIdx d s N)) :
    ∏ c, gnomDens (vX β y c) =
      ((2 * Real.pi ^ 2)⁻¹) ^ Fintype.card (FL d s N) * Real.exp (-haarLog β y) := by
  unfold gnomDens haarLog
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun c _ => ?_
  have hpos : 0 < 1 + ∑ α, vX β y c α ^ 2 := by positivity
  rw [show -(2 * Real.log (1 + ∑ α, vX β y c α ^ 2)) =
    -(Real.log ((1 + ∑ α, vX β y c α ^ 2) ^ 2)) by rw [Real.log_pow]; push_cast; ring,
    Real.exp_neg, Real.exp_log (by positivity)]

theorem gaussPDFMat_axialK_eq (y : EuclideanSpace ℝ (FreeIdx d s N)) :
    gaussPDFMat ((axialK (d := d) (s := s) (N := N))⁻¹) y =
      gaussConst d s N * Real.exp (-(1 / 2) * (y.ofLp ⬝ᵥ axialK *ᵥ y.ofLp)) := by
  rw [gaussPDFMat, axialK_inv_inv, gaussConst]

/-- **`w = r e^{−V}` exactly** (everywhere, not only on the box). -/
theorem wExact_eq (β : ℝ) (z : EuclideanSpace ℝ (AdjForm d s N)) :
    wExact β z = rExact d s N β * Real.exp (-VExact β z) := by
  set y := projFree z
  have hZ := condZ_toReal_pos (d := d) (s := s) (N := N) β
  have hF := foldRel_pos β y
  have hg := gaussConst_pos (d := d) (s := s) (N := N)
  rw [wExact, mExact, foldSum_eq, prod_gnomDens_eq, gaussPDFMat_axialK_eq, rExact, VExact]
  rw [show -(β * wilsonDev (cfgσ β allTrue y) -
      (1 / 2) * (y.ofLp ⬝ᵥ (axialK (d := d) (s := s) (N := N)) *ᵥ y.ofLp) +
      haarLog β y - Real.log (foldRel β y)) =
      -(β * wilsonDev (cfgσ β allTrue y)) +
      (1 / 2) * (y.ofLp ⬝ᵥ (axialK (d := d) (s := s) (N := N)) *ᵥ y.ofLp) +
      -haarLog β y + Real.log (foldRel β y) by ring,
    Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hF,
    show -(1 / 2) * (y.ofLp ⬝ᵥ (axialK (d := d) (s := s) (N := N)) *ᵥ y.ofLp) =
      -((1 / 2) * (y.ofLp ⬝ᵥ (axialK (d := d) (s := s) (N := N)) *ᵥ y.ofLp)) by ring,
    Real.exp_neg]
  have hq : Real.exp (-((y.ofLp ⬝ᵥ (axialK (d := d) (s := s) (N := N)) *ᵥ y.ofLp) / 2)) *
      Real.exp ((y.ofLp ⬝ᵥ (axialK (d := d) (s := s) (N := N)) *ᵥ y.ofLp) / 2) = 1 := by
    rw [← Real.exp_add]; simp
  field_simp
  linear_combination (-(jacX d s N β * foldRel β y * Real.exp (-haarLog β y))) * hq

theorem cfgσ_allTrue (β : ℝ) (y : EuclideanSpace ℝ (FreeIdx d s N)) :
    cfgσ β allTrue y = fineCfg β (ext0 y.ofLp) := by
  funext ℓ
  rw [fineCfg_apply]
  by_cases h : IsFree ℓ
  · rw [cfgσ, freeCfg_free _ h]
    simp only [liftAll, allTrue, lift, if_true]
    congr 1
    funext α
    simp only [vX, Jfree_apply, PiLp.smul_apply, smul_eq_mul, ext0, dif_pos h]
    ring
  · rw [cfgσ, freeCfg_nonfree _ h]
    have : (fun α : Fin 3 => 1 / Real.sqrt β * ((s : ℝ) * ext0 y.ofLp (ℓ, α))) = 0 := by
      funext α; simp [ext0, h]
    rw [this, chartQ_zero]; rfl

theorem abs_vX_le {β p : ℝ} (hβ : 0 < β) {y : EuclideanSpace ℝ (FreeIdx d s N)}
    (hy : ∀ i, |y.ofLp i| ≤ p) (c : FL d s N) (α : Fin 3) :
    vX β y c α ^ 2 ≤ (s : ℝ) ^ 2 * p ^ 2 / β := by
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  simp only [vX, Jfree_apply, PiLp.smul_apply, smul_eq_mul]
  rw [mul_pow, div_pow, Real.sq_sqrt hβ.le]
  have h2 : y.ofLp ⟨(c.1.1, α), ⟨c.1.2, c.2⟩⟩ ^ 2 ≤ p ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hy _) 2
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hβ]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem card_FL_le : Fintype.card (FL d s N) ≤ Fintype.card (Link d s N) :=
  (Fintype.card_subtype_le _).trans (Fintype.card_subtype_le _)

/-- Haar-Jacobian part on the box: `0 ≤ 2∑ log(1+|v|²) ≤ 6 |links| s²p²/β`
(same constant as Stage 6's `logHaarJac_bound`). -/
theorem haarLog_bounds {β p : ℝ} (hβ : 0 < β) {y : EuclideanSpace ℝ (FreeIdx d s N)}
    (hy : ∀ i, |y.ofLp i| ≤ p) :
    0 ≤ haarLog β y ∧ haarLog β y ≤ 6 * (Fintype.card (Link d s N) : ℝ) * ((s : ℝ) ^ 2 * p ^ 2 / β) := by
  have hT : 0 ≤ (s : ℝ) ^ 2 * p ^ 2 / β := by positivity
  have hterm : ∀ c : FL d s N, 0 ≤ Real.log (1 + ∑ α, vX β y c α ^ 2) ∧
      Real.log (1 + ∑ α, vX β y c α ^ 2) ≤ 3 * ((s : ℝ) ^ 2 * p ^ 2 / β) := by
    intro c
    have h0 : 0 ≤ ∑ α, vX β y c α ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨Real.log_nonneg (by linarith), ?_⟩
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + ∑ α, vX β y c α ^ 2 by linarith)
    have h2 : ∑ α, vX β y c α ^ 2 ≤ 3 * ((s : ℝ) ^ 2 * p ^ 2 / β) := by
      rw [Fin.sum_univ_three]
      linarith [abs_vX_le hβ hy c 0, abs_vX_le hβ hy c 1, abs_vX_le hβ hy c 2]
    linarith
  unfold haarLog
  refine ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg fun c _ => (hterm c).1), ?_⟩
  calc 2 * ∑ c, Real.log (1 + ∑ α, vX β y c α ^ 2)
      ≤ 2 * ∑ _c : FL d s N, 3 * ((s : ℝ) ^ 2 * p ^ 2 / β) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => (hterm c).2) (by norm_num)
    _ = 6 * (Fintype.card (FL d s N) : ℝ) * ((s : ℝ) ^ 2 * p ^ 2 / β) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ 6 * (Fintype.card (Link d s N) : ℝ) * ((s : ℝ) ^ 2 * p ^ 2 / β) := by
        gcongr; exact_mod_cast card_FL_le

/-- `⟨y, K y⟩ ≤ 48 s² |Λ| d² p²` on the box. -/
theorem quad_le_box {p : ℝ} (hp : 0 ≤ p) (y : FreeIdx d s N → ℝ) (hy : ∀ i, |y i| ≤ p) :
    y ⬝ᵥ ((axialK (d := d) (s := s) (N := N)) *ᵥ y) ≤
      48 * (s : ℝ) ^ 2 * ((Fintype.card (Site d s N) : ℝ) * d * d) * p ^ 2 := by
  have hA : ∀ q, |ext0 y q| ≤ p := fun q => by
    unfold ext0; split_ifs
    · exact hy _
    · simpa using hp
  rw [axialK_quad]
  have hP : ∀ P, ((curlMat (d := d) (s := s) (N := N)) *ᵥ ext0 y) P ^ 2 ≤ 16 * p ^ 2 := by
    rintro ⟨⟨x, μ, ν⟩, α⟩
    rw [curlMat_mulVec]
    split_ifs
    · have h1 := hA ((x, μ), α); have h2 := hA ((x + unitVec μ, ν), α)
      have h3 := hA ((x + unitVec ν, μ), α); have h4 := hA ((x, ν), α)
      have hb : |ext0 y ((x, μ), α) + ext0 y ((x + unitVec μ, ν), α) -
          ext0 y ((x + unitVec ν, μ), α) - ext0 y ((x, ν), α)| ≤ 4 * p := by
        have := abs_sub (ext0 y ((x, μ), α) + ext0 y ((x + unitVec μ, ν), α) -
          ext0 y ((x + unitVec ν, μ), α)) (ext0 y ((x, ν), α))
        have := abs_sub (ext0 y ((x, μ), α) + ext0 y ((x + unitVec μ, ν), α))
          (ext0 y ((x + unitVec ν, μ), α))
        have := abs_add_le (ext0 y ((x, μ), α)) (ext0 y ((x + unitVec μ, ν), α))
        linarith
      calc _ = |ext0 y ((x, μ), α) + ext0 y ((x + unitVec μ, ν), α) -
          ext0 y ((x + unitVec ν, μ), α) - ext0 y ((x, ν), α)| ^ 2 := (sq_abs _).symm
        _ ≤ (4 * p) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
        _ = 16 * p ^ 2 := by ring
    · nlinarith
  calc (s : ℝ) ^ 2 * ∑ P, ((curlMat (d := d) (s := s) (N := N)) *ᵥ ext0 y) P ^ 2
      ≤ (s : ℝ) ^ 2 * ∑ _P : (Site d s N × Fin d × Fin d) × Fin 3, 16 * p ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun P _ => hP P) (by positivity)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [Fintype.card_prod, Fintype.card_fin]
        push_cast; ring

theorem cfgσ_lowerHemi (β : ℝ) {σ : FL d s N → Bool} (hσ : σ ≠ allTrue)
    (y : EuclideanSpace ℝ (FreeIdx d s N)) :
    cfgσ β σ y ∈ lowerHemi (oneCfg (d := d) (s := s) (N := N)) := by
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hσ
  have hc' : σ c = false := by simpa [allTrue] using hc
  have hfree : IsFree c.1.1 := ⟨c.1.2, c.2⟩
  refine ⟨c.1.1, ?_⟩
  rw [mul_inv_oneCfg, cfgσ, freeCfg_free _ hfree]
  simp only [liftAll, Subtype.coe_eta, hc', lift, Bool.false_eq_true, if_false, negQ, chartQ]
  have : 0 < 1 / Real.sqrt (1 + ∑ α, vX β y c α ^ 2) := by positivity
  linarith

/-- The quadratic action bound on the box: `β S(W_+) ≤ 24 s²|Λ|d² p² + 42 |Λ|d² s³p³/√β`. -/
noncomputable def quadBd (d s N : ℕ) [NeZero s] [NeZero N] (β p : ℝ) : ℝ :=
  24 * (s : ℝ) ^ 2 * ((Fintype.card (Site d s N) : ℝ) * d * d) * p ^ 2 +
    42 * ((Fintype.card (Site d s N) : ℝ) * d * d) * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β)

theorem beta_wilsonDev_le {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p)
    (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β) {y : EuclideanSpace ℝ (FreeIdx d s N)}
    (hy : ∀ i, |y.ofLp i| ≤ p) :
    β * wilsonDev (cfgσ β allTrue y) ≤ quadBd d s N β p := by
  have h1 := wilson_quad_approx_free hβ hp hpβ y.ofLp hy
  have h2 := quad_le_box hp y.ofLp hy
  rw [cfgσ_allTrue] 
  unfold quadBd
  have := (abs_le.mp h1).2
  nlinarith

/-- The fold bound: `1 ≤ fold ≤ 1 + 2^{|FL|} e^{−β/regConst² + quadBd}` on the box. -/
theorem foldRel_bounds (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p)
    (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β) {y : EuclideanSpace ℝ (FreeIdx d s N)}
    (hy : ∀ i, |y.ofLp i| ≤ p) :
    1 ≤ foldRel β y ∧ foldRel β y ≤
      1 + 2 ^ Fintype.card (FL d s N) *
        Real.exp (-(β / (regConst d s : ℝ) ^ 2) + quadBd d s N β p) := by
  set f : (FL d s N → Bool) → ℝ :=
    fun σ => Real.exp (-(β * (wilsonDev (cfgσ β σ y) - wilsonDev (cfgσ β allTrue y)))) with hf
  have hf1 : f allTrue = 1 := by simp [hf]
  have hfB : ∀ σ ≠ allTrue, f σ ≤ Real.exp (-(β / (regConst d s : ℝ) ^ 2) + quadBd d s N β p) := by
    intro σ hσ
    refine Real.exp_le_exp.mpr ?_
    have hW := wilsonDev_ge_of_lowerHemi hs hd (cfgσ β σ y) (freeCfg_tree _) (freeCfg_ax _)
      (cfgσ_lowerHemi β hσ y)
    have hB := beta_wilsonDev_le hβ hp hpβ hy
    have : β * (1 / (regConst d s : ℝ) ^ 2) ≤ β * wilsonDev (cfgσ β σ y) :=
      mul_le_mul_of_nonneg_left hW hβ.le
    rw [mul_one_div] at this
    nlinarith
  have hsum : foldRel β y = f allTrue + ∑ σ ∈ Finset.univ.erase allTrue, f σ :=
    (Finset.add_sum_erase _ f (Finset.mem_univ _)).symm
  constructor
  · rw [hsum, hf1]
    linarith [Finset.sum_nonneg fun σ (_ : σ ∈ Finset.univ.erase allTrue) => (Real.exp_pos (-(β *
      (wilsonDev (cfgσ β σ y) - wilsonDev (cfgσ β allTrue y))))).le]
  · rw [hsum, hf1]
    have h1 : ∑ σ ∈ Finset.univ.erase allTrue, f σ ≤
        ∑ _σ ∈ Finset.univ.erase (allTrue (d := d) (s := s) (N := N)),
          Real.exp (-(β / (regConst d s : ℝ) ^ 2) + quadBd d s N β p) :=
      Finset.sum_le_sum fun σ hσ => hfB σ (Finset.ne_of_mem_erase hσ)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : ((Finset.univ.erase (allTrue (d := d) (s := s) (N := N))).card : ℝ) ≤
        2 ^ Fintype.card (FL d s N) := by
      have : (Finset.univ.erase (allTrue (d := d) (s := s) (N := N))).card ≤
          Fintype.card (FL d s N → Bool) :=
        (Finset.card_erase_le).trans (by rw [Finset.card_univ])
      rw [Fintype.card_fun, Fintype.card_bool] at this
      exact_mod_cast this
    have h3 := Real.exp_pos (-(β / (regConst d s : ℝ) ^ 2) + quadBd d s N β p)
    nlinarith

/-- **The fold term** `δ_fold(β,p) = log(1 + 2^{|FL|} e^{−β/regConst² + quadBd(β,p)})`. -/
noncomputable def deltaFold (d s N : ℕ) [NeZero s] [NeZero N] (β p : ℝ) : ℝ :=
  Real.log (1 + 2 ^ Fintype.card (FL d s N) *
    Real.exp (-(β / (regConst d s : ℝ) ^ 2) + quadBd d s N β p))

/-- **The explicit δ of Stage 7**: `δ₇ = δ₆ + δ_fold`. -/
noncomputable def delta7 (d s N : ℕ) [NeZero s] [NeZero N] (β p : ℝ) : ℝ :=
  delta6 d s N β p + deltaFold d s N β p

theorem projFree_smallField {p : ℝ} {z : EuclideanSpace ℝ (AdjForm d s N)}
    (hz : z ∈ smallField p) : ∀ i, |(projFree z).ofLp i| ≤ p := fun i => hz i.1

/-- **`quad_approx`, PROVED**: `|V| ≤ δ₇(β,p)` on the box. -/
theorem VExact_bound (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p)
    (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β) {z : EuclideanSpace ℝ (AdjForm d s N)}
    (hz : z ∈ smallField p) : |VExact β z| ≤ delta7 d s N β p := by
  have hy := projFree_smallField hz
  set y := projFree z
  have h1 := wilson_quad_approx_free hβ hp hpβ y.ofLp hy
  rw [← cfgσ_allTrue] at h1
  have h2 := haarLog_bounds hβ hy
  obtain ⟨hF1, hF2⟩ := foldRel_bounds hs hd hβ hp hpβ hy
  have hL0 : 0 ≤ Real.log (foldRel β y) := Real.log_nonneg hF1
  have hL1 : Real.log (foldRel β y) ≤ deltaFold d s N β p :=
    Real.log_le_log (foldRel_pos β y) hF2
  have hV : VExact β z = (β * wilsonDev (cfgσ β allTrue y) -
      (1 / 2) * (y.ofLp ⬝ᵥ (axialK (d := d) (s := s) (N := N)) *ᵥ y.ofLp)) +
      haarLog β y - Real.log (foldRel β y) := rfl
  rw [hV, delta7, delta6]
  have ha := abs_le.mp h1
  rw [abs_le]
  constructor <;> linarith [ha.1, ha.2, h2.1, h2.2]

/-- **STEP 3, the first `ExactAxialDensity`**: at the trivial background, for `s, d ≥ 2`,
`β > 0`, `0 ≤ p`, `144 s²p² ≤ β`, with the explicit `δ₇(β,p) = δ₆ + δ_fold`. -/
noncomputable def exactAxialDensity (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p)
    (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β) : ExactAxialDensity d s N β p (delta7 d s N β p) where
  w := wExact β
  w_meas := measurable_wExact β
  w_nonneg := wExact_nonneg β
  density := stage5FluctLaw_density hβ
  r := rExact d s N β
  V := VExact β
  small_field := fun z _ => wExact_eq β z
  quad_approx := fun _ hz => VExact_bound hs hd hβ hp hpβ hz

/-- **An explicit, non-asymptotic instance**: for every `β > 0`, `0 ≤ p`, `144 s²p² ≤ β`, a
genuine `CoarseConditionedBridge oneCfg β p δ₇(β,p) eps6(β,p)`. -/
noncomputable def bridgeAt (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p)
    (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β) :
    CoarseConditionedBridge (oneCfg (d := d) (s := s) (N := N)) β p (delta7 d s N β p)
      (eps6 d s N β p) :=
  coarseConditionedBridge_of_density hs hd hβ hp
    (by have : 0 ≤ (s : ℝ) ^ 2 * p ^ 2 := by positivity
        linarith)
    (exactAxialDensity hs hd hβ hp hpβ)

open Filter Topology in
/-- **`δ_fold(β, β^{1/8}) → 0`**: the exponent is `−β/regConst² + O(β^{1/4})`. -/
theorem tendsto_deltaFold (hs : 2 ≤ s) (hd : 2 ≤ d) :
    Tendsto (fun β => deltaFold d s N β (β ^ (1 / 8 : ℝ))) atTop (𝓝 0) := by
  have hR : 0 < (regConst d s : ℝ) ^ 2 := by have := regConst_pos hs hd; positivity
  set a : ℝ := 24 * (s : ℝ) ^ 2 * ((Fintype.card (Site d s N) : ℝ) * d * d)
  set b : ℝ := 42 * ((Fintype.card (Site d s N) : ℝ) * d * d) * (s : ℝ) ^ 3
  set E : ℝ → ℝ := fun β => -(β / (regConst d s : ℝ) ^ 2) + quadBd d s N β (β ^ (1 / 8 : ℝ))
  have hE : ∀ β : ℝ, 0 < β → E β =
      β ^ (1 / 4 : ℝ) * (a - β ^ (3 / 4 : ℝ) / (regConst d s : ℝ) ^ 2) + b * β ^ (-(1 / 8 : ℝ)) := by
    intro β hβ
    have e1 : (β ^ (1 / 8 : ℝ)) ^ 3 / Real.sqrt β = β ^ (-(1 / 8 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hβ.le, ← Real.rpow_sub hβ]
      norm_num
    have e2 : (β ^ (1 / 8 : ℝ)) ^ 2 = β ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le]; norm_num
    have e3 : β ^ (1 / 4 : ℝ) * β ^ (3 / 4 : ℝ) = β := by
      rw [← Real.rpow_add hβ]; norm_num
    simp only [E, quadBd, a, b]
    rw [show (s : ℝ) ^ 3 * (β ^ (1 / 8 : ℝ)) ^ 3 / Real.sqrt β =
      (s : ℝ) ^ 3 * ((β ^ (1 / 8 : ℝ)) ^ 3 / Real.sqrt β) by ring, e1, e2]
    have : β / (regConst d s : ℝ) ^ 2 =
        β ^ (1 / 4 : ℝ) * β ^ (3 / 4 : ℝ) / (regConst d s : ℝ) ^ 2 := by rw [e3]
    rw [this]; ring
  have hlim : Tendsto E atTop atBot := by
    have h1 : Tendsto (fun β : ℝ => β ^ (1 / 4 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    have h2 : Tendsto (fun β : ℝ => a - β ^ (3 / 4 : ℝ) / (regConst d s : ℝ) ^ 2) atTop atBot := by
      have := (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 4 by norm_num)).atTop_div_const hR
      have h := tendsto_atBot_add_const_left atTop a (tendsto_neg_atTop_atBot.comp this)
      refine h.congr fun β => ?_
      simp [sub_eq_add_neg]
    have h3 : Tendsto (fun β : ℝ => b * β ^ (-(1 / 8 : ℝ))) atTop (𝓝 (b * 0)) :=
      (tendsto_rpow_neg_atTop (by norm_num)).const_mul b
    refine ((Tendsto.atTop_mul_atBot₀ h1 h2).atBot_add h3).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    exact (hE β hβ).symm
  have hexp : Tendsto (fun β => Real.exp (E β)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp hlim
  have h4 : Tendsto (fun β => 1 + 2 ^ Fintype.card (FL d s N) * Real.exp (E β)) atTop
      (𝓝 (1 + 2 ^ Fintype.card (FL d s N) * 0)) := (hexp.const_mul _).const_add 1
  rw [mul_zero, add_zero] at h4
  have h5 := ((Real.continuousAt_log one_ne_zero).tendsto).comp h4
  rw [Real.log_one] at h5
  exact h5

open Filter Topology in
/-- **`δ₇(β, β^{1/8}) → 0`.** -/
theorem tendsto_delta7 (hs : 2 ≤ s) (hd : 2 ≤ d) :
    Tendsto (fun β => delta7 d s N β (β ^ (1 / 8 : ℝ))) atTop (𝓝 0) := by
  have := (tendsto_delta6 (d := d) (s := s) (N := N)).add (tendsto_deltaFold (N := N) hs hd)
  rw [zero_add] at this
  exact this

open Filter Topology in
/-- **STEP 4, HEADLINE: the first actual instance of `CoarseConditionedBridge`.**  For `s, d ≥ 2`
and fixed `N`: for all large `β`, with `p(β) = β^{1/8}`, there is a genuine
`CoarseConditionedBridge oneCfg β p(β) δ₇(β,p(β)) εL(β)`, `εL = eps6`, and both `δ₇ → 0` and
`εL → 0`.  No hypothesis besides `s, d ≥ 2`. -/
theorem coarseConditionedBridge_instance (hs : 2 ≤ s) (hd : 2 ≤ d) :
    (∀ᶠ β : ℝ in atTop, Nonempty (CoarseConditionedBridge (oneCfg (d := d) (s := s) (N := N)) β
      (β ^ (1 / 8 : ℝ)) (delta7 d s N β (β ^ (1 / 8 : ℝ))) (eps6 d s N β (β ^ (1 / 8 : ℝ))))) ∧
    Tendsto (fun β => delta7 d s N β (β ^ (1 / 8 : ℝ))) atTop (𝓝 0) ∧
    Tendsto (fun β => eps6 d s N β (β ^ (1 / 8 : ℝ))) atTop (𝓝 0) := by
  refine ⟨?_, tendsto_delta7 hs hd, tendsto_eps6 hs hd⟩
  filter_upwards [stage6_bridge_eventually (N := N) hs hd, eventually_spβ (s := s),
    eventually_gt_atTop (0 : ℝ)] with β hB hspβ hβ
  exact hB _ (exactAxialDensity hs hd hβ (Real.rpow_nonneg hβ.le _) hspβ)

open Filter Topology in
/-- The `s = 2` case asked for (any `d ≥ 2`, any `N`). -/
theorem coarseConditionedBridge_instance_s2 (hd : 2 ≤ d) :
    (∀ᶠ β : ℝ in atTop, Nonempty (CoarseConditionedBridge (oneCfg (d := d) (s := 2) (N := N)) β
      (β ^ (1 / 8 : ℝ)) (delta7 d 2 N β (β ^ (1 / 8 : ℝ))) (eps6 d 2 N β (β ^ (1 / 8 : ℝ))))) ∧
    Tendsto (fun β => delta7 d 2 N β (β ^ (1 / 8 : ℝ))) atTop (𝓝 0) ∧
    Tendsto (fun β => eps6 d 2 N β (β ^ (1 / 8 : ℝ))) atTop (𝓝 0) :=
  coarseConditionedBridge_instance le_rfl hd

end Exact

end MathIR.YM.BalabanStage7

#print axioms MathIR.YM.BalabanStage7.lintegral_pi_prod
#print axioms MathIR.YM.BalabanStage7.pi_withDensity
#print axioms MathIR.YM.BalabanStage7.integral_cube_gauss
#print axioms MathIR.YM.BalabanStage7.lintegral_ray
#print axioms MathIR.YM.BalabanStage7.pi_gaussianReal_eq
#print axioms MathIR.YM.BalabanStage7.lintegral_scale3
#print axioms MathIR.YM.BalabanStage7.cauchy3
#print axioms MathIR.YM.BalabanStage7.qLf_norm
#print axioms MathIR.YM.BalabanStage7.nrm_qL
#print axioms MathIR.YM.BalabanStage7.γ4_split
#print axioms MathIR.YM.BalabanStage7.γ4_zero
#print axioms MathIR.YM.BalabanStage7.su2Haar_eq_projGauss
#print axioms MathIR.YM.BalabanStage7.gnomonicHaarDensity
#print axioms MathIR.YM.BalabanStage7.gnomonicHaarDensity_lower
#print axioms MathIR.YM.BalabanStage7.chartQ_chartInv
#print axioms MathIR.YM.BalabanStage7.su2Haar_equator
#print axioms MathIR.YM.BalabanStage7.lintegral_su2Haar_chart
#print axioms MathIR.YM.BalabanStage7.pi_su2Haar_eq_sum
#print axioms MathIR.YM.BalabanStage7.lintegral_pi_su2Haar_chart
#print axioms MathIR.YM.BalabanStage7.stdGaussian_eq_withDensity
#print axioms MathIR.YM.BalabanStage7.map_linear_withDensity
#print axioms MathIR.YM.BalabanStage7.multivariateGaussian_eq_withDensity
#print axioms MathIR.YM.BalabanStage7.measurePreserving_curry
#print axioms MathIR.YM.BalabanStage7.measurePreserving_Jfree
#print axioms MathIR.YM.BalabanStage7.Jfree_apply
#print axioms MathIR.YM.BalabanStage7.fluctCoord_cfgσ
#print axioms MathIR.YM.BalabanStage7.lintegral_stage5FluctLaw
#print axioms MathIR.YM.BalabanStage7.stage5FluctLaw_oneCfg_eq
#print axioms MathIR.YM.BalabanStage7.axRef_oneCfg_eq
#print axioms MathIR.YM.BalabanStage7.withDensity_map_eq
#print axioms MathIR.YM.BalabanStage7.stage5FluctLaw_density
#print axioms MathIR.YM.BalabanStage7.wExact_eq
#print axioms MathIR.YM.BalabanStage7.cfgσ_allTrue
#print axioms MathIR.YM.BalabanStage7.haarLog_bounds
#print axioms MathIR.YM.BalabanStage7.quad_le_box
#print axioms MathIR.YM.BalabanStage7.cfgσ_lowerHemi
#print axioms MathIR.YM.BalabanStage7.beta_wilsonDev_le
#print axioms MathIR.YM.BalabanStage7.foldRel_bounds
#print axioms MathIR.YM.BalabanStage7.VExact_bound
#print axioms MathIR.YM.BalabanStage7.exactAxialDensity
#print axioms MathIR.YM.BalabanStage7.bridgeAt
#print axioms MathIR.YM.BalabanStage7.tendsto_deltaFold
#print axioms MathIR.YM.BalabanStage7.tendsto_delta7
#print axioms MathIR.YM.BalabanStage7.coarseConditionedBridge_instance
#print axioms MathIR.YM.BalabanStage7.coarseConditionedBridge_instance_s2
