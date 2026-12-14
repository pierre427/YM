/-
  MathIR/YM/SU2MultiPlaquetteConnectedCorrelationDecayBridge.lean
  ---------------------------------------------------------------
  Kotecký–Preiss Pinned-Ratio Exponential Boundary-Insensitivity, Thermodynamic
  Cauchy Convergence, and Volume-Uniform Connected Correlation Decay for the
  4D `SU(2)` Multi-Plaquette Wilson Lattice Gauge Theory (`leanprover/lean4:v4.32.0`,
  Mathlib-backed, zero `sorry`, zero warnings, standard axioms only,
  `scope: "exploratory_research"`).

  Discharges Critical-Path Gap 2 (Exponential Decay & Thermodynamic Limit):
    1. **Abstract Kotecký–Preiss Exponential Boundary-Insensitivity & Connected
       Two-Point Correlation Decay (on any finite polymer system):**
       - Under the mass-weighted Kotecký–Preiss condition
           `∀ γ ∈ Λ₂, ∑ x ∈ N_{Λ₂}(γ), |w x| * exp (2 * a x + c x) ≤ a γ`
         and any potential `r : P → ℝ` vanishing on `Λ₂ \ Λ₁` (`r x ≤ 0`) with
         Lipschitz step `incompat γ x → r γ - r x ≤ c x`, proves by strong
         induction on `Λ₂.card` (via the fundamental polymer recursion and the
         Mean Value Theorem on `t ↦ log (1 + w γ * exp t)`):
           (a) `|log (Z(Λ₂)/Z(Λ₂.erase γ)) - log (Z(Λ₁)/Z(Λ₁.erase γ))| ≤ 2 * |w γ| * exp (2 * a γ) * exp (-r γ)`,
           (b) `|Z(Λ₂ \ N_{Λ₂}(γ₀))/Z(Λ₂) - Z(Λ₁ \ N_{Λ₁}(γ₀))/Z(Λ₁)| ≤ 2 * a γ₀ * exp (a γ₀) * exp (-r γ₀)`,
           (c) Exact connected two-point correlation decay:
               `|connectedTwoPoint incompat w Λ γ₁ γ₂| ≤ 2 * |w γ₁| * |w γ₂| * a γ₁ * exp (a γ₁ + a γ₂) * exp (-r γ₁)`.
       - Instantiates `r` with polymer-graph hop distance (`hopsTo`) to yield
         explicit `O(exp (-m * n))` boundary insensitivity and two-point decay
         for arbitrary finite polymer systems.
    2. **Volume-Independence of the 4D `SU(2)` Non-Abelian Polymer Weight:**
       - Defines `intrinsicPolymerWeight4D β Γ := nonAbelianPolymerWeight4D Γ β Γ`
         and proves `nonAbelianPolymerWeight4D Λ β Γ = intrinsicPolymerWeight4D β Γ`
         for all `Γ ⊆ Λ` by product-Haar marginalization (`integral_prodHaar_split`),
         upgrading `wilsonZ4D_div_c0_pow_eq_polymerZ` to a single volume-independent
         polymer weight on all of `ℤ^4`.
    3. **Direct Zero-Hypothesis Instantiation on the Actual 4D `SU(2)` Multi-Plaquette
       Wilson Polymer System:**
       - For every `m ≥ 0` and every `0 < β ≤ su2MultiPlaqBetaDecay m := 1 / (3200 * exp (6 + m))`,
         proves the distance-weighted 4D KP condition with `a Γ = |Γ|` and `c Γ = m * |Γ|`
         with ZERO external hypotheses (reusing `abs_nonAbelianPolymerWeight_le` and
         `rootedClusters4D_card_le`).
       - Proves unconditional, volume-uniform `O(exp (-(m / 2) * D))` exponential
         boundary insensitivity of 4D `SU(2)` pinned polymer ratios and expectations
         in the `ℤ^4` Manhattan (`L¹`) plaquette metric, volume-uniform exponential
         decay of single-plaquette influence (`Λ` vs `Λ.erase p₂`) and of exact
         connected two-point polymer correlations, and thermodynamic Cauchy
         convergence (`CauchySeq` & existence of infinite-volume limit) along any
         exhausting sequence `Λ_n ↑ ℤ^4`.

  `what_it_does_not_establish`:
    - Does NOT establish the continuum limit (`β → ∞`), asymptotic freedom, or a
      positive continuum 4D Yang–Mills mass gap; all bounds hold on the explicit
      strong-coupling window `0 < β ≤ 1 / (3200 * exp (6 + m))`.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.KoteckyPreissPolymerConvergenceBridge
import MathIR.YM.WilsonStrongCouplingAndOSSpectralBridge
import MathIR.YM.SU2MultiPlaquetteHaarPolymerBridge

set_option maxHeartbeats 600000

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.KoteckyPreissPolymerConvergence
open MathIR.YM.WilsonStrongCouplingAndOSSpectral
open MathIR.YM.SU2MultiPlaquetteHaarPolymer
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonAreaLaw

namespace MathIR.YM.SU2MultiPlaquetteConnectedCorrelationDecay

-- ============================================================================
-- Section 1: Elementary Calculus & Mean Value Theorem Bounds
-- ============================================================================

section CalculusHelpers

/-- Elementary Mean Value Theorem bound for `Real.exp`:
    `|exp u - exp v| ≤ max (exp u) (exp v) * |u - v|`. -/
lemma abs_exp_sub_exp_le (u v : ℝ) :
    |Real.exp u - Real.exp v| ≤ max (Real.exp u) (Real.exp v) * |u - v| := by
  have hlt_case : ∀ x y : ℝ, x < y →
      |Real.exp y - Real.exp x| ≤ Real.exp y * |y - x| := by
    intro x y hxy
    have hcont : ContinuousOn Real.exp (Set.Icc x y) := Real.continuous_exp.continuousOn
    have hderiv : ∀ t ∈ Set.Ioo x y, HasDerivAt Real.exp (Real.exp t) t :=
      fun t _ => Real.hasDerivAt_exp t
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp _ hxy hcont hderiv
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
    have hdiff : Real.exp y - Real.exp x = Real.exp c * (y - x) := by
      rw [hslope, div_mul_cancel₀ _ hne]
    rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos c)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hc.2.le) (abs_nonneg _)
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · have h := hlt_case u v hlt
    rw [abs_sub_comm (Real.exp u), abs_sub_comm u v]
    have hmax : Real.exp v ≤ max (Real.exp u) (Real.exp v) := le_max_right _ _
    exact le_trans h (mul_le_mul_of_nonneg_right hmax (abs_nonneg _))
  · simp
  · have h := hlt_case v u hgt
    have hmax : Real.exp u ≤ max (Real.exp u) (Real.exp v) := le_max_left _ _
    exact le_trans h (mul_le_mul_of_nonneg_right hmax (abs_nonneg _))

/-- Key Kotecký–Preiss Mean Value Theorem contraction lemma:
    for `P₁, P₂ ∈ (0, M]` and `|w| * M ≤ b * exp (-b)` (`b ≥ 0`),
    `|log (1 + w * P₂) - log (1 + w * P₁)| ≤ b * |log P₂ - log P₁|`. -/
lemma abs_log_one_add_mul_sub_le {w P₁ P₂ M b : ℝ}
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hP₁M : P₁ ≤ M) (hP₂M : P₂ ≤ M)
    (hb : 0 ≤ b) (hwM : |w| * M ≤ b * Real.exp (-b)) :
    |Real.log (1 + w * P₂) - Real.log (1 + w * P₁)| ≤ b * |Real.log P₂ - Real.log P₁| := by
  let f : ℝ → ℝ := fun t => Real.log (1 + w * Real.exp t)
  have h1_pos : ∀ t : ℝ, Real.exp t ≤ M → Real.exp (-b) ≤ 1 + w * Real.exp t := by
    intro t ht
    have h1 : |w * Real.exp t| ≤ b * Real.exp (-b) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos t)]
      exact le_trans (mul_le_mul_of_nonneg_left ht (abs_nonneg w)) hwM
    have h2 : -(b * Real.exp (-b)) ≤ w * Real.exp t := by
      have := neg_abs_le (w * Real.exp t)
      linarith
    have h3 : Real.exp (-b) ≤ 1 - b * Real.exp (-b) := exp_neg_le_one_sub_mul_exp_neg b
    linarith
  have hderiv_bound : ∀ t : ℝ, Real.exp t ≤ M →
      HasDerivAt f ((w * Real.exp t) / (1 + w * Real.exp t)) t ∧
      |(w * Real.exp t) / (1 + w * Real.exp t)| ≤ b := by
    intro t ht
    have hden_ge : Real.exp (-b) ≤ 1 + w * Real.exp t := h1_pos t ht
    have hden_pos : 0 < 1 + w * Real.exp t := lt_of_lt_of_le (Real.exp_pos (-b)) hden_ge
    have hinner : HasDerivAt (fun s => 1 + w * Real.exp s) (w * Real.exp t) t := by
      have h := ((Real.hasDerivAt_exp t).const_mul w).const_add 1
      simpa using h
    have hf : HasDerivAt f ((w * Real.exp t) / (1 + w * Real.exp t)) t :=
      hinner.log hden_pos.ne'
    have hnum_le : |w * Real.exp t| ≤ b * Real.exp (-b) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos t)]
      exact le_trans (mul_le_mul_of_nonneg_left ht (abs_nonneg w)) hwM
    have habs : |(w * Real.exp t) / (1 + w * Real.exp t)| ≤ b := by
      rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
      have hmul : b * Real.exp (-b) ≤ b * (1 + w * Real.exp t) :=
        mul_le_mul_of_nonneg_left hden_ge hb
      linarith
    exact ⟨hf, habs⟩
  have hlt_case : ∀ t₁ t₂ : ℝ, t₁ < t₂ → Real.exp t₂ ≤ M →
      |f t₂ - f t₁| ≤ b * |t₂ - t₁| := by
    intro t₁ t₂ hlt ht₂
    have hcont : ContinuousOn f (Set.Icc t₁ t₂) := by
      intro t ht
      have hte : Real.exp t ≤ M := le_trans (Real.exp_le_exp.mpr ht.2) ht₂
      exact (hderiv_bound t hte).1.continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo t₁ t₂, HasDerivAt f ((w * Real.exp t) / (1 + w * Real.exp t)) t := by
      intro t ht
      exact (hderiv_bound t (le_trans (Real.exp_le_exp.mpr ht.2.le) ht₂)).1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt hcont hderiv
    have hne : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hdiff : f t₂ - f t₁ = ((w * Real.exp c) / (1 + w * Real.exp c)) * (t₂ - t₁) := by
      rw [hslope, div_mul_cancel₀ _ hne]
    have hcb := (hderiv_bound c (le_trans (Real.exp_le_exp.mpr hc.2.le) ht₂)).2
    rw [hdiff, abs_mul]
    exact mul_le_mul_of_nonneg_right hcb (abs_nonneg _)
  have hf1 : f (Real.log P₁) = Real.log (1 + w * P₁) := by
    simp only [f, Real.exp_log hP₁]
  have hf2 : f (Real.log P₂) = Real.log (1 + w * P₂) := by
    simp only [f, Real.exp_log hP₂]
  rw [← hf1, ← hf2]
  rcases lt_trichotomy (Real.log P₁) (Real.log P₂) with hlt | heq | hgt
  · exact hlt_case _ _ hlt (by rwa [Real.exp_log hP₂])
  · simp [heq]
  · rw [abs_sub_comm (f _), abs_sub_comm (Real.log P₂)]
    exact hlt_case _ _ hgt (by rwa [Real.exp_log hP₁])

end CalculusHelpers

-- ============================================================================
-- Section 2: Abstract Kotecký–Preiss Exponential Boundary-Insensitivity
--            & Connected Two-Point Correlation Decay
-- ============================================================================

section AbstractKPDecay

variable {P : Type*} [DecidableEq P]

/-- Mass-weighted Kotecký–Preiss condition on a finite polymer set `Λ`:
    `∀ γ ∈ Λ, ∑ x ∈ N_Λ(γ), |w x| * exp (2 * a x + c x) ≤ a γ`,
    together with `0 ≤ a x` and `0 ≤ c x` on `Λ`. -/
def WeightedKPCondition (incompat : P → P → Prop) [DecidableRel incompat]
    (w a c : P → ℝ) (Λ : Finset P) : Prop :=
  (∀ x ∈ Λ, 0 ≤ a x) ∧
  (∀ x ∈ Λ, 0 ≤ c x) ∧
  ∀ γ ∈ Λ, ∑ x ∈ incompatNbhd incompat Λ γ, |w x| * Real.exp (2 * a x + c x) ≤ a γ

omit [DecidableEq P] in
lemma WeightedKPCondition.subset {incompat : P → P → Prop} [DecidableRel incompat]
    {w a c : P → ℝ} {Λ Λ' : Finset P}
    (hkp : WeightedKPCondition incompat w a c Λ) (hsub : Λ' ⊆ Λ) :
    WeightedKPCondition incompat w a c Λ' := by
  refine ⟨fun x hx => hkp.1 x (hsub hx), fun x hx => hkp.2.1 x (hsub hx), fun γ hγ => ?_⟩
  have hnbhd : incompatNbhd incompat Λ' γ ⊆ incompatNbhd incompat Λ γ := by
    intro x hx
    simp only [incompatNbhd, Finset.mem_filter] at hx ⊢
    exact ⟨hsub hx.1, hx.2⟩
  calc
    ∑ x ∈ incompatNbhd incompat Λ' γ, |w x| * Real.exp (2 * a x + c x)
        ≤ ∑ x ∈ incompatNbhd incompat Λ γ, |w x| * Real.exp (2 * a x + c x) :=
          Finset.sum_le_sum_of_subset_of_nonneg hnbhd (fun _ _ _ => by positivity)
    _ ≤ a γ := hkp.2.2 γ (hsub hγ)

omit [DecidableEq P] in
/-- A mass-weighted KP condition automatically implies the standard `KPCondition incompat w a Λ`. -/
lemma WeightedKPCondition.toKPCondition {incompat : P → P → Prop} [DecidableRel incompat]
    {w a c : P → ℝ} {Λ : Finset P}
    (hkp : WeightedKPCondition incompat w a c Λ) :
    KPCondition incompat w a Λ := by
  intro γ hγ
  calc
    ∑ x ∈ incompatNbhd incompat Λ γ, kpWeight w a x
        ≤ ∑ x ∈ incompatNbhd incompat Λ γ, |w x| * Real.exp (2 * a x + c x) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxΛ : x ∈ Λ := (Finset.mem_filter.mp hx).1
          unfold kpWeight
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith [hkp.1 x hxΛ, hkp.2.1 x hxΛ])) (abs_nonneg _)
    _ ≤ a γ := hkp.2.2 γ hγ

/-- Subset-deletion partition function ratio `Z(Λ \ S) / Z(Λ)`. -/
noncomputable def delRatio (incompat : P → P → Prop) [DecidableRel incompat]
    (w : P → ℝ) (Λ S : Finset P) : ℝ :=
  polymerZ incompat w (Λ \ S) / polymerZ incompat w Λ

/-- Single-polymer log-insertion ratio `log (Z(Λ) / Z(Λ.erase γ))`. -/
noncomputable def logInsertRatio (incompat : P → P → Prop) [DecidableRel incompat]
    (w : P → ℝ) (Λ : Finset P) (γ : P) : ℝ :=
  Real.log (polymerZ incompat w Λ / polymerZ incompat w (Λ.erase γ))

/-- Pinned 1-polymer expectation `ρ_Λ(γ) := w γ * Z(Λ \ N_Λ(γ)) / Z(Λ)`. -/
noncomputable def pinnedExpect (incompat : P → P → Prop) [DecidableRel incompat]
    (w : P → ℝ) (Λ : Finset P) (γ : P) : ℝ :=
  w γ * polymerZ incompat w (Λ \ incompatNbhd incompat Λ γ) / polymerZ incompat w Λ

/-- Joint 2-polymer expectation `w γ₁ * w γ₂ * Z(Λ \ (N_Λ(γ₁) ∪ N_Λ(γ₂))) / Z(Λ)`. -/
noncomputable def jointExpect (incompat : P → P → Prop) [DecidableRel incompat]
    (w : P → ℝ) (Λ : Finset P) (γ₁ γ₂ : P) : ℝ :=
  w γ₁ * w γ₂ *
    polymerZ incompat w (Λ \ (incompatNbhd incompat Λ γ₁ ∪ incompatNbhd incompat Λ γ₂)) /
    polymerZ incompat w Λ

/-- Exact connected two-point correlation function `⟨1_{γ₁} ; 1_{γ₂}⟩_Λ`. -/
noncomputable def connectedTwoPoint (incompat : P → P → Prop) [DecidableRel incompat]
    (w : P → ℝ) (Λ : Finset P) (γ₁ γ₂ : P) : ℝ :=
  jointExpect incompat w Λ γ₁ γ₂ - pinnedExpect incompat w Λ γ₁ * pinnedExpect incompat w Λ γ₂

/-- Exact algebraic factorization of the connected two-point correlation function:
    `connectedTwoPoint = pinnedExpect Λ γ₂ * (pinnedExpect (Λ \ N_Λ(γ₂)) γ₁ - pinnedExpect Λ γ₁)`. -/
theorem connectedTwoPoint_eq_mul_sub {incompat : P → P → Prop} [DecidableRel incompat]
    {w : P → ℝ} {Λ : Finset P} {γ₁ γ₂ : P}
    (hZ : polymerZ incompat w Λ ≠ 0)
    (hZ2 : polymerZ incompat w (Λ \ incompatNbhd incompat Λ γ₂) ≠ 0) :
    connectedTwoPoint incompat w Λ γ₁ γ₂ =
      pinnedExpect incompat w Λ γ₂ *
        (pinnedExpect incompat w (Λ \ incompatNbhd incompat Λ γ₂) γ₁ -
          pinnedExpect incompat w Λ γ₁) := by
  have hsdiff :
      (Λ \ incompatNbhd incompat Λ γ₂) \
          incompatNbhd incompat (Λ \ incompatNbhd incompat Λ γ₂) γ₁ =
        Λ \ (incompatNbhd incompat Λ γ₁ ∪ incompatNbhd incompat Λ γ₂) := by
    ext x
    simp only [incompatNbhd, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_union]
    tauto
  unfold connectedTwoPoint jointExpect pinnedExpect
  rw [hsdiff]
  field_simp [hZ, hZ2]

/-- Single-polymer log-insertion ratio bound from `kp_inductive_ratio_bound`:
    `|log (Z(Λ) / Z(Λ.erase γ))| ≤ kpWeight w a γ`. -/
lemma abs_logInsertRatio_le {incompat : P → P → Prop} [DecidableRel incompat]
    (h_refl : ∀ γ, incompat γ γ)
    (h_symm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {w a : P → ℝ} {Λ : Finset P} (hkp : KPCondition incompat w a Λ)
    {γ : P} (hγ : γ ∈ Λ) :
    |logInsertRatio incompat w Λ γ| ≤ kpWeight w a γ := by
  have hres := kp_inductive_ratio_bound h_refl h_symm Λ hkp
  have hZ_pos : 0 < polymerZ incompat w Λ := hres.1
  have hZ'_pos : 0 < polymerZ incompat w (Λ.erase γ) :=
    kp_partition_pos h_refl h_symm (hkp.subset (Finset.erase_subset γ Λ))
  have hγ_res := hres.2 γ hγ
  unfold logInsertRatio
  rw [abs_le]
  constructor
  · have h := Real.log_le_log (Real.exp_pos _) hγ_res.1
    rwa [Real.log_exp] at h
  · have h := Real.log_le_log (div_pos hZ_pos hZ'_pos) hγ_res.2.1
    rwa [Real.log_exp] at h

/-- Telescoping bound for `|log (Z(Λ \ V) / Z(Λ))| ≤ ∑ x ∈ V, kpWeight w a x`. -/
lemma abs_log_delRatio_le_sum {incompat : P → P → Prop} [DecidableRel incompat]
    (h_refl : ∀ γ, incompat γ γ)
    (h_symm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {w a : P → ℝ} {Λ V : Finset P} (hkp : KPCondition incompat w a Λ) (hV : V ⊆ Λ) :
    |Real.log (delRatio incompat w Λ V)| ≤ ∑ x ∈ V, kpWeight w a x := by
  induction V using Finset.induction_on with
  | empty =>
    have hZ_pos : 0 < polymerZ incompat w Λ := kp_partition_pos h_refl h_symm hkp
    simp [delRatio, div_self hZ_pos.ne']
  | @insert x V hx ih =>
    have hVsub : V ⊆ Λ := Finset.Subset.trans (Finset.subset_insert x V) hV
    have hxΛ : x ∈ Λ := hV (Finset.mem_insert_self x V)
    have hxΛV : x ∈ Λ \ V := Finset.mem_sdiff.mpr ⟨hxΛ, hx⟩
    have hsdiff_eq : Λ \ insert x V = (Λ \ V).erase x := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
    have hZ_Λ : 0 < polymerZ incompat w Λ := kp_partition_pos h_refl h_symm hkp
    have hZ_ΛV : 0 < polymerZ incompat w (Λ \ V) :=
      kp_partition_pos h_refl h_symm (hkp.subset Finset.sdiff_subset)
    have hZ_er : 0 < polymerZ incompat w ((Λ \ V).erase x) :=
      kp_partition_pos h_refl h_symm
        (hkp.subset (Finset.Subset.trans (Finset.erase_subset x _) Finset.sdiff_subset))
    have hmul : delRatio incompat w Λ (insert x V) =
        (polymerZ incompat w ((Λ \ V).erase x) / polymerZ incompat w (Λ \ V)) *
          delRatio incompat w Λ V := by
      unfold delRatio
      rw [hsdiff_eq]
      field_simp [hZ_Λ.ne', hZ_ΛV.ne']
    have hlog_eq : Real.log (delRatio incompat w Λ (insert x V)) =
        -logInsertRatio incompat w (Λ \ V) x + Real.log (delRatio incompat w Λ V) := by
      have hdel_pos : 0 < delRatio incompat w Λ V := div_pos hZ_ΛV hZ_Λ
      rw [hmul, Real.log_mul (div_pos hZ_er hZ_ΛV).ne' hdel_pos.ne']
      unfold logInsertRatio
      rw [Real.log_div hZ_er.ne' hZ_ΛV.ne', Real.log_div hZ_ΛV.ne' hZ_er.ne']
      ring
    have hstep := abs_logInsertRatio_le h_refl h_symm (hkp.subset Finset.sdiff_subset) hxΛV
    have hih := ih hVsub
    rw [hlog_eq, Finset.sum_insert hx]
    calc
      |-logInsertRatio incompat w (Λ \ V) x + Real.log (delRatio incompat w Λ V)|
          ≤ |-logInsertRatio incompat w (Λ \ V) x| + |Real.log (delRatio incompat w Λ V)| :=
            abs_add_le _ _
      _ = |logInsertRatio incompat w (Λ \ V) x| + |Real.log (delRatio incompat w Λ V)| := by
            rw [abs_neg]
      _ ≤ kpWeight w a x + ∑ y ∈ V, kpWeight w a y := add_le_add hstep hih

/-- Telescoping difference of `log (delRatio)` across `Λ₁ ⊆ Λ₂` for a common subset `U ⊆ Λ₁`. -/
lemma abs_log_delRatio_sub_le_sum {incompat : P → P → Prop} [DecidableRel incompat]
    (h_refl : ∀ γ, incompat γ γ)
    (h_symm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {w a : P → ℝ} {Λ₁ Λ₂ U : Finset P} {g : P → ℝ}
    (hsub : Λ₁ ⊆ Λ₂) (hkp : KPCondition incompat w a Λ₂) (hU : U ⊆ Λ₁)
    (hstep : ∀ V ⊆ U, ∀ x ∈ U \ V,
      |logInsertRatio incompat w (Λ₂ \ V) x - logInsertRatio incompat w (Λ₁ \ V) x| ≤ g x) :
    |Real.log (delRatio incompat w Λ₂ U) - Real.log (delRatio incompat w Λ₁ U)| ≤
      ∑ x ∈ U, g x := by
  induction U using Finset.induction_on with
  | empty =>
    have hZ₁ : 0 < polymerZ incompat w Λ₁ := kp_partition_pos h_refl h_symm (hkp.subset hsub)
    have hZ₂ : 0 < polymerZ incompat w Λ₂ := kp_partition_pos h_refl h_symm hkp
    simp [delRatio, div_self hZ₁.ne', div_self hZ₂.ne']
  | @insert x U hx ih =>
    have hUsub : U ⊆ Λ₁ := Finset.Subset.trans (Finset.subset_insert x U) hU
    have hxΛ₁ : x ∈ Λ₁ := hU (Finset.mem_insert_self x U)
    have hxΛ₂ : x ∈ Λ₂ := hsub hxΛ₁
    have hZ₁ : 0 < polymerZ incompat w Λ₁ := kp_partition_pos h_refl h_symm (hkp.subset hsub)
    have hZ₂ : 0 < polymerZ incompat w Λ₂ := kp_partition_pos h_refl h_symm hkp
    have hZ₁U : 0 < polymerZ incompat w (Λ₁ \ U) :=
      kp_partition_pos h_refl h_symm (hkp.subset (Finset.Subset.trans Finset.sdiff_subset hsub))
    have hZ₂U : 0 < polymerZ incompat w (Λ₂ \ U) :=
      kp_partition_pos h_refl h_symm (hkp.subset Finset.sdiff_subset)
    have hZ₁er : 0 < polymerZ incompat w ((Λ₁ \ U).erase x) :=
      kp_partition_pos h_refl h_symm
        (hkp.subset (Finset.Subset.trans (Finset.erase_subset x _)
          (Finset.Subset.trans Finset.sdiff_subset hsub)))
    have hZ₂er : 0 < polymerZ incompat w ((Λ₂ \ U).erase x) :=
      kp_partition_pos h_refl h_symm
        (hkp.subset (Finset.Subset.trans (Finset.erase_subset x _) Finset.sdiff_subset))
    have hsdiff₁ : Λ₁ \ insert x U = (Λ₁ \ U).erase x := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
    have hsdiff₂ : Λ₂ \ insert x U = (Λ₂ \ U).erase x := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
    have hlog₁ : Real.log (delRatio incompat w Λ₁ (insert x U)) =
        -logInsertRatio incompat w (Λ₁ \ U) x + Real.log (delRatio incompat w Λ₁ U) := by
      have hdel₁_pos : 0 < delRatio incompat w Λ₁ U := div_pos hZ₁U hZ₁
      have hmul : delRatio incompat w Λ₁ (insert x U) =
          (polymerZ incompat w ((Λ₁ \ U).erase x) / polymerZ incompat w (Λ₁ \ U)) *
            delRatio incompat w Λ₁ U := by
        unfold delRatio; rw [hsdiff₁]; field_simp [hZ₁.ne', hZ₁U.ne']
      rw [hmul, Real.log_mul (div_pos hZ₁er hZ₁U).ne' hdel₁_pos.ne']
      unfold logInsertRatio
      rw [Real.log_div hZ₁er.ne' hZ₁U.ne', Real.log_div hZ₁U.ne' hZ₁er.ne']
      ring
    have hlog₂ : Real.log (delRatio incompat w Λ₂ (insert x U)) =
        -logInsertRatio incompat w (Λ₂ \ U) x + Real.log (delRatio incompat w Λ₂ U) := by
      have hdel₂_pos : 0 < delRatio incompat w Λ₂ U := div_pos hZ₂U hZ₂
      have hmul : delRatio incompat w Λ₂ (insert x U) =
          (polymerZ incompat w ((Λ₂ \ U).erase x) / polymerZ incompat w (Λ₂ \ U)) *
            delRatio incompat w Λ₂ U := by
        unfold delRatio; rw [hsdiff₂]; field_simp [hZ₂.ne', hZ₂U.ne']
      rw [hmul, Real.log_mul (div_pos hZ₂er hZ₂U).ne' hdel₂_pos.ne']
      unfold logInsertRatio
      rw [Real.log_div hZ₂er.ne' hZ₂U.ne', Real.log_div hZ₂U.ne' hZ₂er.ne']
      ring
    have hx_step :
        |logInsertRatio incompat w (Λ₂ \ U) x - logInsertRatio incompat w (Λ₁ \ U) x| ≤ g x :=
      hstep U (Finset.subset_insert x U) x
        (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self x U, hx⟩)
    have hih : |Real.log (delRatio incompat w Λ₂ U) - Real.log (delRatio incompat w Λ₁ U)| ≤
        ∑ y ∈ U, g y :=
      ih hUsub (fun V hV y hy =>
        hstep V (Finset.Subset.trans hV (Finset.subset_insert x U)) y
          (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hy).1,
            (Finset.mem_sdiff.mp hy).2⟩))
    rw [hlog₁, hlog₂, Finset.sum_insert hx]
    have hsplit :
        (-logInsertRatio incompat w (Λ₂ \ U) x + Real.log (delRatio incompat w Λ₂ U)) -
          (-logInsertRatio incompat w (Λ₁ \ U) x + Real.log (delRatio incompat w Λ₁ U)) =
        -(logInsertRatio incompat w (Λ₂ \ U) x - logInsertRatio incompat w (Λ₁ \ U) x) +
          (Real.log (delRatio incompat w Λ₂ U) - Real.log (delRatio incompat w Λ₁ U)) := by ring
    rw [hsplit]
    calc
      |-(logInsertRatio incompat w (Λ₂ \ U) x - logInsertRatio incompat w (Λ₁ \ U) x) +
          (Real.log (delRatio incompat w Λ₂ U) - Real.log (delRatio incompat w Λ₁ U))|
          ≤ |-(logInsertRatio incompat w (Λ₂ \ U) x - logInsertRatio incompat w (Λ₁ \ U) x)| +
            |Real.log (delRatio incompat w Λ₂ U) - Real.log (delRatio incompat w Λ₁ U)| :=
            abs_add_le _ _
      _ = |logInsertRatio incompat w (Λ₂ \ U) x - logInsertRatio incompat w (Λ₁ \ U) x| +
            |Real.log (delRatio incompat w Λ₂ U) - Real.log (delRatio incompat w Λ₁ U)| := by
            rw [abs_neg]
      _ ≤ g x + ∑ y ∈ U, g y := add_le_add hx_step hih

/-- **Abstract Kotecký–Preiss Exponential Boundary-Insensitivity Theorem (Log-Insertion Ratios):**
    Under `WeightedKPCondition incompat w a c Λ₂`, for any `Λ₁ ⊆ Λ₂` and any potential `r : P → ℝ`
    satisfying:
      - `∀ x ∈ Λ₂ \ Λ₁, r x ≤ 0` (vanishes on the boundary `Λ₂ \ Λ₁`),
      - `∀ γ ∈ Λ₂, ∀ x ∈ Λ₂, incompat γ x → r γ - r x ≤ c x` (Lipschitz step along incompatibility),
    every `γ ∈ Λ₁` satisfies:
      `|log (Z(Λ₂) / Z(Λ₂.erase γ)) - log (Z(Λ₁) / Z(Λ₁.erase γ))| ≤ 2 * |w γ| * exp (2 * a γ) * exp (-r γ)`. -/
theorem kp_log_insert_ratio_boundary_insensitivity
    {incompat : P → P → Prop} [DecidableRel incompat]
    (h_refl : ∀ γ, incompat γ γ)
    (h_symm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {w a c r : P → ℝ} :
    ∀ (Λ₂ Λ₁ : Finset P), Λ₁ ⊆ Λ₂ →
      WeightedKPCondition incompat w a c Λ₂ →
      (∀ x ∈ Λ₂ \ Λ₁, r x ≤ 0) →
      (∀ γ ∈ Λ₂, ∀ x ∈ Λ₂, incompat γ x → r γ - r x ≤ c x) →
      ∀ γ ∈ Λ₁,
        |logInsertRatio incompat w Λ₂ γ - logInsertRatio incompat w Λ₁ γ| ≤
          2 * |w γ| * Real.exp (2 * a γ) * Real.exp (-r γ) := by
  intro Λ₂
  induction hcard : Λ₂.card using Nat.strong_induction_on generalizing Λ₂ with
  | _ n ih =>
    intro Λ₁ hsub hwkp hr_bdry hr_lip γ hγ
    have hkp₂ : KPCondition incompat w a Λ₂ := hwkp.toKPCondition
    have hkp₁ : KPCondition incompat w a Λ₁ := hkp₂.subset hsub
    have hγ₂ : γ ∈ Λ₂ := hsub hγ
    set Λ₁' := Λ₁.erase γ
    set Λ₂' := Λ₂.erase γ
    set U₁ := (incompatNbhd incompat Λ₁ γ).erase γ
    set U₂ := (incompatNbhd incompat Λ₂ γ).erase γ
    set V := U₂ \ U₁
    have hΛ'sub : Λ₁' ⊆ Λ₂' := Finset.erase_subset_erase γ hsub
    have hU₁sub : U₁ ⊆ Λ₁' := by
      intro x hx
      simp only [U₁, Λ₁', incompatNbhd, Finset.mem_erase, Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.1⟩
    have hU₂sub : U₂ ⊆ Λ₂' := by
      intro x hx
      simp only [U₂, Λ₂', incompatNbhd, Finset.mem_erase, Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.1⟩
    have hU₁U₂ : U₁ ⊆ U₂ := by
      intro x hx
      simp only [U₁, U₂, incompatNbhd, Finset.mem_erase, Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hsub hx.2.1, hx.2.2⟩
    have hVsub_diff : V ⊆ Λ₂ \ Λ₁ := by
      intro x hx
      simp only [V, U₁, U₂, incompatNbhd, Finset.mem_sdiff, Finset.mem_erase,
        Finset.mem_filter] at hx ⊢
      exact ⟨hx.1.2.1, fun hx₁ => hx.2 ⟨hx.1.1, hx₁, hx.1.2.2⟩⟩
    have hVsub_Λ₂'U₁ : V ⊆ Λ₂' \ U₁ := by
      intro x hx
      have hx' := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨hU₂sub hx'.1, hx'.2⟩
    have hU₂_eq_union : U₂ = U₁ ∪ V := (Finset.union_sdiff_of_subset hU₁U₂).symm
    have hdisj_U₁V : Disjoint U₁ V := Finset.disjoint_sdiff
    -- Express `logInsertRatio` via `log (1 + w γ * delRatio)`
    have hsdiff₁ : Λ₁ \ incompatNbhd incompat Λ₁ γ = Λ₁' \ U₁ := by
      ext x
      simp only [Λ₁', U₁, incompatNbhd, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter]
      constructor
      · intro ⟨hxΛ, hnot⟩
        have hne : x ≠ γ := fun heq => hnot ⟨hxΛ, heq ▸ h_refl γ⟩
        exact ⟨⟨hne, hxΛ⟩, fun h => hnot h.2⟩
      · intro ⟨⟨hne, hxΛ⟩, hnot⟩
        exact ⟨hxΛ, fun h => hnot ⟨hne, h⟩⟩
    have hsdiff₂ : Λ₂ \ incompatNbhd incompat Λ₂ γ = Λ₂' \ U₂ := by
      ext x
      simp only [Λ₂', U₂, incompatNbhd, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter]
      constructor
      · intro ⟨hxΛ, hnot⟩
        have hne : x ≠ γ := fun heq => hnot ⟨hxΛ, heq ▸ h_refl γ⟩
        exact ⟨⟨hne, hxΛ⟩, fun h => hnot h.2⟩
      · intro ⟨⟨hne, hxΛ⟩, hnot⟩
        exact ⟨hxΛ, fun h => hnot ⟨hne, h⟩⟩
    have hZ₁'_pos : 0 < polymerZ incompat w Λ₁' :=
      kp_partition_pos h_refl h_symm (hkp₁.subset (Finset.erase_subset γ Λ₁))
    have hZ₂'_pos : 0 < polymerZ incompat w Λ₂' :=
      kp_partition_pos h_refl h_symm (hkp₂.subset (Finset.erase_subset γ Λ₂))
    have hP₁_pos : 0 < delRatio incompat w Λ₁' U₁ :=
      div_pos (kp_partition_pos h_refl h_symm
        (hkp₁.subset (Finset.Subset.trans Finset.sdiff_subset (Finset.erase_subset γ Λ₁)))) hZ₁'_pos
    have hP₂_pos : 0 < delRatio incompat w Λ₂' U₂ :=
      div_pos (kp_partition_pos h_refl h_symm
        (hkp₂.subset (Finset.Subset.trans Finset.sdiff_subset (Finset.erase_subset γ Λ₂)))) hZ₂'_pos
    have hrec₁ : polymerZ incompat w Λ₁ / polymerZ incompat w Λ₁' =
        1 + w γ * delRatio incompat w Λ₁' U₁ := by
      have h := polymerZ_recursion h_refl h_symm w hγ
      rw [hsdiff₁] at h
      unfold delRatio
      rw [h, add_div, div_self hZ₁'_pos.ne', mul_div_assoc]
    have hrec₂ : polymerZ incompat w Λ₂ / polymerZ incompat w Λ₂' =
        1 + w γ * delRatio incompat w Λ₂' U₂ := by
      have h := polymerZ_recursion h_refl h_symm w hγ₂
      rw [hsdiff₂] at h
      unfold delRatio
      rw [h, add_div, div_self hZ₂'_pos.ne', mul_div_assoc]
    -- Upper bound `P₁, P₂ ≤ exp (a γ - kpWeight w a γ)`
    have hP_le : ∀ (Λ : Finset P) (hkpΛ : KPCondition incompat w a Λ) (hγΛ : γ ∈ Λ),
        delRatio incompat w (Λ.erase γ) ((incompatNbhd incompat Λ γ).erase γ) ≤
          Real.exp (a γ - kpWeight w a γ) := by
      intro Λ hkpΛ hγΛ
      set U := (incompatNbhd incompat Λ γ).erase γ
      have hUsub : U ⊆ Λ.erase γ := by
        intro x hx
        simp only [U, incompatNbhd, Finset.mem_erase, Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.1⟩
      have htele := kp_subset_deletion_ratio_bound h_refl h_symm
        (hkpΛ.subset (Finset.erase_subset γ Λ)) hUsub
      have hγ_nbhd : γ ∈ incompatNbhd incompat Λ γ := Finset.mem_filter.mpr ⟨hγΛ, h_refl γ⟩
      have hsum_split : kpWeight w a γ + ∑ x ∈ U, kpWeight w a x =
          ∑ x ∈ incompatNbhd incompat Λ γ, kpWeight w a x :=
        Finset.add_sum_erase (incompatNbhd incompat Λ γ) (kpWeight w a) hγ_nbhd
      have hU_le : ∑ x ∈ U, kpWeight w a x ≤ a γ - kpWeight w a γ := by
        have := hkpΛ γ hγΛ; linarith
      exact le_trans htele (Real.exp_le_exp.mpr hU_le)
    have hP₁_le : delRatio incompat w Λ₁' U₁ ≤ Real.exp (a γ - kpWeight w a γ) :=
      hP_le Λ₁ hkp₁ hγ
    have hP₂_le : delRatio incompat w Λ₂' U₂ ≤ Real.exp (a γ - kpWeight w a γ) :=
      hP_le Λ₂ hkp₂ hγ₂
    have hwM : |w γ| * Real.exp (a γ - kpWeight w a γ) ≤
        kpWeight w a γ * Real.exp (-kpWeight w a γ) := by
      unfold kpWeight
      rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
    -- Apply MVT lemma
    have hmvt :
        |logInsertRatio incompat w Λ₂ γ - logInsertRatio incompat w Λ₁ γ| ≤
          kpWeight w a γ *
            |Real.log (delRatio incompat w Λ₂' U₂) - Real.log (delRatio incompat w Λ₁' U₁)| := by
      unfold logInsertRatio
      rw [hrec₁, hrec₂]
      exact abs_log_one_add_mul_sub_le hP₁_pos hP₂_pos hP₁_le hP₂_le
        (kpWeight_nonneg w a γ) hwM
    -- Split `log (delRatio Λ₂' U₂) - log (delRatio Λ₁' U₁)` along `U₂ = U₁ ∪ V`
    have hZ₂'_U₁_pos : 0 < polymerZ incompat w (Λ₂' \ U₁) :=
      kp_partition_pos h_refl h_symm
        (hkp₂.subset (Finset.Subset.trans Finset.sdiff_subset (Finset.erase_subset γ Λ₂)))
    have hZ₂'_U₂_pos : 0 < polymerZ incompat w (Λ₂' \ U₂) :=
      kp_partition_pos h_refl h_symm
        (hkp₂.subset (Finset.Subset.trans Finset.sdiff_subset (Finset.erase_subset γ Λ₂)))
    have hsdiff_split : (Λ₂' \ U₁) \ V = Λ₂' \ U₂ := by
      rw [hU₂_eq_union, Finset.sdiff_union_distrib]
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hdel_split : delRatio incompat w Λ₂' U₂ =
        delRatio incompat w (Λ₂' \ U₁) V * delRatio incompat w Λ₂' U₁ := by
      unfold delRatio
      rw [hsdiff_split]
      field_simp [hZ₂'_pos.ne', hZ₂'_U₁_pos.ne']
    have hlog_split :
        Real.log (delRatio incompat w Λ₂' U₂) - Real.log (delRatio incompat w Λ₁' U₁) =
          Real.log (delRatio incompat w (Λ₂' \ U₁) V) +
            (Real.log (delRatio incompat w Λ₂' U₁) - Real.log (delRatio incompat w Λ₁' U₁)) := by
      rw [hdel_split, Real.log_mul
        (by unfold delRatio; rw [hsdiff_split]; exact (div_pos hZ₂'_U₂_pos hZ₂'_U₁_pos).ne')
        (by unfold delRatio; exact (div_pos hZ₂'_U₁_pos hZ₂'_pos).ne')]
      ring
    -- Bound the `V` term (boundary polymers in `Λ₂ \ Λ₁`)
    have hV_bound :
        |Real.log (delRatio incompat w (Λ₂' \ U₁) V)| ≤
          ∑ x ∈ V, 2 * |w x| * Real.exp (2 * a x) * Real.exp (-r x) := by
      have h1 := abs_log_delRatio_le_sum h_refl h_symm
        (hkp₂.subset (Finset.Subset.trans Finset.sdiff_subset (Finset.erase_subset γ Λ₂)))
        hVsub_Λ₂'U₁
      refine le_trans h1 (Finset.sum_le_sum fun x hx => ?_)
      have hx_diff : x ∈ Λ₂ \ Λ₁ := hVsub_diff hx
      have hx_Λ₂ : x ∈ Λ₂ := (Finset.mem_sdiff.mp hx_diff).1
      have hax : 0 ≤ a x := hwkp.1 x hx_Λ₂
      have hrx : r x ≤ 0 := hr_bdry x hx_diff
      unfold kpWeight
      have hexp1 : Real.exp (a x) ≤ Real.exp (2 * a x) := Real.exp_le_exp.mpr (by linarith)
      have hexp2 : (1 : ℝ) ≤ Real.exp (-r x) := Real.one_le_exp (by linarith)
      have hstep1 : |w x| * Real.exp (a x) ≤ |w x| * Real.exp (2 * a x) :=
        mul_le_mul_of_nonneg_left hexp1 (abs_nonneg _)
      have hstep2 : |w x| * Real.exp (2 * a x) ≤ 2 * |w x| * Real.exp (2 * a x) := by
        have : 0 ≤ |w x| * Real.exp (2 * a x) := by positivity
        linarith
      have hstep3 : 2 * |w x| * Real.exp (2 * a x) * 1 ≤
          2 * |w x| * Real.exp (2 * a x) * Real.exp (-r x) :=
        mul_le_mul_of_nonneg_left hexp2 (by positivity)
      linarith
    -- Bound the `U₁` term via strong induction hypothesis on `Λ₂'.card < Λ₂.card`
    have hU₁_bound :
        |Real.log (delRatio incompat w Λ₂' U₁) - Real.log (delRatio incompat w Λ₁' U₁)| ≤
          ∑ x ∈ U₁, 2 * |w x| * Real.exp (2 * a x) * Real.exp (-r x) := by
      refine abs_log_delRatio_sub_le_sum h_refl h_symm hΛ'sub
        (hkp₂.subset (Finset.erase_subset γ Λ₂)) hU₁sub ?_
      intro W hW x hx
      have hM_sub : Λ₁' \ W ⊆ Λ₂' \ W := Finset.sdiff_subset_sdiff hΛ'sub (Finset.Subset.refl W)
      have hM₂_sub : Λ₂' \ W ⊆ Λ₂ :=
        Finset.Subset.trans Finset.sdiff_subset (Finset.erase_subset γ Λ₂)
      have hM_card : (Λ₂' \ W).card < n := by
        rw [← hcard]
        exact lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset)
          (Finset.card_erase_lt_of_mem hγ₂)
      have hM_diff : (Λ₂' \ W) \ (Λ₁' \ W) ⊆ Λ₂ \ Λ₁ := by
        intro y hy
        simp only [Λ₁', Λ₂', Finset.mem_sdiff, Finset.mem_erase] at hy ⊢
        exact ⟨hy.1.1.2, fun hy₁ => hy.2 ⟨⟨hy.1.1.1, hy₁⟩, hy.1.2⟩⟩
      have hx_mem : x ∈ Λ₁' \ W :=
        Finset.mem_sdiff.mpr ⟨hU₁sub (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
      exact ih (Λ₂' \ W).card hM_card (Λ₂' \ W) rfl (Λ₁' \ W) hM_sub
        (hwkp.subset hM₂_sub)
        (fun y hy => hr_bdry y (hM_diff hy))
        (fun y hy z hz hinc => hr_lip y (hM₂_sub hy) z (hM₂_sub hz) hinc)
        x hx_mem
    -- Combine the `U₁` and `V` sums into a single sum over `U₂`
    have hdiff_bound :
        |Real.log (delRatio incompat w Λ₂' U₂) - Real.log (delRatio incompat w Λ₁' U₁)| ≤
          ∑ x ∈ U₂, 2 * |w x| * Real.exp (2 * a x) * Real.exp (-r x) := by
      rw [hlog_split, hU₂_eq_union, Finset.sum_union hdisj_U₁V]
      have htri := abs_add_le (Real.log (delRatio incompat w (Λ₂' \ U₁) V))
        (Real.log (delRatio incompat w Λ₂' U₁) - Real.log (delRatio incompat w Λ₁' U₁))
      linarith
    -- Close the induction using `hr_lip`, `hwkp`, and `a γ ≤ exp (a γ)`
    have hsum_U₂ :
        ∑ x ∈ U₂, 2 * |w x| * Real.exp (2 * a x) * Real.exp (-r x) ≤
          2 * Real.exp (-r γ) * a γ := by
      have hfactor :
          (∑ x ∈ U₂, 2 * |w x| * Real.exp (2 * a x) * Real.exp (-r x)) =
            2 * Real.exp (-r γ) *
              ∑ x ∈ U₂, |w x| * Real.exp (2 * a x) * Real.exp (r γ - r x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hexp : Real.exp (-r γ) * Real.exp (r γ - r x) = Real.exp (-r x) := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          2 * |w x| * Real.exp (2 * a x) * Real.exp (-r x)
              = 2 * |w x| * Real.exp (2 * a x) * (Real.exp (-r γ) * Real.exp (r γ - r x)) := by
                  rw [hexp]
          _ = 2 * Real.exp (-r γ) * (|w x| * Real.exp (2 * a x) * Real.exp (r γ - r x)) := by
                  ring
      rw [hfactor]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc
        ∑ x ∈ U₂, |w x| * Real.exp (2 * a x) * Real.exp (r γ - r x)
            ≤ ∑ x ∈ U₂, |w x| * Real.exp (2 * a x + c x) := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hx_nbhd : x ∈ incompatNbhd incompat Λ₂ γ := Finset.mem_of_mem_erase hx
              have hx_Λ₂ : x ∈ Λ₂ := (Finset.mem_filter.mp hx_nbhd).1
              have hinc : incompat γ x := (Finset.mem_filter.mp hx_nbhd).2
              rw [Real.exp_add, ← mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (hr_lip γ hγ₂ x hx_Λ₂ hinc)) (by positivity)
        _ ≤ ∑ x ∈ incompatNbhd incompat Λ₂ γ, |w x| * Real.exp (2 * a x + c x) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                (fun _ _ _ => by positivity)
        _ ≤ a γ := hwkp.2.2 γ hγ₂
    have ha_le_exp : a γ ≤ Real.exp (a γ) := by
      linarith [Real.add_one_le_exp (a γ)]
    calc
      |logInsertRatio incompat w Λ₂ γ - logInsertRatio incompat w Λ₁ γ|
          ≤ kpWeight w a γ *
              |Real.log (delRatio incompat w Λ₂' U₂) - Real.log (delRatio incompat w Λ₁' U₁)| := hmvt
      _ ≤ kpWeight w a γ * (∑ x ∈ U₂, 2 * |w x| * Real.exp (2 * a x) * Real.exp (-r x)) :=
            mul_le_mul_of_nonneg_left hdiff_bound (kpWeight_nonneg w a γ)
      _ ≤ kpWeight w a γ * (2 * Real.exp (-r γ) * a γ) :=
            mul_le_mul_of_nonneg_left hsum_U₂ (kpWeight_nonneg w a γ)
      _ ≤ kpWeight w a γ * (2 * Real.exp (-r γ) * Real.exp (a γ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left ha_le_exp (by positivity)) (kpWeight_nonneg w a γ)
      _ = 2 * |w γ| * Real.exp (2 * a γ) * Real.exp (-r γ) := by
            unfold kpWeight
            have h2a : Real.exp (a γ) * Real.exp (a γ) = Real.exp (2 * a γ) := by
              rw [← Real.exp_add]; congr 1; ring
            calc
              |w γ| * Real.exp (a γ) * (2 * Real.exp (-r γ) * Real.exp (a γ))
                  = 2 * |w γ| * (Real.exp (a γ) * Real.exp (a γ)) * Real.exp (-r γ) := by ring
              _ = 2 * |w γ| * Real.exp (2 * a γ) * Real.exp (-r γ) := by rw [h2a]

/-- **Abstract Kotecký–Preiss Pinned-Ratio Exponential Boundary-Insensitivity Theorem:**
    Under the same mass-weighted KP hypotheses, for every `γ₀ ∈ Λ₁`:
      `|Z(Λ₂ \ N_{Λ₂}(γ₀)) / Z(Λ₂) - Z(Λ₁ \ N_{Λ₁}(γ₀)) / Z(Λ₁)| ≤ 2 * a γ₀ * exp (a γ₀) * exp (-r γ₀)`. -/
theorem kp_pinned_ratio_boundary_insensitivity
    {incompat : P → P → Prop} [DecidableRel incompat]
    (h_refl : ∀ γ, incompat γ γ)
    (h_symm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {w a c r : P → ℝ} {Λ₂ Λ₁ : Finset P}
    (hsub : Λ₁ ⊆ Λ₂)
    (hwkp : WeightedKPCondition incompat w a c Λ₂)
    (hr_bdry : ∀ x ∈ Λ₂ \ Λ₁, r x ≤ 0)
    (hr_lip : ∀ γ ∈ Λ₂, ∀ x ∈ Λ₂, incompat γ x → r γ - r x ≤ c x)
    {γ₀ : P} (hγ₀ : γ₀ ∈ Λ₁) :
    |delRatio incompat w Λ₂ (incompatNbhd incompat Λ₂ γ₀) -
        delRatio incompat w Λ₁ (incompatNbhd incompat Λ₁ γ₀)| ≤
      2 * a γ₀ * Real.exp (a γ₀) * Real.exp (-r γ₀) := by
  have hkp₂ : KPCondition incompat w a Λ₂ := hwkp.toKPCondition
  have hkp₁ : KPCondition incompat w a Λ₁ := hkp₂.subset hsub
  have hγ₀₂ : γ₀ ∈ Λ₂ := hsub hγ₀
  set N₁ := incompatNbhd incompat Λ₁ γ₀
  set N₂ := incompatNbhd incompat Λ₂ γ₀
  set V := N₂ \ N₁
  have hN₁sub : N₁ ⊆ Λ₁ := Finset.filter_subset _ _
  have hN₁N₂ : N₁ ⊆ N₂ := by
    intro x hx
    simp only [N₁, N₂, incompatNbhd, Finset.mem_filter] at hx ⊢
    exact ⟨hsub hx.1, hx.2⟩
  have hN₂_union : N₂ = N₁ ∪ V := (Finset.union_sdiff_of_subset hN₁N₂).symm
  have hdisj : Disjoint N₁ V := Finset.disjoint_sdiff
  have hVsub_diff : V ⊆ Λ₂ \ Λ₁ := by
    intro x hx
    simp only [V, N₁, N₂, incompatNbhd, Finset.mem_sdiff, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1.1, fun hx₁ => hx.2 ⟨hx₁, hx.1.2⟩⟩
  have hVsub_Λ₂N₁ : V ⊆ Λ₂ \ N₁ := by
    intro x hx
    have hx' := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hx'.1).1, hx'.2⟩
  have hZ₁_pos : 0 < polymerZ incompat w Λ₁ := kp_partition_pos h_refl h_symm hkp₁
  have hZ₂_pos : 0 < polymerZ incompat w Λ₂ := kp_partition_pos h_refl h_symm hkp₂
  have hZ₁N₁_pos : 0 < polymerZ incompat w (Λ₁ \ N₁) :=
    kp_partition_pos h_refl h_symm (hkp₁.subset Finset.sdiff_subset)
  have hZ₂N₁_pos : 0 < polymerZ incompat w (Λ₂ \ N₁) :=
    kp_partition_pos h_refl h_symm (hkp₂.subset Finset.sdiff_subset)
  have hZ₂N₂_pos : 0 < polymerZ incompat w (Λ₂ \ N₂) :=
    kp_partition_pos h_refl h_symm (hkp₂.subset Finset.sdiff_subset)
  have hP₁_pos : 0 < delRatio incompat w Λ₁ N₁ := div_pos hZ₁N₁_pos hZ₁_pos
  have hP₂_pos : 0 < delRatio incompat w Λ₂ N₂ := div_pos hZ₂N₂_pos hZ₂_pos
  have hP₁_le : delRatio incompat w Λ₁ N₁ ≤ Real.exp (a γ₀) :=
    kp_nbhd_deletion_ratio_bound h_refl h_symm hkp₁ hγ₀
  have hP₂_le : delRatio incompat w Λ₂ N₂ ≤ Real.exp (a γ₀) :=
    kp_nbhd_deletion_ratio_bound h_refl h_symm hkp₂ hγ₀₂
  -- Split `log (delRatio Λ₂ N₂) - log (delRatio Λ₁ N₁)` along `N₂ = N₁ ∪ V`
  have hsdiff_split : (Λ₂ \ N₁) \ V = Λ₂ \ N₂ := by
    rw [hN₂_union, Finset.sdiff_union_distrib]
    ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hdel_split : delRatio incompat w Λ₂ N₂ =
      delRatio incompat w (Λ₂ \ N₁) V * delRatio incompat w Λ₂ N₁ := by
    unfold delRatio; rw [hsdiff_split]; field_simp [hZ₂_pos.ne', hZ₂N₁_pos.ne']
  have hlog_split :
      Real.log (delRatio incompat w Λ₂ N₂) - Real.log (delRatio incompat w Λ₁ N₁) =
        Real.log (delRatio incompat w (Λ₂ \ N₁) V) +
          (Real.log (delRatio incompat w Λ₂ N₁) - Real.log (delRatio incompat w Λ₁ N₁)) := by
    rw [hdel_split, Real.log_mul
      (by unfold delRatio; rw [hsdiff_split]; exact (div_pos hZ₂N₂_pos hZ₂N₁_pos).ne')
      (by unfold delRatio; exact (div_pos hZ₂N₁_pos hZ₂_pos).ne')]
    ring
  have hV_bound :
      |Real.log (delRatio incompat w (Λ₂ \ N₁) V)| ≤
        ∑ x ∈ V, 2 * |w x| * Real.exp (2 * a x) * Real.exp (-r x) := by
    have h1 := abs_log_delRatio_le_sum h_refl h_symm (hkp₂.subset Finset.sdiff_subset) hVsub_Λ₂N₁
    refine le_trans h1 (Finset.sum_le_sum fun x hx => ?_)
    have hx_diff : x ∈ Λ₂ \ Λ₁ := hVsub_diff hx
    have hx_Λ₂ : x ∈ Λ₂ := (Finset.mem_sdiff.mp hx_diff).1
    have hax : 0 ≤ a x := hwkp.1 x hx_Λ₂
    have hrx : r x ≤ 0 := hr_bdry x hx_diff
    unfold kpWeight
    have hexp1 : Real.exp (a x) ≤ Real.exp (2 * a x) := Real.exp_le_exp.mpr (by linarith)
    have hexp2 : (1 : ℝ) ≤ Real.exp (-r x) := Real.one_le_exp (by linarith)
    have hstep1 : |w x| * Real.exp (a x) ≤ |w x| * Real.exp (2 * a x) :=
      mul_le_mul_of_nonneg_left hexp1 (abs_nonneg _)
    have hstep2 : |w x| * Real.exp (2 * a x) ≤ 2 * |w x| * Real.exp (2 * a x) := by
      have : 0 ≤ |w x| * Real.exp (2 * a x) := by positivity
      linarith
    have hstep3 : 2 * |w x| * Real.exp (2 * a x) * 1 ≤
        2 * |w x| * Real.exp (2 * a x) * Real.exp (-r x) :=
      mul_le_mul_of_nonneg_left hexp2 (by positivity)
    linarith
  have hN₁_bound :
      |Real.log (delRatio incompat w Λ₂ N₁) - Real.log (delRatio incompat w Λ₁ N₁)| ≤
        ∑ x ∈ N₁, 2 * |w x| * Real.exp (2 * a x) * Real.exp (-r x) := by
    refine abs_log_delRatio_sub_le_sum h_refl h_symm hsub hkp₂ hN₁sub ?_
    intro W hW x hx
    have hM_sub : Λ₁ \ W ⊆ Λ₂ \ W := Finset.sdiff_subset_sdiff hsub (Finset.Subset.refl W)
    have hM_diff : (Λ₂ \ W) \ (Λ₁ \ W) ⊆ Λ₂ \ Λ₁ := by
      intro y hy
      simp only [Finset.mem_sdiff] at hy ⊢
      exact ⟨hy.1.1, fun hy₁ => hy.2 ⟨hy₁, hy.1.2⟩⟩
    have hx_mem : x ∈ Λ₁ \ W :=
      Finset.mem_sdiff.mpr ⟨hN₁sub (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
    exact kp_log_insert_ratio_boundary_insensitivity h_refl h_symm (Λ₂ \ W) (Λ₁ \ W) hM_sub
      (hwkp.subset Finset.sdiff_subset)
      (fun y hy => hr_bdry y (hM_diff hy))
      (fun y hy z hz hinc => hr_lip y (Finset.sdiff_subset hy) z (Finset.sdiff_subset hz) hinc)
      x hx_mem
  have hlog_bound :
      |Real.log (delRatio incompat w Λ₂ N₂) - Real.log (delRatio incompat w Λ₁ N₁)| ≤
        2 * a γ₀ * Real.exp (-r γ₀) := by
    have hcomb :
        |Real.log (delRatio incompat w Λ₂ N₂) - Real.log (delRatio incompat w Λ₁ N₁)| ≤
          ∑ x ∈ N₂, 2 * |w x| * Real.exp (2 * a x) * Real.exp (-r x) := by
      rw [hlog_split, hN₂_union, Finset.sum_union hdisj]
      have htri := abs_add_le (Real.log (delRatio incompat w (Λ₂ \ N₁) V))
        (Real.log (delRatio incompat w Λ₂ N₁) - Real.log (delRatio incompat w Λ₁ N₁))
      linarith
    refine le_trans hcomb ?_
    have hfactor :
        (∑ x ∈ N₂, 2 * |w x| * Real.exp (2 * a x) * Real.exp (-r x)) =
          2 * Real.exp (-r γ₀) *
            ∑ x ∈ N₂, |w x| * Real.exp (2 * a x) * Real.exp (r γ₀ - r x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hexp : Real.exp (-r γ₀) * Real.exp (r γ₀ - r x) = Real.exp (-r x) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        2 * |w x| * Real.exp (2 * a x) * Real.exp (-r x)
            = 2 * |w x| * Real.exp (2 * a x) * (Real.exp (-r γ₀) * Real.exp (r γ₀ - r x)) := by
                rw [hexp]
        _ = 2 * Real.exp (-r γ₀) * (|w x| * Real.exp (2 * a x) * Real.exp (r γ₀ - r x)) := by
                ring
    rw [hfactor]
    have hsum : ∑ x ∈ N₂, |w x| * Real.exp (2 * a x) * Real.exp (r γ₀ - r x) ≤ a γ₀ := by
      calc
        ∑ x ∈ N₂, |w x| * Real.exp (2 * a x) * Real.exp (r γ₀ - r x)
            ≤ ∑ x ∈ N₂, |w x| * Real.exp (2 * a x + c x) := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hx_Λ₂ : x ∈ Λ₂ := (Finset.mem_filter.mp hx).1
              have hinc : incompat γ₀ x := (Finset.mem_filter.mp hx).2
              rw [Real.exp_add, ← mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (hr_lip γ₀ hγ₀₂ x hx_Λ₂ hinc)) (by positivity)
        _ ≤ a γ₀ := hwkp.2.2 γ₀ hγ₀₂
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2 * Real.exp (-r γ₀))
    linarith
  -- Exponentiate back via `abs_exp_sub_exp_le`
  have hexp_bound := abs_exp_sub_exp_le (Real.log (delRatio incompat w Λ₂ N₂))
    (Real.log (delRatio incompat w Λ₁ N₁))
  rw [Real.exp_log hP₂_pos, Real.exp_log hP₁_pos] at hexp_bound
  have hmax : max (delRatio incompat w Λ₂ N₂) (delRatio incompat w Λ₁ N₁) ≤ Real.exp (a γ₀) :=
    max_le hP₂_le hP₁_le
  calc
    |delRatio incompat w Λ₂ N₂ - delRatio incompat w Λ₁ N₁|
        ≤ max (delRatio incompat w Λ₂ N₂) (delRatio incompat w Λ₁ N₁) *
            |Real.log (delRatio incompat w Λ₂ N₂) - Real.log (delRatio incompat w Λ₁ N₁)| :=
          hexp_bound
    _ ≤ Real.exp (a γ₀) * (2 * a γ₀ * Real.exp (-r γ₀)) :=
          mul_le_mul hmax hlog_bound (abs_nonneg _) (Real.exp_pos _).le
    _ = 2 * a γ₀ * Real.exp (a γ₀) * Real.exp (-r γ₀) := by ring

/-- **Pinned 1-Polymer Expectation Exponential Boundary-Insensitivity:**
    `|pinnedExpect Λ₂ γ₀ - pinnedExpect Λ₁ γ₀| ≤ 2 * |w γ₀| * a γ₀ * exp (a γ₀) * exp (-r γ₀)`. -/
theorem kp_pinned_expect_boundary_insensitivity
    {incompat : P → P → Prop} [DecidableRel incompat]
    (h_refl : ∀ γ, incompat γ γ)
    (h_symm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {w a c r : P → ℝ} {Λ₂ Λ₁ : Finset P}
    (hsub : Λ₁ ⊆ Λ₂)
    (hwkp : WeightedKPCondition incompat w a c Λ₂)
    (hr_bdry : ∀ x ∈ Λ₂ \ Λ₁, r x ≤ 0)
    (hr_lip : ∀ γ ∈ Λ₂, ∀ x ∈ Λ₂, incompat γ x → r γ - r x ≤ c x)
    {γ₀ : P} (hγ₀ : γ₀ ∈ Λ₁) :
    |pinnedExpect incompat w Λ₂ γ₀ - pinnedExpect incompat w Λ₁ γ₀| ≤
      2 * |w γ₀| * a γ₀ * Real.exp (a γ₀) * Real.exp (-r γ₀) := by
  have hEq : pinnedExpect incompat w Λ₂ γ₀ - pinnedExpect incompat w Λ₁ γ₀ =
      w γ₀ * (delRatio incompat w Λ₂ (incompatNbhd incompat Λ₂ γ₀) -
        delRatio incompat w Λ₁ (incompatNbhd incompat Λ₁ γ₀)) := by
    unfold pinnedExpect delRatio; ring
  rw [hEq, abs_mul]
  have h := kp_pinned_ratio_boundary_insensitivity h_refl h_symm hsub hwkp hr_bdry hr_lip hγ₀
  have hmul := mul_le_mul_of_nonneg_left h (abs_nonneg (w γ₀))
  linarith

/-- **Abstract Connected Two-Point Correlation Exponential Decay:**
    For any `γ₁, γ₂ ∈ Λ` with `¬ incompat γ₁ γ₂` and any potential `r : P → ℝ` with
    `r x ≤ 0` on `N_Λ(γ₂)` and `r γ - r x ≤ c x` along incompatibility:
      `|connectedTwoPoint incompat w Λ γ₁ γ₂| ≤ 2 * |w γ₁| * |w γ₂| * a γ₁ * exp (a γ₁ + a γ₂) * exp (-r γ₁)`. -/
theorem kp_connected_two_point_exp_decay
    {incompat : P → P → Prop} [DecidableRel incompat]
    (h_refl : ∀ γ, incompat γ γ)
    (h_symm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {w a c r : P → ℝ} {Λ : Finset P}
    (hwkp : WeightedKPCondition incompat w a c Λ)
    {γ₁ γ₂ : P} (hγ₁ : γ₁ ∈ Λ) (hγ₂ : γ₂ ∈ Λ) (hcompat : ¬ incompat γ₁ γ₂)
    (hr_bdry : ∀ x ∈ incompatNbhd incompat Λ γ₂, r x ≤ 0)
    (hr_lip : ∀ γ ∈ Λ, ∀ x ∈ Λ, incompat γ x → r γ - r x ≤ c x) :
    |connectedTwoPoint incompat w Λ γ₁ γ₂| ≤
      2 * |w γ₁| * |w γ₂| * a γ₁ * Real.exp (a γ₁ + a γ₂) * Real.exp (-r γ₁) := by
  have hkp := hwkp.toKPCondition
  set Λ₁ := Λ \ incompatNbhd incompat Λ γ₂
  have hsub : Λ₁ ⊆ Λ := Finset.sdiff_subset
  have hZ_pos : 0 < polymerZ incompat w Λ := kp_partition_pos h_refl h_symm hkp
  have hZ₁_pos : 0 < polymerZ incompat w Λ₁ := kp_partition_pos h_refl h_symm (hkp.subset hsub)
  have hγ₁_Λ₁ : γ₁ ∈ Λ₁ := by
    refine Finset.mem_sdiff.mpr ⟨hγ₁, ?_⟩
    simp only [incompatNbhd, Finset.mem_filter, not_and]
    intro _ hinc
    exact hcompat (h_symm γ₂ γ₁ hinc)
  have hdiff_sub : Λ \ Λ₁ ⊆ incompatNbhd incompat Λ γ₂ := by
    intro x hx
    simp only [Λ₁, Finset.mem_sdiff, not_and, not_not] at hx
    exact hx.2 hx.1
  rw [connectedTwoPoint_eq_mul_sub hZ_pos.ne' hZ₁_pos.ne', abs_mul, abs_sub_comm]
  have h1 : |pinnedExpect incompat w Λ γ₂| ≤ |w γ₂| * Real.exp (a γ₂) :=
    kp_pinned_polymer_bound h_refl h_symm hkp hγ₂
  have h2 := kp_pinned_expect_boundary_insensitivity h_refl h_symm hsub hwkp
    (fun x hx => hr_bdry x (hdiff_sub hx)) hr_lip hγ₁_Λ₁
  have hmul := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have hexp : Real.exp (a γ₂) * Real.exp (a γ₁) = Real.exp (a γ₁ + a γ₂) := by
    rw [← Real.exp_add, add_comm]
  calc
    |pinnedExpect incompat w Λ γ₂| * |pinnedExpect incompat w Λ γ₁ - pinnedExpect incompat w Λ₁ γ₁|
        ≤ (|w γ₂| * Real.exp (a γ₂)) *
            (2 * |w γ₁| * a γ₁ * Real.exp (a γ₁) * Real.exp (-r γ₁)) := hmul
    _ = 2 * |w γ₁| * |w γ₂| * a γ₁ * (Real.exp (a γ₂) * Real.exp (a γ₁)) * Real.exp (-r γ₁) := by
          ring
    _ = 2 * |w γ₁| * |w γ₂| * a γ₁ * Real.exp (a γ₁ + a γ₂) * Real.exp (-r γ₁) := by
          rw [hexp]

-- ----------------------------------------------------------------------------
-- Section 2b: Polymer-Graph Hop Distance Instantiation
-- ----------------------------------------------------------------------------

/-- `WithinHops incompat B k γ`: `γ` is at polymer-graph hop distance `≤ k` from `B`. -/
def WithinHops (incompat : P → P → Prop) (B : Finset P) : ℕ → P → Prop
  | 0, γ => γ ∈ B
  | k + 1, γ => WithinHops incompat B k γ ∨ ∃ x, incompat γ x ∧ WithinHops incompat B k x

omit [DecidableEq P] in
lemma withinHops_mono {incompat : P → P → Prop} {B : Finset P} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    {γ : P} (h : WithinHops incompat B k₁ γ) : WithinHops incompat B k₂ γ := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

/-- Truncated polymer-graph hop distance from `γ` to `B`, capped at `N`. -/
noncomputable def hopsTo (incompat : P → P → Prop) (B : Finset P) : ℕ → P → ℕ
  | 0, _ => 0
  | n + 1, γ =>
      by
        classical
        exact if WithinHops incompat B 0 γ then 0
          else if WithinHops incompat B n γ then hopsTo incompat B n γ
          else n + 1

omit [DecidableEq P] in
lemma hopsTo_le_iff (incompat : P → P → Prop) (B : Finset P) :
    ∀ (N k : ℕ) (γ : P), hopsTo incompat B N γ ≤ k ↔ (N ≤ k ∨ WithinHops incompat B k γ) := by
  intro N
  induction N with
  | zero =>
    intro k γ
    simp [hopsTo]
  | succ n ih =>
    intro k γ
    unfold hopsTo
    split_ifs with h0 hn
    · simp only [Nat.zero_le, true_iff]
      exact Or.inr (withinHops_mono (Nat.zero_le k) h0)
    · rw [ih k γ]
      constructor
      · rintro (hnk | hk)
        · by_cases hlt : n < k
          · exact Or.inl hlt
          · have heq : k = n := by omega
            subst heq; exact Or.inr hn
        · exact Or.inr hk
      · rintro (hnk | hk)
        · exact Or.inl (by omega)
        · exact Or.inr hk
    · constructor
      · intro hnk; exact Or.inl hnk
      · rintro (hnk | hk)
        · exact hnk
        · by_contra hlt
          have hkn : k ≤ n := by omega
          exact hn (withinHops_mono hkn hk)

omit [DecidableEq P] in
lemma hopsTo_eq_zero_of_mem {incompat : P → P → Prop} {B : Finset P} (N : ℕ)
    {γ : P} (hγ : γ ∈ B) : hopsTo incompat B N γ = 0 :=
  Nat.eq_zero_of_le_zero ((hopsTo_le_iff incompat B N 0 γ).mpr (Or.inr hγ))

omit [DecidableEq P] in
lemma hopsTo_le_succ_of_incompat {incompat : P → P → Prop} {B : Finset P} (N : ℕ)
    {γ x : P} (hinc : incompat γ x) :
    hopsTo incompat B N γ ≤ hopsTo incompat B N x + 1 := by
  rw [hopsTo_le_iff]
  have hx := (hopsTo_le_iff incompat B N (hopsTo incompat B N x) x).mp le_rfl
  rcases hx with hN | hW
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inr ⟨x, hinc, hW⟩)

omit [DecidableEq P] in
lemma hopsTo_eq_of_not_withinHops {incompat : P → P → Prop} {B : Finset P} {n : ℕ}
    {γ : P} (hnot : ¬ WithinHops incompat B n γ) :
    hopsTo incompat B (n + 1) γ = n + 1 := by
  have hle : hopsTo incompat B (n + 1) γ ≤ n + 1 :=
    (hopsTo_le_iff incompat B (n + 1) (n + 1) γ).mpr (Or.inl le_rfl)
  have hgt : ¬ hopsTo incompat B (n + 1) γ ≤ n := by
    rw [hopsTo_le_iff]
    push Not
    exact ⟨by omega, hnot⟩
  omega

/-- **Abstract Hop-Distance Kotecký–Preiss Exponential Boundary-Insensitivity Theorem:**
    For any `m ≥ 0`, any `Λ₁ ⊆ Λ₂` satisfying the constant-mass KP condition
    `∀ γ ∈ Λ₂, ∑ x ∈ N_{Λ₂}(γ), |w x| * exp (2 * a x + m) ≤ a γ`, and any `γ₀ ∈ Λ₁`
    such that every polymer in `Λ₂ \ Λ₁` is at hop distance `≥ n + 1` from `γ₀`
    (`¬ WithinHops incompat (Λ₂ \ Λ₁) n γ₀`):
      `|Z(Λ₂ \ N_{Λ₂}(γ₀)) / Z(Λ₂) - Z(Λ₁ \ N_{Λ₁}(γ₀)) / Z(Λ₁)| ≤ 2 * a γ₀ * exp (a γ₀) * exp (-m * (n + 1))`. -/
theorem kp_pinned_ratio_exp_decay_hopDist
    {incompat : P → P → Prop} [DecidableRel incompat]
    (h_refl : ∀ γ, incompat γ γ)
    (h_symm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {w a : P → ℝ} {m : ℝ} (hm : 0 ≤ m) {Λ₂ Λ₁ : Finset P}
    (hsub : Λ₁ ⊆ Λ₂)
    (hwkp : WeightedKPCondition incompat w a (fun _ => m) Λ₂)
    {n : ℕ} {γ₀ : P} (hγ₀ : γ₀ ∈ Λ₁)
    (hdist : ¬ WithinHops incompat (Λ₂ \ Λ₁) n γ₀) :
    |delRatio incompat w Λ₂ (incompatNbhd incompat Λ₂ γ₀) -
        delRatio incompat w Λ₁ (incompatNbhd incompat Λ₁ γ₀)| ≤
      2 * a γ₀ * Real.exp (a γ₀) * Real.exp (-m * ((n : ℝ) + 1)) := by
  let r : P → ℝ := fun γ => m * (hopsTo incompat (Λ₂ \ Λ₁) (n + 1) γ : ℝ)
  have h := kp_pinned_ratio_boundary_insensitivity (r := r) h_refl h_symm hsub hwkp
    (fun x hx => by simp [r, hopsTo_eq_zero_of_mem (n + 1) hx])
    (fun γ _ x _ hinc => by
      dsimp only [r]
      have hle : (hopsTo incompat (Λ₂ \ Λ₁) (n + 1) γ : ℝ) ≤
          (hopsTo incompat (Λ₂ \ Λ₁) (n + 1) x : ℝ) + 1 := by
        exact_mod_cast hopsTo_le_succ_of_incompat (n + 1) hinc
      nlinarith)
    hγ₀
  have hr0 : r γ₀ = m * ((n : ℝ) + 1) := by
    dsimp only [r]
    rw [hopsTo_eq_of_not_withinHops hdist]
    push_cast
    ring
  rw [hr0] at h
  simpa [neg_mul] using h

/-- **Abstract Hop-Distance Connected Two-Point Correlation Decay:**
    For compatible `γ₁, γ₂ ∈ Λ` with `¬ WithinHops incompat (N_Λ(γ₂)) n γ₁`:
      `|connectedTwoPoint incompat w Λ γ₁ γ₂| ≤ 2 * |w γ₁| * |w γ₂| * a γ₁ * exp (a γ₁ + a γ₂) * exp (-m * (n + 1))`. -/
theorem kp_connected_two_point_exp_decay_hopDist
    {incompat : P → P → Prop} [DecidableRel incompat]
    (h_refl : ∀ γ, incompat γ γ)
    (h_symm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {w a : P → ℝ} {m : ℝ} (hm : 0 ≤ m) {Λ : Finset P}
    (hwkp : WeightedKPCondition incompat w a (fun _ => m) Λ)
    {n : ℕ} {γ₁ γ₂ : P} (hγ₁ : γ₁ ∈ Λ) (hγ₂ : γ₂ ∈ Λ) (hcompat : ¬ incompat γ₁ γ₂)
    (hdist : ¬ WithinHops incompat (incompatNbhd incompat Λ γ₂) n γ₁) :
    |connectedTwoPoint incompat w Λ γ₁ γ₂| ≤
      2 * |w γ₁| * |w γ₂| * a γ₁ * Real.exp (a γ₁ + a γ₂) * Real.exp (-m * ((n : ℝ) + 1)) := by
  let B := incompatNbhd incompat Λ γ₂
  let r : P → ℝ := fun γ => m * (hopsTo incompat B (n + 1) γ : ℝ)
  have h := kp_connected_two_point_exp_decay (r := r) h_refl h_symm hwkp hγ₁ hγ₂ hcompat
    (fun x hx => by
      have hxB : x ∈ B := hx
      simp [r, hopsTo_eq_zero_of_mem (n + 1) hxB])
    (fun γ _ x _ hinc => by
      dsimp only [r]
      have hle : (hopsTo incompat B (n + 1) γ : ℝ) ≤ (hopsTo incompat B (n + 1) x : ℝ) + 1 := by
        exact_mod_cast hopsTo_le_succ_of_incompat (n + 1) hinc
      nlinarith)
  have hr0 : r γ₁ = m * ((n : ℝ) + 1) := by
    dsimp only [r]
    rw [hopsTo_eq_of_not_withinHops hdist]
    push_cast
    ring
  rw [hr0] at h
  simpa [neg_mul] using h

end AbstractKPDecay

-- ============================================================================
-- Section 3: Volume-Independence of the 4D SU(2) Non-Abelian Polymer Weight
-- ============================================================================

section VolumeIndependentPolymerWeight

/-- Intrinsic (volume-independent) 4D `SU(2)` non-Abelian polymer weight on `Γ : Finset Plaquette4D`,
    evaluated on its own link support `L4D Γ`. -/
noncomputable def intrinsicPolymerWeight4D (β : ℝ) (Γ : Finset Plaquette4D) : ℝ :=
  nonAbelianPolymerWeight4D Γ β Γ

lemma links4D_mono {Γ Λ : Finset Plaquette4D} (hΓ : Γ ⊆ Λ) :
    links4D Γ ⊆ links4D Λ := by
  intro ℓ hℓ
  rcases Finset.mem_biUnion.mp hℓ with ⟨p, hp, hℓp⟩
  exact Finset.mem_biUnion.mpr ⟨p, hΓ hp, hℓp⟩

/-- Canonical bijection `Γ ≃ embedPlaqs4D Λ Γ` whenever `Γ ⊆ Λ`. -/
noncomputable def equivEmbedPlaqs4D {Λ Γ : Finset Plaquette4D} (hΓ : Γ ⊆ Λ) :
    Γ ≃ embedPlaqs4D Λ Γ := by
  classical
  refine Equiv.ofBijective
    (fun p : Γ => ⟨plaq4DOfMem Λ p.1 (hΓ p.2), by
      unfold embedPlaqs4D
      exact Finset.mem_image.mpr ⟨⟨p.1, Finset.mem_inter.mpr ⟨p.2, hΓ p.2⟩⟩,
        Finset.mem_attach _ _, rfl⟩⟩) ⟨?_, ?_⟩
  · intro p q h
    apply Subtype.ext
    exact plaq4DOfMem_injective Λ (hΓ p.2) (hΓ q.2) (congrArg Subtype.val h)
  · rintro ⟨x, hx⟩
    unfold embedPlaqs4D at hx
    rcases Finset.mem_image.mp hx with ⟨⟨p, hp⟩, _, rfl⟩
    have hpΓ : p ∈ Γ := (Finset.mem_inter.mp hp).1
    exact ⟨⟨p, hpΓ⟩, rfl⟩

/-- **Exact Volume-Independence of the 4D `SU(2)` Non-Abelian Polymer Weight:**
    For every `Γ ⊆ Λ` and every `β : ℝ`, marginalizing out the unused links in `L4D Λ \ L4D Γ`
    under the product Haar measure shows that
      `nonAbelianPolymerWeight4D Λ β Γ = intrinsicPolymerWeight4D β Γ`. -/
theorem nonAbelianPolymerWeight4D_eq_intrinsic {Λ Γ : Finset Plaquette4D}
    (hΓ : Γ ⊆ Λ) (β : ℝ) :
    nonAbelianPolymerWeight4D Λ β Γ = intrinsicPolymerWeight4D β Γ := by
  classical
  unfold intrinsicPolymerWeight4D nonAbelianPolymerWeight4D nonAbelianPolymerWeight
  let eΛ : Γ ≃ embedPlaqs4D Λ Γ := equivEmbedPlaqs4D hΓ
  let eΓ : Γ ≃ embedPlaqs4D Γ Γ := equivEmbedPlaqs4D (Finset.Subset.refl Γ)
  let eSpinΛ : (Γ → ℕ) ≃ (embedPlaqs4D Λ Γ → ℕ) := Equiv.arrowCongr eΛ (Equiv.refl ℕ)
  let eSpinΓ : (Γ → ℕ) ≃ (embedPlaqs4D Γ Γ → ℕ) := Equiv.arrowCongr eΓ (Equiv.refl ℕ)
  rw [← eSpinΛ.tsum_eq, ← eSpinΓ.tsum_eq]
  refine tsum_congr fun k => ?_
  unfold nonAbelianPolymerTerm
  -- Step 1: Identify the spin-coefficient products
  have hcoeff :
      (∏ q ∈ embedPlaqs4D Λ Γ,
        (((if hq : q ∈ embedPlaqs4D Λ Γ then eSpinΛ k ⟨q, hq⟩ + 1 else 0 : ℕ) + 1 : ℝ) *
          wilsonCharRatio β (if hq : q ∈ embedPlaqs4D Λ Γ then eSpinΛ k ⟨q, hq⟩ + 1 else 0))) =
      ∏ q ∈ embedPlaqs4D Γ Γ,
        (((if hq : q ∈ embedPlaqs4D Γ Γ then eSpinΓ k ⟨q, hq⟩ + 1 else 0 : ℕ) + 1 : ℝ) *
          wilsonCharRatio β (if hq : q ∈ embedPlaqs4D Γ Γ then eSpinΓ k ⟨q, hq⟩ + 1 else 0)) := by
    have hL : ∀ (M : Finset Plaquette4D) (hM : Γ ⊆ M),
        (∏ q ∈ embedPlaqs4D M Γ,
          (((if hq : q ∈ embedPlaqs4D M Γ then
              Equiv.arrowCongr (equivEmbedPlaqs4D hM) (Equiv.refl ℕ) k ⟨q, hq⟩ + 1
            else 0 : ℕ) + 1 : ℝ) *
            wilsonCharRatio β (if hq : q ∈ embedPlaqs4D M Γ then
              Equiv.arrowCongr (equivEmbedPlaqs4D hM) (Equiv.refl ℕ) k ⟨q, hq⟩ + 1
            else 0))) =
        ∏ p : Γ, (((k p + 1 : ℕ) + 1 : ℝ) * wilsonCharRatio β (k p + 1)) := by
      intro M hM
      rw [← Finset.prod_attach (embedPlaqs4D M Γ)]
      refine Fintype.prod_equiv (equivEmbedPlaqs4D hM).symm _ _ fun q => ?_
      simp [q.2]
    rw [hL Λ hΓ, hL Γ (Finset.Subset.refl Γ)]
  -- Step 2: Identify the multi-link product Haar integrals by marginalizing `L4D Λ \ L4D Γ`
  have hint :
      (∫ U, (∏ q ∈ embedPlaqs4D Λ Γ,
          su2CharOnSU2 (if hq : q ∈ embedPlaqs4D Λ Γ then eSpinΛ k ⟨q, hq⟩ + 1 else 0)
            (plaqHolonomy U q))
        ∂(prodHaar (L4D Λ) su2HaarOnSU2)) =
      ∫ U, (∏ q ∈ embedPlaqs4D Γ Γ,
          su2CharOnSU2 (if hq : q ∈ embedPlaqs4D Γ Γ then eSpinΓ k ⟨q, hq⟩ + 1 else 0)
            (plaqHolonomy U q))
        ∂(prodHaar (L4D Γ) su2HaarOnSU2) := by
    -- Rewrite both integrands as products over `p : Γ`
    have hptΛ : ∀ U : L4D Λ → SU2,
        (∏ q ∈ embedPlaqs4D Λ Γ,
          su2CharOnSU2 (if hq : q ∈ embedPlaqs4D Λ Γ then eSpinΛ k ⟨q, hq⟩ + 1 else 0)
            (plaqHolonomy U q)) =
        ∏ p : Γ, su2CharOnSU2 (k p + 1) (plaqHolonomy U (plaq4DOfMem Λ p.1 (hΓ p.2))) := by
      intro U
      rw [← Finset.prod_attach (embedPlaqs4D Λ Γ)]
      refine Fintype.prod_equiv eΛ.symm _ _ fun q => ?_
      have hval : (eΛ (eΛ.symm q)).1 = q.1 := by simp
      have harg : plaq4DOfMem Λ (eΛ.symm q).1 (hΓ (eΛ.symm q).2) = q.1 := hval
      simp [eSpinΛ, q.2, harg]
    have hptΓ : ∀ U : L4D Γ → SU2,
        (∏ q ∈ embedPlaqs4D Γ Γ,
          su2CharOnSU2 (if hq : q ∈ embedPlaqs4D Γ Γ then eSpinΓ k ⟨q, hq⟩ + 1 else 0)
            (plaqHolonomy U q)) =
        ∏ p : Γ, su2CharOnSU2 (k p + 1) (plaqHolonomy U (plaq4DOfMem Γ p.1 p.2)) := by
      intro U
      rw [← Finset.prod_attach (embedPlaqs4D Γ Γ)]
      refine Fintype.prod_equiv eΓ.symm _ _ fun q => ?_
      have hval : (eΓ (eΓ.symm q)).1 = q.1 := by simp
      have harg : plaq4DOfMem Γ (eΓ.symm q).1 (eΓ.symm q).2 = q.1 := hval
      simp [eSpinΓ, q.2, harg]
    simp_rw [hptΛ, hptΓ]
    let FΛ : (L4D Λ → SU2) → ℝ := fun U =>
      ∏ p : Γ, su2CharOnSU2 (k p + 1) (plaqHolonomy U (plaq4DOfMem Λ p.1 (hΓ p.2)))
    let FΓ : (L4D Γ → SU2) → ℝ := fun U =>
      ∏ p : Γ, su2CharOnSU2 (k p + 1) (plaqHolonomy U (plaq4DOfMem Γ p.1 p.2))
    have hFΛ_meas : Measurable FΛ :=
      Finset.measurable_prod Finset.univ fun p _ =>
        (measurable_su2CharOnSU2 (k p + 1)).comp (measurable_plaqHolonomy _)
    have hFΓ_meas : Measurable FΓ :=
      Finset.measurable_prod Finset.univ fun p _ =>
        (measurable_su2CharOnSU2 (k p + 1)).comp (measurable_plaqHolonomy _)
    have hFΛ_int : Integrable FΛ (prodHaar (L4D Λ) su2HaarOnSU2) :=
      Integrable.of_bound hFΛ_meas.aestronglyMeasurable
        (∏ p : Γ, ((k p + 1 : ℕ) + 1 : ℝ))
        (Filter.Eventually.of_forall fun U => by
          rw [Real.norm_eq_abs]; dsimp only [FΛ]; rw [Finset.abs_prod]
          exact Finset.prod_le_prod (fun _ _ => abs_nonneg _)
            (fun p _ => abs_su2CharOnSU2_le (k p + 1) _))
    -- Split `L4D Λ` along `P ℓ := ℓ.1 ∈ links4D Γ`
    let P : L4D Λ → Prop := fun ℓ => ℓ.1 ∈ links4D Γ
    let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : L4D Λ => SU2) P
    let eSub : L4D Γ ≃ { ℓ : L4D Λ // P ℓ } :=
      { toFun := fun ℓ => ⟨⟨ℓ.1, links4D_mono hΓ ℓ.2⟩, ℓ.2⟩
        invFun := fun ℓ => ⟨ℓ.1.1, ℓ.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hfactor : ∀ (U₁ : { ℓ : L4D Λ // P ℓ } → SU2) (U₂ : { ℓ : L4D Λ // ¬ P ℓ } → SU2),
        FΛ (eSplit.symm (U₁, U₂)) = FΓ (fun ℓ : L4D Γ => U₁ (eSub ℓ)) := by
      intro U₁ U₂
      dsimp only [FΛ, FΓ]
      refine Finset.prod_congr rfl fun p _ => ?_
      congr 1
      unfold plaqHolonomy OrientedLink.eval plaq4DOfMem
      have hlink : ∀ (ℓ : Link4D) (hℓΓ : ℓ ∈ links4D Γ) (hℓΛ : ℓ ∈ links4D Λ),
          eSplit.symm (U₁, U₂) ⟨ℓ, hℓΛ⟩ = U₁ (eSub ⟨ℓ, hℓΓ⟩) := by
        intro ℓ hℓΓ hℓΛ
        have hP : P ⟨ℓ, hℓΛ⟩ := hℓΓ
        simp [eSplit, eSub, hP]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [hlink _ (Finset.mem_biUnion.mpr ⟨p.1, p.2, by simp [plaquetteBoundary]⟩),
          hlink _ (Finset.mem_biUnion.mpr ⟨p.1, p.2, by simp [plaquetteBoundary]⟩),
          hlink _ (Finset.mem_biUnion.mpr ⟨p.1, p.2, by simp [plaquetteBoundary]⟩),
          hlink _ (Finset.mem_biUnion.mpr ⟨p.1, p.2, by simp [plaquetteBoundary]⟩)]
    change ∫ U, FΛ U ∂(prodHaar (L4D Λ) su2HaarOnSU2) = ∫ U, FΓ U ∂(prodHaar (L4D Γ) su2HaarOnSU2)
    rw [integral_prodHaar_split su2HaarOnSU2 P hFΛ_meas hFΛ_int]
    dsimp only [eSplit] at hfactor
    simp_rw [hfactor]
    have hinner : ∀ U₁ : { ℓ : L4D Λ // P ℓ } → SU2,
        (∫ _U₂ : { ℓ : L4D Λ // ¬ P ℓ } → SU2, FΓ (fun ℓ : L4D Γ => U₁ (eSub ℓ))
          ∂(Measure.pi (fun _ : { ℓ : L4D Λ // ¬ P ℓ } => su2HaarOnSU2))) =
        FΓ (fun ℓ : L4D Γ => U₁ (eSub ℓ)) := by
      intro U₁
      haveI : IsProbabilityMeasure
          (Measure.pi (fun _ : { ℓ : L4D Λ // ¬ P ℓ } => su2HaarOnSU2)) :=
        Measure.pi.instIsProbabilityMeasure _
      rw [integral_const, probReal_univ, one_smul]
    simp_rw [hinner]
    let eCongr : ({ ℓ : L4D Λ // P ℓ } → SU2) ≃ᵐ (L4D Γ → SU2) :=
      MeasurableEquiv.piCongrLeft (fun _ => SU2) eSub.symm
    have hmp : MeasurePreserving eCongr
        (Measure.pi (fun _ : { ℓ : L4D Λ // P ℓ } => su2HaarOnSU2))
        (Measure.pi (fun _ : L4D Γ => su2HaarOnSU2)) :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ : L4D Γ => su2HaarOnSU2) eSub.symm
    have hmap : Measure.map eCongr (Measure.pi (fun _ : { ℓ : L4D Λ // P ℓ } => su2HaarOnSU2)) =
        prodHaar (L4D Γ) su2HaarOnSU2 := hmp.map_eq
    rw [← hmap, integral_map eCongr.measurable.aemeasurable hFΓ_meas.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U₁ => ?_)
    congr 1
  rw [hcoeff, hint]

/-- Uniform weight bound for the volume-independent 4D polymer weight:
    `|intrinsicPolymerWeight4D β Γ| ≤ (su2SpinSummedRho β) ^ Γ.card`. -/
theorem abs_intrinsicPolymerWeight4D_le (β : ℝ) (Γ : Finset Plaquette4D) :
    |intrinsicPolymerWeight4D β Γ| ≤ (su2SpinSummedRho β) ^ Γ.card :=
  abs_nonAbelianPolymerWeight4D_le (Finset.Subset.refl Γ) β

/-- **Exact Volume-Independent 4D Polymer Partition Function Identity:**
    For EVERY finite 4D plaquette region `Λ : Finset Plaquette4D` and EVERY `β : ℝ`:
      `wilsonZ4D Λ β / (wilsonCharCoeff β 0) ^ Λ.card =`
      `polymerZ polymerIncompat (intrinsicPolymerWeight4D β) (polymers4D Λ)`. -/
theorem wilsonZ4D_div_c0_pow_eq_intrinsicPolymerZ (Λ : Finset Plaquette4D) (β : ℝ) :
    wilsonZ4D Λ β / (wilsonCharCoeff β 0) ^ Λ.card =
      polymerZ polymerIncompat (intrinsicPolymerWeight4D β) (polymers4D Λ) := by
  rw [wilsonZ4D_div_c0_pow_eq_polymerZ]
  unfold polymerZ
  refine Finset.sum_congr rfl fun S hS => ?_
  refine Finset.prod_congr rfl fun Γ hΓ => ?_
  have hΓ_mem : Γ ∈ polymers4D Λ := (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hΓ
  exact nonAbelianPolymerWeight4D_eq_intrinsic ((mem_polymers4D_iff Λ Γ).mp hΓ_mem).1 β

end VolumeIndependentPolymerWeight

-- ============================================================================
-- Section 4: 4D Plaquette L¹ Geometry & Distance-Weighted 4D KP Condition
-- ============================================================================

section Lattice4DDistanceAndWeightedKP

/-- Manhattan (`L¹`) distance between two lattice sites in `ℤ^4`. -/
def siteDist4D (x y : Site4D) : ℕ :=
  ∑ μ : Fin 4, Int.natAbs (x μ - y μ)

/-- Manhattan (`L¹`) distance between two 4D plaquettes (distance between their base sites). -/
def plaqDist4D (p q : Plaquette4D) : ℕ :=
  siteDist4D p.base q.base

@[simp] lemma siteDist4D_self (x : Site4D) : siteDist4D x x = 0 := by
  simp [siteDist4D]

@[simp] lemma plaqDist4D_self (p : Plaquette4D) : plaqDist4D p p = 0 :=
  siteDist4D_self p.base

lemma siteDist4D_comm (x y : Site4D) : siteDist4D x y = siteDist4D y x := by
  unfold siteDist4D
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Int.natAbs_neg (x μ - y μ), neg_sub]

lemma plaqDist4D_comm (p q : Plaquette4D) : plaqDist4D p q = plaqDist4D q p :=
  siteDist4D_comm p.base q.base

lemma siteDist4D_triangle (x y z : Site4D) :
    siteDist4D x z ≤ siteDist4D x y + siteDist4D y z := by
  unfold siteDist4D
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  have h : x μ - z μ = (x μ - y μ) + (y μ - z μ) := by ring
  rw [h]
  exact Int.natAbs_add_le _ _

lemma plaqDist4D_triangle (p q r : Plaquette4D) :
    plaqDist4D p r ≤ plaqDist4D p q + plaqDist4D q r :=
  siteDist4D_triangle p.base q.base r.base

lemma siteDist4D_step4D (x : Site4D) (μ : Fin 4) :
    siteDist4D x (step4D x μ) = 1 := by
  unfold siteDist4D
  have hsingle : ∀ ν ∈ (Finset.univ : Finset (Fin 4)), ν ≠ μ →
      Int.natAbs (x ν - step4D x μ ν) = 0 := by
    intro ν _ hne
    rw [step4D_apply_ne x hne, sub_self, Int.natAbs_zero]
  rw [Finset.sum_eq_single μ hsingle (fun h => absurd (Finset.mem_univ μ) h)]
  rw [step4D_apply_same]
  have : x μ - (x μ + 1) = -1 := by ring
  rw [this]
  rfl

lemma siteDist4D_link_le_one {p : Plaquette4D} {ℓ : Link4D}
    (hℓ : ℓ ∈ plaquetteBoundary p) :
    siteDist4D p.base ℓ.base ≤ 1 := by
  unfold plaquetteBoundary at hℓ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
  rcases hℓ with rfl | rfl | rfl | rfl
  · simp
  · rw [siteDist4D_step4D]
  · simp
  · rw [siteDist4D_step4D]

/-- Any two incompatible (equal or link-sharing) 4D plaquettes satisfy `plaqDist4D p q ≤ 2`. -/
lemma plaqDist4D_le_two_of_incompat {p q : Plaquette4D} (h : plaquetteIncompat p q) :
    plaqDist4D p q ≤ 2 := by
  rcases h with rfl | hnb
  · simp
  · obtain ⟨_, ℓ, hℓp, hℓq⟩ := (mem_plaquetteNeighbors_iff p q).mp hnb
    have h1 : siteDist4D p.base ℓ.base ≤ 1 := siteDist4D_link_le_one hℓp
    have h2 : siteDist4D ℓ.base q.base ≤ 1 := by
      rw [siteDist4D_comm]; exact siteDist4D_link_le_one hℓq
    have htri := siteDist4D_triangle p.base ℓ.base q.base
    unfold plaqDist4D
    omega

/-- Any path `IsPathIn S u v L` has every vertex of `u :: L` inside `S`. -/
lemma isPathIn_mem_S {S : Finset Plaquette4D} :
    ∀ {u v : Plaquette4D} {L : List Plaquette4D},
      IsPathIn S u v L → ∀ x ∈ u :: L, x ∈ S := by
  intro u v L
  induction L generalizing u with
  | nil =>
    rintro ⟨huS, rfl⟩ x hx
    simp only [List.mem_singleton] at hx
    exact hx ▸ huS
  | cons w rest ih =>
    rintro ⟨huS, _, _, hrest⟩ x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact huS
    · exact ih hrest x hx'

/-- Distance bound along a link-adjacency path: `plaqDist4D u v ≤ 2 * L.length`. -/
lemma plaqDist4D_le_two_mul_length {S : Finset Plaquette4D} :
    ∀ {u v : Plaquette4D} {L : List Plaquette4D},
      IsPathIn S u v L → plaqDist4D u v ≤ 2 * L.length := by
  intro u v L
  induction L generalizing u with
  | nil =>
    rintro ⟨_, rfl⟩
    simp
  | cons w rest ih =>
    rintro ⟨_, _, hadj, hrest⟩
    have h1 : plaqDist4D u w ≤ 2 := plaqDist4D_le_two_of_incompat (Or.inr hadj)
    have h2 : plaqDist4D w v ≤ 2 * rest.length := ih hrest
    have htri := plaqDist4D_triangle u w v
    simp only [List.length_cons]
    omega

/-- Suffix of a path starting from a visited vertex `x ∈ L` is a valid path from `x` to `v`. -/
lemma isPathIn_drop_to_mem {S : Finset Plaquette4D} :
    ∀ {u v : Plaquette4D} {L : List Plaquette4D},
      IsPathIn S u v L → ∀ {x : Plaquette4D}, x ∈ L →
        ∃ L' : List Plaquette4D, IsPathIn S x v L' ∧ L'.length < L.length := by
  intro u v L
  induction L generalizing u with
  | nil =>
    intro _ x hx
    simp at hx
  | cons w rest ih =>
    rintro ⟨_, _, _, hrest⟩ x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨rest, hrest, Nat.lt_succ_self rest.length⟩
    · obtain ⟨L', hL', hlen⟩ := ih hrest hx'
      exact ⟨L', hL', Nat.lt_trans hlen (Nat.lt_succ_self rest.length)⟩

/-- Every path `IsPathIn S u v L` can be shortcut to a vertex-simple (`Nodup`) path `L'`. -/
lemma isPathIn_exists_nodup {S : Finset Plaquette4D} :
    ∀ (k : ℕ) {u v : Plaquette4D} {L : List Plaquette4D},
      L.length = k → IsPathIn S u v L →
        ∃ L' : List Plaquette4D, IsPathIn S u v L' ∧ (u :: L').Nodup := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro u v L hlen hpath
    cases L with
    | nil =>
      exact ⟨[], hpath, List.nodup_singleton u⟩
    | cons w rest =>
      rcases hpath with ⟨huS, hwS, hadj, hrest⟩
      by_cases hu_mem : u ∈ w :: rest
      · have hpath' : IsPathIn S u v (w :: rest) := ⟨huS, hwS, hadj, hrest⟩
        obtain ⟨L₁, hL₁, hlt⟩ := isPathIn_drop_to_mem hpath' hu_mem
        rw [hlen] at hlt
        exact ih L₁.length hlt rfl hL₁
      · obtain ⟨rest', hrest', hnodup_rest⟩ :=
          ih rest.length (by rw [← hlen]; simp) rfl hrest
        by_cases hu_mem' : u ∈ w :: rest'
        · have hnodup_sub : ∀ {a b : Plaquette4D} {M : List Plaquette4D},
              IsPathIn S a b M → (a :: M).Nodup → ∀ {y : Plaquette4D}, y ∈ a :: M →
                ∃ M' : List Plaquette4D, IsPathIn S y b M' ∧ (y :: M').Nodup := by
            intro a b M
            induction M generalizing a with
            | nil =>
              intro hM hnd y hy
              simp only [List.mem_singleton] at hy
              subst hy
              exact ⟨[], hM, hnd⟩
            | cons z zs ihm =>
              intro hM hnd y hy
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact ⟨z :: zs, hM, hnd⟩
              · exact ihm hM.2.2.2 (List.nodup_cons.mp hnd).2 hy'
          exact hnodup_sub hrest' hnodup_rest hu_mem'
        · exact ⟨w :: rest', ⟨huS, hwS, hadj, hrest'⟩, List.nodup_cons.mpr ⟨hu_mem', hnodup_rest⟩⟩

/-- **Diameter Bound for Link-Connected 4D Plaquette Clusters:**
    For any link-connected `Γ : Finset Plaquette4D` and any `p, q ∈ Γ`,
    `plaqDist4D p q ≤ 2 * (Γ.card - 1)`. -/
theorem plaqDist4D_le_two_mul_card_sub_one {Γ : Finset Plaquette4D}
    (hconn : IsLinkConnected Γ) {p q : Plaquette4D} (hp : p ∈ Γ) (hq : q ∈ Γ) :
    plaqDist4D p q ≤ 2 * (Γ.card - 1) := by
  obtain ⟨L, hL⟩ := hconn p hp q hq
  obtain ⟨L', hL', hnodup⟩ := isPathIn_exists_nodup L.length rfl hL
  have hsub : (p :: L').toFinset ⊆ Γ := by
    intro x hx
    exact isPathIn_mem_S hL' x (List.mem_toFinset.mp hx)
  have hcard : (p :: L').length ≤ Γ.card := by
    have h1 := List.toFinset_card_of_nodup hnodup
    have h2 := Finset.card_le_card hsub
    omega
  have hdist := plaqDist4D_le_two_mul_length hL'
  simp only [List.length_cons] at hcard
  omega

/-- Minimum `L¹` distance between a polymer `Γ` and a plaquette set `B` (returns `0` if either is empty). -/
noncomputable def polymerDist4D (Γ B : Finset Plaquette4D) : ℕ :=
  sInf { d : ℕ | ∃ p ∈ Γ, ∃ b ∈ B, plaqDist4D p b = d }

lemma polymerDist4D_le {Γ B : Finset Plaquette4D} {p b : Plaquette4D}
    (hp : p ∈ Γ) (hb : b ∈ B) :
    polymerDist4D Γ B ≤ plaqDist4D p b :=
  Nat.sInf_le ⟨p, hp, b, hb, rfl⟩

lemma exists_mem_eq_polymerDist4D {Γ B : Finset Plaquette4D}
    (hΓ : Γ.Nonempty) (hB : B.Nonempty) :
    ∃ p ∈ Γ, ∃ b ∈ B, polymerDist4D Γ B = plaqDist4D p b := by
  obtain ⟨p₀, hp₀⟩ := hΓ
  obtain ⟨b₀, hb₀⟩ := hB
  have hne : { d : ℕ | ∃ p ∈ Γ, ∃ b ∈ B, plaqDist4D p b = d }.Nonempty :=
    ⟨plaqDist4D p₀ b₀, p₀, hp₀, b₀, hb₀, rfl⟩
  obtain ⟨p, hp, b, hb, heq⟩ := Nat.sInf_mem hne
  exact ⟨p, hp, b, hb, heq.symm⟩

lemma polymerDist4D_eq_zero_of_inter {Γ B : Finset Plaquette4D} {b : Plaquette4D}
    (hbΓ : b ∈ Γ) (hbB : b ∈ B) :
    polymerDist4D Γ B = 0 := by
  have h := polymerDist4D_le hbΓ hbB
  simp only [plaqDist4D_self] at h
  omega

lemma le_polymerDist4D_of_forall {Γ B : Finset Plaquette4D} (hΓ : Γ.Nonempty) (hB : B.Nonempty)
    {D : ℕ} (hD : ∀ p ∈ Γ, ∀ b ∈ B, D ≤ plaqDist4D p b) :
    D ≤ polymerDist4D Γ B := by
  obtain ⟨p, hp, b, hb, heq⟩ := exists_mem_eq_polymerDist4D hΓ hB
  rw [heq]
  exact hD p hp b hb

/-- **Key 4D Geometric Lipschitz Lemma:**
    If `Γ₁` and `Γ₂` are incompatible link-connected polymers (`polymerIncompat Γ₁ Γ₂`) and `B` is
    nonempty, then `polymerDist4D Γ₁ B ≤ polymerDist4D Γ₂ B + 2 * Γ₂.card`. -/
theorem polymerDist4D_le_add_two_mul_card {Γ₁ Γ₂ B : Finset Plaquette4D}
    (hinc : polymerIncompat Γ₁ Γ₂) (hconn₂ : IsLinkConnected Γ₂)
    (hΓ₂ : Γ₂.Nonempty) (hB : B.Nonempty) :
    polymerDist4D Γ₁ B ≤ polymerDist4D Γ₂ B + 2 * Γ₂.card := by
  rcases hinc with rfl | ⟨p, hp, q, hq, hpq⟩
  · omega
  · obtain ⟨p₂, hp₂, b, hb, heq⟩ := exists_mem_eq_polymerDist4D hΓ₂ hB
    have h1 : polymerDist4D Γ₁ B ≤ plaqDist4D p b := polymerDist4D_le hp hb
    have h2 : plaqDist4D p q ≤ 2 := plaqDist4D_le_two_of_incompat hpq
    have h3 : plaqDist4D q p₂ ≤ 2 * (Γ₂.card - 1) :=
      plaqDist4D_le_two_mul_card_sub_one hconn₂ hq hp₂
    have hcard : 1 ≤ Γ₂.card := Finset.one_le_card.mpr hΓ₂
    have htri1 := plaqDist4D_triangle p q b
    have htri2 := plaqDist4D_triangle q p₂ b
    omega

/-- Explicit zero-hypothesis 4D decay coupling threshold for mass `m ≥ 0`:
    `su2MultiPlaqBetaDecay m := 1 / (3200 * exp (6 + m)) > 0`. -/
noncomputable def su2MultiPlaqBetaDecay (m : ℝ) : ℝ :=
  1 / (3200 * Real.exp (6 + m))

theorem su2MultiPlaqBetaDecay_pos (m : ℝ) : 0 < su2MultiPlaqBetaDecay m := by
  unfold su2MultiPlaqBetaDecay; positivity

lemma su2MultiPlaqBetaDecay_le_inv_five {m : ℝ} (hm : 0 ≤ m) :
    su2MultiPlaqBetaDecay m ≤ 1 / 5 := by
  unfold su2MultiPlaqBetaDecay
  have hexp : (1 : ℝ) ≤ Real.exp (6 + m) := Real.one_le_exp (by linarith)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- On `0 < β ≤ su2MultiPlaqBetaDecay m` (`m ≥ 0`),
    `400 * su2SpinSummedRho β * exp (2 + m) ≤ 1 / 2`. -/
lemma four_hundred_mul_rho_mul_exp_le_half {m β : ℝ} (hm : 0 ≤ m)
    (hβ0 : 0 < β) (hβle : β ≤ su2MultiPlaqBetaDecay m) :
    400 * su2SpinSummedRho β * Real.exp (2 + m) ≤ 1 / 2 := by
  have hβ5 : β ≤ 1 / 5 := le_trans hβle (su2MultiPlaqBetaDecay_le_inv_five hm)
  have hrho : su2SpinSummedRho β ≤ 4 * β * Real.exp (5 * β) := su2SpinSummedRho_le_linear hβ0.le
  have hexp5 : Real.exp (5 * β) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have hrho2 : su2SpinSummedRho β ≤ 4 * β * Real.exp 1 :=
    le_trans hrho (mul_le_mul_of_nonneg_left hexp5 (by positivity))
  have hprod : 400 * su2SpinSummedRho β * Real.exp (2 + m) ≤ 1600 * β * Real.exp (6 + m) := by
    have hexp_le : Real.exp 1 * Real.exp (2 + m) ≤ Real.exp (6 + m) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc
      400 * su2SpinSummedRho β * Real.exp (2 + m)
          ≤ 400 * (4 * β * Real.exp 1) * Real.exp (2 + m) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrho2 (by norm_num)) (Real.exp_pos _).le
      _ = 1600 * β * (Real.exp 1 * Real.exp (2 + m)) := by ring
      _ ≤ 1600 * β * Real.exp (6 + m) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have hbound : 1600 * β * Real.exp (6 + m) ≤
      1600 * su2MultiPlaqBetaDecay m * Real.exp (6 + m) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hβle (by norm_num)) (Real.exp_pos _).le
  have hval : 1600 * su2MultiPlaqBetaDecay m * Real.exp (6 + m) = 1 / 2 := by
    unfold su2MultiPlaqBetaDecay
    have he : Real.exp (6 + m) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [he]
    ring
  linarith

/-- Helper: sum of mass-weighted 4D polymer weights over all polymers in `polymers4D Λ` containing `q`. -/
lemma sum_rooted_weighted_kp_le (Λ : Finset Plaquette4D) {m β : ℝ} (hm : 0 ≤ m)
    (hβ0 : 0 < β) (hβle : β ≤ su2MultiPlaqBetaDecay m) (q : Plaquette4D) :
    ∑ Γ' ∈ (polymers4D Λ).filter (fun Γ' => q ∈ Γ'),
        |intrinsicPolymerWeight4D β Γ'| * Real.exp (2 * (Γ'.card : ℝ) + m * (Γ'.card : ℝ)) ≤
      2 * (su2SpinSummedRho β * Real.exp (2 + m)) := by
  classical
  let r : ℝ := su2SpinSummedRho β * Real.exp (2 + m)
  have hr_nn : 0 ≤ r := mul_nonneg (su2SpinSummedRho_nonneg β) (Real.exp_pos _).le
  have h400r : 400 * r ≤ 1 / 2 := by
    simpa only [r, mul_assoc] using four_hundred_mul_rho_mul_exp_le_half hm hβ0 hβle
  let B := (Finset.Icc 1 Λ.card).biUnion (fun A => rootedClusters4D q A)
  have hsub : (polymers4D Λ).filter (fun Γ' => q ∈ Γ') ⊆ B := by
    intro Γ' hΓ'
    simp only [Finset.mem_filter, mem_polymers4D_iff] at hΓ'
    rcases hΓ' with ⟨⟨hΓΛ, hconn, hne⟩, hqΓ'⟩
    have hA1 : 1 ≤ Γ'.card := Finset.one_le_card.mpr hne
    have hAΛ : Γ'.card ≤ Λ.card := Finset.card_le_card hΓΛ
    exact Finset.mem_biUnion.mpr ⟨Γ'.card, Finset.mem_Icc.mpr ⟨hA1, hAΛ⟩,
      (mem_rootedClusters4D_iff hA1 Γ').mpr ⟨hconn, hqΓ', rfl⟩⟩
  have hterm_le : ∀ Γ' ∈ (polymers4D Λ).filter (fun Γ' => q ∈ Γ'),
      |intrinsicPolymerWeight4D β Γ'| * Real.exp (2 * (Γ'.card : ℝ) + m * (Γ'.card : ℝ)) ≤
        r ^ Γ'.card := by
    intro Γ' _
    have h1 := abs_intrinsicPolymerWeight4D_le β Γ'
    have h2 : Real.exp (2 * (Γ'.card : ℝ) + m * (Γ'.card : ℝ)) = (Real.exp (2 + m)) ^ Γ'.card := by
      rw [← Real.exp_nat_mul]
      congr 1; ring
    rw [h2, mul_pow]
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (Real.exp_pos _).le _)
  calc
    ∑ Γ' ∈ (polymers4D Λ).filter (fun Γ' => q ∈ Γ'),
        |intrinsicPolymerWeight4D β Γ'| * Real.exp (2 * (Γ'.card : ℝ) + m * (Γ'.card : ℝ))
      ≤ ∑ Γ' ∈ (polymers4D Λ).filter (fun Γ' => q ∈ Γ'), r ^ Γ'.card :=
        Finset.sum_le_sum hterm_le
    _ ≤ ∑ Γ' ∈ B, r ^ Γ'.card :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hr_nn _)
    _ ≤ ∑ A ∈ Finset.Icc 1 Λ.card, ∑ Γ' ∈ rootedClusters4D q A, r ^ Γ'.card :=
        sum_biUnion_le _ _ (fun _ => pow_nonneg hr_nn _)
    _ ≤ ∑ A ∈ Finset.Icc 1 Λ.card, ((400 : ℝ) ^ (A - 1) * r ^ A) := by
        refine Finset.sum_le_sum fun A hA => ?_
        have hA1 : 1 ≤ A := (Finset.mem_Icc.mp hA).1
        have hconst : ∀ Γ' ∈ rootedClusters4D q A, r ^ Γ'.card = r ^ A := fun Γ' hΓ' => by
          rw [((mem_rootedClusters4D_iff hA1 Γ').mp hΓ').2.2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have hcard : ((rootedClusters4D q A).card : ℝ) ≤ (400 : ℝ) ^ (A - 1) := by
          exact_mod_cast rootedClusters4D_card_le q hA1
        exact mul_le_mul_of_nonneg_right hcard (pow_nonneg hr_nn A)
    _ = ∑ k ∈ Finset.range Λ.card, (r * (400 * r) ^ k) := by
        refine Finset.sum_nbij (fun A => A - 1) ?_ ?_ ?_ ?_
        · intro A hA; simp only [Finset.mem_Icc, Finset.mem_range] at hA ⊢; omega
        · intro A₁ h₁ A₂ h₂ heq
          dsimp only at heq; simp only [Finset.mem_coe, Finset.mem_Icc] at h₁ h₂; omega
        · intro k hk
          simp only [Finset.mem_coe, Finset.mem_range] at hk
          exact ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by simp⟩
        · intro A hA
          have hA1 : 1 ≤ A := (Finset.mem_Icc.mp hA).1
          obtain ⟨k, rfl⟩ : ∃ k, A = k + 1 := ⟨A - 1, (Nat.sub_add_cancel hA1).symm⟩
          simp only [Nat.add_sub_cancel, pow_succ', mul_pow]; ring
    _ = r * ∑ k ∈ Finset.range Λ.card, (400 * r) ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ r * 2 := mul_le_mul_of_nonneg_left (geom_sum_le_two (by positivity) h400r Λ.card) hr_nn
    _ = 2 * r := by ring

/-- **Zero-Hypothesis Distance-Weighted 4D `SU(2)` Kotecký–Preiss Condition:**
    For EVERY finite 4D plaquette region `Λ`, EVERY `m ≥ 0`, and EVERY
    `0 < β ≤ su2MultiPlaqBetaDecay m := 1 / (3200 * exp (6 + m))`,
    the exact volume-independent 4D `SU(2)` Wilson polymer system satisfies:
      `∀ Γ ∈ polymers4D Λ, ∑ Γ' ∈ N(Γ), |w(Γ')| * exp ((2 + m) * |Γ'|) ≤ |Γ|`. -/
theorem su2_4d_distance_weighted_kp_condition (Λ : Finset Plaquette4D) {m β : ℝ}
    (hm : 0 ≤ m) (hβ0 : 0 < β) (hβle : β ≤ su2MultiPlaqBetaDecay m) :
    WeightedKPCondition polymerIncompat (intrinsicPolymerWeight4D β)
      (fun Γ => (Γ.card : ℝ)) (fun Γ => m * (Γ.card : ℝ)) (polymers4D Λ) := by
  classical
  let w := intrinsicPolymerWeight4D β
  let r : ℝ := su2SpinSummedRho β * Real.exp (2 + m)
  have hr_nn : 0 ≤ r := mul_nonneg (su2SpinSummedRho_nonneg β) (Real.exp_pos _).le
  have h400r : 400 * r ≤ 1 / 2 := by
    simpa only [r, mul_assoc] using four_hundred_mul_rho_mul_exp_le_half hm hβ0 hβle
  refine ⟨fun Γ _ => Nat.cast_nonneg _, fun Γ _ => mul_nonneg hm (Nat.cast_nonneg _), fun Γ hΓ => ?_⟩
  let cover : Finset (Finset Plaquette4D) :=
    Γ.biUnion (fun p => (insert p (plaquetteNeighbors p)).biUnion
      (fun q => (polymers4D Λ).filter (fun Γ' => q ∈ Γ')))
  have hcov : incompatNbhd polymerIncompat (polymers4D Λ) Γ ⊆ cover := by
    intro Γ' hΓ'
    simp only [incompatNbhd, Finset.mem_filter] at hΓ'
    rcases hΓ' with ⟨hΓ'_mem, hinc⟩
    rcases hinc with rfl | ⟨p, hpΓ, q, hqΓ', hpq⟩
    · obtain ⟨p, hpΓ⟩ := ((mem_polymers4D_iff Λ Γ).mp hΓ).2.2
      exact Finset.mem_biUnion.mpr ⟨p, hpΓ, Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_insert_self p _, Finset.mem_filter.mpr ⟨hΓ'_mem, hpΓ⟩⟩⟩
    · have hq_in : q ∈ insert p (plaquetteNeighbors p) := by
        rcases hpq with rfl | hnb
        · exact Finset.mem_insert_self p _
        · exact Finset.mem_insert_of_mem hnb
      exact Finset.mem_biUnion.mpr ⟨p, hpΓ, Finset.mem_biUnion.mpr
        ⟨q, hq_in, Finset.mem_filter.mpr ⟨hΓ'_mem, hqΓ'⟩⟩⟩
  calc
    ∑ Γ' ∈ incompatNbhd polymerIncompat (polymers4D Λ) Γ,
        |w Γ'| * Real.exp (2 * (Γ'.card : ℝ) + m * (Γ'.card : ℝ))
      ≤ ∑ Γ' ∈ cover, |w Γ'| * Real.exp (2 * (Γ'.card : ℝ) + m * (Γ'.card : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
    _ ≤ ∑ p ∈ Γ, ∑ Γ' ∈ (insert p (plaquetteNeighbors p)).biUnion
          (fun q => (polymers4D Λ).filter (fun Γ' => q ∈ Γ')),
            |w Γ'| * Real.exp (2 * (Γ'.card : ℝ) + m * (Γ'.card : ℝ)) :=
        sum_biUnion_le _ _ (fun _ => by positivity)
    _ ≤ ∑ p ∈ Γ, ∑ q ∈ insert p (plaquetteNeighbors p),
          ∑ Γ' ∈ (polymers4D Λ).filter (fun Γ' => q ∈ Γ'),
            |w Γ'| * Real.exp (2 * (Γ'.card : ℝ) + m * (Γ'.card : ℝ)) :=
        Finset.sum_le_sum fun p _ => sum_biUnion_le _ _ (fun _ => by positivity)
    _ ≤ ∑ p ∈ Γ, ∑ _q ∈ insert p (plaquetteNeighbors p), (2 * r) :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
          sum_rooted_weighted_kp_le Λ hm hβ0 hβle q
    _ = ∑ p ∈ Γ, ((insert p (plaquetteNeighbors p)).card : ℝ) * (2 * r) := by
        refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ _p ∈ Γ, (21 : ℝ) * (2 * r) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        have hp_not : p ∉ plaquetteNeighbors p := plaqAdj_irrefl p
        rw [Finset.card_insert_of_notMem hp_not, plaquette_neighbor_count_eq_twenty]
        norm_num
    _ = (Γ.card : ℝ) * (42 * r) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (Γ.card : ℝ) * 1 := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ = (Γ.card : ℝ) := mul_one _

end Lattice4DDistanceAndWeightedKP

-- ============================================================================
-- Section 5: Unconditional 4D SU(2) Exponential Boundary Insensitivity,
--            Connected Correlation Decay, & Thermodynamic Cauchy Convergence
-- ============================================================================

section FourDimensionalSU2DecayAndThermodynamicLimit

/-- Pinned polymer ratio in the 4D `SU(2)` Wilson polymer system on `Λ`:
    `Z(polymers4D Λ \ N(Γ₀)) / Z(polymers4D Λ)`. -/
noncomputable def su2PinnedRatio4D (β : ℝ) (Λ Γ₀ : Finset Plaquette4D) : ℝ :=
  delRatio polymerIncompat (intrinsicPolymerWeight4D β) (polymers4D Λ)
    (incompatNbhd polymerIncompat (polymers4D Λ) Γ₀)

/-- Pinned 1-polymer expectation in the 4D `SU(2)` Wilson polymer system on `Λ`:
    `w(Γ₀) * Z(polymers4D Λ \ N(Γ₀)) / Z(polymers4D Λ)`. -/
noncomputable def su2PinnedExpect4D (β : ℝ) (Λ Γ₀ : Finset Plaquette4D) : ℝ :=
  pinnedExpect polymerIncompat (intrinsicPolymerWeight4D β) (polymers4D Λ) Γ₀

/-- Exact connected two-point polymer correlation in the 4D `SU(2)` Wilson polymer system on `Λ`. -/
noncomputable def su2ConnectedTwoPoint4D (β : ℝ) (Λ Γ₁ Γ₂ : Finset Plaquette4D) : ℝ :=
  connectedTwoPoint polymerIncompat (intrinsicPolymerWeight4D β) (polymers4D Λ) Γ₁ Γ₂

lemma polymers4D_mono {Λ₁ Λ₂ : Finset Plaquette4D} (hsub : Λ₁ ⊆ Λ₂) :
    polymers4D Λ₁ ⊆ polymers4D Λ₂ := by
  intro Γ hΓ
  rw [mem_polymers4D_iff] at hΓ ⊢
  exact ⟨Finset.Subset.trans hΓ.1 hsub, hΓ.2⟩

/-- Express `su2PinnedRatio4D` directly with the actual 4D `SU(2)` Wilson partition function
    `wilsonZ4D Λ β / (wilsonCharCoeff β 0) ^ Λ.card` in the denominator. -/
theorem su2PinnedRatio4D_eq_wilsonZ4D_ratio (β : ℝ) (Λ Γ₀ : Finset Plaquette4D) :
    su2PinnedRatio4D β Λ Γ₀ =
      polymerZ polymerIncompat (intrinsicPolymerWeight4D β)
        (polymers4D Λ \ incompatNbhd polymerIncompat (polymers4D Λ) Γ₀) /
        (wilsonZ4D Λ β / (wilsonCharCoeff β 0) ^ Λ.card) := by
  unfold su2PinnedRatio4D delRatio
  rw [wilsonZ4D_div_c0_pow_eq_intrinsicPolymerZ]

/-- **Unconditional 4D `SU(2)` Exponential Boundary-Insensitivity Theorem (Pinned Ratios):**
    For EVERY `m ≥ 0`, EVERY `0 < β ≤ su2MultiPlaqBetaDecay m := 1 / (3200 * exp (6 + m))`,
    EVERY finite 4D regions `Λ₁ ⊆ Λ₂`, EVERY polymer `Γ₀ ∈ polymers4D Λ₁`, and EVERY `D : ℕ`
    such that every plaquette `p ∈ Γ₀` and every boundary plaquette `b ∈ Λ₂ \ Λ₁` satisfy
    `D ≤ plaqDist4D p b`:
      `|su2PinnedRatio4D β Λ₂ Γ₀ - su2PinnedRatio4D β Λ₁ Γ₀| ≤`
      `  2 * |Γ₀| * exp (|Γ₀|) * exp (-(m / 2) * D)`. -/
theorem su2_4d_pinned_ratio_exp_boundary_insensitivity
    {m β : ℝ} (hm : 0 ≤ m) (hβ0 : 0 < β) (hβle : β ≤ su2MultiPlaqBetaDecay m)
    {Λ₁ Λ₂ : Finset Plaquette4D} (hsub : Λ₁ ⊆ Λ₂)
    {Γ₀ : Finset Plaquette4D} (hΓ₀ : Γ₀ ∈ polymers4D Λ₁)
    {D : ℕ} (hD : ∀ p ∈ Γ₀, ∀ b ∈ Λ₂ \ Λ₁, D ≤ plaqDist4D p b) :
    |su2PinnedRatio4D β Λ₂ Γ₀ - su2PinnedRatio4D β Λ₁ Γ₀| ≤
      2 * (Γ₀.card : ℝ) * Real.exp (Γ₀.card : ℝ) * Real.exp (-(m / 2) * (D : ℝ)) := by
  by_cases hB : (Λ₂ \ Λ₁).Nonempty
  · let B := Λ₂ \ Λ₁
    let r : Finset Plaquette4D → ℝ := fun Γ => (m / 2) * (polymerDist4D Γ B : ℝ)
    have hwkp := su2_4d_distance_weighted_kp_condition Λ₂ hm hβ0 hβle
    have hr_bdry : ∀ Γ ∈ polymers4D Λ₂ \ polymers4D Λ₁, r Γ ≤ 0 := by
      intro Γ hΓ
      have hΓ₂ := (Finset.mem_sdiff.mp hΓ).1
      have hnot₁ := (Finset.mem_sdiff.mp hΓ).2
      have hΓ_sub₂ : Γ ⊆ Λ₂ := ((mem_polymers4D_iff Λ₂ Γ).mp hΓ₂).1
      have hnot_sub₁ : ¬ Γ ⊆ Λ₁ := fun h =>
        hnot₁ ((mem_polymers4D_iff Λ₁ Γ).mpr ⟨h, ((mem_polymers4D_iff Λ₂ Γ).mp hΓ₂).2⟩)
      rw [Finset.not_subset] at hnot_sub₁
      obtain ⟨b, hbΓ, hb_not₁⟩ := hnot_sub₁
      have hbB : b ∈ B := Finset.mem_sdiff.mpr ⟨hΓ_sub₂ hbΓ, hb_not₁⟩
      simp [r, polymerDist4D_eq_zero_of_inter hbΓ hbB]
    have hr_lip : ∀ Γ₁ ∈ polymers4D Λ₂, ∀ Γ₂ ∈ polymers4D Λ₂,
        polymerIncompat Γ₁ Γ₂ → r Γ₁ - r Γ₂ ≤ m * (Γ₂.card : ℝ) := by
      intro Γ₁ _ Γ₂ hΓ₂ hinc
      have h₂ := (mem_polymers4D_iff Λ₂ Γ₂).mp hΓ₂
      have hdist : (polymerDist4D Γ₁ B : ℝ) ≤ (polymerDist4D Γ₂ B : ℝ) + 2 * (Γ₂.card : ℝ) := by
        exact_mod_cast polymerDist4D_le_add_two_mul_card hinc h₂.2.1 h₂.2.2 hB
      dsimp only [r]
      nlinarith
    have hmain := kp_pinned_ratio_boundary_insensitivity (r := r)
      polymerIncompat_refl polymerIncompat_symm (polymers4D_mono hsub) hwkp hr_bdry hr_lip hΓ₀
    have hD_le : (D : ℝ) ≤ (polymerDist4D Γ₀ B : ℝ) := by
      exact_mod_cast le_polymerDist4D_of_forall ((mem_polymers4D_iff Λ₁ Γ₀).mp hΓ₀).2.2 hB hD
    have hexp : Real.exp (-r Γ₀) ≤ Real.exp (-(m / 2) * (D : ℝ)) := by
      apply Real.exp_le_exp.mpr
      dsimp only [r]
      nlinarith
    exact le_trans hmain (mul_le_mul_of_nonneg_left hexp (by positivity))
  · -- `Λ₂ \ Λ₁ = ∅` implies `Λ₁ = Λ₂`, so LHS is `0`
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hB
    have heq : Λ₁ = Λ₂ := Finset.Subset.antisymm hsub hB
    subst heq
    simp only [sub_self, abs_zero]
    positivity

/-- **Unconditional 4D `SU(2)` Exponential Boundary-Insensitivity Theorem (Pinned Expectations):**
    Same zero-hypothesis setting as `su2_4d_pinned_ratio_exp_boundary_insensitivity`, yielding:
      `|su2PinnedExpect4D β Λ₂ Γ₀ - su2PinnedExpect4D β Λ₁ Γ₀| ≤`
      `  2 * |intrinsicPolymerWeight4D β Γ₀| * |Γ₀| * exp (|Γ₀|) * exp (-(m / 2) * D)`. -/
theorem su2_4d_pinned_expect_exp_boundary_insensitivity
    {m β : ℝ} (hm : 0 ≤ m) (hβ0 : 0 < β) (hβle : β ≤ su2MultiPlaqBetaDecay m)
    {Λ₁ Λ₂ : Finset Plaquette4D} (hsub : Λ₁ ⊆ Λ₂)
    {Γ₀ : Finset Plaquette4D} (hΓ₀ : Γ₀ ∈ polymers4D Λ₁)
    {D : ℕ} (hD : ∀ p ∈ Γ₀, ∀ b ∈ Λ₂ \ Λ₁, D ≤ plaqDist4D p b) :
    |su2PinnedExpect4D β Λ₂ Γ₀ - su2PinnedExpect4D β Λ₁ Γ₀| ≤
      2 * |intrinsicPolymerWeight4D β Γ₀| * (Γ₀.card : ℝ) * Real.exp (Γ₀.card : ℝ) *
        Real.exp (-(m / 2) * (D : ℝ)) := by
  have hEq : su2PinnedExpect4D β Λ₂ Γ₀ - su2PinnedExpect4D β Λ₁ Γ₀ =
      intrinsicPolymerWeight4D β Γ₀ * (su2PinnedRatio4D β Λ₂ Γ₀ - su2PinnedRatio4D β Λ₁ Γ₀) := by
    unfold su2PinnedExpect4D su2PinnedRatio4D pinnedExpect delRatio; ring
  rw [hEq, abs_mul]
  have h := su2_4d_pinned_ratio_exp_boundary_insensitivity hm hβ0 hβle hsub hΓ₀ hD
  have hmul := mul_le_mul_of_nonneg_left h (abs_nonneg (intrinsicPolymerWeight4D β Γ₀))
  linarith

/-- **Volume-Uniform Exponential Decay of Single-Plaquette Influence in 4D `SU(2)` Wilson Theory:**
    Removing ANY single distant plaquette `p₂ ∈ Λ` (`Λ.erase p₂ ⊆ Λ`) changes the local pinned
    polymer expectation at `Γ₁ ∈ polymers4D (Λ.erase p₂)` by at most
      `2 * |w(Γ₁)| * |Γ₁| * exp (|Γ₁|) * exp (-(m / 2) * D)`
    uniformly in the volume `Λ`, where `D ≤ plaqDist4D p p₂` for all `p ∈ Γ₁`. -/
theorem su2_4d_single_plaquette_influence_exp_decay
    {m β : ℝ} (hm : 0 ≤ m) (hβ0 : 0 < β) (hβle : β ≤ su2MultiPlaqBetaDecay m)
    {Λ : Finset Plaquette4D} {p₂ : Plaquette4D}
    {Γ₁ : Finset Plaquette4D} (hΓ₁ : Γ₁ ∈ polymers4D (Λ.erase p₂))
    {D : ℕ} (hD : ∀ p ∈ Γ₁, D ≤ plaqDist4D p p₂) :
    |su2PinnedExpect4D β Λ Γ₁ - su2PinnedExpect4D β (Λ.erase p₂) Γ₁| ≤
      2 * |intrinsicPolymerWeight4D β Γ₁| * (Γ₁.card : ℝ) * Real.exp (Γ₁.card : ℝ) *
        Real.exp (-(m / 2) * (D : ℝ)) := by
  refine su2_4d_pinned_expect_exp_boundary_insensitivity hm hβ0 hβle (Finset.erase_subset p₂ Λ) hΓ₁ ?_
  intro p hp b hb
  have hb_eq : b = p₂ := by
    simp only [Finset.mem_sdiff, Finset.mem_erase, not_and] at hb
    by_contra hne
    exact hb.2 hne hb.1
  subst hb_eq
  exact hD p hp

/-- **Volume-Uniform Exponential Decay of Connected Two-Point Polymer Correlations in 4D `SU(2)`:**
    For EVERY finite 4D region `Λ`, EVERY `m ≥ 0`, EVERY `0 < β ≤ su2MultiPlaqBetaDecay m`,
    and ANY two compatible polymers `Γ₁, Γ₂ ∈ polymers4D Λ` separated by `L¹` distance
    `∀ p ∈ Γ₁, ∀ q ∈ Γ₂, D ≤ plaqDist4D p q` (with `2 ≤ D` so `Γ₁, Γ₂` are automatically
    incompatible-neighborhood-separated, or explicitly `¬ polymerIncompat Γ₁ Γ₂`):
      `|su2ConnectedTwoPoint4D β Λ Γ₁ Γ₂| ≤`
      `  2 * |w(Γ₁)| * |w(Γ₂)| * |Γ₁| * exp (|Γ₁| + |Γ₂| + m) * exp (-(m / 2) * D)`. -/
theorem su2_4d_connected_two_point_exp_decay
    {m β : ℝ} (hm : 0 ≤ m) (hβ0 : 0 < β) (hβle : β ≤ su2MultiPlaqBetaDecay m)
    {Λ : Finset Plaquette4D} {Γ₁ Γ₂ : Finset Plaquette4D}
    (hΓ₁ : Γ₁ ∈ polymers4D Λ) (hΓ₂ : Γ₂ ∈ polymers4D Λ)
    (hcompat : ¬ polymerIncompat Γ₁ Γ₂)
    {D : ℕ} (hD : ∀ p ∈ Γ₁, ∀ q ∈ Γ₂, D ≤ plaqDist4D p q) :
    |su2ConnectedTwoPoint4D β Λ Γ₁ Γ₂| ≤
      2 * |intrinsicPolymerWeight4D β Γ₁| * |intrinsicPolymerWeight4D β Γ₂| *
        (Γ₁.card : ℝ) * Real.exp ((Γ₁.card : ℝ) + (Γ₂.card : ℝ) + m) *
        Real.exp (-(m / 2) * (D : ℝ)) := by
  have hwkp := su2_4d_distance_weighted_kp_condition Λ hm hβ0 hβle
  have hΓ₁_ne : Γ₁.Nonempty := ((mem_polymers4D_iff Λ Γ₁).mp hΓ₁).2.2
  have hΓ₂_ne : Γ₂.Nonempty := ((mem_polymers4D_iff Λ Γ₂).mp hΓ₂).2.2
  -- Define shifted potential `r Γ := (m / 2) * (polymerDist4D Γ Γ₂ - 2)` so `r x ≤ 0` on `N_Λ(Γ₂)`!
  let r : Finset Plaquette4D → ℝ := fun Γ => (m / 2) * ((polymerDist4D Γ Γ₂ : ℝ) - 2)
  have hr_bdry : ∀ Γ ∈ incompatNbhd polymerIncompat (polymers4D Λ) Γ₂, r Γ ≤ 0 := by
    intro Γ hΓ
    have hinc : polymerIncompat Γ₂ Γ := (Finset.mem_filter.mp hΓ).2
    have hdist2 : polymerDist4D Γ Γ₂ ≤ 2 := by
      rcases hinc with rfl | ⟨q, hq, p, hp, hqp⟩
      · obtain ⟨q, hq⟩ := hΓ₂_ne
        rw [polymerDist4D_eq_zero_of_inter hq hq]; omega
      · have h1 := polymerDist4D_le hp hq
        have h2 := plaqDist4D_le_two_of_incompat (plaquetteIncompat_symm q p hqp)
        omega
    have hdist2' : (polymerDist4D Γ Γ₂ : ℝ) ≤ 2 := by exact_mod_cast hdist2
    dsimp only [r]
    nlinarith
  have hr_lip : ∀ Δ₁ ∈ polymers4D Λ, ∀ Δ₂ ∈ polymers4D Λ,
      polymerIncompat Δ₁ Δ₂ → r Δ₁ - r Δ₂ ≤ m * (Δ₂.card : ℝ) := by
    intro Δ₁ _ Δ₂ hΔ₂ hinc
    have h₂ := (mem_polymers4D_iff Λ Δ₂).mp hΔ₂
    have hdist : (polymerDist4D Δ₁ Γ₂ : ℝ) ≤ (polymerDist4D Δ₂ Γ₂ : ℝ) + 2 * (Δ₂.card : ℝ) := by
      exact_mod_cast polymerDist4D_le_add_two_mul_card hinc h₂.2.1 h₂.2.2 hΓ₂_ne
    dsimp only [r]
    nlinarith
  have hmain := kp_connected_two_point_exp_decay (r := r)
    polymerIncompat_refl polymerIncompat_symm hwkp hΓ₁ hΓ₂ hcompat hr_bdry hr_lip
  have hD_le : (D : ℝ) ≤ (polymerDist4D Γ₁ Γ₂ : ℝ) := by
    exact_mod_cast le_polymerDist4D_of_forall hΓ₁_ne hΓ₂_ne hD
  have hexp_split : Real.exp (-r Γ₁) ≤ Real.exp m * Real.exp (-(m / 2) * (D : ℝ)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp only [r]
    nlinarith
  have hexp_combine :
      Real.exp ((Γ₁.card : ℝ) + (Γ₂.card : ℝ)) * Real.exp m =
        Real.exp ((Γ₁.card : ℝ) + (Γ₂.card : ℝ) + m) := by
    rw [← Real.exp_add]
  unfold su2ConnectedTwoPoint4D
  calc
    |connectedTwoPoint polymerIncompat (intrinsicPolymerWeight4D β) (polymers4D Λ) Γ₁ Γ₂|
        ≤ 2 * |intrinsicPolymerWeight4D β Γ₁| * |intrinsicPolymerWeight4D β Γ₂| *
            (Γ₁.card : ℝ) * Real.exp ((Γ₁.card : ℝ) + (Γ₂.card : ℝ)) * Real.exp (-r Γ₁) := hmain
    _ ≤ 2 * |intrinsicPolymerWeight4D β Γ₁| * |intrinsicPolymerWeight4D β Γ₂| *
          (Γ₁.card : ℝ) * Real.exp ((Γ₁.card : ℝ) + (Γ₂.card : ℝ)) *
            (Real.exp m * Real.exp (-(m / 2) * (D : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_split (by positivity)
    _ = 2 * |intrinsicPolymerWeight4D β Γ₁| * |intrinsicPolymerWeight4D β Γ₂| *
          (Γ₁.card : ℝ) * (Real.exp ((Γ₁.card : ℝ) + (Γ₂.card : ℝ)) * Real.exp m) *
            Real.exp (-(m / 2) * (D : ℝ)) := by ring
    _ = 2 * |intrinsicPolymerWeight4D β Γ₁| * |intrinsicPolymerWeight4D β Γ₂| *
          (Γ₁.card : ℝ) * Real.exp ((Γ₁.card : ℝ) + (Γ₂.card : ℝ) + m) *
            Real.exp (-(m / 2) * (D : ℝ)) := by rw [hexp_combine]

/-- **Unconditional 4D `SU(2)` Thermodynamic Cauchy Convergence & Infinite-Volume Limit Theorem:**
    For EVERY `m > 0`, EVERY `0 < β ≤ su2MultiPlaqBetaDecay m := 1 / (3200 * exp (6 + m))`,
    EVERY fixed 4D polymer `Γ₀` (`IsLinkConnected Γ₀ ∧ Γ₀.Nonempty`), and EVERY monotone exhausting
    sequence of finite 4D regions `Λ : ℕ → Finset Plaquette4D` (such that `Λ n ⊆ Λ (n + 1)` and
    every `L¹` ball around `Γ₀` is eventually contained in `Λ N`):
      1. The finite-volume pinned polymer ratios `n ↦ su2PinnedRatio4D β (Λ n) Γ₀` form a
         `CauchySeq` in `ℝ` and converge to a unique infinite-volume limit `L_ratio`,
      2. The finite-volume pinned polymer expectations `n ↦ su2PinnedExpect4D β (Λ n) Γ₀` form a
         `CauchySeq` in `ℝ` and converge to a unique infinite-volume limit `L_expect`. -/
theorem su2_4d_thermodynamic_cauchy_convergence
    {m β : ℝ} (hm : 0 < m) (hβ0 : 0 < β) (hβle : β ≤ su2MultiPlaqBetaDecay m)
    {Γ₀ : Finset Plaquette4D} (hconn : IsLinkConnected Γ₀) (hne : Γ₀.Nonempty)
    {Λ : ℕ → Finset Plaquette4D}
    (hmono : ∀ n, Λ n ⊆ Λ (n + 1))
    (hexhaust : ∀ R : ℕ, ∃ N : ℕ, ∀ p ∈ Γ₀, ∀ q : Plaquette4D, plaqDist4D p q < R → q ∈ Λ N) :
    CauchySeq (fun n => su2PinnedRatio4D β (Λ n) Γ₀) ∧
    (∃ L_ratio : ℝ, Tendsto (fun n => su2PinnedRatio4D β (Λ n) Γ₀) atTop (nhds L_ratio)) ∧
    CauchySeq (fun n => su2PinnedExpect4D β (Λ n) Γ₀) ∧
    (∃ L_expect : ℝ, Tendsto (fun n => su2PinnedExpect4D β (Λ n) Γ₀) atTop (nhds L_expect)) := by
  have hmono_le : ∀ {i j : ℕ}, i ≤ j → Λ i ⊆ Λ j := by
    intro i j hij
    induction hij with
    | refl => exact Finset.Subset.refl _
    | step _ ih => exact Finset.Subset.trans ih (hmono _)
  obtain ⟨N₀, hN₀⟩ := hexhaust 1
  have hΓ₀_N₀ : Γ₀ ∈ polymers4D (Λ N₀) := by
    rw [mem_polymers4D_iff]
    refine ⟨fun p hp => hN₀ p hp p (by simp), hconn, hne⟩
  have h_cauchy_ratio : CauchySeq (fun n => su2PinnedRatio4D β (Λ n) Γ₀) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let C : ℝ := 2 * (Γ₀.card : ℝ) * Real.exp (Γ₀.card : ℝ)
    have hC_pos : 0 < C := by
      have hcard : (0 : ℝ) < (Γ₀.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
      dsimp only [C]; positivity
    -- Choose `R : ℕ` large enough that `C * exp (-(m / 2) * R) < ε`
    obtain ⟨R, hR⟩ := exists_nat_gt ((Real.log (C / ε)) / (m / 2))
    have hR_bound : C * Real.exp (-(m / 2) * (R : ℝ)) < ε := by
      have hm2 : 0 < m / 2 := by linarith
      have h1 : Real.log (C / ε) < (m / 2) * (R : ℝ) := by
        have := (div_lt_iff₀ hm2).mp hR
        linarith
      have h2 : C / ε < Real.exp ((m / 2) * (R : ℝ)) := by
        rw [← Real.exp_log (div_pos hC_pos hε)]
        exact Real.exp_lt_exp.mpr h1
      have h3 : C < Real.exp ((m / 2) * (R : ℝ)) * ε := (div_lt_iff₀ hε).mp h2
      have h4 := mul_lt_mul_of_pos_right h3 (Real.exp_pos (-(m / 2) * (R : ℝ)))
      have hcancel : Real.exp ((m / 2) * (R : ℝ)) * Real.exp (-(m / 2) * (R : ℝ)) = 1 := by
        rw [← Real.exp_add]; convert Real.exp_zero; ring
      calc
        C * Real.exp (-(m / 2) * (R : ℝ))
            < Real.exp ((m / 2) * (R : ℝ)) * ε * Real.exp (-(m / 2) * (R : ℝ)) := h4
        _ = ε * (Real.exp ((m / 2) * (R : ℝ)) * Real.exp (-(m / 2) * (R : ℝ))) := by ring
        _ = ε := by rw [hcancel, mul_one]
    obtain ⟨N₁, hN₁⟩ := hexhaust R
    refine ⟨max N₀ N₁, fun i hi j hj => ?_⟩
    rw [Real.dist_eq]
    have hpair : ∀ {a b : ℕ}, max N₀ N₁ ≤ a → a ≤ b →
        |su2PinnedRatio4D β (Λ b) Γ₀ - su2PinnedRatio4D β (Λ a) Γ₀| < ε := by
      intro a b ha hab
      have hΓa : Γ₀ ∈ polymers4D (Λ a) :=
        polymers4D_mono (hmono_le (le_trans (le_max_left N₀ N₁) ha)) hΓ₀_N₀
      have hD : ∀ p ∈ Γ₀, ∀ q ∈ Λ b \ Λ a, R ≤ plaqDist4D p q := by
        intro p hp q hq
        by_contra hlt
        push Not at hlt
        have hqN₁ : q ∈ Λ N₁ := hN₁ p hp q hlt
        have hqa : q ∈ Λ a := hmono_le (le_trans (le_max_right N₀ N₁) ha) hqN₁
        exact (Finset.mem_sdiff.mp hq).2 hqa
      have hbd := su2_4d_pinned_ratio_exp_boundary_insensitivity hm.le hβ0 hβle
        (hmono_le hab) hΓa hD
      exact lt_of_le_of_lt hbd hR_bound
    rcases le_total i j with hij | hji
    · rw [abs_sub_comm]; exact hpair hi hij
    · exact hpair hj hji
  have h_lim_ratio : ∃ L_ratio : ℝ, Tendsto (fun n => su2PinnedRatio4D β (Λ n) Γ₀) atTop (nhds L_ratio) :=
    cauchySeq_tendsto_of_complete h_cauchy_ratio
  obtain ⟨L_ratio, hL_ratio⟩ := h_lim_ratio
  have h_eq_expect : (fun n => su2PinnedExpect4D β (Λ n) Γ₀) =
      fun n => intrinsicPolymerWeight4D β Γ₀ * su2PinnedRatio4D β (Λ n) Γ₀ := by
    funext n
    unfold su2PinnedExpect4D su2PinnedRatio4D pinnedExpect delRatio
    ring
  have h_lim_expect : Tendsto (fun n => su2PinnedExpect4D β (Λ n) Γ₀) atTop
      (nhds (intrinsicPolymerWeight4D β Γ₀ * L_ratio)) := by
    rw [h_eq_expect]
    exact hL_ratio.const_mul (intrinsicPolymerWeight4D β Γ₀)
  exact ⟨h_cauchy_ratio, ⟨L_ratio, hL_ratio⟩, h_lim_expect.cauchySeq,
    ⟨intrinsicPolymerWeight4D β Γ₀ * L_ratio, h_lim_expect⟩⟩

end FourDimensionalSU2DecayAndThermodynamicLimit

end MathIR.YM.SU2MultiPlaquetteConnectedCorrelationDecay

-- Axiom audit for all headline theorems (standard Lean axioms only):
#print axioms MathIR.YM.SU2MultiPlaquetteConnectedCorrelationDecay.connectedTwoPoint_eq_mul_sub
#print axioms MathIR.YM.SU2MultiPlaquetteConnectedCorrelationDecay.kp_log_insert_ratio_boundary_insensitivity
#print axioms MathIR.YM.SU2MultiPlaquetteConnectedCorrelationDecay.kp_pinned_ratio_boundary_insensitivity
#print axioms MathIR.YM.SU2MultiPlaquetteConnectedCorrelationDecay.kp_pinned_expect_boundary_insensitivity
#print axioms MathIR.YM.SU2MultiPlaquetteConnectedCorrelationDecay.kp_connected_two_point_exp_decay
#print axioms MathIR.YM.SU2MultiPlaquetteConnectedCorrelationDecay.kp_pinned_ratio_exp_decay_hopDist
#print axioms MathIR.YM.SU2MultiPlaquetteConnectedCorrelationDecay.kp_connected_two_point_exp_decay_hopDist
#print axioms MathIR.YM.SU2MultiPlaquetteConnectedCorrelationDecay.nonAbelianPolymerWeight4D_eq_intrinsic
#print axioms MathIR.YM.SU2MultiPlaquetteConnectedCorrelationDecay.wilsonZ4D_div_c0_pow_eq_intrinsicPolymerZ
#print axioms MathIR.YM.SU2MultiPlaquetteConnectedCorrelationDecay.plaqDist4D_le_two_mul_card_sub_one
#print axioms MathIR.YM.SU2MultiPlaquetteConnectedCorrelationDecay.polymerDist4D_le_add_two_mul_card
#print axioms MathIR.YM.SU2MultiPlaquetteConnectedCorrelationDecay.su2_4d_distance_weighted_kp_condition
#print axioms MathIR.YM.SU2MultiPlaquetteConnectedCorrelationDecay.su2_4d_pinned_ratio_exp_boundary_insensitivity
#print axioms MathIR.YM.SU2MultiPlaquetteConnectedCorrelationDecay.su2_4d_pinned_expect_exp_boundary_insensitivity
#print axioms MathIR.YM.SU2MultiPlaquetteConnectedCorrelationDecay.su2_4d_single_plaquette_influence_exp_decay
#print axioms MathIR.YM.SU2MultiPlaquetteConnectedCorrelationDecay.su2_4d_connected_two_point_exp_decay
#print axioms MathIR.YM.SU2MultiPlaquetteConnectedCorrelationDecay.su2_4d_thermodynamic_cauchy_convergence
