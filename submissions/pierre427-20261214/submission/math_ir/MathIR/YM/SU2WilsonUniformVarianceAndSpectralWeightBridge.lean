/-
  MathIR/YM/SU2WilsonUniformVarianceAndSpectralWeightBridge.lean
  --------------------------------------------------------------
  Volume-Uniform, All-Coupling Lower Bound on the Physical 4D `SU(2)` Wilson
  Connected Plaquette Variance via Single-Link Conditional Disintegration,
  4D Link-Coordination Bound (`d ≤ 6`), and Unconditional Strict Positivity of
  Infinite-Volume 4D `SU(2)` Plaquette Variance & Excited-Sector Spectral Weight
  in `OSHilbert` at Every Real Coupling `β : ℝ` (`leanprover/lean4:v4.32.0`,
  targeted Mathlib imports only, zero `sorry`, zero warnings, standard axioms only).

  Constructive Yang–Mills Wave 5 (Categories C & D, Priorities B & C):
  1. **Section 1 — Single-Link Conditional Variance Disintegration (Collapsing `|P|`
     to Local Link Degree `|P_inc|`):**
     - Splits any plaquette set `P` at link `l0` into `incidentPlaqs l0 P`
       (plaquettes touching `l0`) and `disjointPlaqs l0 P` (plaquettes disjoint
       from `l0`), or any caller-supplied disjoint decomposition `P = P_inc ∪ P_rest`
       with `∀ q ∈ P_rest, PlaqDisjointLink l0 q`.
     - Proves exact factorization of the product-Haar integral
       `∫ U, (halfTr (U_p) - c)² * wilsonWeight β P_rest U d(prodHaar) = (1/4 + c²) * wilsonZ (prodHaar) β P_rest`
       via Fubini (`piSplitAtLink`) and right-invariance of `su2HaarOnSU2`.
     - Cancels the `u`-independent external partition weight `wilsonZ (prodHaar) β P_rest`
       between numerator and denominator `wilsonZ (prodHaar) β P`, yielding the
       **exact volume-uniform all-coupling variance lower bound**:
       - `wilsonPlaqCov_self_ge_incident_card_exp`:
         `(1 / 4 : ℝ) * Real.exp (-2 * |β| * ((incidentPlaqs l0 P).card : ℝ)) ≤ wilsonPlaqCov lat β P p p`
       - `wilsonPlaqCov_self_ge_local_degree_exp`:
         `(1 / 4 : ℝ) * Real.exp (-2 * |β| * (P_inc.card : ℝ)) ≤ wilsonPlaqCov lat β P p p`
         for any disjoint split `P = P_inc ∪ P_rest` with `∀ q ∈ P_rest, PlaqDisjointLink l0 q`.
     - Specializes to 4D hypercubic lattices (`(incidentPlaqs l0 P).card ≤ 6`):
       - `wilsonPlaqCov_4d_volume_uniform_lower_bound`:
         `(1 / 4 : ℝ) * Real.exp (-12 * |β|) ≤ wilsonPlaqCov lat β P p p`
         for EVERY finite 4D lattice volume `|Λ|` and EVERY real coupling `β : ℝ`.
  2. **Section 2 — Unconditional Strict Positivity of Infinite-Volume 4D `SU(2)`
     Plaquette Variance and Excited-Sector Spectral Weight at All Couplings `β : ℝ`:**
     - `infinite_vol_wilson_plaq_var_pos_all_beta`:
       Along any thermodynamic limit `ω_β` of finite-volume 4D lattices where
       plaquette `p_n` has local link degree `≤ 6`,
       `(1 / 4 : ℝ) * Real.exp (-12 * |β|) ≤ ω_β i_p2 - (ω_β i_p) ^ 2` and
       `0 < ω_β i_p2 - (ω_β i_p) ^ 2` at EVERY real coupling `β : ℝ`.
     - `wilson_all_beta_thermodynamic_limit_with_uniform_plaq_var_pos`:
       Combines Tychonoff extraction (`wilson_all_beta_thermodynamic_limit_exists`)
       with the volume-uniform lower bound to construct an actual infinite-volume
       state `ω_β` with strictly positive plaquette variance at every `β : ℝ`.
     - `infinite_vol_os_hilbert_excited_plaq_norm_sq_ge`:
       In the infinite-volume Osterwalder–Schrader Hilbert space `OSHilbert`,
       the vacuum-orthogonal centered plaquette vector
       `v_p - ω_β(i_p) • Ω` is orthogonal to `Ω` and has total excited-sector
       spectral weight `‖v_p - ω_β(i_p) • Ω‖² ≥ (1 / 4) * Real.exp (-12 * |β|) > 0`.

  `what_it_does_not_establish`:
  - Establishes a volume-uniform strictly positive lower bound on the connected
    plaquette variance (total excited-sector spectral weight) at every coupling
    `β : ℝ`; does not establish spatial exponential decay of connected
    plaquette–plaquette correlations at large `β`, uniqueness of the infinite-volume
    Gibbs state, or the 4D continuum Yang–Mills mass gap (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.ContinuousS3IntegralBridge
import MathIR.YM.SU2WilsonMeasureAndGaugeBridge
import MathIR.YM.SU2ProductHaarWilsonAreaLawBridge
import MathIR.YM.SU2WilsonConnectedCorrelatorDecayBridge
import MathIR.YM.WilsonThermodynamicLimitAndGapPersistenceBridge

open scoped BigOperators ENNReal RealInnerProductSpace
open MeasureTheory Filter Topology
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2ProductHaarWilsonAreaLaw
open MathIR.YM.SU2WilsonConnectedCorrelatorDecay
open MathIR.YM.WilsonThermodynamicLimitAndGapPersistence
open MathIR.YM.ContinuumSchwingerSubsequence
open MathIR.YM.OSHilbertCompletion

namespace MathIR.YM.SU2WilsonUniformVarianceAndSpectralWeight

-- ============================================================================
-- Section 1: Single-Link Conditional Variance Disintegration
--            (Collapsing `|P|` to Local Link Degree `|P_inc|`)
-- ============================================================================

section SingleLinkDisintegration

variable {V L : Type*} {src dst : L → V}

/-- Decidability of `PlaqDisjointLink l0 p` given `[DecidableEq L]`. -/
instance instDecidablePlaqDisjointLink [DecidableEq L] (l0 : L) (p : Plaq src dst) :
    Decidable (PlaqDisjointLink l0 p) := by
  unfold PlaqDisjointLink
  infer_instance

/-- Subset of plaquettes in `P` that touch link `l0`. -/
def incidentPlaqs [DecidableEq L] (l0 : L) (P : Finset (Plaq src dst)) :
    Finset (Plaq src dst) :=
  P.filter (fun q => ¬ PlaqDisjointLink l0 q)

/-- Subset of plaquettes in `P` disjoint from link `l0`. -/
def disjointPlaqs [DecidableEq L] (l0 : L) (P : Finset (Plaq src dst)) :
    Finset (Plaq src dst) :=
  P.filter (fun q => PlaqDisjointLink l0 q)

/-- Exact additive decomposition of `wilsonAction P` into incident and disjoint plaquettes. -/
lemma wilsonAction_eq_incident_add_disjoint [DecidableEq L]
    (l0 : L) (P : Finset (Plaq src dst)) (U : L → SU2) :
    wilsonAction P U =
      wilsonAction (incidentPlaqs l0 P) U + wilsonAction (disjointPlaqs l0 P) U := by
  unfold wilsonAction incidentPlaqs disjointPlaqs
  exact (Finset.sum_filter_add_sum_filter_not P (fun q => ¬ PlaqDisjointLink l0 q)
    (fun q => SU2.halfTr (plaqHolonomy U q))).symm.trans (by
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext q
    simp)

/-- Exact multiplicative factorization of `wilsonWeight β P` into incident and disjoint weights. -/
lemma wilsonWeight_eq_incident_mul_disjoint [DecidableEq L]
    (β : ℝ) (l0 : L) (P : Finset (Plaq src dst)) (U : L → SU2) :
    wilsonWeight β P U =
      wilsonWeight β (incidentPlaqs l0 P) U * wilsonWeight β (disjointPlaqs l0 P) U := by
  unfold wilsonWeight
  rw [wilsonAction_eq_incident_add_disjoint l0 P U, mul_add, Real.exp_add]

/-- Measurable equivalence splitting `L → SU2` into the single link `l0` and remaining links. -/
private def piSplitAtLink [DecidableEq L] (l0 : L) :
    (L → SU2) ≃ᵐ SU2 × ({l : L // l ≠ l0} → SU2) where
  toFun U := (U l0, fun l => U l.1)
  invFun p l := if h : l = l0 then p.1 else p.2 ⟨l, h⟩
  left_inv U := by
    funext l
    by_cases h : l = l0
    · subst h; simp
    · simp [h]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · simp
    · funext l
      simp [l.2]
  measurable_toFun :=
    (measurable_pi_apply l0).prodMk
      (measurable_pi_lambda _ fun l => measurable_pi_apply l.1)
  measurable_invFun := by
    refine measurable_pi_lambda _ fun l => ?_
    change Measurable (fun p : SU2 × ({l : L // l ≠ l0} → SU2) =>
      if h : l = l0 then p.1 else p.2 ⟨l, h⟩)
    by_cases h : l = l0
    · simp only [h, ↓reduceDIte]
      exact measurable_fst
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply (⟨l, h⟩ : {l : L // l ≠ l0})).comp measurable_snd

/-- `piSplitAtLink l0` pushes `su2HaarOnSU2 × ∏_{l ≠ l0} su2HaarOnSU2` to `prodHaar L su2HaarOnSU2`. -/
private lemma map_piSplitAtLink_symm [Fintype L] [DecidableEq L]
    (l0 : L) (μH : Measure SU2) [IsProbabilityMeasure μH] :
    Measure.map (piSplitAtLink l0).symm
      (μH.prod (Measure.pi (fun _ : {l : L // l ≠ l0} => μH))) =
      prodHaar L μH := by
  unfold prodHaar
  symm
  refine Measure.pi_eq fun t ht => ?_
  rw [Measure.map_apply (piSplitAtLink l0).symm.measurable (MeasurableSet.univ_pi ht)]
  have hpre :
      (piSplitAtLink l0).symm ⁻¹' Set.univ.pi t =
        t l0 ×ˢ Set.univ.pi (fun l : {l : L // l ≠ l0} => t l.1) := by
    ext ⟨u, v⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
      piSplitAtLink]
    constructor
    · intro h
      refine ⟨by simpa using h l0, fun l => ?_⟩
      simpa [l.2] using h l.1
    · rintro ⟨h0, hv⟩ l
      by_cases h : l = l0
      · subst h; simpa using h0
      · simpa [h] using hv ⟨l, h⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun l : L => μH (t l)) (Finset.mem_univ l0)]
  congr 1
  refine Finset.prod_bij (fun (l : {l : L // l ≠ l0}) _ => l.1) ?_ ?_ ?_ ?_
  · intro l _; exact Finset.mem_erase.mpr ⟨l.2, Finset.mem_univ l.1⟩
  · intro a _ b _ hab; exact Subtype.ext hab
  · intro l hl
    rcases Finset.mem_erase.mp hl with ⟨hne, _⟩
    exact ⟨⟨l, hne⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

/-- Complementary 3-link product `rest(v)` for a plaquette `p` containing `l0` once. -/
private def plaqRestOnOtherLinks [DecidableEq L] (l0 : L) (p : Plaq src dst)
    (v : {l : L // l ≠ l0} → SU2) : SU2 :=
  let U : L → SU2 := (piSplitAtLink l0).symm (SU2.one, v)
  if p.e1.link = l0 then
    let rest := SU2.mul (p.e2.eval U) (SU2.mul (p.e3.eval U) (p.e4.eval U))
    if p.e1.dir then rest else SU2.inv rest
  else if p.e2.link = l0 then
    let rest := SU2.mul (p.e3.eval U) (SU2.mul (p.e4.eval U) (p.e1.eval U))
    if p.e2.dir then rest else SU2.inv rest
  else if p.e3.link = l0 then
    let rest := SU2.mul (p.e4.eval U) (SU2.mul (p.e1.eval U) (p.e2.eval U))
    if p.e3.dir then rest else SU2.inv rest
  else
    let rest := SU2.mul (p.e1.eval U) (SU2.mul (p.e2.eval U) (p.e3.eval U))
    if p.e4.dir then rest else SU2.inv rest

private lemma eval_piSplitAtLink_eq_of_ne [DecidableEq L]
    (l0 : L) (u : SU2) (v : {l : L // l ≠ l0} → SU2)
    (e : OrientedLink src dst) (hne : e.link ≠ l0) :
    e.eval ((piSplitAtLink l0).symm (u, v)) =
      e.eval ((piSplitAtLink l0).symm (SU2.one, v)) := by
  unfold OrientedLink.eval
  simp [piSplitAtLink, hne]

private lemma piSplitAtLink_symm_self [DecidableEq L]
    (l0 : L) (u : SU2) (v : {l : L // l ≠ l0} → SU2) :
    (piSplitAtLink l0).symm (u, v) l0 = u := by
  simp [piSplitAtLink]

private lemma halfTr_plaqHolonomy_piSplitAtLink [DecidableEq L]
    (l0 : L) (p : Plaq src dst) (honce : PlaqContainsOnce l0 p)
    (u : SU2) (v : {l : L // l ≠ l0} → SU2) :
    SU2.halfTr (plaqHolonomy ((piSplitAtLink l0).symm (u, v)) p) =
      SU2.halfTr (SU2.mul u (plaqRestOnOtherLinks l0 p v)) := by
  have hinv_case : ∀ a b : SU2, SU2.halfTr (SU2.mul (SU2.inv a) b) =
      SU2.halfTr (SU2.mul a (SU2.inv b)) := fun a b => by
    rw [← SU2.halfTr_inv, SU2.inv_mul_rev, SU2.inv_inv, SU2.halfTr_mul_comm]
  unfold plaqHolonomy plaqRestOnOtherLinks
  rcases honce with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · simp only [h1, ↓reduceIte]
    rw [eval_piSplitAtLink_eq_of_ne l0 u v p.e2 h2,
        eval_piSplitAtLink_eq_of_ne l0 u v p.e3 h3,
        eval_piSplitAtLink_eq_of_ne l0 u v p.e4 h4]
    unfold OrientedLink.eval
    rw [h1, piSplitAtLink_symm_self]
    cases p.e1.dir
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hinv_case _ _
    · simp only [↓reduceIte]
  · simp only [h1, h2, ↓reduceIte]
    have hcyc : ∀ a b c d : SU2,
        SU2.halfTr (SU2.mul a (SU2.mul b (SU2.mul c d))) =
          SU2.halfTr (SU2.mul b (SU2.mul c (SU2.mul d a))) := fun a b c d => by
      rw [SU2.halfTr_mul_comm]; simp only [SU2.mul_assoc]
    rw [hcyc,
        eval_piSplitAtLink_eq_of_ne l0 u v p.e1 h1,
        eval_piSplitAtLink_eq_of_ne l0 u v p.e3 h3,
        eval_piSplitAtLink_eq_of_ne l0 u v p.e4 h4]
    unfold OrientedLink.eval
    rw [h2, piSplitAtLink_symm_self]
    cases p.e2.dir
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hinv_case _ _
    · simp only [↓reduceIte]
  · simp only [h1, h2, h3, ↓reduceIte]
    have hcyc : ∀ a b c d : SU2,
        SU2.halfTr (SU2.mul a (SU2.mul b (SU2.mul c d))) =
          SU2.halfTr (SU2.mul c (SU2.mul d (SU2.mul a b))) := fun a b c d => by
      rw [← SU2.mul_assoc a b, SU2.halfTr_mul_comm, SU2.mul_assoc]
    rw [hcyc,
        eval_piSplitAtLink_eq_of_ne l0 u v p.e1 h1,
        eval_piSplitAtLink_eq_of_ne l0 u v p.e2 h2,
        eval_piSplitAtLink_eq_of_ne l0 u v p.e4 h4]
    unfold OrientedLink.eval
    rw [h3, piSplitAtLink_symm_self]
    cases p.e3.dir
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hinv_case _ _
    · simp only [↓reduceIte]
  · simp only [h1, h2, h3, ↓reduceIte]
    have hcyc : ∀ a b c d : SU2,
        SU2.halfTr (SU2.mul a (SU2.mul b (SU2.mul c d))) =
          SU2.halfTr (SU2.mul d (SU2.mul a (SU2.mul b c))) := fun a b c d => by
      rw [← SU2.mul_assoc, ← SU2.mul_assoc, SU2.halfTr_mul_comm]
      simp only [SU2.mul_assoc]
    rw [hcyc,
        eval_piSplitAtLink_eq_of_ne l0 u v p.e1 h1,
        eval_piSplitAtLink_eq_of_ne l0 u v p.e2 h2,
        eval_piSplitAtLink_eq_of_ne l0 u v p.e3 h3]
    unfold OrientedLink.eval
    rw [h4, piSplitAtLink_symm_self]
    cases p.e4.dir
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hinv_case _ _
    · simp only [↓reduceIte]

/-- Independence of `wilsonWeight β P_rest` from the single link variable `u` at `l0`. -/
private lemma wilsonWeight_piSplitAtLink_eq_of_disjoint [DecidableEq L]
    (β : ℝ) (l0 : L) (P_rest : Finset (Plaq src dst))
    (hrest : ∀ q ∈ P_rest, PlaqDisjointLink l0 q)
    (u : SU2) (v : {l : L // l ≠ l0} → SU2) :
    wilsonWeight β P_rest ((piSplitAtLink l0).symm (u, v)) =
      wilsonWeight β P_rest ((piSplitAtLink l0).symm (SU2.one, v)) := by
  unfold wilsonWeight wilsonAction
  congr 2
  refine Finset.sum_congr rfl fun q hq => ?_
  rcases hrest q hq with ⟨h1, h2, h3, h4⟩
  unfold plaqHolonomy
  rw [eval_piSplitAtLink_eq_of_ne l0 u v q.e1 h1,
      eval_piSplitAtLink_eq_of_ne l0 u v q.e2 h2,
      eval_piSplitAtLink_eq_of_ne l0 u v q.e3 h3,
      eval_piSplitAtLink_eq_of_ne l0 u v q.e4 h4]

/-- Exact single-link Haar centered second moment:
    `∫ u, (SU2.halfTr u - c)² ∂su2HaarOnSU2 = 1 / 4 + c²`. -/
theorem su2HaarOnSU2_halfTr_centered_sq_eq (c : ℝ) :
    ∫ u, (SU2.halfTr u - c) ^ 2 ∂su2HaarOnSU2 = 1 / 4 + c ^ 2 := by
  have hf_cont : Continuous (fun x : ℝ => (x - c) ^ 2) := by fun_prop
  rw [su2HaarOnSU2_integral_halfTr_eq_semicircle hf_cont]
  have hnorm : (2 / Real.pi) * s3Moment 0 0 = 1 := by
    have h := su2HaarOnSU2_integral_halfTr_eq_semicircle (f := fun _ => (1 : ℝ)) continuous_const
    simp only [integral_const, smul_eq_mul, mul_one, one_mul, probReal_univ] at h
    have hs3 : s3Moment 0 0 = ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) := by
      simp [s3Moment, s3Weight]
    rw [hs3]
    exact h.symm
  have hexp :
      ∫ x in (-1 : ℝ)..1, (x - c) ^ 2 * Real.sqrt (1 - x ^ 2) =
        s3Moment 0 2 - 2 * c * s3Moment 0 1 + c ^ 2 * s3Moment 0 0 := by
    have h0 := (s3Moment_integrable 0 0 (-1) 1).const_mul (c ^ 2)
    have h1 := (s3Moment_integrable 0 1 (-1) 1).const_mul (2 * c)
    have h2 := s3Moment_integrable 0 2 (-1) 1
    have hpt :
        (fun x : ℝ => (x - c) ^ 2 * Real.sqrt (1 - x ^ 2)) =
          fun x => (x ^ 2 * s3Weight 0 x - (2 * c) * (x ^ 1 * s3Weight 0 x)) +
            c ^ 2 * (x ^ 0 * s3Weight 0 x) := by
      funext x
      simp only [s3Weight, zero_mul, Real.exp_zero, one_mul]
      ring
    rw [hpt,
        intervalIntegral.integral_add (h2.sub h1) h0,
        intervalIntegral.integral_sub h2 h1,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rfl
  rw [hexp]
  have hm1 : s3Moment 0 1 = 0 := s3Moment_zero_odd_eq_zero 0
  have hm2 : s3Moment 0 2 = (1 / 4 : ℝ) * s3Moment 0 0 := by
    have h := s3Moment_zero_even_rec 0
    norm_num at h
    linarith
  rw [hm1, hm2]
  linear_combination (1 / 4 + c ^ 2) * hnorm

/-- Exact product-Haar conditional factorization of `(halfTr (U_p) - c)² * wilsonWeight β P_rest`
    when link `l0` occurs once in `p` and zero times in `P_rest`. -/
theorem prodHaar_plaq_centered_sq_mul_disjointWeight_eq [Fintype L] [DecidableEq L]
    (β : ℝ) (l0 : L) (p : Plaq src dst) (honce : PlaqContainsOnce l0 p)
    (P_rest : Finset (Plaq src dst)) (hrest : ∀ q ∈ P_rest, PlaqDisjointLink l0 q)
    (c : ℝ) :
    ∫ U : L → SU2, (SU2.halfTr (plaqHolonomy U p) - c) ^ 2 * wilsonWeight β P_rest U
        ∂(prodHaar L su2HaarOnSU2) =
      (1 / 4 + c ^ 2) * wilsonZ (prodHaar L su2HaarOnSU2) β P_rest := by
  let e := piSplitAtLink (L := L) l0
  let μ_rest : Measure ({l : L // l ≠ l0} → SU2) :=
    Measure.pi (fun _ : {l : L // l ≠ l0} => su2HaarOnSU2)
  let F : (L → SU2) → ℝ :=
    fun U => (SU2.halfTr (plaqHolonomy U p) - c) ^ 2 * wilsonWeight β P_rest U
  have hF_meas : Measurable F :=
    (((SU2.measurable_halfTr.comp (measurable_plaqHolonomy p)).sub measurable_const).pow_const 2).mul
      (measurable_wilsonWeight β P_rest)
  have hF_bound : ∀ U : L → SU2, ‖F U‖ ≤ (1 + |c|) ^ 2 * Real.exp (|β| * (P_rest.card : ℝ)) := by
    intro U
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (wilsonWeight_pos β P_rest U)]
    have h1 : |SU2.halfTr (plaqHolonomy U p) - c| ≤ 1 + |c| :=
      (abs_sub _ _).trans (by linarith [SU2.abs_halfTr_le_one (plaqHolonomy U p)])
    have hsq : (SU2.halfTr (plaqHolonomy U p) - c) ^ 2 ≤ (1 + |c|) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact mul_le_mul hsq (wilsonWeight_pos_and_bounded β P_rest U).2
      (wilsonWeight_pos β P_rest U).le (sq_nonneg _)
  have hInt_F_prod : Integrable (fun uv : SU2 × ({l : L // l ≠ l0} → SU2) => F (e.symm uv))
      (su2HaarOnSU2.prod μ_rest) :=
    Integrable.of_bound (hF_meas.comp e.symm.measurable).aestronglyMeasurable
      ((1 + |c|) ^ 2 * Real.exp (|β| * (P_rest.card : ℝ)))
      (Filter.Eventually.of_forall fun uv => hF_bound (e.symm uv))
  have hInt_W_prod : Integrable
      (fun uv : SU2 × ({l : L // l ≠ l0} → SU2) => wilsonWeight β P_rest (e.symm uv))
      (su2HaarOnSU2.prod μ_rest) :=
    Integrable.of_bound ((measurable_wilsonWeight β P_rest).comp e.symm.measurable).aestronglyMeasurable
      (Real.exp (|β| * (P_rest.card : ℝ)))
      (Filter.Eventually.of_forall fun uv => by
        rw [Real.norm_eq_abs, abs_of_pos (wilsonWeight_pos β P_rest (e.symm uv))]
        exact (wilsonWeight_pos_and_bounded β P_rest (e.symm uv)).2)
  have hLHS :
      ∫ U, F U ∂(prodHaar L su2HaarOnSU2) =
        (1 / 4 + c ^ 2) *
          ∫ v, wilsonWeight β P_rest (e.symm (SU2.one, v)) ∂μ_rest := by
    rw [← map_piSplitAtLink_symm l0 su2HaarOnSU2,
        integral_map e.symm.measurable.aemeasurable hF_meas.aestronglyMeasurable,
        integral_prod_symm _ hInt_F_prod]
    have hinner : ∀ v : {l : L // l ≠ l0} → SU2,
        ∫ u, F (e.symm (u, v)) ∂su2HaarOnSU2 =
          (1 / 4 + c ^ 2) * wilsonWeight β P_rest (e.symm (SU2.one, v)) := by
      intro v
      let w : SU2 := plaqRestOnOtherLinks l0 p v
      have hpt :
          (fun u : SU2 => F (e.symm (u, v))) =
            fun u => (SU2.halfTr (SU2.mul u w) - c) ^ 2 *
              wilsonWeight β P_rest (e.symm (SU2.one, v)) := by
        funext u
        simp only [F]
        rw [halfTr_plaqHolonomy_piSplitAtLink l0 p honce u v,
            wilsonWeight_piSplitAtLink_eq_of_disjoint β l0 P_rest hrest u v]
      rw [hpt, integral_mul_const]
      have hright :
          ∫ u, (SU2.halfTr (SU2.mul u w) - c) ^ 2 ∂su2HaarOnSU2 =
            ∫ u, (SU2.halfTr u - c) ^ 2 ∂su2HaarOnSU2 := by
        have hg_meas : Measurable (fun u : SU2 => (SU2.halfTr u - c) ^ 2) :=
          (SU2.measurable_halfTr.sub measurable_const).pow_const 2
        conv_rhs => rw [← su2HaarOnSU2_mul_right_invariant w]
        exact (integral_map (measurable_mul_right w).aemeasurable hg_meas.aestronglyMeasurable).symm
      rw [hright, su2HaarOnSU2_halfTr_centered_sq_eq c]
    simp_rw [hinner]
    rw [integral_const_mul]
  have hRHS :
      wilsonZ (prodHaar L su2HaarOnSU2) β P_rest =
        ∫ v, wilsonWeight β P_rest (e.symm (SU2.one, v)) ∂μ_rest := by
    unfold wilsonZ
    rw [← map_piSplitAtLink_symm l0 su2HaarOnSU2,
        integral_map e.symm.measurable.aemeasurable (measurable_wilsonWeight β P_rest).aestronglyMeasurable,
        integral_prod_symm _ hInt_W_prod]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    have hpt :
        (fun u : SU2 => wilsonWeight β P_rest (e.symm (u, v))) =
          fun _ => wilsonWeight β P_rest (e.symm (SU2.one, v)) := by
      funext u
      exact wilsonWeight_piSplitAtLink_eq_of_disjoint β l0 P_rest hrest u v
    rw [hpt, integral_const, probReal_univ, one_smul]
  rw [hLHS, hRHS]

/-- Integrability of `(halfTr (U_p) - c)² * wilsonWeight β P U` under `prodHaar`. -/
private lemma integrable_centered_sq_mul_wilsonWeight [Fintype L]
    (β : ℝ) (P : Finset (Plaq src dst)) (p : Plaq src dst) (c : ℝ) :
    Integrable (fun U : L → SU2 => (SU2.halfTr (plaqHolonomy U p) - c) ^ 2 * wilsonWeight β P U)
      (prodHaar L su2HaarOnSU2) := by
  have hmeas : Measurable (fun U : L → SU2 =>
      (SU2.halfTr (plaqHolonomy U p) - c) ^ 2 * wilsonWeight β P U) :=
    (((SU2.measurable_halfTr.comp (measurable_plaqHolonomy p)).sub measurable_const).pow_const 2).mul
      (measurable_wilsonWeight β P)
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    ((1 + |c|) ^ 2 * Real.exp (|β| * (P.card : ℝ))) (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (wilsonWeight_pos β P U)]
  have h1 : |SU2.halfTr (plaqHolonomy U p) - c| ≤ 1 + |c| :=
    (abs_sub _ _).trans (by linarith [SU2.abs_halfTr_le_one (plaqHolonomy U p)])
  have hsq : (SU2.halfTr (plaqHolonomy U p) - c) ^ 2 ≤ (1 + |c|) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  exact mul_le_mul hsq (wilsonWeight_pos_and_bounded β P U).2
    (wilsonWeight_pos β P U).le (sq_nonneg _)

/-- **Volume-Uniform All-Coupling Variance Lower Bound (Intrinsic Incident-Plaquette Form):**
    For EVERY finite lattice `lat`, EVERY plaquette set `P`, EVERY real coupling `β : ℝ`,
    and EVERY simple plaquette `p` containing link `l0` once (`PlaqContainsOnce l0 p`),
    the external weight `wilsonWeight β (disjointPlaqs l0 P)` cancels completely between
    numerator and denominator, yielding:
    `(1 / 4 : ℝ) * Real.exp (-2 * |β| * ((incidentPlaqs l0 P).card : ℝ)) ≤ wilsonPlaqCov lat β P p p`.
    Zero dependence on `|disjointPlaqs l0 P|` or total lattice volume `|Λ|`! -/
theorem wilsonPlaqCov_self_ge_incident_card_exp (lat : FiniteLattice) (β : ℝ)
    (P : Finset (Plaq lat.src lat.dst)) (p : Plaq lat.src lat.dst)
    (l0 : lat.L) (honce : PlaqContainsOnce l0 p) :
    letI := lat.decEqL
    (1 / 4 : ℝ) * Real.exp (-2 * |β| * ((incidentPlaqs l0 P).card : ℝ)) ≤
      wilsonPlaqCov lat β P p p := by
  letI := lat.fintypeL
  letI := lat.decEqL
  set μ := prodHaar lat.L su2HaarOnSU2
  set P_inc := incidentPlaqs l0 P
  set P_rest := disjointPlaqs l0 P
  set m := wilsonExpect μ β P (fun U => SU2.halfTr (plaqHolonomy U p))
  have hrest : ∀ q ∈ P_rest, PlaqDisjointLink l0 q := fun q hq => (Finset.mem_filter.mp hq).2
  have hZpos : 0 < wilsonZ μ β P := wilsonZ_pos μ β P
  have hZrest_pos : 0 < wilsonZ μ β P_rest := wilsonZ_pos μ β P_rest
  -- Step 1: Upper bound on denominator `wilsonZ μ β P ≤ exp(|β| * |P_inc|) * wilsonZ μ β P_rest`.
  have hZ_upper : wilsonZ μ β P ≤ Real.exp (|β| * (P_inc.card : ℝ)) * wilsonZ μ β P_rest := by
    unfold wilsonZ
    rw [← integral_const_mul]
    refine integral_mono (integrable_wilsonWeight μ β P)
      ((integrable_wilsonWeight μ β P_rest).const_mul _) fun U => ?_
    rw [wilsonWeight_eq_incident_mul_disjoint β l0 P U]
    exact mul_le_mul_of_nonneg_right (wilsonWeight_pos_and_bounded β P_inc U).2
      (wilsonWeight_pos β P_rest U).le
  have hZ_rel : Real.exp (-|β| * (P_inc.card : ℝ)) * wilsonZ μ β P ≤ wilsonZ μ β P_rest := by
    have hmul := mul_le_mul_of_nonneg_left hZ_upper (Real.exp_pos (-|β| * (P_inc.card : ℝ))).le
    have hexp_cancel :
        Real.exp (-|β| * (P_inc.card : ℝ)) * Real.exp (|β| * (P_inc.card : ℝ)) = 1 := by
      rw [← Real.exp_add]
      have h0 : -|β| * (P_inc.card : ℝ) + |β| * (P_inc.card : ℝ) = 0 := by ring
      rw [h0, Real.exp_zero]
    linarith [show Real.exp (-|β| * (P_inc.card : ℝ)) *
        (Real.exp (|β| * (P_inc.card : ℝ)) * wilsonZ μ β P_rest) = wilsonZ μ β P_rest by
      rw [← mul_assoc, hexp_cancel, one_mul]]
  -- Step 2: Lower bound on numerator via exact single-link disintegration on `P_rest`.
  have hNum_lower :
      (1 / 4 : ℝ) * Real.exp (-|β| * (P_inc.card : ℝ)) * wilsonZ μ β P_rest ≤
        ∫ U, (SU2.halfTr (plaqHolonomy U p) - m) ^ 2 * wilsonWeight β P U ∂μ := by
    have hstep1 :
        Real.exp (-|β| * (P_inc.card : ℝ)) *
          ∫ U, (SU2.halfTr (plaqHolonomy U p) - m) ^ 2 * wilsonWeight β P_rest U ∂μ ≤
        ∫ U, (SU2.halfTr (plaqHolonomy U p) - m) ^ 2 * wilsonWeight β P U ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono
        ((integrable_centered_sq_mul_wilsonWeight β P_rest p m).const_mul _)
        (integrable_centered_sq_mul_wilsonWeight β P p m) fun U => ?_
      rw [wilsonWeight_eq_incident_mul_disjoint β l0 P U]
      have hlo := (wilsonWeight_pos_and_bounded β P_inc U).1
      have hnn : 0 ≤ (SU2.halfTr (plaqHolonomy U p) - m) ^ 2 * wilsonWeight β P_rest U :=
        mul_nonneg (sq_nonneg _) (wilsonWeight_pos β P_rest U).le
      have hmul := mul_le_mul_of_nonneg_right hlo hnn
      linarith [show (SU2.halfTr (plaqHolonomy U p) - m) ^ 2 *
          (wilsonWeight β P_inc U * wilsonWeight β P_rest U) =
          wilsonWeight β P_inc U *
            ((SU2.halfTr (plaqHolonomy U p) - m) ^ 2 * wilsonWeight β P_rest U) by ring]
    rw [prodHaar_plaq_centered_sq_mul_disjointWeight_eq β l0 p honce P_rest hrest m] at hstep1
    have hq : (1 / 4 : ℝ) ≤ 1 / 4 + m ^ 2 := by linarith [sq_nonneg m]
    have hfactor :
        (1 / 4 : ℝ) * Real.exp (-|β| * (P_inc.card : ℝ)) * wilsonZ μ β P_rest ≤
          Real.exp (-|β| * (P_inc.card : ℝ)) * ((1 / 4 + m ^ 2) * wilsonZ μ β P_rest) := by
      have h1 : (1 / 4 : ℝ) * (Real.exp (-|β| * (P_inc.card : ℝ)) * wilsonZ μ β P_rest) ≤
          (1 / 4 + m ^ 2) * (Real.exp (-|β| * (P_inc.card : ℝ)) * wilsonZ μ β P_rest) :=
        mul_le_mul_of_nonneg_right hq (mul_pos (Real.exp_pos _) hZrest_pos).le
      linarith
    exact hfactor.trans hstep1
  -- Step 3: Cancel `wilsonZ μ β P_rest` and divide by `wilsonZ μ β P > 0`.
  have hNum_vs_Z :
      (1 / 4 : ℝ) * Real.exp (-2 * |β| * (P_inc.card : ℝ)) * wilsonZ μ β P ≤
        ∫ U, (SU2.halfTr (plaqHolonomy U p) - m) ^ 2 * wilsonWeight β P U ∂μ := by
    have hcomb := mul_le_mul_of_nonneg_left hZ_rel
      (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) (Real.exp_pos (-|β| * (P_inc.card : ℝ)))).le
    have hexp2 :
        Real.exp (-|β| * (P_inc.card : ℝ)) * Real.exp (-|β| * (P_inc.card : ℝ)) =
          Real.exp (-2 * |β| * (P_inc.card : ℝ)) := by
      rw [← Real.exp_add]
      congr 1; ring
    have hrew :
        (1 / 4 : ℝ) * Real.exp (-|β| * (P_inc.card : ℝ)) *
            (Real.exp (-|β| * (P_inc.card : ℝ)) * wilsonZ μ β P) =
          (1 / 4 : ℝ) * Real.exp (-2 * |β| * (P_inc.card : ℝ)) * wilsonZ μ β P := by
      calc
        (1 / 4 : ℝ) * Real.exp (-|β| * (P_inc.card : ℝ)) *
            (Real.exp (-|β| * (P_inc.card : ℝ)) * wilsonZ μ β P)
          = (1 / 4 : ℝ) *
              (Real.exp (-|β| * (P_inc.card : ℝ)) * Real.exp (-|β| * (P_inc.card : ℝ))) *
              wilsonZ μ β P := by ring
        _ = (1 / 4 : ℝ) * Real.exp (-2 * |β| * (P_inc.card : ℝ)) * wilsonZ μ β P := by
            rw [hexp2]
    rw [hrew] at hcomb
    exact hcomb.trans hNum_lower
  rw [wilsonPlaqCov_self_eq_var]
  unfold wilsonExpect
  have hdiv := mul_le_mul_of_nonneg_left hNum_vs_Z (inv_pos.mpr hZpos).le
  have hcancel :
      (wilsonZ μ β P)⁻¹ *
          ((1 / 4 : ℝ) * Real.exp (-2 * |β| * (P_inc.card : ℝ)) * wilsonZ μ β P) =
        (1 / 4 : ℝ) * Real.exp (-2 * |β| * (P_inc.card : ℝ)) := by
    rw [mul_comm ((wilsonZ μ β P)⁻¹), mul_assoc, mul_inv_cancel₀ hZpos.ne', mul_one]
  rwa [hcancel] at hdiv

/-- **Theorem 1 (`wilsonPlaqCov_self_ge_local_degree_exp` — Volume-Uniform All-Coupling
    Variance Lower Bound for Any Disjoint Split `P = P_inc ∪ P_rest`):**
    For EVERY finite lattice `lat`, EVERY real coupling `β : ℝ`, EVERY disjoint split
    `P = P_inc ∪ P_rest` where no plaquette in `P_rest` touches link `l0`
    (`∀ q ∈ P_rest, PlaqDisjointLink l0 q`), and EVERY simple plaquette `p` containing
    `l0` once (`PlaqContainsOnce l0 p`),
    `(1 / 4 : ℝ) * Real.exp (-2 * |β| * (P_inc.card : ℝ)) ≤ wilsonPlaqCov lat β P p p`. -/
theorem wilsonPlaqCov_self_ge_local_degree_exp (lat : FiniteLattice)
    [DecidableEq (Plaq lat.src lat.dst)] (β : ℝ)
    (P P_inc P_rest : Finset (Plaq lat.src lat.dst))
    (p : Plaq lat.src lat.dst) (l0 : lat.L)
    (honce : PlaqContainsOnce l0 p)
    (hunion : P = P_inc ∪ P_rest)
    (hrest : ∀ q ∈ P_rest, PlaqDisjointLink l0 q) :
    (1 / 4 : ℝ) * Real.exp (-2 * |β| * (P_inc.card : ℝ)) ≤ wilsonPlaqCov lat β P p p := by
  letI := lat.decEqL
  have hsub : incidentPlaqs l0 P ⊆ P_inc := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqP, hnotdisj⟩
    rw [hunion, Finset.mem_union] at hqP
    rcases hqP with hinc | hqrest
    · exact hinc
    · exact False.elim (hnotdisj (hrest q hqrest))
  have hcard : ((incidentPlaqs l0 P).card : ℝ) ≤ (P_inc.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hexp_le :
      Real.exp (-2 * |β| * (P_inc.card : ℝ)) ≤
        Real.exp (-2 * |β| * ((incidentPlaqs l0 P).card : ℝ)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [abs_nonneg β]
  have h1 :
      (1 / 4 : ℝ) * Real.exp (-2 * |β| * (P_inc.card : ℝ)) ≤
        (1 / 4 : ℝ) * Real.exp (-2 * |β| * ((incidentPlaqs l0 P).card : ℝ)) :=
    mul_le_mul_of_nonneg_left hexp_le (by norm_num)
  exact h1.trans (wilsonPlaqCov_self_ge_incident_card_exp lat β P p l0 honce)

/-- **Theorem 2 (`wilsonPlaqCov_4d_volume_uniform_lower_bound`):**
    On ANY 4D hypercubic lattice (or any finite lattice where link `l0` touches at most
    `6` plaquettes in `P`, i.e., `(incidentPlaqs l0 P).card ≤ 6`), the physical `SU(2)`
    Wilson connected plaquette variance satisfies the **exact volume-uniform lower bound**
    `(1 / 4 : ℝ) * Real.exp (-12 * |β|) ≤ wilsonPlaqCov lat β P p p`
    for EVERY finite volume `|Λ|` and EVERY real coupling `β : ℝ`! -/
theorem wilsonPlaqCov_4d_volume_uniform_lower_bound (lat : FiniteLattice) (β : ℝ)
    (P : Finset (Plaq lat.src lat.dst)) (p : Plaq lat.src lat.dst)
    (l0 : lat.L) (honce : PlaqContainsOnce l0 p)
    (hdeg : letI := lat.decEqL; (incidentPlaqs l0 P).card ≤ 6) :
    (1 / 4 : ℝ) * Real.exp (-12 * |β|) ≤ wilsonPlaqCov lat β P p p := by
  letI := lat.decEqL
  have hcard : ((incidentPlaqs l0 P).card : ℝ) ≤ 6 := by exact_mod_cast hdeg
  have hexp_le :
      Real.exp (-12 * |β|) ≤ Real.exp (-2 * |β| * ((incidentPlaqs l0 P).card : ℝ)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [abs_nonneg β]
  have h1 :
      (1 / 4 : ℝ) * Real.exp (-12 * |β|) ≤
        (1 / 4 : ℝ) * Real.exp (-2 * |β| * ((incidentPlaqs l0 P).card : ℝ)) :=
    mul_le_mul_of_nonneg_left hexp_le (by norm_num)
  exact h1.trans (wilsonPlaqCov_self_ge_incident_card_exp lat β P p l0 honce)

/-- Corollary: `wilsonPlaqCov_4d_volume_uniform_lower_bound` stated for an explicit
    disjoint split `P = P_inc ∪ P_rest` with `P_inc.card ≤ 6`. -/
theorem wilsonPlaqCov_4d_volume_uniform_lower_bound_of_split (lat : FiniteLattice)
    [DecidableEq (Plaq lat.src lat.dst)] (β : ℝ)
    (P P_inc P_rest : Finset (Plaq lat.src lat.dst))
    (p : Plaq lat.src lat.dst) (l0 : lat.L)
    (honce : PlaqContainsOnce l0 p)
    (hunion : P = P_inc ∪ P_rest)
    (hrest : ∀ q ∈ P_rest, PlaqDisjointLink l0 q)
    (hdeg : P_inc.card ≤ 6) :
    (1 / 4 : ℝ) * Real.exp (-12 * |β|) ≤ wilsonPlaqCov lat β P p p := by
  have hcard : (P_inc.card : ℝ) ≤ 6 := by exact_mod_cast hdeg
  have hexp_le :
      Real.exp (-12 * |β|) ≤ Real.exp (-2 * |β| * (P_inc.card : ℝ)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [abs_nonneg β]
  have h1 :
      (1 / 4 : ℝ) * Real.exp (-12 * |β|) ≤
        (1 / 4 : ℝ) * Real.exp (-2 * |β| * (P_inc.card : ℝ)) :=
    mul_le_mul_of_nonneg_left hexp_le (by norm_num)
  exact h1.trans (wilsonPlaqCov_self_ge_local_degree_exp lat β P P_inc P_rest p l0 honce hunion hrest)

end SingleLinkDisintegration

-- ============================================================================
-- Section 2: Unconditional Strict Positivity of Infinite-Volume 4D `SU(2)`
--            Plaquette Variance and Excited-Sector Spectral Weight at All `β : ℝ`
-- ============================================================================

section InfiniteVolumeVarianceAndSpectralWeight

/-- **Theorem 3 (`infinite_vol_wilson_plaq_var_pos_all_beta`):**
    For EVERY real coupling `β : ℝ` and ANY infinite-volume thermodynamic limit `ω_β`
    along a strictly increasing subsequence `φ : ℕ → ℕ` of finite-volume 4D lattices
    `lat : ℕ → FiniteLattice`: if observables `i_p` and `i_p2` represent a simple
    plaquette half-trace `SU2.halfTr (plaqHolonomy U p_n)` and its square
    `(SU2.halfTr (plaqHolonomy U p_n)) ^ 2` for all sufficiently large volumes `n ≥ N₀`
    with local 4D link coordination `(incidentPlaqs l0_n (lat n).plaqs).card ≤ 6`, then:
    (1) `(1 / 4 : ℝ) * Real.exp (-12 * |β|) ≤ ω_β i_p2 - (ω_β i_p) ^ 2`, and
    (2) `0 < ω_β i_p2 - (ω_β i_p) ^ 2` unconditionally at EVERY `β : ℝ`! -/
theorem infinite_vol_wilson_plaq_var_pos_all_beta
    {ι : Type*}
    (lat : ℕ → FiniteLattice)
    (obs : ι → (∀ n : ℕ, ((lat n).L → SU2) → ℝ))
    (β : ℝ)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {ω_β : ι → ℝ}
    (hConv : ∀ i, Tendsto (fun k => finiteVolWilsonExpect (lat (φ k)) β (obs i (φ k)))
      atTop (nhds (ω_β i)))
    (i_p i_p2 : ι) {N₀ : ℕ}
    (hPlaq : ∀ n, N₀ ≤ n →
      ∃ (p : Plaq (lat n).src (lat n).dst) (l0 : (lat n).L),
        PlaqContainsOnce l0 p ∧
        (letI := (lat n).decEqL; (incidentPlaqs l0 (lat n).plaqs).card ≤ 6) ∧
        (∀ U, obs i_p n U = SU2.halfTr (plaqHolonomy U p)) ∧
        (∀ U, obs i_p2 n U = (SU2.halfTr (plaqHolonomy U p)) ^ 2)) :
    (1 / 4 : ℝ) * Real.exp (-12 * |β|) ≤ ω_β i_p2 - (ω_β i_p) ^ 2 ∧
      0 < ω_β i_p2 - (ω_β i_p) ^ 2 := by
  have hLim :
      Tendsto
        (fun k =>
          finiteVolWilsonExpect (lat (φ k)) β (obs i_p2 (φ k)) -
            (finiteVolWilsonExpect (lat (φ k)) β (obs i_p (φ k))) ^ 2)
        atTop (nhds (ω_β i_p2 - (ω_β i_p) ^ 2)) :=
    (hConv i_p2).sub ((hConv i_p).pow 2)
  have hEv : ∀ᶠ k in atTop,
      (1 / 4 : ℝ) * Real.exp (-12 * |β|) ≤
        finiteVolWilsonExpect (lat (φ k)) β (obs i_p2 (φ k)) -
          (finiteVolWilsonExpect (lat (φ k)) β (obs i_p (φ k))) ^ 2 := by
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun k hk => ?_⟩
    have hkn : N₀ ≤ φ k := hk.trans (hφ.id_le k)
    rcases hPlaq (φ k) hkn with ⟨p, l0, honce, hdeg, hp, hp2⟩
    have hbound := wilsonPlaqCov_4d_volume_uniform_lower_bound (lat (φ k)) β
      (lat (φ k)).plaqs p l0 honce hdeg
    have heq :
        finiteVolWilsonExpect (lat (φ k)) β (obs i_p2 (φ k)) -
          (finiteVolWilsonExpect (lat (φ k)) β (obs i_p (φ k))) ^ 2 =
        wilsonPlaqCov (lat (φ k)) β (lat (φ k)).plaqs p p := by
      have hfp : obs i_p (φ k) = fun U => SU2.halfTr (plaqHolonomy U p) := funext hp
      have hfp2 : obs i_p2 (φ k) =
          fun U => SU2.halfTr (plaqHolonomy U p) * SU2.halfTr (plaqHolonomy U p) := by
        funext U
        rw [hp2 U, sq]
      unfold finiteVolWilsonExpect wilsonPlaqCov
      rw [hfp, hfp2, sq]
    rwa [heq]
  have hge : (1 / 4 : ℝ) * Real.exp (-12 * |β|) ≤ ω_β i_p2 - (ω_β i_p) ^ 2 :=
    ge_of_tendsto hLim hEv
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) * Real.exp (-12 * |β|) := by positivity
  exact ⟨hge, lt_of_lt_of_le hpos hge⟩

/-- **Combined All-Coupling Thermodynamic Limit Extraction with Unconditional Strict
    Plaquette Variance Positivity:**
    Combines Tychonoff compactness (`wilson_all_beta_thermodynamic_limit_exists`) with
    Theorem 3 (`infinite_vol_wilson_plaq_var_pos_all_beta`) to construct an actual
    infinite-volume state `ω_β` with `ω_β i_p2 - (ω_β i_p)² ≥ (1/4) exp(-12 |β|) > 0`
    at EVERY real coupling `β : ℝ`. -/
theorem wilson_all_beta_thermodynamic_limit_with_uniform_plaq_var_pos
    {ι : Type*} [Countable ι]
    (lat : ℕ → FiniteLattice)
    (obs : ι → (∀ n : ℕ, ((lat n).L → SU2) → ℝ))
    (hMeas : ∀ i n, Measurable (obs i n))
    (hBound : ∀ i n U, |obs i n U| ≤ 1)
    (β : ℝ)
    (i_p i_p2 : ι) {N₀ : ℕ}
    (hPlaq : ∀ n, N₀ ≤ n →
      ∃ (p : Plaq (lat n).src (lat n).dst) (l0 : (lat n).L),
        PlaqContainsOnce l0 p ∧
        (letI := (lat n).decEqL; (incidentPlaqs l0 (lat n).plaqs).card ≤ 6) ∧
        (∀ U, obs i_p n U = SU2.halfTr (plaqHolonomy U p)) ∧
        (∀ U, obs i_p2 n U = (SU2.halfTr (plaqHolonomy U p)) ^ 2)) :
    ∃ (φ : ℕ → ℕ) (ω_β : ι → ℝ),
      StrictMono φ ∧
      (∀ i, |ω_β i| ≤ 1) ∧
      (∀ i, Tendsto (fun k => finiteVolWilsonExpect (lat (φ k)) β (obs i (φ k)))
        atTop (nhds (ω_β i))) ∧
      (1 / 4 : ℝ) * Real.exp (-12 * |β|) ≤ ω_β i_p2 - (ω_β i_p) ^ 2 ∧
      0 < ω_β i_p2 - (ω_β i_p) ^ 2 := by
  obtain ⟨φ, ω_β, hφ, hω_bound, hConv⟩ :=
    wilson_all_beta_thermodynamic_limit_exists lat obs hMeas hBound β
  obtain ⟨hge, hpos⟩ :=
    infinite_vol_wilson_plaq_var_pos_all_beta lat obs β hφ hConv i_p i_p2 hPlaq
  exact ⟨φ, ω_β, hφ, hω_bound, hConv, hge, hpos⟩

/-- **Infinite-Volume `OSHilbert` Excited-Sector Spectral Weight Lower Bound (All `β : ℝ`):**
    In the infinite-volume Osterwalder–Schrader Hilbert space
    `OSHilbert (continuumOSForm pair ω_β hSymm hRP)`, the vacuum-subtracted plaquette
    state `ψ_exc = Φ_p - ω_β(i_p) • Ω` is exactly orthogonal to the vacuum `Ω` and has
    total excited-sector spectral weight
    `‖ψ_exc‖² = ω_β i_p2 - (ω_β i_p)² ≥ (1 / 4) * Real.exp (-12 * |β|) > 0`
    at EVERY real coupling `β : ℝ`. -/
theorem infinite_vol_os_hilbert_excited_plaq_norm_sq_ge
    {ι : Type*} (pair : ι → ι → ι)
    (lat : ℕ → FiniteLattice)
    (obs : ι → (∀ n : ℕ, ((lat n).L → SU2) → ℝ))
    (β : ℝ)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {ω_β : ι → ℝ}
    (hConv : ∀ i, Tendsto (fun k => finiteVolWilsonExpect (lat (φ k)) β (obs i (φ k)))
      atTop (nhds (ω_β i)))
    (hSymm : ∀ n i j,
      finiteVolWilsonExpect (lat n) β (obs (pair i j) n) =
        finiteVolWilsonExpect (lat n) β (obs (pair j i) n))
    (hRP : ∀ n (s : Finset ι) (c : ι → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j *
        finiteVolWilsonExpect (lat n) β (obs (pair i j) n))
    (i_1 i_p i_p2 : ι) {N₁ N₀ : ℕ}
    (hOne : ∀ n, N₁ ≤ n → ∀ U, obs i_1 n U = 1)
    (hPair11 : pair i_1 i_1 = i_1)
    (hPairP1 : pair i_p i_1 = i_p)
    (hPairPP : pair i_p i_p = i_p2)
    (hPlaq : ∀ n, N₀ ≤ n →
      ∃ (p : Plaq (lat n).src (lat n).dst) (l0 : (lat n).L),
        PlaqContainsOnce l0 p ∧
        (letI := (lat n).decEqL; (incidentPlaqs l0 (lat n).plaqs).card ≤ 6) ∧
        (∀ U, obs i_p n U = SU2.halfTr (plaqHolonomy U p)) ∧
        (∀ U, obs i_p2 n U = (SU2.halfTr (plaqHolonomy U p)) ^ 2)) :
    let h := infinite_vol_reflection_positive pair lat obs β hConv hSymm hRP
    let F := continuumOSForm pair ω_β h.1 h.2
    let Ω := osToHilbert F (osMk F (Finsupp.single i_1 1))
    let Φ_p := osToHilbert F (osMk F (Finsupp.single i_p 1))
    let ψ_exc := Φ_p - ω_β i_p • Ω
    ⟪ψ_exc, Ω⟫ = 0 ∧
      (1 / 4 : ℝ) * Real.exp (-12 * |β|) ≤ ‖ψ_exc‖ ^ 2 ∧
      0 < ‖ψ_exc‖ ^ 2 := by
  dsimp only
  set h := infinite_vol_reflection_positive pair lat obs β hConv hSymm hRP
  set F := continuumOSForm pair ω_β h.1 h.2
  set Ω := osToHilbert F (osMk F (Finsupp.single i_1 1))
  set Φ_p := osToHilbert F (osMk F (Finsupp.single i_p 1))
  set ψ_exc := Φ_p - ω_β i_p • Ω
  have hω1 : ω_β i_1 = 1 := infinite_vol_normalization lat obs β hφ hConv i_1 hOne
  have hΩΩ : ⟪Ω, Ω⟫ = 1 := by
    have h11 := continuumOSHilbert_inner_single pair ω_β h.1 h.2 i_1 i_1
    rw [hPair11, hω1] at h11
    exact h11
  have hPΩ : ⟪Φ_p, Ω⟫ = ω_β i_p := by
    have hp1 := continuumOSHilbert_inner_single pair ω_β h.1 h.2 i_p i_1
    rw [hPairP1] at hp1
    exact hp1
  have hΩP : ⟪Ω, Φ_p⟫ = ω_β i_p := by
    rw [real_inner_comm, hPΩ]
  have hPP : ⟪Φ_p, Φ_p⟫ = ω_β i_p2 := by
    have hpp := continuumOSHilbert_inner_single pair ω_β h.1 h.2 i_p i_p
    rw [hPairPP] at hpp
    exact hpp
  have horth : ⟪ψ_exc, Ω⟫ = 0 := by
    simp only [ψ_exc, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hPΩ, hΩΩ]
    ring
  have hnorm_sq : ‖ψ_exc‖ ^ 2 = ω_β i_p2 - (ω_β i_p) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [ψ_exc, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hPP, hPΩ, hΩP, hΩΩ]
    ring
  obtain ⟨hge, hpos⟩ :=
    infinite_vol_wilson_plaq_var_pos_all_beta lat obs β hφ hConv i_p i_p2 hPlaq
  rw [hnorm_sq]
  exact ⟨horth, hge, hpos⟩

end InfiniteVolumeVarianceAndSpectralWeight

end MathIR.YM.SU2WilsonUniformVarianceAndSpectralWeight

-- ============================================================================
-- Kernel Axiom Audit (standard axioms only: propext, Classical.choice, Quot.sound)
-- ============================================================================

#print axioms MathIR.YM.SU2WilsonUniformVarianceAndSpectralWeight.prodHaar_plaq_centered_sq_mul_disjointWeight_eq
#print axioms MathIR.YM.SU2WilsonUniformVarianceAndSpectralWeight.wilsonPlaqCov_self_ge_incident_card_exp
#print axioms MathIR.YM.SU2WilsonUniformVarianceAndSpectralWeight.wilsonPlaqCov_self_ge_local_degree_exp
#print axioms MathIR.YM.SU2WilsonUniformVarianceAndSpectralWeight.wilsonPlaqCov_4d_volume_uniform_lower_bound
#print axioms MathIR.YM.SU2WilsonUniformVarianceAndSpectralWeight.wilsonPlaqCov_4d_volume_uniform_lower_bound_of_split
#print axioms MathIR.YM.SU2WilsonUniformVarianceAndSpectralWeight.infinite_vol_wilson_plaq_var_pos_all_beta
#print axioms MathIR.YM.SU2WilsonUniformVarianceAndSpectralWeight.wilson_all_beta_thermodynamic_limit_with_uniform_plaq_var_pos
#print axioms MathIR.YM.SU2WilsonUniformVarianceAndSpectralWeight.infinite_vol_os_hilbert_excited_plaq_norm_sq_ge
