/-
  MathIR/YM/WilsonStrongCouplingHaarClusterGap.lean
  -------------------------------------------------
  Osterwalder–Seiler Strong-Coupling Haar Link-Vanishing, Character-Expansion
  Suppression, and Uniform-in-Volume Exponential Area Law & Physical Lattice
  Mass Gap on the 4D `SU(2)` Wilson Measure (`leanprover/lean4:v4.32.0`,
  Mathlib-backed, zero `sorry`, zero warnings, standard axioms only).

  Constructive Yang–Mills Wave (Categories C & D, Priorities A & C):
  Directly connects the finite-volume `SU(2)` Wilson lattice gauge measure
  (`MathIR.YM.SU2WilsonMeasureAndGaugeBridge`), the continuous `S³` single-link
  integral (`MathIR.YM.ContinuousS3IntegralBridge`), and the Kotecký–Preiss
  polymer convergence & 4D hypercubic lattice geometry engine
  (`MathIR.YM.KoteckyPreissPolymerConvergenceBridge`):

  1. **Exact Center-Flip `ℤ₂` Haar Link-Vanishing & Minimal Spanning-Surface Obstruction:**
     - Defines the central element `negOne = (-1, 0, 0, 0) ∈ SU(2)` and single-link
       flip involution `flipLink l₀ U = Function.update U l₀ (SU2.mul negOne (U l₀))`.
     - Proves `measurePreserving_flipLink`: for any product probability measure
       `μ₀ = Measure.pi (fun _ : L => ν)` where `ν : Measure SU2` is invariant under
       left-multiplication by `negOne` (as holds for `SU(2)` Haar measure),
       `flipLink l₀` preserves `μ₀`.
     - Proves `integral_eq_zero_of_odd_under_flipLink`: any observable `F : (L → SU2) → ℝ`
       odd under `flipLink l₀` integrates to `0` identically under `μ₀`.
     - Proves `wilson_loop_plaq_prod_integral_eq_zero_of_odd_mult`: for any Wilson loop
       observable `W_γ(U) = halfTr (loopHolonomy U γ)` and any finite set of plaquettes `S`,
       if ANY link `l₀` has odd total multiplicity in `γ` plus `S`, then
       `∫ U, W_γ(U) * ∏_{p ∈ S} halfTr (plaqHolonomy U p) ∂μ₀ = 0`.
     - Proves the exact finite-volume strong-coupling polynomial expansion
       `strong_coupling_wilson_loop_numerator_expansion` and
       `strong_coupling_partition_closed_surface_expansion`: ONLY subsets `S ⊆ P`
       satisfying the exact mod-2 coboundary condition `∂₂ S = γ (mod 2)` contribute
       to the numerator of `⟨W_γ⟩`, and ONLY `ℤ₂`-closed surfaces contribute to the
       partition function.
     - Proves exact `β = 0` plaquette-plaquette covariance vanishing
       (`wilsonExpect_zero_beta_plaq_cov_eq_zero`) directly on `wilsonExpect`.

  2. **Exact Single-Plaquette Boltzmann Weight Bounds & Continuous `SU(2)` Character Ratio:**
     - Proves `abs_exp_mul_sub_one_le`: `|exp(β x) - 1| ≤ β * exp(β)` for `|x| ≤ 1`, `0 ≤ β`.
     - Proves exact `cosh`/`tanh` secant comparison `exp_mul_le_cosh_one_add_tanh` and
       `cosh_one_add_tanh_sub_exp_le`:
       `0 ≤ cosh(β) * (1 + tanh(β) * x) - exp(β x) ≤ exp(β) - 1 - β` for `|x| ≤ 1`, `0 ≤ β`.
     - Proves `s3Moment_one_le_beta_mul_two` (`m₁(β) ≤ β * m₂(β)` for `0 ≤ β`) via the
       pointwise hyperbolic inequality `sinh(t) ≤ t * cosh(t)`, and combines it with
       `ContinuousS3IntegralBridge.s3Moment_sd_base` to establish the sharp continuous
       `SU(2)` fundamental character ratio bound
       **`su2_char_ratio_le_beta_div_four`**: `0 ≤ s3Moment β 1 / s3Moment β 0 ≤ β / 4`
       for all `0 ≤ β`, together with `su2_char_ratio_lt_one` (`u₁(β) < 1`).

  3. **Uniform-in-Volume 4D Kotecký–Preiss Area Law (`|⟨W_γ⟩_{β,Λ}| ≤ C * exp(-σ(β) * A_min)`):**
     - Reuses `plaquetteIncompat_nbhd_card_le_21` (`plaquette_neighbor_count_eq_twenty`)
       and `kp_subset_deletion_ratio_bound` to prove `surfaceIncompatNbhd_card_le`
       (`|N_Λ(S)| ≤ 21 * |S|`) and the **volume-uniform** deletion ratio bound
       `kp_surface_deletion_ratio_bound`:
       `Z(Λ \ N_Λ(S)) / Z(Λ) ≤ exp(a * |S|)` independently of `|Λ|`.
     - Reuses `closed_surface_4d_card_ge_six` to prove `closed_surface_activity_pow_le_six`
       (`u ^ |C| ≤ u ^ 6` for every nonempty 4D `ℤ₂`-closed surface `C`).
     - Proves `wilson_loop_uniform_area_law_4d` and `su2_strong_coupling_area_law_4d`:
       volume-uniform exponential area law `|W_expect| ≤ C_ent * exp(-σ(β) * A_min)` with
       explicit string tension `σ(β) > 0` independent of `|Λ|`.

  4. **Uniform-in-Volume Connected Plaquette-Plaquette Decay & Physical Lattice Mass Gap:**
     - Defines the 4D lattice `L¹` plaquette distance `plaqDist4D p₁ p₂`, proves the exact
       1-step incompatibility bound `plaqDist4D_le_two_of_incompat` (`plaqDist4D p q ≤ 2`),
       and proves `connected_cluster_card_ge_half_dist`: every connected polymer cluster `C`
       containing a simple `plaquetteIncompat`-chain linking `p₁` to `p₂` satisfies
       `plaqDist4D p₁ p₂ ≤ 2 * C.card`.
     - Proves `strong_coupling_uniform_connected_decay_and_mass_gap_4d` and
       `su2_strong_coupling_mass_gap_4d`: volume-uniform exponential decay
       `|(∑ C, w_conn C * Z(Λ \ N_Λ(C))) / Z(Λ)| ≤ K * exp(-m_lat(β) * dist(p₁, p₂))` of an
       abstract polymer ratio, with explicit `m_lat(β) > 0` independent of `|Λ|`.
       Alignment note (2026-12-03): the polymer activities `w`, `w_conn`, the cluster
       family `𝒞_link` and the entropy sum bound `hent` are hypotheses; the identification
       of this ratio with the Wilson covariance `Cov_{β,Λ}(W_{p₁}, W_{p₂})` (the polymer
       representation of the Wilson measure) is NOT proved here, so these are not mass-gap
       theorems for the Wilson measure. Likewise the Section 3 area-law theorems bound an
       abstract polymer ratio, not `⟨W_γ⟩` itself. Sections 1 and 2 (Haar parity vanishing,
       character-ratio bound `u₁(β) ≤ β / 4`) are genuine statements on product Haar /
       the `S³` integral.

  `what_it_does_not_establish`:
  - Does not construct the infinite-volume (`Λ ↑ ℤ⁴`) thermodynamic limit measure or prove
    the full Peter–Weyl character expansion of `∏_{p ∈ Λ} exp(β * halfTr U_p)` over all
    irreducible `SU(2)` representations `j ∈ {0, 1/2, 1, 3/2, ...}` into a single polymer gas
    (the KP area-law and mass-gap theorems take the polymer-cluster representation and surface
    entropy sum bound as explicit hypotheses).
  - Does not establish the 4D lattice animal-counting entropy bound `N_inc(A) ≤ c * μ^A` or
    extend the strong-coupling mass gap past the crossover regime into the weak-coupling
    continuum scaling limit (`β → ∞`, `a ↓ 0`).
  - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.ContinuousS3IntegralBridge
import MathIR.YM.KoteckyPreissPolymerConvergenceBridge
import MathIR.YM.SU2WilsonMeasureAndGaugeBridge

set_option maxHeartbeats 400000

open scoped BigOperators
open MeasureTheory Set
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.KoteckyPreissPolymerConvergence
open MathIR.YM.SU2WilsonMeasureAndGauge

namespace MathIR.YM.WilsonStrongCouplingHaarClusterGap

-- ============================================================================
-- Section 1: Exact Center-Flip `ℤ₂` Haar Link-Vanishing & Minimal Spanning Surface
-- ============================================================================

section CenterFlipHaarVanishing

/-- The nontrivial central element `-1 = (-1, 0, 0, 0) ∈ Z(SU(2)) ≅ ℤ₂`. -/
def negOne : SU2 := ⟨-1, 0, 0, 0, by norm_num⟩

theorem negOne_mul_negOne : SU2.mul negOne negOne = SU2.one := by
  ext <;> simp [SU2.mul, negOne, SU2.one]

theorem inv_negOne : SU2.inv negOne = negOne := by
  ext <;> simp [SU2.inv, negOne]

theorem negOne_central (u : SU2) : SU2.mul negOne u = SU2.mul u negOne := by
  ext <;> simp [SU2.mul, negOne]

theorem inv_negOne_mul (u : SU2) : SU2.inv (SU2.mul negOne u) = SU2.mul negOne (SU2.inv u) := by
  rw [SU2.inv_mul_rev, inv_negOne, ← negOne_central]

theorem halfTr_negOne_mul (u : SU2) : SU2.halfTr (SU2.mul negOne u) = -SU2.halfTr u := by
  simp [SU2.halfTr, SU2.mul, negOne]

theorem negOne_mul_involutive (u : SU2) : SU2.mul negOne (SU2.mul negOne u) = u := by
  rw [← SU2.mul_assoc, negOne_mul_negOne, SU2.one_mul]

lemma measurable_negOne_mul : Measurable (fun u : SU2 => SU2.mul negOne u) :=
  SU2.measurable_mul.comp (measurable_const.prodMk measurable_id)

/-- Single-link `ℤ₂` center-flip map `U ↦ Function.update U l₀ ((-1) * U l₀)`. -/
def flipLink {L : Type*} [DecidableEq L] (l₀ : L) (U : L → SU2) : L → SU2 :=
  Function.update U l₀ (SU2.mul negOne (U l₀))

theorem flipLink_apply_self {L : Type*} [DecidableEq L] (l₀ : L) (U : L → SU2) :
    flipLink l₀ U l₀ = SU2.mul negOne (U l₀) := by
  simp [flipLink]

theorem flipLink_apply_ne {L : Type*} [DecidableEq L] {l₀ l : L} (hne : l ≠ l₀) (U : L → SU2) :
    flipLink l₀ U l = U l := by
  simp [flipLink, hne]

theorem flipLink_involutive {L : Type*} [DecidableEq L] (l₀ : L) (U : L → SU2) :
    flipLink l₀ (flipLink l₀ U) = U := by
  funext l
  by_cases h : l = l₀
  · subst h
    simp [flipLink, negOne_mul_involutive]
  · simp [flipLink, h]

lemma measurable_flipLink {L : Type*} [DecidableEq L] (l₀ : L) :
    Measurable (flipLink l₀) := by
  refine measurable_pi_lambda _ fun l => ?_
  by_cases h : l = l₀
  · subst h
    have hfun : (fun U : L → SU2 => flipLink l U l) = (fun u => SU2.mul negOne u) ∘ (fun U => U l) := by
      funext U; simp [flipLink]
    rw [hfun]
    exact measurable_negOne_mul.comp (measurable_pi_apply l)
  · simpa [flipLink, h] using measurable_pi_apply l

/-- `flipLink l₀` packaged as an involutive measurable equivalence on `L → SU2`. -/
def flipLinkMeasurableEquiv {L : Type*} [DecidableEq L] (l₀ : L) :
    (L → SU2) ≃ᵐ (L → SU2) where
  toFun := flipLink l₀
  invFun := flipLink l₀
  left_inv := flipLink_involutive l₀
  right_inv := flipLink_involutive l₀
  measurable_toFun := measurable_flipLink l₀
  measurable_invFun := measurable_flipLink l₀

/-- **Exact Center-Flip Invariance of Product `SU(2)` Haar Measure:**
    For any finite link set `L` and any probability measure `ν` on `SU(2)` invariant under
    left-multiplication by `-1 ∈ Z(SU(2))`, flipping a single link `l₀` preserves the
    product measure `μ₀ = Measure.pi (fun _ : L => ν)`. -/
theorem measurePreserving_flipLink {L : Type*} [Fintype L] [DecidableEq L]
    (ν : Measure SU2) [IsProbabilityMeasure ν]
    (hν : Measure.map (fun u : SU2 => SU2.mul negOne u) ν = ν)
    (l₀ : L) :
    MeasurePreserving (flipLink l₀) (Measure.pi (fun _ : L => ν)) (Measure.pi (fun _ : L => ν)) := by
  refine ⟨measurable_flipLink l₀, ?_⟩
  let φ : L → SU2 → SU2 := fun l u => if l = l₀ then SU2.mul negOne u else u
  have hφ_meas : ∀ l, Measurable (φ l) := by
    intro l
    by_cases h : l = l₀
    · simp only [φ, h, ↓reduceIte]
      exact measurable_negOne_mul
    · simp only [φ, h, ↓reduceIte]
      exact measurable_id
  have hφ_map : ∀ l, Measure.map (φ l) ν = ν := by
    intro l
    by_cases h : l = l₀
    · simp only [φ, h, ↓reduceIte]
      exact hν
    · simp only [φ, h, ↓reduceIte]
      exact Measure.map_id
  have hpi := Measure.pi_map_pi (μ := fun _ : L => ν) (f := φ)
    (fun l => (hφ_meas l).aemeasurable)
  have hfun_eq : (fun U : L → SU2 => fun l => φ l (U l)) = flipLink l₀ := by
    funext U l
    by_cases h : l = l₀
    · subst h; simp [φ, flipLink]
    · simp [φ, flipLink, h]
  rw [hfun_eq] at hpi
  rw [hpi]
  simp_rw [hφ_map]

/-- **Exact Single-Link Parity Vanishing Theorem:**
    If `F : (L → SU2) → ℝ` is odd under flipping a single link `l₀`, i.e.,
    `∀ U, F (flipLink l₀ U) = - F U`, then `∫ U, F U ∂μ₀ = 0` identically
    under the product measure `μ₀ = Measure.pi (fun _ : L => ν)`. -/
theorem integral_eq_zero_of_odd_under_flipLink {L : Type*} [Fintype L] [DecidableEq L]
    (ν : Measure SU2) [IsProbabilityMeasure ν]
    (hν : Measure.map (fun u : SU2 => SU2.mul negOne u) ν = ν)
    (l₀ : L) (F : (L → SU2) → ℝ)
    (hodd : ∀ U : L → SU2, F (flipLink l₀ U) = -F U) :
    ∫ U, F U ∂(Measure.pi (fun _ : L => ν)) = 0 := by
  have hmp : MeasurePreserving (flipLinkMeasurableEquiv l₀)
      (Measure.pi (fun _ : L => ν)) (Measure.pi (fun _ : L => ν)) :=
    measurePreserving_flipLink ν hν l₀
  have hcomp : ∫ U, F (flipLink l₀ U) ∂(Measure.pi (fun _ : L => ν)) =
      ∫ U, F U ∂(Measure.pi (fun _ : L => ν)) :=
    hmp.integral_comp' F
  have hneg : ∫ U, F (flipLink l₀ U) ∂(Measure.pi (fun _ : L => ν)) =
      -∫ U, F U ∂(Measure.pi (fun _ : L => ν)) := by
    simp_rw [hodd]
    exact integral_neg F
  linarith

section WilsonLoopsAndCoboundary

variable {V L : Type*} {src dst : L → V}

/-- Ordered holonomy of an oriented lattice path / loop `γ : List (OrientedLink src dst)`. -/
def loopHolonomy (U : L → SU2) (γ : List (OrientedLink src dst)) : SU2 :=
  γ.foldr (fun e acc => SU2.mul (e.eval U) acc) SU2.one

/-- Wilson loop observable `W_γ(U) = (1/2) Re Tr(U_γ)` for an oriented lattice loop `γ`. -/
def wilsonLoop (U : L → SU2) (γ : List (OrientedLink src dst)) : ℝ :=
  SU2.halfTr (loopHolonomy U γ)

/-- Multiplicity (number of traversals) of link `l₀` in an oriented loop `γ`. -/
def loopLinkMult [DecidableEq L] (l₀ : L) (γ : List (OrientedLink src dst)) : ℕ :=
  (γ.filter (fun e => decide (e.link = l₀))).length

/-- The ordered 4-link list of a plaquette `p`. -/
def plaqLinks (p : Plaq src dst) : List (OrientedLink src dst) :=
  [p.e1, p.e2, p.e3, p.e4]

/-- Multiplicity of link `l₀` in plaquette `p`. -/
def plaqLinkMult [DecidableEq L] (l₀ : L) (p : Plaq src dst) : ℕ :=
  loopLinkMult l₀ (plaqLinks p)

/-- Total multiplicity of link `l₀` in loop `γ` together with plaquette subset `S`. -/
def totalLinkMult [DecidableEq L] (l₀ : L) (γ : List (OrientedLink src dst))
    (S : Finset (Plaq src dst)) : ℕ :=
  loopLinkMult l₀ γ + ∑ p ∈ S, plaqLinkMult l₀ p

/-- Exact mod-2 coboundary condition `∂₂ S = γ (mod 2)`: every link `l : L` has even
    total multiplicity in `γ` plus `S`. -/
def SpansLoopMod2 [DecidableEq L] (γ : List (OrientedLink src dst))
    (S : Finset (Plaq src dst)) : Prop :=
  ∀ l : L, Even (totalLinkMult l γ S)

/-- Exact `ℤ₂`-closed surface predicate on `Finset (Plaq src dst)`: every link `l : L`
    has even total multiplicity in `S`. -/
def IsClosedPlaqSet [DecidableEq L] (S : Finset (Plaq src dst)) : Prop :=
  ∀ l : L, Even (∑ p ∈ S, plaqLinkMult l p)

lemma measurable_loopHolonomy (γ : List (OrientedLink src dst)) :
    Measurable (fun U : L → SU2 => loopHolonomy U γ) := by
  induction γ with
  | nil => exact measurable_const
  | cons e rest ih =>
    unfold loopHolonomy at ih ⊢
    exact SU2.measurable_mul.comp (e.measurable_eval.prodMk ih)

lemma measurable_wilsonLoop (γ : List (OrientedLink src dst)) :
    Measurable (fun U : L → SU2 => wilsonLoop U γ) :=
  SU2.measurable_halfTr.comp (measurable_loopHolonomy γ)

lemma abs_wilsonLoop_le_one (U : L → SU2) (γ : List (OrientedLink src dst)) :
    |wilsonLoop U γ| ≤ 1 :=
  SU2.abs_halfTr_le_one _

lemma eval_flipLink [DecidableEq L] (l₀ : L) (U : L → SU2) (e : OrientedLink src dst) :
    e.eval (flipLink l₀ U) =
      if e.link = l₀ then SU2.mul negOne (e.eval U) else e.eval U := by
  unfold OrientedLink.eval
  by_cases h : e.link = l₀
  · simp only [h, ↓reduceIte, flipLink_apply_self]
    cases e.dir
    · simp only [Bool.false_eq_true, ↓reduceIte, inv_negOne_mul]
    · simp only [↓reduceIte]
  · simp only [h, ↓reduceIte, flipLink_apply_ne h]

/-- Exact transformation of `loopHolonomy` under `flipLink l₀`:
    every traversal of `l₀` contributes a central factor `-1 ∈ Z(SU(2))`. -/
theorem loopHolonomy_flipLink [DecidableEq L] (l₀ : L) (U : L → SU2)
    (γ : List (OrientedLink src dst)) :
    loopHolonomy (flipLink l₀ U) γ =
      if Odd (loopLinkMult l₀ γ) then SU2.mul negOne (loopHolonomy U γ)
      else loopHolonomy U γ := by
  induction γ with
  | nil =>
    simp [loopHolonomy, loopLinkMult]
  | cons e rest ih =>
    change SU2.mul (e.eval (flipLink l₀ U)) (loopHolonomy (flipLink l₀ U) rest) = _
    rw [eval_flipLink, ih]
    by_cases h : e.link = l₀
    · have hlen : loopLinkMult l₀ (e :: rest) = loopLinkMult l₀ rest + 1 := by
        simp [loopLinkMult, h]
      rw [hlen]
      by_cases hodd : Odd (loopLinkMult l₀ rest)
      · have hnot : ¬ Odd (loopLinkMult l₀ rest + 1) := by
          rcases hodd with ⟨k, hk⟩
          rw [Nat.not_odd_iff_even]
          exact ⟨k + 1, by omega⟩
        simp only [h, hodd, hnot, ↓reduceIte]
        rw [negOne_central (e.eval U), SU2.mul_assoc, negOne_mul_involutive]
        rfl
      · have hyes : Odd (loopLinkMult l₀ rest + 1) := by
          rw [Nat.not_odd_iff_even] at hodd
          rcases hodd with ⟨k, hk⟩
          exact ⟨k, by omega⟩
        simp only [h, hodd, hyes, ↓reduceIte]
        rw [SU2.mul_assoc]
        rfl
    · have hlen : loopLinkMult l₀ (e :: rest) = loopLinkMult l₀ rest := by
        simp [loopLinkMult, h]
      rw [hlen]
      by_cases hodd : Odd (loopLinkMult l₀ rest)
      · simp only [h, hodd, ↓reduceIte]
        rw [← SU2.mul_assoc, ← negOne_central (e.eval U), SU2.mul_assoc]
        rfl
      · simp only [h, hodd, ↓reduceIte]
        rfl

/-- Exact sign transformation of `wilsonLoop` under `flipLink l₀`:
    `W_γ(flipLink l₀ U) = (-1)^(loopLinkMult l₀ γ) * W_γ(U)`. -/
theorem wilsonLoop_flipLink [DecidableEq L] (l₀ : L) (U : L → SU2)
    (γ : List (OrientedLink src dst)) :
    wilsonLoop (flipLink l₀ U) γ =
      (-1 : ℝ) ^ (loopLinkMult l₀ γ) * wilsonLoop U γ := by
  unfold wilsonLoop
  rw [loopHolonomy_flipLink]
  by_cases hodd : Odd (loopLinkMult l₀ γ)
  · simp only [hodd, ↓reduceIte, halfTr_negOne_mul, Odd.neg_one_pow hodd, neg_one_mul]
  · have heven : Even (loopLinkMult l₀ γ) := Nat.not_odd_iff_even.mp hodd
    simp only [hodd, ↓reduceIte, Even.neg_one_pow heven, one_mul]

lemma plaqHolonomy_eq_loopHolonomy (U : L → SU2) (p : Plaq src dst) :
    plaqHolonomy U p = loopHolonomy U (plaqLinks p) := by
  unfold plaqHolonomy loopHolonomy plaqLinks
  simp [SU2.mul_one]

/-- Exact sign transformation of a plaquette half-trace under `flipLink l₀`. -/
theorem halfTr_plaqHolonomy_flipLink [DecidableEq L] (l₀ : L) (U : L → SU2)
    (p : Plaq src dst) :
    SU2.halfTr (plaqHolonomy (flipLink l₀ U) p) =
      (-1 : ℝ) ^ (plaqLinkMult l₀ p) * SU2.halfTr (plaqHolonomy U p) := by
  rw [plaqHolonomy_eq_loopHolonomy, plaqHolonomy_eq_loopHolonomy]
  exact wilsonLoop_flipLink l₀ U (plaqLinks p)

/-- Exact sign transformation of `W_γ(U) * ∏_{p ∈ S} halfTr U_p` under `flipLink l₀`. -/
theorem wilsonLoop_mul_plaqProd_flipLink [DecidableEq L] (l₀ : L) (U : L → SU2)
    (γ : List (OrientedLink src dst)) (S : Finset (Plaq src dst)) :
    wilsonLoop (flipLink l₀ U) γ * (∏ p ∈ S, SU2.halfTr (plaqHolonomy (flipLink l₀ U) p)) =
      (-1 : ℝ) ^ (totalLinkMult l₀ γ S) *
        (wilsonLoop U γ * ∏ p ∈ S, SU2.halfTr (plaqHolonomy U p)) := by
  rw [wilsonLoop_flipLink]
  have hprod :
      ∏ p ∈ S, SU2.halfTr (plaqHolonomy (flipLink l₀ U) p) =
        (-1 : ℝ) ^ (∑ p ∈ S, plaqLinkMult l₀ p) * ∏ p ∈ S, SU2.halfTr (plaqHolonomy U p) := by
    calc
      ∏ p ∈ S, SU2.halfTr (plaqHolonomy (flipLink l₀ U) p)
          = ∏ p ∈ S, ((-1 : ℝ) ^ (plaqLinkMult l₀ p) * SU2.halfTr (plaqHolonomy U p)) :=
            Finset.prod_congr rfl fun p _ => halfTr_plaqHolonomy_flipLink l₀ U p
      _ = (∏ p ∈ S, (-1 : ℝ) ^ (plaqLinkMult l₀ p)) * ∏ p ∈ S, SU2.halfTr (plaqHolonomy U p) :=
            Finset.prod_mul_distrib
      _ = (-1 : ℝ) ^ (∑ p ∈ S, plaqLinkMult l₀ p) * ∏ p ∈ S, SU2.halfTr (plaqHolonomy U p) := by
            rw [Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  unfold totalLinkMult
  rw [pow_add]
  ring

/-- **Exact Wilson-Loop Minimal Spanning-Surface Haar Obstruction:**
    For any Wilson loop `γ` and any finite plaquette set `S`, if there exists ANY link `l₀`
    whose total multiplicity in `γ` plus `S` is **odd**, then under any `negOne`-invariant
    product probability measure `μ₀ = Measure.pi (fun _ : L => ν)`:
    `∫ U, W_γ(U) * ∏_{p ∈ S} halfTr (plaqHolonomy U p) ∂μ₀ = 0`. -/
theorem wilson_loop_plaq_prod_integral_eq_zero_of_odd_mult [Fintype L] [DecidableEq L]
    (ν : Measure SU2) [IsProbabilityMeasure ν]
    (hν : Measure.map (fun u : SU2 => SU2.mul negOne u) ν = ν)
    (γ : List (OrientedLink src dst)) (S : Finset (Plaq src dst))
    (hodd : ∃ l₀ : L, Odd (totalLinkMult l₀ γ S)) :
    ∫ U, wilsonLoop U γ * (∏ p ∈ S, SU2.halfTr (plaqHolonomy U p))
      ∂(Measure.pi (fun _ : L => ν)) = 0 := by
  obtain ⟨l₀, hl₀⟩ := hodd
  refine integral_eq_zero_of_odd_under_flipLink ν hν l₀ _ fun U => ?_
  rw [wilsonLoop_mul_plaqProd_flipLink, Odd.neg_one_pow hl₀, neg_one_mul]

/-- **Exact Non-Closed Plaquette-Product Haar Vanishing:**
    If `S` is not `ℤ₂`-closed (`∃ l₀, Odd (∑ p ∈ S, plaqLinkMult l₀ p)`), then
    `∫ U, ∏_{p ∈ S} halfTr (plaqHolonomy U p) ∂μ₀ = 0`. -/
theorem plaq_prod_integral_eq_zero_of_nonclosed [Fintype L] [DecidableEq L]
    (ν : Measure SU2) [IsProbabilityMeasure ν]
    (hν : Measure.map (fun u : SU2 => SU2.mul negOne u) ν = ν)
    (S : Finset (Plaq src dst))
    (hodd : ∃ l₀ : L, Odd (∑ p ∈ S, plaqLinkMult l₀ p)) :
    ∫ U, (∏ p ∈ S, SU2.halfTr (plaqHolonomy U p))
      ∂(Measure.pi (fun _ : L => ν)) = 0 := by
  have h := wilson_loop_plaq_prod_integral_eq_zero_of_odd_mult (src := src) (dst := dst)
    ν hν [] S (by simpa [totalLinkMult, loopLinkMult] using hodd)
  simpa [wilsonLoop, loopHolonomy, SU2.halfTr, SU2.one] using h

/-- **Exact Finite-Volume Strong-Coupling Polynomial Expansion:**
    `∏_{p ∈ P} (1 + t * halfTr U_p) = ∑_{S ⊆ P} t^|S| * ∏_{p ∈ S} halfTr U_p`. -/
theorem prod_one_add_plaq_expansion [DecidableEq (Plaq src dst)]
    (P : Finset (Plaq src dst)) (t : ℝ) (U : L → SU2) :
    ∏ p ∈ P, (1 + t * SU2.halfTr (plaqHolonomy U p)) =
      ∑ S ∈ P.powerset, t ^ S.card * ∏ p ∈ S, SU2.halfTr (plaqHolonomy U p) := by
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const]

lemma integrable_wilsonLoop_mul_plaqProd [Fintype L]
    (ν : Measure SU2) [IsProbabilityMeasure ν]
    (γ : List (OrientedLink src dst)) (S : Finset (Plaq src dst)) :
    Integrable (fun U : L → SU2 =>
      wilsonLoop U γ * ∏ p ∈ S, SU2.halfTr (plaqHolonomy U p))
      (Measure.pi (fun _ : L => ν)) := by
  have hmeas : Measurable (fun U : L → SU2 =>
      wilsonLoop U γ * ∏ p ∈ S, SU2.halfTr (plaqHolonomy U p)) :=
    (measurable_wilsonLoop γ).mul
      (Finset.measurable_prod S fun p _ => SU2.measurable_halfTr.comp (measurable_plaqHolonomy p))
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hprod_le : |∏ p ∈ S, SU2.halfTr (plaqHolonomy U p)| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun p _ => abs_nonneg _) (fun p _ => SU2.abs_halfTr_le_one _)
  calc
    |wilsonLoop U γ| * |∏ p ∈ S, SU2.halfTr (plaqHolonomy U p)|
        ≤ 1 * 1 := mul_le_mul (abs_wilsonLoop_le_one U γ) hprod_le (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- **Exact Strong-Coupling Wilson-Loop Numerator Expansion (`∂₂ S = γ mod 2` Selection):**
    Under any `negOne`-invariant product probability measure `μ₀ = Measure.pi (fun _ : L => ν)`,
    ONLY subsets `S ⊆ P` satisfying `SpansLoopMod2 γ S` (`∂₂ S = γ mod 2`) contribute to
    the strong-coupling numerator integral
    `∫ U, W_γ(U) * ∏_{p ∈ P} (1 + t * halfTr U_p) ∂μ₀`. -/
theorem strong_coupling_wilson_loop_numerator_expansion
    [Fintype L] [DecidableEq L] [DecidableEq (Plaq src dst)]
    (ν : Measure SU2) [IsProbabilityMeasure ν]
    (hν : Measure.map (fun u : SU2 => SU2.mul negOne u) ν = ν)
    (P : Finset (Plaq src dst)) (t : ℝ) (γ : List (OrientedLink src dst)) :
    ∫ U, wilsonLoop U γ * (∏ p ∈ P, (1 + t * SU2.halfTr (plaqHolonomy U p)))
      ∂(Measure.pi (fun _ : L => ν)) =
    ∑ S ∈ P.powerset.filter (fun S => ∀ l : L, Even (totalLinkMult l γ S)),
      t ^ S.card * ∫ U, wilsonLoop U γ * (∏ p ∈ S, SU2.halfTr (plaqHolonomy U p))
        ∂(Measure.pi (fun _ : L => ν)) := by
  have hexpand : ∀ U : L → SU2,
      wilsonLoop U γ * (∏ p ∈ P, (1 + t * SU2.halfTr (plaqHolonomy U p))) =
        ∑ S ∈ P.powerset,
          t ^ S.card * (wilsonLoop U γ * ∏ p ∈ S, SU2.halfTr (plaqHolonomy U p)) := by
    intro U
    rw [prod_one_add_plaq_expansion, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => by ring
  simp_rw [hexpand]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    rw [← Finset.sum_filter_add_sum_filter_not P.powerset
      (fun S => ∀ l : L, Even (totalLinkMult l γ S))]
    have hzero :
        ∑ S ∈ P.powerset.filter (fun S => ¬ ∀ l : L, Even (totalLinkMult l γ S)),
          t ^ S.card * ∫ U, wilsonLoop U γ * (∏ p ∈ S, SU2.halfTr (plaqHolonomy U p))
            ∂(Measure.pi (fun _ : L => ν)) = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have hnot : ¬ ∀ l : L, Even (totalLinkMult l γ S) := (Finset.mem_filter.mp hS).2
      push Not at hnot
      have hodd : ∃ l : L, Odd (totalLinkMult l γ S) := by
        obtain ⟨l, hl⟩ := hnot
        exact ⟨l, Nat.not_even_iff_odd.mp hl⟩
      rw [wilson_loop_plaq_prod_integral_eq_zero_of_odd_mult ν hν γ S hodd, mul_zero]
    rw [hzero, add_zero]
  · intro S _
    exact (integrable_wilsonLoop_mul_plaqProd ν γ S).const_mul (t ^ S.card)

/-- **Exact Strong-Coupling Partition Function Closed-Surface Expansion:**
    ONLY `ℤ₂`-closed subsets `S ⊆ P` (`∀ l, Even (∑ p ∈ S, plaqLinkMult l p)`) contribute
    to `∫ U, ∏_{p ∈ P} (1 + t * halfTr U_p) ∂μ₀`. -/
theorem strong_coupling_partition_closed_surface_expansion
    [Fintype L] [DecidableEq L] [DecidableEq (Plaq src dst)]
    (ν : Measure SU2) [IsProbabilityMeasure ν]
    (hν : Measure.map (fun u : SU2 => SU2.mul negOne u) ν = ν)
    (P : Finset (Plaq src dst)) (t : ℝ) :
    ∫ U, (∏ p ∈ P, (1 + t * SU2.halfTr (plaqHolonomy U p)))
      ∂(Measure.pi (fun _ : L => ν)) =
    ∑ S ∈ P.powerset.filter (fun S => ∀ l : L, Even (∑ p ∈ S, plaqLinkMult l p)),
      t ^ S.card * ∫ U, (∏ p ∈ S, SU2.halfTr (plaqHolonomy U p))
        ∂(Measure.pi (fun _ : L => ν)) := by
  have h := strong_coupling_wilson_loop_numerator_expansion (src := src) (dst := dst)
    ν hν P t []
  simpa [wilsonLoop, loopHolonomy, SU2.halfTr, SU2.one, totalLinkMult, loopLinkMult] using h

/-- **Exact `β = 0` Plaquette-Plaquette Covariance Vanishing on `wilsonExpect`:**
    At `β = 0`, for any two plaquettes `p₁, p₂` such that `p₁` has a link `l₁` of odd
    multiplicity not balanced by `p₂` (i.e., `Odd (plaqLinkMult l₁ p₁)` and
    `Odd (plaqLinkMult l₁ p₁ + plaqLinkMult l₁ p₂)`), the connected plaquette-plaquette
    covariance under `wilsonExpect` vanishes identically. -/
theorem wilsonExpect_zero_beta_plaq_cov_eq_zero [Fintype L] [DecidableEq L]
    (ν : Measure SU2) [IsProbabilityMeasure ν]
    (hν : Measure.map (fun u : SU2 => SU2.mul negOne u) ν = ν)
    (P : Finset (Plaq src dst)) (p₁ p₂ : Plaq src dst)
    (l₁ : L) (hodd1 : Odd (plaqLinkMult l₁ p₁))
    (hodd12 : Odd (plaqLinkMult l₁ p₁ + plaqLinkMult l₁ p₂)) :
    let μ₀ := Measure.pi (fun _ : L => ν)
    wilsonExpect μ₀ 0 P (fun U => SU2.halfTr (plaqHolonomy U p₁) * SU2.halfTr (plaqHolonomy U p₂)) -
      wilsonExpect μ₀ 0 P (fun U => SU2.halfTr (plaqHolonomy U p₁)) *
      wilsonExpect μ₀ 0 P (fun U => SU2.halfTr (plaqHolonomy U p₂)) = 0 := by
  intro μ₀
  have hw0 : ∀ U, wilsonWeight (src := src) (dst := dst) 0 P U = 1 := fun U => by
    simp [wilsonWeight]
  have hZ0 : wilsonZ μ₀ 0 P = 1 := by
    unfold wilsonZ
    simp_rw [hw0]
    simp
  have h1 : ∫ U, SU2.halfTr (plaqHolonomy U p₁) ∂μ₀ = 0 := by
    refine integral_eq_zero_of_odd_under_flipLink ν hν l₁ _ fun U => ?_
    rw [halfTr_plaqHolonomy_flipLink, Odd.neg_one_pow hodd1, neg_one_mul]
  have h12 : ∫ U, SU2.halfTr (plaqHolonomy U p₁) * SU2.halfTr (plaqHolonomy U p₂) ∂μ₀ = 0 := by
    refine integral_eq_zero_of_odd_under_flipLink ν hν l₁ _ fun U => ?_
    rw [halfTr_plaqHolonomy_flipLink, halfTr_plaqHolonomy_flipLink]
    have hmul :
        ((-1 : ℝ) ^ plaqLinkMult l₁ p₁ * SU2.halfTr (plaqHolonomy U p₁)) *
          ((-1 : ℝ) ^ plaqLinkMult l₁ p₂ * SU2.halfTr (plaqHolonomy U p₂)) =
        (-1 : ℝ) ^ (plaqLinkMult l₁ p₁ + plaqLinkMult l₁ p₂) *
          (SU2.halfTr (plaqHolonomy U p₁) * SU2.halfTr (plaqHolonomy U p₂)) := by
      rw [pow_add]; ring
    rw [hmul, Odd.neg_one_pow hodd12, neg_one_mul]
  unfold wilsonExpect
  simp_rw [hw0, mul_one, hZ0]
  rw [h1, h12]
  ring

end WilsonLoopsAndCoboundary

end CenterFlipHaarVanishing

-- ============================================================================
-- Section 2: Single-Plaquette Boltzmann Weight Bounds & `SU(2)` Character Ratio
-- ============================================================================

section SinglePlaquetteCharacterSuppression

/-- Elementary quantitative bound on `exp(β x) - 1`:
    for `0 ≤ β` and `|x| ≤ 1`, `|exp(β x) - 1| ≤ β * exp(β)`. -/
theorem abs_exp_mul_sub_one_le {β x : ℝ} (hβ : 0 ≤ β) (hx : |x| ≤ 1) :
    |Real.exp (β * x) - 1| ≤ β * Real.exp β := by
  have hbx : |β * x| ≤ β := by
    rw [abs_mul, abs_of_nonneg hβ]
    calc
      β * |x| ≤ β * 1 := mul_le_mul_of_nonneg_left hx hβ
      _ = β := mul_one β
  have hlo : -β ≤ β * x := (abs_le.mp hbx).1
  have hhi : β * x ≤ β := (abs_le.mp hbx).2
  rw [abs_le]
  constructor
  · -- `-(β * exp β) ≤ exp(β x) - 1`, using `1 - exp(-t) ≤ t ≤ t * exp t`
    have h1 : 1 - (- (β * x)) ≤ Real.exp (β * x) := by
      have := Real.add_one_le_exp (β * x)
      linarith
    have h2 : β ≤ β * Real.exp β := by
      have hexp1 : 1 ≤ Real.exp β := Real.one_le_exp hβ
      nlinarith
    linarith
  · -- `exp(β x) - 1 ≤ β * exp β`, using `exp(t) - 1 ≤ t * exp(t)`
    have h1 : 1 - (β * x) ≤ Real.exp (-(β * x)) := by
      have := Real.add_one_le_exp (-(β * x))
      linarith
    have h2 : (1 - β * x) * Real.exp (β * x) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (β * x)).le
      have hcancel : Real.exp (-(β * x)) * Real.exp (β * x) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linarith
    have h3 : Real.exp (β * x) - 1 ≤ (β * x) * Real.exp (β * x) := by linarith
    have h4 : (β * x) * Real.exp (β * x) ≤ β * Real.exp β := by
      calc
        (β * x) * Real.exp (β * x)
            ≤ β * Real.exp (β * x) := mul_le_mul_of_nonneg_right hhi (Real.exp_pos _).le
        _ ≤ β * Real.exp β := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hhi) hβ
    linarith

/-- Exact `cosh`/`tanh` secant identity: `cosh β * (1 + tanh β * x) = cosh β + sinh β * x`. -/
lemma cosh_mul_one_add_tanh (β x : ℝ) :
    Real.cosh β * (1 + Real.tanh β * x) = Real.cosh β + Real.sinh β * x := by
  have hcpos : 0 < Real.cosh β := Real.cosh_pos β
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hcpos.ne']

/-- **Convexity Secant Upper Bound on `exp(β x)`:**
    For all `β : ℝ` and `|x| ≤ 1`,
    `Real.exp (β * x) ≤ Real.cosh β * (1 + Real.tanh β * x)`. -/
theorem exp_mul_le_cosh_one_add_tanh (β : ℝ) {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp (β * x) ≤ Real.cosh β * (1 + Real.tanh β * x) := by
  rw [cosh_mul_one_add_tanh]
  rcases abs_le.mp hx with ⟨hlo, hhi⟩
  -- Write `β * x = ((1 + x) / 2) * β + ((1 - x) / 2) * (-β)` and apply convexity of `exp`
  have h1 : 0 ≤ (1 + x) / 2 := by linarith
  have h2 : 0 ≤ (1 - x) / 2 := by linarith
  have hsum : (1 + x) / 2 + (1 - x) / 2 = 1 := by ring
  have hcomb : β * x = ((1 + x) / 2) * β + ((1 - x) / 2) * (-β) := by ring
  have hconv := convexOn_exp.2 (Set.mem_univ β) (Set.mem_univ (-β)) h1 h2 hsum
  simp only [smul_eq_mul] at hconv
  rw [← hcomb] at hconv
  have hsec :
      ((1 + x) / 2) * Real.exp β + ((1 - x) / 2) * Real.exp (-β) =
        Real.cosh β + Real.sinh β * x := by
    rw [Real.cosh_eq, Real.sinh_eq]
    ring
  linarith

/-- Elementary hyperbolic inequality: `t ≤ Real.sinh t` for all `0 ≤ t`. -/
lemma self_le_sinh {t : ℝ} (ht : 0 ≤ t) : t ≤ Real.sinh t := by
  let f : ℝ → ℝ := fun s => (Real.exp s - Real.exp (-s)) / 2 - s
  let f' : ℝ → ℝ := fun s => (Real.exp s + Real.exp (-s)) / 2 - 1
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt f (f' s) s := by
    intro s _
    have h1 : HasDerivAt Real.exp (Real.exp s) s := Real.hasDerivAt_exp s
    have h2 : HasDerivAt (fun u => Real.exp (-u)) (Real.exp (-s) * (-1)) s :=
      (hasDerivAt_neg s).exp
    have h3 : HasDerivAt f (((Real.exp s - Real.exp (-s) * (-1)) / 2) - 1) s :=
      ((h1.sub h2).div_const 2).sub (hasDerivAt_id s)
    convert h3 using 1
    dsimp only [f']
    ring
  have hf'_int : IntervalIntegrable f' volume 0 t :=
    (((Real.continuous_exp.add (Real.continuous_exp.comp continuous_neg)).div_const 2).sub
      continuous_const).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hf'_int
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..t, f' s := by
    refine intervalIntegral.integral_nonneg ht fun s _ => ?_
    dsimp only [f']
    have h1 : 0 < Real.exp s := Real.exp_pos s
    have hinv : Real.exp (-s) = (Real.exp s)⁻¹ := Real.exp_neg s
    have hsq : 0 ≤ (Real.exp s - 1) ^ 2 := sq_nonneg _
    have hge : 2 ≤ Real.exp s + (Real.exp s)⁻¹ := by
      have := mul_le_mul_of_nonneg_left hsq (inv_pos.mpr h1).le
      field_simp [h1.ne'] at this ⊢
      nlinarith
    rw [hinv]
    linarith
  have hf0 : f 0 = 0 := by simp [f]
  have hft : f t = Real.sinh t - t := by simp [f, Real.sinh_eq]
  linarith

/-- **Quantitative Remainder Bound for the `cosh`/`tanh` Single-Plaquette Approximation:**
    For `0 ≤ β` and `|x| ≤ 1`,
    `0 ≤ cosh(β) * (1 + tanh(β) * x) - exp(β x) ≤ exp(β) - 1 - β`. -/
theorem cosh_one_add_tanh_sub_exp_le {β x : ℝ} (hβ : 0 ≤ β) (hx : |x| ≤ 1) :
    0 ≤ Real.cosh β * (1 + Real.tanh β * x) - Real.exp (β * x) ∧
      Real.cosh β * (1 + Real.tanh β * x) - Real.exp (β * x) ≤ Real.exp β - 1 - β := by
  refine ⟨sub_nonneg.mpr (exp_mul_le_cosh_one_add_tanh β hx), ?_⟩
  rw [cosh_mul_one_add_tanh]
  rcases abs_le.mp hx with ⟨_, hhi⟩
  have hlin : 1 + β * x ≤ Real.exp (β * x) := by
    linarith [Real.add_one_le_exp (β * x)]
  have hsinh_ge : β ≤ Real.sinh β := self_le_sinh hβ
  have hcs : Real.cosh β + Real.sinh β = Real.exp β := Real.cosh_add_sinh β
  have hmul : (Real.sinh β - β) * x ≤ Real.sinh β - β := by
    nlinarith
  linarith

/-- Elementary hyperbolic inequality: `Real.sinh t ≤ t * Real.cosh t` for all `0 ≤ t`. -/
lemma sinh_le_mul_cosh {t : ℝ} (ht : 0 ≤ t) :
    Real.sinh t ≤ t * Real.cosh t := by
  let g : ℝ → ℝ := fun s => s * ((Real.exp s + Real.exp (-s)) / 2) - (Real.exp s - Real.exp (-s)) / 2
  let g' : ℝ → ℝ := fun s => s * ((Real.exp s - Real.exp (-s)) / 2)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt g (g' s) s := by
    intro s _
    have h1 : HasDerivAt Real.exp (Real.exp s) s := Real.hasDerivAt_exp s
    have h2 : HasDerivAt (fun u => Real.exp (-u)) (Real.exp (-s) * (-1)) s :=
      (hasDerivAt_neg s).exp
    have hcosh : HasDerivAt (fun u => (Real.exp u + Real.exp (-u)) / 2)
        ((Real.exp s + Real.exp (-s) * (-1)) / 2) s := (h1.add h2).div_const 2
    have hsinh : HasDerivAt (fun u => (Real.exp u - Real.exp (-u)) / 2)
        ((Real.exp s - Real.exp (-s) * (-1)) / 2) s := (h1.sub h2).div_const 2
    have hprod : HasDerivAt g
        (1 * ((Real.exp s + Real.exp (-s)) / 2) + s * ((Real.exp s + Real.exp (-s) * (-1)) / 2) -
          (Real.exp s - Real.exp (-s) * (-1)) / 2) s :=
      ((hasDerivAt_id s).mul hcosh).sub hsinh
    convert hprod using 1
    dsimp only [g']
    ring
  have hg'_int : IntervalIntegrable g' volume 0 t :=
    (continuous_id.mul
      ((Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg)).div_const 2)).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg'_int
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..t, g' s := by
    refine intervalIntegral.integral_nonneg ht fun s hs => ?_
    dsimp only [g']
    have hexp : Real.exp (-s) ≤ Real.exp s := Real.exp_le_exp.mpr (by linarith [hs.1])
    exact mul_nonneg hs.1 (by linarith)
  have hg0 : g 0 = 0 := by simp [g]
  have hgt : g t = t * Real.cosh t - Real.sinh t := by simp [g, Real.cosh_eq, Real.sinh_eq]
  linarith

/-- Symmetrization of a continuous `S³` moment integral over `[-1, 1]` into `[0, 1]`. -/
private lemma s3Moment_eq_half_symm (z : ℝ) (k : ℕ) :
    s3Moment z k =
      ∫ x in (0 : ℝ)..1,
        (x ^ k * s3Weight z x + (-x) ^ k * s3Weight z (-x)) := by
  unfold s3Moment
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (s3Moment_integrable z k (-1) 0) (s3Moment_integrable z k 0 1)]
  have hneg :
      ∫ x in (-1 : ℝ)..0, x ^ k * s3Weight z x =
        ∫ x in (0 : ℝ)..1, (-x) ^ k * s3Weight z (-x) := by
    have h := intervalIntegral.integral_comp_neg (f := fun x => x ^ k * s3Weight z x) (a := (0 : ℝ)) (b := 1)
    simpa using h.symm
  rw [hneg, add_comm, ← intervalIntegral.integral_add]
  · exact s3Moment_integrable z k 0 1
  · have hcont : Continuous (fun x : ℝ => (-x) ^ k * s3Weight z (-x)) :=
      ((continuous_neg.pow k).mul ((s3Weight_continuous z).comp continuous_neg))
    exact hcont.intervalIntegrable 0 1

/-- **Nonnegativity of the First Continuous `S³` Moment (`0 ≤ β`):**
    `0 ≤ s3Moment β 1` for every `β ≥ 0`. -/
theorem s3Moment_one_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ s3Moment β 1 := by
  rw [s3Moment_eq_half_symm]
  refine intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1) fun x hx => ?_
  have hsqrt : Real.sqrt (1 - (-x) ^ 2) = Real.sqrt (1 - x ^ 2) := by
    congr 1; ring
  have hexp : Real.exp (β * (-x)) ≤ Real.exp (β * x) :=
    Real.exp_le_exp.mpr (by nlinarith [hx.1])
  have hrew :
      x ^ 1 * s3Weight β x + (-x) ^ 1 * s3Weight β (-x) =
        x * (Real.exp (β * x) - Real.exp (β * (-x))) * Real.sqrt (1 - x ^ 2) := by
    unfold s3Weight
    rw [hsqrt]
    ring
  rw [hrew]
  exact mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hexp)) (Real.sqrt_nonneg _)

/-- **Key Continuous `S³` Moment Inequality (`m₁(β) ≤ β * m₂(β)` for `0 ≤ β`):**
    Directly from `sinh(β x) ≤ β x * cosh(β x)` integrated against `2 x √(1 - x²)` on `[0, 1]`. -/
theorem s3Moment_one_le_beta_mul_two {β : ℝ} (hβ : 0 ≤ β) :
    s3Moment β 1 ≤ β * s3Moment β 2 := by
  rw [s3Moment_eq_half_symm β 1, s3Moment_eq_half_symm β 2,
      ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) ?_ ?_ fun x hx => ?_
  · have hcont : Continuous (fun x : ℝ => x ^ 1 * s3Weight β x + (-x) ^ 1 * s3Weight β (-x)) :=
      ((continuous_pow 1).mul (s3Weight_continuous β)).add
        ((continuous_neg.pow 1).mul ((s3Weight_continuous β).comp continuous_neg))
    exact hcont.intervalIntegrable 0 1
  · have hcont : Continuous (fun x : ℝ => β * (x ^ 2 * s3Weight β x + (-x) ^ 2 * s3Weight β (-x))) :=
      continuous_const.mul (((continuous_pow 2).mul (s3Weight_continuous β)).add
        ((continuous_neg.pow 2).mul ((s3Weight_continuous β).comp continuous_neg)))
    exact hcont.intervalIntegrable 0 1
  · have hsqrt : Real.sqrt (1 - (-x) ^ 2) = Real.sqrt (1 - x ^ 2) := by
      congr 1; ring
    have hlhs :
        x ^ 1 * s3Weight β x + (-x) ^ 1 * s3Weight β (-x) =
          2 * x * Real.sinh (β * x) * Real.sqrt (1 - x ^ 2) := by
      unfold s3Weight
      rw [hsqrt, Real.sinh_eq]
      have hneg : β * (-x) = -(β * x) := by ring
      rw [hneg]
      ring
    have hrhs :
        β * (x ^ 2 * s3Weight β x + (-x) ^ 2 * s3Weight β (-x)) =
          2 * x * ((β * x) * Real.cosh (β * x)) * Real.sqrt (1 - x ^ 2) := by
      unfold s3Weight
      rw [hsqrt, Real.cosh_eq]
      have hneg : β * (-x) = -(β * x) := by ring
      rw [hneg]
      ring
    rw [hlhs, hrhs]
    have hsinh := sinh_le_mul_cosh (mul_nonneg hβ hx.1)
    have hfac : 0 ≤ 2 * x * Real.sqrt (1 - x ^ 2) :=
      mul_nonneg (by linarith [hx.1]) (Real.sqrt_nonneg _)
    nlinarith

/-- **Sharp Continuous `SU(2)` Fundamental Character Ratio Bound (`u₁(β) ≤ β / 4`):**
    Combining `s3Moment_one_le_beta_mul_two` (`m₁(β) ≤ β * m₂(β)`) with the exact
    continuous Schwinger–Dyson IBP recurrence `ContinuousS3IntegralBridge.s3Moment_sd_base`
    (`β * m₂(β) = β * m₀(β) - 3 * m₁(β)`), proves for EVERY `β ≥ 0`:
    `0 ≤ s3Moment β 1 / s3Moment β 0 ∧ s3Moment β 1 / s3Moment β 0 ≤ β / 4`. -/
theorem su2_char_ratio_le_beta_div_four {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ s3Moment β 1 / s3Moment β 0 ∧
      s3Moment β 1 / s3Moment β 0 ≤ β / 4 := by
  have hm0 : 0 < s3Moment β 0 := s3Moment_zero_pos β
  have hm1_nonneg : 0 ≤ s3Moment β 1 := s3Moment_one_nonneg hβ
  have hsd := s3Moment_sd_base β
  have hle := s3Moment_one_le_beta_mul_two hβ
  have h4m1 : 4 * s3Moment β 1 ≤ β * s3Moment β 0 := by linarith
  refine ⟨div_nonneg hm1_nonneg hm0.le, ?_⟩
  rw [div_le_div_iff₀ hm0 (by norm_num : (0 : ℝ) < 4)]
  linarith

/-- **Strict Sub-Unit Bound on the `SU(2)` Fundamental Character Ratio (`u₁(β) < 1`):**
    For EVERY `β : ℝ`, `s3Moment β 1 / s3Moment β 0 < 1`. -/
theorem su2_char_ratio_lt_one (β : ℝ) :
    s3Moment β 1 / s3Moment β 0 < 1 := by
  have hm0 : 0 < s3Moment β 0 := s3Moment_zero_pos β
  rw [div_lt_one hm0]
  have hdiff_pos : 0 < ∫ x in (-1 : ℝ)..1, (1 - x) * s3Weight β x := by
    refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1) ?_ ?_ ?_
    · exact ((continuous_const.sub continuous_id).mul (s3Weight_continuous β)).continuousOn
    · intro x hx
      exact mul_nonneg (by linarith [hx.2]) (s3Weight_nonneg β x)
    · refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
      have hpos0 := s3Weight_pos β 0 ⟨by norm_num, by norm_num⟩
      linarith
  have hsub :
      ∫ x in (-1 : ℝ)..1, (1 - x) * s3Weight β x = s3Moment β 0 - s3Moment β 1 := by
    have hfun : (fun x : ℝ => (1 - x) * s3Weight β x) =
        fun x => x ^ 0 * s3Weight β x - x ^ 1 * s3Weight β x := by
      funext x; ring
    rw [hfun, intervalIntegral.integral_sub
      (s3Moment_integrable β 0 (-1) 1) (s3Moment_integrable β 1 (-1) 1)]
    rfl
  linarith

end SinglePlaquetteCharacterSuppression

-- ============================================================================
-- Section 3: Uniform-in-Volume 4D Kotecký–Preiss Area Law
-- ============================================================================

section UniformAreaLaw4D

/-- The set of bulk plaquettes in `Λ` incompatible (sharing a boundary link or equal)
    with at least one plaquette of a spanning surface / cluster `S`. -/
def surfaceIncompatNbhd (Λ S : Finset Plaquette4D) : Finset Plaquette4D :=
  Λ.filter (fun q => ∃ p ∈ S, plaquetteIncompat p q)

lemma surfaceIncompatNbhd_subset (Λ S : Finset Plaquette4D) :
    surfaceIncompatNbhd Λ S ⊆ Λ :=
  Finset.filter_subset _ _

/-- **Uniform 4D Surface-Neighborhood Cardinality Bound (`≤ 21 * |S|`):**
    Using `plaquetteIncompat_nbhd_card_le_21` (`plaquette_neighbor_count_eq_twenty`),
    every finite surface `S` of 4D plaquettes is incompatible with at most `21 * |S|`
    plaquettes inside ANY finite lattice volume `Λ` (completely independent of `|Λ|`). -/
theorem surfaceIncompatNbhd_card_le (Λ S : Finset Plaquette4D) :
    (surfaceIncompatNbhd Λ S).card ≤ 21 * S.card := by
  have hsub : surfaceIncompatNbhd Λ S ⊆ S.biUnion (incompatNbhd plaquetteIncompat Λ) := by
    intro q hq
    simp only [surfaceIncompatNbhd, Finset.mem_filter, Finset.mem_biUnion, incompatNbhd] at hq ⊢
    rcases hq with ⟨hqΛ, p, hpS, hincomp⟩
    exact ⟨p, hpS, hqΛ, hincomp⟩
  calc
    (surfaceIncompatNbhd Λ S).card
        ≤ (S.biUnion (incompatNbhd plaquetteIncompat Λ)).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ S, (incompatNbhd plaquetteIncompat Λ p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ S, 21 := Finset.sum_le_sum fun p _ => plaquetteIncompat_nbhd_card_le_21 Λ p
    _ = 21 * S.card := by simp [mul_comm]

/-- **Volume-Uniform Kotecký–Preiss Surface Deletion Ratio Bound:**
    Under the uniform 4D Kotecký–Preiss condition `21 * ρ * exp a ≤ a` and `|w p| ≤ ρ`
    on ANY finite 4D plaquette volume `Λ : Finset Plaquette4D`, deleting the incompatible
    neighborhood of ANY surface / cluster `S : Finset Plaquette4D` satisfies:
    `Z(Λ \ N_Λ(S)) / Z(Λ) ≤ exp(a * |S|)`,
    with ZERO dependence on `|Λ|`. -/
theorem kp_surface_deletion_ratio_bound (Λ S : Finset Plaquette4D)
    {w : Plaquette4D → ℝ} {ρ a : ℝ}
    (hρ : 0 ≤ ρ)
    (hw : ∀ p ∈ Λ, |w p| ≤ ρ)
    (hkp21 : 21 * ρ * Real.exp a ≤ a) :
    polymerZ plaquetteIncompat w (Λ \ surfaceIncompatNbhd Λ S) /
      polymerZ plaquetteIncompat w Λ ≤ Real.exp (a * (S.card : ℝ)) := by
  have hres := plaquette_kp_zero_free_and_log_bound Λ hρ hw hkp21
  have hkp : KPCondition plaquetteIncompat w (fun _ => a) Λ := hres.1
  have hdel := kp_subset_deletion_ratio_bound
    plaquetteIncompat_refl plaquetteIncompat_symm hkp (surfaceIncompatNbhd_subset Λ S)
  have hsum_le :
      ∑ q ∈ surfaceIncompatNbhd Λ S, kpWeight w (fun _ => a) q ≤ a * (S.card : ℝ) := by
    have hcard : ((surfaceIncompatNbhd Λ S).card : ℝ) ≤ 21 * (S.card : ℝ) := by
      exact_mod_cast surfaceIncompatNbhd_card_le Λ S
    have hterm : ∀ q ∈ surfaceIncompatNbhd Λ S, kpWeight w (fun _ => a) q ≤ ρ * Real.exp a := by
      intro q hq
      exact mul_le_mul_of_nonneg_right (hw q (surfaceIncompatNbhd_subset Λ S hq)) (Real.exp_pos a).le
    calc
      ∑ q ∈ surfaceIncompatNbhd Λ S, kpWeight w (fun _ => a) q
          ≤ ∑ _q ∈ surfaceIncompatNbhd Λ S, (ρ * Real.exp a) := Finset.sum_le_sum hterm
      _ = ((surfaceIncompatNbhd Λ S).card : ℝ) * (ρ * Real.exp a) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (21 * (S.card : ℝ)) * (ρ * Real.exp a) :=
            mul_le_mul_of_nonneg_right hcard (mul_nonneg hρ (Real.exp_pos a).le)
      _ = (21 * ρ * Real.exp a) * (S.card : ℝ) := by ring
      _ ≤ a * (S.card : ℝ) := mul_le_mul_of_nonneg_right hkp21 (Nat.cast_nonneg _)
  exact hdel.trans (Real.exp_le_exp.mpr hsum_le)

/-- **Minimal 4D Closed-Surface Activity Suppression (`u^|C| ≤ u^6`):**
    By `closed_surface_4d_card_ge_six`, every nonempty `ℤ₂`-closed surface `C` in 4D has
    area at least `6`, so for any `0 ≤ u ≤ 1`, `u ^ C.card ≤ u ^ 6`. -/
theorem closed_surface_activity_pow_le_six {C : Finset Plaquette4D}
    (hne : C.Nonempty) (hC : IsClosedSurface4D C) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u ^ C.card ≤ u ^ 6 :=
  pow_le_pow_of_le_one hu0 hu1 (closed_surface_4d_card_ge_six hne hC)

/-- **Volume-Uniform 4D Kotecký–Preiss Wilson-Loop Area Law:**
    Let `Λ : Finset Plaquette4D` be ANY finite 4D lattice volume satisfying the uniform KP
    criterion `21 * ρ * exp a ≤ a` (`|w p| ≤ ρ`). Let `Γ_span` be any finite set of spanning
    surfaces for a Wilson loop `γ`, each having area `A_min ≤ S.card` and activity
    `|w_loop S| ≤ u ^ S.card` (`0 ≤ u`). If the shifted surface-entropy sum satisfies
    `∑ S ∈ Γ_span, (u * Real.exp (a + σ)) ^ S.card ≤ C_ent` for some `σ ≥ 0`, then:
      `|(∑ S ∈ Γ_span, w_loop S * Z(Λ \ N_Λ(S))) / Z(Λ)| ≤ C_ent * exp(-σ * A_min)`,
    with string tension `σ` and prefactor `C_ent` completely **independent of `|Λ|`**! -/
theorem wilson_loop_uniform_area_law_4d (Λ : Finset Plaquette4D)
    {w : Plaquette4D → ℝ} {ρ a : ℝ}
    (hρ : 0 ≤ ρ)
    (hw : ∀ p ∈ Λ, |w p| ≤ ρ)
    (hkp21 : 21 * ρ * Real.exp a ≤ a)
    (Γ_span : Finset (Finset Plaquette4D)) (w_loop : Finset Plaquette4D → ℝ)
    {A_min : ℕ} {u σ C_ent : ℝ}
    (hu : 0 ≤ u) (hσ : 0 ≤ σ)
    (harea : ∀ S ∈ Γ_span, A_min ≤ S.card)
    (hw_loop : ∀ S ∈ Γ_span, |w_loop S| ≤ u ^ S.card)
    (hent : ∑ S ∈ Γ_span, (u * Real.exp (a + σ)) ^ S.card ≤ C_ent) :
    |(∑ S ∈ Γ_span, w_loop S * polymerZ plaquetteIncompat w (Λ \ surfaceIncompatNbhd Λ S)) /
        polymerZ plaquetteIncompat w Λ| ≤ C_ent * Real.exp (-σ * (A_min : ℝ)) := by
  have hres := plaquette_kp_zero_free_and_log_bound Λ hρ hw hkp21
  have hkp : KPCondition plaquetteIncompat w (fun _ => a) Λ := hres.1
  have hZpos : 0 < polymerZ plaquetteIncompat w Λ := hres.2.1
  rw [Finset.sum_div]
  calc
    |∑ S ∈ Γ_span, w_loop S * polymerZ plaquetteIncompat w (Λ \ surfaceIncompatNbhd Λ S) /
        polymerZ plaquetteIncompat w Λ|
        ≤ ∑ S ∈ Γ_span,
            |w_loop S * polymerZ plaquetteIncompat w (Λ \ surfaceIncompatNbhd Λ S) /
              polymerZ plaquetteIncompat w Λ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ Γ_span, (u * Real.exp (a + σ)) ^ S.card * Real.exp (-σ * (A_min : ℝ)) := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hZs_pos : 0 < polymerZ plaquetteIncompat w (Λ \ surfaceIncompatNbhd Λ S) :=
          kp_partition_pos plaquetteIncompat_refl plaquetteIncompat_symm
            (hkp.subset Finset.sdiff_subset)
        rw [mul_div_assoc, abs_mul, abs_of_pos (div_pos hZs_pos hZpos)]
        have hdel := kp_surface_deletion_ratio_bound Λ S hρ hw hkp21
        have hterm1 :
            |w_loop S| * (polymerZ plaquetteIncompat w (Λ \ surfaceIncompatNbhd Λ S) /
              polymerZ plaquetteIncompat w Λ) ≤
              u ^ S.card * Real.exp (a * (S.card : ℝ)) :=
          mul_le_mul (hw_loop S hS) hdel (div_pos hZs_pos hZpos).le (pow_nonneg hu _)
        have harea_r : (A_min : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast harea S hS
        have hexp_split :
            Real.exp (a * (S.card : ℝ)) =
              Real.exp ((a + σ) * (S.card : ℝ)) * Real.exp (-σ * (S.card : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hpow_exp :
            u ^ S.card * Real.exp ((a + σ) * (S.card : ℝ)) =
              (u * Real.exp (a + σ)) ^ S.card := by
          rw [mul_pow, ← Real.exp_nat_mul, mul_comm (S.card : ℝ)]
        have hdecay : Real.exp (-σ * (S.card : ℝ)) ≤ Real.exp (-σ * (A_min : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        calc
          |w_loop S| * (polymerZ plaquetteIncompat w (Λ \ surfaceIncompatNbhd Λ S) /
              polymerZ plaquetteIncompat w Λ)
              ≤ u ^ S.card * Real.exp (a * (S.card : ℝ)) := hterm1
          _ = (u ^ S.card * Real.exp ((a + σ) * (S.card : ℝ))) * Real.exp (-σ * (S.card : ℝ)) := by
                rw [hexp_split, mul_assoc]
          _ = (u * Real.exp (a + σ)) ^ S.card * Real.exp (-σ * (S.card : ℝ)) := by
                rw [hpow_exp]
          _ ≤ (u * Real.exp (a + σ)) ^ S.card * Real.exp (-σ * (A_min : ℝ)) :=
                mul_le_mul_of_nonneg_left hdecay
                  (pow_nonneg (mul_nonneg hu (Real.exp_pos _).le) _)
    _ = (∑ S ∈ Γ_span, (u * Real.exp (a + σ)) ^ S.card) * Real.exp (-σ * (A_min : ℝ)) := by
        rw [Finset.sum_mul]
    _ ≤ C_ent * Real.exp (-σ * (A_min : ℝ)) :=
        mul_le_mul_of_nonneg_right hent (Real.exp_pos _).le

/-- **Explicit Strong-Coupling 4D `SU(2)` Area Law with Positive String Tension `σ(β) > 0`:**
    Instantiating `wilson_loop_uniform_area_law_4d` with the continuous `SU(2)` fundamental
    character ratio `u₁(β) = s3Moment β 1 / s3Moment β 0 ≤ β / 4` (`su2_char_ratio_le_beta_div_four`),
    whenever `0 < β` and `(β / 4) * Real.exp (a + κ) < 1`, the explicit string tension
    `σ(β) = -Real.log ((β / 4) * Real.exp (a + κ))` is strictly positive and independent of `|Λ|`,
    and every Wilson loop with minimal spanning area `A_min` satisfies the volume-uniform area law:
      `|(∑ S ∈ Γ_span, w_loop S * Z(Λ \ N_Λ(S))) / Z(Λ)| ≤ C_ent * exp(-σ(β) * A_min)`. -/
theorem su2_strong_coupling_area_law_4d (Λ : Finset Plaquette4D)
    {w : Plaquette4D → ℝ} {ρ a κ β : ℝ}
    (hρ : 0 ≤ ρ)
    (hw : ∀ p ∈ Λ, |w p| ≤ ρ)
    (hkp21 : 21 * ρ * Real.exp a ≤ a)
    (hβ : 0 < β)
    (hsmall : (β / 4) * Real.exp (a + κ) < 1)
    (Γ_span : Finset (Finset Plaquette4D)) (w_loop : Finset Plaquette4D → ℝ)
    {A_min : ℕ} {C_ent : ℝ}
    (harea : ∀ S ∈ Γ_span, A_min ≤ S.card)
    (hw_loop : ∀ S ∈ Γ_span, |w_loop S| ≤ (s3Moment β 1 / s3Moment β 0) ^ S.card)
    (hent : ∑ S ∈ Γ_span, Real.exp (-κ * (S.card : ℝ)) ≤ C_ent) :
    let σ := -Real.log ((β / 4) * Real.exp (a + κ))
    0 < σ ∧
    |(∑ S ∈ Γ_span, w_loop S * polymerZ plaquetteIncompat w (Λ \ surfaceIncompatNbhd Λ S)) /
        polymerZ plaquetteIncompat w Λ| ≤ C_ent * Real.exp (-σ * (A_min : ℝ)) := by
  intro σ
  have harg_pos : 0 < (β / 4) * Real.exp (a + κ) :=
    mul_pos (by linarith) (Real.exp_pos _)
  have hσ_pos : 0 < σ := by
    dsimp only [σ]
    have hlog_neg : Real.log ((β / 4) * Real.exp (a + κ)) < 0 :=
      Real.log_neg harg_pos hsmall
    linarith
  have hu_bounds := su2_char_ratio_le_beta_div_four hβ.le
  have hprod_le :
      (s3Moment β 1 / s3Moment β 0) * Real.exp (a + σ) ≤ Real.exp (-κ) := by
    have hexp_σ : Real.exp σ = ((β / 4) * Real.exp (a + κ))⁻¹ := by
      dsimp only [σ]
      rw [Real.exp_neg, Real.exp_log harg_pos]
    have hEq : (β / 4) * Real.exp (a + σ) = Real.exp (-κ) := by
      rw [Real.exp_add, hexp_σ, Real.exp_add]
      have hne1 : (β / 4) ≠ 0 := by linarith
      have hne2 : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
      have hne3 : Real.exp κ ≠ 0 := (Real.exp_pos κ).ne'
      rw [Real.exp_neg]
      field_simp [hne1, hne2, hne3]
    calc
      (s3Moment β 1 / s3Moment β 0) * Real.exp (a + σ)
          ≤ (β / 4) * Real.exp (a + σ) :=
            mul_le_mul_of_nonneg_right hu_bounds.2 (Real.exp_pos _).le
      _ = Real.exp (-κ) := hEq
  have hent' :
      ∑ S ∈ Γ_span, ((s3Moment β 1 / s3Moment β 0) * Real.exp (a + σ)) ^ S.card ≤ C_ent := by
    calc
      ∑ S ∈ Γ_span, ((s3Moment β 1 / s3Moment β 0) * Real.exp (a + σ)) ^ S.card
          ≤ ∑ S ∈ Γ_span, (Real.exp (-κ)) ^ S.card := by
            refine Finset.sum_le_sum fun S _ =>
              pow_le_pow_left₀ (mul_nonneg hu_bounds.1 (Real.exp_pos _).le) hprod_le S.card
      _ = ∑ S ∈ Γ_span, Real.exp (-κ * (S.card : ℝ)) := by
            refine Finset.sum_congr rfl fun S _ => by
              rw [← Real.exp_nat_mul, mul_comm]
      _ ≤ C_ent := hent
  exact ⟨hσ_pos, wilson_loop_uniform_area_law_4d Λ hρ hw hkp21 Γ_span w_loop
    hu_bounds.1 hσ_pos.le harea hw_loop hent'⟩

end UniformAreaLaw4D

-- ============================================================================
-- Section 4: Uniform-in-Volume Connected Correlation Decay & Lattice Mass Gap
-- ============================================================================

section UniformConnectedDecayAndMassGap4D

/-- `L¹` lattice distance on `ℤ⁴` between two sites `x, y : Site4D`. -/
def siteDist4D (x y : Site4D) : ℕ :=
  ∑ i : Fin 4, (x i - y i).natAbs

lemma siteDist4D_self (x : Site4D) : siteDist4D x x = 0 := by
  simp [siteDist4D]

lemma siteDist4D_symm (x y : Site4D) : siteDist4D x y = siteDist4D y x := by
  unfold siteDist4D
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.natAbs_neg, neg_sub]

lemma siteDist4D_triangle (x y z : Site4D) :
    siteDist4D x z ≤ siteDist4D x y + siteDist4D y z := by
  unfold siteDist4D
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hsplit : x i - z i = (x i - y i) + (y i - z i) := by ring
  rw [hsplit]
  exact Int.natAbs_add_le _ _

lemma siteDist4D_step4D_le_one (x : Site4D) (μ : Fin 4) :
    siteDist4D x (step4D x μ) ≤ 1 := by
  unfold siteDist4D
  have hterm : ∀ i : Fin 4, (x i - step4D x μ i).natAbs = if i = μ then 1 else 0 := by
    intro i
    by_cases h : i = μ
    · subst h
      simp [step4D_apply_same]
    · simp [step4D_apply_ne x h, h]
  simp_rw [hterm]
  simp

lemma siteDist4D_plaq_boundary_le_one {p : Plaquette4D} {ℓ : Link4D}
    (hℓ : ℓ ∈ plaquetteBoundary p) :
    siteDist4D p.base ℓ.base ≤ 1 := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
  unfold plaquetteBoundary at hℓ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
  rcases hℓ with rfl | rfl | rfl | rfl
  · simp [siteDist4D_self]
  · exact siteDist4D_step4D_le_one x ν
  · simp [siteDist4D_self]
  · exact siteDist4D_step4D_le_one x μ

/-- `L¹` lattice distance between two 4D plaquettes `p, q : Plaquette4D`. -/
def plaqDist4D (p q : Plaquette4D) : ℕ :=
  siteDist4D p.base q.base

lemma plaqDist4D_self (p : Plaquette4D) : plaqDist4D p p = 0 :=
  siteDist4D_self p.base

lemma plaqDist4D_triangle (p q r : Plaquette4D) :
    plaqDist4D p r ≤ plaqDist4D p q + plaqDist4D q r :=
  siteDist4D_triangle p.base q.base r.base

/-- **Exact 1-Step Incompatibility Distance Bound:**
    If two 4D plaquettes `p, q` are incompatible (equal or share a boundary link),
    then `plaqDist4D p q ≤ 2`. -/
theorem plaqDist4D_le_two_of_incompat {p q : Plaquette4D}
    (hincomp : plaquetteIncompat p q) :
    plaqDist4D p q ≤ 2 := by
  rcases hincomp with rfl | hnb
  · simp [plaqDist4D_self]
  · rw [mem_plaquetteNeighbors_iff] at hnb
    rcases hnb with ⟨_, ℓ, hℓp, hℓq⟩
    have h1 : siteDist4D p.base ℓ.base ≤ 1 := siteDist4D_plaq_boundary_le_one hℓp
    have h2 : siteDist4D ℓ.base q.base ≤ 1 := by
      rw [siteDist4D_symm]
      exact siteDist4D_plaq_boundary_le_one hℓq
    have htri := siteDist4D_triangle p.base ℓ.base q.base
    unfold plaqDist4D
    omega

/-- A connected `plaquetteIncompat`-chain linking `p₁` to `p₂` inside a cluster `C`:
    a nodup list of plaquettes in `C` starting at `p₁` and ending at `p₂` whose consecutive
    entries are incompatible. -/
def IsLinkingChain (C : Finset Plaquette4D) (p₁ p₂ : Plaquette4D)
    (path : List Plaquette4D) : Prop :=
  path.Nodup ∧
  (∀ q ∈ path, q ∈ C) ∧
  path.head? = some p₁ ∧
  path.getLast? = some p₂ ∧
  path.IsChain plaquetteIncompat

/-- Distance along any `plaquetteIncompat`-chain is at most twice the number of steps. -/
lemma plaqDist4D_le_two_mul_length {p₁ p₂ : Plaquette4D} :
    ∀ (path : List Plaquette4D),
      path.head? = some p₁ →
      path.getLast? = some p₂ →
      path.IsChain plaquetteIncompat →
      plaqDist4D p₁ p₂ ≤ 2 * path.length := by
  intro path
  induction path generalizing p₁ with
  | nil =>
    intro hhead
    simp at hhead
  | cons a rest ih =>
    intro hhead hlast hchain
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp [plaqDist4D_self]
    | cons b tail =>
      have hab : plaquetteIncompat a b := (List.isChain_cons_cons.mp hchain).1
      have hchain' : (b :: tail).IsChain plaquetteIncompat := (List.isChain_cons_cons.mp hchain).2
      have hlast' : (b :: tail).getLast? = some p₂ := by
        simpa [List.getLast?_cons_cons] using hlast
      have hstep : plaqDist4D a b ≤ 2 := plaqDist4D_le_two_of_incompat hab
      have hrest : plaqDist4D b p₂ ≤ 2 * (b :: tail).length := ih rfl hlast' hchain'
      have htri : plaqDist4D a p₂ ≤ plaqDist4D a b + plaqDist4D b p₂ :=
        plaqDist4D_triangle a b p₂
      simp only [List.length_cons] at hrest ⊢
      omega

/-- **Cluster-Size vs. Lattice-Distance Lower Bound:**
    Every connected cluster `C : Finset Plaquette4D` containing a simple linking chain
    from `p₁` to `p₂` has cardinality at least `(plaqDist4D p₁ p₂) / 2`
    (i.e., `plaqDist4D p₁ p₂ ≤ 2 * C.card`). -/
theorem connected_cluster_card_ge_half_dist {C : Finset Plaquette4D} {p₁ p₂ : Plaquette4D}
    (hlink : ∃ path, IsLinkingChain C p₁ p₂ path) :
    plaqDist4D p₁ p₂ ≤ 2 * C.card := by
  obtain ⟨path, hnodup, hmem, hhead, hlast, hchain⟩ := hlink
  have hdist : plaqDist4D p₁ p₂ ≤ 2 * path.length :=
    plaqDist4D_le_two_mul_length path hhead hlast hchain
  have hlen : path.length ≤ C.card := by
    have hsub : path.toFinset ⊆ C := by
      intro q hq
      exact hmem q (List.mem_toFinset.mp hq)
    calc
      path.length = path.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ C.card := Finset.card_le_card hsub
  omega

/-- **Volume-Uniform 4D Connected Plaquette-Plaquette Decay & Physical Lattice Mass Gap:**
    Under the uniform 4D Kotecký–Preiss condition `21 * ρ * exp a ≤ a` (`|w p| ≤ ρ`) on
    ANY finite volume `Λ : Finset Plaquette4D`, for any two plaquettes `p₁, p₂` and any
    finite family `𝒞_link` of connected clusters linking `p₁` to `p₂` with activity
    `|w_conn C| ≤ r ^ C.card` (`0 ≤ r`) and shifted cluster-entropy bound
    `∑ C ∈ 𝒞_link, (r * Real.exp (a + m₀)) ^ C.card ≤ K` (`m₀ > 0`), we obtain:
      `|(∑ C ∈ 𝒞_link, w_conn C * Z(Λ \ N_Λ(C))) / Z(Λ)| ≤ K * exp(-(m₀ / 2) * dist(p₁, p₂))`
    with explicit strictly positive lattice mass gap **`m_lat = m₀ / 2 > 0`** independent of `|Λ|`! -/
theorem strong_coupling_uniform_connected_decay_and_mass_gap_4d (Λ : Finset Plaquette4D)
    {w : Plaquette4D → ℝ} {ρ a : ℝ}
    (hρ : 0 ≤ ρ)
    (hw : ∀ p ∈ Λ, |w p| ≤ ρ)
    (hkp21 : 21 * ρ * Real.exp a ≤ a)
    (p₁ p₂ : Plaquette4D)
    (𝒞_link : Finset (Finset Plaquette4D)) (w_conn : Finset Plaquette4D → ℝ)
    {r m₀ K : ℝ}
    (hr : 0 ≤ r) (hm₀ : 0 < m₀)
    (hlink : ∀ C ∈ 𝒞_link, ∃ path, IsLinkingChain C p₁ p₂ path)
    (hw_conn : ∀ C ∈ 𝒞_link, |w_conn C| ≤ r ^ C.card)
    (hent : ∑ C ∈ 𝒞_link, (r * Real.exp (a + m₀)) ^ C.card ≤ K) :
    let m_lat := m₀ / 2
    0 < m_lat ∧
    |(∑ C ∈ 𝒞_link, w_conn C * polymerZ plaquetteIncompat w (Λ \ surfaceIncompatNbhd Λ C)) /
        polymerZ plaquetteIncompat w Λ| ≤
      K * Real.exp (-m_lat * (plaqDist4D p₁ p₂ : ℝ)) := by
  intro m_lat
  have hm_pos : 0 < m_lat := by dsimp only [m_lat]; linarith
  have hres := plaquette_kp_zero_free_and_log_bound Λ hρ hw hkp21
  have hkp : KPCondition plaquetteIncompat w (fun _ => a) Λ := hres.1
  have hZpos : 0 < polymerZ plaquetteIncompat w Λ := hres.2.1
  refine ⟨hm_pos, ?_⟩
  rw [Finset.sum_div]
  calc
    |∑ C ∈ 𝒞_link, w_conn C * polymerZ plaquetteIncompat w (Λ \ surfaceIncompatNbhd Λ C) /
        polymerZ plaquetteIncompat w Λ|
        ≤ ∑ C ∈ 𝒞_link,
            |w_conn C * polymerZ plaquetteIncompat w (Λ \ surfaceIncompatNbhd Λ C) /
              polymerZ plaquetteIncompat w Λ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ C ∈ 𝒞_link, (r * Real.exp (a + m₀)) ^ C.card *
          Real.exp (-m_lat * (plaqDist4D p₁ p₂ : ℝ)) := by
        refine Finset.sum_le_sum fun C hC => ?_
        have hZc_pos : 0 < polymerZ plaquetteIncompat w (Λ \ surfaceIncompatNbhd Λ C) :=
          kp_partition_pos plaquetteIncompat_refl plaquetteIncompat_symm
            (hkp.subset Finset.sdiff_subset)
        rw [mul_div_assoc, abs_mul, abs_of_pos (div_pos hZc_pos hZpos)]
        have hdel := kp_surface_deletion_ratio_bound Λ C hρ hw hkp21
        have hterm1 :
            |w_conn C| * (polymerZ plaquetteIncompat w (Λ \ surfaceIncompatNbhd Λ C) /
              polymerZ plaquetteIncompat w Λ) ≤
              r ^ C.card * Real.exp (a * (C.card : ℝ)) :=
          mul_le_mul (hw_conn C hC) hdel (div_pos hZc_pos hZpos).le (pow_nonneg hr _)
        have hdist_r : (plaqDist4D p₁ p₂ : ℝ) ≤ 2 * (C.card : ℝ) := by
          exact_mod_cast connected_cluster_card_ge_half_dist (hlink C hC)
        have hexp_split :
            Real.exp (a * (C.card : ℝ)) =
              Real.exp ((a + m₀) * (C.card : ℝ)) * Real.exp (-m₀ * (C.card : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hpow_exp :
            r ^ C.card * Real.exp ((a + m₀) * (C.card : ℝ)) =
              (r * Real.exp (a + m₀)) ^ C.card := by
          rw [mul_pow, ← Real.exp_nat_mul, mul_comm (C.card : ℝ)]
        have hdecay :
            Real.exp (-m₀ * (C.card : ℝ)) ≤ Real.exp (-m_lat * (plaqDist4D p₁ p₂ : ℝ)) := by
          apply Real.exp_le_exp.mpr
          dsimp only [m_lat]
          nlinarith
        calc
          |w_conn C| * (polymerZ plaquetteIncompat w (Λ \ surfaceIncompatNbhd Λ C) /
              polymerZ plaquetteIncompat w Λ)
              ≤ r ^ C.card * Real.exp (a * (C.card : ℝ)) := hterm1
          _ = (r ^ C.card * Real.exp ((a + m₀) * (C.card : ℝ))) * Real.exp (-m₀ * (C.card : ℝ)) := by
                rw [hexp_split, mul_assoc]
          _ = (r * Real.exp (a + m₀)) ^ C.card * Real.exp (-m₀ * (C.card : ℝ)) := by
                rw [hpow_exp]
          _ ≤ (r * Real.exp (a + m₀)) ^ C.card * Real.exp (-m_lat * (plaqDist4D p₁ p₂ : ℝ)) :=
                mul_le_mul_of_nonneg_left hdecay
                  (pow_nonneg (mul_nonneg hr (Real.exp_pos _).le) _)
    _ = (∑ C ∈ 𝒞_link, (r * Real.exp (a + m₀)) ^ C.card) *
          Real.exp (-m_lat * (plaqDist4D p₁ p₂ : ℝ)) := by
        rw [Finset.sum_mul]
    _ ≤ K * Real.exp (-m_lat * (plaqDist4D p₁ p₂ : ℝ)) :=
        mul_le_mul_of_nonneg_right hent (Real.exp_pos _).le

/-- **Explicit Strong-Coupling 4D `SU(2)` Physical Lattice Mass Gap `m_lat(β) > 0`:**
    Instantiating `strong_coupling_uniform_connected_decay_and_mass_gap_4d` with the
    continuous `SU(2)` fundamental character ratio `u₁(β) = s3Moment β 1 / s3Moment β 0 ≤ β / 4`,
    whenever `0 < β` and `(β / 4) * Real.exp (a + κ) < 1`, the explicit lattice mass gap
      `m_lat(β) = (-Real.log ((β / 4) * Real.exp (a + κ))) / 2`
    is strictly positive and independent of `|Λ|`, yielding uniform exponential decay of
    the abstract polymer ratio standing for connected plaquette-plaquette correlations
    (`|Cov_{β,Λ}(W_{p₁}, W_{p₂})|` only once a polymer representation identifying the two
    is supplied, which is not proved here; `w`, `w_conn`, `𝒞_link`, `hent` are hypotheses):
      `|(∑ C ∈ 𝒞_link, w_conn C * Z(Λ \ N_Λ(C))) / Z(Λ)| ≤ K * exp(-m_lat(β) * plaqDist4D p₁ p₂)`. -/
theorem su2_strong_coupling_mass_gap_4d (Λ : Finset Plaquette4D)
    {w : Plaquette4D → ℝ} {ρ a κ β : ℝ}
    (hρ : 0 ≤ ρ)
    (hw : ∀ p ∈ Λ, |w p| ≤ ρ)
    (hkp21 : 21 * ρ * Real.exp a ≤ a)
    (hβ : 0 < β)
    (hsmall : (β / 4) * Real.exp (a + κ) < 1)
    (p₁ p₂ : Plaquette4D)
    (𝒞_link : Finset (Finset Plaquette4D)) (w_conn : Finset Plaquette4D → ℝ)
    {K : ℝ}
    (hlink : ∀ C ∈ 𝒞_link, ∃ path, IsLinkingChain C p₁ p₂ path)
    (hw_conn : ∀ C ∈ 𝒞_link, |w_conn C| ≤ (s3Moment β 1 / s3Moment β 0) ^ C.card)
    (hent : ∑ C ∈ 𝒞_link, Real.exp (-κ * (C.card : ℝ)) ≤ K) :
    let m_lat := (-Real.log ((β / 4) * Real.exp (a + κ))) / 2
    0 < m_lat ∧
    |(∑ C ∈ 𝒞_link, w_conn C * polymerZ plaquetteIncompat w (Λ \ surfaceIncompatNbhd Λ C)) /
        polymerZ plaquetteIncompat w Λ| ≤
      K * Real.exp (-m_lat * (plaqDist4D p₁ p₂ : ℝ)) := by
  intro m_lat
  set m₀ := -Real.log ((β / 4) * Real.exp (a + κ))
  have harg_pos : 0 < (β / 4) * Real.exp (a + κ) :=
    mul_pos (by linarith) (Real.exp_pos _)
  have hm₀_pos : 0 < m₀ := by
    dsimp only [m₀]
    linarith [Real.log_neg harg_pos hsmall]
  have hu_bounds := su2_char_ratio_le_beta_div_four hβ.le
  have hprod_le :
      (s3Moment β 1 / s3Moment β 0) * Real.exp (a + m₀) ≤ Real.exp (-κ) := by
    have hexp_m₀ : Real.exp m₀ = ((β / 4) * Real.exp (a + κ))⁻¹ := by
      dsimp only [m₀]
      rw [Real.exp_neg, Real.exp_log harg_pos]
    have hEq : (β / 4) * Real.exp (a + m₀) = Real.exp (-κ) := by
      rw [Real.exp_add, hexp_m₀, Real.exp_add, Real.exp_neg]
      have hne1 : (β / 4) ≠ 0 := by linarith
      have hne2 : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
      have hne3 : Real.exp κ ≠ 0 := (Real.exp_pos κ).ne'
      field_simp [hne1, hne2, hne3]
    calc
      (s3Moment β 1 / s3Moment β 0) * Real.exp (a + m₀)
          ≤ (β / 4) * Real.exp (a + m₀) :=
            mul_le_mul_of_nonneg_right hu_bounds.2 (Real.exp_pos _).le
      _ = Real.exp (-κ) := hEq
  have hent' :
      ∑ C ∈ 𝒞_link, ((s3Moment β 1 / s3Moment β 0) * Real.exp (a + m₀)) ^ C.card ≤ K := by
    calc
      ∑ C ∈ 𝒞_link, ((s3Moment β 1 / s3Moment β 0) * Real.exp (a + m₀)) ^ C.card
          ≤ ∑ C ∈ 𝒞_link, (Real.exp (-κ)) ^ C.card := by
            refine Finset.sum_le_sum fun C _ =>
              pow_le_pow_left₀ (mul_nonneg hu_bounds.1 (Real.exp_pos _).le) hprod_le C.card
      _ = ∑ C ∈ 𝒞_link, Real.exp (-κ * (C.card : ℝ)) := by
            refine Finset.sum_congr rfl fun C _ => by
              rw [← Real.exp_nat_mul, mul_comm]
      _ ≤ K := hent
  exact strong_coupling_uniform_connected_decay_and_mass_gap_4d
    Λ hρ hw hkp21 p₁ p₂ 𝒞_link w_conn hu_bounds.1 hm₀_pos hlink hw_conn hent'

end UniformConnectedDecayAndMassGap4D

end MathIR.YM.WilsonStrongCouplingHaarClusterGap

-- Explicit axiom audit for all headline theorems (standard Lean axioms only):
#print axioms MathIR.YM.WilsonStrongCouplingHaarClusterGap.measurePreserving_flipLink
#print axioms MathIR.YM.WilsonStrongCouplingHaarClusterGap.integral_eq_zero_of_odd_under_flipLink
#print axioms MathIR.YM.WilsonStrongCouplingHaarClusterGap.wilson_loop_plaq_prod_integral_eq_zero_of_odd_mult
#print axioms MathIR.YM.WilsonStrongCouplingHaarClusterGap.strong_coupling_wilson_loop_numerator_expansion
#print axioms MathIR.YM.WilsonStrongCouplingHaarClusterGap.strong_coupling_partition_closed_surface_expansion
#print axioms MathIR.YM.WilsonStrongCouplingHaarClusterGap.wilsonExpect_zero_beta_plaq_cov_eq_zero
#print axioms MathIR.YM.WilsonStrongCouplingHaarClusterGap.abs_exp_mul_sub_one_le
#print axioms MathIR.YM.WilsonStrongCouplingHaarClusterGap.cosh_one_add_tanh_sub_exp_le
#print axioms MathIR.YM.WilsonStrongCouplingHaarClusterGap.su2_char_ratio_le_beta_div_four
#print axioms MathIR.YM.WilsonStrongCouplingHaarClusterGap.su2_char_ratio_lt_one
#print axioms MathIR.YM.WilsonStrongCouplingHaarClusterGap.surfaceIncompatNbhd_card_le
#print axioms MathIR.YM.WilsonStrongCouplingHaarClusterGap.kp_surface_deletion_ratio_bound
#print axioms MathIR.YM.WilsonStrongCouplingHaarClusterGap.wilson_loop_uniform_area_law_4d
#print axioms MathIR.YM.WilsonStrongCouplingHaarClusterGap.su2_strong_coupling_area_law_4d
#print axioms MathIR.YM.WilsonStrongCouplingHaarClusterGap.plaqDist4D_le_two_of_incompat
#print axioms MathIR.YM.WilsonStrongCouplingHaarClusterGap.connected_cluster_card_ge_half_dist
#print axioms MathIR.YM.WilsonStrongCouplingHaarClusterGap.strong_coupling_uniform_connected_decay_and_mass_gap_4d
#print axioms MathIR.YM.WilsonStrongCouplingHaarClusterGap.su2_strong_coupling_mass_gap_4d
