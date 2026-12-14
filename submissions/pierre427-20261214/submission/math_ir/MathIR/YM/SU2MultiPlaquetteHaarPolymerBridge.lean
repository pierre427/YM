/-
  MathIR/YM/SU2MultiPlaquetteHaarPolymerBridge.lean
  --------------------------------------------------
  Multi-Plaquette Non-Abelian `SU(2)` Haar Polymer Expansion & Zero-Hypothesis
  4D Strong-Coupling Kotecký–Preiss Cluster Theorem (`leanprover/lean4:v4.32.0`,
  Mathlib-backed, zero `sorry`, zero warnings, standard axioms only,
  `scope: "exploratory_research"`).

  Discharges Critical-Path Gap 1:
    1. **Exact Multi-Plaquette Character Expansion of the Finite-Volume `SU(2)`
       Wilson Partition Function:**
       - Realizes every `SU(2)` irreducible character `χ_n` directly as a continuous
         class function `su2CharOnSU2 n u := su2CharPoly n (SU2.halfTr u)` on `SU2`,
         with `|su2CharOnSU2 n u| ≤ n + 1`, exact Haar orthogonality, and exact
         pointwise Wilson Boltzmann expansion from `wilson_character_ratio_expansion_hasSum`.
       - By finite products of absolutely summable series and dominated convergence
         against the compact product Haar measure `prodHaar L su2HaarOnSU2`, proves
         the exact multi-plaquette expansion:
           `wilsonZ (prodHaar L su2HaarOnSU2) β P =`
           `(wilsonCharCoeff β 0) ^ P.card *`
           `∑' j : P → ℕ, (∏ p ∈ supp j, (j p + 1) * wilsonCharRatio β (j p)) *`
           `  ∫ U, ∏ p ∈ supp j, su2CharOnSU2 (j p) (plaqHolonomy U p) ∂(prodHaar L su2HaarOnSU2)`.
    2. **Exact Haar Link-Vanishing (No Dangling Boundary Edges) & Connected-Component
       Factorization into Non-Abelian Polymers:**
       - `haar_prod_su2Char_vanishes_of_dangling_link`: whenever a link `ℓ` is
         touched by a unique plaquette `p₀ ∈ S` with nontrivial spin `j p₀ ≥ 1`
         (appearing once on `p₀`), the multi-link product Haar integral vanishes
         identically (`= 0`).
       - `haar_prod_su2Char_factorize_disjoint` & `haar_prod_su2Char_factorize_finset`:
         for any pairwise link-disjoint plaquette supports, the product Haar
         integral factors identically into the product of component Haar integrals.
    3. **Actual Multi-Link Haar Activity Bound & Zero-Hypothesis 4D KP Convergence:**
       - Derives the genuine non-Abelian polymer activity bound
         `|nonAbelianPolymerTerm β S j| ≤ ∏ p ∈ S, (j p + 1)^2 * |wilsonCharRatio β (j p)|`
         and spin-summed polymer weight bound
         `|nonAbelianPolymerWeight β S| ≤ (su2SpinSummedRho β) ^ S.card`
         with `su2SpinSummedRho β ≤ 4 * β * exp(5 * β)` directly from `prodHaar`.
       - Embeds every finite 4D hypercubic plaquette region `Λ : Finset Plaquette4D`
         into the exact `SU(2)` lattice gauge theory, proves the exact polymer
         partition function identity
         `wilsonZ4D Λ β / (wilsonCharCoeff β 0) ^ Λ.card = polymerZ polymerIncompat (nonAbelianPolymerWeight4D Λ β) (polymers4D Λ)`,
         and plugs directly into `KoteckyPreissPolymerConvergenceBridge` and
         `WilsonStrongCouplingAndOSSpectralBridge.rootedClusters4D_card_le` (`400^{A-1}`)
         to establish an unconditional, zero-hypothesis 4D `SU(2)` strong-coupling
         convergence window `0 < β ≤ su2MultiPlaqBeta0`, strict positivity `wilsonZ4D Λ β > 0`,
         and volume-uniform free-energy bound
         `|Real.log (wilsonZ4D Λ β / (wilsonCharCoeff β 0) ^ Λ.card)| ≤ C(β) * Λ.card`.

  `what_it_does_not_establish`:
    - Does NOT establish the continuum limit (`β → ∞`), asymptotic freedom, or a
      positive continuum 4D Yang–Mills mass gap; strong-coupling KP convergence
      holds on the explicit window `0 < β ≤ su2MultiPlaqBeta0`.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2WeylCharacterBridge
import MathIR.YM.SU2AllOrderCharacterDecayBridge
import MathIR.YM.SU2HaarWeylPushforwardBridge
import MathIR.YM.SU2WilsonMeasureAndGaugeBridge
import MathIR.YM.SU2ProductHaarWilsonAreaLawBridge
import MathIR.YM.KoteckyPreissPolymerConvergenceBridge
import MathIR.YM.WilsonStrongCouplingAndOSSpectralBridge

set_option maxHeartbeats 600000

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonAreaLaw
open MathIR.YM.KoteckyPreissPolymerConvergence
open MathIR.YM.WilsonStrongCouplingAndOSSpectral

namespace MathIR.YM.SU2MultiPlaquetteHaarPolymer

-- ============================================================================
-- Section 1: SU(2) Irreducible Characters as Continuous Class Functions on SU2
-- ============================================================================

section SU2CharOnGroup

/-- Chebyshev-of-the-second-kind polynomial `U_n(x)` representing the spin-`n/2`
    irreducible `SU(2)` character as a polynomial in `x = (1/2) Re Tr(u)`. -/
def su2CharPoly : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * su2CharPoly (n + 1) x - su2CharPoly n x

/-- Exact identification `su2CharPoly n (cos θ) = su2Char n θ` for all `n : ℕ, θ : ℝ`. -/
theorem su2CharPoly_cos : ∀ (n : ℕ) (θ : ℝ), su2CharPoly n (Real.cos θ) = su2Char n θ
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, θ => by
    simp only [su2CharPoly, su2Char, su2CharPoly_cos (n + 1) θ, su2CharPoly_cos n θ]

/-- Continuity of `su2CharPoly n` on `ℝ`. -/
theorem continuous_su2CharPoly : ∀ n : ℕ, Continuous (su2CharPoly n)
  | 0 => continuous_const
  | 1 => continuous_const.mul continuous_id
  | n + 2 =>
    ((continuous_const.mul continuous_id).mul (continuous_su2CharPoly (n + 1))).sub
      (continuous_su2CharPoly n)

/-- Spin-`n/2` irreducible `SU(2)` character evaluated directly on `u : SU2`. -/
def su2CharOnSU2 (n : ℕ) (u : SU2) : ℝ :=
  su2CharPoly n (SU2.halfTr u)

@[simp] lemma su2CharOnSU2_zero (u : SU2) : su2CharOnSU2 0 u = 1 := rfl

lemma measurable_su2CharOnSU2 (n : ℕ) : Measurable (su2CharOnSU2 n) :=
  (continuous_su2CharPoly n).measurable.comp SU2.measurable_halfTr

lemma su2CharOnSU2_eq_su2Char_arccos (n : ℕ) (u : SU2) :
    su2CharOnSU2 n u = su2Char n (Real.arccos (SU2.halfTr u)) := by
  unfold su2CharOnSU2
  have hle := abs_le.mp (SU2.abs_halfTr_le_one u)
  rw [← su2CharPoly_cos n (Real.arccos (SU2.halfTr u)), Real.cos_arccos hle.1 hle.2]

/-- Exact sharp uniform character bound on `SU2`: `|χ_n(u)| ≤ n + 1`. -/
theorem abs_su2CharOnSU2_le (n : ℕ) (u : SU2) :
    |su2CharOnSU2 n u| ≤ (n + 1 : ℝ) := by
  rw [su2CharOnSU2_eq_su2Char_arccos]
  exact abs_su2Char_le n (Real.arccos (SU2.halfTr u))

lemma su2CharOnSU2_mul_comm (n : ℕ) (u v : SU2) :
    su2CharOnSU2 n (SU2.mul u v) = su2CharOnSU2 n (SU2.mul v u) := by
  simp only [su2CharOnSU2, SU2.halfTr_mul_comm]

lemma su2CharOnSU2_inv (n : ℕ) (u : SU2) :
    su2CharOnSU2 n (SU2.inv u) = su2CharOnSU2 n u := by
  simp only [su2CharOnSU2, SU2.halfTr_inv]

lemma su2CharOnSU2_conj (n : ℕ) (g u : SU2) :
    su2CharOnSU2 n (SU2.mul (SU2.mul g u) (SU2.inv g)) = su2CharOnSU2 n u := by
  simp only [su2CharOnSU2, SU2.halfTr_conj]

/-- Weyl integration formula on `su2HaarOnSU2` in `su2WeylAvg` form. -/
theorem su2HaarOnSU2_integral_halfTr_eq_su2WeylAvg {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ u, f (SU2.halfTr u) ∂su2HaarOnSU2 = su2WeylAvg (fun θ => f (Real.cos θ)) := by
  rw [su2HaarOnSU2_integral_halfTr_eq_semicircle hf, ← su2Haar_integral_halfReTr_eq_semicircle hf,
    su2Haar_integral_halfReTr_eq_su2WeylAvg hf]

/-- Exact `SU(2)` Haar character orthogonality on `su2HaarOnSU2`:
    `∫ u, χ_m(u) * χ_n(u) ∂su2HaarOnSU2 = if m = n then 1 else 0`. -/
theorem integral_su2CharOnSU2_orthogonality (m n : ℕ) :
    ∫ u, su2CharOnSU2 m u * su2CharOnSU2 n u ∂su2HaarOnSU2 = if m = n then 1 else 0 := by
  have hcont : Continuous (fun x : ℝ => su2CharPoly m x * su2CharPoly n x) :=
    (continuous_su2CharPoly m).mul (continuous_su2CharPoly n)
  have h := su2HaarOnSU2_integral_halfTr_eq_su2WeylAvg hcont
  simp only [su2CharPoly_cos] at h
  exact h.trans (su2Char_orthogonality m n)

/-- Every nontrivial `SU(2)` character (`n ≥ 1`) has zero Haar integral on `su2HaarOnSU2`. -/
theorem integral_su2CharOnSU2_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    ∫ u, su2CharOnSU2 n u ∂su2HaarOnSU2 = 0 := by
  have h := integral_su2CharOnSU2_orthogonality 0 n
  have hne : (0 : ℕ) ≠ n := by omega
  simpa only [su2CharOnSU2_zero, one_mul, if_neg hne] using h

/-- Right-shifted nontrivial `SU(2)` character vanishes under `su2HaarOnSU2`:
    `∫ u, χ_n(u * W) ∂su2HaarOnSU2 = 0` for all `n ≥ 1` and `W : SU2`. -/
theorem integral_su2CharOnSU2_mul_right_eq_zero {n : ℕ} (hn : 1 ≤ n) (W : SU2) :
    ∫ u, su2CharOnSU2 n (SU2.mul u W) ∂su2HaarOnSU2 = 0 := by
  have hmeas : Measurable (fun u : SU2 => SU2.mul u W) :=
    SU2.measurable_mul.comp (measurable_id.prodMk measurable_const)
  have hmap : Measure.map (fun u : SU2 => SU2.mul u W) su2HaarOnSU2 = su2HaarOnSU2 :=
    su2HaarOnSU2_mul_right_invariant W
  have hint := integral_map (μ := su2HaarOnSU2) hmeas.aemeasurable
    (measurable_su2CharOnSU2 n).aestronglyMeasurable
  rw [hmap] at hint
  rw [← hint]
  exact integral_su2CharOnSU2_eq_zero hn

/-- Left-shifted nontrivial `SU(2)` character vanishes under `su2HaarOnSU2`. -/
theorem integral_su2CharOnSU2_mul_left_eq_zero {n : ℕ} (hn : 1 ≤ n) (W : SU2) :
    ∫ u, su2CharOnSU2 n (SU2.mul W u) ∂su2HaarOnSU2 = 0 := by
  simp_rw [su2CharOnSU2_mul_comm n W]
  exact integral_su2CharOnSU2_mul_right_eq_zero hn W

/-- Exact pointwise `SU(2)` Wilson Boltzmann weight character expansion on `SU2`:
    `exp(β * halfTr u) = c₀(β) * ∑' n, (n + 1) * u_n(β) * χ_n(u)`. -/
theorem wilson_exp_halfTr_hasSum (β : ℝ) (u : SU2) :
    HasSum (fun n : ℕ => wilsonCharCoeff β 0 * ((n + 1 : ℝ) * wilsonCharRatio β n * su2CharOnSU2 n u))
      (Real.exp (β * SU2.halfTr u)) := by
  have hle := abs_le.mp (SU2.abs_halfTr_le_one u)
  have hcos : Real.cos (Real.arccos (SU2.halfTr u)) = SU2.halfTr u :=
    Real.cos_arccos hle.1 hle.2
  have h := wilson_character_ratio_expansion_hasSum β (Real.arccos (SU2.halfTr u))
  rw [hcos] at h
  refine h.congr_fun fun n => ?_
  rw [su2CharOnSU2_eq_su2Char_arccos]

/-- Normalized plaquette character-expansion coefficient `a_n(β) := (n + 1) * u_n(β)`. -/
noncomputable def plaqSpinCoeff (β : ℝ) (n : ℕ) : ℝ :=
  (n + 1 : ℝ) * wilsonCharRatio β n

@[simp] lemma plaqSpinCoeff_zero (β : ℝ) : plaqSpinCoeff β 0 = 1 := by
  simp [plaqSpinCoeff, wilsonCharRatio_zero]

/-- Normalized single-plaquette Boltzmann expansion:
    `HasSum (fun n => plaqSpinCoeff β n * su2CharOnSU2 n u) (Real.exp (β * SU2.halfTr u) / wilsonCharCoeff β 0)`. -/
theorem wilson_exp_halfTr_div_c0_hasSum (β : ℝ) (u : SU2) :
    HasSum (fun n : ℕ => plaqSpinCoeff β n * su2CharOnSU2 n u)
      (Real.exp (β * SU2.halfTr u) / wilsonCharCoeff β 0) := by
  have hc0 : wilsonCharCoeff β 0 ≠ 0 := (wilsonCharCoeff_zero_pos β).ne'
  have h := (wilson_exp_halfTr_hasSum β u).div_const (wilsonCharCoeff β 0)
  refine h.congr_fun fun n => ?_
  unfold plaqSpinCoeff
  field_simp [hc0]

/-- Uniform majorant for `|plaqSpinCoeff β n * su2CharOnSU2 n u|` independent of `u : SU2`. -/
noncomputable def plaqSpinMajorant (β : ℝ) (n : ℕ) : ℝ :=
  ((n + 1 : ℝ) ^ 2) * (|β| ^ n / (n.factorial : ℝ)) * Real.exp |β|

lemma plaqSpinMajorant_nonneg (β : ℝ) (n : ℕ) : 0 ≤ plaqSpinMajorant β n := by
  unfold plaqSpinMajorant; positivity

lemma summable_plaqSpinMajorant (β : ℝ) : Summable (plaqSpinMajorant β) :=
  (wilson_character_expansion_uniform_summable β).1

lemma abs_plaqSpinCoeff_mul_char_le (β : ℝ) (n : ℕ) (u : SU2) :
    |plaqSpinCoeff β n * su2CharOnSU2 n u| ≤ plaqSpinMajorant β n := by
  unfold plaqSpinCoeff plaqSpinMajorant
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ))]
  have h1 := abs_wilsonCharRatio_le_factorial β n
  have h2 := abs_su2CharOnSU2_le n u
  have h3 : |wilsonCharRatio β n| * |su2CharOnSU2 n u| ≤
      ((|β| ^ n / (n.factorial : ℝ)) * Real.exp |β|) * (n + 1 : ℝ) :=
    mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ))
  linarith

end SU2CharOnGroup

-- ============================================================================
-- Section 2: Exact Multi-Plaquette Character Expansion of `wilsonZ`
-- ============================================================================

section MultiPlaquetteCharacterExpansion

/-- Finite product of absolutely summable `ℕ`-series over a `Fintype` index set `ι`. -/
theorem prod_hasSum_pi {ι : Type*} [Fintype ι]
    (g : ι → ℕ → ℝ) (hsum : ∀ i : ι, Summable (fun n : ℕ => |g i n|)) :
    Summable (fun j : ι → ℕ => |∏ i : ι, g i (j i)|) ∧
    HasSum (fun j : ι → ℕ => ∏ i : ι, g i (j i)) (∏ i : ι, ∑' n : ℕ, g i n) := by
  classical
  -- Prove for `Fin k` by induction on `k`, then transport along `Fintype.equivFin ι`.
  have hfin : ∀ (k : ℕ) (f : Fin k → ℕ → ℝ),
      (∀ i : Fin k, Summable (fun n : ℕ => |f i n|)) →
      Summable (fun j : Fin k → ℕ => |∏ i : Fin k, f i (j i)|) ∧
      HasSum (fun j : Fin k → ℕ => ∏ i : Fin k, f i (j i)) (∏ i : Fin k, ∑' n : ℕ, f i n) := by
    intro k
    induction k with
    | zero =>
      intro f _
      refine ⟨(hasSum_fintype _).summable, ?_⟩
      simp
    | succ k ih =>
      intro f hf
      have hf0_abs : Summable (fun n : ℕ => |f 0 n|) := hf 0
      have hf0 : Summable (fun n : ℕ => f 0 n) :=
        Summable.of_norm (by simpa [Real.norm_eq_abs] using hf0_abs)
      obtain ⟨htail_abs, htail_sum⟩ := ih (fun i => f i.succ) (fun i => hf i.succ)
      let e : (Fin (k + 1) → ℕ) ≃ ℕ × (Fin k → ℕ) :=
        { toFun := fun j => (j 0, fun i => j i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun j => by
            funext i
            refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun ⟨a, b⟩ => by
            ext
            · simp
            · simp }
      have hprod_abs : Summable (fun p : ℕ × (Fin k → ℕ) => |f 0 p.1| * |∏ i : Fin k, f i.succ (p.2 i)|) :=
        hf0_abs.mul_of_nonneg htail_abs (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
      have hprod_norm : Summable (fun p : ℕ × (Fin k → ℕ) => f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i)) := by
        refine Summable.of_norm ?_
        simpa only [Real.norm_eq_abs, abs_mul] using hprod_abs
      have hprod_sum : HasSum (fun p : ℕ × (Fin k → ℕ) => f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i))
          ((∑' n : ℕ, f 0 n) * (∏ i : Fin k, ∑' n : ℕ, f i.succ n)) :=
        hf0.hasSum.mul htail_sum hprod_norm
      constructor
      · have hcomp := hprod_abs.comp_injective e.injective
        refine hcomp.congr fun j => ?_
        simp only [Function.comp_apply, e, Equiv.coe_fn_mk, Fin.prod_univ_succ, abs_mul]
      · rw [Fin.prod_univ_succ]
        have hcomp := (e.hasSum_iff (f := fun p : ℕ × (Fin k → ℕ) =>
          f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i))).mpr hprod_sum
        refine hcomp.congr_fun fun j => ?_
        simp only [Function.comp_apply, e, Equiv.coe_fn_mk, Fin.prod_univ_succ]
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let ePi : (ι → ℕ) ≃ (Fin (Fintype.card ι) → ℕ) := Equiv.arrowCongr eι (Equiv.refl ℕ)
  obtain ⟨habs, hhas⟩ := hfin (Fintype.card ι) (fun k n => g (eι.symm k) n) (fun k => hsum (eι.symm k))
  have hprod_eq : ∀ j : ι → ℕ,
      (∏ k : Fin (Fintype.card ι), g (eι.symm k) (ePi j k)) = ∏ i : ι, g i (j i) := by
    intro j
    refine Fintype.prod_equiv eι.symm _ _ fun k => ?_
    simp [ePi]
  constructor
  · have hcomp := habs.comp_injective ePi.injective
    refine hcomp.congr fun j => ?_
    simp only [Function.comp_apply, hprod_eq j]
  · have hprod_tsum : (∏ k : Fin (Fintype.card ι), ∑' n : ℕ, g (eι.symm k) n) =
        ∏ i : ι, ∑' n : ℕ, g i n :=
      Fintype.prod_equiv eι.symm _ _ (fun _ => rfl)
    rw [← hprod_tsum]
    have hcomp := (ePi.hasSum_iff (f := fun j' : Fin (Fintype.card ι) → ℕ =>
      ∏ k : Fin (Fintype.card ι), g (eι.symm k) (j' k))).mpr hhas
    refine hcomp.congr_fun fun j => ?_
    exact (hprod_eq j).symm

variable {V L : Type*} [Fintype L]

/-- Support of a spin assignment `j : P → ℕ`: the finite set of plaquettes in `P` with `j p ≠ 0`. -/
def spinSupport {α : Type*} (P : Finset α) (j : P → ℕ) : Finset P :=
  Finset.univ.filter (fun p : P => j p ≠ 0)

/-- Product of `plaqSpinCoeff β (j p)` over `P` equals the product over `spinSupport P j`. -/
lemma prod_plaqSpinCoeff_eq_support {α : Type*} (P : Finset α) (β : ℝ) (j : P → ℕ) :
    (∏ p : P, plaqSpinCoeff β (j p)) = ∏ p ∈ spinSupport P j, plaqSpinCoeff β (j p) := by
  symm
  refine Finset.prod_subset (Finset.subset_univ _) fun p _ hp => ?_
  simp only [spinSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
  rw [hp, plaqSpinCoeff_zero]

omit [Fintype L] in
/-- Product of `su2CharOnSU2 (j p) (U_p)` over `P` equals the product over `spinSupport P j`. -/
lemma prod_su2CharOnSU2_eq_support {src dst : L → V} (P : Finset (Plaq src dst))
    (j : P → ℕ) (U : L → SU2) :
    (∏ p : P, su2CharOnSU2 (j p) (plaqHolonomy U p.1)) =
      ∏ p ∈ spinSupport P j, su2CharOnSU2 (j p) (plaqHolonomy U p.1) := by
  symm
  refine Finset.prod_subset (Finset.subset_univ _) fun p _ hp => ?_
  simp only [spinSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
  rw [hp, su2CharOnSU2_zero]

omit [Fintype L] in
/-- Exact pointwise multi-plaquette character expansion of the normalized Wilson Boltzmann weight
    `wilsonWeight β P U / c₀(β)^{|P|}` on any finite lattice `(V, L, src, dst)` and plaquette set `P`. -/
theorem wilsonWeight_div_c0_pow_hasSum {src dst : L → V}
    (β : ℝ) (P : Finset (Plaq src dst)) (U : L → SU2) :
    HasSum (fun j : P → ℕ =>
      (∏ p : P, plaqSpinCoeff β (j p)) * (∏ p : P, su2CharOnSU2 (j p) (plaqHolonomy U p.1)))
      (wilsonWeight β P U / (wilsonCharCoeff β 0) ^ P.card) := by
  have hsum_each : ∀ p : P,
      Summable (fun n : ℕ => |plaqSpinCoeff β n * su2CharOnSU2 n (plaqHolonomy U p.1)|) := fun p =>
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun n => abs_plaqSpinCoeff_mul_char_le β n (plaqHolonomy U p.1))
      (summable_plaqSpinMajorant β)
  have hprod := (prod_hasSum_pi
    (fun (p : P) (n : ℕ) => plaqSpinCoeff β n * su2CharOnSU2 n (plaqHolonomy U p.1))
    hsum_each).2
  have hrhs : (∏ p : P, ∑' n : ℕ, plaqSpinCoeff β n * su2CharOnSU2 n (plaqHolonomy U p.1)) =
      wilsonWeight β P U / (wilsonCharCoeff β 0) ^ P.card := by
    have hpt : ∀ p : P, (∑' n : ℕ, plaqSpinCoeff β n * su2CharOnSU2 n (plaqHolonomy U p.1)) =
        Real.exp (β * SU2.halfTr (plaqHolonomy U p.1)) / wilsonCharCoeff β 0 :=
      fun p => (wilson_exp_halfTr_div_c0_hasSum β (plaqHolonomy U p.1)).tsum_eq
    simp_rw [hpt]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    congr 1
    unfold wilsonWeight wilsonAction
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_attach P]
    rfl
  rw [hrhs] at hprod
  refine hprod.congr_fun fun j => ?_
  rw [Finset.prod_mul_distrib]

/-- **Exact Multi-Plaquette Character Expansion of the Finite-Volume `SU(2)` Wilson Partition Function:**
    For EVERY finite lattice `(V, L, src, dst)`, EVERY finite plaquette set `P`, and EVERY `β : ℝ`:
      `wilsonZ (prodHaar L su2HaarOnSU2) β P / c₀(β)^{|P|} =`
      `∑' j : P → ℕ, (∏ p ∈ supp j, (j p + 1) * u_{j p}(β)) * ∫ U, ∏ p ∈ supp j, χ_{j p}(U_p) dH^{⊗L}`. -/
theorem wilsonZ_div_c0_pow_hasSum {src dst : L → V}
    (β : ℝ) (P : Finset (Plaq src dst)) :
    HasSum
      (fun j : P → ℕ =>
        (∏ p ∈ spinSupport P j, (j p + 1 : ℝ) * wilsonCharRatio β (j p)) *
          ∫ U, (∏ p ∈ spinSupport P j, su2CharOnSU2 (j p) (plaqHolonomy U p.1))
            ∂(prodHaar L su2HaarOnSU2))
      (wilsonZ (prodHaar L su2HaarOnSU2) β P / (wilsonCharCoeff β 0) ^ P.card) := by
  let μ := prodHaar L su2HaarOnSU2
  let f : (P → ℕ) → (L → SU2) → ℝ := fun j U =>
    (∏ p : P, plaqSpinCoeff β (j p)) * (∏ p : P, su2CharOnSU2 (j p) (plaqHolonomy U p.1))
  let M : (P → ℕ) → ℝ := fun j => ∏ p : P, plaqSpinMajorant β (j p)
  have hM_nn : ∀ j : P → ℕ, 0 ≤ M j := fun j =>
    Finset.prod_nonneg fun p _ => plaqSpinMajorant_nonneg β (j p)
  have hM_sum : Summable M := by
    have h := (prod_hasSum_pi (fun (_ : P) (n : ℕ) => plaqSpinMajorant β n)
      (fun _ => (summable_plaqSpinMajorant β).congr fun n =>
        (abs_of_nonneg (plaqSpinMajorant_nonneg β n)).symm)).2.summable
    exact h
  have hf_meas : ∀ j : P → ℕ, Measurable (f j) := fun j =>
    measurable_const.mul (Finset.measurable_prod Finset.univ fun p _ =>
      (measurable_su2CharOnSU2 (j p)).comp (measurable_plaqHolonomy p.1))
  have hf_bound : ∀ (j : P → ℕ) (U : L → SU2), ‖f j U‖ ≤ M j := fun j U => by
    rw [Real.norm_eq_abs]
    change |(∏ p : P, plaqSpinCoeff β (j p)) * (∏ p : P, su2CharOnSU2 (j p) (plaqHolonomy U p.1))| ≤
      ∏ p : P, plaqSpinMajorant β (j p)
    rw [← Finset.prod_mul_distrib, Finset.abs_prod]
    exact Finset.prod_le_prod (fun p _ => abs_nonneg _)
      (fun p _ => abs_plaqSpinCoeff_mul_char_le β (j p) (plaqHolonomy U p.1))
  have hf_int : ∀ j : P → ℕ, Integrable (f j) μ := fun j =>
    Integrable.of_bound (hf_meas j).aestronglyMeasurable (M j)
      (Filter.Eventually.of_forall (hf_bound j))
  have hsum_norm : Summable (fun j : P → ℕ => ∫ U, ‖f j U‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _) (fun j => ?_) hM_sum
    calc
      ∫ U, ‖f j U‖ ∂μ ≤ ∫ _U, M j ∂μ :=
        integral_mono (hf_int j).norm (integrable_const (M j)) (hf_bound j)
      _ = M j := by simp [μ]
  have htsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hf_int hsum_norm
  have htsum_eq : (fun U : L → SU2 => ∑' j : P → ℕ, f j U) =
      fun U => wilsonWeight β P U / (wilsonCharCoeff β 0) ^ P.card := by
    funext U
    exact (wilsonWeight_div_c0_pow_hasSum β P U).tsum_eq
  rw [htsum_eq, integral_div] at htsum_int
  refine htsum_int.congr_fun fun j => ?_
  dsimp only [f]
  rw [integral_const_mul, prod_plaqSpinCoeff_eq_support]
  simp_rw [prod_su2CharOnSU2_eq_support]
  rfl

/-- Exact multi-plaquette partition function expansion:
    `Z_{β,P} = c₀(β)^{|P|} * ∑' j : P → ℕ, (∏_{p ∈ supp j} (j p + 1) u_{j p}(β)) * ∫ ∏_{p ∈ supp j} χ_{j p}(U_p) dH^{⊗L}`. -/
theorem wilsonZ_eq_c0_pow_mul_tsum {src dst : L → V}
    (β : ℝ) (P : Finset (Plaq src dst)) :
    wilsonZ (prodHaar L su2HaarOnSU2) β P =
      (wilsonCharCoeff β 0) ^ P.card *
        ∑' j : P → ℕ,
          (∏ p ∈ spinSupport P j, (j p + 1 : ℝ) * wilsonCharRatio β (j p)) *
            ∫ U, (∏ p ∈ spinSupport P j, su2CharOnSU2 (j p) (plaqHolonomy U p.1))
              ∂(prodHaar L su2HaarOnSU2) := by
  have hc0 : (wilsonCharCoeff β 0) ^ P.card ≠ 0 :=
    pow_ne_zero _ (wilsonCharCoeff_zero_pos β).ne'
  rw [(wilsonZ_div_c0_pow_hasSum β P).tsum_eq]
  field_simp [hc0]

end MultiPlaquetteCharacterExpansion

-- ============================================================================
-- Section 3: Exact Haar Link-Vanishing (No Dangling Edges) & Disjoint Factorization
-- ============================================================================

section HaarLinkVanishingAndFactorization

variable {V L : Type*} [Fintype L] [DecidableEq L]

/-- The finite set of underlying unoriented links touched by a plaquette `p`. -/
def plaqLinks {src dst : L → V} (p : Plaq src dst) : Finset L :=
  {p.e1.link, p.e2.link, p.e3.link, p.e4.link}

/-- A plaquette `p` is *simple* on link `ℓ` if `ℓ` appears in exactly one of its 4 edges
    (automatically satisfied for every 4D hypercubic plaquette `Plaquette4D`). -/
def PlaqSimpleOnLink {src dst : L → V} (p : Plaq src dst) (ℓ : L) : Prop :=
  (p.e1.link = ℓ ∧ p.e2.link ≠ ℓ ∧ p.e3.link ≠ ℓ ∧ p.e4.link ≠ ℓ) ∨
  (p.e1.link ≠ ℓ ∧ p.e2.link = ℓ ∧ p.e3.link ≠ ℓ ∧ p.e4.link ≠ ℓ) ∨
  (p.e1.link ≠ ℓ ∧ p.e2.link ≠ ℓ ∧ p.e3.link = ℓ ∧ p.e4.link ≠ ℓ) ∨
  (p.e1.link ≠ ℓ ∧ p.e2.link ≠ ℓ ∧ p.e3.link ≠ ℓ ∧ p.e4.link = ℓ)

omit [Fintype L] [DecidableEq L] in
lemma plaqHolonomy_eq_of_eq_on_links {src dst : L → V} (p : Plaq src dst)
    {U U' : L → SU2}
    (h1 : U p.e1.link = U' p.e1.link) (h2 : U p.e2.link = U' p.e2.link)
    (h3 : U p.e3.link = U' p.e3.link) (h4 : U p.e4.link = U' p.e4.link) :
    plaqHolonomy U p = plaqHolonomy U' p := by
  unfold plaqHolonomy OrientedLink.eval
  rw [h1, h2, h3, h4]

omit [Fintype L] in
lemma plaqHolonomy_eq_of_not_mem_links {src dst : L → V} (p : Plaq src dst)
    {ℓ : L} (hℓ : ℓ ∉ plaqLinks p) (U : L → SU2) (u : SU2) :
    plaqHolonomy (Function.update U ℓ u) p = plaqHolonomy U p := by
  simp only [plaqLinks, Finset.mem_insert, Finset.mem_singleton, not_or] at hℓ
  rcases hℓ with ⟨h1, h2, h3, h4⟩
  exact plaqHolonomy_eq_of_eq_on_links p
    (Function.update_of_ne (Ne.symm h1) u U)
    (Function.update_of_ne (Ne.symm h2) u U)
    (Function.update_of_ne (Ne.symm h3) u U)
    (Function.update_of_ne (Ne.symm h4) u U)

omit [Fintype L] in
/-- If plaquette `p` is simple on link `ℓ`, then `SU2.halfTr (plaqHolonomy (update U ℓ u) p)`
    equals `SU2.halfTr (SU2.mul u W)` for an explicit staple `W : SU2` depending only on `U`
    (independent of `u`). -/
lemma halfTr_plaqHolonomy_isolate_link {src dst : L → V} (p : Plaq src dst)
    {ℓ : L} (hsimp : PlaqSimpleOnLink p ℓ) (U : L → SU2) :
    ∃ W : SU2, ∀ u : SU2,
      SU2.halfTr (plaqHolonomy (Function.update U ℓ u) p) = SU2.halfTr (SU2.mul u W) := by
  have heval_ne : ∀ (e : OrientedLink src dst) (hne : e.link ≠ ℓ) (u : SU2),
      e.eval (Function.update U ℓ u) = e.eval U := fun e hne u => by
    unfold OrientedLink.eval
    rw [Function.update_of_ne hne u U]
  have hmul_dir : ∀ (dir : Bool) (A B : SU2),
      ∃ W : SU2, ∀ u : SU2,
        SU2.halfTr (SU2.mul A (SU2.mul (if dir then u else SU2.inv u) B)) =
          SU2.halfTr (SU2.mul u W) := by
    intro dir A B
    cases dir
    · -- `dir = false`: `halfTr(A * u⁻¹ * B) = halfTr(u⁻¹ * (B * A)) = halfTr((B * A)⁻¹ * u) = halfTr(u * (B * A)⁻¹)`
      refine ⟨SU2.inv (SU2.mul B A), fun u => ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      calc
        SU2.halfTr (SU2.mul A (SU2.mul (SU2.inv u) B))
            = SU2.halfTr (SU2.mul (SU2.mul (SU2.inv u) B) A) := SU2.halfTr_mul_comm _ _
        _ = SU2.halfTr (SU2.mul (SU2.inv u) (SU2.mul B A)) := by rw [SU2.mul_assoc]
        _ = SU2.halfTr (SU2.inv (SU2.mul (SU2.inv u) (SU2.mul B A))) := (SU2.halfTr_inv _).symm
        _ = SU2.halfTr (SU2.mul (SU2.inv (SU2.mul B A)) u) := by rw [SU2.inv_mul_rev, SU2.inv_inv]
        _ = SU2.halfTr (SU2.mul u (SU2.inv (SU2.mul B A))) := SU2.halfTr_mul_comm _ _
    · -- `dir = true`: `halfTr(A * u * B) = halfTr(u * (B * A))`
      refine ⟨SU2.mul B A, fun u => ?_⟩
      simp only [↓reduceIte]
      calc
        SU2.halfTr (SU2.mul A (SU2.mul u B))
            = SU2.halfTr (SU2.mul (SU2.mul u B) A) := SU2.halfTr_mul_comm _ _
        _ = SU2.halfTr (SU2.mul u (SU2.mul B A)) := by rw [SU2.mul_assoc]
  rcases hsimp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · -- `e1.link = ℓ`
    obtain ⟨W, hW⟩ := hmul_dir p.e1.dir SU2.one
      (SU2.mul (p.e2.eval U) (SU2.mul (p.e3.eval U) (p.e4.eval U)))
    refine ⟨W, fun u => ?_⟩
    unfold plaqHolonomy
    rw [heval_ne p.e2 h2 u, heval_ne p.e3 h3 u, heval_ne p.e4 h4 u]
    have he1 : p.e1.eval (Function.update U ℓ u) = if p.e1.dir then u else SU2.inv u := by
      unfold OrientedLink.eval; rw [h1, Function.update_self]
    rw [he1, ← SU2.one_mul (SU2.mul (if p.e1.dir then u else SU2.inv u) _)]
    exact hW u
  · -- `e2.link = ℓ`
    obtain ⟨W, hW⟩ := hmul_dir p.e2.dir (p.e1.eval U) (SU2.mul (p.e3.eval U) (p.e4.eval U))
    refine ⟨W, fun u => ?_⟩
    unfold plaqHolonomy
    rw [heval_ne p.e1 h1 u, heval_ne p.e3 h3 u, heval_ne p.e4 h4 u]
    have he2 : p.e2.eval (Function.update U ℓ u) = if p.e2.dir then u else SU2.inv u := by
      unfold OrientedLink.eval; rw [h2, Function.update_self]
    rw [he2]
    exact hW u
  · -- `e3.link = ℓ`
    obtain ⟨W, hW⟩ := hmul_dir p.e3.dir (SU2.mul (p.e1.eval U) (p.e2.eval U)) (p.e4.eval U)
    refine ⟨W, fun u => ?_⟩
    unfold plaqHolonomy
    rw [heval_ne p.e1 h1 u, heval_ne p.e2 h2 u, heval_ne p.e4 h4 u]
    have he3 : p.e3.eval (Function.update U ℓ u) = if p.e3.dir then u else SU2.inv u := by
      unfold OrientedLink.eval; rw [h3, Function.update_self]
    rw [he3, ← SU2.mul_assoc (p.e1.eval U) (p.e2.eval U)]
    exact hW u
  · -- `e4.link = ℓ`
    obtain ⟨W, hW⟩ := hmul_dir p.e4.dir
      (SU2.mul (p.e1.eval U) (SU2.mul (p.e2.eval U) (p.e3.eval U))) SU2.one
    refine ⟨W, fun u => ?_⟩
    unfold plaqHolonomy
    rw [heval_ne p.e1 h1 u, heval_ne p.e2 h2 u, heval_ne p.e3 h3 u]
    have he4 : p.e4.eval (Function.update U ℓ u) = if p.e4.dir then u else SU2.inv u := by
      unfold OrientedLink.eval; rw [h4, Function.update_self]
    rw [he4]
    have hassoc :
        SU2.mul (p.e1.eval U) (SU2.mul (p.e2.eval U) (SU2.mul (p.e3.eval U) (if p.e4.dir then u else SU2.inv u))) =
        SU2.mul (SU2.mul (p.e1.eval U) (SU2.mul (p.e2.eval U) (p.e3.eval U)))
          (SU2.mul (if p.e4.dir then u else SU2.inv u) SU2.one) := by
      simp only [SU2.mul_one, SU2.mul_assoc]
    rw [hassoc]
    exact hW u

omit [DecidableEq L] in
/-- Splitting `Measure.pi (fun _ : L => μH)` along a decidable subset predicate `p : L → Prop`. -/
lemma integral_prodHaar_split (μH : Measure SU2) [IsProbabilityMeasure μH]
    (p : L → Prop) [DecidablePred p]
    {F : (L → SU2) → ℝ} (hF : Measurable F)
    (hF_int : Integrable F (prodHaar L μH)) :
    ∫ U, F U ∂(prodHaar L μH) =
      ∫ U₁ : {ℓ : L // p ℓ} → SU2,
        ∫ U₂ : {ℓ : L // ¬ p ℓ} → SU2,
          F ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : L => SU2) p).symm (U₁, U₂))
        ∂(Measure.pi (fun _ : {ℓ : L // ¬ p ℓ} => μH))
      ∂(Measure.pi (fun _ : {ℓ : L // p ℓ} => μH)) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : L => SU2) p
  have hmp : MeasurePreserving e (Measure.pi (fun _ : L => μH))
      ((Measure.pi (fun _ : {ℓ : L // p ℓ} => μH)).prod
        (Measure.pi (fun _ : {ℓ : L // ¬ p ℓ} => μH))) :=
    MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ : L => μH) p
  have hmap : Measure.map e.symm
      ((Measure.pi (fun _ : {ℓ : L // p ℓ} => μH)).prod
        (Measure.pi (fun _ : {ℓ : L // ¬ p ℓ} => μH))) =
      prodHaar L μH := hmp.symm.map_eq
  rw [← hmap, integral_map e.symm.measurable.aemeasurable hF.aestronglyMeasurable]
  have hint_prod : Integrable (fun q => F (e.symm q))
      ((Measure.pi (fun _ : {ℓ : L // p ℓ} => μH)).prod
        (Measure.pi (fun _ : {ℓ : L // ¬ p ℓ} => μH))) := by
    rw [← hmap] at hF_int
    exact hF_int.comp_measurable e.symm.measurable
  exact integral_prod (fun q => F (e.symm q)) hint_prod

/-- **Exact Haar Link-Vanishing Theorem (No Dangling Boundary Edges):**
    On any finite lattice `(V, L, src, dst)`, if `p₀ ∈ S` has nontrivial spin `j p₀ ≥ 1`
    and touches a link `ℓ` simply (`PlaqSimpleOnLink p₀ ℓ`) that is not touched by any other
    active plaquette `p ∈ S \ {p₀}` (`j p ≠ 0`), then the multi-plaquette product Haar
    integral vanishes identically:
      `∫ U, ∏ p ∈ S, χ_{j p}(U_p) ∂(prodHaar L su2HaarOnSU2) = 0`. -/
theorem haar_prod_su2Char_vanishes_of_dangling_link {src dst : L → V}
    (S : Finset (Plaq src dst)) (j : Plaq src dst → ℕ)
    {p₀ : Plaq src dst} (hp₀ : p₀ ∈ S) (hj₀ : 1 ≤ j p₀)
    {ℓ : L} (hsimp : PlaqSimpleOnLink p₀ ℓ)
    (hunique : ∀ p ∈ S, p ≠ p₀ → j p ≠ 0 → ℓ ∉ plaqLinks p) :
    ∫ U, (∏ p ∈ S, su2CharOnSU2 (j p) (plaqHolonomy U p)) ∂(prodHaar L su2HaarOnSU2) = 0 := by
  classical
  let F : (L → SU2) → ℝ := fun U => ∏ p ∈ S, su2CharOnSU2 (j p) (plaqHolonomy U p)
  have hF_meas : Measurable F :=
    Finset.measurable_prod S fun p _ =>
      (measurable_su2CharOnSU2 (j p)).comp (measurable_plaqHolonomy p)
  have hF_bdd : ∀ U : L → SU2, ‖F U‖ ≤ ∏ p ∈ S, (j p + 1 : ℝ) := fun U => by
    rw [Real.norm_eq_abs, Finset.abs_prod]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun p _ => abs_su2CharOnSU2_le (j p) _)
  have hF_int : Integrable F (prodHaar L su2HaarOnSU2) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable (∏ p ∈ S, (j p + 1 : ℝ))
      (Filter.Eventually.of_forall hF_bdd)
  -- Split `L → SU2` into `(U_rest : {x // x ≠ ℓ} → SU2)` and `(U_ℓ : {x // ¬ x ≠ ℓ} → SU2)`
  rw [integral_prodHaar_split su2HaarOnSU2 (fun x : L => x ≠ ℓ) hF_meas hF_int]
  -- Show the inner integral over `{x // ¬ x ≠ ℓ} → SU2` vanishes for every `U₁`
  have hinner : ∀ U₁ : {x : L // x ≠ ℓ} → SU2,
      (∫ U₂ : {x : L // ¬ x ≠ ℓ} → SU2,
        F ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : L => SU2) (fun x : L => x ≠ ℓ)).symm (U₁, U₂))
        ∂(Measure.pi (fun _ : {x : L // ¬ x ≠ ℓ} => su2HaarOnSU2))) = 0 := by
    intro U₁
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : L => SU2) (fun x : L => x ≠ ℓ)
    -- Map `su2HaarOnSU2` to `Measure.pi (fun _ : {x // ¬ x ≠ ℓ} => su2HaarOnSU2)` via `u ↦ fun _ => u`
    let ι : SU2 → ({x : L // ¬ x ≠ ℓ} → SU2) := fun u _ => u
    have hι_meas : Measurable ι := measurable_pi_lambda _ fun _ => measurable_id
    have hι_map : Measure.map ι su2HaarOnSU2 =
        Measure.pi (fun _ : {x : L // ¬ x ≠ ℓ} => su2HaarOnSU2) := by
      symm
      refine Measure.pi_eq fun t ht => ?_
      rw [Measure.map_apply hι_meas (MeasurableSet.univ_pi ht)]
      have hsub : Subsingleton {x : L // ¬ x ≠ ℓ} := ⟨fun a b => Subtype.ext (by
        have ha : a.1 = ℓ := not_not.mp a.2
        have hb : b.1 = ℓ := not_not.mp b.2
        exact ha.trans hb.symm)⟩
      let x₀ : {x : L // ¬ x ≠ ℓ} := ⟨ℓ, not_not.mpr rfl⟩
      have huniv : (Finset.univ : Finset {x : L // ¬ x ≠ ℓ}) = {x₀} := by
        ext y; simp [Subsingleton.elim y x₀]
      rw [huniv, Finset.prod_singleton]
      have hpre : ι ⁻¹' Set.univ.pi t = t x₀ := by
        ext u
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, ι]
        exact ⟨fun h => h x₀, fun h y => by rw [Subsingleton.elim y x₀]; exact h⟩
      rw [hpre]
    -- Rewrite the inner integral as an integral over `u : SU2`
    let G : ({x : L // ¬ x ≠ ℓ} → SU2) → ℝ := fun U₂ => F (e.symm (U₁, U₂))
    have hG_meas : Measurable G :=
      hF_meas.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
    change ∫ U₂, G U₂ ∂(Measure.pi (fun _ : {x : L // ¬ x ≠ ℓ} => su2HaarOnSU2)) = 0
    rw [← hι_map, integral_map hι_meas.aemeasurable hG_meas.aestronglyMeasurable]
    -- Construct a base configuration `U0` agreeing with `U₁` off `ℓ`
    let U0 : L → SU2 := e.symm (U₁, ι SU2.one)
    have hupd : ∀ u : SU2, e.symm (U₁, ι u) = Function.update U0 ℓ u := by
      intro u
      funext x
      by_cases hx : x = ℓ
      · subst hx
        simp [U0, e, ι]
      · simp [U0, e, ι, hx]
    -- Isolate `p₀` from `S`
    obtain ⟨W, hW⟩ := halfTr_plaqHolonomy_isolate_link p₀ hsimp U0
    let C : ℝ := ∏ p ∈ S.erase p₀, su2CharOnSU2 (j p) (plaqHolonomy U0 p)
    have hpt : ∀ u : SU2, G (ι u) = C * su2CharOnSU2 (j p₀) (SU2.mul u W) := by
      intro u
      dsimp only [G]
      rw [hupd u]
      dsimp only [F]
      rw [← Finset.mul_prod_erase S _ hp₀, mul_comm]
      congr 1
      · dsimp only [C]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp_ne : p ≠ p₀ := (Finset.mem_erase.mp hp).1
        have hp_S : p ∈ S := (Finset.mem_erase.mp hp).2
        by_cases hjp : j p = 0
        · simp [hjp]
        · rw [plaqHolonomy_eq_of_not_mem_links p (hunique p hp_S hp_ne hjp) U0 u]
      · simp only [su2CharOnSU2, hW u]
    simp_rw [hpt]
    rw [integral_const_mul, integral_su2CharOnSU2_mul_right_eq_zero hj₀ W, mul_zero]
  simp_rw [hinner]
  simp

/-- **Exact Link-Disjoint Product-Haar Factorization (Pair of Supports):**
    If two finite plaquette sets `S₁, S₂` share no links (`Disjoint (S₁.biUnion plaqLinks) (S₂.biUnion plaqLinks)`),
    then for any spin assignment `j`, the product Haar integral factors identically:
      `∫ (∏_{S₁} χ) * (∏_{S₂} χ) dH^{⊗L} = (∫ ∏_{S₁} χ dH^{⊗L}) * (∫ ∏_{S₂} χ dH^{⊗L})`. -/
theorem haar_prod_su2Char_factorize_disjoint {src dst : L → V}
    (S₁ S₂ : Finset (Plaq src dst)) (j : Plaq src dst → ℕ)
    (hdisj : Disjoint (S₁.biUnion plaqLinks) (S₂.biUnion plaqLinks)) :
    (∫ U, (∏ p ∈ S₁, su2CharOnSU2 (j p) (plaqHolonomy U p)) *
        (∏ p ∈ S₂, su2CharOnSU2 (j p) (plaqHolonomy U p)) ∂(prodHaar L su2HaarOnSU2)) =
      (∫ U, (∏ p ∈ S₁, su2CharOnSU2 (j p) (plaqHolonomy U p)) ∂(prodHaar L su2HaarOnSU2)) *
      (∫ U, (∏ p ∈ S₂, su2CharOnSU2 (j p) (plaqHolonomy U p)) ∂(prodHaar L su2HaarOnSU2)) := by
  let E₁ : Finset L := S₁.biUnion plaqLinks
  let P₁ : L → Prop := fun ℓ => ℓ ∈ E₁
  let μH := su2HaarOnSU2
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : L => SU2) P₁
  let μ₁ : Measure (Subtype P₁ → SU2) :=
    @Measure.pi (Subtype P₁) (fun _ => SU2) (Subtype.fintype P₁) _ (fun _ => μH)
  let μ₂ : Measure ({ℓ : L // ¬ P₁ ℓ} → SU2) :=
    @Measure.pi {ℓ : L // ¬ P₁ ℓ} (fun _ => SU2) (Subtype.fintype (fun ℓ => ¬ P₁ ℓ)) _ (fun _ => μH)
  have hmp : MeasurePreserving e (prodHaar L μH) (μ₁.prod μ₂) :=
    MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ : L => μH) P₁
  have hmap : Measure.map e.symm (μ₁.prod μ₂) = prodHaar L μH := hmp.symm.map_eq
  haveI : IsProbabilityMeasure μ₁ := @Measure.pi.instIsProbabilityMeasure _ _ (Subtype.fintype P₁) _ _ _
  haveI : IsProbabilityMeasure μ₂ :=
    @Measure.pi.instIsProbabilityMeasure _ _ (Subtype.fintype (fun ℓ => ¬ P₁ ℓ)) _ _ _
  let F₁ : (L → SU2) → ℝ := fun U => ∏ p ∈ S₁, su2CharOnSU2 (j p) (plaqHolonomy U p)
  let F₂ : (L → SU2) → ℝ := fun U => ∏ p ∈ S₂, su2CharOnSU2 (j p) (plaqHolonomy U p)
  have hF₁_meas : Measurable F₁ :=
    Finset.measurable_prod S₁ fun p _ =>
      (measurable_su2CharOnSU2 (j p)).comp (measurable_plaqHolonomy p)
  have hF₂_meas : Measurable F₂ :=
    Finset.measurable_prod S₂ fun p _ =>
      (measurable_su2CharOnSU2 (j p)).comp (measurable_plaqHolonomy p)
  -- `F₁ (e.symm (U₁, U₂))` depends only on `U₁`, and `F₂ (e.symm (U₁, U₂))` depends only on `U₂`.
  let G₁ : ({ℓ : L // P₁ ℓ} → SU2) → ℝ := fun U₁ => F₁ (e.symm (U₁, fun _ => SU2.one))
  let G₂ : ({ℓ : L // ¬ P₁ ℓ} → SU2) → ℝ := fun U₂ => F₂ (e.symm (fun _ => SU2.one, U₂))
  have hF₁_eq : ∀ (U₁ : {ℓ : L // P₁ ℓ} → SU2) (U₂ : {ℓ : L // ¬ P₁ ℓ} → SU2),
      F₁ (e.symm (U₁, U₂)) = G₁ U₁ := fun U₁ U₂ => by
    dsimp only [F₁, G₁]
    refine Finset.prod_congr rfl fun p hp => ?_
    congr 1
    have hsub : ∀ ℓ ∈ plaqLinks p, P₁ ℓ := fun ℓ hℓ => Finset.mem_biUnion.mpr ⟨p, hp, hℓ⟩
    have hmem1 : P₁ p.e1.link := hsub _ (by simp [plaqLinks])
    have hmem2 : P₁ p.e2.link := hsub _ (by simp [plaqLinks])
    have hmem3 : P₁ p.e3.link := hsub _ (by simp [plaqLinks])
    have hmem4 : P₁ p.e4.link := hsub _ (by simp [plaqLinks])
    exact plaqHolonomy_eq_of_eq_on_links p
      (by simp [e, hmem1])
      (by simp [e, hmem2])
      (by simp [e, hmem3])
      (by simp [e, hmem4])
  have hF₂_eq : ∀ (U₁ : {ℓ : L // P₁ ℓ} → SU2) (U₂ : {ℓ : L // ¬ P₁ ℓ} → SU2),
      F₂ (e.symm (U₁, U₂)) = G₂ U₂ := fun U₁ U₂ => by
    dsimp only [F₂, G₂]
    refine Finset.prod_congr rfl fun p hp => ?_
    congr 1
    have hnot : ∀ ℓ ∈ plaqLinks p, ¬ P₁ ℓ := fun ℓ hℓ =>
      Finset.disjoint_right.mp hdisj (Finset.mem_biUnion.mpr ⟨p, hp, hℓ⟩)
    have hnm1 : ¬ P₁ p.e1.link := hnot _ (by simp [plaqLinks])
    have hnm2 : ¬ P₁ p.e2.link := hnot _ (by simp [plaqLinks])
    have hnm3 : ¬ P₁ p.e3.link := hnot _ (by simp [plaqLinks])
    have hnm4 : ¬ P₁ p.e4.link := hnot _ (by simp [plaqLinks])
    exact plaqHolonomy_eq_of_eq_on_links p
      (by simp [e, hnm1])
      (by simp [e, hnm2])
      (by simp [e, hnm3])
      (by simp [e, hnm4])
  -- Compute LHS via `integral_prod_mul`
  have hLHS : ∫ U, F₁ U * F₂ U ∂(prodHaar L μH) = (∫ U₁, G₁ U₁ ∂μ₁) * (∫ U₂, G₂ U₂ ∂μ₂) := by
    have hmul_meas : Measurable (fun U : L → SU2 => F₁ U * F₂ U) := hF₁_meas.mul hF₂_meas
    rw [← hmap, integral_map e.symm.measurable.aemeasurable hmul_meas.aestronglyMeasurable]
    have hpt : (fun q : ({ℓ : L // P₁ ℓ} → SU2) × ({ℓ : L // ¬ P₁ ℓ} → SU2) =>
        F₁ (e.symm q) * F₂ (e.symm q)) = fun q => G₁ q.1 * G₂ q.2 := by
      funext ⟨U₁, U₂⟩; exact congrArg₂ (· * ·) (hF₁_eq U₁ U₂) (hF₂_eq U₁ U₂)
    rw [hpt]
    exact MeasureTheory.integral_prod_mul (f := G₁) (g := G₂)
  have hI₁ : ∫ U, F₁ U ∂(prodHaar L μH) = ∫ U₁, G₁ U₁ ∂μ₁ := by
    rw [← hmap, integral_map e.symm.measurable.aemeasurable hF₁_meas.aestronglyMeasurable]
    have hpt : (fun q : ({ℓ : L // P₁ ℓ} → SU2) × ({ℓ : L // ¬ P₁ ℓ} → SU2) => F₁ (e.symm q)) =
        fun q => G₁ q.1 * (fun _ => (1 : ℝ)) q.2 := by
      funext ⟨U₁, U₂⟩; rw [hF₁_eq U₁ U₂, mul_one]
    rw [hpt, MeasureTheory.integral_prod_mul (f := G₁) (g := fun _ => (1 : ℝ))]
    simp [μ₂]
  have hI₂ : ∫ U, F₂ U ∂(prodHaar L μH) = ∫ U₂, G₂ U₂ ∂μ₂ := by
    rw [← hmap, integral_map e.symm.measurable.aemeasurable hF₂_meas.aestronglyMeasurable]
    have hpt : (fun q : ({ℓ : L // P₁ ℓ} → SU2) × ({ℓ : L // ¬ P₁ ℓ} → SU2) => F₂ (e.symm q)) =
        fun q => (fun _ => (1 : ℝ)) q.1 * G₂ q.2 := by
      funext ⟨U₁, U₂⟩; rw [hF₂_eq U₁ U₂, one_mul]
    rw [hpt, MeasureTheory.integral_prod_mul (f := fun _ => (1 : ℝ)) (g := G₂)]
    simp [μ₁]
  rw [hLHS, hI₁, hI₂]

/-- **Exact Link-Disjoint Product-Haar Factorization (Arbitrary Finite Compatible Family):**
    For any finite family `𝒞` of pairwise link-disjoint plaquette supports,
    `∫ (∏_{Γ ∈ 𝒞} ∏_{p ∈ Γ} χ_{j p}(U_p)) dH^{⊗L} = ∏_{Γ ∈ 𝒞} ∫ (∏_{p ∈ Γ} χ_{j p}(U_p)) dH^{⊗L}`. -/
theorem haar_prod_su2Char_factorize_finset {src dst : L → V}
    [DecidableEq (Plaq src dst)]
    (𝒞 : Finset (Finset (Plaq src dst))) (j : Plaq src dst → ℕ)
    (hdisj : ∀ Γ₁ ∈ 𝒞, ∀ Γ₂ ∈ 𝒞, Γ₁ ≠ Γ₂ →
      Disjoint (Γ₁.biUnion plaqLinks) (Γ₂.biUnion plaqLinks)) :
    (∫ U, (∏ Γ ∈ 𝒞, ∏ p ∈ Γ, su2CharOnSU2 (j p) (plaqHolonomy U p))
        ∂(prodHaar L su2HaarOnSU2)) =
      ∏ Γ ∈ 𝒞, ∫ U, (∏ p ∈ Γ, su2CharOnSU2 (j p) (plaqHolonomy U p))
        ∂(prodHaar L su2HaarOnSU2) := by
  induction 𝒞 using Finset.induction_on with
  | empty =>
    simp
  | @insert Γ 𝒞' hΓ ih =>
    have hdisj' : ∀ Γ₁ ∈ 𝒞', ∀ Γ₂ ∈ 𝒞', Γ₁ ≠ Γ₂ →
        Disjoint (Γ₁.biUnion plaqLinks) (Γ₂.biUnion plaqLinks) :=
      fun Γ₁ h₁ Γ₂ h₂ hne =>
        hdisj Γ₁ (Finset.mem_insert_of_mem h₁) Γ₂ (Finset.mem_insert_of_mem h₂) hne
    have hdisj_head : Disjoint (Γ.biUnion plaqLinks) ((𝒞'.biUnion id).biUnion plaqLinks) := by
      rw [Finset.disjoint_left]
      intro ℓ hℓΓ hℓrest
      rw [Finset.mem_biUnion] at hℓrest
      rcases hℓrest with ⟨p, hp, hℓp⟩
      rw [Finset.mem_biUnion] at hp
      rcases hp with ⟨Γ', hΓ', hpΓ'⟩
      have hne : Γ ≠ Γ' := fun heq => hΓ (heq ▸ hΓ')
      have hd := hdisj Γ (Finset.mem_insert_self _ _) Γ' (Finset.mem_insert_of_mem hΓ') hne
      exact Finset.disjoint_left.mp hd hℓΓ (Finset.mem_biUnion.mpr ⟨p, hpΓ', hℓp⟩)
    -- Also show `∏ Γ' ∈ 𝒞', ∏ p ∈ Γ', ... = ∏ p ∈ 𝒞'.biUnion id, ...` because `𝒞'` are pairwise disjoint
    -- (for nonempty supports; empty supports contribute 1 either way).
    have hpw : ∀ Γ₁ ∈ 𝒞', ∀ Γ₂ ∈ 𝒞', Γ₁ ≠ Γ₂ → Disjoint Γ₁ Γ₂ := by
      intro Γ₁ h₁ Γ₂ h₂ hne
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      have hd := hdisj' Γ₁ h₁ Γ₂ h₂ hne
      have hℓ₁ : p.e1.link ∈ Γ₁.biUnion plaqLinks :=
        Finset.mem_biUnion.mpr ⟨p, hp₁, by simp [plaqLinks]⟩
      have hℓ₂ : p.e1.link ∈ Γ₂.biUnion plaqLinks :=
        Finset.mem_biUnion.mpr ⟨p, hp₂, by simp [plaqLinks]⟩
      exact Finset.disjoint_left.mp hd hℓ₁ hℓ₂
    have hbiU : ∀ U : L → SU2,
        (∏ Γ' ∈ 𝒞', ∏ p ∈ Γ', su2CharOnSU2 (j p) (plaqHolonomy U p)) =
          ∏ p ∈ 𝒞'.biUnion id, su2CharOnSU2 (j p) (plaqHolonomy U p) := fun U =>
      (Finset.prod_biUnion (fun Γ₁ h₁ Γ₂ h₂ hne => hpw Γ₁ h₁ Γ₂ h₂ hne)).symm
    have hpt : (fun U : L → SU2 =>
        ∏ Γ' ∈ insert Γ 𝒞', ∏ p ∈ Γ', su2CharOnSU2 (j p) (plaqHolonomy U p)) =
      fun U => (∏ p ∈ Γ, su2CharOnSU2 (j p) (plaqHolonomy U p)) *
        (∏ p ∈ 𝒞'.biUnion id, su2CharOnSU2 (j p) (plaqHolonomy U p)) := by
      funext U
      rw [Finset.prod_insert hΓ, hbiU U]
    rw [hpt, haar_prod_su2Char_factorize_disjoint Γ (𝒞'.biUnion id) j hdisj_head,
      Finset.prod_insert hΓ]
    congr 1
    simp_rw [← hbiU]
    exact ih hdisj'

end HaarLinkVanishingAndFactorization

-- ============================================================================
-- Section 4: Actual Multi-Link Haar Activity Bound & Spin-Summed Polymer Weight
-- ============================================================================

section MultiLinkHaarActivityBound

variable {V L : Type*} [Fintype L]

/-- **Multi-Link Haar Character-Product Integral Bound:**
    For any finite plaquette set `S` and any spin assignment `j : Plaq src dst → ℕ`,
      `|∫ U, (∏ p ∈ S, χ_{j p}(U_p)) ∂(prodHaar L su2HaarOnSU2)| ≤ ∏ p ∈ S, (j p + 1)`. -/
theorem abs_haar_prod_su2Char_le {src dst : L → V}
    (S : Finset (Plaq src dst)) (j : Plaq src dst → ℕ) :
    |∫ U, (∏ p ∈ S, su2CharOnSU2 (j p) (plaqHolonomy U p)) ∂(prodHaar L su2HaarOnSU2)| ≤
      ∏ p ∈ S, (j p + 1 : ℝ) := by
  let μ := prodHaar L su2HaarOnSU2
  let F : (L → SU2) → ℝ := fun U => ∏ p ∈ S, su2CharOnSU2 (j p) (plaqHolonomy U p)
  have hF_meas : Measurable F :=
    Finset.measurable_prod S fun p _ =>
      (measurable_su2CharOnSU2 (j p)).comp (measurable_plaqHolonomy p)
  have hF_bdd : ∀ U : L → SU2, |F U| ≤ ∏ p ∈ S, (j p + 1 : ℝ) := fun U => by
    dsimp only [F]
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun p _ => abs_su2CharOnSU2_le (j p) _)
  have hF_int : Integrable F μ :=
    Integrable.of_bound hF_meas.aestronglyMeasurable (∏ p ∈ S, (j p + 1 : ℝ))
      (Filter.Eventually.of_forall fun U => by simpa [Real.norm_eq_abs] using hF_bdd U)
  calc
    |∫ U, F U ∂μ| ≤ ∫ U, |F U| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _U, (∏ p ∈ S, (j p + 1 : ℝ)) ∂μ :=
        integral_mono hF_int.abs (integrable_const _) hF_bdd
    _ = ∏ p ∈ S, (j p + 1 : ℝ) := by simp [μ]

/-- Single spin-labeled non-Abelian polymer term on plaquette support `S`:
    `w_β(S, j) = (∏ p ∈ S, (j p + 1) * u_{j p}(β)) * ∫ U, (∏ p ∈ S, χ_{j p}(U_p)) dH^{⊗L}`. -/
noncomputable def nonAbelianPolymerTerm {src dst : L → V}
    (β : ℝ) (S : Finset (Plaq src dst)) (j : Plaq src dst → ℕ) : ℝ :=
  (∏ p ∈ S, (j p + 1 : ℝ) * wilsonCharRatio β (j p)) *
    ∫ U, (∏ p ∈ S, su2CharOnSU2 (j p) (plaqHolonomy U p)) ∂(prodHaar L su2HaarOnSU2)

/-- **Genuine Multi-Link Non-Abelian Polymer Activity Bound:**
    Directly from `prodHaar L su2HaarOnSU2` and `|χ_n(u)| ≤ n + 1`:
      `|nonAbelianPolymerTerm β S j| ≤ ∏ p ∈ S, (j p + 1)^2 * |u_{j p}(β)|`. -/
theorem abs_nonAbelianPolymerTerm_le {src dst : L → V}
    (β : ℝ) (S : Finset (Plaq src dst)) (j : Plaq src dst → ℕ) :
    |nonAbelianPolymerTerm β S j| ≤
      ∏ p ∈ S, ((j p + 1 : ℝ) ^ 2 * |wilsonCharRatio β (j p)|) := by
  unfold nonAbelianPolymerTerm
  rw [abs_mul, Finset.abs_prod]
  have h1 : (∏ p ∈ S, |(j p + 1 : ℝ) * wilsonCharRatio β (j p)|) =
      ∏ p ∈ S, ((j p + 1 : ℝ) * |wilsonCharRatio β (j p)|) := by
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j p + 1 : ℝ))]
  rw [h1]
  calc
    (∏ p ∈ S, ((j p + 1 : ℝ) * |wilsonCharRatio β (j p)|)) *
        |∫ U, (∏ p ∈ S, su2CharOnSU2 (j p) (plaqHolonomy U p)) ∂(prodHaar L su2HaarOnSU2)|
      ≤ (∏ p ∈ S, ((j p + 1 : ℝ) * |wilsonCharRatio β (j p)|)) *
          (∏ p ∈ S, (j p + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (abs_haar_prod_su2Char_le S j)
          (Finset.prod_nonneg fun p _ => by positivity)
    _ = ∏ p ∈ S, ((j p + 1 : ℝ) ^ 2 * |wilsonCharRatio β (j p)|) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ => by ring

/-- Total nontrivial-spin plaquette activity majorant:
    `ρ(β) := ∑' n : ℕ, (n + 2)^2 * |u_{n+1}(β)| = ∑_{k=1}^∞ (k + 1)^2 |u_k(β)|`. -/
noncomputable def su2SpinSummedRho (β : ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 2 : ℝ) ^ 2) * |wilsonCharRatio β (n + 1)|

lemma summable_su2SpinSummedRho_terms (β : ℝ) :
    Summable (fun n : ℕ => ((n + 2 : ℝ) ^ 2) * |wilsonCharRatio β (n + 1)|) := by
  have hshift : Summable (fun n : ℕ => plaqSpinMajorant β (n + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_plaqSpinMajorant β)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hshift
  unfold plaqSpinMajorant
  have h1 := abs_wilsonCharRatio_le_factorial β (n + 1)
  have h2 : ((n + 2 : ℝ) ^ 2) * |wilsonCharRatio β (n + 1)| ≤
      ((n + 2 : ℝ) ^ 2) * ((|β| ^ (n + 1) / ((n + 1).factorial : ℝ)) * Real.exp |β|) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  push_cast at h2 ⊢
  linarith

/-- At the identity, every SU(2) character is its dimension. The normalized
character expansion therefore evaluates the squared-dimension majorant
exactly at every nonnegative coupling. -/
theorem su2SpinSummedRho_eq_identity {β : ℝ} (hβ : 0 ≤ β) :
    su2SpinSummedRho β = Real.exp β / wilsonCharCoeff β 0 - 1 := by
  have hone : SU2.halfTr SU2.one = 1 := rfl
  have hchar (n : ℕ) : su2CharOnSU2 n SU2.one = (n + 1 : ℝ) := by
    rw [su2CharOnSU2_eq_su2Char_arccos, hone, Real.arccos_one, su2Char_zero]
  have hs := wilson_exp_halfTr_div_c0_hasSum β SU2.one
  have hs' : HasSum (fun n : ℕ => ((n + 1 : ℝ)^2) * |wilsonCharRatio β n|)
      (Real.exp β / wilsonCharCoeff β 0) := by
    rw [hone, mul_one] at hs
    refine hs.congr_fun fun n => ?_
    rw [plaqSpinCoeff, hchar, abs_of_nonneg (MathIR.YM.SU2AllOrderCharacterDecay.wilsonCharRatio_nonneg hβ n)]
    ring
  have h := hs'.tsum_eq
  rw [tsum_eq_zero_add' ((summable_nat_add_iff 1).mpr hs'.summable)] at h
  have htail : (∑' n : ℕ, ((↑(n + 1) : ℝ) + 1)^2 * |wilsonCharRatio β (n + 1)|) =
      su2SpinSummedRho β := by
    unfold su2SpinSummedRho
    refine tsum_congr fun n => ?_
    push_cast
    ring
  rw [htail] at h
  norm_num [wilsonCharRatio_zero] at h
  linarith only [h]

/-- The exact identity evaluation gives an upper bound with unit
linear coefficient at the origin. -/
theorem su2SpinSummedRho_le_exp_sub_one {β : ℝ} (hβ : 0 ≤ β) :
    su2SpinSummedRho β ≤ Real.exp β - 1 := by
  rw [su2SpinSummedRho_eq_identity hβ]
  exact sub_le_sub_right
    (div_le_self (Real.exp_pos β).le (one_le_wilsonCharCoeff_zero β)) 1

lemma su2SpinSummedRho_nonneg (β : ℝ) : 0 ≤ su2SpinSummedRho β :=
  tsum_nonneg fun _ => by positivity

/-- Elementary bound `(n + 1)^2 ≤ 4^n` for all `n : ℕ`. -/
lemma succ_sq_le_four_pow (n : ℕ) : ((n + 1 : ℝ) ^ 2) ≤ (4 : ℝ) ^ n := by
  have h2n : (n + 1 : ℝ) ≤ (2 : ℝ) ^ n := by
    induction n with
    | zero => norm_num
    | succ k ih =>
      push_cast at ih ⊢
      rw [pow_succ]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      linarith
  calc
    ((n + 1 : ℝ) ^ 2) ≤ ((2 : ℝ) ^ n) ^ 2 := pow_le_pow_left₀ (by positivity) h2n 2
    _ = (2 ^ 2 : ℝ) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
    _ = (4 : ℝ) ^ n := by norm_num

/-- Explicit exponential upper bound on `su2SpinSummedRho β`:
    `su2SpinSummedRho β ≤ exp |β| * (exp (4 * |β|) - 1)` for all `β : ℝ`. -/
theorem su2SpinSummedRho_le_exp_sub (β : ℝ) :
    su2SpinSummedRho β ≤ Real.exp |β| * (Real.exp (4 * |β|) - 1) := by
  have hexp_shift : HasSum (fun n : ℕ => (4 * |β|) ^ (n + 1) / ((n + 1).factorial : ℝ))
      (Real.exp (4 * |β|) - 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr (real_exp_hasSum (4 * |β|))
    simpa [Finset.sum_range_one] using h
  have hmaj : HasSum (fun n : ℕ => Real.exp |β| * ((4 * |β|) ^ (n + 1) / ((n + 1).factorial : ℝ)))
      (Real.exp |β| * (Real.exp (4 * |β|) - 1)) :=
    hexp_shift.mul_left (Real.exp |β|)
  rw [← hmaj.tsum_eq]
  refine (summable_su2SpinSummedRho_terms β).tsum_le_tsum (fun n => ?_) hmaj.summable
  have hrat := abs_wilsonCharRatio_le_factorial β (n + 1)
  have hsq : ((n + 2 : ℝ) ^ 2) ≤ (4 : ℝ) ^ (n + 1) := by
    have := succ_sq_le_four_pow (n + 1)
    push_cast at this ⊢
    linarith
  have hmul : ((n + 2 : ℝ) ^ 2) * |β| ^ (n + 1) ≤ (4 * |β|) ^ (n + 1) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hsq (pow_nonneg (abs_nonneg β) _)
  calc
    ((n + 2 : ℝ) ^ 2) * |wilsonCharRatio β (n + 1)|
      ≤ ((n + 2 : ℝ) ^ 2) * ((|β| ^ (n + 1) / ((n + 1).factorial : ℝ)) * Real.exp |β|) :=
        mul_le_mul_of_nonneg_left hrat (by positivity)
    _ = Real.exp |β| * ((((n + 2 : ℝ) ^ 2) * |β| ^ (n + 1)) / ((n + 1).factorial : ℝ)) := by ring
    _ ≤ Real.exp |β| * ((4 * |β|) ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hmul (by positivity)) (Real.exp_pos _).le

/-- Elementary inequality `exp x - 1 ≤ x * exp x` for all `x : ℝ`. -/
lemma exp_sub_one_le_mul_exp (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h1 : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
  have h3 : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h3] at h2
  linarith

/-- Linear-in-`β` upper bound on the spin-summed non-Abelian polymer activity:
    for all `0 ≤ β`, `su2SpinSummedRho β ≤ 4 * β * exp (5 * β)`. -/
theorem su2SpinSummedRho_le_linear {β : ℝ} (hβ : 0 ≤ β) :
    su2SpinSummedRho β ≤ 4 * β * Real.exp (5 * β) := by
  have h1 := su2SpinSummedRho_le_exp_sub β
  rw [abs_of_nonneg hβ] at h1
  have h2 := exp_sub_one_le_mul_exp (4 * β)
  calc
    su2SpinSummedRho β ≤ Real.exp β * (Real.exp (4 * β) - 1) := h1
    _ ≤ Real.exp β * (4 * β * Real.exp (4 * β)) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = 4 * β * (Real.exp β * Real.exp (4 * β)) := by ring
    _ = 4 * β * Real.exp (5 * β) := by rw [← Real.exp_add]; congr 2; ring

/-- Total spin-summed non-Abelian polymer weight on a finite plaquette support `S`:
    sums `nonAbelianPolymerTerm β S` over all strictly positive spin assignments `j : S → ℕ₊`
    (encoded as `k : S → ℕ` with spin `k p + 1 ≥ 1`). -/
noncomputable def nonAbelianPolymerWeight {src dst : L → V} [DecidableEq (Plaq src dst)]
    (β : ℝ) (S : Finset (Plaq src dst)) : ℝ :=
  ∑' k : S → ℕ,
    nonAbelianPolymerTerm β S (fun p => if hp : p ∈ S then k ⟨p, hp⟩ + 1 else 0)

lemma summable_abs_nonAbelianPolymerTerm_pos {src dst : L → V} [DecidableEq (Plaq src dst)]
    (β : ℝ) (S : Finset (Plaq src dst)) :
    Summable (fun k : S → ℕ =>
      |nonAbelianPolymerTerm β S (fun p => if hp : p ∈ S then k ⟨p, hp⟩ + 1 else 0)|) := by
  have hmaj := (prod_hasSum_pi
    (fun (_ : S) (n : ℕ) => ((n + 2 : ℝ) ^ 2) * |wilsonCharRatio β (n + 1)|)
    (fun _ => (summable_su2SpinSummedRho_terms β).congr fun n =>
      (abs_of_nonneg (by positivity)).symm)).2.summable
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) hmaj
  have hbd := abs_nonAbelianPolymerTerm_le β S (fun p => if hp : p ∈ S then k ⟨p, hp⟩ + 1 else 0)
  have hprod : (∏ p ∈ S, (((if hp : p ∈ S then k ⟨p, hp⟩ + 1 else 0 : ℕ) + 1 : ℝ) ^ 2 *
        |wilsonCharRatio β (if hp : p ∈ S then k ⟨p, hp⟩ + 1 else 0)|)) =
      ∏ p : S, (((k p : ℝ) + 2) ^ 2 * |wilsonCharRatio β (k p + 1)|) := by
    rw [← Finset.prod_attach S]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp only [p.2, ↓reduceDIte, Nat.cast_add, Nat.cast_one]
    ring
  linarith

/-- **Spin-Summed Non-Abelian Polymer Weight Bound:**
    `|nonAbelianPolymerWeight β S| ≤ (su2SpinSummedRho β) ^ S.card`. -/
theorem abs_nonAbelianPolymerWeight_le {src dst : L → V} [DecidableEq (Plaq src dst)]
    (β : ℝ) (S : Finset (Plaq src dst)) :
    |nonAbelianPolymerWeight β S| ≤ (su2SpinSummedRho β) ^ S.card := by
  have hmaj := (prod_hasSum_pi
    (fun (_ : S) (n : ℕ) => ((n + 2 : ℝ) ^ 2) * |wilsonCharRatio β (n + 1)|)
    (fun _ => (summable_su2SpinSummedRho_terms β).congr fun n =>
      (abs_of_nonneg (by positivity)).symm)).2
  have hmaj_eq : (∏ _p : S, ∑' n : ℕ, ((n + 2 : ℝ) ^ 2) * |wilsonCharRatio β (n + 1)|) =
      (su2SpinSummedRho β) ^ S.card := by
    simp [su2SpinSummedRho]
  rw [hmaj_eq] at hmaj
  have hnorm_sum := summable_abs_nonAbelianPolymerTerm_pos β S
  have hnorm_sum' : Summable (fun k : S → ℕ =>
      ‖nonAbelianPolymerTerm β S (fun p => if hp : p ∈ S then k ⟨p, hp⟩ + 1 else 0)‖) := by
    simpa only [Real.norm_eq_abs] using hnorm_sum
  unfold nonAbelianPolymerWeight
  calc
    |∑' k : S → ℕ, nonAbelianPolymerTerm β S (fun p => if hp : p ∈ S then k ⟨p, hp⟩ + 1 else 0)|
      ≤ ∑' k : S → ℕ, |nonAbelianPolymerTerm β S (fun p => if hp : p ∈ S then k ⟨p, hp⟩ + 1 else 0)| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum'
    _ ≤ ∑' k : S → ℕ, ∏ p : S, (((k p : ℝ) + 2) ^ 2 * |wilsonCharRatio β (k p + 1)|) := by
        refine hnorm_sum.tsum_le_tsum (fun k => ?_) hmaj.summable
        have hbd := abs_nonAbelianPolymerTerm_le β S (fun p => if hp : p ∈ S then k ⟨p, hp⟩ + 1 else 0)
        have hprod : (∏ p ∈ S, (((if hp : p ∈ S then k ⟨p, hp⟩ + 1 else 0 : ℕ) + 1 : ℝ) ^ 2 *
              |wilsonCharRatio β (if hp : p ∈ S then k ⟨p, hp⟩ + 1 else 0)|)) =
            ∏ p : S, (((k p : ℝ) + 2) ^ 2 * |wilsonCharRatio β (k p + 1)|) := by
          rw [← Finset.prod_attach S]
          refine Finset.prod_congr rfl fun p _ => ?_
          simp only [p.2, ↓reduceDIte, Nat.cast_add, Nat.cast_one]
          ring
        linarith
    _ = (su2SpinSummedRho β) ^ S.card := hmaj.tsum_eq

/-- **Exact Vanishing of Spin-Summed Polymer Weight on Any Support with a Dangling Link:**
    If `S` has a link `ℓ` touched simply by a unique plaquette `p₀ ∈ S`, then
    `nonAbelianPolymerWeight β S = 0`. -/
theorem nonAbelianPolymerWeight_eq_zero_of_dangling_link [DecidableEq L]
    {src dst : L → V} [DecidableEq (Plaq src dst)]
    (β : ℝ) (S : Finset (Plaq src dst))
    {p₀ : Plaq src dst} (hp₀ : p₀ ∈ S) {ℓ : L} (hsimp : PlaqSimpleOnLink p₀ ℓ)
    (hunique : ∀ p ∈ S, p ≠ p₀ → ℓ ∉ plaqLinks p) :
    nonAbelianPolymerWeight β S = 0 := by
  unfold nonAbelianPolymerWeight
  have hzero : ∀ k : S → ℕ,
      nonAbelianPolymerTerm β S (fun p => if hp : p ∈ S then k ⟨p, hp⟩ + 1 else 0) = 0 := by
    intro k
    unfold nonAbelianPolymerTerm
    have hj0 : 1 ≤ (if hp : p₀ ∈ S then k ⟨p₀, hp⟩ + 1 else 0) := by
      simp only [hp₀, ↓reduceDIte]; omega
    rw [haar_prod_su2Char_vanishes_of_dangling_link S _ hp₀ hj0 hsimp
      (fun p hp hne _ => hunique p hp hne), mul_zero]
  simp [hzero]

/-- Exact 2-support link-disjoint factorization of `nonAbelianPolymerWeight`. -/
theorem nonAbelianPolymerWeight_factorize_disjoint [DecidableEq L]
    {src dst : L → V} [DecidableEq (Plaq src dst)]
    (β : ℝ) (S₁ S₂ : Finset (Plaq src dst))
    (hdisj : Disjoint (S₁.biUnion plaqLinks) (S₂.biUnion plaqLinks)) :
    nonAbelianPolymerWeight β (S₁ ∪ S₂) =
      nonAbelianPolymerWeight β S₁ * nonAbelianPolymerWeight β S₂ := by
  have hdisjS : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have hℓ₁ : p.e1.link ∈ S₁.biUnion plaqLinks :=
      Finset.mem_biUnion.mpr ⟨p, hp₁, by simp [plaqLinks]⟩
    have hℓ₂ : p.e1.link ∈ S₂.biUnion plaqLinks :=
      Finset.mem_biUnion.mpr ⟨p, hp₂, by simp [plaqLinks]⟩
    exact Finset.disjoint_left.mp hdisj hℓ₁ hℓ₂
  let e : ((S₁ ∪ S₂ : Finset (Plaq src dst)) → ℕ) ≃ (S₁ → ℕ) × (S₂ → ℕ) :=
    { toFun := fun k => (fun p => k ⟨p.1, Finset.mem_union_left S₂ p.2⟩,
                         fun p => k ⟨p.1, Finset.mem_union_right S₁ p.2⟩)
      invFun := fun ⟨k₁, k₂⟩ p =>
        if h₁ : p.1 ∈ S₁ then k₁ ⟨p.1, h₁⟩
        else k₂ ⟨p.1, (Finset.mem_union.mp p.2).resolve_left h₁⟩
      left_inv := fun k => by
        funext ⟨p, hp⟩
        by_cases h₁ : p ∈ S₁
        · simp [h₁]
        · simp [h₁]
      right_inv := fun ⟨k₁, k₂⟩ => by
        ext ⟨p, hp⟩
        · simp [hp]
        · have hnot : p ∉ S₁ := Finset.disjoint_right.mp hdisjS hp
          simp [hnot] }
  let t₁ : (S₁ → ℕ) → ℝ := fun k₁ =>
    nonAbelianPolymerTerm β S₁ (fun p => if hp : p ∈ S₁ then k₁ ⟨p, hp⟩ + 1 else 0)
  let t₂ : (S₂ → ℕ) → ℝ := fun k₂ =>
    nonAbelianPolymerTerm β S₂ (fun p => if hp : p ∈ S₂ then k₂ ⟨p, hp⟩ + 1 else 0)
  have hsum₁_abs : Summable (fun k₁ => |t₁ k₁|) := summable_abs_nonAbelianPolymerTerm_pos β S₁
  have hsum₂_abs : Summable (fun k₂ => |t₂ k₂|) := summable_abs_nonAbelianPolymerTerm_pos β S₂
  have hsum₁ : Summable t₁ := Summable.of_norm (by simpa only [Real.norm_eq_abs] using hsum₁_abs)
  have hsum₂ : Summable t₂ := Summable.of_norm (by simpa only [Real.norm_eq_abs] using hsum₂_abs)
  have hprod_abs : Summable (fun q : (S₁ → ℕ) × (S₂ → ℕ) => |t₁ q.1| * |t₂ q.2|) :=
    hsum₁_abs.mul_of_nonneg hsum₂_abs (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  have hprod_sum : Summable (fun q : (S₁ → ℕ) × (S₂ → ℕ) => t₁ q.1 * t₂ q.2) := by
    refine Summable.of_norm ?_
    simpa only [Real.norm_eq_abs, abs_mul] using hprod_abs
  have hmul : HasSum (fun q : (S₁ → ℕ) × (S₂ → ℕ) => t₁ q.1 * t₂ q.2) ((∑' k₁, t₁ k₁) * (∑' k₂, t₂ k₂)) :=
    hsum₁.hasSum.mul hsum₂.hasSum hprod_sum
  have hcomp := (e.hasSum_iff (f := fun q : (S₁ → ℕ) × (S₂ → ℕ) => t₁ q.1 * t₂ q.2)).mpr hmul
  have hcongr : ∀ k : (S₁ ∪ S₂ : Finset (Plaq src dst)) → ℕ,
      nonAbelianPolymerTerm β (S₁ ∪ S₂) (fun p => if hp : p ∈ S₁ ∪ S₂ then k ⟨p, hp⟩ + 1 else 0) =
        t₁ (e k).1 * t₂ (e k).2 := by
    intro k
    let j : Plaq src dst → ℕ := fun p => if hp : p ∈ S₁ ∪ S₂ then k ⟨p, hp⟩ + 1 else 0
    let j₁ : Plaq src dst → ℕ := fun p => if hp : p ∈ S₁ then (e k).1 ⟨p, hp⟩ + 1 else 0
    let j₂ : Plaq src dst → ℕ := fun p => if hp : p ∈ S₂ then (e k).2 ⟨p, hp⟩ + 1 else 0
    have hj₁ : ∀ p ∈ S₁, j p = j₁ p := fun p hp => by simp [j, j₁, e, hp]
    have hj₂ : ∀ p ∈ S₂, j p = j₂ p := fun p hp => by simp [j, j₂, e, hp]
    change nonAbelianPolymerTerm β (S₁ ∪ S₂) j = nonAbelianPolymerTerm β S₁ j₁ * nonAbelianPolymerTerm β S₂ j₂
    unfold nonAbelianPolymerTerm
    rw [Finset.prod_union hdisjS]
    have hint_union :
        (∫ U, (∏ p ∈ S₁ ∪ S₂, su2CharOnSU2 (j p) (plaqHolonomy U p)) ∂(prodHaar L su2HaarOnSU2)) =
          (∫ U, (∏ p ∈ S₁, su2CharOnSU2 (j p) (plaqHolonomy U p)) ∂(prodHaar L su2HaarOnSU2)) *
          (∫ U, (∏ p ∈ S₂, su2CharOnSU2 (j p) (plaqHolonomy U p)) ∂(prodHaar L su2HaarOnSU2)) := by
      have hpt : (fun U : L → SU2 => ∏ p ∈ S₁ ∪ S₂, su2CharOnSU2 (j p) (plaqHolonomy U p)) =
          fun U => (∏ p ∈ S₁, su2CharOnSU2 (j p) (plaqHolonomy U p)) *
            (∏ p ∈ S₂, su2CharOnSU2 (j p) (plaqHolonomy U p)) := by
        funext U; exact Finset.prod_union hdisjS
      rw [hpt]
      exact haar_prod_su2Char_factorize_disjoint S₁ S₂ j hdisj
    rw [hint_union]
    have hc₁ : (∏ p ∈ S₁, (j p + 1 : ℝ) * wilsonCharRatio β (j p)) =
        ∏ p ∈ S₁, (j₁ p + 1 : ℝ) * wilsonCharRatio β (j₁ p) :=
      Finset.prod_congr rfl fun p hp => by rw [hj₁ p hp]
    have hc₂ : (∏ p ∈ S₂, (j p + 1 : ℝ) * wilsonCharRatio β (j p)) =
        ∏ p ∈ S₂, (j₂ p + 1 : ℝ) * wilsonCharRatio β (j₂ p) :=
      Finset.prod_congr rfl fun p hp => by rw [hj₂ p hp]
    have hi₁ : (∫ U, (∏ p ∈ S₁, su2CharOnSU2 (j p) (plaqHolonomy U p)) ∂(prodHaar L su2HaarOnSU2)) =
        ∫ U, (∏ p ∈ S₁, su2CharOnSU2 (j₁ p) (plaqHolonomy U p)) ∂(prodHaar L su2HaarOnSU2) := by
      congr 1; funext U; exact Finset.prod_congr rfl fun p hp => by rw [hj₁ p hp]
    have hi₂ : (∫ U, (∏ p ∈ S₂, su2CharOnSU2 (j p) (plaqHolonomy U p)) ∂(prodHaar L su2HaarOnSU2)) =
        ∫ U, (∏ p ∈ S₂, su2CharOnSU2 (j₂ p) (plaqHolonomy U p)) ∂(prodHaar L su2HaarOnSU2) := by
      congr 1; funext U; exact Finset.prod_congr rfl fun p hp => by rw [hj₂ p hp]
    rw [hc₁, hc₂, hi₁, hi₂]
    ring
  unfold nonAbelianPolymerWeight
  exact (hcomp.congr_fun fun k => hcongr k).tsum_eq

/-- Exact factorization of `nonAbelianPolymerWeight` over any finite pairwise link-disjoint family `𝒞`. -/
theorem nonAbelianPolymerWeight_factorize_finset [DecidableEq L]
    {src dst : L → V} [DecidableEq (Plaq src dst)]
    (β : ℝ) (𝒞 : Finset (Finset (Plaq src dst)))
    (hdisj : ∀ Γ₁ ∈ 𝒞, ∀ Γ₂ ∈ 𝒞, Γ₁ ≠ Γ₂ →
      Disjoint (Γ₁.biUnion plaqLinks) (Γ₂.biUnion plaqLinks)) :
    nonAbelianPolymerWeight β (𝒞.biUnion id) =
      ∏ Γ ∈ 𝒞, nonAbelianPolymerWeight β Γ := by
  induction 𝒞 using Finset.induction_on with
  | empty =>
    simp [nonAbelianPolymerWeight, nonAbelianPolymerTerm]
  | @insert Γ 𝒞' hΓ ih =>
    have hdisj' : ∀ Γ₁ ∈ 𝒞', ∀ Γ₂ ∈ 𝒞', Γ₁ ≠ Γ₂ →
        Disjoint (Γ₁.biUnion plaqLinks) (Γ₂.biUnion plaqLinks) :=
      fun Γ₁ h₁ Γ₂ h₂ hne =>
        hdisj Γ₁ (Finset.mem_insert_of_mem h₁) Γ₂ (Finset.mem_insert_of_mem h₂) hne
    have hdisj_head : Disjoint (Γ.biUnion plaqLinks) ((𝒞'.biUnion id).biUnion plaqLinks) := by
      rw [Finset.disjoint_left]
      intro ℓ hℓΓ hℓrest
      rw [Finset.mem_biUnion] at hℓrest
      rcases hℓrest with ⟨p, hp, hℓp⟩
      rw [Finset.mem_biUnion] at hp
      rcases hp with ⟨Γ', hΓ', hpΓ'⟩
      have hne : Γ ≠ Γ' := fun heq => hΓ (heq ▸ hΓ')
      have hd := hdisj Γ (Finset.mem_insert_self _ _) Γ' (Finset.mem_insert_of_mem hΓ') hne
      exact Finset.disjoint_left.mp hd hℓΓ (Finset.mem_biUnion.mpr ⟨p, hpΓ', hℓp⟩)
    rw [Finset.biUnion_insert, id_eq, nonAbelianPolymerWeight_factorize_disjoint β Γ (𝒞'.biUnion id) hdisj_head,
      Finset.prod_insert hΓ, ih hdisj']

/-- **Exact Partition Function Expansion as a Finite Sum of Spin-Summed Polymer Weights:**
    For EVERY finite lattice `(V, L, src, dst)` and EVERY finite plaquette set `P`:
      `wilsonZ (prodHaar L su2HaarOnSU2) β P / c₀(β)^{|P|} = ∑ S ∈ P.powerset, nonAbelianPolymerWeight β S`. -/
theorem wilsonZ_div_c0_pow_eq_sum_powerset {src dst : L → V} [DecidableEq (Plaq src dst)]
    (β : ℝ) (P : Finset (Plaq src dst)) :
    wilsonZ (prodHaar L su2HaarOnSU2) β P / (wilsonCharCoeff β 0) ^ P.card =
      ∑ S ∈ P.powerset, nonAbelianPolymerWeight β S := by
  let F : (P → ℕ) → ℝ := fun j =>
    (∏ p ∈ spinSupport P j, (j p + 1 : ℝ) * wilsonCharRatio β (j p)) *
      ∫ U, (∏ p ∈ spinSupport P j, su2CharOnSU2 (j p) (plaqHolonomy U p.1))
        ∂(prodHaar L su2HaarOnSU2)
  have hF_hasSum : HasSum F (wilsonZ (prodHaar L su2HaarOnSU2) β P / (wilsonCharCoeff β 0) ^ P.card) :=
    wilsonZ_div_c0_pow_hasSum β P
  have hF_abs : Summable (fun j : P → ℕ => |F j|) := by
    have hM_sum : Summable (fun j : P → ℕ => ∏ p : P, plaqSpinMajorant β (j p)) :=
      (prod_hasSum_pi (fun (_ : P) (n : ℕ) => plaqSpinMajorant β n)
        (fun _ => (summable_plaqSpinMajorant β).congr fun n =>
          (abs_of_nonneg (plaqSpinMajorant_nonneg β n)).symm)).2.summable
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_) hM_sum
    -- Rewrite `F j` over all `p : P`
    have hF_eq : F j = (∏ p : P, plaqSpinCoeff β (j p)) *
        ∫ U, (∏ p : P, su2CharOnSU2 (j p) (plaqHolonomy U p.1)) ∂(prodHaar L su2HaarOnSU2) := by
      dsimp only [F]
      rw [prod_plaqSpinCoeff_eq_support]
      simp_rw [prod_su2CharOnSU2_eq_support]
      rfl
    rw [hF_eq, abs_mul, Finset.abs_prod]
    have hI : |∫ U, (∏ p : P, su2CharOnSU2 (j p) (plaqHolonomy U p.1)) ∂(prodHaar L su2HaarOnSU2)| ≤
        ∏ p : P, (j p + 1 : ℝ) := by
      let μ := prodHaar L su2HaarOnSU2
      let G : (L → SU2) → ℝ := fun U => ∏ p : P, su2CharOnSU2 (j p) (plaqHolonomy U p.1)
      have hG_meas : Measurable G :=
        Finset.measurable_prod Finset.univ fun p _ =>
          (measurable_su2CharOnSU2 (j p)).comp (measurable_plaqHolonomy p.1)
      have hG_bdd : ∀ U : L → SU2, |G U| ≤ ∏ p : P, (j p + 1 : ℝ) := fun U => by
        dsimp only [G]; rw [Finset.abs_prod]
        exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun p _ => abs_su2CharOnSU2_le (j p) _)
      have hG_int : Integrable G μ :=
        Integrable.of_bound hG_meas.aestronglyMeasurable (∏ p : P, (j p + 1 : ℝ))
          (Filter.Eventually.of_forall fun U => by simpa [Real.norm_eq_abs] using hG_bdd U)
      calc
        |∫ U, G U ∂μ| ≤ ∫ U, |G U| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _U, (∏ p : P, (j p + 1 : ℝ)) ∂μ := integral_mono hG_int.abs (integrable_const _) hG_bdd
        _ = ∏ p : P, (j p + 1 : ℝ) := by simp [μ]
    calc
      (∏ p : P, |plaqSpinCoeff β (j p)|) *
          |∫ U, (∏ p : P, su2CharOnSU2 (j p) (plaqHolonomy U p.1)) ∂(prodHaar L su2HaarOnSU2)|
        ≤ (∏ p : P, |plaqSpinCoeff β (j p)|) * (∏ p : P, (j p + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hI (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      _ = ∏ p : P, (|plaqSpinCoeff β (j p)| * (j p + 1 : ℝ)) := (Finset.prod_mul_distrib).symm
      _ ≤ ∏ p : P, plaqSpinMajorant β (j p) := by
          refine Finset.prod_le_prod (fun _ _ => by positivity) fun p _ => ?_
          unfold plaqSpinCoeff plaqSpinMajorant
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j p + 1 : ℝ))]
          have hrat := abs_wilsonCharRatio_le_factorial β (j p)
          have hm := mul_le_mul_of_nonneg_left hrat (by positivity : (0 : ℝ) ≤ ((j p + 1 : ℝ) ^ 2))
          linarith
  -- Group `∑' j : P → ℕ, F j` by `φ j := ⟨(spinSupport P j).image Subtype.val, ...⟩ ∈ P.powerset`
  let φ : (P → ℕ) → P.powerset := fun j =>
    ⟨(spinSupport P j).image Subtype.val, Finset.mem_powerset.mpr (by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨⟨q, hq⟩, _, rfl⟩
      exact hq)⟩
  have hF_sum : Summable F := Summable.of_norm (by simpa only [Real.norm_eq_abs] using hF_abs)
  rw [← hF_hasSum.tsum_eq]
  -- Use `Equiv.sigmaFiberEquiv φ` + `tsum_sigma'`
  have hsigma : (∑' j : P → ℕ, F j) = ∑ S : P.powerset, ∑' j : {j : P → ℕ // φ j = S}, F j.1 := by
    have he := (Equiv.sigmaFiberEquiv φ).tsum_eq F
    rw [← he]
    have hsum_sig : Summable (fun x : Σ S : P.powerset, {j : P → ℕ // φ j = S} =>
        F (Equiv.sigmaFiberEquiv φ x)) :=
      (Equiv.sigmaFiberEquiv φ).summable_iff.mpr hF_sum
    rw [hsum_sig.tsum_sigma' (fun S => hsum_sig.comp_injective sigma_mk_injective),
      tsum_fintype]
    rfl
  rw [hsigma, ← Finset.sum_attach P.powerset]
  refine Finset.sum_congr rfl fun ⟨S, hS⟩ _ => ?_
  have hSsub : S ⊆ P := Finset.mem_powerset.mp hS
  -- Bijection between `{j : P → ℕ // φ j = ⟨S, hS⟩}` and `S → ℕ`
  let eFib : (S → ℕ) ≃ {j : P → ℕ // φ j = ⟨S, hS⟩} :=
    { toFun := fun k =>
        ⟨fun p => if hp : p.1 ∈ S then k ⟨p.1, hp⟩ + 1 else 0, by
          apply Subtype.ext
          ext q
          simp only [φ, spinSupport, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨p, hpP⟩, hne, rfl⟩
            by_contra hnot
            simp [hnot] at hne
          · intro hqS
            refine ⟨⟨q, hSsub hqS⟩, ?_, rfl⟩
            simp [hqS]⟩
      invFun := fun ⟨j, hj⟩ ⟨q, hqS⟩ => j ⟨q, hSsub hqS⟩ - 1
      left_inv := fun k => by
        funext ⟨q, hqS⟩
        simp [hqS]
      right_inv := fun ⟨j, hj⟩ => by
        apply Subtype.ext
        funext ⟨q, hqP⟩
        have hmem_iff : q ∈ S ↔ j ⟨q, hqP⟩ ≠ 0 := by
          have h1 := congrArg Subtype.val hj
          dsimp only [φ] at h1
          rw [← h1]
          simp only [spinSupport, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨p, hpP⟩, hne, rfl⟩; exact hne
          · intro hne; exact ⟨⟨q, hqP⟩, hne, rfl⟩
        by_cases hqS : q ∈ S
        · have hne : j ⟨q, hqP⟩ ≠ 0 := hmem_iff.mp hqS
          simp only [hqS, ↓reduceDIte]
          omega
        · have hzero : j ⟨q, hqP⟩ = 0 := not_not.mp (mt hmem_iff.mpr hqS)
          simp [hqS, hzero] }
  rw [← eFib.tsum_eq]
  unfold nonAbelianPolymerWeight
  refine tsum_congr fun k => ?_
  dsimp only [F, eFib, Equiv.coe_fn_mk, nonAbelianPolymerTerm]
  let embS : S ↪ P := ⟨fun p => ⟨p.1, hSsub p.2⟩, fun _ _ h => Subtype.ext (congrArg (fun x : P => x.1) h)⟩
  have hsupp_eq : spinSupport P (fun p : P => if hp : p.1 ∈ S then k ⟨p.1, hp⟩ + 1 else 0) =
      S.attach.map embS := by
    ext ⟨q, hqP⟩
    simp only [spinSupport, embS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Function.Embedding.coeFn_mk, Subtype.mk.injEq, Subtype.exists, exists_prop]
    constructor
    · intro hne
      by_cases hqS : q ∈ S
      · exact ⟨q, hqS, rfl⟩
      · simp [hqS] at hne
    · rintro ⟨p, hpS, rfl⟩
      simp [hpS]
  rw [hsupp_eq]
  have hcoeff :
      (∏ p ∈ S.attach.map embS,
        ((if hp : p.1 ∈ S then k ⟨p.1, hp⟩ + 1 else 0 : ℕ) + 1 : ℝ) *
          wilsonCharRatio β (if hp : p.1 ∈ S then k ⟨p.1, hp⟩ + 1 else 0)) =
      ∏ p ∈ S, (((if hp : p ∈ S then k ⟨p, hp⟩ + 1 else 0 : ℕ) + 1 : ℝ) *
          wilsonCharRatio β (if hp : p ∈ S then k ⟨p, hp⟩ + 1 else 0)) := by
    rw [Finset.prod_map]
    dsimp only [embS, Function.Embedding.coeFn_mk]
    exact Finset.prod_attach S (fun p => (((if hp : p ∈ S then k ⟨p, hp⟩ + 1 else 0 : ℕ) + 1 : ℝ) *
      wilsonCharRatio β (if hp : p ∈ S then k ⟨p, hp⟩ + 1 else 0)))
  have hint :
      (∫ U, (∏ p ∈ S.attach.map embS,
          su2CharOnSU2 (if hp : p.1 ∈ S then k ⟨p.1, hp⟩ + 1 else 0) (plaqHolonomy U p.1))
        ∂(prodHaar L su2HaarOnSU2)) =
      ∫ U, (∏ p ∈ S, su2CharOnSU2 (if hp : p ∈ S then k ⟨p, hp⟩ + 1 else 0) (plaqHolonomy U p))
        ∂(prodHaar L su2HaarOnSU2) := by
    congr 1; funext U
    rw [Finset.prod_map]
    dsimp only [embS, Function.Embedding.coeFn_mk]
    exact Finset.prod_attach S (fun p =>
      su2CharOnSU2 (if hp : p ∈ S then k ⟨p, hp⟩ + 1 else 0) (plaqHolonomy U p))
  rw [hcoeff, hint]

end MultiLinkHaarActivityBound

-- ============================================================================
-- Section 5: 4D Hypercubic Lattice Embedding, Exact Polymer Partition Function,
--            & Zero-Hypothesis 4D Strong-Coupling KP Cluster Theorem
-- ============================================================================

section FourDimensionalClusterTheorem

/-- Commutativity of coordinate steps on `ℤ^4`. -/
lemma step4D_comm (x : Site4D) (μ ν : Fin 4) :
    step4D (step4D x μ) ν = step4D (step4D x ν) μ := by
  funext i
  by_cases h1 : i = μ <;> by_cases h2 : i = ν
  · subst h1; subst h2; simp [step4D]
  · subst h1; simp [step4D, h2]
  · subst h2; simp [step4D, h1]
  · simp [step4D, h1, h2]

/-- The finite set of 4D links touched by a finite plaquette region `Λ : Finset Plaquette4D`. -/
def links4D (Λ : Finset Plaquette4D) : Finset Link4D :=
  Λ.biUnion plaquetteBoundary

/-- The finite link subtype `L4D Λ := { ℓ : Link4D // ℓ ∈ links4D Λ }`. -/
abbrev L4D (Λ : Finset Plaquette4D) := { ℓ : Link4D // ℓ ∈ links4D Λ }

/-- Source vertex of a 4D link `⟨x, μ⟩` is `x`. -/
def src4D (Λ : Finset Plaquette4D) (ℓ : L4D Λ) : Site4D := ℓ.1.base

/-- Destination vertex of a 4D link `⟨x, μ⟩` is `x + e_μ`. -/
def dst4D (Λ : Finset Plaquette4D) (ℓ : L4D Λ) : Site4D := step4D ℓ.1.base ℓ.1.dir

/-- Canonical embedding of a 4D plaquette `p ∈ Λ` as a closed oriented 4-link `Plaq (src4D Λ) (dst4D Λ)`. -/
def plaq4DOfMem (Λ : Finset Plaquette4D) (p : Plaquette4D) (hp : p ∈ Λ) :
    Plaq (src4D Λ) (dst4D Λ) where
  e1 := ⟨⟨⟨p.base, p.plane.1.1⟩, Finset.mem_biUnion.mpr ⟨p, hp, by simp [plaquetteBoundary]⟩⟩, true⟩
  e2 := ⟨⟨⟨step4D p.base p.plane.1.1, p.plane.1.2⟩,
    Finset.mem_biUnion.mpr ⟨p, hp, by simp [plaquetteBoundary]⟩⟩, true⟩
  e3 := ⟨⟨⟨step4D p.base p.plane.1.2, p.plane.1.1⟩,
    Finset.mem_biUnion.mpr ⟨p, hp, by simp [plaquetteBoundary]⟩⟩, false⟩
  e4 := ⟨⟨⟨p.base, p.plane.1.2⟩, Finset.mem_biUnion.mpr ⟨p, hp, by simp [plaquetteBoundary]⟩⟩, false⟩
  h12 := rfl
  h23 := by
    simp [OrientedLink.endV, OrientedLink.startV, dst4D, step4D_comm]
  h34 := rfl
  h41 := rfl

lemma plaq4DOfMem_injective (Λ : Finset Plaquette4D) {p q : Plaquette4D}
    (hp : p ∈ Λ) (hq : q ∈ Λ) (heq : plaq4DOfMem Λ p hp = plaq4DOfMem Λ q hq) :
    p = q := by
  have he1 : (plaq4DOfMem Λ p hp).e1.link.1 = (plaq4DOfMem Λ q hq).e1.link.1 :=
    congrArg (fun r => r.e1.link.1) heq
  have he4 : (plaq4DOfMem Λ p hp).e4.link.1 = (plaq4DOfMem Λ q hq).e4.link.1 :=
    congrArg (fun r => r.e4.link.1) heq
  have hbase : p.base = q.base := congrArg Link4D.base he1
  have h1 : p.plane.1.1 = q.plane.1.1 := congrArg Link4D.dir he1
  have h2 : p.plane.1.2 = q.plane.1.2 := congrArg Link4D.dir he4
  exact Plaquette4D.ext hbase (Subtype.ext (Prod.ext h1 h2))

lemma mem_plaqLinks_plaq4DOfMem_iff (Λ : Finset Plaquette4D) {p : Plaquette4D} (hp : p ∈ Λ)
    (ℓ : L4D Λ) :
    ℓ ∈ plaqLinks (plaq4DOfMem Λ p hp) ↔ ℓ.1 ∈ plaquetteBoundary p := by
  simp only [plaqLinks, plaq4DOfMem, plaquetteBoundary, Finset.mem_insert, Finset.mem_singleton,
    Subtype.ext_iff]
  tauto

/-- Every 4D hypercubic plaquette `p ∈ Λ` is simple on every one of its 4 boundary links. -/
lemma plaqSimpleOnLink_plaq4DOfMem (Λ : Finset Plaquette4D) {p : Plaquette4D} (hp : p ∈ Λ)
    {ℓ : L4D Λ} (hℓ : ℓ.1 ∈ plaquetteBoundary p) :
    PlaqSimpleOnLink (plaq4DOfMem Λ p hp) ℓ := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩
  have hne : μ ≠ ν := ne_of_lt hlt
  have h12 : (⟨x, μ⟩ : Link4D) ≠ ⟨step4D x μ, ν⟩ := fun h => hne (congrArg Link4D.dir h)
  have h13 : (⟨x, μ⟩ : Link4D) ≠ ⟨step4D x ν, μ⟩ := fun h => step4D_ne_self x ν (congrArg Link4D.base h).symm
  have h14 : (⟨x, μ⟩ : Link4D) ≠ ⟨x, ν⟩ := fun h => hne (congrArg Link4D.dir h)
  have h23 : (⟨step4D x μ, ν⟩ : Link4D) ≠ ⟨step4D x ν, μ⟩ := fun h => hne.symm (congrArg Link4D.dir h)
  have h24 : (⟨step4D x μ, ν⟩ : Link4D) ≠ ⟨x, ν⟩ := fun h => step4D_ne_self x μ (congrArg Link4D.base h)
  have h34 : (⟨step4D x ν, μ⟩ : Link4D) ≠ ⟨x, ν⟩ := fun h => hne (congrArg Link4D.dir h)
  unfold plaquetteBoundary at hℓ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
  unfold PlaqSimpleOnLink plaq4DOfMem
  simp only [ne_eq, Subtype.ext_iff]
  rcases hℓ with h | h | h | h
  · left; exact ⟨h.symm, fun e => h12 (h.symm.trans e.symm), fun e => h13 (h.symm.trans e.symm),
      fun e => h14 (h.symm.trans e.symm)⟩
  · right; right; left; exact ⟨fun e => h13 (e.trans h), fun e => h23 (e.trans h), h.symm,
      fun e => h34 (h.symm.trans e.symm)⟩
  · right; right; right; exact ⟨fun e => h14 (e.trans h), fun e => h24 (e.trans h),
      fun e => h34 (e.trans h), h.symm⟩
  · right; left; exact ⟨fun e => h12 (e.trans h), h.symm, fun e => h23 (h.symm.trans e.symm),
      fun e => h24 (h.symm.trans e.symm)⟩

/-- Image of a subset `S ⊆ Λ` under the canonical embedding `plaq4DOfMem Λ`. -/
noncomputable def embedPlaqs4D (Λ S : Finset Plaquette4D) : Finset (Plaq (src4D Λ) (dst4D Λ)) := by
  classical
  exact (S ∩ Λ).attach.image (fun p => plaq4DOfMem Λ p.1 (Finset.mem_inter.mp p.2).2)

lemma embedPlaqs4D_card {Λ S : Finset Plaquette4D} (hS : S ⊆ Λ) :
    (embedPlaqs4D Λ S).card = S.card := by
  classical
  unfold embedPlaqs4D
  have hinter : S ∩ Λ = S := Finset.inter_eq_left.mpr hS
  rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (plaq4DOfMem_injective Λ _ _ h)),
    Finset.card_attach, hinter]

/-- The actual finite-volume 4D hypercubic `SU(2)` Wilson partition function on `Λ : Finset Plaquette4D`. -/
noncomputable def wilsonZ4D (Λ : Finset Plaquette4D) (β : ℝ) : ℝ :=
  wilsonZ (prodHaar (L4D Λ) su2HaarOnSU2) β (embedPlaqs4D Λ Λ)

/-- Spin-summed non-Abelian polymer weight on a 4D plaquette subset `Γ ⊆ Λ`. -/
noncomputable def nonAbelianPolymerWeight4D (Λ : Finset Plaquette4D) (β : ℝ)
    (Γ : Finset Plaquette4D) : ℝ := by
  classical
  exact nonAbelianPolymerWeight (L := L4D Λ) (src := src4D Λ) (dst := dst4D Λ) β (embedPlaqs4D Λ Γ)

lemma abs_nonAbelianPolymerWeight4D_le {Λ Γ : Finset Plaquette4D} (hΓ : Γ ⊆ Λ) (β : ℝ) :
    |nonAbelianPolymerWeight4D Λ β Γ| ≤ (su2SpinSummedRho β) ^ Γ.card := by
  classical
  unfold nonAbelianPolymerWeight4D
  rw [← embedPlaqs4D_card hΓ]
  exact abs_nonAbelianPolymerWeight_le β (embedPlaqs4D Λ Γ)

/-- Reflexive, symmetric link-sharing incompatibility relation on 4D plaquette polymers:
    `Γ₁` and `Γ₂` are incompatible iff `Γ₁ = Γ₂` or they share a boundary link. -/
def polymerIncompat (Γ₁ Γ₂ : Finset Plaquette4D) : Prop :=
  Γ₁ = Γ₂ ∨ ∃ p ∈ Γ₁, ∃ q ∈ Γ₂, plaquetteIncompat p q

noncomputable instance instDecidableRelPolymerIncompat : DecidableRel polymerIncompat :=
  fun _ _ => Classical.propDecidable _

lemma polymerIncompat_refl (Γ : Finset Plaquette4D) : polymerIncompat Γ Γ :=
  Or.inl rfl

lemma polymerIncompat_symm (Γ₁ Γ₂ : Finset Plaquette4D) :
    polymerIncompat Γ₁ Γ₂ → polymerIncompat Γ₂ Γ₁ := by
  rintro (rfl | ⟨p, hp, q, hq, hinc⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨q, hq, p, hp, plaquetteIncompat_symm p q hinc⟩

/-- Finite set of all 4D non-Abelian polymers (nonempty link-connected plaquette clusters) in `Λ`. -/
noncomputable def polymers4D (Λ : Finset Plaquette4D) : Finset (Finset Plaquette4D) := by
  classical
  exact Λ.powerset.filter (fun Γ => IsLinkConnected Γ ∧ Γ.Nonempty)

lemma mem_polymers4D_iff (Λ Γ : Finset Plaquette4D) :
    Γ ∈ polymers4D Λ ↔ Γ ⊆ Λ ∧ IsLinkConnected Γ ∧ Γ.Nonempty := by
  classical
  unfold polymers4D
  simp only [Finset.mem_filter, Finset.mem_powerset]

/-- Link-connected component of `p` inside `S : Finset Plaquette4D`. -/
noncomputable def linkComponent (S : Finset Plaquette4D) (p : Plaquette4D) : Finset Plaquette4D := by
  classical
  exact S.filter (fun q => ∃ L : List Plaquette4D, IsPathIn S p q L)

/-- The set of all link-connected components of `S : Finset Plaquette4D`. -/
noncomputable def linkComponents (S : Finset Plaquette4D) : Finset (Finset Plaquette4D) :=
  S.image (linkComponent S)

lemma mem_linkComponent_self {S : Finset Plaquette4D} {p : Plaquette4D} (hp : p ∈ S) :
    p ∈ linkComponent S p := by
  classical
  unfold linkComponent
  exact Finset.mem_filter.mpr ⟨hp, [], hp, rfl⟩

lemma linkComponent_subset (S : Finset Plaquette4D) (p : Plaquette4D) :
    linkComponent S p ⊆ S := by
  classical
  exact Finset.filter_subset _ S

lemma linkComponent_isLinkConnected {S : Finset Plaquette4D} {p : Plaquette4D} (_hp : p ∈ S) :
    IsLinkConnected (linkComponent S p) := by
  classical
  intro x hx y hy
  simp only [linkComponent, Finset.mem_filter] at hx hy
  rcases hx with ⟨hxS, Lx, hLx⟩
  rcases hy with ⟨hyS, Ly, hLy⟩
  obtain ⟨Lx_rev, hLx_rev⟩ := hLx.reverse_aux
  refine ⟨Lx_rev ++ Ly, ?_⟩
  have hpath : IsPathIn S x y (Lx_rev ++ Ly) := hLx_rev.append hLy
  -- Every vertex along a path starting from `x ∈ linkComponent S p` stays in `linkComponent S p`.
  have hlift : ∀ (u v : Plaquette4D) (L : List Plaquette4D),
      IsPathIn S u v L → (∃ L₀, IsPathIn S p u L₀) → IsPathIn (linkComponent S p) u v L := by
    intro u v L
    induction L generalizing u with
    | nil =>
      rintro ⟨huS, rfl⟩ hu_reach
      exact ⟨Finset.mem_filter.mpr ⟨huS, hu_reach⟩, rfl⟩
    | cons r rest ih =>
      rintro ⟨huS, hrS, hadj, hrest⟩ ⟨L₀, hL₀⟩
      have hr_reach : ∃ L₁, IsPathIn S p r L₁ :=
        ⟨L₀ ++ [r], hL₀.append ⟨huS, hrS, hadj, hrS, rfl⟩⟩
      exact ⟨Finset.mem_filter.mpr ⟨huS, L₀, hL₀⟩, Finset.mem_filter.mpr ⟨hrS, hr_reach⟩,
        hadj, ih r hrest hr_reach⟩
  exact hlift x y (Lx_rev ++ Ly) hpath ⟨Lx, hLx⟩

lemma linkComponent_eq_of_mem {S : Finset Plaquette4D} {p q : Plaquette4D}
    (hq : q ∈ linkComponent S p) : linkComponent S q = linkComponent S p := by
  classical
  simp only [linkComponent, Finset.mem_filter] at hq
  rcases hq with ⟨hqS, Lpq, hLpq⟩
  obtain ⟨Lqp, hLqp⟩ := hLpq.reverse_aux
  ext r
  simp only [linkComponent, Finset.mem_filter]
  constructor
  · rintro ⟨hrS, Lqr, hLqr⟩
    exact ⟨hrS, Lpq ++ Lqr, hLpq.append hLqr⟩
  · rintro ⟨hrS, Lpr, hLpr⟩
    exact ⟨hrS, Lqp ++ Lpr, hLqp.append hLpr⟩

lemma linkComponents_mem_polymers4D {Λ S : Finset Plaquette4D} (hS : S ⊆ Λ) :
    linkComponents S ⊆ polymers4D Λ := by
  intro Γ hΓ
  rcases Finset.mem_image.mp hΓ with ⟨p, hp, rfl⟩
  rw [mem_polymers4D_iff]
  exact ⟨Finset.Subset.trans (linkComponent_subset S p) hS,
    linkComponent_isLinkConnected hp, ⟨p, mem_linkComponent_self hp⟩⟩

lemma linkComponents_compatible (S : Finset Plaquette4D) :
    IsCompatibleSet polymerIncompat (linkComponents S) := by
  classical
  intro Γ₁ h₁ Γ₂ h₂ hne hinc
  rcases hinc with rfl | ⟨p, hp, q, hq, hinc⟩
  · exact hne rfl
  · rcases Finset.mem_image.mp h₁ with ⟨r₁, hr₁, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨r₂, hr₂, rfl⟩
    have hp_eq := linkComponent_eq_of_mem hp
    have hq_eq := linkComponent_eq_of_mem hq
    have hpS : p ∈ S := linkComponent_subset S r₁ hp
    have hqS : q ∈ S := linkComponent_subset S r₂ hq
    have hq_in_p : q ∈ linkComponent S p := by
      unfold linkComponent
      refine Finset.mem_filter.mpr ⟨hqS, ?_⟩
      rcases hinc with rfl | hadj
      · exact ⟨[], hpS, rfl⟩
      · exact ⟨[q], hpS, hqS, hadj, hqS, rfl⟩
    have heq : linkComponent S r₁ = linkComponent S r₂ := by
      rw [← hp_eq, ← hq_eq, linkComponent_eq_of_mem hq_in_p]
    exact hne heq

lemma linkComponents_biUnion_eq (S : Finset Plaquette4D) :
    (linkComponents S).biUnion id = S := by
  ext p
  simp only [linkComponents, Finset.mem_biUnion, Finset.mem_image, id_eq]
  constructor
  · rintro ⟨_, ⟨r, _, rfl⟩, hp⟩
    exact linkComponent_subset S r hp
  · intro hp
    exact ⟨linkComponent S p, ⟨p, hp, rfl⟩, mem_linkComponent_self hp⟩

lemma linkComponents_of_compatible_biUnion {Λ : Finset Plaquette4D}
    {𝒞 : Finset (Finset Plaquette4D)}
    (h𝒞_sub : 𝒞 ⊆ polymers4D Λ)
    (h𝒞_compat : IsCompatibleSet polymerIncompat 𝒞) :
    linkComponents (𝒞.biUnion id) = 𝒞 := by
  classical
  let S := 𝒞.biUnion id
  have hcomp_eq : ∀ Γ ∈ 𝒞, ∀ p ∈ Γ, linkComponent S p = Γ := by
    intro Γ hΓ p hpΓ
    have hΓ_conn : IsLinkConnected Γ := ((mem_polymers4D_iff Λ Γ).mp (h𝒞_sub hΓ)).2.1
    have hΓ_sub : Γ ⊆ S := fun x hx => Finset.mem_biUnion.mpr ⟨Γ, hΓ, hx⟩
    ext q
    simp only [linkComponent, Finset.mem_filter]
    constructor
    · rintro ⟨hqS, L, hL⟩
      -- By induction on `L`, any path in `S` starting in `Γ` stays in `Γ`!
      have hstay : ∀ (u v : Plaquette4D) (L : List Plaquette4D),
          IsPathIn S u v L → u ∈ Γ → v ∈ Γ := by
        intro u v L
        induction L generalizing u with
        | nil => rintro ⟨_, rfl⟩ hu; exact hu
        | cons r rest ih =>
          rintro ⟨_, hrS, hadj, hrest⟩ hu
          rcases Finset.mem_biUnion.mp hrS with ⟨Γ', hΓ', hrΓ'⟩
          have hΓ_eq : Γ = Γ' := by
            by_contra hne
            exact h𝒞_compat Γ hΓ Γ' hΓ' hne (Or.inr ⟨u, hu, r, hrΓ', Or.inr hadj⟩)
          subst hΓ_eq
          exact ih r hrest hrΓ'
      exact hstay p q L hL hpΓ
    · intro hqΓ
      obtain ⟨L, hL⟩ := hΓ_conn p hpΓ q hqΓ
      exact ⟨hΓ_sub hqΓ, L, hL.mono hΓ_sub⟩
  ext Γ
  constructor
  · intro hΓ
    rcases Finset.mem_image.mp hΓ with ⟨p, hpS, rfl⟩
    rcases Finset.mem_biUnion.mp hpS with ⟨Γ', hΓ', hpΓ'⟩
    rw [hcomp_eq Γ' hΓ' p hpΓ']
    exact hΓ'
  · intro hΓ
    obtain ⟨p, hpΓ⟩ := ((mem_polymers4D_iff Λ Γ).mp (h𝒞_sub hΓ)).2.2
    refine Finset.mem_image.mpr ⟨p, Finset.mem_biUnion.mpr ⟨Γ, hΓ, hpΓ⟩, hcomp_eq Γ hΓ p hpΓ⟩

/-- **Exact 4D Polymer Partition Function Identity:**
    For EVERY finite 4D hypercubic plaquette region `Λ : Finset Plaquette4D` and EVERY `β : ℝ`:
      `wilsonZ4D Λ β / (wilsonCharCoeff β 0) ^ Λ.card =`
      `polymerZ polymerIncompat (nonAbelianPolymerWeight4D Λ β) (polymers4D Λ)`. -/
theorem wilsonZ4D_div_c0_pow_eq_polymerZ (Λ : Finset Plaquette4D) (β : ℝ) :
    wilsonZ4D Λ β / (wilsonCharCoeff β 0) ^ Λ.card =
      polymerZ polymerIncompat (nonAbelianPolymerWeight4D Λ β) (polymers4D Λ) := by
  classical
  unfold wilsonZ4D polymerZ
  rw [← embedPlaqs4D_card (Finset.Subset.refl Λ), wilsonZ_div_c0_pow_eq_sum_powerset]
  -- Step 1: Bijection `S ↦ embedPlaqs4D Λ S` between `Λ.powerset` and `(embedPlaqs4D Λ Λ).powerset`
  have hstep1 :
      (∑ T ∈ (embedPlaqs4D Λ Λ).powerset,
          nonAbelianPolymerWeight (L := L4D Λ) (src := src4D Λ) (dst := dst4D Λ) β T) =
      ∑ S ∈ Λ.powerset, nonAbelianPolymerWeight4D Λ β S := by
    symm
    refine Finset.sum_nbij (fun S => embedPlaqs4D Λ S) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powerset] at hS ⊢
      intro x hx
      unfold embedPlaqs4D at hx ⊢
      rcases Finset.mem_image.mp hx with ⟨⟨p, hp⟩, _, rfl⟩
      exact Finset.mem_image.mpr ⟨⟨p, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hp).2, (Finset.mem_inter.mp hp).2⟩⟩,
        Finset.mem_attach _ _, rfl⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      dsimp only at heq
      have hsub₁ : S₁ ⊆ Λ := Finset.mem_powerset.mp (Finset.mem_coe.mp hS₁)
      have hsub₂ : S₂ ⊆ Λ := Finset.mem_powerset.mp (Finset.mem_coe.mp hS₂)
      ext p
      constructor
      · intro hp
        have hmem : plaq4DOfMem Λ p (hsub₁ hp) ∈ embedPlaqs4D Λ S₁ := by
          unfold embedPlaqs4D
          exact Finset.mem_image.mpr ⟨⟨p, Finset.mem_inter.mpr ⟨hp, hsub₁ hp⟩⟩, Finset.mem_attach _ _, rfl⟩
        rw [heq] at hmem
        unfold embedPlaqs4D at hmem
        rcases Finset.mem_image.mp hmem with ⟨⟨q, hq⟩, _, hqp⟩
        have hpeq := plaq4DOfMem_injective Λ _ _ hqp
        subst hpeq
        exact (Finset.mem_inter.mp hq).1
      · intro hp
        have hmem : plaq4DOfMem Λ p (hsub₂ hp) ∈ embedPlaqs4D Λ S₂ := by
          unfold embedPlaqs4D
          exact Finset.mem_image.mpr ⟨⟨p, Finset.mem_inter.mpr ⟨hp, hsub₂ hp⟩⟩, Finset.mem_attach _ _, rfl⟩
        rw [← heq] at hmem
        unfold embedPlaqs4D at hmem
        rcases Finset.mem_image.mp hmem with ⟨⟨q, hq⟩, _, hqp⟩
        have hpeq := plaq4DOfMem_injective Λ _ _ hqp
        subst hpeq
        exact (Finset.mem_inter.mp hq).1
    · intro T hT
      have hTsub : T ⊆ embedPlaqs4D Λ Λ := Finset.mem_powerset.mp (Finset.mem_coe.mp hT)
      let S : Finset Plaquette4D := Λ.filter (fun p => ∃ hp : p ∈ Λ, plaq4DOfMem Λ p hp ∈ T)
      refine ⟨S, Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ Λ)), ?_⟩
      ext x
      constructor
      · intro hx
        unfold embedPlaqs4D at hx
        rcases Finset.mem_image.mp hx with ⟨⟨p, hp⟩, _, rfl⟩
        have hpS : p ∈ S := (Finset.mem_inter.mp hp).1
        rcases (Finset.mem_filter.mp hpS).2 with ⟨_, hmem⟩
        exact hmem
      · intro hx
        have hxΛ := hTsub hx
        unfold embedPlaqs4D at hxΛ ⊢
        rcases Finset.mem_image.mp hxΛ with ⟨⟨p, hp⟩, _, rfl⟩
        have hpΛ : p ∈ Λ := (Finset.mem_inter.mp hp).2
        have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hpΛ, hpΛ, hx⟩
        exact Finset.mem_image.mpr ⟨⟨p, Finset.mem_inter.mpr ⟨hpS, hpΛ⟩⟩, Finset.mem_attach _ _, rfl⟩
    · intro S _
      rfl
  rw [hstep1]
  -- Step 2: Bijection `𝒞 ↦ 𝒞.biUnion id` between compatible subsets of `polymers4D Λ` and `Λ.powerset`
  symm
  refine Finset.sum_nbij (fun 𝒞 => 𝒞.biUnion id) ?_ ?_ ?_ ?_
  · intro 𝒞 h𝒞
    simp only [Finset.mem_filter, Finset.mem_powerset] at h𝒞 ⊢
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨Γ, hΓ, hpΓ⟩
    exact ((mem_polymers4D_iff Λ Γ).mp (h𝒞.1 hΓ)).1 hpΓ
  · intro 𝒞₁ h₁ 𝒞₂ h₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at h₁ h₂
    have e1 := linkComponents_of_compatible_biUnion h₁.1 h₁.2
    have e2 := linkComponents_of_compatible_biUnion h₂.1 h₂.2
    rw [← e1, ← e2, heq]
  · intro S hS
    have hSsub : S ⊆ Λ := Finset.mem_powerset.mp (Finset.mem_coe.mp hS)
    refine ⟨linkComponents S, ?_, linkComponents_biUnion_eq S⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨linkComponents_mem_polymers4D hSsub, linkComponents_compatible S⟩
  · intro 𝒞 h𝒞
    simp only [Finset.mem_filter, Finset.mem_powerset] at h𝒞
    -- Apply exact link-disjoint factorization `nonAbelianPolymerWeight_factorize_finset`!
    let 𝒞_emb : Finset (Finset (Plaq (src4D Λ) (dst4D Λ))) := 𝒞.image (embedPlaqs4D Λ)
    have hemb_inj : Set.InjOn (embedPlaqs4D Λ) (𝒞 : Set (Finset Plaquette4D)) := by
      intro Γ₁ h₁ Γ₂ h₂ heq
      have hsub₁ : Γ₁ ⊆ Λ := ((mem_polymers4D_iff Λ Γ₁).mp (h𝒞.1 h₁)).1
      have hsub₂ : Γ₂ ⊆ Λ := ((mem_polymers4D_iff Λ Γ₂).mp (h𝒞.1 h₂)).1
      ext p
      constructor
      · intro hp
        have hmem : plaq4DOfMem Λ p (hsub₁ hp) ∈ embedPlaqs4D Λ Γ₁ := by
          unfold embedPlaqs4D
          exact Finset.mem_image.mpr ⟨⟨p, Finset.mem_inter.mpr ⟨hp, hsub₁ hp⟩⟩, Finset.mem_attach _ _, rfl⟩
        rw [heq] at hmem
        unfold embedPlaqs4D at hmem
        rcases Finset.mem_image.mp hmem with ⟨⟨q, hq⟩, _, hqp⟩
        have hpeq := plaq4DOfMem_injective Λ _ _ hqp
        subst hpeq
        exact (Finset.mem_inter.mp hq).1
      · intro hp
        have hmem : plaq4DOfMem Λ p (hsub₂ hp) ∈ embedPlaqs4D Λ Γ₂ := by
          unfold embedPlaqs4D
          exact Finset.mem_image.mpr ⟨⟨p, Finset.mem_inter.mpr ⟨hp, hsub₂ hp⟩⟩, Finset.mem_attach _ _, rfl⟩
        rw [← heq] at hmem
        unfold embedPlaqs4D at hmem
        rcases Finset.mem_image.mp hmem with ⟨⟨q, hq⟩, _, hqp⟩
        have hpeq := plaq4DOfMem_injective Λ _ _ hqp
        subst hpeq
        exact (Finset.mem_inter.mp hq).1
    have hbiU_eq : embedPlaqs4D Λ (𝒞.biUnion id) = 𝒞_emb.biUnion id := by
      ext x
      simp only [𝒞_emb, Finset.mem_biUnion, Finset.mem_image, id_eq]
      constructor
      · intro hx
        unfold embedPlaqs4D at hx
        rcases Finset.mem_image.mp hx with ⟨⟨p, hp⟩, _, rfl⟩
        rcases Finset.mem_inter.mp hp with ⟨hpU, hpΛ⟩
        rcases Finset.mem_biUnion.mp hpU with ⟨Γ, hΓ, hpΓ⟩
        refine ⟨embedPlaqs4D Λ Γ, ⟨Γ, hΓ, rfl⟩, ?_⟩
        unfold embedPlaqs4D
        exact Finset.mem_image.mpr ⟨⟨p, Finset.mem_inter.mpr ⟨hpΓ, hpΛ⟩⟩, Finset.mem_attach _ _, rfl⟩
      · rintro ⟨_, ⟨Γ, hΓ, rfl⟩, hx⟩
        unfold embedPlaqs4D at hx ⊢
        rcases Finset.mem_image.mp hx with ⟨⟨p, hp⟩, _, rfl⟩
        rcases Finset.mem_inter.mp hp with ⟨hpΓ, hpΛ⟩
        exact Finset.mem_image.mpr
          ⟨⟨p, Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨Γ, hΓ, hpΓ⟩, hpΛ⟩⟩, Finset.mem_attach _ _, rfl⟩
    have hdisj_emb : ∀ T₁ ∈ 𝒞_emb, ∀ T₂ ∈ 𝒞_emb, T₁ ≠ T₂ →
        Disjoint (T₁.biUnion plaqLinks) (T₂.biUnion plaqLinks) := by
      intro T₁ h₁ T₂ h₂ hne
      rcases Finset.mem_image.mp h₁ with ⟨Γ₁, hΓ₁, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨Γ₂, hΓ₂, rfl⟩
      have hΓne : Γ₁ ≠ Γ₂ := fun h => hne (congrArg _ h)
      rw [Finset.disjoint_left]
      intro ℓ hℓ₁ hℓ₂
      rcases Finset.mem_biUnion.mp hℓ₁ with ⟨x₁, hx₁, hℓx₁⟩
      rcases Finset.mem_biUnion.mp hℓ₂ with ⟨x₂, hx₂, hℓx₂⟩
      unfold embedPlaqs4D at hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨⟨p₁, hp₁⟩, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨⟨p₂, hp₂⟩, _, rfl⟩
      have hb₁ : ℓ.1 ∈ plaquetteBoundary p₁ := (mem_plaqLinks_plaq4DOfMem_iff Λ _ ℓ).mp hℓx₁
      have hb₂ : ℓ.1 ∈ plaquetteBoundary p₂ := (mem_plaqLinks_plaq4DOfMem_iff Λ _ ℓ).mp hℓx₂
      have hinc : plaquetteIncompat p₁ p₂ := by
        by_cases hp : p₁ = p₂
        · exact Or.inl hp
        · exact Or.inr ((mem_plaquetteNeighbors_iff p₁ p₂).mpr ⟨Ne.symm hp, ℓ.1, hb₁, hb₂⟩)
      exact h𝒞.2 Γ₁ hΓ₁ Γ₂ hΓ₂ hΓne
        (Or.inr ⟨p₁, (Finset.mem_inter.mp hp₁).1, p₂, (Finset.mem_inter.mp hp₂).1, hinc⟩)
    unfold nonAbelianPolymerWeight4D
    rw [hbiU_eq, nonAbelianPolymerWeight_factorize_finset β 𝒞_emb hdisj_emb]
    exact (Finset.prod_image hemb_inj).symm

/-- Explicit zero-hypothesis 4D multi-plaquette strong-coupling threshold:
    `su2MultiPlaqBeta0 := 1 / (3200 * exp 6) > 0`. -/
noncomputable def su2MultiPlaqBeta0 : ℝ :=
  1 / (3200 * Real.exp 6)

theorem su2MultiPlaqBeta0_pos : 0 < su2MultiPlaqBeta0 := by
  unfold su2MultiPlaqBeta0; positivity

lemma su2MultiPlaqBeta0_le_one : su2MultiPlaqBeta0 ≤ 1 := by
  unfold su2MultiPlaqBeta0
  have hexp : (1 : ℝ) ≤ Real.exp 6 := Real.one_le_exp (by norm_num)
  rw [div_le_one (by positivity)]
  linarith

/-- On `0 < β ≤ su2MultiPlaqBeta0`, the 4D KP contraction parameter satisfies
    `400 * su2SpinSummedRho β * exp 1 ≤ 1 / 2`. -/
lemma four_hundred_mul_rho_mul_e_le_half {β : ℝ} (hβ0 : 0 < β) (hβle : β ≤ su2MultiPlaqBeta0) :
    400 * su2SpinSummedRho β * Real.exp 1 ≤ 1 / 2 := by
  have hβ1 : β ≤ 1 := le_trans hβle su2MultiPlaqBeta0_le_one
  have hrho : su2SpinSummedRho β ≤ 4 * β * Real.exp (5 * β) := su2SpinSummedRho_le_linear hβ0.le
  have hexp5 : Real.exp (5 * β) ≤ Real.exp 5 := Real.exp_le_exp.mpr (by linarith)
  have hrho2 : su2SpinSummedRho β ≤ 4 * β * Real.exp 5 := by
    calc
      su2SpinSummedRho β ≤ 4 * β * Real.exp (5 * β) := hrho
      _ ≤ 4 * β * Real.exp 5 := mul_le_mul_of_nonneg_left hexp5 (by positivity)
  have hprod : 400 * su2SpinSummedRho β * Real.exp 1 ≤ 1600 * β * Real.exp 6 := by
    have h6 : Real.exp 5 * Real.exp 1 = Real.exp 6 := by rw [← Real.exp_add]; norm_num
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrho2 (by norm_num : (0 : ℝ) ≤ 400)) (Real.exp_pos 1).le
    calc
      400 * su2SpinSummedRho β * Real.exp 1 ≤ 400 * (4 * β * Real.exp 5) * Real.exp 1 := hmul
      _ = 1600 * β * (Real.exp 5 * Real.exp 1) := by ring
      _ = 1600 * β * Real.exp 6 := by rw [h6]
  have hbound : 1600 * β * Real.exp 6 ≤ 1600 * su2MultiPlaqBeta0 * Real.exp 6 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβle (by norm_num)) (Real.exp_pos 6).le
  have hval : 1600 * su2MultiPlaqBeta0 * Real.exp 6 = 1 / 2 := by
    unfold su2MultiPlaqBeta0
    have he : Real.exp 6 ≠ 0 := (Real.exp_pos 6).ne'
    field_simp [he]
    ring
  linarith

/-- Elementary finite geometric sum bound: for `0 ≤ q ≤ 1/2` and any `N : ℕ`,
    `∑ k ∈ Finset.range N, q ^ k ≤ 2`. -/
lemma geom_sum_le_two {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (N : ℕ) :
    ∑ k ∈ Finset.range N, q ^ k ≤ 2 := by
  have h1 : (1 - q) * (∑ k ∈ Finset.range N, q ^ k) = 1 - q ^ N := by
    have := mul_geom_sum q N
    linarith
  have hqN : 0 ≤ q ^ N := pow_nonneg hq0 N
  have hpos : (1 / 2 : ℝ) ≤ 1 - q := by linarith
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, q ^ k :=
    Finset.sum_nonneg fun k _ => pow_nonneg hq0 k
  nlinarith

/-- Elementary subadditivity of finite sums over `Finset.biUnion` for nonnegative terms. -/
lemma sum_biUnion_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s'.biUnion t, f b ≤
        (∑ b ∈ t a, f b) + ∑ b ∈ s'.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s'.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ b ∈ t a ∩ s'.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

/-- Helper: sum of `kpWeight` over all polymers in `polymers4D Λ` containing a given root `q`. -/
lemma sum_rooted_kpWeight_le (Λ : Finset Plaquette4D) {β : ℝ}
    (hβ0 : 0 < β) (hβle : β ≤ su2MultiPlaqBeta0) (q : Plaquette4D) :
    ∑ Γ' ∈ (polymers4D Λ).filter (fun Γ' => q ∈ Γ'),
        kpWeight (nonAbelianPolymerWeight4D Λ β) (fun Γ => (Γ.card : ℝ)) Γ' ≤
      2 * (su2SpinSummedRho β * Real.exp 1) := by
  classical
  let r : ℝ := su2SpinSummedRho β * Real.exp 1
  have hr_nn : 0 ≤ r := mul_nonneg (su2SpinSummedRho_nonneg β) (Real.exp_pos 1).le
  have h400r : 400 * r ≤ 1 / 2 := by
    simpa only [r, mul_assoc] using four_hundred_mul_rho_mul_e_le_half hβ0 hβle
  -- Cover `(polymers4D Λ).filter (q ∈ ·)` by `⋃ A ∈ Icc 1 Λ.card, rootedClusters4D q A`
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
      kpWeight (nonAbelianPolymerWeight4D Λ β) (fun Γ => (Γ.card : ℝ)) Γ' ≤ r ^ Γ'.card := by
    intro Γ' hΓ'
    have hΓΛ : Γ' ⊆ Λ := ((mem_polymers4D_iff Λ Γ').mp (Finset.mem_filter.mp hΓ').1).1
    unfold kpWeight
    have h1 := abs_nonAbelianPolymerWeight4D_le hΓΛ β
    have h2 : Real.exp (Γ'.card : ℝ) = (Real.exp 1) ^ Γ'.card := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [h2, mul_pow]
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (Real.exp_pos 1).le _)
  calc
    ∑ Γ' ∈ (polymers4D Λ).filter (fun Γ' => q ∈ Γ'),
        kpWeight (nonAbelianPolymerWeight4D Λ β) (fun Γ => (Γ.card : ℝ)) Γ'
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
        · intro A hA
          simp only [Finset.mem_Icc, Finset.mem_range] at hA ⊢; omega
        · intro A₁ h₁ A₂ h₂ heq
          dsimp only at heq
          simp only [Finset.mem_coe, Finset.mem_Icc] at h₁ h₂; omega
        · intro k hk
          simp only [Finset.mem_coe, Finset.mem_range] at hk
          exact ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by simp⟩
        · intro A hA
          have hA1 : 1 ≤ A := (Finset.mem_Icc.mp hA).1
          obtain ⟨m, rfl⟩ : ∃ m, A = m + 1 := ⟨A - 1, (Nat.sub_add_cancel hA1).symm⟩
          simp only [Nat.add_sub_cancel, pow_succ', mul_pow]
          ring
    _ = r * ∑ k ∈ Finset.range Λ.card, (400 * r) ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ r * 2 := mul_le_mul_of_nonneg_left (geom_sum_le_two (by positivity) h400r Λ.card) hr_nn
    _ = 2 * r := by ring

/-- **Zero-Hypothesis 4D `SU(2)` Multi-Plaquette Strong-Coupling Cluster Theorem:**
    For EVERY finite 4D hypercubic plaquette region `Λ : Finset Plaquette4D` and EVERY coupling
    `0 < β ≤ su2MultiPlaqBeta0` (`= 1 / (3200 * exp 6)`), with ZERO external hypotheses:
      1. The exact non-Abelian polymer system `(polymers4D Λ, polymerIncompat, nonAbelianPolymerWeight4D Λ β)`
         satisfies the Kotecký–Preiss condition with `a(Γ) = |Γ|`,
      2. The actual finite-volume 4D `SU(2)` Haar Wilson partition function is strictly positive
         (`0 < wilsonZ4D Λ β / c₀(β)^{|Λ|}` and `0 < wilsonZ4D Λ β`), and
      3. The finite-volume free energy satisfies the volume-uniform bound:
           `|Real.log (wilsonZ4D Λ β / (wilsonCharCoeff β 0) ^ Λ.card)| ≤`
           `  (Λ.card : ℝ) * (2 * su2SpinSummedRho β * Real.exp 1)`
         and explicitly
           `|Real.log (wilsonZ4D Λ β / (wilsonCharCoeff β 0) ^ Λ.card)| ≤`
           `  (Λ.card : ℝ) * (8 * β * Real.exp (5 * β + 1))`. -/
theorem su2_4d_unconditional_multiplaquette_kp_cluster_theorem
    (Λ : Finset Plaquette4D) {β : ℝ} (hβ0 : 0 < β) (hβle : β ≤ su2MultiPlaqBeta0) :
    KPCondition polymerIncompat (nonAbelianPolymerWeight4D Λ β) (fun Γ => (Γ.card : ℝ)) (polymers4D Λ) ∧
    0 < wilsonZ4D Λ β / (wilsonCharCoeff β 0) ^ Λ.card ∧
    0 < wilsonZ4D Λ β ∧
    |Real.log (wilsonZ4D Λ β / (wilsonCharCoeff β 0) ^ Λ.card)| ≤
      (Λ.card : ℝ) * (2 * su2SpinSummedRho β * Real.exp 1) ∧
    |Real.log (wilsonZ4D Λ β / (wilsonCharCoeff β 0) ^ Λ.card)| ≤
      (Λ.card : ℝ) * (8 * β * Real.exp (5 * β + 1)) := by
  classical
  let w := nonAbelianPolymerWeight4D Λ β
  let a : Finset Plaquette4D → ℝ := fun Γ => (Γ.card : ℝ)
  let r : ℝ := su2SpinSummedRho β * Real.exp 1
  have hr_nn : 0 ≤ r := mul_nonneg (su2SpinSummedRho_nonneg β) (Real.exp_pos 1).le
  have h400r : 400 * r ≤ 1 / 2 := by
    simpa only [r, mul_assoc] using four_hundred_mul_rho_mul_e_le_half hβ0 hβle
  -- 1. Prove `KPCondition polymerIncompat w a (polymers4D Λ)`
  have hkp : KPCondition polymerIncompat w a (polymers4D Λ) := by
    intro Γ hΓ
    -- Every `Γ' ∈ incompatNbhd polymerIncompat (polymers4D Λ) Γ` contains some `q ∈ insert p (plaquetteNeighbors p)` for some `p ∈ Γ`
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
      ∑ Γ' ∈ incompatNbhd polymerIncompat (polymers4D Λ) Γ, kpWeight w a Γ'
        ≤ ∑ Γ' ∈ cover, kpWeight w a Γ' :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => kpWeight_nonneg w a _)
      _ ≤ ∑ p ∈ Γ, ∑ Γ' ∈ (insert p (plaquetteNeighbors p)).biUnion
            (fun q => (polymers4D Λ).filter (fun Γ' => q ∈ Γ')), kpWeight w a Γ' :=
          sum_biUnion_le _ _ (fun _ => kpWeight_nonneg w a _)
      _ ≤ ∑ p ∈ Γ, ∑ q ∈ insert p (plaquetteNeighbors p),
            ∑ Γ' ∈ (polymers4D Λ).filter (fun Γ' => q ∈ Γ'), kpWeight w a Γ' :=
          Finset.sum_le_sum fun p _ =>
            sum_biUnion_le _ _ (fun _ => kpWeight_nonneg w a _)
      _ ≤ ∑ p ∈ Γ, ∑ _q ∈ insert p (plaquetteNeighbors p), (2 * r) :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
            sum_rooted_kpWeight_le Λ hβ0 hβle q
      _ = ∑ p ∈ Γ, ((insert p (plaquetteNeighbors p)).card : ℝ) * (2 * r) := by
          refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ _p ∈ Γ, (21 : ℝ) * (2 * r) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          have hp_not : p ∉ plaquetteNeighbors p := plaqAdj_irrefl p
          rw [Finset.card_insert_of_notMem hp_not, plaquette_neighbor_count_eq_twenty]
          norm_num
      _ = (Γ.card : ℝ) * (42 * r) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (Γ.card : ℝ) * 1 := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ = a Γ := by simp [a]
  -- 2. Strict positivity from `kp_partition_pos` + `wilsonZ4D_div_c0_pow_eq_polymerZ`
  have hZdiv_pos : 0 < wilsonZ4D Λ β / (wilsonCharCoeff β 0) ^ Λ.card := by
    rw [wilsonZ4D_div_c0_pow_eq_polymerZ]
    exact kp_partition_pos polymerIncompat_refl polymerIncompat_symm hkp
  have hc0_pos : 0 < (wilsonCharCoeff β 0) ^ Λ.card :=
    pow_pos (wilsonCharCoeff_zero_pos β) Λ.card
  have hZ_pos : 0 < wilsonZ4D Λ β := (div_pos_iff_of_pos_right hc0_pos).mp hZdiv_pos
  -- 3. Volume-uniform free-energy bound from `kp_abs_log_partition_bound`
  have hlog1 :
      |Real.log (wilsonZ4D Λ β / (wilsonCharCoeff β 0) ^ Λ.card)| ≤
        (Λ.card : ℝ) * (2 * su2SpinSummedRho β * Real.exp 1) := by
    rw [wilsonZ4D_div_c0_pow_eq_polymerZ]
    have hkp_log := kp_abs_log_partition_bound polymerIncompat_refl polymerIncompat_symm (polymers4D Λ) hkp
    have hcov_all : polymers4D Λ ⊆ Λ.biUnion (fun p => (polymers4D Λ).filter (fun Γ => p ∈ Γ)) := by
      intro Γ hΓ
      obtain ⟨p, hpΓ⟩ := ((mem_polymers4D_iff Λ Γ).mp hΓ).2.2
      have hpΛ : p ∈ Λ := ((mem_polymers4D_iff Λ Γ).mp hΓ).1 hpΓ
      exact Finset.mem_biUnion.mpr ⟨p, hpΛ, Finset.mem_filter.mpr ⟨hΓ, hpΓ⟩⟩
    calc
      |Real.log (polymerZ polymerIncompat w (polymers4D Λ))|
        ≤ ∑ Γ ∈ polymers4D Λ, kpWeight w a Γ := hkp_log
      _ ≤ ∑ Γ ∈ Λ.biUnion (fun p => (polymers4D Λ).filter (fun Γ => p ∈ Γ)), kpWeight w a Γ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov_all (fun _ _ _ => kpWeight_nonneg w a _)
      _ ≤ ∑ p ∈ Λ, ∑ Γ ∈ (polymers4D Λ).filter (fun Γ => p ∈ Γ), kpWeight w a Γ :=
          sum_biUnion_le _ _ (fun _ => kpWeight_nonneg w a _)
      _ ≤ ∑ _p ∈ Λ, (2 * r) := Finset.sum_le_sum fun p _ => sum_rooted_kpWeight_le Λ hβ0 hβle p
      _ = (Λ.card : ℝ) * (2 * su2SpinSummedRho β * Real.exp 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [r]; ring
  have hlog2 :
      |Real.log (wilsonZ4D Λ β / (wilsonCharCoeff β 0) ^ Λ.card)| ≤
        (Λ.card : ℝ) * (8 * β * Real.exp (5 * β + 1)) := by
    have hrho := su2SpinSummedRho_le_linear hβ0.le
    have hexp_eq : 2 * (4 * β * Real.exp (5 * β)) * Real.exp 1 = 8 * β * Real.exp (5 * β + 1) := by
      rw [Real.exp_add]; ring
    have hstep : 2 * su2SpinSummedRho β * Real.exp 1 ≤ 8 * β * Real.exp (5 * β + 1) := by
      rw [← hexp_eq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrho (by norm_num)) (Real.exp_pos 1).le
    exact le_trans hlog1 (mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _))
  exact ⟨hkp, hZdiv_pos, hZ_pos, hlog1, hlog2⟩

end FourDimensionalClusterTheorem

end MathIR.YM.SU2MultiPlaquetteHaarPolymer

-- Axiom audit for all headline theorems (standard Lean axioms only):
#print axioms MathIR.YM.SU2MultiPlaquetteHaarPolymer.su2SpinSummedRho_eq_identity
#print axioms MathIR.YM.SU2MultiPlaquetteHaarPolymer.su2SpinSummedRho_le_exp_sub_one
#print axioms MathIR.YM.SU2MultiPlaquetteHaarPolymer.abs_su2CharOnSU2_le
#print axioms MathIR.YM.SU2MultiPlaquetteHaarPolymer.integral_su2CharOnSU2_orthogonality
#print axioms MathIR.YM.SU2MultiPlaquetteHaarPolymer.wilsonZ_div_c0_pow_hasSum
#print axioms MathIR.YM.SU2MultiPlaquetteHaarPolymer.wilsonZ_eq_c0_pow_mul_tsum
#print axioms MathIR.YM.SU2MultiPlaquetteHaarPolymer.haar_prod_su2Char_vanishes_of_dangling_link
#print axioms MathIR.YM.SU2MultiPlaquetteHaarPolymer.haar_prod_su2Char_factorize_disjoint
#print axioms MathIR.YM.SU2MultiPlaquetteHaarPolymer.haar_prod_su2Char_factorize_finset
#print axioms MathIR.YM.SU2MultiPlaquetteHaarPolymer.abs_haar_prod_su2Char_le
#print axioms MathIR.YM.SU2MultiPlaquetteHaarPolymer.abs_nonAbelianPolymerTerm_le
#print axioms MathIR.YM.SU2MultiPlaquetteHaarPolymer.su2SpinSummedRho_le_linear
#print axioms MathIR.YM.SU2MultiPlaquetteHaarPolymer.abs_nonAbelianPolymerWeight_le
#print axioms MathIR.YM.SU2MultiPlaquetteHaarPolymer.nonAbelianPolymerWeight_eq_zero_of_dangling_link
#print axioms MathIR.YM.SU2MultiPlaquetteHaarPolymer.nonAbelianPolymerWeight_factorize_finset
#print axioms MathIR.YM.SU2MultiPlaquetteHaarPolymer.wilsonZ_div_c0_pow_eq_sum_powerset
#print axioms MathIR.YM.SU2MultiPlaquetteHaarPolymer.wilsonZ4D_div_c0_pow_eq_polymerZ
#print axioms MathIR.YM.SU2MultiPlaquetteHaarPolymer.su2_4d_unconditional_multiplaquette_kp_cluster_theorem
