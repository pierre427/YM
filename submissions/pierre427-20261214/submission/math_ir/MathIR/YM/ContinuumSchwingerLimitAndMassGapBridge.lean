/-
  MathIR/YM/ContinuumSchwingerLimitAndMassGapBridge.lean
  ------------------------------------------------------
  Toolchain: Lean 4.32.0 + targeted Mathlib submodules (zero `sorry`, zero custom axioms).

  Constructive Yang–Mills Directive (Categories C & D — Priorities E & F, Sections 9 & 10):
    1. **Constructive Tychonoff / Diagonal Subsequential Extraction of a Continuum Limit
       Schwinger Function (`exists_continuum_schwinger_subseq`, `continuumSchwinger`):**
       From a sequence of lattice spacings `a k > 0` (`a k → 0`) and real lattice two-point
       Schwinger correlators `S_lat k n` satisfying a uniform bound `|S_lat k n| ≤ M`,
       lattice reflection positivity, and a uniform physical-time Lipschitz modulus
       `|S_lat k n₁ - S_lat k n₂| ≤ L * a k * |n₁ - n₂|`, extracts via Tychonoff compactness
       on `ℚ → Set.Icc (-M) M` (`isCompact_univ_pi` + `IsCompact.tendsto_subseq`) a strictly
       increasing subsequence `φ : ℕ → ℕ` and extends the rational limit uniquely to an
       `L`-Lipschitz continuum Schwinger function `S_cont : ℝ → ℝ` on `[0, ∞)` such that
       `S_phys a S_lat (φ k) t → S_cont t` for EVERY real time `t ≥ 0`.
    2. **Persistence of Reflection Positivity & Construction of the Continuum OS Hilbert Space
       (`continuumSchwinger_refl_pos`, `continuumOSForm`, `ContinuumOSHilbert`):**
       Proves that lattice reflection positivity persists to ALL finite collections of
       nonnegative real times `τ : Fin N → ℝ` (`0 ≤ ∑ i, ∑ j, f i * f j * S_cont (τ i + τ j)`),
       and constructs the genuine continuum OS bilinear form
       `continuumOSForm S_cont hRP : OSForm ({t : ℝ // 0 ≤ t} →₀ ℝ)` and complete real
       Hilbert space `ContinuumOSHilbert S_cont hRP := OSHilbert (continuumOSForm S_cont hRP)`
       by directly reusing `MathIR.YM.OSHilbertCompletionBridge`.
    3. **Continuum Mass-Gap Survival (`continuum_mass_gap_survival`):**
       Proves that if `|S_lat k n - c k| ≤ C * exp (-m_lat k * n)` with `c k → c_∞` and
       physical mass scaling `M_phys * a k ≤ m_lat k` (`0 < M_phys`), then for EVERY real
       `t ≥ 0`, `|S_cont t - c_∞| ≤ C * exp (-M_phys * t)`.
    4. **Quantitative Spectral Non-Escape & Nontrivial Continuum Excited Sector
       (`continuum_nontrivial_excited_sector`, `continuum_not_one_dimensional`):**
       Proves that if at some fixed physical separation `t₀ > 0`, the connected lattice
       correlator stays uniformly bounded below (`δ₀ ≤ S_phys a S_lat (φ k) t₀ - c (φ k)`
       with `0 < δ₀`), then:
         (a) `δ₀ ≤ S_cont t₀ - c_∞`,
         (b) an explicit dipole state `ψ_exc = ψ(t₀/2) - ψ(t₁)` in `ContinuumOSHilbert`
             has strictly positive norm `0 < ‖ψ_exc‖` (with quantitative lower bound
             `δ₀ / 2 ≤ ‖ψ_exc‖ ^ 2`), and
         (c) whenever `0 < c_∞`, `ψ(t₀/2)` and `ψ(t₁)` have strictly positive Gram
             determinant `⟪ψ(t₀/2), ψ(t₁)⟫ ^ 2 < ‖ψ(t₀/2)‖ ^ 2 * ‖ψ(t₁)‖ ^ 2`, ruling
             out collapse of `ContinuumOSHilbert` to any 1-dimensional vacuum ray `ℝ • Ω`.

  Classification under `YM_CONSTRUCTIVE_DIRECTIVE.md` (Section 16):
    (Alignment note 2026-12-03: every conclusion below is conditional on the listed uniform
    lattice hypotheses, which are not derived from any Wilson measure; under the directive this
    is a conditional reduction, not Category C/D progress on the physical theory. Bounded
    `|S_lat k n| ≤ M` at `n = 0` holds for bounded lattice observables but fails for
    physically normalised field correlators, which diverge at coincident points; see
    `proofs/audits/FALSE_PREMISE_AUDIT_2026_12_03.md`, follow-up 4.)
    Originally labelled Categories **C & D** (Priorities E & F): constructs the continuum limit Schwinger
    function via Tychonoff compactness, proves reflection-positivity persistence on all real
    times `t ≥ 0`, constructs the genuine complete continuum OS Hilbert space `ℋ_cont`,
    and proves continuum mass-gap survival and quantitative non-escape / non-triviality of
    the excited sector under explicit uniform equicontinuity and lattice-scaling hypotheses.

  `what_it_does_not_establish`:
    - Does NOT derive the uniform bound `|S_lat k n| ≤ M`, the uniform physical-time
      Lipschitz modulus `|S_lat k n₁ - S_lat k n₂| ≤ L * a k * |n₁ - n₂|`, the lattice
      mass-gap scaling `M_phys * a k ≤ m_lat k`, or the lower bound `δ₀ ≤ S_phys - c` from
      the 4D `SU(2)` Wilson renormalization-group flow as `β(a) → ∞`.
    - Does NOT construct higher `n`-point Schwinger functions (`n ≥ 3`), Euclidean
      `SO(4)` rotational invariance, or the unbounded continuum Hamiltonian generator `H`
      via Stone / Hille–Yosida theory.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finsupp.Basic
import Mathlib.Topology.Sequences
import MathIR.YM.OSHilbertCompletionBridge

open scoped BigOperators RealInnerProductSpace
open Filter Topology
open MathIR.YM.OSHilbertCompletion

namespace MathIR.YM.ContinuumSchwingerLimitAndMassGap

-- ============================================================================
-- 1. Rescaled Physical-Time Lattice Correlator & Equicontinuity Modulus
-- ============================================================================

section RescaledLatticeCorrelator

/-- Rescaled physical-time lattice two-point Schwinger correlator
    `S_phys a S_lat k t := S_lat k ⌊t / a k⌋`. -/
noncomputable def S_phys (a : ℕ → ℝ) (S_lat : ℕ → ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  S_lat k (Nat.floor (t / a k))

/-- Uniform bound on `S_phys` inherited from `S_lat`. -/
lemma S_phys_abs_le {a : ℕ → ℝ} {S_lat : ℕ → ℕ → ℝ} {M : ℝ}
    (hBound : ∀ k n, |S_lat k n| ≤ M) (k : ℕ) (t : ℝ) :
    |S_phys a S_lat k t| ≤ M :=
  hBound k (Nat.floor (t / a k))

/-- Floor difference bound for nonnegative reals:
    `|(⌊x⌋ : ℝ) - (⌊y⌋ : ℝ)| ≤ |x - y| + 1`. -/
private lemma abs_natFloor_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |(Nat.floor x : ℝ) - (Nat.floor y : ℝ)| ≤ |x - y| + 1 := by
  have hx_le : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx
  have hx_lt : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
  have hy_le : (Nat.floor y : ℝ) ≤ y := Nat.floor_le hy
  have hy_lt : y < (Nat.floor y : ℝ) + 1 := Nat.lt_floor_add_one y
  rw [abs_le]
  constructor
  · have h1 : -|x - y| ≤ x - y := neg_abs_le (x - y)
    linarith
  · have h2 : x - y ≤ |x - y| := le_abs_self (x - y)
    linarith

/-- Floor additivity error is at most `1`:
    for `x ≥ 0` and `y ≥ 0`, `|(⌊x⌋ + ⌊y⌋ : ℝ) - (⌊x + y⌋ : ℝ)| ≤ 1`. -/
private lemma abs_natFloor_add_sub_floor_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |((Nat.floor x + Nat.floor y : ℕ) : ℝ) - (Nat.floor (x + y) : ℝ)| ≤ 1 := by
  have hx_le : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx
  have hx_lt : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
  have hy_le : (Nat.floor y : ℝ) ≤ y := Nat.floor_le hy
  have hy_lt : y < (Nat.floor y : ℝ) + 1 := Nat.lt_floor_add_one y
  have hxy_le : (Nat.floor (x + y) : ℝ) ≤ x + y := Nat.floor_le (add_nonneg hx hy)
  have hxy_lt : x + y < (Nat.floor (x + y) : ℝ) + 1 := Nat.lt_floor_add_one (x + y)
  have hcast : ((Nat.floor x + Nat.floor y : ℕ) : ℝ) = (Nat.floor x : ℝ) + (Nat.floor y : ℝ) := by
    push_cast; rfl
  rw [hcast, abs_le]
  constructor
  · -- Need `-1 ≤ ⌊x⌋ + ⌊y⌋ - ⌊x + y⌋`, i.e., `⌊x + y⌋ ≤ ⌊x⌋ + ⌊y⌋ + 1`.
    -- Since both are natural numbers and `⌊x + y⌋ ≤ x + y < ⌊x⌋ + ⌊y⌋ + 2`,
    -- `Nat.floor (x + y) < Nat.floor x + Nat.floor y + 2`, hence `≤ + 1`.
    have hlt_nat : Nat.floor (x + y) < Nat.floor x + Nat.floor y + 2 := by
      exact_mod_cast (show (Nat.floor (x + y) : ℝ) < (Nat.floor x : ℝ) + (Nat.floor y : ℝ) + 2 by
        linarith)
    have hle_nat : Nat.floor (x + y) ≤ Nat.floor x + Nat.floor y + 1 := by omega
    have hle_real : (Nat.floor (x + y) : ℝ) ≤ (Nat.floor x : ℝ) + (Nat.floor y : ℝ) + 1 := by
      exact_mod_cast hle_nat
    linarith
  · -- Need `⌊x⌋ + ⌊y⌋ ≤ ⌊x + y⌋ + 1`; in fact `⌊x⌋ + ⌊y⌋ ≤ ⌊x + y⌋`.
    linarith

/-- **Physical-Time Equicontinuity Modulus of `S_phys`:**
    From the lattice Lipschitz bound `|S_lat k n₁ - S_lat k n₂| ≤ L * a k * |n₁ - n₂|`,
    for all `t₁, t₂ ≥ 0`:
    `|S_phys a S_lat k t₁ - S_phys a S_lat k t₂| ≤ L * |t₁ - t₂| + L * a k`. -/
theorem S_phys_modulus {a : ℕ → ℝ} {S_lat : ℕ → ℕ → ℝ} {L : ℝ}
    (ha_pos : ∀ k, 0 < a k) (hL : 0 ≤ L)
    (hLip : ∀ k n₁ n₂, |S_lat k n₁ - S_lat k n₂| ≤ L * a k * |(n₁ : ℝ) - (n₂ : ℝ)|)
    (k : ℕ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    |S_phys a S_lat k t₁ - S_phys a S_lat k t₂| ≤ L * |t₁ - t₂| + L * a k := by
  unfold S_phys
  have ha : 0 < a k := ha_pos k
  have h1 := hLip k (Nat.floor (t₁ / a k)) (Nat.floor (t₂ / a k))
  have h2 := abs_natFloor_sub_le (div_nonneg ht₁ (le_of_lt ha)) (div_nonneg ht₂ (le_of_lt ha))
  have hdiv : |t₁ / a k - t₂ / a k| = |t₁ - t₂| / a k := by
    rw [← sub_div, abs_div, abs_of_pos ha]
  rw [hdiv] at h2
  have hLa : 0 ≤ L * a k := mul_nonneg hL (le_of_lt ha)
  have h3 := mul_le_mul_of_nonneg_left h2 hLa
  have hsimp : L * a k * (|t₁ - t₂| / a k + 1) = L * |t₁ - t₂| + L * a k := by
    have ha_ne : a k ≠ 0 := ne_of_gt ha
    field_simp [ha_ne]
  linarith

end RescaledLatticeCorrelator

-- ============================================================================
-- 2. Tychonoff Diagonal Subsequential Extraction & Unique Continuous Extension
-- ============================================================================

section TychonoffExtraction

/-- Canonical nonnegative rational approximation sequence `q_n(t) = ⌊max t 0 * (n + 1)⌋ / (n + 1)`. -/
noncomputable def approxRat (t : ℝ) (n : ℕ) : ℚ :=
  ((Nat.floor (max t 0 * ((n + 1 : ℕ) : ℝ)) : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ)

lemma approxRat_nonneg (t : ℝ) (n : ℕ) : (0 : ℚ) ≤ approxRat t n := by
  unfold approxRat
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma approxRat_dist_le (t : ℝ) (n : ℕ) :
    |(approxRat t n : ℝ) - max t 0| ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
  unfold approxRat
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hmax : 0 ≤ max t 0 := le_max_right t 0
  have hprod : 0 ≤ max t 0 * ((n + 1 : ℕ) : ℝ) := mul_nonneg hmax (le_of_lt hn_pos)
  have hfl_le : (Nat.floor (max t 0 * ((n + 1 : ℕ) : ℝ)) : ℝ) ≤ max t 0 * ((n + 1 : ℕ) : ℝ) :=
    Nat.floor_le hprod
  have hfl_lt : max t 0 * ((n + 1 : ℕ) : ℝ) < (Nat.floor (max t 0 * ((n + 1 : ℕ) : ℝ)) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  have hle1 : (Nat.floor (max t 0 * ((n + 1 : ℕ) : ℝ)) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ max t 0 :=
    (div_le_iff₀ hn_pos).mpr hfl_le
  have hle2 : max t 0 - (Nat.floor (max t 0 * ((n + 1 : ℕ) : ℝ)) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
      1 / ((n + 1 : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn_pos]
    linarith
  rw [abs_le]
  constructor
  · linarith
  · have hpos : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    linarith

lemma tendsto_approxRat (t : ℝ) :
    Tendsto (fun n : ℕ => (approxRat t n : ℝ)) atTop (nhds (max t 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have h1 : 1 / ((n + 1 : ℕ) : ℝ) < ε := by
    rw [div_lt_iff₀ hn_pos]
    have hgt : 1 / ε < ((n + 1 : ℕ) : ℝ) := by
      have : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith
    have := (div_lt_iff₀ hε).mp hgt
    linarith
  exact lt_of_le_of_lt (approxRat_dist_le t n) h1

/-- **Unique Continuous Extension of an `L`-Lipschitz Rational Limit `S_rat` to `[0, ∞)`:**
    Defined constructively as `lim_{n → ∞} S_rat (approxRat t n)`. -/
noncomputable def continuumSchwinger (S_rat : ℚ → ℝ) (t : ℝ) : ℝ :=
  limUnder atTop (fun n : ℕ => S_rat (approxRat t n))

/-- The approximation sequence `n ↦ S_rat (approxRat t n)` is Cauchy whenever `S_rat`
    is `L`-Lipschitz on `ℚ≥0`. -/
lemma cauchySeq_S_rat_approxRat {S_rat : ℚ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ q₁ q₂ : ℚ, 0 ≤ q₁ → 0 ≤ q₂ → |S_rat q₁ - S_rat q₂| ≤ L * |(q₁ : ℝ) - (q₂ : ℝ)|)
    (t : ℝ) :
    CauchySeq (fun n : ℕ => S_rat (approxRat t n)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * L + 1) / ε)
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [Real.dist_eq]
  have h1 := hLip (approxRat t m) (approxRat t n) (approxRat_nonneg t m) (approxRat_nonneg t n)
  have htri : |(approxRat t m : ℝ) - (approxRat t n : ℝ)| ≤
      |(approxRat t m : ℝ) - max t 0| + |(approxRat t n : ℝ) - max t 0| := by
    have heq : (approxRat t m : ℝ) - (approxRat t n : ℝ) =
        ((approxRat t m : ℝ) - max t 0) - ((approxRat t n : ℝ) - max t 0) := by ring
    rw [heq]
    exact abs_sub _ _
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hm_le : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
    apply one_div_le_one_div_of_le hN1_pos
    exact_mod_cast Nat.add_le_add_right hm 1
  have hn_le : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
    apply one_div_le_one_div_of_le hN1_pos
    exact_mod_cast Nat.add_le_add_right hn 1
  have hdist : |(approxRat t m : ℝ) - (approxRat t n : ℝ)| ≤ 2 / ((N + 1 : ℕ) : ℝ) := by
    have hdm := approxRat_dist_le t m
    have hdn := approxRat_dist_le t n
    have htwo : 1 / ((N + 1 : ℕ) : ℝ) + 1 / ((N + 1 : ℕ) : ℝ) = 2 / ((N + 1 : ℕ) : ℝ) := by ring
    linarith
  have hbound : |S_rat (approxRat t m) - S_rat (approxRat t n)| ≤
      L * (2 / ((N + 1 : ℕ) : ℝ)) :=
    le_trans h1 (mul_le_mul_of_nonneg_left hdist hL)
  have hlt : L * (2 / ((N + 1 : ℕ) : ℝ)) < ε := by
    have hN1_gt : (2 * L + 1) / ε < ((N + 1 : ℕ) : ℝ) := by
      have : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith
    have hmul : 2 * L + 1 < ((N + 1 : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).mp hN1_gt
    have hle_num : 2 * L < ε * ((N + 1 : ℕ) : ℝ) := by linarith
    have hdiv : (2 * L) / ((N + 1 : ℕ) : ℝ) < ε := (div_lt_iff₀ hN1_pos).mpr hle_num
    have heq : L * (2 / ((N + 1 : ℕ) : ℝ)) = (2 * L) / ((N + 1 : ℕ) : ℝ) := by ring
    linarith
  exact lt_of_le_of_lt hbound hlt

/-- `S_rat (approxRat t n) → continuumSchwinger S_rat t` as `n → ∞`. -/
lemma tendsto_S_rat_approxRat {S_rat : ℚ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ q₁ q₂ : ℚ, 0 ≤ q₁ → 0 ≤ q₂ → |S_rat q₁ - S_rat q₂| ≤ L * |(q₁ : ℝ) - (q₂ : ℝ)|)
    (t : ℝ) :
    Tendsto (fun n : ℕ => S_rat (approxRat t n)) atTop (nhds (continuumSchwinger S_rat t)) := by
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_S_rat_approxRat hL hLip t)
  exact tendsto_nhds_limUnder ⟨y, hy⟩

/-- `continuumSchwinger S_rat` agrees with `S_rat` on all nonnegative rationals `q ≥ 0`. -/
theorem continuumSchwinger_eq_on_rat {S_rat : ℚ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ q₁ q₂ : ℚ, 0 ≤ q₁ → 0 ≤ q₂ → |S_rat q₁ - S_rat q₂| ≤ L * |(q₁ : ℝ) - (q₂ : ℝ)|)
    {q : ℚ} (hq : 0 ≤ q) :
    continuumSchwinger S_rat (q : ℝ) = S_rat q := by
  have h1 := tendsto_S_rat_approxRat hL hLip (q : ℝ)
  have h2 : Tendsto (fun n : ℕ => S_rat (approxRat (q : ℝ) n)) atTop (nhds (S_rat q)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hq_real : (0 : ℝ) ≤ (q : ℝ) := Rat.cast_nonneg.mpr hq
    have hmax : max (q : ℝ) 0 = (q : ℝ) := max_eq_left hq_real
    obtain ⟨N, hN⟩ := exists_nat_gt ((L + 1) / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hlip := hLip (approxRat (q : ℝ) n) q (approxRat_nonneg _ n) hq
    have hdist := approxRat_dist_le (q : ℝ) n
    rw [hmax] at hdist
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hbound : |S_rat (approxRat (q : ℝ) n) - S_rat q| ≤ L * (1 / ((n + 1 : ℕ) : ℝ)) :=
      le_trans hlip (mul_le_mul_of_nonneg_left hdist hL)
    have hlt : L * (1 / ((n + 1 : ℕ) : ℝ)) < ε := by
      have hgt : (L + 1) / ε < ((n + 1 : ℕ) : ℝ) := by
        have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        linarith
      have hmul : L + 1 < ((n + 1 : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).mp hgt
      have hdiv : L / ((n + 1 : ℕ) : ℝ) < ε := (div_lt_iff₀ hn_pos).mpr (by linarith)
      have heq : L * (1 / ((n + 1 : ℕ) : ℝ)) = L / ((n + 1 : ℕ) : ℝ) := by ring
      linarith
    exact lt_of_le_of_lt hbound hlt
  exact tendsto_nhds_unique h1 h2

/-- `continuumSchwinger S_rat` is `L`-Lipschitz on `[0, ∞)`. -/
theorem continuumSchwinger_lipschitz {S_rat : ℚ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ q₁ q₂ : ℚ, 0 ≤ q₁ → 0 ≤ q₂ → |S_rat q₁ - S_rat q₂| ≤ L * |(q₁ : ℝ) - (q₂ : ℝ)|)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    |continuumSchwinger S_rat t₁ - continuumSchwinger S_rat t₂| ≤ L * |t₁ - t₂| := by
  have h1 := tendsto_S_rat_approxRat hL hLip t₁
  have h2 := tendsto_S_rat_approxRat hL hLip t₂
  have hlhs : Tendsto (fun n => |S_rat (approxRat t₁ n) - S_rat (approxRat t₂ n)|)
      atTop (nhds |continuumSchwinger S_rat t₁ - continuumSchwinger S_rat t₂|) :=
    (h1.sub h2).abs
  have hr1 : Tendsto (fun n => (approxRat t₁ n : ℝ)) atTop (nhds t₁) := by
    simpa [max_eq_left ht₁] using tendsto_approxRat t₁
  have hr2 : Tendsto (fun n => (approxRat t₂ n : ℝ)) atTop (nhds t₂) := by
    simpa [max_eq_left ht₂] using tendsto_approxRat t₂
  have hrhs : Tendsto (fun n => L * |(approxRat t₁ n : ℝ) - (approxRat t₂ n : ℝ)|)
      atTop (nhds (L * |t₁ - t₂|)) :=
    tendsto_const_nhds.mul (hr1.sub hr2).abs
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n =>
    hLip (approxRat t₁ n) (approxRat t₂ n) (approxRat_nonneg t₁ n) (approxRat_nonneg t₂ n))

/-- Uniform bound on `continuumSchwinger S_rat` inherited from `S_rat`. -/
theorem continuumSchwinger_bound {S_rat : ℚ → ℝ} {L M : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ q₁ q₂ : ℚ, 0 ≤ q₁ → 0 ≤ q₂ → |S_rat q₁ - S_rat q₂| ≤ L * |(q₁ : ℝ) - (q₂ : ℝ)|)
    (hBound : ∀ q : ℚ, 0 ≤ q → |S_rat q| ≤ M) (t : ℝ) :
    |continuumSchwinger S_rat t| ≤ M := by
  have h1 := (tendsto_S_rat_approxRat hL hLip t).abs
  exact le_of_tendsto h1 (Eventually.of_forall fun n => hBound (approxRat t n) (approxRat_nonneg t n))

/-- Continuity of `continuumSchwinger S_rat` on `[0, ∞)`. -/
theorem continuumSchwinger_continuousOn {S_rat : ℚ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ q₁ q₂ : ℚ, 0 ≤ q₁ → 0 ≤ q₂ → |S_rat q₁ - S_rat q₂| ≤ L * |(q₁ : ℝ) - (q₂ : ℝ)|) :
    ContinuousOn (continuumSchwinger S_rat) (Set.Ici 0) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε / (L + 1), by positivity, fun s hs hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hlip := continuumSchwinger_lipschitz hL hLip hs ht
  have h1 : L * |s - t| < L * (ε / (L + 1)) + ε / (L + 1) := by
    have hmul : L * |s - t| ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left (le_of_lt hdist) hL
    have hpos : 0 < ε / (L + 1) := by positivity
    linarith
  have h2 : L * (ε / (L + 1)) + ε / (L + 1) = ε := by
    have hne : L + 1 ≠ 0 := by linarith
    field_simp [hne]
  linarith

/-- **Constructive Tychonoff / Diagonal Subsequential Extraction (`exists_continuum_schwinger_subseq`):**
    Given lattice spacings `a k > 0` (`a k → 0`), uniformly bounded lattice two-point
    Schwinger correlators `|S_lat k n| ≤ M`, and uniform physical-time Lipschitz modulus
    `|S_lat k n₁ - S_lat k n₂| ≤ L * a k * |n₁ - n₂|`, there exist a strictly increasing
    subsequence `φ : ℕ → ℕ` and an `L`-Lipschitz continuum limit Schwinger function
    `S_cont : ℝ → ℝ` (continuous on `[0, ∞)`, bounded by `M`) such that for EVERY real
    time `t ≥ 0`:
    `Tendsto (fun k => S_phys a S_lat (φ k) t) atTop (nhds (S_cont t))`. -/
theorem exists_continuum_schwinger_subseq
    {a : ℕ → ℝ} {S_lat : ℕ → ℕ → ℝ} {M L : ℝ}
    (ha_pos : ∀ k, 0 < a k)
    (ha_zero : Tendsto a atTop (nhds 0))
    (hL : 0 ≤ L)
    (hBound : ∀ k n, |S_lat k n| ≤ M)
    (hLip : ∀ k n₁ n₂, |S_lat k n₁ - S_lat k n₂| ≤ L * a k * |(n₁ : ℝ) - (n₂ : ℝ)|) :
    ∃ (φ : ℕ → ℕ) (S_cont : ℝ → ℝ),
      StrictMono φ ∧
      (∀ t : ℝ, |S_cont t| ≤ M) ∧
      (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → 0 ≤ t₂ → |S_cont t₁ - S_cont t₂| ≤ L * |t₁ - t₂|) ∧
      ContinuousOn S_cont (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → Tendsto (fun k => S_phys a S_lat (φ k) t) atTop (nhds (S_cont t))) := by
  -- Step 1: Tychonoff compactness on the first-countable product `ℚ → Set.Icc (-M) M`.
  let K : Set (ℚ → ℝ) := Set.pi Set.univ (fun _ : ℚ => Set.Icc (-M) M)
  have hK_compact : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  let seq : ℕ → (ℚ → ℝ) := fun k q => S_phys a S_lat k (q : ℝ)
  have hseq_mem : ∀ k, seq k ∈ K := by
    intro k q _
    exact abs_le.mp (S_phys_abs_le hBound k (q : ℝ))
  obtain ⟨S_rat, hS_rat_mem, φ, hφ_mono, hφ_tend⟩ := hK_compact.tendsto_subseq hseq_mem
  have hrat_tend : ∀ q : ℚ,
      Tendsto (fun k => S_phys a S_lat (φ k) (q : ℝ)) atTop (nhds (S_rat q)) :=
    tendsto_pi_nhds.mp hφ_tend
  have ha_sub : Tendsto (fun k => a (φ k)) atTop (nhds 0) :=
    ha_zero.comp hφ_mono.tendsto_atTop
  -- Step 2: Uniform Lipschitz bound on `S_rat` over `ℚ≥0`.
  have hS_rat_lip : ∀ q₁ q₂ : ℚ, 0 ≤ q₁ → 0 ≤ q₂ →
      |S_rat q₁ - S_rat q₂| ≤ L * |(q₁ : ℝ) - (q₂ : ℝ)| := by
    intro q₁ q₂ hq₁ hq₂
    have hlhs : Tendsto (fun k => |S_phys a S_lat (φ k) (q₁ : ℝ) - S_phys a S_lat (φ k) (q₂ : ℝ)|)
        atTop (nhds |S_rat q₁ - S_rat q₂|) :=
      ((hrat_tend q₁).sub (hrat_tend q₂)).abs
    have hrhs : Tendsto (fun k => L * |(q₁ : ℝ) - (q₂ : ℝ)| + L * a (φ k))
        atTop (nhds (L * |(q₁ : ℝ) - (q₂ : ℝ)|)) := by
      have h0 : Tendsto (fun k => L * a (φ k)) atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul ha_sub
      simpa using tendsto_const_nhds.add h0
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k =>
      S_phys_modulus ha_pos hL hLip (φ k) (Rat.cast_nonneg.mpr hq₁) (Rat.cast_nonneg.mpr hq₂))
  have hS_rat_bound : ∀ q : ℚ, 0 ≤ q → |S_rat q| ≤ M := by
    intro q _
    exact abs_le.mpr (hS_rat_mem q (Set.mem_univ q))
  -- Step 3: Extend uniquely from `ℚ≥0` to `[0, ∞)` and prove pointwise convergence for all `t ≥ 0`.
  refine ⟨φ, continuumSchwinger S_rat, hφ_mono,
    continuumSchwinger_bound hL hS_rat_lip hS_rat_bound,
    fun t₁ t₂ ht₁ ht₂ => continuumSchwinger_lipschitz hL hS_rat_lip ht₁ ht₂,
    continuumSchwinger_continuousOn hL hS_rat_lip, ?_⟩
  intro t ht
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose a nonnegative rational `q` within `ε / (4 * (L + 1))` of `t`.
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((4 * (L + 1)) / ε)
  let q : ℚ := approxRat t N₀
  have hq_nonneg : 0 ≤ q := approxRat_nonneg t N₀
  have hq_real_nonneg : (0 : ℝ) ≤ (q : ℝ) := Rat.cast_nonneg.mpr hq_nonneg
  have hq_dist : |(q : ℝ) - t| < ε / (4 * (L + 1)) := by
    have h1 := approxRat_dist_le t N₀
    rw [max_eq_left ht] at h1
    have hN₀_pos : (0 : ℝ) < ((N₀ + 1 : ℕ) : ℝ) := by positivity
    have hgt : (4 * (L + 1)) / ε < ((N₀ + 1 : ℕ) : ℝ) := by
      have : (N₀ : ℝ) < ((N₀ + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith
    have hmul : 4 * (L + 1) < ((N₀ + 1 : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).mp hgt
    have hlt : 1 / ((N₀ + 1 : ℕ) : ℝ) < ε / (4 * (L + 1)) := by
      rw [div_lt_div_iff₀ hN₀_pos (by positivity : (0 : ℝ) < 4 * (L + 1))]
      linarith
    exact lt_of_le_of_lt h1 hlt
  have hLq : L * |t - (q : ℝ)| < ε / 4 := by
    rw [abs_sub_comm]
    have hmul : L * |(q : ℝ) - t| ≤ L * (ε / (4 * (L + 1))) :=
      mul_le_mul_of_nonneg_left (le_of_lt hq_dist) hL
    have hlt : L * (ε / (4 * (L + 1))) < ε / 4 := by
      have hpos : 0 < 4 * (L + 1) := by positivity
      have hle : L * ε < (L + 1) * ε := by nlinarith
      calc
        L * (ε / (4 * (L + 1))) = (L * ε) / (4 * (L + 1)) := by ring
        _ < ((L + 1) * ε) / (4 * (L + 1)) := div_lt_div_of_pos_right hle hpos
        _ = ε / 4 := by
          have hne : L + 1 ≠ 0 := by linarith
          field_simp [hne]
    exact lt_of_le_of_lt hmul hlt
  have hrat_eq : continuumSchwinger S_rat (q : ℝ) = S_rat q :=
    continuumSchwinger_eq_on_rat hL hS_rat_lip hq_nonneg
  -- Control `S_phys (φ k) q → S_rat q` and `L * a (φ k) → 0`.
  have h_ev1 : ∀ᶠ k in atTop, |S_phys a S_lat (φ k) (q : ℝ) - S_rat q| < ε / 4 := by
    have h := Metric.tendsto_atTop.mp (hrat_tend q) (ε / 4) (by linarith)
    rcases h with ⟨K₁, hK₁⟩
    exact eventually_atTop.mpr ⟨K₁, fun k hk => by simpa [Real.dist_eq] using hK₁ k hk⟩
  have h_ev2 : ∀ᶠ k in atTop, L * a (φ k) < ε / 4 := by
    have h0 : Tendsto (fun k => L * a (φ k)) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul ha_sub
    have h := Metric.tendsto_atTop.mp h0 (ε / 4) (by linarith)
    rcases h with ⟨K₂, hK₂⟩
    refine eventually_atTop.mpr ⟨K₂, fun k hk => ?_⟩
    have hdk := hK₂ k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hL (le_of_lt (ha_pos (φ k))))] at hdk
    exact hdk
  obtain ⟨K, hK⟩ := eventually_atTop.mp (h_ev1.and h_ev2)
  refine ⟨K, fun k hk => ?_⟩
  rw [Real.dist_eq]
  rcases hK k hk with ⟨hk1, hk2⟩
  have hmod := S_phys_modulus ha_pos hL hLip (φ k) ht hq_real_nonneg
  have hlip_cont := continuumSchwinger_lipschitz hL hS_rat_lip hq_real_nonneg ht
  rw [hrat_eq] at hlip_cont
  have htri : |S_phys a S_lat (φ k) t - continuumSchwinger S_rat t| ≤
      |S_phys a S_lat (φ k) t - S_phys a S_lat (φ k) (q : ℝ)| +
      |S_phys a S_lat (φ k) (q : ℝ) - S_rat q| +
      |S_rat q - continuumSchwinger S_rat t| := by
    have h1 := abs_sub_le (S_phys a S_lat (φ k) t) (S_phys a S_lat (φ k) (q : ℝ))
      (continuumSchwinger S_rat t)
    have h2 := abs_sub_le (S_phys a S_lat (φ k) (q : ℝ)) (S_rat q)
      (continuumSchwinger S_rat t)
    linarith
  have hLq' : L * |(q : ℝ) - t| < ε / 4 := by
    rwa [abs_sub_comm] at hLq
  linarith

end TychonoffExtraction

-- ============================================================================
-- 3. Persistence of Reflection Positivity & Continuum OS Hilbert Space
-- ============================================================================

section ReflectionPositivityAndOSHilbert

/-- **Persistence of Reflection Positivity to All Real Nonnegative Times (`continuumSchwinger_refl_pos`):**
    If `S_lat k` is reflection-positive at every `k`, satisfies the uniform physical-time
    Lipschitz modulus `|S_lat k n₁ - S_lat k n₂| ≤ L * a k * |n₁ - n₂|`, and
    `S_phys a S_lat (φ k) t → S_cont t` for every `t ≥ 0`, then for EVERY finite collection
    of nonnegative real times `τ : Fin N → ℝ` and real test weights `f : Fin N → ℝ`:
    `0 ≤ ∑ i, ∑ j, f i * f j * S_cont (τ i + τ j)`. -/
theorem continuumSchwinger_refl_pos
    {a : ℕ → ℝ} {S_lat : ℕ → ℕ → ℝ} {L : ℝ} {φ : ℕ → ℕ} {S_cont : ℝ → ℝ}
    (ha_pos : ∀ k, 0 < a k)
    (ha_zero : Tendsto a atTop (nhds 0))
    (hφ_mono : StrictMono φ)
    (hL : 0 ≤ L)
    (hLip : ∀ k n₁ n₂, |S_lat k n₁ - S_lat k n₂| ≤ L * a k * |(n₁ : ℝ) - (n₂ : ℝ)|)
    (hRP : ∀ k (N : ℕ) (t : Fin N → ℕ) (f : Fin N → ℝ),
      0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_lat k (t i + t j))
    (hConv : ∀ t : ℝ, 0 ≤ t → Tendsto (fun k => S_phys a S_lat (φ k) t) atTop (nhds (S_cont t)))
    {N : ℕ} {τ : Fin N → ℝ} (hτ : ∀ i : Fin N, 0 ≤ τ i) (f : Fin N → ℝ) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j) := by
  have ha_sub : Tendsto (fun k => a (φ k)) atTop (nhds 0) :=
    ha_zero.comp hφ_mono.tendsto_atTop
  -- For each pair (i, j), `S_lat (φ k) (⌊τ i / a (φ k)⌋ + ⌊τ j / a (φ k)⌋) → S_cont (τ i + τ j)`.
  have hpair_tend : ∀ i j : Fin N,
      Tendsto (fun k => S_lat (φ k) (Nat.floor (τ i / a (φ k)) + Nat.floor (τ j / a (φ k))))
        atTop (nhds (S_cont (τ i + τ j))) := by
    intro i j
    have hmain := hConv (τ i + τ j) (add_nonneg (hτ i) (hτ j))
    have hdiff_zero : Tendsto (fun k =>
        S_lat (φ k) (Nat.floor (τ i / a (φ k)) + Nat.floor (τ j / a (φ k))) -
        S_phys a S_lat (φ k) (τ i + τ j)) atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun k => L * a (φ k)) ?_ ?_
      · intro k
        rw [Real.norm_eq_abs]
        unfold S_phys
        have ha : 0 < a (φ k) := ha_pos (φ k)
        have h1 := hLip (φ k) (Nat.floor (τ i / a (φ k)) + Nat.floor (τ j / a (φ k)))
          (Nat.floor ((τ i + τ j) / a (φ k)))
        have hsum_div : (τ i + τ j) / a (φ k) = τ i / a (φ k) + τ j / a (φ k) := add_div _ _ _
        rw [hsum_div] at h1
        have h2 := abs_natFloor_add_sub_floor_add_le
          (div_nonneg (hτ i) (le_of_lt ha)) (div_nonneg (hτ j) (le_of_lt ha))
        have hLa : 0 ≤ L * a (φ k) := mul_nonneg hL (le_of_lt ha)
        calc
          |S_lat (φ k) (Nat.floor (τ i / a (φ k)) + Nat.floor (τ j / a (φ k))) -
              S_lat (φ k) (Nat.floor ((τ i + τ j) / a (φ k)))|
              = |S_lat (φ k) (Nat.floor (τ i / a (φ k)) + Nat.floor (τ j / a (φ k))) -
                  S_lat (φ k) (Nat.floor (τ i / a (φ k) + τ j / a (φ k)))| := by rw [hsum_div]
          _ ≤ L * a (φ k) * |((Nat.floor (τ i / a (φ k)) + Nat.floor (τ j / a (φ k)) : ℕ) : ℝ) -
                (Nat.floor (τ i / a (φ k) + τ j / a (φ k)) : ℝ)| := h1
          _ ≤ L * a (φ k) * 1 := mul_le_mul_of_nonneg_left h2 hLa
          _ = L * a (φ k) := mul_one _
      · simpa using tendsto_const_nhds.mul ha_sub
    have hsum := hdiff_zero.add hmain
    simpa [sub_add_cancel] using hsum
  -- Sum over finite index pairs (i, j) and pass to the limit.
  have hsum_tend : Tendsto
      (fun k => ∑ i : Fin N, ∑ j : Fin N,
        f i * f j * S_lat (φ k) (Nat.floor (τ i / a (φ k)) + Nat.floor (τ j / a (φ k))))
      atTop (nhds (∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j))) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact tendsto_const_nhds.mul (hpair_tend i j)
  exact ge_of_tendsto' hsum_tend fun k =>
    hRP (φ k) N (fun i => Nat.floor (τ i / a (φ k))) f

/-- Nonnegative real Euclidean times `ℝ≥0` represented as the subtype `{t : ℝ // 0 ≤ t}`. -/
abbrev NonnegTime := {t : ℝ // 0 ≤ t}

/-- Real bilinear pairing on finitely supported positive-time test functions
    `({t : ℝ // 0 ≤ t} →₀ ℝ)` induced by a continuum Schwinger function `S_cont : ℝ → ℝ`:
    `B f g = ∑ x ∈ f.support, ∑ y ∈ g.support, f x * g y * S_cont (x.1 + y.1)`. -/
noncomputable def continuumOSBilin (S_cont : ℝ → ℝ) :
    (NonnegTime →₀ ℝ) →ₗ[ℝ] (NonnegTime →₀ ℝ) →ₗ[ℝ] ℝ where
  toFun f :=
    { toFun := fun g => f.sum fun x a => g.sum fun y b => a * b * S_cont (x.1 + y.1)
      map_add' := fun g₁ g₂ => by
        simp only [Finsupp.sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        change (g₁ + g₂).sum (fun y b => f x * b * S_cont (x.1 + y.1)) =
          (g₁.sum fun y b => f x * b * S_cont (x.1 + y.1)) +
          (g₂.sum fun y b => f x * b * S_cont (x.1 + y.1))
        exact Finsupp.sum_add_index' (fun _ => by ring) (fun _ _ _ => by ring)
      map_smul' := fun r g => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [Finsupp.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        change (r • g).sum (fun y b => f x * b * S_cont (x.1 + y.1)) =
          r * (g.sum fun y b => f x * b * S_cont (x.1 + y.1))
        rw [Finsupp.sum_smul_index' (fun _ => by ring)]
        simp only [Finsupp.sum, Finset.mul_sum, smul_eq_mul]
        refine Finset.sum_congr rfl fun y _ => by ring }
  map_add' := fun f₁ f₂ => by
    apply LinearMap.ext
    intro g
    change (f₁ + f₂).sum (fun x a => g.sum fun y b => a * b * S_cont (x.1 + y.1)) =
      (f₁.sum fun x a => g.sum fun y b => a * b * S_cont (x.1 + y.1)) +
      (f₂.sum fun x a => g.sum fun y b => a * b * S_cont (x.1 + y.1))
    rw [Finsupp.sum_add_index']
    · intro x
      simp [Finsupp.sum]
    · intro x a₁ a₂
      simp only [Finsupp.sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
  map_smul' := fun r f => by
    apply LinearMap.ext
    intro g
    change (r • f).sum (fun x a => g.sum fun y b => a * b * S_cont (x.1 + y.1)) =
      r * (f.sum fun x a => g.sum fun y b => a * b * S_cont (x.1 + y.1))
    rw [Finsupp.sum_smul_index']
    · simp only [Finsupp.sum, Finset.mul_sum, smul_eq_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Finset.sum_congr rfl fun y _ => by ring
    · intro x
      simp [Finsupp.sum]

/-- Evaluation of `continuumOSBilin` on Dirac point-time test functions `Finsupp.single t 1`. -/
@[simp]
lemma continuumOSBilin_single (S_cont : ℝ → ℝ) (t₁ t₂ : NonnegTime) :
    continuumOSBilin S_cont (Finsupp.single t₁ 1) (Finsupp.single t₂ 1) =
      S_cont (t₁.1 + t₂.1) := by
  change (Finsupp.single t₁ (1 : ℝ)).sum
    (fun x a => (Finsupp.single t₂ (1 : ℝ)).sum fun y b => a * b * S_cont (x.1 + y.1)) =
    S_cont (t₁.1 + t₂.1)
  rw [Finsupp.sum_single_index (by simp [Finsupp.sum]),
    Finsupp.sum_single_index (by ring)]
  ring

/-- **Continuum Osterwalder–Schrader Bilinear Form (`continuumOSForm`):**
    Built directly from `S_cont` and its reflection-positivity certificate `hRP`, feeding
    into `MathIR.YM.OSHilbertCompletion.OSHilbert`. -/
noncomputable def continuumOSForm (S_cont : ℝ → ℝ)
    (hRP : ∀ (N : ℕ) (τ : Fin N → ℝ), (∀ i, 0 ≤ τ i) → ∀ f : Fin N → ℝ,
      0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j)) :
    OSForm (NonnegTime →₀ ℝ) where
  B := continuumOSBilin S_cont
  symm := fun f g => by
    change (f.sum fun x a => g.sum fun y b => a * b * S_cont (x.1 + y.1)) =
      (g.sum fun y b => f.sum fun x a => b * a * S_cont (y.1 + x.1))
    simp only [Finsupp.sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    rw [mul_comm (f x) (g y), add_comm x.1 y.1]
  nonneg := fun f => by
    change 0 ≤ f.sum fun x a => f.sum fun y b => a * b * S_cont (x.1 + y.1)
    simp only [Finsupp.sum]
    let e : Fin f.support.card ≃ f.support := f.support.equivFin.symm
    have hrewrite :
        (∑ x ∈ f.support, ∑ y ∈ f.support, f x * f y * S_cont (x.1 + y.1)) =
        ∑ i : Fin f.support.card, ∑ j : Fin f.support.card,
          f (e i).1 * f (e j).1 * S_cont ((e i).1.1 + (e j).1.1) := by
      rw [← Finset.sum_coe_sort f.support]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_coe_sort f.support]
      rw [← Equiv.sum_comp e]
    rw [hrewrite]
    exact hRP f.support.card (fun i => (e i).1.1) (fun i => (e i).1.2) (fun i => f (e i).1)

/-- **Genuine Complete Continuum Osterwalder–Schrader Hilbert Space (`ContinuumOSHilbert`):**
    Reuses `MathIR.YM.OSHilbertCompletion.OSHilbert` directly. -/
abbrev ContinuumOSHilbert (S_cont : ℝ → ℝ)
    (hRP : ∀ (N : ℕ) (τ : Fin N → ℝ), (∀ i, 0 ≤ τ i) → ∀ f : Fin N → ℝ,
      0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j)) :=
  OSHilbert (continuumOSForm S_cont hRP)

/-- Point-time continuum state `ψ(t) ∈ ContinuumOSHilbert S_cont hRP` for any `t ≥ 0`. -/
noncomputable def continuumTimeState (S_cont : ℝ → ℝ)
    (hRP : ∀ (N : ℕ) (τ : Fin N → ℝ), (∀ i, 0 ≤ τ i) → ∀ f : Fin N → ℝ,
      0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j))
    (t : ℝ) (ht : 0 ≤ t) : ContinuumOSHilbert S_cont hRP :=
  osToHilbert (continuumOSForm S_cont hRP)
    (osMk (continuumOSForm S_cont hRP) (Finsupp.single ⟨t, ht⟩ 1))

/-- Exact continuum inner product of point-time states:
    `⟪ψ(t₁), ψ(t₂)⟫ = S_cont (t₁ + t₂)`. -/
@[simp]
theorem continuumTimeState_inner (S_cont : ℝ → ℝ)
    (hRP : ∀ (N : ℕ) (τ : Fin N → ℝ), (∀ i, 0 ≤ τ i) → ∀ f : Fin N → ℝ,
      0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    ⟪continuumTimeState S_cont hRP t₁ ht₁, continuumTimeState S_cont hRP t₂ ht₂⟫ =
      S_cont (t₁ + t₂) := by
  unfold continuumTimeState
  rw [osToHilbert_inner_mk]
  exact continuumOSBilin_single S_cont ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩

/-- Exact norm-squared of a continuum point-time state: `‖ψ(t)‖ ^ 2 = S_cont (2 * t)`. -/
lemma continuumTimeState_norm_sq (S_cont : ℝ → ℝ)
    (hRP : ∀ (N : ℕ) (τ : Fin N → ℝ), (∀ i, 0 ≤ τ i) → ∀ f : Fin N → ℝ,
      0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖continuumTimeState S_cont hRP t ht‖ ^ 2 = S_cont (2 * t) := by
  rw [← real_inner_self_eq_norm_sq, continuumTimeState_inner]
  congr 1
  ring

end ReflectionPositivityAndOSHilbert

-- ============================================================================
-- 4. Continuum Mass-Gap Survival & Quantitative Spectral Non-Escape
-- ============================================================================

section MassGapSurvivalAndNonEscape

/-- **Continuum Mass-Gap Survival (`continuum_mass_gap_survival`):**
    If along the continuum trajectory `a k → 0`, the lattice connected correlator satisfies
    `|S_lat k n - c k| ≤ C * exp (-m_lat k * n)` with `c k → c_∞` and physical mass
    scaling `M_phys * a k ≤ m_lat k` (`0 < M_phys`), then for EVERY real `t ≥ 0`:
    `|S_cont t - c_∞| ≤ C * Real.exp (-M_phys * t)`. -/
theorem continuum_mass_gap_survival
    {a m_lat c : ℕ → ℝ} {S_lat : ℕ → ℕ → ℝ} {φ : ℕ → ℕ} {S_cont : ℝ → ℝ}
    {C c_inf M_phys : ℝ}
    (ha_pos : ∀ k, 0 < a k)
    (ha_zero : Tendsto a atTop (nhds 0))
    (hφ_mono : StrictMono φ)
    (hc : Tendsto c atTop (nhds c_inf))
    (hM_phys : 0 < M_phys)
    (hDecay : ∀ k n, |S_lat k n - c k| ≤ C * Real.exp (-m_lat k * (n : ℝ)))
    (hScale : ∀ k, M_phys * a k ≤ m_lat k)
    (hConv : ∀ t : ℝ, 0 ≤ t → Tendsto (fun k => S_phys a S_lat (φ k) t) atTop (nhds (S_cont t)))
    {t : ℝ} (ht : 0 ≤ t) :
    |S_cont t - c_inf| ≤ C * Real.exp (-M_phys * t) := by
  have hC : 0 ≤ C := by
    have h0 := hDecay 0 0
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  have ha_sub : Tendsto (fun k => a (φ k)) atTop (nhds 0) :=
    ha_zero.comp hφ_mono.tendsto_atTop
  have hc_sub : Tendsto (fun k => c (φ k)) atTop (nhds c_inf) :=
    hc.comp hφ_mono.tendsto_atTop
  have hlhs : Tendsto (fun k => |S_phys a S_lat (φ k) t - c (φ k)|)
      atTop (nhds |S_cont t - c_inf|) :=
    ((hConv t ht).sub hc_sub).abs
  have hrhs : Tendsto (fun k => C * Real.exp (-M_phys * t + M_phys * a (φ k)))
      atTop (nhds (C * Real.exp (-M_phys * t))) := by
    have harg : Tendsto (fun k => -M_phys * t + M_phys * a (φ k))
        atTop (nhds (-M_phys * t)) := by
      have h0 : Tendsto (fun k => M_phys * a (φ k)) atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul ha_sub
      simpa using tendsto_const_nhds.add h0
    exact tendsto_const_nhds.mul (Real.continuous_exp.tendsto _ |>.comp harg)
  refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k => ?_)
  unfold S_phys
  let n : ℕ := Nat.floor (t / a (φ k))
  have ha : 0 < a (φ k) := ha_pos (φ k)
  have hlt : t / a (φ k) < (n : ℝ) + 1 := Nat.lt_floor_add_one (t / a (φ k))
  have ht_lt : t < ((n : ℝ) + 1) * a (φ k) := (div_lt_iff₀ ha).mp hlt
  have hna : t - a (φ k) ≤ (n : ℝ) * a (φ k) := by linarith
  have hexp_arg : -m_lat (φ k) * (n : ℝ) ≤ -M_phys * t + M_phys * a (φ k) := by
    have h1 : M_phys * (t - a (φ k)) ≤ M_phys * ((n : ℝ) * a (φ k)) :=
      mul_le_mul_of_nonneg_left hna (le_of_lt hM_phys)
    have h2 : M_phys * a (φ k) * (n : ℝ) ≤ m_lat (φ k) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (hScale (φ k)) (Nat.cast_nonneg n)
    linarith
  calc
    |S_lat (φ k) n - c (φ k)| ≤ C * Real.exp (-m_lat (φ k) * (n : ℝ)) := hDecay (φ k) n
    _ ≤ C * Real.exp (-M_phys * t + M_phys * a (φ k)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hC

/-- **Quantitative Spectral Non-Escape & Nontrivial Continuum Excited Sector
    (`continuum_nontrivial_excited_sector`):**
    If at some fixed physical separation `t₀ > 0`, the lattice connected correlator stays
    uniformly bounded below (`∀ k, δ₀ ≤ S_phys a S_lat (φ k) t₀ - c (φ k)` with `0 < δ₀`),
    and the continuum correlator decays exponentially `|S_cont t - c_∞| ≤ C * exp (-M_phys * t)`
    (`0 < M_phys`), then:
      1. `δ₀ ≤ S_cont t₀ - c_∞` (strictly positive continuum connected correlation), and
      2. There exists a dipole time `t₁ ≥ 0` such that the continuum excited state
         `ψ_exc := continuumTimeState S_cont hRP (t₀ / 2) _ - continuumTimeState S_cont hRP t₁ _`
         in `ContinuumOSHilbert S_cont hRP` has strictly positive norm (`0 < ‖ψ_exc‖`,
         with explicit lower bound `δ₀ / 2 ≤ ‖ψ_exc‖ ^ 2`). -/
theorem continuum_nontrivial_excited_sector
    {a c : ℕ → ℝ} {S_lat : ℕ → ℕ → ℝ} {φ : ℕ → ℕ} {S_cont : ℝ → ℝ}
    {C c_inf M_phys t₀ δ₀ : ℝ}
    (hRP : ∀ (N : ℕ) (τ : Fin N → ℝ), (∀ i, 0 ≤ τ i) → ∀ f : Fin N → ℝ,
      0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j))
    (hφ_mono : StrictMono φ)
    (hc : Tendsto c atTop (nhds c_inf))
    (hM_phys : 0 < M_phys)
    (ht₀ : 0 < t₀)
    (hδ₀ : 0 < δ₀)
    (hConv : ∀ t : ℝ, 0 ≤ t → Tendsto (fun k => S_phys a S_lat (φ k) t) atTop (nhds (S_cont t)))
    (hDecayCont : ∀ t : ℝ, 0 ≤ t → |S_cont t - c_inf| ≤ C * Real.exp (-M_phys * t))
    (hLower : ∀ k, δ₀ ≤ S_phys a S_lat (φ k) t₀ - c (φ k)) :
    δ₀ ≤ S_cont t₀ - c_inf ∧
      ∃ (t₁ : ℝ) (ht₁ : 0 ≤ t₁),
        let ψ_exc := continuumTimeState S_cont hRP (t₀ / 2) (by linarith) -
          continuumTimeState S_cont hRP t₁ ht₁
        δ₀ / 2 ≤ ‖ψ_exc‖ ^ 2 ∧ 0 < ‖ψ_exc‖ := by
  -- Part 1: Pass `δ₀ ≤ S_phys (φ k) t₀ - c (φ k)` to the continuum limit.
  have hc_sub : Tendsto (fun k => c (φ k)) atTop (nhds c_inf) :=
    hc.comp hφ_mono.tendsto_atTop
  have hconn_tend : Tendsto (fun k => S_phys a S_lat (φ k) t₀ - c (φ k))
      atTop (nhds (S_cont t₀ - c_inf)) :=
    (hConv t₀ (le_of_lt ht₀)).sub hc_sub
  have hδ_cont : δ₀ ≤ S_cont t₀ - c_inf :=
    ge_of_tendsto' hconn_tend hLower
  refine ⟨hδ_cont, ?_⟩
  -- Part 2: Choose `t₁ ≥ 0` large enough that `3 * C * exp (-M_phys * t₁) ≤ δ₀ / 2`.
  have hC : 0 ≤ C := by
    have h0 := hDecayCont 0 le_rfl
    simp only [mul_zero, Real.exp_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  -- Explicitly choose `t₁ := max 0 (Real.log ((6 * C + 1) / δ₀) / M_phys)`.
  let t₁ : ℝ := max 0 (Real.log ((6 * C + 1) / δ₀) / M_phys)
  have ht₁ : 0 ≤ t₁ := le_max_left 0 _
  have hlog_le : Real.log ((6 * C + 1) / δ₀) ≤ M_phys * t₁ := by
    have h1 : Real.log ((6 * C + 1) / δ₀) / M_phys ≤ t₁ := le_max_right 0 _
    have h2 : Real.log ((6 * C + 1) / δ₀) ≤ t₁ * M_phys := (div_le_iff₀ hM_phys).mp h1
    linarith
  have hexp_t₁ : Real.exp (-M_phys * t₁) ≤ δ₀ / (6 * C + 1) := by
    have hpos : 0 < (6 * C + 1) / δ₀ := by positivity
    calc
      Real.exp (-M_phys * t₁) ≤ Real.exp (-Real.log ((6 * C + 1) / δ₀)) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = ((6 * C + 1) / δ₀)⁻¹ := by rw [Real.exp_neg, Real.exp_log hpos]
      _ = δ₀ / (6 * C + 1) := inv_div _ _
  have h3C : 3 * C * Real.exp (-M_phys * t₁) ≤ δ₀ / 2 := by
    have hmul : 3 * C * Real.exp (-M_phys * t₁) ≤ 3 * C * (δ₀ / (6 * C + 1)) :=
      mul_le_mul_of_nonneg_left hexp_t₁ (by linarith)
    have hfrac : 3 * C * (δ₀ / (6 * C + 1)) ≤ δ₀ / 2 := by
      have hpos : 0 < 6 * C + 1 := by linarith
      rw [show 3 * C * (δ₀ / (6 * C + 1)) = (3 * C * δ₀) / (6 * C + 1) by ring]
      rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    exact le_trans hmul hfrac
  refine ⟨t₁, ht₁, ?_⟩
  dsimp only
  set ψ₀ := continuumTimeState S_cont hRP (t₀ / 2) (by linarith)
  set ψ₁ := continuumTimeState S_cont hRP t₁ ht₁
  have hnorm_sq : ‖ψ₀ - ψ₁‖ ^ 2 =
      (S_cont t₀ - c_inf) - 2 * (S_cont (t₀ / 2 + t₁) - c_inf) + (S_cont (2 * t₁) - c_inf) := by
    rw [norm_sub_sq_real, continuumTimeState_norm_sq, continuumTimeState_norm_sq,
      continuumTimeState_inner]
    have h2 : 2 * (t₀ / 2) = t₀ := by ring
    rw [h2]
    ring
  have hd_mid : |S_cont (t₀ / 2 + t₁) - c_inf| ≤ C * Real.exp (-M_phys * t₁) := by
    have h1 := hDecayCont (t₀ / 2 + t₁) (by linarith)
    have h2 : Real.exp (-M_phys * (t₀ / 2 + t₁)) ≤ Real.exp (-M_phys * t₁) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hC)
  have hd_far : |S_cont (2 * t₁) - c_inf| ≤ C * Real.exp (-M_phys * t₁) := by
    have h1 := hDecayCont (2 * t₁) (by linarith)
    have h2 : Real.exp (-M_phys * (2 * t₁)) ≤ Real.exp (-M_phys * t₁) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hC)
  have hmid_le : S_cont (t₀ / 2 + t₁) - c_inf ≤ C * Real.exp (-M_phys * t₁) :=
    le_trans (le_abs_self _) hd_mid
  have hfar_ge : -(C * Real.exp (-M_phys * t₁)) ≤ S_cont (2 * t₁) - c_inf :=
    (abs_le.mp hd_far).1
  have hsq_ge : δ₀ / 2 ≤ ‖ψ₀ - ψ₁‖ ^ 2 := by
    rw [hnorm_sq]
    linarith
  have hpos_norm : 0 < ‖ψ₀ - ψ₁‖ := by
    by_contra hle
    push Not at hle
    have hzero : ‖ψ₀ - ψ₁‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [hzero] at hsq_ge
    linarith
  exact ⟨hsq_ge, hpos_norm⟩

/-- **Non-Collapse Beyond a 1-Dimensional Vacuum Space (`continuum_not_one_dimensional`):**
    Whenever the asymptotic vacuum value is strictly positive (`0 < c_∞`) and the continuum
    connected correlation is strictly positive at some `t₀ > 0` (`δ₀ ≤ S_cont t₀ - c_∞` with
    `0 < δ₀`) while `|S_cont t - c_∞| ≤ C * exp (-M_phys * t)` (`0 < M_phys`), the constructed
    continuum Hilbert space `ContinuumOSHilbert S_cont hRP` CANNOT collapse to any
    1-dimensional vacuum ray `Submodule.span ℝ {Ω}`: there exist `t₁ ≥ 0` and two states
    `ψ(t₀/2), ψ(t₁)` with strictly positive Gram determinant
    `⟪ψ(t₀/2), ψ(t₁)⟫ ^ 2 < ‖ψ(t₀/2)‖ ^ 2 * ‖ψ(t₁)‖ ^ 2`, hence no single vector `Ω` spans
    `ContinuumOSHilbert S_cont hRP`. -/
theorem continuum_not_one_dimensional
    {S_cont : ℝ → ℝ} {C c_inf M_phys t₀ δ₀ : ℝ}
    (hRP : ∀ (N : ℕ) (τ : Fin N → ℝ), (∀ i, 0 ≤ τ i) → ∀ f : Fin N → ℝ,
      0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j))
    (hc_pos : 0 < c_inf)
    (hM_phys : 0 < M_phys)
    (ht₀ : 0 < t₀)
    (hδ₀ : 0 < δ₀)
    (hDecayCont : ∀ t : ℝ, 0 ≤ t → |S_cont t - c_inf| ≤ C * Real.exp (-M_phys * t))
    (hδ_cont : δ₀ ≤ S_cont t₀ - c_inf) :
    ∀ Ω : ContinuumOSHilbert S_cont hRP,
      ∃ φ : ContinuumOSHilbert S_cont hRP, φ ∉ Submodule.span ℝ ({Ω} : Set _) := by
  have hC : 0 ≤ C := by
    have h0 := hDecayCont 0 le_rfl
    simp only [mul_zero, Real.exp_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  -- As `t₁ → ∞`, `S_cont (2 * t₁) → c_∞` and `S_cont (t₀ / 2 + t₁) → c_∞`, so the Gram
  -- determinant `S_cont t₀ * S_cont (2 * t₁) - (S_cont (t₀ / 2 + t₁)) ^ 2` converges to
  -- `c_∞ * (S_cont t₀ - c_∞) ≥ c_∞ * δ₀ > 0`.
  have hexp_zero : Tendsto (fun t : ℝ => C * Real.exp (-M_phys * t)) atTop (nhds 0) := by
    have hneg : Tendsto (fun t : ℝ => -M_phys * t) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    have he : Tendsto (fun t : ℝ => Real.exp (-M_phys * t)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hneg
    simpa using tendsto_const_nhds.mul he
  have htend_far : Tendsto (fun t : ℝ => S_cont (2 * t)) atTop (nhds c_inf) := by
    have hsub : Tendsto (fun t : ℝ => S_cont (2 * t) - c_inf) atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun t => C * Real.exp (-M_phys * t)) ?_ hexp_zero
      refine eventually_atTop.mpr ⟨0, fun t ht => ?_⟩
      rw [Real.norm_eq_abs]
      have h1 := hDecayCont (2 * t) (by linarith)
      have h2 : Real.exp (-M_phys * (2 * t)) ≤ Real.exp (-M_phys * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hC)
    have hadd := hsub.add (tendsto_const_nhds (x := c_inf))
    simpa [sub_add_cancel] using hadd
  have htend_mid : Tendsto (fun t : ℝ => S_cont (t₀ / 2 + t)) atTop (nhds c_inf) := by
    have hsub : Tendsto (fun t : ℝ => S_cont (t₀ / 2 + t) - c_inf) atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun t => C * Real.exp (-M_phys * t)) ?_ hexp_zero
      refine eventually_atTop.mpr ⟨0, fun t ht => ?_⟩
      rw [Real.norm_eq_abs]
      have h1 := hDecayCont (t₀ / 2 + t) (by linarith)
      have h2 : Real.exp (-M_phys * (t₀ / 2 + t)) ≤ Real.exp (-M_phys * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hC)
    have hadd := hsub.add (tendsto_const_nhds (x := c_inf))
    simpa [sub_add_cancel] using hadd
  have hgram_tend : Tendsto
      (fun t : ℝ => S_cont t₀ * S_cont (2 * t) - (S_cont (t₀ / 2 + t)) ^ 2)
      atTop (nhds (S_cont t₀ * c_inf - c_inf ^ 2)) :=
    (tendsto_const_nhds.mul htend_far).sub (htend_mid.pow 2)
  have hlim_pos : 0 < S_cont t₀ * c_inf - c_inf ^ 2 := by nlinarith
  have hev_pos : ∀ᶠ t : ℝ in atTop, 0 < S_cont t₀ * S_cont (2 * t) - (S_cont (t₀ / 2 + t)) ^ 2 :=
    hgram_tend.eventually (Ioi_mem_nhds hlim_pos)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev_pos
  let t₁ : ℝ := max 0 T
  have ht₁ : 0 ≤ t₁ := le_max_left 0 T
  have hgram_pos : 0 < S_cont t₀ * S_cont (2 * t₁) - (S_cont (t₀ / 2 + t₁)) ^ 2 :=
    hT t₁ (le_max_right 0 T)
  intro Ω
  let u := continuumTimeState S_cont hRP (t₀ / 2) (by linarith)
  let v := continuumTimeState S_cont hRP t₁ ht₁
  by_contra hall
  push Not at hall
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp (hall u)
  obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.mp (hall v)
  have hu_norm : ‖u‖ ^ 2 = S_cont t₀ := by
    have h := continuumTimeState_norm_sq S_cont hRP (by linarith : 0 ≤ t₀ / 2)
    have h2 : 2 * (t₀ / 2) = t₀ := by ring
    rwa [h2] at h
  have hv_norm : ‖v‖ ^ 2 = S_cont (2 * t₁) :=
    continuumTimeState_norm_sq S_cont hRP ht₁
  have huv_inner : ⟪u, v⟫ = S_cont (t₀ / 2 + t₁) :=
    continuumTimeState_inner S_cont hRP (by linarith) ht₁
  have hgram_zero : ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 = 0 := by
    rw [← hα, ← hβ, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  rw [hu_norm, hv_norm, huv_inner] at hgram_zero
  linarith

end MassGapSurvivalAndNonEscape

/-! ## Axiom Audits -/

#print axioms exists_continuum_schwinger_subseq
#print axioms continuumSchwinger_refl_pos
#print axioms continuumTimeState_inner
#print axioms continuum_mass_gap_survival
#print axioms continuum_nontrivial_excited_sector
#print axioms continuum_not_one_dimensional

end MathIR.YM.ContinuumSchwingerLimitAndMassGap
