import NovemberBridge.CubeDeficitCoreTarget
import NovemberBridge.ReverseMiddleArrowDegeneracy
import NovemberBridge.DobrushinCubeSeed
import MathIR.YM.SU2WilsonCubeDeficitSchedule

/-! # Cube deficit: exact representation constant, pressure telescoping, seed split

Definitions and open targets are in `NovemberBridge.CubeDeficitCoreTarget`.

## T1. Exact representation constant `1/17`

For any local density `h`, any sides `M n`, `M (2n)` and any vacuum constant `c`, the two
`Represents` errors `e₁, e₂` satisfy `16 e₁ - e₂ = δ - D` with `δ = cubeDeficit (M n) β` and
`D = effDeficit h n`. Hence

* `represents_pair_lower`: `|δ - D| ≤ 17 ε` for any representing pair;
* `optVacuum_errors`: at the optimal vacuum constant `optVacuum` the errors are exactly
  `e₁ = (δ - D)/17`, `e₂ = -(δ - D)/17`;
* `represents_pair_iff`: a common `c` with error `ε` exists **iff** `|δ - D| ≤ 17 ε`.
  So `min_c max(|e₁|, |e₂|) = |δ - D|/17` exactly.
* Constant densities have `D = 0` (`effDeficit_const`), so for them the best error is `δ/17`
  (`const_represents_iff`). `goodASharp_of_deficit_sharp` sharpens
  `Degeneracy.goodASharp_of_deficit` from `δ ≤ ε` to `δ ≤ 17 ε`, and
  `reverseMiddleArrow_of_deficitImprovement_sharp` is the matching sharp arrow sufficiency, so the
  degeneracy sandwich now has the same constant `17 ε` on both sides.

## T2. Dyadic thermodynamic telescoping

With `p(L) = cubePressureDensity L β = log Z(cube L)/L⁴`:
* `pressure_double`: `p(2L) = p(L) - δ(L)/(2L)⁴` (exact).
* `pressure_dyadic`: `p(2^k L) = p(L) - Σ_{j<k} δ(2^j L)/(2^{j+1} L)⁴`.
* `logPartition_dyadic`: `log Z(2^k L) = 16^k log Z(L) - Σ_{j<k} (16^k/16^{j+1}) δ(2^j L)`.
* `cubeDeficit_dyadic_geom`: a seed `δ(L) ≤ 1/200` gives `δ(2^j L) ≤ δ(L)/2^j`.
* `pressureLimit β := ⨅_{L ≥ 2} p(L)`. Under a seed at `L`: `tendsto_pressure` (the full
  sequence `p(L') → pressureLimit β`) and `pressure_sub_limit_bounds`
  `δ(L)/(16 L⁴) ≤ p(L) - p_∞ ≤ 2 δ(L)/(31 L⁴)` (two-sided, constants within a factor `32/31`).

## T5. Minimal seed and the seed ratio

* `minSeed_mem`, `minSeed_le`, `four_le_minSeed`.
* `primaryTarget_iff_weakBase`: `PrimaryTarget ↔ ∃ A, WeakCouplingBaseTwoLoop A (1/200) 0`.
* `primaryTarget_iff_seedRatio`: `PrimaryTarget ↔ PointwiseSeed ∧ ∃ A, ∀ β ≥ 0, seedRatio β ≤ A`
  (the `max 4` clause is absorbed exactly through `twoLoopRate 1 ≤ twoLoopRate (max β 1)`).
* Strong coupling: `minSeed_eq_four_explicit` (`0 ≤ β ≤ 1/9830400` ⇒ `minSeed β = 4`),
  `minSeed_eq_four_of_le_firstCrossing` (`β ≤ firstCrossing 4 (1/200)` ⇒ `minSeed β = 4`),
  `seedSet_nonempty_dobrushin` (seed exists on `[0, artanh(1/18))`) and
  `minSeed_bounded_dobrushin` (uniform bound on every `[0, b]`, `b < artanh(1/18)`).
* `minSeed_tendsto`: whenever a seed exists, `minSeed β → ∞` as `β → ∞`.

## T6. Splitting compact coverage from weak coupling

* `strict_seed_of_seed`: a seed at `L` gives `δ(2L) ≤ 1/400 < 1/200`, so
  `pointwiseSeed_iff_strict` (no strict/non-strict boundary).
* `minSeed_bounded_on_Icc`: strict pointwise seeds on a compact `[a, b]` give one finite bound on
  `minSeed` there (continuity of `cubeDeficit L` in `β` + finite subcover).
* `primaryTarget_iff_split`: `PrimaryTarget ↔ PointwiseSeed ∧ AsymptoticSeedRatioBounded`.
* `pointwiseSeed_iff_beyond_dobrushin`: the pointwise obligation is only open for
  `β ≥ artanh(1/18)`.

scope: "exploratory_research". what_it_does_not_establish:
- Does NOT prove `PrimaryTarget`, `PointwiseSeed` (for `β ≥ artanh(1/18)`) or
  `AsymptoticSeedRatioBounded`.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.CubeDeficitCore

open Set Filter Topology
open MathIR.YM.SU2WilsonBoxPurity MathIR.YM.SU2WilsonCubeDeficitSchedule
open MathIR.YM.CanonicalStrongCouplingMixing
open NovemberBridge.TwoChainEndpoint NovemberBridge.ThreeRegionLoop NovemberBridge.IRSharp
open NovemberBridge.ReverseMiddle NovemberBridge.TwoLoopBudget NovemberBridge.Bidirectional

/-! ## T1. Exact representation constant -/

section T1

variable {M n : ℕ} [NeZero n] [NeZero (2 * n)] {β : ℝ} {h : LocalObs4D}

/-- **Lower bound.** Any common vacuum constant representing sides `M n` and `M (2n)` within `ε`
forces `|cubeDeficit (M n) β - effDeficit h n| ≤ 17 ε`. -/
theorem represents_pair_lower {c ε : ℝ} (h1 : Represents (M * n) β h n c ε)
    (h2 : Represents (M * (2 * n)) β h (2 * n) c ε) :
    |cubeDeficit (M * n) β - effDeficit h n| ≤ 17 * ε := by
  have e : 2 * (M * n) = M * (2 * n) := by ring
  rw [cubeDeficit_eq_log, e]
  unfold effDeficit
  unfold Represents at h1 h2
  rw [abs_le] at h1 h2 ⊢
  push_cast at h2
  have hc : c * (2 * (n : ℝ)) ^ 4 = 16 * (c * (n : ℝ) ^ 4) := by ring
  rw [hc] at h2
  obtain ⟨h1l, h1r⟩ := h1
  obtain ⟨h2l, h2r⟩ := h2
  constructor <;> linarith

/-- The optimal (balancing) vacuum constant. -/
def optVacuum (M n : ℕ) [NeZero n] [NeZero (2 * n)] (β : ℝ) (h : LocalObs4D) : ℝ :=
  (Real.log (partition (cube (M * n)) β) - Real.log (effZ h n) -
    (cubeDeficit (M * n) β - effDeficit h n) / 17) / (n : ℝ) ^ 4

/-- **Exact balanced errors** at the optimal vacuum constant: `e₁ = (δ - D)/17`,
`e₂ = -(δ - D)/17`. -/
theorem optVacuum_errors :
    Real.log (partition (cube (M * n)) β) - optVacuum M n β h * (n : ℝ) ^ 4 -
        Real.log (effZ h n) = (cubeDeficit (M * n) β - effDeficit h n) / 17 ∧
      Real.log (partition (cube (M * (2 * n))) β) -
          optVacuum M n β h * ((2 * n : ℕ) : ℝ) ^ 4 - Real.log (effZ h (2 * n)) =
        -((cubeDeficit (M * n) β - effDeficit h n) / 17) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have e : 2 * (M * n) = M * (2 * n) := by ring
  have hδ : cubeDeficit (M * n) β = 16 * Real.log (partition (cube (M * n)) β) -
      Real.log (partition (cube (M * (2 * n))) β) := by rw [cubeDeficit_eq_log, e]
  have hD : effDeficit h n = 16 * Real.log (effZ h n) - Real.log (effZ h (2 * n)) := rfl
  unfold optVacuum
  rw [hδ, hD]
  push_cast
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- **Exact constant.** A common vacuum constant with error `ε` exists iff
`|cubeDeficit (M n) β - effDeficit h n| ≤ 17 ε`. -/
theorem represents_pair_iff {ε : ℝ} :
    (∃ c, Represents (M * n) β h n c ε ∧ Represents (M * (2 * n)) β h (2 * n) c ε) ↔
      |cubeDeficit (M * n) β - effDeficit h n| ≤ 17 * ε := by
  constructor
  · rintro ⟨c, h1, h2⟩
    exact represents_pair_lower h1 h2
  · intro hle
    obtain ⟨e1, e2⟩ := optVacuum_errors (M := M) (n := n) (β := β) (h := h)
    have hx : |(cubeDeficit (M * n) β - effDeficit h n) / 17| ≤ ε := by
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 17)]
      linarith
    refine ⟨optVacuum M n β h, ?_, ?_⟩
    · unfold Represents
      rw [e1]
      exact hx
    · unfold Represents
      rw [e2, abs_neg]
      exact hx

/-- Constant densities have zero effective deficit. -/
theorem effDeficit_const (κ : ℝ) : effDeficit (constObs κ) n = 0 := by
  unfold effDeficit
  rw [effZ_const, effZ_const, Real.log_exp, Real.log_exp]
  push_cast
  ring

/-- **Constant densities: the best error is exactly `δ/17`.** -/
theorem const_represents_iff (κ : ℝ) {ε : ℝ} (hL : 2 ≤ M * n) (hβ : 0 ≤ β) :
    (∃ c, Represents (M * n) β (constObs κ) n c ε ∧
        Represents (M * (2 * n)) β (constObs κ) (2 * n) c ε) ↔
      cubeDeficit (M * n) β ≤ 17 * ε := by
  rw [represents_pair_iff, effDeficit_const, sub_zero,
    abs_of_nonneg (cubeDeficit_nonneg hL hβ)]

/-- Sharp form of `Degeneracy.goodASharp_of_deficit`: `δ ≤ 17 ε` suffices. -/
theorem goodASharp_of_deficit_sharp {Adm : Admissible} {r : ℕ} {ρ ε : ℝ} (hρ : 0 ≤ ρ)
    (hβ : 0 ≤ β) (hM : 1 ≤ M) (hn : 2 ≤ n) (hAdm : Adm β (M * n))
    (hD : cubeDeficit (M * n) β ≤ 17 * ε) : GoodASharp Adm r ρ ε n β := by
  obtain ⟨c, h1, h2⟩ := (const_represents_iff (M := M) (n := n) (β := β) 0
    (by nlinarith) hβ).mpr hD
  exact ⟨M, constObs 0, c, hM, hAdm, suppInBox_const 0 r,
    by rw [Degeneracy.influenceNorm_const]; exact hρ, h1, h2⟩

/-- Sharp sufficiency for the reverse arrow (matches the `17 ε` of the converse
`Degeneracy.deficitImprovement_of_reverseMiddleArrow`). -/
theorem reverseMiddleArrow_of_deficitImprovement_sharp {Adm : Admissible} {κw : ℝ} {r : ℕ}
    {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hn : 2 ≤ n)
    (hI : ∀ β, 0 ≤ β → GoodB Adm κw β →
      ∃ M : ℕ, 1 ≤ M ∧ Adm β (M * n) ∧ cubeDeficit (M * n) β ≤ 17 * ε) :
    ReverseMiddleArrow Adm κw r ρ ε n := by
  intro β hβ hB
  obtain ⟨M, hM, hAdm, hD⟩ := hI β hβ hB
  exact goodASharp_of_deficit_sharp hρ hβ hM hn hAdm hD

end T1

/-! ## T2. Dyadic thermodynamic telescoping -/

section T2

/-- `p(2L) = p(L) - δ(L)/(2L)⁴`. -/
theorem pressure_double {L : ℕ} (hL : 0 < L) (β : ℝ) :
    cubePressureDensity (2 * L) β =
      cubePressureDensity L β - cubeDeficit L β / ((2 * L : ℕ) : ℝ) ^ 4 := by
  rw [cubeDeficit_eq_log]
  unfold cubePressureDensity
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  push_cast
  field_simp
  ring

/-- `p(2^k L) = p(L) - Σ_{j<k} δ(2^j L)/(2^{j+1} L)⁴`. -/
theorem pressure_dyadic {L : ℕ} (hL : 0 < L) (β : ℝ) (k : ℕ) :
    cubePressureDensity (2 ^ k * L) β = cubePressureDensity L β -
      ∑ j ∈ Finset.range k, cubeDeficit (2 ^ j * L) β / ((2 ^ (j + 1) * L : ℕ) : ℝ) ^ 4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 0 < 2 ^ k * L := Nat.mul_pos (by positivity) hL
    rw [Finset.sum_range_succ, show 2 ^ (k + 1) * L = 2 * (2 ^ k * L) by ring,
      pressure_double hk, ih]
    ring

/-- `log Z(2^k L) = 16^k log Z(L) - Σ_{j<k} (16^k/16^{j+1}) δ(2^j L)`. -/
theorem logPartition_dyadic (L : ℕ) (β : ℝ) (k : ℕ) :
    Real.log (partition (cube (2 ^ k * L)) β) =
      16 ^ k * Real.log (partition (cube L) β) -
        ∑ j ∈ Finset.range k, (16 : ℝ) ^ k / 16 ^ (j + 1) * cubeDeficit (2 ^ j * L) β := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec : Real.log (partition (cube (2 ^ (k + 1) * L)) β) =
        16 * Real.log (partition (cube (2 ^ k * L)) β) - cubeDeficit (2 ^ k * L) β := by
      rw [cubeDeficit_eq_log, show 2 ^ (k + 1) * L = 2 * (2 ^ k * L) by ring]
      ring
    rw [hrec, ih, Finset.sum_range_succ, mul_sub, Finset.mul_sum,
      div_self (by positivity : (16 : ℝ) ^ (k + 1) ≠ 0)]
    have hs : ∑ j ∈ Finset.range k, 16 * ((16 : ℝ) ^ k / 16 ^ (j + 1) * cubeDeficit (2 ^ j * L) β) =
        ∑ j ∈ Finset.range k, (16 : ℝ) ^ (k + 1) / 16 ^ (j + 1) * cubeDeficit (2 ^ j * L) β :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hs]
    ring

/-- Below the seed the deficit at least halves under doubling. -/
theorem cubeDeficit_half {L : ℕ} (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β)
    (hS : cubeDeficit L β ≤ 1/200) :
    0 ≤ cubeDeficit (2 * L) β ∧ cubeDeficit (2 * L) β ≤ cubeDeficit L β / 2 := by
  obtain ⟨h0, h1⟩ := cubeDeficit_doubling_sharp hL hβ hS
  have hn := cubeDeficit_nonneg hL hβ
  exact ⟨h0, by nlinarith⟩

/-- A seed gives geometric decay along the dyadic sequence: `δ(2^j L) ≤ δ(L)/2^j`. -/
theorem cubeDeficit_dyadic_geom {L : ℕ} (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β)
    (hS : cubeDeficit L β ≤ 1/200) (j : ℕ) :
    0 ≤ cubeDeficit (2 ^ j * L) β ∧ cubeDeficit (2 ^ j * L) β ≤ cubeDeficit L β / 2 ^ j := by
  induction j with
  | zero => simp [cubeDeficit_nonneg hL hβ]
  | succ j ih =>
    have hjL : 2 ≤ 2 ^ j * L := hL.trans (Nat.le_mul_of_pos_left L (by positivity))
    have hs : cubeDeficit (2 ^ j * L) β ≤ 1/200 := by
      have : cubeDeficit L β / 2 ^ j ≤ cubeDeficit L β :=
        div_le_self (cubeDeficit_nonneg hL hβ) (one_le_pow₀ (by norm_num))
      linarith [ih.2]
    obtain ⟨h0, h1⟩ := cubeDeficit_half hjL hβ hs
    rw [show 2 ^ (j + 1) * L = 2 * (2 ^ j * L) by ring]
    refine ⟨h0, h1.trans ?_⟩
    rw [pow_succ, ← div_div]
    linarith [ih.2]

private theorem two_pow_mul (j : ℕ) : (2 : ℝ) ^ j * ((2 : ℝ) ^ (j + 1)) ^ 4 = 16 * 32 ^ j := by
  rw [show (32 : ℝ) = 2 ^ 5 by norm_num, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_mul,
    ← pow_add, ← pow_add]
  congr 1
  ring

/-- **Tail bound.** A seed at `L` bounds every dyadic partial sum by `2 δ(L)/(31 L⁴)`. -/
theorem pressure_tail_le {L : ℕ} (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β)
    (hS : cubeDeficit L β ≤ 1/200) (k : ℕ) :
    ∑ j ∈ Finset.range k, cubeDeficit (2 ^ j * L) β / ((2 ^ (j + 1) * L : ℕ) : ℝ) ^ 4 ≤
      2 * cubeDeficit L β / (31 * (L : ℝ) ^ 4) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hδ := cubeDeficit_nonneg hL hβ
  set K := cubeDeficit L β / (16 * (L : ℝ) ^ 4)
  have hK : 0 ≤ K := by positivity
  have hterm (j : ℕ) : cubeDeficit (2 ^ j * L) β / ((2 ^ (j + 1) * L : ℕ) : ℝ) ^ 4 ≤
      K * (1/32 : ℝ) ^ j := by
    obtain ⟨h0, h1⟩ := cubeDeficit_dyadic_geom hL hβ hS j
    have hden : ((2 ^ (j + 1) * L : ℕ) : ℝ) ^ 4 = ((2 : ℝ) ^ (j + 1)) ^ 4 * (L : ℝ) ^ 4 := by
      push_cast; ring
    rw [hden, div_le_iff₀ (by positivity)]
    have h2 : (0 : ℝ) < 2 ^ j := by positivity
    have hmul : cubeDeficit (2 ^ j * L) β * 2 ^ j ≤ cubeDeficit L β := by
      rwa [le_div_iff₀ h2] at h1
    have key : K * (1/32 : ℝ) ^ j * (((2 : ℝ) ^ (j + 1)) ^ 4 * (L : ℝ) ^ 4) * 2 ^ j =
        cubeDeficit L β := by
      have h32 : (32 : ℝ) ^ j * (1/32 : ℝ) ^ j = 1 := by
        rw [← mul_pow]; norm_num
      calc K * (1/32 : ℝ) ^ j * (((2 : ℝ) ^ (j + 1)) ^ 4 * (L : ℝ) ^ 4) * 2 ^ j
          = K * (16 * (L : ℝ) ^ 4) * ((2 : ℝ) ^ j * ((2 : ℝ) ^ (j + 1)) ^ 4 / 16) *
              (1/32 : ℝ) ^ j := by ring
        _ = K * (16 * (L : ℝ) ^ 4) * ((32 : ℝ) ^ j * (1/32 : ℝ) ^ j) := by
              rw [two_pow_mul]; ring
        _ = cubeDeficit L β := by
              rw [h32, mul_one]; simp only [K]; field_simp
    have hpos : 0 < (((2 : ℝ) ^ (j + 1)) ^ 4 * (L : ℝ) ^ 4) := by positivity
    nlinarith
  calc _ ≤ ∑ j ∈ Finset.range k, K * (1/32 : ℝ) ^ j := Finset.sum_le_sum fun j _ => hterm j
    _ = K * ∑ j ∈ Finset.range k, (1/32 : ℝ) ^ j := by rw [Finset.mul_sum]
    _ ≤ K * (32 / 31) := by
        refine mul_le_mul_of_nonneg_left ?_ hK
        have := geom_sum_Ico_le_of_lt_one (m := 0) (n := k) (x := (1/32 : ℝ))
          (by norm_num) (by norm_num)
        rw [← Finset.range_eq_Ico] at this
        norm_num at this ⊢
        exact this
    _ = 2 * cubeDeficit L β / (31 * (L : ℝ) ^ 4) := by
        simp only [K]; field_simp; ring

/-- Infinite-volume pressure along isotropic cubes: `p_∞ = ⨅_{L ≥ 2} p(L)`. -/
def pressureLimit (β : ℝ) : ℝ := ⨅ L : ℕ, cubePressureDensity (L + 2) β

/-- A seed bounds the pressure below on all sides. -/
theorem pressure_ge_of_seed {L : ℕ} (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β)
    (hS : cubeDeficit L β ≤ 1/200) {L' : ℕ} (hL' : 2 ≤ L') :
    cubePressureDensity L β - 2 * cubeDeficit L β / (31 * (L : ℝ) ^ 4) ≤
      cubePressureDensity L' β := by
  have hbig : L' ≤ 2 ^ L' * L :=
    (Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_right _ (by omega))
  have h1 := cubePressureDensity_antitone hL' hbig hβ
  have h2 := pressure_dyadic (show 0 < L by omega) β L'
  have h3 := pressure_tail_le hL hβ hS L'
  linarith

theorem pressure_bddBelow {L : ℕ} (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β)
    (hS : cubeDeficit L β ≤ 1/200) :
    BddBelow (Set.range fun L' : ℕ => cubePressureDensity (L' + 2) β) :=
  ⟨_, by
    rintro _ ⟨L', rfl⟩
    exact pressure_ge_of_seed hL hβ hS (by omega)⟩

/-- **Convergence.** A seed at any side makes the whole sequence `p(L')` converge to
`pressureLimit β`. -/
theorem tendsto_pressure {L : ℕ} (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β)
    (hS : cubeDeficit L β ≤ 1/200) :
    Tendsto (fun L' : ℕ => cubePressureDensity L' β) atTop (𝓝 (pressureLimit β)) := by
  have hanti : Antitone fun L' : ℕ => cubePressureDensity (L' + 2) β :=
    fun a b hab => cubePressureDensity_antitone (by omega) (by omega) hβ
  exact (tendsto_add_atTop_iff_nat 2).mp (tendsto_atTop_ciInf hanti (pressure_bddBelow hL hβ hS))

/-- **Finite-volume error, two-sided.** A seed `δ(L) ≤ 1/200` gives
`δ(L)/(16 L⁴) ≤ p(L) - p_∞ ≤ 2 δ(L)/(31 L⁴)`. -/
theorem pressure_sub_limit_bounds {L : ℕ} (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β)
    (hS : cubeDeficit L β ≤ 1/200) :
    cubeDeficit L β / (16 * (L : ℝ) ^ 4) ≤ cubePressureDensity L β - pressureLimit β ∧
      cubePressureDensity L β - pressureLimit β ≤ 2 * cubeDeficit L β / (31 * (L : ℝ) ^ 4) := by
  constructor
  · have hle : pressureLimit β ≤ cubePressureDensity (2 * L) β := by
      have := ciInf_le (pressure_bddBelow hL hβ hS) (2 * L - 2)
      rwa [show 2 * L - 2 + 2 = 2 * L by omega] at this
    have hd := pressure_double (show 0 < L by omega) β
    have he : ((2 * L : ℕ) : ℝ) ^ 4 = 16 * (L : ℝ) ^ 4 := by push_cast; ring
    rw [he] at hd
    linarith
  · have : cubePressureDensity L β - 2 * cubeDeficit L β / (31 * (L : ℝ) ^ 4) ≤
        pressureLimit β :=
      le_ciInf fun L' => pressure_ge_of_seed hL hβ hS (by omega)
    linarith

end T2

/-! ## T5. Minimal seed and the seed ratio -/

section T5

theorem minSeed_mem {β : ℝ} (h : (SeedSet β).Nonempty) : minSeed β ∈ SeedSet β :=
  Nat.sInf_mem h

theorem minSeed_le {β : ℝ} {L : ℕ} (h : L ∈ SeedSet β) : minSeed β ≤ L := Nat.sInf_le h

theorem four_le_minSeed {β : ℝ} (h : (SeedSet β).Nonempty) : 4 ≤ minSeed β :=
  (minSeed_mem h).2.1

theorem seedRatio_nonneg (β : ℝ) : 0 ≤ seedRatio β :=
  div_nonneg (Nat.cast_nonneg _) (twoLoopRate_pos _).le

/-- `PrimaryTarget` is the existing weak-coupling base target from `β = 0`. -/
theorem primaryTarget_iff_weakBase :
    PrimaryTarget ↔ ∃ A, WeakCouplingBaseTwoLoop A (1/200) 0 := by
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨A, fun β hβ => ?_⟩
    obtain ⟨L, hE, h4, hc, hd⟩ := hA β hβ
    exact ⟨L, by omega, ⟨hE, h4, hc⟩, hd⟩
  · rintro ⟨A, hA⟩
    refine ⟨A, fun β hβ => ?_⟩
    obtain ⟨L, -, ⟨hE, h4, hc⟩, hd⟩ := hA β hβ
    exact ⟨L, hE, h4, hc, hd⟩

private theorem rate_one_le (β : ℝ) : twoLoopRate 1 ≤ twoLoopRate (max β 1) :=
  twoLoopRate_monotoneOn (Set.self_mem_Ici) (show (1 : ℝ) ≤ max β 1 from le_max_right _ _)
    (le_max_right _ _)

/-- **Seed-ratio form of the target** (the `max 4` clause handled exactly). -/
theorem primaryTarget_iff_seedRatio :
    PrimaryTarget ↔ PointwiseSeed ∧ ∃ A : ℝ, ∀ β, 0 ≤ β → seedRatio β ≤ A := by
  have r1 := twoLoopRate_pos 1
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨fun β hβ => ?_, max (4 / twoLoopRate 1) A, fun β hβ => ?_⟩
    · obtain ⟨L, hE, h4, -, hd⟩ := hA β hβ
      exact ⟨L, hE, h4, hd⟩
    · obtain ⟨L, hE, h4, hc, hd⟩ := hA β hβ
      have hr := twoLoopRate_pos (max β 1)
      have hr1 := rate_one_le β
      have hm : (minSeed β : ℝ) ≤ L := by exact_mod_cast minSeed_le ⟨hE, h4, hd⟩
      unfold seedRatio
      rw [div_le_iff₀ hr]
      have hcap : twoLoopCap A β ≤ max (4 / twoLoopRate 1) A * twoLoopRate (max β 1) := by
        unfold twoLoopCap
        refine max_le ?_ ?_
        · have : 4 / twoLoopRate 1 * twoLoopRate (max β 1) ≥ 4 := by
            rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ r1]
            nlinarith
          exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le)
        · exact mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le
      linarith
  · rintro ⟨hP, A, hA⟩
    refine ⟨A, fun β hβ => ⟨minSeed β, minSeed_mem (hP β hβ) |>.1, (minSeed_mem (hP β hβ)).2.1,
      ?_, (minSeed_mem (hP β hβ)).2.2⟩⟩
    have h := hA β hβ
    unfold seedRatio at h
    rw [div_le_iff₀ (twoLoopRate_pos _)] at h
    exact h.trans (le_max_right _ _)

/-- **Strong coupling, explicit.** For `0 ≤ β ≤ 1/9830400` the side `4` is a seed, so
`minSeed β = 4`. (From `cubeDeficit (4) 0 = 0` and the Lipschitz bound `192·4⁴`.) -/
theorem minSeed_eq_four_explicit {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 1/9830400) :
    4 ∈ SeedSet β ∧ minSeed β = 4 := by
  have hl := cubeDeficit_lipschitz (m := 2) (by norm_num) hβ0
  rw [MathIR.YM.SU2WilsonCubeDeficitSchedule.cubeDeficit_zero (by norm_num)] at hl
  have hmem : 4 ∈ SeedSet β := ⟨by decide, le_rfl, by norm_num at hl ⊢; linarith⟩
  exact ⟨hmem, le_antisymm (minSeed_le hmem) (four_le_minSeed ⟨4, hmem⟩)⟩

/-- Strong coupling up to the first crossing of side `4`. -/
theorem minSeed_eq_four_of_le_firstCrossing {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : β ≤ firstCrossing 4 (1/200)) : 4 ∈ SeedSet β ∧ minSeed β = 4 := by
  have hmem : 4 ∈ SeedSet β :=
    ⟨by decide, le_rfl, (firstCrossing_spec (by norm_num) (by norm_num)).2.2 β hβ0 hβ⟩
  exact ⟨hmem, le_antisymm (minSeed_le hmem) (four_le_minSeed ⟨4, hmem⟩)⟩

/-- **Weak coupling lower behaviour.** Whenever a seed exists, `minSeed β → ∞`. -/
theorem minSeed_tendsto (Lmax : ℕ) :
    ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → (SeedSet β).Nonempty → Lmax < minSeed β := by
  obtain ⟨β₀, hβ₀⟩ := no_weakCoupling_base_fixedSide Lmax
  refine ⟨β₀, fun β hβ hne => ?_⟩
  by_contra hcon
  have hm := minSeed_mem hne
  have := hβ₀ β hβ (minSeed β) (by have := hm.2.1; omega) (by omega)
  linarith [hm.2.2]

end T5

/-! ## T6. Compact coverage versus weak coupling -/

section T6

/-- A seed at `L` is a strict seed at `2 L`: `δ(2L) ≤ 1/400`. -/
theorem strict_seed_of_seed {L : ℕ} (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β)
    (h : cubeDeficit L β ≤ 1/200) :
    Even (2 * L) ∧ 4 ≤ 2 * L ∧ cubeDeficit (2 * L) β ≤ 1/400 := by
  obtain ⟨-, h1⟩ := cubeDeficit_half hL hβ h
  exact ⟨even_two_mul L, by omega, by linarith⟩

theorem pointwiseSeed_iff_strict : PointwiseSeed ↔ PointwiseStrictSeed := by
  constructor
  · intro h β hβ
    obtain ⟨L, -, h4, hd⟩ := h β hβ
    obtain ⟨hE, h4', hd'⟩ := strict_seed_of_seed (by omega) hβ hd
    exact ⟨2 * L, hE, h4', by linarith⟩
  · intro h β hβ
    obtain ⟨L, hE, h4, hd⟩ := h β hβ
    exact ⟨L, hE, h4, hd.le⟩

/-- **Compactness.** Strict pointwise seeds on `[a, b]` give one finite bound on `minSeed`. -/
theorem minSeed_bounded_on_Icc {a b : ℝ}
    (h : ∀ β ∈ Icc a b, ∃ L : ℕ, Even L ∧ 4 ≤ L ∧ cubeDeficit L β < 1/200) :
    ∃ Lbar : ℕ, ∀ β ∈ Icc a b, (SeedSet β).Nonempty ∧ minSeed β ≤ Lbar := by
  let U : ℕ → Set ℝ := fun L => {β | Even L ∧ 4 ≤ L ∧ cubeDeficit L β < 1/200}
  have hU : ∀ L, IsOpen (U L) := by
    intro L
    by_cases hL : Even L ∧ 4 ≤ L
    · have he : U L = cubeDeficit L ⁻¹' Iio (1/200) := by
        ext β
        simp only [U, mem_setOf_eq, mem_preimage, mem_Iio]
        exact ⟨fun h' => h'.2.2, fun h' => ⟨hL.1, hL.2, h'⟩⟩
      rw [he]
      exact isOpen_Iio.preimage (continuous_cubeDeficit (by omega))
    · have he : U L = ∅ := by
        ext β
        simp only [U, mem_setOf_eq, mem_empty_iff_false, iff_false]
        exact fun h' => hL ⟨h'.1, h'.2.1⟩
      rw [he]
      exact isOpen_empty
  have hcov : Icc a b ⊆ ⋃ L, U L := fun β hβ => by
    obtain ⟨L, hL⟩ := h β hβ
    exact mem_iUnion.mpr ⟨L, hL⟩
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover U hU hcov
  refine ⟨t.sup id, fun β hβ => ?_⟩
  obtain ⟨L, hLt, hβL⟩ := mem_iUnion₂.mp (ht hβ)
  have hmem : L ∈ SeedSet β := ⟨hβL.1, hβL.2.1, hβL.2.2.le⟩
  exact ⟨⟨L, hmem⟩, (minSeed_le hmem).trans (Finset.le_sup (f := id) hLt)⟩

/-- **The split.** `PrimaryTarget ↔ PointwiseSeed ∧ AsymptoticSeedRatioBounded`. -/
theorem primaryTarget_iff_split :
    PrimaryTarget ↔ PointwiseSeed ∧ AsymptoticSeedRatioBounded := by
  rw [primaryTarget_iff_seedRatio]
  constructor
  · rintro ⟨hP, A, hA⟩
    exact ⟨hP, 0, A, fun β hβ => hA β hβ⟩
  · rintro ⟨hP, β₁, A, hA⟩
    refine ⟨hP, ?_⟩
    set b := max β₁ 0
    have hS := pointwiseSeed_iff_strict.mp hP
    obtain ⟨Lbar, hLbar⟩ := minSeed_bounded_on_Icc (a := 0) (b := b) fun β hβ => hS β hβ.1
    refine ⟨max A (Lbar / twoLoopRate 1), fun β hβ => ?_⟩
    by_cases hb : b ≤ β
    · exact (hA β ((le_max_left _ _).trans hb)).trans (le_max_left _ _)
    · have hβb : β ∈ Icc 0 b := ⟨hβ, (not_le.mp hb).le⟩
      have hm : (minSeed β : ℝ) ≤ Lbar := by exact_mod_cast (hLbar β hβb).2
      refine le_trans ?_ (le_max_right _ _)
      unfold seedRatio
      calc (minSeed β : ℝ) / twoLoopRate (max β 1) ≤ Lbar / twoLoopRate (max β 1) :=
            div_le_div_of_nonneg_right hm (twoLoopRate_pos _).le
        _ ≤ Lbar / twoLoopRate 1 :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (twoLoopRate_pos 1) (rate_one_le β)

/-- Strict seeds on the whole Dobrushin range `0 ≤ β < artanh(1/18)`. -/
theorem strict_seed_dobrushin {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < su2SharpDobrushinThreshold) :
    ∃ L : ℕ, Even L ∧ 4 ≤ L ∧ cubeDeficit L β < 1/200 := by
  obtain ⟨L, hL, hd⟩ := DobrushinCubeSeed.exists_cubeDeficit_le_seed hβ0 hβ
  obtain ⟨hE, h4, hd'⟩ := strict_seed_of_seed hL hβ0 hd
  exact ⟨2 * L, hE, h4, by linarith⟩

theorem seedSet_nonempty_dobrushin {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < su2SharpDobrushinThreshold) :
    (SeedSet β).Nonempty := by
  obtain ⟨L, hE, h4, hd⟩ := strict_seed_dobrushin hβ0 hβ
  exact ⟨L, hE, h4, hd.le⟩

/-- **Uniform strong-coupling bound.** On every `[0, b]` with `b < artanh(1/18)` the minimal seed
is bounded. -/
theorem minSeed_bounded_dobrushin {b : ℝ} (hb : b < su2SharpDobrushinThreshold) :
    ∃ Lbar : ℕ, ∀ β ∈ Icc 0 b, (SeedSet β).Nonempty ∧ minSeed β ≤ Lbar :=
  minSeed_bounded_on_Icc fun _ hβ => strict_seed_dobrushin hβ.1 (hβ.2.trans_lt hb)

/-- The pointwise obligation is open only beyond the Dobrushin threshold. -/
theorem pointwiseSeed_iff_beyond_dobrushin :
    PointwiseSeed ↔ ∀ β, su2SharpDobrushinThreshold ≤ β → (SeedSet β).Nonempty := by
  constructor
  · intro h β hβ
    have h0 : 0 ≤ su2SharpDobrushinThreshold := by
      rw [su2SharpDobrushinThreshold_eq_half_log]
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
    exact h β (h0.trans hβ)
  · intro h β hβ
    by_cases hlt : β < su2SharpDobrushinThreshold
    · exact seedSet_nonempty_dobrushin hβ hlt
    · exact h β (not_lt.mp hlt)

end T6

end NovemberBridge.CubeDeficitCore

end

#print axioms NovemberBridge.CubeDeficitCore.represents_pair_lower
#print axioms NovemberBridge.CubeDeficitCore.optVacuum_errors
#print axioms NovemberBridge.CubeDeficitCore.represents_pair_iff
#print axioms NovemberBridge.CubeDeficitCore.effDeficit_const
#print axioms NovemberBridge.CubeDeficitCore.const_represents_iff
#print axioms NovemberBridge.CubeDeficitCore.goodASharp_of_deficit_sharp
#print axioms NovemberBridge.CubeDeficitCore.reverseMiddleArrow_of_deficitImprovement_sharp
#print axioms NovemberBridge.CubeDeficitCore.pressure_double
#print axioms NovemberBridge.CubeDeficitCore.pressure_dyadic
#print axioms NovemberBridge.CubeDeficitCore.logPartition_dyadic
#print axioms NovemberBridge.CubeDeficitCore.cubeDeficit_half
#print axioms NovemberBridge.CubeDeficitCore.cubeDeficit_dyadic_geom
#print axioms NovemberBridge.CubeDeficitCore.pressure_tail_le
#print axioms NovemberBridge.CubeDeficitCore.pressure_ge_of_seed
#print axioms NovemberBridge.CubeDeficitCore.tendsto_pressure
#print axioms NovemberBridge.CubeDeficitCore.pressure_sub_limit_bounds
#print axioms NovemberBridge.CubeDeficitCore.primaryTarget_iff_weakBase
#print axioms NovemberBridge.CubeDeficitCore.primaryTarget_iff_seedRatio
#print axioms NovemberBridge.CubeDeficitCore.minSeed_eq_four_explicit
#print axioms NovemberBridge.CubeDeficitCore.minSeed_eq_four_of_le_firstCrossing
#print axioms NovemberBridge.CubeDeficitCore.minSeed_tendsto
#print axioms NovemberBridge.CubeDeficitCore.strict_seed_of_seed
#print axioms NovemberBridge.CubeDeficitCore.pointwiseSeed_iff_strict
#print axioms NovemberBridge.CubeDeficitCore.minSeed_bounded_on_Icc
#print axioms NovemberBridge.CubeDeficitCore.primaryTarget_iff_split
#print axioms NovemberBridge.CubeDeficitCore.minSeed_bounded_dobrushin
#print axioms NovemberBridge.CubeDeficitCore.pointwiseSeed_iff_beyond_dobrushin
