/-
  MathIR/YM/SU2InfiniteVolumeLimitAndExpDecayBridge.lean
  ------------------------------------------------------
  Priority C & E Constructive 4D SU(2) Yang–Mills Infinite-Volume Limit &
  Volume-Uniform Exponential Decay Bridge:
    1. **Exact Volume-Uniform Exponential Decay from the Infinite Dobrushin
       Influence-Matrix Neumann Series (`tsum`):**
       On any finite lattice link graph `(E, dist)` (`[Fintype E] [DecidableEq E]`)
       and any nonnegative influence matrix `C : Matrix E E ℝ` with finite range `1`
       (`C e e' = 0` whenever `1 < dist e e'`) and uniform contraction
       `∑ e', C e e' ≤ θ < 1` (`0 ≤ θ < 1`), proves:
       - Finite-propagation support: `(C ^ n) e e' = 0` whenever `n < dist e e'`,
       - Exact summability `Summable (fun n : ℕ => ∑ e' ∈ S, (C ^ n) e e')` and
         exact infinite resolvent bound
         `∑' n : ℕ, ∑ e' ∈ S, (C ^ n) e e' ≤ θ ^ (distSet dist e S) / (1 - θ)`
         `= (1 / (1 - θ)) * Real.exp (-(-Real.log θ) * (distSet dist e S : ℝ))`
         completely uniform in lattice volume `|E|` and target support size `|S|`.
    2. **Direct Instantiation on the 4D `SU(2)` Wilson Lattice (`θ(β) = 18 * tanh β < 1`):**
       Reuses `WilsonUniformMixingAndRGBlocking.wilsonDobrushinMatrix` and its
       derived 4D hypercubic geometry (`6` plaquettes per link, `18` neighboring
       links, `L¹` range `≤ 2`), defining the range-1 metric
       `wilsonLinkDist ℓ₁ ℓ₂ = (siteL1Dist ℓ₁.1 ℓ₂.1 + 1) / 2` and proving:
       - Strictly positive volume-uniform lattice mass
         `wilsonLatticeMass β = -Real.log (18 * Real.tanh β) > 0` for all `0 < β`
         with `18 * Real.tanh β < 1` (in particular all `0 < β < 1 / 18`),
       - Infinite Neumann resolvent exponential decay and volume-uniform
         connected-correlation decay
         `|Cov(F, G)| ≤ C(F, G, β) * Real.exp (-wilsonLatticeMass β * dist(S_F, S_G))`.
    3. **Constructive Infinite-Volume Thermodynamic Limit Subsequence
       (Tychonoff / Diagonal Compactness):**
       For any sequence of finite-volume expectations `E : ℕ → ℕ → ℝ` on a
       countable algebra of bounded local gauge-invariant observables
       (`|E n k| ≤ B k`), extracts via `isCompact_univ_pi` + `IsCompact.tendsto_subseq`
       on `Π k : ℕ, Set.Icc (-B k) (B k)` a strictly increasing subsequence
       `φ : ℕ → ℕ` and an infinite-volume limiting expectation functional
       `E_inf : ℕ → ℝ` (`E (φ n) k → E_inf k` for every `k : ℕ`) that
       automatically inherits:
       (a) uniform bounds `|E_inf k| ≤ B k`, normalization (`E_inf(1) = 1`),
           linearity, positivity (`O ≥ 0 ⇒ E_inf(O) ≥ 0`), and gauge invariance,
       (b) Osterwalder–Schrader reflection positivity (`0 ≤ E_inf(θ(F) · F)` and
           full finite-linear-combination OS Gram-matrix positivity),
       (c) strictly positive infinite-volume exponential connected-correlation
           decay `|E_inf(F·G) - E_inf(F) E_inf(G)| ≤ C(F,G,β) * exp(-m_lat(β) * d)`
           with `m_lat(β) = wilsonLatticeMass β > 0`.

  Toolchain: Lean 4.32.0 (MathIR quarantined Mathlib package).
  Scope: `exploratory_research` (makes no claim about `src/mlx2/` runtime code).

  what_it_does_not_establish:
    - The derived 4D `SU(2)` Dobrushin strong-coupling regime is `0 < β` with
      `18 * Real.tanh β < 1` (containing `(0, 1 / 18)`). It does NOT establish
      Dobrushin contraction or a positive lattice mass at intermediate or weak
      coupling (`β ≥ 1`), where multiscale renormalization group is required.
    - Tychonoff compactness extracts a convergent infinite-volume subsequence
      `E_{φ n} → E_inf` (existence of a thermodynamic limit point); it does NOT
      prove uniqueness of the infinite-volume Gibbs state or construct the full
      infinite-volume Borel probability measure on `SU(2)^{E(ℤ⁴)}`.
    - The finite-volume connected-correlation bound takes the Dobrushin–Neumann
      covariance inequality `|Cov(F, G)| ≤ ∑ i ∈ S_F, ∑ j ∈ S_G, δ_F i * (∑' n, (C^n) i j) * δ_G j`
      as its input interface rather than deriving the Dobrushin–Marton covariance
      bound from scratch on `(S³)^{|Λ|}`.
    - Does NOT establish the continuum limit (`a ↓ 0`), continuum scaling
      `m_lat(β(a)) ≍ a M_phys`, the continuum OS Hilbert space / Hamiltonian,
      or the 4D Yang–Mills mass gap.
-/

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.WilsonUniformMixingAndRGBlocking
import MathIR.Core.RealTanh

open scoped BigOperators Topology
open Filter
open MathIR.YM.WilsonUniformMixingAndRGBlocking

namespace MathIR.YM.SU2InfiniteVolumeLimitAndExpDecay

-- ============================================================================
-- Section 1: Exact Volume-Uniform Exponential Decay from the Dobrushin
--            Influence-Matrix Neumann Series (`tsum`)
-- ============================================================================

section SetDistances

variable {E : Type*}

/-- Minimum graph distance from a link `e : E` to a finite support `S : Finset E`
    (with convention `0` when `S` is empty). -/
noncomputable def distSet (dist : E → E → ℕ) (e : E) (S : Finset E) : ℕ :=
  if h : S.Nonempty then S.inf' h (dist e) else 0

lemma distSet_le_of_mem {dist : E → E → ℕ} {e e' : E} {S : Finset E} (he' : e' ∈ S) :
    distSet dist e S ≤ dist e e' := by
  have hne : S.Nonempty := ⟨e', he'⟩
  unfold distSet
  rw [dif_pos hne]
  exact Finset.inf'_le (dist e) he'

lemma le_distSet_of_forall {dist : E → E → ℕ} {e : E} {S : Finset E} {d : ℕ}
    (hne : S.Nonempty) (h : ∀ e' ∈ S, d ≤ dist e e') :
    d ≤ distSet dist e S := by
  unfold distSet
  rw [dif_pos hne]
  exact Finset.le_inf' hne (dist e) h

/-- Minimum graph distance between two finite supports `S₁, S₂ : Finset E`
    (with convention `0` when either support is empty). -/
noncomputable def distSets (dist : E → E → ℕ) (S₁ S₂ : Finset E) : ℕ :=
  if h : S₁.Nonempty then S₁.inf' h (fun e => distSet dist e S₂) else 0

lemma distSets_le_distSet {dist : E → E → ℕ} {e : E} {S₁ S₂ : Finset E} (he : e ∈ S₁) :
    distSets dist S₁ S₂ ≤ distSet dist e S₂ := by
  have hne : S₁.Nonempty := ⟨e, he⟩
  unfold distSets
  rw [dif_pos hne]
  exact Finset.inf'_le (fun a => distSet dist a S₂) he

lemma distSets_le_of_mem {dist : E → E → ℕ} {e e' : E} {S₁ S₂ : Finset E}
    (he : e ∈ S₁) (he' : e' ∈ S₂) :
    distSets dist S₁ S₂ ≤ dist e e' :=
  le_trans (distSets_le_distSet he) (distSet_le_of_mem he')

lemma le_distSets_of_forall {dist : E → E → ℕ} {S₁ S₂ : Finset E} {d : ℕ}
    (hne₁ : S₁.Nonempty) (hne₂ : S₂.Nonempty)
    (h : ∀ e ∈ S₁, ∀ e' ∈ S₂, d ≤ dist e e') :
    d ≤ distSets dist S₁ S₂ := by
  unfold distSets
  rw [dif_pos hne₁]
  exact Finset.le_inf' hne₁ (fun e => distSet dist e S₂) fun e he =>
    le_distSet_of_forall hne₂ (h e he)

end SetDistances

section DobrushinNeumannResolvent

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Entrywise nonnegativity of all powers `C ^ n` of a nonnegative matrix `C`. -/
lemma matrix_pow_nonneg {C : Matrix E E ℝ} (hC : ∀ e e', 0 ≤ C e e') :
    ∀ (n : ℕ) (e e' : E), 0 ≤ (C ^ n) e e'
  | 0, e, e' => by
      by_cases h : e = e' <;> simp [h]
  | n + 1, e, e' => by
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun m _ =>
        mul_nonneg (matrix_pow_nonneg hC n e m) (hC m e')

/-- Volume-uniform row-sum contraction for all powers `C ^ n`:
    `∑ e' : E, (C ^ n) e e' ≤ θ ^ n`. -/
lemma matrix_pow_row_sum_le {C : Matrix E E ℝ} {θ : ℝ}
    (hC : ∀ e e', 0 ≤ C e e') (hθ : 0 ≤ θ)
    (hrow : ∀ e : E, ∑ e' : E, C e e' ≤ θ) :
    ∀ (n : ℕ) (e : E), ∑ e' : E, (C ^ n) e e' ≤ θ ^ n
  | 0, e => by
      simp [Matrix.one_apply]
  | n + 1, e => by
      have hstep : ∑ e' : E, (C ^ (n + 1)) e e' =
          ∑ m : E, (C ^ n) e m * ∑ e' : E, C m e' := by
        simp_rw [pow_succ, Matrix.mul_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
      rw [hstep]
      calc
        ∑ m : E, (C ^ n) e m * ∑ e' : E, C m e'
            ≤ ∑ m : E, (C ^ n) e m * θ :=
              Finset.sum_le_sum fun m _ =>
                mul_le_mul_of_nonneg_left (hrow m) (matrix_pow_nonneg hC n e m)
        _ = (∑ m : E, (C ^ n) e m) * θ := by rw [Finset.sum_mul]
        _ ≤ θ ^ n * θ := mul_le_mul_of_nonneg_right (matrix_pow_row_sum_le hC hθ hrow n e) hθ
        _ = θ ^ (n + 1) := by rw [pow_succ]

/-- Subset row-sum bound `∑ e' ∈ S, (C ^ n) e e' ≤ θ ^ n`, uniform in both `|E|` and `|S|`. -/
lemma matrix_pow_sum_subset_le {C : Matrix E E ℝ} {θ : ℝ}
    (hC : ∀ e e', 0 ≤ C e e') (hθ : 0 ≤ θ)
    (hrow : ∀ e : E, ∑ e' : E, C e e' ≤ θ)
    (n : ℕ) (e : E) (S : Finset E) :
    ∑ e' ∈ S, (C ^ n) e e' ≤ θ ^ n :=
  le_trans
    (Finset.sum_le_univ_sum_of_nonneg fun e' => matrix_pow_nonneg hC n e e')
    (matrix_pow_row_sum_le hC hθ hrow n e)

/-- **Finite-Propagation Support of Matrix Powers:**
    If `C` has range `1` with respect to `dist` (`1 < dist e e' → C e e' = 0`),
    then `(C ^ n) e e' = 0` whenever `n < dist e e'`. -/
theorem finite_propagation_pow_eq_zero
    (dist : E → E → ℕ)
    (hdist_self : ∀ e, dist e e = 0)
    (hdist_tri : ∀ e₁ e₂ e₃, dist e₁ e₃ ≤ dist e₁ e₂ + dist e₂ e₃)
    {C : Matrix E E ℝ}
    (hrange : ∀ e e', 1 < dist e e' → C e e' = 0) :
    ∀ (n : ℕ) (e e' : E), n < dist e e' → (C ^ n) e e' = 0
  | 0, e, e', hlt => by
      have hne : e ≠ e' := by
        intro heq
        subst heq
        simp [hdist_self] at hlt
      simp [hne]
  | n + 1, e, e', hlt => by
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      have htri : dist e e' ≤ dist e m + dist m e' := hdist_tri e m e'
      by_cases h1 : n < dist e m
      · rw [finite_propagation_pow_eq_zero dist hdist_self hdist_tri hrange n e m h1, zero_mul]
      · have h2 : 1 < dist m e' := by omega
        rw [hrange m e' h2, mul_zero]

/-- All powers `n < distSet dist e S` have zero total influence from `e` into `S`. -/
lemma finite_propagation_sum_subset_eq_zero
    (dist : E → E → ℕ)
    (hdist_self : ∀ e, dist e e = 0)
    (hdist_tri : ∀ e₁ e₂ e₃, dist e₁ e₃ ≤ dist e₁ e₂ + dist e₂ e₃)
    {C : Matrix E E ℝ}
    (hrange : ∀ e e', 1 < dist e e' → C e e' = 0)
    {n : ℕ} {e : E} {S : Finset E} (hlt : n < distSet dist e S) :
    ∑ e' ∈ S, (C ^ n) e e' = 0 := by
  refine Finset.sum_eq_zero fun e' he' => ?_
  exact finite_propagation_pow_eq_zero dist hdist_self hdist_tri hrange n e e'
    (lt_of_lt_of_le hlt (distSet_le_of_mem he'))

/-- Exact `HasSum` for the shifted geometric tail `n ↦ if n < d then 0 else θ ^ n`. -/
private lemma hasSum_shifted_geom {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (d : ℕ) :
    HasSum (fun n : ℕ => if n < d then (0 : ℝ) else θ ^ n) (θ ^ d / (1 - θ)) := by
  have hshift :
      HasSum (fun k : ℕ => if k + d < d then (0 : ℝ) else θ ^ (k + d))
        (θ ^ d / (1 - θ) - ∑ i ∈ Finset.range d, if i < d then (0 : ℝ) else θ ^ i) := by
    have hsum0 : ∑ i ∈ Finset.range d, (if i < d then (0 : ℝ) else θ ^ i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp [Finset.mem_range.mp hi]
    rw [hsum0, sub_zero]
    have hfun : (fun k : ℕ => if k + d < d then (0 : ℝ) else θ ^ (k + d)) =
        fun k : ℕ => θ ^ d * θ ^ k := by
      funext k
      have hnot : ¬ (k + d < d) := by omega
      rw [if_neg hnot, add_comm, pow_add]
    rw [hfun, div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one hθ0 hθ1).mul_left (θ ^ d)
  exact (hasSum_nat_add_iff' d).mp hshift

/-- Entrywise summability of the infinite Neumann series `∑' n, (C ^ n) e e'`. -/
theorem summable_matrix_pow_entry {C : Matrix E E ℝ} {θ : ℝ}
    (hC : ∀ e e', 0 ≤ C e e') (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hrow : ∀ e : E, ∑ e' : E, C e e' ≤ θ)
    (e e' : E) :
    Summable (fun n : ℕ => (C ^ n) e e') := by
  refine Summable.of_nonneg_of_le
    (fun n => matrix_pow_nonneg hC n e e')
    (fun n => ?_)
    (summable_geometric_of_lt_one hθ0 hθ1)
  have hsingle : (C ^ n) e e' ≤ ∑ m : E, (C ^ n) e m :=
    Finset.single_le_sum (fun m _ => matrix_pow_nonneg hC n e m) (Finset.mem_univ e')
  exact le_trans hsingle (matrix_pow_row_sum_le hC hθ0 hrow n e)

/-- **Exact Summability of the Set-Summed Influence Series:**
    `Summable (fun n : ℕ => ∑ e' ∈ S, (C ^ n) e e')`. -/
theorem summable_matrix_pow_sum_subset {C : Matrix E E ℝ} {θ : ℝ}
    (hC : ∀ e e', 0 ≤ C e e') (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hrow : ∀ e : E, ∑ e' : E, C e e' ≤ θ)
    (e : E) (S : Finset E) :
    Summable (fun n : ℕ => ∑ e' ∈ S, (C ^ n) e e') :=
  Summable.of_nonneg_of_le
    (fun n => Finset.sum_nonneg fun e' _ => matrix_pow_nonneg hC n e e')
    (fun n => matrix_pow_sum_subset_le hC hθ0 hrow n e S)
    (summable_geometric_of_lt_one hθ0 hθ1)

/-- **Exact Volume-Uniform Infinite Neumann Resolvent Bound:**
    For any finite link graph `(E, dist)`, nonnegative range-1 influence matrix `C`
    with row sums `≤ θ < 1` (`0 ≤ θ < 1`), link `e : E`, and target support `S : Finset E`:
    `∑' n : ℕ, ∑ e' ∈ S, (C ^ n) e e' ≤ θ ^ (distSet dist e S) / (1 - θ)`
    uniformly in lattice volume `|E|` and support cardinality `|S|`. -/
theorem neumann_resolvent_sum_subset_le
    (dist : E → E → ℕ)
    (hdist_self : ∀ e, dist e e = 0)
    (hdist_tri : ∀ e₁ e₂ e₃, dist e₁ e₃ ≤ dist e₁ e₂ + dist e₂ e₃)
    {C : Matrix E E ℝ} {θ : ℝ}
    (hC : ∀ e e', 0 ≤ C e e') (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hrow : ∀ e : E, ∑ e' : E, C e e' ≤ θ)
    (hrange : ∀ e e', 1 < dist e e' → C e e' = 0)
    (e : E) (S : Finset E) :
    ∑' n : ℕ, ∑ e' ∈ S, (C ^ n) e e' ≤ θ ^ (distSet dist e S) / (1 - θ) := by
  set d : ℕ := distSet dist e S
  have hgeom : HasSum (fun n : ℕ => if n < d then (0 : ℝ) else θ ^ n) (θ ^ d / (1 - θ)) :=
    hasSum_shifted_geom hθ0 hθ1 d
  have hle : ∀ n : ℕ, ∑ e' ∈ S, (C ^ n) e e' ≤ if n < d then (0 : ℝ) else θ ^ n := by
    intro n
    split_ifs with hlt
    · rw [finite_propagation_sum_subset_eq_zero dist hdist_self hdist_tri hrange hlt]
    · exact matrix_pow_sum_subset_le hC hθ0 hrow n e S
  calc
    ∑' n : ℕ, ∑ e' ∈ S, (C ^ n) e e'
        ≤ ∑' n : ℕ, (if n < d then (0 : ℝ) else θ ^ n) :=
          (summable_matrix_pow_sum_subset hC hθ0 hθ1 hrow e S).tsum_le_tsum hle hgeom.summable
    _ = θ ^ d / (1 - θ) := hgeom.tsum_eq

/-- Exact exponential identity `θ ^ d / (1 - θ) = (1 / (1 - θ)) * exp(-(-log θ) * d)`
    for `0 < θ`. -/
lemma pow_div_one_sub_eq_exp {θ : ℝ} (hθ_pos : 0 < θ) (d : ℕ) :
    θ ^ d / (1 - θ) = (1 / (1 - θ)) * Real.exp (-(-Real.log θ) * (d : ℝ)) := by
  have hexp : Real.exp (-(-Real.log θ) * (d : ℝ)) = θ ^ d := by
    rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hθ_pos]
  rw [hexp]
  ring

/-- **Exact Volume-Uniform Exponential Decay Form (`0 < θ < 1`):**
    Establishes strict positivity of the mass `-Real.log θ > 0` and the exact
    infinite-series resolvent decay bound (in both `∑' n, ∑ e' ∈ S` and
    `∑ e' ∈ S, ∑' n` orders):
    `∑' n, ∑ e' ∈ S, (C ^ n) e e' = ∑ e' ∈ S, ∑' n, (C ^ n) e e'`
    `≤ (1 / (1 - θ)) * Real.exp (-(-Real.log θ) * (distSet dist e S : ℝ))`. -/
theorem neumann_resolvent_sum_subset_exp_decay
    (dist : E → E → ℕ)
    (hdist_self : ∀ e, dist e e = 0)
    (hdist_tri : ∀ e₁ e₂ e₃, dist e₁ e₃ ≤ dist e₁ e₂ + dist e₂ e₃)
    {C : Matrix E E ℝ} {θ : ℝ}
    (hC : ∀ e e', 0 ≤ C e e') (hθ_pos : 0 < θ) (hθ1 : θ < 1)
    (hrow : ∀ e : E, ∑ e' : E, C e e' ≤ θ)
    (hrange : ∀ e e', 1 < dist e e' → C e e' = 0)
    (e : E) (S : Finset E) :
    0 < -Real.log θ ∧
    Summable (fun n : ℕ => ∑ e' ∈ S, (C ^ n) e e') ∧
    (∑ e' ∈ S, ∑' n : ℕ, (C ^ n) e e') = (∑' n : ℕ, ∑ e' ∈ S, (C ^ n) e e') ∧
    ∑' n : ℕ, ∑ e' ∈ S, (C ^ n) e e' ≤
      (1 / (1 - θ)) * Real.exp (-(-Real.log θ) * (distSet dist e S : ℝ)) := by
  have hm_pos : 0 < -Real.log θ := neg_pos.mpr (Real.log_neg hθ_pos hθ1)
  have hθ0 : 0 ≤ θ := le_of_lt hθ_pos
  have hsum : Summable (fun n : ℕ => ∑ e' ∈ S, (C ^ n) e e') :=
    summable_matrix_pow_sum_subset hC hθ0 hθ1 hrow e S
  have hswap : (∑ e' ∈ S, ∑' n : ℕ, (C ^ n) e e') = ∑' n : ℕ, ∑ e' ∈ S, (C ^ n) e e' :=
    (Summable.tsum_finsetSum fun e' _ => summable_matrix_pow_entry hC hθ0 hθ1 hrow e e').symm
  have hbound := neumann_resolvent_sum_subset_le dist hdist_self hdist_tri hC hθ0 hθ1 hrow hrange e S
  rw [pow_div_one_sub_eq_exp hθ_pos] at hbound
  exact ⟨hm_pos, hsum, hswap, hbound⟩

end DobrushinNeumannResolvent

-- ============================================================================
-- Section 2: Direct Instantiation on the 4D SU(2) Wilson Lattice
--            (`θ(β) = 18 * Real.tanh β < 1`, `m_lat(β) = -log(18 * tanh β) > 0`)
-- ============================================================================

section Wilson4DSU2Instantiation

/-- Range-1 plaquette-step link distance on the 4D hypercubic lattice `ℤ⁴`:
    `wilsonLinkDist ℓ₁ ℓ₂ = ⌈siteL1Dist ℓ₁.1 ℓ₂.1 / 2⌉ = (siteL1Dist ℓ₁.1 ℓ₂.1 + 1) / 2`.
    Every pair of plaquette-adjacent links (`ℓ₂ ∈ neighborsOfLink ℓ₁`) satisfies
    `siteL1Dist ℓ₁.1 ℓ₂.1 ≤ 2` and therefore `wilsonLinkDist ℓ₁ ℓ₂ ≤ 1`. -/
def wilsonLinkDist (ℓ₁ ℓ₂ : Link4D) : ℕ :=
  (siteL1Dist ℓ₁.1 ℓ₂.1 + 1) / 2

lemma wilsonLinkDist_self (ℓ : Link4D) : wilsonLinkDist ℓ ℓ = 0 := by
  simp [wilsonLinkDist, siteL1Dist_self]

lemma wilsonLinkDist_symm (ℓ₁ ℓ₂ : Link4D) : wilsonLinkDist ℓ₁ ℓ₂ = wilsonLinkDist ℓ₂ ℓ₁ := by
  simp [wilsonLinkDist, siteL1Dist_symm]

lemma wilsonLinkDist_triangle (ℓ₁ ℓ₂ ℓ₃ : Link4D) :
    wilsonLinkDist ℓ₁ ℓ₃ ≤ wilsonLinkDist ℓ₁ ℓ₂ + wilsonLinkDist ℓ₂ ℓ₃ := by
  unfold wilsonLinkDist
  have htri := siteL1Dist_triangle ℓ₁.1 ℓ₂.1 ℓ₃.1
  omega

/-- Every plaquette-neighbor pair on `ℤ⁴` lies within `wilsonLinkDist ≤ 1`. -/
lemma wilsonLinkDist_le_one_of_mem_neighborsOfLink {ℓ₁ ℓ₂ : Link4D}
    (hmem : ℓ₂ ∈ neighborsOfLink ℓ₁) :
    wilsonLinkDist ℓ₁ ℓ₂ ≤ 1 := by
  unfold wilsonLinkDist
  have hle := siteL1Dist_le_two_of_mem_neighborsOfLink hmem
  omega

/-- The derived 4D `SU(2)` Wilson Dobrushin matrix `wilsonDobrushinMatrix Λ β` has
    exact range `1` with respect to `wilsonLinkDist`. -/
lemma wilsonDobrushinMatrix_finite_range_one {N : ℕ} (Λ : Fin N → Link4D) (β : ℝ)
    (i j : Fin N) (hgt : 1 < wilsonLinkDist (Λ i) (Λ j)) :
    wilsonDobrushinMatrix Λ β i j = 0 := by
  unfold wilsonDobrushinMatrix
  split_ifs with hmem
  · exfalso
    have hle := wilsonLinkDist_le_one_of_mem_neighborsOfLink hmem
    omega
  · rfl

/-- Volume-uniform 4D `SU(2)` Wilson strong-coupling lattice mass:
    `wilsonLatticeMass β = -Real.log (18 * Real.tanh β)`. -/
noncomputable def wilsonLatticeMass (β : ℝ) : ℝ :=
  -Real.log (18 * Real.tanh β)

private lemma tanh_pos_of_pos {β : ℝ} (hβ : 0 < β) : 0 < Real.tanh β :=
  MathIR.RealTanh.tanh_pos hβ

/-- Strict positivity of the volume-uniform 4D `SU(2)` Wilson lattice mass
    for every `0 < β` with `18 * Real.tanh β < 1` (in particular `0 < β < 1 / 18`). -/
theorem wilsonLatticeMass_pos {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : 18 * Real.tanh β < 1) :
    0 < wilsonLatticeMass β := by
  unfold wilsonLatticeMass
  have hθ_pos : 0 < 18 * Real.tanh β := mul_pos (by norm_num) (tanh_pos_of_pos hβ_pos)
  exact neg_pos.mpr (Real.log_neg hθ_pos hβ_lt)

/-- Equivalence with the `log(1 / θ)` mass formula in `WilsonUniformMixingAndRGBlocking`. -/
lemma wilsonLatticeMass_eq_log_inv (β : ℝ) :
    wilsonLatticeMass β = Real.log (1 / (18 * Real.tanh β)) := by
  unfold wilsonLatticeMass
  rw [one_div, Real.log_inv]

/-- **Priority C Headline Theorem 1 — Exact Volume-Uniform Infinite Neumann Resolvent
    Exponential Decay on the 4D `SU(2)` Wilson Lattice:**
    For ALL `0 < β` with `18 * Real.tanh β < 1`, ANY finite sublattice
    `Λ : Fin N → Link4D` (`Function.Injective Λ`), ANY link `i : Fin N`, and ANY
    target support `S : Finset (Fin N)`:
    1. `wilsonLatticeMass β = -Real.log (18 * Real.tanh β) > 0` (independent of `N`),
    2. `Summable (fun n : ℕ => ∑ j ∈ S, (wilsonDobrushinMatrix Λ β ^ n) i j)`,
    3. `∑' n : ℕ, ∑ j ∈ S, (wilsonDobrushinMatrix Λ β ^ n) i j`
       `= ∑ j ∈ S, ∑' n : ℕ, (wilsonDobrushinMatrix Λ β ^ n) i j`
       `≤ (1 / (1 - 18 * Real.tanh β)) * Real.exp (-wilsonLatticeMass β * d(i, S))`. -/
theorem wilson_4d_su2_neumann_resolvent_exp_decay {N : ℕ}
    {Λ : Fin N → Link4D} (hΛ : Function.Injective Λ)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : 18 * Real.tanh β < 1)
    (i : Fin N) (S : Finset (Fin N)) :
    0 < wilsonLatticeMass β ∧
    Summable (fun n : ℕ => ∑ j ∈ S, (wilsonDobrushinMatrix Λ β ^ n) i j) ∧
    (∑ j ∈ S, ∑' n : ℕ, (wilsonDobrushinMatrix Λ β ^ n) i j) =
      (∑' n : ℕ, ∑ j ∈ S, (wilsonDobrushinMatrix Λ β ^ n) i j) ∧
    ∑' n : ℕ, ∑ j ∈ S, (wilsonDobrushinMatrix Λ β ^ n) i j ≤
      (1 / (1 - 18 * Real.tanh β)) *
        Real.exp (-wilsonLatticeMass β *
          (distSet (fun a b => wilsonLinkDist (Λ a) (Λ b)) i S : ℝ)) := by
  have hθ_pos : 0 < 18 * Real.tanh β := mul_pos (by norm_num) (tanh_pos_of_pos hβ_pos)
  exact neumann_resolvent_sum_subset_exp_decay
    (dist := fun a b => wilsonLinkDist (Λ a) (Λ b))
    (fun a => wilsonLinkDist_self (Λ a))
    (fun a b c => wilsonLinkDist_triangle (Λ a) (Λ b) (Λ c))
    (wilsonDobrushinMatrix_nonneg Λ (le_of_lt hβ_pos))
    hθ_pos hβ_lt
    (wilsonDobrushinMatrix_row_sum_le hΛ (le_of_lt hβ_pos))
    (wilsonDobrushinMatrix_finite_range_one Λ β)
    i S

/-- **Priority C Headline Theorem 2 — Volume-Uniform Connected-Correlation Exponential
    Decay for Local Gauge-Invariant Observables on the 4D `SU(2)` Wilson Lattice:**
    If local observables `F, G` have supports `S_F, S_G : Finset (Fin N)` with
    link oscillations `0 ≤ δ_F i` (`i ∈ S_F`) and `0 ≤ δ_G j ≤ M_G` (`j ∈ S_G`),
    and their connected correlation obeys the Dobrushin–Neumann resolvent bound
    `|CovFG| ≤ ∑ i ∈ S_F, ∑ j ∈ S_G, δ_F i * (∑' n, (wilsonDobrushinMatrix Λ β ^ n) i j) * δ_G j`,
    then uniformly in lattice volume `N = |Λ|`:
    `|CovFG| ≤ ((∑ i ∈ S_F, δ_F i) * M_G / (1 - 18 * Real.tanh β)) *`
    `           Real.exp (-wilsonLatticeMass β * distSets(S_F, S_G))`. -/
theorem wilson_4d_su2_volume_uniform_connected_correlation_decay {N : ℕ}
    {Λ : Fin N → Link4D} (hΛ : Function.Injective Λ)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : 18 * Real.tanh β < 1)
    (S_F S_G : Finset (Fin N))
    {δ_F δ_G : Fin N → ℝ} {M_G : ℝ}
    (hδF : ∀ i ∈ S_F, 0 ≤ δ_F i)
    (hδG_le : ∀ j ∈ S_G, δ_G j ≤ M_G)
    (hMG_nn : 0 ≤ M_G)
    {CovFG : ℝ}
    (hcov : |CovFG| ≤ ∑ i ∈ S_F, ∑ j ∈ S_G,
      δ_F i * (∑' n : ℕ, (wilsonDobrushinMatrix Λ β ^ n) i j) * δ_G j) :
    |CovFG| ≤
      ((∑ i ∈ S_F, δ_F i) * M_G / (1 - 18 * Real.tanh β)) *
        Real.exp (-wilsonLatticeMass β *
          (distSets (fun a b => wilsonLinkDist (Λ a) (Λ b)) S_F S_G : ℝ)) := by
  set d_FG : ℕ := distSets (fun a b => wilsonLinkDist (Λ a) (Λ b)) S_F S_G
  set m : ℝ := wilsonLatticeMass β
  set ρ : ℝ := 18 * Real.tanh β
  have hm_pos : 0 < m := wilsonLatticeMass_pos hβ_pos hβ_lt
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hβ_lt
  have hinner : ∀ i ∈ S_F,
      ∑ j ∈ S_G, δ_F i * (∑' n : ℕ, (wilsonDobrushinMatrix Λ β ^ n) i j) * δ_G j ≤
      δ_F i * M_G * ((1 / (1 - ρ)) * Real.exp (-m * (d_FG : ℝ))) := by
    intro i hi
    have hres := wilson_4d_su2_neumann_resolvent_exp_decay hΛ hβ_pos hβ_lt i S_G
    have htsum_nn : ∀ j : Fin N, 0 ≤ ∑' n : ℕ, (wilsonDobrushinMatrix Λ β ^ n) i j :=
      fun j => tsum_nonneg fun n =>
        matrix_pow_nonneg (wilsonDobrushinMatrix_nonneg Λ (le_of_lt hβ_pos)) n i j
    have hd_le : d_FG ≤ distSet (fun a b => wilsonLinkDist (Λ a) (Λ b)) i S_G :=
      distSets_le_distSet hi
    have hd_leR : (d_FG : ℝ) ≤ (distSet (fun a b => wilsonLinkDist (Λ a) (Λ b)) i S_G : ℝ) := by
      exact_mod_cast hd_le
    have hexp_le :
        Real.exp (-m * (distSet (fun a b => wilsonLinkDist (Λ a) (Λ b)) i S_G : ℝ)) ≤
        Real.exp (-m * (d_FG : ℝ)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hsum_le :
        ∑ j ∈ S_G, ∑' n : ℕ, (wilsonDobrushinMatrix Λ β ^ n) i j ≤
        (1 / (1 - ρ)) * Real.exp (-m * (d_FG : ℝ)) := by
      rw [hres.2.2.1]
      exact le_trans hres.2.2.2
        (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    calc
      ∑ j ∈ S_G, δ_F i * (∑' n : ℕ, (wilsonDobrushinMatrix Λ β ^ n) i j) * δ_G j
          ≤ ∑ j ∈ S_G, δ_F i * (∑' n : ℕ, (wilsonDobrushinMatrix Λ β ^ n) i j) * M_G := by
            refine Finset.sum_le_sum fun j hj => ?_
            exact mul_le_mul_of_nonneg_left (hδG_le j hj)
              (mul_nonneg (hδF i hi) (htsum_nn j))
      _ = δ_F i * M_G * ∑ j ∈ S_G, ∑' n : ℕ, (wilsonDobrushinMatrix Λ β ^ n) i j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ δ_F i * M_G * ((1 / (1 - ρ)) * Real.exp (-m * (d_FG : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (hδF i hi) hMG_nn)
  calc
    |CovFG| ≤ ∑ i ∈ S_F, ∑ j ∈ S_G,
        δ_F i * (∑' n : ℕ, (wilsonDobrushinMatrix Λ β ^ n) i j) * δ_G j := hcov
    _ ≤ ∑ i ∈ S_F, δ_F i * M_G * ((1 / (1 - ρ)) * Real.exp (-m * (d_FG : ℝ))) :=
          Finset.sum_le_sum hinner
    _ = ((∑ i ∈ S_F, δ_F i) * M_G / (1 - ρ)) * Real.exp (-m * (d_FG : ℝ)) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          ring

end Wilson4DSU2Instantiation

-- ============================================================================
-- Section 3: Constructive Infinite-Volume Thermodynamic Limit Subsequence
--            (Tychonoff / Diagonal Compactness & Inheritance of Physical Axioms)
-- ============================================================================

section InfiniteVolumeThermodynamicLimit

/-- **Priority E Headline Theorem 1 — Constructive Infinite-Volume Subsequence
    Extraction (Tychonoff / Diagonal Compactness):**
    For any sequence of finite-volume expectations `E : ℕ → ℕ → ℝ` on a countable
    algebra of observables bounded uniformly in volume by `|E n k| ≤ B k`,
    compactness of `Π k : ℕ, Set.Icc (-B k) (B k)` (`isCompact_univ_pi`) and
    sequential compactness of `ℕ → ℝ` (`IsCompact.tendsto_subseq`) yield a
    strictly increasing subsequence `φ : ℕ → ℕ` and an infinite-volume limiting
    expectation functional `E_inf : ℕ → ℝ` such that:
    - `∀ k : ℕ, |E_inf k| ≤ B k`, and
    - `∀ k : ℕ, Tendsto (fun n => E (φ n) k) atTop (𝓝 (E_inf k))`. -/
theorem infinite_volume_subsequence_exists
    (B : ℕ → ℝ) (E : ℕ → ℕ → ℝ)
    (hE_bdd : ∀ n k : ℕ, |E n k| ≤ B k) :
    ∃ (E_inf : ℕ → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ k : ℕ, |E_inf k| ≤ B k) ∧
      (∀ k : ℕ, Tendsto (fun n => E (φ n) k) atTop (𝓝 (E_inf k))) := by
  let K : Set (ℕ → ℝ) := Set.univ.pi fun k : ℕ => Set.Icc (-B k) (B k)
  have hK_compact : IsCompact K :=
    isCompact_univ_pi fun k => isCompact_Icc
  have hE_mem : ∀ n : ℕ, E n ∈ K := by
    intro n k _
    exact abs_le.mp (hE_bdd n k)
  rcases hK_compact.tendsto_subseq hE_mem with ⟨E_inf, hEinf_mem, φ, hφ_mono, hφ_lim⟩
  refine ⟨E_inf, φ, hφ_mono, ?_, ?_⟩
  · intro k
    exact abs_le.mpr (hEinf_mem k (Set.mem_univ k))
  · exact tendsto_pi_nhds.mp hφ_lim

/-- **Inheritance of Normalization (`E_inf(1) = 1`):**
    If finite-volume expectations normalize the unit observable `k_one` eventually,
    then the infinite-volume limit satisfies `E_inf k_one = 1`. -/
theorem limit_normalization {E : ℕ → ℕ → ℝ} {E_inf : ℕ → ℝ} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hlim : ∀ k : ℕ, Tendsto (fun n => E (φ n) k) atTop (𝓝 (E_inf k)))
    {k_one : ℕ} (hnorm : ∀ᶠ n in atTop, E n k_one = 1) :
    E_inf k_one = 1 := by
  have hev : ∀ᶠ n in atTop, E (φ n) k_one = 1 :=
    hφ.tendsto_atTop.eventually hnorm
  have h1 : Tendsto (fun n => E (φ n) k_one) atTop (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  exact tendsto_nhds_unique (hlim k_one) h1

/-- **Inheritance of Linearity (`E_inf(a·O₁ + b·O₂) = a·E_inf(O₁) + b·E_inf(O₂)`):**
    Every linear relation among observables holding eventually in finite volume
    holds identically in the infinite-volume limit `E_inf`. -/
theorem limit_linearity {E : ℕ → ℕ → ℝ} {E_inf : ℕ → ℝ} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hlim : ∀ k : ℕ, Tendsto (fun n => E (φ n) k) atTop (𝓝 (E_inf k)))
    {k_lin k₁ k₂ : ℕ} {a b : ℝ}
    (hlin : ∀ᶠ n in atTop, E n k_lin = a * E n k₁ + b * E n k₂) :
    E_inf k_lin = a * E_inf k₁ + b * E_inf k₂ := by
  have hev : ∀ᶠ n in atTop, E (φ n) k_lin = a * E (φ n) k₁ + b * E (φ n) k₂ :=
    hφ.tendsto_atTop.eventually hlin
  have hrhs : Tendsto (fun n => a * E (φ n) k₁ + b * E (φ n) k₂) atTop
      (𝓝 (a * E_inf k₁ + b * E_inf k₂)) :=
    ((hlim k₁).const_mul a).add ((hlim k₂).const_mul b)
  have hlhs : Tendsto (fun n => E (φ n) k_lin) atTop (𝓝 (a * E_inf k₁ + b * E_inf k₂)) :=
    hrhs.congr' (hev.mono fun _ h => h.symm)
  exact tendsto_nhds_unique (hlim k_lin) hlhs

/-- **Inheritance of Positivity (`O ≥ 0 ⇒ E_inf(O) ≥ 0`):**
    Any observable with eventually nonnegative finite-volume expectation has
    nonnegative infinite-volume expectation `0 ≤ E_inf k`. -/
theorem limit_positivity {E : ℕ → ℕ → ℝ} {E_inf : ℕ → ℝ} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hlim : ∀ k : ℕ, Tendsto (fun n => E (φ n) k) atTop (𝓝 (E_inf k)))
    {k : ℕ} (hpos : ∀ᶠ n in atTop, 0 ≤ E n k) :
    0 ≤ E_inf k :=
  ge_of_tendsto (hlim k) (hφ.tendsto_atTop.eventually hpos)

/-- **Inheritance of Gauge Invariance (`E_inf(g · O) = E_inf(O)`):**
    If two observables agree in expectation for all sufficiently large volumes,
    they have equal infinite-volume expectation. -/
theorem limit_gauge_invariance {E : ℕ → ℕ → ℝ} {E_inf : ℕ → ℝ} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hlim : ∀ k : ℕ, Tendsto (fun n => E (φ n) k) atTop (𝓝 (E_inf k)))
    {k k_g : ℕ} (hgauge : ∀ᶠ n in atTop, E n k_g = E n k) :
    E_inf k_g = E_inf k := by
  have hev : ∀ᶠ n in atTop, E (φ n) k_g = E (φ n) k :=
    hφ.tendsto_atTop.eventually hgauge
  have h1 : Tendsto (fun n => E (φ n) k_g) atTop (𝓝 (E_inf k)) :=
    (hlim k).congr' (hev.mono fun _ h => h.symm)
  exact tendsto_nhds_unique (hlim k_g) h1

/-- **Inheritance of Osterwalder–Schrader Reflection Positivity (Single Observable):**
    If `0 ≤ E_n(θ(F) · F)` eventually in finite volume, then `0 ≤ E_inf(θ(F) · F)`. -/
theorem limit_os_reflection_positivity {E : ℕ → ℕ → ℝ} {E_inf : ℕ → ℝ} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hlim : ∀ k : ℕ, Tendsto (fun n => E (φ n) k) atTop (𝓝 (E_inf k)))
    {k_OS : ℕ} (hOS : ∀ᶠ n in atTop, 0 ≤ E n k_OS) :
    0 ≤ E_inf k_OS :=
  limit_positivity hφ hlim hOS

/-- **Inheritance of Osterwalder–Schrader Reflection Positivity (Full Bilinear
    Gram-Matrix Form):**
    If finite linear combinations `∑ i ∈ s, c i • F_i` satisfy finite-volume OS
    reflection positivity `0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * E n (osProd i j)`
    eventually, then the infinite-volume limit `E_inf` satisfies the exact same
    positive-semidefinite OS Gram inequality. -/
theorem limit_os_gram_reflection_positivity {ι : Type*}
    {E : ℕ → ℕ → ℝ} {E_inf : ℕ → ℝ} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hlim : ∀ k : ℕ, Tendsto (fun n => E (φ n) k) atTop (𝓝 (E_inf k)))
    (s : Finset ι) (c : ι → ℝ) (osProd : ι → ι → ℕ)
    (hOS : ∀ᶠ n in atTop, 0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * E n (osProd i j)) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * E_inf (osProd i j) := by
  have hgram_lim :
      Tendsto (fun n => ∑ i ∈ s, ∑ j ∈ s, c i * c j * E (φ n) (osProd i j)) atTop
        (𝓝 (∑ i ∈ s, ∑ j ∈ s, c i * c j * E_inf (osProd i j))) := by
    refine tendsto_finsetSum s fun i _ => ?_
    refine tendsto_finsetSum s fun j _ => ?_
    exact (hlim (osProd i j)).const_mul (c i * c j)
  exact ge_of_tendsto hgram_lim (hφ.tendsto_atTop.eventually hOS)

/-- **Inheritance of Strictly Positive Infinite-Volume Exponential
    Connected-Correlation Decay:**
    If finite-volume connected correlations obey a volume-uniform exponential
    bound `|E n k_FG - E n k_F * E n k_G| ≤ C_FG * Real.exp (-m * d)` eventually
    in volume `n`, then the infinite-volume limit `E_inf` obeys the exact same
    exponential decay bound `|E_inf k_FG - E_inf k_F * E_inf k_G| ≤ C_FG * Real.exp (-m * d)`. -/
theorem limit_connected_correlation_exp_decay
    {E : ℕ → ℕ → ℝ} {E_inf : ℕ → ℝ} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hlim : ∀ k : ℕ, Tendsto (fun n => E (φ n) k) atTop (𝓝 (E_inf k)))
    {k_F k_G k_FG : ℕ} {C_FG m d : ℝ}
    (hdecay : ∀ᶠ n in atTop, |E n k_FG - E n k_F * E n k_G| ≤ C_FG * Real.exp (-m * d)) :
    |E_inf k_FG - E_inf k_F * E_inf k_G| ≤ C_FG * Real.exp (-m * d) := by
  have hcov_lim :
      Tendsto (fun n => |E (φ n) k_FG - E (φ n) k_F * E (φ n) k_G|) atTop
        (𝓝 |E_inf k_FG - E_inf k_F * E_inf k_G|) :=
    ((hlim k_FG).sub ((hlim k_F).mul (hlim k_G))).abs
  exact le_of_tendsto hcov_lim (hφ.tendsto_atTop.eventually hdecay)

/-- **End-to-End Constructive Infinite-Volume 4D `SU(2)` Wilson Limit Theorem
    (Priorities C & E Combined):**
    Given:
    - Strong-coupling 4D `SU(2)` Wilson parameter `0 < β` with `18 * Real.tanh β < 1`,
    - A countable algebra of bounded local gauge-invariant observables indexed by `ℕ`
      with uniform bounds `|E n k| ≤ B k` along a sequence of finite volumes `Λ_n`,
    - Finite-volume normalization (`k_one`), linearity relations `linRel`, positivity
      predicate `isNonneg`, gauge-equivalence pairs `gaugeEq`, OS reflection-positivity
      pairings `osProd`, and for every separated observable pair `(k_F, k_G, k_FG)`
      at distance `d_FG : ℕ` with oscillation prefactor `C_FG` the volume-uniform
      4D `SU(2)` Wilson Dobrushin connected-correlation bound with mass
      `m_lat(β) = wilsonLatticeMass β = -Real.log (18 * Real.tanh β) > 0`,
    there exists a strictly increasing subsequence `φ : ℕ → ℕ` and an
    **infinite-volume expectation functional** `E_inf : ℕ → ℝ` satisfying:
    1. Pointwise convergence `E (φ n) k → E_inf k` and uniform bounds `|E_inf k| ≤ B k`,
    2. Normalization `E_inf k_one = 1`, linearity, positivity, and gauge invariance,
    3. Osterwalder–Schrader reflection positivity (full bilinear Gram-matrix form),
    4. Strictly positive infinite-volume lattice mass `0 < wilsonLatticeMass β` and
       infinite-volume exponential connected-correlation decay
       `|E_inf k_FG - E_inf k_F * E_inf k_G| ≤ C_FG * Real.exp (-wilsonLatticeMass β * d_FG)`. -/
theorem su2_wilson_infinite_volume_limit_with_os_and_exp_decay
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : 18 * Real.tanh β < 1)
    (B : ℕ → ℝ) (E : ℕ → ℕ → ℝ)
    (hE_bdd : ∀ n k : ℕ, |E n k| ≤ B k)
    (k_one : ℕ) (hnorm : ∀ᶠ n in atTop, E n k_one = 1)
    (isNonneg : ℕ → Prop)
    (hpos : ∀ k, isNonneg k → ∀ᶠ n in atTop, 0 ≤ E n k)
    (gaugeEq : ℕ → ℕ → Prop)
    (hgauge : ∀ k k_g, gaugeEq k k_g → ∀ᶠ n in atTop, E n k_g = E n k)
    (linRel : ℕ → ℕ → ℕ → ℝ → ℝ → Prop)
    (hlin : ∀ k_lin k₁ k₂ a b, linRel k_lin k₁ k₂ a b →
      ∀ᶠ n in atTop, E n k_lin = a * E n k₁ + b * E n k₂)
    (osProd : ℕ → ℕ → ℕ)
    (hOS : ∀ (s : Finset ℕ) (c : ℕ → ℝ),
      ∀ᶠ n in atTop, 0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * E n (osProd i j))
    (corrSpec : ℕ → ℕ → ℕ → ℝ → ℕ → Prop)
    (hcorr : ∀ k_F k_G k_FG C_FG d_FG, corrSpec k_F k_G k_FG C_FG d_FG →
      ∀ᶠ n in atTop,
        |E n k_FG - E n k_F * E n k_G| ≤
          C_FG * Real.exp (-wilsonLatticeMass β * (d_FG : ℝ))) :
    0 < wilsonLatticeMass β ∧
    ∃ (E_inf : ℕ → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ k : ℕ, |E_inf k| ≤ B k) ∧
      (∀ k : ℕ, Tendsto (fun n => E (φ n) k) atTop (𝓝 (E_inf k))) ∧
      E_inf k_one = 1 ∧
      (∀ k, isNonneg k → 0 ≤ E_inf k) ∧
      (∀ k k_g, gaugeEq k k_g → E_inf k_g = E_inf k) ∧
      (∀ k_lin k₁ k₂ a b, linRel k_lin k₁ k₂ a b →
        E_inf k_lin = a * E_inf k₁ + b * E_inf k₂) ∧
      (∀ (s : Finset ℕ) (c : ℕ → ℝ),
        0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * E_inf (osProd i j)) ∧
      (∀ k_F k_G k_FG C_FG d_FG, corrSpec k_F k_G k_FG C_FG d_FG →
        |E_inf k_FG - E_inf k_F * E_inf k_G| ≤
          C_FG * Real.exp (-wilsonLatticeMass β * (d_FG : ℝ))) := by
  refine ⟨wilsonLatticeMass_pos hβ_pos hβ_lt, ?_⟩
  rcases infinite_volume_subsequence_exists B E hE_bdd with ⟨E_inf, φ, hφ, hbdd, hlim⟩
  exact ⟨E_inf, φ, hφ, hbdd, hlim,
    limit_normalization hφ hlim hnorm,
    fun k hk => limit_positivity hφ hlim (hpos k hk),
    fun k k_g hkg => limit_gauge_invariance hφ hlim (hgauge k k_g hkg),
    fun k_lin k₁ k₂ a b hr => limit_linearity hφ hlim (hlin k_lin k₁ k₂ a b hr),
    fun s c => limit_os_gram_reflection_positivity hφ hlim s c osProd (hOS s c),
    fun k_F k_G k_FG C_FG d_FG hs =>
      limit_connected_correlation_exp_decay hφ hlim (hcorr k_F k_G k_FG C_FG d_FG hs)⟩

end InfiniteVolumeThermodynamicLimit

-- ============================================================================
-- Axiom Audits (Standard Lean Axioms Only)
-- ============================================================================

#print axioms finite_propagation_pow_eq_zero
#print axioms neumann_resolvent_sum_subset_le
#print axioms neumann_resolvent_sum_subset_exp_decay
#print axioms wilson_4d_su2_neumann_resolvent_exp_decay
#print axioms wilson_4d_su2_volume_uniform_connected_correlation_decay
#print axioms infinite_volume_subsequence_exists
#print axioms limit_os_gram_reflection_positivity
#print axioms limit_connected_correlation_exp_decay
#print axioms su2_wilson_infinite_volume_limit_with_os_and_exp_decay

end MathIR.YM.SU2InfiniteVolumeLimitAndExpDecay
