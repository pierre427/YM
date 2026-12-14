/-
  MathIR/YM/SU2GaugeCovariantBlockingRG.lean
  ------------------------------------------
  Concrete Gauge-Covariant `SU(2) ≅ S³` Blocking Maps, Exact Continuous `SU(2)`
  Character-Expansion Decimation Contraction, and Scale-Dependent Banach RG
  Recursion Plugged into `BalabanSmallLargeFieldRGBridge`
  (`leanprover/lean4:v4.32.0`, targeted `Mathlib.<Submodule>` imports only,
  `scope: "exploratory_research"`).

  Advances Priority D (Sections 8 & 12 of `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md`):

  1. **Concrete Gauge-Covariant `SU(2) ≅ S³` Blocking Maps (`blockPath`, `blockStapleAvg`):**
     - Represents `SU(2) ≅ S³` concretely as unit real quaternions
       `S3 := { val : Quaternion ℝ // val.normSq = 1 }` with an explicit `Group S3`
       instance (`mul`, `one`, `inv := star`).
     - Defines the 2-link path product `blockPath u v := u * v` and proves exact
       local gauge covariance (`blockPath_gauge_covariant`):
       `blockPath (g0 * u * g1⁻¹) (g1 * v * g2⁻¹) = g0 * blockPath u v * g2⁻¹`.
     - Defines the Balaban-style weighted staple-averaged blocking map
       `blockStapleSum w0 u v w staples := w0 • (u.val * v.val) + ∑ i, w i • (staples i).val`
       and its `S³`-normalized projection `blockStapleAvg`, and proves:
       * Exact gauge covariance of the unnormalized quaternion sum
         (`blockStapleSum_gauge_covariant`),
       * Exact gauge invariance of the Euclidean norm `qNorm q := Real.sqrt q.normSq`
         (`qNorm_gauge_invariant`, `blockStapleSum_qNorm_gauge_invariant`),
       * Gauge invariance of the non-vanishing locus (`blockStapleSum_gauge_ne_zero`),
       * Exact gauge covariance of the normalized `S³` block link
         (`blockStapleAvg_gauge_covariant`):
         `blockStapleAvg w0 (g0 * u * g1⁻¹) (g1 * v * g2⁻¹) w (fun i => g0 * staples i * g2⁻¹) h' = g0 * blockStapleAvg w0 u v w staples h * g2⁻¹`.

  2. **Exact Continuous `SU(2)` Character-Expansion Decimation Contraction:**
     - Builds directly on `MathIR.YM.SU2WeylCharacter.wilsonCharRatio β n`
       (`|wilsonCharRatio β n| < 1` for all `β : ℝ, n ≥ 1` and
       `|wilsonCharRatio β n| ≤ exp β - 1` for `0 ≤ β`).
     - Defines single-step `L × L` Migdal–Kadanoff / 2D-plaquette decimation
       `decimateRatio L u := u ^ (L ^ 2)` and iterated `k`-scale decimation
       `rgCharRatio β n k := (wilsonCharRatio β n) ^ (4 ^ k)`.
     - Proves strict per-scale contraction directly from `abs_wilsonCharRatio_lt_one`:
       * Derived scale-dependent contraction factor `rgContractionFactor β n k := |wilsonCharRatio β n| ^ (3 * 4 ^ k) < 1`
         with `|rgCharRatio β n (k + 1)| = rgContractionFactor β n k * |rgCharRatio β n k|`,
       * Uniform contraction bound `|rgCharRatio β n (k + 1)| = |rgCharRatio β n k| ^ 4 ≤ |wilsonCharRatio β n| ^ 3 * |rgCharRatio β n k|`,
       * Strict decay `< |rgCharRatio β n k|` whenever `wilsonCharRatio β n ≠ 0`,
       * Super-exponential convergence to the trivial high-temperature fixed point
         `Tendsto (fun k => rgCharRatio β n k) atTop (𝓝 0)` for ALL `β : ℝ` and ALL `n ≥ 1`,
       * Exact derived KP-domain invariance (`rgCharRatio_kp_domain_invariance`): for
         `0 < K` and `0 ≤ β ≤ log (1 + 1 / (2 * K))`, at EVERY RG scale `k`,
         `K * |rgCharRatio β n k| ≤ 1 / 2` and
         `K * |rgCharRatio β n k| ≤ (1 / 2) ^ (4 ^ k) / K ^ (4 ^ k - 1)`.

  3. **Scale-Dependent Banach Contraction Recursion & Plug-In to `BalabanSmallLargeFieldRGBridge`:**
     - Proves the general quantitative RG remainder recursion (`rg_recursion_le_geom_sum`,
       `rg_recursion_uniform_bound`, `rg_recursion_tendsto_zero`) and its scale-dependent
       form (`rg_scale_dep_recursion_uniform_and_tendsto_zero`): if `0 ≤ R k`,
       `R (k + 1) ≤ q k * R k + ε k` with `0 ≤ q k ≤ q̄ < 1` and `Summable ε` (`0 ≤ ε k`),
       then `∀ k, R k ≤ q̄ ^ k * R 0 + ∑' j, ε j` and `Tendsto R atTop (𝓝 0)`.
     - Instantiates this directly with the derived `SU(2)` decimation contraction
       `q = |wilsonCharRatio β n| ^ 3 < 1`, `balabanErr C_pert C_lf c (ymBeta0 2) g₀Sq`,
       and `suN_balaban_continuum_mass_gap_survival` for `N = 2`
       (`su2_balaban_rg_remainder_uniform_and_vanishing`,
       `su2_decimation_balaban_coupled_rg_survival`).

  `what_it_does_not_establish`:
  - Does NOT construct the full 4D hypercubic multi-plaquette pushforward measure
    `μ^{(k+1)} = B_{k*} μ^{(k)}` of the 4D `SU(2)` Wilson measure under `blockStapleAvg`,
    or prove that the exact 4D `SU(2)` Wilson effective action obeys the 2D / Migdal–Kadanoff
    character decimation law `u ↦ u ^ 4` without bond-moving approximation errors.
  - Does NOT derive the Banach-space irrelevant-sector recursion
    `R (k + 1) ≤ q * R k + balabanErr ... k` or the per-step mass-gap inequality
    `(1 - ε k) * m k ≤ m (k + 1)` from the interacting 4D `SU(2)` Wilson measure;
    those inequalities remain explicit hypotheses of Section 3.
  - Does NOT verify `src/mlx2/` inference runtime code (`scope: "exploratory_research"`).
-/

import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MathIR.YM.SU2WeylCharacterBridge
import MathIR.YM.BalabanSmallLargeFieldRGBridge

open scoped BigOperators
open Filter Topology
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.BalabanSmallLargeFieldRG

namespace MathIR.YM.SU2GaugeCovariantBlockingRG

-- ============================================================================
-- Section 1: Concrete Gauge-Covariant SU(2) ≅ S³ Blocking Maps
-- ============================================================================

/-- Concrete realization of `SU(2) ≅ S³` as unit real quaternions
    `{ q ∈ ℍ[ℝ] | normSq q = 1 }`. -/
@[ext]
structure S3 where
  val : Quaternion ℝ
  normSq_eq_one : val.normSq = 1

namespace S3

lemma normSq_mul_val (u v : S3) : (u.val * v.val).normSq = 1 := by
  rw [map_mul, u.normSq_eq_one, v.normSq_eq_one, one_mul]

lemma normSq_star_val (u : S3) : (star u.val).normSq = 1 := by
  rw [Quaternion.normSq_star, u.normSq_eq_one]

noncomputable instance : Group S3 where
  mul u v := ⟨u.val * v.val, normSq_mul_val u v⟩
  one := ⟨1, by simp⟩
  inv u := ⟨star u.val, normSq_star_val u⟩
  mul_assoc a b c := by
    ext : 1
    exact mul_assoc a.val b.val c.val
  one_mul a := by
    ext : 1
    exact one_mul a.val
  mul_one a := by
    ext : 1
    exact mul_one a.val
  inv_mul_cancel a := by
    ext : 1
    change star a.val * a.val = 1
    rw [Quaternion.star_mul_self, a.normSq_eq_one]
    simp

@[simp] lemma val_mul (u v : S3) : (u * v).val = u.val * v.val := rfl
@[simp] lemma val_one : (1 : S3).val = 1 := rfl
@[simp] lemma val_inv (u : S3) : (u⁻¹).val = star u.val := rfl

end S3

/-- Euclidean norm on `ℍ[ℝ] ≅ ℝ⁴`: `qNorm q = √(normSq q)`. -/
noncomputable def qNorm (q : Quaternion ℝ) : ℝ :=
  Real.sqrt q.normSq

lemma normSq_nonneg (q : Quaternion ℝ) : 0 ≤ q.normSq :=
  Quaternion.normSq_nonneg

lemma normSq_pos_of_ne_zero {q : Quaternion ℝ} (hq : q ≠ 0) : 0 < q.normSq :=
  lt_of_le_of_ne (normSq_nonneg q) (Ne.symm (mt Quaternion.normSq_eq_zero.mp hq))

lemma qNorm_pos_of_ne_zero {q : Quaternion ℝ} (hq : q ≠ 0) : 0 < qNorm q :=
  Real.sqrt_pos.mpr (normSq_pos_of_ne_zero hq)

lemma qNorm_sq (q : Quaternion ℝ) : (qNorm q) ^ 2 = q.normSq :=
  Real.sq_sqrt (normSq_nonneg q)

/-- Exact gauge invariance of `normSq` under left-right `S³` conjugation `(g0, g2)`. -/
theorem normSq_gauge_invariant (g0 g2 : S3) (q : Quaternion ℝ) :
    (g0.val * q * g2⁻¹.val).normSq = q.normSq := by
  rw [map_mul, map_mul, g0.normSq_eq_one, g2⁻¹.normSq_eq_one, one_mul, mul_one]

/-- Exact gauge invariance of the Euclidean norm `qNorm` under `(g0, g2) ∈ S³ × S³`. -/
theorem qNorm_gauge_invariant (g0 g2 : S3) (q : Quaternion ℝ) :
    qNorm (g0.val * q * g2⁻¹.val) = qNorm q := by
  unfold qNorm
  rw [normSq_gauge_invariant]

/-- Non-vanishing of a quaternion is invariant under left-right `S³` gauge action. -/
theorem gauge_mul_ne_zero_iff (g0 g2 : S3) (q : Quaternion ℝ) :
    g0.val * q * g2⁻¹.val ≠ 0 ↔ q ≠ 0 := by
  constructor
  · intro h hq
    apply h
    simp [hq]
  · intro hq hzero
    have hns : (g0.val * q * g2⁻¹.val).normSq = 0 := by
      rw [hzero, map_zero]
    rw [normSq_gauge_invariant] at hns
    exact hq (Quaternion.normSq_eq_zero.mp hns)

/-- Project any nonzero quaternion `q ∈ ℍ[ℝ] \ {0}` radially onto `S³ ≅ SU(2)`. -/
noncomputable def normalizeS3 (q : Quaternion ℝ) (hq : q ≠ 0) : S3 :=
  ⟨(qNorm q)⁻¹ • q, by
    rw [Quaternion.normSq_smul, inv_pow, qNorm_sq]
    have hpos : 0 < q.normSq := normSq_pos_of_ne_zero hq
    field_simp [hpos.ne']⟩

private lemma q_smul_sandwich (c : ℝ) (x y z : Quaternion ℝ) :
    c • (x * y * z) = x * (c • y) * z := by
  ext <;> simp <;> ring

/-- Radial projection onto `S³` is strictly gauge-covariant under left-right `S³` action. -/
theorem normalizeS3_gauge_covariant (g0 g2 : S3) (q : Quaternion ℝ)
    (hq : q ≠ 0) (hq' : g0.val * q * g2⁻¹.val ≠ 0) :
    normalizeS3 (g0.val * q * g2⁻¹.val) hq' = g0 * normalizeS3 q hq * g2⁻¹ := by
  ext : 1
  change (qNorm (g0.val * q * g2⁻¹.val))⁻¹ • (g0.val * q * g2⁻¹.val) =
    g0.val * ((qNorm q)⁻¹ • q) * g2⁻¹.val
  rw [qNorm_gauge_invariant, q_smul_sandwich]

/-- Concrete 2-link axial path blocking map on `SU(2) ≅ S³`: `blockPath u v = u * v`. -/
noncomputable def blockPath (u v : S3) : S3 :=
  u * v

/-- **Exact Gauge Covariance of the 2-Link Path Blocking Map:**
    Under any local `SU(2)` gauge transformation `(g0, g1, g2) ∈ S³ × S³ × S³`,
    `blockPath (g0 * u * g1⁻¹) (g1 * v * g2⁻¹) = g0 * blockPath u v * g2⁻¹`. -/
theorem blockPath_gauge_covariant (g0 g1 g2 u v : S3) :
    blockPath (g0 * u * g1⁻¹) (g1 * v * g2⁻¹) = g0 * blockPath u v * g2⁻¹ := by
  unfold blockPath
  calc
    (g0 * u * g1⁻¹) * (g1 * v * g2⁻¹)
      = g0 * u * (g1⁻¹ * g1) * v * g2⁻¹ := by simp only [mul_assoc]
    _ = g0 * (u * v) * g2⁻¹ := by simp only [inv_mul_cancel, mul_one, mul_assoc]

/-- Unnormalized Balaban-style weighted staple average in `ℍ[ℝ]`:
    `w0 • (u * v) + ∑ i, w i • staples i`, where each `staples i ∈ S³` is a
    parallel 3-link staple connecting the start vertex of `u` to the end vertex of `v`. -/
noncomputable def blockStapleSum {k : ℕ} (w0 : ℝ) (u v : S3)
    (w : Fin k → ℝ) (staples : Fin k → S3) : Quaternion ℝ :=
  w0 • (u.val * v.val) + ∑ i : Fin k, w i • (staples i).val

/-- **Exact Gauge Covariance of the Unnormalized Balaban Staple Sum:**
    Under local `SU(2)` gauge transformations `(g0, g1, g2)`,
    `blockStapleSum w0 (g0 * u * g1⁻¹) (g1 * v * g2⁻¹) w (fun i => g0 * staples i * g2⁻¹)`
    equals `g0.val * blockStapleSum w0 u v w staples * g2⁻¹.val`. -/
theorem blockStapleSum_gauge_covariant {k : ℕ} (g0 g1 g2 : S3)
    (w0 : ℝ) (u v : S3) (w : Fin k → ℝ) (staples : Fin k → S3) :
    blockStapleSum w0 (g0 * u * g1⁻¹) (g1 * v * g2⁻¹) w (fun i => g0 * staples i * g2⁻¹) =
      g0.val * blockStapleSum w0 u v w staples * g2⁻¹.val := by
  unfold blockStapleSum
  have hpath : (g0 * u * g1⁻¹).val * (g1 * v * g2⁻¹).val = g0.val * (u.val * v.val) * g2⁻¹.val := by
    have h := congrArg S3.val (blockPath_gauge_covariant g0 g1 g2 u v)
    simpa [blockPath] using h
  rw [hpath, mul_add, add_mul, q_smul_sandwich]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [S3.val_mul]
  exact q_smul_sandwich (w i) g0.val (staples i).val g2⁻¹.val

/-- **Exact Gauge Invariance of the Staple-Sum Euclidean Norm:**
    The Euclidean norm `qNorm` of `blockStapleSum` is invariant under arbitrary
    local `SU(2)` gauge transformations `(g0, g1, g2)`. -/
theorem blockStapleSum_qNorm_gauge_invariant {k : ℕ} (g0 g1 g2 : S3)
    (w0 : ℝ) (u v : S3) (w : Fin k → ℝ) (staples : Fin k → S3) :
    qNorm (blockStapleSum w0 (g0 * u * g1⁻¹) (g1 * v * g2⁻¹) w
        (fun i => g0 * staples i * g2⁻¹)) =
      qNorm (blockStapleSum w0 u v w staples) := by
  rw [blockStapleSum_gauge_covariant, qNorm_gauge_invariant]

/-- Non-vanishing of `blockStapleSum` is preserved under any local `SU(2)` gauge transformation. -/
theorem blockStapleSum_gauge_ne_zero {k : ℕ} (g0 g1 g2 : S3)
    (w0 : ℝ) (u v : S3) (w : Fin k → ℝ) (staples : Fin k → S3)
    (h : blockStapleSum w0 u v w staples ≠ 0) :
    blockStapleSum w0 (g0 * u * g1⁻¹) (g1 * v * g2⁻¹) w (fun i => g0 * staples i * g2⁻¹) ≠ 0 := by
  rw [blockStapleSum_gauge_covariant]
  exact (gauge_mul_ne_zero_iff g0 g2 _).mpr h

/-- Concrete Balaban-style weighted staple-averaged blocking map `blockStapleAvg`,
    normalizing `blockStapleSum w0 u v w staples` radially onto `S³ ≅ SU(2)`. -/
noncomputable def blockStapleAvg {k : ℕ} (w0 : ℝ) (u v : S3)
    (w : Fin k → ℝ) (staples : Fin k → S3)
    (h : blockStapleSum w0 u v w staples ≠ 0) : S3 :=
  normalizeS3 (blockStapleSum w0 u v w staples) h

/-- **Exact Gauge Covariance of the Normalized `S³` Balaban Staple-Averaged Blocking Map:**
    For arbitrary local `SU(2)` gauge transformations `(g0, g1, g2)`,
    `blockStapleAvg w0 (g0 * u * g1⁻¹) (g1 * v * g2⁻¹) w (fun i => g0 * staples i * g2⁻¹) h'`
    equals `g0 * blockStapleAvg w0 u v w staples h * g2⁻¹`. -/
theorem blockStapleAvg_gauge_covariant {k : ℕ} (g0 g1 g2 : S3)
    (w0 : ℝ) (u v : S3) (w : Fin k → ℝ) (staples : Fin k → S3)
    (h : blockStapleSum w0 u v w staples ≠ 0)
    (h' : blockStapleSum w0 (g0 * u * g1⁻¹) (g1 * v * g2⁻¹) w
        (fun i => g0 * staples i * g2⁻¹) ≠ 0 :=
      blockStapleSum_gauge_ne_zero g0 g1 g2 w0 u v w staples h) :
    blockStapleAvg w0 (g0 * u * g1⁻¹) (g1 * v * g2⁻¹) w
        (fun i => g0 * staples i * g2⁻¹) h' =
      g0 * blockStapleAvg w0 u v w staples h * g2⁻¹ := by
  unfold blockStapleAvg
  have hcov := blockStapleSum_gauge_covariant g0 g1 g2 w0 u v w staples
  have hq' : g0.val * blockStapleSum w0 u v w staples * g2⁻¹.val ≠ 0 := by
    rwa [← hcov]
  calc
    normalizeS3
        (blockStapleSum w0 (g0 * u * g1⁻¹) (g1 * v * g2⁻¹) w
          (fun i => g0 * staples i * g2⁻¹)) h'
      = normalizeS3 (g0.val * blockStapleSum w0 u v w staples * g2⁻¹.val) hq' := by
          ext : 1
          simp [normalizeS3, hcov]
    _ = g0 * normalizeS3 (blockStapleSum w0 u v w staples) h * g2⁻¹ :=
          normalizeS3_gauge_covariant g0 g2 (blockStapleSum w0 u v w staples) h hq'

-- ============================================================================
-- Section 2: Exact Continuous SU(2) Character-Expansion Decimation Contraction
-- ============================================================================

/-- Single-step `L × L` Migdal–Kadanoff / 2D-plaquette decimation map on character ratios:
    `decimateRatio L u := u ^ (L ^ 2)` (for `L = 2`, `u ↦ u ^ 4`). -/
def decimateRatio (L : ℕ) (u : ℝ) : ℝ :=
  u ^ (L ^ 2)

/-- Iterated `k`-scale `2 × 2` decimation RG flow on the continuous `SU(2)` Wilson
    character ratio: `rgCharRatio β n k := (wilsonCharRatio β n) ^ (4 ^ k)`. -/
noncomputable def rgCharRatio (β : ℝ) (n k : ℕ) : ℝ :=
  (wilsonCharRatio β n) ^ (4 ^ k)

/-- Scale-dependent per-step `2 × 2` decimation contraction factor:
    `q_k = |wilsonCharRatio β n| ^ (3 * 4 ^ k)`. -/
noncomputable def rgContractionFactor (β : ℝ) (n k : ℕ) : ℝ :=
  |wilsonCharRatio β n| ^ (3 * 4 ^ k)

@[simp] theorem rgCharRatio_zero (β : ℝ) (n : ℕ) :
    rgCharRatio β n 0 = wilsonCharRatio β n := by
  simp [rgCharRatio]

theorem rgCharRatio_succ (β : ℝ) (n k : ℕ) :
    rgCharRatio β n (k + 1) = decimateRatio 2 (rgCharRatio β n k) := by
  unfold rgCharRatio decimateRatio
  rw [← pow_mul]
  congr 1

theorem abs_rgCharRatio_eq (β : ℝ) (n k : ℕ) :
    |rgCharRatio β n k| = |wilsonCharRatio β n| ^ (4 ^ k) := by
  unfold rgCharRatio
  rw [abs_pow]

theorem abs_rgCharRatio_succ_eq_pow_four (β : ℝ) (n k : ℕ) :
    |rgCharRatio β n (k + 1)| = |rgCharRatio β n k| ^ 4 := by
  rw [rgCharRatio_succ, decimateRatio, abs_pow]
  norm_num

/-- For every `β : ℝ`, every nontrivial irrep `n ≥ 1`, and every scale `k : ℕ`,
    `|rgCharRatio β n k| < 1`. -/
theorem abs_rgCharRatio_lt_one (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    |rgCharRatio β n k| < 1 := by
  rw [abs_rgCharRatio_eq]
  have hlt : |wilsonCharRatio β n| < 1 := abs_wilsonCharRatio_lt_one β hn
  have hpos : 0 < 4 ^ k := pow_pos (by norm_num) k
  exact pow_lt_one₀ (abs_nonneg _) hlt hpos.ne'

/-- Exact scale-dependent contraction factor identity:
    `|rgCharRatio β n (k + 1)| = rgContractionFactor β n k * |rgCharRatio β n k|`. -/
theorem abs_rgCharRatio_succ_eq_contraction (β : ℝ) (n k : ℕ) :
    |rgCharRatio β n (k + 1)| = rgContractionFactor β n k * |rgCharRatio β n k| := by
  rw [abs_rgCharRatio_eq, abs_rgCharRatio_eq, rgContractionFactor, ← pow_add]
  congr 1
  ring

/-- The derived scale-dependent contraction factor satisfies `0 ≤ q_k < 1`
    and `q_k ≤ |wilsonCharRatio β n| ^ 3 < 1` for every `β : ℝ`, `n ≥ 1`, `k : ℕ`. -/
theorem rgContractionFactor_bounds (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    0 ≤ rgContractionFactor β n k ∧
    rgContractionFactor β n k ≤ |wilsonCharRatio β n| ^ 3 ∧
    |wilsonCharRatio β n| ^ 3 < 1 := by
  have hnn : 0 ≤ |wilsonCharRatio β n| := abs_nonneg _
  have hlt : |wilsonCharRatio β n| < 1 := abs_wilsonCharRatio_lt_one β hn
  have hcube_lt : |wilsonCharRatio β n| ^ 3 < 1 :=
    pow_lt_one₀ hnn hlt (by norm_num)
  have hpow_ge : 3 ≤ 3 * 4 ^ k := by
    have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
    omega
  refine ⟨pow_nonneg hnn _, ?_, hcube_lt⟩
  exact pow_le_pow_of_le_one hnn hlt.le hpow_ge

/-- **Per-Scale `SU(2)` Decimation Contraction (All Couplings `β : ℝ`, All `n ≥ 1`, All Scales `k`):**
    `|rgCharRatio β n (k + 1)| = |rgCharRatio β n k| ^ 4 ≤ |wilsonCharRatio β n| ^ 3 * |rgCharRatio β n k|`,
    with strictly `< 1` contraction factor `|wilsonCharRatio β n| ^ 3 < 1`. -/
theorem abs_rgCharRatio_succ_le_cube (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    |rgCharRatio β n (k + 1)| = |rgCharRatio β n k| ^ 4 ∧
    |rgCharRatio β n (k + 1)| ≤ |wilsonCharRatio β n| ^ 3 * |rgCharRatio β n k| ∧
    |wilsonCharRatio β n| ^ 3 < 1 := by
  have hb := rgContractionFactor_bounds β hn k
  refine ⟨abs_rgCharRatio_succ_eq_pow_four β n k, ?_, hb.2.2⟩
  rw [abs_rgCharRatio_succ_eq_contraction]
  exact mul_le_mul_of_nonneg_right hb.2.1 (abs_nonneg _)

/-- **Strict Per-Scale Contraction Whenever `wilsonCharRatio β n ≠ 0`:**
    `|rgCharRatio β n (k + 1)| = |rgCharRatio β n k| ^ 4 ≤ |wilsonCharRatio β n| ^ 3 * |rgCharRatio β n k| < |rgCharRatio β n k|`. -/
theorem abs_rgCharRatio_succ_strict_contraction (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    (hne : wilsonCharRatio β n ≠ 0) :
    |rgCharRatio β n (k + 1)| = |rgCharRatio β n k| ^ 4 ∧
    |rgCharRatio β n (k + 1)| ≤ |wilsonCharRatio β n| ^ 3 * |rgCharRatio β n k| ∧
    |wilsonCharRatio β n| ^ 3 * |rgCharRatio β n k| < |rgCharRatio β n k| := by
  have hbase := abs_rgCharRatio_succ_le_cube β hn k
  have hr_pos : 0 < |rgCharRatio β n k| := by
    rw [abs_rgCharRatio_eq]
    exact pow_pos (abs_pos.mpr hne) (4 ^ k)
  refine ⟨hbase.1, hbase.2.1, ?_⟩
  have hmul := mul_lt_mul_of_pos_right hbase.2.2 hr_pos
  simpa using hmul

private lemma nat_le_four_pow (k : ℕ) : k ≤ 4 ^ k := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    have h1 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
    calc
      m + 1 ≤ 4 ^ m + 4 ^ m := Nat.add_le_add ih h1
      _ ≤ 4 ^ m * 4 := by omega
      _ = 4 ^ (m + 1) := by ring

/-- **Super-Exponential Convergence to the Trivial High-Temperature Fixed Point:**
    For ALL couplings `β : ℝ` and ALL nontrivial irreps `n ≥ 1`,
    `rgCharRatio β n k → 0` as `k → ∞`. -/
theorem rgCharRatio_tendsto_zero (β : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun k : ℕ => rgCharRatio β n k) atTop (𝓝 0) := by
  have hnn : 0 ≤ |wilsonCharRatio β n| := abs_nonneg _
  have hlt : |wilsonCharRatio β n| < 1 := abs_wilsonCharRatio_lt_one β hn
  have hpow : Tendsto (fun k : ℕ => |wilsonCharRatio β n| ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt
  refine squeeze_zero_norm ?_ hpow
  intro k
  rw [Real.norm_eq_abs, abs_rgCharRatio_eq]
  exact pow_le_pow_of_le_one hnn hlt.le (nat_le_four_pow k)

/-- **Exact Derived Kotecký–Preiss (KP) Domain Invariance Across All RG Scales:**
    If `K > 0` and `0 ≤ β ≤ log (1 + 1 / (2 * K))` (from `strong_coupling_kp_contraction`),
    then for every nontrivial irrep `n ≥ 1` and EVERY RG scale `k : ℕ`:
    1. `K * |rgCharRatio β n k| ≤ 1 / 2` (KP domain preserved at every scale),
    2. `K * |rgCharRatio β n k| ≤ (1 / 2) ^ (4 ^ k) / K ^ (4 ^ k - 1)` (super-exponential KP bound),
    3. `K * |rgCharRatio β n k| ≤ (1 / 2) * |wilsonCharRatio β n| ^ (4 ^ k - 1)`,
    4. The derived scale-dependent contraction factor `q_k = rgContractionFactor β n k`
       satisfies `0 ≤ q_k < 1` and `|rgCharRatio β n (k + 1)| = q_k * |rgCharRatio β n k|`. -/
theorem rgCharRatio_kp_domain_invariance {K β : ℝ}
    (hK : 0 < K) (hβ0 : 0 ≤ β) (hβle : β ≤ Real.log (1 + 1 / (2 * K)))
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    K * |rgCharRatio β n k| ≤ 1 / 2 ∧
    K * |rgCharRatio β n k| ≤ (1 / 2 : ℝ) ^ (4 ^ k) / K ^ (4 ^ k - 1) ∧
    K * |rgCharRatio β n k| ≤ (1 / 2 : ℝ) * |wilsonCharRatio β n| ^ (4 ^ k - 1) ∧
    0 ≤ rgContractionFactor β n k ∧
    rgContractionFactor β n k < 1 ∧
    |rgCharRatio β n (k + 1)| = rgContractionFactor β n k * |rgCharRatio β n k| := by
  have hratio_le : |wilsonCharRatio β n| ≤ 1 / (2 * K) := by
    have hr := abs_wilsonCharRatio_le_exp_sub_one hβ0 hn
    have hexp : Real.exp β ≤ 1 + 1 / (2 * K) := by
      calc
        Real.exp β ≤ Real.exp (Real.log (1 + 1 / (2 * K))) := Real.exp_le_exp.mpr hβle
        _ = 1 + 1 / (2 * K) := Real.exp_log (by positivity)
    linarith
  have hKu_le : K * |wilsonCharRatio β n| ≤ 1 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hratio_le hK.le
    have hhalf : K * (1 / (2 * K)) = (1 / 2 : ℝ) := by field_simp
    linarith
  have h1le : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
  have hsplit : 4 ^ k = 1 + (4 ^ k - 1) := (Nat.add_sub_of_le h1le).symm
  have hnn : 0 ≤ |wilsonCharRatio β n| := abs_nonneg _
  have hlt : |wilsonCharRatio β n| < 1 := abs_wilsonCharRatio_lt_one β hn
  have hbound3 : K * |rgCharRatio β n k| ≤ (1 / 2 : ℝ) * |wilsonCharRatio β n| ^ (4 ^ k - 1) := by
    conv_lhs => rw [abs_rgCharRatio_eq, hsplit, pow_add, pow_one]
    calc
      K * (|wilsonCharRatio β n| * |wilsonCharRatio β n| ^ (4 ^ k - 1))
        = (K * |wilsonCharRatio β n|) * |wilsonCharRatio β n| ^ (4 ^ k - 1) := by ring
      _ ≤ (1 / 2 : ℝ) * |wilsonCharRatio β n| ^ (4 ^ k - 1) :=
          mul_le_mul_of_nonneg_right hKu_le (pow_nonneg hnn _)
  have hbound1 : K * |rgCharRatio β n k| ≤ 1 / 2 := by
    have hpow_le_one : |wilsonCharRatio β n| ^ (4 ^ k - 1) ≤ 1 :=
      pow_le_one₀ hnn hlt.le
    calc
      K * |rgCharRatio β n k| ≤ (1 / 2 : ℝ) * |wilsonCharRatio β n| ^ (4 ^ k - 1) := hbound3
      _ ≤ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hpow_le_one (by norm_num)
      _ = 1 / 2 := mul_one _
  have hbound2 : K * |rgCharRatio β n k| ≤ (1 / 2 : ℝ) ^ (4 ^ k) / K ^ (4 ^ k - 1) := by
    rw [abs_rgCharRatio_eq]
    have hpow_le : |wilsonCharRatio β n| ^ (4 ^ k) ≤ (1 / (2 * K)) ^ (4 ^ k) :=
      pow_le_pow_left₀ hnn hratio_le (4 ^ k)
    have hmul : K * |wilsonCharRatio β n| ^ (4 ^ k) ≤ K * (1 / (2 * K)) ^ (4 ^ k) :=
      mul_le_mul_of_nonneg_left hpow_le hK.le
    have halg : K * (1 / (2 * K)) ^ (4 ^ k) = (1 / 2 : ℝ) ^ (4 ^ k) / K ^ (4 ^ k - 1) := by
      have hK_ne : K ≠ 0 := hK.ne'
      have hrewrite : (1 / (2 * K)) = (1 / 2 : ℝ) / K := by field_simp
      rw [hrewrite, div_pow]
      have hKpow : K ^ (4 ^ k) = K * K ^ (4 ^ k - 1) := by
        conv_lhs => rw [hsplit, pow_add, pow_one]
      rw [hKpow]
      field_simp [hK_ne]
    linarith
  have hq := rgContractionFactor_bounds β hn k
  exact ⟨hbound1, hbound2, hbound3, hq.1, lt_of_le_of_lt hq.2.1 hq.2.2,
    abs_rgCharRatio_succ_eq_contraction β n k⟩

-- ============================================================================
-- Section 3: Scale-Dependent Banach Contraction Recursion & Balaban Plug-In
-- ============================================================================

/-- **Exact Variation-of-Constants Bound for Linear RG Remainder Recursion:**
    If `0 ≤ q` and `R (k + 1) ≤ q * R k + ε k` for all `k : ℕ`, then for every `k : ℕ`,
    `R k ≤ q ^ k * R 0 + ∑ j ∈ Finset.range k, q ^ (k - 1 - j) * ε j`. -/
theorem rg_recursion_le_geom_sum
    {R ε : ℕ → ℝ} {q : ℝ}
    (hq_nn : 0 ≤ q)
    (hrec : ∀ k : ℕ, R (k + 1) ≤ q * R k + ε k) :
    ∀ k : ℕ, R k ≤ q ^ k * R 0 + ∑ j ∈ Finset.range k, q ^ (k - 1 - j) * ε j := by
  intro k
  induction k with
  | zero => simp
  | succ n ih =>
    have hstep : R (n + 1) ≤ q * R n + ε n := hrec n
    have hmul : q * R n ≤ q * (q ^ n * R 0 + ∑ j ∈ Finset.range n, q ^ (n - 1 - j) * ε j) :=
      mul_le_mul_of_nonneg_left ih hq_nn
    have hsum_eq :
        q * (∑ j ∈ Finset.range n, q ^ (n - 1 - j) * ε j) + ε n =
          ∑ j ∈ Finset.range (n + 1), q ^ (n - j) * ε j := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      simp only [Nat.sub_self, pow_zero, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < n := Finset.mem_range.mp hj
      have hexp : n - j = (n - 1 - j) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    have hpow_eq : q * (q ^ n * R 0) = q ^ (n + 1) * R 0 := by
      rw [pow_succ]; ring
    have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    simp only [hsub]
    linarith [hstep, hmul, hsum_eq, hpow_eq]

/-- **Uniform-in-All-Scales RG Remainder Bound:**
    If `0 ≤ q < 1`, `0 ≤ ε k`, `Summable ε`, and `R (k + 1) ≤ q * R k + ε k`, then
    for every scale `k : ℕ`, `R k ≤ q ^ k * R 0 + ∑' j, ε j` (and hence
    `R k ≤ R 0 + ∑' j, ε j`). -/
theorem rg_recursion_uniform_bound
    {R ε : ℕ → ℝ} {q : ℝ}
    (hq_nn : 0 ≤ q) (hq_lt : q < 1)
    (hε_nn : ∀ k : ℕ, 0 ≤ ε k)
    (hsum : Summable ε)
    (hrec : ∀ k : ℕ, R (k + 1) ≤ q * R k + ε k) :
    ∀ k : ℕ, R k ≤ q ^ k * R 0 + ∑' j, ε j := by
  intro k
  have hvc := rg_recursion_le_geom_sum hq_nn hrec k
  have hsum_le :
      (∑ j ∈ Finset.range k, q ^ (k - 1 - j) * ε j) ≤ ∑ j ∈ Finset.range k, ε j := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hq_pow : q ^ (k - 1 - j) ≤ 1 := pow_le_one₀ hq_nn hq_lt.le
    calc
      q ^ (k - 1 - j) * ε j ≤ 1 * ε j := mul_le_mul_of_nonneg_right hq_pow (hε_nn j)
      _ = ε j := one_mul _
  have htsum_le : (∑ j ∈ Finset.range k, ε j) ≤ ∑' j, ε j :=
    hsum.sum_le_tsum (Finset.range k) (fun j _ => hε_nn j)
  linarith

/-- **UV/Continuum Vanishing of Contracting RG Remainders:**
    If `0 ≤ R k`, `0 ≤ q < 1`, `0 ≤ ε k`, `Summable ε`, and `R (k + 1) ≤ q * R k + ε k`,
    then `Tendsto R atTop (𝓝 0)`. -/
theorem rg_recursion_tendsto_zero
    {R ε : ℕ → ℝ} {q : ℝ}
    (hR_nn : ∀ k : ℕ, 0 ≤ R k)
    (hq_nn : 0 ≤ q) (hq_lt : q < 1)
    (hε_nn : ∀ k : ℕ, 0 ≤ ε k)
    (hsum : Summable ε)
    (hrec : ∀ k : ℕ, R (k + 1) ≤ q * R k + ε k) :
    Tendsto R atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have htail_tendsto : Tendsto (fun m : ℕ => ∑' j : ℕ, ε (m + j)) atTop (𝓝 0) := by
    have hpartial : Tendsto (fun m : ℕ => ∑ j ∈ Finset.range m, ε j) atTop (𝓝 (∑' j, ε j)) :=
      hsum.hasSum.tendsto_sum_nat
    have hdiff : Tendsto (fun m : ℕ => (∑' j, ε j) - ∑ j ∈ Finset.range m, ε j) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ∑' j, ε j)).sub hpartial
    have heq : (fun m : ℕ => ∑' j : ℕ, ε (m + j)) =
        fun m : ℕ => (∑' j, ε j) - ∑ j ∈ Finset.range m, ε j := by
      funext m
      have hsplit := hsum.sum_add_tsum_nat_add m
      have hcomm : (∑' j : ℕ, ε (m + j)) = ∑' j : ℕ, ε (j + m) := by
        congr 1; funext j; rw [Nat.add_comm]
      rw [hcomm]
      linarith
    rwa [heq]
  have hev_m : ∀ᶠ m in atTop, ∑' j : ℕ, ε (m + j) < η / 2 :=
    htail_tendsto.eventually (gt_mem_nhds (half_pos hη))
  rcases Filter.eventually_atTop.mp hev_m with ⟨m, hm⟩
  have htail_m : ∑' j : ℕ, ε (m + j) < η / 2 := hm m le_rfl
  have hgeom_tendsto : Tendsto (fun n : ℕ => q ^ n * R m) atTop (𝓝 0) := by
    have hq_pow : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt
    simpa [zero_mul] using hq_pow.mul_const (R m)
  have hev_n : ∀ᶠ n in atTop, q ^ n * R m < η / 2 :=
    hgeom_tendsto.eventually (gt_mem_nhds (half_pos hη))
  rcases Filter.eventually_atTop.mp hev_n with ⟨N, hN⟩
  refine ⟨m + N, fun k hk => ?_⟩
  have hsum_shift : Summable (fun j : ℕ => ε (m + j)) := by
    have h := (summable_nat_add_iff m).mpr hsum
    simpa [Nat.add_comm] using h
  have hrec_shift : ∀ j : ℕ, R (m + (j + 1)) ≤ q * R (m + j) + ε (m + j) := by
    intro j
    simpa [Nat.add_assoc] using hrec (m + j)
  have hbound := rg_recursion_uniform_bound
    (R := fun j => R (m + j)) (ε := fun j => ε (m + j))
    hq_nn hq_lt (fun j => hε_nn (m + j)) hsum_shift hrec_shift (k - m)
  have hkm : m + (k - m) = k := Nat.add_sub_of_le (le_trans (Nat.le_add_right m N) hk)
  have hkm_ge : N ≤ k - m := by omega
  have hgeom_le : q ^ (k - m) * R m < η / 2 := hN (k - m) hkm_ge
  rw [hkm, Nat.add_zero] at hbound
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hR_nn k)]
  linarith

/-- **Scale-Dependent Banach Contraction Recursion (`R_{k+1} ≤ q_k R_k + ε_k`):**
    If `0 ≤ R k`, `0 ≤ q k ≤ qMax < 1`, `0 ≤ ε k`, `Summable ε`, and
    `R (k + 1) ≤ q k * R k + ε k`, then `R k ≤ qMax ^ k * R 0 + ∑' j, ε j` for all `k`
    and `Tendsto R atTop (𝓝 0)`. -/
theorem rg_scale_dep_recursion_uniform_and_tendsto_zero
    {R ε q : ℕ → ℝ} {qMax : ℝ}
    (hR_nn : ∀ k : ℕ, 0 ≤ R k)
    (hq_nn : ∀ k : ℕ, 0 ≤ q k)
    (hq_le : ∀ k : ℕ, q k ≤ qMax)
    (hqMax_lt : qMax < 1)
    (hε_nn : ∀ k : ℕ, 0 ≤ ε k)
    (hsum : Summable ε)
    (hrec : ∀ k : ℕ, R (k + 1) ≤ q k * R k + ε k) :
    (∀ k : ℕ, R k ≤ qMax ^ k * R 0 + ∑' j, ε j) ∧
    Tendsto R atTop (𝓝 0) := by
  have hqMax_nn : 0 ≤ qMax := le_trans (hq_nn 0) (hq_le 0)
  have hrec' : ∀ k : ℕ, R (k + 1) ≤ qMax * R k + ε k := by
    intro k
    have hmul : q k * R k ≤ qMax * R k := mul_le_mul_of_nonneg_right (hq_le k) (hR_nn k)
    linarith [hrec k]
  exact ⟨rg_recursion_uniform_bound hqMax_nn hqMax_lt hε_nn hsum hrec',
    rg_recursion_tendsto_zero hR_nn hqMax_nn hqMax_lt hε_nn hsum hrec'⟩

/-- **Instantiation with Derived `SU(2)` Decimation Contraction & Balaban `SU(2)` Errors:**
    For any coupling `β : ℝ`, nontrivial irrep `n ≥ 1`, and 4D `SU(2)` Balaban parameters
    (`b₀ = ymBeta0 2`, `C_pert ≥ 0`, `C_lf ≥ 0`, `c > 0`, `g₀Sq > 0`), any nonnegative RG
    remainder sequence obeying
    `R (k + 1) ≤ rgContractionFactor β n k * R k + balabanErr C_pert C_lf c (ymBeta0 2) g₀Sq k`
    is uniformly bounded across ALL scales by
    `(|wilsonCharRatio β n| ^ 3) ^ k * R 0 + ∑' j, balabanErr C_pert C_lf c (ymBeta0 2) g₀Sq j`
    and vanishes in the continuum/UV limit `Tendsto R atTop (𝓝 0)`. -/
theorem su2_balaban_rg_remainder_uniform_and_vanishing
    {β : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {C_pert C_lf c g₀Sq : ℝ}
    (hCp : 0 ≤ C_pert) (hClf : 0 ≤ C_lf) (hc : 0 < c) (hg : 0 < g₀Sq)
    (R : ℕ → ℝ)
    (hR_nn : ∀ k : ℕ, 0 ≤ R k)
    (hrec : ∀ k : ℕ,
      R (k + 1) ≤ rgContractionFactor β n k * R k +
        balabanErr C_pert C_lf c (ymBeta0 2) g₀Sq k) :
    (∀ k : ℕ,
      R k ≤ (|wilsonCharRatio β n| ^ 3) ^ k * R 0 +
        ∑' j, balabanErr C_pert C_lf c (ymBeta0 2) g₀Sq j) ∧
    Tendsto R atTop (𝓝 0) := by
  have hb := fun k => rgContractionFactor_bounds β hn k
  exact rg_scale_dep_recursion_uniform_and_tendsto_zero
    hR_nn
    (fun k => (hb k).1)
    (fun k => (hb k).2.1)
    (hb 0).2.2
    (fun k => balabanErr_nonneg hCp hClf k)
    (summable_balabanErr hc ymBeta0_two_pos hg)
    hrec

/-- **Coupled 4D `SU(2)` Decimation-Contraction + Balaban Continuum Mass-Gap Survival (`N = 2`):**
    Combines:
    1. Derived continuous `SU(2)` decimation contraction `q = |wilsonCharRatio β n| ^ 3 < 1`,
    2. Uniform bound and UV vanishing `R k → 0` for any remainder obeying the scale-dependent
       Balaban recursion `R (k + 1) ≤ rgContractionFactor β n k * R k + balabanErr ... k`,
    3. Tail-start continuum mass-gap survival via `suN_balaban_continuum_mass_gap_survival`
       for `N = 2` (`b₀ = ymBeta0 2 = 11 / (24 π²)`). -/
theorem su2_decimation_balaban_coupled_rg_survival
    {β : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {C_pert C_lf c g₀Sq : ℝ}
    (hCp : 0 ≤ C_pert) (hClf : 0 ≤ C_lf) (hc : 0 < c) (hg : 0 < g₀Sq)
    (R : ℕ → ℝ)
    (hR_nn : ∀ k : ℕ, 0 ≤ R k)
    (hrec : ∀ k : ℕ,
      R (k + 1) ≤ rgContractionFactor β n k * R k +
        balabanErr C_pert C_lf c (ymBeta0 2) g₀Sq k) :
    (|wilsonCharRatio β n| ^ 3 < 1) ∧
    (∀ k : ℕ,
      R k ≤ (|wilsonCharRatio β n| ^ 3) ^ k * R 0 +
        ∑' j, balabanErr C_pert C_lf c (ymBeta0 2) g₀Sq j) ∧
    Tendsto R atTop (𝓝 0) ∧
    ∃ k₀ : ℕ,
      (∀ k ≥ k₀, balabanErr C_pert C_lf c (ymBeta0 2) g₀Sq k ≤ 1 / 2) ∧
      ∀ (m ε : ℕ → ℝ),
        0 < m k₀ →
        (∀ k : ℕ, 0 ≤ ε k) →
        (∀ k : ℕ, ε k ≤ balabanErr C_pert C_lf c (ymBeta0 2) g₀Sq k) →
        (∀ k : ℕ, (1 - ε k) * m k ≤ m (k + 1)) →
        0 < m k₀ * Real.exp (-2 * ∑' j, ε (k₀ + j)) ∧
        ∀ k ≥ k₀, m k₀ * Real.exp (-2 * ∑' j, ε (k₀ + j)) ≤ m k := by
  have hrem := su2_balaban_rg_remainder_uniform_and_vanishing hn hCp hClf hc hg R hR_nn hrec
  have hsurv :=
    suN_balaban_continuum_mass_gap_survival (N := 2) (by decide)
      (C_pert := C_pert) (C_lf := C_lf) hc hg
  exact ⟨(rgContractionFactor_bounds β hn 0).2.2, hrem.1, hrem.2, hsurv⟩

-- ============================================================================
-- Axiom Audit
-- ============================================================================

#print axioms blockPath_gauge_covariant
#print axioms blockStapleAvg_gauge_covariant
#print axioms abs_rgCharRatio_succ_strict_contraction
#print axioms rgCharRatio_tendsto_zero
#print axioms rgCharRatio_kp_domain_invariance
#print axioms rg_recursion_uniform_bound
#print axioms rg_recursion_tendsto_zero
#print axioms su2_balaban_rg_remainder_uniform_and_vanishing
#print axioms su2_decimation_balaban_coupled_rg_survival

end MathIR.YM.SU2GaugeCovariantBlockingRG
