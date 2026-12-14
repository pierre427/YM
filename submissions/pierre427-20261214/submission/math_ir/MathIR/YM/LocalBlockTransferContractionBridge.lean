/-
  MathIR/YM/LocalBlockTransferContractionBridge.lean
  --------------------------------------------------
  Replacing Global Perron–Frobenius Minorization (`1 - m_K² / M_K²`) with
  Volume-Uniform Local, Blockwise & Observable-Sensitive Transfer-Matrix
  Contraction Surviving the Thermodynamic Limit `V → ∞` (Priority C).

  Toolchain: Lean 4.32.0 (MathIR quarantined Mathlib package, targeted
  `import Mathlib.<Submodule>` only, zero `sorry`/`admit`/`axiom`/`native_decide`,
  standard axioms `[propext, Classical.choice, Quot.sound]` only).
  Scope: `exploratory_research` (makes no claim about `src/mlx2/` runtime code).

  What IS formally proved in this module:
    1. **Global Minorization Volume-Collapse Obstruction
       (`global_minorization_gap_vanishes_exponentially`):**
       If a finite-volume Perron–Frobenius minorization ratio decays exponentially
       with spatial volume `V : ℕ`, i.e. `0 < r V ≤ exp(-c * V)` with `c > 0`
       (and `r V < 1`), then the global minorization contraction factor
       `q V := 1 - (r V)^2` gives a strictly positive finite-volume gap
       `0 < -Real.log (q V)` for every finite `V`, YET
       `Tendsto (fun V => -Real.log (q V)) atTop (𝓝 0)` — formally establishing
       that global kernel minorization collapses in the thermodynamic limit.
       Also proves the quantitative upper bound
       `-Real.log (q V) ≤ (r V)^2 / (1 - (r V)^2)` and the positive-volume
       corollary (`global_minorization_gap_vanishes_pos_vol`) requiring only
       `1 ≤ V → 0 < r V ∧ r V ≤ exp(-c * V)`.
    2. **Volume-Uniform Local / Blockwise Tensor-Product Transfer Contraction
       (`blockwise_tensor_transfer_gap_volume_independent`):**
       On a spatial slice partitioned into `V : ℕ` local blocks `b : Fin V`
       with local mode spaces `Fin (d b + 1)` (`0` = local vacuum) and local
       transfer eigenvalues `lam b 0 = 1`, `|lam b i| ≤ q_loc` for `i ≠ 0`
       (`0 ≤ q_loc < 1` independent of `V`), constructs the concrete `V`-block
       product Hilbert space `EuclideanSpace ℝ (BlockConfig V d)`, vacuum ray
       `vacVec V d`, and self-adjoint tensor-product transfer operator
       `blockTransferOp lam` with excited support `S = {b | α b ≠ 0}`:
       - For EVERY excited configuration (`S.Nonempty`),
         `|∏_{b ∈ S} lam b (α b)| ≤ q_loc ^ S.card ≤ q_loc`.
       - On the orthogonal complement `vacOrtho (vacVec V d)`,
         `‖blockTransferOp lam f‖ ≤ q_loc * ‖f‖`,
         `‖(blockTransferOp lam ^ n) f‖ ≤ q_loc ^ n * ‖f‖`, and for `0 < q_loc < 1`,
         `m_lat := -Real.log q_loc > 0` — **completely independent of `V`**.
    3. **Volume-Uniform Interacting Block-Perturbed Transfer Gap
       (`perturbed_local_block_transfer_gap_uniform`):**
       For any volume-indexed family of self-adjoint transfer operators `T V`
       on real Hilbert spaces `H V` fixing `Ω V` that decompose on
       `vacOrtho (Ω V)` as `T V = T₀ V + ΔT V` with `‖T₀ V f‖ ≤ q_loc * ‖f‖`,
       `‖ΔT V f‖ ≤ η * ‖f‖`, and `0 < q_loc + η < 1` uniformly in `V`:
       proves `‖T V f‖ ≤ (q_loc + η) * ‖f‖`,
       `‖((T V) ^ n) f‖ ≤ (q_loc + η) ^ n * ‖f‖`, and uniform thermodynamic-limit
       mass gap `m_lat := -Real.log (q_loc + η) > 0` for all `V` (plus the
       direct specialization to `blockTransferOp`).
    4. **Observable-Sensitive Transfer-Matrix Mass Gap & Dobrushin-to-Transfer-Gap
       Bridge (`observable_sensitive_transfer_gap_volume_uniform`,
       `dobrushin_decay_gives_volume_uniform_transfer_gap`,
       `finite_range_dobrushin_gives_volume_uniform_transfer_gap`):**
       Reuses `YMMasterSynthesis.selfAdjoint_single_step_of_dyadic_correlator_decay`
       and `vacOrtho_mass_gap_iff_correlator_exp_decay` to prove that for ANY
       volume-indexed family of self-adjoint transfer operators `T V` and local
       observables `f V`, a volume-uniform even-time connected correlator bound
       `|⟪f V, ((T V) ^ (2 * k)) (f V)⟫| ≤ C * exp(-2 * m * k)` for all `k ≥ 1`
       (with `m > 0, C ≥ 0` independent of `V`, ZERO global minorization needed)
       eliminates the prefactor `C` and yields BOTH
       `‖T V (f V)‖ ≤ exp(-m) * ‖f V‖` AND
       `∀ n, |⟪f V, ((T V) ^ n) (f V)⟫| ≤ exp(-m * n) * ‖f V‖^2` uniformly in `V`.
       The dyadic variant samples times 2 · 2^j and admits a separate prefactor per volume.
       Connects directly to `WilsonUniformMixingAndRGBlocking.wilson_4d_su2_connected_correlation_exp_decay`
       (4D `SU(2)` Wilson strong-coupling regime `18 * tanh β < 1`, yielding
       volume-uniform transfer mass gap `m_eff(β) = log(1 / (18 * tanh β)) / 2 > 0`)
       and to `DobrushinUniformVolumePoincare.finite_range_neumann_exp_rate`
       (arbitrary finite-range coarse-block Dobrushin contraction `0 < ρ < 1`).
       (Alignment note 2026-12-03: `T V` is an abstract self-adjoint operator family here;
       this module does not identify it with the transfer matrix of the 4D Wilson measure, so
       the quoted `m_eff(β)` is a transfer gap only under that identification. Section 3's
       `m_lat` is likewise conditional on the hypotheses `q_loc + η < 1`.)

  `what_it_does_not_establish`:
    - Does NOT prove that the inter-block perturbation norm `η` of 4D `SU(2)`
      Wilson gauge theory satisfies `q_loc + η < 1` at arbitrary intermediate or
      weak coupling `β ≥ 1`.
    - Does NOT discharge the Dobrushin–Marton covariance-to-Neumann oscillation
      inequality for arbitrary 4D `SU(2)` Wilson observables or extend the
      single-link Dobrushin condition `18 * tanh β < 1` to weak coupling.
    - Does NOT construct the thermodynamic limit (`V → ∞`) measure or the
      continuum limit (`a ↓ 0`) of 4D `SU(2)` Yang–Mills theory.

  Wave 28-A dyadic correlator-decay adaptation credited to 0x90, Forgejo 0x90/yangs-mills-proof,
  PR 5 revision 4ce1f2882ed58b1d956431219c0a975b21993316 (Apache-2.0).
  Sources: continuum-gap/lean/NonConvexOttoReznikoffAndWannierInterlacing.lean,
  continuum-gap/audits/w28a-nonconvex-otto-reznikoff-and-wannier-lean.md,
  and continuum-gap/audits/w29a-blind-referee.md.
-/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import MathIR.YM.OSHilbertCompletionBridge
import MathIR.YM.YMMasterSynthesisBridge
import MathIR.YM.DobrushinUniformVolumePoincareBridge
import MathIR.YM.WilsonUniformMixingAndRGBlocking

open scoped BigOperators RealInnerProductSpace
open Filter Topology
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.YMMasterSynthesis
open MathIR.YM.DobrushinUniformVolumePoincare
open MathIR.YM.WilsonUniformMixingAndRGBlocking

namespace MathIR.YM.LocalBlockTransferContraction

-- ============================================================================
-- Section 1: Global Minorization Volume-Collapse Obstruction
-- ============================================================================

section GlobalMinorizationCollapse

/-- Quantitative upper bound on the global minorization mass gap:
    for `0 < r < 1`, setting `q = 1 - r^2`, we have
    `0 < -Real.log q ≤ r^2 / (1 - r^2)`. -/
theorem minorization_gap_pos_and_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let q : ℝ := 1 - r ^ 2
    0 < q ∧ q < 1 ∧ 0 < -Real.log q ∧ -Real.log q ≤ r ^ 2 / (1 - r ^ 2) := by
  intro q
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hq_lt : q < 1 := by dsimp [q]; linarith
  have hlog_neg : Real.log q < 0 := Real.log_neg hq_pos hq_lt
  have hgap_pos : 0 < -Real.log q := neg_pos.mpr hlog_neg
  have hgap_le : -Real.log q ≤ r ^ 2 / (1 - r ^ 2) := by
    have hinv_pos : 0 < q⁻¹ := inv_pos.mpr hq_pos
    have hlog_inv : Real.log q⁻¹ ≤ q⁻¹ - 1 := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at hlog_inv
    have hrew : q⁻¹ - 1 = r ^ 2 / (1 - r ^ 2) := by
      have hne : 1 - r ^ 2 ≠ 0 := ne_of_gt hq_pos
      dsimp [q]
      field_simp [hne]
      ring
    linarith
  exact ⟨hq_pos, hq_lt, hgap_pos, hgap_le⟩

/-- **Global Minorization Volume-Collapse Obstruction
    (`global_minorization_gap_vanishes_exponentially`):**
    If a finite-volume Perron–Frobenius minorization ratio decays exponentially
    with spatial volume `V : ℕ`, i.e. `0 < r V ≤ exp(-c * V)` with `c > 0`
    (and `r V < 1`), then the global minorization contraction factor
    `q V := 1 - (r V)^2` yields a strictly positive finite-volume mass gap
    `0 < -Real.log (q V)` for every finite `V`, YET
    `Tendsto (fun V => -Real.log (q V)) atTop (𝓝 0)`. -/
theorem global_minorization_gap_vanishes_exponentially
    {r : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hr_pos : ∀ V : ℕ, 0 < r V)
    (hr_lt : ∀ V : ℕ, r V < 1)
    (hr_exp : ∀ V : ℕ, r V ≤ Real.exp (-c * (V : ℝ))) :
    let q : ℕ → ℝ := fun V => 1 - (r V) ^ 2
    (∀ V : ℕ, 0 < q V ∧ q V < 1) ∧
    (∀ V : ℕ, 0 < -Real.log (q V)) ∧
    (∀ V : ℕ, -Real.log (q V) ≤ (r V) ^ 2 / (1 - (r V) ^ 2)) ∧
    Tendsto (fun V : ℕ => -Real.log (q V)) atTop (𝓝 0) := by
  intro q
  have hpoint : ∀ V : ℕ,
      0 < q V ∧ q V < 1 ∧ 0 < -Real.log (q V) ∧
        -Real.log (q V) ≤ (r V) ^ 2 / (1 - (r V) ^ 2) :=
    fun V => minorization_gap_pos_and_le (hr_pos V) (hr_lt V)
  refine ⟨fun V => ⟨(hpoint V).1, (hpoint V).2.1⟩,
    fun V => (hpoint V).2.2.1,
    fun V => (hpoint V).2.2.2, ?_⟩
  have hexp_tend : Tendsto (fun V : ℕ => Real.exp (-c * (V : ℝ))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun V : ℕ => (Real.exp (-c)) ^ V) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one
        (le_of_lt (Real.exp_pos (-c)))
        (Real.exp_lt_one_iff.mpr (by linarith))
    have hfun : (fun V : ℕ => Real.exp (-c * (V : ℝ))) = (fun V : ℕ => (Real.exp (-c)) ^ V) := by
      funext V
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hfun]
    exact hpow
  have hr_tend : Tendsto r atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_tend
      (fun V => le_of_lt (hr_pos V)) hr_exp
  have hr2_tend : Tendsto (fun V : ℕ => (r V) ^ 2) atTop (𝓝 0) := by
    simpa [sq] using hr_tend.mul hr_tend
  have hq_tend : Tendsto q atTop (𝓝 1) := by
    simpa [q] using tendsto_const_nhds.sub hr2_tend
  have hlog_tend : Tendsto (fun V : ℕ => Real.log (q V)) atTop (𝓝 0) := by
    have hcont : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
    simpa [Real.log_one, Function.comp_def] using hcont.tendsto.comp hq_tend
  simpa using hlog_tend.neg

/-- Positive-volume variant of `global_minorization_gap_vanishes_exponentially`:
    for `V ≥ 1`, `r V ≤ exp(-c * V)` with `c > 0` automatically implies `r V < 1`,
    so no separate `r V < 1` hypothesis is needed. -/
theorem global_minorization_gap_vanishes_pos_vol
    {r : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hr_pos : ∀ V : ℕ, 1 ≤ V → 0 < r V)
    (hr_exp : ∀ V : ℕ, 1 ≤ V → r V ≤ Real.exp (-c * (V : ℝ))) :
    let q : ℕ → ℝ := fun V => 1 - (r V) ^ 2
    (∀ V : ℕ, 1 ≤ V → 0 < -Real.log (q V)) ∧
    Tendsto (fun V : ℕ => -Real.log (q V)) atTop (𝓝 0) := by
  intro q
  have hshift := global_minorization_gap_vanishes_exponentially (r := fun V => r (V + 1)) (c := c) hc
    (fun V => hr_pos (V + 1) (Nat.succ_le_succ (Nat.zero_le V)))
    (fun V => by
      have h1 := hr_exp (V + 1) (Nat.succ_le_succ (Nat.zero_le V))
      have hneg : -c * ((V + 1 : ℕ) : ℝ) < 0 := by
        have hVpos : (0 : ℝ) < ((V + 1 : ℕ) : ℝ) := by positivity
        nlinarith
      exact lt_of_le_of_lt h1 (Real.exp_lt_one_iff.mpr hneg))
    (fun V => by
      have h1 := hr_exp (V + 1) (Nat.succ_le_succ (Nat.zero_le V))
      have hle : Real.exp (-c * ((V + 1 : ℕ) : ℝ)) ≤ Real.exp (-c * (V : ℝ)) := by
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith
      exact le_trans h1 hle)
  refine ⟨?_, ?_⟩
  · intro V hV
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hV
    exact hshift.2.1 k
  · exact (tendsto_add_atTop_iff_nat 1).mp hshift.2.2.2

end GlobalMinorizationCollapse

-- ============================================================================
-- Section 2: Volume-Uniform Local / Blockwise Tensor-Product Transfer Contraction
-- ============================================================================

section BlockwiseTensorTransfer

/-- Product configuration space for `V` spatial blocks, where block `b : Fin V`
    has `d b + 1` local transfer eigenmodes (`0` = local vacuum, `1..d b` = excited). -/
abbrev BlockConfig (V : ℕ) (d : Fin V → ℕ) :=
  (b : Fin V) → Fin (d b + 1)

/-- The `V`-block product vacuum configuration (`α b = 0` on every block `b`). -/
def vacConfig (V : ℕ) (d : Fin V → ℕ) : BlockConfig V d :=
  fun _ => 0

/-- Excited support `S(α) = {b : Fin V | α b ≠ 0}` of a `V`-block configuration. -/
def excitedSupport {V : ℕ} {d : Fin V → ℕ} (α : BlockConfig V d) : Finset (Fin V) :=
  Finset.univ.filter (fun b => α b ≠ 0)

/-- A configuration is non-vacuum iff its excited block support is nonempty. -/
theorem excitedSupport_nonempty_iff {V : ℕ} {d : Fin V → ℕ} (α : BlockConfig V d) :
    (excitedSupport α).Nonempty ↔ α ≠ vacConfig V d := by
  unfold excitedSupport vacConfig
  constructor
  · rintro ⟨b, hb⟩ hEq
    rw [Finset.mem_filter] at hb
    exact hb.2 (congrFun hEq b)
  · intro hne
    by_contra hemp
    apply hne
    funext b
    by_contra hb0
    exact hemp ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb0⟩⟩

/-- Product transfer eigenvalue `∏_{b : Fin V} λ_b(α b)` on configuration `α`. -/
def prodEig {V : ℕ} {d : Fin V → ℕ}
    (lam : ∀ b : Fin V, Fin (d b + 1) → ℝ) (α : BlockConfig V d) : ℝ :=
  ∏ b : Fin V, lam b (α b)

/-- The product eigenvalue on the `V`-block vacuum is `1`. -/
theorem prodEig_vac {V : ℕ} {d : Fin V → ℕ}
    {lam : ∀ b : Fin V, Fin (d b + 1) → ℝ}
    (hvac : ∀ b : Fin V, lam b 0 = 1) :
    prodEig lam (vacConfig V d) = 1 := by
  unfold prodEig vacConfig
  exact Finset.prod_eq_one fun b _ => hvac b

/-- Reduction of the full product eigenvalue to the excited support `S(α)`:
    `∏_{b : Fin V} λ_b(α b) = ∏_{b ∈ S(α)} λ_b(α b)`. -/
theorem prodEig_eq_prod_excitedSupport {V : ℕ} {d : Fin V → ℕ}
    {lam : ∀ b : Fin V, Fin (d b + 1) → ℝ}
    (hvac : ∀ b : Fin V, lam b 0 = 1) (α : BlockConfig V d) :
    prodEig lam α = ∏ b ∈ excitedSupport α, lam b (α b) := by
  unfold prodEig excitedSupport
  symm
  refine Finset.prod_subset (Finset.filter_subset _ _) ?_
  intro b _ hbnot
  have hzero : α b = 0 := by
    by_contra hne
    exact hbnot (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hne⟩)
  rw [hzero, hvac b]

/-- **Multi-Block Excited Eigenvalue Contraction (`abs_prodEig_le_pow_card`):**
    For EVERY configuration `α` with excited support `S = excitedSupport α`,
    `|∏_{b ∈ S} λ_b(α b)| ≤ q_loc ^ S.card`. -/
theorem abs_prodEig_le_pow_card {V : ℕ} {d : Fin V → ℕ}
    {lam : ∀ b : Fin V, Fin (d b + 1) → ℝ} {q_loc : ℝ}
    (hvac : ∀ b : Fin V, lam b 0 = 1)
    (hgap : ∀ (b : Fin V) (i : Fin (d b + 1)), i ≠ 0 → |lam b i| ≤ q_loc)
    (α : BlockConfig V d) :
    |prodEig lam α| ≤ q_loc ^ (excitedSupport α).card := by
  rw [prodEig_eq_prod_excitedSupport hvac α, Finset.abs_prod]
  calc
    ∏ b ∈ excitedSupport α, |lam b (α b)|
        ≤ ∏ _b ∈ excitedSupport α, q_loc := by
          refine Finset.prod_le_prod (fun b _ => abs_nonneg _) ?_
          intro b hb
          exact hgap b (α b) (Finset.mem_filter.mp hb).2
    _ = q_loc ^ (excitedSupport α).card := by
          rw [Finset.prod_const]

/-- **Volume-Independent Excited Eigenvalue Bound (`abs_prodEig_le_of_nonempty`):**
    For EVERY excited configuration (`S.Nonempty`, i.e. `α ≠ vacConfig V d`),
    `|∏_{b ∈ S} λ_b(α b)| ≤ q_loc ^ S.card ≤ q_loc`, completely independent of `V`. -/
theorem abs_prodEig_le_of_nonempty {V : ℕ} {d : Fin V → ℕ}
    {lam : ∀ b : Fin V, Fin (d b + 1) → ℝ} {q_loc : ℝ}
    (hq0 : 0 ≤ q_loc) (hq1 : q_loc ≤ 1)
    (hvac : ∀ b : Fin V, lam b 0 = 1)
    (hgap : ∀ (b : Fin V) (i : Fin (d b + 1)), i ≠ 0 → |lam b i| ≤ q_loc)
    {α : BlockConfig V d} (hne : (excitedSupport α).Nonempty) :
    |prodEig lam α| ≤ q_loc ^ (excitedSupport α).card ∧
    q_loc ^ (excitedSupport α).card ≤ q_loc := by
  refine ⟨abs_prodEig_le_pow_card hvac hgap α, ?_⟩
  have hcard : 1 ≤ (excitedSupport α).card := Finset.one_le_card.mpr hne
  simpa using pow_le_pow_of_le_one hq0 hq1 hcard

/-- The `V`-block product Hilbert space `L²(BlockConfig V d)` realized as
    Mathlib's `EuclideanSpace ℝ (BlockConfig V d)`. -/
abbrev BlockHilbert (V : ℕ) (d : Fin V → ℕ) :=
  EuclideanSpace ℝ (BlockConfig V d)

/-- The unit `V`-block vacuum vector `e_0 ∈ BlockHilbert V d`. -/
noncomputable def vacVec (V : ℕ) (d : Fin V → ℕ) : BlockHilbert V d :=
  EuclideanSpace.single (vacConfig V d) (1 : ℝ)

theorem vacVec_norm (V : ℕ) (d : Fin V → ℕ) : ‖vacVec V d‖ = 1 := by
  unfold vacVec
  simp

theorem inner_vacVec (V : ℕ) (d : Fin V → ℕ) (f : BlockHilbert V d) :
    ⟪vacVec V d, f⟫ = f (vacConfig V d) := by
  unfold vacVec
  rw [PiLp.inner_apply]
  rw [Finset.sum_eq_single (vacConfig V d)]
  · simp
  · intro α _ hne
    simp [hne]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- Membership in `vacOrtho (vacVec V d)` is equivalent to vanishing vacuum component. -/
theorem mem_vacOrtho_vacVec_iff {V : ℕ} {d : Fin V → ℕ} (f : BlockHilbert V d) :
    f ∈ vacOrtho (vacVec V d) ↔ f (vacConfig V d) = 0 := by
  rw [mem_vacOrtho_iff, inner_vacVec]

/-- Linear diagonal tensor-product transfer operator `T₀ = ⨂_{b : Fin V} T_b` on
    `BlockHilbert V d`. -/
noncomputable def blockTransferLinear {V : ℕ} {d : Fin V → ℕ}
    (lam : ∀ b : Fin V, Fin (d b + 1) → ℝ) :
    BlockHilbert V d →ₗ[ℝ] BlockHilbert V d where
  toFun f := WithLp.equiv 2 (BlockConfig V d → ℝ) |>.symm (fun α => prodEig lam α * f α)
  map_add' f g := by
    ext α
    change prodEig lam α * (f α + g α) = prodEig lam α * f α + prodEig lam α * g α
    ring
  map_smul' c f := by
    ext α
    change prodEig lam α * (c * f α) = c * (prodEig lam α * f α)
    ring

/-- Continuous linear tensor-product transfer operator `T₀ = ⨂_{b : Fin V} T_b`
    on `BlockHilbert V d`. -/
noncomputable def blockTransferOp {V : ℕ} {d : Fin V → ℕ}
    (lam : ∀ b : Fin V, Fin (d b + 1) → ℝ) :
    BlockHilbert V d →L[ℝ] BlockHilbert V d :=
  (blockTransferLinear lam).toContinuousLinearMap

@[simp]
theorem blockTransferOp_apply {V : ℕ} {d : Fin V → ℕ}
    (lam : ∀ b : Fin V, Fin (d b + 1) → ℝ) (f : BlockHilbert V d) (α : BlockConfig V d) :
    blockTransferOp lam f α = prodEig lam α * f α :=
  rfl

/-- `blockTransferOp lam` is self-adjoint on `BlockHilbert V d`. -/
theorem blockTransferOp_selfAdjoint {V : ℕ} {d : Fin V → ℕ}
    (lam : ∀ b : Fin V, Fin (d b + 1) → ℝ) (f g : BlockHilbert V d) :
    ⟪blockTransferOp lam f, g⟫ = ⟪f, blockTransferOp lam g⟫ := by
  simp only [PiLp.inner_apply, blockTransferOp_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun α _ => by ring

/-- `blockTransferOp lam` fixes the `V`-block vacuum vector `vacVec V d`. -/
theorem blockTransferOp_vacVec {V : ℕ} {d : Fin V → ℕ}
    {lam : ∀ b : Fin V, Fin (d b + 1) → ℝ}
    (hvac : ∀ b : Fin V, lam b 0 = 1) :
    blockTransferOp lam (vacVec V d) = vacVec V d := by
  ext α
  rw [blockTransferOp_apply]
  unfold vacVec
  by_cases h : α = vacConfig V d
  · subst h
    rw [prodEig_vac hvac, one_mul]
  · simp [h]

/-- **Volume-Uniform Local / Blockwise Tensor-Product Transfer Contraction
    (`blockwise_tensor_transfer_gap_volume_independent`):**
    On ANY `V`-block spatial slice (`V : ℕ`) with local transfer eigenvalues
    `lam b 0 = 1` and `|lam b i| ≤ q_loc` (`i ≠ 0`) for `0 < q_loc < 1`
    **independent of `V`**:
    1. Every excited configuration (`S.Nonempty`) satisfies
       `|∏_{b ∈ S} lam b (α b)| ≤ q_loc ^ S.card ≤ q_loc`;
    2. On `vacOrtho (vacVec V d)`, `‖T₀ f‖ ≤ q_loc * ‖f‖` and
       `‖(T₀ ^ n) f‖ ≤ q_loc ^ n * ‖f‖`;
    3. The lattice mass gap `m_lat := -Real.log q_loc` is strictly positive and
       satisfies `‖T₀ f‖ ≤ Real.exp (-m_lat) * ‖f‖` — **completely independent of `V`**. -/
theorem blockwise_tensor_transfer_gap_volume_independent
    {V : ℕ} {d : Fin V → ℕ}
    {lam : ∀ b : Fin V, Fin (d b + 1) → ℝ} {q_loc : ℝ}
    (hq0 : 0 < q_loc) (hq1 : q_loc < 1)
    (hvac : ∀ b : Fin V, lam b 0 = 1)
    (hgap : ∀ (b : Fin V) (i : Fin (d b + 1)), i ≠ 0 → |lam b i| ≤ q_loc) :
    let T₀ := blockTransferOp lam
    let m_lat : ℝ := -Real.log q_loc
    (∀ α : BlockConfig V d, (excitedSupport α).Nonempty →
      |prodEig lam α| ≤ q_loc ^ (excitedSupport α).card ∧
      q_loc ^ (excitedSupport α).card ≤ q_loc) ∧
    (0 < m_lat) ∧
    (∀ f ∈ vacOrtho (vacVec V d), ‖T₀ f‖ ≤ q_loc * ‖f‖) ∧
    (∀ f ∈ vacOrtho (vacVec V d), ‖T₀ f‖ ≤ Real.exp (-m_lat) * ‖f‖) ∧
    (∀ (n : ℕ) (f : BlockHilbert V d), f ∈ vacOrtho (vacVec V d) →
      ‖(T₀ ^ n) f‖ ≤ q_loc ^ n * ‖f‖) := by
  intro T₀ m_lat
  have hm_pos : 0 < m_lat := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hexp_eq : Real.exp (-m_lat) = q_loc := by
    dsimp [m_lat]
    rw [neg_neg, Real.exp_log hq0]
  have hcontr : ∀ f ∈ vacOrtho (vacVec V d), ‖T₀ f‖ ≤ q_loc * ‖f‖ := by
    intro f hf
    have hf0 : f (vacConfig V d) = 0 := (mem_vacOrtho_vacVec_iff f).mp hf
    have hsq : ‖T₀ f‖ ^ 2 ≤ (q_loc * ‖f‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun α _ => ?_
      simp only [T₀, blockTransferOp_apply, Real.norm_eq_abs, sq_abs]
      by_cases hα : α = vacConfig V d
      · subst hα
        rw [hf0]
        simp
      · have hne : (excitedSupport α).Nonempty := (excitedSupport_nonempty_iff α).mpr hα
        have hbd := abs_prodEig_le_of_nonempty (le_of_lt hq0) (le_of_lt hq1) hvac hgap hne
        have habs : |prodEig lam α| ≤ q_loc := le_trans hbd.1 hbd.2
        have hprod_sq : (prodEig lam α) ^ 2 ≤ q_loc ^ 2 := by
          nlinarith [sq_abs (prodEig lam α), abs_nonneg (prodEig lam α)]
        calc
          (prodEig lam α * f α) ^ 2 = (prodEig lam α) ^ 2 * (f α) ^ 2 := by ring
          _ ≤ q_loc ^ 2 * (f α) ^ 2 :=
            mul_le_mul_of_nonneg_right hprod_sq (sq_nonneg _)
    nlinarith [norm_nonneg (T₀ f), mul_nonneg (le_of_lt hq0) (norm_nonneg f)]
  refine ⟨fun α hne => abs_prodEig_le_of_nonempty (le_of_lt hq0) (le_of_lt hq1) hvac hgap hne,
    hm_pos, hcontr, ?_, ?_⟩
  · intro f hf
    rw [hexp_eq]
    exact hcontr f hf
  · intro n f hf
    exact pow_norm_le_of_vacOrtho_gap (le_of_lt hq0)
      (blockTransferOp_selfAdjoint lam) (blockTransferOp_vacVec hvac) hcontr n hf

end BlockwiseTensorTransfer

-- ============================================================================
-- Section 3: Volume-Uniform Interacting Block-Perturbed Transfer Gap
-- ============================================================================

section InteractingBlockPerturbation

/-- **Volume-Uniform Interacting Block-Perturbed Transfer Gap
    (`perturbed_local_block_transfer_gap_uniform`):**
    For any volume-indexed family of real Hilbert spaces `H V` with unit vacuum
    `Ω V`, self-adjoint interacting transfer operator `T V` (`T V (Ω V) = Ω V`),
    and decomposition `T V f = T₀ V f + ΔT V f` on `vacOrtho (Ω V)` where:
    - `T₀ V` satisfies the volume-uniform local block contraction
      `‖T₀ V f‖ ≤ q_loc * ‖f‖`, and
    - the inter-block coupling perturbation satisfies `‖ΔT V f‖ ≤ η * ‖f‖`,
    with `0 < q_loc + η < 1` **uniformly in spatial volume `V`**:
    1. `m_lat := -Real.log (q_loc + η) > 0` (volume-independent mass gap);
    2. `‖T V f‖ ≤ (q_loc + η) * ‖f‖` on `vacOrtho (Ω V)` for all `V`;
    3. `‖((T V) ^ n) f‖ ≤ (q_loc + η) ^ n * ‖f‖` and
       `‖((T V) ^ n) f‖ ≤ exp(-m_lat * n) * ‖f‖` for all `V, n`;
    4. Connected two-point correlators decay uniformly in `V`:
       `|⟪ψ, ((T V) ^ n) φ⟫ - ⟪Ω V, ψ⟫ * ⟪Ω V, φ⟫| ≤
         exp(-m_lat * n) * ‖vacSubtract (Ω V) ψ‖ * ‖vacSubtract (Ω V) φ‖`. -/
theorem perturbed_local_block_transfer_gap_uniform
    {H : ℕ → Type*}
    [∀ V, NormedAddCommGroup (H V)]
    [∀ V, InnerProductSpace ℝ (H V)]
    (Ω : ∀ V, H V) (T T₀ ΔT : ∀ V, H V →L[ℝ] H V)
    {q_loc η : ℝ} (hsum_pos : 0 < q_loc + η) (hsum_lt : q_loc + η < 1)
    (hΩ : ∀ V, ‖Ω V‖ = 1)
    (hSymm : ∀ V (ψ φ : H V), ⟪T V ψ, φ⟫ = ⟪ψ, T V φ⟫)
    (hVac : ∀ V, T V (Ω V) = Ω V)
    (hDecomp : ∀ V, ∀ f ∈ vacOrtho (Ω V), T V f = T₀ V f + ΔT V f)
    (hT₀ : ∀ V, ∀ f ∈ vacOrtho (Ω V), ‖T₀ V f‖ ≤ q_loc * ‖f‖)
    (hΔT : ∀ V, ∀ f ∈ vacOrtho (Ω V), ‖ΔT V f‖ ≤ η * ‖f‖) :
    let m_lat : ℝ := -Real.log (q_loc + η)
    (0 < m_lat) ∧
    (∀ V, ∀ f ∈ vacOrtho (Ω V), ‖T V f‖ ≤ (q_loc + η) * ‖f‖) ∧
    (∀ V (n : ℕ), ∀ f ∈ vacOrtho (Ω V), ‖((T V) ^ n) f‖ ≤ (q_loc + η) ^ n * ‖f‖) ∧
    (∀ V (n : ℕ), ∀ f ∈ vacOrtho (Ω V),
      ‖((T V) ^ n) f‖ ≤ Real.exp (-m_lat * (n : ℝ)) * ‖f‖) ∧
    (∀ V (n : ℕ) (ψ φ : H V),
      |⟪ψ, ((T V) ^ n) φ⟫ - ⟪Ω V, ψ⟫ * ⟪Ω V, φ⟫| ≤
        Real.exp (-m_lat * (n : ℝ)) * ‖vacSubtract (Ω V) ψ‖ * ‖vacSubtract (Ω V) φ‖) := by
  intro m_lat
  have hm_pos : 0 < m_lat := neg_pos.mpr (Real.log_neg hsum_pos hsum_lt)
  have hexp1 : Real.exp (-m_lat) = q_loc + η := by
    dsimp [m_lat]
    rw [neg_neg, Real.exp_log hsum_pos]
  have hsingle : ∀ V, ∀ f ∈ vacOrtho (Ω V), ‖T V f‖ ≤ (q_loc + η) * ‖f‖ := by
    intro V f hf
    rw [hDecomp V f hf]
    calc
      ‖T₀ V f + ΔT V f‖ ≤ ‖T₀ V f‖ + ‖ΔT V f‖ := norm_add_le _ _
      _ ≤ q_loc * ‖f‖ + η * ‖f‖ := add_le_add (hT₀ V f hf) (hΔT V f hf)
      _ = (q_loc + η) * ‖f‖ := by ring
  have hpow : ∀ V (n : ℕ), ∀ f ∈ vacOrtho (Ω V), ‖((T V) ^ n) f‖ ≤ (q_loc + η) ^ n * ‖f‖ :=
    fun V n f hf => pow_norm_le_of_vacOrtho_gap (le_of_lt hsum_pos) (hSymm V) (hVac V)
      (hsingle V) n hf
  refine ⟨hm_pos, hsingle, hpow, ?_, ?_⟩
  · intro V n f hf
    have hexp_n : (q_loc + η) ^ n = Real.exp (-m_lat * (n : ℝ)) := by
      rw [← hexp1, ← Real.exp_nat_mul]
      congr 1
      ring
    rw [← hexp_n]
    exact hpow V n f hf
  · intro V n ψ φ
    rw [← connected_correlator_eq (hΩ V) (hSymm V) (hVac V) n ψ φ]
    refine connected_correlator_exp_decay hm_pos (hΩ V) (hSymm V) (hVac V) ?_ n ψ φ
    intro f hf
    rw [hexp1]
    exact hsingle V f hf

/-- Concrete instantiation of `perturbed_local_block_transfer_gap_uniform`
    directly on the `V`-block tensor-product Hilbert space `BlockHilbert V (d V)`
    perturbed by an inter-block coupling operator `ΔT V`. -/
theorem block_tensor_plus_coupling_gap_uniform
    (d : ∀ V : ℕ, Fin V → ℕ)
    (lam : ∀ V : ℕ, ∀ b : Fin V, Fin (d V b + 1) → ℝ)
    (T ΔT : ∀ V : ℕ, BlockHilbert V (d V) →L[ℝ] BlockHilbert V (d V))
    {q_loc η : ℝ} (hq0 : 0 < q_loc) (hq1 : q_loc < 1) (hη0 : 0 ≤ η)
    (hsum_lt : q_loc + η < 1)
    (hvac : ∀ V (b : Fin V), lam V b 0 = 1)
    (hgap : ∀ V (b : Fin V) (i : Fin (d V b + 1)), i ≠ 0 → |lam V b i| ≤ q_loc)
    (hSymm : ∀ V (ψ φ : BlockHilbert V (d V)), ⟪T V ψ, φ⟫ = ⟪ψ, T V φ⟫)
    (hVac : ∀ V, T V (vacVec V (d V)) = vacVec V (d V))
    (hDecomp : ∀ V, ∀ f ∈ vacOrtho (vacVec V (d V)),
      T V f = blockTransferOp (lam V) f + ΔT V f)
    (hΔT : ∀ V, ∀ f ∈ vacOrtho (vacVec V (d V)), ‖ΔT V f‖ ≤ η * ‖f‖) :
    let m_lat : ℝ := -Real.log (q_loc + η)
    (0 < m_lat) ∧
    (∀ V, ∀ f ∈ vacOrtho (vacVec V (d V)), ‖T V f‖ ≤ (q_loc + η) * ‖f‖) ∧
    (∀ V (n : ℕ), ∀ f ∈ vacOrtho (vacVec V (d V)),
      ‖((T V) ^ n) f‖ ≤ Real.exp (-m_lat * (n : ℝ)) * ‖f‖) := by
  have hmain := perturbed_local_block_transfer_gap_uniform
    (H := fun V => BlockHilbert V (d V))
    (Ω := fun V => vacVec V (d V))
    (T := T) (T₀ := fun V => blockTransferOp (lam V)) (ΔT := ΔT)
    (by linarith) hsum_lt
    (fun V => vacVec_norm V (d V))
    hSymm hVac hDecomp
    (fun V => (blockwise_tensor_transfer_gap_volume_independent hq0 hq1 (hvac V) (hgap V)).2.2.1)
    hΔT
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.2.1⟩

end InteractingBlockPerturbation

-- ============================================================================
-- Section 4: Observable-Sensitive Transfer-Matrix Mass Gap &
--            Dobrushin-to-Transfer-Gap Bridge (Volume-Uniform)
-- ============================================================================

section ObservableSensitiveTransferGap

/-- Single-step prefactor elimination from even-power correlator decay (`k ≥ 1`)
    for any self-adjoint operator `T : H →L[ℝ] H` and vector `f : H`.
    Uses only the dyadic subsequence of the given even-time bounds. -/
theorem selfAdjoint_single_step_of_even_correlator_decay
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H}
    (hSymm : ∀ ψ φ : H, ⟪T ψ, φ⟫ = ⟪ψ, T φ⟫)
    {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C) {f : H}
    (hEven : ∀ k : ℕ, 1 ≤ k → |⟪f, (T ^ (2 * k)) f⟫| ≤ C * r ^ (2 * k)) :
    ‖T f‖ ≤ r * ‖f‖ := by
  have hs := selfAdjoint_single_step_of_dyadic_correlator_decay hSymm hr hC
    (fun j => hEven (2 ^ j) (Nat.one_le_pow j 2 (by decide)))
  exact le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) (by simpa only [mul_pow] using hs)

/-- All-powers contraction and correlator decay for a single observable `f`
    from dyadic even-time correlator decay, with ZERO global minorization. -/
theorem selfAdjoint_all_powers_of_dyadic_correlator_decay
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H}
    (hSymm : ∀ ψ φ : H, ⟪T ψ, φ⟫ = ⟪ψ, T φ⟫)
    {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C) {f : H}
    (hEven : ∀ j : ℕ, |⟪f, (T ^ (2 * 2 ^ j)) f⟫| ≤ C * r ^ (2 * 2 ^ j)) :
    (∀ n : ℕ, ‖(T ^ n) f‖ ≤ r ^ n * ‖f‖) ∧
    (∀ n : ℕ, |⟪f, (T ^ n) f⟫| ≤ r ^ n * ‖f‖ ^ 2) := by
  have hstep : ∀ j : ℕ, ‖T ((T ^ j) f)‖ ≤ r * ‖(T ^ j) f‖ := by
    intro j
    have hs : ‖T ((T ^ j) f)‖ ^ 2 ≤ r ^ 2 * ‖(T ^ j) f‖ ^ 2 := by
      refine selfAdjoint_single_step_of_dyadic_correlator_decay hSymm hr
        (mul_nonneg (sq_nonneg ‖T ^ j‖) hC) ?_
      intro k
      have hcomm : (T ^ (2 ^ k)) ((T ^ j) f) = (T ^ j) ((T ^ (2 ^ k)) f) := by
        change (T ^ (2 ^ k) * T ^ j) f = (T ^ j * T ^ (2 ^ k)) f
        rw [← pow_add, ← pow_add, add_comm (2 ^ k) j]
      rw [← selfAdjoint_pow_norm_sq_eq_inner hSymm, abs_of_nonneg (sq_nonneg _), hcomm]
      calc
        ‖(T ^ j) ((T ^ (2 ^ k)) f)‖ ^ 2
            ≤ (‖T ^ j‖ * ‖(T ^ (2 ^ k)) f‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((T ^ j).le_opNorm _) 2
        _ = ‖T ^ j‖ ^ 2 * |⟪f, (T ^ (2 * 2 ^ k)) f⟫| := by
          rw [mul_pow, ← selfAdjoint_pow_norm_sq_eq_inner hSymm, abs_of_nonneg (sq_nonneg _)]
        _ ≤ (‖T ^ j‖ ^ 2 * C) * r ^ (2 * 2 ^ k) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hEven k) (sq_nonneg _)
    exact le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) (by simpa only [mul_pow] using hs)
  have hpow_norm : ∀ n : ℕ, ‖(T ^ n) f‖ ≤ r ^ n * ‖f‖ := by
    intro n
    induction n with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', pow_succ']
      change ‖T ((T ^ j) f)‖ ≤ r * r ^ j * ‖f‖
      calc
        ‖T ((T ^ j) f)‖ ≤ r * ‖(T ^ j) f‖ := hstep j
        _ ≤ r * (r ^ j * ‖f‖) := mul_le_mul_of_nonneg_left ih hr
        _ = r * r ^ j * ‖f‖ := by ring
  refine ⟨hpow_norm, ?_⟩
  intro n
  calc
    |⟪f, (T ^ n) f⟫| ≤ ‖f‖ * ‖(T ^ n) f‖ := abs_real_inner_le_norm f ((T ^ n) f)
    _ ≤ ‖f‖ * (r ^ n * ‖f‖) := mul_le_mul_of_nonneg_left (hpow_norm n) (norm_nonneg f)
    _ = r ^ n * ‖f‖ ^ 2 := by ring

/-- All-powers contraction and correlator decay for a single observable `f`
    from even-time correlator decay (`k ≥ 1`), with ZERO global minorization. -/
theorem selfAdjoint_all_powers_of_even_correlator_decay
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H}
    (hSymm : ∀ ψ φ : H, ⟪T ψ, φ⟫ = ⟪ψ, T φ⟫)
    {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C) {f : H}
    (hEven : ∀ k : ℕ, 1 ≤ k → |⟪f, (T ^ (2 * k)) f⟫| ≤ C * r ^ (2 * k)) :
    (∀ n : ℕ, ‖(T ^ n) f‖ ≤ r ^ n * ‖f‖) ∧
    (∀ n : ℕ, |⟪f, (T ^ n) f⟫| ≤ r ^ n * ‖f‖ ^ 2) :=
  selfAdjoint_all_powers_of_dyadic_correlator_decay hSymm hr hC
    (fun j => hEven (2 ^ j) (Nat.one_le_pow j 2 (by decide)))

/-- Dyadic observable-sensitive transfer estimate. The decay rate is common
    across volumes, while the finite prefactor may vary with volume. -/
theorem observable_sensitive_transfer_gap_volume_uniform_of_dyadic
    {H : ℕ → Type*}
    [∀ V, NormedAddCommGroup (H V)]
    [∀ V, InnerProductSpace ℝ (H V)]
    (T : ∀ V, H V →L[ℝ] H V)
    (f : ∀ V, H V)
    {m : ℝ} (C : ℕ → ℝ) (_hm : 0 < m) (hC : ∀ V, 0 ≤ C V)
    (hSymm : ∀ V (ψ φ : H V), ⟪T V ψ, φ⟫ = ⟪ψ, T V φ⟫)
    (hCorr : ∀ V (j : ℕ),
      |⟪f V, ((T V) ^ (2 * 2 ^ j)) (f V)⟫| ≤ C V * Real.exp (-m * ((2 * 2 ^ j : ℕ) : ℝ))) :
    (∀ V : ℕ, ‖T V (f V)‖ ≤ Real.exp (-m) * ‖f V‖) ∧
    (∀ V (n : ℕ), ‖((T V) ^ n) (f V)‖ ≤ Real.exp (-m * (n : ℝ)) * ‖f V‖) ∧
    (∀ V (n : ℕ), |⟪f V, ((T V) ^ n) (f V)⟫| ≤ Real.exp (-m * (n : ℝ)) * ‖f V‖ ^ 2) := by
  have hr : 0 ≤ Real.exp (-m) := le_of_lt (Real.exp_pos (-m))
  have hEven : ∀ V (j : ℕ),
      |⟪f V, ((T V) ^ (2 * 2 ^ j)) (f V)⟫| ≤ C V * (Real.exp (-m)) ^ (2 * 2 ^ j) := by
    intro V j
    rw [← Real.exp_nat_mul, mul_comm _ (-m)]
    exact hCorr V j
  have hall : ∀ V,
      (∀ n : ℕ, ‖((T V) ^ n) (f V)‖ ≤ (Real.exp (-m)) ^ n * ‖f V‖) ∧
      (∀ n : ℕ, |⟪f V, ((T V) ^ n) (f V)⟫| ≤ (Real.exp (-m)) ^ n * ‖f V‖ ^ 2) :=
    fun V => selfAdjoint_all_powers_of_dyadic_correlator_decay (hSymm V) hr (hC V) (hEven V)
  refine ⟨?_, ?_, ?_⟩
  · intro V
    simpa using (hall V).1 1
  · intro V n
    have hexp_n : (Real.exp (-m)) ^ n = Real.exp (-m * (n : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [← hexp_n]
    exact (hall V).1 n
  · intro V n
    have hexp_n : (Real.exp (-m)) ^ n = Real.exp (-m * (n : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [← hexp_n]
    exact (hall V).2 n

/-- **Observable-Sensitive Transfer-Matrix Mass Gap from Volume-Uniform Temporal
    Correlation Decay (`observable_sensitive_transfer_gap_volume_uniform`):**
    For ANY sequence of spatial volumes `V : ℕ`, any self-adjoint transfer
    operators `T V : H V →L[ℝ] H V`, and any local observable vectors `f V : H V`:
    if the even-time temporal correlator decays uniformly in volume,
      `∀ V (k : ℕ), 1 ≤ k → |⟪f V, ((T V) ^ (2 * k)) (f V)⟫| ≤ C * exp(-2 * m * k)`
    with `m > 0` and `C ≥ 0` independent of `V` (ZERO global minorization needed),
    then uniformly in spatial volume `V`:
      1. `‖T V (f V)‖ ≤ Real.exp (-m) * ‖f V‖`,
      2. `∀ n, ‖((T V) ^ n) (f V)‖ ≤ Real.exp (-m * n) * ‖f V‖`, and
      3. `∀ n, |⟪f V, ((T V) ^ n) (f V)⟫| ≤ Real.exp (-m * n) * ‖f V‖ ^ 2`. -/
theorem observable_sensitive_transfer_gap_volume_uniform
    {H : ℕ → Type*}
    [∀ V, NormedAddCommGroup (H V)]
    [∀ V, InnerProductSpace ℝ (H V)]
    (T : ∀ V, H V →L[ℝ] H V)
    (f : ∀ V, H V)
    {m C : ℝ} (_hm : 0 < m) (hC : 0 ≤ C)
    (hSymm : ∀ V (ψ φ : H V), ⟪T V ψ, φ⟫ = ⟪ψ, T V φ⟫)
    (hCorr : ∀ V (k : ℕ), 1 ≤ k →
      |⟪f V, ((T V) ^ (2 * k)) (f V)⟫| ≤ C * Real.exp (-2 * m * (k : ℝ))) :
    (∀ V : ℕ, ‖T V (f V)‖ ≤ Real.exp (-m) * ‖f V‖) ∧
    (∀ V (n : ℕ), ‖((T V) ^ n) (f V)‖ ≤ Real.exp (-m * (n : ℝ)) * ‖f V‖) ∧
    (∀ V (n : ℕ), |⟪f V, ((T V) ^ n) (f V)⟫| ≤ Real.exp (-m * (n : ℝ)) * ‖f V‖ ^ 2) := by
  refine observable_sensitive_transfer_gap_volume_uniform_of_dyadic T f
    (fun _ => C) _hm (fun _ => hC) hSymm ?_
  intro V j
  convert hCorr V (2 ^ j) (Nat.one_le_pow j 2 (by decide)) using 2
  push_cast
  ring_nf

/-- **Full-Subspace Volume-Uniform Equivalence (Reusing `vacOrtho_mass_gap_iff_correlator_exp_decay`):**
    For a volume-indexed family of self-adjoint transfer operators `T V` fixing
    `Ω V`, the uniform-in-volume excited-sector spectral gap
    `∀ V, ∀ ψ ∈ vacOrtho (Ω V), ‖T V ψ‖ ≤ exp(-m) * ‖ψ‖` holds IF AND ONLY IF
    every excited observable `ψ ∈ vacOrtho (Ω V)` admits a (possibly observable-
    and volume-dependent!) prefactor `C ≥ 0` with `|⟪ψ, (T V)^k ψ⟫| ≤ C * exp(-m * k)`
    for all `k : ℕ`. -/
theorem vacOrtho_volume_uniform_gap_iff_correlator_exp_decay
    {H : ℕ → Type*}
    [∀ V, NormedAddCommGroup (H V)]
    [∀ V, InnerProductSpace ℝ (H V)]
    (T : ∀ V, H V →L[ℝ] H V)
    (Ω : ∀ V, H V) {m : ℝ}
    (hSymm : ∀ V (ψ φ : H V), ⟪T V ψ, φ⟫ = ⟪ψ, T V φ⟫)
    (hVac : ∀ V, T V (Ω V) = Ω V) :
    (∀ V : ℕ, ∀ ψ ∈ vacOrtho (Ω V), ‖T V ψ‖ ≤ Real.exp (-m) * ‖ψ‖) ↔
    (∀ V : ℕ, ∀ ψ ∈ vacOrtho (Ω V), ∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℕ, |⟪ψ, ((T V) ^ k) ψ⟫| ≤ C * Real.exp (-m * (k : ℝ))) := by
  constructor
  · intro h V
    exact (vacOrtho_mass_gap_iff_correlator_exp_decay (hSymm V) (hVac V)).mp (h V)
  · intro h V
    exact (vacOrtho_mass_gap_iff_correlator_exp_decay (hSymm V) (hVac V)).mpr (h V)

/-- **Dobrushin-to-Transfer-Gap Bridge for 4D `SU(2)` Wilson Theory
    (`dobrushin_decay_gives_volume_uniform_transfer_gap`):**
    Directly connects `WilsonUniformMixingAndRGBlocking.wilson_4d_su2_connected_correlation_exp_decay`
    in the strong-coupling Dobrushin regime `0 < β`, `18 * tanh β < 1` into
    `observable_sensitive_transfer_gap_volume_uniform`:
    if for every spatial volume `V : ℕ` (embedded in a finite 4D lattice
    `Λ V : Fin (N V) → Link4D`), a local gauge-invariant vacuum-orthogonal
    observable `f V` has its even-time connected correlator bounded by the
    Dobrushin–Neumann covariance sum for supports separated by `L¹` distance
    `≥ 2 * k` with volume-uniform total oscillation `≤ D_obs`, then the
    transfer operator `T V` obeys the **volume-uniform** contraction and
    exponential decay with derived effective mass gap
      `m_eff(β) := Real.log (1 / (18 * Real.tanh β)) / 2 > 0`
    — completely independent of spatial volume `V` and lattice size `N V`,
    with ZERO global Perron–Frobenius minorization. -/
theorem dobrushin_decay_gives_volume_uniform_transfer_gap
    {H : ℕ → Type*}
    [∀ V, NormedAddCommGroup (H V)]
    [∀ V, InnerProductSpace ℝ (H V)]
    (T : ∀ V, H V →L[ℝ] H V)
    (f : ∀ V, H V)
    (N : ℕ → ℕ)
    (Λ : ∀ V, Fin (N V) → Link4D)
    (hΛ : ∀ V, Function.Injective (Λ V))
    {β D_obs : ℝ} (hβ_pos : 0 < β) (hβ_lt : 18 * Real.tanh β < 1) (hD : 0 ≤ D_obs)
    (K : ℕ → ℕ → ℕ)
    (S₀ S_t : ∀ V, ℕ → Finset (Fin (N V)))
    (δ₀ δ_t : ∀ V, ℕ → Fin (N V) → ℝ)
    (hSymm : ∀ V (ψ φ : H V), ⟪T V ψ, φ⟫ = ⟪ψ, T V φ⟫)
    (hsep : ∀ V (k : ℕ), 1 ≤ k →
      ∀ i ∈ S₀ V k, ∀ j ∈ S_t V k, 2 * k ≤ siteL1Dist (Λ V i).1 (Λ V j).1)
    (hδ₀_nn : ∀ V k, ∀ i ∈ S₀ V k, 0 ≤ δ₀ V k i)
    (hδt_nn : ∀ V k, ∀ j ∈ S_t V k, 0 ≤ δ_t V k j)
    (hδ₀_sum : ∀ V k, ∑ i ∈ S₀ V k, δ₀ V k i ≤ D_obs)
    (hδt_sum : ∀ V k, ∑ j ∈ S_t V k, δ_t V k j ≤ D_obs)
    (hcov : ∀ V (k : ℕ), 1 ≤ k →
      |⟪f V, ((T V) ^ (2 * k)) (f V)⟫| ≤
        ∑ i ∈ S₀ V k, ∑ j ∈ S_t V k,
          δ₀ V k i * (neumannPartialSum (wilsonDobrushinMatrix (Λ V) β) (K V k)) i j *
            δ_t V k j) :
    let m_eff : ℝ := Real.log (1 / (18 * Real.tanh β)) / 2
    (0 < m_eff) ∧
    (∀ V : ℕ, ‖T V (f V)‖ ≤ Real.exp (-m_eff) * ‖f V‖) ∧
    (∀ V (n : ℕ), ‖((T V) ^ n) (f V)‖ ≤ Real.exp (-m_eff * (n : ℝ)) * ‖f V‖) ∧
    (∀ V (n : ℕ), |⟪f V, ((T V) ^ n) (f V)⟫| ≤ Real.exp (-m_eff * (n : ℝ)) * ‖f V‖ ^ 2) := by
  intro m_eff
  have htanh_pos : 0 < Real.tanh β := by
    rw [Real.tanh_eq_sinh_div_cosh]
    refine div_pos ?_ (Real.cosh_pos β)
    rw [Real.sinh_eq]
    have hexp_lt : Real.exp (-β) < Real.exp β := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have h18_pos : 0 < 18 * Real.tanh β := by positivity
  have hm_dob_pos : 0 < Real.log (1 / (18 * Real.tanh β)) :=
    Real.log_pos ((one_lt_div h18_pos).mpr hβ_lt)
  have hm_eff_pos : 0 < m_eff := by
    dsimp [m_eff]
    linarith
  have h1ρ_pos : 0 < 1 - 18 * Real.tanh β := sub_pos.mpr hβ_lt
  set C : ℝ := D_obs ^ 2 / (1 - 18 * Real.tanh β)
  have hC_nn : 0 ≤ C := div_nonneg (sq_nonneg D_obs) (le_of_lt h1ρ_pos)
  have hCorr : ∀ V (k : ℕ), 1 ≤ k →
      |⟪f V, ((T V) ^ (2 * k)) (f V)⟫| ≤ C * Real.exp (-2 * m_eff * (k : ℝ)) := by
    intro V k hk
    have hdec := wilson_4d_su2_connected_correlation_exp_decay (hΛ V) hβ_pos hβ_lt
      (K V k) (2 * k) (S₀ V k) (S_t V k) (hsep V k hk)
      (hδ₀_nn V k) (hδt_nn V k) (hcov V k hk)
    have hdiv2 : (2 * k) / 2 = k := Nat.mul_div_right k (by decide)
    rw [hdiv2] at hdec
    have hsum0_nn : 0 ≤ ∑ i ∈ S₀ V k, δ₀ V k i := Finset.sum_nonneg (hδ₀_nn V k)
    have hsumt_nn : 0 ≤ ∑ j ∈ S_t V k, δ_t V k j := Finset.sum_nonneg (hδt_nn V k)
    have hprod_le : (∑ i ∈ S₀ V k, δ₀ V k i) * (∑ j ∈ S_t V k, δ_t V k j) ≤ D_obs ^ 2 := by
      have h1 := mul_le_mul (hδ₀_sum V k) (hδt_sum V k) hsumt_nn hD
      simpa [sq] using h1
    have hexp_eq : -Real.log (1 / (18 * Real.tanh β)) * (k : ℝ) = -2 * m_eff * (k : ℝ) := by
      dsimp [m_eff]
      ring
    rw [hexp_eq] at hdec
    have hfac_nn : 0 ≤ Real.exp (-2 * m_eff * (k : ℝ)) / (1 - 18 * Real.tanh β) :=
      div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt h1ρ_pos)
    calc
      |⟪f V, ((T V) ^ (2 * k)) (f V)⟫|
          ≤ ((∑ i ∈ S₀ V k, δ₀ V k i) * (∑ j ∈ S_t V k, δ_t V k j)) *
              (Real.exp (-2 * m_eff * (k : ℝ)) / (1 - 18 * Real.tanh β)) := hdec
      _ ≤ D_obs ^ 2 * (Real.exp (-2 * m_eff * (k : ℝ)) / (1 - 18 * Real.tanh β)) :=
            mul_le_mul_of_nonneg_right hprod_le hfac_nn
      _ = C * Real.exp (-2 * m_eff * (k : ℝ)) := by
            dsimp [C]
            ring
  have hgap := observable_sensitive_transfer_gap_volume_uniform T f hm_eff_pos hC_nn hSymm hCorr
  exact ⟨hm_eff_pos, hgap.1, hgap.2.1, hgap.2.2⟩

/-- **General Finite-Range Coarse-Block Dobrushin-to-Transfer-Gap Bridge
    (`finite_range_dobrushin_gives_volume_uniform_transfer_gap`):**
    Connects `DobrushinUniformVolumePoincare.finite_range_neumann_exp_rate` for
    ANY finite-range `R > 0` coarse-block Dobrushin matrix `A V` with volume-uniform
    contraction `0 < ρ < 1` (covering coarse-block / intermediate-coupling regimes)
    directly into `observable_sensitive_transfer_gap_volume_uniform`, yielding the
    volume-uniform transfer mass gap `m_eff := Real.log (1 / ρ) / 2 > 0` when
    time-`2*k` translates are separated by block distance `≥ R * k`. -/
theorem finite_range_dobrushin_gives_volume_uniform_transfer_gap
    {H : ℕ → Type*}
    [∀ V, NormedAddCommGroup (H V)]
    [∀ V, InnerProductSpace ℝ (H V)]
    (T : ∀ V, H V →L[ℝ] H V)
    (f : ∀ V, H V)
    (N : ℕ → ℕ) {R : ℕ} (hR : 0 < R)
    (dist : ∀ V, Fin (N V) → Fin (N V) → ℕ)
    (hdist_self : ∀ V i, dist V i i = 0)
    (hdist_tri : ∀ V i j k, dist V i k ≤ dist V i j + dist V j k)
    (A : ∀ V, Matrix (Fin (N V)) (Fin (N V)) ℝ)
    {ρ D_obs : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hD : 0 ≤ D_obs)
    (hA : ∀ V i j, 0 ≤ A V i j)
    (hrow : ∀ V i, ∑ j : Fin (N V), A V i j ≤ ρ)
    (hrange : ∀ V i j, R < dist V i j → A V i j = 0)
    (K : ℕ → ℕ → ℕ)
    (S₀ S_t : ∀ V, ℕ → Finset (Fin (N V)))
    (δ₀ δ_t : ∀ V, ℕ → Fin (N V) → ℝ)
    (hSymm : ∀ V (ψ φ : H V), ⟪T V ψ, φ⟫ = ⟪ψ, T V φ⟫)
    (hsep : ∀ V (k : ℕ), 1 ≤ k →
      ∀ i ∈ S₀ V k, ∀ j ∈ S_t V k, k * R ≤ dist V i j)
    (hδ₀_nn : ∀ V k, ∀ i ∈ S₀ V k, 0 ≤ δ₀ V k i)
    (hδt_nn : ∀ V k, ∀ j ∈ S_t V k, 0 ≤ δ_t V k j)
    (hδ₀_sum : ∀ V k, ∑ i ∈ S₀ V k, δ₀ V k i ≤ D_obs)
    (hδt_sum : ∀ V k, ∑ j ∈ S_t V k, δ_t V k j ≤ D_obs)
    (hcov : ∀ V (k : ℕ), 1 ≤ k →
      |⟪f V, ((T V) ^ (2 * k)) (f V)⟫| ≤
        ∑ i ∈ S₀ V k, ∑ j ∈ S_t V k,
          δ₀ V k i * (neumannPartialSum (A V) (K V k)) i j * δ_t V k j) :
    let m_eff : ℝ := Real.log (1 / ρ) / 2
    (0 < m_eff) ∧
    (∀ V : ℕ, ‖T V (f V)‖ ≤ Real.exp (-m_eff) * ‖f V‖) ∧
    (∀ V (n : ℕ), |⟪f V, ((T V) ^ n) (f V)⟫| ≤ Real.exp (-m_eff * (n : ℝ)) * ‖f V‖ ^ 2) := by
  intro m_eff
  have hm_dob_pos : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ0).mpr hρ1)
  have hm_eff_pos : 0 < m_eff := by dsimp [m_eff]; linarith
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  set C : ℝ := D_obs ^ 2 / (1 - ρ)
  have hC_nn : 0 ≤ C := div_nonneg (sq_nonneg D_obs) (le_of_lt h1ρ_pos)
  have hCorr : ∀ V (k : ℕ), 1 ≤ k →
      |⟪f V, ((T V) ^ (2 * k)) (f V)⟫| ≤ C * Real.exp (-2 * m_eff * (k : ℝ)) := by
    intro V k hk
    have hpt : ∀ i ∈ S₀ V k, ∀ j ∈ S_t V k,
        δ₀ V k i * (neumannPartialSum (A V) (K V k)) i j * δ_t V k j ≤
          δ₀ V k i * (Real.exp (-2 * m_eff * (k : ℝ)) / (1 - ρ)) * δ_t V k j := by
      intro i hi j hj
      have hrate := (finite_range_neumann_exp_rate (dist V) (hdist_self V) (hdist_tri V)
        hR (hA V) hρ0 hρ1 (hrow V) (hrange V) (K V k) i j).2
      have hk_le : k ≤ dist V i j / R := by
        have h1 : k * R / R ≤ dist V i j / R := Nat.div_le_div_right (hsep V k hk i hi j hj)
        rwa [Nat.mul_div_cancel k hR] at h1
      have hk_leR : (k : ℝ) ≤ ((dist V i j / R : ℕ) : ℝ) := by exact_mod_cast hk_le
      have hexp_le :
          Real.exp (-Real.log (1 / ρ) * ((dist V i j / R : ℕ) : ℝ)) ≤
            Real.exp (-2 * m_eff * (k : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have h2m : 2 * m_eff = Real.log (1 / ρ) := by dsimp [m_eff]; ring
        nlinarith [h2m]
      have hentry : (neumannPartialSum (A V) (K V k)) i j ≤
          Real.exp (-2 * m_eff * (k : ℝ)) / (1 - ρ) :=
        le_trans hrate (div_le_div_of_nonneg_right hexp_le (le_of_lt h1ρ_pos))
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hentry (hδ₀_nn V k i hi)) (hδt_nn V k j hj)
    have hsum_bd : |⟪f V, ((T V) ^ (2 * k)) (f V)⟫| ≤
        ((∑ i ∈ S₀ V k, δ₀ V k i) * (∑ j ∈ S_t V k, δ_t V k j)) *
          (Real.exp (-2 * m_eff * (k : ℝ)) / (1 - ρ)) := by
      calc
        |⟪f V, ((T V) ^ (2 * k)) (f V)⟫|
            ≤ ∑ i ∈ S₀ V k, ∑ j ∈ S_t V k,
                δ₀ V k i * (neumannPartialSum (A V) (K V k)) i j * δ_t V k j := hcov V k hk
        _ ≤ ∑ i ∈ S₀ V k, ∑ j ∈ S_t V k,
              δ₀ V k i * (Real.exp (-2 * m_eff * (k : ℝ)) / (1 - ρ)) * δ_t V k j :=
                Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpt i hi j hj
        _ = ((∑ i ∈ S₀ V k, δ₀ V k i) * (∑ j ∈ S_t V k, δ_t V k j)) *
              (Real.exp (-2 * m_eff * (k : ℝ)) / (1 - ρ)) := by
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by ring
    have hsumt_nn : 0 ≤ ∑ j ∈ S_t V k, δ_t V k j := Finset.sum_nonneg (hδt_nn V k)
    have hprod_le : (∑ i ∈ S₀ V k, δ₀ V k i) * (∑ j ∈ S_t V k, δ_t V k j) ≤ D_obs ^ 2 := by
      have h1 := mul_le_mul (hδ₀_sum V k) (hδt_sum V k) hsumt_nn hD
      simpa [sq] using h1
    have hfac_nn : 0 ≤ Real.exp (-2 * m_eff * (k : ℝ)) / (1 - ρ) :=
      div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt h1ρ_pos)
    calc
      |⟪f V, ((T V) ^ (2 * k)) (f V)⟫|
          ≤ ((∑ i ∈ S₀ V k, δ₀ V k i) * (∑ j ∈ S_t V k, δ_t V k j)) *
              (Real.exp (-2 * m_eff * (k : ℝ)) / (1 - ρ)) := hsum_bd
      _ ≤ D_obs ^ 2 * (Real.exp (-2 * m_eff * (k : ℝ)) / (1 - ρ)) :=
            mul_le_mul_of_nonneg_right hprod_le hfac_nn
      _ = C * Real.exp (-2 * m_eff * (k : ℝ)) := by
            dsimp [C]
            ring
  have hgap := observable_sensitive_transfer_gap_volume_uniform T f hm_eff_pos hC_nn hSymm hCorr
  exact ⟨hm_eff_pos, hgap.1, hgap.2.2⟩

end ObservableSensitiveTransferGap

end MathIR.YM.LocalBlockTransferContraction

-- ============================================================================
-- Kernel Axiom Audit (standard axioms only: propext, Classical.choice, Quot.sound)
-- ============================================================================

#print axioms MathIR.YM.LocalBlockTransferContraction.global_minorization_gap_vanishes_exponentially
#print axioms MathIR.YM.LocalBlockTransferContraction.global_minorization_gap_vanishes_pos_vol
#print axioms MathIR.YM.LocalBlockTransferContraction.blockwise_tensor_transfer_gap_volume_independent
#print axioms MathIR.YM.LocalBlockTransferContraction.perturbed_local_block_transfer_gap_uniform
#print axioms MathIR.YM.LocalBlockTransferContraction.block_tensor_plus_coupling_gap_uniform
#print axioms MathIR.YM.LocalBlockTransferContraction.observable_sensitive_transfer_gap_volume_uniform
#print axioms MathIR.YM.LocalBlockTransferContraction.vacOrtho_volume_uniform_gap_iff_correlator_exp_decay
#print axioms MathIR.YM.LocalBlockTransferContraction.dobrushin_decay_gives_volume_uniform_transfer_gap
#print axioms MathIR.YM.LocalBlockTransferContraction.finite_range_dobrushin_gives_volume_uniform_transfer_gap

#print axioms MathIR.YM.LocalBlockTransferContraction.selfAdjoint_all_powers_of_dyadic_correlator_decay
#print axioms MathIR.YM.LocalBlockTransferContraction.observable_sensitive_transfer_gap_volume_uniform_of_dyadic
