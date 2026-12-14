/-
  MathIR/YM/BridgeBackwardGeneratorGap.lean
  -----------------------------------------
  Backward end of the YM bridge round (agent BACKWARD, 2026-12-01): two spectral-calculus
  reductions for the continuum endpoint, proved for bounded symmetric operators on a real
  inner-product space without the spectral theorem (`leanprover/lean4:v4.32.0`, Mathlib).

  Part 1. Generator criterion (`generator_criterion`, `generator_criterion_iff`).
    `T` bounded symmetric, `Q` continuous linear, `ρ ≥ 0`, `G ⊆ H` a set whose LINEAR SPAN is
    dense.  If every `u ∈ G` has its own prefactor `C_u` and its own threshold such that
    `‖T^k (Q u)‖ ≤ C_u ρ^k` eventually in `k`, then `‖T (Q ψ)‖ ≤ ρ ‖Q ψ‖` for EVERY `ψ`.
    Two facts carry it: `k ↦ ‖T^k x‖` is log-convex, so a per-vector rate gives a
    prefactor-free one-step bound; and the set of vectors with an eventual rate-`ρ` bound
    is a submodule, so it contains the span of `G`.  For `Q = 1 - T` the hypothesis is a
    statement on second differences of the Gram function `D_u(n) = ⟪u, T^n u⟫`
    (`norm_sq_pow_one_sub_eq_secondDiff`):
        ‖T^k (u - T u)‖² = D_u(2k) - 2 D_u(2k+1) + D_u(2k+2),
    which involves only finite times and annihilates every `T`-invariant vector.  The
    conclusion then extends to the whole orthogonal complement of `ker (1 - T)` in a
    Hilbert space (`norm_apply_le_on_ker_orthogonal`).  When `T = S²` with `S` a symmetric
    contraction (an OS semigroup at time `s = 2·(s/2)`), first differences dominate second
    differences (`secondDiff_le_firstDiff`), so a per-word first-difference rate suffices
    (`generator_criterion_firstDiff`).

  Part 2. Phase transfer by positivity (`phase_transfer_quadratic`, `phase_transfer_nonneg`).
    `P` a symmetric idempotent, `S, T` symmetric with `P S = P` and `T P = P`, and
    `⟪φ, T φ⟫ ≤ ρ ‖φ‖²` on `ker P`.  Then for every vector `v`
        ⟪v, S T S v⟫ - ⟪v, P v⟫ ≤ ρ (⟪v, S S v⟫ - ⟪v, P v⟫),    0 ≤ ⟪v, S S v⟫ - ⟪v, P v⟫.
    With `S = E(t/2)`, `T = E(s)`, `v = A x` this is the operator inequality
    `0 ≤ Y(t+s) ≤ ρ Y(t)` for `Y(t) = P A* (E(t) - P) A P`.  Any positive functional on an
    algebra containing these operators (a character of the source's phase algebra) preserves
    it; that last step and the identification of characters with phase Grams are external.

  classification: conditional_reduction (abstract operator theory on a real inner-product
  space).
  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  Interpretation (written, standard spectral calculus, NOT kernel-checked here).  For an OS
  semigroup `E(t) = e^{-tH}` and `ρ = e^{-Ms}`, the conclusion of Part 1 with `T = E(s)` is
  `‖E(s)|_{(ker H)^⊥}‖ ≤ e^{-Ms}`, i.e. `spec(H) ∩ (0, M) = ∅`.

  what_it_does_not_establish:
  - No statement about the Wilson measure or the October construction.  The density of the
    span of matched words in the unselected OS space, the existence of the continuum Grams in
    the source order of limits, and the character / phase-algebra semantics are external
    inputs read from the pinned source (not verified here).
  - It does not prove any decay estimate; it identifies the weakest form of one.
  - Scope: exploratory research, not mlx2 runtime verification.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false

open Filter Topology
open scoped RealInnerProductSpace

namespace MathIR.YM.BridgeBackwardGeneratorGap

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Symmetry of a bounded operator for the real inner product. -/
def IsSymm (T : H →L[ℝ] H) : Prop := ∀ u v : H, ⟪T u, v⟫ = ⟪u, T v⟫

lemma pow_apply_succ (T : H →L[ℝ] H) (k : ℕ) (x : H) :
    (T ^ (k + 1)) x = T ((T ^ k) x) := by
  rw [pow_succ']; rfl

lemma pow_apply_succ' (T : H →L[ℝ] H) (k : ℕ) (x : H) :
    (T ^ (k + 1)) x = (T ^ k) (T x) := by
  rw [pow_succ]; rfl

lemma pow_apply_add (T : H →L[ℝ] H) (j k : ℕ) (x : H) :
    (T ^ (j + k)) x = (T ^ j) ((T ^ k) x) := by
  rw [pow_add]; rfl

lemma inner_pow_left {T : H →L[ℝ] H} (hT : IsSymm T) :
    ∀ (k : ℕ) (x y : H), ⟪(T ^ k) x, y⟫ = ⟪x, (T ^ k) y⟫
  | 0, x, y => by simp
  | k + 1, x, y => by
    rw [pow_apply_succ, hT, inner_pow_left hT k, pow_apply_succ']

/-- `‖T^k x‖² = ⟪x, T^{2k} x⟫`. -/
lemma norm_pow_sq {T : H →L[ℝ] H} (hT : IsSymm T) (k : ℕ) (x : H) :
    ‖(T ^ k) x‖ ^ 2 = ⟪x, (T ^ (2 * k)) x⟫ := by
  rw [← real_inner_self_eq_norm_sq, inner_pow_left hT, two_mul, pow_apply_add]

/-- Log-convexity: `‖T^{k+1} x‖² ≤ ‖T^k x‖ ‖T^{k+2} x‖`. -/
lemma norm_pow_succ_sq_le {T : H →L[ℝ] H} (hT : IsSymm T) (k : ℕ) (x : H) :
    ‖(T ^ (k + 1)) x‖ ^ 2 ≤ ‖(T ^ k) x‖ * ‖(T ^ (k + 2)) x‖ := by
  have h : ‖(T ^ (k + 1)) x‖ ^ 2 = ⟪(T ^ k) x, (T ^ (k + 2)) x⟫ := by
    rw [← real_inner_self_eq_norm_sq, show k + 2 = (k + 1) + 1 by ring, pow_apply_succ T (k + 1),
      pow_apply_succ T k, hT]
  rw [h]
  exact real_inner_le_norm _ _

/-- Ratio monotonicity: `‖T x‖ ‖T^k x‖ ≤ ‖x‖ ‖T^{k+1} x‖`. -/
lemma ratio_step {T : H →L[ℝ] H} (hT : IsSymm T) (x : H) :
    ∀ k : ℕ, ‖T x‖ * ‖(T ^ k) x‖ ≤ ‖x‖ * ‖(T ^ (k + 1)) x‖
  | 0 => by simp [mul_comm]
  | k + 1 => by
    have ih := ratio_step hT x k
    have hlc := norm_pow_succ_sq_le hT k x
    set a1 := ‖T x‖
    set a0 := ‖x‖
    set ak := ‖(T ^ k) x‖
    set b := ‖(T ^ (k + 1)) x‖
    set c := ‖(T ^ (k + 2)) x‖
    have ha1 : 0 ≤ a1 := norm_nonneg _
    have hc : 0 ≤ c := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    show a1 * b ≤ a0 * c
    rcases hb.eq_or_lt with hb0 | hbpos
    · rw [← hb0, mul_zero]; exact mul_nonneg (norm_nonneg _) hc
    · have key : (a1 * b) * b ≤ (a0 * c) * b := by
        calc (a1 * b) * b = a1 * b ^ 2 := by ring
          _ ≤ a1 * (ak * c) := mul_le_mul_of_nonneg_left hlc ha1
          _ = (a1 * ak) * c := by ring
          _ ≤ (a0 * b) * c := mul_le_mul_of_nonneg_right ih hc
          _ = (a0 * c) * b := by ring
      exact le_of_mul_le_mul_right key hbpos

/-- Geometric lower bound: `‖T x‖^k ‖x‖ ≤ ‖x‖^k ‖T^k x‖`. -/
lemma geom_lower {T : H →L[ℝ] H} (hT : IsSymm T) (x : H) :
    ∀ k : ℕ, ‖T x‖ ^ k * ‖x‖ ≤ ‖x‖ ^ k * ‖(T ^ k) x‖
  | 0 => by simp
  | k + 1 => by
    have ih := geom_lower hT x k
    have hr := ratio_step hT x k
    have h0 : 0 ≤ ‖x‖ ^ k := pow_nonneg (norm_nonneg _) _
    have h1 : 0 ≤ ‖T x‖ := norm_nonneg _
    calc ‖T x‖ ^ (k + 1) * ‖x‖ = ‖T x‖ * (‖T x‖ ^ k * ‖x‖) := by ring
      _ ≤ ‖T x‖ * (‖x‖ ^ k * ‖(T ^ k) x‖) := mul_le_mul_of_nonneg_left ih h1
      _ = ‖x‖ ^ k * (‖T x‖ * ‖(T ^ k) x‖) := by ring
      _ ≤ ‖x‖ ^ k * (‖x‖ * ‖(T ^ (k + 1)) x‖) := mul_le_mul_of_nonneg_left hr h0
      _ = ‖x‖ ^ (k + 1) * ‖(T ^ (k + 1)) x‖ := by ring

/-- If `a^k ≤ K b^k` for infinitely many `k`, with `a, b ≥ 0`, then `a ≤ b`. -/
lemma le_of_frequently_pow_le {a b K : ℝ} (hb : 0 ≤ b)
    (h : ∃ᶠ k in atTop, a ^ k ≤ K * b ^ k) : a ≤ b := by
  by_contra hlt'
  have hlt : b < a := lt_of_not_ge hlt'
  rcases hb.eq_or_lt with hb0 | hbpos
  · subst hb0
    have hev : ∀ᶠ k : ℕ in atTop, ¬ (a ^ k ≤ K * (0 : ℝ) ^ k) := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      rw [zero_pow (by omega), mul_zero, not_le]
      exact pow_pos hlt k
    exact h hev
  · have hq : 1 < a / b := (one_lt_div hbpos).2 hlt
    have ht := tendsto_pow_atTop_atTop_of_one_lt hq
    have hev : ∀ᶠ k : ℕ in atTop, ¬ (a ^ k ≤ K * b ^ k) := by
      filter_upwards [ht.eventually_gt_atTop K] with k hk
      rw [not_le]
      have hbk : 0 < b ^ k := pow_pos hbpos k
      rw [div_pow, lt_div_iff₀ hbk] at hk
      exact hk
    exact h hev

/-- **Per-vector rate ⇒ prefactor-free one-step bound.**  For symmetric `T`, if
`‖T^k x‖ ≤ C ρ^k` for infinitely many `k`, then `‖T x‖ ≤ ρ ‖x‖`. -/
theorem norm_apply_le_of_frequently_decay {T : H →L[ℝ] H} (hT : IsSymm T) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (x : H) {C : ℝ}
    (h : ∃ᶠ k in atTop, ‖(T ^ k) x‖ ≤ C * ρ ^ k) : ‖T x‖ ≤ ρ * ‖x‖ := by
  rcases (norm_nonneg x).eq_or_lt with hx0 | hxpos
  · have hx : x = 0 := norm_eq_zero.mp hx0.symm
    simp [hx]
  · set a0 := ‖x‖
    have hfreq : ∃ᶠ k in atTop, ‖T x‖ ^ k ≤ (C / a0) * (a0 * ρ) ^ k := by
      refine h.mono fun k hk => ?_
      have hg := geom_lower hT x k
      have h1 : ‖T x‖ ^ k * a0 ≤ a0 ^ k * (C * ρ ^ k) :=
        hg.trans (mul_le_mul_of_nonneg_left hk (pow_nonneg (norm_nonneg _) _))
      have h2 : ‖T x‖ ^ k ≤ a0 ^ k * (C * ρ ^ k) / a0 := by
        rw [le_div_iff₀ hxpos]; exact h1
      calc ‖T x‖ ^ k ≤ a0 ^ k * (C * ρ ^ k) / a0 := h2
        _ = (C / a0) * (a0 * ρ) ^ k := by rw [mul_pow]; field_simp
    have := le_of_frequently_pow_le (mul_nonneg hxpos.le hρ) hfreq
    linarith [this, mul_comm a0 ρ]

/-- The vectors whose `Q`-image has an eventual rate-`ρ` bound (with their own prefactor)
form a submodule. -/
def decaySubmodule (T Q : H →L[ℝ] H) (ρ : ℝ) : Submodule ℝ H where
  carrier := {ψ | ∃ C : ℝ, ∀ᶠ k in atTop, ‖(T ^ k) (Q ψ)‖ ≤ C * ρ ^ k}
  zero_mem' := ⟨0, Eventually.of_forall fun k => by simp⟩
  add_mem' := by
    rintro ψ φ ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
    refine ⟨C₁ + C₂, (h₁.and h₂).mono fun k hk => ?_⟩
    rw [map_add, map_add]
    calc ‖(T ^ k) (Q ψ) + (T ^ k) (Q φ)‖ ≤ ‖(T ^ k) (Q ψ)‖ + ‖(T ^ k) (Q φ)‖ :=
          norm_add_le _ _
      _ ≤ C₁ * ρ ^ k + C₂ * ρ ^ k := add_le_add hk.1 hk.2
      _ = (C₁ + C₂) * ρ ^ k := by ring
  smul_mem' := by
    rintro c ψ ⟨C, h⟩
    refine ⟨|c| * C, h.mono fun k hk => ?_⟩
    rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left hk (abs_nonneg c)

/-- **Generator criterion.**  Per-generator decay at a COMMON rate `ρ`, with prefactors and
thresholds depending on the generator, on a set `G` with dense linear span, gives the
one-step bound `‖T (Q ψ)‖ ≤ ρ ‖Q ψ‖` for every vector.  No finite linear combinations of
generators and no common prefactor are assumed. -/
theorem generator_criterion {T : H →L[ℝ] H} (hT : IsSymm T) (Q : H →L[ℝ] H) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (G : Set H) (hG : Dense (Submodule.span ℝ G : Set H))
    (hdec : ∀ u ∈ G, ∃ C : ℝ, ∀ᶠ k in atTop, ‖(T ^ k) (Q u)‖ ≤ C * ρ ^ k) :
    ∀ ψ : H, ‖T (Q ψ)‖ ≤ ρ * ‖Q ψ‖ := by
  have hspan : Submodule.span ℝ G ≤ decaySubmodule T Q ρ := Submodule.span_le.mpr hdec
  have hon : ∀ ψ ∈ (Submodule.span ℝ G : Set H), ‖T (Q ψ)‖ ≤ ρ * ‖Q ψ‖ := by
    intro ψ hψ
    obtain ⟨C, hC⟩ := hspan hψ
    exact norm_apply_le_of_frequently_decay hT hρ (Q ψ) hC.frequently
  have hclosed : IsClosed {ψ : H | ‖T (Q ψ)‖ ≤ ρ * ‖Q ψ‖} :=
    isClosed_le (continuous_norm.comp (T.continuous.comp Q.continuous))
      (continuous_const.mul (continuous_norm.comp Q.continuous))
  have hsub : (Set.univ : Set H) ⊆ {ψ : H | ‖T (Q ψ)‖ ≤ ρ * ‖Q ψ‖} := by
    rw [← hG.closure_eq]
    exact closure_minimal hon hclosed
  exact fun ψ => hsub (Set.mem_univ ψ)

lemma pow_comm_apply {T Q : H →L[ℝ] H} (hcomm : ∀ x, T (Q x) = Q (T x)) (u : H) :
    ∀ k : ℕ, (T ^ k) (Q u) = Q ((T ^ k) u)
  | 0 => by simp
  | j + 1 => by rw [pow_apply_succ, pow_comm_apply hcomm u j, hcomm, ← pow_apply_succ]

/-- Converse: if `Q` commutes with `T` and the one-step bound holds on the range of `Q`, every
vector decays with prefactor `‖Q u‖`. -/
theorem decay_of_one_step {T Q : H →L[ℝ] H} (hcomm : ∀ x, T (Q x) = Q (T x)) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hstep : ∀ ψ : H, ‖T (Q ψ)‖ ≤ ρ * ‖Q ψ‖) (u : H) :
    ∀ k : ℕ, ‖(T ^ k) (Q u)‖ ≤ ‖Q u‖ * ρ ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := decay_of_one_step hcomm hρ hstep u k
    have hc : (T ^ k) (Q u) = Q ((T ^ k) u) := pow_comm_apply hcomm u k
    calc ‖(T ^ (k + 1)) (Q u)‖ = ‖T ((T ^ k) (Q u))‖ := by rw [pow_apply_succ]
      _ = ‖T (Q ((T ^ k) u))‖ := by rw [hc]
      _ ≤ ρ * ‖Q ((T ^ k) u)‖ := hstep _
      _ = ρ * ‖(T ^ k) (Q u)‖ := by rw [hc]
      _ ≤ ρ * (‖Q u‖ * ρ ^ k) := mul_le_mul_of_nonneg_left ih hρ
      _ = ‖Q u‖ * ρ ^ (k + 1) := by ring

/-- `1 - T` as a continuous linear map. -/
abbrev oneSub (T : H →L[ℝ] H) : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - T

lemma oneSub_apply (T : H →L[ℝ] H) (x : H) : oneSub T x = x - T x := rfl

/-- **Generator criterion, second-difference form, iff.**  For symmetric `T`, `ρ ≥ 0` and `G`
with dense span: per-generator eventual decay `‖T^k (u - T u)‖ ≤ C_u ρ^k` holds for every
`u ∈ G` iff `‖T φ‖ ≤ ρ ‖φ‖` for every `φ` in the range of `1 - T`. -/
theorem generator_criterion_iff {T : H →L[ℝ] H} (hT : IsSymm T) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (G : Set H) (hG : Dense (Submodule.span ℝ G : Set H)) :
    (∀ u ∈ G, ∃ C : ℝ, ∀ᶠ k in atTop, ‖(T ^ k) (oneSub T u)‖ ≤ C * ρ ^ k) ↔
      ∀ ψ : H, ‖T (oneSub T ψ)‖ ≤ ρ * ‖oneSub T ψ‖ := by
  constructor
  · exact generator_criterion hT (oneSub T) hρ G hG
  · intro h u _
    refine ⟨‖oneSub T u‖, Eventually.of_forall fun k => ?_⟩
    have hcomm : ∀ x, T (oneSub T x) = oneSub T (T x) := by
      intro x; rw [oneSub_apply, oneSub_apply, map_sub]
    exact decay_of_one_step hcomm hρ h u k

/-- The Gram function `D_u(n) = ⟪u, T^n u⟫`. -/
def gram (T : H →L[ℝ] H) (u : H) (n : ℕ) : ℝ := ⟪u, (T ^ n) u⟫

/-- `‖T^k (u - T u)‖² = D_u(2k) - 2 D_u(2k+1) + D_u(2k+2)`. -/
theorem norm_sq_pow_one_sub_eq_secondDiff {T : H →L[ℝ] H} (hT : IsSymm T) (k : ℕ) (u : H) :
    ‖(T ^ k) (oneSub T u)‖ ^ 2 =
      gram T u (2 * k) - 2 * gram T u (2 * k + 1) + gram T u (2 * k + 2) := by
  rw [norm_pow_sq hT]
  have hTu : ∀ n, (T ^ n) (T u) = (T ^ (n + 1)) u := fun n => (pow_apply_succ' T n u).symm
  have hsym : ⟪T u, (T ^ (2 * k)) u⟫ = ⟪u, (T ^ (2 * k + 1)) u⟫ := by
    rw [hT, ← pow_apply_succ]
  simp only [oneSub_apply, map_sub, inner_sub_left, inner_sub_right, hTu, gram]
  rw [hsym, show ⟪T u, (T ^ (2 * k + 1)) u⟫ = ⟪u, (T ^ (2 * k + 2)) u⟫ by
    rw [hT, ← pow_apply_succ]]
  ring

/-- **Generator criterion on Gram data.**  If every generator's second difference decays at
the common rate `ρ²` (`D_u(2k) - 2D_u(2k+1) + D_u(2k+2) ≤ C_u ρ^{2k}` eventually), then
`‖T φ‖ ≤ ρ ‖φ‖` on the range of `1 - T`. -/
theorem generator_criterion_secondDiff {T : H →L[ℝ] H} (hT : IsSymm T) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (G : Set H) (hG : Dense (Submodule.span ℝ G : Set H))
    (hdec : ∀ u ∈ G, ∃ C : ℝ, ∀ᶠ k in atTop,
      gram T u (2 * k) - 2 * gram T u (2 * k + 1) + gram T u (2 * k + 2) ≤ C * ρ ^ (2 * k)) :
    ∀ ψ : H, ‖T (oneSub T ψ)‖ ≤ ρ * ‖oneSub T ψ‖ := by
  refine generator_criterion hT (oneSub T) hρ G hG fun u hu => ?_
  obtain ⟨C, hC⟩ := hdec u hu
  refine ⟨Real.sqrt C, hC.mono fun k hk => ?_⟩
  rw [← norm_sq_pow_one_sub_eq_secondDiff hT] at hk
  have hρk : 0 ≤ ρ ^ k := pow_nonneg hρ k
  calc ‖(T ^ k) (oneSub T u)‖ = Real.sqrt (‖(T ^ k) (oneSub T u)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (C * ρ ^ (2 * k)) := Real.sqrt_le_sqrt hk
    _ = Real.sqrt C * ρ ^ k := by
        rw [Real.sqrt_mul' C (pow_nonneg hρ _), pow_mul, show (ρ ^ 2) ^ k = (ρ ^ k) ^ 2 by ring,
          Real.sqrt_sq hρk]

/-- When `T = S ∘ S` with `S` symmetric and contractive, second differences of `D` are bounded
by first differences: `D(2k) - 2D(2k+1) + D(2k+2) ≤ D(2k) - D(2k+1)`. -/
theorem secondDiff_le_firstDiff {S : H →L[ℝ] H} (hS : IsSymm S) (hSc : ∀ x, ‖S x‖ ≤ ‖x‖)
    (k : ℕ) (u : H) :
    gram (S * S) u (2 * k) - 2 * gram (S * S) u (2 * k + 1) + gram (S * S) u (2 * k + 2) ≤
      gram (S * S) u (2 * k) - gram (S * S) u (2 * k + 1) := by
  have hSS : ∀ n, (S * S) ^ n = S ^ (2 * n) := fun n => by rw [← pow_two, ← pow_mul]
  have hD : ∀ n, gram (S * S) u n = ‖(S ^ n) u‖ ^ 2 := by
    intro n; rw [gram, hSS, norm_pow_sq hS]
  have hmono : gram (S * S) u (2 * k + 2) ≤ gram (S * S) u (2 * k + 1) := by
    rw [hD, hD, show 2 * k + 2 = (2 * k + 1) + 1 by ring, pow_apply_succ]
    have h := hSc ((S ^ (2 * k + 1)) u)
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith

/-- **Generator criterion, first-difference form** (Codex's dissipation quantity, per word).
For `T = S ∘ S`, `S` a symmetric contraction: per-generator `D_u(2k) - D_u(2k+1) ≤ C_u ρ^{2k}`
eventually implies `‖T φ‖ ≤ ρ ‖φ‖` on the range of `1 - T`. -/
theorem generator_criterion_firstDiff {S : H →L[ℝ] H} (hS : IsSymm S)
    (hSc : ∀ x, ‖S x‖ ≤ ‖x‖) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (G : Set H) (hG : Dense (Submodule.span ℝ G : Set H))
    (hdec : ∀ u ∈ G, ∃ C : ℝ, ∀ᶠ k in atTop,
      gram (S * S) u (2 * k) - gram (S * S) u (2 * k + 1) ≤ C * ρ ^ (2 * k)) :
    ∀ ψ : H, ‖(S * S) (oneSub (S * S) ψ)‖ ≤ ρ * ‖oneSub (S * S) ψ‖ := by
  have hT : IsSymm (S * S) := fun u v => by
    show ⟪S (S u), v⟫ = ⟪u, S (S v)⟫
    rw [hS, hS]
  refine generator_criterion_secondDiff hT hρ G hG fun u hu => ?_
  obtain ⟨C, hC⟩ := hdec u hu
  exact ⟨C, hC.mono fun k hk => (secondDiff_le_firstDiff hS hSc k u).trans hk⟩

/-- In a Hilbert space the bound on the range of `1 - T` extends to the orthogonal complement
of the invariant space `ker (1 - T)`: the vacuum-complement statement. -/
theorem norm_apply_le_on_ker_orthogonal [CompleteSpace H] {T : H →L[ℝ] H} (hT : IsSymm T)
    {ρ : ℝ} (hstep : ∀ ψ : H, ‖T (oneSub T ψ)‖ ≤ ρ * ‖oneSub T ψ‖) :
    ∀ φ ∈ (LinearMap.ker (oneSub T : H →ₗ[ℝ] H))ᗮ, ‖T φ‖ ≤ ρ * ‖φ‖ := by
  set A : H →ₗ[ℝ] H := (oneSub T : H →ₗ[ℝ] H)
  set R : Submodule ℝ H := LinearMap.range A
  have hRk : Rᗮ ≤ LinearMap.ker A := by
    intro y hy
    rw [Submodule.mem_orthogonal] at hy
    have hA : ∀ x, ⟪x, A y⟫ = 0 := by
      intro x
      have h := hy (A x) ⟨x, rfl⟩
      have hsymA : ⟪A x, y⟫ = ⟪x, A y⟫ := by
        simp only [A, ContinuousLinearMap.coe_coe, oneSub_apply, inner_sub_left,
          inner_sub_right]
        rw [hT]
      rw [← hsymA]; exact h
    have := hA (A y)
    exact LinearMap.mem_ker.mpr (inner_self_eq_zero.mp this)
  have hle : (LinearMap.ker A)ᗮ ≤ R.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    exact Submodule.orthogonal_le hRk
  have hR : ∀ φ ∈ (R : Set H), ‖T φ‖ ≤ ρ * ‖φ‖ := by
    rintro φ ⟨ψ, rfl⟩
    exact hstep ψ
  have hclosed : IsClosed {φ : H | ‖T φ‖ ≤ ρ * ‖φ‖} :=
    isClosed_le (continuous_norm.comp T.continuous) (continuous_const.mul continuous_norm)
  intro φ hφ
  have hcl : φ ∈ closure (R : Set H) := by
    rw [← Submodule.topologicalClosure_coe]; exact hle hφ
  exact closure_minimal hR hclosed hcl

/-- `T^k P = P` when `T P = P`. -/
lemma pow_apply_fixed {T P : H →L[ℝ] H} (hTP : ∀ x, T (P x) = P x) (x : H) :
    ∀ k : ℕ, (T ^ k) (P x) = P x
  | 0 => by simp
  | k + 1 => by rw [pow_apply_succ, pow_apply_fixed hTP x k, hTP]

/-- `‖T^k (u - P u)‖² = ⟪u, T^{2k} u⟫ - ⟪u, P u⟫` for the projection `P` onto invariant vectors. -/
theorem norm_sq_pow_vacuumSubtracted {T P : H →L[ℝ] H} (hT : IsSymm T) (hP : IsSymm P)
    (hPP : ∀ x, P (P x) = P x) (hTP : ∀ x, T (P x) = P x) (k : ℕ) (u : H) :
    ‖(T ^ k) (u - P u)‖ ^ 2 = ⟪u, (T ^ (2 * k)) u⟫ - ⟪u, P u⟫ := by
  have hfix := pow_apply_fixed hTP u k
  have hcross : ⟪(T ^ k) u, P u⟫ = ⟪u, P u⟫ := by rw [inner_pow_left hT, hfix]
  have hPu : ⟪P u, P u⟫ = ⟪u, P u⟫ := by rw [hP, hPP]
  rw [map_sub, hfix, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_sub_right, real_inner_self_eq_norm_sq ((T ^ k) u), norm_pow_sq hT, hcross,
    real_inner_comm ((T ^ k) u) (P u), hcross, hPu]
  ring

/-- **Generator criterion, vacuum-subtracted form** (the shape of the source field
`Completed.heat`, with the power `s^{-2}` replaced by `ρ^{2k}`): if every generator obeys
`⟪u, T^{2k} u⟫ - ⟪u, P u⟫ ≤ C_u ρ^{2k}` eventually, then `‖T φ‖ ≤ ρ ‖φ‖` for every `φ ∈ ker P`. -/
theorem generator_criterion_vacuumSubtracted {T P : H →L[ℝ] H} (hT : IsSymm T) (hP : IsSymm P)
    (hPP : ∀ x, P (P x) = P x) (hTP : ∀ x, T (P x) = P x) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (G : Set H) (hG : Dense (Submodule.span ℝ G : Set H))
    (hdec : ∀ u ∈ G, ∃ C : ℝ, ∀ᶠ k in atTop,
      ⟪u, (T ^ (2 * k)) u⟫ - ⟪u, P u⟫ ≤ C * ρ ^ (2 * k)) :
    ∀ φ : H, P φ = 0 → ‖T φ‖ ≤ ρ * ‖φ‖ := by
  have hstep := generator_criterion hT (ContinuousLinearMap.id ℝ H - P) hρ G hG (by
    intro u hu
    obtain ⟨C, hC⟩ := hdec u hu
    refine ⟨Real.sqrt C, hC.mono fun k hk => ?_⟩
    have hsq := norm_sq_pow_vacuumSubtracted hT hP hPP hTP k u
    have hk' : ‖(T ^ k) (u - P u)‖ ^ 2 ≤ C * ρ ^ (2 * k) := hsq ▸ hk
    have hρk : 0 ≤ ρ ^ k := pow_nonneg hρ k
    show ‖(T ^ k) (u - P u)‖ ≤ Real.sqrt C * ρ ^ k
    calc ‖(T ^ k) (u - P u)‖ = Real.sqrt (‖(T ^ k) (u - P u)‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (C * ρ ^ (2 * k)) := Real.sqrt_le_sqrt hk'
      _ = Real.sqrt C * ρ ^ k := by
          rw [Real.sqrt_mul' C (pow_nonneg hρ _), pow_mul,
            show (ρ ^ 2) ^ k = (ρ ^ k) ^ 2 by ring, Real.sqrt_sq hρk])
  intro φ hφ
  have h := hstep φ
  have hq : (ContinuousLinearMap.id ℝ H - P) φ = φ := by
    show φ - P φ = φ
    rw [hφ, sub_zero]
  rw [hq] at h
  exact h

/-! ### Part 2: phase transfer by positivity -/

/-- **Phase transfer, quadratic form.**  Unselected gap on `ker P` ⇒ the operator inequality
`Y(t+s) ≤ ρ Y(t)` for `Y = ⟪v, S · S v⟫ - ⟪v, P v⟫`, for every vector `v`. -/
theorem phase_transfer_quadratic {P S T : H →L[ℝ] H}
    (hP : IsSymm P) (hPP : ∀ x, P (P x) = P x)
    (hS : IsSymm S) (hPS : ∀ x, P (S x) = P x)
    (hT : IsSymm T) (hTP : ∀ x, T (P x) = P x)
    {ρ : ℝ} (hgap : ∀ φ, P φ = 0 → ⟪φ, T φ⟫ ≤ ρ * ‖φ‖ ^ 2) (v : H) :
    ⟪v, S (T (S v))⟫ - ⟪v, P v⟫ ≤ ρ * (⟪v, S (S v)⟫ - ⟪v, P v⟫) := by
  set w := S v - P v with hw
  have hPw : P w = 0 := by rw [hw, map_sub, hPS, hPP, sub_self]
  have hSv : S v = P v + w := by rw [hw]; abel
  have hwP : ⟪w, P v⟫ = 0 := by rw [← hP, hPw, inner_zero_left]
  have hPvw : ⟪P v, w⟫ = 0 := by rw [real_inner_comm, hwP]
  have hvPv : ⟪v, P v⟫ = ⟪P v, P v⟫ := by rw [hP, hPP]
  have hTw : ⟪P v, T w⟫ = 0 := by rw [← hT, hTP, hPvw]
  have h1 : ⟪v, S (T (S v))⟫ = ⟪P v, P v⟫ + ⟪w, T w⟫ := by
    rw [← hS, hSv, map_add, hTP, inner_add_left, inner_add_right, inner_add_right, hTw, hwP]
    ring
  have h2 : ⟪v, S (S v)⟫ = ⟪P v, P v⟫ + ‖w‖ ^ 2 := by
    rw [← hS, hSv, inner_add_left, inner_add_right, inner_add_right, hPvw, hwP,
      real_inner_self_eq_norm_sq w]
    ring
  rw [h1, h2, hvPv]
  have := hgap w hPw
  linarith

/-- Nonnegativity companion: `0 ≤ ⟪v, S S v⟫ - ⟪v, P v⟫`. -/
theorem phase_transfer_nonneg {P S : H →L[ℝ] H}
    (hP : IsSymm P) (hPP : ∀ x, P (P x) = P x)
    (hS : IsSymm S) (hPS : ∀ x, P (S x) = P x) (v : H) :
    0 ≤ ⟪v, S (S v)⟫ - ⟪v, P v⟫ := by
  set w := S v - P v with hw
  have hPw : P w = 0 := by rw [hw, map_sub, hPS, hPP, sub_self]
  have hSv : S v = P v + w := by rw [hw]; abel
  have hwP : ⟪w, P v⟫ = 0 := by rw [← hP, hPw, inner_zero_left]
  have hPvw : ⟪P v, w⟫ = 0 := by rw [real_inner_comm, hwP]
  have hvPv : ⟪v, P v⟫ = ⟪P v, P v⟫ := by rw [hP, hPP]
  have h2 : ⟪v, S (S v)⟫ = ⟪P v, P v⟫ + ‖w‖ ^ 2 := by
    rw [← hS, hSv, inner_add_left, inner_add_right, inner_add_right, hPvw, hwP,
      real_inner_self_eq_norm_sq w]
    ring
  rw [h2, hvPv]
  nlinarith [sq_nonneg ‖w‖]

end

end MathIR.YM.BridgeBackwardGeneratorGap

#print axioms MathIR.YM.BridgeBackwardGeneratorGap.norm_apply_le_of_frequently_decay
#print axioms MathIR.YM.BridgeBackwardGeneratorGap.generator_criterion
#print axioms MathIR.YM.BridgeBackwardGeneratorGap.generator_criterion_iff
#print axioms MathIR.YM.BridgeBackwardGeneratorGap.generator_criterion_secondDiff
#print axioms MathIR.YM.BridgeBackwardGeneratorGap.generator_criterion_firstDiff
#print axioms MathIR.YM.BridgeBackwardGeneratorGap.norm_apply_le_on_ker_orthogonal
#print axioms MathIR.YM.BridgeBackwardGeneratorGap.generator_criterion_vacuumSubtracted
#print axioms MathIR.YM.BridgeBackwardGeneratorGap.phase_transfer_quadratic
#print axioms MathIR.YM.BridgeBackwardGeneratorGap.phase_transfer_nonneg
