/-
  MathIR/YM/BridgeTwoPeriodicFirstDifference.lean
  -----------------------------------------------
  BRIDGE-2 option (b): the direct periodic difference-form route (dispatch assignment, radio
  seq 3459; interface review by the coordinator, seq 3464).  (`leanprover/lean4:v4.32.0`,
  Mathlib.)

  Setting: one finite box `(N, p)` at the eigenbasis level of
  `BridgeTwoMarkedThermalToVacuum` (summable energy eigenbasis `ψ_i`, energies `E i`, Perron
  vacuum `i₀`, mark weights `w j i = |⟨ψ_j, A ψ_i⟩|²`, `R = Θ − 2d`).  With
  `c(i,j) = e^{−R E_i} w j i ≥ 0` and the signed transition energy `ω(i,j) = E_j − E_i`,
    `Z · D^per(t) = perNum R t = Σ_{(i,j)} c(i,j) e^{−t ω(i,j)}`          (`perNum_eq_tsum_pair`),
  so the periodic first difference is
    `perNum R t − perNum R (t+s) = Σ c · e^{−tω} (1 − e^{−sω})`.
  The `ω = 0` terms vanish (`fd_zero`: the difference form kills every atom, including the
  vacuum one-point square), `ω < 0` terms are `≤ 0`, and `ω ≥ M` terms are `≤ e^{−tM} c`.

  Results (all KERNEL-CHECKED):
  * `perNum_firstDiff_le` (DF, no gap hypothesis): for `t, s ≥ 0` and every `M`,
      `perNum R t − perNum R (t+s) ≤ e^{−tM} · perNum R 0 + rem_{(0,M)}(t,s)`,
    where `rem` is the sum of `c · e^{−tω}(1 − e^{−sω})` over the open window `0 < ω < M`.
  * `rem_le`: `rem ≤ (1 − e^{−sM}) · Σ_{0<ω<M} c` (window weight; needs only `Summable c`).
  * `window_excited`: under a box gap (`E i₀ = 0`, `E i ≥ M` for `i ≠ i₀`, `E ≥ 0`), every pair in
    the window is excited→excited.
  * `perNum_firstDiff_le_bounded` (bounded marks): if `‖A ψ_i‖² = col w i ≤ K` for all `i`
    (e.g. `K = ‖A‖²`; a plaquette or phase word is a bounded operator), then
      `perNum R t − perNum R (t+s) ≤ K · (e^{−tM} · Z_R + (1 − e^{−sM}) · (Z_R − 1))`,
    with `Z_R = Zth E R` and `Z_R − 1 = excZ E R i₀`.
  * `perGram_firstDiff_le_bounded`: the same divided by `Z_Θ = Zth E Θ > 0`:
      `D^per(t) − D^per(t+s) ≤ K · (e^{−tM} · Z_R + (1 − e^{−sM}) · (Z_R − 1)) / Z_Θ`.
    The word enters only through the explicit prefactor `K`; the rate `M` is the box gap.

  Hand-off (WRITTEN, reviewed).  The consumer is
  `SU2BoxToDenseCoreGluingBridge.iterated_limit_firstDiff_generator_gap`.  Its
  `gram(2k) − gram(2k+1)` is `D(2ks) − D(2ks + s)`, so take `t = 2ks`.  The consumer's
  `e^{M_box·a_N}` factor absorbs rounding `t` and `s` to lattice multiples.
  - Constants.  Since `Z_Θ ≥ 1`, `Z_R/Z_Θ ≤ 1 + (Z_R − 1)`.  So take `C = K`, and let `ε` be the
    tail supremum over `N' ≥ N` of `K·(1 + e^{−tM})·(Z_R − 1)/Z_Θ`.  This `ε` decreases in `N`,
    which supplies the consumer's `Tendsto` for `ε`.  It needs
    `limsup_N Z_R(N, p_j) < ∞` at each `j`.
  - Uniformity.  `K` must be one constant for all `j`, `N` along the lattice words that
    approximate a generator `u`; it may depend on `u`.  Bare or smeared bounded words qualify:
    `‖A‖ ≤ Π sup|f_i|` with `‖T‖ ≤ 1`.  Renormalised composite fields, whose norm diverges as
    `a → 0`, do not.  `M` is instantiated as `M_box j`, a gap valid for all large `N` at fixed
    `j`.
  - Sufficient condition, not shown to be necessary:
      `lim_j limsup_N (Z_{R}(N, p_j) − 1) = 0`,
    where `Z_R = Tr(T^{R/a})/λ₀^{R/a}` is the vacuum-normalized periodic partition function.
    - UV side (inner `N → ∞`): the excited heat trace stays bounded as `a → 0`, i.e. a
      mesh-uniform count of low-lying box states.
    - IR side (outer `j`), heuristically: one-particle states give
      `≈ (LM)³ (RM)^{−3/2} e^{−RM}`, and multi-particle states give about `e^{Z₁} − 1`.
      On the isotropic box (`R ≍ L`) this tends to 0 once `LM → ∞` and the state-count bound
      holds.  An extensive trace bound does not suffice.
    With bounded marks, `excNum(u) ≤ K·(Z_{R−u} − 1)`, so through `abs_perGram_sub_vac_le` the
    same input, at period `R − t − s`, also gives the periodic→vacuum half of `hΔ_vol`.
  - The consumer also needs inputs this file does not supply: `hΔ_mesh`/`hΔ_vol`
    (convergence of the lattice first differences to the continuum vacuum Gram difference,
    i.e. H3 for differences plus the continuum identification), `hG` (dense span, H2/H6),
    and `S` a symmetric contraction (OS construction).
  - Trace reading: `perNum` is a trace only when `t + s ≤ R`, which holds eventually in `j` at
    fixed `k`.  Then `h1`, `h2` follow from bounded marks and summability of `Z_{R−t−s}`.

  classification: derived_lemma.  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - H1 (a uniform box gap), H0 for multi-slab marks, or the first missing inequality above.
  - Any statement about the actual SU(2) Wilson torus partition function; everything here is
    eigenbasis-level arithmetic.
  - Phase selection, and the limit-order hurdle (the bound is per finite box; the iterated
    limit is the consumer's).
  - Phase safety: the route assumes a unique vacuum, through H1 and `Z_R → 1`.  With
    near-degenerate tunnelling vacua `Z_R → n_vac > 1` and H1 fails.
-/
import MathIR.YM.BridgeTwoMarkedThermalToVacuum
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

set_option autoImplicit false

open scoped BigOperators

namespace MathIR.YM.BridgeTwoPeriodicFirstDifference

open MathIR.YM.BridgeTwoMarkedThermalToVacuum

noncomputable section

/-! ### The first-difference factor -/

/-- `e^{−tω} − e^{−(t+s)ω} = e^{−tω}(1 − e^{−sω})`. -/
def fd (t s ω : ℝ) : ℝ := Real.exp (-(t * ω)) - Real.exp (-((t + s) * ω))

lemma fd_eq (t s ω : ℝ) : fd t s ω = Real.exp (-(t * ω)) * (1 - Real.exp (-(s * ω))) := by
  unfold fd
  rw [mul_sub, mul_one, ← Real.exp_add]
  rw [show -(t * ω) + -(s * ω) = -((t + s) * ω) by ring]

/-- Atoms cancel: a zero signed energy contributes nothing to a first difference. -/
@[simp] lemma fd_zero (t s : ℝ) : fd t s 0 = 0 := by simp [fd]

lemma fd_nonpos {t s ω : ℝ} (hs : 0 ≤ s) (hω : ω ≤ 0) : fd t s ω ≤ 0 := by
  unfold fd
  rw [sub_nonpos]
  exact Real.exp_le_exp.mpr (by nlinarith)

lemma fd_le_of_ge {t s M ω : ℝ} (ht : 0 ≤ t) (hω : M ≤ ω) :
    fd t s ω ≤ Real.exp (-(t * M)) := by
  have h1 : fd t s ω ≤ Real.exp (-(t * ω)) := by
    unfold fd; linarith [Real.exp_pos (-((t + s) * ω))]
  exact h1.trans (Real.exp_le_exp.mpr (by nlinarith))

lemma fd_nonneg_of_pos {t s ω : ℝ} (hs : 0 ≤ s) (hω : 0 ≤ ω) : 0 ≤ fd t s ω := by
  rw [fd_eq]
  refine mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ?_)
  exact Real.exp_le_one_iff.mpr (by nlinarith)

lemma fd_le_window {t s M ω : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (h0 : 0 < ω) (hM : ω < M) :
    fd t s ω ≤ 1 - Real.exp (-(s * M)) := by
  rw [fd_eq]
  have h1 : Real.exp (-(t * ω)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h2 : 0 ≤ 1 - Real.exp (-(s * ω)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have h3 : Real.exp (-(s * M)) ≤ Real.exp (-(s * ω)) := Real.exp_le_exp.mpr (by nlinarith)
  calc Real.exp (-(t * ω)) * (1 - Real.exp (-(s * ω)))
      ≤ 1 * (1 - Real.exp (-(s * ω))) := mul_le_mul_of_nonneg_right h1 h2
    _ ≤ 1 - Real.exp (-(s * M)) := by linarith

/-! ### Abstract signed-energy sums -/

section Abstract

variable {κ : Type*}

/-- The open low-energy window `0 < ω < M`. -/
def window (ω : κ → ℝ) (M : ℝ) : Set κ := {p | 0 < ω p ∧ ω p < M}

/-- Remainder `Σ_{0<ω<M} c · e^{−tω}(1 − e^{−sω})`. -/
def rem (c ω : κ → ℝ) (t s M : ℝ) : ℝ :=
  ∑' p, (window ω M).indicator (fun p => c p * fd t s (ω p)) p

lemma term_le {c ω t s M : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    c * fd t s ω ≤
      Real.exp (-(t * M)) * c + (if 0 < ω ∧ ω < M then c * fd t s ω else 0) := by
  have hE : 0 ≤ Real.exp (-(t * M)) * c := mul_nonneg (Real.exp_pos _).le hc
  split_ifs with h
  · linarith
  · rcases not_and_or.mp h with h | h
    · have := mul_le_mul_of_nonneg_left (fd_nonpos (t := t) hs (not_lt.mp h)) hc
      linarith
    · have := mul_le_mul_of_nonneg_left (fd_le_of_ge (s := s) ht (not_lt.mp h)) hc
      linarith [mul_comm c (Real.exp (-(t * M)))]

/-- Abstract (DF). -/
theorem tsum_firstDiff_le (c ω : κ → ℝ) (hc : ∀ p, 0 ≤ c p) {t s M : ℝ} (ht : 0 ≤ t)
    (hs : 0 ≤ s) (h0 : Summable c) (h1 : Summable fun p => c p * Real.exp (-(t * ω p)))
    (h2 : Summable fun p => c p * Real.exp (-((t + s) * ω p))) :
    ∑' p, c p * Real.exp (-(t * ω p)) - ∑' p, c p * Real.exp (-((t + s) * ω p)) ≤
      Real.exp (-(t * M)) * ∑' p, c p + rem c ω t s M := by
  have hd : Summable fun p => c p * fd t s (ω p) := by
    simpa [fd, mul_sub] using h1.sub h2
  have hdi : Summable ((window ω M).indicator fun p => c p * fd t s (ω p)) :=
    hd.indicator _
  rw [← h1.tsum_sub h2, ← tsum_mul_left, rem, ← (h0.mul_left _).tsum_add hdi]
  refine (h1.sub h2).tsum_le_tsum (fun p => ?_) ((h0.mul_left _).add hdi)
  have := term_le (ω := ω p) (M := M) (hc p) ht hs
  simp only [Set.indicator_apply, window, Set.mem_setOf_eq]
  simpa [fd, mul_sub] using this

/-- Window bound: only the window weight `Σ_{0<ω<M} c` enters the remainder. -/
theorem rem_le (c ω : κ → ℝ) (hc : ∀ p, 0 ≤ c p) {t s M : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (h0 : Summable c) :
    rem c ω t s M ≤ (1 - Real.exp (-(s * M))) * ∑' p, (window ω M).indicator c p := by
  have hpt : ∀ p, (window ω M).indicator (fun p => c p * fd t s (ω p)) p ≤
      (1 - Real.exp (-(s * M))) * (window ω M).indicator c p := by
    intro p
    by_cases hp : p ∈ window ω M
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, mul_comm _ (c p)]
      exact mul_le_mul_of_nonneg_left (fd_le_window ht hs hp.1 hp.2) (hc p)
    · simp [Set.indicator_of_notMem hp]
  have hnn : ∀ p, 0 ≤ (window ω M).indicator (fun p => c p * fd t s (ω p)) p := by
    intro p
    by_cases hp : p ∈ window ω M
    · rw [Set.indicator_of_mem hp]
      exact mul_nonneg (hc p) (fd_nonneg_of_pos hs hp.1.le)
    · simp [Set.indicator_of_notMem hp]
  have hR : Summable fun p => (1 - Real.exp (-(s * M))) * (window ω M).indicator c p :=
    (h0.indicator _).mul_left _
  rw [rem, ← tsum_mul_left]
  exact (hR.of_nonneg_of_le hnn hpt).tsum_le_tsum hpt hR

end Abstract

/-! ### The periodic eigenbasis instance -/

section Concrete

variable {ι : Type*} (E : ι → ℝ) (w : ι → ι → ℝ)

/-- Thermal mark weight `c(i,j) = e^{−R E_i} w j i`. -/
def coef (R : ℝ) (p : ι × ι) : ℝ := Real.exp (-(R * E p.1)) * w p.2 p.1

/-- Signed transition energy `ω(i,j) = E_j − E_i`. -/
def omega (p : ι × ι) : ℝ := E p.2 - E p.1

lemma pair_eq (R u : ℝ) (i j : ι) :
    Real.exp (-((R - u) * E i)) * (Real.exp (-(u * E j)) * w j i) =
      coef E w R (i, j) * Real.exp (-(u * omega E (i, j))) := by
  unfold coef omega
  calc Real.exp (-((R - u) * E i)) * (Real.exp (-(u * E j)) * w j i)
      = Real.exp (-((R - u) * E i) + -(u * E j)) * w j i := by rw [Real.exp_add]; ring
    _ = Real.exp (-(R * E i) + -(u * (E j - E i))) * w j i := by
        rw [show -((R - u) * E i) + -(u * E j) = -(R * E i) + -(u * (E j - E i)) by ring]
    _ = _ := by rw [Real.exp_add]; ring

/-- `Z · D^per(u)` as a signed-energy sum over transitions. -/
lemma perNum_eq_tsum_pair {R u : ℝ}
    (h : Summable fun p : ι × ι => coef E w R p * Real.exp (-(u * omega E p))) :
    perNum E w R u = ∑' p, coef E w R p * Real.exp (-(u * omega E p)) := by
  rw [h.tsum_prod]
  unfold perNum inner
  congr 1
  funext i
  rw [← tsum_mul_left]
  congr 1
  funext j
  exact pair_eq E w R u i j

private theorem pair_sum_eq_cosh {ι : Type*} (E : ι → ℝ) (w : ι → ι → ℝ)
    (hsym : ∀ i j, w i j = w j i) (R t : ℝ) (p : ι × ι) :
    let F := fun p => coef E w R p * Real.exp (-(t * omega E p))
    F p + F p.swap =
      2 * Real.exp (-(R/2 * (E p.1 + E p.2))) * w p.2 p.1 *
        Real.cosh ((R/2-t)*(E p.2-E p.1)) := by
  intro F
  change Real.exp (-(R * E p.1)) * w p.2 p.1 * Real.exp (-(t * (E p.2 - E p.1))) +
    Real.exp (-(R * E p.2)) * w p.1 p.2 * Real.exp (-(t * (E p.1 - E p.2))) = _
  rw [hsym p.1 p.2, Real.cosh_eq]
  let c := -(R/2 * (E p.1 + E p.2))
  let a := (R/2-t)*(E p.2-E p.1)
  change _ = 2*Real.exp c*w p.2 p.1*((Real.exp a+Real.exp (-a))/2)
  have h₁ : Real.exp c * Real.exp a =
      Real.exp (-(R * E p.1)) * Real.exp (-(t * (E p.2 - E p.1))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [c,a]
    ring
  have h₂ : Real.exp c * Real.exp (-a) =
      Real.exp (-(R * E p.2)) * Real.exp (-(t * (E p.1 - E p.2))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [c,a]
    ring
  calc _ = w p.2 p.1 * (Real.exp c * Real.exp a + Real.exp c * Real.exp (-a)) := by
        rw [h₁,h₂]
        ring
    _ = _ := by ring

/-- At most halfway around the cycle, the autocorrelation of a self-adjoint
periodic mark decreases as the separation increases. -/
theorem perNum_antitone_to_midpoint {ι : Type*} (E : ι → ℝ) (w : ι → ι → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hsym : ∀ i j, w i j = w j i)
    {R t u : ℝ} (htu : t ≤ u) (hu : u ≤ R/2)
    (hts : Summable (fun p => coef E w R p * Real.exp (-(t * omega E p))))
    (hus : Summable (fun p => coef E w R p * Real.exp (-(u * omega E p)))) :
    perNum E w R u ≤ perNum E w R t := by
  let F (s : ℝ) (p : ι × ι) := coef E w R p * Real.exp (-(s * omega E p))
  have hSwap (s : ℝ) : (∑' p : ι × ι, F s p.swap) = ∑' p, F s p := by
    exact (Equiv.prodComm ι ι).tsum_eq (F s)
  have hl (p : ι × ι) : F u p + F u p.swap ≤ F t p + F t p.swap := by
    dsimp only [F]
    rw [pair_sum_eq_cosh E w hsym R u p, pair_sum_eq_cosh E w hsym R t p]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (hw p.2 p.1))
    apply Real.cosh_le_cosh.mpr
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu),
      abs_of_nonneg (sub_nonneg.mpr (htu.trans hu))]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have huF : Summable (F u) := hus
  have htF : Summable (F t) := hts
  have huSwap : Summable (fun p : ι × ι => F u p.swap) := huF.comp_injective Prod.swap_injective
  have htSwap : Summable (fun p : ι × ι => F t p.swap) := htF.comp_injective Prod.swap_injective
  have h := (huF.add huSwap).tsum_le_tsum hl (htF.add htSwap)
  have hAdd (s : ℝ) (hs : Summable (F s)) :
      (∑' p : ι × ι, (F s p + F s p.swap)) = (∑' p : ι × ι, F s p) + ∑' p : ι × ι, F s p := by
    have hsum := hs.tsum_add (hs.comp_injective Prod.swap_injective)
    change (∑' p : ι × ι, (F s p + F s p.swap)) =
      (∑' p : ι × ι, F s p) + ∑' p : ι × ι, F s p.swap at hsum
    rw [hSwap s] at hsum
    exact hsum
  rw [hAdd u huF, hAdd t htF] at h
  rw [perNum_eq_tsum_pair E w hus, perNum_eq_tsum_pair E w hts]
  change (∑' p, F u p) ≤ ∑' p, F t p
  linarith

/-- (DF) The exact periodic first-difference bound, with no gap hypothesis. -/
theorem perNum_firstDiff_le (hw : ∀ j i, 0 ≤ w j i) {R t s M : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (h0 : Summable (coef E w R))
    (h1 : Summable fun p => coef E w R p * Real.exp (-(t * omega E p)))
    (h2 : Summable fun p => coef E w R p * Real.exp (-((t + s) * omega E p))) :
    perNum E w R t - perNum E w R (t + s) ≤
      Real.exp (-(t * M)) * perNum E w R 0 + rem (coef E w R) (omega E) t s M := by
  have h0' : Summable fun p => coef E w R p * Real.exp (-(0 * omega E p)) := by simpa using h0
  rw [perNum_eq_tsum_pair E w h1, perNum_eq_tsum_pair E w h2, perNum_eq_tsum_pair E w h0']
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one]
  exact tsum_firstDiff_le _ _ (fun p => mul_nonneg (Real.exp_pos _).le (hw _ _)) ht hs h0 h1 h2

/-- Under a box gap every window transition is excited→excited. -/
theorem window_excited {i₀ : ι} (hE : ∀ i, 0 ≤ E i) (hE0 : E i₀ = 0) {M : ℝ}
    (hgap : ∀ i, i ≠ i₀ → M ≤ E i) {p : ι × ι} (hp : p ∈ window (omega E) M) :
    p.1 ≠ i₀ ∧ p.2 ≠ i₀ := by
  obtain ⟨hpos, hlt⟩ := hp
  unfold omega at hpos hlt
  constructor
  · intro h1
    rw [h1, hE0, sub_zero] at hpos hlt
    by_cases h2 : p.2 = i₀
    · rw [h2, hE0] at hpos; exact lt_irrefl _ hpos
    · exact absurd (hgap _ h2) (not_le.mpr hlt)
  · intro h2
    rw [h2, hE0] at hpos
    linarith [hE p.1]

/-- (DF) for bounded marks under a box gap:
`perNum R t − perNum R (t+s) ≤ K (e^{−tM} Z_R + (1 − e^{−sM})(Z_R − 1))`. -/
theorem perNum_firstDiff_le_bounded [DecidableEq ι] (hw : ∀ j i, 0 ≤ w j i)
    (hE : ∀ i, 0 ≤ E i) {i₀ : ι} (hE0 : E i₀ = 0) {M : ℝ} (hM : 0 ≤ M)
    (hgap : ∀ i, i ≠ i₀ → M ≤ E i) {K : ℝ}
    (hK : ∀ i, col w i ≤ K) {R t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hZ : Summable fun i => Real.exp (-(R * E i)))
    (h0 : Summable (coef E w R))
    (h1 : Summable fun p => coef E w R p * Real.exp (-(t * omega E p)))
    (h2 : Summable fun p => coef E w R p * Real.exp (-((t + s) * omega E p))) :
    perNum E w R t - perNum E w R (t + s) ≤
      K * (Real.exp (-(t * M)) * Zth E R + (1 - Real.exp (-(s * M))) * excZ E R i₀) := by
  have hc : ∀ p, 0 ≤ coef E w R p := fun p => mul_nonneg (Real.exp_pos _).le (hw _ _)
  have hcolnn : ∀ i, 0 ≤ col w i := fun i => tsum_nonneg fun j => hw j i
  -- main term: `perNum R 0 ≤ K · Z_R`
  have hmain : perNum E w R 0 ≤ K * Zth E R := by
    have hpt : ∀ i, Real.exp (-((R - 0) * E i)) * inner E w 0 i ≤
        K * Real.exp (-(R * E i)) := by
      intro i
      have : inner E w 0 i = col w i := by simp [inner, col]
      rw [this, sub_zero, mul_comm K]
      exact mul_le_mul_of_nonneg_left (hK i) (Real.exp_pos _).le
    have hnn : ∀ i, 0 ≤ Real.exp (-((R - 0) * E i)) * inner E w 0 i := fun i =>
      mul_nonneg (Real.exp_pos _).le (inner_nonneg hw 0 i)
    unfold perNum Zth
    rw [← tsum_mul_left]
    exact ((hZ.mul_left K).of_nonneg_of_le hnn hpt).tsum_le_tsum hpt (hZ.mul_left K)
  -- window weight ≤ excited-initial weight ≤ K · (Z_R − 1)
  have hexc : ∑' p, (window (omega E) M).indicator (coef E w R) p ≤ K * excZ E R i₀ := by
    set g : ι × ι → ℝ := fun p => if p.1 = i₀ then 0 else coef E w R p with hg
    have hgnn : ∀ p, 0 ≤ g p := fun p => by
      simp only [hg]; split_ifs
      · exact le_rfl
      · exact hc p
    have hgle : ∀ p, g p ≤ coef E w R p := fun p => by
      simp only [hg]; split_ifs
      · exact hc p
      · exact le_rfl
    have hgs : Summable g := h0.of_nonneg_of_le hgnn hgle
    have hind : ∀ p, (window (omega E) M).indicator (coef E w R) p ≤ g p := by
      intro p
      by_cases hp : p ∈ window (omega E) M
      · rw [Set.indicator_of_mem hp]
        simp only [hg, if_neg (window_excited E hE hE0 hgap hp).1, le_refl]
      · rw [Set.indicator_of_notMem hp]; exact hgnn p
    have hindnn : ∀ p, 0 ≤ (window (omega E) M).indicator (coef E w R) p := by
      intro p
      by_cases hp : p ∈ window (omega E) M
      · rw [Set.indicator_of_mem hp]; exact hc p
      · rw [Set.indicator_of_notMem hp]
    have hrow : ∀ i, ∑' j, g (i, j) =
        if i = i₀ then 0 else Real.exp (-(R * E i)) * col w i := by
      intro i
      by_cases hi : i = i₀
      · simp [hg, hi]
      · simp only [hg, if_neg hi, coef, col]
        rw [tsum_mul_left]
    have hzs : Summable fun i => if i = i₀ then (0 : ℝ) else K * Real.exp (-(R * E i)) := by
      have hK0 : 0 ≤ K := (hcolnn i₀).trans (hK i₀)
      refine (hZ.mul_left K).of_nonneg_of_le (fun i => ?_) (fun i => ?_)
      · split_ifs
        · exact le_rfl
        · exact mul_nonneg hK0 (Real.exp_pos _).le
      · split_ifs
        · exact mul_nonneg hK0 (Real.exp_pos _).le
        · exact le_rfl
    have hpt2 : ∀ i, (if i = i₀ then (0 : ℝ) else Real.exp (-(R * E i)) * col w i) ≤
        if i = i₀ then 0 else K * Real.exp (-(R * E i)) := by
      intro i
      split_ifs
      · exact le_rfl
      · rw [mul_comm K]; exact mul_le_mul_of_nonneg_left (hK i) (Real.exp_pos _).le
    have hnn2 : ∀ i, 0 ≤ (if i = i₀ then (0 : ℝ) else Real.exp (-(R * E i)) * col w i) := by
      intro i
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (Real.exp_pos _).le (hcolnn i)
    calc ∑' p, (window (omega E) M).indicator (coef E w R) p
        ≤ ∑' p, g p := ((hgs.of_nonneg_of_le hindnn hind)).tsum_le_tsum hind hgs
      _ = ∑' i, (if i = i₀ then 0 else Real.exp (-(R * E i)) * col w i) := by
          rw [hgs.tsum_prod]; exact tsum_congr hrow
      _ ≤ ∑' i, (if i = i₀ then 0 else K * Real.exp (-(R * E i))) :=
          (hzs.of_nonneg_of_le hnn2 hpt2).tsum_le_tsum hpt2 hzs
      _ = K * excZ E R i₀ := by
          unfold excZ
          rw [← tsum_mul_left]
          exact tsum_congr fun i => by split_ifs <;> simp
  have hDF := perNum_firstDiff_le E w (M := M) hw ht hs h0 h1 h2
  have hrem := rem_le (coef E w R) (omega E) hc (M := M) ht hs h0
  have hsM : 0 ≤ 1 - Real.exp (-(s * M)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have h3 := mul_le_mul_of_nonneg_left hexc hsM
  have h4 := mul_le_mul_of_nonneg_left hmain (Real.exp_pos (-(t * M))).le
  nlinarith [h3, h4, hrem, hDF]

/-- Normalized form: `D^per(t) − D^per(t+s) ≤ K (e^{−tM} Z_R + (1 − e^{−sM})(Z_R − 1)) / Z_Θ`. -/
theorem perGram_firstDiff_le_bounded [DecidableEq ι] (hw : ∀ j i, 0 ≤ w j i)
    (hE : ∀ i, 0 ≤ E i) {i₀ : ι} (hE0 : E i₀ = 0) {M : ℝ} (hM : 0 ≤ M)
    (hgap : ∀ i, i ≠ i₀ → M ≤ E i) {K : ℝ}
    (hK : ∀ i, col w i ≤ K) {R t s Θ : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hZΘ : 0 < Zth E Θ)
    (hZ : Summable fun i => Real.exp (-(R * E i)))
    (h0 : Summable (coef E w R))
    (h1 : Summable fun p => coef E w R p * Real.exp (-(t * omega E p)))
    (h2 : Summable fun p => coef E w R p * Real.exp (-((t + s) * omega E p))) :
    perGram E w R t Θ - perGram E w R (t + s) Θ ≤
      K * (Real.exp (-(t * M)) * Zth E R + (1 - Real.exp (-(s * M))) * excZ E R i₀) /
        Zth E Θ := by
  unfold perGram
  rw [← sub_div]
  exact div_le_div_of_nonneg_right
    (perNum_firstDiff_le_bounded E w hw hE hE0 hM hgap hK ht hs hZ h0 h1 h2) hZΘ.le

end Concrete

end

end MathIR.YM.BridgeTwoPeriodicFirstDifference

#print axioms MathIR.YM.BridgeTwoPeriodicFirstDifference.perNum_antitone_to_midpoint
#print axioms MathIR.YM.BridgeTwoPeriodicFirstDifference.perNum_firstDiff_le
#print axioms MathIR.YM.BridgeTwoPeriodicFirstDifference.rem_le
#print axioms MathIR.YM.BridgeTwoPeriodicFirstDifference.window_excited
#print axioms MathIR.YM.BridgeTwoPeriodicFirstDifference.perGram_firstDiff_le_bounded
