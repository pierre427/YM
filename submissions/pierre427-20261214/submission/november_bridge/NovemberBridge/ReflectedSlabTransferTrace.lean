/-
  NovemberBridge/ReflectedSlabTransferTrace.lean
  Lean 4.32.0 | scope: exploratory_research | classification: bookkeeping

  Reflected slab-pair Wilson moments as cyclic transfer traces, and their finite decay
  ====================================================================================

  Classification: bookkeeping. No new estimate on the Wilson measure is proved here. Every
  analytic input is either an existing exact identity (the cyclic trace ratio with the integrated
  Polyakov seam, `novWilsonLaw_time3_reflectedTwoSlab_spectral_pos`) or an explicit hypothesis.

  Gauge group: defining SU(2) only (`NovSUtwo`, spatial torus `spatialTorus3D l`).

  What is proved (all at finite lattice side `L ≥ 3`, `0 ≤ β`):
  1. `reflectedSlabPair_eq_reflectedMoment`: for a bounded `w`-step slab mark `M` on the window
     `[a, a + w]` of the native time axis `3` (`1 ≤ a`), the literal Wilson moment
     `∫ F(θU) F_j(U)` with `θ = novTime3MirrorLinks` equals `reflectedMoment l M β (2a + j)`,
     the moment of `(M^θ on [0, w], M on [w + 2a + j, 2w + 2a + j])`, when `2w + 2a + j < L`.
     `reflectedMoment_eq_ratio` writes it as the normalized spectral ratio
     `N(L - 2w - Δ, Δ) / Z_L` of the physical transfer eigen-data, with the lattice
     powers kept literally (no mesh rescaling, no `a_N^{-d}` removed).
  2. `reflectedMoment_firstDiff_le`: under the physical transfer gap `λ_1 ≤ e^{-μ} λ_0`,
     `|R(Δ) - R(Δ+s)| ≤ e^{-μ(Δ-k₀)} R(k₀) + e^{-μ(L'-Δ-s-k₀)} R(L'-k₀) + 2(Q_row+Q_col)·Exc(L'-2k₀)`
     with `L' = L - 2w`. The prefactors are literal moments at positive separations `k₀` and
     `L' - k₀`, not the zero-separation norm `‖A ψ₀‖²`. The last term is the excited-excited
     (thermal wrap-around) block.
  3. `reflectedMoment_family_firstDiff_le`: along any indexed family with `m a_N ≤ μ_N`,
     `a_N k₀_N ≤ t₀` and `R_N(k₀_N), R_N(L'_N - k₀_N) ≤ B` (an explicit hypothesis), the bound
     `K e^{-m a_N Δ} + K e^{-m a_N (L'_N - Δ - s)} + ε_N` holds with `K = B e^{m t₀}` independent
     of `N` and of the period. That uniformity comes entirely from the assumed uniform `B`,
     `t₀` and `m`: the theorem applies the single-lattice bound at each `N`, and `a_N` is a free
     real parameter here, not tied to a mesh (`m = 0` or `a_N ≤ 0` make the hypotheses trivial).
     `B` is meant at physical separations of order `t₀`; for marks carrying `a_N^{-d}` factors a
     uniform `B` at separations near two lattice steps is a strong assumption.
  4. Non-vacuity of the gap hypothesis: `exists_physTransferGap` (some `μ > 0` on every finite
     torus, volume-dependent) and `physTransferGap_strongCoupling` (`μ = -log((7/√3)β)`, uniform
     in `L` in lattice units, for `7β < √3`).

  5. `reflectedMoment_eq_native`: in the seam-avoiding range `reflectedMoment` is literally
     `nativeReflectedSlabPair` (`NativeReflectedSlabFirstDifference`), so the two modules
     treat the same Wilson moment. Consequently `reflectedMoment_nonneg` is derived from
     `nativeReflectedSlabPair_nonneg`, and `reflectedMoment_firstDiff_le_native` gives the
     gap-free, thermal-free bound `(k+1)(R(d+ks) - R(d+(k+1)s)) ≤ R(d)` on this same object
     (`0 ≤ β`, gauge-invariant mark, `0 < d`, `2w + d + (k+1)s + 2 ≤ L`). That bound needs no
     transfer gap but yields only polynomial `1/(k+1)` decay of first differences, not the
     exponential decay of item 2.

  What is not established:
  - The thermal term `ε_N = 2(Q_row+Q_col)·excitedBoltzmann(L'-2k₀)` is not shown to be small or
    uniform in `N`. The only unconditional choice `Q = M.bound²` carries the mark's sup norm,
    which for `Family.O` insertions contains the mesh factor `a_N^{-d}`. Two routes to
    `ε_N → 0` are visible: a period-to-infinity limit at fixed `N` before `N → ∞`, which is the
    opposite of the November order and so cannot feed
    `matched_invariantMassGap_of_finiteMoment_firstDiff_error`; or a uniform-in-`N` bound on
    `excitedBoltzmann(L'_N - 2k₀_N)` and `Q` at fixed physical period, which is open analysis
    (a bound on excited Boltzmann weights, not bookkeeping). As it stands this module's `ε_N`
    does not discharge that theorem's error hypothesis.
  - No volume-independent weak-coupling rate or mesh-uniform physical rate is established.
    The uniform strong-coupling rate is in lattice units.
  - The uniform bound `B` on positive-separation moments is a hypothesis, not proved.
  - Word class: the identification covers observables of the form `novTime3SlabMark` of a
    `BoundedSlabMark` (real-valued, bounded, measurable, read on slices `[a, a+w]` and the
    temporal links between them). It does not prove that the literal `YM.Word` finite moments
    built from `roundedPointNodes` and token reflection (`YM.Word.reflect`) are of this form:
    the ceiling rounding of reflected nodes can differ from the mirror of forward nodes by one
    lattice step, and the `reflectedToken` versus `C.book.adj` correspondence is not formalized
    here. Complex-valued words are not treated.
-/
import Mathlib.Topology.Algebra.InfiniteSum.Real
import MathIR.YM.SU2PhysicalStrongCouplingGapBridge
import NovemberBridge.FamilyOMultiSliceWilsonTrace
import NovemberBridge.FamilyOExponentialDecayBridge
import NovemberBridge.NativeReflectedSlabFirstDifference

set_option autoImplicit false

noncomputable section

namespace NovemberBridge

namespace ReflectedSlabTransferTrace

open Filter

-- ============================================================================
-- Section 1: Abstract reflected spectral first-difference bound
-- ============================================================================

section AbstractSpectral

/-- Data of a reflected two-slab spectral expansion in normalized variables. `ρ i` is the
normalized eigenvalue `λ_i / λ_{i₀}`, `c i j ≥ 0` is the squared matrix element of the mark
between eigenvectors `i` and `j`, `q = e^{-μ}` is the gap factor, and `B` bounds row and
column sums of `c`. -/
structure SpectralPairData (ι : Type*) where
  ρ : ι → ℝ
  c : ι → ι → ℝ
  i₀ : ι
  q : ℝ
  B : ℝ
  ρ_nonneg : ∀ i, 0 ≤ ρ i
  ρ_i₀ : ρ i₀ = 1
  q_nonneg : 0 ≤ q
  q_le_one : q ≤ 1
  gap : ∀ i, i ≠ i₀ → ρ i ≤ q
  sq_summable : Summable (fun i => ρ i ^ 2)
  c_nonneg : ∀ i j, 0 ≤ c i j
  row_summable : ∀ i, Summable (c i)
  row_le : ∀ i, ∑' j, c i j ≤ B
  col_summable : ∀ j, Summable (fun i => c i j)
  col_le : ∀ j, ∑' i, c i j ≤ B

namespace SpectralPairData

variable {ι : Type*} [DecidableEq ι] (D : SpectralPairData ι)

/-- Inner sum `∑_j ρ_j^q c_{ij}`. -/
def inner (q : ℕ) (i : ι) : ℝ := ∑' j, D.ρ j ^ q * D.c i j

/-- Reflected numerator `N(p, q) = ∑_i ρ_i^p ∑_j ρ_j^q c_{ij}`. -/
def numer (p q : ℕ) : ℝ := ∑' i, D.ρ i ^ p * D.inner q i

/-- Vacuum-to-excited block `∑_{j ≠ i₀} ρ_j^q c_{i₀ j}`. -/
def b0s (q : ℕ) : ℝ := ∑' j, if j = D.i₀ then 0 else D.ρ j ^ q * D.c D.i₀ j

/-- Excited-to-vacuum (wrap-around) block `∑_{i ≠ i₀} ρ_i^p c_{i i₀}`. -/
def bs0 (p : ℕ) : ℝ := ∑' i, if i = D.i₀ then 0 else D.ρ i ^ p * D.c i D.i₀

/-- Excited inner row sum `∑_{j ≠ i₀} ρ_j^q c_{ij}`. -/
def exRow (q : ℕ) (i : ι) : ℝ := ∑' j, if j = D.i₀ then 0 else D.ρ j ^ q * D.c i j

/-- Excited inner column sum `∑_{i ≠ i₀} ρ_i^q c_{ij}`. -/
def exCol (q : ℕ) (j : ι) : ℝ := ∑' i, if i = D.i₀ then 0 else D.ρ i ^ q * D.c i j

/-- Excited-excited block `∑_{i ≠ i₀} ρ_i^p ∑_{j ≠ i₀} ρ_j^q c_{ij}`. -/
def bss (p q : ℕ) : ℝ := ∑' i, if i = D.i₀ then 0 else D.ρ i ^ p * D.exRow q i

/-- Excited Boltzmann sum `∑_{i ≠ i₀} ρ_i^n`. -/
def exc (n : ℕ) : ℝ := ∑' i, if i = D.i₀ then 0 else D.ρ i ^ n

lemma ρ_le_one (i : ι) : D.ρ i ≤ 1 := by
  by_cases h : i = D.i₀
  · rw [h, D.ρ_i₀]
  · exact (D.gap i h).trans D.q_le_one

lemma pow_le_one' (i : ι) (n : ℕ) : D.ρ i ^ n ≤ 1 :=
  pow_le_one₀ (D.ρ_nonneg i) (D.ρ_le_one i)

omit [DecidableEq ι] in
lemma pow_nonneg' (i : ι) (n : ℕ) : 0 ≤ D.ρ i ^ n := pow_nonneg (D.ρ_nonneg i) n

lemma summable_pow {n : ℕ} (hn : 2 ≤ n) : Summable (fun i => D.ρ i ^ n) :=
  D.sq_summable.of_nonneg_of_le (fun i => D.pow_nonneg' i n)
    (fun i => pow_le_pow_of_le_one (D.ρ_nonneg i) (D.ρ_le_one i) hn)

lemma ite_nonneg {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (i : ι) :
    0 ≤ (if i = D.i₀ then 0 else f i) := by
  split_ifs
  · exact le_rfl
  · exact hf i

lemma ite_le {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (i : ι) :
    (if i = D.i₀ then 0 else f i) ≤ f i := by
  split_ifs
  · exact hf i
  · exact le_rfl

lemma summable_ite {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hs : Summable f) :
    Summable (fun i => if i = D.i₀ then 0 else f i) :=
  hs.of_nonneg_of_le (D.ite_nonneg hf) (D.ite_le hf)

lemma summable_row_pow (q : ℕ) (i : ι) : Summable (fun j => D.ρ j ^ q * D.c i j) :=
  (D.row_summable i).of_nonneg_of_le (fun j => mul_nonneg (D.pow_nonneg' j q) (D.c_nonneg i j))
    (fun j => mul_le_of_le_one_left (D.c_nonneg i j) (D.pow_le_one' j q))

lemma summable_col_pow (q : ℕ) (j : ι) : Summable (fun i => D.ρ i ^ q * D.c i j) :=
  (D.col_summable j).of_nonneg_of_le (fun i => mul_nonneg (D.pow_nonneg' i q) (D.c_nonneg i j))
    (fun i => mul_le_of_le_one_left (D.c_nonneg i j) (D.pow_le_one' i q))

omit [DecidableEq ι] in
lemma inner_nonneg (q : ℕ) (i : ι) : 0 ≤ D.inner q i :=
  tsum_nonneg fun j => mul_nonneg (D.pow_nonneg' j q) (D.c_nonneg i j)

lemma inner_le (q : ℕ) (i : ι) : D.inner q i ≤ D.B :=
  ((D.summable_row_pow q i).tsum_le_tsum
    (fun j => mul_le_of_le_one_left (D.c_nonneg i j) (D.pow_le_one' j q))
    (D.row_summable i)).trans (D.row_le i)

lemma exRow_nonneg (q : ℕ) (i : ι) : 0 ≤ D.exRow q i :=
  tsum_nonneg (D.ite_nonneg fun j => mul_nonneg (D.pow_nonneg' j q) (D.c_nonneg i j))

lemma exCol_nonneg (q : ℕ) (j : ι) : 0 ≤ D.exCol q j :=
  tsum_nonneg (D.ite_nonneg fun i => mul_nonneg (D.pow_nonneg' i q) (D.c_nonneg i j))

lemma exRow_le_inner (q : ℕ) (i : ι) : D.exRow q i ≤ D.inner q i :=
  (D.summable_ite (fun j => mul_nonneg (D.pow_nonneg' j q) (D.c_nonneg i j))
    (D.summable_row_pow q i)).tsum_le_tsum
    (D.ite_le fun j => mul_nonneg (D.pow_nonneg' j q) (D.c_nonneg i j)) (D.summable_row_pow q i)

lemma exRow_le (q : ℕ) (i : ι) : D.exRow q i ≤ D.B := (D.exRow_le_inner q i).trans (D.inner_le q i)

lemma b0s_nonneg (q : ℕ) : 0 ≤ D.b0s q := D.exRow_nonneg q D.i₀

lemma bs0_nonneg (p : ℕ) : 0 ≤ D.bs0 p :=
  tsum_nonneg (D.ite_nonneg fun i => mul_nonneg (D.pow_nonneg' i p) (D.c_nonneg i D.i₀))

lemma bss_nonneg (p q : ℕ) : 0 ≤ D.bss p q :=
  tsum_nonneg (D.ite_nonneg fun i => mul_nonneg (D.pow_nonneg' i p) (D.exRow_nonneg q i))

lemma exc_nonneg (n : ℕ) : 0 ≤ D.exc n :=
  tsum_nonneg (D.ite_nonneg fun i => D.pow_nonneg' i n)

omit [DecidableEq ι] in
lemma vac_nonneg : 0 ≤ D.c D.i₀ D.i₀ := D.c_nonneg _ _

/-- Exact four-block decomposition `N(p, q) = c_{i₀ i₀} + b0s q + bs0 p + bss p q` (`p ≥ 2`). -/
theorem numer_eq_blocks {p : ℕ} (hp : 2 ≤ p) (q : ℕ) :
    D.numer p q = D.c D.i₀ D.i₀ + D.b0s q + D.bs0 p + D.bss p q := by
  have hinner : ∀ i, D.inner q i = D.c i D.i₀ + D.exRow q i := by
    intro i
    unfold inner exRow
    rw [(D.summable_row_pow q i).tsum_eq_add_tsum_ite D.i₀, D.ρ_i₀, one_pow, one_mul]
  have hsumm_outer : Summable (fun i => D.ρ i ^ p * D.inner q i) :=
    ((D.summable_pow hp).mul_right D.B).of_nonneg_of_le
      (fun i => mul_nonneg (D.pow_nonneg' i p) (D.inner_nonneg q i))
      (fun i => mul_le_mul_of_nonneg_left (D.inner_le q i) (D.pow_nonneg' i p))
  have hs1 : Summable (fun i => if i = D.i₀ then 0 else D.ρ i ^ p * D.c i D.i₀) :=
    D.summable_ite (fun i => mul_nonneg (D.pow_nonneg' i p) (D.c_nonneg i D.i₀))
      (D.summable_col_pow p D.i₀)
  have hs2 : Summable (fun i => if i = D.i₀ then 0 else D.ρ i ^ p * D.exRow q i) :=
    D.summable_ite (fun i => mul_nonneg (D.pow_nonneg' i p) (D.exRow_nonneg q i))
      (((D.summable_pow hp).mul_right D.B).of_nonneg_of_le
        (fun i => mul_nonneg (D.pow_nonneg' i p) (D.exRow_nonneg q i))
        (fun i => mul_le_mul_of_nonneg_left (D.exRow_le q i) (D.pow_nonneg' i p)))
  unfold numer
  rw [hsumm_outer.tsum_eq_add_tsum_ite D.i₀, D.ρ_i₀, one_pow, one_mul, hinner D.i₀]
  have hsplit : (fun i => if i = D.i₀ then (0 : ℝ) else D.ρ i ^ p * D.inner q i) =
      fun i => (if i = D.i₀ then 0 else D.ρ i ^ p * D.c i D.i₀) +
        (if i = D.i₀ then 0 else D.ρ i ^ p * D.exRow q i) := by
    funext i
    split_ifs
    · simp
    · rw [hinner i, mul_add]
  rw [hsplit, hs1.tsum_add hs2]
  unfold b0s bs0 bss exRow
  ring

lemma numer_nonneg {p : ℕ} (hp : 2 ≤ p) (q : ℕ) : 0 ≤ D.numer p q := by
  rw [D.numer_eq_blocks hp q]
  linarith [D.vac_nonneg, D.b0s_nonneg q, D.bs0_nonneg p, D.bss_nonneg p q]

lemma b0s_le_numer {p : ℕ} (hp : 2 ≤ p) (q : ℕ) : D.b0s q ≤ D.numer p q := by
  rw [D.numer_eq_blocks hp q]
  linarith [D.vac_nonneg, D.bs0_nonneg p, D.bss_nonneg p q]

lemma bs0_le_numer {p : ℕ} (hp : 2 ≤ p) (q : ℕ) : D.bs0 p ≤ D.numer p q := by
  rw [D.numer_eq_blocks hp q]
  linarith [D.vac_nonneg, D.b0s_nonneg q, D.bss_nonneg p q]

omit [DecidableEq ι] in
/-- Excited eigenvalues contract: `ρ_j^k ≤ q^{k - k₀} ρ_j^{k₀}` for `j ≠ i₀`, `k₀ ≤ k`. -/
lemma pow_le_gap {k₀ k : ℕ} (hk : k₀ ≤ k) {j : ι} (hj : j ≠ D.i₀) :
    D.ρ j ^ k ≤ D.q ^ (k - k₀) * D.ρ j ^ k₀ := by
  have hsplit : D.ρ j ^ k = D.ρ j ^ (k - k₀) * D.ρ j ^ k₀ := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (D.ρ_nonneg j) (D.gap j hj) _)
    (D.pow_nonneg' j k₀)

/-- Gap contraction of the vacuum-to-excited block. -/
theorem b0s_le_gap {k₀ k : ℕ} (hk : k₀ ≤ k) : D.b0s k ≤ D.q ^ (k - k₀) * D.b0s k₀ := by
  unfold b0s
  rw [← tsum_mul_left]
  have hs₀ := D.summable_ite (fun j => mul_nonneg (D.pow_nonneg' j k₀) (D.c_nonneg D.i₀ j))
    (D.summable_row_pow k₀ D.i₀)
  refine (D.summable_ite (fun j => mul_nonneg (D.pow_nonneg' j k) (D.c_nonneg D.i₀ j))
    (D.summable_row_pow k D.i₀)).tsum_le_tsum (fun j => ?_) (hs₀.mul_left _)
  by_cases hj : j = D.i₀
  · simp [hj]
  · simp only [if_neg hj]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (D.pow_le_gap hk hj) (D.c_nonneg _ _)

/-- Gap contraction of the excited-to-vacuum (wrap-around) block. -/
theorem bs0_le_gap {k₀ k : ℕ} (hk : k₀ ≤ k) : D.bs0 k ≤ D.q ^ (k - k₀) * D.bs0 k₀ := by
  unfold bs0
  rw [← tsum_mul_left]
  have hs₀ := D.summable_ite (fun i => mul_nonneg (D.pow_nonneg' i k₀) (D.c_nonneg i D.i₀))
    (D.summable_col_pow k₀ D.i₀)
  refine (D.summable_ite (fun i => mul_nonneg (D.pow_nonneg' i k) (D.c_nonneg i D.i₀))
    (D.summable_col_pow k D.i₀)).tsum_le_tsum (fun i => ?_) (hs₀.mul_left _)
  by_cases hi : i = D.i₀
  · simp [hi]
  · simp only [if_neg hi]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (D.pow_le_gap hk hi) (D.c_nonneg _ _)

lemma b0s_anti {k k' : ℕ} (hk : k ≤ k') : D.b0s k' ≤ D.b0s k :=
  (D.b0s_le_gap hk).trans (mul_le_of_le_one_left (D.b0s_nonneg k)
    (pow_le_one₀ D.q_nonneg D.q_le_one))

lemma bs0_anti {k k' : ℕ} (hk : k ≤ k') : D.bs0 k' ≤ D.bs0 k :=
  (D.bs0_le_gap hk).trans (mul_le_of_le_one_left (D.bs0_nonneg k)
    (pow_le_one₀ D.q_nonneg D.q_le_one))

/-- Elementary interpolation: `x^a y^b ≤ x^(a+b) + y^(a+b)` for `0 ≤ x, y ≤ 1`. -/
lemma pow_mul_pow_le_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (a b : ℕ) :
    x ^ a * y ^ b ≤ x ^ (a + b) + y ^ (a + b) := by
  rcases le_total x y with hxy | hxy
  · have h1 : x ^ a * y ^ b ≤ y ^ a * y ^ b :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxy a) (pow_nonneg hy b)
    rw [← pow_add] at h1
    linarith [pow_nonneg hx (a + b)]
  · have h1 : x ^ a * y ^ b ≤ x ^ a * x ^ b :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hxy b) (pow_nonneg hx a)
    rw [← pow_add] at h1
    linarith [pow_nonneg hy (a + b)]

/-- **Excited-excited (thermal) block bound.** For `k₀ ≤ p`, `k₀ ≤ q`, `n = p + q - 2 k₀ ≥ 2`,
`bss p q ≤ (Q_row + Q_col) · exc n`, where `Q_row`, `Q_col` bound the `k₀`-smoothed excited row
and column sums `ρ_i^{k₀} ∑_{j ≠ i₀} ρ_j^{k₀} c_{ij}` and `ρ_j^{k₀} ∑_{i ≠ i₀} ρ_i^{k₀} c_{ij}`. -/
theorem bss_le {k₀ p q n : ℕ} (hp : k₀ ≤ p) (hq : k₀ ≤ q) (hn : p + q = n + 2 * k₀)
    (hn2 : 2 ≤ n) {Qr Qc : ℝ}
    (hQr : ∀ i, i ≠ D.i₀ → D.ρ i ^ k₀ * D.exRow k₀ i ≤ Qr)
    (hQc : ∀ j, j ≠ D.i₀ → D.ρ j ^ k₀ * D.exCol k₀ j ≤ Qc) :
    D.bss p q ≤ (Qr + Qc) * D.exc n := by
  classical
  -- weights
  set w : ι → ι → ℝ := fun i j =>
    if i = D.i₀ then 0 else if j = D.i₀ then 0 else D.ρ i ^ k₀ * D.ρ j ^ k₀ * D.c i j with hw
  have hw_nonneg : ∀ i j, 0 ≤ w i j := by
    intro i j; simp only [hw]; split_ifs
    · exact le_rfl
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (D.pow_nonneg' i k₀) (D.pow_nonneg' j k₀)) (D.c_nonneg i j)
  have hw_le : ∀ i j, w i j ≤ D.c i j := by
    intro i j; simp only [hw]; split_ifs
    · exact D.c_nonneg i j
    · exact D.c_nonneg i j
    · calc D.ρ i ^ k₀ * D.ρ j ^ k₀ * D.c i j ≤ 1 * 1 * D.c i j := by
            apply mul_le_mul_of_nonneg_right _ (D.c_nonneg i j)
            exact mul_le_mul (D.pow_le_one' i k₀) (D.pow_le_one' j k₀) (D.pow_nonneg' j k₀)
              zero_le_one
        _ = D.c i j := by ring
  set F : ι → ι → ℝ := fun i j =>
    if i = D.i₀ then 0 else if j = D.i₀ then 0 else D.ρ i ^ p * D.ρ j ^ q * D.c i j with hF
  set G1 : ι → ι → ℝ := fun i j => D.ρ i ^ n * w i j with hG1
  set G2 : ι → ι → ℝ := fun i j => D.ρ j ^ n * w i j with hG2
  have hFle : ∀ i j, F i j ≤ G1 i j + G2 i j := by
    intro i j
    simp only [hF, hG1, hG2, hw]
    split_ifs
    · simp
    · simp
    · have hsp : D.ρ i ^ p * D.ρ j ^ q * D.c i j =
          (D.ρ i ^ (p - k₀) * D.ρ j ^ (q - k₀)) * (D.ρ i ^ k₀ * D.ρ j ^ k₀ * D.c i j) := by
        have e1 : D.ρ i ^ p = D.ρ i ^ (p - k₀) * D.ρ i ^ k₀ := by
          rw [← pow_add, Nat.sub_add_cancel hp]
        have e2 : D.ρ j ^ q = D.ρ j ^ (q - k₀) * D.ρ j ^ k₀ := by
          rw [← pow_add, Nat.sub_add_cancel hq]
        rw [e1, e2]; ring
      have hab : (p - k₀) + (q - k₀) = n := by omega
      have hint := pow_mul_pow_le_add (D.ρ_nonneg i) (D.ρ_nonneg j) (p - k₀) (q - k₀)
      rw [hab] at hint
      rw [hsp, ← add_mul]
      exact mul_le_mul_of_nonneg_right hint
        (mul_nonneg (mul_nonneg (D.pow_nonneg' i k₀) (D.pow_nonneg' j k₀)) (D.c_nonneg i j))
  have hF_nonneg : ∀ i j, 0 ≤ F i j := by
    intro i j; simp only [hF]; split_ifs
    · exact le_rfl
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (D.pow_nonneg' i p) (D.pow_nonneg' j q)) (D.c_nonneg i j)
  have hG1_nonneg : ∀ i j, 0 ≤ G1 i j := fun i j => mul_nonneg (D.pow_nonneg' i n) (hw_nonneg i j)
  have hG2_nonneg : ∀ i j, 0 ≤ G2 i j := fun i j => mul_nonneg (D.pow_nonneg' j n) (hw_nonneg i j)
  -- row summabilities
  have hG1_row : ∀ i, Summable (G1 i) := fun i =>
    ((D.row_summable i).mul_left (D.ρ i ^ n)).of_nonneg_of_le (hG1_nonneg i)
      (fun j => mul_le_mul_of_nonneg_left (hw_le i j) (D.pow_nonneg' i n))
  have hG2_row : ∀ i, Summable (G2 i) := fun i =>
    (D.row_summable i).of_nonneg_of_le (hG2_nonneg i)
      (fun j => (mul_le_of_le_one_left (hw_nonneg i j) (D.pow_le_one' j n)).trans (hw_le i j))
  have hF_row : ∀ i, Summable (F i) := fun i =>
    ((hG1_row i).add (hG2_row i)).of_nonneg_of_le (hF_nonneg i) (hFle i)
  have hG2_col : ∀ j, Summable (fun i => G2 i j) := fun j =>
    ((D.col_summable j).mul_left (D.ρ j ^ n)).of_nonneg_of_le (fun i => hG2_nonneg i j)
      (fun i => mul_le_mul_of_nonneg_left (hw_le i j) (D.pow_nonneg' j n))
  -- row sums of G1
  have hG1_sum : ∀ i, ∑' j, G1 i j ≤ (if i = D.i₀ then 0 else D.ρ i ^ n * Qr) := by
    intro i
    by_cases hi : i = D.i₀
    · simp [hG1, hw, hi]
    · rw [if_neg hi]
      have heq : ∑' j, G1 i j = D.ρ i ^ n * (D.ρ i ^ k₀ * D.exRow k₀ i) := by
        simp only [hG1, hw, if_neg hi]
        rw [tsum_mul_left]
        congr 1
        unfold exRow
        rw [← tsum_mul_left]
        refine tsum_congr fun j => ?_
        split_ifs
        · simp
        · ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (hQr i hi) (D.pow_nonneg' i n)
  -- column sums of G2
  have hG2_sum : ∀ j, ∑' i, G2 i j ≤ (if j = D.i₀ then 0 else D.ρ j ^ n * Qc) := by
    intro j
    by_cases hj : j = D.i₀
    · simp [hG2, hw, hj]
    · rw [if_neg hj]
      have heq : ∑' i, G2 i j = D.ρ j ^ n * (D.ρ j ^ k₀ * D.exCol k₀ j) := by
        simp only [hG2, hw]
        rw [tsum_mul_left]
        congr 1
        unfold exCol
        rw [← tsum_mul_left]
        refine tsum_congr fun i => ?_
        by_cases hi : i = D.i₀
        · simp [hi]
        · simp only [if_neg hi, if_neg hj]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (hQc j hj) (D.pow_nonneg' j n)
  have hsumm_n := D.summable_pow hn2
  have hexc_r : Summable (fun i => if i = D.i₀ then 0 else D.ρ i ^ n * Qr) := by
    have h := (D.summable_ite (fun i => D.pow_nonneg' i n) hsumm_n).mul_right Qr
    refine h.congr fun i => ?_
    split_ifs <;> simp
  have hexc_c : Summable (fun i => if i = D.i₀ then 0 else D.ρ i ^ n * Qc) := by
    have h := (D.summable_ite (fun i => D.pow_nonneg' i n) hsumm_n).mul_right Qc
    refine h.congr fun i => ?_
    split_ifs <;> simp
  have hexc_r_eq : ∑' i, (if i = D.i₀ then 0 else D.ρ i ^ n * Qr) = Qr * D.exc n := by
    unfold exc
    rw [← tsum_mul_left]
    refine tsum_congr fun i => ?_
    split_ifs <;> ring
  have hexc_c_eq : ∑' i, (if i = D.i₀ then 0 else D.ρ i ^ n * Qc) = Qc * D.exc n := by
    unfold exc
    rw [← tsum_mul_left]
    refine tsum_congr fun i => ?_
    split_ifs <;> ring
  -- outer summabilities
  have hG1_outer : Summable (fun i => ∑' j, G1 i j) :=
    hexc_r.of_nonneg_of_le (fun i => tsum_nonneg (hG1_nonneg i)) hG1_sum
  have hG2_outer_col : Summable (fun j => ∑' i, G2 i j) :=
    hexc_c.of_nonneg_of_le (fun j => tsum_nonneg fun i => hG2_nonneg i j) hG2_sum
  -- joint summability of G2 and Fubini
  have hG2_joint : Summable (Function.uncurry G2) := by
    have hswap : Summable (fun x : ι × ι => G2 x.2 x.1) :=
      (summable_prod_of_nonneg (fun x => hG2_nonneg x.2 x.1)).mpr ⟨hG2_col, hG2_outer_col⟩
    have := (Equiv.prodComm ι ι).summable_iff.mpr hswap
    refine this.congr fun x => ?_
    rfl
  have hG2_outer : Summable (fun i => ∑' j, G2 i j) := hG2_joint.prod
  have hcomm : ∑' i, ∑' j, G2 i j = ∑' j, ∑' i, G2 i j := (hG2_joint.tsum_comm).symm
  -- bss as double sum of F
  have hbss : D.bss p q = ∑' i, ∑' j, F i j := by
    unfold bss exRow
    refine tsum_congr fun i => ?_
    by_cases hi : i = D.i₀
    · simp [hF, hi]
    · simp only [hF, if_neg hi]
      rw [← tsum_mul_left]
      refine tsum_congr fun j => ?_
      split_ifs
      · simp
      · ring
  have hF_outer : Summable (fun i => ∑' j, F i j) :=
    (hG1_outer.add hG2_outer).of_nonneg_of_le (fun i => tsum_nonneg (hF_nonneg i))
      (fun i => by
        rw [← (hG1_row i).tsum_add (hG2_row i)]
        exact (hF_row i).tsum_le_tsum (hFle i) ((hG1_row i).add (hG2_row i)))
  rw [hbss]
  calc ∑' i, ∑' j, F i j ≤ ∑' i, (∑' j, G1 i j + ∑' j, G2 i j) := by
        refine hF_outer.tsum_le_tsum (fun i => ?_) (hG1_outer.add hG2_outer)
        rw [← (hG1_row i).tsum_add (hG2_row i)]
        exact (hF_row i).tsum_le_tsum (hFle i) ((hG1_row i).add (hG2_row i))
    _ = ∑' i, ∑' j, G1 i j + ∑' j, ∑' i, G2 i j := by
        rw [hG1_outer.tsum_add hG2_outer, hcomm]
    _ ≤ Qr * D.exc n + Qc * D.exc n := by
        apply add_le_add
        · rw [← hexc_r_eq]; exact hG1_outer.tsum_le_tsum hG1_sum hexc_r
        · rw [← hexc_c_eq]; exact hG2_outer_col.tsum_le_tsum hG2_sum hexc_c
    _ = (Qr + Qc) * D.exc n := by ring

/-- Reflected ratio at separation `k` on a cycle of free length `Lf`:
`R(k) = N(Lf - k, k) / Z`. -/
def ratio (Lf : ℕ) (Z : ℝ) (k : ℕ) : ℝ := D.numer (Lf - k) k / Z

/-- **Abstract reflected first-difference bound with positive-separation prefactors.**
For `2 ≤ k₀ ≤ Δ`, `Δ + s + k₀ ≤ Lf`, `2 k₀ + 2 ≤ Lf` and `1 ≤ Z`:
`|R(Δ) - R(Δ + s)| ≤ q^{Δ - k₀} R(k₀) + q^{Lf - (Δ + s) - k₀} R(Lf - k₀)
  + 2 (Q_row + Q_col) exc(Lf - 2 k₀)`. -/
theorem ratio_firstDiff_le {Lf k₀ Δ s : ℕ} {Z : ℝ} (hZ : 1 ≤ Z) (hk₀ : 2 ≤ k₀)
    (hΔ : k₀ ≤ Δ) (hL : Δ + s + k₀ ≤ Lf) (hL2 : 2 * k₀ + 2 ≤ Lf) {Qr Qc : ℝ}
    (hQr : ∀ i, i ≠ D.i₀ → D.ρ i ^ k₀ * D.exRow k₀ i ≤ Qr)
    (hQc : ∀ j, j ≠ D.i₀ → D.ρ j ^ k₀ * D.exCol k₀ j ≤ Qc) :
    |D.ratio Lf Z Δ - D.ratio Lf Z (Δ + s)| ≤
      D.q ^ (Δ - k₀) * D.ratio Lf Z k₀ +
        D.q ^ (Lf - (Δ + s) - k₀) * D.ratio Lf Z (Lf - k₀) +
        2 * ((Qr + Qc) * D.exc (Lf - 2 * k₀)) := by
  have hZpos : 0 < Z := lt_of_lt_of_le zero_lt_one hZ
  have h1 := D.numer_eq_blocks (p := Lf - Δ) (by omega) Δ
  have h2 := D.numer_eq_blocks (p := Lf - (Δ + s)) (by omega) (Δ + s)
  have hb1 := D.bss_le (k₀ := k₀) (p := Lf - Δ) (q := Δ) (n := Lf - 2 * k₀) (by omega) hΔ
    (by omega) (by omega) hQr hQc
  have hb2 := D.bss_le (k₀ := k₀) (p := Lf - (Δ + s)) (q := Δ + s) (n := Lf - 2 * k₀)
    (by omega) (by omega) (by omega) (by omega) hQr hQc
  have hbss1 := D.bss_nonneg (Lf - Δ) Δ
  have hbss2 := D.bss_nonneg (Lf - (Δ + s)) (Δ + s)
  -- vacuum-to-excited block
  have hb0 : D.b0s Δ ≤ D.q ^ (Δ - k₀) * D.numer (Lf - k₀) k₀ :=
    (D.b0s_le_gap hΔ).trans (mul_le_mul_of_nonneg_left (D.b0s_le_numer (by omega) k₀)
      (pow_nonneg D.q_nonneg _))
  have hb0' : D.b0s (Δ + s) ≤ D.b0s Δ := D.b0s_anti (by omega)
  -- wrap-around block
  have hs0 : D.bs0 (Lf - (Δ + s)) ≤ D.q ^ (Lf - (Δ + s) - k₀) * D.numer k₀ (Lf - k₀) :=
    (D.bs0_le_gap (by omega)).trans (mul_le_mul_of_nonneg_left (D.bs0_le_numer hk₀ _)
      (pow_nonneg D.q_nonneg _))
  have hs0' : D.bs0 (Lf - Δ) ≤ D.bs0 (Lf - (Δ + s)) := D.bs0_anti (by omega)
  have hnn0 := D.b0s_nonneg (Δ + s)
  have hnn1 := D.bs0_nonneg (Lf - Δ)
  have hexc := D.exc_nonneg (Lf - 2 * k₀)
  have hQ : 0 ≤ (Qr + Qc) * D.exc (Lf - 2 * k₀) := hbss1.trans hb1
  -- numerator difference
  have hdiff : |D.numer (Lf - Δ) Δ - D.numer (Lf - (Δ + s)) (Δ + s)| ≤
      D.q ^ (Δ - k₀) * D.numer (Lf - k₀) k₀ +
        D.q ^ (Lf - (Δ + s) - k₀) * D.numer k₀ (Lf - k₀) +
        2 * ((Qr + Qc) * D.exc (Lf - 2 * k₀)) := by
    rw [h1, h2, abs_le]
    constructor <;> nlinarith
  have hLk : Lf - (Lf - k₀) = k₀ := by omega
  unfold ratio
  rw [hLk, ← sub_div, abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos]
  have hn1 := D.numer_nonneg (p := Lf - k₀) (by omega) k₀
  have hn2 := D.numer_nonneg (p := k₀) hk₀ (Lf - k₀)
  have hexpand : (D.q ^ (Δ - k₀) * (D.numer (Lf - k₀) k₀ / Z) +
        D.q ^ (Lf - (Δ + s) - k₀) * (D.numer k₀ (Lf - k₀) / Z) +
        2 * ((Qr + Qc) * D.exc (Lf - 2 * k₀))) * Z =
      D.q ^ (Δ - k₀) * D.numer (Lf - k₀) k₀ +
        D.q ^ (Lf - (Δ + s) - k₀) * D.numer k₀ (Lf - k₀) +
        2 * ((Qr + Qc) * D.exc (Lf - 2 * k₀)) * Z := by
    field_simp
  rw [hexpand]
  have hZQ : 2 * ((Qr + Qc) * D.exc (Lf - 2 * k₀)) ≤
      2 * ((Qr + Qc) * D.exc (Lf - 2 * k₀)) * Z := by nlinarith
  linarith

end SpectralPairData

end AbstractSpectral

-- ============================================================================
-- Section 2: Instantiation on the actual finite Wilson law
-- ============================================================================

section WilsonInstantiation

open MeasureTheory
open scoped RealInnerProductSpace
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2PhysicalTransferOperatorTrace

variable (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}
  (M : BoundedSlabMark (NovSpatialTorus l) w)

/-- **Literal finite Wilson moment of a reflected slab pair** on `YM.Wilson.law NovSUtwo l β`
(native time axis `3`): the reflected mark `M^θ` on `[0, w]` and `M` on `[w + Δ, 2w + Δ]`,
i.e. separation `Δ` between the two slabs. Set to `0` outside the seam-avoiding range
`2w + Δ < l`. -/
def reflectedMoment (β : ℝ) (Δ : ℕ) : ℝ :=
  if h : 2 * w + Δ < l.val then
    ∫ U, novTime3SlabMark l 0 (by omega) (reflectSlabMark (NovSpatialTorus l) M) U *
      novTime3SlabMark l (w + Δ) (by omega) M U ∂(YM.Wilson.law NovSUtwo l β)
  else 0

lemma physEigenval_zero_pos : 0 < physEigenval (NovSpatialTorus l) hβ 0 := by
  rw [(physEigenval_zero_eq_r0 (NovSpatialTorus l) hβ
    (canonicalPrincipalEigenpair (NovSpatialTorus l) β)).1]
  exact (canonicalPrincipalEigenpair (NovSpatialTorus l) β).r0_pos

/-- The top physical index `0 ∈ physPosIdx`. -/
def topIdx : physPosIdx (NovSpatialTorus l) hβ := ⟨0, physEigenval_zero_pos l hβ⟩

/-- Normalized physical eigenvalues `ρ_i = λ_i / λ_0`. -/
def normEig (i : physPosIdx (NovSpatialTorus l) hβ) : ℝ :=
  physEigenval (NovSpatialTorus l) hβ i.1 / physEigenval (NovSpatialTorus l) hβ 0

/-- Normalized squared matrix elements `c_{ij} = ⟪φ_j, A_M φ_i⟫² / λ_0^{2w}`. -/
def normCoef (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M)
    (i j : physPosIdx (NovSpatialTorus l) hβ) : ℝ :=
  ⟪physEigenvec (NovSpatialTorus l) hβ j.1,
      slabMarkPhysOp (NovSpatialTorus l) β M hM (physEigenvec (NovSpatialTorus l) hβ i.1)⟫ ^ 2 /
    physEigenval (NovSpatialTorus l) hβ 0 ^ (2 * w)

/-- Physical-sector transfer gap hypothesis at `(l, β)`: the second physical eigenvalue is at most
`e^{-μ}` times the top one. For `μ > 0` this implies, by antitonicity, that the top physical
eigenvalue is simple and every other eigenvalue of the gauge-projected physical transfer on
`physSubspace` is `≤ λ_0 e^{-μ}`; at `μ = 0` the hypothesis holds trivially. -/
def PhysTransferGap (μ : ℝ) : Prop :=
  physEigenval (NovSpatialTorus l) hβ 1 ≤ Real.exp (-μ) * physEigenval (NovSpatialTorus l) hβ 0

/-- The second eigenvalue bounds the operator norm on the orthogonal
complement of the top physical eigenvector, including the transfer kernel. -/
private theorem norm_physTransferOpL2_le_second (v : physSubspace (NovSpatialTorus l))
    (hv : ⟪physEigenvec (NovSpatialTorus l) hβ 0, v⟫ = 0) :
    ‖physTransferOpL2 (NovSpatialTorus l) β v‖ ≤ physEigenval (NovSpatialTorus l) hβ 1 * ‖v‖ := by
  let S := NovSpatialTorus l
  let T := physTransferOpL2 S β
  let eigenval := physEigenval S hβ
  let e := physEigenvec S hβ
  have hspec := physTransferOpL2_spectral S hβ
  have hvsum := physTransferOpL2_endpoint_parseval_split S hβ v
  obtain ⟨_, b, _, hsplit⟩ := (physTransferOpL2_endpoint_parseval_split S hβ (T v)).2.2
  have hker (j : _) : ⟪(b j : physSubspace S), T v⟫ ^ 2 = 0 := by
    have hj : T (b j : physSubspace S) = 0 := (b j).2
    rw [← physTransferOpL2_selfAdjoint S β, hj, inner_zero_left, zero_pow two_ne_zero]
  rw [tsum_congr hker, tsum_zero, add_zero] at hsplit
  have hcoeff (j : physPosIdx S hβ) :
      ⟪e j.1, T v⟫ ^ 2 ≤ eigenval 1 ^ 2 * ⟪e j.1, v⟫ ^ 2 := by
    rw [← physTransferOpL2_selfAdjoint S β, hspec.2.2.2.1 j.1]
    change ⟪eigenval j.1 • e j.1, v⟫ ^ 2 ≤ eigenval 1 ^ 2 * ⟪e j.1, v⟫ ^ 2
    rw [real_inner_smul_left (e j.1) v (eigenval j.1), mul_pow]
    by_cases hj : j.1 = 0
    · simp only [hj]
      change ⟪e 0, v⟫ = 0 at hv
      simp [hv]
    · exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hspec.1 _) (hspec.2.2.1 (by omega)) 2) (sq_nonneg _)
  have hsum := (physTransferOpL2_endpoint_parseval_split S hβ (T v)).1.tsum_le_tsum
    hcoeff (hvsum.1.mul_left (eigenval 1 ^ 2))
  rw [← hsplit, tsum_mul_left] at hsum
  have hsq := hsum.trans (mul_le_mul_of_nonneg_left hvsum.2.1 (sq_nonneg (eigenval 1)))
  rw [← mul_pow] at hsq
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (hspec.1 1) (norm_nonneg _)) hsq

/-- Real-Hilbert-space gap for the same Wilson transfer operator and side.
The lattice rate must dominate the proposed mass times the supplied positive
step. A fixed-volume cap supplies no mesh-uniform rate on its own. -/
def PhysTransferGap.toRealPhysicalTransferGap {μ M a : ℝ}
    (hgap : PhysTransferGap l hβ μ) (hM : 0 < M) (ha : 0 < a) (hscale : M * a ≤ μ) :
    RealPhysicalTransferGap l β M a := by
  let S := NovSpatialTorus l
  let T := physTransferOpL2 S β
  let v₀ := physEigenvec S hβ 0
  let r₀ := physEigenval S hβ 0
  let r₁ := physEigenval S hβ 1
  have hs := physTransferOpL2_spectral S hβ
  have hr₀ := physEigenval_zero_pos l hβ
  refine { ψ₀ := v₀.1, r₀ := r₀, r₁ := r₁, ψ₀_norm := hs.2.2.2.2.1.1 (topIdx l hβ)
           ψ₀_phys := (mem_physSubspace_iff S _).mp v₀.2
           ψ₀_eigen := ?_, r₀_pos := hr₀, r₁_nonneg := hs.1 1, M_star_pos := hM
           a_step_pos := ha, ratio_le := ?_, perp_contraction := ?_ }
  · have hT := (mem_physSubspace_iff S _).mp (T v₀).2
    change gaugeProjL2 S (T v₀).1 = (r₀ • v₀).1
    rw [hT, hs.2.2.2.1 0]
  · exact ((div_le_iff₀ hr₀).mpr hgap).trans (Real.exp_le_exp.mpr (neg_le_neg hscale))
  · intro v hphys hv
    let w : physSubspace S := ⟨v, (mem_physSubspace_iff S v).mpr hphys⟩
    have hT := (mem_physSubspace_iff S _).mp (T w).2
    change ‖gaugeProjL2 S (T w).1‖ ≤ r₁ * ‖w‖
    rw [hT]
    exact norm_physTransferOpL2_le_second l hβ w hv

lemma norm_slabMarkPhysOp_eigvec_le (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M)
    (i : physPosIdx (NovSpatialTorus l) hβ) :
    ‖slabMarkPhysOp (NovSpatialTorus l) β M hM (physEigenvec (NovSpatialTorus l) hβ i.1)‖ ≤
      M.bound * physEigenval (NovSpatialTorus l) hβ 0 ^ w := by
  have hspec := physTransferOpL2_spectral (NovSpatialTorus l) hβ
  have hE := (physEigenval_zero_eq_r0 (NovSpatialTorus l) hβ
    (canonicalPrincipalEigenpair (NovSpatialTorus l) β)).1
  have h1 : ‖physEigenvec (NovSpatialTorus l) hβ i.1‖ = 1 := hspec.2.2.2.2.1.1 i
  have h := slabMarkOpL2_norm_le_r0 (NovSpatialTorus l) hβ
    (canonicalPrincipalEigenpair (NovSpatialTorus l) β) M
    ((physEigenvec (NovSpatialTorus l) hβ i.1 : physSubspace (NovSpatialTorus l)) :
      Lp ℝ 2 (sliceHaar (NovSpatialTorus l)))
  rw [← hE] at h
  have hc : ‖slabMarkPhysOp (NovSpatialTorus l) β M hM (physEigenvec (NovSpatialTorus l) hβ i.1)‖ =
      ‖slabMarkOpL2 (NovSpatialTorus l) β M
        ((physEigenvec (NovSpatialTorus l) hβ i.1 : physSubspace (NovSpatialTorus l)) :
          Lp ℝ 2 (sliceHaar (NovSpatialTorus l)))‖ := rfl
  rw [hc]
  have h1' : ‖((physEigenvec (NovSpatialTorus l) hβ i.1 : physSubspace (NovSpatialTorus l)) :
      Lp ℝ 2 (sliceHaar (NovSpatialTorus l)))‖ = 1 := h1
  rw [h1', mul_one] at h
  exact h

/-- The normalized reflected spectral data of `(M^θ, M)` at `(l, β)` under the physical gap. -/
def specData (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M) (μ : ℝ) (hμ : 0 ≤ μ)
    (hgap : PhysTransferGap l hβ μ) : SpectralPairData (physPosIdx (NovSpatialTorus l) hβ) where
  ρ := normEig l hβ
  c := normCoef l hβ M hM
  i₀ := topIdx l hβ
  q := Real.exp (-μ)
  B := M.bound ^ 2
  ρ_nonneg i := div_nonneg ((physTransferOpL2_spectral (NovSpatialTorus l) hβ).1 i.1)
    (physEigenval_zero_pos l hβ).le
  ρ_i₀ := div_self (physEigenval_zero_pos l hβ).ne'
  q_nonneg := (Real.exp_pos _).le
  q_le_one := Real.exp_le_one_iff.mpr (by linarith)
  gap i hi := by
    have hspec := physTransferOpL2_spectral (NovSpatialTorus l) hβ
    have h0 := physEigenval_zero_pos l hβ
    have hi1 : 1 ≤ i.1 := by
      rcases Nat.eq_zero_or_pos i.1 with h | h
      · exact absurd (Subtype.ext h) hi
      · exact h
    have hle : physEigenval (NovSpatialTorus l) hβ i.1 ≤ physEigenval (NovSpatialTorus l) hβ 1 :=
      hspec.2.2.1 hi1
    unfold normEig
    rw [div_le_iff₀ h0]
    exact hle.trans hgap
  sq_summable := by
    have hspec := physTransferOpL2_spectral (NovSpatialTorus l) hβ
    have h := hspec.2.2.2.2.2.1.div_const (physEigenval (NovSpatialTorus l) hβ 0 ^ 2)
    refine h.congr fun i => ?_
    unfold normEig
    rw [div_pow]
  c_nonneg i j := div_nonneg (sq_nonneg _) (pow_nonneg (physEigenval_zero_pos l hβ).le _)
  row_summable i := by
    have hspec := physTransferOpL2_spectral (NovSpatialTorus l) hβ
    have h := (hspec.2.2.2.2.1.inner_products_summable
      (slabMarkPhysOp (NovSpatialTorus l) β M hM (physEigenvec (NovSpatialTorus l) hβ i.1))).div_const
      (physEigenval (NovSpatialTorus l) hβ 0 ^ (2 * w))
    refine h.congr fun j => ?_
    unfold normCoef
    rw [Real.norm_eq_abs, sq_abs]
  row_le i := by
    have hspec := physTransferOpL2_spectral (NovSpatialTorus l) hβ
    have h0 := physEigenval_zero_pos l hβ
    have hB := hspec.2.2.2.2.1.tsum_inner_products_le
      (slabMarkPhysOp (NovSpatialTorus l) β M hM (physEigenvec (NovSpatialTorus l) hβ i.1))
    have hn := norm_slabMarkPhysOp_eigvec_le l hβ M hM i
    unfold normCoef
    rw [tsum_div_const, div_le_iff₀ (pow_pos h0 _)]
    have hsq : ∑' j : physPosIdx (NovSpatialTorus l) hβ, ⟪physEigenvec (NovSpatialTorus l) hβ j.1,
        slabMarkPhysOp (NovSpatialTorus l) β M hM (physEigenvec (NovSpatialTorus l) hβ i.1)⟫ ^ 2 =
        ∑' j : physPosIdx (NovSpatialTorus l) hβ, ‖⟪physEigenvec (NovSpatialTorus l) hβ j.1,
        slabMarkPhysOp (NovSpatialTorus l) β M hM (physEigenvec (NovSpatialTorus l) hβ i.1)⟫‖ ^ 2 := by
      refine tsum_congr fun j => ?_
      rw [Real.norm_eq_abs, sq_abs]
    rw [hsq]
    refine hB.trans ?_
    calc ‖slabMarkPhysOp (NovSpatialTorus l) β M hM (physEigenvec (NovSpatialTorus l) hβ i.1)‖ ^ 2
        ≤ (M.bound * physEigenval (NovSpatialTorus l) hβ 0 ^ w) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = M.bound ^ 2 * physEigenval (NovSpatialTorus l) hβ 0 ^ (2 * w) := by ring
  col_summable j := by
    have hspec := physTransferOpL2_spectral (NovSpatialTorus l) hβ
    have h := (hspec.2.2.2.2.1.inner_products_summable
      (slabMarkPhysOp (NovSpatialTorus l) β (reflectSlabMark (NovSpatialTorus l) M) hM.reflect
        (physEigenvec (NovSpatialTorus l) hβ j.1))).div_const
      (physEigenval (NovSpatialTorus l) hβ 0 ^ (2 * w))
    refine h.congr fun i => ?_
    unfold normCoef
    rw [Real.norm_eq_abs, sq_abs, real_inner_comm, slabMarkPhysOp_adjoint (NovSpatialTorus l) β M hM]
  col_le j := by
    have hspec := physTransferOpL2_spectral (NovSpatialTorus l) hβ
    have h0 := physEigenval_zero_pos l hβ
    have hB := hspec.2.2.2.2.1.tsum_inner_products_le
      (slabMarkPhysOp (NovSpatialTorus l) β (reflectSlabMark (NovSpatialTorus l) M) hM.reflect
        (physEigenvec (NovSpatialTorus l) hβ j.1))
    have hn := norm_slabMarkPhysOp_eigvec_le l hβ (reflectSlabMark (NovSpatialTorus l) M)
      hM.reflect j
    unfold normCoef
    rw [tsum_div_const, div_le_iff₀ (pow_pos h0 _)]
    have hsq : ∑' i : physPosIdx (NovSpatialTorus l) hβ, ⟪physEigenvec (NovSpatialTorus l) hβ j.1,
        slabMarkPhysOp (NovSpatialTorus l) β M hM (physEigenvec (NovSpatialTorus l) hβ i.1)⟫ ^ 2 =
        ∑' i : physPosIdx (NovSpatialTorus l) hβ, ‖⟪physEigenvec (NovSpatialTorus l) hβ i.1,
        slabMarkPhysOp (NovSpatialTorus l) β (reflectSlabMark (NovSpatialTorus l) M) hM.reflect
          (physEigenvec (NovSpatialTorus l) hβ j.1)⟫‖ ^ 2 := by
      refine tsum_congr fun i => ?_
      rw [Real.norm_eq_abs, sq_abs]
      conv_rhs => rw [real_inner_comm, slabMarkPhysOp_adjoint (NovSpatialTorus l) β M hM]
    rw [hsq]
    refine hB.trans ?_
    calc ‖slabMarkPhysOp (NovSpatialTorus l) β (reflectSlabMark (NovSpatialTorus l) M) hM.reflect
          (physEigenvec (NovSpatialTorus l) hβ j.1)‖ ^ 2
        ≤ ((reflectSlabMark (NovSpatialTorus l) M).bound *
            physEigenval (NovSpatialTorus l) hβ 0 ^ w) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = M.bound ^ 2 * physEigenval (NovSpatialTorus l) hβ 0 ^ (2 * w) := by
          change (M.bound * _) ^ 2 = _; ring

/-- `k`-smoothed excited row sum `ρ_i^k ∑_{j ≠ 0} ρ_j^k c_{ij}`. -/
def smoothedRow (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M) (k : ℕ)
    (i : physPosIdx (NovSpatialTorus l) hβ) : ℝ :=
  normEig l hβ i ^ k *
    ∑' j, if j = topIdx l hβ then 0 else normEig l hβ j ^ k * normCoef l hβ M hM i j

/-- `k`-smoothed excited column sum `ρ_j^k ∑_{i ≠ 0} ρ_i^k c_{ij}`. -/
def smoothedCol (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M) (k : ℕ)
    (j : physPosIdx (NovSpatialTorus l) hβ) : ℝ :=
  normEig l hβ j ^ k *
    ∑' i, if i = topIdx l hβ then 0 else normEig l hβ i ^ k * normCoef l hβ M hM i j

/-- Excited Boltzmann sum `∑_{i ≠ 0} (λ_i / λ_0)^n` of the physical transfer at `(l, β)`
(`= Tr(P_phys T^n) / λ_0^n - 1` for `n ≥ 2`). -/
def excitedBoltzmann (n : ℕ) : ℝ :=
  ∑' i : physPosIdx (NovSpatialTorus l) hβ, if i = topIdx l hβ then 0 else normEig l hβ i ^ n

/-- Normalized physical partition sum `Z = ∑_i (λ_i / λ_0)^L`. -/
def normPartition (L : ℕ) : ℝ := ∑' i : physPosIdx (NovSpatialTorus l) hβ, normEig l hβ i ^ L

lemma normEig_mul (i : physPosIdx (NovSpatialTorus l) hβ) :
    physEigenval (NovSpatialTorus l) hβ i.1 =
      physEigenval (NovSpatialTorus l) hβ 0 * normEig l hβ i := by
  unfold normEig
  rw [mul_div_cancel₀ _ (physEigenval_zero_pos l hβ).ne']

/-- **Exact identification (finite volume, `0 ≤ β`, `L ≥ 3`, `1 ≤ Δ`, `2w + Δ < L`):** the literal
reflected Wilson moment equals the normalized reflected spectral ratio
`N(L - 2w - Δ, Δ) / Z_L` built from the physical eigen-data. -/
theorem reflectedMoment_eq_ratio (hl : 3 ≤ l.val)
    (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M) (μ : ℝ) (hμ : 0 ≤ μ)
    (hgap : PhysTransferGap l hβ μ) {Δ : ℕ} (hΔ : 1 ≤ Δ) (hb : 2 * w + Δ < l.val) :
    reflectedMoment l M β Δ =
      (specData l hβ M hM μ hμ hgap).ratio (l.val - 2 * w) (normPartition l hβ l.val) Δ := by
  unfold reflectedMoment
  rw [dif_pos hb]
  have h := novWilsonLaw_time3_reflectedTwoSlab_spectral_pos l hl hβ M hM
    (a₁ := 0) (a₂ := w + Δ) (by omega) (by omega)
  dsimp only at h
  refine h.trans ?_
  have e1 : l.val - (w + Δ + w - 0) = (l.val - 2 * w) - Δ := by omega
  have e2 : w + Δ - (0 + w) = Δ := by omega
  rw [e1, e2]
  set r := physEigenval (NovSpatialTorus l) hβ 0 with hr
  have hr0 : 0 < r := physEigenval_zero_pos l hβ
  have hcoef : ∀ i j : physPosIdx (NovSpatialTorus l) hβ,
      ⟪physEigenvec (NovSpatialTorus l) hβ j.1,
        slabMarkPhysOp (NovSpatialTorus l) β M hM (physEigenvec (NovSpatialTorus l) hβ i.1)⟫ ^ 2 =
        r ^ (2 * w) * normCoef l hβ M hM i j := by
    intro i j
    unfold normCoef
    rw [← hr, mul_div_cancel₀ _ (pow_pos hr0 _).ne']
  simp_rw [normEig_mul l hβ, hcoef]
  unfold SpectralPairData.ratio SpectralPairData.numer SpectralPairData.inner normPartition
  change (∑' i, (r * normEig l hβ i) ^ (l.val - 2 * w - Δ) *
      ∑' j, (r * normEig l hβ j) ^ Δ * (r ^ (2 * w) * normCoef l hβ M hM i j)) /
      (∑' i, (r * normEig l hβ i) ^ l.val) =
    (∑' i, normEig l hβ i ^ (l.val - 2 * w - Δ) *
      ∑' j, normEig l hβ j ^ Δ * normCoef l hβ M hM i j) /
      (∑' i, normEig l hβ i ^ l.val)
  have hinner : ∀ i, ∑' j, (r * normEig l hβ j) ^ Δ * (r ^ (2 * w) * normCoef l hβ M hM i j) =
      r ^ (Δ + 2 * w) * ∑' j, normEig l hβ j ^ Δ * normCoef l hβ M hM i j := by
    intro i
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [mul_pow, pow_add]; ring
  simp_rw [hinner]
  have hnum : ∑' i, (r * normEig l hβ i) ^ (l.val - 2 * w - Δ) *
      (r ^ (Δ + 2 * w) * ∑' j, normEig l hβ j ^ Δ * normCoef l hβ M hM i j) =
      r ^ l.val * ∑' i, normEig l hβ i ^ (l.val - 2 * w - Δ) *
        ∑' j, normEig l hβ j ^ Δ * normCoef l hβ M hM i j := by
    rw [← tsum_mul_left]
    refine tsum_congr fun i => ?_
    have hexp : r ^ l.val = r ^ (l.val - 2 * w - Δ) * r ^ (Δ + 2 * w) := by
      rw [← pow_add]; congr 1; omega
    rw [hexp, mul_pow]; ring
  have hden : ∑' i, (r * normEig l hβ i) ^ l.val = r ^ l.val * ∑' i, normEig l hβ i ^ l.val := by
    rw [← tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [mul_pow]
  rw [hnum, hden, mul_div_mul_left _ _ (pow_pos hr0 _).ne']

lemma one_le_normPartition (hl : 3 ≤ l.val)
    (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M) (μ : ℝ) (hμ : 0 ≤ μ)
    (hgap : PhysTransferGap l hβ μ) : 1 ≤ normPartition l hβ l.val := by
  set D := specData l hβ M hM μ hμ hgap
  have hs : Summable (fun i => D.ρ i ^ l.val) := D.summable_pow (by omega)
  have h := hs.le_tsum D.i₀ (fun j _ => D.pow_nonneg' j l.val)
  have h1 : D.ρ D.i₀ ^ l.val = 1 := by rw [D.ρ_i₀, one_pow]
  rw [h1] at h
  exact h

/-- **Finite reflected first-difference decay on the actual finite Wilson law (Deliverable 2).**
Let `0 ≤ β`, `L = l ≥ 3`, `M` a bounded gauge-invariant `w`-step slab mark, and suppose the
physical-sector transfer gap `λ_1 ≤ e^{-μ} λ_0` (`0 ≤ μ`). Write `R(Δ)` for the literal Wilson
moment of the reflected pair `(M^θ, M)` at separation `Δ` and `L' = L - 2w`. Then for
`2 ≤ k₀ ≤ Δ`, `2w + Δ + s + k₀ ≤ L`, `2w + 2k₀ + 2 ≤ L` and any bounds `Q_row`, `Q_col` on the
`k₀`-smoothed excited row/column sums:
`|R(Δ) - R(Δ+s)| ≤ e^{-μ(Δ-k₀)} R(k₀) + e^{-μ(L'-Δ-s-k₀)} R(L'-k₀)
   + 2 (Q_row + Q_col) · excitedBoltzmann(L' - 2k₀)`.
The prefactors are the literal Wilson moments at the positive separations `k₀` and `L' - k₀`
(not the zero-separation norm `‖A ψ₀‖²`). -/
theorem reflectedMoment_firstDiff_le (hl : 3 ≤ l.val)
    (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M) {μ : ℝ} (hμ : 0 ≤ μ)
    (hgap : PhysTransferGap l hβ μ) {k₀ Δ s : ℕ} (hk₀ : 2 ≤ k₀) (hΔ : k₀ ≤ Δ)
    (hL : 2 * w + Δ + s + k₀ ≤ l.val) (hL2 : 2 * w + 2 * k₀ + 2 ≤ l.val) {Qr Qc : ℝ}
    (hQr : ∀ i, i ≠ topIdx l hβ → smoothedRow l hβ M hM k₀ i ≤ Qr)
    (hQc : ∀ j, j ≠ topIdx l hβ → smoothedCol l hβ M hM k₀ j ≤ Qc) :
    |reflectedMoment l M β Δ - reflectedMoment l M β (Δ + s)| ≤
      Real.exp (-μ) ^ (Δ - k₀) * reflectedMoment l M β k₀ +
        Real.exp (-μ) ^ (l.val - 2 * w - (Δ + s) - k₀) *
          reflectedMoment l M β (l.val - 2 * w - k₀) +
        2 * ((Qr + Qc) * excitedBoltzmann l hβ (l.val - 2 * w - 2 * k₀)) := by
  set D := specData l hβ M hM μ hμ hgap
  have hZ := one_le_normPartition l hβ M hl hM μ hμ hgap
  rw [reflectedMoment_eq_ratio l hβ M hl hM μ hμ hgap (by omega) (by omega),
    reflectedMoment_eq_ratio l hβ M hl hM μ hμ hgap (by omega) (by omega),
    reflectedMoment_eq_ratio l hβ M hl hM μ hμ hgap (by omega) (by omega),
    reflectedMoment_eq_ratio l hβ M hl hM μ hμ hgap (by omega) (by omega)]
  exact D.ratio_firstDiff_le hZ hk₀ hΔ (by omega) (by omega) hQr hQc

/-- **Unconditional choice of the smoothed constants:** `Q_row = Q_col = M.bound²` always works
(the crude finite-lattice bound; it carries the mark's sup-norm, hence for `Family.O` marks the
mesh factor `a_N^{-d}`). -/
theorem smoothed_le_bound_sq (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M) {μ : ℝ}
    (hμ : 0 ≤ μ) (hgap : PhysTransferGap l hβ μ) (k : ℕ) (i : physPosIdx (NovSpatialTorus l) hβ) :
    smoothedRow l hβ M hM k i ≤ M.bound ^ 2 ∧ smoothedCol l hβ M hM k i ≤ M.bound ^ 2 := by
  set D := specData l hβ M hM μ hμ hgap
  have hcol : D.exCol k i ≤ D.B := by
    refine ((D.summable_ite (fun j => mul_nonneg (D.pow_nonneg' j k) (D.c_nonneg j i))
      (D.summable_col_pow k i)).tsum_le_tsum
      (D.ite_le fun j => mul_nonneg (D.pow_nonneg' j k) (D.c_nonneg j i))
      (D.summable_col_pow k i)).trans ?_
    exact ((D.summable_col_pow k i).tsum_le_tsum
      (fun j => mul_le_of_le_one_left (D.c_nonneg j i) (D.pow_le_one' j k))
      (D.col_summable i)).trans (D.col_le i)
  constructor
  · exact (mul_le_of_le_one_left (D.exRow_nonneg k i) (D.pow_le_one' i k)).trans (D.exRow_le k i)
  · exact (mul_le_of_le_one_left (D.exCol_nonneg k i) (D.pow_le_one' i k)).trans hcol

end WilsonInstantiation

-- ============================================================================
-- Section 2b: Identification of `θF · τ_j F` with the reflected moment
-- ============================================================================

section Identification

open MeasureTheory
open MathIR.YM.CanonicalTransferOperatorVacuum

variable (l : ℕ+) {w : ℕ}

/-- Axis-`0` link reflection of a `w`-step slab mark on `[a, a + w]` (`1 ≤ a`) is the reflected
mark `M^θ` (`reflectSlabMark`) on the mirror window `[l - a - w, l - a]`. -/
theorem novSlabMark_time0MirrorLinks (M : BoundedSlabMark (NovSpatialTorus l) w) {a : ℕ}
    (ha1 : 1 ≤ a) (ha : a + w < l.val) (W : YM.Wilson.Config NovSUtwo l) :
    novSlabMark l a ha M (time0MirrorLinks W) =
      novSlabMark l (l.val - a - w) (by omega) (reflectSlabMark (NovSpatialTorus l) M) W := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  unfold novSlabMark reflectSlabMark
  dsimp only
  congr 1
  · funext k
    rw [novSliceCfg_time0MirrorLinks]
    congr 1
    ext
    rw [Fin.val_neg']
    simp only [Fin.val_rev]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · funext j
    funext s
    rw [novTemporalSliceCfg_time0MirrorLinks]
    congr 2
    ext
    rw [Fin.val_neg', Fin.val_add]
    simp only [Fin.val_rev, Fin.val_one']
    have h1 : 1 % l.val = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.mod_eq_of_lt (show a + j.val + 1 < l.val by omega)]
    rw [Nat.mod_eq_of_lt (show l.val - (a + j.val + 1) < l.val by omega)]
    omega

/-- Axis-`3` version: pulling back the slab observable on `[a, a + w]` (`1 ≤ a`) by the actual
time-`3` link reflection `novTime3MirrorLinks` gives `M^θ` on `[l - a - w, l - a]`. -/
theorem novTime3SlabMark_novTime3MirrorLinks (M : BoundedSlabMark (NovSpatialTorus l) w)
    {a : ℕ} (ha1 : 1 ≤ a) (ha : a + w < l.val) (U : YM.Wilson.Config NovSUtwo l) :
    novTime3SlabMark l a ha M (novTime3MirrorLinks U) =
      novTime3SlabMark l (l.val - a - w) (by omega) (reflectSlabMark (NovSpatialTorus l) M) U := by
  unfold novTime3SlabMark
  have h : permCfgEquiv timeAxisPerm l (novTime3MirrorLinks U) =
      time0MirrorLinks (permCfgEquiv timeAxisPerm l U) :=
    permCfgEquivG_timeAxisPerm_novTime3MirrorLinks l U
  rw [h]
  exact novSlabMark_time0MirrorLinks l M ha1 ha _

/-- Cyclic time translation of an axis-`0` slab mark, allowed to cross the seam as long as the
image window `[b', b' + w]` does not straddle it. -/
theorem novSlabMark_translate (M : BoundedSlabMark (NovSpatialTorus l) w) {b b' k : ℕ}
    (hb : b + w < l.val) (hb' : b' + w < l.val) (hk : k < l.val) (hmod : (b + k) % l.val = b')
    (W : YM.Wilson.Config NovSUtwo l) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    novSlabMark l b hb M (YM.Lattice.translate (timeShiftSite l ⟨k, hk⟩) W) =
      novSlabMark l b' hb' M W := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  have key : ∀ i : ℕ, i ≤ w → (b + i + k) % l.val = b' + i := by
    intro i hi
    have h1 : b + i + k = (b + k) + i := by omega
    rw [h1, Nat.add_mod, hmod, Nat.mod_eq_of_lt (show i < l.val by omega),
      Nat.mod_eq_of_lt (show b' + i < l.val by omega)]
  unfold novSlabMark
  congr 1
  · funext i
    rw [novSliceCfg_translate]
    congr 1
    ext
    rw [Fin.val_add]
    exact key i.val (by omega)
  · funext j
    rw [novTemporalSliceCfg_translate]
    congr 1
    ext
    rw [Fin.val_add]
    exact key j.val (by omega)

/-- Measurability of an axis-`0` slab observable. -/
lemma measurable_novSlabMark (M : BoundedSlabMark (NovSpatialTorus l) w) {a : ℕ}
    (ha : a + w < l.val) : Measurable (novSlabMark l a ha M) := by
  unfold novSlabMark
  exact M.measurable'.comp
    ((measurable_pi_lambda _ fun k => measurable_novSliceCfg l ⟨a + k.val, by omega⟩).prodMk
      (measurable_pi_lambda _ fun j => measurable_novTemporalSliceCfg l ⟨a + j.val, by omega⟩))

/-- **Identification (Deliverable 1, slab-mark class).** Let `M` be a bounded gauge-invariant
`w`-step slab mark and `F(U) = novTime3SlabMark l a M U` its observable on the window `[a, a + w]`
of the native time axis `3`, with `1 ≤ a`. Let `θ = novTime3MirrorLinks` be the literal time-`3`
link reflection and `F_j` the same mark placed on `[a + j, a + j + w]` (its `j`-step forward
translate). If `2w + 2a + j < L`, then
`∫ F(θU) F_j(U) dμ_{L,β} = reflectedMoment l M β (2a + j)`,
i.e. the reflected Wilson moment at separation `2a + j` (the distance from `-a` to `a + j`).
This is exact and keeps the lattice (no mesh rescaling is involved). Gauge invariance of `M` is
not needed here; it enters only through the spectral formula. -/
theorem reflectedSlabPair_eq_reflectedMoment (β : ℝ) (M : BoundedSlabMark (NovSpatialTorus l) w)
    {a j : ℕ} (ha1 : 1 ≤ a) (hlen : 2 * w + (2 * a + j) < l.val) :
    ∫ U, novTime3SlabMark l a (by omega) M (novTime3MirrorLinks U) *
        novTime3SlabMark l (a + j) (by omega) M U ∂(YM.Wilson.law NovSUtwo l β) =
      reflectedMoment l M β (2 * a + j) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  set Mθ := reflectSlabMark (NovSpatialTorus l) M
  -- Step 1: the mirror lemma, pointwise.
  have h1 : ∀ U, novTime3SlabMark l a (by omega) M (novTime3MirrorLinks U) *
      novTime3SlabMark l (a + j) (by omega) M U =
      novSlabMark l (l.val - a - w) (by omega) Mθ (permCfgEquiv timeAxisPerm l U) *
        novSlabMark l (a + j) (by omega) M (permCfgEquiv timeAxisPerm l U) := by
    intro U
    rw [novTime3SlabMark_novTime3MirrorLinks l M ha1 (by omega) U]
    rfl
  simp_rw [h1]
  -- Step 2: drop the axis permutation.
  rw [wilsonLaw_integral_permCfgEquiv timeAxisPerm l β (fun W =>
    novSlabMark l (l.val - a - w) (by omega) Mθ W * novSlabMark l (a + j) (by omega) M W)]
  -- Step 3: cyclic translation by `k = l - a - w` brings `M^θ` to `[0, w]`.
  have hk : l.val - a - w < l.val := by omega
  have hmp := YM.Wilson.law_translate (G := NovSUtwo) (n := l) β
    (timeShiftSite l ⟨l.val - a - w, hk⟩)
  set g : YM.Wilson.Config NovSUtwo l → ℝ := fun W =>
    novSlabMark l 0 (by omega) Mθ W * novSlabMark l (w + (2 * a + j)) (by omega) M W with hg
  have hshift : ∀ W, g (YM.Lattice.translate (timeShiftSite l ⟨l.val - a - w, hk⟩) W) =
      novSlabMark l (l.val - a - w) (by omega) Mθ W *
        novSlabMark l (a + j) (by omega) M W := by
    intro W
    simp only [hg]
    rw [novSlabMark_translate l Mθ (b := 0) (b' := l.val - a - w) (by omega) (by omega) hk
        (by rw [zero_add, Nat.mod_eq_of_lt hk]) W,
      novSlabMark_translate l M (b := w + (2 * a + j)) (b' := a + j) (by omega) (by omega) hk
        (by
          have : w + (2 * a + j) + (l.val - a - w) = (a + j) + l.val := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]) W]
  have hgm : Measurable g :=
    (measurable_novSlabMark l Mθ _).mul (measurable_novSlabMark l M _)
  have hint : ∫ W, g (YM.Lattice.translate (timeShiftSite l ⟨l.val - a - w, hk⟩) W)
      ∂(YM.Wilson.law NovSUtwo l β) = ∫ W, g W ∂(YM.Wilson.law NovSUtwo l β) := by
    have htr := (integral_map (μ := YM.Wilson.law NovSUtwo l β) hmp.measurable.aemeasurable
      hgm.aestronglyMeasurable).symm
    rw [hmp.map_eq] at htr
    exact htr
  simp_rw [hshift] at hint
  rw [hint]
  -- Step 4: restore the axis permutation and match the definition.
  unfold reflectedMoment
  rw [dif_pos hlen]
  rw [← wilsonLaw_integral_permCfgEquiv timeAxisPerm l β g]
  rfl

end Identification

-- ============================================================================
-- Section 3: Non-vacuity of the physical transfer-gap hypothesis
-- ============================================================================

section NonVacuity

open scoped RealInnerProductSpace
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2PhysicalTransferOperatorTrace

/-- A contraction `‖T x‖ ≤ c r₀ ‖x‖` on `ψ₀^⊥ ∩ physSubspace` bounds the second physical
eigenvalue: `λ_1 ≤ c r₀` (same argument as the strong-coupling bridge, for any `c ≥ 0`). -/
theorem physEigenval_one_le_of_orth (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) {c : ℝ} (hc : 0 ≤ c)
    (horth : ∀ x : physSubspace S, ⟪psi0Phys S E, x⟫ = 0 →
      ‖physTransferOpL2 S β x‖ ≤ c * E.r0 * ‖x‖) :
    physEigenval S hβ 1 ≤ c * E.r0 := by
  have hspec := physTransferOpL2_spectral S hβ
  have h0_eq : physEigenval S hβ 0 = E.r0 := (physEigenval_zero_eq_r0 S hβ E).1
  have h0_pos : 0 < physEigenval S hβ 0 := by rw [h0_eq]; exact E.r0_pos
  by_cases hn_pos : 0 < physEigenval S hβ 1
  · have he0_eig : physTransferOpL2 S β (physEigenvec S hβ 0) = E.r0 • physEigenvec S hβ 0 := by
      rw [hspec.2.2.2.1 0, h0_eq]
    have he0_eq := physTransferOpL2_r0_eigenspace_simple S hβ E (physEigenvec S hβ 0) he0_eig
    have he0_norm : ‖physEigenvec S hβ 0‖ = 1 := hspec.2.2.2.2.1.1 ⟨0, h0_pos⟩
    have hc_ne : ⟪psi0Phys S E, physEigenvec S hβ 0⟫ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at he0_eq
      rw [he0_eq, norm_zero] at he0_norm
      norm_num at he0_norm
    have horth0 : ⟪physEigenvec S hβ 0, physEigenvec S hβ 1⟫ = 0 :=
      hspec.2.2.2.2.1.2 (i := ⟨0, h0_pos⟩) (j := ⟨1, hn_pos⟩)
        (by intro h; have h1 : (0 : ℕ) = 1 := congrArg Subtype.val h; omega)
    have horth_psi0 : ⟪psi0Phys S E, physEigenvec S hβ 1⟫ = 0 := by
      rw [he0_eq, Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left,
        ← Submodule.coe_inner] at horth0
      exact (mul_eq_zero.mp horth0).resolve_left hc_ne
    have hgap := horth (physEigenvec S hβ 1) horth_psi0
    rw [hspec.2.2.2.1 1, norm_smul, Real.norm_eq_abs, abs_of_pos hn_pos,
      hspec.2.2.2.2.1.1 ⟨1, hn_pos⟩, mul_one, mul_one] at hgap
    exact hgap
  · have hlam0 : physEigenval S hβ 1 = 0 := le_antisymm (not_lt.mp hn_pos) (hspec.1 1)
    rw [hlam0]
    exact mul_nonneg hc E.r0_pos.le

/-- **Finite-volume non-vacuity at every `0 ≤ β`:** on every torus `l` the physical transfer gap
holds with some `μ > 0` (from the lifted finite-volume Doeblin bound). The rate obtained this way
degenerates with the volume; this says nothing uniform. -/
theorem exists_physTransferGap (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ μ : ℝ, 0 < μ ∧ PhysTransferGap l hβ μ := by
  set S := NovSpatialTorus l
  set E := canonicalPrincipalEigenpair S β
  set q : ℝ := 1 - (kernelCMin S β / kernelCMax S β) ^ 2
  have hmin := kernelCMin_pos S β
  have hmax := kernelCMax_pos S β
  have hq1 : q < 1 := by
    have : 0 < (kernelCMin S β / kernelCMax S β) ^ 2 := pow_pos (div_pos hmin hmax) 2
    linarith
  set q' : ℝ := max q (1 / 2)
  have hq'pos : 0 < q' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hq'1 : q' < 1 := max_lt hq1 (by norm_num)
  have horth : ∀ x : physSubspace S, ⟪psi0Phys S E, x⟫ = 0 →
      ‖physTransferOpL2 S β x‖ ≤ q' * E.r0 * ‖x‖ := by
    intro x hx
    refine (physTransferOpL2_doeblin_gap_orth S hβ E x hx).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) E.r0_pos.le)
      (norm_nonneg _)
  have h1 := physEigenval_one_le_of_orth S hβ E hq'pos.le horth
  refine ⟨-Real.log q', by linarith [Real.log_neg hq'pos hq'1], ?_⟩
  unfold PhysTransferGap
  rw [neg_neg, Real.exp_log hq'pos, (physEigenval_zero_eq_r0 S hβ E).1]
  exact h1

/-- **Strong-coupling non-vacuity, uniform in the lattice side (lattice units):** for `0 < β`,
`7β < √3` and `l ≥ 3`, the physical transfer gap holds with `μ = -log((7/√3) β) > 0`,
independent of `l`. This is a lattice-unit rate at fixed strong coupling; it gives nothing in
physical units along `β → ∞` and nothing at weak coupling. -/
theorem physTransferGap_strongCoupling (l : ℕ+) (hl : 3 ≤ l.val) {β : ℝ} (hβ : 0 < β)
    (h7 : 7 * β < Real.sqrt 3) :
    0 < -Real.log (MathIR.YM.SU2PhysicalStrongCouplingGap.scRate β) ∧
      PhysTransferGap l hβ.le (-Real.log (MathIR.YM.SU2PhysicalStrongCouplingGap.scRate β)) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  have hρ := MathIR.YM.SU2PhysicalStrongCouplingGap.scRate_pos hβ
  have hρ1 := MathIR.YM.SU2PhysicalStrongCouplingGap.scRate_lt_one h7
  refine ⟨by linarith [Real.log_neg hρ hρ1], ?_⟩
  set E := canonicalPrincipalEigenpair (NovSpatialTorus l) β
  have h := MathIR.YM.SU2PhysicalStrongCouplingGap.physEigenval_excited_le_strongCoupling
    (N := l.val) hl hβ h7 E 1 le_rfl
  unfold PhysTransferGap
  rw [neg_neg, Real.exp_log hρ, (physEigenval_zero_eq_r0 (NovSpatialTorus l) hβ.le E).1]
  exact h

end NonVacuity

-- ============================================================================
-- Section 2c: Mesh-family statement (Deliverable 3)
-- ============================================================================

section Family

open MeasureTheory
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2PhysicalTransferOperatorTrace

/-- In the seam-avoiding range, `reflectedMoment` is literally the native reflected slab pair
`nativeReflectedSlabPair` of `NativeReflectedSlabFirstDifference`: the same Wilson moment. -/
theorem reflectedMoment_eq_native (l : ℕ+) (β : ℝ) {w : ℕ}
    (M : BoundedSlabMark (NovSpatialTorus l) w) (d : ℕ) (h : w + d + w < l.val) :
    reflectedMoment l M β d = nativeReflectedSlabPair l β M d h := by
  unfold reflectedMoment nativeReflectedSlabPair
  rw [dif_pos (by omega)]

/-- The literal reflected moment is nonnegative at every separation `1 ≤ Δ` (reflection
positivity in spectral form), provided the wrap-around length is at least `2`. Derived from
`nativeReflectedSlabPair_nonneg` through `reflectedMoment_eq_native`. -/
theorem reflectedMoment_nonneg (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}
    (M : BoundedSlabMark (NovSpatialTorus l) w) (hl : 3 ≤ l.val)
    (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hb : 2 * w + Δ + 2 ≤ l.val) :
    0 ≤ reflectedMoment l M β Δ := by
  rw [reflectedMoment_eq_native l β M Δ (by omega)]
  exact nativeReflectedSlabPair_nonneg l hl hβ M hM (by omega) _

/-- **Gap-free, thermal-free first difference on the same object.** For `0 ≤ β` and any gauge
invariant bounded slab mark, `(k+1)(R(d + k s) - R(d + (k+1) s)) ≤ R(d)`. This needs no
transfer gap and has no thermal term, but it gives only polynomial (`1/(k+1)`) decay of
first differences, not exponential decay. -/
theorem reflectedMoment_firstDiff_le_native (l : ℕ+) (hl : 3 ≤ l.val) {β : ℝ} (hβ : 0 ≤ β)
    {w : ℕ} (M : BoundedSlabMark (NovSpatialTorus l) w)
    (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M) {d : ℕ} (hd : 0 < d)
    (s k : ℕ) (hfit : w + (d + (k + 1) * s) + w + 2 ≤ l.val) :
    ((k : ℝ) + 1) * (reflectedMoment l M β (d + k * s) - reflectedMoment l M β (d + (k+1) * s))
      ≤ reflectedMoment l M β d := by
  have hks : k * s ≤ (k + 1) * s := Nat.mul_le_mul_right s (Nat.le_succ k)
  rw [reflectedMoment_eq_native l β M _ (by omega), reflectedMoment_eq_native l β M _ (by omega),
    reflectedMoment_eq_native l β M _ (by have := Nat.zero_le ((k + 1) * s); omega)]
  exact nativeReflectedSlabPair_firstDiff_le l hl hβ M hM hd s k hfit

/-- Elementary conversion: `e^{-μ(n-k)} R ≤ (B e^{m t₀}) e^{-m a n}` when `m a ≤ μ`,
`a k ≤ t₀`, `0 ≤ R ≤ B`. -/
lemma gap_pow_mul_le {μ m a t₀ B R : ℝ} {n k : ℕ} (hk : k ≤ n) (hm : 0 ≤ m)
    (hma : m * a ≤ μ) (hkt : a * k ≤ t₀) (hR0 : 0 ≤ R) (hRB : R ≤ B) :
    Real.exp (-μ) ^ (n - k) * R ≤ B * Real.exp (m * t₀) * Real.exp (-(m * (a * n))) := by
  have hexp : Real.exp (-μ) ^ (n - k) ≤ Real.exp (m * t₀) * Real.exp (-(m * (a * n))) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by push_cast [Nat.cast_sub hk]; ring
    rw [hcast]
    have hμ' : (n - k : ℝ) * (-μ) ≤ (n - k : ℝ) * (-(m * a)) := by
      have : (0 : ℝ) ≤ n - k := by
        have : (k : ℝ) ≤ n := by exact_mod_cast hk
        linarith
      nlinarith
    have hmk : m * (a * k) ≤ m * t₀ := mul_le_mul_of_nonneg_left hkt hm
    nlinarith
  calc Real.exp (-μ) ^ (n - k) * R
      ≤ (Real.exp (m * t₀) * Real.exp (-(m * (a * n)))) * B :=
        mul_le_mul hexp hRB hR0 (by positivity)
    _ = B * Real.exp (m * t₀) * Real.exp (-(m * (a * n))) := by ring

/-- **Single-lattice form of the family bound.** On the torus `l` at coupling `β`, with the
physical transfer gap `λ_1 ≤ e^{-μ} λ_0`, any mesh `a` and mass `m ≥ 0` with `m a ≤ μ`,
a reference time `t₀ ≥ a k₀`, and a bound `B` on the two positive-separation moments
`R(k₀)` and `R(L' - k₀)` (`L' = L - 2w`):
`|R(Δ) - R(Δ+s)| ≤ K e^{-m a Δ} + K e^{-m a (L' - Δ - s)} + ε`, where
`K = B e^{m t₀}` and `ε = 2 (Q_row + Q_col) · excitedBoltzmann(L' - 2k₀)` is the explicit
excited-excited (thermal wrap-around) term. -/
theorem reflectedMoment_firstDiff_le_mesh (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}
    (M : BoundedSlabMark (NovSpatialTorus l) w) (hl : 3 ≤ l.val)
    (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M) {μ : ℝ} (hμ : 0 ≤ μ)
    (hgap : PhysTransferGap l hβ μ) {k₀ Δ s : ℕ} (hk₀ : 2 ≤ k₀) (hΔ : k₀ ≤ Δ)
    (hL : 2 * w + Δ + s + k₀ ≤ l.val) (hL2 : 2 * w + 2 * k₀ + 2 ≤ l.val) {Qr Qc : ℝ}
    (hQr : ∀ i, i ≠ topIdx l hβ → smoothedRow l hβ M hM k₀ i ≤ Qr)
    (hQc : ∀ j, j ≠ topIdx l hβ → smoothedCol l hβ M hM k₀ j ≤ Qc)
    {m a t₀ B : ℝ} (hm : 0 ≤ m) (hma : m * a ≤ μ) (hkt : a * k₀ ≤ t₀)
    (hB₁ : reflectedMoment l M β k₀ ≤ B)
    (hB₂ : reflectedMoment l M β (l.val - 2 * w - k₀) ≤ B) :
    |reflectedMoment l M β Δ - reflectedMoment l M β (Δ + s)| ≤
      B * Real.exp (m * t₀) * Real.exp (-(m * (a * Δ))) +
        B * Real.exp (m * t₀) * Real.exp (-(m * (a * (l.val - 2 * w - (Δ + s) : ℕ)))) +
        2 * ((Qr + Qc) * excitedBoltzmann l hβ (l.val - 2 * w - 2 * k₀)) := by
  have h := reflectedMoment_firstDiff_le l hβ M hl hM hμ hgap hk₀ hΔ hL hL2 hQr hQc
  have h0₁ := reflectedMoment_nonneg l hβ M hl hM (Δ := k₀) (by omega) (by omega)
  have h0₂ := reflectedMoment_nonneg l hβ M hl hM (Δ := l.val - 2 * w - k₀) (by omega) (by omega)
  have e1 := gap_pow_mul_le (n := Δ) (k := k₀) hΔ hm hma hkt h0₁ hB₁
  have e2 := gap_pow_mul_le (n := l.val - 2 * w - (Δ + s)) (k := k₀) (by omega) hm hma hkt
    h0₂ hB₂
  linarith

/-- **Mesh-family statement (Deliverable 3).** Index lattices by `N` with tori `l N ≥ 3`,
couplings `β N ≥ 0`, meshes `a N` and bounded gauge-invariant `w N`-step marks `M N`.
Assume `λ_1 ≤ e^{-μ_N} λ_0` with `m · a N ≤ μ_N` (here `a N` is a free real parameter, not tied
to a mesh, so this is a physical-units gap only if `a N` is read as the mesh),
lattice separations `k₀ N` with `a N · k₀ N ≤ t₀`, and a uniform bound `B` on the two
positive-separation moments `R_N(k₀ N)` and `R_N(L'_N - k₀ N)`. Then for every `N` and admissible
`Δ, s`:
`|R_N(Δ) - R_N(Δ+s)| ≤ K e^{-m a_N Δ} + K e^{-m a_N (L'_N - Δ - s)} + ε_N`,
with `K = B e^{m t₀}` independent of `N` and of the period because `B`, `t₀`, `m` are assumed
uniform (the theorem is the single-lattice bound applied at each `N`), and
`ε_N = 2 (Q_row N + Q_col N) · excitedBoltzmann_N(L'_N - 2 k₀ N)`.
Nothing here makes `ε_N` small. It vanishes either in a period-to-infinity limit at fixed `N`
taken before `N → ∞` (the opposite of the November order), or under a uniform-in-`N` bound on
the excited Boltzmann sum and `Q` at fixed physical period, which is open. -/
theorem reflectedMoment_family_firstDiff_le {Nidx : Type*} (l : Nidx → ℕ+) (β : Nidx → ℝ)
    (hβ : ∀ N, 0 ≤ β N) (w : Nidx → ℕ)
    (M : ∀ N, BoundedSlabMark (NovSpatialTorus (l N)) (w N))
    (hl : ∀ N, 3 ≤ (l N).val) (hM : ∀ N, IsSlabGaugeInvariant (NovSpatialTorus (l N)) (M N))
    (μ : Nidx → ℝ) (hμ : ∀ N, 0 ≤ μ N) (hgap : ∀ N, PhysTransferGap (l N) (hβ N) (μ N))
    (a : Nidx → ℝ) {m t₀ B : ℝ} (hm : 0 ≤ m)
    (hma : ∀ N, m * a N ≤ μ N) (k₀ : Nidx → ℕ) (hk₀ : ∀ N, 2 ≤ k₀ N)
    (hkt : ∀ N, a N * k₀ N ≤ t₀)
    (hB₁ : ∀ N, reflectedMoment (l N) (M N) (β N) (k₀ N) ≤ B)
    (hB₂ : ∀ N, reflectedMoment (l N) (M N) (β N) ((l N).val - 2 * w N - k₀ N) ≤ B)
    (Qr Qc : Nidx → ℝ)
    (hQr : ∀ N i, i ≠ topIdx (l N) (hβ N) →
      smoothedRow (l N) (hβ N) (M N) (hM N) (k₀ N) i ≤ Qr N)
    (hQc : ∀ N j, j ≠ topIdx (l N) (hβ N) →
      smoothedCol (l N) (hβ N) (M N) (hM N) (k₀ N) j ≤ Qc N)
    (N : Nidx) {Δ s : ℕ} (hΔ : k₀ N ≤ Δ) (hL : 2 * w N + Δ + s + k₀ N ≤ (l N).val)
    (hL2 : 2 * w N + 2 * k₀ N + 2 ≤ (l N).val) :
    |reflectedMoment (l N) (M N) (β N) Δ - reflectedMoment (l N) (M N) (β N) (Δ + s)| ≤
      B * Real.exp (m * t₀) * Real.exp (-(m * (a N * Δ))) +
        B * Real.exp (m * t₀) *
          Real.exp (-(m * (a N * ((l N).val - 2 * w N - (Δ + s) : ℕ)))) +
        2 * ((Qr N + Qc N) *
          excitedBoltzmann (l N) (hβ N) ((l N).val - 2 * w N - 2 * k₀ N)) :=
  reflectedMoment_firstDiff_le_mesh (l N) (hβ N) (M N) (hl N) (hM N) (hμ N) (hgap N) (hk₀ N) hΔ
    hL hL2 (hQr N) (hQc N) hm (hma N) (hkt N) (hB₁ N) (hB₂ N)

end Family

end ReflectedSlabTransferTrace

end NovemberBridge

#print axioms NovemberBridge.ReflectedSlabTransferTrace.SpectralPairData.ratio_firstDiff_le
#print axioms NovemberBridge.ReflectedSlabTransferTrace.reflectedMoment_eq_ratio
#print axioms NovemberBridge.ReflectedSlabTransferTrace.reflectedMoment_firstDiff_le
#print axioms NovemberBridge.ReflectedSlabTransferTrace.smoothed_le_bound_sq
#print axioms NovemberBridge.ReflectedSlabTransferTrace.novTime3SlabMark_novTime3MirrorLinks
#print axioms NovemberBridge.ReflectedSlabTransferTrace.reflectedSlabPair_eq_reflectedMoment
#print axioms NovemberBridge.ReflectedSlabTransferTrace.exists_physTransferGap
#print axioms NovemberBridge.ReflectedSlabTransferTrace.physTransferGap_strongCoupling
#print axioms NovemberBridge.ReflectedSlabTransferTrace.reflectedMoment_nonneg
#print axioms NovemberBridge.ReflectedSlabTransferTrace.reflectedMoment_eq_native
#print axioms NovemberBridge.ReflectedSlabTransferTrace.reflectedMoment_firstDiff_le_native
#print axioms NovemberBridge.ReflectedSlabTransferTrace.reflectedMoment_firstDiff_le_mesh
#print axioms NovemberBridge.ReflectedSlabTransferTrace.reflectedMoment_family_firstDiff_le

#print axioms NovemberBridge.ReflectedSlabTransferTrace.PhysTransferGap.toRealPhysicalTransferGap
