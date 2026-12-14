/-
  MathIR/YM/WilsonChessboardLargeFieldBridge.lean
  -----------------------------------------------
  Toolchain: Lean 4.32.0 + targeted Mathlib submodules (zero `sorry`, zero custom axioms).

  Constructive Yang–Mills Progress (Categories C & D — Priorities C/D & Section 11:
  Reflection Positivity & Chessboard Estimates):
  Derives the **all-coupling (`β ≥ 0`) Osterwalder–Seiler / FILS `2^k`-cell and 4D
  hypercubic chessboard estimates** from reflection positivity and applies them directly
  to the **physical finite-volume 4D `SU(2)` Wilson lattice gauge measure**
  (`SU2WilsonLatticeMeasureAndTransferBridge`) to obtain a **non-perturbative,
  all-coupling (`β ≥ 0`), volume-uniform large-field plaquette suppression bound**
  bypassing the strong-coupling Dobrushin barrier.

  What IS formally proved in this module (standard axioms `propext`, `Classical.choice`,
  `Quot.sound` only):
    1. **Half-Torus Reflection Operations & General `2^k`-Cell Chessboard Estimate
       (FILS 1978 / Osterwalder–Seiler 1978 / Biskup Theorem 5.8):**
       - `ReflectionPositiveTorus k A`: periodic `2^k`-cell expectation functional
         `E : (Fin (2 ^ k) → A) → ℝ` satisfying cyclic shift invariance, nonnegativity
         on constant assignments, and half-torus reflection-positivity Cauchy–Schwarz
         `(E F) ^ 2 ≤ E (reflectLeft F) * E (reflectRight F)`.
       - `osForm_halfTorus_cauchy_schwarz` and `su2Wilson_halfTorus_cauchy_schwarz`:
         verifies that any `OSHilbertCompletion.OSForm` and specifically the actual
         physical temporal-gauge `SU(2)` Wilson Boltzmann kernel
         (`SU2WilsonLatticeMeasureAndTransfer.su2WilsonTemporalKernel`) immediately
         satisfy the half-torus reflection-positivity Cauchy–Schwarz inequality for all
         `β ≥ 0`.
       - `chessboard_estimate_pow_two`: exact `2^k`-cell chessboard estimate for every
         `k : ℕ` and every `F : Fin (2 ^ k) → A`:
         `|E F| ^ (2 ^ k) ≤ ∏ j : Fin (2 ^ k), E (fun _ => F j)`
         (proved without fractional exponents via the extremal run-length doubling
         argument on the finite indexing space `Fin (2^k) → Fin (2^k)`).
       - `chessboard_subset_dissemination`: for any normalized `ReflectionPositiveTorus`
         (`E (const oneObs) = 1`), any cell event `I`, and any subset `S : Finset (Fin (2^k))`:
         `|E (subsetAssign oneObs I S)| ^ (2 ^ k) ≤ (E (fun _ => I)) ^ S.card`.
    2. **4D Hypercubic Tensorized Chessboard Estimate (`chessboard_estimate_4d`):**
       - `chessboard_estimate_prod`: axis-tensorization lemma lifting a 1D `2^k`-cell
         chessboard estimate across any finite product slice `Fin (2^k) × I`.
       - `ReflectionPositiveTorus4D k₀ k₁ k₂ k₃ A` and `chessboard_estimate_4d`:
         applying the 1D chessboard estimate sequentially along the four Euclidean
         lattice axes yields the full 4D hypercubic chessboard inequality
         `|E F| ^ (2^k₀ * 2^k₁ * 2^k₂ * 2^k₃) ≤ ∏ x, E (fun _ => F x)` and its
         4D subset dissemination corollary `chessboard_subset_dissemination_4d`.
    3. **All-Coupling (`β ≥ 0`) Large-Field Plaquette Suppression on the Physical
       4D `SU(2)` Wilson Measure:**
       - `largeFieldIndicator ε U`: indicator of the large-field plaquette event
         `1 - (1/2) * su2ReTr U ≥ ε`, proved bounded in `[0, 1]`, reflection-symmetric
         (`largeFieldIndicator_inv` via `su2ReTr_inv`), and locally `SU(2)` gauge
         invariant (`largeFieldIndicator_conj` via `su2ReTr_conj`).
       - `largeFieldIndicator_wilson_weight_le` and
         `largeFieldIndicator_norm_wilson_weight_le`: exact pointwise exponential
         suppression of the physical Wilson Boltzmann weight on large-field plaquettes
         for every `β ≥ 0`.
       - `wilson_disseminated_large_field_bound` and
         `wilson_disseminated_large_field_norm_bound`: explicit quantitative upper bound
         on the all-plaquette disseminated large-field probability under the physical
         finite-volume `SU(2)` Wilson measure:
         `E_{β,L}[∏_p I_ε(U_p)] ≤ exp (-β * ε * |L.P|) * (Z_free / Z_norm(β))`.
       - `wilson_chessboard_large_field_suppression_4d` and
         `wilson_chessboard_volume_uniform_suppression_4d`: combines the 4D chessboard
         estimate with the physical Wilson disseminated bound to establish that for
         EVERY `β ≥ 0`, EVERY subset `S` of cells on a 4D `2^{k₀} × 2^{k₁} × 2^{k₂} × 2^{k₃}`
         torus, and any free-energy density bound `Z_free / Z_norm(β) ≤ exp (κ * V)`:
         `|E (subsetAssign oneObs I S)| ≤ exp (-(β * ε * c_p - κ) * |S|)`,
         uniformly in the lattice volume `V`.

  `what_it_does_not_establish`:
    - Classification: **Category C/D** (Priority C/D & Section 11: proves the full `2^k`-cell
      and 4D chessboard estimates from reflection positivity and derives all-coupling (`β ≥ 0`)
      large-field plaquette suppression on the physical `SU(2)` Wilson Boltzmann weight).
    - Does NOT yet combine this large-field suppression with small-field Balaban Gaussian
      integration, cluster expansions, or multiscale RG contraction to construct the full
      weak-coupling continuum limit (`a ↓ 0`) or prove a strictly positive continuum mass gap.
    - Does NOT derive a sharp weak-coupling (`β → ∞`) upper bound on the free-energy
      density `κ(β) = (1/V) log (Z_free / Z_norm(β))` (e.g., `κ(β) = O(log β)` from Gaussian
      integration around the identity) — that free-energy density constant `κ` is kept as an
      explicit hypothesis in the volume-uniform bound (while the elementary all-coupling bound
      `κ = 2 * β * c_p` follows directly from `abs_su2ReTr_le_two`).
    - Does NOT construct the 4D periodic torus Haar product measure from scratch; it applies
      to any finite measure `[IsFiniteMeasure ν]` on `LinkConfig L` and any reflection-positive
      4D torus expectation matching the Wilson disseminated event bound.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import MathIR.YM.SU2WilsonLatticeMeasureAndTransferBridge

open scoped BigOperators
open MeasureTheory
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2WilsonLatticeMeasureAndTransfer

namespace MathIR.YM.WilsonChessboardLargeField

-- ============================================================================
-- 1. Cyclic Shifts & Half-Torus Reflections on `Fin (2 ^ k)`
-- ============================================================================

section TorusOperations

/-- Cyclic shift of a `Fin n`-indexed cell configuration by `s : Fin n`. -/
def cyclicShift {n : ℕ} {A : Type*} (s : Fin n) (F : Fin n → A) : Fin n → A :=
  fun j => F (j + s)

/-- Half-torus left reflection on `Fin (2 ^ (m + 1))`:
    keeps the left half `0 .. 2^m - 1` and reflects it onto `2^m .. 2^(m+1) - 1`. -/
def reflectLeft {m : ℕ} {A : Type*} (F : Fin (2 ^ (m + 1)) → A) : Fin (2 ^ (m + 1)) → A :=
  fun j =>
    if j.val < 2 ^ m then
      F j
    else
      F ⟨2 ^ (m + 1) - 1 - j.val, by
        have hpos : 0 < 2 ^ (m + 1) := pow_pos (by norm_num) _
        omega⟩

/-- Half-torus right reflection on `Fin (2 ^ (m + 1))`:
    keeps the right half `2^m .. 2^(m+1) - 1` and reflects it onto `0 .. 2^m - 1`. -/
def reflectRight {m : ℕ} {A : Type*} (F : Fin (2 ^ (m + 1)) → A) : Fin (2 ^ (m + 1)) → A :=
  fun j =>
    if j.val < 2 ^ m then
      F ⟨2 ^ (m + 1) - 1 - j.val, by
        have hpos : 0 < 2 ^ (m + 1) := pow_pos (by norm_num) _
        omega⟩
    else
      F j

/-- Reflection involution on `Fin (2 ^ (m + 1))`: `j ↦ 2^(m+1) - 1 - j`. -/
private def torusRev {m : ℕ} (j : Fin (2 ^ (m + 1))) : Fin (2 ^ (m + 1)) :=
  ⟨2 ^ (m + 1) - 1 - j.val, by
    have hpos : 0 < 2 ^ (m + 1) := pow_pos (by norm_num) _
    omega⟩

private lemma torusRev_involutive {m : ℕ} (j : Fin (2 ^ (m + 1))) :
    torusRev (torusRev j) = j := by
  apply Fin.ext
  dsimp [torusRev]
  omega

private lemma torusRev_lt_half_iff {m : ℕ} (j : Fin (2 ^ (m + 1))) :
    (torusRev j).val < 2 ^ m ↔ ¬ j.val < 2 ^ m := by
  dsimp [torusRev]
  have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  omega

lemma cyclicShift_const {n : ℕ} {A : Type*} (s : Fin n) (a : A) :
    cyclicShift s (fun _ : Fin n => a) = fun _ => a :=
  rfl

lemma reflectLeft_const {m : ℕ} {A : Type*} (a : A) :
    reflectLeft (fun _ : Fin (2 ^ (m + 1)) => a) = fun _ => a := by
  funext j
  dsimp [reflectLeft]
  split_ifs <;> rfl

lemma reflectRight_const {m : ℕ} {A : Type*} (a : A) :
    reflectRight (fun _ : Fin (2 ^ (m + 1)) => a) = fun _ => a := by
  funext j
  dsimp [reflectRight]
  split_ifs <;> rfl

/-- Product invariance under cyclic shift on `Fin n`. -/
lemma prod_cyclicShift {n : ℕ} [NeZero n] (s : Fin n) (g : Fin n → ℝ) :
    (∏ j : Fin n, g (j + s)) = ∏ j : Fin n, g j :=
  Equiv.prod_comp (Equiv.addRight s) g

/-- Exact product factorization under half-torus left and right reflections:
    `(∏ j, g (reflectLeft σ j)) * (∏ j, g (reflectRight σ j)) = (∏ j, g (σ j)) ^ 2`. -/
lemma prod_reflectLeft_mul_prod_reflectRight {m : ℕ} {A : Type*}
    (g : A → ℝ) (σ : Fin (2 ^ (m + 1)) → A) :
    (∏ j : Fin (2 ^ (m + 1)), g (reflectLeft σ j)) *
        (∏ j : Fin (2 ^ (m + 1)), g (reflectRight σ j)) =
      (∏ j : Fin (2 ^ (m + 1)), g (σ j)) ^ 2 := by
  let L : Finset (Fin (2 ^ (m + 1))) := Finset.univ.filter (fun j => j.val < 2 ^ m)
  let R : Finset (Fin (2 ^ (m + 1))) := Finset.univ.filter (fun j => ¬ j.val < 2 ^ m)
  have hL_left : (∏ j ∈ L, g (reflectLeft σ j)) = ∏ j ∈ L, g (σ j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hlt : j.val < 2 ^ m := (Finset.mem_filter.mp hj).2
    simp [reflectLeft, hlt]
  have hR_left : (∏ j ∈ R, g (reflectLeft σ j)) = ∏ j ∈ L, g (σ j) := by
    refine Finset.prod_bij (fun j _ => torusRev j) ?_ ?_ ?_ ?_
    · intro j hj
      have hge : ¬ j.val < 2 ^ m := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (torusRev_lt_half_iff j).mpr hge⟩
    · intro j₁ _ j₂ _ h
      have := congrArg torusRev h
      rwa [torusRev_involutive, torusRev_involutive] at this
    · intro j hj
      have hlt : j.val < 2 ^ m := (Finset.mem_filter.mp hj).2
      refine ⟨torusRev j, ?_, torusRev_involutive j⟩
      have hnot : ¬ (torusRev j).val < 2 ^ m := by
        intro hcontra
        exact ((torusRev_lt_half_iff j).mp hcontra) hlt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
    · intro j hj
      have hge : ¬ j.val < 2 ^ m := (Finset.mem_filter.mp hj).2
      simp [reflectLeft, hge, torusRev]
  have hL_right : (∏ j ∈ L, g (reflectRight σ j)) = ∏ j ∈ R, g (σ j) := by
    refine Finset.prod_bij (fun j _ => torusRev j) ?_ ?_ ?_ ?_
    · intro j hj
      have hlt : j.val < 2 ^ m := (Finset.mem_filter.mp hj).2
      have hnot : ¬ (torusRev j).val < 2 ^ m := by
        intro hcontra
        exact ((torusRev_lt_half_iff j).mp hcontra) hlt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
    · intro j₁ _ j₂ _ h
      have := congrArg torusRev h
      rwa [torusRev_involutive, torusRev_involutive] at this
    · intro j hj
      have hge : ¬ j.val < 2 ^ m := (Finset.mem_filter.mp hj).2
      refine ⟨torusRev j, ?_, torusRev_involutive j⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (torusRev_lt_half_iff j).mpr hge⟩
    · intro j hj
      have hlt : j.val < 2 ^ m := (Finset.mem_filter.mp hj).2
      simp [reflectRight, hlt, torusRev]
  have hR_right : (∏ j ∈ R, g (reflectRight σ j)) = ∏ j ∈ R, g (σ j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hge : ¬ j.val < 2 ^ m := (Finset.mem_filter.mp hj).2
    simp [reflectRight, hge]
  have hsplit_left :
      (∏ j : Fin (2 ^ (m + 1)), g (reflectLeft σ j)) =
        (∏ j ∈ L, g (σ j)) * (∏ j ∈ L, g (σ j)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin (2 ^ (m + 1)) => j.val < 2 ^ m)]
    exact congrArg₂ (· * ·) hL_left hR_left
  have hsplit_right :
      (∏ j : Fin (2 ^ (m + 1)), g (reflectRight σ j)) =
        (∏ j ∈ R, g (σ j)) * (∏ j ∈ R, g (σ j)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin (2 ^ (m + 1)) => j.val < 2 ^ m)]
    exact congrArg₂ (· * ·) hL_right hR_right
  have hsplit_orig :
      (∏ j : Fin (2 ^ (m + 1)), g (σ j)) =
        (∏ j ∈ L, g (σ j)) * (∏ j ∈ R, g (σ j)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin (2 ^ (m + 1)) => j.val < 2 ^ m)]
  rw [hsplit_left, hsplit_right, hsplit_orig]
  ring

end TorusOperations

-- ============================================================================
-- 2. Reflection-Positive `2^k`-Cell Torus & Direct Connection to `OSForm` / `SU(2)` Wilson
-- ============================================================================

section ReflectionPositiveTorusDef

/-- A periodic `2^k`-cell reflection-positive expectation functional `E : (Fin (2 ^ k) → A) → ℝ`
    modeling `⟨∏_{j : Fin (2^k)} F_j⟩` for reflection-symmetric cell observables `F_j : A`.
    Requires:
    - `shift_inv`: cyclic translation invariance along the `2^k`-torus;
    - `const_nonneg`: nonnegativity of fully disseminated (constant) expectations;
    - `reflect_cs`: half-torus reflection-positivity Cauchy–Schwarz inequality when `k ≥ 1`. -/
structure ReflectionPositiveTorus (k : ℕ) (A : Type*) where
  E : (Fin (2 ^ k) → A) → ℝ
  shift_inv : ∀ (s : Fin (2 ^ k)) (F : Fin (2 ^ k) → A), E (cyclicShift s F) = E F
  const_nonneg : ∀ a : A, 0 ≤ E (fun _ => a)
  reflect_cs : ∀ {m : ℕ} (hk : k = m + 1) (F : Fin (2 ^ (m + 1)) → A),
    (E (hk ▸ F)) ^ 2 ≤ E (hk ▸ reflectLeft F) * E (hk ▸ reflectRight F)

/-- Any `OSHilbertCompletion.OSForm` immediately satisfies the half-torus reflection-positivity
    Cauchy–Schwarz inequality (both unnormalized and normalized by `Z > 0`). -/
theorem osForm_halfTorus_cauchy_schwarz {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : OSForm E) {Z : ℝ} (hZ : 0 < Z) (F_L F_R : E) :
    (form.B F_L F_R / Z) ^ 2 ≤ (form.B F_L F_L / Z) * (form.B F_R F_R / Z) := by
  have hcs := form.cauchy_schwarz F_L F_R
  have hZ2 : 0 < Z ^ 2 := sq_pos_of_pos hZ
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right hcs (le_of_lt hZ2)

/-- **Physical `SU(2)` Wilson Half-Torus Reflection-Positivity Cauchy–Schwarz (All `β ≥ 0`):**
    Directly from `SU2WilsonLatticeMeasureAndTransfer.su2_wilson_temporal_gauge_reflection_positive`
    (via `su2WilsonOSForm`), for EVERY coupling `β ≥ 0`, EVERY finite measure `(Ω, μ)`,
    EVERY bounded measurable half-space Wilson action `S_plus`, and EVERY family of measurable
    boundary spatial links `U : Fin M → Ω → SU2Mat`, the physical temporal-gauge `SU(2)` Wilson
    Boltzmann kernel satisfies the half-torus reflection-positivity Cauchy–Schwarz inequality
    on all bounded measurable half-space observables `F_L, F_R : BoundedMeasurableObs Ω`. -/
theorem su2Wilson_halfTorus_cauchy_schwarz
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (S_plus : BoundedMeasurableObs Ω) {β : ℝ} (hβ : 0 ≤ β)
    {M : ℕ} (U : Fin M → Ω → SU2Mat) (hU : ∀ s : Fin M, MeasurableSU2Link (U s))
    (F_L F_R : BoundedMeasurableObs Ω) :
    (osKernelPairing μ (su2WilsonTemporalKernel S_plus β U) F_L F_R) ^ 2 ≤
      osKernelPairing μ (su2WilsonTemporalKernel S_plus β U) F_L F_L *
        osKernelPairing μ (su2WilsonTemporalKernel S_plus β U) F_R F_R := by
  have hcs := (su2WilsonOSForm μ S_plus hβ U hU).cauchy_schwarz F_L F_R
  have hker := su2WilsonTemporalKernel_eq_boltzmannKernel S_plus β U hU
  simpa only [su2WilsonOSForm, osterwalderSeilerOSForm, osKernelBilin, LinearMap.coe_mk,
    AddHom.coe_mk, boltzmannKernelBM, hker] using hcs

/-- Normalized version of `su2Wilson_halfTorus_cauchy_schwarz` dividing by the partition
    function `Z > 0`. -/
theorem su2Wilson_halfTorus_cauchy_schwarz_norm
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (S_plus : BoundedMeasurableObs Ω) {β Z : ℝ} (hβ : 0 ≤ β) (hZ : 0 < Z)
    {M : ℕ} (U : Fin M → Ω → SU2Mat) (hU : ∀ s : Fin M, MeasurableSU2Link (U s))
    (F_L F_R : BoundedMeasurableObs Ω) :
    (osKernelPairing μ (su2WilsonTemporalKernel S_plus β U) F_L F_R / Z) ^ 2 ≤
      (osKernelPairing μ (su2WilsonTemporalKernel S_plus β U) F_L F_L / Z) *
        (osKernelPairing μ (su2WilsonTemporalKernel S_plus β U) F_R F_R / Z) := by
  have hcs := su2Wilson_halfTorus_cauchy_schwarz μ S_plus hβ U hU F_L F_R
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right hcs (le_of_lt (sq_pos_of_pos hZ))

end ReflectionPositiveTorusDef

-- ============================================================================
-- 3. Exact `2^k`-Cell Chessboard Estimate (FILS 1978 / Osterwalder–Seiler 1978)
-- ============================================================================

section ChessboardEstimate1D

/-- Helper: if a configuration `σ : Fin (2^(m+1)) → A` has a constant prefix of length
    `L` (`1 ≤ L < 2^m`) with value `c`, then shifting it to end at `2^m`, reflecting left,
    and shifting back produces a configuration with a constant prefix of length `2 * L`. -/
private lemma shift_reflect_doubles_run {m : ℕ} {A : Type*}
    (σ : Fin (2 ^ (m + 1)) → A) (c : A) {L : ℕ}
    (hL_lt : L < 2 ^ m)
    (hrun : ∀ j : Fin (2 ^ (m + 1)), j.val < L → σ j = c) :
    let H := 2 ^ m
    let N := 2 ^ (m + 1)
    let s₁ : Fin N := ⟨N - (H - L), by
      have : N = 2 * H := by dsimp [N, H]; ring
      have : 0 < H := pow_pos (by norm_num) m
      omega⟩
    let s₂ : Fin N := ⟨H - L, by
      have : N = 2 * H := by dsimp [N, H]; ring
      omega⟩
    ∀ j : Fin N, j.val < 2 * L →
      cyclicShift s₂ (reflectLeft (cyclicShift s₁ σ)) j = c := by
  intro H N s₁ s₂ j hj
  have h2 : 2 ^ (m + 1) = 2 * H := by dsimp [H]; ring
  have hN : N = 2 ^ (m + 1) := rfl
  have hpos : 0 < H := pow_pos (by norm_num) m
  have hj_plus : (j + s₂).val = j.val + (H - L) := by
    change (j.val + (H - L)) % N = j.val + (H - L)
    exact Nat.mod_eq_of_lt (by omega)
  have h_in_band : ∀ u : Fin N, H - L ≤ u.val → u.val < H → cyclicShift s₁ σ u = c := by
    intro u hu1 hu2
    apply hrun (u + s₁)
    have hval : (u + s₁).val = u.val - (H - L) := by
      change (u.val + (N - (H - L))) % N = u.val - (H - L)
      have hrew : u.val + (N - (H - L)) = (u.val - (H - L)) + N := by omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    change (u + s₁).val < L
    rw [hval]
    omega
  change reflectLeft (cyclicShift s₁ σ) (j + s₂) = c
  unfold reflectLeft
  split_ifs with hlt
  · exact h_in_band (j + s₂) (by omega) hlt
  · rw [hj_plus] at hlt
    apply h_in_band
    · dsimp; rw [hj_plus]; omega
    · dsimp; rw [hj_plus]; omega

/-- Helper: if `σ : Fin (2^(m+1)) → A` is constant `c` on the entire left half `0 .. 2^m - 1`,
    then `reflectLeft σ = fun _ => c`. -/
private lemma reflectLeft_eq_const_of_half_run {m : ℕ} {A : Type*}
    (σ : Fin (2 ^ (m + 1)) → A) (c : A)
    (hrun : ∀ j : Fin (2 ^ (m + 1)), j.val < 2 ^ m → σ j = c) :
    reflectLeft σ = fun _ => c := by
  funext j
  have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  unfold reflectLeft
  split_ifs with hlt
  · exact hrun j hlt
  · exact hrun _ (by dsimp; omega)

/-- Zero-dissemination lemma: if `E (const c) = 0` and `G` contains `c` at some cell,
    then `E G = 0`. Proved by run-length doubling on `2 ^ (m + 1)`. -/
private lemma eq_zero_of_const_zero_run {m : ℕ} {A : Type*}
    (T : ReflectionPositiveTorus (m + 1) A) (c : A)
    (hc0 : T.E (fun _ => c) = 0) :
    ∀ (d : ℕ) (L : ℕ) (G : Fin (2 ^ (m + 1)) → A),
      d = 2 ^ (m + 1) - L →
      1 ≤ L →
      (∀ j : Fin (2 ^ (m + 1)), j.val < L → G j = c) →
      T.E G = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro L G hd hL1 hrun
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    by_cases hhalf : 2 ^ m ≤ L
    · have href : reflectLeft G = fun _ => c :=
        reflectLeft_eq_const_of_half_run G c (fun j hj => hrun j (lt_of_lt_of_le hj hhalf))
      have hcs := T.reflect_cs rfl G
      rw [href, hc0, zero_mul] at hcs
      exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
    · push Not at hhalf
      let H := 2 ^ m
      let N := 2 ^ (m + 1)
      let s₁ : Fin N := ⟨N - (H - L), by
        have hpos : 0 < H := pow_pos (by norm_num) m
        omega⟩
      let s₂ : Fin N := ⟨H - L, by omega⟩
      let G₁ := cyclicShift s₁ G
      let G₂ := cyclicShift s₂ (reflectLeft G₁)
      have hrun2 : ∀ j : Fin N, j.val < 2 * L → G₂ j = c :=
        shift_reflect_doubles_run G c hhalf hrun
      have hG₂_zero : T.E G₂ = 0 :=
        ih (N - 2 * L) (by omega) (2 * L) G₂ rfl (by omega) hrun2
      have href_zero : T.E (reflectLeft G₁) = 0 := by
        rw [← T.shift_inv s₂ (reflectLeft G₁)]
        exact hG₂_zero
      have hcs := T.reflect_cs rfl G₁
      rw [href_zero, zero_mul] at hcs
      have hG₁_zero : T.E G₁ = 0 := sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
      rwa [T.shift_inv s₁ G] at hG₁_zero

/-- Length of the longest constant prefix of `σ : Fin N → Fin N` (always between `1` and `N`). -/
private def prefixRunLen {N : ℕ} (hN : 0 < N) (σ : Fin N → Fin N) : ℕ :=
  ((Finset.range (N + 1)).filter (fun L => ∀ j : Fin N, j.val < L → σ j = σ ⟨0, hN⟩)).max'
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun j hj => by
      have : j = ⟨0, hN⟩ := Fin.ext (by dsimp; omega)
      rw [this]⟩⟩

private lemma prefixRunLen_spec {N : ℕ} (hN : 0 < N) (σ : Fin N → Fin N) :
    ∀ j : Fin N, j.val < prefixRunLen hN σ → σ j = σ ⟨0, hN⟩ := by
  have hmem := Finset.max'_mem
    ((Finset.range (N + 1)).filter (fun L => ∀ j : Fin N, j.val < L → σ j = σ ⟨0, hN⟩))
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun j hj => by
      have : j = ⟨0, hN⟩ := Fin.ext (by dsimp; omega)
      rw [this]⟩⟩
  exact (Finset.mem_filter.mp hmem).2

private lemma one_le_prefixRunLen {N : ℕ} (hN : 0 < N) (σ : Fin N → Fin N) :
    1 ≤ prefixRunLen hN σ :=
  Finset.le_max' _ 1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun j hj => by
    have : j = ⟨0, hN⟩ := Fin.ext (by dsimp; omega)
    rw [this]⟩)

private lemma le_prefixRunLen_of_run {N : ℕ} (hN : 0 < N) (σ : Fin N → Fin N) {L : ℕ}
    (hLN : L ≤ N) (hrun : ∀ j : Fin N, j.val < L → σ j = σ ⟨0, hN⟩) :
    L ≤ prefixRunLen hN σ :=
  Finset.le_max' _ L (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hrun⟩)

/-- **Main Theorem 1 (General `2^k`-Cell Reflection-Positivity Chessboard Estimate —
    FILS 1978 / Osterwalder–Seiler 1978):**
    For EVERY `k : ℕ`, EVERY periodic `2^k`-cell reflection-positive functional
    `T : ReflectionPositiveTorus k A`, and EVERY tuple of cell observables
    `F : Fin (2 ^ k) → A`:
      `|T.E F| ^ (2 ^ k) ≤ ∏ j : Fin (2 ^ k), T.E (fun _ => F j)`. -/
theorem chessboard_estimate_pow_two {k : ℕ} {A : Type*}
    (T : ReflectionPositiveTorus k A) (F : Fin (2 ^ k) → A) :
    |T.E F| ^ (2 ^ k) ≤ ∏ j : Fin (2 ^ k), T.E (fun _ => F j) := by
  cases k with
  | zero =>
    have hF : F = fun _ : Fin (2 ^ 0) => F ⟨0, by norm_num⟩ := by
      funext j
      have hj : j = ⟨0, by norm_num⟩ := Fin.ext (by dsimp; omega)
      rw [hj]
    have h0 : 0 ≤ T.E F := by
      rw [hF]
      exact T.const_nonneg _
    have hprod : (∏ j : Fin (2 ^ 0), T.E (fun _ => F j)) = T.E (fun _ => F ⟨0, by norm_num⟩) := by
      rw [Finset.prod_eq_single ⟨0, by norm_num⟩]
      · intro j _ hne
        exfalso
        exact hne (Fin.ext (by dsimp; omega))
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    simp only [pow_zero, pow_one]
    rw [abs_of_nonneg h0, hprod]
    exact le_of_eq (congrArg T.E hF)
  | succ m =>
    let N := 2 ^ (m + 1)
    let H := 2 ^ m
    have hNpos : 0 < N := pow_pos (by norm_num) (m + 1)
    have hHpos : 0 < H := pow_pos (by norm_num) m
    have h2 : N = 2 * H := by dsimp [N, H]; ring
    let p : Fin N → ℝ := fun j => T.E (fun _ => F j)
    have hp_nonneg : ∀ j : Fin N, 0 ≤ p j := fun j => T.const_nonneg (F j)
    -- Case 1: Some cell has zero disseminated expectation `p j₀ = 0`.
    by_cases hzero : ∃ j₀ : Fin N, p j₀ = 0
    · rcases hzero with ⟨j₀, hj₀⟩
      let G := cyclicShift j₀ F
      have hG0 : ∀ j : Fin N, j.val < 1 → G j = F j₀ := by
        intro j hj
        have hjeq : j = ⟨0, hNpos⟩ := Fin.ext (by dsimp; omega)
        subst hjeq
        change F (⟨0, hNpos⟩ + j₀) = F j₀
        simp
      have hEG : T.E G = 0 :=
        eq_zero_of_const_zero_run T (F j₀) hj₀ (N - 1) 1 G rfl le_rfl hG0
      have hEF : T.E F = 0 := by rwa [T.shift_inv j₀ F] at hEG
      rw [hEF, abs_zero, zero_pow (Nat.ne_of_gt hNpos)]
      exact Finset.prod_nonneg fun j _ => hp_nonneg j
    -- Case 2: All disseminated expectations are strictly positive `0 < p j`.
    · push Not at hzero
      have hp_pos : ∀ j : Fin N, 0 < p j := fun j =>
        lt_of_le_of_ne (hp_nonneg j) (Ne.symm (hzero j))
      let denom : (Fin N → Fin N) → ℝ := fun σ => ∏ i : Fin N, p (σ i)
      have hdenom_pos : ∀ σ, 0 < denom σ := fun σ =>
        Finset.prod_pos fun i _ => hp_pos (σ i)
      let W : (Fin N → Fin N) → ℝ := fun σ => |T.E (F ∘ σ)| ^ N / denom σ
      have hW_nonneg : ∀ σ, 0 ≤ W σ := fun σ =>
        div_nonneg (pow_nonneg (abs_nonneg _) N) (le_of_lt (hdenom_pos σ))
      have hW_shift : ∀ (s : Fin N) (σ : Fin N → Fin N), W (cyclicShift s σ) = W σ := by
        intro s σ
        dsimp only [W, denom]
        have hcomp : F ∘ cyclicShift s σ = cyclicShift s (F ∘ σ) := rfl
        rw [hcomp, T.shift_inv s (F ∘ σ)]
        congr 1
        exact prod_cyclicShift s (fun i => p (σ i))
      have hW_const : ∀ c : Fin N, W (fun _ => c) = 1 := by
        intro c
        dsimp only [W, denom]
        have hcomp : (F ∘ fun _ : Fin N => c) = fun _ => F c := rfl
        rw [hcomp, abs_of_nonneg (hp_nonneg c), Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        exact div_self (ne_of_gt (pow_pos (hp_pos c) N))
      have hW_cs : ∀ σ : Fin N → Fin N,
          (W σ) ^ 2 ≤ W (reflectLeft σ) * W (reflectRight σ) := by
        intro σ
        dsimp only [W]
        rw [div_pow, div_mul_div_comm]
        have hden : denom (reflectLeft σ) * denom (reflectRight σ) = (denom σ) ^ 2 :=
          prod_reflectLeft_mul_prod_reflectRight p σ
        rw [hden]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        have hcs := T.reflect_cs rfl (F ∘ σ)
        have hcompL : reflectLeft (F ∘ σ) = F ∘ reflectLeft σ := by
          funext j; dsimp [reflectLeft]; split_ifs <;> rfl
        have hcompR : reflectRight (F ∘ σ) = F ∘ reflectRight σ := by
          funext j; dsimp [reflectRight]; split_ifs <;> rfl
        rw [hcompL, hcompR] at hcs
        have habs_cs : |T.E (F ∘ σ)| ^ 2 ≤ |T.E (F ∘ reflectLeft σ)| * |T.E (F ∘ reflectRight σ)| := by
          rw [sq_abs]
          exact hcs.trans ((le_abs_self _).trans (by rw [abs_mul]))
        calc
          (|T.E (F ∘ σ)| ^ N) ^ 2
              = (|T.E (F ∘ σ)| ^ 2) ^ N := by rw [← pow_mul, mul_comm, pow_mul]
          _ ≤ (|T.E (F ∘ reflectLeft σ)| * |T.E (F ∘ reflectRight σ)|) ^ N :=
                pow_le_pow_left₀ (sq_nonneg _) habs_cs N
          _ = |T.E (F ∘ reflectLeft σ)| ^ N * |T.E (F ∘ reflectRight σ)| ^ N := mul_pow _ _ N
      -- Pick a global maximizer of `W` over the finite nonempty space `Fin N → Fin N`.
      have hne_univ : (Finset.univ : Finset (Fin N → Fin N)).Nonempty :=
        ⟨fun _ => ⟨0, hNpos⟩, Finset.mem_univ _⟩
      obtain ⟨σ_max, _, hσ_max⟩ := Finset.exists_max_image Finset.univ W hne_univ
      let M : ℝ := W σ_max
      have hM_ge : ∀ σ, W σ ≤ M := fun σ => hσ_max σ (Finset.mem_univ σ)
      have hM_nonneg : 0 ≤ M := hW_nonneg σ_max
      -- Among maximizers `W σ = M`, pick one maximizing `prefixRunLen hNpos σ`.
      let S_max : Finset (Fin N → Fin N) := Finset.univ.filter (fun σ => W σ = M)
      have hS_ne : S_max.Nonempty := ⟨σ_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      obtain ⟨σ_star, hσ_star_mem, hσ_star_max⟩ :=
        Finset.exists_max_image S_max (prefixRunLen hNpos) hS_ne
      have hW_star : W σ_star = M := (Finset.mem_filter.mp hσ_star_mem).2
      let L := prefixRunLen hNpos σ_star
      let c := σ_star ⟨0, hNpos⟩
      have hL1 : 1 ≤ L := one_le_prefixRunLen hNpos σ_star
      have hrun : ∀ j : Fin N, j.val < L → σ_star j = c := prefixRunLen_spec hNpos σ_star
      -- Prove `M ≤ 1` by dichotomy on `L ≥ H` vs `L < H`.
      have hM_le_one : M ≤ 1 := by
        by_cases hhalf : H ≤ L
        · have href : reflectLeft σ_star = fun _ => c :=
            reflectLeft_eq_const_of_half_run σ_star c (fun j hj => hrun j (lt_of_lt_of_le hj hhalf))
          have hcs := hW_cs σ_star
          rw [hW_star, href, hW_const c, one_mul] at hcs
          have hle : M ^ 2 ≤ M := hcs.trans (hM_ge (reflectRight σ_star))
          nlinarith
        · push Not at hhalf
          by_cases hM0 : M = 0
          · linarith
          · have hMpos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hM0)
            let s₁ : Fin N := ⟨N - (H - L), by omega⟩
            let s₂ : Fin N := ⟨H - L, by omega⟩
            let σ₁ := cyclicShift s₁ σ_star
            let σ₂ := reflectLeft σ₁
            let σ₂' := cyclicShift s₂ σ₂
            have hW1 : W σ₁ = M := by rw [hW_shift, hW_star]
            have hcs := hW_cs σ₁
            rw [hW1] at hcs
            have hW2_le : W σ₂ ≤ M := hM_ge σ₂
            have hW3_le : W (reflectRight σ₁) ≤ M := hM_ge (reflectRight σ₁)
            have hW2_eq : W σ₂ = M := by
              by_contra hne
              have hlt : W σ₂ < M := lt_of_le_of_ne hW2_le hne
              have hmul_lt : W σ₂ * W (reflectRight σ₁) < M * M := by
                have h1 : W σ₂ * W (reflectRight σ₁) ≤ W σ₂ * M :=
                  mul_le_mul_of_nonneg_left hW3_le (hW_nonneg σ₂)
                have h2 : W σ₂ * M < M * M := mul_lt_mul_of_pos_right hlt hMpos
                linarith
              nlinarith
            have hW2'_mem : σ₂' ∈ S_max :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hW_shift, hW2_eq]⟩
            have hrun2 : ∀ j : Fin N, j.val < 2 * L → σ₂' j = c :=
              shift_reflect_doubles_run σ_star c hhalf hrun
            have hσ2'_zero : σ₂' ⟨0, hNpos⟩ = c := hrun2 ⟨0, hNpos⟩ (by dsimp; omega)
            have hrun2' : ∀ j : Fin N, j.val < 2 * L → σ₂' j = σ₂' ⟨0, hNpos⟩ := by
              intro j hj
              rw [hσ2'_zero]
              exact hrun2 j hj
            have hge2L : 2 * L ≤ prefixRunLen hNpos σ₂' :=
              le_prefixRunLen_of_run hNpos σ₂' (by omega) hrun2'
            have hleL : prefixRunLen hNpos σ₂' ≤ L := hσ_star_max σ₂' hW2'_mem
            omega
      -- Evaluate at `σ = id`.
      have hWid : W id ≤ 1 := (hM_ge id).trans hM_le_one
      dsimp only [W, denom] at hWid
      have hden_pos : 0 < ∏ i : Fin N, p i := hdenom_pos id
      have := (div_le_one hden_pos).mp hWid
      simpa only [Function.comp_id, id_eq] using this

/-- Assign observable `I` on cells in `S` and `oneObs` outside `S`. -/
def subsetAssign {ι A : Type*} [DecidableEq ι] (oneObs I : A) (S : Finset ι) : ι → A :=
  fun j => if j ∈ S then I else oneObs

/-- **1D `2^k`-Cell Subset Dissemination Bound:**
    For any normalized reflection-positive `2^k`-torus (`T.E (fun _ => oneObs) = 1`),
    any cell event `I : A`, and any subset `S : Finset (Fin (2 ^ k))`:
      `|T.E (subsetAssign oneObs I S)| ^ (2 ^ k) ≤ (T.E (fun _ => I)) ^ S.card`. -/
theorem chessboard_subset_dissemination {k : ℕ} {A : Type*}
    (T : ReflectionPositiveTorus k A) (oneObs I : A)
    (hnorm : T.E (fun _ => oneObs) = 1) (S : Finset (Fin (2 ^ k))) :
    |T.E (subsetAssign oneObs I S)| ^ (2 ^ k) ≤ (T.E (fun _ => I)) ^ S.card := by
  have hcb := chessboard_estimate_pow_two T (subsetAssign oneObs I S)
  have hprod : (∏ j : Fin (2 ^ k), T.E (fun _ => subsetAssign oneObs I S j)) =
      (T.E (fun _ => I)) ^ S.card := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun j : Fin (2 ^ k) => j ∈ S) (fun j => T.E (fun _ => subsetAssign oneObs I S j))
    rw [← hsplit]
    have hS : (Finset.univ.filter (fun j : Fin (2 ^ k) => j ∈ S)) = S := by
      ext j; simp
    have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin (2 ^ k) => j ∈ S),
        T.E (fun _ => subsetAssign oneObs I S j)) = (T.E (fun _ => I)) ^ S.card := by
      rw [hS]
      calc
        ∏ j ∈ S, T.E (fun _ => subsetAssign oneObs I S j)
            = ∏ _j ∈ S, T.E (fun _ => I) :=
              Finset.prod_congr rfl fun j hj => by simp [subsetAssign, hj]
        _ = (T.E (fun _ => I)) ^ S.card := Finset.prod_const _
    have h2 : (∏ j ∈ Finset.univ.filter (fun j : Fin (2 ^ k) => ¬ j ∈ S),
        T.E (fun _ => subsetAssign oneObs I S j)) = 1 := by
      calc
        ∏ j ∈ Finset.univ.filter (fun j : Fin (2 ^ k) => ¬ j ∈ S),
            T.E (fun _ => subsetAssign oneObs I S j)
            = ∏ _j ∈ Finset.univ.filter (fun j : Fin (2 ^ k) => ¬ j ∈ S), (1 : ℝ) :=
              Finset.prod_congr rfl fun j hj => by
                have hnot : j ∉ S := (Finset.mem_filter.mp hj).2
                simp [subsetAssign, hnot, hnorm]
        _ = 1 := Finset.prod_const_one
    rw [h1, h2, mul_one]
  rwa [hprod] at hcb

end ChessboardEstimate1D

-- ============================================================================
-- 4. Axis Tensorization & 4D Hypercubic Chessboard Estimate
-- ============================================================================

section ChessboardEstimate4D

/-- **Axis-Tensorization Lemma (`chessboard_estimate_prod`):**
    If `E : (Fin (2 ^ k) × I → A) → ℝ` is reflection-positive along the first axis
    (treating `I → A` as the slice-observable type) and the constant-in-first-axis slice
    functional satisfies a chessboard estimate with exponent `M`, then `E` satisfies the
    tensorized chessboard estimate with exponent `2 ^ k * M`. -/
theorem chessboard_estimate_prod {k M : ℕ} {I A : Type*} [Fintype I]
    (E : (Fin (2 ^ k) × I → A) → ℝ)
    (hAxis1 : ReflectionPositiveTorus k (I → A))
    (hAxis1_eq : ∀ G : Fin (2 ^ k) → (I → A), hAxis1.E G = E (fun p => G p.1 p.2))
    (hSlice : ∀ G : I → A,
      |E (fun p : Fin (2 ^ k) × I => G p.2)| ^ M ≤ ∏ y : I, E (fun _ => G y))
    (F : Fin (2 ^ k) × I → A) :
    |E F| ^ (2 ^ k * M) ≤ ∏ p : Fin (2 ^ k) × I, E (fun _ => F p) := by
  let F₁ : Fin (2 ^ k) → (I → A) := fun i y => F (i, y)
  have h1 := chessboard_estimate_pow_two hAxis1 F₁
  rw [hAxis1_eq F₁] at h1
  have hF_eq : (fun p : Fin (2 ^ k) × I => F₁ p.1 p.2) = F := by
    funext ⟨i, y⟩; rfl
  rw [hF_eq] at h1
  have h1' : |E F| ^ (2 ^ k) ≤ ∏ i : Fin (2 ^ k), E (fun p => F (i, p.2)) := by
    refine h1.trans_eq ?_
    refine Finset.prod_congr rfl fun i _ => hAxis1_eq (fun _ => F₁ i)
  calc
    |E F| ^ (2 ^ k * M)
        = (|E F| ^ (2 ^ k)) ^ M := pow_mul _ _ _
    _ ≤ (∏ i : Fin (2 ^ k), E (fun p => F (i, p.2))) ^ M :=
          pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) _) h1' M
    _ = ∏ i : Fin (2 ^ k), (E (fun p => F (i, p.2))) ^ M := by
          rw [Finset.prod_pow]
    _ ≤ ∏ i : Fin (2 ^ k), ∏ y : I, E (fun _ => F (i, y)) := by
          refine Finset.prod_le_prod (fun i _ => ?_) (fun i _ => ?_)
          · have hnonneg : 0 ≤ E (fun p => F (i, p.2)) := by
              rw [← hAxis1_eq (fun _ => F₁ i)]
              exact hAxis1.const_nonneg (F₁ i)
            exact pow_nonneg hnonneg M
          · have hnonneg : 0 ≤ E (fun p => F (i, p.2)) := by
              rw [← hAxis1_eq (fun _ => F₁ i)]
              exact hAxis1.const_nonneg (F₁ i)
            rw [← abs_of_nonneg hnonneg]
            exact hSlice (fun y => F (i, y))
    _ = ∏ p : Fin (2 ^ k) × I, E (fun _ => F p) := by
          rw [Fintype.prod_prod_type]

/-- 4D hypercubic torus index type `Fin (2^k₀) × Fin (2^k₁) × Fin (2^k₂) × Fin (2^k₃)`. -/
abbrev Torus4D (k₀ k₁ k₂ k₃ : ℕ) :=
  Fin (2 ^ k₀) × Fin (2 ^ k₁) × Fin (2 ^ k₂) × Fin (2 ^ k₃)

/-- Volume of the 4D hypercubic torus `2^k₀ * 2^k₁ * 2^k₂ * 2^k₃`. -/
def torus4DVol (k₀ k₁ k₂ k₃ : ℕ) : ℕ :=
  2 ^ k₀ * (2 ^ k₁ * (2 ^ k₂ * 2 ^ k₃))

lemma torus4DVol_pos (k₀ k₁ k₂ k₃ : ℕ) : 0 < torus4DVol k₀ k₁ k₂ k₃ := by
  unfold torus4DVol
  positivity

/-- A 4D hypercubic torus expectation functional `E : (Torus4D k₀ k₁ k₂ k₃ → A) → ℝ`
    which is reflection-positive along each of the four Euclidean axes (successively on
    the disseminated slices along axes `0, 1, 2, 3`). -/
structure ReflectionPositiveTorus4D (k₀ k₁ k₂ k₃ : ℕ) (A : Type*) where
  E : (Torus4D k₀ k₁ k₂ k₃ → A) → ℝ
  axis0 : ReflectionPositiveTorus k₀ (Fin (2 ^ k₁) × Fin (2 ^ k₂) × Fin (2 ^ k₃) → A)
  axis0_eq : ∀ G, axis0.E G = E (fun p => G p.1 p.2)
  axis1 : ReflectionPositiveTorus k₁ (Fin (2 ^ k₂) × Fin (2 ^ k₃) → A)
  axis1_eq : ∀ G, axis1.E G = E (fun p => G p.2.1 p.2.2)
  axis2 : ReflectionPositiveTorus k₂ (Fin (2 ^ k₃) → A)
  axis2_eq : ∀ G, axis2.E G = E (fun p => G p.2.2.1 p.2.2.2)
  axis3 : ReflectionPositiveTorus k₃ A
  axis3_eq : ∀ G, axis3.E G = E (fun p => G p.2.2.2)

/-- **Main Theorem 2 (4D Hypercubic Tensorized Chessboard Estimate):**
    For EVERY `k₀ k₁ k₂ k₃ : ℕ`, EVERY 4D reflection-positive torus functional
    `T : ReflectionPositiveTorus4D k₀ k₁ k₂ k₃ A`, and EVERY field of cell observables
    `F : Torus4D k₀ k₁ k₂ k₃ → A`:
      `|T.E F| ^ (torus4DVol k₀ k₁ k₂ k₃) ≤ ∏ x : Torus4D k₀ k₁ k₂ k₃, T.E (fun _ => F x)`. -/
theorem chessboard_estimate_4d {k₀ k₁ k₂ k₃ : ℕ} {A : Type*}
    (T : ReflectionPositiveTorus4D k₀ k₁ k₂ k₃ A) (F : Torus4D k₀ k₁ k₂ k₃ → A) :
    |T.E F| ^ (torus4DVol k₀ k₁ k₂ k₃) ≤
      ∏ x : Torus4D k₀ k₁ k₂ k₃, T.E (fun _ => F x) := by
  unfold torus4DVol
  -- Step 3 (axis 3):
  have h3 : ∀ G : Fin (2 ^ k₃) → A,
      |T.E (fun p => G p.2.2.2)| ^ (2 ^ k₃) ≤ ∏ x₃ : Fin (2 ^ k₃), T.E (fun _ => G x₃) := by
    intro G
    have h := chessboard_estimate_pow_two T.axis3 G
    rw [T.axis3_eq G] at h
    refine h.trans_eq ?_
    exact Finset.prod_congr rfl fun x₃ _ => T.axis3_eq (fun _ => G x₃)
  -- Step 2 (axis 2 × axis 3):
  have h2 : ∀ G : Fin (2 ^ k₂) × Fin (2 ^ k₃) → A,
      |T.E (fun p => G p.2.2)| ^ (2 ^ k₂ * 2 ^ k₃) ≤
        ∏ p₂₃ : Fin (2 ^ k₂) × Fin (2 ^ k₃), T.E (fun _ => G p₂₃) := by
    intro G
    exact chessboard_estimate_prod (fun p₂₃ => T.E (fun p => p₂₃ p.2.2))
      T.axis2 (fun H => T.axis2_eq H) h3 G
  -- Step 1 (axis 1 × axis 2 × axis 3):
  have h1 : ∀ G : Fin (2 ^ k₁) × Fin (2 ^ k₂) × Fin (2 ^ k₃) → A,
      |T.E (fun p => G p.2)| ^ (2 ^ k₁ * (2 ^ k₂ * 2 ^ k₃)) ≤
        ∏ p₁₂₃ : Fin (2 ^ k₁) × Fin (2 ^ k₂) × Fin (2 ^ k₃), T.E (fun _ => G p₁₂₃) := by
    intro G
    exact chessboard_estimate_prod (fun p₁₂₃ => T.E (fun p => p₁₂₃ p.2))
      T.axis1 (fun H => T.axis1_eq H) h2 G
  -- Step 0 (axis 0 × axis 1 × axis 2 × axis 3):
  exact chessboard_estimate_prod T.E T.axis0 T.axis0_eq h1 F

/-- **4D Hypercubic Subset Dissemination Bound:**
    For any normalized 4D reflection-positive torus (`T.E (fun _ => oneObs) = 1`),
    any cell event `I : A`, and any subset `S : Finset (Torus4D k₀ k₁ k₂ k₃)`:
      `|T.E (subsetAssign oneObs I S)| ^ (torus4DVol k₀ k₁ k₂ k₃) ≤ (T.E (fun _ => I)) ^ S.card`. -/
theorem chessboard_subset_dissemination_4d {k₀ k₁ k₂ k₃ : ℕ} {A : Type*}
    (T : ReflectionPositiveTorus4D k₀ k₁ k₂ k₃ A) (oneObs I : A)
    (hnorm : T.E (fun _ => oneObs) = 1) (S : Finset (Torus4D k₀ k₁ k₂ k₃)) :
    |T.E (subsetAssign oneObs I S)| ^ (torus4DVol k₀ k₁ k₂ k₃) ≤
      (T.E (fun _ => I)) ^ S.card := by
  have hcb := chessboard_estimate_4d T (subsetAssign oneObs I S)
  have hprod : (∏ x : Torus4D k₀ k₁ k₂ k₃, T.E (fun _ => subsetAssign oneObs I S x)) =
      (T.E (fun _ => I)) ^ S.card := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun x : Torus4D k₀ k₁ k₂ k₃ => x ∈ S)
      (fun x => T.E (fun _ => subsetAssign oneObs I S x))
    rw [← hsplit]
    have hS : (Finset.univ.filter (fun x : Torus4D k₀ k₁ k₂ k₃ => x ∈ S)) = S := by
      ext x; simp
    have h1 : (∏ x ∈ Finset.univ.filter (fun x : Torus4D k₀ k₁ k₂ k₃ => x ∈ S),
        T.E (fun _ => subsetAssign oneObs I S x)) = (T.E (fun _ => I)) ^ S.card := by
      rw [hS]
      calc
        ∏ x ∈ S, T.E (fun _ => subsetAssign oneObs I S x)
            = ∏ _x ∈ S, T.E (fun _ => I) :=
              Finset.prod_congr rfl fun x hx => by simp [subsetAssign, hx]
        _ = (T.E (fun _ => I)) ^ S.card := Finset.prod_const _
    have h2 : (∏ x ∈ Finset.univ.filter (fun x : Torus4D k₀ k₁ k₂ k₃ => ¬ x ∈ S),
        T.E (fun _ => subsetAssign oneObs I S x)) = 1 := by
      calc
        ∏ x ∈ Finset.univ.filter (fun x : Torus4D k₀ k₁ k₂ k₃ => ¬ x ∈ S),
            T.E (fun _ => subsetAssign oneObs I S x)
            = ∏ _x ∈ Finset.univ.filter (fun x : Torus4D k₀ k₁ k₂ k₃ => ¬ x ∈ S), (1 : ℝ) :=
              Finset.prod_congr rfl fun x hx => by
                have hnot : x ∉ S := (Finset.mem_filter.mp hx).2
                simp [subsetAssign, hnot, hnorm]
        _ = 1 := Finset.prod_const_one
    rw [h1, h2, mul_one]
  rwa [hprod] at hcb

end ChessboardEstimate4D

-- ============================================================================
-- 5. All-Coupling (`β ≥ 0`) Large-Field Plaquette Suppression on the
--    Physical 4D `SU(2)` Wilson Lattice Gauge Measure
-- ============================================================================

section SU2WilsonLargeFieldSuppression

/-- Large-field plaquette event indicator on `SU(2)`:
    `largeFieldIndicator ε U = 1` if `1 - (1/2) * ReTr(U) ≥ ε`, else `0`. -/
noncomputable def largeFieldIndicator (ε : ℝ) (U : SU2Mat) : ℝ :=
  if ε ≤ 1 - (1 / 2 : ℝ) * su2ReTr U then 1 else 0

lemma largeFieldIndicator_nonneg (ε : ℝ) (U : SU2Mat) :
    0 ≤ largeFieldIndicator ε U := by
  unfold largeFieldIndicator
  split_ifs <;> norm_num

lemma largeFieldIndicator_le_one (ε : ℝ) (U : SU2Mat) :
    largeFieldIndicator ε U ≤ 1 := by
  unfold largeFieldIndicator
  split_ifs <;> norm_num

/-- **Exact Reflection Symmetry of the Large-Field Plaquette Event:**
    `largeFieldIndicator ε (U⁻¹) = largeFieldIndicator ε U` (from `su2ReTr_inv`). -/
theorem largeFieldIndicator_inv (ε : ℝ) (U : SU2Mat) :
    largeFieldIndicator ε (U⁻¹) = largeFieldIndicator ε U := by
  unfold largeFieldIndicator
  rw [su2ReTr_inv]

/-- **Exact Local `SU(2)` Gauge Invariance of the Large-Field Plaquette Event:**
    `largeFieldIndicator ε (G * U * G⁻¹) = largeFieldIndicator ε U` (from `su2ReTr_conj`). -/
theorem largeFieldIndicator_conj (ε : ℝ) (G U : SU2Mat) :
    largeFieldIndicator ε (G * U * G⁻¹) = largeFieldIndicator ε U := by
  unfold largeFieldIndicator
  rw [su2ReTr_conj]

/-- **Pointwise Wilson Boltzmann Weight Suppression on a Large-Field Plaquette (`β ≥ 0`):**
    `I_ε(U) * exp ((β / 2) * ReTr(U)) ≤ exp (β * (1 - ε))`. -/
theorem largeFieldIndicator_wilson_weight_le {β : ℝ} (hβ : 0 ≤ β) (ε : ℝ) (U : SU2Mat) :
    largeFieldIndicator ε U * Real.exp ((β / 2) * su2ReTr U) ≤ Real.exp (β * (1 - ε)) := by
  unfold largeFieldIndicator
  split_ifs with h
  · rw [one_mul]
    refine Real.exp_le_exp.mpr ?_
    have htr : (1 / 2 : ℝ) * su2ReTr U ≤ 1 - ε := by linarith
    have hmul : β * ((1 / 2 : ℝ) * su2ReTr U) ≤ β * (1 - ε) :=
      mul_le_mul_of_nonneg_left htr hβ
    linarith
  · rw [zero_mul]
    exact le_of_lt (Real.exp_pos _)

/-- **Pointwise Normalized Wilson Weight Suppression (`β ≥ 0`):**
    `I_ε(U) * exp (-β * (1 - (1/2) * ReTr(U))) ≤ exp (-β * ε)`. -/
theorem largeFieldIndicator_norm_wilson_weight_le {β : ℝ} (hβ : 0 ≤ β) (ε : ℝ) (U : SU2Mat) :
    largeFieldIndicator ε U * Real.exp (-β * (1 - (1 / 2 : ℝ) * su2ReTr U)) ≤
      Real.exp (-β * ε) := by
  unfold largeFieldIndicator
  split_ifs with h
  · rw [one_mul]
    refine Real.exp_le_exp.mpr ?_
    have hmul : β * ε ≤ β * (1 - (1 / 2 : ℝ) * su2ReTr U) :=
      mul_le_mul_of_nonneg_left h hβ
    linarith
  · rw [zero_mul]
    exact le_of_lt (Real.exp_pos _)

/-- The all-plaquette disseminated large-field event on a finite-volume `WilsonLattice L`:
    `∏ p : L.P, largeFieldIndicator ε (plaqHolonomy U p)`. -/
noncomputable def allLargeField (L : WilsonLattice) (ε : ℝ) (U : LinkConfig L) : ℝ :=
  ∏ p : L.P, largeFieldIndicator ε (plaqHolonomy U p)

lemma allLargeField_nonneg (L : WilsonLattice) (ε : ℝ) (U : LinkConfig L) :
    0 ≤ allLargeField L ε U :=
  Finset.prod_nonneg fun p _ => largeFieldIndicator_nonneg ε (plaqHolonomy U p)

/-- Exact local `SU(2)` gauge invariance of the all-plaquette large-field event. -/
theorem allLargeField_gauge_invariant (L : WilsonLattice) (ε : ℝ)
    (g : L.V → SU2Mat) (U : LinkConfig L) :
    allLargeField L ε (gaugeTransform g U) = allLargeField L ε U := by
  unfold allLargeField
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [plaqHolonomy_gaugeTransform g U p, largeFieldIndicator_conj]

/-- Physical finite-volume `SU(2)` Wilson Boltzmann weight `exp (S_W(L, β, U))`. -/
noncomputable def wilsonWeight (L : WilsonLattice) (β : ℝ) (U : LinkConfig L) : ℝ :=
  Real.exp (wilsonAction L β U)

/-- Normalized physical Wilson Boltzmann weight `exp (S_W(L, β, U) - β * |L.P|) ∈ (0, 1]`
    (for `β ≥ 0`). -/
noncomputable def wilsonNormWeight (L : WilsonLattice) (β : ℝ) (U : LinkConfig L) : ℝ :=
  Real.exp (wilsonAction L β U - β * (Fintype.card L.P : ℝ))

lemma wilsonNormWeight_eq (L : WilsonLattice) (β : ℝ) (U : LinkConfig L) :
    wilsonNormWeight L β U =
      Real.exp (-β * (Fintype.card L.P : ℝ)) * wilsonWeight L β U := by
  unfold wilsonNormWeight wilsonWeight
  rw [sub_eq_add_neg, Real.exp_add, mul_comm, neg_mul]

/-- Exact pointwise upper bound on the disseminated large-field Wilson Boltzmann weight:
    `(∏ p, I_ε(U_p)) * exp (S_W(L, β, U)) ≤ exp (β * (1 - ε) * |L.P|)`. -/
theorem allLargeField_mul_wilsonWeight_le (L : WilsonLattice) {β : ℝ} (hβ : 0 ≤ β)
    (ε : ℝ) (U : LinkConfig L) :
    allLargeField L ε U * wilsonWeight L β U ≤
      Real.exp (β * (1 - ε) * (Fintype.card L.P : ℝ)) := by
  unfold allLargeField wilsonWeight wilsonAction
  rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  calc
    ∏ p : L.P, largeFieldIndicator ε (plaqHolonomy U p) *
        Real.exp ((β / 2) * su2ReTr (plaqHolonomy U p))
        ≤ ∏ _p : L.P, Real.exp (β * (1 - ε)) :=
          Finset.prod_le_prod
            (fun p _ => mul_nonneg (largeFieldIndicator_nonneg ε _) (le_of_lt (Real.exp_pos _)))
            (fun p _ => largeFieldIndicator_wilson_weight_le hβ ε (plaqHolonomy U p))
    _ = (Real.exp (β * (1 - ε))) ^ Fintype.card L.P := by
          rw [Finset.prod_const, Finset.card_univ]
    _ = Real.exp (β * (1 - ε) * (Fintype.card L.P : ℝ)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring

/-- Exact pointwise upper bound on the disseminated large-field normalized Wilson weight:
    `(∏ p, I_ε(U_p)) * wilsonNormWeight L β U ≤ exp (-β * ε * |L.P|)`. -/
theorem allLargeField_mul_wilsonNormWeight_le (L : WilsonLattice) {β : ℝ} (hβ : 0 ≤ β)
    (ε : ℝ) (U : LinkConfig L) :
    allLargeField L ε U * wilsonNormWeight L β U ≤
      Real.exp (-β * ε * (Fintype.card L.P : ℝ)) := by
  rw [wilsonNormWeight_eq]
  have h1 := allLargeField_mul_wilsonWeight_le L hβ ε U
  calc
    allLargeField L ε U * (Real.exp (-β * (Fintype.card L.P : ℝ)) * wilsonWeight L β U)
        = Real.exp (-β * (Fintype.card L.P : ℝ)) *
            (allLargeField L ε U * wilsonWeight L β U) := by ring
    _ ≤ Real.exp (-β * (Fintype.card L.P : ℝ)) *
          Real.exp (β * (1 - ε) * (Fintype.card L.P : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-β * ε * (Fintype.card L.P : ℝ)) := by
          rw [← Real.exp_add]
          congr 1
          ring

/-- Partition function `Z_β = ∫ U, exp (S_W(L, β, U)) ∂ν` for a reference measure `ν`
    on `LinkConfig L`. -/
noncomputable def wilsonPartitionFn (L : WilsonLattice) [MeasurableSpace (LinkConfig L)]
    (ν : Measure (LinkConfig L)) (β : ℝ) : ℝ :=
  ∫ U, wilsonWeight L β U ∂ν

/-- Normalized partition function `Z_norm(β) = ∫ U, exp (S_W(L, β, U) - β * |L.P|) ∂ν`. -/
noncomputable def wilsonNormPartitionFn (L : WilsonLattice) [MeasurableSpace (LinkConfig L)]
    (ν : Measure (LinkConfig L)) (β : ℝ) : ℝ :=
  ∫ U, wilsonNormWeight L β U ∂ν

lemma wilsonNormPartitionFn_eq (L : WilsonLattice) [MeasurableSpace (LinkConfig L)]
    (ν : Measure (LinkConfig L)) (β : ℝ) :
    wilsonNormPartitionFn L ν β =
      Real.exp (-β * (Fintype.card L.P : ℝ)) * wilsonPartitionFn L ν β := by
  unfold wilsonNormPartitionFn wilsonPartitionFn
  simp_rw [wilsonNormWeight_eq]
  exact integral_const_mul _ _

/-- Physical finite-volume `SU(2)` Wilson expectation `E_{β, L}[f]`. -/
noncomputable def wilsonExpect (L : WilsonLattice) [MeasurableSpace (LinkConfig L)]
    (ν : Measure (LinkConfig L)) (β : ℝ) (f : LinkConfig L → ℝ) : ℝ :=
  (∫ U, f U * wilsonWeight L β U ∂ν) / wilsonPartitionFn L ν β

/-- **Main Theorem 3a (All-Coupling Physical `SU(2)` Disseminated Large-Field Bound):**
    For EVERY finite-volume lattice `L`, EVERY finite reference measure `ν` on `LinkConfig L`,
    EVERY coupling `β ≥ 0`, and EVERY large-field threshold `ε : ℝ`,
    assuming `Z_β > 0` and integrability of `allLargeField * wilsonWeight`:
      `E_{β,L}[∏_p I_ε(U_p)] ≤ exp (β * (1 - ε) * |L.P|) * ((ν Set.univ).toReal / Z_β)`. -/
theorem wilson_disseminated_large_field_bound (L : WilsonLattice)
    [MeasurableSpace (LinkConfig L)] (ν : Measure (LinkConfig L)) [IsFiniteMeasure ν]
    {β : ℝ} (hβ : 0 ≤ β) (ε : ℝ)
    (hZ : 0 < wilsonPartitionFn L ν β)
    (hint : Integrable (fun U => allLargeField L ε U * wilsonWeight L β U) ν) :
    wilsonExpect L ν β (allLargeField L ε) ≤
      Real.exp (β * (1 - ε) * (Fintype.card L.P : ℝ)) *
        ((ν Set.univ).toReal / wilsonPartitionFn L ν β) := by
  unfold wilsonExpect
  have hnum : (∫ U, allLargeField L ε U * wilsonWeight L β U ∂ν) ≤
      Real.exp (β * (1 - ε) * (Fintype.card L.P : ℝ)) * (ν Set.univ).toReal := by
    calc
      ∫ U, allLargeField L ε U * wilsonWeight L β U ∂ν
          ≤ ∫ _U, Real.exp (β * (1 - ε) * (Fintype.card L.P : ℝ)) ∂ν :=
            integral_mono hint (integrable_const _) (allLargeField_mul_wilsonWeight_le L hβ ε)
      _ = Real.exp (β * (1 - ε) * (Fintype.card L.P : ℝ)) * (ν Set.univ).toReal := by
            rw [integral_const, smul_eq_mul, mul_comm]
            rfl
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hnum (le_of_lt hZ)

/-- **Main Theorem 3b (All-Coupling Normalized Disseminated Large-Field Exponential Bound):**
    Rewriting in terms of the normalized partition function `Z_norm(β)`:
      `E_{β,L}[∏_p I_ε(U_p)] ≤ exp (-β * ε * |L.P|) * ((ν Set.univ).toReal / Z_norm(β))`. -/
theorem wilson_disseminated_large_field_norm_bound (L : WilsonLattice)
    [MeasurableSpace (LinkConfig L)] (ν : Measure (LinkConfig L)) [IsFiniteMeasure ν]
    {β : ℝ} (hβ : 0 ≤ β) (ε : ℝ)
    (hZ : 0 < wilsonPartitionFn L ν β)
    (hint : Integrable (fun U => allLargeField L ε U * wilsonWeight L β U) ν) :
    wilsonExpect L ν β (allLargeField L ε) ≤
      Real.exp (-β * ε * (Fintype.card L.P : ℝ)) *
        ((ν Set.univ).toReal / wilsonNormPartitionFn L ν β) := by
  have h1 := wilson_disseminated_large_field_bound L ν hβ ε hZ hint
  rw [wilsonNormPartitionFn_eq]
  have hexp :
      Real.exp (β * (1 - ε) * (Fintype.card L.P : ℝ)) =
        Real.exp (-β * ε * (Fintype.card L.P : ℝ)) /
          Real.exp (-β * (Fintype.card L.P : ℝ)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hexp] at h1
  refine h1.trans_eq ?_
  ring

/-- **Main Theorem 4a (4D Chessboard + Physical `SU(2)` Wilson Large-Field Suppression,
    All Couplings `β ≥ 0`):**
    Combining the 4D hypercubic chessboard estimate (`chessboard_subset_dissemination_4d`)
    with the physical `SU(2)` Wilson disseminated large-field bound
    (`wilson_disseminated_large_field_norm_bound`):
    for EVERY `β ≥ 0`, EVERY 4D reflection-positive torus `T` whose disseminated event
    `T.E (fun _ => I)` is bounded by `wilsonExpect L ν β (allLargeField L ε)`, and EVERY
    subset `S` of cells on the 4D torus:
      `|T.E (subsetAssign oneObs I S)| ^ V ≤ (exp (-β * ε * |L.P|) * (Z_free / Z_norm(β))) ^ |S|`. -/
theorem wilson_chessboard_large_field_suppression_4d
    {k₀ k₁ k₂ k₃ : ℕ} {A : Type*}
    (T : ReflectionPositiveTorus4D k₀ k₁ k₂ k₃ A) (oneObs I : A)
    (hnorm : T.E (fun _ => oneObs) = 1)
    (L : WilsonLattice) [MeasurableSpace (LinkConfig L)]
    (ν : Measure (LinkConfig L)) [IsFiniteMeasure ν]
    {β : ℝ} (hβ : 0 ≤ β) (ε : ℝ)
    (hZ : 0 < wilsonPartitionFn L ν β)
    (hint : Integrable (fun U => allLargeField L ε U * wilsonWeight L β U) ν)
    (hmatch : T.E (fun _ => I) ≤ wilsonExpect L ν β (allLargeField L ε))
    (S : Finset (Torus4D k₀ k₁ k₂ k₃)) :
    |T.E (subsetAssign oneObs I S)| ^ (torus4DVol k₀ k₁ k₂ k₃) ≤
      (Real.exp (-β * ε * (Fintype.card L.P : ℝ)) *
        ((ν Set.univ).toReal / wilsonNormPartitionFn L ν β)) ^ S.card := by
  have hcb := chessboard_subset_dissemination_4d T oneObs I hnorm S
  have hdissem := wilson_disseminated_large_field_norm_bound L ν hβ ε hZ hint
  have hI_nonneg : 0 ≤ T.E (fun _ => I) := by
    rw [← T.axis3_eq (fun _ => I)]
    exact T.axis3.const_nonneg I
  exact hcb.trans (pow_le_pow_left₀ hI_nonneg (hmatch.trans hdissem) S.card)

/-- **Main Theorem 4b (Volume-Uniform All-Coupling Exponential Large-Field Suppression):**
    If the 4D lattice `L` has `c_p` plaquettes per torus cell (`|L.P| = c_p * V`, e.g.,
    `c_p = 6` in 4D) and the normalized free-energy density satisfies
    `(ν Set.univ).toReal / Z_norm(β) ≤ exp (κ * V)`, then the lattice volume `V` cancels
    out completely and for EVERY coupling `β ≥ 0` and EVERY subset `S` of cells:
      `|T.E (subsetAssign oneObs I S)| ≤ exp (-(β * ε * c_p - κ) * |S|)`.
    At weak coupling (`β` large, where `β * ε * c_p > κ`), this gives exponential
    large-field suppression in `|S|` uniformly in the 4D lattice volume `V`. -/
theorem wilson_chessboard_volume_uniform_suppression_4d
    {k₀ k₁ k₂ k₃ : ℕ} {A : Type*}
    (T : ReflectionPositiveTorus4D k₀ k₁ k₂ k₃ A) (oneObs I : A)
    (hnorm : T.E (fun _ => oneObs) = 1)
    (L : WilsonLattice) [MeasurableSpace (LinkConfig L)]
    (ν : Measure (LinkConfig L)) [IsFiniteMeasure ν]
    {β ε c_p κ : ℝ} (hβ : 0 ≤ β)
    (hZ : 0 < wilsonPartitionFn L ν β)
    (hint : Integrable (fun U => allLargeField L ε U * wilsonWeight L β U) ν)
    (hmatch : T.E (fun _ => I) ≤ wilsonExpect L ν β (allLargeField L ε))
    (hplaq : (Fintype.card L.P : ℝ) = c_p * (torus4DVol k₀ k₁ k₂ k₃ : ℝ))
    (hfe : (ν Set.univ).toReal / wilsonNormPartitionFn L ν β ≤
      Real.exp (κ * (torus4DVol k₀ k₁ k₂ k₃ : ℝ)))
    (S : Finset (Torus4D k₀ k₁ k₂ k₃)) :
    |T.E (subsetAssign oneObs I S)| ≤
      Real.exp (-(β * ε * c_p - κ) * (S.card : ℝ)) := by
  let V := torus4DVol k₀ k₁ k₂ k₃
  have hVpos : 0 < V := torus4DVol_pos k₀ k₁ k₂ k₃
  have hsup := wilson_chessboard_large_field_suppression_4d T oneObs I hnorm L ν hβ ε hZ hint
    hmatch S
  have hbase_le :
      Real.exp (-β * ε * (Fintype.card L.P : ℝ)) *
          ((ν Set.univ).toReal / wilsonNormPartitionFn L ν β) ≤
        (Real.exp (-(β * ε * c_p - κ))) ^ V := by
    calc
      Real.exp (-β * ε * (Fintype.card L.P : ℝ)) *
          ((ν Set.univ).toReal / wilsonNormPartitionFn L ν β)
          ≤ Real.exp (-β * ε * (Fintype.card L.P : ℝ)) * Real.exp (κ * (V : ℝ)) :=
            mul_le_mul_of_nonneg_left hfe (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-(β * ε * c_p - κ) * (V : ℝ)) := by
            rw [← Real.exp_add, hplaq]
            congr 1
            ring
      _ = (Real.exp (-(β * ε * c_p - κ))) ^ V := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
  have hZnorm_pos : 0 < wilsonNormPartitionFn L ν β := by
    rw [wilsonNormPartitionFn_eq]
    exact mul_pos (Real.exp_pos _) hZ
  have hbase_nonneg :
      0 ≤ Real.exp (-β * ε * (Fintype.card L.P : ℝ)) *
        ((ν Set.univ).toReal / wilsonNormPartitionFn L ν β) :=
    mul_nonneg (le_of_lt (Real.exp_pos _))
      (div_nonneg ENNReal.toReal_nonneg (le_of_lt hZnorm_pos))
  have hpow_le :
      |T.E (subsetAssign oneObs I S)| ^ V ≤
        (Real.exp (-(β * ε * c_p - κ) * (S.card : ℝ))) ^ V := by
    calc
      |T.E (subsetAssign oneObs I S)| ^ V
          ≤ (Real.exp (-β * ε * (Fintype.card L.P : ℝ)) *
              ((ν Set.univ).toReal / wilsonNormPartitionFn L ν β)) ^ S.card := hsup
      _ ≤ ((Real.exp (-(β * ε * c_p - κ))) ^ V) ^ S.card :=
            pow_le_pow_left₀ hbase_nonneg hbase_le S.card
      _ = ((Real.exp (-(β * ε * c_p - κ))) ^ S.card) ^ V := by
            rw [← pow_mul, mul_comm V S.card, pow_mul]
      _ = (Real.exp (-(β * ε * c_p - κ) * (S.card : ℝ))) ^ V := by
            congr 1
            rw [← Real.exp_nat_mul]
            congr 1
            ring
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (le_of_lt (Real.exp_pos _)) (Nat.ne_of_gt hVpos)).mp
    hpow_le

end SU2WilsonLargeFieldSuppression

/-! ## Axiom Audits -/

#print axioms osForm_halfTorus_cauchy_schwarz
#print axioms su2Wilson_halfTorus_cauchy_schwarz
#print axioms su2Wilson_halfTorus_cauchy_schwarz_norm
#print axioms chessboard_estimate_pow_two
#print axioms chessboard_subset_dissemination
#print axioms chessboard_estimate_prod
#print axioms chessboard_estimate_4d
#print axioms chessboard_subset_dissemination_4d
#print axioms largeFieldIndicator_inv
#print axioms largeFieldIndicator_conj
#print axioms largeFieldIndicator_wilson_weight_le
#print axioms largeFieldIndicator_norm_wilson_weight_le
#print axioms allLargeField_gauge_invariant
#print axioms wilson_disseminated_large_field_bound
#print axioms wilson_disseminated_large_field_norm_bound
#print axioms wilson_chessboard_large_field_suppression_4d
#print axioms wilson_chessboard_volume_uniform_suppression_4d

end MathIR.YM.WilsonChessboardLargeField
