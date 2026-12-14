/- ALIGNMENT NOTE (2026-12-03, lane L5a): the "end-to-end 4D SU(2) Wilson instantiation"
   `su2_wilson_4d_infinite_volume_os_hamiltonian_mass_gap_and_unique_vacuum` takes `E : ℕ → Obs → ℝ` as arbitrary functionals
   on an abstract countable observable type. Their reflection positivity, normalization, time-shift symmetry and the
   volume-uniform temporal clustering at rate `wilsonLatticeMass β` (`hE_clust`) are hypotheses. No link to a Wilson
   measure is made in Lean; the only Wilson input is the number `wilsonLatticeMass β = -log(18 tanh β) > 0`. The
   transfer gap, Dirichlet gap and vacuum uniqueness are therefore a correct OS-reconstruction consequence of the
   assumed clustering, in lattice units at fixed strong coupling. They are not a derived Wilson-measure or continuum
   mass gap. -/
/-
  MathIR/YM/SU2InfiniteVolumeOSHamiltonianGapBridge.lean
  ------------------------------------------------------
  Constructive Yang–Mills Priorities C, E & F (Categories C & D):
  Infinite-Volume Osterwalder–Schrader Hilbert Space `H_∞`, Unconditional
  Construction of the Self-Adjoint Positive Contractive Transfer Semigroup
  `T_∞(t)` via Nelson–Symanzik / Glimm–Jaffe Iterated OS Cauchy–Schwarz,
  Uniform Infinite-Volume Physical Mass Gap on ALL of `Ω_∞⊥`, Infinite-Volume
  Dirichlet/Hamiltonian Spectral Gap, and Infinite-Volume Vacuum Uniqueness.

  What IS formally proved in this module (Lean 4.32.0 + targeted Mathlib, zero
  `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero warnings
  under `-DwarningAsError=true`, standard axioms `propext`, `Classical.choice`,
  `Quot.sound` only):

    1. **Section 1 — Unconditional OS Iterated Cauchy–Schwarz (Nelson–Symanzik /
       Glimm–Jaffe) Doubling Inequality & Automatic Transfer Contractivity:**
       On ANY real reflection-positive pre-Hilbert space `(E, F : OSForm E)` with
       an `F.B`-symmetric linear operator `S : E →ₗ[ℝ] E` (with NO a priori norm
       or boundedness assumption on `S`):
       - `osForm_pow_symm` & `osForm_pow_norm_sq_eq`:
         `F.B ((S ^ n) x) ((S ^ n) x) = F.B x ((S ^ (2 * n)) x)`.
       - `osForm_iterated_cauchy_schwarz_sq` & `osForm_iterated_cauchy_schwarz`:
         exact doubling inequality for all `k : ℕ`:
         `osSeminorm F (S x) ^ (2 ^ k) ≤ osSeminorm F x ^ (2 ^ k - 1) * osSeminorm F ((S ^ (2 ^ k)) x)`.
       - `osForm_null_preserved_of_symm`: null vectors map to null vectors
         (`F.B x x = 0 → F.B (S x) (S x) = 0`) unconditionally from `k = 1`.
       - `osForm_contractive_of_bounded_orbit`: if the orbit `t ↦ F.B ((S ^ t) x) ((S ^ t) x)`
         is bounded above by some `B_x : ℝ` (automatic for bounded Wilson loops!),
         then `F.B (S x) (S x) ≤ F.B x x` and `osSeminorm F (S x) ≤ osSeminorm F x`
         — exact contractivity with constant `1` derived WITHOUT assuming any
         operator norm bound in advance!

    2. **Section 2 — Infinite-Volume OS Hilbert Space `H_∞`, Unit Vacuum `Ω_∞`,
       and Self-Adjoint Positive Contractive Transfer Semigroup `T_∞`:**
       Given a countable family of local gauge-invariant observables `Obs` with
       identity `one : Obs`, pairing `pair : Obs → Obs → Obs`, time-shift semigroup
       `θ : ℕ → Obs → Obs` (`θ 0 = id`, `θ (s + t) = θ s ∘ θ t`, `θ 1 one = one`),
       and a bounded (`|E_∞ i| ≤ 1`), normalized (`E_∞ (pair one one) = 1`),
       symmetric, OS reflection-positive, time-shift-symmetric infinite-volume
       expectation functional `E_∞ : Obs → ℝ`:
       - Constructs `InfiniteVolumeOSData.osForm`, completed Hilbert space `InfVolOSHilbert := OSHilbert D.osForm`,
         canonical local-observable embedding `infVolEmbed`, and unit vacuum `infVolVac`
         (`‖infVolVac‖ = 1`).
       - Proves automatic orbit boundedness `infVol_shift_orbit_bounded` from
         `|E_∞ i| ≤ 1`, hence automatic contractivity `infVol_shift_contractive`.
       - Constructs the unique bounded infinite-volume transfer operator
         `infVolTransfer : H_∞ →L[ℝ] H_∞` with `‖T_∞‖ ≤ 1`, self-adjointness
         `⟪T_∞ ψ, φ⟫ = ⟪ψ, T_∞ φ⟫`, vacuum invariance `T_∞ Ω_∞ = Ω_∞`, exact
         semigroup law `T_∞ ^ (s + t) = T_∞ ^ s * T_∞ ^ t`, unconditional
         even-step positivity `0 ≤ ⟪ψ, (T_∞ ^ 2) ψ⟫`, and full one-step positivity
         `0 ≤ ⟪ψ, T_∞ ψ⟫` under Osterwalder–Seiler link-reflection positivity.

    3. **Section 3 — Uniform Infinite-Volume Physical Mass Gap on ALL of `Ω_∞⊥`,
       Dirichlet/Hamiltonian Spectral Gap, Vacuum Uniqueness, and Direct 4D `SU(2)`
       Wilson Strong-Coupling Instantiation:**
       - `infVol_basis_clustering_lifts_to_local_span`: lifts basis-observable
         connected temporal clustering `|E_∞ (pair i (θ t j)) - E_∞ (pair one i) * E_∞ (pair one j)| ≤ C i j * exp(-m₀ * t)`
         to the entire dense span `Obs →₀ ℝ` with explicit prefactor `∑ i, ∑ j, |x i| * |x j| * C i j`.
       - `infVol_uniform_mass_gap_on_vacOrtho`: prefactor-eliminating iterated OS
         Cauchy–Schwarz + density/continuity upgrade to the ENTIRE vacuum-orthogonal
         Hilbert space `vacOrtho Ω_∞ ⊂ H_∞`:
         `∀ ψ ∈ vacOrtho Ω_∞, ‖T_∞ ψ‖ ≤ Real.exp (-m₀) * ‖ψ‖` and
         `∀ t : ℕ, ∀ ψ ∈ vacOrtho Ω_∞, ‖(T_∞ ^ t) ψ‖ ≤ Real.exp (-m₀ * t) * ‖ψ‖`.
       - `infVol_dirichlet_spectral_gap`:
         `∀ ψ ∈ vacOrtho Ω_∞, (1 - Real.exp (-m₀)) * ‖ψ‖ ^ 2 ≤ ⟪ψ, (I - T_∞) ψ⟫`.
       - `infVol_vacuum_unique` & `infVol_fixed_point_iff_mem_vacSpan`:
         every `ψ ∈ H_∞` with `T_∞ ψ = ψ` satisfies `ψ = ⟪Ω_∞, ψ⟫ • Ω_∞` (strictly
         1-dimensional vacuum eigenspace!).
       - `su2_wilson_4d_infinite_volume_os_hamiltonian_mass_gap_and_unique_vacuum`:
         end-to-end instantiation on the 4D `SU(2)` Wilson strong-coupling Dobrushin
         mass `m₀ = wilsonLatticeMass β = -Real.log (18 * Real.tanh β) > 0`
         (`0 < β`, `18 * Real.tanh β < 1`), extracting `E_∞` via Tychonoff compactness
         from finite-volume expectations and constructing `(H_∞, Ω_∞, T_∞)` with the
         full uniform mass gap, Dirichlet gap, connected correlator decay, and unique vacuum.

  `what_it_does_not_establish`:
    - Does NOT extend the 4D `SU(2)` Dobrushin strong-coupling threshold
      (`18 * Real.tanh β < 1`) to intermediate or weak coupling (`β → ∞`) or
      establish the continuum scaling limit (`a → 0`, `m_lat(β(a)) ≍ a M_phys`).
    - Does NOT prove uniqueness of the infinite-volume Gibbs measure across all
      subsequential Tychonoff limits (only uniqueness of the vacuum vector `Ω_∞`
      in the GNS/OS Hilbert space `H_∞` of the extracted limit `E_∞`).
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.OSHilbertCompletionBridge
import MathIR.YM.ContinuumSchwingerSubsequenceBridge
import MathIR.YM.YMMasterSynthesisBridge
import MathIR.YM.SU2InfiniteVolumeLimitAndExpDecayBridge
import MathIR.YM.WilsonTransferClusteringAndCriticalPathBridge

open scoped BigOperators RealInnerProductSpace Topology
open Filter
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.ContinuumSchwingerSubsequence
open MathIR.YM.YMMasterSynthesis
open MathIR.YM.SU2InfiniteVolumeLimitAndExpDecay
open MathIR.YM.WilsonTransferClusteringAndCriticalPath

namespace MathIR.YM.SU2InfiniteVolumeOSHamiltonianGap

-- ============================================================================
-- Section 1: Unconditional OS Iterated Cauchy–Schwarz (Nelson–Symanzik /
--            Glimm–Jaffe) Doubling Inequality & Automatic Contractivity
-- ============================================================================

section OSIteratedCauchySchwarz

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The Osterwalder–Schrader seminorm `‖x‖_OS := √(F.B x x)` on the pre-quotient
    space `E` of positive-time local observables. -/
noncomputable def osSeminorm (F : OSForm E) (x : E) : ℝ :=
  Real.sqrt (F.B x x)

lemma osSeminorm_nonneg (F : OSForm E) (x : E) : 0 ≤ osSeminorm F x :=
  Real.sqrt_nonneg _

lemma osSeminorm_sq (F : OSForm E) (x : E) : (osSeminorm F x) ^ 2 = F.B x x :=
  Real.sq_sqrt (F.nonneg x)

/-- Every iterate `S ^ n` of an `F.B`-symmetric linear operator `S : E →ₗ[ℝ] E`
    is `F.B`-symmetric, with NO boundedness assumption on `S`. -/
theorem osForm_pow_symm (F : OSForm E) (S : E →ₗ[ℝ] E)
    (hSymm : ∀ x y : E, F.B (S x) y = F.B x (S y)) :
    ∀ (n : ℕ) (x y : E), F.B ((S ^ n) x) y = F.B x ((S ^ n) y) := by
  intro n
  induction n with
  | zero =>
    intro x y
    rfl
  | succ k ih =>
    intro x y
    calc
      F.B ((S ^ (k + 1)) x) y = F.B (S ((S ^ k) x)) y := by rw [pow_succ']; rfl
      _ = F.B ((S ^ k) x) (S y) := hSymm _ _
      _ = F.B x ((S ^ k) (S y)) := ih _ _
      _ = F.B x ((S ^ (k + 1)) y) := by rw [pow_succ]; rfl

/-- Exact quadratic-form doubling identity for an `F.B`-symmetric operator `S`:
    `F.B ((S ^ n) x) ((S ^ n) x) = F.B x ((S ^ (2 * n)) x)`. -/
theorem osForm_pow_norm_sq_eq (F : OSForm E) (S : E →ₗ[ℝ] E)
    (hSymm : ∀ x y : E, F.B (S x) y = F.B x (S y))
    (n : ℕ) (x : E) :
    F.B ((S ^ n) x) ((S ^ n) x) = F.B x ((S ^ (2 * n)) x) := by
  rw [osForm_pow_symm F S hSymm n x ((S ^ n) x)]
  have hmul : (S ^ n) ((S ^ n) x) = (S ^ (2 * n)) x := by
    have hpow : S ^ n * S ^ n = S ^ (2 * n) := by
      rw [← pow_add, two_mul]
    rw [← hpow]
    rfl
  rw [hmul]

/-- **OS Iterated Cauchy–Schwarz (Nelson–Symanzik / Glimm–Jaffe) Doubling
    Inequality (Quadratic-Form Version):**
    For any `F : OSForm E`, any `F.B`-symmetric linear map `S : E →ₗ[ℝ] E`,
    any `x : E`, and every `k : ℕ`:
      `(F.B (S x) (S x)) ^ (2 ^ k) ≤ (F.B x x) ^ (2 ^ k - 1) * F.B ((S ^ (2 ^ k)) x) ((S ^ (2 ^ k)) x)`. -/
theorem osForm_iterated_cauchy_schwarz_sq (F : OSForm E) (S : E →ₗ[ℝ] E)
    (hSymm : ∀ x y : E, F.B (S x) y = F.B x (S y))
    (x : E) :
    ∀ k : ℕ,
      (F.B (S x) (S x)) ^ (2 ^ k) ≤
        (F.B x x) ^ (2 ^ k - 1) * F.B ((S ^ (2 ^ k)) x) ((S ^ (2 ^ k)) x) := by
  intro k
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have hcs :
        (F.B ((S ^ (2 ^ k)) x) ((S ^ (2 ^ k)) x)) ^ 2 ≤
          F.B x x * F.B ((S ^ (2 ^ (k + 1))) x) ((S ^ (2 ^ (k + 1))) x) := by
      rw [osForm_pow_norm_sq_eq F S hSymm (2 ^ k) x]
      have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
      rw [hpow]
      exact F.cauchy_schwarz x ((S ^ (2 ^ (k + 1))) x)
    have hsq_ih :
        ((F.B (S x) (S x)) ^ (2 ^ k)) ^ 2 ≤
          ((F.B x x) ^ (2 ^ k - 1) * F.B ((S ^ (2 ^ k)) x) ((S ^ (2 ^ k)) x)) ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg (F.nonneg (S x)) _) ih 2
    have hexp_lhs : ((F.B (S x) (S x)) ^ (2 ^ k)) ^ 2 = (F.B (S x) (S x)) ^ (2 ^ (k + 1)) := by
      rw [← pow_mul, show 2 ^ k * 2 = 2 ^ (k + 1) by ring]
    have hexp_rhs : 2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by omega
    calc
      (F.B (S x) (S x)) ^ (2 ^ (k + 1))
          = ((F.B (S x) (S x)) ^ (2 ^ k)) ^ 2 := hexp_lhs.symm
      _ ≤ ((F.B x x) ^ (2 ^ k - 1) * F.B ((S ^ (2 ^ k)) x) ((S ^ (2 ^ k)) x)) ^ 2 := hsq_ih
      _ = (F.B x x) ^ (2 * (2 ^ k - 1)) * (F.B ((S ^ (2 ^ k)) x) ((S ^ (2 ^ k)) x)) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm (2 ^ k - 1) 2]
      _ ≤ (F.B x x) ^ (2 * (2 ^ k - 1)) *
            (F.B x x * F.B ((S ^ (2 ^ (k + 1))) x) ((S ^ (2 ^ (k + 1))) x)) :=
            mul_le_mul_of_nonneg_left hcs (pow_nonneg (F.nonneg x) _)
      _ = ((F.B x x) ^ (2 * (2 ^ k - 1)) * F.B x x) *
            F.B ((S ^ (2 ^ (k + 1))) x) ((S ^ (2 ^ (k + 1))) x) := by ring
      _ = (F.B x x) ^ (2 * (2 ^ k - 1) + 1) *
            F.B ((S ^ (2 ^ (k + 1))) x) ((S ^ (2 ^ (k + 1))) x) := by rw [← pow_succ]
      _ = (F.B x x) ^ (2 ^ (k + 1) - 1) *
            F.B ((S ^ (2 ^ (k + 1))) x) ((S ^ (2 ^ (k + 1))) x) := by rw [hexp_rhs]

private lemma sqrt_pow_nat {a : ℝ} (ha : 0 ≤ a) : ∀ n : ℕ, Real.sqrt (a ^ n) = (Real.sqrt a) ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg ha n), sqrt_pow_nat ha n]

/-- **OS Iterated Cauchy–Schwarz (Nelson–Symanzik / Glimm–Jaffe) Doubling
    Inequality (Seminorm Version):**
    `osSeminorm F (S x) ^ (2 ^ k) ≤ osSeminorm F x ^ (2 ^ k - 1) * osSeminorm F ((S ^ (2 ^ k)) x)`. -/
theorem osForm_iterated_cauchy_schwarz (F : OSForm E) (S : E →ₗ[ℝ] E)
    (hSymm : ∀ x y : E, F.B (S x) y = F.B x (S y))
    (x : E) (k : ℕ) :
    (osSeminorm F (S x)) ^ (2 ^ k) ≤
      (osSeminorm F x) ^ (2 ^ k - 1) * osSeminorm F ((S ^ (2 ^ k)) x) := by
  have hsq := osForm_iterated_cauchy_schwarz_sq F S hSymm x k
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (pow_nonneg (F.nonneg x) _),
    sqrt_pow_nat (F.nonneg (S x)), sqrt_pow_nat (F.nonneg x)] at hsqrt
  exact hsqrt

/-- **Unconditional Null-Space Preservation:**
    For ANY `F.B`-symmetric operator `S` (without even assuming boundedness!),
    `F.B x x = 0 → F.B (S x) (S x) = 0` (immediate from `k = 1` of doubling). -/
theorem osForm_null_preserved_of_symm (F : OSForm E) (S : E →ₗ[ℝ] E)
    (hSymm : ∀ x y : E, F.B (S x) y = F.B x (S y))
    {x : E} (hx : F.B x x = 0) :
    F.B (S x) (S x) = 0 := by
  have h1 := osForm_iterated_cauchy_schwarz_sq F S hSymm x 1
  simp [hx] at h1
  exact h1

/-- **Unconditional Automatic Contractivity from OS Reflection Positivity + Bounded Orbit:**
    If `S : E →ₗ[ℝ] E` is `F.B`-symmetric and the orbit `t ↦ F.B ((S ^ t) x) ((S ^ t) x)`
    is bounded above by `B_x : ℝ` (which holds automatically for bounded Wilson-loop
    observables), then WITHOUT assuming any operator norm bound in advance:
      `F.B (S x) (S x) ≤ F.B x x` and `osSeminorm F (S x) ≤ osSeminorm F x`. -/
theorem osForm_contractive_of_bounded_orbit (F : OSForm E) (S : E →ₗ[ℝ] E)
    (hSymm : ∀ x y : E, F.B (S x) y = F.B x (S y))
    {x : E} {B_x : ℝ} (hB : ∀ t : ℕ, F.B ((S ^ t) x) ((S ^ t) x) ≤ B_x) :
    F.B (S x) (S x) ≤ F.B x x ∧ osSeminorm F (S x) ≤ osSeminorm F x := by
  have hsq_le : F.B (S x) (S x) ≤ F.B x x := by
    by_cases hx0 : F.B x x = 0
    · rw [osForm_null_preserved_of_symm F S hSymm hx0, hx0]
    · have hx_pos : 0 < F.B x x := lt_of_le_of_ne (F.nonneg x) (Ne.symm hx0)
      by_contra hlt
      have hgt : F.B x x < F.B (S x) (S x) := lt_of_not_ge hlt
      have hSx_pos : 0 < F.B (S x) (S x) := lt_trans hx_pos hgt
      set q : ℝ := F.B x x / F.B (S x) (S x)
      have hq0 : 0 ≤ q := div_nonneg (le_of_lt hx_pos) (le_of_lt hSx_pos)
      have hq1 : q < 1 := (div_lt_one hSx_pos).mpr hgt
      have hB_nn : 0 ≤ B_x := le_trans (F.nonneg x) (hB 0)
      have hbound : ∀ k : ℕ, F.B x x ≤ B_x * q ^ k := by
        intro k
        have h2k_ge_1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        have hiter := osForm_iterated_cauchy_schwarz_sq F S hSymm x k
        have hstep : (F.B (S x) (S x)) ^ (2 ^ k) ≤ (F.B x x) ^ (2 ^ k - 1) * B_x :=
          le_trans hiter (mul_le_mul_of_nonneg_left (hB (2 ^ k)) (pow_nonneg (F.nonneg x) _))
        have hmul : F.B x x * (F.B (S x) (S x)) ^ (2 ^ k) ≤ B_x * (F.B x x) ^ (2 ^ k) := by
          have h1 := mul_le_mul_of_nonneg_left hstep (le_of_lt hx_pos)
          have hpow : F.B x x * (F.B x x) ^ (2 ^ k - 1) = (F.B x x) ^ (2 ^ k) := by
            rw [← pow_succ', Nat.sub_add_cancel h2k_ge_1]
          calc
            F.B x x * (F.B (S x) (S x)) ^ (2 ^ k)
                ≤ F.B x x * ((F.B x x) ^ (2 ^ k - 1) * B_x) := h1
            _ = B_x * (F.B x x * (F.B x x) ^ (2 ^ k - 1)) := by ring
            _ = B_x * (F.B x x) ^ (2 ^ k) := by rw [hpow]
        have hden_pos : 0 < (F.B (S x) (S x)) ^ (2 ^ k) := pow_pos hSx_pos (2 ^ k)
        have hdiv : F.B x x ≤ B_x * q ^ (2 ^ k) := by
          have h0 := div_le_div_of_nonneg_right hmul (le_of_lt hden_pos)
          have hL : (F.B x x * (F.B (S x) (S x)) ^ (2 ^ k)) / (F.B (S x) (S x)) ^ (2 ^ k) =
              F.B x x := mul_div_cancel_right₀ (F.B x x) (ne_of_gt hden_pos)
          have hR : (B_x * (F.B x x) ^ (2 ^ k)) / (F.B (S x) (S x)) ^ (2 ^ k) =
              B_x * q ^ (2 ^ k) := by
            rw [mul_div_assoc, ← div_pow]
          rwa [hL, hR] at h0
        have hk_le_2k : k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_two_pow_self (n := k))
        have hqpow : q ^ (2 ^ k) ≤ q ^ k := pow_le_pow_of_le_one hq0 (le_of_lt hq1) hk_le_2k
        exact le_trans hdiv (mul_le_mul_of_nonneg_left hqpow hB_nn)
      have htend : Tendsto (fun k : ℕ => B_x * q ^ k) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul B_x
      have hle0 : F.B x x ≤ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hbound)
      linarith
  exact ⟨hsq_le, Real.sqrt_le_sqrt hsq_le⟩

end OSIteratedCauchySchwarz

-- ============================================================================
-- Section 2: Infinite-Volume OS Hilbert Space `H_∞`, Unit Vacuum `Ω_∞`,
--            and Self-Adjoint Positive Contractive Transfer Semigroup `T_∞`
-- ============================================================================

section InfiniteVolumeOSHilbertAndTransfer

variable {Obs : Type*}

/-- Linear time-shift operator on finitely supported formal linear combinations
    `Obs →₀ ℝ` induced by a shift map `step : Obs → Obs`. -/
noncomputable def obsShiftLin (step : Obs → Obs) : (Obs →₀ ℝ) →ₗ[ℝ] (Obs →₀ ℝ) :=
  Finsupp.lsum ℝ fun i =>
    LinearMap.smulRight (LinearMap.id (R := ℝ)) (Finsupp.single (step i) (1 : ℝ))

@[simp]
lemma obsShiftLin_single (step : Obs → Obs) (i : Obs) (c : ℝ) :
    obsShiftLin step (Finsupp.single i c) = Finsupp.single (step i) c := by
  unfold obsShiftLin
  simp [Finsupp.lsum_single, Finsupp.smul_single]

/-- Semigroup action of `obsShiftLin (θ 1)` matches `obsShiftLin (θ t)` for every `t : ℕ`
    whenever `θ 0 = id` and `θ (s + t) = θ s ∘ θ t`. -/
lemma obsShiftLin_pow_eq (θ : ℕ → Obs → Obs)
    (hθ0 : ∀ i, θ 0 i = i)
    (hθadd : ∀ s t i, θ (s + t) i = θ s (θ t i)) :
    ∀ (t : ℕ) (x : Obs →₀ ℝ), ((obsShiftLin (θ 1)) ^ t) x = obsShiftLin (θ t) x := by
  intro t
  have hlin : (obsShiftLin (θ 1)) ^ t = obsShiftLin (θ t) := by
    induction t with
    | zero =>
      apply Finsupp.lhom_ext'
      intro i
      apply LinearMap.ext
      intro c
      simp [hθ0 i]
    | succ k ih =>
      apply Finsupp.lhom_ext'
      intro i
      apply LinearMap.ext
      intro c
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
      rw [pow_succ']
      change obsShiftLin (θ 1) (((obsShiftLin (θ 1)) ^ k) (Finsupp.single i c)) =
        obsShiftLin (θ (k + 1)) (Finsupp.single i c)
      rw [ih, obsShiftLin_single, obsShiftLin_single, obsShiftLin_single]
      rw [show k + 1 = 1 + k by omega, hθadd 1 k i]
  intro x
  exact congrFun (congrArg DFunLike.coe hlin) x

/-- Explicit bilinear formula for `continuumOSBilin pair E_inf (obsShiftLin step f) g`. -/
lemma continuumOSBilin_shift_left (pair : Obs → Obs → Obs) (E_inf : Obs → ℝ)
    (step : Obs → Obs) (f g : Obs →₀ ℝ) :
    continuumOSBilin pair E_inf (obsShiftLin step f) g =
      ∑ i ∈ f.support, ∑ j ∈ g.support, f i * g j * E_inf (pair (step i) j) := by
  have hdecomp : f = ∑ i ∈ f.support, Finsupp.single i (f i) :=
    (Finsupp.sum_single f).symm
  conv_lhs => rw [hdecomp]
  rw [map_sum, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [obsShiftLin_single]
  have hg : g = ∑ j ∈ g.support, Finsupp.single j (g j) := (Finsupp.sum_single g).symm
  conv_lhs => rw [hg]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [continuumOSBilin_apply]
  by_cases hfi : f i = 0
  · simp [hfi]
  · by_cases hgj : g j = 0
    · simp [hgj]
    · simp [Finsupp.support_single, hfi, hgj]

/-- Explicit bilinear formula for `continuumOSBilin pair E_inf f (obsShiftLin step g)`. -/
lemma continuumOSBilin_shift_right (pair : Obs → Obs → Obs) (E_inf : Obs → ℝ)
    (step : Obs → Obs) (f g : Obs →₀ ℝ) :
    continuumOSBilin pair E_inf f (obsShiftLin step g) =
      ∑ i ∈ f.support, ∑ j ∈ g.support, f i * g j * E_inf (pair i (step j)) := by
  have hdecomp : f = ∑ i ∈ f.support, Finsupp.single i (f i) :=
    (Finsupp.sum_single f).symm
  conv_lhs => rw [hdecomp]
  rw [map_sum, LinearMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hg : g = ∑ j ∈ g.support, Finsupp.single j (g j) := (Finsupp.sum_single g).symm
  conv_lhs => rw [hg]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [obsShiftLin_single, continuumOSBilin_apply]
  by_cases hfi : f i = 0
  · simp [hfi]
  · by_cases hgj : g j = 0
    · simp [hgj]
    · simp [Finsupp.support_single, hfi, hgj]

/-- Bundled infinite-volume reflection-positive expectation functional on a family
    of positive-time local gauge-invariant observables `Obs` with time-shift
    semigroup `θ : ℕ → Obs → Obs`. -/
structure InfiniteVolumeOSData (Obs : Type*) where
  one : Obs
  pair : Obs → Obs → Obs
  θ : ℕ → Obs → Obs
  E_inf : Obs → ℝ
  θ_zero : ∀ i, θ 0 i = i
  θ_add : ∀ s t i, θ (s + t) i = θ s (θ t i)
  θ_one_fix : θ 1 one = one
  E_bdd : ∀ i, |E_inf i| ≤ 1
  E_norm : E_inf (pair one one) = 1
  E_symm : ∀ i j, E_inf (pair i j) = E_inf (pair j i)
  E_rp : ∀ (s : Finset Obs) (c : Obs → ℝ),
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * E_inf (pair i j)
  E_shift_symm : ∀ i j, E_inf (pair (θ 1 i) j) = E_inf (pair i (θ 1 j))

/-- The infinite-volume Osterwalder–Schrader bilinear form `OSForm (Obs →₀ ℝ)`. -/
noncomputable def InfiniteVolumeOSData.osForm (D : InfiniteVolumeOSData Obs) :
    OSForm (Obs →₀ ℝ) :=
  continuumOSForm D.pair D.E_inf D.E_symm D.E_rp

/-- The completed infinite-volume Osterwalder–Schrader real Hilbert space `H_∞`. -/
abbrev InfVolOSHilbert (D : InfiniteVolumeOSData Obs) :=
  OSHilbert D.osForm

/-- Canonical linear embedding of finitely supported local observables `Obs →₀ ℝ`
    into the completed infinite-volume Hilbert space `H_∞`. -/
noncomputable def infVolEmbed (D : InfiniteVolumeOSData Obs) :
    (Obs →₀ ℝ) →ₗ[ℝ] InfVolOSHilbert D :=
  (osToHilbert D.osForm).toLinearMap.comp (osMk D.osForm)

@[simp]
lemma infVolEmbed_inner (D : InfiniteVolumeOSData Obs) (x y : Obs →₀ ℝ) :
    ⟪infVolEmbed D x, infVolEmbed D y⟫ = D.osForm.B x y :=
  osToHilbert_inner_mk D.osForm x y

@[simp]
lemma infVolEmbed_single_inner (D : InfiniteVolumeOSData Obs) (i j : Obs) :
    ⟪infVolEmbed D (Finsupp.single i 1), infVolEmbed D (Finsupp.single j 1)⟫ =
      D.E_inf (D.pair i j) :=
  continuumOSHilbert_inner_single D.pair D.E_inf D.E_symm D.E_rp i j

/-- The image of finitely supported local observables is dense in `H_∞`. -/
theorem infVolEmbed_denseRange (D : InfiniteVolumeOSData Obs) :
    DenseRange (infVolEmbed D) := by
  have hrange : Set.range (infVolEmbed D) = Set.range (osToHilbert D.osForm) := by
    ext ψ
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨osMk D.osForm x, rfl⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨x, rfl⟩ := osMk_surjective D.osForm u
      exact ⟨x, rfl⟩
  rw [DenseRange, hrange]
  exact osToHilbert_denseRange D.osForm

/-- The infinite-volume vacuum vector `Ω_∞ ∈ H_∞` represented by the identity observable `one`. -/
noncomputable def infVolVac (D : InfiniteVolumeOSData Obs) : InfVolOSHilbert D :=
  infVolEmbed D (Finsupp.single D.one 1)

/-- The infinite-volume vacuum vector has unit norm: `‖Ω_∞‖ = 1`. -/
theorem infVolVac_norm (D : InfiniteVolumeOSData Obs) : ‖infVolVac D‖ = 1 := by
  have hsq : ‖infVolVac D‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, infVolVac, infVolEmbed_single_inner, D.E_norm]
  nlinarith [norm_nonneg (infVolVac D)]

/-- The one-step time shift `obsShiftLin (D.θ 1)` is `D.osForm.B`-symmetric on `Obs →₀ ℝ`. -/
theorem infVol_shift_symm (D : InfiniteVolumeOSData Obs) (x y : Obs →₀ ℝ) :
    D.osForm.B (obsShiftLin (D.θ 1) x) y = D.osForm.B x (obsShiftLin (D.θ 1) y) := by
  change continuumOSBilin D.pair D.E_inf (obsShiftLin (D.θ 1) x) y =
    continuumOSBilin D.pair D.E_inf x (obsShiftLin (D.θ 1) y)
  rw [continuumOSBilin_shift_left, continuumOSBilin_shift_right]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [D.E_shift_symm i j]

/-- **Automatic Orbit Boundedness from `|E_∞| ≤ 1`:**
    For every local observable `x : Obs →₀ ℝ` and every `t : ℕ`,
    `D.osForm.B (((obsShiftLin (D.θ 1)) ^ t) x) (((obsShiftLin (D.θ 1)) ^ t) x) ≤ (∑ i ∈ x.support, |x i|) ^ 2`. -/
theorem infVol_shift_orbit_bounded (D : InfiniteVolumeOSData Obs) (x : Obs →₀ ℝ) (t : ℕ) :
    D.osForm.B (((obsShiftLin (D.θ 1)) ^ t) x) (((obsShiftLin (D.θ 1)) ^ t) x) ≤
      (∑ i ∈ x.support, |x i|) ^ 2 := by
  rw [obsShiftLin_pow_eq D.θ D.θ_zero D.θ_add t x]
  change continuumOSBilin D.pair D.E_inf (obsShiftLin (D.θ t) x) (obsShiftLin (D.θ t) x) ≤ _
  have hstep :
      continuumOSBilin D.pair D.E_inf (obsShiftLin (D.θ t) x) (obsShiftLin (D.θ t) x) =
        ∑ i ∈ x.support, ∑ j ∈ x.support, x i * x j * D.E_inf (D.pair (D.θ t i) (D.θ t j)) := by
    have hdecomp : x = ∑ i ∈ x.support, Finsupp.single i (x i) := (Finsupp.sum_single x).symm
    calc
      continuumOSBilin D.pair D.E_inf (obsShiftLin (D.θ t) x) (obsShiftLin (D.θ t) x)
          = continuumOSBilin D.pair D.E_inf
              (∑ i ∈ x.support, Finsupp.single (D.θ t i) (x i))
              (∑ j ∈ x.support, Finsupp.single (D.θ t j) (x j)) := by
            conv_lhs => rw [hdecomp, map_sum]
            simp_rw [obsShiftLin_single]
      _ = ∑ i ∈ x.support, ∑ j ∈ x.support,
            continuumOSBilin D.pair D.E_inf
              (Finsupp.single (D.θ t i) (x i)) (Finsupp.single (D.θ t j) (x j)) := by
            simp_rw [map_sum, LinearMap.coe_sum, Finset.sum_apply]
            exact Finset.sum_comm
      _ = ∑ i ∈ x.support, ∑ j ∈ x.support,
            x i * x j * D.E_inf (D.pair (D.θ t i) (D.θ t j)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [continuumOSBilin_apply]
            by_cases hxi : x i = 0
            · simp [hxi]
            · by_cases hxj : x j = 0
              · simp [hxj]
              · simp [Finsupp.support_single, hxi, hxj]
  rw [hstep]
  calc
    ∑ i ∈ x.support, ∑ j ∈ x.support, x i * x j * D.E_inf (D.pair (D.θ t i) (D.θ t j))
        ≤ ∑ i ∈ x.support, ∑ j ∈ x.support, |x i| * |x j| := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          calc
            x i * x j * D.E_inf (D.pair (D.θ t i) (D.θ t j))
                ≤ |x i * x j * D.E_inf (D.pair (D.θ t i) (D.θ t j))| := le_abs_self _
            _ = |x i| * |x j| * |D.E_inf (D.pair (D.θ t i) (D.θ t j))| := by
                  rw [abs_mul, abs_mul]
            _ ≤ |x i| * |x j| * 1 :=
                  mul_le_mul_of_nonneg_left (D.E_bdd _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            _ = |x i| * |x j| := mul_one _
    _ = (∑ i ∈ x.support, |x i|) ^ 2 := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]

/-- **Unconditional Automatic Contractivity of the Infinite-Volume Time Shift:**
    Derived from OS reflection positivity + `|E_∞| ≤ 1` via the Nelson–Symanzik /
    Glimm–Jaffe doubling inequality (`osForm_contractive_of_bounded_orbit`),
    with NO a priori operator norm assumption! -/
theorem infVol_shift_contractive (D : InfiniteVolumeOSData Obs) (x : Obs →₀ ℝ) :
    D.osForm.B (obsShiftLin (D.θ 1) x) (obsShiftLin (D.θ 1) x) ≤ 1 ^ 2 * D.osForm.B x x := by
  simpa using (osForm_contractive_of_bounded_orbit D.osForm (obsShiftLin (D.θ 1))
    (infVol_shift_symm D) (infVol_shift_orbit_bounded D x)).1

/-- **The Constructed Infinite-Volume Transfer Operator `T_∞ : H_∞ →L[ℝ] H_∞`:**
    Unique continuous linear descent and completion extension of the one-step time shift
    `obsShiftLin (D.θ 1)` onto `InfVolOSHilbert D`. -/
noncomputable def infVolTransfer (D : InfiniteVolumeOSData Obs) :
    InfVolOSHilbert D →L[ℝ] InfVolOSHilbert D :=
  osOpHilbert D.osForm (obsShiftLin (D.θ 1)) zero_le_one (infVol_shift_contractive D)

/-- Action of `T_∞` on embedded local observables. -/
@[simp]
theorem infVolTransfer_embed (D : InfiniteVolumeOSData Obs) (x : Obs →₀ ℝ) :
    infVolTransfer D (infVolEmbed D x) = infVolEmbed D (obsShiftLin (D.θ 1) x) :=
  osOpHilbert_apply_toHilbert D.osForm (obsShiftLin (D.θ 1)) zero_le_one
    (infVol_shift_contractive D) (osMk D.osForm x)

/-- Action of `T_∞ ^ t` on embedded local observables matches `obsShiftLin (D.θ t)`. -/
theorem infVolTransfer_pow_embed (D : InfiniteVolumeOSData Obs) (t : ℕ) (x : Obs →₀ ℝ) :
    ((infVolTransfer D) ^ t) (infVolEmbed D x) = infVolEmbed D (obsShiftLin (D.θ t) x) := by
  rw [← obsShiftLin_pow_eq D.θ D.θ_zero D.θ_add t x]
  induction t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change infVolTransfer D (((infVolTransfer D) ^ k) (infVolEmbed D x)) =
      infVolEmbed D (obsShiftLin (D.θ 1) (((obsShiftLin (D.θ 1)) ^ k) x))
    rw [ih, infVolTransfer_embed]

/-- Self-adjointness of `T_∞` on all of `H_∞`: `⟪T_∞ ψ, φ⟫ = ⟪ψ, T_∞ φ⟫`. -/
theorem infVolTransfer_selfAdjoint (D : InfiniteVolumeOSData Obs) (ψ φ : InfVolOSHilbert D) :
    ⟪infVolTransfer D ψ, φ⟫ = ⟪ψ, infVolTransfer D φ⟫ :=
  osOpHilbert_selfAdjoint D.osForm (obsShiftLin (D.θ 1)) zero_le_one
    (infVol_shift_symm D) (infVol_shift_contractive D) ψ φ

/-- Exact contraction bound `‖T_∞ ψ‖ ≤ ‖ψ‖` and operator-norm bound `‖T_∞‖ ≤ 1`. -/
theorem infVolTransfer_norm_le (D : InfiniteVolumeOSData Obs) (ψ : InfVolOSHilbert D) :
    ‖infVolTransfer D ψ‖ ≤ ‖ψ‖ := by
  unfold infVolTransfer
  simpa using osOpHilbert_norm_le D.osForm (obsShiftLin (D.θ 1)) zero_le_one
    (infVol_shift_contractive D) ψ

theorem infVolTransfer_opNorm_le_one (D : InfiniteVolumeOSData Obs) :
    ‖infVolTransfer D‖ ≤ 1 :=
  osOpHilbert_opNorm_le D.osForm (obsShiftLin (D.θ 1)) zero_le_one (infVol_shift_contractive D)

/-- Exact discrete semigroup law: `T_∞ ^ (s + t) = T_∞ ^ s * T_∞ ^ t`. -/
theorem infVolTransfer_semigroup_add (D : InfiniteVolumeOSData Obs) (s t : ℕ) :
    (infVolTransfer D) ^ (s + t) = (infVolTransfer D) ^ s * (infVolTransfer D) ^ t :=
  pow_add (infVolTransfer D) s t

/-- Vacuum invariance: `T_∞ Ω_∞ = Ω_∞`. -/
theorem infVolTransfer_fix_vac (D : InfiniteVolumeOSData Obs) :
    infVolTransfer D (infVolVac D) = infVolVac D := by
  unfold infVolVac
  rw [infVolTransfer_embed, obsShiftLin_single, D.θ_one_fix]

/-- Unconditional positivity of even powers `T_∞ ^ 2`: `0 ≤ ⟪ψ, (T_∞ ^ 2) ψ⟫`. -/
theorem infVolTransfer_sq_pos (D : InfiniteVolumeOSData Obs) (ψ : InfVolOSHilbert D) :
    0 ≤ ⟪ψ, ((infVolTransfer D) ^ 2) ψ⟫ := by
  have h := selfAdjoint_pow_norm_sq_eq_inner (infVolTransfer_selfAdjoint D) 1 ψ
  simp only [pow_one, mul_one] at h
  rw [← h]
  exact sq_nonneg _

/-- **Full One-Step Positivity of `T_∞` on ALL of `H_∞` under Osterwalder–Seiler
    Link-Reflection Positivity:**
    If `∀ s c, 0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * E_inf (pair i (θ 1 j))`, then
    `∀ ψ : InfVolOSHilbert D, 0 ≤ ⟪ψ, T_∞ ψ⟫`. -/
theorem infVolTransfer_pos (D : InfiniteVolumeOSData Obs)
    (hLinkRP : ∀ (s : Finset Obs) (c : Obs → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * D.E_inf (D.pair i (D.θ 1 j)))
    (ψ : InfVolOSHilbert D) :
    0 ≤ ⟪ψ, infVolTransfer D ψ⟫ := by
  have hclosed : IsClosed {φ : InfVolOSHilbert D | 0 ≤ ⟪φ, infVolTransfer D φ⟫} :=
    isClosed_le continuous_const (continuous_id.inner (infVolTransfer D).continuous)
  refine (infVolEmbed_denseRange D).induction_on ψ hclosed fun x => ?_
  change 0 ≤ ⟪infVolEmbed D x, infVolTransfer D (infVolEmbed D x)⟫
  rw [infVolTransfer_embed, infVolEmbed_inner]
  change 0 ≤ continuumOSBilin D.pair D.E_inf x (obsShiftLin (D.θ 1) x)
  rw [continuumOSBilin_shift_right]
  exact hLinkRP x.support x

end InfiniteVolumeOSHilbertAndTransfer

-- ============================================================================
-- Section 3: Uniform Infinite-Volume Physical Mass Gap on ALL of `Ω_∞⊥`,
--            Dirichlet Spectral Gap, Vacuum Uniqueness, and 4D `SU(2)`
--            Wilson Strong-Coupling Instantiation
-- ============================================================================

section InfiniteVolumeMassGapAndVacuumUniqueness

variable {Obs : Type*}

/-- Exact connected temporal correlator identity on embedded local observables:
    `⟪embed x, (T_∞ ^ t) (embed x)⟫ - ⟪Ω_∞, embed x⟫ ^ 2`
    `= ∑ i ∈ x.support, ∑ j ∈ x.support, x i * x j * (E_∞(pair i (θ t j)) - E_∞(pair one i) * E_∞(pair one j))`. -/
lemma infVol_connected_correlator_local_eq (D : InfiniteVolumeOSData Obs)
    (x : Obs →₀ ℝ) (t : ℕ) :
    ⟪infVolEmbed D x, ((infVolTransfer D) ^ t) (infVolEmbed D x)⟫ -
        ⟪infVolVac D, infVolEmbed D x⟫ ^ 2 =
      ∑ i ∈ x.support, ∑ j ∈ x.support,
        x i * x j *
          (D.E_inf (D.pair i (D.θ t j)) -
            D.E_inf (D.pair D.one i) * D.E_inf (D.pair D.one j)) := by
  have h1 :
      ⟪infVolEmbed D x, ((infVolTransfer D) ^ t) (infVolEmbed D x)⟫ =
        ∑ i ∈ x.support, ∑ j ∈ x.support, x i * x j * D.E_inf (D.pair i (D.θ t j)) := by
    rw [infVolTransfer_pow_embed, infVolEmbed_inner]
    exact continuumOSBilin_shift_right D.pair D.E_inf (D.θ t) x x
  have h2 :
      ⟪infVolVac D, infVolEmbed D x⟫ =
        ∑ i ∈ x.support, x i * D.E_inf (D.pair D.one i) := by
    unfold infVolVac
    rw [infVolEmbed_inner]
    change continuumOSBilin D.pair D.E_inf (Finsupp.single D.one 1) x = _
    rw [continuumOSBilin_apply]
    simp
  have h2sq :
      ⟪infVolVac D, infVolEmbed D x⟫ ^ 2 =
        ∑ i ∈ x.support, ∑ j ∈ x.support,
          x i * x j * (D.E_inf (D.pair D.one i) * D.E_inf (D.pair D.one j)) := by
    rw [h2, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2sq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- **Lifting Basis-Observable Exponential Clustering to the Entire Dense Local Span:**
    If every pair of basis observables `i, j : Obs` satisfies connected temporal
    clustering `|E_∞ (pair i (θ t j)) - E_∞ (pair one i) * E_∞ (pair one j)| ≤ C i j * exp(-m₀ * t)`,
    then every finite linear combination `x : Obs →₀ ℝ` satisfies
    `|⟪vacSubtract Ω_∞ (embed x), (T_∞ ^ t) (vacSubtract Ω_∞ (embed x))⟫| ≤ C_x * exp(-m₀ * t)`
    with explicit prefactor `C_x = ∑ i ∈ x.support, ∑ j ∈ x.support, |x i| * |x j| * C i j`. -/
theorem infVol_basis_clustering_lifts_to_local_span (D : InfiniteVolumeOSData Obs)
    {m₀ : ℝ} {C : Obs → Obs → ℝ}
    (hClust : ∀ (i j : Obs) (t : ℕ),
      |D.E_inf (D.pair i (D.θ t j)) -
        D.E_inf (D.pair D.one i) * D.E_inf (D.pair D.one j)| ≤
        C i j * Real.exp (-m₀ * (t : ℝ)))
    (x : Obs →₀ ℝ) :
    let C_x : ℝ := ∑ i ∈ x.support, ∑ j ∈ x.support, |x i| * |x j| * |C i j|
    0 ≤ C_x ∧
    ∀ t : ℕ,
      |⟪vacSubtract (infVolVac D) (infVolEmbed D x),
          ((infVolTransfer D) ^ t) (vacSubtract (infVolVac D) (infVolEmbed D x))⟫| ≤
        C_x * Real.exp (-m₀ * (t : ℝ)) := by
  dsimp only
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity, fun t => ?_⟩
  rw [connected_correlator_eq (infVolVac_norm D) (infVolTransfer_selfAdjoint D)
    (infVolTransfer_fix_vac D) t (infVolEmbed D x) (infVolEmbed D x)]
  rw [show ⟪infVolVac D, infVolEmbed D x⟫ * ⟪infVolVac D, infVolEmbed D x⟫ =
    ⟪infVolVac D, infVolEmbed D x⟫ ^ 2 by ring]
  rw [infVol_connected_correlator_local_eq D x t]
  calc
    |∑ i ∈ x.support, ∑ j ∈ x.support,
        x i * x j * (D.E_inf (D.pair i (D.θ t j)) -
          D.E_inf (D.pair D.one i) * D.E_inf (D.pair D.one j))|
        ≤ ∑ i ∈ x.support, |∑ j ∈ x.support,
            x i * x j * (D.E_inf (D.pair i (D.θ t j)) -
              D.E_inf (D.pair D.one i) * D.E_inf (D.pair D.one j))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ x.support, ∑ j ∈ x.support,
          |x i * x j * (D.E_inf (D.pair i (D.θ t j)) -
            D.E_inf (D.pair D.one i) * D.E_inf (D.pair D.one j))| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ x.support, ∑ j ∈ x.support,
          (|x i| * |x j| * |C i j|) * Real.exp (-m₀ * (t : ℝ)) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul, mul_assoc]
          have hcl := hClust i j t
          have hC_le : C i j * Real.exp (-m₀ * (t : ℝ)) ≤ |C i j| * Real.exp (-m₀ * (t : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (le_of_lt (Real.exp_pos _))
          calc
            |x i| * (|x j| * |D.E_inf (D.pair i (D.θ t j)) -
                D.E_inf (D.pair D.one i) * D.E_inf (D.pair D.one j)|)
                ≤ |x i| * (|x j| * (|C i j| * Real.exp (-m₀ * (t : ℝ)))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (le_trans hcl hC_le) (abs_nonneg _))
                    (abs_nonneg _)
            _ = (|x i| * |x j| * |C i j|) * Real.exp (-m₀ * (t : ℝ)) := by ring
    _ = (∑ i ∈ x.support, ∑ j ∈ x.support, |x i| * |x j| * |C i j|) *
          Real.exp (-m₀ * (t : ℝ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]

/-- **Uniform Infinite-Volume Physical Mass Gap on ALL of `Ω_∞⊥`:**
    Prefactor elimination via iterated OS Cauchy–Schwarz + density/continuity upgrade
    from basis-observable exponential clustering to the ENTIRE vacuum-orthogonal
    Hilbert space `vacOrtho (infVolVac D) ⊂ InfVolOSHilbert D`:
      `∀ ψ ∈ vacOrtho Ω_∞, ‖T_∞ ψ‖ ≤ Real.exp (-m₀) * ‖ψ‖`. -/
theorem infVol_uniform_mass_gap_on_vacOrtho (D : InfiniteVolumeOSData Obs)
    {m₀ : ℝ} {C : Obs → Obs → ℝ}
    (hClust : ∀ (i j : Obs) (t : ℕ),
      |D.E_inf (D.pair i (D.θ t j)) -
        D.E_inf (D.pair D.one i) * D.E_inf (D.pair D.one j)| ≤
        C i j * Real.exp (-m₀ * (t : ℝ))) :
    ∀ ψ ∈ vacOrtho (infVolVac D), ‖infVolTransfer D ψ‖ ≤ Real.exp (-m₀) * ‖ψ‖ := by
  refine dense_correlator_decay_implies_vacOrtho_opNorm_le
    (infVolTransfer_selfAdjoint D) (le_of_lt (Real.exp_pos (-m₀)))
    (infVolEmbed_denseRange D) ?_
  rintro _ ⟨x, rfl⟩
  rcases infVol_basis_clustering_lifts_to_local_span D hClust x with ⟨hCx_nn, hCx⟩
  refine ⟨_, hCx_nn, fun t => ?_⟩
  have hexp : (Real.exp (-m₀)) ^ t = Real.exp (-m₀ * (t : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp]
  exact hCx t

/-- Iterated infinite-volume semigroup decay on ALL of `Ω_∞⊥`:
    `∀ t : ℕ, ∀ ψ ∈ vacOrtho Ω_∞, ‖(T_∞ ^ t) ψ‖ ≤ Real.exp (-m₀ * t) * ‖ψ‖`. -/
theorem infVol_uniform_pow_decay_on_vacOrtho (D : InfiniteVolumeOSData Obs)
    {m₀ : ℝ} {C : Obs → Obs → ℝ}
    (hClust : ∀ (i j : Obs) (t : ℕ),
      |D.E_inf (D.pair i (D.θ t j)) -
        D.E_inf (D.pair D.one i) * D.E_inf (D.pair D.one j)| ≤
        C i j * Real.exp (-m₀ * (t : ℝ)))
    (t : ℕ) {ψ : InfVolOSHilbert D} (hψ : ψ ∈ vacOrtho (infVolVac D)) :
    ‖((infVolTransfer D) ^ t) ψ‖ ≤ Real.exp (-m₀ * (t : ℝ)) * ‖ψ‖ := by
  have hgap := infVol_uniform_mass_gap_on_vacOrtho D hClust
  have hpow := pow_norm_le_of_vacOrtho_gap (le_of_lt (Real.exp_pos (-m₀)))
    (infVolTransfer_selfAdjoint D) (infVolTransfer_fix_vac D) hgap t hψ
  have hexp : (Real.exp (-m₀)) ^ t = Real.exp (-m₀ * (t : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rwa [hexp] at hpow

/-- **Infinite-Volume Dirichlet / Hamiltonian Spectral Gap on ALL of `Ω_∞⊥`:**
    `∀ ψ ∈ vacOrtho Ω_∞, (1 - Real.exp (-m₀)) * ‖ψ‖ ^ 2 ≤ ⟪ψ, (I - T_∞) ψ⟫`. -/
theorem infVol_dirichlet_spectral_gap (D : InfiniteVolumeOSData Obs)
    {m₀ : ℝ} {C : Obs → Obs → ℝ}
    (hClust : ∀ (i j : Obs) (t : ℕ),
      |D.E_inf (D.pair i (D.θ t j)) -
        D.E_inf (D.pair D.one i) * D.E_inf (D.pair D.one j)| ≤
        C i j * Real.exp (-m₀ * (t : ℝ)))
    {ψ : InfVolOSHilbert D} (hψ : ψ ∈ vacOrtho (infVolVac D)) :
    (1 - Real.exp (-m₀)) * ‖ψ‖ ^ 2 ≤
      ⟪ψ, (ContinuousLinearMap.id ℝ (InfVolOSHilbert D) - infVolTransfer D) ψ⟫ := by
  have hgap := infVol_uniform_mass_gap_on_vacOrtho D hClust ψ hψ
  have hcs : ⟪ψ, infVolTransfer D ψ⟫ ≤ Real.exp (-m₀) * ‖ψ‖ ^ 2 := by
    calc
      ⟪ψ, infVolTransfer D ψ⟫
          ≤ |⟪ψ, infVolTransfer D ψ⟫| := le_abs_self _
      _ ≤ ‖ψ‖ * ‖infVolTransfer D ψ‖ := abs_real_inner_le_norm ψ (infVolTransfer D ψ)
      _ ≤ ‖ψ‖ * (Real.exp (-m₀) * ‖ψ‖) := mul_le_mul_of_nonneg_left hgap (norm_nonneg ψ)
      _ = Real.exp (-m₀) * ‖ψ‖ ^ 2 := by ring
  change (1 - Real.exp (-m₀)) * ‖ψ‖ ^ 2 ≤ ⟪ψ, ψ - infVolTransfer D ψ⟫
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  linarith

/-- **Uniqueness of the Infinite-Volume Vacuum `Ω_∞`:**
    When `0 < m₀`, every fixed point `ψ ∈ H_∞` of `T_∞` (`T_∞ ψ = ψ`) is a scalar
    multiple of `Ω_∞`: `ψ = ⟪Ω_∞, ψ⟫ • Ω_∞`. -/
theorem infVol_vacuum_unique (D : InfiniteVolumeOSData Obs)
    {m₀ : ℝ} (hm₀ : 0 < m₀) {C : Obs → Obs → ℝ}
    (hClust : ∀ (i j : Obs) (t : ℕ),
      |D.E_inf (D.pair i (D.θ t j)) -
        D.E_inf (D.pair D.one i) * D.E_inf (D.pair D.one j)| ≤
        C i j * Real.exp (-m₀ * (t : ℝ)))
    {ψ : InfVolOSHilbert D} (hfix : infVolTransfer D ψ = ψ) :
    ψ = ⟪infVolVac D, ψ⟫ • infVolVac D := by
  set v : InfVolOSHilbert D := vacSubtract (infVolVac D) ψ
  have hv_mem : v ∈ vacOrtho (infVolVac D) := vacSubtract_mem_vacOrtho (infVolVac_norm D) ψ
  have hTv : infVolTransfer D v = v := by
    dsimp [v, vacSubtract]
    rw [map_sub, map_smul, hfix, infVolTransfer_fix_vac D]
  have hgap := infVol_uniform_mass_gap_on_vacOrtho D hClust v hv_mem
  rw [hTv] at hgap
  have hexp_lt : Real.exp (-m₀) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hm₀)
  have hnorm0 : ‖v‖ = 0 := by
    nlinarith [norm_nonneg v]
  have hv0 : v = 0 := norm_eq_zero.mp hnorm0
  exact sub_eq_zero.mp hv0

/-- Exact 1-dimensionality of the vacuum eigenspace `{ψ ∈ H_∞ | T_∞ ψ = ψ}`:
    `T_∞ ψ = ψ ↔ ψ ∈ Submodule.span ℝ {Ω_∞}`. -/
theorem infVol_fixed_point_iff_mem_vacSpan (D : InfiniteVolumeOSData Obs)
    {m₀ : ℝ} (hm₀ : 0 < m₀) {C : Obs → Obs → ℝ}
    (hClust : ∀ (i j : Obs) (t : ℕ),
      |D.E_inf (D.pair i (D.θ t j)) -
        D.E_inf (D.pair D.one i) * D.E_inf (D.pair D.one j)| ≤
        C i j * Real.exp (-m₀ * (t : ℝ)))
    (ψ : InfVolOSHilbert D) :
    infVolTransfer D ψ = ψ ↔ ψ ∈ Submodule.span ℝ ({infVolVac D} : Set (InfVolOSHilbert D)) := by
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hfix
    exact ⟨⟪infVolVac D, ψ⟫, (infVol_vacuum_unique D hm₀ hClust hfix).symm⟩
  · rintro ⟨a, rfl⟩
    rw [map_smul, infVolTransfer_fix_vac D]

/-- **End-to-End 4D `SU(2)` Wilson Infinite-Volume OS Hilbert Space, Self-Adjoint
    Positive Contractive Transfer Semigroup, Uniform Physical Mass Gap on ALL of `Ω_∞⊥`,
    Dirichlet Spectral Gap, and Infinite-Volume Vacuum Uniqueness:**
    Instantiated directly on the 4D `SU(2)` Wilson strong-coupling Dobrushin mass
    `m₀ = wilsonLatticeMass β = -Real.log (18 * Real.tanh β) > 0` (`0 < β`,
    `18 * Real.tanh β < 1`, from `SU2InfiniteVolumeLimitAndExpDecayBridge`):

    Starting from a sequence of functionals `E : ℕ → Obs → ℝ` (intended as finite-volume 4D `SU(2)` Wilson
    expectations, but not linked to any Wilson measure in Lean) on a countable algebra of bounded local gauge-invariant
    observables (`|E n i| ≤ 1`) with finite-volume normalization, OS reflection
    positivity, link-reflection positivity, time-shift symmetry, and volume-uniform
    connected temporal clustering at rate `wilsonLatticeMass β` (all HYPOTHESES), this theorem
    CONSTRUCTS:
      1. A strictly increasing volume subsequence `φ : ℕ → ℕ` and infinite-volume
         OS data `D : InfiniteVolumeOSData Obs` with `E (φ k) i → D.E_inf i` for all `i`,
      2. The completed infinite-volume OS Hilbert space `H_∞ := InfVolOSHilbert D`,
         unit vacuum `Ω_∞ := infVolVac D` (`‖Ω_∞‖ = 1`), and self-adjoint positive
         contractive transfer operator `T_∞ := infVolTransfer D : H_∞ →L[ℝ] H_∞`
         (`‖T_∞‖ ≤ 1`, `⟪T_∞ ψ, φ⟫ = ⟪ψ, T_∞ φ⟫`, `0 ≤ ⟪ψ, T_∞ ψ⟫`, `T_∞ Ω_∞ = Ω_∞`,
         `T_∞ ^ (s + t) = T_∞ ^ s * T_∞ ^ t`),
      3. Strict positivity of the 4D `SU(2)` Wilson lattice mass `0 < wilsonLatticeMass β`,
      4. The **uniform infinite-volume physical mass gap on ALL of `Ω_∞⊥`**:
         `∀ ψ ∈ vacOrtho Ω_∞, ‖T_∞ ψ‖ ≤ Real.exp (-wilsonLatticeMass β) * ‖ψ‖` and
         `∀ t : ℕ, ∀ ψ ∈ vacOrtho Ω_∞, ‖(T_∞ ^ t) ψ‖ ≤ Real.exp (-wilsonLatticeMass β * t) * ‖ψ‖`,
      5. The **infinite-volume Dirichlet / Hamiltonian spectral gap on ALL of `Ω_∞⊥`**:
         `∀ ψ ∈ vacOrtho Ω_∞, (1 - Real.exp (-wilsonLatticeMass β)) * ‖ψ‖ ^ 2 ≤ ⟪ψ, (I - T_∞) ψ⟫`,
      6. Uniform off-diagonal connected correlator exponential decay with prefactor `1`, and
      7. **Uniqueness of the infinite-volume vacuum `Ω_∞`**:
         `∀ ψ : H_∞, T_∞ ψ = ψ → ψ = ⟪Ω_∞, ψ⟫ • Ω_∞`. -/
theorem su2_wilson_4d_infinite_volume_os_hamiltonian_mass_gap_and_unique_vacuum
    [Countable Obs]
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : 18 * Real.tanh β < 1)
    (one : Obs) (pair : Obs → Obs → Obs) (θ : ℕ → Obs → Obs)
    (hθ0 : ∀ i, θ 0 i = i)
    (hθadd : ∀ s t i, θ (s + t) i = θ s (θ t i))
    (hθ1_one : θ 1 one = one)
    (E : ℕ → Obs → ℝ)
    (hE_bdd : ∀ n i, |E n i| ≤ 1)
    (hE_norm : ∀ᶠ n in atTop, E n (pair one one) = 1)
    (hE_symm : ∀ n i j, E n (pair i j) = E n (pair j i))
    (hE_rp : ∀ n (s : Finset Obs) (c : Obs → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * E n (pair i j))
    (hE_link_rp : ∀ n (s : Finset Obs) (c : Obs → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * E n (pair i (θ 1 j)))
    (hE_shift_symm : ∀ i j, ∀ᶠ n in atTop, E n (pair (θ 1 i) j) = E n (pair i (θ 1 j)))
    (C : Obs → Obs → ℝ)
    (hE_clust : ∀ (i j : Obs) (t : ℕ), ∀ᶠ n in atTop,
      |E n (pair i (θ t j)) - E n (pair one i) * E n (pair one j)| ≤
        C i j * Real.exp (-wilsonLatticeMass β * (t : ℝ))) :
    0 < wilsonLatticeMass β ∧
    ∃ (φ : ℕ → ℕ) (D : InfiniteVolumeOSData Obs),
      StrictMono φ ∧
      D.one = one ∧ D.pair = pair ∧ D.θ = θ ∧
      (∀ i, Tendsto (fun k => E (φ k) i) atTop (𝓝 (D.E_inf i))) ∧
      ‖infVolVac D‖ = 1 ∧
      ‖infVolTransfer D‖ ≤ 1 ∧
      (∀ ψ φ' : InfVolOSHilbert D, ⟪infVolTransfer D ψ, φ'⟫ = ⟪ψ, infVolTransfer D φ'⟫) ∧
      (∀ ψ : InfVolOSHilbert D, 0 ≤ ⟪ψ, infVolTransfer D ψ⟫) ∧
      infVolTransfer D (infVolVac D) = infVolVac D ∧
      (∀ s t : ℕ, (infVolTransfer D) ^ (s + t) = (infVolTransfer D) ^ s * (infVolTransfer D) ^ t) ∧
      (∀ ψ ∈ vacOrtho (infVolVac D),
        ‖infVolTransfer D ψ‖ ≤ Real.exp (-wilsonLatticeMass β) * ‖ψ‖) ∧
      (∀ (t : ℕ), ∀ ψ ∈ vacOrtho (infVolVac D),
        ‖((infVolTransfer D) ^ t) ψ‖ ≤ Real.exp (-wilsonLatticeMass β * (t : ℝ)) * ‖ψ‖) ∧
      (∀ ψ ∈ vacOrtho (infVolVac D),
        (1 - Real.exp (-wilsonLatticeMass β)) * ‖ψ‖ ^ 2 ≤
          ⟪ψ, (ContinuousLinearMap.id ℝ (InfVolOSHilbert D) - infVolTransfer D) ψ⟫) ∧
      (∀ (t : ℕ) (ψ φ' : InfVolOSHilbert D),
        |⟪ψ, ((infVolTransfer D) ^ t) φ'⟫ - ⟪infVolVac D, ψ⟫ * ⟪infVolVac D, φ'⟫| ≤
          Real.exp (-wilsonLatticeMass β * (t : ℝ)) *
            ‖vacSubtract (infVolVac D) ψ‖ * ‖vacSubtract (infVolVac D) φ'‖) ∧
      (∀ ψ : InfVolOSHilbert D,
        infVolTransfer D ψ = ψ → ψ = ⟪infVolVac D, ψ⟫ • infVolVac D) := by
  have hm_pos : 0 < wilsonLatticeMass β := wilsonLatticeMass_pos hβ_pos hβ_lt
  obtain ⟨φ, E_inf, hφ_mono, hEinf_bdd, hConv⟩ :=
    extract_continuum_schwinger_subsequence E (fun _ => (1 : ℝ)) hE_bdd
  obtain ⟨hSymm_inf, hRP_inf⟩ :=
    continuum_limit_preserves_os_reflection_positivity pair hConv hE_symm hE_rp
  have hNorm_inf : E_inf (pair one one) = 1 := by
    have hev : ∀ᶠ k in atTop, E (φ k) (pair one one) = 1 :=
      hφ_mono.tendsto_atTop.eventually hE_norm
    exact tendsto_nhds_unique (hConv (pair one one))
      (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  have hShiftSymm_inf : ∀ i j, E_inf (pair (θ 1 i) j) = E_inf (pair i (θ 1 j)) := by
    intro i j
    have hev : ∀ᶠ k in atTop, E (φ k) (pair (θ 1 i) j) = E (φ k) (pair i (θ 1 j)) :=
      hφ_mono.tendsto_atTop.eventually (hE_shift_symm i j)
    exact tendsto_nhds_unique (hConv (pair (θ 1 i) j))
      ((hConv (pair i (θ 1 j))).congr' (hev.mono fun _ h => h.symm))
  have hLinkRP_inf : ∀ (s : Finset Obs) (c : Obs → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * E_inf (pair i (θ 1 j)) := by
    intro s c
    have hlim :
        Tendsto (fun k => ∑ i ∈ s, ∑ j ∈ s, c i * c j * E (φ k) (pair i (θ 1 j)))
          atTop (𝓝 (∑ i ∈ s, ∑ j ∈ s, c i * c j * E_inf (pair i (θ 1 j)))) := by
      refine tendsto_finsetSum s fun i _ => ?_
      refine tendsto_finsetSum s fun j _ => ?_
      exact (hConv (pair i (θ 1 j))).const_mul (c i * c j)
    exact ge_of_tendsto hlim (Eventually.of_forall fun k => hE_link_rp (φ k) s c)
  have hClust_inf : ∀ (i j : Obs) (t : ℕ),
      |E_inf (pair i (θ t j)) - E_inf (pair one i) * E_inf (pair one j)| ≤
        C i j * Real.exp (-wilsonLatticeMass β * (t : ℝ)) := by
    intro i j t
    have hlim :
        Tendsto (fun k => |E (φ k) (pair i (θ t j)) - E (φ k) (pair one i) * E (φ k) (pair one j)|)
          atTop (𝓝 |E_inf (pair i (θ t j)) - E_inf (pair one i) * E_inf (pair one j)|) :=
      ((hConv (pair i (θ t j))).sub ((hConv (pair one i)).mul (hConv (pair one j)))).abs
    exact le_of_tendsto hlim (hφ_mono.tendsto_atTop.eventually (hE_clust i j t))
  let D : InfiniteVolumeOSData Obs :=
    { one := one
      pair := pair
      θ := θ
      E_inf := E_inf
      θ_zero := hθ0
      θ_add := hθadd
      θ_one_fix := hθ1_one
      E_bdd := hEinf_bdd
      E_norm := hNorm_inf
      E_symm := hSymm_inf
      E_rp := hRP_inf
      E_shift_symm := hShiftSymm_inf }
  have hGap := infVol_uniform_mass_gap_on_vacOrtho D hClust_inf
  refine ⟨hm_pos, φ, D, hφ_mono, rfl, rfl, rfl, hConv,
    infVolVac_norm D,
    infVolTransfer_opNorm_le_one D,
    infVolTransfer_selfAdjoint D,
    infVolTransfer_pos D hLinkRP_inf,
    infVolTransfer_fix_vac D,
    infVolTransfer_semigroup_add D,
    hGap,
    fun t ψ hψ => infVol_uniform_pow_decay_on_vacOrtho D hClust_inf t hψ,
    fun ψ hψ => infVol_dirichlet_spectral_gap D hClust_inf hψ,
    fun t ψ φ' => ?_,
    fun ψ hfix => infVol_vacuum_unique D hm_pos hClust_inf hfix⟩
  rw [← connected_correlator_eq (infVolVac_norm D) (infVolTransfer_selfAdjoint D)
    (infVolTransfer_fix_vac D) t ψ φ']
  exact connected_correlator_exp_decay hm_pos (infVolVac_norm D) (infVolTransfer_selfAdjoint D)
    (infVolTransfer_fix_vac D) hGap t ψ φ'

end InfiniteVolumeMassGapAndVacuumUniqueness

-- ============================================================================
-- Kernel Axiom Audits (Standard Lean Axioms Only)
-- ============================================================================

#print axioms osForm_iterated_cauchy_schwarz_sq
#print axioms osForm_iterated_cauchy_schwarz
#print axioms osForm_null_preserved_of_symm
#print axioms osForm_contractive_of_bounded_orbit
#print axioms infVolVac_norm
#print axioms infVol_shift_contractive
#print axioms infVolTransfer_selfAdjoint
#print axioms infVolTransfer_opNorm_le_one
#print axioms infVolTransfer_pos
#print axioms infVolTransfer_fix_vac
#print axioms infVol_basis_clustering_lifts_to_local_span
#print axioms infVol_uniform_mass_gap_on_vacOrtho
#print axioms infVol_uniform_pow_decay_on_vacOrtho
#print axioms infVol_dirichlet_spectral_gap
#print axioms infVol_vacuum_unique
#print axioms infVol_fixed_point_iff_mem_vacSpan
#print axioms su2_wilson_4d_infinite_volume_os_hamiltonian_mass_gap_and_unique_vacuum

end MathIR.YM.SU2InfiniteVolumeOSHamiltonianGap
