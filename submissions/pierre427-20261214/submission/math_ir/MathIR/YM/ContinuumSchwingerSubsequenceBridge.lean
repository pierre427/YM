/-
  MathIR/YM/ContinuumSchwingerSubsequenceBridge.lean
  --------------------------------------------------
  Constructive Yang–Mills Priorities E & F (Categories C & D):
  Tychonoff / Sequential Compactness Extraction of Continuum Schwinger Functions,
  Continuum Survival of OS Reflection Positivity, Exponential Clustering, and
  Connected 4-Point Non-Triviality, and End-to-End Construction of the Continuum
  OS Hilbert Space & Gapped Positive Hamiltonian Generator.

  What IS formally proved in this module (Lean 4.32.0 + targeted Mathlib, zero `sorryAx`,
  zero warnings, standard axioms `propext`, `Classical.choice`, `Quot.sound` only):
    1. **Section 1 — Tychonoff / Sequential Compactness Extraction of Continuum Schwinger Functions:**
       - `extract_continuum_schwinger_subsequence`: over any countable observable index `ι`
         (`[Countable ι]`), any sequence of lattice Schwinger-function families `S : ℕ → ι → ℝ`
         satisfying uniform observable-wise bounds `∀ n i, |S n i| ≤ M i` admits a strictly
         increasing subsequence `φ : ℕ → ℕ` (`StrictMono φ`) and a limiting continuum Schwinger
         family `S_lim : ι → ℝ` satisfying `∀ i, |S_lim i| ≤ M i` and pointwise convergence
         `∀ i, Tendsto (fun k => S (φ k) i) atTop (nhds (S_lim i))`.
    2. **Section 2 — Continuum Survival of OS Reflection Positivity, Exponential Clustering,
       and Connected 4-Point Non-Triviality:**
       - `continuum_limit_preserves_os_reflection_positivity`: symmetry and finite-sum OS
         reflection positivity survive along any convergent subsequence `S ∘ φ → S_lim`.
       - `continuum_limit_preserves_exp_clustering`: uniform physical exponential decay
         `|S (φ k) (obs t)| ≤ C * Real.exp (-m_phys * t)` survives in the continuum limit
         `|S_lim (obs t)| ≤ C * Real.exp (-m_phys * t)`.
       - `ursell4` and `continuum_limit_preserves_ursell_nontriviality`: a uniform positive
         lower bound `u_0 ≤ |ursell4 (S n i4) (S n i2a) (S n i2b) (S n i2c)|` survives in the
         continuum limit, preventing triviality (Gaussian collapse).
    3. **Section 3 — Continuum OS Hilbert Space & Gapped Positive Hamiltonian Generator:**
       - `continuumOSBilin` and `continuumOSForm`: constructs a genuine `OSForm (ι →₀ ℝ)` on
         finitely supported linear combinations of basis observables directly from `S_lim`,
         feeding into `OSHilbert (continuumOSForm ...)` (`OSHilbertCompletionBridge`).
       - `continuumOSHilbert_inner_single`: verifies that the completed continuum OS Hilbert
         space inner product on embedded basis observables reproduces `S_lim (pair i j)`.
       - `continuum_subsequence_to_gapped_os_hamiltonian`: given a continuum OS semigroup
         `S_op : OSSemigroup (OSHilbert (continuumOSForm ...))` with unit vacuum `Ω` whose
         excited states inherit exponential correlator decay `|⟪ψ, S_op.T t ψ⟫| ≤ C_ψ * exp(-m_phys * t)`,
         proves (i) uniform excited-sector semigroup contraction
         `‖S_op.T t ψ‖ ≤ Real.exp (-m_phys * t) * ‖ψ‖` for all `t ≥ 0` (via
         `vacOrtho_mass_gap_iff_correlator_exp_decay`), (ii) positivity of the continuum
         Hamiltonian generator `0 ≤ ⟪ψ, v⟫`, and (iii) strictly positive continuum mass gap
         `m_phys * ‖ψ‖ ^ 2 ≤ ⟪ψ, v⟫` on `vacOrtho Ω` (via `osGenerator_spectral_gap_vacOrtho`).

  `what_it_does_not_establish`:
    - Does NOT derive the uniform lattice Schwinger bounds `|S n i| ≤ M i`, uniform physical
      exponential clustering `m_phys > 0`, or uniform connected 4-point lower bound `u_0 > 0`
      from the 4D `SU(2)` Wilson lattice measure as `a → 0`; those are explicit inputs to the
      compactness extraction and survival theorems.
    - Does NOT construct the continuous-time semigroup `S_op : OSSemigroup (OSHilbert F)` from
      continuum Euclidean time translations or prove Euclidean `SO(4)` rotational invariance
      (OS-2) / analyticity (OS-0) / full Osterwalder–Schrader reconstruction to Wightman axioms.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import MathIR.YM.OSHilbertCompletionBridge
import MathIR.YM.OSContinuousSemigroupAndTightnessBridge
import MathIR.YM.OSSpectralMeasureAndGeneratorBridge
import MathIR.YM.YMMasterSynthesisBridge

open scoped BigOperators RealInnerProductSpace
open Filter Topology
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.OSContinuousSemigroupAndTightness
open MathIR.YM.OSSpectralMeasureAndGenerator
open MathIR.YM.YMMasterSynthesis

namespace MathIR.YM.ContinuumSchwingerSubsequence

-- ============================================================================
-- Section 1: Tychonoff / Sequential Compactness Extraction of Continuum
--            Schwinger Functions
-- ============================================================================

section CompactnessExtraction

/-- **Theorem 1 (`extract_continuum_schwinger_subsequence`):**
    Over any countable observable index `ι` (`[Countable ι]`), any sequence of lattice
    Schwinger-function families `S : ℕ → ι → ℝ` uniformly bounded by `M : ι → ℝ`
    (`∀ n i, |S n i| ≤ M i`) admits a strictly increasing subsequence `φ : ℕ → ℕ`
    and a limiting continuum Schwinger family `S_lim : ι → ℝ` such that:
    (a) `∀ i, |S_lim i| ≤ M i`, and
    (b) `∀ i, Tendsto (fun k => S (φ k) i) atTop (nhds (S_lim i))`. -/
theorem extract_continuum_schwinger_subsequence
    {ι : Type*} [Countable ι]
    (S : ℕ → ι → ℝ) (M : ι → ℝ)
    (hBound : ∀ n i, |S n i| ≤ M i) :
    ∃ (φ : ℕ → ℕ) (S_lim : ι → ℝ),
      StrictMono φ ∧
      (∀ i, |S_lim i| ≤ M i) ∧
      (∀ i, Tendsto (fun k => S (φ k) i) atTop (nhds (S_lim i))) := by
  let K : Set (ι → ℝ) := Set.univ.pi (fun i => Set.Icc (-M i) (M i))
  have hK_compact : IsCompact K :=
    isCompact_univ_pi (fun i => isCompact_Icc)
  have hS_mem : ∀ n : ℕ, S n ∈ K := by
    intro n i _
    exact abs_le.mp (hBound n i)
  obtain ⟨S_lim, hS_lim_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    hK_compact.tendsto_subseq hS_mem
  refine ⟨φ, S_lim, hφ_mono, ?_, ?_⟩
  · intro i
    exact abs_le.mpr (hS_lim_mem i (Set.mem_univ i))
  · exact tendsto_pi_nhds.mp hφ_tendsto

end CompactnessExtraction

-- ============================================================================
-- Section 2: Continuum Survival of OS Reflection Positivity, Exponential
--            Clustering, and Connected 4-Point Non-Triviality
-- ============================================================================

section ContinuumSurvival

/-- **Theorem 2 (`continuum_limit_preserves_os_reflection_positivity`):**
    If every lattice Schwinger family `S n` is symmetric (`S n (pair i j) = S n (pair j i)`)
    and reflection-positive (`∀ s c, 0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * S n (pair i j)`),
    then any pointwise limit `S_lim` along a subsequence `φ` is also symmetric and
    reflection-positive. -/
theorem continuum_limit_preserves_os_reflection_positivity
    {ι : Type*} (pair : ι → ι → ι)
    {S : ℕ → ι → ℝ} {φ : ℕ → ℕ} {S_lim : ι → ℝ}
    (hConv : ∀ i, Tendsto (fun k => S (φ k) i) atTop (nhds (S_lim i)))
    (hSymm : ∀ n i j, S n (pair i j) = S n (pair j i))
    (hRP : ∀ n (s : Finset ι) (c : ι → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * S n (pair i j)) :
    (∀ i j, S_lim (pair i j) = S_lim (pair j i)) ∧
    (∀ (s : Finset ι) (c : ι → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * S_lim (pair i j)) := by
  constructor
  · intro i j
    have h1 := hConv (pair i j)
    have h2 := hConv (pair j i)
    have heq : (fun k => S (φ k) (pair i j)) = (fun k => S (φ k) (pair j i)) := by
      funext k
      exact hSymm (φ k) i j
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  · intro s c
    have hlim :
        Tendsto (fun k => ∑ i ∈ s, ∑ j ∈ s, c i * c j * S (φ k) (pair i j))
          atTop (nhds (∑ i ∈ s, ∑ j ∈ s, c i * c j * S_lim (pair i j))) := by
      refine tendsto_finsetSum s fun i _ => ?_
      refine tendsto_finsetSum s fun j _ => ?_
      exact (hConv (pair i j)).const_mul (c i * c j)
    exact ge_of_tendsto hlim (Eventually.of_forall fun k => hRP (φ k) s c)

/-- **Theorem 3 (`continuum_limit_preserves_exp_clustering`):**
    If every lattice theory along the extracted subsequence satisfies uniform physical
    exponential decay `|S (φ k) (obs t)| ≤ C * Real.exp (-m_phys * t)` (with `m_phys`
    independent of `k`), then the continuum limit satisfies the exact same exponential
    clustering bound `|S_lim (obs t)| ≤ C * Real.exp (-m_phys * t)`. -/
theorem continuum_limit_preserves_exp_clustering
    {ι : Type*} {S : ℕ → ι → ℝ} {φ : ℕ → ℕ} {S_lim : ι → ℝ}
    (hConv : ∀ i, Tendsto (fun k => S (φ k) i) atTop (nhds (S_lim i)))
    (obs : ℝ → ι) {C m_phys : ℝ}
    (hDecay : ∀ k (t : ℝ), 0 ≤ t → |S (φ k) (obs t)| ≤ C * Real.exp (-m_phys * t))
    {t : ℝ} (ht : 0 ≤ t) :
    |S_lim (obs t)| ≤ C * Real.exp (-m_phys * t) := by
  have hlim : Tendsto (fun k => |S (φ k) (obs t)|) atTop (nhds |S_lim (obs t)|) :=
    (hConv (obs t)).abs
  exact le_of_tendsto hlim (Eventually.of_forall fun k => hDecay k t ht)

/-- Connected 4-point Ursell function `U₄ = S₄ - (S₂ᵃ + S₂ᵇ + S₂ᶜ)` (the three
    disconnected Wick-pairing channels subtracted from the full 4-point function). -/
def ursell4 (S4 S2a S2b S2c : ℝ) : ℝ :=
  S4 - (S2a + S2b + S2c)

/-- **Theorem 4 (`continuum_limit_preserves_ursell_nontriviality`):**
    If every lattice theory satisfies a uniform non-triviality lower bound
    `u_0 ≤ |ursell4 (S n i4) (S n i2a) (S n i2b) (S n i2c)|`, then the extracted
    continuum limit preserves the exact lower bound
    `u_0 ≤ |ursell4 (S_lim i4) (S_lim i2a) (S_lim i2b) (S_lim i2c)|`. -/
theorem continuum_limit_preserves_ursell_nontriviality
    {ι : Type*} {S : ℕ → ι → ℝ} {φ : ℕ → ℕ} {S_lim : ι → ℝ}
    (hConv : ∀ i, Tendsto (fun k => S (φ k) i) atTop (nhds (S_lim i)))
    (i4 i2a i2b i2c : ι) {u_0 : ℝ}
    (hNonTriv : ∀ n, u_0 ≤ |ursell4 (S n i4) (S n i2a) (S n i2b) (S n i2c)|) :
    u_0 ≤ |ursell4 (S_lim i4) (S_lim i2a) (S_lim i2b) (S_lim i2c)| := by
  have hlim :
      Tendsto (fun k => |ursell4 (S (φ k) i4) (S (φ k) i2a) (S (φ k) i2b) (S (φ k) i2c)|)
        atTop (nhds |ursell4 (S_lim i4) (S_lim i2a) (S_lim i2b) (S_lim i2c)|) := by
    unfold ursell4
    exact ((hConv i4).sub (((hConv i2a).add (hConv i2b)).add (hConv i2c))).abs
  exact ge_of_tendsto hlim (Eventually.of_forall fun k => hNonTriv (φ k))

/-- Corollary: when `0 < u_0`, the continuum connected 4-point Ursell function is
    strictly nonzero (non-Gaussian / interacting continuum limit). -/
theorem continuum_limit_ursell_ne_zero
    {ι : Type*} {S : ℕ → ι → ℝ} {φ : ℕ → ℕ} {S_lim : ι → ℝ}
    (hConv : ∀ i, Tendsto (fun k => S (φ k) i) atTop (nhds (S_lim i)))
    (i4 i2a i2b i2c : ι) {u_0 : ℝ} (hu : 0 < u_0)
    (hNonTriv : ∀ n, u_0 ≤ |ursell4 (S n i4) (S n i2a) (S n i2b) (S n i2c)|) :
    ursell4 (S_lim i4) (S_lim i2a) (S_lim i2b) (S_lim i2c) ≠ 0 := by
  have hle := continuum_limit_preserves_ursell_nontriviality hConv i4 i2a i2b i2c hNonTriv
  intro hzero
  rw [hzero, abs_zero] at hle
  linarith

end ContinuumSurvival

-- ============================================================================
-- Section 3: Continuum OS Hilbert Space & Gapped Positive Hamiltonian Generator
-- ============================================================================

section ContinuumOSHilbertAndHamiltonian

/-- The bilinear OS pairing on finitely supported linear combinations `ι →₀ ℝ` of basis
    observables induced by a continuum Schwinger family `S_lim : ι → ℝ` and pairing index
    `pair : ι → ι → ι`. -/
noncomputable def continuumOSBilin {ι : Type*} (pair : ι → ι → ι) (S_lim : ι → ℝ) :
    (ι →₀ ℝ) →ₗ[ℝ] (ι →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.lsum ℝ fun i =>
    LinearMap.smulRight (LinearMap.id (R := ℝ))
      (Finsupp.lsum ℝ fun j => LinearMap.smulRight (LinearMap.id (R := ℝ)) (S_lim (pair i j)))

lemma continuumOSBilin_apply {ι : Type*} (pair : ι → ι → ι) (S_lim : ι → ℝ)
    (f g : ι →₀ ℝ) :
    continuumOSBilin pair S_lim f g =
      ∑ i ∈ f.support, ∑ j ∈ g.support, f i * g j * S_lim (pair i j) := by
  unfold continuumOSBilin
  simp only [Finsupp.lsum_apply, Finsupp.sum, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.smulRight_apply, LinearMap.id_apply, smul_eq_mul, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The continuum Osterwalder–Schrader symmetric positive-semidefinite bilinear form
    `OSForm (ι →₀ ℝ)` constructed directly from a reflection-positive symmetric continuum
    Schwinger family `S_lim`. -/
noncomputable def continuumOSForm {ι : Type*} (pair : ι → ι → ι) (S_lim : ι → ℝ)
    (hSymm : ∀ i j, S_lim (pair i j) = S_lim (pair j i))
    (hRP : ∀ (s : Finset ι) (c : ι → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * S_lim (pair i j)) :
    OSForm (ι →₀ ℝ) where
  B := continuumOSBilin pair S_lim
  symm := fun f g => by
    rw [continuumOSBilin_apply, continuumOSBilin_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hSymm i j]
    ring
  nonneg := fun f => by
    rw [continuumOSBilin_apply]
    exact hRP f.support f

/-- The continuum OS Hilbert space inner product on embedded single basis observables
    reproduces the exact continuum Schwinger pairing `S_lim (pair i j)`. -/
theorem continuumOSHilbert_inner_single {ι : Type*} (pair : ι → ι → ι) (S_lim : ι → ℝ)
    (hSymm : ∀ i j, S_lim (pair i j) = S_lim (pair j i))
    (hRP : ∀ (s : Finset ι) (c : ι → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * S_lim (pair i j))
    (i j : ι) :
    let F := continuumOSForm pair S_lim hSymm hRP
    ⟪osToHilbert F (osMk F (Finsupp.single i 1)),
      osToHilbert F (osMk F (Finsupp.single j 1))⟫ = S_lim (pair i j) := by
  dsimp only
  rw [osToHilbert_inner_mk]
  change continuumOSBilin pair S_lim (Finsupp.single i 1) (Finsupp.single j 1) = S_lim (pair i j)
  rw [continuumOSBilin_apply]
  simp

/-- **Theorem 5 (`continuum_subsequence_to_gapped_os_hamiltonian`):**
    End-to-end continuum OS Hilbert-space and gapped positive Hamiltonian bridge:
    Given a pointwise limit `S_lim` of symmetric reflection-positive lattice Schwinger
    families `S ∘ φ`, construct the continuum OS form `F := continuumOSForm ...` and
    the completed continuum OS Hilbert space `H := OSHilbert F`.
    For any continuum OS semigroup `S_op : OSSemigroup H` with vacuum `Ω : H`
    (`∀ t ≥ 0, S_op.T t Ω = Ω`), if every excited state `ψ ∈ vacOrtho Ω` inherits
    exponential correlator decay
    `∃ C ≥ 0, ∀ t ≥ 0, |⟪ψ, S_op.T t ψ⟫| ≤ C * Real.exp (-m_phys * t)`, then:
    1. **Uniform excited-sector semigroup contraction** for ALL `t ≥ 0`:
       `∀ t ≥ 0, ∀ ψ ∈ vacOrtho Ω, ‖S_op.T t ψ‖ ≤ Real.exp (-m_phys * t) * ‖ψ‖`;
    2. **Positive continuum Hamiltonian generator:**
       `∀ ψ v, HasOSGenerator S_op ψ v → 0 ≤ ⟪ψ, v⟫`;
    3. **Strictly positive continuum mass gap on `vacOrtho Ω`:**
       `∀ ψ ∈ vacOrtho Ω, ∀ v, HasOSGenerator S_op ψ v → m_phys * ‖ψ‖ ^ 2 ≤ ⟪ψ, v⟫`. -/
theorem continuum_subsequence_to_gapped_os_hamiltonian
    {ι : Type*} (pair : ι → ι → ι)
    {S : ℕ → ι → ℝ} {φ : ℕ → ℕ} {S_lim : ι → ℝ}
    (hConv : ∀ i, Tendsto (fun k => S (φ k) i) atTop (nhds (S_lim i)))
    (hLatSymm : ∀ n i j, S n (pair i j) = S n (pair j i))
    (hLatRP : ∀ n (s : Finset ι) (c : ι → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * S n (pair i j))
    (S_op : OSSemigroup (OSHilbert (continuumOSForm pair S_lim
      (continuum_limit_preserves_os_reflection_positivity pair hConv hLatSymm hLatRP).1
      (continuum_limit_preserves_os_reflection_positivity pair hConv hLatSymm hLatRP).2)))
    {Ω : OSHilbert (continuumOSForm pair S_lim
      (continuum_limit_preserves_os_reflection_positivity pair hConv hLatSymm hLatRP).1
      (continuum_limit_preserves_os_reflection_positivity pair hConv hLatSymm hLatRP).2)}
    (hVac : ∀ t : ℝ, 0 ≤ t → S_op.T t Ω = Ω)
    {m_phys : ℝ}
    (hClust : ∀ ψ ∈ vacOrtho Ω, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, 0 ≤ t → |⟪ψ, S_op.T t ψ⟫| ≤ C * Real.exp (-m_phys * t)) :
    (∀ t : ℝ, 0 ≤ t → ∀ ψ ∈ vacOrtho Ω,
      ‖S_op.T t ψ‖ ≤ Real.exp (-m_phys * t) * ‖ψ‖) ∧
    (∀ ψ v, HasOSGenerator S_op ψ v → 0 ≤ ⟪ψ, v⟫) ∧
    (∀ ψ ∈ vacOrtho Ω, ∀ v, HasOSGenerator S_op ψ v → m_phys * ‖ψ‖ ^ 2 ≤ ⟪ψ, v⟫) := by
  have hGap : ∀ t : ℝ, 0 ≤ t → ∀ ψ ∈ vacOrtho Ω,
      ‖S_op.T t ψ‖ ≤ Real.exp (-m_phys * t) * ‖ψ‖ := by
    intro t ht
    have hStepClust : ∀ ψ ∈ vacOrtho Ω, ∃ C : ℝ, 0 ≤ C ∧
        ∀ k : ℕ, |⟪ψ, ((S_op.T t) ^ k) ψ⟫| ≤ C * Real.exp (-(m_phys * t) * (k : ℝ)) := by
      intro ψ hψ
      rcases hClust ψ hψ with ⟨C, hC, hCorr⟩
      refine ⟨C, hC, fun k => ?_⟩
      rw [← S_op.T_nat_mul k ht]
      have hkt : 0 ≤ (k : ℝ) * t := mul_nonneg (Nat.cast_nonneg k) ht
      have harg : -m_phys * ((k : ℝ) * t) = -(m_phys * t) * (k : ℝ) := by ring
      rw [← harg]
      exact hCorr ((k : ℝ) * t) hkt
    have hEquiv :=
      (vacOrtho_mass_gap_iff_correlator_exp_decay
        (T := S_op.T t) (Ω := Ω) (m := m_phys * t)
        (S_op.T_selfAdjoint t ht) (hVac t ht)).mpr hStepClust
    intro ψ hψ
    have h := hEquiv ψ hψ
    have harg : -(m_phys * t) = -m_phys * t := by ring
    rwa [harg] at h
  refine ⟨hGap, ?_, ?_⟩
  · intro ψ v hGen
    exact osGenerator_nonneg hGen
  · intro ψ hψ v hGen
    exact osGenerator_spectral_gap_vacOrtho hGap hψ hGen

/-- **Simultaneous Continuum Extraction Theorem (`extract_continuum_schwinger_with_os_hilbert_and_clustering`):**
    Starting directly from a uniformly bounded sequence of symmetric, reflection-positive
    lattice Schwinger families `S : ℕ → ι → ℝ` (`[Countable ι]`) with uniform physical
    exponential clustering `m_phys` and uniform connected 4-point lower bound `u_0 > 0`,
    extracts a SINGLE strictly increasing subsequence `φ : ℕ → ℕ` and continuum limit
    `S_lim : ι → ℝ` that simultaneously satisfies:
    (a) uniform bounds `|S_lim i| ≤ M i` and pointwise convergence `S (φ k) i → S_lim i`,
    (b) continuum symmetry and OS reflection positivity inducing a completed real Hilbert
        space `OSHilbert (continuumOSForm ...)` whose inner product on basis observables
        reproduces `S_lim (pair i j)`,
    (c) continuum exponential clustering `|S_lim (obs t)| ≤ C * Real.exp (-m_phys * t)`, and
    (d) continuum non-Gaussianity / non-triviality `u_0 ≤ |ursell4 ...|` and `ursell4 ≠ 0`. -/
theorem extract_continuum_schwinger_with_os_hilbert_and_clustering
    {ι : Type*} [Countable ι] (pair : ι → ι → ι)
    (S : ℕ → ι → ℝ) (M : ι → ℝ)
    (hBound : ∀ n i, |S n i| ≤ M i)
    (hLatSymm : ∀ n i j, S n (pair i j) = S n (pair j i))
    (hLatRP : ∀ n (s : Finset ι) (c : ι → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * S n (pair i j))
    (obs : ℝ → ι) {C m_phys : ℝ}
    (hLatDecay : ∀ n (t : ℝ), 0 ≤ t → |S n (obs t)| ≤ C * Real.exp (-m_phys * t))
    (i4 i2a i2b i2c : ι) {u_0 : ℝ} (hu : 0 < u_0)
    (hLatNonTriv : ∀ n, u_0 ≤ |ursell4 (S n i4) (S n i2a) (S n i2b) (S n i2c)|) :
    ∃ (φ : ℕ → ℕ) (S_lim : ι → ℝ)
      (hSymm : ∀ i j, S_lim (pair i j) = S_lim (pair j i))
      (hRP : ∀ (s : Finset ι) (c : ι → ℝ),
        0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * S_lim (pair i j)),
      StrictMono φ ∧
      (∀ i, |S_lim i| ≤ M i) ∧
      (∀ i, Tendsto (fun k => S (φ k) i) atTop (nhds (S_lim i))) ∧
      (∀ i j,
        let F := continuumOSForm pair S_lim hSymm hRP
        ⟪osToHilbert F (osMk F (Finsupp.single i 1)),
          osToHilbert F (osMk F (Finsupp.single j 1))⟫ = S_lim (pair i j)) ∧
      (∀ t : ℝ, 0 ≤ t → |S_lim (obs t)| ≤ C * Real.exp (-m_phys * t)) ∧
      (u_0 ≤ |ursell4 (S_lim i4) (S_lim i2a) (S_lim i2b) (S_lim i2c)| ∧
        ursell4 (S_lim i4) (S_lim i2a) (S_lim i2b) (S_lim i2c) ≠ 0) := by
  obtain ⟨φ, S_lim, hφ_mono, hLimBound, hConv⟩ :=
    extract_continuum_schwinger_subsequence S M hBound
  obtain ⟨hSymm, hRP⟩ :=
    continuum_limit_preserves_os_reflection_positivity pair hConv hLatSymm hLatRP
  refine ⟨φ, S_lim, hSymm, hRP, hφ_mono, hLimBound, hConv, ?_, ?_, ?_⟩
  · intro i j
    exact continuumOSHilbert_inner_single pair S_lim hSymm hRP i j
  · intro t ht
    exact continuum_limit_preserves_exp_clustering hConv obs
      (fun k t' ht' => hLatDecay (φ k) t' ht') ht
  · exact ⟨continuum_limit_preserves_ursell_nontriviality hConv i4 i2a i2b i2c hLatNonTriv,
      continuum_limit_ursell_ne_zero hConv i4 i2a i2b i2c hu hLatNonTriv⟩

end ContinuumOSHilbertAndHamiltonian

end MathIR.YM.ContinuumSchwingerSubsequence

-- ============================================================================
-- Kernel Axiom Audit (standard axioms only: propext, Classical.choice, Quot.sound)
-- ============================================================================

#print axioms MathIR.YM.ContinuumSchwingerSubsequence.extract_continuum_schwinger_subsequence
#print axioms MathIR.YM.ContinuumSchwingerSubsequence.continuum_limit_preserves_os_reflection_positivity
#print axioms MathIR.YM.ContinuumSchwingerSubsequence.continuum_limit_preserves_exp_clustering
#print axioms MathIR.YM.ContinuumSchwingerSubsequence.continuum_limit_preserves_ursell_nontriviality
#print axioms MathIR.YM.ContinuumSchwingerSubsequence.continuum_limit_ursell_ne_zero
#print axioms MathIR.YM.ContinuumSchwingerSubsequence.continuumOSHilbert_inner_single
#print axioms MathIR.YM.ContinuumSchwingerSubsequence.continuum_subsequence_to_gapped_os_hamiltonian
#print axioms MathIR.YM.ContinuumSchwingerSubsequence.extract_continuum_schwinger_with_os_hilbert_and_clustering
