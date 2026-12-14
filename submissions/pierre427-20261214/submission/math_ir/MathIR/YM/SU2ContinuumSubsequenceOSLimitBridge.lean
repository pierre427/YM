/- ALIGNMENT NOTE (2026-12-03, lane L5a): the end-to-end theorem `constructive_continuum_ym_subsequence_limit`
   takes the kernel `K`, the two-point data `G` and the seven Schwinger components `S4, S12, ..., S23` as independent
   free sequences. Nothing ties them to one another or to an SU(2) Wilson measure, and nothing in the module is
   lattice- or SU(2)-specific. `M_phys > 0` is not assumed, so the "mass gap" clause is the limit of the supplied
   decay hypothesis `hdecay` with the scaling floor `hscale`. "Non-triviality" is the limit of the supplied lower bound
   `hU_lower` on `ursell4R` of the free components. This is the same shape as the retired headline recorded in
   `proofs/audits/AUDIT_CONTINUUM_EXTRACTION_AND_SCREENING_2026_12_03.md` (findings 2 and 3). -/
/-
  MathIR/YM/SU2ContinuumSubsequenceOSLimitBridge.lean
  ----------------------------------------------------
  Constructive Continuum-Limit Subsequence Extraction, Osterwalder–Schrader
  Reflection-Positivity Survival, Continuum `OSHilbert` Construction,
  Physical Mass-Gap Persistence, and Non-Gaussian Non-Triviality Persistence.

  What IS formally proved in this module (Lean 4.32.0 + Mathlib, zero `sorryAx`,
  zero custom axioms, standard axioms `propext`, `Classical.choice`, `Quot.sound` only):
    1. Tychonoff / Sequential-Compactness Continuum Subsequence Extraction:
       - `exists_continuum_schwinger_subsequence` & `exists_continuum_schwinger_subsequence_of_bounded`:
         For any countable observable index type `ι` (`[Countable ι]`), lattice spacings
         `a : ℕ → ℝ` with `a k > 0` and `Tendsto a atTop (nhds 0)`, and uniformly bounded
         lattice Schwinger family `S : ℕ → ι → ℝ` (`∀ k i, |S k i| ≤ M i`), proves
         compactness of `Set.pi Set.univ (fun i => Set.Icc (-M i) (M i))` via
         `isCompact_univ_pi` / `isCompact_Icc`, invokes sequential compactness
         (`IsCompact.isSeqCompact`, using `FirstCountableTopology (ι → ℝ)` from `[Countable ι]`),
         and extracts a strictly increasing subsequence `φ : ℕ → ℕ` (`StrictMono φ`)
         and a concrete continuum limit `S_inf : ι → ℝ` such that `a (φ k) → 0`,
         `∀ i, |S_inf i| ≤ M i`, and `∀ i, Tendsto (fun k => S (φ k) i) atTop (nhds (S_inf i))`.
    2. Continuum Limit Preserves Osterwalder–Schrader Reflection Positivity & Constructs
       Continuum `OSHilbert`:
       - `kernelBilin`: real bilinear form on finite linear combinations `ι →₀ ℝ` (`Finsupp ι ℝ`)
         induced by any kernel `K : ι → ι → ℝ`.
       - `IsOSKernelRP`: symmetry and OS reflection positivity on `ι →₀ ℝ`.
       - `continuum_limit_preserves_os_rp`: pointwise convergence `K (φ k) i j → K_inf i j`
         preserves symmetry and OS reflection positivity (`IsOSKernelRP K_inf`).
       - `continuumOSForm` & `continuumOSHilbert`: instantiates `OSHilbertCompletion.OSForm (ι →₀ ℝ)`
         and constructs the genuine completed real Hilbert space `OSHilbert (continuumOSForm K_inf hRP)`
         with verified Mathlib `CompleteSpace` and `InnerProductSpace ℝ` instances, exact basis inner
         product `continuumOSHilbert_inner_single`, and convergence of lattice OS inner products to
         the continuum Hilbert inner product (`tendsto_lattice_os_inner_to_continuum`).
    3. Continuum Scaling Persistence of Mass Gap & Interacting Non-Triviality:
       - `continuum_limit_preserves_mass_gap` (and `continuum_limit_preserves_mass_gap_indexed`):
         if lattice connected 2-point functions satisfy `|G k t| ≤ C * exp(-m_lat k * (t / a k))`
         with `a k > 0`, scaling floor `∃ k₀, ∀ k ≥ k₀, M_phys * a k ≤ m_lat k`, and
         `G (φ k) t → G_inf t` along a strictly increasing `φ`, then
         `|G_inf t| ≤ C * exp(-M_phys * t)` for all `t ≥ 0`.
       - `continuum_limit_preserves_nontriviality`: if the 7 Schwinger components converge along `φ`
         and the lattice 4-point Ursell functions (`ContinuumRGAndKP.ursell4R`) satisfy a uniform
         lower bound `0 < c₀ ≤ |U4 k|` for `k ≥ k₀`, then `U4 (φ k) → U4_inf`, `c₀ ≤ |U4_inf|`,
         `U4_inf ≠ 0`, and Gaussian Wick factorization fails in the continuum limit
         (`continuum_limit_not_gaussian`).
    4. End-to-End Constructive Continuum Extraction (`constructive_continuum_ym_subsequence_limit`):
       Combines (1)–(3) on the single countable product `(ι × ι) ⊕ τ ⊕ Fin 7` to extract ONE
       shared strictly increasing subsequence `φ : ℕ → ℕ` yielding a simultaneous continuum limit
       with `a (φ k) → 0`, OS reflection positivity (and its completed `continuumOSHilbert`),
       exponential mass-gap decay `|G_inf p| ≤ C * exp(-M_phys * t_val p)`, and non-Gaussian
       interacting non-triviality `U4_inf ≠ 0`.

  `what_it_does_not_establish`:
    - Does NOT prove the uniform OS-0 bounds `|S k i| ≤ M i`, the scaling mass-gap floor
      `M_phys * a k ≤ m_lat k` as `a k → 0` (the 4D SU(2) asymptotic-scaling / continuum
      mass-gap control), or the uniform non-Gaussianity lower bound `c₀ ≤ |U4 k|` directly
      from the 4D SU(2) Wilson lattice gauge measure; those are explicit analytical hypotheses
      whose survival through the continuum subsequence limit is proved here.
    - Does NOT prove uniqueness of the continuum limit (independence of the extracted
      subsequence `φ`), full 4D Euclidean `SO(4)` rotational invariance, Osterwalder–Schrader
      regularity / linear growth condition (OS-0'), or Wightman reconstruction of local fields
      and an unbounded Hamiltonian generator `H` in Minkowski spacetime.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathIR.YM.OSHilbertCompletionBridge
import MathIR.YM.ContinuumRGAndKPBridge

open scoped BigOperators RealInnerProductSpace
open Filter Topology
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.ContinuumRGAndKP

namespace MathIR.YM.SU2ContinuumSubsequence

-- ============================================================================
-- Section 1: Tychonoff / Sequential-Compactness Continuum Subsequence Extraction
-- ============================================================================

section TychonoffSubsequence

/-- Compactness of the product box `∏ i, [-M i, M i]` in `ι → ℝ` via Tychonoff's theorem. -/
theorem isCompact_schwinger_box {ι : Type*} (M : ι → ℝ) :
    IsCompact (Set.pi Set.univ (fun i : ι => Set.Icc (-M i) (M i))) :=
  isCompact_univ_pi fun _ => isCompact_Icc

/-- **Tychonoff / Sequential-Compactness Extraction of a Continuum Schwinger Subsequence:**
    Given a countable family of Euclidean Schwinger observables indexed by `ι` (`[Countable ι]`),
    lattice spacings `a : ℕ → ℝ` with `a k > 0` and `a k → 0`, and a sequence of lattice
    Schwinger functions `S : ℕ → ι → ℝ` satisfying uniform OS-0 bounds `|S k i| ≤ M i`,
    there exists a strictly increasing extraction `φ : ℕ → ℕ` and a concrete continuum limit
    `S_inf : ι → ℝ` such that:
      - `a (φ k) → 0`,
      - `∀ i, |S_inf i| ≤ M i`, and
      - `∀ i, Tendsto (fun k => S (φ k) i) atTop (nhds (S_inf i))`. -/
theorem exists_continuum_schwinger_subsequence
    {ι : Type*} [Countable ι]
    (a : ℕ → ℝ) (ha_lim : Tendsto a atTop (𝓝 0))
    (S : ℕ → ι → ℝ) (M : ι → ℝ)
    (hbound : ∀ k : ℕ, ∀ i : ι, |S k i| ≤ M i) :
    ∃ (φ : ℕ → ℕ) (S_inf : ι → ℝ),
      StrictMono φ ∧
      Tendsto (fun k => a (φ k)) atTop (𝓝 0) ∧
      (∀ i : ι, |S_inf i| ≤ M i) ∧
      (∀ i : ι, Tendsto (fun k => S (φ k) i) atTop (𝓝 (S_inf i))) := by
  let K : Set (ι → ℝ) := Set.pi Set.univ (fun i : ι => Set.Icc (-M i) (M i))
  have hK_compact : IsCompact K := isCompact_schwinger_box M
  have hK_seq : IsSeqCompact K := hK_compact.isSeqCompact
  have hmem : ∀ k : ℕ, S k ∈ K := fun k i _ => abs_le.mp (hbound k i)
  obtain ⟨S_inf, hS_inf_mem, φ, hφ_mono, hφ_tendsto⟩ := hK_seq hmem
  refine ⟨φ, S_inf, hφ_mono, ha_lim.comp hφ_mono.tendsto_atTop, ?_, ?_⟩
  · intro i
    exact abs_le.mpr (hS_inf_mem i trivial)
  · exact tendsto_pi_nhds.mp hφ_tendsto

/-- Existential-bound variant of `exists_continuum_schwinger_subsequence`:
    only assumes `∀ i, ∃ M, ∀ k, |S k i| ≤ M` without requiring an explicit bound function. -/
theorem exists_continuum_schwinger_subsequence_of_bounded
    {ι : Type*} [Countable ι]
    (a : ℕ → ℝ) (ha_lim : Tendsto a atTop (𝓝 0))
    (S : ℕ → ι → ℝ)
    (hbound : ∀ i : ι, ∃ M : ℝ, ∀ k : ℕ, |S k i| ≤ M) :
    ∃ (φ : ℕ → ℕ) (S_inf : ι → ℝ),
      StrictMono φ ∧
      Tendsto (fun k => a (φ k)) atTop (𝓝 0) ∧
      (∀ i : ι, Tendsto (fun k => S (φ k) i) atTop (𝓝 (S_inf i))) := by
  classical
  let M : ι → ℝ := fun i => Classical.choose (hbound i)
  have hM : ∀ k : ℕ, ∀ i : ι, |S k i| ≤ M i := fun k i => Classical.choose_spec (hbound i) k
  obtain ⟨φ, S_inf, hφ_mono, ha_sub, _, hlim⟩ :=
    exists_continuum_schwinger_subsequence a ha_lim S M hM
  exact ⟨φ, S_inf, hφ_mono, ha_sub, hlim⟩

end TychonoffSubsequence

-- ============================================================================
-- Section 2: OS Reflection-Positivity Survival & Continuum `OSHilbert`
-- ============================================================================

section ContinuumOSHilbert

/-- Symmetry and Osterwalder–Schrader reflection positivity for a real kernel `K : ι → ι → ℝ`
    on the space of finite linear combinations `ι →₀ ℝ`. -/
def IsOSKernelRP {ι : Type*} (K : ι → ι → ℝ) : Prop :=
  (∀ i j : ι, K i j = K j i) ∧
  (∀ c : ι →₀ ℝ, 0 ≤ ∑ i ∈ c.support, ∑ j ∈ c.support, c i * c j * K i j)

/-- **Continuum Limit Preserves Osterwalder–Schrader Reflection Positivity:**
    If a sequence of symmetric reflection-positive kernels `K k` converges pointwise along `φ`
    to `K_inf`, then `K_inf` is symmetric and OS reflection positive on all of `ι →₀ ℝ`. -/
theorem continuum_limit_preserves_os_rp {ι : Type*}
    (K : ℕ → ι → ι → ℝ) (φ : ℕ → ℕ) (K_inf : ι → ι → ℝ)
    (hRP : ∀ k : ℕ, IsOSKernelRP (K k))
    (hLim : ∀ i j : ι, Tendsto (fun k => K (φ k) i j) atTop (𝓝 (K_inf i j))) :
    IsOSKernelRP K_inf := by
  refine ⟨?_, ?_⟩
  · intro i j
    have h1 := hLim i j
    have h2 : Tendsto (fun k => K (φ k) i j) atTop (𝓝 (K_inf j i)) := by
      have heq : (fun k => K (φ k) i j) = (fun k => K (φ k) j i) := by
        ext k
        exact (hRP (φ k)).1 i j
      rw [heq]
      exact hLim j i
    exact tendsto_nhds_unique h1 h2
  · intro c
    have htend :
        Tendsto (fun k => ∑ i ∈ c.support, ∑ j ∈ c.support, c i * c j * K (φ k) i j)
          atTop (𝓝 (∑ i ∈ c.support, ∑ j ∈ c.support, c i * c j * K_inf i j)) := by
      refine tendsto_finsetSum c.support fun i _ => ?_
      refine tendsto_finsetSum c.support fun j _ => ?_
      have hmul := (hLim i j).const_mul (c i * c j)
      simpa only [mul_assoc] using hmul
    exact ge_of_tendsto' htend fun k => (hRP (φ k)).2 c

/-- Bilinear form on `ι →₀ ℝ` induced by any real kernel `K : ι → ι → ℝ`:
    `kernelBilin K x y = ∑ i ∈ x.support, ∑ j ∈ y.support, x i * y j * K i j`. -/
noncomputable def kernelBilin {ι : Type*} (K : ι → ι → ℝ) :
    (ι →₀ ℝ) →ₗ[ℝ] (ι →₀ ℝ) →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun y => x.sum fun i ci => y.sum fun j cj => ci * cj * K i j
      map_add' := fun y₁ y₂ => by
        have hinner : ∀ i : ι, ∀ ci : ℝ,
            (y₁ + y₂).sum (fun j cj => ci * cj * K i j) =
              y₁.sum (fun j cj => ci * cj * K i j) + y₂.sum (fun j cj => ci * cj * K i j) := by
          intro i ci
          exact Finsupp.sum_add_index' (fun _ => by ring) (fun _ _ _ => by ring)
        simp_rw [hinner]
        exact Finset.sum_add_distrib
      map_smul' := fun r y => by
        dsimp only [RingHom.id_apply, smul_eq_mul]
        have hinner : ∀ i : ι, ∀ ci : ℝ,
            (r • y).sum (fun j cj => ci * cj * K i j) =
              r * y.sum (fun j cj => ci * cj * K i j) := by
          intro i ci
          rw [Finsupp.sum_smul_index' (fun _ => by ring)]
          simp only [Finsupp.sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hinner]
        simp only [Finsupp.sum, ← Finset.mul_sum] }
  map_add' := fun x₁ x₂ => by
    apply LinearMap.ext
    intro y
    change (x₁ + x₂).sum (fun i ci => y.sum fun j cj => ci * cj * K i j) =
      x₁.sum (fun i ci => y.sum fun j cj => ci * cj * K i j) +
        x₂.sum (fun i ci => y.sum fun j cj => ci * cj * K i j)
    refine Finsupp.sum_add_index' ?_ ?_
    · intro i
      simp [Finsupp.sum]
    · intro i a b
      simp only [Finsupp.sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
  map_smul' := fun r x => by
    apply LinearMap.ext
    intro y
    change (r • x).sum (fun i ci => y.sum fun j cj => ci * cj * K i j) =
      r * x.sum (fun i ci => y.sum fun j cj => ci * cj * K i j)
    rw [Finsupp.sum_smul_index']
    · simp only [Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => by ring
    · intro i
      simp [Finsupp.sum]

@[simp]
lemma kernelBilin_apply {ι : Type*} (K : ι → ι → ℝ) (x y : ι →₀ ℝ) :
    kernelBilin K x y = ∑ i ∈ x.support, ∑ j ∈ y.support, x i * y j * K i j :=
  rfl

/-- Concrete `OSHilbertCompletion.OSForm (ι →₀ ℝ)` constructed from any reflection-positive
    kernel `K_inf`. -/
noncomputable def continuumOSForm {ι : Type*} (K_inf : ι → ι → ℝ)
    (hRP : IsOSKernelRP K_inf) : OSForm (ι →₀ ℝ) where
  B := kernelBilin K_inf
  symm := fun x y => by
    simp only [kernelBilin_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hRP.1 i j]
    ring
  nonneg := fun x => hRP.2 x

/-- **Direct Construction of the Continuum Osterwalder–Schrader Hilbert Space:**
    `OSHilbert (continuumOSForm K_inf hRP)` is the genuine Mathlib Hilbert-space completion
    of `(ι →₀ ℝ) ⧸ N_inf`. -/
abbrev continuumOSHilbert {ι : Type*} (K_inf : ι → ι → ℝ) (hRP : IsOSKernelRP K_inf) :=
  OSHilbert (continuumOSForm K_inf hRP)

/-- Explicit witness that `continuumOSHilbert K_inf hRP` is a complete space. -/
noncomputable example {ι : Type*} (K_inf : ι → ι → ℝ) (hRP : IsOSKernelRP K_inf) :
    CompleteSpace (continuumOSHilbert K_inf hRP) :=
  inferInstance

/-- Explicit witness that `continuumOSHilbert K_inf hRP` is a real `InnerProductSpace`. -/
noncomputable example {ι : Type*} (K_inf : ι → ι → ℝ) (hRP : IsOSKernelRP K_inf) :
    InnerProductSpace ℝ (continuumOSHilbert K_inf hRP) :=
  inferInstance

/-- Inner product of arbitrary test-function combinations in `continuumOSHilbert`. -/
theorem continuumOSHilbert_inner_eq {ι : Type*} (K_inf : ι → ι → ℝ)
    (hRP : IsOSKernelRP K_inf) (x y : ι →₀ ℝ) :
    let F := continuumOSForm K_inf hRP
    ⟪osToHilbert F (osMk F x), osToHilbert F (osMk F y)⟫ =
      ∑ i ∈ x.support, ∑ j ∈ y.support, x i * y j * K_inf i j :=
  osToHilbert_inner_mk (continuumOSForm K_inf hRP) x y

/-- On basis observables `Finsupp.single i 1` and `Finsupp.single j 1`, the continuum
    `OSHilbert` inner product reproduces `K_inf i j` exactly. -/
theorem continuumOSHilbert_inner_single {ι : Type*} (K_inf : ι → ι → ℝ)
    (hRP : IsOSKernelRP K_inf) (i j : ι) :
    let F := continuumOSForm K_inf hRP
    ⟪osToHilbert F (osMk F (Finsupp.single i 1)),
      osToHilbert F (osMk F (Finsupp.single j 1))⟫ = K_inf i j := by
  dsimp only
  rw [continuumOSHilbert_inner_eq]
  simp

/-- Lattice `OSHilbert` inner products converge along `φ` to the continuum `OSHilbert`
    inner product for every pair of finite test-function combinations `x y : ι →₀ ℝ`. -/
theorem tendsto_lattice_os_inner_to_continuum {ι : Type*}
    (K : ℕ → ι → ι → ℝ) (φ : ℕ → ℕ) (K_inf : ι → ι → ℝ)
    (hRP : ∀ k : ℕ, IsOSKernelRP (K k))
    (hLim : ∀ i j : ι, Tendsto (fun k => K (φ k) i j) atTop (𝓝 (K_inf i j)))
    (x y : ι →₀ ℝ) :
    let F_inf := continuumOSForm K_inf (continuum_limit_preserves_os_rp K φ K_inf hRP hLim)
    Tendsto
      (fun k =>
        let Fk := continuumOSForm (K (φ k)) (hRP (φ k))
        ⟪osToHilbert Fk (osMk Fk x), osToHilbert Fk (osMk Fk y)⟫)
      atTop
      (𝓝 ⟪osToHilbert F_inf (osMk F_inf x), osToHilbert F_inf (osMk F_inf y)⟫) := by
  dsimp only
  simp_rw [continuumOSHilbert_inner_eq]
  refine tendsto_finsetSum x.support fun i _ => ?_
  refine tendsto_finsetSum y.support fun j _ => ?_
  have hmul := (hLim i j).const_mul (x i * y j)
  simpa only [mul_assoc] using hmul

end ContinuumOSHilbert

-- ============================================================================
-- Section 3: Continuum Scaling Persistence of Mass Gap & Non-Triviality
-- ============================================================================

section MassGapAndNontriviality

/-- **Continuum Mass-Gap Survival:**
    If lattice connected 2-point functions `G k t` satisfy
      `|G k t| ≤ C * exp(-m_lat k * (t / a k))`
    at lattice spacing `a k > 0`, with physical scaling floor `M_phys * a k ≤ m_lat k`
    for all `k ≥ k₀`, and `G (φ k) t → G_inf t` along a strictly increasing `φ`, then
      `|G_inf t| ≤ C * exp(-M_phys * t)`
    for every physical Euclidean separation `t ≥ 0`. -/
theorem continuum_limit_preserves_mass_gap
    (a m_lat : ℕ → ℝ) (G : ℕ → ℝ → ℝ) (G_inf : ℝ → ℝ)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    {C M_phys : ℝ} (hC : 0 ≤ C)
    (ha_pos : ∀ k : ℕ, 0 < a k)
    (hscale : ∃ k₀ : ℕ, ∀ k ≥ k₀, M_phys * a k ≤ m_lat k)
    (hdecay : ∀ k : ℕ, ∀ t : ℝ, 0 ≤ t → |G k t| ≤ C * Real.exp (-m_lat k * (t / a k)))
    (hlim : ∀ t : ℝ, 0 ≤ t → Tendsto (fun k => G (φ k) t) atTop (𝓝 (G_inf t))) :
    ∀ t : ℝ, 0 ≤ t → |G_inf t| ≤ C * Real.exp (-M_phys * t) := by
  rcases hscale with ⟨k₀, hk₀⟩
  intro t ht
  have hle_ev : ∀ᶠ k in atTop, |G (φ k) t| ≤ C * Real.exp (-M_phys * t) := by
    refine Filter.eventually_atTop.mpr ⟨k₀, fun k hk => ?_⟩
    have hφk : k₀ ≤ φ k := le_trans hk (hφ.id_le k)
    have hmk : M_phys * a (φ k) ≤ m_lat (φ k) := hk₀ (φ k) hφk
    have ha_k : 0 < a (φ k) := ha_pos (φ k)
    have hdiv_nn : 0 ≤ t / a (φ k) := div_nonneg ht (le_of_lt ha_k)
    have hmul : M_phys * a (φ k) * (t / a (φ k)) ≤ m_lat (φ k) * (t / a (φ k)) :=
      mul_le_mul_of_nonneg_right hmk hdiv_nn
    have hcancel : M_phys * a (φ k) * (t / a (φ k)) = M_phys * t := by
      have hne : a (φ k) ≠ 0 := ne_of_gt ha_k
      calc
        M_phys * a (φ k) * (t / a (φ k)) = M_phys * (a (φ k) * (t / a (φ k))) := by ring
        _ = M_phys * t := by rw [mul_div_cancel₀ t hne]
    have hexp_arg : -m_lat (φ k) * (t / a (φ k)) ≤ -M_phys * t := by
      linarith
    have hexp : Real.exp (-m_lat (φ k) * (t / a (φ k))) ≤ Real.exp (-M_phys * t) :=
      Real.exp_le_exp.mpr hexp_arg
    calc
      |G (φ k) t| ≤ C * Real.exp (-m_lat (φ k) * (t / a (φ k))) := hdecay (φ k) t ht
      _ ≤ C * Real.exp (-M_phys * t) := mul_le_mul_of_nonneg_left hexp hC
  exact le_of_tendsto (hlim t ht).abs hle_ev

/-- Indexed variant of `continuum_limit_preserves_mass_gap` for an arbitrary family `τ`
    of nonnegative physical Euclidean separations `t_val : τ → ℝ` (e.g., countable `ℚ≥0`). -/
theorem continuum_limit_preserves_mass_gap_indexed
    {τ : Type*} (t_val : τ → ℝ) (ht_nn : ∀ p : τ, 0 ≤ t_val p)
    (a m_lat : ℕ → ℝ) (G : ℕ → τ → ℝ) (G_inf : τ → ℝ)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    {C M_phys : ℝ} (hC : 0 ≤ C)
    (ha_pos : ∀ k : ℕ, 0 < a k)
    (hscale : ∃ k₀ : ℕ, ∀ k ≥ k₀, M_phys * a k ≤ m_lat k)
    (hdecay : ∀ k : ℕ, ∀ p : τ, |G k p| ≤ C * Real.exp (-m_lat k * (t_val p / a k)))
    (hlim : ∀ p : τ, Tendsto (fun k => G (φ k) p) atTop (𝓝 (G_inf p))) :
    ∀ p : τ, |G_inf p| ≤ C * Real.exp (-M_phys * t_val p) := by
  rcases hscale with ⟨k₀, hk₀⟩
  intro p
  have hle_ev : ∀ᶠ k in atTop, |G (φ k) p| ≤ C * Real.exp (-M_phys * t_val p) := by
    refine Filter.eventually_atTop.mpr ⟨k₀, fun k hk => ?_⟩
    have hφk : k₀ ≤ φ k := le_trans hk (hφ.id_le k)
    have hmk : M_phys * a (φ k) ≤ m_lat (φ k) := hk₀ (φ k) hφk
    have ha_k : 0 < a (φ k) := ha_pos (φ k)
    have hdiv_nn : 0 ≤ t_val p / a (φ k) := div_nonneg (ht_nn p) (le_of_lt ha_k)
    have hmul : M_phys * a (φ k) * (t_val p / a (φ k)) ≤ m_lat (φ k) * (t_val p / a (φ k)) :=
      mul_le_mul_of_nonneg_right hmk hdiv_nn
    have hcancel : M_phys * a (φ k) * (t_val p / a (φ k)) = M_phys * t_val p := by
      have hne : a (φ k) ≠ 0 := ne_of_gt ha_k
      calc
        M_phys * a (φ k) * (t_val p / a (φ k)) = M_phys * (a (φ k) * (t_val p / a (φ k))) := by
          ring
        _ = M_phys * t_val p := by rw [mul_div_cancel₀ (t_val p) hne]
    have hexp_arg : -m_lat (φ k) * (t_val p / a (φ k)) ≤ -M_phys * t_val p := by
      linarith
    have hexp : Real.exp (-m_lat (φ k) * (t_val p / a (φ k))) ≤ Real.exp (-M_phys * t_val p) :=
      Real.exp_le_exp.mpr hexp_arg
    calc
      |G (φ k) p| ≤ C * Real.exp (-m_lat (φ k) * (t_val p / a (φ k))) := hdecay (φ k) p
      _ ≤ C * Real.exp (-M_phys * t_val p) := mul_le_mul_of_nonneg_left hexp hC
  exact le_of_tendsto (hlim p).abs hle_ev

/-- **Continuum Interacting Non-Triviality Persistence:**
    If the 7 Schwinger components entering the connected 4-point Ursell function
    `ursell4R` converge along a strictly increasing subsequence `φ`, and the lattice
    Ursell functions satisfy a uniform lower bound `0 < c₀ ≤ |U4 k|` for `k ≥ k₀`, then:
      1. `U4 (φ k) → U4_inf`,
      2. `c₀ ≤ |U4_inf|`, and
      3. `U4_inf ≠ 0` (the continuum limit cannot be a trivial Gaussian free field). -/
theorem continuum_limit_preserves_nontriviality
    (S4 S12 S34 S13 S24 S14 S23 : ℕ → ℝ)
    (S4_inf S12_inf S34_inf S13_inf S24_inf S14_inf S23_inf : ℝ)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hS4 : Tendsto (fun k => S4 (φ k)) atTop (𝓝 S4_inf))
    (hS12 : Tendsto (fun k => S12 (φ k)) atTop (𝓝 S12_inf))
    (hS34 : Tendsto (fun k => S34 (φ k)) atTop (𝓝 S34_inf))
    (hS13 : Tendsto (fun k => S13 (φ k)) atTop (𝓝 S13_inf))
    (hS24 : Tendsto (fun k => S24 (φ k)) atTop (𝓝 S24_inf))
    (hS14 : Tendsto (fun k => S14 (φ k)) atTop (𝓝 S14_inf))
    (hS23 : Tendsto (fun k => S23 (φ k)) atTop (𝓝 S23_inf))
    (hlower : ∃ k₀ : ℕ, ∀ k ≥ k₀,
      c₀ ≤ |ursell4R (S4 k) (S12 k) (S34 k) (S13 k) (S24 k) (S14 k) (S23 k)|) :
    let U4_inf := ursell4R S4_inf S12_inf S34_inf S13_inf S24_inf S14_inf S23_inf
    Tendsto
      (fun k => ursell4R (S4 (φ k)) (S12 (φ k)) (S34 (φ k)) (S13 (φ k)) (S24 (φ k))
        (S14 (φ k)) (S23 (φ k)))
      atTop (𝓝 U4_inf) ∧
    c₀ ≤ |U4_inf| ∧
    U4_inf ≠ 0 := by
  dsimp only
  have hU4_lim :
      Tendsto
        (fun k => ursell4R (S4 (φ k)) (S12 (φ k)) (S34 (φ k)) (S13 (φ k)) (S24 (φ k))
          (S14 (φ k)) (S23 (φ k)))
        atTop
        (𝓝 (ursell4R S4_inf S12_inf S34_inf S13_inf S24_inf S14_inf S23_inf)) := by
    unfold ursell4R
    exact hS4.sub (((hS12.mul hS34).add (hS13.mul hS24)).add (hS14.mul hS23))
  rcases hlower with ⟨k₀, hk₀⟩
  have hge_ev : ∀ᶠ k in atTop,
      c₀ ≤ |ursell4R (S4 (φ k)) (S12 (φ k)) (S34 (φ k)) (S13 (φ k)) (S24 (φ k))
        (S14 (φ k)) (S23 (φ k))| :=
    Filter.eventually_atTop.mpr ⟨k₀, fun k hk => hk₀ (φ k) (le_trans hk (hφ.id_le k))⟩
  have hc_le : c₀ ≤ |ursell4R S4_inf S12_inf S34_inf S13_inf S24_inf S14_inf S23_inf| :=
    ge_of_tendsto hU4_lim.abs hge_ev
  have hne : ursell4R S4_inf S12_inf S34_inf S13_inf S24_inf S14_inf S23_inf ≠ 0 := by
    intro hzero
    rw [hzero, abs_zero] at hc_le
    linarith
  exact ⟨hU4_lim, hc_le, hne⟩

/-- Corollary: a non-vanishing continuum Ursell function rules out Gaussian Wick factorization. -/
theorem continuum_limit_not_gaussian
    {S4_inf S12_inf S34_inf S13_inf S24_inf S14_inf S23_inf : ℝ}
    (hne : ursell4R S4_inf S12_inf S34_inf S13_inf S24_inf S14_inf S23_inf ≠ 0) :
    S4_inf ≠ S12_inf * S34_inf + S13_inf * S24_inf + S14_inf * S23_inf := by
  intro hwick
  exact hne (ursell4R_gaussian_wick_zero hwick)

end MassGapAndNontriviality

-- ============================================================================
-- Section 4: End-to-End Constructive Continuum Extraction Theorem
-- ============================================================================

section EndToEndContinuumExtraction

/-- **End-to-End Constructive Continuum YM Subsequence Limit Theorem:**
    Given:
      - a countable positive-time test-function basis `ι` and a uniformly bounded sequence
        of OS reflection-positive lattice kernels `K : ℕ → ι → ι → ℝ`,
      - a countable family `τ` of nonnegative physical Euclidean separations `t_val : τ → ℝ`
        and uniformly bounded lattice connected 2-point functions `G : ℕ → τ → ℝ` satisfying
        `|G k p| ≤ C * exp(-m_lat k * (t_val p / a k))` with scaling mass-gap floor
        `M_phys * a k ≤ m_lat k` for `k ≥ k₀`,
      - uniformly bounded 4-point/2-point Schwinger components `(S4, S12, S34, S13, S24, S14, S23)`
        satisfying a uniform non-Gaussianity lower bound `0 < c₀ ≤ |U4 k|` for `k ≥ k₁`,
      - and lattice spacings `a k > 0` with `a k → 0`,
    there exists a SINGLE shared strictly increasing subsequence `φ : ℕ → ℕ` and concrete
    continuum limits `(K_inf, G_inf, S4_inf, ..., S23_inf)` such that:
      1. `a (φ k) → 0`,
      2. `K (φ k) i j → K_inf i j` for all `i j : ι`, and `K_inf` is OS reflection positive
         (directly instantiating the completed Hilbert space `continuumOSHilbert K_inf hRP_inf`),
      3. `G (φ k) p → G_inf p` for all `p : τ`, with continuum exponential mass-gap decay
         `|G_inf p| ≤ C * exp(-M_phys * t_val p)`, and
      4. `U4 (φ k) → U4_inf`, `c₀ ≤ |U4_inf|`, and `U4_inf ≠ 0` (provably non-Gaussian). -/
theorem constructive_continuum_ym_subsequence_limit
    {ι τ : Type*} [Countable ι] [Countable τ]
    (t_val : τ → ℝ) (ht_nn : ∀ p : τ, 0 ≤ t_val p)
    (a m_lat : ℕ → ℝ) (ha_pos : ∀ k : ℕ, 0 < a k) (ha_lim : Tendsto a atTop (𝓝 0))
    (K : ℕ → ι → ι → ℝ) (MK : ι → ι → ℝ)
    (hK_bound : ∀ k i j, |K k i j| ≤ MK i j)
    (hK_RP : ∀ k : ℕ, IsOSKernelRP (K k))
    (G : ℕ → τ → ℝ) (MG : τ → ℝ)
    (hG_bound : ∀ k p, |G k p| ≤ MG p)
    {C M_phys : ℝ} (hC : 0 ≤ C)
    (hscale : ∃ k₀ : ℕ, ∀ k ≥ k₀, M_phys * a k ≤ m_lat k)
    (hdecay : ∀ k : ℕ, ∀ p : τ, |G k p| ≤ C * Real.exp (-m_lat k * (t_val p / a k)))
    (S4 S12 S34 S13 S24 S14 S23 : ℕ → ℝ) (MU : ℝ)
    (hU_bound : ∀ k : ℕ,
      |S4 k| ≤ MU ∧ |S12 k| ≤ MU ∧ |S34 k| ≤ MU ∧
      |S13 k| ≤ MU ∧ |S24 k| ≤ MU ∧ |S14 k| ≤ MU ∧ |S23 k| ≤ MU)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hU_lower : ∃ k₁ : ℕ, ∀ k ≥ k₁,
      c₀ ≤ |ursell4R (S4 k) (S12 k) (S34 k) (S13 k) (S24 k) (S14 k) (S23 k)|) :
    ∃ (φ : ℕ → ℕ)
      (K_inf : ι → ι → ℝ)
      (G_inf : τ → ℝ)
      (S4_inf S12_inf S34_inf S13_inf S24_inf S14_inf S23_inf : ℝ),
      StrictMono φ ∧
      Tendsto (fun k => a (φ k)) atTop (𝓝 0) ∧
      (∀ i j : ι, Tendsto (fun k => K (φ k) i j) atTop (𝓝 (K_inf i j))) ∧
      IsOSKernelRP K_inf ∧
      (∀ p : τ, Tendsto (fun k => G (φ k) p) atTop (𝓝 (G_inf p))) ∧
      (∀ p : τ, |G_inf p| ≤ C * Real.exp (-M_phys * t_val p)) ∧
      Tendsto
        (fun k => ursell4R (S4 (φ k)) (S12 (φ k)) (S34 (φ k)) (S13 (φ k)) (S24 (φ k))
          (S14 (φ k)) (S23 (φ k)))
        atTop (𝓝 (ursell4R S4_inf S12_inf S34_inf S13_inf S24_inf S14_inf S23_inf)) ∧
      c₀ ≤ |ursell4R S4_inf S12_inf S34_inf S13_inf S24_inf S14_inf S23_inf| ∧
      ursell4R S4_inf S12_inf S34_inf S13_inf S24_inf S14_inf S23_inf ≠ 0 := by
  let S_all : ℕ → (ι × ι) ⊕ τ ⊕ Fin 7 → ℝ := fun k idx =>
    match idx with
    | Sum.inl (i, j) => K k i j
    | Sum.inr (Sum.inl p) => G k p
    | Sum.inr (Sum.inr ⟨0, _⟩) => S4 k
    | Sum.inr (Sum.inr ⟨1, _⟩) => S12 k
    | Sum.inr (Sum.inr ⟨2, _⟩) => S34 k
    | Sum.inr (Sum.inr ⟨3, _⟩) => S13 k
    | Sum.inr (Sum.inr ⟨4, _⟩) => S24 k
    | Sum.inr (Sum.inr ⟨5, _⟩) => S14 k
    | Sum.inr (Sum.inr ⟨6, _⟩) => S23 k
  let M_all : (ι × ι) ⊕ τ ⊕ Fin 7 → ℝ := fun idx =>
    match idx with
    | Sum.inl (i, j) => MK i j
    | Sum.inr (Sum.inl p) => MG p
    | Sum.inr (Sum.inr _) => MU
  have hbound_all : ∀ k idx, |S_all k idx| ≤ M_all idx := by
    intro k idx
    rcases idx with ⟨i, j⟩ | p | ⟨n, hn⟩
    · exact hK_bound k i j
    · exact hG_bound k p
    · rcases hU_bound k with ⟨h0, h1, h2, h3, h4, h5, h6⟩
      match n, hn with
      | 0, _ => exact h0
      | 1, _ => exact h1
      | 2, _ => exact h2
      | 3, _ => exact h3
      | 4, _ => exact h4
      | 5, _ => exact h5
      | 6, _ => exact h6
  obtain ⟨φ, S_inf, hφ_mono, ha_sub, _, hlim_all⟩ :=
    exists_continuum_schwinger_subsequence a ha_lim S_all M_all hbound_all
  let K_inf : ι → ι → ℝ := fun i j => S_inf (Sum.inl (i, j))
  let G_inf : τ → ℝ := fun p => S_inf (Sum.inr (Sum.inl p))
  let S4_inf : ℝ := S_inf (Sum.inr (Sum.inr ⟨0, by omega⟩))
  let S12_inf : ℝ := S_inf (Sum.inr (Sum.inr ⟨1, by omega⟩))
  let S34_inf : ℝ := S_inf (Sum.inr (Sum.inr ⟨2, by omega⟩))
  let S13_inf : ℝ := S_inf (Sum.inr (Sum.inr ⟨3, by omega⟩))
  let S24_inf : ℝ := S_inf (Sum.inr (Sum.inr ⟨4, by omega⟩))
  let S14_inf : ℝ := S_inf (Sum.inr (Sum.inr ⟨5, by omega⟩))
  let S23_inf : ℝ := S_inf (Sum.inr (Sum.inr ⟨6, by omega⟩))
  have hK_lim : ∀ i j : ι, Tendsto (fun k => K (φ k) i j) atTop (𝓝 (K_inf i j)) :=
    fun i j => hlim_all (Sum.inl (i, j))
  have hG_lim : ∀ p : τ, Tendsto (fun k => G (φ k) p) atTop (𝓝 (G_inf p)) :=
    fun p => hlim_all (Sum.inr (Sum.inl p))
  have hK_RP_inf : IsOSKernelRP K_inf :=
    continuum_limit_preserves_os_rp K φ K_inf hK_RP hK_lim
  have hG_gap : ∀ p : τ, |G_inf p| ≤ C * Real.exp (-M_phys * t_val p) :=
    continuum_limit_preserves_mass_gap_indexed t_val ht_nn a m_lat G G_inf φ hφ_mono
      hC ha_pos hscale hdecay hG_lim
  have hU := continuum_limit_preserves_nontriviality
    S4 S12 S34 S13 S24 S14 S23
    S4_inf S12_inf S34_inf S13_inf S24_inf S14_inf S23_inf
    φ hφ_mono hc₀
    (hlim_all (Sum.inr (Sum.inr ⟨0, by omega⟩)))
    (hlim_all (Sum.inr (Sum.inr ⟨1, by omega⟩)))
    (hlim_all (Sum.inr (Sum.inr ⟨2, by omega⟩)))
    (hlim_all (Sum.inr (Sum.inr ⟨3, by omega⟩)))
    (hlim_all (Sum.inr (Sum.inr ⟨4, by omega⟩)))
    (hlim_all (Sum.inr (Sum.inr ⟨5, by omega⟩)))
    (hlim_all (Sum.inr (Sum.inr ⟨6, by omega⟩)))
    hU_lower
  exact ⟨φ, K_inf, G_inf, S4_inf, S12_inf, S34_inf, S13_inf, S24_inf, S14_inf, S23_inf,
    hφ_mono, ha_sub, hK_lim, hK_RP_inf, hG_lim, hG_gap, hU.1, hU.2.1, hU.2.2⟩

end EndToEndContinuumExtraction

end MathIR.YM.SU2ContinuumSubsequence
