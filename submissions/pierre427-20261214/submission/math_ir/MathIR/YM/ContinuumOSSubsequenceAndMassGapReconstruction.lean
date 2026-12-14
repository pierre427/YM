/-
  MathIR/YM/ContinuumOSSubsequenceAndMassGapReconstruction.lean
  -------------------------------------------------------------
  Constructive Continuum-Limit Subsequence Extraction (Priority E),
  Persistence of Reflection Positivity / Non-Triviality / Mass Gap (Priority E),
  and Continuum Osterwalder–Schrader Hilbert Space Reconstruction (Priority F).

  Builds directly on `MathIR.YM.OSHilbertCompletionBridge` (`OSForm`, `OSPreHilbert`,
  `OSHilbert`, `osMk`, `osToHilbert`).

  What IS formally proved in this module (Lean 4.32.0 + Mathlib, zero `sorryAx`,
  zero custom axioms, standard axioms `propext`, `Classical.choice`, `Quot.sound` only):
    1. Constructive Continuum Subsequence Extraction via Tychonoff Compactness
       (`exists_continuum_schwinger_subsequence`):
       From any uniformly bounded sequence of lattice Euclidean Schwinger functions
       `S : ℕ → ℕ → ℝ` and vacuum expectations `c : ℕ → ℝ` (`|S k t| ≤ M`, `|c k| ≤ M`),
       extracts a strictly increasing subsequence `φ : ℕ → ℕ` and continuum limits
       `S_cont : ℕ → ℝ`, `c_cont : ℝ` with pointwise convergence at every discrete
       physical time-grid index `t : ℕ` and for `c`, via compactness of the countable
       product `ℕ → Set.Icc (-M) M` (`isCompact_univ_pi` + `IsCompact.tendsto_subseq`).
    2. Persistence to the Continuum Limit (closedness of non-strict inequalities under
       pointwise limits; each lattice bound is a hypothesis on the input sequence):
       - `continuum_schwinger_reflection_positive`: Hankel reflection positivity of `S_cont`.
       - `continuum_centered_schwinger_reflection_positive`: Hankel reflection positivity of
         the centered connected kernel `t ↦ S_cont t - c_cont ^ 2`.
       - `continuum_schwinger_nontrivial`: uniform non-escape `η ≤ S k t₀ - (c k)^2` persists
         to `η ≤ S_cont t₀ - c_cont ^ 2` (preventing a trivial/empty continuum limit).
       - `continuum_schwinger_mass_gap_decay`: uniform exponential physical mass-gap decay
         `|S k t - (c k)^2| ≤ A * exp (-M_phys * t)` persists to `S_cont`.
    3. Constructive Continuum OS Hilbert Space & Mass-Gap Reconstruction:
       - `hankelBilin` and `osFormOfHankel`: concrete `OSForm (ℕ →₀ ℝ)` on finitely
         supported Euclidean time-slice test functions `ℕ →₀ ℝ` from any Hankel-RP kernel `K`.
       - `shiftFinsupp`: linear time-shift operator `(ℕ →₀ ℝ) →ₗ[ℝ] (ℕ →₀ ℝ)` proved
         symmetric under every Hankel OS form (`hankelBilin_shift_symm`) with
         `(shiftFinsupp ^ t) (single 0 1) = single t 1`.
       - Exact continuum correlator reproduction in the completed Hilbert space
         `OSHilbert (osFormOfHankel K hRP)` (`continuum_osHilbert_correlator_eq`).
       - Headline theorem `continuum_os_hilbert_mass_gap_reconstruction`: combines Tychonoff
         extraction, persistence, and OS Hilbert completion to construct `(S_cont, c_cont)`
         together with both full and centered continuum `OSHilbert` spaces carrying strictly
         positive norm `0 < ‖mk (single 0 1)‖`, non-triviality `η ≤ ⟪mk (single 0 1), mk (single t₀ 1)⟫`,
         symmetric time shift, and exponential physical mass-gap decay
         `|⟪mk (single 0 1), mk (single t 1)⟫| ≤ A * exp (-M_phys * t)` for all `t : ℕ`.

  `what_it_does_not_establish`:
    - The input is one real sequence `S k : ℕ → ℝ` per lattice index (a single
      observable on an integer time grid), not a Wilson-measure correlator; the
      "mass gap" is the hypothesised decay rate `M_phys` carried through the limit.
      The OS Hilbert space is built from that single Hankel kernel.
    - Does NOT prove the uniform lattice bounds (`|S k t| ≤ M`, uniform mass-gap decay
      with physical mass `M_phys > 0`, or uniform non-escape `η > 0`) for the 4D `SU(2)`
      Wilson lattice gauge measure along a continuum trajectory `β(a)`; those are explicit
      hypotheses supplied to the continuum extraction and reconstruction theorems.
    - Does NOT construct a continuous-time 1-parameter semigroup `t ∈ [0, ∞) ↦ T(t)` or an
      unbounded self-adjoint Hamiltonian generator `H` via Stone / Hille–Yosida theory
      (time indices here are on a discrete physical time grid `t : ℕ`).
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.SMul
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import MathIR.YM.OSHilbertCompletionBridge

open scoped BigOperators RealInnerProductSpace Topology
open Filter
open MathIR.YM.OSHilbertCompletion

namespace MathIR.YM.ContinuumOSSubsequenceAndMassGap

-- ============================================================================
-- 1. Constructive Continuum Subsequence Extraction via Tychonoff Compactness
-- ============================================================================

section ContinuumSubsequence

/-- **Constructive Continuum Subsequence Extraction (Priority E):**
    Given any sequence of lattice Euclidean correlation / Schwinger functions
    `S : ℕ → ℕ → ℝ` and vacuum expectations `c : ℕ → ℝ` that are uniformly bounded
    by `M`, Tychonoff compactness of the countable product `ℕ → Set.Icc (-M) M`
    (which is first-countable, hence sequentially compact) yields a strictly
    increasing subsequence `φ : ℕ → ℕ` and continuum limits `S_cont : ℕ → ℝ`,
    `c_cont : ℝ` with pointwise convergence at every `t : ℕ` and for `c`. -/
theorem exists_continuum_schwinger_subsequence
    (S : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (M : ℝ)
    (hS : ∀ k t : ℕ, |S k t| ≤ M)
    (hc : ∀ k : ℕ, |c k| ≤ M) :
    ∃ (φ : ℕ → ℕ) (S_cont : ℕ → ℝ) (c_cont : ℝ),
      StrictMono φ ∧
      (∀ t : ℕ, Tendsto (fun j => S (φ j) t) atTop (𝓝 (S_cont t))) ∧
      Tendsto (fun j => c (φ j)) atTop (𝓝 c_cont) := by
  let K : Set (ℕ → ℝ) := Set.univ.pi (fun _ : ℕ => Set.Icc (-M) M)
  have hK : IsCompact K := isCompact_univ_pi (fun _ : ℕ => isCompact_Icc)
  let seq : ℕ → (ℕ → ℝ) := fun k n =>
    match n with
    | 0 => c k
    | t + 1 => S k t
  have hmem : ∀ k : ℕ, seq k ∈ K := by
    intro k n _
    cases n with
    | zero =>
      exact abs_le.mp (hc k)
    | succ t =>
      exact abs_le.mp (hS k t)
  obtain ⟨lim, _hlim_mem, φ, hφ_mono, hlim_tendsto⟩ := hK.tendsto_subseq hmem
  have hcoord : ∀ n : ℕ, Tendsto (fun j => seq (φ j) n) atTop (𝓝 (lim n)) :=
    tendsto_pi_nhds.mp hlim_tendsto
  refine ⟨φ, (fun t => lim (t + 1)), lim 0, hφ_mono, ?_, ?_⟩
  · intro t
    exact hcoord (t + 1)
  · exact hcoord 0

end ContinuumSubsequence

-- ============================================================================
-- 2. Persistence of Reflection Positivity, Non-Triviality, and Mass Gap
-- ============================================================================

section ContinuumPersistence

/-- **Persistence of Hankel Reflection Positivity (Priority E):**
    If every lattice Schwinger function `S k` is reflection-positive (Hankel PSD),
    then any pointwise subsequential continuum limit `S_cont` is unconditionally
    reflection-positive. -/
theorem continuum_schwinger_reflection_positive
    {S : ℕ → ℕ → ℝ} {φ : ℕ → ℕ} {S_cont : ℕ → ℝ}
    (hS_lim : ∀ t : ℕ, Tendsto (fun j => S (φ j) t) atTop (𝓝 (S_cont t)))
    (hRP : ∀ (k n : ℕ) (a : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * a j * S k (i.1 + j.1)) :
    ∀ (n : ℕ) (a : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * a j * S_cont (i.1 + j.1) := by
  intro n a
  have htend :
      Tendsto
        (fun r => ∑ i : Fin n, ∑ j : Fin n, a i * a j * S (φ r) (i.1 + j.1))
        atTop
        (𝓝 (∑ i : Fin n, ∑ j : Fin n, a i * a j * S_cont (i.1 + j.1))) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    refine tendsto_finsetSum _ fun j _ => ?_
    exact (hS_lim (i.1 + j.1)).const_mul (a i * a j)
  exact ge_of_tendsto' htend (fun r => hRP (φ r) n a)

/-- **Persistence of Centered (Connected) Reflection Positivity:**
    If every lattice approximant's centered two-point function
    `t ↦ S k t - (c k) ^ 2` is reflection-positive (Hankel PSD), then the continuum
    centered connected kernel `t ↦ S_cont t - c_cont ^ 2` is also reflection-positive. -/
theorem continuum_centered_schwinger_reflection_positive
    {S : ℕ → ℕ → ℝ} {c : ℕ → ℝ} {φ : ℕ → ℕ} {S_cont : ℕ → ℝ} {c_cont : ℝ}
    (hS_lim : ∀ t : ℕ, Tendsto (fun j => S (φ j) t) atTop (𝓝 (S_cont t)))
    (hc_lim : Tendsto (fun j => c (φ j)) atTop (𝓝 c_cont))
    (hRP_conn : ∀ (k n : ℕ) (a : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * a j * (S k (i.1 + j.1) - (c k) ^ 2)) :
    ∀ (n : ℕ) (a : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * a j * (S_cont (i.1 + j.1) - c_cont ^ 2) := by
  intro n a
  have hc2 : Tendsto (fun r => (c (φ r)) ^ 2) atTop (𝓝 (c_cont ^ 2)) :=
    hc_lim.pow 2
  have htend :
      Tendsto
        (fun r => ∑ i : Fin n, ∑ j : Fin n, a i * a j * (S (φ r) (i.1 + j.1) - (c (φ r)) ^ 2))
        atTop
        (𝓝 (∑ i : Fin n, ∑ j : Fin n, a i * a j * (S_cont (i.1 + j.1) - c_cont ^ 2))) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    refine tendsto_finsetSum _ fun j _ => ?_
    exact ((hS_lim (i.1 + j.1)).sub hc2).const_mul (a i * a j)
  exact ge_of_tendsto' htend (fun r => hRP_conn (φ r) n a)

/-- **Persistence of Non-Triviality (Non-Escape at Physical Time `t₀`):**
    If every lattice approximant satisfies `η ≤ S k t₀ - (c k) ^ 2`, then the
    continuum limit unconditionally satisfies `η ≤ S_cont t₀ - c_cont ^ 2`. -/
theorem continuum_schwinger_nontrivial
    {S : ℕ → ℕ → ℝ} {c : ℕ → ℝ} {φ : ℕ → ℕ} {S_cont : ℕ → ℝ} {c_cont : ℝ}
    {t₀ : ℕ} {η : ℝ}
    (hS_lim : ∀ t : ℕ, Tendsto (fun j => S (φ j) t) atTop (𝓝 (S_cont t)))
    (hc_lim : Tendsto (fun j => c (φ j)) atTop (𝓝 c_cont))
    (hNonTriv : ∀ k : ℕ, η ≤ S k t₀ - (c k) ^ 2) :
    η ≤ S_cont t₀ - c_cont ^ 2 := by
  have htend :
      Tendsto (fun r => S (φ r) t₀ - (c (φ r)) ^ 2) atTop (𝓝 (S_cont t₀ - c_cont ^ 2)) :=
    (hS_lim t₀).sub (hc_lim.pow 2)
  exact ge_of_tendsto' htend (fun r => hNonTriv (φ r))

/-- Strict non-triviality corollary: when `η > 0`, `c_cont ^ 2 < S_cont t₀`. -/
theorem continuum_schwinger_nontrivial_strict
    {S : ℕ → ℕ → ℝ} {c : ℕ → ℝ} {φ : ℕ → ℕ} {S_cont : ℕ → ℝ} {c_cont : ℝ}
    {t₀ : ℕ} {η : ℝ} (hη : 0 < η)
    (hS_lim : ∀ t : ℕ, Tendsto (fun j => S (φ j) t) atTop (𝓝 (S_cont t)))
    (hc_lim : Tendsto (fun j => c (φ j)) atTop (𝓝 c_cont))
    (hNonTriv : ∀ k : ℕ, η ≤ S k t₀ - (c k) ^ 2) :
    c_cont ^ 2 < S_cont t₀ := by
  have h := continuum_schwinger_nontrivial hS_lim hc_lim hNonTriv
  linarith

/-- **Persistence of Physical Mass-Gap Exponential Decay (Priority E):**
    If every lattice approximant satisfies uniform exponential decay
    `|S k t - (c k) ^ 2| ≤ A * exp (-M_phys * t)`, then the continuum limit
    unconditionally satisfies `|S_cont t - c_cont ^ 2| ≤ A * exp (-M_phys * t)`
    for every `t : ℕ`. -/
theorem continuum_schwinger_mass_gap_decay
    {S : ℕ → ℕ → ℝ} {c : ℕ → ℝ} {φ : ℕ → ℕ} {S_cont : ℕ → ℝ} {c_cont : ℝ}
    {A M_phys : ℝ}
    (hS_lim : ∀ t : ℕ, Tendsto (fun j => S (φ j) t) atTop (𝓝 (S_cont t)))
    (hc_lim : Tendsto (fun j => c (φ j)) atTop (𝓝 c_cont))
    (hDecay : ∀ k t : ℕ, |S k t - (c k) ^ 2| ≤ A * Real.exp (-M_phys * (t : ℝ))) :
    ∀ t : ℕ, |S_cont t - c_cont ^ 2| ≤ A * Real.exp (-M_phys * (t : ℝ)) := by
  intro t
  have htend :
      Tendsto (fun r => |S (φ r) t - (c (φ r)) ^ 2|) atTop (𝓝 |S_cont t - c_cont ^ 2|) :=
    ((hS_lim t).sub (hc_lim.pow 2)).abs
  exact le_of_tendsto' htend (fun r => hDecay (φ r) t)

end ContinuumPersistence

-- ============================================================================
-- 3. Constructive Continuum OS Hilbert Space & Time-Shift Symmetry (Priority F)
-- ============================================================================

section ContinuumOSHilbert

/-- Hankel bilinear form on finitely supported Euclidean time-slice test functions
    `ℕ →₀ ℝ` induced by a kernel `K : ℕ → ℝ`:
    `B_K(f, g) = ∑_{i, j} f(i) * g(j) * K(i + j)`. -/
def hankelBilin (K : ℕ → ℝ) : (ℕ →₀ ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) →ₗ[ℝ] ℝ where
  toFun f :=
    { toFun := fun g => f.sum (fun i fi => g.sum (fun j gj => fi * gj * K (i + j)))
      map_add' := fun g₁ g₂ => by
        have hinner : ∀ i : ℕ, ∀ fi : ℝ,
            (g₁ + g₂).sum (fun j gj => fi * gj * K (i + j)) =
              g₁.sum (fun j gj => fi * gj * K (i + j)) +
                g₂.sum (fun j gj => fi * gj * K (i + j)) := by
          intro i fi
          exact Finsupp.sum_add_index' (fun _ => by ring) (fun _ _ _ => by ring)
        simp only [hinner]
        exact Finsupp.sum_add
      map_smul' := fun r g => by
        have hinner : ∀ i : ℕ, ∀ fi : ℝ,
            (r • g).sum (fun j gj => fi * gj * K (i + j)) =
              r * g.sum (fun j gj => fi * gj * K (i + j)) := by
          intro i fi
          rw [Finsupp.sum_smul_index' (fun _ => by ring), Finsupp.mul_sum]
          refine Finsupp.sum_congr fun j _ => by ring
        simp only [hinner, RingHom.id_apply, smul_eq_mul]
        rw [Finsupp.mul_sum] }
  map_add' := fun f₁ f₂ => by
    apply LinearMap.ext
    intro g
    change (f₁ + f₂).sum (fun i fi => g.sum (fun j gj => fi * gj * K (i + j))) =
      f₁.sum (fun i fi => g.sum (fun j gj => fi * gj * K (i + j))) +
        f₂.sum (fun i fi => g.sum (fun j gj => fi * gj * K (i + j)))
    refine Finsupp.sum_add_index' ?_ ?_
    · intro i
      simp
    · intro i a b
      rw [← Finsupp.sum_add]
      refine Finsupp.sum_congr fun j _ => by ring
  map_smul' := fun r f => by
    apply LinearMap.ext
    intro g
    change (r • f).sum (fun i fi => g.sum (fun j gj => fi * gj * K (i + j))) =
      r * f.sum (fun i fi => g.sum (fun j gj => fi * gj * K (i + j)))
    rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.mul_sum]
    refine Finsupp.sum_congr fun i _ => ?_
    rw [Finsupp.mul_sum]
    refine Finsupp.sum_congr fun j _ => by ring

lemma hankelBilin_apply (K : ℕ → ℝ) (f g : ℕ →₀ ℝ) :
    hankelBilin K f g = f.sum (fun i fi => g.sum (fun j gj => fi * gj * K (i + j))) :=
  rfl

/-- Symmetry of the Hankel bilinear form: `B_K(f, g) = B_K(g, f)`. -/
theorem hankelBilin_symm (K : ℕ → ℝ) (f g : ℕ →₀ ℝ) :
    hankelBilin K f g = hankelBilin K g f := by
  simp only [hankelBilin_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [add_comm i j]
  ring

/-- Nonnegativity of the Hankel bilinear form on all finitely supported test functions
    `f : ℕ →₀ ℝ` from finite-dimensional Hankel reflection positivity. -/
theorem hankelBilin_nonneg (K : ℕ → ℝ)
    (hRP : ∀ (n : ℕ) (a : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * a j * K (i.1 + j.1))
    (f : ℕ →₀ ℝ) :
    0 ≤ hankelBilin K f f := by
  let N : ℕ := f.support.sup id + 1
  have hsub : f.support ⊆ Finset.range N := by
    intro i hi
    rw [Finset.mem_range]
    have hle : i ≤ f.support.sup id := Finset.le_sup (f := id) hi
    omega
  have hsum_eq :
      hankelBilin K f f =
        ∑ i : Fin N, ∑ j : Fin N, f i.1 * f j.1 * K (i.1 + j.1) := by
    simp only [hankelBilin_apply, Finsupp.sum]
    have houter :
        (∑ i ∈ f.support, ∑ j ∈ f.support, f i * f j * K (i + j)) =
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f i * f j * K (i + j) := by
      have h1 :
          (∑ i ∈ f.support, ∑ j ∈ f.support, f i * f j * K (i + j)) =
            ∑ i ∈ f.support, ∑ j ∈ Finset.range N, f i * f j * K (i + j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_subset hsub fun j _ hj => ?_
        have hfz : f j = 0 := Finsupp.notMem_support_iff.mp hj
        simp [hfz]
      rw [h1]
      refine Finset.sum_subset hsub fun i _ hi => ?_
      have hfz : f i = 0 := Finsupp.notMem_support_iff.mp hi
      simp [hfz]
    rw [houter]
    rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range N, f i * f j * K (i + j)) N]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun j => f i.1 * f j * K (i.1 + j)) N]
  rw [hsum_eq]
  exact hRP N (fun i => f i.1)

/-- **Constructive OS Form on Finitely Supported Euclidean Time-Slice Test Functions:**
    Any Hankel reflection-positive kernel `K : ℕ → ℝ` induces a genuine
    `OSHilbertCompletion.OSForm (ℕ →₀ ℝ)`. -/
def osFormOfHankel (K : ℕ → ℝ)
    (hRP : ∀ (n : ℕ) (a : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * a j * K (i.1 + j.1)) :
    OSForm (ℕ →₀ ℝ) where
  B := hankelBilin K
  symm := hankelBilin_symm K
  nonneg := hankelBilin_nonneg K hRP

/-- Evaluation of `hankelBilin K` on basis spikes `single i 1` and `single j 1`. -/
@[simp]
theorem hankelBilin_single_one (K : ℕ → ℝ) (i j : ℕ) :
    hankelBilin K (Finsupp.single i (1 : ℝ)) (Finsupp.single j (1 : ℝ)) = K (i + j) := by
  simp [hankelBilin_apply]

/-- Exact correlator reproduction in the completed OS Hilbert space `OSHilbert`:
    `⟪mk (single 0 1), mk (single t 1)⟫ = K t`. -/
theorem continuum_osHilbert_correlator_eq (K : ℕ → ℝ)
    (hRP : ∀ (n : ℕ) (a : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * a j * K (i.1 + j.1))
    (t : ℕ) :
    let F := osFormOfHankel K hRP
    ⟪osToHilbert F (osMk F (Finsupp.single 0 (1 : ℝ))),
      osToHilbert F (osMk F (Finsupp.single t (1 : ℝ)))⟫ = K t := by
  intro F
  rw [osToHilbert_inner_mk]
  change hankelBilin K (Finsupp.single 0 (1 : ℝ)) (Finsupp.single t (1 : ℝ)) = K t
  rw [hankelBilin_single_one, zero_add]

/-- Discrete Euclidean time-shift linear operator on finitely supported test functions:
    `(shiftFinsupp f)(t + 1) = f(t)`, `(shiftFinsupp f)(0) = 0`. -/
noncomputable def shiftFinsupp : (ℕ →₀ ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) :=
  Finsupp.lmapDomain ℝ ℝ Nat.succ

@[simp]
theorem shiftFinsupp_single (i : ℕ) (a : ℝ) :
    shiftFinsupp (Finsupp.single i a) = Finsupp.single (i + 1) a := by
  simp [shiftFinsupp, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Iterated time shift moves the `t = 0` spike to `t`:
    `(shiftFinsupp ^ t) (single 0 1) = single t 1`. -/
theorem shiftFinsupp_pow_single_zero (t : ℕ) :
    (shiftFinsupp ^ t) (Finsupp.single 0 (1 : ℝ)) = Finsupp.single t (1 : ℝ) := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change shiftFinsupp ((shiftFinsupp ^ k) (Finsupp.single 0 (1 : ℝ))) =
      Finsupp.single (k + 1) (1 : ℝ)
    rw [ih, shiftFinsupp_single]

/-- **Symmetry of Time Shift under the Continuum OS Form:**
    `B_K (shiftFinsupp f) g = B_K f (shiftFinsupp g)` for all `f g : ℕ →₀ ℝ`. -/
theorem hankelBilin_shift_symm (K : ℕ → ℝ) (f g : ℕ →₀ ℝ) :
    hankelBilin K (shiftFinsupp f) g = hankelBilin K f (shiftFinsupp g) := by
  simp only [hankelBilin_apply, shiftFinsupp, Finsupp.lmapDomain_apply]
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by
    rw [← Finsupp.sum_add]
    exact Finsupp.sum_congr fun _ _ => by ring)]
  refine Finsupp.sum_congr fun i _ => ?_
  rw [Finsupp.sum_mapDomain_index (fun _ => by ring) (fun _ _ _ => by ring)]
  refine Finsupp.sum_congr fun j _ => ?_
  have hadd : i.succ + j = i + j.succ := by omega
  rw [hadd]

/-- Symmetry of time shift lifted to the completed continuum OS Hilbert space `OSHilbert`. -/
theorem continuum_osHilbert_shift_symm (K : ℕ → ℝ)
    (hRP : ∀ (n : ℕ) (a : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * a j * K (i.1 + j.1))
    (f g : ℕ →₀ ℝ) :
    let F := osFormOfHankel K hRP
    ⟪osToHilbert F (osMk F (shiftFinsupp f)), osToHilbert F (osMk F g)⟫ =
      ⟪osToHilbert F (osMk F f), osToHilbert F (osMk F (shiftFinsupp g))⟫ := by
  intro F
  rw [osToHilbert_inner_mk, osToHilbert_inner_mk]
  exact hankelBilin_shift_symm K f g

-- ============================================================================
-- 4. Headline Continuum OS Hilbert Space & Mass-Gap Reconstruction Theorem
-- ============================================================================

/-- **Headline Continuum Mass-Gap Reconstruction Theorem (Priority E + F):**
    From a uniformly bounded sequence of lattice Euclidean Schwinger functions
    `S : ℕ → ℕ → ℝ` and vacuum expectations `c : ℕ → ℝ` satisfying:
    1. Uniform boundedness: `|S k t| ≤ M`, `|c k| ≤ M`,
    2. Lattice reflection positivity (full and centered/connected),
    3. Uniform physical mass-gap exponential decay at mass `M_phys > 0`:
       `|S k t - (c k)^2| ≤ A * exp (-M_phys * t)`,
    4. Uniform non-triviality (non-escape at reference physical time `t₀`):
       `η ≤ S k t₀ - (c k)^2` with `η > 0`,

    CONSTRUCTS:
    - a strictly increasing subsequence `φ : ℕ → ℕ`,
    - continuum limits `S_cont : ℕ → ℝ` and `c_cont : ℝ` with pointwise convergence,
    - reflection-positive full and centered continuum `OSForm (ℕ →₀ ℝ)` forms `F_full`
      and `F_conn` whose completions `OSHilbert F_full` and `OSHilbert F_conn` are genuine
      complete real inner product spaces (`CompleteSpace`, `InnerProductSpace ℝ`),
    such that:
    - time shift `shiftFinsupp` is symmetric under both continuum OS inner products,
    - exact full and connected continuum correlators are reproduced by `OSHilbert` inner products,
    - the centered continuum vacuum-orthogonal state `mk (single 0 1)` has strictly positive norm
      `0 < ‖osToHilbert F_conn (osMk F_conn (single 0 1))‖` and satisfies
      `η ≤ ⟪osToHilbert F_conn (osMk F_conn (single 0 1)), osToHilbert F_conn (osMk F_conn (single t₀ 1))⟫`,
    - the centered continuum correlator decays exponentially at physical mass `M_phys`:
      `|⟪osToHilbert F_conn (osMk F_conn (single 0 1)), osToHilbert F_conn (osMk F_conn (single t 1))⟫| ≤ A * exp (-M_phys * t)`
      for all `t : ℕ`. -/
theorem continuum_os_hilbert_mass_gap_reconstruction
    (S : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (M A M_phys η : ℝ) (t₀ : ℕ)
    (_hM_phys : 0 < M_phys) (hη : 0 < η)
    (hS : ∀ k t : ℕ, |S k t| ≤ M)
    (hc : ∀ k : ℕ, |c k| ≤ M)
    (hRP : ∀ (k n : ℕ) (a : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * a j * S k (i.1 + j.1))
    (hRP_conn : ∀ (k n : ℕ) (a : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * a j * (S k (i.1 + j.1) - (c k) ^ 2))
    (hDecay : ∀ k t : ℕ, |S k t - (c k) ^ 2| ≤ A * Real.exp (-M_phys * (t : ℝ)))
    (hNonTriv : ∀ k : ℕ, η ≤ S k t₀ - (c k) ^ 2) :
    ∃ (φ : ℕ → ℕ) (S_cont : ℕ → ℝ) (c_cont : ℝ)
      (F_full F_conn : OSForm (ℕ →₀ ℝ)),
      StrictMono φ ∧
      (∀ t : ℕ, Tendsto (fun j => S (φ j) t) atTop (𝓝 (S_cont t))) ∧
      Tendsto (fun j => c (φ j)) atTop (𝓝 c_cont) ∧
      (∀ f g : ℕ →₀ ℝ,
        ⟪osToHilbert F_full (osMk F_full (shiftFinsupp f)),
          osToHilbert F_full (osMk F_full g)⟫ =
        ⟪osToHilbert F_full (osMk F_full f),
          osToHilbert F_full (osMk F_full (shiftFinsupp g))⟫) ∧
      (∀ f g : ℕ →₀ ℝ,
        ⟪osToHilbert F_conn (osMk F_conn (shiftFinsupp f)),
          osToHilbert F_conn (osMk F_conn g)⟫ =
        ⟪osToHilbert F_conn (osMk F_conn f),
          osToHilbert F_conn (osMk F_conn (shiftFinsupp g))⟫) ∧
      (∀ t : ℕ,
        ⟪osToHilbert F_full (osMk F_full (Finsupp.single 0 (1 : ℝ))),
          osToHilbert F_full (osMk F_full (Finsupp.single t (1 : ℝ)))⟫ = S_cont t) ∧
      (∀ t : ℕ,
        ⟪osToHilbert F_conn (osMk F_conn (Finsupp.single 0 (1 : ℝ))),
          osToHilbert F_conn (osMk F_conn (Finsupp.single t (1 : ℝ)))⟫ =
          S_cont t - c_cont ^ 2) ∧
      (0 < ‖osToHilbert F_conn (osMk F_conn (Finsupp.single 0 (1 : ℝ)))‖) ∧
      (η ≤ ⟪osToHilbert F_conn (osMk F_conn (Finsupp.single 0 (1 : ℝ))),
          osToHilbert F_conn (osMk F_conn (Finsupp.single t₀ (1 : ℝ)))⟫) ∧
      (∀ t : ℕ,
        |⟪osToHilbert F_conn (osMk F_conn (Finsupp.single 0 (1 : ℝ))),
          osToHilbert F_conn (osMk F_conn (Finsupp.single t (1 : ℝ)))⟫| ≤
          A * Real.exp (-M_phys * (t : ℝ))) := by
  obtain ⟨φ, S_cont, c_cont, hφ_mono, hS_lim, hc_lim⟩ :=
    exists_continuum_schwinger_subsequence S c M hS hc
  have hRP_cont := continuum_schwinger_reflection_positive hS_lim hRP
  have hRP_conn_cont := continuum_centered_schwinger_reflection_positive hS_lim hc_lim hRP_conn
  have hNonTriv_cont := continuum_schwinger_nontrivial hS_lim hc_lim hNonTriv
  have hDecay_cont := continuum_schwinger_mass_gap_decay hS_lim hc_lim hDecay
  let F_full : OSForm (ℕ →₀ ℝ) := osFormOfHankel S_cont hRP_cont
  let F_conn : OSForm (ℕ →₀ ℝ) := osFormOfHankel (fun t => S_cont t - c_cont ^ 2) hRP_conn_cont
  have hcorr_full : ∀ t : ℕ,
      ⟪osToHilbert F_full (osMk F_full (Finsupp.single 0 (1 : ℝ))),
        osToHilbert F_full (osMk F_full (Finsupp.single t (1 : ℝ)))⟫ = S_cont t :=
    fun t => continuum_osHilbert_correlator_eq S_cont hRP_cont t
  have hcorr_conn : ∀ t : ℕ,
      ⟪osToHilbert F_conn (osMk F_conn (Finsupp.single 0 (1 : ℝ))),
        osToHilbert F_conn (osMk F_conn (Finsupp.single t (1 : ℝ)))⟫ =
        S_cont t - c_cont ^ 2 :=
    fun t => continuum_osHilbert_correlator_eq (fun u => S_cont u - c_cont ^ 2) hRP_conn_cont t
  have hnorm_pos : 0 < ‖osToHilbert F_conn (osMk F_conn (Finsupp.single 0 (1 : ℝ)))‖ := by
    let ψ₀ := osToHilbert F_conn (osMk F_conn (Finsupp.single 0 (1 : ℝ)))
    let ψt₀ := osToHilbert F_conn (osMk F_conn (Finsupp.single t₀ (1 : ℝ)))
    have hinner_ge : η ≤ ⟪ψ₀, ψt₀⟫ := by
      simpa [ψ₀, ψt₀, hcorr_conn t₀] using hNonTriv_cont
    have hcs : |⟪ψ₀, ψt₀⟫| ≤ ‖ψ₀‖ * ‖ψt₀‖ := abs_real_inner_le_norm ψ₀ ψt₀
    have hprod_pos : 0 < ‖ψ₀‖ * ‖ψt₀‖ := by
      have hle_abs : ⟪ψ₀, ψt₀⟫ ≤ |⟪ψ₀, ψt₀⟫| := le_abs_self _
      linarith
    by_contra hnot
    have hzero : ‖ψ₀‖ = 0 := le_antisymm (not_lt.mp hnot) (norm_nonneg ψ₀)
    rw [hzero, zero_mul] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  refine ⟨φ, S_cont, c_cont, F_full, F_conn, hφ_mono, hS_lim, hc_lim, ?_, ?_,
    hcorr_full, hcorr_conn, hnorm_pos, ?_, ?_⟩
  · exact continuum_osHilbert_shift_symm S_cont hRP_cont
  · exact continuum_osHilbert_shift_symm (fun u => S_cont u - c_cont ^ 2) hRP_conn_cont
  · rw [hcorr_conn t₀]
    exact hNonTriv_cont
  · intro t
    rw [hcorr_conn t]
    exact hDecay_cont t

end ContinuumOSHilbert

end MathIR.YM.ContinuumOSSubsequenceAndMassGap

-- Axiom audit (confirming only standard Lean axioms: propext, Classical.choice, Quot.sound)
#print axioms MathIR.YM.ContinuumOSSubsequenceAndMassGap.exists_continuum_schwinger_subsequence
#print axioms MathIR.YM.ContinuumOSSubsequenceAndMassGap.continuum_schwinger_reflection_positive
#print axioms MathIR.YM.ContinuumOSSubsequenceAndMassGap.continuum_centered_schwinger_reflection_positive
#print axioms MathIR.YM.ContinuumOSSubsequenceAndMassGap.continuum_schwinger_nontrivial
#print axioms MathIR.YM.ContinuumOSSubsequenceAndMassGap.continuum_schwinger_mass_gap_decay
#print axioms MathIR.YM.ContinuumOSSubsequenceAndMassGap.continuum_os_hilbert_mass_gap_reconstruction
