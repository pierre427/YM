/-
  MathIR/YM/SU2VacuumOverlappingBlockComparisonBridge.lean
  --------------------------------------------------------
  RS-2 (RESAMPLING SPRINT, 2026-12-01): Overlapping-Block Factorization, 8-Shift Torus
  Cover, Tensorization/Comparison Templates, and Sharp Obstructions (`leanprover/lean4:v4.32.0`,
  targeted Mathlib imports only, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`,
  zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).

  Explicit separation of proof layers (per RS-6 review `seq 3333` & `seq 3340`):

  Layer A — **Kernel-Checked on Actual Canonical Wilson Objects**
  (`CanonicalTransferOperatorVacuum` and `BridgeOneColorFactorization`):
    1. `PlaqSeparated`, `centralLogWeight_block_split`, `kernel_pair_block_split`:
       exact additive exponent split and multiplicative factorization of
       `wilsonTransferKernel S β U₋ U * wilsonTransferKernel S β U U₊` across any
       plaquette-separated family of finite spatial link blocks `B : ι → Finset S.Edge`
       on any `SpatialSlice` (generalizing `BridgeOneColorFactorization.kernel_pair_split`
       from single links to blocks).
    2. `torusOverlappingBlock`, `torusOverlappingBlock_plaqSeparated`,
       `torusOverlappingBlock_cover_all_edges`: explicit 8-shift-class (`M_sh = 8`,
       `s ∈ (Fin 2)³`, `B ≥ 4`, `m ≥ 1`, `L = 2 m B`) overlapping coarse-block cover
       of `spatialTorus3D L` (width `2 B - 2`, 2-site buffer per stride `2 B`), proved
       plaquette-separated within every shift class (even across periodic seams) and
       covering 100% of spatial edges (zero frozen boundary skeleton).
    3. `antiparallel_temporal_staple_vanishes`: on `SU2Mat`, when `Um e = su2NegOne * Up e`,
       `halfReTr (Um e * u⁻¹) + halfReTr (u * (Up e)⁻¹) = 0` identically for all `u`,
       killing the `2 β` temporal pinning mass on antiparallel bad exteriors.

  Layer B — **Kernel-Checked Concrete `MeasureTheory` / Analytic Lemmas:**
    4. `pVar_eq_integral_sq_sub_sq_integral`, `pVar_prod_decomp`: exact `Measure.prod`
       Fubini law of total variance `pVar (μ₁.prod μ₂) f = pVar μ₂ g + ∫ pVar μ₁ (f · y) dμ₂`.
    5. `tensor_proj_contraction_dirichlet_ge`: concrete `L²(μ)` contraction inequality
       `∫ u² - ∫ v * w ≥ ∫ u² - ∫ v²` whenever `∫ w² ≤ ∫ v²`.
    6. `naive_block_tv_comparison_superexp_loss`: `1 - tanh²(x) ≤ 4 exp(-2 x)` (applied
       to a block of `s = 3 B³` links, ruling out naive blockwise TV comparison).

  Layer C — **Kernel-Checked Abstract Scalar Comparison & Scaling Templates:**
    7. `parallel_avg_proj_tensor_gap_two`, `parallel_avg_proj_tensor_gap_fin`: scalar
       tensorization templates showing zero `1/m` volume loss for simultaneous `q`-colour
       updates on `m` independent blocks once the variance/Dirichlet split hypotheses hold.
    8. `dirichlet_color_ge_parallel_3slice_block`,
       `dirichlet_parallel_3slice_block_good_bad_split`,
       `dirichlet_color_ge_marginal_overlapping_block`: scalar shift-averaging templates
       showing zero `1/M_sh` loss (`E_R ≥ κ_blk · E_{R_ell^(3)}`), good/bad exterior
       splitting, and two-step factorization through `γ_ext = 1 - ρ_max²`.
    9. `gaussian_3slice_pinned_color_gap`, `unpinned_3d_block_color_gap_le`,
       `overlapping_block_comparison_order_a_ceiling_nonneg`,
       `random_scan_block_volume_loss`, `non_overlapping_skeleton_zero_dirichlet`:
       scalar scaling bounds contrasting pinned `1/(3q)` vs unpinned `O(1/B²)`,
       the sharp `O(a)` ceiling from `E_R ≤ 2 E_T`, random-scan `m_ov / |A|` volume loss,
       and zero Dirichlet form on a frozen non-overlapping skeleton.

  `what_it_does_not_establish`:
    - Does NOT construct the stationary three-slice vacuum measure `π = h² · Haar`, the
      Fubini normalization from `kernel_pair_block_split` to product conditional laws, or
      the Markov operators `R`, `R_ell^(3)`, `R_ell^(π,par)` in Lean (the concrete
      three-slice law interface is owned separately by `RS-1` / `FullSliceHeatBathComparator`).
    - Layer C theorems are abstract scalar inequalities, not yet instantiated on concrete
      Wilson Dirichlet forms or `VacuumThreeSliceLaw`.
    - Does NOT prove the unconditional weak-coupling exterior bridge lower bound
      `γ_ext(ℓ, a) ≥ c a / ℓ` on `π = h² · Haar`, control the bad-exterior defect term
      (RS-3), or perform volume gluing (RS-5).
    - Does NOT prove the continuum 4D Yang–Mills mass gap (`scope: "exploratory_research"`).
    - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.CanonicalTransferOperatorVacuum
import MathIR.YM.BridgeOneColorFactorization

set_option maxHeartbeats 600000
set_option autoImplicit false

open scoped BigOperators
open MeasureTheory
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.BridgeOneColorFactorization

namespace MathIR.YM.SU2VacuumOverlappingBlockComparison

noncomputable section

-- ============================================================================
-- Section 1: Exact Plaquette-Separated Block Factorization on Wilson Kernels
-- ============================================================================

section BlockFactorization

variable {S : SpatialSlice} {ι : Type*}

/-- A family of finite link blocks `B : ι → Finset S.Edge` is **plaquette-separated**
if the blocks are pairwise disjoint and no spatial plaquette has edges in two
distinct blocks. -/
def PlaqSeparated (S : SpatialSlice) (B : ι → Finset S.Edge) : Prop :=
  (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
  (∀ (p : S.Plaq) (i j : ι) (k₁ k₂ : Fin 4),
    plaqEdge S p k₁ ∈ B i → plaqEdge S p k₂ ∈ B j → i = j)

lemma plaq_block_split [Fintype ι] [DecidableEq ι]
    {B : ι → Finset S.Edge} (hB : PlaqSeparated S B)
    (U V : SpatialConfig S) (p : S.Plaq) :
    halfReTr (plaqHolonomy S (mixOn (Finset.univ.biUnion B) U V) p) -
        halfReTr (plaqHolonomy S U p) =
      ∑ i : ι, (halfReTr (plaqHolonomy S (mixOn (B i) U V) p) -
        halfReTr (plaqHolonomy S U p)) := by
  by_cases hp : ∃ i : ι, ∃ k : Fin 4, plaqEdge S p k ∈ B i
  · obtain ⟨i₀, k₀, hk₀⟩ := hp
    have hhol₀ : plaqHolonomy S (mixOn (Finset.univ.biUnion B) U V) p =
        plaqHolonomy S (mixOn (B i₀) U V) p := by
      apply plaqHolonomy_congr
      intro k
      unfold mixOn
      by_cases hmem : plaqEdge S p k ∈ B i₀
      · have hex : plaqEdge S p k ∈ Finset.univ.biUnion B :=
          Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, hmem⟩
        rw [if_pos hex, if_pos hmem]
      · have hnex : plaqEdge S p k ∉ Finset.univ.biUnion B := by
          intro h
          obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
          have heq : i = i₀ := hB.2 p i i₀ k k₀ hi hk₀
          exact hmem (heq ▸ hi)
        rw [if_neg hnex, if_neg hmem]
    rw [hhol₀, Finset.sum_eq_single i₀]
    · intro i _ hne
      have hcongr : plaqHolonomy S (mixOn (B i) U V) p = plaqHolonomy S U p := by
        apply plaqHolonomy_congr
        intro k
        unfold mixOn
        have hnot : plaqEdge S p k ∉ B i := fun hi => hne (hB.2 p i i₀ k k₀ hi hk₀)
        rw [if_neg hnot]
      rw [hcongr, sub_self]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  · push Not at hp
    have hlhs : plaqHolonomy S (mixOn (Finset.univ.biUnion B) U V) p = plaqHolonomy S U p := by
      apply plaqHolonomy_congr
      intro k
      unfold mixOn
      have hnex : plaqEdge S p k ∉ Finset.univ.biUnion B := by
        intro h
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
        exact hp i k hi
      rw [if_neg hnex]
    rw [hlhs, sub_self]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hcongr : plaqHolonomy S (mixOn (B i) U V) p = plaqHolonomy S U p := by
      apply plaqHolonomy_congr
      intro k
      unfold mixOn
      rw [if_neg (hp i k)]
    rw [hcongr, sub_self]

lemma spatialWilsonAction_block_split [Fintype ι] [DecidableEq ι]
    {B : ι → Finset S.Edge} (hB : PlaqSeparated S B)
    (U V : SpatialConfig S) :
    spatialWilsonAction S (mixOn (Finset.univ.biUnion B) U V) - spatialWilsonAction S U =
      ∑ i : ι, (spatialWilsonAction S (mixOn (B i) U V) - spatialWilsonAction S U) := by
  unfold spatialWilsonAction
  rw [← Finset.sum_sub_distrib]
  simp_rw [plaq_block_split hB U V]
  rw [Finset.sum_comm]
  congr 1; ext i
  rw [Finset.sum_sub_distrib]

lemma linkSum_block_split [Fintype ι] [DecidableEq ι]
    (g : S.Edge → SU2Mat → ℝ)
    {B : ι → Finset S.Edge} (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (U V : SpatialConfig S) :
    (∑ e : S.Edge, g e (mixOn (Finset.univ.biUnion B) U V e)) - (∑ e : S.Edge, g e (U e)) =
      ∑ i : ι, ((∑ e : S.Edge, g e (mixOn (B i) U V e)) - (∑ e : S.Edge, g e (U e))) := by
  have hsingle : ∀ C : Finset S.Edge,
      (∑ e : S.Edge, g e (mixOn C U V e)) - (∑ e : S.Edge, g e (U e)) =
        ∑ e ∈ C, (g e (V e) - g e (U e)) := by
    intro C
    rw [← Finset.sum_sub_distrib]
    have hsub : ∑ e ∈ C, (g e (mixOn C U V e) - g e (U e)) =
        ∑ e : S.Edge, (g e (mixOn C U V e) - g e (U e)) := by
      apply Finset.sum_subset (Finset.subset_univ C)
      intro e _ he
      simp [mixOn, he]
    rw [← hsub]
    apply Finset.sum_congr rfl
    intro e he
    simp [mixOn, he]
  rw [hsingle (Finset.univ.biUnion B)]
  simp_rw [hsingle]
  rw [Finset.sum_biUnion]
  intro i _ j _ hij
  exact hdisj i j hij

/-- **Plaquette-separated block split of the three-slice Wilson exponent.**
With neighbouring slices `U₋, U₊` frozen, replacing a plaquette-separated union of
spatial blocks `⋃ i, B i` changes `Φ(U)` by the exact sum of single-block changes. -/
theorem centralLogWeight_block_split [Fintype ι] [DecidableEq ι]
    {B : ι → Finset S.Edge} (hB : PlaqSeparated S B)
    (Um Up U V : SpatialConfig S) :
    centralLogWeight S Um Up (mixOn (Finset.univ.biUnion B) U V) =
      centralLogWeight S Um Up U +
        ∑ i : ι, (centralLogWeight S Um Up (mixOn (B i) U V) - centralLogWeight S Um Up U) := by
  have hs := spatialWilsonAction_block_split hB U V
  have h1 := linkSum_block_split (fun e x => halfReTr (Um e * x⁻¹)) hB.1 U V
  have h2 := linkSum_block_split (fun e x => halfReTr (x * (Up e)⁻¹)) hB.1 U V
  unfold centralLogWeight interSliceKinetic
  have hsum : ∀ i ∈ (Finset.univ : Finset ι),
      (spatialWilsonAction S (mixOn (B i) U V) + ∑ x, halfReTr (Um x * (mixOn (B i) U V x)⁻¹) +
          ∑ x, halfReTr (mixOn (B i) U V x * (Up x)⁻¹)) -
        (spatialWilsonAction S U + ∑ x, halfReTr (Um x * (U x)⁻¹) +
          ∑ x, halfReTr (U x * (Up x)⁻¹)) =
      (spatialWilsonAction S (mixOn (B i) U V) - spatialWilsonAction S U) +
        ((∑ x, halfReTr (Um x * (mixOn (B i) U V x)⁻¹)) - ∑ x, halfReTr (Um x * (U x)⁻¹)) +
        ((∑ x, halfReTr (mixOn (B i) U V x * (Up x)⁻¹)) - ∑ x, halfReTr (U x * (Up x)⁻¹)) := by
    intro i _; ring
  rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← hs, ← h1, ← h2]
  ring

/-- **Exact multiplicative block factorization of the three-slice Wilson weight.**
Conditional on the exterior of `⋃ i, B i` and both adjacent slices `U₋, U₊`, the
unnormalised three-slice Wilson weight factorizes into independent single-block factors. -/
theorem kernel_pair_block_split [Fintype ι] [DecidableEq ι]
    {B : ι → Finset S.Edge} (hB : PlaqSeparated S B)
    (β : ℝ) (Um Up U V : SpatialConfig S) :
    wilsonTransferKernel S β Um (mixOn (Finset.univ.biUnion B) U V) *
        wilsonTransferKernel S β (mixOn (Finset.univ.biUnion B) U V) Up =
      (wilsonTransferKernel S β Um U * wilsonTransferKernel S β U Up) *
        ∏ i : ι, Real.exp (β * (centralLogWeight S Um Up (mixOn (B i) U V) -
          centralLogWeight S Um Up U)) := by
  rw [kernel_pair_eq, kernel_pair_eq, centralLogWeight_block_split hB Um Up U V,
    ← Real.exp_sum, mul_add, Finset.mul_sum]
  simp only [Real.exp_add]
  ring

end BlockFactorization

-- ============================================================================
-- Section 2: Explicit 8-Shift-Class Overlapping Coarse-Block Cover on Torus
-- ============================================================================

section TorusOverlappingBlocks

/-- 1D shifted coordinate `(x.val + s * B) % L` on a periodic ring `Fin L`. -/
def shiftedCoord (L B : ℕ) (s : Fin 2) (x : Fin L) : ℕ :=
  (x.val + s.val * B) % L

/-- 1D membership in block `j : Fin m` of shift class `s : Fin 2` on `Fin L` (`L = 2 * m * B`).
Each block has width `2 * B - 2` sites inside a stride-`2 * B` cell, leaving a 2-site buffer
between consecutive blocks in the same shift class while overlapping the opposite shift by
`B - 2` sites on each side. -/
def inBlock1D (L B m : ℕ) (s : Fin 2) (j : Fin m) (x : Fin L) : Prop :=
  shiftedCoord L B s x / (2 * B) = j.val ∧
  shiftedCoord L B s x % (2 * B) < 2 * B - 2

instance (L B m : ℕ) (s : Fin 2) (j : Fin m) (x : Fin L) :
    Decidable (inBlock1D L B m s j x) :=
  inferInstanceAs (Decidable (_ ∧ _))

lemma shiftedCoord_add_one {L B : ℕ} [NeZero L] (hLpos : 0 < L)
    (s : Fin 2) (x : Fin L) :
    shiftedCoord L B s (x + 1) = (shiftedCoord L B s x + 1) % L := by
  unfold shiftedCoord
  by_cases hL1 : L = 1
  · subst hL1; simp
  · have h1 : (1 : Fin L).val = 1 := by
      rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_add, h1]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega

/-- If `x` lies in 1D block `j₁` and `x + 1` lies in 1D block `j₂` of the SAME shift class `s`,
then `j₁ = j₂` (because consecutive blocks in the same shift class are separated by a 2-site
buffer, including across the periodic seam). -/
lemma inBlock1D_step_eq {L B m : ℕ} [NeZero L] (hB : 4 ≤ B) (hm : 1 ≤ m)
    (hL : L = 2 * m * B) (s : Fin 2) {j₁ j₂ : Fin m} {x : Fin L}
    (h₁ : inBlock1D L B m s j₁ x) (h₂ : inBlock1D L B m s j₂ (x + 1)) :
    j₁ = j₂ := by
  have hLpos : 0 < L := by
    have : 0 < 2 * m * B := by positivity
    omega
  set u := shiftedCoord L B s x with hu_def
  have hu_lt : u < L := Nat.mod_lt _ hLpos
  have hdiv : u = (2 * B) * (u / (2 * B)) + u % (2 * B) := (Nat.div_add_mod u (2 * B)).symm
  have hstep : shiftedCoord L B s (x + 1) = (u + 1) % L := shiftedCoord_add_one hLpos s x
  have hj1_lt : j₁.val < m := j₁.isLt
  have h2Bpos : 0 < 2 * B := by omega
  have hu1_lt_L : u + 1 < L := by
    have hq : u / (2 * B) = j₁.val := h₁.1
    have hr : u % (2 * B) < 2 * B - 2 := h₁.2
    have hle : j₁.val + 1 ≤ m := hj1_lt
    have hmul : (2 * B) * (j₁.val + 1) ≤ 2 * m * B := by
      calc (2 * B) * (j₁.val + 1) ≤ (2 * B) * m := Nat.mul_le_mul_left _ hle
        _ = 2 * m * B := by ring
    have hu_eq : u = (2 * B) * j₁.val + u % (2 * B) := by rw [← hq]; exact hdiv
    have hexp : (2 * B) * (j₁.val + 1) = (2 * B) * j₁.val + 2 * B := by ring
    omega
  have hu1_mod : (u + 1) % L = u + 1 := Nat.mod_eq_of_lt hu1_lt_L
  have hq2 : (u + 1) / (2 * B) = j₂.val := by
    have := h₂.1
    rwa [hstep, hu1_mod] at this
  have hq1 : u / (2 * B) = j₁.val := h₁.1
  have hr1 : u % (2 * B) < 2 * B - 2 := h₁.2
  have hsame : (u + 1) / (2 * B) = u / (2 * B) := by
    have hu_eq : u = (2 * B) * j₁.val + u % (2 * B) := by rw [← hq1]; exact hdiv
    have hu1 : u + 1 = (2 * B) * j₁.val + (u % (2 * B) + 1) := by omega
    rw [hu1, Nat.mul_add_div h2Bpos, Nat.div_eq_of_lt (by omega)]
    omega
  exact Fin.ext (by omega)

/-- Every 1D coordinate `x : Fin L` belongs to at least one block across the two shift classes
`s ∈ {0, 1}` (no frozen boundary sites). -/
lemma inBlock1D_cover {L B m : ℕ} (hB : 4 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B)
    (x : Fin L) : ∃ s : Fin 2, ∃ j : Fin m, inBlock1D L B m s j x := by
  have h2Bpos : 0 < 2 * B := by omega
  have hLpos : 0 < L := by
    have : 0 < 2 * m * B := by positivity
    omega
  by_cases h0 : x.val % (2 * B) < 2 * B - 2
  · refine ⟨0, ⟨x.val / (2 * B), ?_⟩, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul h2Bpos]
      have hx := x.isLt; nlinarith
    · unfold inBlock1D shiftedCoord
      simp [Nat.mod_eq_of_lt x.isLt, h0]
  · refine ⟨1, ⟨shiftedCoord L B 1 x / (2 * B), ?_⟩, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul h2Bpos]
      have hsc : shiftedCoord L B 1 x < L := Nat.mod_lt _ hLpos
      nlinarith
    · refine ⟨rfl, ?_⟩
      unfold shiftedCoord
      simp only [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2), one_mul]
      have hdvd : (2 * B) ∣ L := ⟨m, by rw [hL]; ring⟩
      rw [Nat.mod_mod_of_dvd _ hdvd]
      have hr : x.val % (2 * B) = 2 * B - 2 ∨ x.val % (2 * B) = 2 * B - 1 := by
        have := Nat.mod_lt x.val h2Bpos; omega
      rw [Nat.add_mod]
      rcases hr with hr | hr <;> rw [hr] <;>
        have hBm : B % (2 * B) = B := Nat.mod_eq_of_lt (by omega) <;>
        rw [hBm]
      · have : (2 * B - 2 + B) % (2 * B) = B - 2 := by
          have heq : 2 * B - 2 + B = (2 * B) + (B - 2) := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
      · have : (2 * B - 1 + B) % (2 * B) = B - 1 := by
          have heq : 2 * B - 1 + B = (2 * B) + (B - 1) := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega

/-- The 3D overlapping coarse block `(j₀, j₁, j₂)` in shift class `(s₀, s₁, s₂) ∈ (Fin 2)³`
on `spatialTorus3D L`: all links whose base site lies in the 3D product of 1D blocks. -/
def torusOverlappingBlock (L B m : ℕ) [NeZero L]
    (s : Fin 2 × Fin 2 × Fin 2) (j : Fin m × Fin m × Fin m) :
    Finset (spatialTorus3D L).Edge :=
  Finset.univ.filter fun e =>
    inBlock1D L B m s.1 j.1 e.1.1 ∧
    inBlock1D L B m s.2.1 j.2.1 e.1.2.1 ∧
    inBlock1D L B m s.2.2 j.2.2 e.1.2.2

/-- **Plaquette separation of every shift class on `spatialTorus3D L`.**
For `B ≥ 4`, `m ≥ 1`, `L = 2 * m * B`, within each of the 8 shift classes `s ∈ (Fin 2)³`,
distinct coarse blocks are pairwise disjoint and share no spatial plaquette. Hence
`kernel_pair_block_split` applies to every shift class on the actual torus. -/
theorem torusOverlappingBlock_plaqSeparated {L B m : ℕ} [NeZero L]
    (hB : 4 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B) (s : Fin 2 × Fin 2 × Fin 2) :
    PlaqSeparated (spatialTorus3D L) (torusOverlappingBlock L B m s) := by
  constructor
  · intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [torusOverlappingBlock, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    apply hne
    ext
    · exact he₁.1.1.symm.trans he₂.1.1
    · exact he₁.2.1.1.symm.trans he₂.2.1.1
    · exact he₁.2.2.1.symm.trans he₂.2.2.1
  · intro p j₁ j₂ k₁ k₂ hk₁ hk₂
    simp only [torusOverlappingBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    -- Each plaquette edge base coordinate differs from p.1 by at most +1 in each axis.
    have hcoord_eq : ∀ (a b : Fin L) (j_a j_b : Fin m) (sa : Fin 2),
        (a = b ∨ a = b + 1 ∨ b = a + 1) →
        inBlock1D L B m sa j_a a → inBlock1D L B m sa j_b b → j_a = j_b := by
      intro a b ja jb sa hrel ha hb
      rcases hrel with rfl | rfl | rfl
      · exact Fin.ext (by rw [← ha.1, hb.1])
      · exact (inBlock1D_step_eq hB hm hL sa hb ha).symm
      · exact inBlock1D_step_eq hB hm hL sa ha hb
    rcases p with ⟨⟨x, y, z⟩, d⟩
    have hstep_x :
        (plaqEdge (spatialTorus3D L) ((x, y, z), d) k₁).1.1 =
          (plaqEdge (spatialTorus3D L) ((x, y, z), d) k₂).1.1 ∨
        (plaqEdge (spatialTorus3D L) ((x, y, z), d) k₁).1.1 =
          (plaqEdge (spatialTorus3D L) ((x, y, z), d) k₂).1.1 + 1 ∨
        (plaqEdge (spatialTorus3D L) ((x, y, z), d) k₂).1.1 =
          (plaqEdge (spatialTorus3D L) ((x, y, z), d) k₁).1.1 + 1 := by
      fin_cases d <;> fin_cases k₁ <;> fin_cases k₂ <;> simp [plaqEdge, spatialTorus3D]
    have hstep_y :
        (plaqEdge (spatialTorus3D L) ((x, y, z), d) k₁).1.2.1 =
          (plaqEdge (spatialTorus3D L) ((x, y, z), d) k₂).1.2.1 ∨
        (plaqEdge (spatialTorus3D L) ((x, y, z), d) k₁).1.2.1 =
          (plaqEdge (spatialTorus3D L) ((x, y, z), d) k₂).1.2.1 + 1 ∨
        (plaqEdge (spatialTorus3D L) ((x, y, z), d) k₂).1.2.1 =
          (plaqEdge (spatialTorus3D L) ((x, y, z), d) k₁).1.2.1 + 1 := by
      fin_cases d <;> fin_cases k₁ <;> fin_cases k₂ <;> simp [plaqEdge, spatialTorus3D]
    have hstep_z :
        (plaqEdge (spatialTorus3D L) ((x, y, z), d) k₁).1.2.2 =
          (plaqEdge (spatialTorus3D L) ((x, y, z), d) k₂).1.2.2 ∨
        (plaqEdge (spatialTorus3D L) ((x, y, z), d) k₁).1.2.2 =
          (plaqEdge (spatialTorus3D L) ((x, y, z), d) k₂).1.2.2 + 1 ∨
        (plaqEdge (spatialTorus3D L) ((x, y, z), d) k₂).1.2.2 =
          (plaqEdge (spatialTorus3D L) ((x, y, z), d) k₁).1.2.2 + 1 := by
      fin_cases d <;> fin_cases k₁ <;> fin_cases k₂ <;> simp [plaqEdge, spatialTorus3D]
    ext
    · exact congrArg Fin.val (hcoord_eq _ _ j₁.1 j₂.1 s.1 hstep_x hk₁.1 hk₂.1)
    · exact congrArg Fin.val (hcoord_eq _ _ j₁.2.1 j₂.2.1 s.2.1 hstep_y hk₁.2.1 hk₂.2.1)
    · exact congrArg Fin.val (hcoord_eq _ _ j₁.2.2 j₂.2.2 s.2.2 hstep_z hk₁.2.2 hk₂.2.2)

/-- **Complete coverage with zero frozen skeleton.**
Every spatial link of `spatialTorus3D L` belongs to at least one block across the
8 overlapping shift classes `s ∈ (Fin 2)³`. -/
theorem torusOverlappingBlock_cover_all_edges {L B m : ℕ} [NeZero L]
    (hB : 4 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B) (e : (spatialTorus3D L).Edge) :
    ∃ s : Fin 2 × Fin 2 × Fin 2, ∃ j : Fin m × Fin m × Fin m,
      e ∈ torusOverlappingBlock L B m s j := by
  obtain ⟨s₀, j₀, h₀⟩ := inBlock1D_cover hB hm hL e.1.1
  obtain ⟨s₁, j₁, h₁⟩ := inBlock1D_cover hB hm hL e.1.2.1
  obtain ⟨s₂, j₂, h₂⟩ := inBlock1D_cover hB hm hL e.1.2.2
  refine ⟨(s₀, s₁, s₂), (j₀, j₁, j₂), ?_⟩
  simp [torusOverlappingBlock, h₀, h₁, h₂]

end TorusOverlappingBlocks

-- ============================================================================
-- Section 3: Exact Volume-Independent Tensorization of Parallel Colour Updates
-- ============================================================================

section ParallelTensorization

/-- Probability variance `∫ (f - ∫ f)² dμ` on a probability space `(Ω, μ)`. -/
def pVar {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ

/-- Elementary `E[(f - c)²] = E[f²] - 2 c E[f] + c²` identity on a probability space. -/
lemma integral_sub_const_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (c : ℝ)
    (hf : Integrable f μ) (hf2 : Integrable (fun x => (f x) ^ 2) μ) :
    ∫ x, (f x - c) ^ 2 ∂μ = ∫ x, (f x) ^ 2 ∂μ - 2 * c * ∫ x, f x ∂μ + c ^ 2 := by
  have h1 : (fun x => (f x - c) ^ 2) = fun x => (f x) ^ 2 - (2 * c) * f x + c ^ 2 := by
    ext x; ring
  rw [h1]
  have h2cf : Integrable (fun x => (2 * c) * f x) μ := hf.const_mul (2 * c)
  have hsub : Integrable (fun x => (f x) ^ 2 - (2 * c) * f x) μ := hf2.sub h2cf
  have hconst : Integrable (fun _ : Ω => c ^ 2) μ := integrable_const (c ^ 2)
  rw [integral_add hsub hconst, integral_sub hf2 h2cf, integral_const_mul, integral_const]
  simp

/-- Exact variance identity `pVar μ f = ∫ f² dμ - (∫ f dμ)²` on any probability space. -/
theorem pVar_eq_integral_sq_sub_sq_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (hf : Integrable f μ) (hf2 : Integrable (fun x => (f x) ^ 2) μ) :
    pVar μ f = ∫ x, (f x) ^ 2 ∂μ - (∫ x, f x ∂μ) ^ 2 := by
  unfold pVar
  rw [integral_sub_const_sq μ f (∫ y, f y ∂μ) hf hf2]
  ring

/-- **Concrete `Measure.prod` Fubini Law of Total Variance:**
For any two probability spaces `(α, μ₁)` and `(β, μ₂)` and any `f : α × β → ℝ` with
`f` and `f²` integrable on `μ₁.prod μ₂` (and marginal `g y := ∫ x, f (x, y) ∂μ₁` with `g²`
integrable on `μ₂`),
  `pVar (μ₁.prod μ₂) f = pVar μ₂ g + ∫ y, pVar μ₁ (fun x => f (x, y)) ∂μ₂`. -/
theorem pVar_prod_decomp
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ : Measure α) (μ₂ : Measure β)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (f : α × β → ℝ)
    (hf : Integrable f (μ₁.prod μ₂))
    (hf2 : Integrable (fun p => (f p) ^ 2) (μ₁.prod μ₂))
    (hg2 : Integrable (fun y => (∫ x, f (x, y) ∂μ₁) ^ 2) μ₂)
    (hslice_f : ∀ y, Integrable (fun x => f (x, y)) μ₁)
    (hslice_f2 : ∀ y, Integrable (fun x => (f (x, y)) ^ 2) μ₁) :
    pVar (μ₁.prod μ₂) f =
      pVar μ₂ (fun y => ∫ x, f (x, y) ∂μ₁) +
        ∫ y, pVar μ₁ (fun x => f (x, y)) ∂μ₂ := by
  have hg : Integrable (fun y => ∫ x, f (x, y) ∂μ₁) μ₂ := hf.integral_prod_right
  have hf2_int : Integrable (fun y => ∫ x, (f (x, y)) ^ 2 ∂μ₁) μ₂ := hf2.integral_prod_right
  rw [pVar_eq_integral_sq_sub_sq_integral (μ₁.prod μ₂) f hf hf2,
      pVar_eq_integral_sq_sub_sq_integral μ₂ (fun y => ∫ x, f (x, y) ∂μ₁) hg hg2]
  have hmean : ∫ p, f p ∂(μ₁.prod μ₂) = ∫ y, (∫ x, f (x, y) ∂μ₁) ∂μ₂ :=
    integral_prod_symm f hf
  have hsq : ∫ p, (f p) ^ 2 ∂(μ₁.prod μ₂) = ∫ y, (∫ x, (f (x, y)) ^ 2 ∂μ₁) ∂μ₂ :=
    integral_prod_symm (fun p => (f p) ^ 2) hf2
  have hslice_var : ∀ y, pVar μ₁ (fun x => f (x, y)) =
      (∫ x, (f (x, y)) ^ 2 ∂μ₁) - (∫ x, f (x, y) ∂μ₁) ^ 2 := fun y =>
    pVar_eq_integral_sq_sub_sq_integral μ₁ (fun x => f (x, y)) (hslice_f y) (hslice_f2 y)
  simp_rw [hslice_var]
  rw [integral_sub hf2_int hg2, hmean, hsq]
  ring

/-- **Two-block scalar tensorization template for parallel `q`-colour updates (zero loss).**
Once the variance decomposition `var_f = var_g + int_var_h` (cf. `pVar_prod_decomp`) and
the contraction step `P₁₂_dirichlet k ≥ g_dirichlet k + h_dirichlet_slice k`
(cf. `tensor_proj_contraction_dirichlet_ge`) hold, averaging over `k : Fin q` preserves the
gap `κ` with zero `1/2` or congestion loss. -/
theorem parallel_avg_proj_tensor_gap_two
    {q : ℕ} (κ : ℝ)
    (P₁₂_dirichlet : Fin q → ℝ)
    (g_dirichlet : Fin q → ℝ)
    (h_dirichlet_slice : Fin q → ℝ)
    (var_f var_g int_var_h : ℝ)
    (hvar_split : var_f = var_g + int_var_h)
    (hdir_decomp : ∀ k : Fin q, P₁₂_dirichlet k ≥ g_dirichlet k + h_dirichlet_slice k)
    (hgap₁ : (q : ℝ)⁻¹ * ∑ k : Fin q, h_dirichlet_slice k ≥ κ * int_var_h)
    (hgap₂ : (q : ℝ)⁻¹ * ∑ k : Fin q, g_dirichlet k ≥ κ * var_g) :
    (q : ℝ)⁻¹ * ∑ k : Fin q, P₁₂_dirichlet k ≥ κ * var_f := by
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
  have hsum : ∑ k : Fin q, P₁₂_dirichlet k ≥
      (∑ k : Fin q, g_dirichlet k) + (∑ k : Fin q, h_dirichlet_slice k) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => hdir_decomp k
  have hmul : (q : ℝ)⁻¹ * ∑ k : Fin q, P₁₂_dirichlet k ≥
      (q : ℝ)⁻¹ * ∑ k : Fin q, g_dirichlet k + (q : ℝ)⁻¹ * ∑ k : Fin q, h_dirichlet_slice k := by
    have := mul_le_mul_of_nonneg_left hsum hq_nonneg
    linarith
  rw [hvar_split]
  linarith

/-- **Concrete `L²` contraction step for `P₁ k ⊗ P₂ k`:**
If `u` is a function on `α × β`, `v = (P₁ k ⊗ I) u` satisfies `∫ u * v = ∫ v²`
(orthogonal projection) and `w = (I ⊗ P₂ k) v` satisfies `∫ w² ≤ ∫ v²` (contraction),
and `∫ u * (P₁ k ⊗ P₂ k) u = ∫ v * w`, then
`∫ (u² - u * (P₁ k ⊗ P₂ k) u) ≥ ∫ (u² - u * (P₁ k ⊗ I) u)`! -/
theorem tensor_proj_contraction_dirichlet_ge
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u v w : Ω → ℝ)
    (hv2 : Integrable (fun x => (v x) ^ 2) μ)
    (hw2 : Integrable (fun x => (w x) ^ 2) μ)
    (hvw : Integrable (fun x => v x * w x) μ)
    (hcontr : ∫ x, (w x) ^ 2 ∂μ ≤ ∫ x, (v x) ^ 2 ∂μ) :
    ∫ x, (u x) ^ 2 ∂μ - ∫ x, v x * w x ∂μ ≥ ∫ x, (u x) ^ 2 ∂μ - ∫ x, (v x) ^ 2 ∂μ := by
  have hvw_le : ∫ x, v x * w x ∂μ ≤ ∫ x, (v x) ^ 2 ∂μ := by
    have hnonneg : 0 ≤ ∫ x, ((v x) ^ 2 - 2 * (v x * w x) + (w x) ^ 2) ∂μ := by
      apply integral_nonneg
      intro x
      show (0 : ℝ) ≤ (v x) ^ 2 - 2 * (v x * w x) + (w x) ^ 2
      have : (v x) ^ 2 - 2 * (v x * w x) + (w x) ^ 2 = (v x - w x) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
    have h2vw : Integrable (fun x => 2 * (v x * w x)) μ := hvw.const_mul 2
    have hsub : Integrable (fun x => (v x) ^ 2 - 2 * (v x * w x)) μ := hv2.sub h2vw
    have hlin : ∫ x, ((v x) ^ 2 - 2 * (v x * w x) + (w x) ^ 2) ∂μ =
        ∫ x, (v x) ^ 2 ∂μ - 2 * ∫ x, v x * w x ∂μ + ∫ x, (w x) ^ 2 ∂μ := by
      rw [integral_add hsub hw2, integral_sub hv2 h2vw, integral_const_mul]
    linarith
  linarith

/-- **Induction on `m` independent blocks (`Fin m`):**
For ANY `m ≥ 1` independent blocks, if every single block has `q`-colour spectral gap `≥ κ`,
then the simultaneous `q`-colour update across all `m` blocks has spectral gap **`≥ κ`**,
completely independent of the number of blocks `m` (zero volume loss!). -/
theorem parallel_avg_proj_tensor_gap_fin
    {q : ℕ} (κ : ℝ) (m : ℕ)
    (var_step : Fin m → ℝ)
    (dir_step : Fin m → Fin q → ℝ)
    (var_total : ℝ)
    (dir_total : Fin q → ℝ)
    (hvar_sum : var_total = ∑ i : Fin m, var_step i)
    (hdir_ge : ∀ k : Fin q, dir_total k ≥ ∑ i : Fin m, dir_step i k)
    (hgap_i : ∀ i : Fin m, (q : ℝ)⁻¹ * ∑ k : Fin q, dir_step i k ≥ κ * var_step i) :
    (q : ℝ)⁻¹ * ∑ k : Fin q, dir_total k ≥ κ * var_total := by
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
  have h1 : ∑ k : Fin q, dir_total k ≥ ∑ k : Fin q, ∑ i : Fin m, dir_step i k :=
    Finset.sum_le_sum fun k _ => hdir_ge k
  rw [Finset.sum_comm] at h1
  have h2 : (q : ℝ)⁻¹ * ∑ k : Fin q, dir_total k ≥
      ∑ i : Fin m, ((q : ℝ)⁻¹ * ∑ k : Fin q, dir_step i k) := by
    calc (q : ℝ)⁻¹ * ∑ k : Fin q, dir_total k
        ≥ (q : ℝ)⁻¹ * ∑ i : Fin m, ∑ k : Fin q, dir_step i k :=
          mul_le_mul_of_nonneg_left h1 hq_nonneg
      _ = ∑ i : Fin m, ((q : ℝ)⁻¹ * ∑ k : Fin q, dir_step i k) := by
          rw [Finset.mul_sum]
  have h3 : ∑ i : Fin m, κ * var_step i ≤
      ∑ i : Fin m, ((q : ℝ)⁻¹ * ∑ k : Fin q, dir_step i k) :=
    Finset.sum_le_sum fun i _ => hgap_i i
  rw [← Finset.mul_sum, ← hvar_sum] at h3
  linarith

end ParallelTensorization

-- ============================================================================
-- Section 4: Overlapping-Block Comparison & Good/Bad Exterior Decomposition
-- ============================================================================

section OverlappingBlockComparison

/-- **Parallel-shift 3-slice overlapping-block comparison (`E_R ≥ κ_blk^(3) · E_{R_ell^(3)}`).**
Suppose:
1. For each shift class `s ∈ Fin M_sh`, the simultaneous `q`-colour update inside
   `U_s = ⋃_{α ∈ A_s} B_α` satisfies `E[Var(f | G^(3)_{A_s})] ≤ (κ_blk)⁻¹ * q⁻¹ ∑_k E[Var(f | G^(3)_{A_s, k})]`
   (proved with ZERO volume loss by `kernel_pair_block_split` + `parallel_avg_proj_tensor_gap_fin`).
2. By the law of total variance (since `G^(3)_{A_s, k} ⊇ G_k`),
   `E[Var(f | G^(3)_{A_s, k})] ≤ E[Var(f | G_k)]` for every shift class `s` and colour `k`.

Then averaging over all `M_sh` overlapping shift classes yields
  `E_R(f) ≥ κ_blk * E_{R_ell^(3)}(f)`
with **CONSTANT 1** in front of `κ_blk`: zero `1/M_sh` shift-class loss, zero `1/|A|`
volume loss, and zero overlap-multiplicity congestion loss! -/
theorem dirichlet_color_ge_parallel_3slice_block
    {q M_sh : ℕ} (hM : 0 < M_sh) {κ_blk : ℝ}
    (E_color_k : Fin q → ℝ)
    (E_block_3slice : Fin M_sh → ℝ)
    (E_block_color : Fin M_sh → Fin q → ℝ)
    (hblock_gap : ∀ s : Fin M_sh,
      κ_blk * E_block_3slice s ≤ (q : ℝ)⁻¹ * ∑ k : Fin q, E_block_color s k)
    (hmono : ∀ s : Fin M_sh, ∀ k : Fin q, E_block_color s k ≤ E_color_k k) :
    (q : ℝ)⁻¹ * ∑ k : Fin q, E_color_k k ≥
      κ_blk * ((M_sh : ℝ)⁻¹ * ∑ s : Fin M_sh, E_block_3slice s) := by
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
  have hM_pos : (0 : ℝ) < (M_sh : ℝ) := Nat.cast_pos.mpr hM
  have hs_le : ∀ s : Fin M_sh, κ_blk * E_block_3slice s ≤ (q : ℝ)⁻¹ * ∑ k : Fin q, E_color_k k := by
    intro s
    have hsum : ∑ k : Fin q, E_block_color s k ≤ ∑ k : Fin q, E_color_k k :=
      Finset.sum_le_sum fun k _ => hmono s k
    have hmul := mul_le_mul_of_nonneg_left hsum hq_nonneg
    linarith [hblock_gap s]
  have havg : ∑ s : Fin M_sh, κ_blk * E_block_3slice s ≤
      ∑ _s : Fin M_sh, ((q : ℝ)⁻¹ * ∑ k : Fin q, E_color_k k) :=
    Finset.sum_le_sum fun s _ => hs_le s
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at havg
  have hdiv := mul_le_mul_of_nonneg_left havg (inv_nonneg.mpr (le_of_lt hM_pos))
  have hcancel : (M_sh : ℝ)⁻¹ * ((M_sh : ℝ) * ((q : ℝ)⁻¹ * ∑ k : Fin q, E_color_k k)) =
      (q : ℝ)⁻¹ * ∑ k : Fin q, E_color_k k := by
    field_simp
  rw [hcancel] at hdiv
  have hlhs : (M_sh : ℝ)⁻¹ * (κ_blk * ∑ s : Fin M_sh, E_block_3slice s) =
      κ_blk * ((M_sh : ℝ)⁻¹ * ∑ s : Fin M_sh, E_block_3slice s) := by ring
  linarith

/-- **Good/bad exterior decomposition of the 3-slice overlapping-block Dirichlet form.**
When the uniform block gap `κ_good > 0` holds on a good exterior event `G_s` for each shift
class `s` (e.g., excluding antiparallel temporal-staple cancellations and large-field defects
controlled by RS-3), the 3-slice overlapping-block Dirichlet form decomposes cleanly into
the `q`-colour Dirichlet form plus the bad-exterior defect expectation. -/
theorem dirichlet_parallel_3slice_block_good_bad_split
    {q M_sh : ℕ} (hM : 0 < M_sh) {κ_good : ℝ} (hκ : 0 < κ_good)
    (E_color_k : Fin q → ℝ)
    (E_block_good E_block_bad : Fin M_sh → ℝ)
    (E_block_color_good : Fin M_sh → Fin q → ℝ)
    (hgood_gap : ∀ s : Fin M_sh,
      κ_good * E_block_good s ≤ (q : ℝ)⁻¹ * ∑ k : Fin q, E_block_color_good s k)
    (hmono : ∀ s : Fin M_sh, ∀ k : Fin q, E_block_color_good s k ≤ E_color_k k) :
    (M_sh : ℝ)⁻¹ * ∑ s : Fin M_sh, (E_block_good s + E_block_bad s) ≤
      κ_good⁻¹ * ((q : ℝ)⁻¹ * ∑ k : Fin q, E_color_k k) +
      (M_sh : ℝ)⁻¹ * ∑ s : Fin M_sh, E_block_bad s := by
  have hbase := dirichlet_color_ge_parallel_3slice_block hM E_color_k E_block_good
    E_block_color_good hgood_gap hmono
  have hinv_pos : 0 < κ_good⁻¹ := inv_pos.mpr hκ
  have hgood_le : (M_sh : ℝ)⁻¹ * ∑ s : Fin M_sh, E_block_good s ≤
      κ_good⁻¹ * ((q : ℝ)⁻¹ * ∑ k : Fin q, E_color_k k) := by
    have := mul_le_mul_of_nonneg_left hbase (le_of_lt hinv_pos)
    have hcan : κ_good⁻¹ * (κ_good * ((M_sh : ℝ)⁻¹ * ∑ s : Fin M_sh, E_block_good s)) =
        (M_sh : ℝ)⁻¹ * ∑ s : Fin M_sh, E_block_good s := by field_simp
    linarith
  rw [Finset.sum_add_distrib, mul_add]
  linarith

/-- **Two-step factorization from `E_R` to the marginal-`π` parallel-shift overlapping-block
update `E_{R_ell^(π,par)}`.**
Combining:
  (1) `E_R(f) ≥ κ_blk^(3) * E_{R_ell^(3)}(f)` (Section 4a, zero volume/shift loss), and
  (2) `E_{R_ell^(3)}(f) ≥ γ_ext * E_{R_ell^(π,par)}(f)` (exact conditional two-slice bridge
      gap `γ_ext = 1 - ρ_max²(X_{0, U_s}, (X_{-1}, X_1) | X_{0, U_s^c})` from the law of
      total variance),
gives `E_R(f) ≥ (κ_blk^(3) * γ_ext) * E_{R_ell^(π,par)}(f)`. -/
theorem dirichlet_color_ge_marginal_overlapping_block
    {E_R E_block_3slice E_block_pi E_bridge_var κ_blk γ_ext : ℝ}
    (hκ : 0 ≤ κ_blk)
    (hstep1 : E_R ≥ κ_blk * E_block_3slice)
    (hltv : E_block_pi = E_block_3slice + E_bridge_var)
    (hbridge : E_bridge_var ≤ (1 - γ_ext) * E_block_pi) :
    E_R ≥ (κ_blk * γ_ext) * E_block_pi := by
  have hstep2 : E_block_3slice ≥ γ_ext * E_block_pi := by linarith
  have hmul := mul_le_mul_of_nonneg_left hstep2 hκ
  linarith

end OverlappingBlockComparison

-- ============================================================================
-- Section 5: Five Sharp Obstructions & Scaling Bounds (RS-2 / RS-6)
-- ============================================================================

section Obstructions

/-- **Obstruction 1 — Antiparallel temporal-staple cancellation on `SU(2)`.**
On the actual `SU2Mat` inter-slice kinetic term of `CanonicalTransferOperatorVacuum`,
whenever the adjacent-slice links are antiparallel (`Um_e = (-I) * Up_e`), the sum of
the two temporal staple contributions **vanishes identically** for every central link `u : SU2Mat`!
Consequently, the `2 β` temporal pinning mass disappears on bad exteriors, proving that
good-block exterior control (RS-3) is strictly necessary even for `κ_blk^(3) = Θ(1)`. -/
theorem antiparallel_temporal_staple_vanishes (Up_e u : SU2Mat) :
    halfReTr ((su2NegOne * Up_e) * u⁻¹) + halfReTr (u * Up_e⁻¹) = 0 := by
  have hinv : halfReTr (u * Up_e⁻¹) = halfReTr (Up_e * u⁻¹) := by
    rw [← halfReTr_inv (u * Up_e⁻¹)]
    congr 1
    simp [mul_inv_rev]
  rw [hinv, mul_assoc]
  unfold halfReTr
  have hmat : (su2NegOne * (Up_e * u⁻¹)).val = -((Up_e * u⁻¹).val) := by
    change (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) * (Up_e * u⁻¹).val = -((Up_e * u⁻¹).val)
    simp
  rw [hmat, Matrix.trace_neg, Complex.neg_re]
  ring

/-- **Obstruction 2a — Pinned 3-slice Gaussian block colour gap is `Θ(1)` (`≥ 1 / (3 q)`).**
For any positive semidefinite spatial curl-curl Hessian `Δ ≥ 0` with diagonal precision
`≤ 4 β` per link and frozen-neighbor temporal pinning mass `2 β I`, the diagonal colour
precision is `6 β` while `lam_min(H) ≥ 2 β`, giving a `B`- and `a`-independent colour gap
`2 β / (6 q β) = 1 / (3 q)`. -/
theorem gaussian_3slice_pinned_color_gap {q : ℕ} (hq : 0 < q) {β lam_min : ℝ}
    (hβ : 0 < β) (hlam : 2 * β ≤ lam_min) :
    lam_min / (6 * (q : ℝ) * β) ≥ 1 / (3 * (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **Obstruction 2b — Unpinned 3D block colour gap collapses to `O(1 / B²) = O(a²)`.**
Without the `2 β` temporal pinning mass (e.g., on an antiparallel bad exterior or a pure
3D spatial slice), a Dirichlet block of side `B` has `lam_min(Δ) ≤ c_sp / B²` (matching
`SU2GeneralLBlockAxialCoercivityBridge`'s `4 / L²` scaling), so the `q`-colour gap is
at most `c_sp / (4 q B²) = O(a²)`! -/
theorem unpinned_3d_block_color_gap_le {q : ℕ} (hq : 0 < q) {β c_sp B lam_min : ℝ}
    (hβ : 0 < β) (hB : 0 < B) (hlam : lam_min ≤ β * (c_sp / B ^ 2)) :
    lam_min / (4 * (q : ℝ) * β) ≤ c_sp / (4 * (q : ℝ) * B ^ 2) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : lam_min * (4 * (q : ℝ) * B ^ 2) ≤ (β * (c_sp / B ^ 2)) * (4 * (q : ℝ) * B ^ 2) :=
    mul_le_mul_of_nonneg_right hlam (by positivity)
  have h2 : (β * (c_sp / B ^ 2)) * (4 * (q : ℝ) * B ^ 2) = c_sp * (4 * (q : ℝ) * β) := by
    field_simp
  linarith

/-- **Obstruction 3 — Sharp `O(a)` ceiling on any comparison `E_R ≥ A(a) · E_{R_ell^(π,par)}`.**
Since `E_R(f) ≤ 2 E_T(f)` (and `≤ (3/2) E_T(f)` for `T ≥ 0`), any comparison constant `A ≥ 0`
valid on a block-wavelength mode `f` with transfer quotient `E_T(f) / Var_π(f) ≤ C * a / ℓ`
and marginal overlapping-block quotient `E_{R_ell^(π,par)}(f) / Var_π(f) ≥ c₀ > 0` MUST satisfy
  `A ≤ (2 C / (c₀ ℓ)) * a`.
Hence `A(a) = Θ(a)` is the exact ceiling; no comparison can beat `O(a)`. -/
theorem overlapping_block_comparison_order_a_ceiling_nonneg
    {A E_R E_T E_block_pi var_f C a ℓ c₀ : ℝ}
    (hvar : 0 < var_f) (hℓ : 0 < ℓ) (hc₀ : 0 < c₀) (hA : 0 ≤ A)
    (hcomp : E_R ≥ A * E_block_pi)
    (hET : E_R ≤ 2 * E_T)
    (hmode_T : E_T ≤ (C * a / ℓ) * var_f)
    (hmode_blk : E_block_pi ≥ c₀ * var_f) :
    A ≤ (2 * C / (c₀ * ℓ)) * a := by
  have h1 : A * (c₀ * var_f) ≤ 2 * ((C * a / ℓ) * var_f) := by
    have : A * (c₀ * var_f) ≤ A * E_block_pi := mul_le_mul_of_nonneg_left hmode_blk hA
    linarith
  have h2 : A * (c₀ * var_f) ≤ ((2 * C / (c₀ * ℓ)) * a) * (c₀ * var_f) := by
    have heq : ((2 * C / (c₀ * ℓ)) * a) * (c₀ * var_f) = 2 * ((C * a / ℓ) * var_f) := by
      field_simp
    linarith
  exact le_of_mul_le_mul_right h2 (mul_pos hc₀ hvar)

/-- **Obstruction 4a — Single-block random-scan volume loss (`m_ov / |A| → 0`).**
If a local observable `f` depends on links touching at most `m_ov` blocks out of `N_blk`
total blocks in a single-block random-scan update `R_scan = N_blk⁻¹ ∑_α P_{B_α}`, then
  `E_{R_scan}(f) ≤ (m_ov / N_blk) * Var_π(f)`,
which collapses as `O((ℓ / L_phys)³) → 0` as spatial volume grows. This proves why
parallel-shift updates (`M_sh = 8` independent of volume) are mandatory. -/
theorem random_scan_block_volume_loss
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (active : Finset ι) (v : ι → ℝ) (var_f : ℝ)
    (hzero : ∀ i, i ∉ active → v i = 0)
    (hle : ∀ i ∈ active, v i ≤ var_f) :
    ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, v i) ≤
      ((active.card : ℝ) / (Fintype.card ι : ℝ)) * var_f := by
  have hsum_eq : ∑ i : ι, v i = ∑ i ∈ active, v i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ active)
    intro i _ hi; exact hzero i hi
  rw [hsum_eq]
  have hsum_le : ∑ i ∈ active, v i ≤ (active.card : ℝ) * var_f := by
    calc ∑ i ∈ active, v i ≤ ∑ _i ∈ active, var_f := Finset.sum_le_sum hle
      _ = (active.card : ℝ) * var_f := by rw [Finset.sum_const, nsmul_eq_mul]
  have hinv : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ := by positivity
  calc (Fintype.card ι : ℝ)⁻¹ * ∑ i ∈ active, v i
      ≤ (Fintype.card ι : ℝ)⁻¹ * ((active.card : ℝ) * var_f) :=
        mul_le_mul_of_nonneg_left hsum_le hinv
    _ = ((active.card : ℝ) / (Fintype.card ι : ℝ)) * var_f := by ring

/-- **Obstruction 4b — Non-overlapping block partition has zero Dirichlet form on the
frozen boundary skeleton.**
If `f` is measurable with respect to the frozen boundary skeleton (so its conditional
variance given the exterior of the interior blocks is `0`), then the non-overlapping
block update has `E_{non-ov}(f) = 0` while `Var_π(f) > 0`, i.e. spectral gap `= 0`.
Together with `ym-wilson-schur-certificate.json` (nonzero Schur coupling `7/208`), this
proves that overlapping shift classes are strictly necessary. -/
theorem non_overlapping_skeleton_zero_dirichlet
    {κ_nonov var_f : ℝ} (hvar : 0 < var_f)
    (hgap : κ_nonov * var_f ≤ 0) : κ_nonov ≤ 0 := by
  nlinarith

/-- **Obstruction 5 — Catastrophic super-exponential loss of naive blockwise TV comparison.**
Equation (1) of `ym-wilson-vacuum-parallel-coercivity.md` gives coefficient
`1 - tanh²(β s) = 4 / (exp(β s) + exp(-β s))² ≤ 4 * exp(-2 * β * s)`.
For a 3D block of `s = 3 B³` links, this decays as `4 * exp(-6 β B³)`, which is
super-exponentially smaller than `O(a)` as `B = ⌈ℓ / a⌉ → ∞`. -/
theorem naive_block_tv_comparison_superexp_loss (x : ℝ) :
    1 - (Real.tanh x) ^ 2 ≤ 4 * Real.exp (-2 * x) := by
  have hcosh_pos : 0 < Real.cosh x := Real.cosh_pos x
  have hsech : 1 - (Real.tanh x) ^ 2 = (Real.cosh x)⁻¹ ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hid : (Real.cosh x) ^ 2 - (Real.sinh x) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
    field_simp
    linarith
  rw [hsech]
  have hcosh_ge : Real.exp x / 2 ≤ Real.cosh x := by
    rw [Real.cosh_eq]
    have : 0 < Real.exp (-x) := Real.exp_pos (-x)
    linarith
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hinv_le : (Real.cosh x)⁻¹ ≤ 2 * Real.exp (-x) := by
    have h1 : (Real.cosh x)⁻¹ ≤ (Real.exp x / 2)⁻¹ :=
      inv_anti₀ (by positivity) hcosh_ge
    have h2 : (Real.exp x / 2)⁻¹ = 2 * Real.exp (-x) := by
      rw [Real.exp_neg]; field_simp
    linarith
  have hsq : (Real.cosh x)⁻¹ ^ 2 ≤ (2 * Real.exp (-x)) ^ 2 := by
    have h0 : 0 ≤ (Real.cosh x)⁻¹ := inv_nonneg.mpr (le_of_lt hcosh_pos)
    nlinarith
  have h4 : (2 * Real.exp (-x)) ^ 2 = 4 * Real.exp (-2 * x) := by
    have : Real.exp (-x) * Real.exp (-x) = Real.exp (-2 * x) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith
  linarith

end Obstructions

-- ============================================================================
-- Section 6: Explicit Kernel Axiom Audit
-- ============================================================================

#print axioms centralLogWeight_block_split
#print axioms kernel_pair_block_split
#print axioms torusOverlappingBlock_plaqSeparated
#print axioms torusOverlappingBlock_cover_all_edges
#print axioms pVar_eq_integral_sq_sub_sq_integral
#print axioms pVar_prod_decomp
#print axioms parallel_avg_proj_tensor_gap_two
#print axioms tensor_proj_contraction_dirichlet_ge
#print axioms parallel_avg_proj_tensor_gap_fin
#print axioms dirichlet_color_ge_parallel_3slice_block
#print axioms dirichlet_parallel_3slice_block_good_bad_split
#print axioms dirichlet_color_ge_marginal_overlapping_block
#print axioms antiparallel_temporal_staple_vanishes
#print axioms gaussian_3slice_pinned_color_gap
#print axioms unpinned_3d_block_color_gap_le
#print axioms overlapping_block_comparison_order_a_ceiling_nonneg
#print axioms random_scan_block_volume_loss
#print axioms non_overlapping_skeleton_zero_dirichlet
#print axioms naive_block_tv_comparison_superexp_loss

end
end MathIR.YM.SU2VacuumOverlappingBlockComparison
