/-
  MathIR/YM/BalabanStage8LocalBridge.lean
  ---------------------------------------
  Bałaban programme, Stage 8 (bridge round 2, 2026-12-02).  Toolchain: the `math_ir` package's
  `leanprover/lean4:v4.32.0`, Mathlib.
  Imports (not edited): `BalabanStage7ExactDensity` (hence Stages 2–6).
  Report: `ym_bridge_round2/BALABAN_STAGE8_REPORT.md`.

  Goal: remove the volume dependence of Stages 6–7 where it is an artefact of a global argument,
  and state the comparison LOCALLY (per block), the form Bałaban's estimates take.

  Kernel-checked (axioms `propext, Classical.choice, Quot.sound` only):
  A. LOCAL COERCIVITY.  `greg_local`: block-local linear regularity for any abelian group with a
     size function (a free link's value is bounded by the curls in its own block and its forward
     neighbour only).  `greg_sum_sq` / `greg_block`: ℓ² Poincaré, globally and per block, with the
     constant `2 d s^d regConst²`.  `axialK_coercive_loc`: `c_loc ‖y‖² ≤ ⟨y,Ky⟩`,
     `c_loc(d,s) = s²/(4 d s^d regConst²)` (Stage 6's `axCoerc ∝ 1/|Free|` is replaced).
     `axialK_inv_diag_le_loc`: `(K⁻¹)ᵢᵢ ≤ 1/c_loc`.  `axialK_inv_decay` (Combes–Thomas via Stage 2's
     `sym_combes_thomas`): `|K⁻¹ᵢⱼ| ≤ (2/c_loc) e^{−η(d,s)|xᵢ−xⱼ|₁/s}`, `η = √(c_loc/(128 d))`.
  B. LOCAL FOLD.  `ℤ/2` instance of the same regularity (`card_flip_le_odd`), the sign identity
     `wilsonDev_sg`, and `foldGap`: on the box every sign pattern costs `≥ |F|/K_f`,
     `K_f = 4 d s^d regConst²`.  `foldRel_le_prod`: `fold ≤ (1 + e^{−β/K_f})^{|FL|}` (no `2^{|FL|}`,
     no `e^{+quadBd}`).  `exactAxialDensity8` / `bridgeAt8`: the global bridge with
     `δ₈ = δ₆ + |FL| log(1 + e^{−β/K_f})`.
  C. LOCAL SPECIFICATION AND LOCAL BRIDGE.  For a block `q`: the one-block specification at the
     trivial exterior `spec` (law of the block's free links when every other link is `1`), its
     chart law `locLaw`, the block precision `Kq` (principal submatrix of `K`) and `gaussB =
     N(0, Kq⁻¹)`.  `locLaw_density`, `wLoc_eq` (`w = r_q e^{−V_q}`, `r_q` built from the BLOCK
     normaliser only), `VLoc_bound` (`|V_q| ≤ δ_loc(β,p)` on the block box), `ZlowLoc_le_specZ`
     (N-independent lower bound on the block normaliser), `hemiB_le`, `largeFieldB_le`,
     `gaussB_tail_le`.  `localBridgeAt`: a `LocalBridge d s N q β p δ_loc ε_loc` for every `N`,
     every block `q`, with `δ_loc`, `ε_loc` functions of `(d, s, β, p)` only.  HEADLINE
     `localBridge_eventually`: one β-threshold for all `N` and all blocks, `δ_loc, ε_loc → 0` along
     `p = β^{1/8}`.  `condLaw5_DLR`: the one-block kernel family `specK` is consistent with the
     exact coarse-conditioned law, i.e. it is A VERSION of the block's conditional law given its
     exterior (determined only for a.e. exterior); `spec_eq_specK`: `spec` is the explicit-formula
     Gibbs specification at the exterior `≡ 1`, which is a null exterior, singled out only by the
     formula (and by continuity in `e`, NOT proved); `specK_local` (the kernel depends on the exterior only
     through the links of plaquettes touching the block: far factors cancel with the normaliser).

  classification: derived_lemma.  Classical.
  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - Trivial exterior only for the local bridge: `localBridgeAt` is proved for the block's
    conditional law at exterior `≡ 1` (coarse field `1`).  The kernel `specK` is defined for every
    exterior and is DLR-consistent, but no estimate is proved uniformly over small-field exteriors
    (that needs a covariant `K_q(e)`, a linear term, and the Stage 4 regularity at a nontrivial
    boundary).  Since a single exterior is a null event, the trivial-exterior bound is a statement
    about the canonical Gibbs specification at that boundary condition, not an a.e. bound, and
    continuity of `e ↦ specK e` would not make it one.  Typical exteriors at large `β` deviate by
    `O(1/√c_loc) ≈ O(10²)` in block units, so the mean of the conditional Gaussian moves by about
    its own width: the `e ≡ 1` bridge is not even approximately the typical conditional law.
  - At `e ≡ 1` the block law involves only plaquettes touching the block, i.e. it is the same
    finite-dimensional measure for every `N` (up to the small-torus wrap at `N = 1, 2`): the
    N-uniformity of the LOCAL bridge is largely automatic by locality.  The non-trivial N-uniform
    content is the coercivity and Combes–Thomas decay of the global `K` (`axialK_coercive_loc`,
    `axialK_inv_decay`) and the per-link global fold bound.  The decay bound
    `(2/c_loc)e^{−η r/s}` beats the trivial `1/c_loc` only for `η r/s > ln 2`, i.e.
    `r/s ≳ 2,635` block units (`N ≳ 1,300` at `d = 4`).
  - The constants are N-uniform but astronomically weak (`c_loc = 3.5·10⁻⁵`, `K_f = 112896`,
    `Z_loc ∝ e^{−8192}` at `d = 4, s = 2`): the local bridge is informative only for
    `β ≳ 10^{34}` (report §5, numerical, not kernel-checked).
  - No polymer/cluster expansion: the global fold and Taylor terms remain extensive (`δ₈`); only
    their per-block versions are uniform.  No RG step, no induction, no UV stability, no mass gap.
  - Does NOT verify `src/mlx2/` inference runtime code (`scope: "mlx2_runtime"` is separate).
-/
import MathIR.YM.BalabanStage7ExactDensity

set_option maxHeartbeats 1000000
set_option autoImplicit false

open scoped BigOperators ENNReal Matrix
open Finset
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.BalabanStage8

open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage4Regularity
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage6
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar

variable {d s N : ℕ} [NeZero s] [NeZero N]

/-! ## Part A. Block-local linear regularity, for any abelian group with a size function -/

section Generic

variable {G : Type*} [AddCommGroup G]

/-- A size function on an abelian group: `ν 0 = 0`, subadditive, even.  Instances used below:
`|·|` on `ℝ` (the axial Poincaré inequality) and the Hamming size on `ZMod 2` (the fold term). -/
structure IsSize (ν : G → ℝ) : Prop where
  zero : ν 0 = 0
  add : ∀ a b, ν (a + b) ≤ ν a + ν b
  neg : ∀ a, ν (-a) = ν a

theorem IsSize.nonneg {ν : G → ℝ} (h : IsSize ν) (a : G) : 0 ≤ ν a := by
  have := h.add a (-a)
  rw [add_neg_cancel, h.zero, h.neg] at this
  linarith

theorem IsSize.sub {ν : G → ℝ} (h : IsSize ν) (a b : G) : ν (a - b) ≤ ν a + ν b := by
  rw [sub_eq_add_neg]; exact (h.add a (-b)).trans (by rw [h.neg])

/-- Group-valued linear plaquette (curl), any orientation. -/
def gcurl (f : Link d s N → G) (x : Site d s N) (κ μ : Fin d) : G :=
  f (x, κ) + f (x + unitVec κ, μ) - f (x + unitVec μ, κ) - f (x, μ)

variable {ν : G → ℝ}

/-- **Block-local linear regularity inside one block.**  Only plaquettes based in the block `q`
are used. -/
theorem greg_internal (hν : IsSize ν) (f : Link d s N → G) (hT : ∀ ℓ, IsTree ℓ → f ℓ = 0) {M : ℝ}
    (q : Block d N) (hP : ∀ x κ μ, blk x = q → ν (gcurl f x κ μ) ≤ M)
    (μ : Fin d) : ∀ (n : ℕ) (r : Cell d s), (r μ).val + 1 < s →
      ∑ j ∈ Finset.univ.filter (· < μ), (r j).val = n →
      ν (f (siteEquiv s N d (q, r), μ)) ≤ n * M := by
  intro n
  induction n with
  | zero =>
    intro r hμ hsum
    have hz : ∀ j < μ, (r j).val = 0 := fun j hj =>
      (Finset.sum_eq_zero_iff.mp hsum) j (by simp [hj])
    rw [hT _ ((isTree_siteEquiv q r μ).mpr ⟨hz, hμ⟩), hν.zero]; simp
  | succ n ih =>
    intro r hμ hsum
    set T := Finset.univ.filter fun j : Fin d => j < μ ∧ (r j).val ≠ 0 with hT'
    have hTne : T.Nonempty := by
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty] at hcon
      have : ∑ j ∈ Finset.univ.filter (· < μ), (r j).val = 0 :=
        Finset.sum_eq_zero fun j hj => by
          by_contra hne
          have : j ∈ T := by simp only [hT', Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2, hne⟩
          rw [hcon] at this; simp at this
      omega
    set κ := T.min' hTne with hκ
    have hκT : κ ∈ T := Finset.min'_mem T hTne
    simp only [hT', Finset.mem_filter] at hκT
    obtain ⟨-, hκμ, hκ0⟩ := hκT
    have hmin : ∀ j < κ, (r j).val = 0 := by
      intro j hj
      by_contra hne
      have : κ ≤ j := Finset.min'_le T j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hj hκμ, hne⟩)
      exact absurd hj (not_lt.mpr this)
    set r' := cellPred r κ with hr'
    have hκne : κ ≠ μ := ne_of_lt hκμ
    have hr'μ : r' μ = r μ := cellPred_val_ne (Ne.symm hκne)
    have hr'κ : (r' κ).val + 1 = (r κ).val := by rw [hr', cellPred_val_self]; omega
    have hr'κs : (r' κ).val + 1 < s := by rw [hr'κ]; exact (r κ).isLt
    have hr'μs : (r' μ).val + 1 < s := by rw [hr'μ]; exact hμ
    have hsum' : ∑ j ∈ Finset.univ.filter (· < μ), (r' j).val = n := by
      have := sum_cellPred r κ (Finset.univ.filter (· < μ)) (by simp [hκμ]) hκ0
      rw [show cellPred r κ = r' from rfl] at this
      omega
    have hIH := ih r' hr'μs hsum'
    set x' := siteEquiv s N d (q, r') with hx'
    have hxκ : x' + unitVec κ = siteEquiv s N d (q, r) := by
      rw [hx', ← siteEquiv_update q r' κ (r κ) (by omega), hr', update_cellPred]
    set rμ := Function.update r' μ ⟨(r' μ).val + 1, hr'μs⟩ with hrμ
    have hxμ : x' + unitVec μ = siteEquiv s N d (q, rμ) := by
      rw [hx', ← siteEquiv_update q r' μ ⟨(r' μ).val + 1, hr'μs⟩ rfl]
    have hA : f (x', κ) = 0 := by
      refine hT _ ((isTree_siteEquiv q r' κ).mpr ⟨fun j hj => ?_, hr'κs⟩)
      rw [hr', cellPred_val_ne (ne_of_lt hj)]; exact hmin j hj
    have hC : f (x' + unitVec μ, κ) = 0 := by
      rw [hxμ]
      refine hT _ ((isTree_siteEquiv q rμ κ).mpr ⟨fun j hj => ?_, ?_⟩)
      · rw [hrμ, Function.update_of_ne (ne_of_lt (lt_trans hj hκμ)), hr',
          cellPred_val_ne (ne_of_lt hj)]
        exact hmin j hj
      · rw [hrμ, Function.update_of_ne hκne]; exact hr'κs
    have hp := hP x' κ μ (by rw [hx', blk_siteEquiv])
    have key : f (siteEquiv s N d (q, r), μ) = gcurl f x' κ μ + f (x', μ) := by
      rw [gcurl, hA, hC, hxκ]; abel
    rw [key]
    refine (hν.add _ _).trans ?_
    push_cast
    linarith

theorem greg_internal_le (hν : IsSize ν) (f : Link d s N → G) (hT : ∀ ℓ, IsTree ℓ → f ℓ = 0)
    {M : ℝ} (hM : 0 ≤ M) (q : Block d N) (hP : ∀ x κ μ, blk x = q → ν (gcurl f x κ μ) ≤ M)
    (r : Cell d s) (μ : Fin d) (hμ : (r μ).val + 1 < s) :
    ν (f (siteEquiv s N d (q, r), μ)) ≤ regLen d s * M := by
  refine (greg_internal hν f hT q hP μ _ r hμ rfl).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hM
  exact_mod_cast (sum_filter_lt_le r μ).trans (sum_lt_le_regLen r μ)

/-- **Block-local linear regularity for crossing links**: only plaquettes based in the block `q`
and in its forward neighbour `q + e_μ` are used. -/
theorem greg_cross (hν : IsSize ν) (f : Link d s N → G) (hT : ∀ ℓ, IsTree ℓ → f ℓ = 0)
    (hA : ∀ qμ, f (axLink qμ) = 0) {M : ℝ} (hM : 0 ≤ M)
    (q : Block d N) (μ : Fin d)
    (hP : ∀ x κ μ', (blk x = q ∨ blk x = q + Pi.single μ 1) → ν (gcurl f x κ μ') ≤ M) :
    ∀ (n : ℕ) (r : Cell d s), (r μ).val + 1 = s →
      ∑ j ∈ Finset.univ.filter (· ≠ μ), (r j).val = n →
      ν (f (siteEquiv s N d (q, r), μ)) ≤ n * ((1 + 2 * regLen d s) * M) := by
  have hint : ∀ (q' : Block d N), (q' = q ∨ q' = q + Pi.single μ 1) →
      ∀ (r : Cell d s) (κ : Fin d), (r κ).val + 1 < s →
      ν (f (siteEquiv s N d (q', r), κ)) ≤ regLen d s * M :=
    fun q' hq' r κ h => greg_internal_le hν f hT hM q'
      (fun x κ μ hx => hP x κ μ (by rw [hx]; exact hq')) r κ h
  intro n
  induction n with
  | zero =>
    intro r hμ hsum
    have hr : r = lineCell μ ⟨s - 1, last_lt⟩ := by
      funext j
      by_cases hj : j = μ
      · subst hj; ext; simp [lineCell]; omega
      · have := (Finset.sum_eq_zero_iff.mp hsum) j (by simp [hj])
        ext; simp [lineCell, Function.update_of_ne hj, this]
    have := hA (q, μ)
    simp only [axLink] at this
    rw [hr, this, hν.zero]; simp
  | succ n ih =>
    intro r hμ hsum
    obtain ⟨κ, hκF, hκ0⟩ : ∃ κ ∈ Finset.univ.filter (· ≠ μ), (r κ).val ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [Finset.sum_eq_zero hcon] at hsum; omega
    have hκne : κ ≠ μ := by simpa using hκF
    set r' := cellPred r κ with hr'
    have hr'μ : r' μ = r μ := cellPred_val_ne (Ne.symm hκne)
    have hr'κ : (r' κ).val + 1 = (r κ).val := by rw [hr', cellPred_val_self]; omega
    have hr'κs : (r' κ).val + 1 < s := by rw [hr'κ]; exact (r κ).isLt
    have hsum' : ∑ j ∈ Finset.univ.filter (· ≠ μ), (r' j).val = n := by
      have := sum_cellPred r κ _ hκF hκ0
      rw [show cellPred r κ = r' from rfl] at this
      omega
    have hIH := ih r' (by rw [hr'μ]; exact hμ) hsum'
    set x' := siteEquiv s N d (q, r') with hx'
    have hxκ : x' + unitVec κ = siteEquiv s N d (q, r) := by
      rw [hx', ← siteEquiv_update q r' κ (r κ) (by omega), hr', update_cellPred]
    have hxμ : x' + unitVec μ =
        siteEquiv s N d (q + Pi.single μ 1, Function.update r' μ 0) :=
      siteEquiv_cross q r' μ (by rw [hr'μ]; exact hμ)
    have hAk := hint q (Or.inl rfl) r' κ hr'κs
    have hC : ν (f (x' + unitVec μ, κ)) ≤ regLen d s * M := by
      rw [hxμ]; refine hint _ (Or.inr rfl) _ κ ?_
      rw [Function.update_of_ne hκne]; exact hr'κs
    have hp := hP x' κ μ (Or.inl (by rw [hx', blk_siteEquiv]))
    have key : f (siteEquiv s N d (q, r), μ) =
        gcurl f x' κ μ - f (x', κ) + f (x' + unitVec μ, κ) + f (x', μ) := by
      rw [gcurl, hxκ]; abel
    have h3 : ν (f (siteEquiv s N d (q, r), μ)) ≤ M + ν (f (x', κ)) + ν (f (x' + unitVec μ, κ)) +
        ν (f (x', μ)) := by
      rw [key]
      refine (hν.add _ _).trans ?_
      refine add_le_add ?_ le_rfl
      refine (hν.add _ _).trans ?_
      refine add_le_add ?_ le_rfl
      refine (hν.sub _ _).trans ?_
      linarith
    push_cast
    have hL : (0 : ℝ) ≤ regLen d s := by positivity
    nlinarith

/-- **Block-local linear regularity (pointwise)**: a `G`-valued 1-form vanishing on the tree and
axis links obeys `ν(f(x,μ)) ≤ regConst(d,s) · M` as soon as every plaquette based in the block of
`x` or in its forward neighbour in direction `μ` has size `≤ M`.  No other plaquette is used:
the bound is LOCAL. -/
theorem greg_local (hν : IsSize ν) (f : Link d s N → G) (hT : ∀ ℓ, IsTree ℓ → f ℓ = 0)
    (hA : ∀ qμ, f (axLink qμ) = 0) {M : ℝ} (hM : 0 ≤ M) (x : Site d s N) (μ : Fin d)
    (hP : ∀ y κ μ', (blk y = blk x ∨ blk y = blk x + Pi.single μ 1) → ν (gcurl f y κ μ') ≤ M) :
    ν (f (x, μ)) ≤ regConst d s * M := by
  obtain ⟨⟨q, r⟩, rfl⟩ := (siteEquiv s N d).surjective x
  rw [blk_siteEquiv] at hP
  have hr := (r μ).isLt
  have hL : (0 : ℝ) ≤ regLen d s := by positivity
  rcases Nat.lt_or_ge ((r μ).val + 1) s with h | h
  · refine (greg_internal_le hν f hT hM q (fun y κ μ' hy => hP y κ μ' (Or.inl hy)) r μ h).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hM
    unfold regConst; push_cast; nlinarith
  · have hc := greg_cross hν f hT hA hM q μ hP _ r (by omega) rfl
    refine hc.trans ?_
    have h1 : ((∑ j ∈ Finset.univ.filter (· ≠ μ), (r j).val : ℕ) : ℝ) ≤ regLen d s := by
      exact_mod_cast sum_lt_le_regLen r μ
    have h2 : 0 ≤ (1 + 2 * (regLen d s : ℝ)) * M := by positivity
    calc _ ≤ (regLen d s : ℝ) * ((1 + 2 * regLen d s) * M) := mul_le_mul_of_nonneg_right h1 h2
      _ = _ := by unfold regConst; push_cast; ring

/-- Curl energy of `f` in the plaquettes based in block `q` (all ordered direction pairs). -/
noncomputable def blockE (ν : G → ℝ) (f : Link d s N → G) (q : Block d N) : ℝ :=
  ∑ y : Site d s N, if blk y = q then ∑ κ : Fin d, ∑ μ : Fin d, ν (gcurl f y κ μ) ^ 2 else 0

theorem blockE_nonneg (f : Link d s N → G) (q : Block d N) : 0 ≤ blockE ν f q :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

theorem sq_gcurl_le_blockE (f : Link d s N → G) (y : Site d s N) (κ μ : Fin d) :
    ν (gcurl f y κ μ) ^ 2 ≤ blockE ν f (blk y) := by
  have h1 : ν (gcurl f y κ μ) ^ 2 ≤ ∑ κ : Fin d, ∑ μ : Fin d, ν (gcurl f y κ μ) ^ 2 :=
    (Finset.single_le_sum (f := fun μ => ν (gcurl f y κ μ) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ μ)).trans (Finset.single_le_sum (f := fun κ => ∑ μ : Fin d,
        ν (gcurl f y κ μ) ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ κ))
  refine h1.trans ?_
  have := Finset.single_le_sum (f := fun y' : Site d s N => if blk y' = blk y then
    ∑ κ : Fin d, ∑ μ : Fin d, ν (gcurl f y' κ μ) ^ 2 else 0)
    (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ y)
  simpa [blockE] using this

/-- **Block-local Poincaré, pointwise ℓ² form**: `ν(f(x,μ))² ≤ regConst² (E_q + E_{q+e_μ})`,
`q = blk x`. -/
theorem greg_sq_le (hν : IsSize ν) (f : Link d s N → G) (hT : ∀ ℓ, IsTree ℓ → f ℓ = 0)
    (hA : ∀ qμ, f (axLink qμ) = 0) (x : Site d s N) (μ : Fin d) :
    ν (f (x, μ)) ^ 2 ≤ (regConst d s : ℝ) ^ 2 *
      (blockE ν f (blk x) + blockE ν f (blk x + Pi.single μ 1)) := by
  set S := blockE ν f (blk x) + blockE ν f (blk x + Pi.single μ 1)
  have hS : 0 ≤ S := add_nonneg (blockE_nonneg f _) (blockE_nonneg f _)
  have h := greg_local hν f hT hA (Real.sqrt_nonneg S) x μ fun y κ μ' hy => by
    refine Real.le_sqrt_of_sq_le ?_
    have := sq_gcurl_le_blockE (ν := ν) f y κ μ'
    rcases hy with hy | hy <;> rw [hy] at this <;>
      linarith [blockE_nonneg (ν := ν) f (blk x), blockE_nonneg (ν := ν) f (blk x + Pi.single μ 1)]
  have h2 := pow_le_pow_left₀ (hν.nonneg _) h 2
  rwa [mul_pow, Real.sq_sqrt hS] at h2

end Generic

/-! ### Counting: sums over sites as sums over blocks -/

omit [NeZero s] in
theorem card_cell : Fintype.card (Cell d s) = s ^ d := by simp [Cell]

theorem sum_blk {M : Type*} [AddCommMonoid M] (g : Block d N → M) :
    ∑ x : Site d s N, g (blk x) = (s ^ d) • ∑ q : Block d N, g q := by
  rw [← (siteEquiv s N d).sum_comp, Fintype.sum_prod_type]
  simp only [blk_siteEquiv, Finset.sum_const, Finset.card_univ, card_cell]
  rw [Finset.smul_sum]

theorem sum_blk_ite (q : Block d N) (c : ℝ) :
    ∑ x : Site d s N, (if blk x = q then c else 0) = (s : ℝ) ^ d * c := by
  have h := sum_blk (d := d) (s := s) (N := N) (fun q' : Block d N => if q' = q then c else 0)
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, nsmul_eq_mul] at h
  rw [h]; push_cast; ring

theorem sum_blockE {G : Type*} [AddCommGroup G] (ν : G → ℝ) (f : Link d s N → G) :
    ∑ q : Block d N, blockE ν f q =
      ∑ y : Site d s N, ∑ κ : Fin d, ∑ μ : Fin d, ν (gcurl f y κ μ) ^ 2 := by
  unfold blockE
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_ite_eq]; simp

theorem sum_blockE_shift {G : Type*} [AddCommGroup G] (ν : G → ℝ) (f : Link d s N → G)
    (c : Block d N) : ∑ q : Block d N, blockE ν f (q + c) = ∑ q : Block d N, blockE ν f q :=
  Fintype.sum_equiv (Equiv.addRight c) _ _ fun _ => rfl

/-- **Block-local Poincaré, summed (ℓ² form, N-uniform constant)**: for a `G`-valued 1-form
vanishing on the tree and axis links,
`∑_ℓ ν(f_ℓ)² ≤ 2 d s^d regConst² · ∑_{x,κ,μ} ν((df)_{x,κ,μ})²`.
The constant `2 d s^d regConst(d,s)²` does not depend on `N`. -/
theorem greg_sum_sq {G : Type*} [AddCommGroup G] {ν : G → ℝ} (hν : IsSize ν)
    (f : Link d s N → G) (hT : ∀ ℓ, IsTree ℓ → f ℓ = 0) (hA : ∀ qμ, f (axLink qμ) = 0) :
    ∑ ℓ : Link d s N, ν (f ℓ) ^ 2 ≤ 2 * d * (s : ℝ) ^ d * (regConst d s : ℝ) ^ 2 *
      ∑ y : Site d s N, ∑ κ : Fin d, ∑ μ : Fin d, ν (gcurl f y κ μ) ^ 2 := by
  set Et := ∑ y : Site d s N, ∑ κ : Fin d, ∑ μ : Fin d, ν (gcurl f y κ μ) ^ 2
  rw [Fintype.sum_prod_type]
  calc ∑ x : Site d s N, ∑ μ : Fin d, ν (f (x, μ)) ^ 2
      ≤ ∑ x : Site d s N, ∑ μ : Fin d, (regConst d s : ℝ) ^ 2 *
          (blockE ν f (blk x) + blockE ν f (blk x + Pi.single μ 1)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ => greg_sq_le hν f hT hA x μ
    _ = (regConst d s : ℝ) ^ 2 * ∑ μ : Fin d, ∑ x : Site d s N,
          (blockE ν f (blk x) + blockE ν f (blk x + Pi.single μ 1)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum]
    _ = (regConst d s : ℝ) ^ 2 * ∑ _μ : Fin d, (2 * (s : ℝ) ^ d * Et) := by
        congr 1
        refine Finset.sum_congr rfl fun μ _ => ?_
        have h2 := sum_blk (d := d) (s := s) (N := N) (fun q => blockE ν f (q + Pi.single μ 1))
        rw [Finset.sum_add_distrib, sum_blk (fun q => blockE ν f q), h2, sum_blockE_shift,
          sum_blockE]
        simp only [nsmul_eq_mul]; push_cast; ring
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Block-local Poincaré, per block**: the free-link energy of ONE block is controlled by the
curl energy of that block and its `d` forward neighbours:
`∑_{blk x = q, μ} ν(f(x,μ))² ≤ s^d regConst² ∑_μ (E_q + E_{q+e_μ})`. -/
theorem greg_block {G : Type*} [AddCommGroup G] {ν : G → ℝ} (hν : IsSize ν)
    (f : Link d s N → G) (hT : ∀ ℓ, IsTree ℓ → f ℓ = 0) (hA : ∀ qμ, f (axLink qμ) = 0)
    (q : Block d N) :
    ∑ x : Site d s N, (if blk x = q then ∑ μ : Fin d, ν (f (x, μ)) ^ 2 else 0) ≤
      (s : ℝ) ^ d * (regConst d s : ℝ) ^ 2 *
        ∑ μ : Fin d, (blockE ν f q + blockE ν f (q + Pi.single μ 1)) := by
  calc ∑ x : Site d s N, (if blk x = q then ∑ μ : Fin d, ν (f (x, μ)) ^ 2 else 0)
      ≤ ∑ x : Site d s N, (if blk x = q then (regConst d s : ℝ) ^ 2 *
          ∑ μ : Fin d, (blockE ν f q + blockE ν f (q + Pi.single μ 1)) else 0) := by
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs with hx
        · rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun μ _ => ?_
          have := greg_sq_le hν f hT hA x μ
          rwa [hx] at this
        · exact le_rfl
    _ = ∑ x : Site d s N, (fun q' : Block d N => if q' = q then (regConst d s : ℝ) ^ 2 *
          ∑ μ : Fin d, (blockE ν f q + blockE ν f (q + Pi.single μ 1)) else 0) (blk x) := rfl
    _ = _ := by
        rw [sum_blk_ite]; ring

/-! ## Part A2. N-uniform coercivity of the axial precision and Combes–Thomas decay -/

theorem isSize_abs : IsSize (fun a : ℝ => |a|) := ⟨abs_zero, abs_add_le, abs_neg⟩

omit [NeZero s] [NeZero N] in
theorem gcurl_real (f : Link d s N → ℝ) (x : Site d s N) (κ μ : Fin d) :
    gcurl f x κ μ = lcurl f x κ μ := rfl

/-- Ordered-pair curl energy at a site `≤ 2 ×` the `κ < μ` curl-matrix energy. -/
theorem sum_sq_lcurl_le (y : FreeIdx d s N → ℝ) (α : Fin 3) (x : Site d s N) :
    ∑ κ : Fin d, ∑ μ : Fin d, (lcurl (fun ℓ => ext0 y (ℓ, α)) x κ μ) ^ 2 ≤
      2 * ∑ κ : Fin d, ∑ μ : Fin d,
        ((curlMat (d := d) (s := s) (N := N)) *ᵥ ext0 y) ((x, κ, μ), α) ^ 2 := by
  set g : Fin d → Fin d → ℝ := fun κ μ => lcurl (fun ℓ => ext0 y (ℓ, α)) x κ μ with hg
  set e : Fin d → Fin d → ℝ := fun κ μ =>
    ((curlMat (d := d) (s := s) (N := N)) *ᵥ ext0 y) ((x, κ, μ), α) with he
  have he' : ∀ κ μ, e κ μ = if κ < μ then g κ μ else 0 := fun κ μ => by
    simp only [he, hg, curlMat_mulVec, lcurl]
  have hanti : ∀ κ μ, g μ κ = -g κ μ := fun κ μ => by simp only [hg, lcurl]; ring
  have hpt : ∀ κ μ, g κ μ ^ 2 ≤ e κ μ ^ 2 + e μ κ ^ 2 := by
    intro κ μ
    rcases lt_trichotomy κ μ with h | h | h
    · rw [he' κ μ, if_pos h]; nlinarith [sq_nonneg (e μ κ)]
    · subst h; have := hanti κ κ; have : g κ κ = 0 := by linarith
      rw [this]; nlinarith [sq_nonneg (e κ κ)]
    · rw [he' μ κ, if_pos h, hanti κ μ]; nlinarith [sq_nonneg (e κ μ)]
  calc ∑ κ, ∑ μ, g κ μ ^ 2 ≤ ∑ κ, ∑ μ, (e κ μ ^ 2 + e μ κ ^ 2) :=
        Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun μ _ => hpt κ μ
    _ = 2 * ∑ κ, ∑ μ, e κ μ ^ 2 := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun κ μ => e μ κ ^ 2)]; ring

theorem sum_sq_ext0 (y : FreeIdx d s N → ℝ) :
    ∑ i, y i ^ 2 = ∑ α : Fin 3, ∑ ℓ : Link d s N, ext0 y (ℓ, α) ^ 2 := by
  rw [Finset.sum_comm, ← Fintype.sum_prod_type',
    ← Fintype.sum_subtype_add_sum_subtype (fun p : AdjForm d s N => IsFree p.1)]
  have h0 : ∑ a : {a : AdjForm d s N // ¬ IsFree a.1}, ext0 y a.val ^ 2 = 0 :=
    Finset.sum_eq_zero fun a _ => by simp [ext0, a.2]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ext0, i.2]

theorem curlEnergy_split (y : FreeIdx d s N → ℝ) :
    curlEnergy y = ∑ α : Fin 3, ∑ x : Site d s N, ∑ κ : Fin d, ∑ μ : Fin d,
      ((curlMat (d := d) (s := s) (N := N)) *ᵥ ext0 y) ((x, κ, μ), α) ^ 2 := by
  unfold curlEnergy
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]

/-- **Axial Poincaré inequality, ℓ² form, N-uniform constant**:
`‖y‖² ≤ 4 d s^d regConst² · curlEnergy(y)`. -/
theorem sum_sq_le_curlEnergy_loc (y : FreeIdx d s N → ℝ) :
    ∑ i, y i ^ 2 ≤ 4 * d * (s : ℝ) ^ d * (regConst d s : ℝ) ^ 2 * curlEnergy y := by
  rw [sum_sq_ext0, curlEnergy_split, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hT : ∀ ℓ, IsTree ℓ → ext0 y (ℓ, α) = 0 := fun ℓ hℓ => by simp [ext0, IsFree, hℓ]
  have hA : ∀ qμ, ext0 y (axLink (s := s) qμ, α) = 0 := fun qμ => by simp [ext0, IsFree, IsAx]
  have h := greg_sum_sq isSize_abs (fun ℓ => ext0 y (ℓ, α)) hT hA
  simp only [sq_abs, gcurl_real] at h
  refine h.trans ?_
  have h2 : ∑ x : Site d s N, ∑ κ : Fin d, ∑ μ : Fin d,
      lcurl (fun ℓ => ext0 y (ℓ, α)) x κ μ ^ 2 ≤ 2 * ∑ x : Site d s N, ∑ κ : Fin d, ∑ μ : Fin d,
        ((curlMat (d := d) (s := s) (N := N)) *ᵥ ext0 y) ((x, κ, μ), α) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ => sum_sq_lcurl_le y α x
  have hc : 0 ≤ 2 * (d : ℝ) * (s : ℝ) ^ d * (regConst d s : ℝ) ^ 2 := by positivity
  calc _ ≤ 2 * (d : ℝ) * (s : ℝ) ^ d * (regConst d s : ℝ) ^ 2 * (2 * ∑ x : Site d s N,
        ∑ κ : Fin d, ∑ μ : Fin d,
          ((curlMat (d := d) (s := s) (N := N)) *ᵥ ext0 y) ((x, κ, μ), α) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 hc
    _ = _ := by ring

/-- **The N-uniform axial coercivity constant** `c_loc(d,s) = s² / (4 d s^d regConst(d,s)²)`.
It does not depend on `N` (Stage 6's `axCoerc = s²/(|Free| regConst²)` decays like `N^{−d}`). -/
noncomputable def coercLoc (d s : ℕ) : ℝ :=
  (s : ℝ) ^ 2 / (4 * d * (s : ℝ) ^ d * (regConst d s : ℝ) ^ 2)

/-- **PRIORITY 1 (local coercivity, N-uniform):** `c_loc(d,s) ‖y‖² ≤ ⟨y, K y⟩`. -/
theorem axialK_coercive_loc (y : FreeIdx d s N → ℝ) :
    coercLoc d s * ∑ i, y i ^ 2 ≤ y ⬝ᵥ ((axialK (d := d) (s := s) (N := N)) *ᵥ y) := by
  rw [axialK_quad]
  have h := sum_sq_le_curlEnergy_loc y
  set D := 4 * (d : ℝ) * (s : ℝ) ^ d * (regConst d s : ℝ) ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  unfold coercLoc
  rw [← hD]
  rcases hD0.eq_or_lt with h0 | h0
  · rw [← h0, div_zero, zero_mul]
    exact mul_nonneg (by positivity) (curlEnergy_nonneg y)
  · rw [div_mul_eq_mul_div, div_le_iff₀ h0]
    have hs : (0 : ℝ) ≤ (s : ℝ) ^ 2 := by positivity
    calc (s : ℝ) ^ 2 * ∑ i, y i ^ 2 ≤ (s : ℝ) ^ 2 * (D * curlEnergy y) :=
          mul_le_mul_of_nonneg_left h hs
      _ = _ := by unfold curlEnergy; ring

omit [NeZero s] in
theorem coercLoc_pos (hs : 2 ≤ s) (hd : 2 ≤ d) : 0 < coercLoc d s := by
  unfold coercLoc
  have := regConst_pos hs hd
  have : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  positivity

/-- **N-uniform diagonal of the axial propagator**: `(K⁻¹)_{ii} ≤ 1/c_loc(d,s)`. -/
theorem axialK_inv_diag_le_loc (hs : 2 ≤ s) (hd : 2 ≤ d) (i : FreeIdx d s N) :
    (axialK (d := d) (s := s) (N := N))⁻¹ i i ≤ 1 / coercLoc d s :=
  inv_diag_le_of_coercive _ ((Matrix.isUnit_iff_isUnit_det _).mp axialK_posDef.isUnit)
    (coercLoc_pos hs hd) (fun f => axialK_coercive_loc f) i

/-! ### Sparsity of `K`: rows have `ℓ¹` norm `≤ 16 d s²` and range 2 -/

/-- The four (link, colour) positions of the plaquette row `P = ((x,μ,ν),α)` of the curl. -/
def plaqPos (P : (Site d s N × Fin d × Fin d) × Fin 3) : Fin 4 → AdjForm d s N :=
  ![((P.1.1, P.1.2.1), P.2), ((P.1.1 + unitVec P.1.2.1, P.1.2.2), P.2),
    ((P.1.1 + unitVec P.1.2.2, P.1.2.1), P.2), ((P.1.1, P.1.2.2), P.2)]

omit [NeZero s] [NeZero N] in
theorem abs_curlMat_le (P : (Site d s N × Fin d × Fin d) × Fin 3) (q : AdjForm d s N) :
    |curlMat (d := d) (s := s) (N := N) P q| ≤
      ∑ k : Fin 4, if q = plaqPos P k then (1 : ℝ) else 0 := by
  obtain ⟨⟨x, μ, ν⟩, α⟩ := P
  obtain ⟨ℓ, β⟩ := q
  simp only [curlMat, Fin.sum_univ_four, plaqPos, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  split_ifs <;> simp_all
  positivity

theorem sum_ite_plaqPos (P : (Site d s N × Fin d × Fin d) × Fin 3) (k : Fin 4) :
    ∑ q : AdjForm d s N, (if q = plaqPos P k then (1 : ℝ) else 0) = 1 := by
  rw [Finset.sum_ite_eq']; simp

theorem sum_abs_curlMat_col (P : (Site d s N × Fin d × Fin d) × Fin 3) :
    ∑ q : AdjForm d s N, |curlMat (d := d) (s := s) (N := N) P q| ≤ 4 := by
  calc _ ≤ ∑ q : AdjForm d s N, ∑ k : Fin 4, (if q = plaqPos P k then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun q _ => abs_curlMat_le P q
    _ = 4 := by
        rw [Finset.sum_comm]; simp only [sum_ite_plaqPos]; simp

/-- Each (link, colour) occupies a given position of at most `d` plaquette rows. -/
theorem card_plaqPos_le (q : AdjForm d s N) (k : Fin 4) :
    (Finset.univ.filter fun P : (Site d s N × Fin d × Fin d) × Fin 3 => q = plaqPos P k).card ≤ d := by
  set key : (Site d s N × Fin d × Fin d) × Fin 3 → Fin d := fun P =>
    if k = 0 ∨ k = 2 then P.1.2.2 else P.1.2.1 with hkey
  have hinj : Set.InjOn key
      ↑(Finset.univ.filter fun P : (Site d s N × Fin d × Fin d) × Fin 3 => q = plaqPos P k) := by
    rintro ⟨⟨x, μ, ν⟩, α⟩ hP ⟨⟨x', μ', ν'⟩, α'⟩ hP' hk
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hP hP'
    have h := hP.symm.trans hP'
    fin_cases k <;> simp [hkey, plaqPos] at hk h ⊢
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; subst hk; simp
    · obtain ⟨⟨h1, rfl⟩, rfl⟩ := h; subst hk; simpa using h1
    · obtain ⟨⟨h1, rfl⟩, rfl⟩ := h; subst hk; simpa using h1
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; subst hk; simp
  have := Finset.card_le_card_of_injOn key (fun _ _ => Finset.mem_univ _) hinj
  simpa using this

theorem sum_abs_curlMat_row (q : AdjForm d s N) :
    ∑ P : (Site d s N × Fin d × Fin d) × Fin 3, |curlMat (d := d) (s := s) (N := N) P q| ≤ 4 * d := by
  calc _ ≤ ∑ P : (Site d s N × Fin d × Fin d) × Fin 3, ∑ k : Fin 4,
        (if q = plaqPos P k then (1 : ℝ) else 0) := Finset.sum_le_sum fun P _ => abs_curlMat_le P q
    _ = ∑ k : Fin 4, ((Finset.univ.filter fun P : (Site d s N × Fin d × Fin d) × Fin 3 =>
          q = plaqPos P k).card : ℝ) := by
        rw [Finset.sum_comm]; simp [Finset.sum_boole]
    _ ≤ ∑ _k : Fin 4, (d : ℝ) := Finset.sum_le_sum fun k _ => by exact_mod_cast card_plaqPos_le q k
    _ = 4 * d := by simp

theorem tdist_of_curlMat_ne (P : (Site d s N × Fin d × Fin d) × Fin 3) (q : AdjForm d s N)
    (h : curlMat (d := d) (s := s) (N := N) P q ≠ 0) : tdist P.1.1 q.1.1 ≤ 1 := by
  have hb := abs_curlMat_le P q
  obtain ⟨k, hk⟩ : ∃ k, q = plaqPos P k := by
    by_contra hcon
    push Not at hcon
    have : ∑ k : Fin 4, (if q = plaqPos P k then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [hcon k]
    rw [this] at hb
    exact h (abs_nonpos_iff.mp hb)
  subst hk
  obtain ⟨⟨x, μ, ν⟩, α⟩ := P
  fin_cases k <;> simp [plaqPos, BalabanStage1BlockPropagator.tdist_self, tdist_add_unitVec_le]

theorem axialK_apply (i j : FreeIdx d s N) :
    axialK (d := d) (s := s) (N := N) i j =
      (s : ℝ) ^ 2 * ∑ P, curlMat (d := d) (s := s) (N := N) P i.1 *
        curlMat (d := d) (s := s) (N := N) P j.1 := by
  simp [axialK, Matrix.mul_apply, Matrix.transpose_apply]

/-- **Second-order hopping bound for `K`, N-uniform**: with the block distance `|x−y|₁/s`,
`∑_j |K_ij| (cosh(η ρ_ij) − 1) ≤ 16 d s² (cosh(2η/s) − 1)`. -/
theorem axialK_hop {η : ℝ} (hη : 0 ≤ η) (i : FreeIdx d s N) :
    ∑ j : FreeIdx d s N, |axialK (d := d) (s := s) (N := N) i j| *
        (Real.cosh (η * (tdist i.1.1.1 j.1.1.1 / s)) - 1) ≤
      16 * d * (s : ℝ) ^ 2 * (Real.cosh (2 * η / s) - 1) := by
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  set W := Real.cosh (2 * η / s) - 1 with hW
  have hW0 : 0 ≤ W := by linarith [Real.one_le_cosh (2 * η / s)]
  set w : FreeIdx d s N → ℝ := fun j => Real.cosh (η * (tdist i.1.1.1 j.1.1.1 / s)) - 1 with hw
  have hw0 : ∀ j, 0 ≤ w j := fun j => by
    simp only [hw]; linarith [Real.one_le_cosh (η * (tdist i.1.1.1 j.1.1.1 / s))]
  set a : (Site d s N × Fin d × Fin d) × Fin 3 → AdjForm d s N → ℝ :=
    fun P q => |curlMat (d := d) (s := s) (N := N) P q| with ha
  have ha0 : ∀ P q, 0 ≤ a P q := fun P q => abs_nonneg _
  have hpt : ∀ (j : FreeIdx d s N) P, a P i.1 * a P j.1 * w j ≤ a P i.1 * a P j.1 * W := by
    intro j P
    by_cases h1 : curlMat (d := d) (s := s) (N := N) P i.1 = 0
    · simp [ha, h1]
    by_cases h2 : curlMat (d := d) (s := s) (N := N) P j.1 = 0
    · simp [ha, h2]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (ha0 _ _) (ha0 _ _))
    have hd1 := tdist_of_curlMat_ne P i.1 h1
    have hd2 := tdist_of_curlMat_ne P j.1 h2
    have htri := tdist_triangle i.1.1.1 P.1.1 j.1.1.1
    rw [tdist_comm i.1.1.1 P.1.1] at htri
    have h2' : tdist i.1.1.1 j.1.1.1 ≤ 2 := by linarith
    have := MathIR.YM.BalabanStage2MultiscalePropagator.cosh_mono
      (by have := tdist_nonneg i.1.1.1 j.1.1.1; positivity)
      (show η * (tdist i.1.1.1 j.1.1.1 / s) ≤ 2 * η / s by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hs]; nlinarith)
    simp only [hw, hW]; linarith
  have hK : ∀ j : FreeIdx d s N, |axialK (d := d) (s := s) (N := N) i j| ≤
      (s : ℝ) ^ 2 * ∑ P, a P i.1 * a P j.1 := by
    intro j
    rw [axialK_apply, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    simp only [ha, abs_mul]
  have hcol : ∀ P, ∑ j : FreeIdx d s N, a P j.1 ≤ 4 := by
    intro P
    refine le_trans ?_ (sum_abs_curlMat_col P)
    rw [← Fintype.sum_subtype_add_sum_subtype (fun p : AdjForm d s N => IsFree p.1)
      (fun q => |curlMat (d := d) (s := s) (N := N) P q|)]
    have : 0 ≤ ∑ a : {a : AdjForm d s N // ¬ IsFree a.1},
        |curlMat (d := d) (s := s) (N := N) P a.1| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [ha]
    linarith
  have hrow : ∑ P, a P i.1 ≤ 4 * d := sum_abs_curlMat_row i.1
  calc ∑ j : FreeIdx d s N, |axialK (d := d) (s := s) (N := N) i j| * w j
      ≤ ∑ j : FreeIdx d s N, ((s : ℝ) ^ 2 * ∑ P, a P i.1 * a P j.1) * w j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hK j) (hw0 j)
    _ = (s : ℝ) ^ 2 * ∑ j : FreeIdx d s N, ∑ P, a P i.1 * a P j.1 * w j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, Finset.sum_mul]
    _ ≤ (s : ℝ) ^ 2 * ∑ j : FreeIdx d s N, ∑ P, a P i.1 * a P j.1 * W :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun P _ => hpt j P) (by positivity)
    _ = (s : ℝ) ^ 2 * W * ∑ P, a P i.1 * ∑ j : FreeIdx d s N, a P j.1 := by
        rw [Finset.sum_comm, mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_; ring
    _ ≤ (s : ℝ) ^ 2 * W * ∑ P, a P i.1 * 4 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun P _ =>
          mul_le_mul_of_nonneg_left (hcol P) (ha0 _ _)) (by positivity)
    _ ≤ (s : ℝ) ^ 2 * W * (4 * d * 4) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrow (by norm_num))
          (by positivity)
    _ = _ := by ring

/-- **The N-uniform Combes–Thomas rate** `η(d,s) = √(c_loc(d,s) / (128 d))` (block units). -/
noncomputable def ctRate (d s : ℕ) : ℝ := Real.sqrt (coercLoc d s / (128 * d))

/-- **PRIORITY 1 (N-uniform decay of the axial propagator):** for `s, d ≥ 2` and every `N`,
`|(K⁻¹)_{ij}| ≤ (2/c_loc) · exp(−η(d,s) · |x_i − x_j|₁ / s)`, with `c_loc(d,s)` and `η(d,s)`
independent of `N`. -/
theorem axialK_inv_decay (hs : 2 ≤ s) (hd : 2 ≤ d) (i j : FreeIdx d s N) :
    |(axialK (d := d) (s := s) (N := N))⁻¹ i j| ≤
      (2 / coercLoc d s) * Real.exp (-(ctRate d s * (tdist i.1.1.1 j.1.1.1 / s))) := by
  have hc := coercLoc_pos hs hd
  have hsR : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hη0 : 0 ≤ ctRate d s := Real.sqrt_nonneg _
  have hη2 : ctRate d s ^ 2 = coercLoc d s / (128 * d) := Real.sq_sqrt (by positivity)
  have hcle : coercLoc d s ≤ (s : ℝ) ^ 2 := by
    unfold coercLoc
    have hR := regConst_pos hs hd
    have h1 : (1 : ℝ) ≤ 4 * d * (s : ℝ) ^ d * (regConst d s : ℝ) ^ 2 := by
      have e1 : (1 : ℝ) ≤ (s : ℝ) ^ d := one_le_pow₀ (by linarith)
      have e2 : (1 : ℝ) ≤ (regConst d s : ℝ) ^ 2 := by nlinarith
      have e3 : (1 : ℝ) ≤ 4 * d := by linarith
      have e4 : (1 : ℝ) ≤ (s : ℝ) ^ d * (regConst d s : ℝ) ^ 2 := by nlinarith
      have e5 : 4 * d * (s : ℝ) ^ d * (regConst d s : ℝ) ^ 2 =
          (4 * d) * ((s : ℝ) ^ d * (regConst d s : ℝ) ^ 2) := by ring
      rw [e5]; nlinarith
    exact div_le_self (by positivity) h1
  have ht : |2 * ctRate d s / s| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one hsR]
    have h4 : (2 * ctRate d s) ^ 2 ≤ (s : ℝ) ^ 2 := by
      rw [mul_pow, hη2]
      have : coercLoc d s / (128 * d) ≤ coercLoc d s / 4 :=
        div_le_div_of_nonneg_left hc.le (by norm_num) (by linarith)
      nlinarith
    nlinarith
  have hhop : ∀ x, ∑ y : FreeIdx d s N, |axialK (d := d) (s := s) (N := N) x y| *
      (Real.cosh (ctRate d s * (tdist x.1.1.1 y.1.1.1 / s)) - 1) ≤ coercLoc d s / 2 := by
    intro x
    refine (axialK_hop hη0 x).trans ?_
    have h1 := MathIR.YM.BalabanStage2MultiscalePropagator.cosh_sub_one_le_sq ht
    calc 16 * d * (s : ℝ) ^ 2 * (Real.cosh (2 * ctRate d s / s) - 1)
        ≤ 16 * d * (s : ℝ) ^ 2 * (2 * ctRate d s / s) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 64 * d * ctRate d s ^ 2 := by field_simp; ring
      _ = coercLoc d s / 2 := by rw [hη2]; field_simp; ring
  have hsymm : ∀ x y, axialK (d := d) (s := s) (N := N) x y = axialK y x := fun x y =>
    axialK_posDef.isHermitian.apply y x
  have hcoer : ∀ f : FreeIdx d s N → ℝ, coercLoc d s * ∑ x, f x ^ 2 ≤
      ∑ x, f x * (axialK (d := d) (s := s) (N := N)).mulVec f x := fun f =>
    (axialK_coercive_loc f).trans (le_of_eq rfl)
  have := MathIR.YM.BalabanStage2MultiscalePropagator.sym_combes_thomas
    (axialK (d := d) (s := s) (N := N)) (fun x y => tdist x.1.1.1 y.1.1.1 / s)
    (m := coercLoc d s) (δ := coercLoc d s / 2) hη0 hsymm hcoer
    (fun x => by simp [BalabanStage1BlockPropagator.tdist_self])
    (fun x y z => by
      rw [← sub_div, abs_div, abs_of_pos hsR]
      exact div_le_div_of_nonneg_right (abs_tdist_sub_le _ _ _) hsR.le)
    hhop (by linarith)
  refine (this.2 i j).trans (le_of_eq ?_)
  have : coercLoc d s - coercLoc d s / 2 = coercLoc d s / 2 := by ring
  rw [this]; field_simp

/-! ## Part B. The fold term, per link: a `ℤ/2` local Poincaré inequality -/

/-- Hamming size on `ℤ/2`. -/
def hsz (a : ZMod 2) : ℝ := if a = 0 then 0 else 1

theorem z2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by fin_cases a; exacts [Or.inl rfl, Or.inr rfl]
theorem z2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide
theorem z2_neg (a : ZMod 2) : -a = a := by rcases z2_cases a with rfl | rfl <;> decide

theorem isSize_hsz : IsSize hsz := by
  refine ⟨by simp [hsz], fun a b => ?_, fun a => by rw [z2_neg]⟩
  rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;>
    simp [hsz, z2_one_add_one]

theorem hsz_sq (a : ZMod 2) : hsz a ^ 2 = hsz a := by unfold hsz; split_ifs <;> norm_num

/-- Sign action of `ℤ/2` on `SU(2)`: `sg 0 q = q`, `sg 1 q = −q` (central). -/
def sg (z : ZMod 2) (q : SU2) : SU2 := if z = 0 then q else negQ q

theorem mul_negQ_right (q r : SU2) : SU2.mul q (negQ r) = negQ (SU2.mul q r) := by
  cases q; cases r; simp only [SU2.mul, negQ, SU2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem inv_negQ (q : SU2) : SU2.inv (negQ q) = negQ (SU2.inv q) := by
  cases q; simp only [SU2.inv, negQ]

theorem plaq_sg (a b c e : ZMod 2) (A B C E : SU2) :
    SU2.mul (SU2.mul (SU2.mul (sg a A) (sg b B)) (SU2.inv (sg c C))) (SU2.inv (sg e E)) =
      sg (a + b - c - e) (SU2.mul (SU2.mul (SU2.mul A B) (SU2.inv C)) (SU2.inv E)) := by
  rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;>
    rcases z2_cases c with rfl | rfl <;> rcases z2_cases e with rfl | rfl <;>
    simp [sg, mul_negQ, mul_negQ_right, inv_negQ, MathIR.YM.BalabanStage7.negQ_negQ,
      z2_one_add_one, sub_eq_add_neg]

theorem halfTr_sg (z : ZMod 2) (q : SU2) :
    SU2.halfTr (sg z q) = if z = 0 then SU2.halfTr q else -SU2.halfTr q := by
  unfold sg; split_ifs <;> simp [SU2.halfTr, negQ]

omit [NeZero s] [NeZero N] in
/-- Flipping the links with `f ℓ = 1` flips exactly the plaquettes with odd `ℤ/2` curl. -/
theorem plaqT_sg (f : Link d s N → ZMod 2) (W : Link d s N → SU2) (x : Site d s N) (μ ν : Fin d) :
    plaqT (fun ℓ => sg (f ℓ) (W ℓ)) x μ ν = sg (gcurl f x μ ν) (plaqT W x μ ν) := by
  simp only [plaqT, gcurl]; exact plaq_sg _ _ _ _ _ _ _ _

/-- **Action cost of a sign flip**: `S(sg f · W) − S(W) = ∑_{odd P} 2·½tr(W_P)`. -/
theorem wilsonDev_sg (f : Link d s N → ZMod 2) (W : Link d s N → SU2) :
    wilsonDev (fun ℓ => sg (f ℓ) (W ℓ)) - wilsonDev W =
      ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d,
        if μ < ν ∧ gcurl f x μ ν ≠ 0 then 2 * SU2.halfTr (plaqT W x μ ν) else 0 := by
  unfold wilsonDev
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [plaqT_sg, halfTr_sg]
  by_cases h1 : μ < ν <;> by_cases h2 : gcurl f x μ ν = 0 <;> simp [h1, h2]
  ring

omit [NeZero s] [NeZero N] in
/-- Ordered-pair `ℤ/2` curl count `≤ 2 ×` the `μ < ν` odd-plaquette count. -/
theorem sum_hsz_gcurl_le (f : Link d s N → ZMod 2) (x : Site d s N) :
    ∑ κ : Fin d, ∑ μ : Fin d, hsz (gcurl f x κ μ) ^ 2 ≤
      2 * ∑ κ : Fin d, ∑ μ : Fin d, if κ < μ ∧ gcurl f x κ μ ≠ 0 then (1 : ℝ) else 0 := by
  set e : Fin d → Fin d → ℝ := fun κ μ => if κ < μ ∧ gcurl f x κ μ ≠ 0 then 1 else 0 with he
  have hanti : ∀ κ μ, gcurl f x μ κ = gcurl f x κ μ := fun κ μ => by
    have : gcurl f x μ κ = -gcurl f x κ μ := by simp only [gcurl]; abel
    rw [this, z2_neg]
  have hdiag : ∀ κ, gcurl f x κ κ = 0 := fun κ => by simp only [gcurl]; abel
  have hpt : ∀ κ μ, hsz (gcurl f x κ μ) ^ 2 ≤ e κ μ + e μ κ := by
    intro κ μ
    rw [hsz_sq]
    have he0 : ∀ a b, 0 ≤ e a b := fun a b => by simp only [he]; split_ifs <;> norm_num
    rcases lt_trichotomy κ μ with h | h | h
    · by_cases hg : gcurl f x κ μ = 0
      · rw [hg]; simp only [hsz, if_true]; linarith [he0 κ μ, he0 μ κ]
      · have : e κ μ = 1 := by simp only [he]; rw [if_pos ⟨h, hg⟩]
        rw [this]; unfold hsz; split_ifs
        all_goals linarith [he0 μ κ]
    · subst h; rw [hdiag]; simp only [hsz, if_true]; linarith [he0 κ κ]
    · by_cases hg : gcurl f x κ μ = 0
      · rw [hg]; simp only [hsz, if_true]; linarith [he0 κ μ, he0 μ κ]
      · have : e μ κ = 1 := by simp only [he]; rw [if_pos ⟨h, by rwa [hanti]⟩]
        rw [this]; unfold hsz; split_ifs
        all_goals linarith [he0 κ μ]
  calc ∑ κ, ∑ μ, hsz (gcurl f x κ μ) ^ 2 ≤ ∑ κ, ∑ μ, (e κ μ + e μ κ) :=
        Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun μ _ => hpt κ μ
    _ = 2 * ∑ κ, ∑ μ, e κ μ := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun κ μ => e μ κ)]; ring

/-- The fold constant `K_f(d,s) = 4 d s^d regConst(d,s)²` (N-independent). -/
noncomputable def foldConst (d s : ℕ) : ℝ := 4 * d * (s : ℝ) ^ d * (regConst d s : ℝ) ^ 2

omit [NeZero s] in
theorem foldConst_pos (hs : 2 ≤ s) (hd : 2 ≤ d) : 0 < foldConst d s := by
  unfold foldConst
  have := regConst_pos hs hd
  have : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  positivity

/-- **`ℤ/2` local Poincaré**: a set `F` of flipped links, disjoint from the tree and axis links,
has `|F| ≤ K_f · #{odd plaquettes}`. -/
theorem card_flip_le_odd (f : Link d s N → ZMod 2) (hT : ∀ ℓ, IsTree ℓ → f ℓ = 0)
    (hA : ∀ qμ, f (axLink qμ) = 0) :
    ∑ ℓ : Link d s N, hsz (f ℓ) ≤ foldConst d s *
      ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d,
        if μ < ν ∧ gcurl f x μ ν ≠ 0 then (1 : ℝ) else 0 := by
  have h := greg_sum_sq isSize_hsz f hT hA
  simp only [hsz_sq] at h
  refine h.trans ?_
  have h2 := fun x => sum_hsz_gcurl_le f x
  simp only [hsz_sq] at h2
  have hc : 0 ≤ 2 * (d : ℝ) * (s : ℝ) ^ d * (regConst d s : ℝ) ^ 2 := by positivity
  calc _ ≤ 2 * (d : ℝ) * (s : ℝ) ^ d * (regConst d s : ℝ) ^ 2 * ∑ x : Site d s N,
        2 * ∑ μ : Fin d, ∑ ν : Fin d, (if μ < ν ∧ gcurl f x μ ν ≠ 0 then (1 : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h2 x) hc
    _ = _ := by rw [← Finset.mul_sum]; unfold foldConst; ring

omit [NeZero N] in
/-- On the box (`144 s²p² ≤ β`), every plaquette of the upper-hemisphere configuration has
`1 − ½tr ≤ 1/2`, i.e. `½tr ≥ 1/2`. -/
theorem halfTr_plaq_ge {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β)
    (At : AdjForm d s N → ℝ) (hA : ∀ q, |At q| ≤ p) (x : Site d s N) (μ ν : Fin d) :
    1 / 2 ≤ SU2.halfTr (plaqT (fineCfg (d := d) (s := s) (N := N) β At) x μ ν) := by
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hs0 : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  set η := (s : ℝ) * p / Real.sqrt β with hηdef
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 12 := by
    have hsq : η ^ 2 ≤ (1 / 12) ^ 2 := by
      rw [hηdef, div_pow, Real.sq_sqrt hβ.le, div_le_iff₀ hβ]; nlinarith
    exact (pow_le_pow_iff_left₀ hη0 (by norm_num) (by norm_num : (2 : ℕ) ≠ 0)).mp hsq
  have hcomp : ∀ q, |1 / Real.sqrt β * ((s : ℝ) * At q)| ≤ η := fun q => by
    rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hsβ), abs_of_pos hs0, hηdef]
    rw [div_eq_mul_one_div ((s : ℝ) * p), mul_comm ((s : ℝ) * p)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hA q) hs0.le) (by positivity)
  set a := fun α => 1 / Real.sqrt β * ((s : ℝ) * At ((x, μ), α))
  set b := fun α => 1 / Real.sqrt β * ((s : ℝ) * At ((x + unitVec μ, ν), α))
  set c := fun α => 1 / Real.sqrt β * ((s : ℝ) * At ((x + unitVec ν, μ), α))
  set e := fun α => 1 / Real.sqrt β * ((s : ℝ) * At ((x, ν), α))
  have ht := plaq_taylor a b c e hη1 (fun α => hcomp _) (fun α => hcomp _) (fun α => hcomp _)
    (fun α => hcomp _)
  have hpl : plaqT (fineCfg β At) x μ ν = SU2.mul (SU2.mul (SU2.mul (chartQ a) (chartQ b))
      (SU2.inv (chartQ c))) (SU2.inv (chartQ e)) := by simp only [plaqT, fineCfg_apply]; rfl
  rw [hpl]
  have hsq : ∀ α, (a α + b α - c α - e α) ^ 2 ≤ 16 * η ^ 2 := fun α => by
    have h1 := hcomp ((x, μ), α); have h2 := hcomp ((x + unitVec μ, ν), α)
    have h3 := hcomp ((x + unitVec ν, μ), α); have h4 := hcomp ((x, ν), α)
    have hb : |a α + b α - c α - e α| ≤ 4 * η := by
      have := abs_sub (a α + b α - c α) (e α)
      have := abs_sub (a α + b α) (c α)
      have := abs_add_le (a α) (b α)
      simp only [a, b, c, e] at *
      linarith
    calc _ = |a α + b α - c α - e α| ^ 2 := (sq_abs _).symm
      _ ≤ (4 * η) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
      _ = 16 * η ^ 2 := by ring
  have hQ : (1 / 2) * ∑ α, (a α + b α - c α - e α) ^ 2 ≤ 24 * η ^ 2 := by
    rw [Fin.sum_univ_three]; linarith [hsq 0, hsq 1, hsq 2]
  have h3 := (abs_le.mp ht).2
  have hη3 : 24 * η ^ 2 + 42 * η ^ 3 ≤ 1 / 2 := by
    have : η ^ 2 ≤ 1 / 144 := by nlinarith
    have : η ^ 3 ≤ 1 / 1728 := by nlinarith
    linarith
  linarith

/-- The sign pattern `σ` as a `ℤ/2` 1-form on the links (`1` on the flipped free links). -/
noncomputable def flipForm (σ : BalabanStage7.FL d s N → Bool) : Link d s N → ZMod 2 :=
  fun ℓ => if h : IsFree ℓ then (if σ ⟨⟨ℓ, h.1⟩, h.2⟩ then 0 else 1) else 0

theorem flipForm_tree (σ : BalabanStage7.FL d s N → Bool) :
    ∀ ℓ, IsTree ℓ → flipForm σ ℓ = 0 := fun ℓ h => by simp [flipForm, IsFree, h]

theorem flipForm_ax (σ : BalabanStage7.FL d s N → Bool) :
    ∀ qμ, flipForm σ (axLink (s := s) qμ) = 0 := fun qμ => by simp [flipForm, IsFree, IsAx]

theorem cfgσ_eq_sg (β : ℝ) (σ : BalabanStage7.FL d s N → Bool)
    (y : EuclideanSpace ℝ (FreeIdx d s N)) :
    BalabanStage7.cfgσ β σ y =
      fun ℓ => sg (flipForm σ ℓ) (BalabanStage7.cfgσ β BalabanStage7.allTrue y ℓ) := by
  funext ℓ
  by_cases h : IsFree ℓ
  · simp only [BalabanStage7.cfgσ, BalabanStage7.freeCfg_free _ h, flipForm, dif_pos h]
    simp only [BalabanStage7.liftAll, BalabanStage7.allTrue, BalabanStage7.lift, if_true]
    cases σ ⟨⟨ℓ, h.1⟩, h.2⟩ <;> simp [sg]
  · simp only [BalabanStage7.cfgσ, BalabanStage7.freeCfg_nonfree _ h, flipForm, dif_neg h, sg,
      if_true]

/-- Number of flipped free links, `|F_σ| = #{c : σ c = false}`. -/
noncomputable def nFlip (σ : BalabanStage7.FL d s N → Bool) : ℝ :=
  ∑ c, if σ c then (0 : ℝ) else 1

theorem sum_hsz_flipForm (σ : BalabanStage7.FL d s N → Bool) :
    ∑ ℓ : Link d s N, hsz (flipForm σ ℓ) = nFlip σ := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun ℓ : Link d s N => IsFree ℓ)]
  have h0 : ∑ a : {a : Link d s N // ¬ IsFree a}, hsz (flipForm σ a.1) = 0 :=
    Finset.sum_eq_zero fun a _ => by simp [flipForm, a.2, hsz]
  rw [h0, add_zero, nFlip]
  refine Fintype.sum_equiv
    { toFun := fun ℓ => ⟨⟨ℓ.1, ℓ.2.1⟩, ℓ.2.2⟩
      invFun := fun c => ⟨c.1.1, ⟨c.1.2, c.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun ℓ => ?_
  simp only [flipForm, dif_pos ℓ.2, Equiv.coe_fn_mk]
  split_ifs <;> simp [hsz]

/-- **PRIORITY 3 (per-link fold gap):** on the box, every hemisphere sign pattern `σ` costs
action at least `|F_σ| / K_f`, with `K_f = 4 d s^d regConst²` independent of `N`:
`S(W_σ) − S(W_+) ≥ #{flipped links} / K_f`. -/
theorem foldGap {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β)
    (σ : BalabanStage7.FL d s N → Bool) {y : EuclideanSpace ℝ (FreeIdx d s N)}
    (hy : ∀ i, |y.ofLp i| ≤ p) (hs : 2 ≤ s) (hd : 2 ≤ d) :
    nFlip σ / foldConst d s ≤ wilsonDev (BalabanStage7.cfgσ β σ y) -
      wilsonDev (BalabanStage7.cfgσ β BalabanStage7.allTrue y) := by
  have hK := foldConst_pos (s := s) hs hd
  have hA : ∀ q, |ext0 y.ofLp q| ≤ p := fun q => by
    unfold ext0; split_ifs
    · exact hy _
    · simpa using hp
  rw [cfgσ_eq_sg, wilsonDev_sg]
  have hcnt := card_flip_le_odd (flipForm σ) (flipForm_tree σ) (flipForm_ax σ)
  rw [sum_hsz_flipForm] at hcnt
  rw [div_le_iff₀ hK]
  refine hcnt.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hK.le
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
  split_ifs with h
  · have := halfTr_plaq_ge hβ hp hpβ (ext0 y.ofLp) hA x μ ν
    rw [BalabanStage7.cfgσ_allTrue]; linarith
  · exact le_rfl

theorem sum_univ_prod_bool {ι : Type*} [Fintype ι] (I : Fintype (ι → Bool)) (g : Bool → ℝ) :
    (@Finset.univ (ι → Bool) I).sum (fun σ => ∏ c, g (σ c)) = (g true + g false) ^ Fintype.card ι := by
  classical
  calc (@Finset.univ (ι → Bool) I).sum (fun σ => ∏ c, g (σ c)) = ∏ _c : ι, ∑ b : Bool, g b := by
        convert (Fintype.prod_sum (fun (_ : ι) (b : Bool) => g b)).symm
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.sum_bool]

/-- **PRIORITY 3 (product fold bound):** on the box,
`fold(y) = ∑_σ e^{−β(S(W_σ) − S(W_+))} ≤ (1 + e^{−β/K_f})^{|FL|}`. -/
theorem foldRel_le_prod {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p)
    (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β) {y : EuclideanSpace ℝ (FreeIdx d s N)}
    (hy : ∀ i, |y.ofLp i| ≤ p) (hs : 2 ≤ s) (hd : 2 ≤ d) :
    BalabanStage7.foldRel β y ≤
      (1 + Real.exp (-(β / foldConst d s))) ^ Fintype.card (BalabanStage7.FL d s N) := by
  have hK := foldConst_pos (s := s) hs hd
  set g : Bool → ℝ := fun b => if b then 1 else Real.exp (-(β / foldConst d s)) with hg
  have hterm : ∀ σ : BalabanStage7.FL d s N → Bool,
      Real.exp (-(β * (wilsonDev (BalabanStage7.cfgσ β σ y) -
        wilsonDev (BalabanStage7.cfgσ β BalabanStage7.allTrue y)))) ≤ ∏ c, g (σ c) := by
    intro σ
    have h1 := foldGap hβ hp hpβ σ hy hs hd
    have h2 : ∏ c, g (σ c) = Real.exp (-(β / foldConst d s) * nFlip σ) := by
      rw [nFlip, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun c _ => ?_
      simp only [hg]; split_ifs <;> simp
    rw [h2]
    refine Real.exp_le_exp.mpr ?_
    have : β * (nFlip σ / foldConst d s) ≤ β * (wilsonDev (BalabanStage7.cfgσ β σ y) -
        wilsonDev (BalabanStage7.cfgσ β BalabanStage7.allTrue y)) :=
      mul_le_mul_of_nonneg_left h1 hβ.le
    have e : -(β / foldConst d s) * nFlip σ = -(β * (nFlip σ / foldConst d s)) := by ring
    rw [e]; linarith
  unfold BalabanStage7.foldRel
  refine (Finset.sum_le_sum fun σ _ => hterm σ).trans (le_of_eq ?_)
  rw [sum_univ_prod_bool]; simp [hg]

/-- **The per-link fold term** `δ_fold⁸(β) = |FL| · log(1 + e^{−β/K_f})` (`≤ |FL| e^{−β/K_f}`):
extensive but tiny, `log(1 + e^{−β/K_f})` per free link, no `2^{|FL|}`, no `|Λ|` in the exponent. -/
noncomputable def deltaFold8 (d s N : ℕ) [NeZero s] [NeZero N] (β : ℝ) : ℝ :=
  Fintype.card (BalabanStage7.FL d s N) * Real.log (1 + Real.exp (-(β / foldConst d s)))

theorem deltaFold8_le (β : ℝ) :
    deltaFold8 d s N β ≤ Fintype.card (BalabanStage7.FL d s N) * Real.exp (-(β / foldConst d s)) := by
  unfold deltaFold8
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-(β / foldConst d s)) by positivity)
  linarith

theorem log_foldRel_le {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p)
    (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β) {y : EuclideanSpace ℝ (FreeIdx d s N)}
    (hy : ∀ i, |y.ofLp i| ≤ p) (hs : 2 ≤ s) (hd : 2 ≤ d) :
    0 ≤ Real.log (BalabanStage7.foldRel β y) ∧ Real.log (BalabanStage7.foldRel β y) ≤ deltaFold8 d s N β := by
  obtain ⟨hF1, -⟩ := BalabanStage7.foldRel_bounds hs hd hβ hp hpβ hy
  refine ⟨Real.log_nonneg hF1, ?_⟩
  have h := foldRel_le_prod hβ hp hpβ hy hs hd
  refine (Real.log_le_log (BalabanStage7.foldRel_pos β y) h).trans (le_of_eq ?_)
  rw [Real.log_pow, deltaFold8]

/-! ### The improved global instance (fold term per link) -/

/-- **The Stage 8 global δ**: `δ₈ = δ₆ + δ_fold⁸`, with the per-link fold term. -/
noncomputable def delta8 (d s N : ℕ) [NeZero s] [NeZero N] (β p : ℝ) : ℝ :=
  delta6 d s N β p + deltaFold8 d s N β

theorem VExact_bound8 (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p)
    (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β) {z : EuclideanSpace ℝ (AdjForm d s N)}
    (hz : z ∈ smallField p) : |BalabanStage7.VExact β z| ≤ delta8 d s N β p := by
  have hy := BalabanStage7.projFree_smallField hz
  set y := BalabanStage7.projFree z
  have h1 := wilson_quad_approx_free hβ hp hpβ y.ofLp hy
  rw [← BalabanStage7.cfgσ_allTrue] at h1
  have h2 := BalabanStage7.haarLog_bounds hβ hy
  obtain ⟨hL0, hL1⟩ := log_foldRel_le hβ hp hpβ hy hs hd
  have hV : BalabanStage7.VExact β z = (β * wilsonDev (BalabanStage7.cfgσ β BalabanStage7.allTrue y) -
      (1 / 2) * (y.ofLp ⬝ᵥ (axialK (d := d) (s := s) (N := N)) *ᵥ y.ofLp)) +
      BalabanStage7.haarLog β y - Real.log (BalabanStage7.foldRel β y) := rfl
  rw [hV, delta8, delta6]
  have ha := abs_le.mp h1
  rw [abs_le]
  constructor <;> linarith [ha.1, ha.2, h2.1, h2.2]

/-- `ExactAxialDensity` at `δ₈` (same density, same `r`, same `V` as Stage 7; better bound). -/
noncomputable def exactAxialDensity8 (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p)
    (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β) : ExactAxialDensity d s N β p (delta8 d s N β p) where
  w := BalabanStage7.wExact β
  w_meas := BalabanStage7.measurable_wExact β
  w_nonneg := BalabanStage7.wExact_nonneg β
  density := BalabanStage7.stage5FluctLaw_density hβ
  r := BalabanStage7.rExact d s N β
  V := BalabanStage7.VExact β
  small_field := fun z _ => BalabanStage7.wExact_eq β z
  quad_approx := fun _ hz => VExact_bound8 hs hd hβ hp hpβ hz

/-- **The global bridge with the per-link fold term** (fixed volume): for every `β > 0`, `0 ≤ p`,
`144 s²p² ≤ β`, a `CoarseConditionedBridge oneCfg β p δ₈(β,p) eps6(β,p)`. -/
noncomputable def bridgeAt8 (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p)
    (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β) :
    CoarseConditionedBridge (oneCfg (d := d) (s := s) (N := N)) β p (delta8 d s N β p)
      (eps6 d s N β p) :=
  coarseConditionedBridge_of_density hs hd hβ hp
    (by have : 0 ≤ (s : ℝ) ^ 2 * p ^ 2 := by positivity
        linarith) (exactAxialDensity8 hs hd hβ hp hpβ)


/-! ## Part C. The one-block specification at the trivial exterior, and its LOCAL bridge -/

/-! ### C1. Plaquettes touching a set of links -/

/-- The four links of the plaquette `(x, μ, ν)`. -/
def linkPos (x : Site d s N) (μ ν : Fin d) (k : Fin 4) : Link d s N :=
  (plaqPos ((x, μ, ν), (0 : Fin 3)) k).1

theorem sum_linkPos_le (ℓ : Link d s N) (k : Fin 4) :
    ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d,
      (if ℓ = linkPos x μ ν k then (1 : ℝ) else 0) ≤ d := by
  have h1 : ∀ x μ ν, (if ℓ = linkPos x μ ν k then (1 : ℝ) else 0) ≤
      ∑ α : Fin 3, if ((ℓ, (0 : Fin 3)) : AdjForm d s N) = plaqPos ((x, μ, ν), α) k then (1 : ℝ) else 0 := by
    intro x μ ν
    have : (if ℓ = linkPos x μ ν k then (1 : ℝ) else 0) =
        if ((ℓ, (0 : Fin 3)) : AdjForm d s N) = plaqPos ((x, μ, ν), (0 : Fin 3)) k then 1 else 0 := by
      congr 1
      apply propext
      fin_cases k <;> simp [linkPos, plaqPos, Prod.ext_iff]
    rw [this]
    exact Finset.single_le_sum (f := fun α : Fin 3 => if ((ℓ, (0 : Fin 3)) : AdjForm d s N) =
      plaqPos ((x, μ, ν), α) k then (1 : ℝ) else 0) (fun _ _ => by positivity) (Finset.mem_univ _)
  calc _ ≤ ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d, ∑ α : Fin 3,
        (if ((ℓ, (0 : Fin 3)) : AdjForm d s N) = plaqPos ((x, μ, ν), α) k then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => h1 x μ ν
    _ = ∑ P : (Site d s N × Fin d × Fin d) × Fin 3,
        (if ((ℓ, (0 : Fin 3)) : AdjForm d s N) = plaqPos P k then (1 : ℝ) else 0) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_prod_type]
    _ = ((Finset.univ.filter fun P : (Site d s N × Fin d × Fin d) × Fin 3 =>
          ((ℓ, (0 : Fin 3)) : AdjForm d s N) = plaqPos P k).card : ℝ) := by
        rw [Finset.sum_boole]
    _ ≤ d := by exact_mod_cast card_plaqPos_le _ k

theorem swap3 {α δ ε : Type*} [Fintype α] [Fintype ε] (S : Finset δ) (K : α → δ → ε → ℝ) :
    ∑ x ∈ S, ∑ e : ε, ∑ u : α, K u x e = ∑ u : α, ∑ x ∈ S, ∑ e : ε, K u x e := by
  rw [Finset.sum_comm (s := Finset.univ) (t := S)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]

/-- **Counting plaquettes that touch a set of links**: a non-negative plaquette function bounded
by `M` and vanishing on every plaquette none of whose links lies in `Bs` sums to at most
`4 d |Bs| M`. -/
theorem sum_touch_le (Bs : Finset (Link d s N)) (g : Site d s N → Fin d → Fin d → ℝ) {M : ℝ} (hM : 0 ≤ M) (hgM : ∀ x μ ν, g x μ ν ≤ M)
    (hzero : ∀ x μ ν, (∀ k, linkPos x μ ν k ∉ Bs) → g x μ ν = 0) :
    ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d, g x μ ν ≤ M * (4 * d * Bs.card) := by
  have hpt : ∀ x μ ν, g x μ ν ≤ M * ∑ ℓ ∈ Bs, ∑ k : Fin 4,
      (if ℓ = linkPos x μ ν k then (1 : ℝ) else 0) := by
    intro x μ ν
    by_cases h : ∃ k, linkPos x μ ν k ∈ Bs
    · obtain ⟨k, hk⟩ := h
      have h2 : (1 : ℝ) ≤ ∑ k' : Fin 4,
          (if linkPos x μ ν k = linkPos x μ ν k' then (1 : ℝ) else 0) := by
        have := Finset.single_le_sum (f := fun k' : Fin 4 =>
          (if linkPos x μ ν k = linkPos x μ ν k' then (1 : ℝ) else 0))
          (fun _ _ => by positivity) (Finset.mem_univ k)
        simpa using this
      have h1 : (1 : ℝ) ≤ ∑ ℓ ∈ Bs, ∑ k : Fin 4, (if ℓ = linkPos x μ ν k then (1 : ℝ) else 0) :=
        h2.trans (Finset.single_le_sum (f := fun ℓ => ∑ k : Fin 4,
          (if ℓ = linkPos x μ ν k then (1 : ℝ) else 0))
          (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hk)
      calc g x μ ν ≤ M := hgM x μ ν
        _ = M * 1 := (mul_one M).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hM
    · push Not at h
      rw [hzero x μ ν h]
      exact mul_nonneg hM (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
  calc _ ≤ ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d, M * ∑ ℓ ∈ Bs, ∑ k : Fin 4,
          (if ℓ = linkPos x μ ν k then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => hpt x μ ν
      _ = M * ∑ ℓ ∈ Bs, ∑ k : Fin 4, ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d,
          (if ℓ = linkPos x μ ν k then (1 : ℝ) else 0) := by
          simp only [← Finset.mul_sum]
          congr 1
          have h1 : ∀ x : Site d s N, ∀ μ : Fin d, ∑ ν : Fin d, ∑ ℓ ∈ Bs, ∑ k : Fin 4,
              (if ℓ = linkPos x μ ν k then (1 : ℝ) else 0) = ∑ ℓ ∈ Bs, ∑ k : Fin 4, ∑ ν : Fin d,
              (if ℓ = linkPos x μ ν k then (1 : ℝ) else 0) := fun x μ =>
            (swap3 Bs (fun ν ℓ k => if ℓ = linkPos x μ ν k then (1 : ℝ) else 0)).symm
          simp only [h1]
          have h2 : ∀ x : Site d s N, ∑ μ : Fin d, ∑ ℓ ∈ Bs, ∑ k : Fin 4, ∑ ν : Fin d,
              (if ℓ = linkPos x μ ν k then (1 : ℝ) else 0) = ∑ ℓ ∈ Bs, ∑ k : Fin 4, ∑ μ : Fin d,
              ∑ ν : Fin d, (if ℓ = linkPos x μ ν k then (1 : ℝ) else 0) := fun x =>
            (swap3 Bs (fun μ ℓ k => ∑ ν : Fin d, if ℓ = linkPos x μ ν k then (1 : ℝ) else 0)).symm
          simp only [h2]
          exact (swap3 Bs (fun x ℓ k => ∑ μ : Fin d, ∑ ν : Fin d,
            if ℓ = linkPos x μ ν k then (1 : ℝ) else 0)).symm
      _ ≤ M * ∑ _ℓ ∈ Bs, ∑ _k : Fin 4, (d : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun k _ =>
            sum_linkPos_le ℓ k) hM
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Stage 6's per-plaquette Taylor bound, as a standalone lemma. -/
theorem plaq_term_le {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β)
    (At : AdjForm d s N → ℝ) (hA : ∀ q, |At q| ≤ p) (x : Site d s N) (μ ν : Fin d) :
    |β * (if μ < ν then 1 - SU2.halfTr (plaqT (fineCfg β At) x μ ν) else 0) -
        (s : ℝ) ^ 2 / 2 * ∑ α : Fin 3, ((curlMat (d := d) (s := s) (N := N)) *ᵥ At) ((x, μ, ν), α) ^ 2|
        ≤ 42 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) := by
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hs0 : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  set η := (s : ℝ) * p / Real.sqrt β with hηdef
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 12 := by
    have hsq : η ^ 2 ≤ (1 / 12) ^ 2 := by
      rw [hηdef, div_pow, Real.sq_sqrt hβ.le, div_le_iff₀ hβ]; nlinarith
    exact (pow_le_pow_iff_left₀ hη0 (by norm_num) (by norm_num : (2 : ℕ) ≠ 0)).mp hsq
  have hcomp : ∀ q, |1 / Real.sqrt β * ((s : ℝ) * At q)| ≤ η := fun q => by
    rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hsβ), abs_of_pos hs0, hηdef]
    rw [div_eq_mul_one_div ((s : ℝ) * p), mul_comm ((s : ℝ) * p)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hA q) hs0.le) (by positivity)
  set E := (s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β with hE
  by_cases h : μ < ν
  · simp only [curlMat_mulVec, if_pos h]
    have ht := plaq_taylor (fun α => 1 / Real.sqrt β * ((s : ℝ) * At ((x, μ), α)))
      (fun α => 1 / Real.sqrt β * ((s : ℝ) * At ((x + unitVec μ, ν), α)))
      (fun α => 1 / Real.sqrt β * ((s : ℝ) * At ((x + unitVec ν, μ), α)))
      (fun α => 1 / Real.sqrt β * ((s : ℝ) * At ((x, ν), α))) hη1
      (fun α => hcomp _) (fun α => hcomp _) (fun α => hcomp _) (fun α => hcomp _)
    have hpl : plaqT (fineCfg β At) x μ ν =
        SU2.mul (SU2.mul (SU2.mul (chartQ fun α => 1 / Real.sqrt β * ((s : ℝ) * At ((x, μ), α)))
          (chartQ fun α => 1 / Real.sqrt β * ((s : ℝ) * At ((x + unitVec μ, ν), α))))
          (SU2.inv (chartQ fun α => 1 / Real.sqrt β * ((s : ℝ) * At ((x + unitVec ν, μ), α)))))
          (SU2.inv (chartQ fun α => 1 / Real.sqrt β * ((s : ℝ) * At ((x, ν), α)))) := by
      simp only [plaqT, fineCfg_apply]
    rw [hpl]
    have hsum : (1 / 2) * ∑ α : Fin 3, (1 / Real.sqrt β * ((s : ℝ) * At ((x, μ), α)) +
        1 / Real.sqrt β * ((s : ℝ) * At ((x + unitVec μ, ν), α)) -
        1 / Real.sqrt β * ((s : ℝ) * At ((x + unitVec ν, μ), α)) -
        1 / Real.sqrt β * ((s : ℝ) * At ((x, ν), α))) ^ 2 =
        (1 / β) * ((s : ℝ) ^ 2 / 2 * ∑ α : Fin 3, (At ((x, μ), α) + At ((x + unitVec μ, ν), α) -
          At ((x + unitVec ν, μ), α) - At ((x, ν), α)) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      have : (1 / Real.sqrt β) ^ 2 = 1 / β := by rw [div_pow, Real.sq_sqrt hβ.le, one_pow]
      rw [← this]; ring
    rw [hsum] at ht
    set X := 1 - SU2.halfTr (SU2.mul (SU2.mul (SU2.mul
      (chartQ fun α => 1 / Real.sqrt β * ((s : ℝ) * At ((x, μ), α)))
      (chartQ fun α => 1 / Real.sqrt β * ((s : ℝ) * At ((x + unitVec μ, ν), α))))
      (SU2.inv (chartQ fun α => 1 / Real.sqrt β * ((s : ℝ) * At ((x + unitVec ν, μ), α)))))
      (SU2.inv (chartQ fun α => 1 / Real.sqrt β * ((s : ℝ) * At ((x, ν), α)))))
    set Y := (s : ℝ) ^ 2 / 2 * ∑ α : Fin 3, (At ((x, μ), α) + At ((x + unitVec μ, ν), α) -
          At ((x + unitVec ν, μ), α) - At ((x, ν), α)) ^ 2
    have e1 : β * X - Y = β * (X - 1 / β * Y) := by field_simp
    rw [e1, abs_mul, abs_of_pos hβ]
    have e2 : β * (42 * η ^ 3) = 42 * E := by
      rw [hηdef, hE, div_pow, mul_pow]
      have : Real.sqrt β ^ 3 = β * Real.sqrt β := by
        rw [pow_succ, Real.sq_sqrt hβ.le]
      rw [this]; field_simp
    rw [← e2]
    exact mul_le_mul_of_nonneg_left ht hβ.le
  · simp only [curlMat_mulVec, if_neg h]
    have : (0 : ℝ) ≤ E := by positivity
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      mul_zero, sub_zero, abs_zero]
    linarith

omit [NeZero s] [NeZero N] in
theorem plaqT_fineCfg_one {β : ℝ} (At : AdjForm d s N → ℝ) (x : Site d s N) (μ ν : Fin d)
    (h : ∀ k α, At (linkPos x μ ν k, α) = 0) : plaqT (fineCfg β At) x μ ν = 1 := by
  have h1 : ∀ k, fineCfg β At (linkPos x μ ν k) = 1 := fun k => by
    rw [fineCfg_apply]
    have : (fun α => 1 / Real.sqrt β * ((s : ℝ) * At (linkPos x μ ν k, α))) = 0 := by
      funext α; simp [h k α]
    rw [this, chartQ_zero]; rfl
  have h0 := h1 0; have h1' := h1 1; have h2 := h1 2; have h3 := h1 3
  simp only [linkPos, plaqPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0 h1' h2 h3
  simp only [plaqT, h0, h1', h2, h3, inv_one']
  rw [← BalabanStage4Regularity.one_def, SU2.mul_one, SU2.mul_one, SU2.mul_one]

/-- **Local Wilson Taylor bound**: if the block-unit fluctuation `At` vanishes off a set `Bs` of
links, then `|β S(W(At)) − (s²/2)‖dAt‖²| ≤ 42 · 4d|Bs| · s³p³/√β` on the box: only plaquettes
touching `Bs` contribute.  No `|Λ|`. -/
theorem wilson_quad_approx_loc {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p)
    (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β) (At : AdjForm d s N → ℝ) (hA : ∀ q, |At q| ≤ p)
    (Bs : Finset (Link d s N)) (hB : ∀ ℓ α, ℓ ∉ Bs → At (ℓ, α) = 0) :
    |β * wilsonDev (fineCfg (d := d) (s := s) (N := N) β At) -
        (s : ℝ) ^ 2 / 2 * ∑ P, ((curlMat (d := d) (s := s) (N := N)) *ᵥ At) P ^ 2| ≤
      42 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) * (4 * d * Bs.card) := by
  set E := (s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β with hE
  set term : Site d s N → Fin d → Fin d → ℝ := fun x μ ν =>
    β * (if μ < ν then 1 - SU2.halfTr (plaqT (fineCfg β At) x μ ν) else 0) -
        (s : ℝ) ^ 2 / 2 * ∑ α : Fin 3, ((curlMat (d := d) (s := s) (N := N)) *ᵥ At) ((x, μ, ν), α) ^ 2
    with hterm
  have hzero : ∀ x μ ν, (∀ k, linkPos x μ ν k ∉ Bs) → |term x μ ν| = 0 := by
    intro x μ ν hk
    have hAt : ∀ k α, At (linkPos x μ ν k, α) = 0 := fun k α => hB _ α (hk k)
    have hc : ∀ α, ((curlMat (d := d) (s := s) (N := N)) *ᵥ At) ((x, μ, ν), α) = 0 := by
      intro α
      have e0 := hAt 0 α; have e1 := hAt 1 α; have e2 := hAt 2 α; have e3 := hAt 3 α
      simp only [linkPos, plaqPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at e0 e1 e2 e3
      rw [curlMat_mulVec]; split_ifs <;> simp [e0, e1, e2, e3]
    simp only [hterm, hc, plaqT_fineCfg_one At x μ ν hAt]
    simp [SU2.halfTr, ← BalabanStage4Regularity.one_def, SU2.one]
  have hsplit : ∑ P, ((curlMat (d := d) (s := s) (N := N)) *ᵥ At) P ^ 2 =
      ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d,
        ∑ α : Fin 3, ((curlMat (d := d) (s := s) (N := N)) *ᵥ At) ((x, μ, ν), α) ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
  have hdecomp : β * wilsonDev (fineCfg (d := d) (s := s) (N := N) β At) -
      (s : ℝ) ^ 2 / 2 * ∑ P, ((curlMat (d := d) (s := s) (N := N)) *ᵥ At) P ^ 2 =
      ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d, term x μ ν := by
    rw [hsplit, wilsonDev, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hdecomp]
  calc |∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d, term x μ ν|
      ≤ ∑ x : Site d s N, ∑ μ : Fin d, ∑ ν : Fin d, |term x μ ν| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ 42 * E * (4 * d * Bs.card) :=
        sum_touch_le Bs (fun x μ ν => |term x μ ν|) (by positivity)
          (fun x μ ν => plaq_term_le hβ hp hpβ At hA x μ ν) hzero

/-! ### C2. The block, its local specification at the trivial exterior, and its chart law -/

section Block

open BalabanStage7 MathIR.YM.SU2ProductHaarWilsonMeasure

/-- Free links based in block `q`. -/
abbrev BL (d s N : ℕ) [NeZero s] [NeZero N] (q : Block d N) := {c : FL d s N // blk c.1.1.1 = q}

noncomputable instance instFintypeBL (q : Block d N) : Fintype (BL d s N q) := Subtype.fintype _

noncomputable instance (q : Block d N) : Fintype (BL d s N q → Bool) := Pi.instFintype

/-- Free coordinates (link, colour) of block `q`. -/
abbrev FreeIdxB (d s N : ℕ) [NeZero s] [NeZero N] (q : Block d N) := {i : FreeIdx d s N // blk i.1.1.1 = q}

/-- The links of block `q`, as a finset. -/
noncomputable def Bset (d s N : ℕ) [NeZero s] [NeZero N] (q : Block d N) : Finset (Link d s N) :=
  Finset.univ.filter fun ℓ => IsFree ℓ ∧ blk ℓ.1 = q

/-- Non-degeneracy: for `s, d ≥ 2` some block has free links. -/
theorem exists_block_nonempty (hs : 2 ≤ s) (hd : 2 ≤ d) : ∃ q : Block d N, Nonempty (BL d s N q) := by
  obtain ⟨ℓ, hℓ⟩ := exists_free (N := N) hs hd
  exact ⟨blk ℓ.1, ⟨⟨⟨⟨ℓ, hℓ.1⟩, hℓ.2⟩, rfl⟩⟩⟩

/-- Extension of a block configuration by the trivial exterior (`1` on every other free link). -/
noncomputable def extFL (q : Block d N) (a : BL d s N q → SU2) : FL d s N → SU2 :=
  fun c => if h : blk c.1.1.1 = q then a ⟨c, h⟩ else 1

theorem measurable_extFL (q : Block d N) : Measurable (extFL (d := d) (s := s) (N := N) q) := by
  refine measurable_pi_lambda _ fun c => ?_
  by_cases h : blk c.1.1.1 = q
  · simp only [extFL, dif_pos h]; exact measurable_pi_apply _
  · simp only [extFL, dif_neg h]; exact measurable_const

/-- The full configuration with block `q`'s free links `a` and every other link `1`. -/
noncomputable def locCfg (q : Block d N) (a : BL d s N q → SU2) : Link d s N → SU2 :=
  freeCfg (extFL q a)

theorem measurable_locCfg (q : Block d N) : Measurable (locCfg (d := d) (s := s) (N := N) q) :=
  measurable_freeCfg.comp (measurable_extFL q)

theorem locCfg_block (q : Block d N) (a : BL d s N q → SU2) (c : BL d s N q) : locCfg q a c.1.1.1 = a c := by
  rw [locCfg, freeCfg_free _ ⟨c.1.1.2, c.1.2⟩]
  simp only [extFL, Subtype.coe_eta, dif_pos c.2]

theorem locCfg_off (q : Block d N) (a : BL d s N q → SU2) (ℓ : Link d s N)
    (h : ¬ (IsFree ℓ ∧ blk ℓ.1 = q)) : locCfg q a ℓ = 1 := by
  by_cases hf : IsFree ℓ
  · have hb : ¬ blk ℓ.1 = q := fun hb => h ⟨hf, hb⟩
    rw [locCfg, freeCfg_free _ hf]; simp [extFL, hb]
  · rw [locCfg, freeCfg_nonfree _ hf]

/-- The local normaliser `Z_q(β) = ∫ e^{−β S(locCfg a)} ∏_{ℓ ∈ q} dHaar`. -/
noncomputable def specZ (d s N : ℕ) [NeZero s] [NeZero N] (β : ℝ) (q : Block d N) : ℝ≥0∞ :=
  ∫⁻ a, boltz β (locCfg q a) ∂prodHaar (BL d s N q)

theorem specZ_ne (β : ℝ) (q : Block d N) :
    specZ d s N β q ≠ 0 ∧ specZ d s N β q ≠ ⊤ := by
  constructor
  · refine (lt_of_lt_of_le ?_ (lintegral_mono fun a => (boltz_bounds β (locCfg q a)).1)).ne'
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  · refine (lt_of_le_of_lt (lintegral_mono fun a => (boltz_bounds β (locCfg q a)).2) ?_).ne
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top

theorem specZ_toReal_pos (β : ℝ) (q : Block d N) : 0 < (specZ d s N β q).toReal :=
  ENNReal.toReal_pos (specZ_ne (d := d) (s := s) (N := N) β q).1 (specZ_ne (d := d) (s := s) (N := N) β q).2

/-- **The one-block specification at the trivial exterior**: the law of block `q`'s free links
when every other link is `1`, `γ_q(da) = Z_q⁻¹ e^{−β S(locCfg a)} ∏_{ℓ ∈ q} dHaar(a_ℓ)`.
Only plaquettes touching the block contribute to `S(locCfg a)` (all others are exactly `1`). -/
noncomputable def spec (d s N : ℕ) [NeZero s] [NeZero N] (β : ℝ) (q : Block d N) :
    Measure (BL d s N q → SU2) :=
  (specZ d s N β q)⁻¹ • (prodHaar (BL d s N q)).withDensity fun a => boltz β (locCfg q a)

theorem lintegral_spec (β : ℝ) (q : Block d N) (F : (BL d s N q → SU2) → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ a, F a ∂spec d s N β q = (specZ d s N β q)⁻¹ * ∫⁻ a, boltz β (locCfg q a) * F a ∂prodHaar (BL d s N q) := by
  rw [spec, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _
    (show Measurable fun a => boltz β (locCfg q a) from
      (measurable_boltz β).comp (measurable_locCfg q)) hF, smul_eq_mul]
  rfl

instance (β : ℝ) (q : Block d N) : IsProbabilityMeasure (spec d s N β q) := by
  constructor
  have h := lintegral_spec (d := d) (s := s) (N := N) β q (fun _ => 1) measurable_const
  simp only [lintegral_const, mul_one, one_mul] at h
  rw [h]
  exact ENNReal.inv_mul_cancel (specZ_ne (d := d) (s := s) (N := N) β q).1 (specZ_ne (d := d) (s := s) (N := N) β q).2

/-- Coordinates of block `q` regrouped by (block link, colour). -/
def eqvB (d s N : ℕ) [NeZero s] [NeZero N] (q : Block d N) : FreeIdxB d s N q ≃ BL d s N q × Fin 3 where
  toFun i := (⟨⟨⟨i.1.1.1, i.1.2.1⟩, i.1.2.2⟩, i.2⟩, i.1.1.2)
  invFun c := ⟨⟨(c.1.1.1.1, c.2), ⟨c.1.1.1.2, c.1.1.2⟩⟩, c.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Block coordinates regrouped per block link (measure-preserving). -/
noncomputable def JB (d s N : ℕ) [NeZero s] [NeZero N] (q : Block d N) :
    EuclideanSpace ℝ (FreeIdxB d s N q) ≃ᵐ (BL d s N q → Fin 3 → ℝ) :=
  ((MeasurableEquiv.toLp 2 (FreeIdxB d s N q → ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (eqvB d s N q))).trans (MeasurableEquiv.curry _ _ ℝ)

theorem JB_apply (q : Block d N) (y : EuclideanSpace ℝ (FreeIdxB d s N q))
    (c : BL d s N q) (α : Fin 3) : JB d s N q y c α = y.ofLp ((eqvB d s N q).symm (c, α)) := by
  simp only [JB, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_curry, Function.curry_apply]
  rw [MeasurableEquiv.coe_piCongrLeft]
  have : ((c, α) : BL d s N q × Fin 3) = eqvB d s N q ((eqvB d s N q).symm (c, α)) := by simp
  rw [this, Equiv.piCongrLeft_apply_apply]
  simp

theorem measurePreserving_JB (q : Block d N) :
    MeasurePreserving (JB d s N q) volume volume :=
  (measurePreserving_curry _ _).comp ((volume_measurePreserving_piCongrLeft (fun _ => ℝ)
    (eqvB d s N q)).comp (PiLp.volume_preserving_ofLp _))

/-- Local chart coordinates (block units): `y_{ℓ,α} = (√β/s) · chartInv(a_ℓ)_α`. -/
noncomputable def locChart (β : ℝ) (q : Block d N) (a : BL d s N q → SU2) :
    EuclideanSpace ℝ (FreeIdxB d s N q) :=
  WithLp.toLp 2 fun i => Real.sqrt β / s * chartInv (a (eqvB d s N q i).1) (eqvB d s N q i).2

theorem measurable_locChart (β : ℝ) (q : Block d N) :
    Measurable (locChart (d := d) (s := s) (N := N) β q) := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_lambda _ fun i => ?_)
  refine measurable_const.mul ?_
  exact (measurable_pi_apply _).comp (measurable_chartInv.comp (measurable_pi_apply _))

/-- **The local law**: the chart image of the one-block specification. -/
noncomputable def locLaw (d s N : ℕ) [NeZero s] [NeZero N] (β : ℝ) (q : Block d N) :
    Measure (EuclideanSpace ℝ (FreeIdxB d s N q)) :=
  (spec d s N β q).map (locChart β q)

instance (β : ℝ) (q : Block d N) : IsProbabilityMeasure (locLaw d s N β q) :=
  Measure.isProbabilityMeasure_map (measurable_locChart β q).aemeasurable

/-- Gnomonic link variables of block coordinates `y`: `v = (s/√β) y`. -/
noncomputable def vY (β : ℝ) (q : Block d N) (y : EuclideanSpace ℝ (FreeIdxB d s N q)) :
    BL d s N q → Fin 3 → ℝ :=
  JB d s N q (((s : ℝ) / Real.sqrt β) • y)

theorem measurable_vY (β : ℝ) (q : Block d N) : Measurable (vY (d := d) (s := s) (N := N) β q) :=
  (JB d s N q).measurable.comp (measurable_const_smul _)

theorem locChart_lift {β : ℝ} (hβ : 0 < β) (q : Block d N) (σ : BL d s N q → Bool)
    (y : EuclideanSpace ℝ (FreeIdxB d s N q)) :
    locChart β q (liftAll σ (vY β q y)) = y := by
  have hsβ : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hs : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
  unfold locChart
  ext i
  simp only [liftAll, chartInv_lift, vY, JB_apply, PiLp.smul_apply, smul_eq_mul, Prod.mk.eta,
    Equiv.symm_apply_apply]
  field_simp

/-- Jacobian of the block rescaling on block `q`'s coordinates. -/
noncomputable def jacB (d s N : ℕ) [NeZero s] [NeZero N] (β : ℝ) (q : Block d N) : ℝ :=
  ((s : ℝ) / Real.sqrt β) ^ Fintype.card (FreeIdxB d s N q)

/-- **The exact Lebesgue density of the local law** (block units). -/
noncomputable def mLoc (β : ℝ) (q : Block d N) (y : EuclideanSpace ℝ (FreeIdxB d s N q)) : ℝ :=
  (specZ d s N β q).toReal⁻¹ * jacB d s N β q *
    (∑ σ : BL d s N q → Bool, Real.exp (-(β * wilsonDev (locCfg q (liftAll σ (vY β q y)))))) *
    ∏ c, gnomDens (vY β q y c)

theorem measurable_mLoc (β : ℝ) (q : Block d N) : Measurable (mLoc (d := d) (s := s) (N := N) β q) :=
  (measurable_const.mul (Finset.measurable_sum _ fun σ _ => Real.measurable_exp.comp
    ((measurable_const.mul (continuous_wilsonDev.measurable.comp ((measurable_locCfg q).comp
      ((measurable_liftAll σ).comp (measurable_vY β q))))).neg))).mul
    (Finset.measurable_prod _ fun c _ =>
      measurable_gnomDens.comp ((measurable_pi_apply c).comp (measurable_vY β q)))

theorem mLoc_nonneg (β : ℝ) (q : Block d N) (y) : 0 ≤ mLoc (d := d) (s := s) (N := N) β q y := by
  have := specZ_toReal_pos (d := d) (s := s) (N := N) β q
  unfold mLoc jacB
  refine mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ => (Real.exp_pos _).le))
    (Finset.prod_nonneg fun c _ => (gnomDens_pos _).le)

/-- **The local law as an explicit Lebesgue integral.** -/
theorem lintegral_locLaw {β : ℝ} (hβ : 0 < β) (q : Block d N)
    (F : EuclideanSpace ℝ (FreeIdxB d s N q) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ y, F y ∂locLaw d s N β q = ∫⁻ y, F y * ENNReal.ofReal (mLoc β q y) := by
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  set G' : (BL d s N q → SU2) → ℝ≥0∞ := fun a => boltz β (locCfg q a) * F (locChart β q a) with hG'def
  have hG' : Measurable G' :=
    ((measurable_boltz β).comp (measurable_locCfg q)).mul (hF.comp (measurable_locChart β q))
  rw [locLaw, lintegral_map hF (measurable_locChart β q)]
  refine (lintegral_spec (d := d) (s := s) (N := N) β q (fun a => F (locChart β q a))
      (hF.comp (measurable_locChart β q))).trans ?_
  rw [show ∫⁻ a, boltz β (locCfg q a) * F (locChart β q a) ∂prodHaar (BL d s N q) =
    ∫⁻ a, G' a ∂Measure.pi (fun _ : BL d s N q => su2Haar) from rfl, lintegral_pi_su2Haar_chart G' hG']
  have hH : Measurable fun v : BL d s N q → Fin 3 → ℝ =>
      (∑ σ : BL d s N q → Bool, G' (liftAll σ v)) * gnomDensPi v :=
    (Finset.measurable_sum _ fun σ _ => hG'.comp (measurable_liftAll σ)).mul measurable_gnomDensPi
  rw [← (measurePreserving_JB (d := d) (s := s) (N := N) q).lintegral_comp_emb
    (JB d s N q).measurableEmbedding]
  set r : ℝ := Real.sqrt β / s with hr
  have hr0 : 0 < r := div_pos hsβ hs
  set K : EuclideanSpace ℝ (FreeIdxB d s N q) → ℝ≥0∞ := fun x =>
    (∑ σ : BL d s N q → Bool, G' (liftAll σ (vY β q x))) * gnomDensPi (vY β q x) with hKdef
  have hK : Measurable K := hH.comp (measurable_vY β q)
  have hJ : ∀ y : EuclideanSpace ℝ (FreeIdxB d s N q), JB d s N q y = vY β q (r • y) := by
    intro y
    simp only [vY, smul_smul, hr]
    rw [div_mul_div_comm, mul_comm (s : ℝ), div_self (by positivity), one_smul]
  have hJK : ∀ y : EuclideanSpace ℝ (FreeIdxB d s N q),
      (∑ σ : BL d s N q → Bool, G' (liftAll σ (JB d s N q y))) * gnomDensPi (JB d s N q y) = K (r • y) :=
    fun y => by rw [hJ y]
  simp_rw [hJK]
  have hcK : Measurable fun a => ENNReal.ofReal |(r ^ Fintype.card (FreeIdxB d s N q))⁻¹| * K a :=
    measurable_const.mul hK
  rw [lintegral_smul_euclid hr0.ne' K hK, ← lintegral_const_mul _ hK,
    ← lintegral_const_mul _ hcK]
  refine lintegral_congr fun x => ?_
  have hjac : ENNReal.ofReal |(r ^ Fintype.card (FreeIdxB d s N q))⁻¹| = ENNReal.ofReal (jacB d s N β q) := by
    congr 1
    rw [abs_of_pos (by positivity), ← inv_pow, hr, inv_div]; rfl
  have hZ : (specZ d s N β q)⁻¹ =
      ENNReal.ofReal (specZ d s N β q).toReal⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (specZ_toReal_pos (d := d) (s := s) (N := N) β q), ENNReal.ofReal_toReal (specZ_ne (d := d) (s := s) (N := N) β q).2]
  have hG'x : ∀ σ, G' (liftAll σ (vY β q x)) =
      ENNReal.ofReal (Real.exp (-(β * wilsonDev (locCfg q (liftAll σ (vY β q x)))))) * F x := by
    intro σ
    simp only [hG'def, boltz]
    rw [locChart_lift hβ]
  simp only [hKdef, hG'x, hjac, hZ, ← Finset.sum_mul, gnomDensPi]
  have hsplit : ∀ a b c e : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      ENNReal.ofReal (a * b * c * e) =
        ENNReal.ofReal a * ENNReal.ofReal b * ENNReal.ofReal c * ENNReal.ofReal e := by
    intro a b c e ha hb hc
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul ha]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ => (Real.exp_pos _).le),
    ← ENNReal.ofReal_prod_of_nonneg (fun c _ => (gnomDens_pos _).le), mLoc,
    hsplit _ _ _ _ (inv_nonneg.mpr (specZ_toReal_pos (d := d) (s := s) (N := N) β q).le) (by unfold jacB; positivity)
      (Finset.sum_nonneg fun σ _ => (Real.exp_pos _).le)]
  ring

theorem locLaw_eq {β : ℝ} (hβ : 0 < β) (q : Block d N) :
    locLaw d s N β q = volume.withDensity fun y => ENNReal.ofReal (mLoc β q y) := by
  ext T hT
  rw [← lintegral_indicator_one hT, lintegral_locLaw hβ q _ (measurable_one.indicator hT),
    withDensity_apply _ hT, ← lintegral_indicator hT]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ T
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; simp
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; simp

/-! ### C3. Block counting, the block reference Gaussian, and the exact block density -/

/-- Block links as a subtype of all links. -/
def eqvBL (q : Block d N) : BL d s N q ≃ {ℓ : Link d s N // IsFree ℓ ∧ blk ℓ.1 = q} where
  toFun c := ⟨c.1.1.1, ⟨c.1.1.2, c.1.2⟩, c.2⟩
  invFun ℓ := ⟨⟨⟨ℓ.1, ℓ.2.1.1⟩, ℓ.2.1.2⟩, ℓ.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_Bset (q : Block d N) : (Bset d s N q).card = Fintype.card (BL d s N q) := by
  rw [Fintype.card_congr (eqvBL q), Fintype.card_subtype]; rfl

theorem card_links_blk (q : Block d N) :
    ((Finset.univ.filter fun ℓ : Link d s N => blk ℓ.1 = q).card : ℝ) = d * (s : ℝ) ^ d := by
  rw [Finset.natCast_card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [sum_blk_ite, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **`|block| ≤ d s^d`**, independent of `N`. -/
theorem card_BL_le (q : Block d N) : (Fintype.card (BL d s N q) : ℝ) ≤ d * (s : ℝ) ^ d := by
  rw [← card_Bset, ← card_links_blk q]
  exact_mod_cast Finset.card_le_card fun ℓ hℓ => by
    simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ ⊢; exact hℓ.2

theorem card_FreeIdxB (q : Block d N) :
    Fintype.card (FreeIdxB d s N q) = Fintype.card (BL d s N q) * 3 := by
  rw [Fintype.card_congr (eqvB d s N q), Fintype.card_prod, Fintype.card_fin]

/-- **The block precision**: the principal submatrix of `K` on block `q`'s coordinates (the
quadratic part at the trivial exterior). -/
noncomputable def Kq (d s N : ℕ) [NeZero s] [NeZero N] (q : Block d N) :
    Matrix (FreeIdxB d s N q) (FreeIdxB d s N q) ℝ :=
  (axialK (d := d) (s := s) (N := N)).submatrix Subtype.val Subtype.val

theorem Kq_posDef (q : Block d N) : (Kq d s N q).PosDef :=
  axialK_posDef.submatrix Subtype.val_injective

/-- Extension by zero of block coordinates to all free coordinates. -/
noncomputable def extY (q : Block d N) (y : FreeIdxB d s N q → ℝ) : FreeIdx d s N → ℝ :=
  fun i => if h : blk i.1.1.1 = q then y ⟨i, h⟩ else 0

theorem sum_dite_blk (q : Block d N) (f : FreeIdxB d s N q → ℝ) :
    ∑ i : FreeIdx d s N, (if h : blk i.1.1.1 = q then f ⟨i, h⟩ else 0) = ∑ j, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i : FreeIdx d s N => blk i.1.1.1 = q)]
  have h0 : ∑ a : {a : FreeIdx d s N // ¬ blk a.1.1.1 = q},
      (if h : blk a.1.1.1.1 = q then f ⟨a.1, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun a _ => by simp [a.2]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [j.2]

theorem Kq_quad (q : Block d N) (y : FreeIdxB d s N q → ℝ) :
    y ⬝ᵥ (Kq d s N q *ᵥ y) = extY q y ⬝ᵥ ((axialK (d := d) (s := s) (N := N)) *ᵥ extY q y) := by
  have hin : ∀ I : FreeIdx d s N, ((axialK (d := d) (s := s) (N := N)) *ᵥ extY q y) I =
      ∑ j : FreeIdxB d s N q, axialK I j.1 * y j := by
    intro I
    simp only [Matrix.mulVec, dotProduct, extY]
    rw [← sum_dite_blk q (fun j => axialK I j.1 * y j)]
    refine Finset.sum_congr rfl fun J _ => ?_
    split_ifs <;> simp
  simp only [dotProduct, hin]
  have hout : ∑ x : FreeIdx d s N, extY q y x *
      ∑ j : FreeIdxB d s N q, (axialK (d := d) (s := s) (N := N)) x j.1 * y j =
      ∑ i : FreeIdxB d s N q, y i *
        ∑ j : FreeIdxB d s N q, (axialK (d := d) (s := s) (N := N)) i.1 j.1 * y j := by
    rw [← sum_dite_blk q (fun i : FreeIdxB d s N q => y i *
      ∑ j : FreeIdxB d s N q, (axialK (d := d) (s := s) (N := N)) i.1 j.1 * y j)]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [extY]; split_ifs <;> simp
  rw [hout]
  simp [Matrix.mulVec, dotProduct, Kq]

theorem sum_sq_extY (q : Block d N) (y : FreeIdxB d s N q → ℝ) :
    ∑ I, extY q y I ^ 2 = ∑ i, y i ^ 2 := by
  rw [← sum_dite_blk q (fun i => y i ^ 2)]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [extY]; split_ifs <;> simp

/-- **Block coercivity, N-uniform**: `c_loc(d,s) ‖y‖² ≤ ⟨y, K_q y⟩`. -/
theorem Kq_coercive (q : Block d N) (y : FreeIdxB d s N q → ℝ) :
    coercLoc d s * ∑ i, y i ^ 2 ≤ y ⬝ᵥ (Kq d s N q *ᵥ y) := by
  rw [Kq_quad, ← sum_sq_extY]; exact axialK_coercive_loc _

theorem Kq_inv_diag_le (hs : 2 ≤ s) (hd : 2 ≤ d) (q : Block d N) (i : FreeIdxB d s N q) :
    (Kq d s N q)⁻¹ i i ≤ 1 / coercLoc d s :=
  inv_diag_le_of_coercive _ ((Matrix.isUnit_iff_isUnit_det _).mp (Kq_posDef q).isUnit)
    (coercLoc_pos hs hd) (fun f => Kq_coercive q f) i

/-- **The block reference law** `N(0, K_q⁻¹)` (Mathlib's `multivariateGaussian`). -/
noncomputable def gaussB (d s N : ℕ) [NeZero s] [NeZero N] (q : Block d N) :
    Measure (EuclideanSpace ℝ (FreeIdxB d s N q)) :=
  multivariateGaussian 0 (Kq d s N q)⁻¹

instance (q : Block d N) : IsProbabilityMeasure (gaussB d s N q) := by
  unfold gaussB; infer_instance

theorem Kq_inv_posDef (q : Block d N) : ((Kq d s N q)⁻¹).PosDef := (Kq_posDef q).inv

theorem Kq_inv_inv (q : Block d N) : ((Kq d s N q)⁻¹)⁻¹ = Kq d s N q :=
  Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (Kq_posDef q).det_pos.ne')

/-- The exact density of the local law w.r.t. the block reference Gaussian. -/
noncomputable def wLoc (β : ℝ) (q : Block d N) (y : EuclideanSpace ℝ (FreeIdxB d s N q)) : ℝ :=
  mLoc β q y / gaussPDFMat ((Kq d s N q)⁻¹) y

theorem measurable_wLoc (β : ℝ) (q : Block d N) : Measurable (wLoc (d := d) (s := s) (N := N) β q) :=
  (measurable_mLoc β q).div (measurable_gaussPDFMat _)

theorem wLoc_nonneg (β : ℝ) (q : Block d N) (y) : 0 ≤ wLoc (d := d) (s := s) (N := N) β q y :=
  div_nonneg (mLoc_nonneg β q y) (gaussPDFMat_pos _ (Kq_inv_posDef q) _).le

/-- **The `density` field of the local bridge**: the local law is the block Gaussian with density
`wLoc`. -/
theorem locLaw_density {β : ℝ} (hβ : 0 < β) (q : Block d N) :
    locLaw d s N β q = (gaussB d s N q).withDensity fun y => ENNReal.ofReal (wLoc β q y) := by
  have hw : Measurable fun y => ENNReal.ofReal (wLoc (d := d) (s := s) (N := N) β q y) :=
    ENNReal.measurable_ofReal.comp (measurable_wLoc β q)
  have hg : Measurable fun y => ENNReal.ofReal (gaussPDFMat ((Kq d s N q)⁻¹) y) :=
    ENNReal.measurable_ofReal.comp (measurable_gaussPDFMat _)
  rw [locLaw_eq hβ, gaussB, multivariateGaussian_eq_withDensity (Kq_inv_posDef q),
    ← withDensity_mul _ hg hw]
  congr 1
  funext y
  simp only [Pi.mul_apply, wLoc]
  rw [← ENNReal.ofReal_mul (gaussPDFMat_pos _ (Kq_inv_posDef q) _).le,
    mul_div_cancel₀ _ (gaussPDFMat_pos _ (Kq_inv_posDef q) _).ne']

/-! ### C4. The block log-density `V_q` and its N-uniform bound -/

/-- Block sign pattern, extended by `+` off the block. -/
noncomputable def extσ (q : Block d N) (σ : BL d s N q → Bool) : FL d s N → Bool :=
  fun c => if h : blk c.1.1.1 = q then σ ⟨c, h⟩ else true

/-- Block coordinates as global free coordinates (zero off the block). -/
noncomputable def extYE (q : Block d N) (y : EuclideanSpace ℝ (FreeIdxB d s N q)) :
    EuclideanSpace ℝ (FreeIdx d s N) :=
  WithLp.toLp 2 (extY q y.ofLp)

theorem locCfg_lift_eq (β : ℝ) (q : Block d N) (σ : BL d s N q → Bool)
    (y : EuclideanSpace ℝ (FreeIdxB d s N q)) :
    locCfg q (liftAll σ (vY β q y)) = cfgσ β (extσ q σ) (extYE q y) := by
  unfold locCfg cfgσ
  congr 1
  funext c
  by_cases h : blk c.1.1.1 = q
  · simp only [extFL, dif_pos h, liftAll, extσ]
    congr 1
    funext α
    simp only [vY, JB_apply, vX, Jfree_apply, PiLp.smul_apply, smul_eq_mul, extYE, extY]
    rw [dif_pos h]; rfl
  · simp only [extFL, dif_neg h, liftAll, extσ, lift, if_true]
    have : vX β (extYE q y) c = 0 := by
      funext α
      simp only [vX, Jfree_apply, PiLp.smul_apply, smul_eq_mul, extYE, extY]
      rw [dif_neg h]; simp
    rw [this, chartQ_zero]; rfl

theorem extσ_true (q : Block d N) : extσ q (fun _ : BL d s N q => true) = allTrue := by
  funext c; simp [extσ, allTrue]

theorem nFlip_extσ (q : Block d N) (σ : BL d s N q → Bool) :
    nFlip (extσ q σ) = ∑ c : BL d s N q, if σ c then (0 : ℝ) else 1 := by
  rw [nFlip, ← Fintype.sum_subtype_add_sum_subtype (fun c : FL d s N => blk c.1.1.1 = q)]
  have h0 : ∑ a : {a : FL d s N // ¬ blk a.1.1.1 = q},
      (if extσ q σ a.1 then (0 : ℝ) else 1) = 0 :=
    Finset.sum_eq_zero fun a _ => by simp [extσ, a.2]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [extσ, c.2]

theorem abs_extYE_le {p : ℝ} (hp : 0 ≤ p) (q : Block d N) {y : EuclideanSpace ℝ (FreeIdxB d s N q)}
    (hy : ∀ i, |y.ofLp i| ≤ p) : ∀ I, |(extYE q y).ofLp I| ≤ p := fun I => by
  simp only [extYE, extY]; split_ifs
  · exact hy _
  · simpa using hp

/-- Upper-hemisphere block action `S_+(y)`. -/
noncomputable def SplusLoc (β : ℝ) (q : Block d N) (y : EuclideanSpace ℝ (FreeIdxB d s N q)) : ℝ :=
  wilsonDev (locCfg q (liftAll (fun _ => true) (vY β q y)))

/-- Block fold sum (sign lifts of the block's links only). -/
noncomputable def foldLoc (β : ℝ) (q : Block d N) (y : EuclideanSpace ℝ (FreeIdxB d s N q)) : ℝ :=
  ∑ σ : BL d s N q → Bool,
    Real.exp (-(β * (wilsonDev (locCfg q (liftAll σ (vY β q y))) - SplusLoc β q y)))

/-- Block Haar-Jacobian part. -/
noncomputable def haarLoc (β : ℝ) (q : Block d N) (y : EuclideanSpace ℝ (FreeIdxB d s N q)) : ℝ :=
  2 * ∑ c, Real.log (1 + ∑ α, vY β q y c α ^ 2)

/-- **The block log-density remainder** `V_q = βS_+ − ½⟨y,K_q y⟩ + haar − log fold`. -/
noncomputable def VLoc (β : ℝ) (q : Block d N) (y : EuclideanSpace ℝ (FreeIdxB d s N q)) : ℝ :=
  β * SplusLoc β q y - (1 / 2) * (y.ofLp ⬝ᵥ (Kq d s N q) *ᵥ y.ofLp) + haarLoc β q y -
    Real.log (foldLoc β q y)

theorem foldLoc_bounds (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p)
    (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β) (q : Block d N)
    {y : EuclideanSpace ℝ (FreeIdxB d s N q)} (hy : ∀ i, |y.ofLp i| ≤ p) :
    1 ≤ foldLoc β q y ∧
      foldLoc β q y ≤ (1 + Real.exp (-(β / foldConst d s))) ^ Fintype.card (BL d s N q) := by
  have hK := foldConst_pos (s := s) hs hd
  have hY := abs_extYE_le hp q hy
  set g : Bool → ℝ := fun b => if b then 1 else Real.exp (-(β / foldConst d s)) with hg
  have hS : ∀ σ : BL d s N q → Bool, wilsonDev (locCfg q (liftAll σ (vY β q y))) - SplusLoc β q y =
      wilsonDev (cfgσ β (extσ q σ) (extYE q y)) - wilsonDev (cfgσ β allTrue (extYE q y)) := by
    intro σ
    rw [SplusLoc, locCfg_lift_eq, locCfg_lift_eq, extσ_true]
  constructor
  · have h1 : Real.exp (-(β * (wilsonDev (locCfg q (liftAll (fun _ => true) (vY β q y))) -
        SplusLoc β q y))) = 1 := by simp [SplusLoc]
    rw [foldLoc, ← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : BL d s N q => true)), h1]
    linarith [Finset.sum_nonneg fun σ (_ : σ ∈ Finset.univ.erase (fun _ : BL d s N q => true)) =>
      (Real.exp_pos (-(β * (wilsonDev (locCfg q (liftAll σ (vY β q y))) - SplusLoc β q y)))).le]
  · have hterm : ∀ σ : BL d s N q → Bool,
        Real.exp (-(β * (wilsonDev (locCfg q (liftAll σ (vY β q y))) - SplusLoc β q y))) ≤
          ∏ c, g (σ c) := by
      intro σ
      rw [hS]
      have h1 := foldGap hβ hp hpβ (extσ q σ) hY hs hd
      rw [nFlip_extσ] at h1
      have h2 : ∏ c, g (σ c) = Real.exp (-(β / foldConst d s) *
          ∑ c : BL d s N q, if σ c then (0 : ℝ) else 1) := by
        rw [Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun c _ => ?_
        simp only [hg]; split_ifs <;> simp
      rw [h2]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left h1 hβ.le
      have e : -(β / foldConst d s) * (∑ c : BL d s N q, if σ c then (0 : ℝ) else 1) =
          -(β * ((∑ c : BL d s N q, if σ c then (0 : ℝ) else 1) / foldConst d s)) := by ring
      rw [e]; linarith
    unfold foldLoc
    refine (Finset.sum_le_sum fun σ _ => hterm σ).trans (le_of_eq ?_)
    rw [sum_univ_prod_bool]; simp [hg]

theorem haarLoc_bounds {β p : ℝ} (hβ : 0 < β) (q : Block d N)
    {y : EuclideanSpace ℝ (FreeIdxB d s N q)} (hy : ∀ i, |y.ofLp i| ≤ p) :
    0 ≤ haarLoc β q y ∧
      haarLoc β q y ≤ 6 * (Fintype.card (BL d s N q) : ℝ) * ((s : ℝ) ^ 2 * p ^ 2 / β) := by
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hv : ∀ c α, vY β q y c α ^ 2 ≤ (s : ℝ) ^ 2 * p ^ 2 / β := by
    intro c α
    simp only [vY, JB_apply, PiLp.smul_apply, smul_eq_mul]
    rw [mul_pow, div_pow, Real.sq_sqrt hβ.le]
    have h2 : y.ofLp ((eqvB d s N q).symm (c, α)) ^ 2 ≤ p ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hy _) 2
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hβ]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hterm : ∀ c, 0 ≤ Real.log (1 + ∑ α, vY β q y c α ^ 2) ∧
      Real.log (1 + ∑ α, vY β q y c α ^ 2) ≤ 3 * ((s : ℝ) ^ 2 * p ^ 2 / β) := by
    intro c
    have h0 : 0 ≤ ∑ α, vY β q y c α ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨Real.log_nonneg (by linarith), ?_⟩
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + ∑ α, vY β q y c α ^ 2 by linarith)
    have h2 : ∑ α, vY β q y c α ^ 2 ≤ 3 * ((s : ℝ) ^ 2 * p ^ 2 / β) := by
      rw [Fin.sum_univ_three]; linarith [hv c 0, hv c 1, hv c 2]
    linarith
  unfold haarLoc
  refine ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg fun c _ => (hterm c).1), ?_⟩
  calc 2 * ∑ c, Real.log (1 + ∑ α, vY β q y c α ^ 2)
      ≤ 2 * ∑ _c : BL d s N q, 3 * ((s : ℝ) ^ 2 * p ^ 2 / β) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => (hterm c).2) (by norm_num)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Local Wilson Taylor bound for the block. -/
theorem wilson_quad_block {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p)
    (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β) (q : Block d N)
    {y : EuclideanSpace ℝ (FreeIdxB d s N q)} (hy : ∀ i, |y.ofLp i| ≤ p) :
    |β * SplusLoc β q y - (1 / 2) * (y.ofLp ⬝ᵥ (Kq d s N q) *ᵥ y.ofLp)| ≤
      42 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) * (4 * d * Fintype.card (BL d s N q)) := by
  have hY := abs_extYE_le hp q hy
  have hA : ∀ r, |ext0 (extYE q y).ofLp r| ≤ p := fun r => by
    unfold ext0; split_ifs
    · exact hY _
    · simpa using hp
  have hB : ∀ ℓ α, ℓ ∉ Bset d s N q → ext0 (extYE q y).ofLp (ℓ, α) = 0 := by
    intro ℓ α hℓ
    simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
    unfold ext0
    split_ifs with hf
    · simp only [extYE, extY]
      rw [dif_neg (fun hb => hℓ ⟨hf, hb⟩)]
    · rfl
  have h := wilson_quad_approx_loc hβ hp hpβ _ hA (Bset d s N q) hB
  rw [card_Bset] at h
  rw [SplusLoc, locCfg_lift_eq, extσ_true, cfgσ_allTrue, Kq_quad, axialK_quad]
  have e : (1 / 2 : ℝ) * ((s : ℝ) ^ 2 * ∑ P, ((curlMat (d := d) (s := s) (N := N)) *ᵥ
      ext0 (extY q y.ofLp)) P ^ 2) = (s : ℝ) ^ 2 / 2 * ∑ P, ((curlMat (d := d) (s := s) (N := N)) *ᵥ
      ext0 (extY q y.ofLp)) P ^ 2 := by ring
  rw [e]
  exact h

/-- **The N-independent block deviation**
`δ_loc(β,p) = 42·4d·(d s^d)·s³p³/√β + 6(d s^d)·s²p²/β + (d s^d)·log(1 + e^{−β/K_f})`. -/
noncomputable def deltaLoc (d s : ℕ) (β p : ℝ) : ℝ :=
  42 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) * (4 * d * (d * (s : ℝ) ^ d)) +
    6 * (d * (s : ℝ) ^ d) * ((s : ℝ) ^ 2 * p ^ 2 / β) +
    (d * (s : ℝ) ^ d) * Real.log (1 + Real.exp (-(β / foldConst d s)))

/-- **PRIORITY 4 (`quad_approx` for the block, N-uniform):** on the block box,
`|V_q(y)| ≤ δ_loc(β,p)`, with `δ_loc` independent of `N` and of `q`. -/
theorem VLoc_bound (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p)
    (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β) (q : Block d N)
    {y : EuclideanSpace ℝ (FreeIdxB d s N q)} (hy : ∀ i, |y.ofLp i| ≤ p) :
    |VLoc β q y| ≤ deltaLoc d s β p := by
  have h1 := wilson_quad_block hβ hp hpβ q hy
  have h2 := haarLoc_bounds hβ q hy
  obtain ⟨hF1, hF2⟩ := foldLoc_bounds hs hd hβ hp hpβ q hy
  have hL0 : 0 ≤ Real.log (foldLoc β q y) := Real.log_nonneg hF1
  have hL1 : Real.log (foldLoc β q y) ≤
      Fintype.card (BL d s N q) * Real.log (1 + Real.exp (-(β / foldConst d s))) := by
    refine (Real.log_le_log (by linarith) hF2).trans (le_of_eq ?_)
    rw [Real.log_pow]
  have hc := card_BL_le (d := d) (s := s) (N := N) q
  have hE : 0 ≤ (s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β :=
    div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg s) 3) (pow_nonneg hp 3)) (Real.sqrt_nonneg β)
  have hT : 0 ≤ (s : ℝ) ^ 2 * p ^ 2 / β :=
    div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg s) 2) (pow_nonneg hp 2)) hβ.le
  have hl : 0 ≤ Real.log (1 + Real.exp (-(β / foldConst d s))) :=
    Real.log_nonneg (by linarith [Real.exp_pos (-(β / foldConst d s))])
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have k1 : 42 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) * (4 * d * Fintype.card (BL d s N q)) ≤
      42 * ((s : ℝ) ^ 3 * p ^ 3 / Real.sqrt β) * (4 * d * (d * (s : ℝ) ^ d)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by linarith)) (by linarith)
  have k2 : 6 * (Fintype.card (BL d s N q) : ℝ) * ((s : ℝ) ^ 2 * p ^ 2 / β) ≤
      6 * (d * (s : ℝ) ^ d) * ((s : ℝ) ^ 2 * p ^ 2 / β) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) hT
  have k3 : (Fintype.card (BL d s N q) : ℝ) * Real.log (1 + Real.exp (-(β / foldConst d s))) ≤
      (d * (s : ℝ) ^ d) * Real.log (1 + Real.exp (-(β / foldConst d s))) :=
    mul_le_mul_of_nonneg_right hc hl
  have hV : VLoc β q y = (β * SplusLoc β q y - (1 / 2) * (y.ofLp ⬝ᵥ (Kq d s N q) *ᵥ y.ofLp)) +
      haarLoc β q y - Real.log (foldLoc β q y) := rfl
  rw [hV, deltaLoc]
  have ha := abs_le.mp h1
  rw [abs_le]
  constructor <;> linarith [ha.1, ha.2, h2.1, h2.2]

/-! ### C5. `w_q = r_q e^{−V_q}` exactly (the global normaliser never appears) -/

/-- Normalisation of `N(0, K_q⁻¹)`. -/
noncomputable def gaussConstB (d s N : ℕ) [NeZero s] [NeZero N] (q : Block d N) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card (FreeIdxB d s N q) *
    (Real.sqrt ((Kq d s N q)⁻¹.det))⁻¹

theorem gaussConstB_pos (q : Block d N) : 0 < gaussConstB d s N q := by
  have := (Kq_inv_posDef (d := d) (s := s) (N := N) q).det_pos
  unfold gaussConstB; positivity

/-- **The block constant** `r_q = Z_q⁻¹ (s/√β)^{|q-coords|} (2π²)^{−|q-links|} / c_{K_q}`:
it involves only the block normaliser `Z_q`, never the global `Z`. -/
noncomputable def rLoc (d s N : ℕ) [NeZero s] [NeZero N] (β : ℝ) (q : Block d N) : ℝ :=
  (specZ d s N β q).toReal⁻¹ * jacB d s N β q *
    ((2 * Real.pi ^ 2)⁻¹) ^ Fintype.card (BL d s N q) / gaussConstB d s N q

theorem foldLoc_pos (β : ℝ) (q : Block d N) (y) : 0 < foldLoc (d := d) (s := s) (N := N) β q y :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- **`w_q = r_q e^{−V_q}` everywhere.** -/
theorem wLoc_eq (β : ℝ) (q : Block d N) (y : EuclideanSpace ℝ (FreeIdxB d s N q)) :
    wLoc β q y = rLoc d s N β q * Real.exp (-VLoc β q y) := by
  have hZ := specZ_toReal_pos (d := d) (s := s) (N := N) β q
  have hF := foldLoc_pos β q y
  have hg := gaussConstB_pos (d := d) (s := s) (N := N) q
  have hsum : ∑ σ : BL d s N q → Bool, Real.exp (-(β * wilsonDev (locCfg q (liftAll σ (vY β q y))))) =
      Real.exp (-(β * SplusLoc β q y)) * foldLoc β q y := by
    rw [foldLoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Real.exp_add]; congr 1; ring
  have hprod : ∏ c, gnomDens (vY β q y c) =
      ((2 * Real.pi ^ 2)⁻¹) ^ Fintype.card (BL d s N q) * Real.exp (-haarLoc β q y) := by
    have hterm : ∀ c : BL d s N q, gnomDens (vY β q y c) =
        (2 * Real.pi ^ 2)⁻¹ * Real.exp (-(2 * Real.log (1 + ∑ α, vY β q y c α ^ 2))) := by
      intro c
      have hpos : 0 < 1 + ∑ α, vY β q y c α ^ 2 :=
        add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [gnomDens, show -(2 * Real.log (1 + ∑ α, vY β q y c α ^ 2)) =
        -(Real.log ((1 + ∑ α, vY β q y c α ^ 2) ^ 2)) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_neg, Real.exp_log (pow_pos hpos 2)]
    rw [Finset.prod_congr rfl fun c _ => hterm c, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, haarLoc, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  have hgauss : gaussPDFMat ((Kq d s N q)⁻¹) y =
      gaussConstB d s N q * Real.exp (-(1 / 2) * (y.ofLp ⬝ᵥ (Kq d s N q) *ᵥ y.ofLp)) := by
    rw [gaussPDFMat, Kq_inv_inv, gaussConstB]
  rw [wLoc, mLoc, hsum, hprod, hgauss, rLoc, VLoc]
  set Q := y.ofLp ⬝ᵥ (Kq d s N q) *ᵥ y.ofLp
  rw [show -(β * SplusLoc β q y - (1 / 2) * Q + haarLoc β q y - Real.log (foldLoc β q y)) =
      -(β * SplusLoc β q y) + (1 / 2) * Q + -haarLoc β q y + Real.log (foldLoc β q y) by ring,
    Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hF,
    show -(1 / 2) * Q = -((1 / 2) * Q) by ring, Real.exp_neg]
  have hq : Real.exp (-(Q / 2)) * Real.exp (Q / 2) = 1 := by rw [← Real.exp_add]; simp
  field_simp
  linear_combination (-(jacB d s N β q)) * hq

/-! ### C6. The block normaliser: an N-independent lower bound -/

/-- **The N-independent block normaliser bound**
`Z_loc(β) = e^{−32 d (d s^d)} (⌈4√β⌉ + 1)^{−4 d s^d}`. -/
noncomputable def ZlowLoc (d s : ℕ) (β : ℝ) : ℝ :=
  Real.exp (-(8 * (4 * d * (d * (s : ℝ) ^ d)))) *
    (1 / ((Nat.ceil (4 * Real.sqrt β) + 1 : ℝ) ^ 4)) ^ (d * s ^ d)

omit [NeZero s] in
theorem ZlowLoc_pos (β : ℝ) : 0 < ZlowLoc d s β := by unfold ZlowLoc; positivity

theorem card_BL_le_nat (q : Block d N) : Fintype.card (BL d s N q) ≤ d * s ^ d := by
  have := card_BL_le (d := d) (s := s) (N := N) q
  exact_mod_cast this

open MathIR.YM.BalabanSmallFieldHaarBallVolume in
/-- **Local normalisation (PRIORITY 2):** the block normaliser is bounded below by a quantity
independent of `N`: `Z_q(β) ≥ e^{−8βδ² · 4d|q|} (⌈4/δ⌉+1)^{−4|q|}`; only plaquettes touching the
block enter. -/
theorem specZ_ge {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) (q : Block d N) :
    Real.exp (-(β * (8 * δ ^ 2 * (4 * d * Fintype.card (BL d s N q))))) *
        (1 / ((Nat.ceil (4 / δ) + 1 : ℝ) ^ 4)) ^ Fintype.card (BL d s N q) ≤
      (specZ d s N β q).toReal := by
  set B := 8 * δ ^ 2 * (4 * d * (Fintype.card (BL d s N q) : ℝ)) with hB
  have hball := prodHaar_configBall_ge (BL d s N q) hδ
  have hpt : ∀ c ∈ configBall (BL d s N q) δ,
      ENNReal.ofReal (Real.exp (-(β * B))) ≤ boltz β (locCfg q c) := by
    intro c hc
    set W := locCfg q c with hWdef
    have hlink : ∀ ℓ, qd (W ℓ) SU2.one ≤ δ := by
      intro ℓ
      by_cases h : IsFree ℓ ∧ blk ℓ.1 = q
      · have hW : W ℓ = c ⟨⟨⟨ℓ, h.1.1⟩, h.1.2⟩, h.2⟩ := locCfg_block q c ⟨⟨⟨ℓ, h.1.1⟩, h.1.2⟩, h.2⟩
        rw [hW]
        have := (mem_configBall_iff δ c).mp hc ⟨⟨⟨ℓ, h.1.1⟩, h.1.2⟩, h.2⟩
        rw [mem_su2Ball_iff, su2DistSq_one_eq] at this
        exact (pow_le_pow_iff_left₀ (qd_nonneg _ _) hδ.le (by norm_num)).mp this
      · rw [hWdef, locCfg_off q c ℓ h, ← BalabanStage4Regularity.one_def, qd_self]; exact hδ.le
    have hwd : wilsonDev W ≤ B := by
      unfold wilsonDev
      have h := sum_touch_le (Bset d s N q)
        (fun x μ ν => if μ < ν then 1 - SU2.halfTr (plaqT W x μ ν) else 0)
        (M := 8 * δ ^ 2) (by positivity) (fun x μ ν => by
          split_ifs
          · have hq := qd_plaqT_le_sum W x μ ν
            have h4 : qd (plaqT W x μ ν) SU2.one ≤ 4 * δ := by
              linarith [hlink (x, μ), hlink (x + unitVec μ, ν), hlink (x + unitVec ν, μ),
                hlink (x, ν)]
            have h16 := pow_le_pow_left₀ (qd_nonneg _ _) h4 2
            rw [qd_one_sq] at h16
            simp only [chord] at h16; simp only [SU2.halfTr]; nlinarith
          · positivity) (fun x μ ν hk => by
          have h1 : ∀ k, W (linkPos x μ ν k) = 1 := fun k => locCfg_off q c _ (fun hh => hk k (by
            simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and]; exact hh))
          have e0 := h1 0; have e1 := h1 1; have e2 := h1 2; have e3 := h1 3
          simp only [linkPos, plaqPos, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at e0 e1 e2 e3
          simp only [plaqT, e0, e1, e2, e3, inv_one']
          rw [← BalabanStage4Regularity.one_def, SU2.mul_one, SU2.mul_one, SU2.mul_one]
          simp [SU2.halfTr, SU2.one])
      rw [card_Bset] at h
      refine h.trans (le_of_eq ?_)
      rw [hB]
    rw [boltz]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  have hZ := specZ_ne (d := d) (s := s) (N := N) β q
  have hmeas := measurableSet_configBall (BL d s N q) δ
  have hle : ENNReal.ofReal (Real.exp (-(β * B))) * prodHaar (BL d s N q) (configBall (BL d s N q) δ) ≤
      specZ d s N β q := by
    rw [specZ, ← lintegral_indicator_const hmeas]
    refine lintegral_mono fun c => ?_
    by_cases hc : c ∈ configBall (BL d s N q) δ
    · rw [Set.indicator_of_mem hc]; exact hpt c hc
    · rw [Set.indicator_of_notMem hc]; exact zero_le
  have h2 := ENNReal.toReal_mono hZ.2 hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h2
  refine le_trans ?_ h2
  exact mul_le_mul_of_nonneg_left hball (Real.exp_pos _).le

/-- **`Z_loc(β) ≤ Z_q(β)` for every `N` and every block `q`.** -/
theorem ZlowLoc_le_specZ {β : ℝ} (hβ : 0 < β) (q : Block d N) :
    ZlowLoc d s β ≤ (specZ d s N β q).toReal := by
  have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have h := specZ_ge (d := d) (s := s) (N := N) hβ.le (one_div_pos.mpr hsβ) q
  have e1 : β * (8 * (1 / Real.sqrt β) ^ 2 * (4 * d * (Fintype.card (BL d s N q) : ℝ))) =
      8 * (4 * d * (Fintype.card (BL d s N q) : ℝ)) := by
    rw [div_pow, Real.sq_sqrt hβ.le]; field_simp
  have e2 : 4 / (1 / Real.sqrt β) = 4 * Real.sqrt β := by field_simp
  rw [e1, e2] at h
  refine le_trans ?_ h
  unfold ZlowLoc
  have hc := card_BL_le (d := d) (s := s) (N := N) q
  have hX : (1 : ℝ) ≤ (Nat.ceil (4 * Real.sqrt β) + 1 : ℝ) ^ 4 := one_le_pow₀ (by
    have : (0 : ℝ) ≤ Nat.ceil (4 * Real.sqrt β) := Nat.cast_nonneg _
    linarith)
  have hb0 : 0 ≤ 1 / ((Nat.ceil (4 * Real.sqrt β) + 1 : ℝ) ^ 4) := by positivity
  have hb1 : 1 / ((Nat.ceil (4 * Real.sqrt β) + 1 : ℝ) ^ 4) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact hX
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (pow_le_pow_of_le_one hb0 hb1 (card_BL_le_nat q))
    (pow_nonneg hb0 _) (Real.exp_pos _).le
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have : 4 * (d : ℝ) * (Fintype.card (BL d s N q) : ℝ) ≤ 4 * d * (d * (s : ℝ) ^ d) :=
    mul_le_mul_of_nonneg_left hc (by linarith)
  linarith

/-! ### C7. Large field for the block law, chart failure, and the reference tail -/

theorem spec_le_of_wilsonDev {β : ℝ} (hβ : 0 ≤ β) (q : Block d N)
    {E : Set (BL d s N q → SU2)} (hE : MeasurableSet E) (θ : ℝ)
    (hθ : ∀ a ∈ E, θ ≤ wilsonDev (locCfg q a)) :
    (spec d s N β q E).toReal ≤ Real.exp (-(β * θ)) / (specZ d s N β q).toReal := by
  have hZ := specZ_ne (d := d) (s := s) (N := N) β q
  have h1 : spec d s N β q E ≤ (specZ d s N β q)⁻¹ * ENNReal.ofReal (Real.exp (-(β * θ))) := by
    rw [← lintegral_indicator_one hE, lintegral_spec β q _ (measurable_one.indicator hE)]
    refine mul_le_mul_right (le_trans (lintegral_mono (g := fun _ => ENNReal.ofReal
      (Real.exp (-(β * θ)))) fun a => ?_) ?_) _
    · by_cases ha : a ∈ E
      · rw [Set.indicator_of_mem ha, Pi.one_apply, mul_one, boltz]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have := hθ a ha
        nlinarith
      · rw [Set.indicator_of_notMem ha, mul_zero]; exact zero_le
    · rw [lintegral_const, measure_univ, mul_one]
  have hne : (specZ d s N β q)⁻¹ * ENNReal.ofReal (Real.exp (-(β * θ))) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hZ.1) ENNReal.ofReal_ne_top
  refine (ENNReal.toReal_mono hne h1).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (Real.exp_pos _).le, div_eq_inv_mul]

/-- Chart failure inside the block. -/
def lowerHemiB (q : Block d N) : Set (BL d s N q → SU2) := {a | ∃ c, (a c).a0 ≤ 0}

theorem measurableSet_lowerHemiB (q : Block d N) : MeasurableSet (lowerHemiB (d := d) (s := s) (N := N) q) := by
  have : lowerHemiB (d := d) (s := s) (N := N) q = ⋃ c, {a : BL d s N q → SU2 | (a c).a0 ≤ 0} := by
    ext a; simp [lowerHemiB]
  rw [this]
  exact MeasurableSet.iUnion fun c => measurableSet_le (SU2.measurable_a0.comp (measurable_pi_apply c))
    measurable_const

theorem locCfg_lowerHemi (q : Block d N) {a : BL d s N q → SU2} (ha : a ∈ lowerHemiB q) :
    locCfg q a ∈ lowerHemi (oneCfg (d := d) (s := s) (N := N)) := by
  obtain ⟨c, hc⟩ := ha
  exact ⟨c.1.1.1, by rw [mul_inv_oneCfg, locCfg_block]; exact hc⟩

theorem locCfg_tree (q : Block d N) (a : BL d s N q → SU2) : ∀ ℓ, IsTree ℓ → locCfg q a ℓ = 1 :=
  fun ℓ h => locCfg_off q a ℓ fun hh => hh.1.1 h

theorem locCfg_ax (q : Block d N) (a : BL d s N q → SU2) : ∀ qμ, locCfg q a (axLink (s := s) qμ) = 1 :=
  fun qμ => locCfg_off q a _ fun hh => hh.1.2 ⟨qμ, rfl⟩

/-- **Block chart failure**: `γ_q(lower hemisphere on a block link) ≤ e^{−β/regConst²} / Z_loc(β)`. -/
theorem hemiB_le (hs : 2 ≤ s) (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β) (q : Block d N) :
    (spec d s N β q (lowerHemiB q)).toReal ≤
      Real.exp (-(β / (regConst d s : ℝ) ^ 2)) / ZlowLoc d s β := by
  have hR := regConst_pos hs hd
  refine (spec_le_of_wilsonDev hβ.le q (measurableSet_lowerHemiB q) (1 / (regConst d s : ℝ) ^ 2)
    fun a ha => wilsonDev_ge_of_lowerHemi hs hd _ (locCfg_tree q a) (locCfg_ax q a)
      (locCfg_lowerHemi q ha)).trans ?_
  rw [show β * (1 / (regConst d s : ℝ) ^ 2) = β / (regConst d s : ℝ) ^ 2 by ring]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (ZlowLoc_pos β) (ZlowLoc_le_specZ hβ q)

/-- The block small-field box. -/
def boxB (q : Block d N) (p : ℝ) : Set (EuclideanSpace ℝ (FreeIdxB d s N q)) :=
  {y | ∀ i, |y.ofLp i| ≤ p}

theorem measurableSet_boxB (q : Block d N) (p : ℝ) : MeasurableSet (boxB (d := d) (s := s) (N := N) q p) := by
  have : boxB (d := d) (s := s) (N := N) q p = ⋂ i, {y | |y.ofLp i| ≤ p} := by ext y; simp [boxB]
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const

theorem fluctCoord_locCfg (β : ℝ) (q : Block d N) (a : BL d s N q → SU2) (i : FreeIdxB d s N q) :
    (fluctCoord oneCfg β (locCfg q a)).ofLp i.1.1 = (locChart β q a).ofLp i := by
  simp only [fluctCoord, locChart, mul_inv_oneCfg]
  congr 2
  exact locCfg_block q a (eqvB d s N q i).1

/-- **Block large field**: with `s²p² ≤ β`, `γ_q(chart outside the box) ≤ e^{−s²p²/(4regConst²)} / Z_loc(β)`. -/
theorem largeFieldB_le (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p)
    (hpβ : (s : ℝ) ^ 2 * p ^ 2 ≤ β) (q : Block d N) :
    (locLaw d s N β q (boxB q p)ᶜ).toReal ≤
      Real.exp (-((s : ℝ) ^ 2 * p ^ 2 / (4 * (regConst d s : ℝ) ^ 2))) / ZlowLoc d s β := by
  have hR := regConst_pos hs hd
  have hS := (measurableSet_boxB (d := d) (s := s) (N := N) q p).compl
  rw [locLaw, Measure.map_apply (measurable_locChart β q) hS]
  set θ := (s : ℝ) ^ 2 * p ^ 2 / (4 * (regConst d s : ℝ) ^ 2 * β) with hθ
  refine (spec_le_of_wilsonDev hβ.le q (measurable_locChart β q hS) θ fun a ha => ?_).trans ?_
  · by_cases hH : locCfg q a ∈ lowerHemi (oneCfg (d := d) (s := s) (N := N))
    · refine le_trans ?_ (wilsonDev_ge_of_lowerHemi hs hd _ (locCfg_tree q a) (locCfg_ax q a) hH)
      rw [hθ, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · refine wilsonDev_ge_of_large hs hd hβ hp hpβ _ (locCfg_tree q a) (locCfg_ax q a) hH ?_
      intro hsf
      apply ha
      intro i
      rw [← fluctCoord_locCfg]
      exact hsf i.1.1
  · rw [show β * θ = (s : ℝ) ^ 2 * p ^ 2 / (4 * (regConst d s : ℝ) ^ 2) by rw [hθ]; field_simp]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (ZlowLoc_pos β) (ZlowLoc_le_specZ hβ q)

/-- **Block reference tail, N-uniform**: `N(0,K_q⁻¹)(box ᶜ) ≤ 6 d s^d e^{−c_loc p²/2}`. -/
theorem gaussB_tail_le (hs : 2 ≤ s) (hd : 2 ≤ d) {p : ℝ} (hp : 0 ≤ p) (q : Block d N) :
    (gaussB d s N q (boxB q p)ᶜ).toReal ≤
      2 * (3 * (d * (s : ℝ) ^ d)) * Real.exp (-(p ^ 2 * coercLoc d s / 2)) := by
  have hc := coercLoc_pos hs hd
  have h := mvGauss_box_complement ((Kq d s N q)⁻¹) (Kq_inv_posDef q).posSemidef
    (σ2 := 1 / coercLoc d s) (by positivity) (Kq_inv_diag_le hs hd q) hp
  have e : p ^ 2 / (2 * (1 / coercLoc d s)) = p ^ 2 * coercLoc d s / 2 := by field_simp
  rw [e] at h
  refine (le_of_eq_of_le rfl h).trans ?_
  rw [card_FreeIdxB]
  have hcb := card_BL_le (d := d) (s := s) (N := N) q
  push_cast
  have : 0 ≤ Real.exp (-(p ^ 2 * coercLoc d s / 2)) := (Real.exp_pos _).le
  nlinarith

/-- **The N-independent block εL**: the largest of the three block masses. -/
noncomputable def epsLoc (d s : ℕ) (β p : ℝ) : ℝ :=
  max (Real.exp (-(β / (regConst d s : ℝ) ^ 2)) / ZlowLoc d s β)
    (max (Real.exp (-((s : ℝ) ^ 2 * p ^ 2 / (4 * (regConst d s : ℝ) ^ 2))) / ZlowLoc d s β)
      (2 * (3 * (d * (s : ℝ) ^ d)) * Real.exp (-(p ^ 2 * coercLoc d s / 2))))

/-! ### C8. The local bridge -/

/-- **The local (one-block) bridge** at the trivial exterior.  For block `q` of the torus
`(ℤ/sNℤ)^d`: the block precision `K_q` is coercive with the N-uniform constant `c_loc(d,s)`, the
block chart-failure mass is `≤ εL`, and the chart law of the exact one-block specification is
compared with `N(0, K_q⁻¹)` on the block box (`GaussianComparisonBridge`: density `w = r e^{−V}`,
`|V| ≤ δ` on the box, both large-field masses `≤ εL`). -/
structure LocalBridge (d s N : ℕ) [NeZero s] [NeZero N] (q : Block d N) (β p δ εL : ℝ) : Prop where
  β_pos : 0 < β
  K_coercive : ∀ y : FreeIdxB d s N q → ℝ, coercLoc d s * ∑ i, y i ^ 2 ≤ y ⬝ᵥ (Kq d s N q *ᵥ y)
  hemi : (spec d s N β q (lowerHemiB q)).toReal ≤ εL
  cmp : Nonempty (GaussianComparisonBridge (locLaw d s N β q) (gaussB d s N q) (boxB q p) δ εL)

/-- **PRIORITY 4: the local bridge, explicit.**  For `s, d ≥ 2`, every `N`, every block `q`,
`β > 0`, `0 ≤ p`, `144 s²p² ≤ β`: a `LocalBridge` with `δ = δ_loc(β,p)` and `εL = ε_loc(β,p)`,
both functions of `(d, s, β, p)` only — independent of `N` and of `q`. -/
theorem localBridgeAt (hs : 2 ≤ s) (hd : 2 ≤ d) {β p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p)
    (hpβ : 144 * ((s : ℝ) ^ 2 * p ^ 2) ≤ β) (q : Block d N) :
    LocalBridge d s N q β p (deltaLoc d s β p) (epsLoc d s β p) where
  β_pos := hβ
  K_coercive := Kq_coercive q
  hemi := (hemiB_le hs hd hβ q).trans (le_max_left _ _)
  cmp := ⟨{
    w := wLoc β q
    w_meas := measurable_wLoc β q
    w_nonneg := wLoc_nonneg β q
    density := locLaw_density hβ q
    Ω_meas := measurableSet_boxB q p
    r := rLoc d s N β q
    V := VLoc β q
    small_field := fun y _ => wLoc_eq β q y
    quad_approx := fun _ hy => VLoc_bound hs hd hβ hp hpβ q hy
    large_field_μ := (largeFieldB_le hs hd hβ hp (by
        have : 0 ≤ (s : ℝ) ^ 2 * p ^ 2 := by positivity
        linarith) q).trans ((le_max_left _ _).trans (le_max_right _ _))
    large_field_ν := (gaussB_tail_le hs hd hp q).trans ((le_max_right _ _).trans (le_max_right _ _)) }⟩

/-- **Bridge ⇒ block expectations are Gaussian up to `K(θ(δ,εL) + 2εL)`, uniformly in `N`.** -/
theorem LocalBridge.expect_le {q : Block d N} {β p δ εL : ℝ} (B : LocalBridge d s N q β p δ εL)
    (hε : εL < 1) (F : EuclideanSpace ℝ (FreeIdxB d s N q) → ℝ) (hF : Measurable F) {K : ℝ}
    (hK : 0 ≤ K) (hFK : ∀ y, |F y| ≤ K) :
    |∫ y, F y ∂locLaw d s N β q - ∫ y, F y ∂gaussB d s N q| ≤ K * (bridgeTheta δ εL + 2 * εL) := by
  obtain ⟨C⟩ := B.cmp
  exact C.expect_le hε F hF hK hFK

/-! ### C9. Limits along `p = β^{1/8}`: thresholds independent of `N` -/

omit [NeZero s] in
theorem inv_ZlowLoc_le {β : ℝ} (hβ : 1 ≤ β) :
    1 / ZlowLoc d s β ≤ Real.exp (8 * (4 * d * (d * (s : ℝ) ^ d))) *
      ((6 : ℝ) ^ 4) ^ (d * s ^ d) * (β ^ (1 / 4 : ℝ)) ^ (8 * (d * s ^ d)) := by
  have hsq : 1 ≤ Real.sqrt β := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hβ
  have hX : (Nat.ceil (4 * Real.sqrt β) + 1 : ℝ) ≤ 6 * Real.sqrt β := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * Real.sqrt β by positivity)
    linarith
  have hX0 : (0 : ℝ) < Nat.ceil (4 * Real.sqrt β) + 1 := by positivity
  unfold ZlowLoc
  rw [one_div, mul_inv, ← Real.exp_neg, neg_neg, ← inv_pow, one_div, inv_inv]
  rw [mul_assoc (Real.exp _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [pow_mul (β ^ (1 / 4 : ℝ)) 8 (d * s ^ d), ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [show (β ^ (1 / 4 : ℝ)) ^ 8 = ((β ^ (1 / 4 : ℝ)) ^ 2) ^ 4 by ring,
    ← sqrt_eq_quarter_sq (by linarith), ← mul_pow]
  exact pow_le_pow_left₀ hX0.le hX 4

open Filter Topology in
omit [NeZero s] in
theorem tendsto_exp_div_ZlowLoc {a A : ℝ} (ha : 0 < a) :
    Tendsto (fun β : ℝ => A * Real.exp (-(a * β ^ (1 / 4 : ℝ))) / ZlowLoc d s β) atTop (𝓝 0) := by
  set m := 8 * (d * s ^ d)
  set C := Real.exp (8 * (4 * d * (d * (s : ℝ) ^ d))) * ((6 : ℝ) ^ 4) ^ (d * s ^ d)
  have hx : Tendsto (fun β : ℝ => β ^ (1 / 4 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  have hg : Tendsto (fun β : ℝ => |A| * C * ((β ^ (1 / 4 : ℝ)) ^ m *
      Real.exp (-(a * β ^ (1 / 4 : ℝ))))) atTop (𝓝 0) := by
    have := ((tendsto_pow_mul_exp_neg_mul m ha).comp hx).const_mul (|A| * C)
    rw [mul_zero] at this; exact this
  have hg' : Tendsto (fun β : ℝ => -(|A| * C * ((β ^ (1 / 4 : ℝ)) ^ m *
      Real.exp (-(a * β ^ (1 / 4 : ℝ)))))) atTop (𝓝 0) := by
    simpa using hg.neg
  have hbound : ∀ᶠ β : ℝ in atTop, |A * Real.exp (-(a * β ^ (1 / 4 : ℝ))) / ZlowLoc d s β| ≤
      |A| * C * ((β ^ (1 / 4 : ℝ)) ^ m * Real.exp (-(a * β ^ (1 / 4 : ℝ)))) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
    have hZ := ZlowLoc_pos (d := d) (s := s) β
    rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hZ, div_eq_mul_one_div]
    have := inv_ZlowLoc_le (d := d) (s := s) hβ
    calc |A| * Real.exp (-(a * β ^ (1 / 4 : ℝ))) * (1 / ZlowLoc d s β)
        ≤ |A| * Real.exp (-(a * β ^ (1 / 4 : ℝ))) * (C * (β ^ (1 / 4 : ℝ)) ^ m) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg' hg ?_ ?_
  · filter_upwards [hbound] with β hβ; exact neg_le_of_abs_le hβ
  · filter_upwards [hbound] with β hβ; exact le_of_abs_le hβ

open Filter Topology in
omit [NeZero s] in
/-- **`ε_loc(β, β^{1/8}) → 0`**; the rate depends on `(d, s)` only. -/
theorem tendsto_epsLoc (hs : 2 ≤ s) (hd : 2 ≤ d) :
    Tendsto (fun β : ℝ => epsLoc d s β (β ^ (1 / 8 : ℝ))) atTop (𝓝 0) := by
  have hR := regConst_pos hs hd
  have hc := coercLoc_pos hs hd
  have hp2 : ∀ β : ℝ, 0 ≤ β → (β ^ (1 / 8 : ℝ)) ^ 2 = β ^ (1 / 4 : ℝ) := fun β hβ => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ]; norm_num
  have h1 : Tendsto (fun β : ℝ => Real.exp (-(β / (regConst d s : ℝ) ^ 2)) / ZlowLoc d s β)
      atTop (𝓝 0) := by
    have hT := tendsto_exp_div_ZlowLoc (d := d) (s := s) (A := 1)
      (show 0 < 1 / (regConst d s : ℝ) ^ 2 by positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT ?_ ?_
    · filter_upwards with β
      exact div_nonneg (Real.exp_pos _).le (ZlowLoc_pos β).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
      rw [one_mul]
      refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (ZlowLoc_pos β).le
      have : β ^ (1 / 4 : ℝ) ≤ β := Real.rpow_le_self_of_one_le hβ (by norm_num)
      rw [neg_le_neg_iff, div_eq_mul_one_div β, mul_comm β]
      exact mul_le_mul_of_nonneg_left this (by positivity)
  have h2 : Tendsto (fun β : ℝ => Real.exp (-((s : ℝ) ^ 2 * (β ^ (1 / 8 : ℝ)) ^ 2 /
      (4 * (regConst d s : ℝ) ^ 2))) / ZlowLoc d s β) atTop (𝓝 0) := by
    have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    have hT := tendsto_exp_div_ZlowLoc (d := d) (s := s) (A := 1)
      (show 0 < (s : ℝ) ^ 2 / (4 * (regConst d s : ℝ) ^ 2) by positivity)
    refine hT.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with β hβ
    rw [hp2 β hβ, one_mul]; congr 2; ring
  have h3 : Tendsto (fun β : ℝ => 2 * (3 * (d * (s : ℝ) ^ d)) *
      Real.exp (-((β ^ (1 / 8 : ℝ)) ^ 2 * coercLoc d s / 2))) atTop (𝓝 0) := by
    have hx : Tendsto (fun β : ℝ => β ^ (1 / 4 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    have := ((tendsto_pow_mul_exp_neg_mul 0 (show 0 < coercLoc d s / 2 by positivity)).comp
      hx).const_mul (2 * (3 * (d * (s : ℝ) ^ d)))
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with β hβ
    simp only [Function.comp, pow_zero, one_mul]
    rw [hp2 β hβ]; congr 2; ring
  have := h1.max (h2.max h3)
  rw [max_self, max_self] at this
  exact this

open Filter Topology in
omit [NeZero s] in
/-- **`δ_loc(β, β^{1/8}) → 0`**: cubic term `O(β^{−1/8})`, Haar term `O(β^{−3/4})`, fold term
`O(e^{−β/K_f})`; all constants depend on `(d, s)` only. -/
theorem tendsto_deltaLoc (hs : 2 ≤ s) (hd : 2 ≤ d) :
    Tendsto (fun β : ℝ => deltaLoc d s β (β ^ (1 / 8 : ℝ))) atTop (𝓝 0) := by
  have hK := foldConst_pos (s := s) hs hd
  have h1 : Tendsto (fun β : ℝ => β ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h2 : Tendsto (fun β : ℝ => β ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have he : Tendsto (fun β : ℝ => Real.exp (-(β / foldConst d s))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const hK)
  have hl : Tendsto (fun β : ℝ => Real.log (1 + Real.exp (-(β / foldConst d s)))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
    · filter_upwards with β
      exact Real.log_nonneg (by linarith [Real.exp_pos (-(β / foldConst d s))])
    · filter_upwards with β
      have := Real.log_le_sub_one_of_pos
        (show 0 < 1 + Real.exp (-(β / foldConst d s)) by positivity)
      linarith
  have h := ((h1.const_mul (42 * (s : ℝ) ^ 3 * (4 * d * (d * (s : ℝ) ^ d)))).add
    (h2.const_mul (6 * (d * (s : ℝ) ^ d) * (s : ℝ) ^ 2))).add (hl.const_mul (d * (s : ℝ) ^ d))
  rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  unfold deltaLoc
  have e1 : (β ^ (1 / 8 : ℝ)) ^ 3 / Real.sqrt β = β ^ (-(1 / 8 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hβ.le, ← Real.rpow_sub hβ]
    norm_num
  have e2 : (β ^ (1 / 8 : ℝ)) ^ 2 / β = β ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le]
    have : β ^ ((1 / 8 : ℝ) * ((2 : ℕ) : ℝ)) / β = β ^ ((1 / 8 : ℝ) * ((2 : ℕ) : ℝ)) / β ^ (1 : ℝ) := by
      rw [Real.rpow_one]
    rw [this, ← Real.rpow_sub hβ]
    norm_num
  rw [mul_div_assoc, e1, mul_div_assoc, e2]
  ring

open Filter Topology in
/-- **HEADLINE (Stage 8): the volume-uniform local bridge.**  For `s, d ≥ 2`: there is a single
threshold, independent of the volume, such that for all larger `β`, for EVERY torus size `M` and
EVERY block `q` of `(ℤ/sMℤ)^d`, the one-block specification at the trivial exterior satisfies a
`LocalBridge` with `p = β^{1/8}`, `δ = δ_loc(β, β^{1/8})` and `εL = ε_loc(β, β^{1/8})`; and both
`δ_loc` and `ε_loc` (functions of `(d, s, β)` only) tend to `0`. -/
theorem localBridge_eventually (hs : 2 ≤ s) (hd : 2 ≤ d) :
    (∀ᶠ β : ℝ in atTop, ∀ (M : ℕ) [NeZero M] (q : Block d M),
      LocalBridge d s M q β (β ^ (1 / 8 : ℝ)) (deltaLoc d s β (β ^ (1 / 8 : ℝ)))
        (epsLoc d s β (β ^ (1 / 8 : ℝ)))) ∧
    Tendsto (fun β : ℝ => deltaLoc d s β (β ^ (1 / 8 : ℝ))) atTop (𝓝 0) ∧
    Tendsto (fun β : ℝ => epsLoc d s β (β ^ (1 / 8 : ℝ))) atTop (𝓝 0) := by
  refine ⟨?_, tendsto_deltaLoc hs hd, tendsto_epsLoc hs hd⟩
  filter_upwards [eventually_spβ (s := s), eventually_gt_atTop (0 : ℝ)] with β hspβ hβ
  intro M _ q
  exact localBridgeAt hs hd hβ (Real.rpow_nonneg hβ.le _) hspβ q

/-! ### C10. The one-block kernel family is a version of the block's conditional law given its
exterior (DLR consistency at coarse field `1`).  DLR fixes `specK e` only for a.e. exterior `e`;
`e ≡ 1` is a null exterior, so `spec = specK 1` is the canonical explicit-formula Gibbs
specification, singled out by the formula (and by continuity in `e`, which is not proved). -/

/-- Free links outside block `q`. -/
abbrev EL (d s N : ℕ) [NeZero s] [NeZero N] (q : Block d N) := {c : FL d s N // ¬ blk c.1.1.1 = q}

/-- Split free-link variables into block and exterior. -/
noncomputable def eSplitB (q : Block d N) :
    (FL d s N → SU2) ≃ᵐ (BL d s N q → SU2) × (EL d s N q → SU2) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ => SU2) fun c : FL d s N => blk c.1.1.1 = q

/-- Block configuration `a` glued to the exterior configuration `e`. -/
noncomputable def merge (q : Block d N) (a : BL d s N q → SU2) (e : EL d s N q → SU2) :
    Link d s N → SU2 :=
  freeCfg ((eSplitB q).symm (a, e))

theorem measurable_merge (q : Block d N) :
    Measurable fun z : (BL d s N q → SU2) × (EL d s N q → SU2) => merge q z.1 z.2 :=
  measurable_freeCfg.comp (eSplitB q).symm.measurable

theorem measurable_merge_left (q : Block d N) (e : EL d s N q → SU2) :
    Measurable fun a : BL d s N q → SU2 => merge q a e :=
  (measurable_merge q).comp (measurable_id.prodMk measurable_const)

theorem measurable_boltz_merge (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) :
    Measurable fun a : BL d s N q → SU2 => boltz β (merge q a e) :=
  (measurable_boltz β).comp (measurable_merge_left q e)

/-- The exterior part of a configuration. -/
def extOf (q : Block d N) (W : Link d s N → SU2) : EL d s N q → SU2 := fun c => W c.1.1.1

theorem measurable_extOf (q : Block d N) : Measurable (extOf (d := d) (s := s) (N := N) q) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

/-- Block normaliser with exterior `e`. -/
noncomputable def specZE (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) : ℝ≥0∞ :=
  ∫⁻ a, boltz β (merge q a e) ∂prodHaar (BL d s N q)

theorem specZE_ne (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) :
    specZE β q e ≠ 0 ∧ specZE β q e ≠ ⊤ := by
  constructor
  · refine (lt_of_lt_of_le ?_ (lintegral_mono fun a => (boltz_bounds β (merge q a e)).1)).ne'
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  · refine (lt_of_le_of_lt (lintegral_mono fun a => (boltz_bounds β (merge q a e)).2) ?_).ne
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top

/-- **The one-block specification kernel** with exterior `e`:
`γ_q(e)(da) = Z_q(e)⁻¹ e^{−β S(a ∪ e)} ∏_{ℓ ∈ q} dHaar(a_ℓ)`. -/
noncomputable def specK (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) :
    Measure (BL d s N q → SU2) :=
  (specZE β q e)⁻¹ • (prodHaar (BL d s N q)).withDensity fun a => boltz β (merge q a e)

theorem lintegral_specK (β : ℝ) (q : Block d N) (e : EL d s N q → SU2)
    (F : (BL d s N q → SU2) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ a, F a ∂specK β q e = (specZE β q e)⁻¹ * ∫⁻ a, boltz β (merge q a e) * F a ∂prodHaar (BL d s N q) := by
  rw [specK, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_boltz_merge β q e) hF, smul_eq_mul]
  rfl

/-- At the trivial exterior the kernel is the Stage 8 specification (the explicit-formula value at a
null exterior; DLR alone does not single it out). -/
theorem spec_eq_specK (β : ℝ) (q : Block d N) : spec d s N β q = specK β q (fun _ => 1) := by
  have h : ∀ a : BL d s N q → SU2, locCfg q a = merge q a (fun _ => 1) := by
    intro a
    unfold locCfg merge
    congr 1
  unfold spec specK specZE specZ
  simp only [h]

/-- The conditional law at coarse field `1`, written over the free links. -/
theorem lintegral_condLaw5_FL (β : ℝ) (F : (Link d s N → SU2) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ W, F W ∂condLaw5 β (fun _ => 1) =
      (condZ (d := d) (s := s) (N := N) β (fun _ => 1))⁻¹ *
        ∫⁻ b, boltz β (freeCfg b) * F (freeCfg b) ∂Measure.pi (fun _ : FL d s N => su2Haar) := by
  rw [lintegral_condLaw5 β _ F hF]
  congr 1
  simp_rw [setAx_comb_eq_freeCfg]
  set G' : (FL d s N → SU2) → ℝ≥0∞ := fun a => boltz β (freeCfg a) * F (freeCfg a) with hG'def
  have hG' : Measurable G' := ((measurable_boltz β).comp measurable_freeCfg).mul (hF.comp measurable_freeCfg)
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : NT d s N => su2Haar)
    (fun c : NT d s N => ¬ IsAx c.1)
  have h1 := hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) (fun z => G' z.1)
  rw [lintegral_prod (fun z : (FL d s N → SU2) × ({c : NT d s N // ¬ ¬ IsAx c.1} → SU2) => G' z.1)
    (hG'.comp measurable_fst).aemeasurable] at h1
  simp only [lintegral_const, measure_univ, mul_one] at h1
  exact h1

/-- **DLR consistency (PRIORITY 2, kernel-checked):** the one-block kernel family `γ_q(e)` is a
version (determined for a.e. `e` only) of the conditional law of block `q`'s free links given the exterior, under the exact
coarse-conditioned Wilson law at coarse field `1`:
`E[F] = E[ ∫ F(a ∪ ext W) dγ_q(ext W)(a) ]`.  The global normaliser `Z(1)` appears identically on
both sides; the comparison only ever involves the block normaliser `Z_q(e)`. -/
theorem condLaw5_DLR (β : ℝ) (q : Block d N) (F : (Link d s N → SU2) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ W, F W ∂condLaw5 β (fun _ => 1) =
      ∫⁻ W, (∫⁻ a, F (merge q a (extOf q W)) ∂specK β q (extOf q W)) ∂condLaw5 β (fun _ => 1) := by
  obtain ⟨H, hHdef⟩ : ∃ H : (EL d s N q → SU2) → ℝ≥0∞,
      H = fun e => ∫⁻ a, F (merge q a e) ∂specK β q e := ⟨_, rfl⟩
  have hbF : Measurable fun z : (BL d s N q → SU2) × (EL d s N q → SU2) =>
      boltz β (merge q z.1 z.2) * F (merge q z.1 z.2) :=
    ((measurable_boltz β).comp (measurable_merge q)).mul (hF.comp (measurable_merge q))
  have hb : Measurable fun z : (BL d s N q → SU2) × (EL d s N q → SU2) => boltz β (merge q z.1 z.2) :=
    (measurable_boltz β).comp (measurable_merge q)
  have hHe : ∀ e, H e = (specZE β q e)⁻¹ *
      ∫⁻ a, boltz β (merge q a e) * F (merge q a e) ∂prodHaar (BL d s N q) := fun e => by
    rw [hHdef]
    exact lintegral_specK β q e _ (hF.comp (measurable_merge_left q e))
  have hZm : Measurable fun e => specZE β q e :=
    Measurable.lintegral_prod_left' (μ := prodHaar (BL d s N q)) hb
  have hH : Measurable H := by
    have : H = fun e => (specZE β q e)⁻¹ *
        ∫⁻ a, boltz β (merge q a e) * F (merge q a e) ∂prodHaar (BL d s N q) := funext hHe
    rw [this]
    exact hZm.inv.mul (Measurable.lintegral_prod_left' (μ := prodHaar (BL d s N q)) hbF)
  have hext : ∀ b : FL d s N → SU2, extOf q (freeCfg b) = ((eSplitB q) b).2 := by
    intro b; funext c
    simp only [extOf, eSplitB, MeasurableEquiv.piEquivPiSubtypeProd_apply]
    exact freeCfg_free b ⟨c.1.1.2, c.1.2⟩
  have hmerge : ∀ b : FL d s N → SU2, merge q ((eSplitB q) b).1 ((eSplitB q) b).2 = freeCfg b := by
    intro b
    simp only [merge, Prod.mk.eta, MeasurableEquiv.symm_apply_apply]
  have hmp : MeasurePreserving (eSplitB q) (Measure.pi fun _ : FL d s N => su2Haar)
      ((prodHaar (BL d s N q)).prod (prodHaar (EL d s N q))) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : FL d s N => su2Haar)
      (fun c : FL d s N => blk c.1.1.1 = q)
  -- both sides as integrals over `(block, exterior)`
  have hL : ∫⁻ b, boltz β (freeCfg b) * F (freeCfg b) ∂Measure.pi (fun _ : FL d s N => su2Haar) =
      ∫⁻ e, ∫⁻ a, boltz β (merge q a e) * F (merge q a e) ∂prodHaar (BL d s N q)
        ∂prodHaar (EL d s N q) := by
    have h1 := hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding (eSplitB q))
      (fun z => boltz β (merge q z.1 z.2) * F (merge q z.1 z.2))
    simp only [hmerge] at h1
    rw [h1, lintegral_prod_symm _ hbF.aemeasurable]
  have hR : ∫⁻ b, boltz β (freeCfg b) * H (extOf q (freeCfg b)) ∂Measure.pi (fun _ : FL d s N => su2Haar) =
      ∫⁻ e, ∫⁻ a, boltz β (merge q a e) * F (merge q a e) ∂prodHaar (BL d s N q)
        ∂prodHaar (EL d s N q) := by
    have hbH : Measurable fun z : (BL d s N q → SU2) × (EL d s N q → SU2) =>
        boltz β (merge q z.1 z.2) * H z.2 := hb.mul (hH.comp measurable_snd)
    have h1 := hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding (eSplitB q))
      (fun z => boltz β (merge q z.1 z.2) * H z.2)
    simp only [hmerge] at h1
    simp only [hext]
    rw [h1, lintegral_prod_symm _ hbH.aemeasurable]
    refine lintegral_congr fun e => ?_
    simp only []
    rw [lintegral_mul_const _ (measurable_boltz_merge β q e), hHe e]
    have hZ := specZE_ne β q e
    rw [show (∫⁻ a, boltz β (merge q a e) ∂prodHaar (BL d s N q)) = specZE β q e from rfl]
    have hc := ENNReal.mul_inv_cancel hZ.1 hZ.2
    calc _ = (specZE β q e * (specZE β q e)⁻¹) *
          ∫⁻ a, boltz β (merge q a e) * F (merge q a e) ∂prodHaar (BL d s N q) := by ring
      _ = _ := by rw [hc, one_mul]
  have hRHS : (fun W => ∫⁻ a, F (merge q a (extOf q W)) ∂specK β q (extOf q W)) =
      fun W => H (extOf q W) := by rw [hHdef]
  rw [hRHS, lintegral_condLaw5_FL β F hF,
    lintegral_condLaw5_FL β (fun W => H (extOf q W)) (hH.comp (measurable_extOf q)), hL]
  congr 1
  rw [← hR]

omit [NeZero s] [NeZero N] in
theorem plaqT_congr (W W' : Link d s N → SU2) (x : Site d s N) (μ ν : Fin d)
    (h : ∀ k, W (linkPos x μ ν k) = W' (linkPos x μ ν k)) : plaqT W x μ ν = plaqT W' x μ ν := by
  have e0 := h 0; have e1 := h 1; have e2 := h 2; have e3 := h 3
  simp only [linkPos, plaqPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at e0 e1 e2 e3
  simp only [plaqT, e0, e1, e2, e3]

theorem merge_block (q : Block d N) (a : BL d s N q → SU2) (e : EL d s N q → SU2) (c : BL d s N q) :
    merge q a e c.1.1.1 = a c := by
  rw [merge, freeCfg_free _ ⟨c.1.1.2, c.1.2⟩]
  simp [eSplitB, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, c.2]

theorem merge_off (q : Block d N) (a a' : BL d s N q → SU2) (e : EL d s N q → SU2)
    (ℓ : Link d s N) (h : ℓ ∉ Bset d s N q) : merge q a e ℓ = merge q a' e ℓ := by
  simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and] at h
  by_cases hf : IsFree ℓ
  · have hb : ¬ blk ℓ.1 = q := fun hb => h ⟨hf, hb⟩
    rw [merge, merge, freeCfg_free _ hf, freeCfg_free _ hf]
    simp [eSplitB, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hb]
  · rw [merge, merge, freeCfg_nonfree _ hf, freeCfg_nonfree _ hf]

/-- **Locality of the specification (the normaliser cancels).**  If two exteriors agree on every
link of every plaquette that touches block `q`, the two one-block kernels coincide: the kernel
depends on the exterior only through the block's boundary, and every factor coming from far
plaquettes cancels between the Boltzmann weight and its normaliser. -/
theorem specK_local (β : ℝ) (q : Block d N) (e e' : EL d s N q → SU2)
    (h : ∀ x μ ν, (∃ k, linkPos x μ ν k ∈ Bset d s N q) →
      ∀ k, ∀ c : EL d s N q, c.1.1.1 = linkPos x μ ν k → e c = e' c) :
    specK β q e = specK β q e' := by
  set a0 : BL d s N q → SU2 := fun _ => 1
  set g : (Link d s N → SU2) → Site d s N → Fin d → Fin d → ℝ := fun W x μ ν =>
    if μ < ν then 1 - SU2.halfTr (plaqT W x μ ν) else 0 with hg
  -- the action difference does not depend on the block variables
  have hlink : ∀ a, ∀ x μ ν, (∃ k, linkPos x μ ν k ∈ Bset d s N q) →
      ∀ k, merge q a e (linkPos x μ ν k) = merge q a e' (linkPos x μ ν k) := by
    intro a x μ ν hx k
    by_cases hk : linkPos x μ ν k ∈ Bset d s N q
    · simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have := merge_block q a e ⟨⟨⟨linkPos x μ ν k, hk.1.1⟩, hk.1.2⟩, hk.2⟩
      rw [this, merge_block q a e' ⟨⟨⟨linkPos x μ ν k, hk.1.1⟩, hk.1.2⟩, hk.2⟩]
    · simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      by_cases hf : IsFree (linkPos x μ ν k)
      · have hb : ¬ blk (linkPos x μ ν k).1 = q := fun hb => hk ⟨hf, hb⟩
        rw [merge, merge, freeCfg_free _ hf, freeCfg_free _ hf]
        simp only [eSplitB, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_neg hb]
        exact h x μ ν hx k ⟨⟨⟨linkPos x μ ν k, hf.1⟩, hf.2⟩, hb⟩ rfl
      · rw [merge, merge, freeCfg_nonfree _ hf, freeCfg_nonfree _ hf]
  have hterm : ∀ a, ∀ x μ ν, g (merge q a e) x μ ν - g (merge q a e') x μ ν =
      g (merge q a0 e) x μ ν - g (merge q a0 e') x μ ν := by
    intro a x μ ν
    by_cases hx : ∃ k, linkPos x μ ν k ∈ Bset d s N q
    · simp only [hg, plaqT_congr _ _ x μ ν (hlink a x μ ν hx),
        plaqT_congr _ _ x μ ν (hlink a0 x μ ν hx), sub_self]
    · push Not at hx
      simp only [hg, plaqT_congr (merge q a e) (merge q a0 e) x μ ν
        (fun k => merge_off q a a0 e _ (hx k)),
        plaqT_congr (merge q a e') (merge q a0 e') x μ ν (fun k => merge_off q a a0 e' _ (hx k))]
  set D := wilsonDev (merge q a0 e) - wilsonDev (merge q a0 e')
  have hD : ∀ a, wilsonDev (merge q a e) = wilsonDev (merge q a e') + D := by
    intro a
    have : wilsonDev (merge q a e) - wilsonDev (merge q a e') = D := by
      simp only [D, wilsonDev, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ =>
        Finset.sum_congr rfl fun ν _ => hterm a x μ ν
    linarith
  have hb : ∀ a, boltz β (merge q a e) = ENNReal.ofReal (Real.exp (-(β * D))) * boltz β (merge q a e') := by
    intro a
    rw [boltz, boltz, hD a, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  have hc : ENNReal.ofReal (Real.exp (-(β * D))) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hZ : specZE β q e = ENNReal.ofReal (Real.exp (-(β * D))) * specZE β q e' := by
    rw [specZE, specZE, ← lintegral_const_mul _ (measurable_boltz_merge β q e')]
    exact lintegral_congr hb
  unfold specK
  simp only [hb]
  rw [hZ, ENNReal.mul_inv (Or.inl hc) (Or.inl ENNReal.ofReal_ne_top)]
  ext T hT
  rw [Measure.smul_apply, Measure.smul_apply, withDensity_apply _ hT, withDensity_apply _ hT,
    lintegral_const_mul _ (measurable_boltz_merge β q e'), smul_eq_mul, smul_eq_mul]
  rw [mul_comm (ENNReal.ofReal (Real.exp (-(β * D))))⁻¹, mul_assoc, ← mul_assoc _ (ENNReal.ofReal _),
    ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top, one_mul]

end Block

end MathIR.YM.BalabanStage8

#print axioms MathIR.YM.BalabanStage8.greg_internal
#print axioms MathIR.YM.BalabanStage8.greg_cross
#print axioms MathIR.YM.BalabanStage8.greg_local
#print axioms MathIR.YM.BalabanStage8.greg_sq_le
#print axioms MathIR.YM.BalabanStage8.greg_sum_sq
#print axioms MathIR.YM.BalabanStage8.greg_block
#print axioms MathIR.YM.BalabanStage8.sum_sq_le_curlEnergy_loc
#print axioms MathIR.YM.BalabanStage8.axialK_coercive_loc
#print axioms MathIR.YM.BalabanStage8.coercLoc_pos
#print axioms MathIR.YM.BalabanStage8.axialK_inv_diag_le_loc
#print axioms MathIR.YM.BalabanStage8.card_plaqPos_le
#print axioms MathIR.YM.BalabanStage8.sum_abs_curlMat_col
#print axioms MathIR.YM.BalabanStage8.sum_abs_curlMat_row
#print axioms MathIR.YM.BalabanStage8.axialK_hop
#print axioms MathIR.YM.BalabanStage8.axialK_inv_decay
#print axioms MathIR.YM.BalabanStage8.plaq_sg
#print axioms MathIR.YM.BalabanStage8.wilsonDev_sg
#print axioms MathIR.YM.BalabanStage8.card_flip_le_odd
#print axioms MathIR.YM.BalabanStage8.halfTr_plaq_ge
#print axioms MathIR.YM.BalabanStage8.cfgσ_eq_sg
#print axioms MathIR.YM.BalabanStage8.foldGap
#print axioms MathIR.YM.BalabanStage8.sum_univ_prod_bool
#print axioms MathIR.YM.BalabanStage8.foldRel_le_prod
#print axioms MathIR.YM.BalabanStage8.deltaFold8_le
#print axioms MathIR.YM.BalabanStage8.log_foldRel_le
#print axioms MathIR.YM.BalabanStage8.VExact_bound8
#print axioms MathIR.YM.BalabanStage8.exactAxialDensity8
#print axioms MathIR.YM.BalabanStage8.bridgeAt8
#print axioms MathIR.YM.BalabanStage8.sum_touch_le
#print axioms MathIR.YM.BalabanStage8.plaq_term_le
#print axioms MathIR.YM.BalabanStage8.wilson_quad_approx_loc
#print axioms MathIR.YM.BalabanStage8.exists_block_nonempty
#print axioms MathIR.YM.BalabanStage8.lintegral_spec
#print axioms MathIR.YM.BalabanStage8.lintegral_locLaw
#print axioms MathIR.YM.BalabanStage8.locLaw_eq
#print axioms MathIR.YM.BalabanStage8.card_BL_le
#print axioms MathIR.YM.BalabanStage8.Kq_quad
#print axioms MathIR.YM.BalabanStage8.Kq_coercive
#print axioms MathIR.YM.BalabanStage8.Kq_inv_diag_le
#print axioms MathIR.YM.BalabanStage8.locLaw_density
#print axioms MathIR.YM.BalabanStage8.locCfg_lift_eq
#print axioms MathIR.YM.BalabanStage8.foldLoc_bounds
#print axioms MathIR.YM.BalabanStage8.haarLoc_bounds
#print axioms MathIR.YM.BalabanStage8.wilson_quad_block
#print axioms MathIR.YM.BalabanStage8.VLoc_bound
#print axioms MathIR.YM.BalabanStage8.wLoc_eq
#print axioms MathIR.YM.BalabanStage8.specZ_ge
#print axioms MathIR.YM.BalabanStage8.ZlowLoc_le_specZ
#print axioms MathIR.YM.BalabanStage8.spec_le_of_wilsonDev
#print axioms MathIR.YM.BalabanStage8.hemiB_le
#print axioms MathIR.YM.BalabanStage8.largeFieldB_le
#print axioms MathIR.YM.BalabanStage8.gaussB_tail_le
#print axioms MathIR.YM.BalabanStage8.localBridgeAt
#print axioms MathIR.YM.BalabanStage8.LocalBridge.expect_le
#print axioms MathIR.YM.BalabanStage8.tendsto_exp_div_ZlowLoc
#print axioms MathIR.YM.BalabanStage8.tendsto_epsLoc
#print axioms MathIR.YM.BalabanStage8.tendsto_deltaLoc
#print axioms MathIR.YM.BalabanStage8.localBridge_eventually
#print axioms MathIR.YM.BalabanStage8.spec_eq_specK
#print axioms MathIR.YM.BalabanStage8.lintegral_condLaw5_FL
#print axioms MathIR.YM.BalabanStage8.condLaw5_DLR
#print axioms MathIR.YM.BalabanStage8.specK_local
