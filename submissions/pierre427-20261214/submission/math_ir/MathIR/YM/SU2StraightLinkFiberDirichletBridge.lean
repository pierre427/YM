/-
  Straight-link vacuum fibre heat-bath form (CPG 3941).

  A free-coordinate change affects its fine link and at most one closing link.
  Changing a set B of free coordinates affects at most 2 * B.card fine links.
  For the stationary vacuum fibre law, the squared ground-state ratio has
  lower bounds exp(-24 |β|) and exp(-24 |β| * B.card), respectively.

  singleFreeCondLaw normalizes the single-coordinate density against Haar.
  singleFreeCondVar_haar_comparison bounds the local variance by the Haar
  variance with factors exp(±24 |β|), independently of volume at fixed β.
  fiberHeatBathDirichlet sums these variances integrated over the vacuum
  fibre, with no division by the number of free coordinates.

  firstScale_coercivity_of_fiber_heatBath_poincare takes integrability on
  G_c, a fibre Poincaré bound, and a fibre-to-Doob energy comparison as
  premises. The product of the last two constants must be bounded along
  the physical cutoff trajectory to give a uniform first-increment bound.
  The block update result is a support and density-ratio estimate. The
  eight-shift comparison for the two-neighbor pinned law is a separate
  problem.
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.CanonicalTransferOperatorVacuum
import MathIR.YM.SU2VolumeUniformLocalDoobEscapeBridge
import MathIR.YM.SU2MultiscaleSpectralAssemblyBridge
import MathIR.YM.SU2WilsonNestedBlockingInstantiationBridge
import MathIR.YM.SU2FirstScaleIncrementCoercivityBridge
import MathIR.YM.SU2StraightLinkFiberDisintegrationBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory Filter
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2VolumeUniformLocalDoobEscape
open MathIR.YM.SU2MultiscaleSpectralAssembly
open MathIR.YM.SU2WilsonNestedBlockingInstantiation
open MathIR.YM.SU2FirstScaleIncrementCoercivity
open MathIR.YM.SU2StraightLinkFiberDisintegration

namespace MathIR.YM.SU2StraightLinkFiberDirichlet

noncomputable section

-- ============================================================================
-- Section 1: Exact 2-Edge Fine Support Count in Straight-Link Fibre Coordinates
-- ============================================================================

section SupportCount

variable (b₁ L' : ℕ) [NeZero b₁] [NeZero L']

/-- **Prefix-Step Injectivity:**
If two coarse edges `e_c, e_c'` hit the same fine edge at prefix offsets `j, j' < b₁ - 1`,
then `e_c = e_c'` and `j = j'`. Hence every free edge lies in the skeleton prefix of at
most ONE coarse edge. -/
theorem prefixStep_injective {e_c e_c' : (spatialTorus3D L').Edge} {j j' : ℕ}
    (hj : j < b₁ - 1) (hj' : j' < b₁ - 1)
    (heq : (shiftSite (scaleSite b₁ L' e_c.1) e_c.2 j, e_c.2) =
      (shiftSite (scaleSite b₁ L' e_c'.1) e_c'.2 j', e_c'.2)) :
    e_c = e_c' ∧ j = j' := by
  have hb : 0 < b₁ := Nat.pos_of_ne_zero (NeZero.ne b₁)
  have hb1 : b₁ - 1 < b₁ := Nat.sub_lt hb one_pos
  have hj_lt : j < b₁ := lt_trans hj hb1
  have hj'_lt : j' < b₁ := lt_trans hj' hb1
  rcases e_c with ⟨⟨X, Y, Z⟩, d⟩
  rcases e_c' with ⟨⟨X', Y', Z'⟩, d'⟩
  have hd : d = d' := congrArg Prod.snd heq
  subst hd
  have hp := congrArg Prod.fst heq
  have hscale_inj : ∀ a c : Fin L', scaleCoord b₁ L' a = scaleCoord b₁ L' c → a = c := by
    intro a c hac
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left hb (congrArg Fin.val hac)
  have hshift_both : ∀ a c : Fin L',
      scaleCoord b₁ L' a + Fin.ofNat (b₁ * L') j =
        scaleCoord b₁ L' c + Fin.ofNat (b₁ * L') j' → a = c ∧ j = j' := by
    intro a c hac
    have hv := congrArg Fin.val hac
    rw [scaleCoord_val_add_lt b₁ L' a hj_lt, scaleCoord_val_add_lt b₁ L' c hj'_lt] at hv
    have hmod := congrArg (· % b₁) hv
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt, Nat.mod_eq_of_lt hj'_lt] at hmod
    have hmul : b₁ * a.val = b₁ * c.val := by omega
    exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_left hb hmul), hmod⟩
  fin_cases d
  · simp only [shiftSite, scaleSite, Prod.mk.injEq] at hp
    rcases hshift_both X X' hp.1 with ⟨rfl, rfl⟩
    rw [hscale_inj Y Y' hp.2.1, hscale_inj Z Z' hp.2.2]
    exact ⟨rfl, rfl⟩
  · simp only [shiftSite, scaleSite, Prod.mk.injEq] at hp
    rcases hshift_both Y Y' hp.2.1 with ⟨rfl, rfl⟩
    rw [hscale_inj X X' hp.1, hscale_inj Z Z' hp.2.2]
    exact ⟨rfl, rfl⟩
  · simp only [shiftSite, scaleSite, Prod.mk.injEq] at hp
    rcases hshift_both Z Z' hp.2.2 with ⟨rfl, rfl⟩
    rw [hscale_inj X X' hp.1, hscale_inj Y Y' hp.2.1]
    exact ⟨rfl, rfl⟩

/-- Coarse edges whose `(b₁ - 1)`-link skeleton prefix contains `e_f.val`. -/
def freeEdgeClosingOwner (e_f : FreeEdge b₁ L') : Finset (spatialTorus3D L').Edge :=
  Finset.univ.filter fun e_c =>
    ∃ j : Fin (b₁ - 1), (shiftSite (scaleSite b₁ L' e_c.1) e_c.2 j.val, e_c.2) = e_f.val

lemma freeEdgeClosingOwner_card_le_one (e_f : FreeEdge b₁ L') :
    (freeEdgeClosingOwner b₁ L' e_f).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_
  simp only [freeEdgeClosingOwner, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
  rcases he₁ with ⟨j₁, hj₁⟩
  rcases he₂ with ⟨j₂, hj₂⟩
  exact (prefixStep_injective b₁ L' j₁.isLt j₂.isLt (hj₁.trans hj₂.symm)).1

/-- Exact fine-edge support affected by changing a single free coordinate `e_f : FreeEdge b₁ L'`:
`{e_f.val} ∪ {closingEdge e_c | e_c ∈ freeEdgeClosingOwner e_f}`. -/
def freeEdgeAffectedFineEdges (e_f : FreeEdge b₁ L') :
    Finset (spatialTorus3D (b₁ * L')).Edge :=
  insert e_f.val ((freeEdgeClosingOwner b₁ L' e_f).image (closingEdge b₁ L'))

/-- **Exact 2-Edge Support Count:**
Changing a single free coordinate `e_f` affects `e_f.val` and at most one closing link
(`|freeEdgeAffectedFineEdges b₁ L' e_f| ≤ 2`). -/
theorem freeEdgeAffectedFineEdges_card_le_two (e_f : FreeEdge b₁ L') :
    (freeEdgeAffectedFineEdges b₁ L' e_f).card ≤ 2 := by
  unfold freeEdgeAffectedFineEdges
  calc (insert e_f.val ((freeEdgeClosingOwner b₁ L' e_f).image (closingEdge b₁ L'))).card
      ≤ ((freeEdgeClosingOwner b₁ L' e_f).image (closingEdge b₁ L')).card + 1 :=
          Finset.card_insert_le _ _
    _ ≤ (freeEdgeClosingOwner b₁ L' e_f).card + 1 :=
          Nat.add_le_add_right Finset.card_image_le 1
    _ ≤ 1 + 1 := Nat.add_le_add_right (freeEdgeClosingOwner_card_le_one b₁ L' e_f) 1
    _ = 2 := rfl

/-- Updating `u_free` at `e_f` leaves `prefixProd u_free e_c` unchanged for every coarse edge
`e_c ∉ freeEdgeClosingOwner b₁ L' e_f`. -/
lemma prefixProd_update_eq_of_not_owner (u_free : FreeConfig b₁ L')
    (e_f : FreeEdge b₁ L') (g : SU2Mat)
    {e_c : (spatialTorus3D L').Edge} (hnot : e_c ∉ freeEdgeClosingOwner b₁ L' e_f) :
    prefixProd b₁ L' (Function.update u_free e_f g) e_c = prefixProd b₁ L' u_free e_c := by
  unfold prefixProd
  suffices ∀ (n : ℕ) (hn : n ≤ b₁ - 1),
      freeSegProd b₁ L' (Function.update u_free e_f g) e_c n hn =
        freeSegProd b₁ L' u_free e_c n hn by
    exact this (b₁ - 1) le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [freeSegProd]
      rw [ih (Nat.le_of_succ_le hn)]
      congr 1
      apply Function.update_of_ne
      intro heq
      apply hnot
      simp only [freeEdgeClosingOwner, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨n, Nat.lt_of_succ_le hn⟩, congrArg Subtype.val heq⟩

/-- **Exact Single-Free-Coordinate Support Locality in `fiberCoordEquiv`:**
For EVERY `e ∉ freeEdgeAffectedFineEdges b₁ L' e_f`,
`fiberCoordEquiv (W, Function.update u_free e_f g) e = fiberCoordEquiv (W, u_free) e`. -/
theorem fiberCoordEquiv_update_agree_outside (W : SpatialConfig (spatialTorus3D L'))
    (u_free : FreeConfig b₁ L') (e_f : FreeEdge b₁ L') (g : SU2Mat)
    {e : (spatialTorus3D (b₁ * L')).Edge} (he : e ∉ freeEdgeAffectedFineEdges b₁ L' e_f) :
    fiberCoordEquiv b₁ L' (W, Function.update u_free e_f g) e =
      fiberCoordEquiv b₁ L' (W, u_free) e := by
  by_cases hcl : e ∈ closingEdges b₁ L'
  · rcases Finset.mem_image.mp hcl with ⟨e_c, _, rfl⟩
    rw [fiberCoordEquiv_apply_closing, fiberCoordEquiv_apply_closing]
    have hnot : e_c ∉ freeEdgeClosingOwner b₁ L' e_f := by
      intro hown
      apply he
      unfold freeEdgeAffectedFineEdges
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hown)
    rw [prefixProd_update_eq_of_not_owner b₁ L' u_free e_f g hnot]
  · rw [fiberCoordEquiv_apply_free b₁ L' W (Function.update u_free e_f g) e hcl,
      fiberCoordEquiv_apply_free b₁ L' W u_free e hcl]
    apply Function.update_of_ne
    intro heq
    apply he
    unfold freeEdgeAffectedFineEdges
    have hval : e = e_f.val := congrArg Subtype.val heq
    rw [hval]
    exact Finset.mem_insert_self _ _

/-- Fine-edge support affected by updating an arbitrary free block `B_free : Finset (FreeEdge b₁ L')`. -/
def freeBlockAffectedFineEdges (B_free : Finset (FreeEdge b₁ L')) :
    Finset (spatialTorus3D (b₁ * L')).Edge :=
  B_free.biUnion (freeEdgeAffectedFineEdges b₁ L')

/-- **Exact Block-Update Support Count (`≤ 2 * |B_free|`):** -/
theorem freeBlockAffectedFineEdges_card_le (B_free : Finset (FreeEdge b₁ L')) :
    (freeBlockAffectedFineEdges b₁ L' B_free).card ≤ 2 * B_free.card := by
  unfold freeBlockAffectedFineEdges
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ e_f ∈ B_free, (freeEdgeAffectedFineEdges b₁ L' e_f).card
      ≤ ∑ _e_f ∈ B_free, 2 := Finset.sum_le_sum fun e_f _ => freeEdgeAffectedFineEdges_card_le_two b₁ L' e_f
    _ = B_free.card * 2 := by simp
    _ = 2 * B_free.card := Nat.mul_comm _ _

/-- **Block-Update Locality in `fiberCoordEquiv`:**
If `u_free'` agrees with `u_free` outside `B_free`, then `fiberCoordEquiv (W, u_free')`
agrees with `fiberCoordEquiv (W, u_free)` outside `freeBlockAffectedFineEdges b₁ L' B_free`. -/
theorem fiberCoordEquiv_blockUpdate_agree_outside (W : SpatialConfig (spatialTorus3D L'))
    {B_free : Finset (FreeEdge b₁ L')} {u_free u_free' : FreeConfig b₁ L'}
    (hagree : ∀ e_f ∉ B_free, u_free' e_f = u_free e_f)
    {e : (spatialTorus3D (b₁ * L')).Edge} (he : e ∉ freeBlockAffectedFineEdges b₁ L' B_free) :
    fiberCoordEquiv b₁ L' (W, u_free') e = fiberCoordEquiv b₁ L' (W, u_free) e := by
  by_cases hcl : e ∈ closingEdges b₁ L'
  · rcases Finset.mem_image.mp hcl with ⟨e_c, _, rfl⟩
    rw [fiberCoordEquiv_apply_closing, fiberCoordEquiv_apply_closing]
    suffices prefixProd b₁ L' u_free' e_c = prefixProd b₁ L' u_free e_c by rw [this]
    unfold prefixProd
    suffices ∀ (n : ℕ) (hn : n ≤ b₁ - 1),
        freeSegProd b₁ L' u_free' e_c n hn = freeSegProd b₁ L' u_free e_c n hn by
      exact this (b₁ - 1) le_rfl
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
        simp only [freeSegProd]
        rw [ih (Nat.le_of_succ_le hn)]
        congr 1
        apply hagree
        intro hmem
        apply he
        unfold freeBlockAffectedFineEdges
        rw [Finset.mem_biUnion]
        refine ⟨⟨(shiftSite (scaleSite b₁ L' e_c.1) e_c.2 n, e_c.2),
            step_lt_not_mem_closingEdges b₁ L' e_c (Nat.lt_of_succ_le hn)⟩, hmem, ?_⟩
        unfold freeEdgeAffectedFineEdges
        apply Finset.mem_insert_of_mem
        apply Finset.mem_image_of_mem
        simp only [freeEdgeClosingOwner, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨n, Nat.lt_of_succ_le hn⟩, rfl⟩
  · rw [fiberCoordEquiv_apply_free b₁ L' W u_free' e hcl,
      fiberCoordEquiv_apply_free b₁ L' W u_free e hcl]
    apply hagree
    intro hmem
    apply he
    unfold freeBlockAffectedFineEdges
    rw [Finset.mem_biUnion]
    exact ⟨⟨e, hcl⟩, hmem, Finset.mem_insert_self _ _⟩

end SupportCount

-- ============================================================================
-- Section 2: Volume-Independent `ψ₀²` Oscillation & Conditional Heat-Bath Form
-- ============================================================================

section ConditionalHeatBath

variable {b₁ L' : ℕ} [NeZero b₁] [NeZero L'] {β : ℝ}

/-- **Volume-Independent Principal-Eigenfunction Ratio on Single-Free-Link Updates:**
`exp(-12 |β|) * E.ψ0 (fiberCoordEquiv (W, u_free)) ≤ E.ψ0 (fiberCoordEquiv (W, update u_free e_f g))`
(zero `L` or `b₁` dependence!). -/
theorem psi0_fiber_update_ratio_ge (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L')) (u_free : FreeConfig b₁ L')
    (e_f : FreeEdge b₁ L') (g : SU2Mat) :
    Real.exp (-(12 * |β|)) * E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free)) ≤
      E.ψ0 (fiberCoordEquiv b₁ L' (W, Function.update u_free e_f g)) := by
  have hraw := principalEigenpair_psi0_ratio_ge_of_agree_outside E
    (A := freeEdgeAffectedFineEdges b₁ L' e_f)
    (V := fiberCoordEquiv b₁ L' (W, u_free))
    (V' := fiberCoordEquiv b₁ L' (W, Function.update u_free e_f g))
    (fun _ he => fiberCoordEquiv_update_agree_outside b₁ L' W u_free e_f g he)
  have hcard : ((freeEdgeAffectedFineEdges b₁ L' e_f).card : ℝ) ≤ 2 := by
    exact_mod_cast freeEdgeAffectedFineEdges_card_le_two b₁ L' e_f
  have hexp_le : Real.exp (-(12 * |β|)) ≤
      Real.exp (-6 * |β| * ((freeEdgeAffectedFineEdges b₁ L' e_f).card : ℝ)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [abs_nonneg β]
  exact (mul_le_mul_of_nonneg_right hexp_le (E.ψ0_pos _).le).trans hraw

/-- **Volume-Independent `ψ₀²` Density Ratio on Single-Free-Link Updates (`exp(-24 |β|)`):** -/
theorem psi0_sq_fiber_update_ratio_ge (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L')) (u_free : FreeConfig b₁ L')
    (e_f : FreeEdge b₁ L') (g : SU2Mat) :
    Real.exp (-(24 * |β|)) * (E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))) ^ 2 ≤
      (E.ψ0 (fiberCoordEquiv b₁ L' (W, Function.update u_free e_f g))) ^ 2 := by
  have h1 := psi0_fiber_update_ratio_ge E W u_free e_f g
  have hnn : 0 ≤ Real.exp (-(12 * |β|)) * E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free)) :=
    mul_nonneg (Real.exp_pos _).le (E.ψ0_pos _).le
  have hsq : (Real.exp (-(12 * |β|)) * E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))) ^ 2 ≤
      (E.ψ0 (fiberCoordEquiv b₁ L' (W, Function.update u_free e_f g))) ^ 2 :=
    sq_le_sq' (by linarith [E.ψ0_pos (fiberCoordEquiv b₁ L' (W, Function.update u_free e_f g))]) h1
  have hexp : (Real.exp (-(12 * |β|))) ^ 2 = Real.exp (-(24 * |β|)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  calc Real.exp (-(24 * |β|)) * (E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))) ^ 2
      = (Real.exp (-(12 * |β|)) * E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))) ^ 2 := by
          rw [mul_pow, hexp]
    _ ≤ (E.ψ0 (fiberCoordEquiv b₁ L' (W, Function.update u_free e_f g))) ^ 2 := hsq

/-- **Volume-Independent `ψ₀²` Density Ratio on Free-Block Updates (`exp(-24 |β| |B_free|)`):** -/
theorem psi0_sq_fiber_blockUpdate_ratio_ge (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L')) {B_free : Finset (FreeEdge b₁ L')}
    {u_free u_free' : FreeConfig b₁ L'} (hagree : ∀ e_f ∉ B_free, u_free' e_f = u_free e_f) :
    Real.exp (-(24 * |β| * (B_free.card : ℝ))) * (E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))) ^ 2 ≤
      (E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free'))) ^ 2 := by
  have hraw := principalEigenpair_psi0_ratio_ge_of_agree_outside E
    (A := freeBlockAffectedFineEdges b₁ L' B_free)
    (V := fiberCoordEquiv b₁ L' (W, u_free))
    (V' := fiberCoordEquiv b₁ L' (W, u_free'))
    (fun _ he => fiberCoordEquiv_blockUpdate_agree_outside b₁ L' W hagree he)
  have hcard : ((freeBlockAffectedFineEdges b₁ L' B_free).card : ℝ) ≤ 2 * (B_free.card : ℝ) := by
    exact_mod_cast freeBlockAffectedFineEdges_card_le b₁ L' B_free
  have hexp_le : Real.exp (-(12 * |β| * (B_free.card : ℝ))) ≤
      Real.exp (-6 * |β| * ((freeBlockAffectedFineEdges b₁ L' B_free).card : ℝ)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [abs_nonneg β]
  have h1 : Real.exp (-(12 * |β| * (B_free.card : ℝ))) * E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free)) ≤
      E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free')) :=
    (mul_le_mul_of_nonneg_right hexp_le (E.ψ0_pos _).le).trans hraw
  have hnn : 0 ≤ Real.exp (-(12 * |β| * (B_free.card : ℝ))) * E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free)) :=
    mul_nonneg (Real.exp_pos _).le (E.ψ0_pos _).le
  have hsq : (Real.exp (-(12 * |β| * (B_free.card : ℝ))) * E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))) ^ 2 ≤
      (E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free'))) ^ 2 :=
    sq_le_sq' (by linarith [E.ψ0_pos (fiberCoordEquiv b₁ L' (W, u_free'))]) h1
  have hexp : (Real.exp (-(12 * |β| * (B_free.card : ℝ)))) ^ 2 =
      Real.exp (-(24 * |β| * (B_free.card : ℝ))) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  calc Real.exp (-(24 * |β| * (B_free.card : ℝ))) * (E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))) ^ 2
      = (Real.exp (-(12 * |β| * (B_free.card : ℝ))) * E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))) ^ 2 := by
          rw [mul_pow, hexp]
    _ ≤ (E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free'))) ^ 2 := hsq

/-- Single-free-coordinate weight `g ↦ (E.ψ0 (fiberCoordEquiv (W, update u_free e_f g)))²`. -/
def singleFreeWeight (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L')) (e_f : FreeEdge b₁ L')
    (u_free : FreeConfig b₁ L') (g : SU2Mat) : ℝ :=
  (E.ψ0 (fiberCoordEquiv b₁ L' (W, Function.update u_free e_f g))) ^ 2

/-- Single-free-coordinate conditional partition function `Z_{e_f}(u_free) = ∫ w(g) d(su2Haar)`. -/
def singleFreeZ (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L')) (e_f : FreeEdge b₁ L')
    (u_free : FreeConfig b₁ L') : ℝ :=
  ∫ g, singleFreeWeight E W e_f u_free g ∂su2Haar

lemma singleFreeWeight_nonneg (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L')) (e_f : FreeEdge b₁ L')
    (u_free : FreeConfig b₁ L') (g : SU2Mat) :
    0 ≤ singleFreeWeight E W e_f u_free g :=
  sq_nonneg _

lemma measurable_update_free (u_free : FreeConfig b₁ L') (e_f : FreeEdge b₁ L') :
    Measurable (fun g : SU2Mat => Function.update u_free e_f g) := by
  refine measurable_pi_lambda _ fun e => ?_
  by_cases h : e = e_f
  · subst h; simp only [Function.update_self]; exact measurable_id
  · simp [Function.update_of_ne h]

lemma measurable_singleFreeWeight (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L')) (e_f : FreeEdge b₁ L')
    (u_free : FreeConfig b₁ L') :
    Measurable (singleFreeWeight E W e_f u_free) :=
  (E.ψ0.measurable'.comp ((fiberCoordEquiv b₁ L').measurable.comp
    (measurable_const.prodMk (measurable_update_free u_free e_f)))).pow_const 2

lemma integrable_singleFreeWeight (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L')) (e_f : FreeEdge b₁ L')
    (u_free : FreeConfig b₁ L') :
    Integrable (singleFreeWeight E W e_f u_free) su2Haar := by
  obtain ⟨M, hM⟩ := E.ψ0.bounded'
  refine Integrable.of_bound (measurable_singleFreeWeight E W e_f u_free).aestronglyMeasurable
    (M ^ 2) (Eventually.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (singleFreeWeight_nonneg E W e_f u_free g)]
  unfold singleFreeWeight
  have h1 : |E.ψ0 (fiberCoordEquiv b₁ L' (W, Function.update u_free e_f g))| ≤ M :=
    hM (fiberCoordEquiv b₁ L' (W, Function.update u_free e_f g))
  nlinarith [sq_abs (E.ψ0 (fiberCoordEquiv b₁ L' (W, Function.update u_free e_f g))),
    abs_nonneg (E.ψ0 (fiberCoordEquiv b₁ L' (W, Function.update u_free e_f g)))]

/-- Exact density ratio between any two values `g, g' : SU2Mat` at coordinate `e_f`:
`exp(-24 |β|) * w(g') ≤ w(g)`. -/
lemma singleFreeWeight_ratio_ge (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L')) (e_f : FreeEdge b₁ L')
    (u_free : FreeConfig b₁ L') (g g' : SU2Mat) :
    Real.exp (-(24 * |β|)) * singleFreeWeight E W e_f u_free g' ≤
      singleFreeWeight E W e_f u_free g := by
  unfold singleFreeWeight
  have hupd : Function.update (Function.update u_free e_f g') e_f g =
      Function.update u_free e_f g := Function.update_idem g' g u_free
  rw [← hupd]
  exact psi0_sq_fiber_update_ratio_ge E W (Function.update u_free e_f g') e_f g

lemma singleFreeZ_pos (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L')) (e_f : FreeEdge b₁ L')
    (u_free : FreeConfig b₁ L') :
    0 < singleFreeZ E W e_f u_free := by
  unfold singleFreeZ
  have hlo : E.m_ψ ^ 2 ≤ ∫ g, singleFreeWeight E W e_f u_free g ∂su2Haar := by
    calc E.m_ψ ^ 2 = ∫ _g, E.m_ψ ^ 2 ∂su2Haar := by simp [probReal_univ]
      _ ≤ ∫ g, singleFreeWeight E W e_f u_free g ∂su2Haar := by
            refine integral_mono (integrable_const _) (integrable_singleFreeWeight E W e_f u_free) fun g => ?_
            unfold singleFreeWeight
            have h := E.ψ0_lower (fiberCoordEquiv b₁ L' (W, Function.update u_free e_f g))
            nlinarith [E.m_ψ_pos]
  exact lt_of_lt_of_le (sq_pos_of_pos E.m_ψ_pos) hlo

/-- Exact bounds on the normalized single-coordinate conditional density `w(g) / Z_{e_f}`:
`exp(-24 |β|) ≤ singleFreeWeight E W e_f u_free g / singleFreeZ E W e_f u_free ≤ exp(24 |β|)`. -/
theorem singleFreeDensity_bounds (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L')) (e_f : FreeEdge b₁ L')
    (u_free : FreeConfig b₁ L') (g : SU2Mat) :
    Real.exp (-(24 * |β|)) ≤ singleFreeWeight E W e_f u_free g / singleFreeZ E W e_f u_free ∧
      singleFreeWeight E W e_f u_free g / singleFreeZ E W e_f u_free ≤ Real.exp (24 * |β|) := by
  have hZ_pos : 0 < singleFreeZ E W e_f u_free := singleFreeZ_pos E W e_f u_free
  have hlo : Real.exp (-(24 * |β|)) * singleFreeZ E W e_f u_free ≤
      singleFreeWeight E W e_f u_free g := by
    unfold singleFreeZ
    rw [← integral_const_mul]
    calc ∫ g', Real.exp (-(24 * |β|)) * singleFreeWeight E W e_f u_free g' ∂su2Haar
        ≤ ∫ _g', singleFreeWeight E W e_f u_free g ∂su2Haar :=
            integral_mono ((integrable_singleFreeWeight E W e_f u_free).const_mul _)
              (integrable_const _) (fun g' => singleFreeWeight_ratio_ge E W e_f u_free g g')
      _ = singleFreeWeight E W e_f u_free g := by simp [probReal_univ]
  have hhi : singleFreeWeight E W e_f u_free g ≤
      Real.exp (24 * |β|) * singleFreeZ E W e_f u_free := by
    have hstep : Real.exp (-(24 * |β|)) * singleFreeWeight E W e_f u_free g ≤
        singleFreeZ E W e_f u_free := by
      unfold singleFreeZ
      calc Real.exp (-(24 * |β|)) * singleFreeWeight E W e_f u_free g
          = ∫ _g', Real.exp (-(24 * |β|)) * singleFreeWeight E W e_f u_free g ∂su2Haar := by
              simp [probReal_univ]
        _ ≤ ∫ g', singleFreeWeight E W e_f u_free g' ∂su2Haar :=
              integral_mono (integrable_const _) (integrable_singleFreeWeight E W e_f u_free)
                (fun g' => singleFreeWeight_ratio_ge E W e_f u_free g' g)
    have hmul := mul_le_mul_of_nonneg_left hstep (Real.exp_pos (24 * |β|)).le
    have hcancel : Real.exp (24 * |β|) * (Real.exp (-(24 * |β|)) * singleFreeWeight E W e_f u_free g) =
        singleFreeWeight E W e_f u_free g := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linarith
  exact ⟨(le_div_iff₀ hZ_pos).mpr hlo, (div_le_iff₀ hZ_pos).mpr hhi⟩

/-- Single-free-coordinate conditional heat-bath probability measure on `SU2Mat`. -/
def singleFreeCondLaw (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L')) (e_f : FreeEdge b₁ L')
    (u_free : FreeConfig b₁ L') : Measure SU2Mat :=
  su2Haar.withDensity (fun g => ENNReal.ofReal (singleFreeWeight E W e_f u_free g / singleFreeZ E W e_f u_free))

instance isProbabilityMeasure_singleFreeCondLaw
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L')) (e_f : FreeEdge b₁ L')
    (u_free : FreeConfig b₁ L') :
    IsProbabilityMeasure (singleFreeCondLaw E W e_f u_free) := by
  constructor
  unfold singleFreeCondLaw
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint := (integrable_singleFreeWeight E W e_f u_free).div_const (singleFreeZ E W e_f u_free)
  have hnn : ∀ g, 0 ≤ singleFreeWeight E W e_f u_free g / singleFreeZ E W e_f u_free :=
    fun _ => div_nonneg (sq_nonneg _) (singleFreeZ_pos E W e_f u_free).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn), integral_div]
  change ENNReal.ofReal (singleFreeZ E W e_f u_free / singleFreeZ E W e_f u_free) = 1
  rw [div_self (singleFreeZ_pos E W e_f u_free).ne', ENNReal.ofReal_one]

/-- Single-free-coordinate Haar variance of `h` at `(e_f, u_free)`:
`centeredVar su2Haar (fun g => h (Function.update u_free e_f g))`. -/
def singleFreeHaarVar (e_f : FreeEdge b₁ L') (h : FreeConfig b₁ L' → ℝ)
    (u_free : FreeConfig b₁ L') : ℝ :=
  centeredVar su2Haar (fun g => h (Function.update u_free e_f g))

/-- Single-free-coordinate conditional heat-bath variance of `h` at `(e_f, u_free)`:
`centeredVar (singleFreeCondLaw E W e_f u_free) (fun g => h (Function.update u_free e_f g))`. -/
def singleFreeCondVar (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L')) (e_f : FreeEdge b₁ L')
    (h : FreeConfig b₁ L' → ℝ) (u_free : FreeConfig b₁ L') : ℝ :=
  centeredVar (singleFreeCondLaw E W e_f u_free) (fun g => h (Function.update u_free e_f g))

/-- Elementary variance-minimization identity for any probability measure `μ`:
for any constant `c : ℝ` and bounded measurable `φ : α → ℝ`,
`centeredVar μ φ ≤ ∫ x, (φ x - c)² ∂μ`. -/
lemma centeredVar_le_integral_sq_sub {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {φ : α → ℝ}
    (hφ_m : Measurable φ) (hφ_bd : ∃ M, ∀ x, |φ x| ≤ M) (c : ℝ) :
    centeredVar μ φ ≤ ∫ x, (φ x - c) ^ 2 ∂μ := by
  obtain ⟨M, hM⟩ := hφ_bd
  have hφ_int : Integrable φ μ :=
    Integrable.of_bound hφ_m.aestronglyMeasurable M (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hM x)
  have hφ2_int : Integrable (fun x => (φ x - ∫ y, φ y ∂μ) ^ 2) μ := by
    have hmean : |∫ y, φ y ∂μ| ≤ M := by
      calc |∫ y, φ y ∂μ| ≤ ∫ y, |φ y| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _y, M ∂μ := integral_mono hφ_int.abs (integrable_const M) hM
        _ = M := by simp [probReal_univ]
    refine Integrable.of_bound ((hφ_m.sub measurable_const).pow_const 2).aestronglyMeasurable
      ((2 * M) ^ 2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : |φ x - ∫ y, φ y ∂μ| ≤ 2 * M := by
      calc _ ≤ |φ x| + |∫ y, φ y ∂μ| := abs_sub _ _
        _ ≤ M + M := add_le_add (hM x) hmean
        _ = 2 * M := by ring
    nlinarith [sq_abs (φ x - ∫ y, φ y ∂μ), abs_nonneg (φ x - ∫ y, φ y ∂μ)]
  let d : ℝ := (∫ y, φ y ∂μ) - c
  have hcross : Integrable (fun x => 2 * d * (φ x - ∫ y, φ y ∂μ)) μ :=
    (hφ_int.sub (integrable_const _)).const_mul (2 * d)
  have hcross_zero : ∫ x, 2 * d * (φ x - ∫ y, φ y ∂μ) ∂μ = 0 := by
    rw [integral_const_mul, integral_sub hφ_int (integrable_const _)]
    simp [probReal_univ]
  have hsum_int : Integrable (fun x => (φ x - ∫ y, φ y ∂μ) ^ 2 + 2 * d * (φ x - ∫ y, φ y ∂μ)) μ :=
    hφ2_int.add hcross
  have hexp : (fun x => (φ x - c) ^ 2) =
      fun x => ((φ x - ∫ y, φ y ∂μ) ^ 2 + 2 * d * (φ x - ∫ y, φ y ∂μ)) + d ^ 2 := by
    ext x; dsimp [d]; ring
  rw [hexp, integral_add hsum_int (integrable_const (d ^ 2)), integral_add hφ2_int hcross,
    hcross_zero, add_zero, integral_const, probReal_univ, one_smul]
  unfold centeredVar
  nlinarith [sq_nonneg d]

/-- **Volume-Independent Single-Coordinate Conditional Heat-Bath Comparison (`exp(±24 |β|)`!):**
Because `centeredVar` minimizes `∫ (φ - c)²`, the density bounds `exp(±24 |β|)` of
`singleFreeDensity_bounds` give the two-sided comparison
`exp(-24 |β|) * singleFreeHaarVar ≤ singleFreeCondVar ≤ exp(24 |β|) * singleFreeHaarVar`
(no extra factor of 2; the constants are not claimed to be sharp). -/
theorem singleFreeCondVar_haar_comparison
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L')) (e_f : FreeEdge b₁ L')
    {h : FreeConfig b₁ L' → ℝ} (hh_m : Measurable h) (hh_bd : ∃ M, ∀ u, |h u| ≤ M)
    (u_free : FreeConfig b₁ L') :
    Real.exp (-(24 * |β|)) * singleFreeHaarVar e_f h u_free ≤
        singleFreeCondVar E W e_f h u_free ∧
      singleFreeCondVar E W e_f h u_free ≤
        Real.exp (24 * |β|) * singleFreeHaarVar e_f h u_free := by
  let φ : SU2Mat → ℝ := fun g => h (Function.update u_free e_f g)
  have hφ_m : Measurable φ := hh_m.comp (measurable_update_free u_free e_f)
  obtain ⟨M, hM⟩ := hh_bd
  have hφ_bd : ∃ M, ∀ g, |φ g| ≤ M := ⟨M, fun g => hM _⟩
  have hm_dens : Measurable (fun g =>
      ENNReal.ofReal (singleFreeWeight E W e_f u_free g / singleFreeZ E W e_f u_free)) :=
    ((measurable_singleFreeWeight E W e_f u_free).div_const _).ennreal_ofReal
  have hlt : ∀ᵐ g ∂su2Haar,
      ENNReal.ofReal (singleFreeWeight E W e_f u_free g / singleFreeZ E W e_f u_free) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hint_sq : ∀ c : ℝ, Integrable (fun g => (φ g - c) ^ 2) su2Haar := by
    intro c
    refine Integrable.of_bound ((hφ_m.sub measurable_const).pow_const 2).aestronglyMeasurable
      ((M + |c|) ^ 2) (Eventually.of_forall fun g => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : |φ g - c| ≤ M + |c| := (abs_sub _ _).trans (add_le_add (hM _) le_rfl)
    nlinarith [sq_abs (φ g - c), abs_nonneg (φ g - c)]
  have hint_wsq : ∀ c : ℝ, Integrable (fun g =>
      (singleFreeWeight E W e_f u_free g / singleFreeZ E W e_f u_free) * (φ g - c) ^ 2) su2Haar := by
    intro c
    refine Integrable.mono' ((hint_sq c).const_mul (Real.exp (24 * |β|)))
      (((measurable_singleFreeWeight E W e_f u_free).div_const _).mul
        ((hφ_m.sub measurable_const).pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun g => ?_)
    have hbd := singleFreeDensity_bounds E W e_f u_free g
    have hnn : 0 ≤ singleFreeWeight E W e_f u_free g / singleFreeZ E W e_f u_free :=
      div_nonneg (sq_nonneg _) (singleFreeZ_pos E W e_f u_free).le
    rw [Real.norm_of_nonneg (mul_nonneg hnn (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right hbd.2 (sq_nonneg _)
  constructor
  · -- Lower bound: `exp(-24 |β|) * Var_Haar(φ) ≤ Var_cond(φ)`
    let c_cond := ∫ y, φ y ∂(singleFreeCondLaw E W e_f u_free)
    have h1 : singleFreeHaarVar e_f h u_free ≤ ∫ g, (φ g - c_cond) ^ 2 ∂su2Haar :=
      centeredVar_le_integral_sq_sub hφ_m hφ_bd c_cond
    have h2 : Real.exp (-(24 * |β|)) * ∫ g, (φ g - c_cond) ^ 2 ∂su2Haar ≤
        singleFreeCondVar E W e_f h u_free := by
      unfold singleFreeCondVar centeredVar singleFreeCondLaw
      rw [integral_withDensity_eq_integral_toReal_smul hm_dens hlt, ← integral_const_mul]
      have hpt : (fun g =>
          (ENNReal.ofReal (singleFreeWeight E W e_f u_free g / singleFreeZ E W e_f u_free)).toReal •
            (φ g - c_cond) ^ 2) =
          fun g => (singleFreeWeight E W e_f u_free g / singleFreeZ E W e_f u_free) *
            (φ g - c_cond) ^ 2 := by
        ext g
        rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (singleFreeWeight_nonneg E W e_f u_free g)
          (singleFreeZ_pos E W e_f u_free).le)]
      change ∫ g, Real.exp (-(24 * |β|)) * (φ g - c_cond) ^ 2 ∂su2Haar ≤
        ∫ g, (ENNReal.ofReal (singleFreeWeight E W e_f u_free g / singleFreeZ E W e_f u_free)).toReal •
          (φ g - c_cond) ^ 2 ∂su2Haar
      rw [hpt]
      exact integral_mono ((hint_sq c_cond).const_mul _) (hint_wsq c_cond) fun g =>
        mul_le_mul_of_nonneg_right (singleFreeDensity_bounds E W e_f u_free g).1 (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans h2
  · -- Upper bound: `Var_cond(φ) ≤ exp(24 |β|) * Var_Haar(φ)`
    let c_haar := ∫ y, φ y ∂su2Haar
    have h1 : singleFreeCondVar E W e_f h u_free ≤
        ∫ g, (φ g - c_haar) ^ 2 ∂(singleFreeCondLaw E W e_f u_free) :=
      centeredVar_le_integral_sq_sub hφ_m hφ_bd c_haar
    have h2 : ∫ g, (φ g - c_haar) ^ 2 ∂(singleFreeCondLaw E W e_f u_free) ≤
        Real.exp (24 * |β|) * singleFreeHaarVar e_f h u_free := by
      unfold singleFreeHaarVar centeredVar singleFreeCondLaw
      rw [integral_withDensity_eq_integral_toReal_smul hm_dens hlt, ← integral_const_mul]
      have hpt : (fun g =>
          (ENNReal.ofReal (singleFreeWeight E W e_f u_free g / singleFreeZ E W e_f u_free)).toReal •
            (φ g - c_haar) ^ 2) =
          fun g => (singleFreeWeight E W e_f u_free g / singleFreeZ E W e_f u_free) *
            (φ g - c_haar) ^ 2 := by
        ext g
        rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (singleFreeWeight_nonneg E W e_f u_free g)
          (singleFreeZ_pos E W e_f u_free).le)]
      rw [hpt]
      exact integral_mono (hint_wsq c_haar) ((hint_sq c_haar).const_mul _) fun g =>
        mul_le_mul_of_nonneg_right (singleFreeDensity_bounds E W e_f u_free g).2 (sq_nonneg _)
    exact h1.trans h2

/-- **Local Single-Free-Coordinate Heat-Bath Dirichlet Form on `fiberCondLaw E W`:**
`fiberHeatBathDirichlet E W h := ∑ e_f : FreeEdge b₁ L', ∫ u_free, singleFreeCondVar E W e_f h u_free ∂(fiberCondLaw E W)`. -/
def fiberHeatBathDirichlet (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L')) (h : FreeConfig b₁ L' → ℝ) : ℝ :=
  ∑ e_f : FreeEdge b₁ L', ∫ u_free, singleFreeCondVar E W e_f h u_free ∂(fiberCondLaw E W)

/-- Matching Haar-variance Dirichlet form integrated against `fiberCondLaw E W`. -/
def fiberHaarDirichlet (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L')) (h : FreeConfig b₁ L' → ℝ) : ℝ :=
  ∑ e_f : FreeEdge b₁ L', ∫ u_free, singleFreeHaarVar e_f h u_free ∂(fiberCondLaw E W)

lemma fiberHeatBathDirichlet_nonneg (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L')) (h : FreeConfig b₁ L' → ℝ) :
    0 ≤ fiberHeatBathDirichlet E W h :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => centeredVar_nonneg _ _

end ConditionalHeatBath

-- ============================================================================
-- Section 3: Fibre Poincaré Comparison on Coarse-Measurable Good Fibres `G_c`
-- ============================================================================

section GoodFibrePoincare

variable {b₁ b₂ L₂ : ℕ} [NeZero b₁] [NeZero b₂] [NeZero L₂] {β : ℝ}

/-- **Good-Fibre Heat-Bath Poincaré Plug-In:**
Instantiates `firstScale_coercivity_of_normalized_fiber_poincare` with the explicit local
heat-bath Dirichlet form `E_fib W := fiberHeatBathDirichlet E W (fun u_free => f (fiberCoordEquiv (W, u_free)))`.
Isolates the exact two remaining inputs for cutoff-uniform `C_hard₀ = C_fib * C_loc_to_doob`:
1. `hFiberPoincare`: fibre heat-bath Poincaré on `fiberCondLaw E W` for every coarse-measurable
   good fibre `W ∈ G_c` (requiring localized small-field convexity / Dobrushin–Shlosman
   conditional contraction to avoid the `exp(24 |β|)` single-coordinate oscillation loss),
2. `hDissipCmp`: fibre-to-physical-Doob energy comparison (kept explicitly separate, along
   with the global eight-shift two-neighbor comparator). -/
theorem firstScale_coercivity_of_fiber_heatBath_poincare
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * (b₂ * L₂))) β)
    (k : ℕ)
    {G_c : Set (SpatialConfig (spatialTorus3D (b₂ * L₂)))} (hG_c : MeasurableSet G_c)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * (b₂ * L₂)))))
    (hE_fib_int : IntegrableOn
      (fun W => fiberHeatBathDirichlet E W (fun u_free => f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free))))
      G_c (coarseMarginalLaw E))
    {C_fib C_loc_to_doob : ℝ} (hC_fib : 0 ≤ C_fib)
    (hFiberPoincare : ∀ W ∈ G_c,
      centeredVar (fiberCondLaw E W) (fun u_free => f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free))) ≤
        C_fib * fiberHeatBathDirichlet E W (fun u_free => f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free))))
    (hDissipCmp :
      ∫ W in G_c, fiberHeatBathDirichlet E W (fun u_free => f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)))
          ∂(coarseMarginalLaw E) ≤
        C_loc_to_doob * doobDissip E k f) :
    ∫ U in (phi1 b₁ b₂ L₂) ⁻¹' G_c,
        (f U - (groundStateMeasure E)[fun V => f V | twoScaleFiltration b₁ b₂ L₂ 1] U) ^ 2
        ∂(groundStateMeasure E) ≤
      (C_fib * C_loc_to_doob) * doobDissip E k f :=
  firstScale_coercivity_of_normalized_fiber_poincare E k hG_c f
    (fun W => fiberHeatBathDirichlet E W (fun u_free => f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free))))
    hE_fib_int hC_fib hFiberPoincare hDissipCmp

end GoodFibrePoincare

#print axioms prefixStep_injective
#print axioms freeEdgeClosingOwner_card_le_one
#print axioms freeEdgeAffectedFineEdges_card_le_two
#print axioms fiberCoordEquiv_update_agree_outside
#print axioms freeBlockAffectedFineEdges_card_le
#print axioms fiberCoordEquiv_blockUpdate_agree_outside
#print axioms psi0_fiber_update_ratio_ge
#print axioms psi0_sq_fiber_update_ratio_ge
#print axioms psi0_sq_fiber_blockUpdate_ratio_ge
#print axioms singleFreeDensity_bounds
#print axioms singleFreeCondVar_haar_comparison
#print axioms firstScale_coercivity_of_fiber_heatBath_poincare

end

end MathIR.YM.SU2StraightLinkFiberDirichlet
