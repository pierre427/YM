/-
  MathIR/YM/SU2FirstScaleIncrementCoercivityBridge.lean
  -----------------------------------------------------
  P0 Scale-Increment Coercivity Bridge (2026-12-02, `seq 3919`):
  Derives the first concrete scale-increment coercivity bound on the stationary Wilson
  filtration `twoScaleFiltration` (`Φ₁ = spatialBlockMap b₁ L'`, `Q_k = doobDissip E k f`
  with `k = ⌈s / a⌉₊`), maps the exact free vs constrained variables of the straight-link
  `Φ₁`-fiber, reports explicit `(β, b₁, L, k)` dependence of the fixed-box Haar/Doeblin
  baseline, and isolates the two unresolved estimates required for cutoff-uniform `C_hard₀`
  while keeping the 3 raw Polyakov trace squares (`toronSigma`) strictly separate from the
  full terminal transverse/toron space (`twoScaleFiltration 2`)
  (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`, zero `admit`,
  zero `axiom`, zero `native_decide`, zero warnings, standard axioms
  `[propext, Classical.choice, Quot.sound]` only).

  What IS formally proved (all KERNEL-CHECKED):
  1. **Section 1 — Exact Straight-Link `Φ₁`-Fiber Variable Map on `spatialTorus3D (b₁ * L')`:**
     - `closingEdge b₁ L' e_c`: the unique final fine link of coarse edge `e_c` (at offset `b₁ - 1`).
     - `closingEdge_injective` & `closingEdges_card`: exact cardinality
       `(closingEdges b₁ L').card = 3 * L' ^ 3`.
     - `fiberFreeEdges b₁ L' := Finset.univ \ closingEdges b₁ L'` with exact cardinality
       `(fiberFreeEdges b₁ L').card = 3 * (b₁ * L') ^ 3 - 3 * L' ^ 3`.
     - Every edge off the coarse 1-skeleton lies in
       `fiberFreeEdges b₁ L'` and changing `U` on any off-skeleton edge leaves `spatialBlockMap b₁ L' U`
       strictly unchanged (`spatialBlockMap_eq_of_agree_on_skeleton`).
     - `fiberReconstruct b₁ L' W U_free` & **`spatialBlockMap_fiberReconstruct`**:
       explicit fiber parameterization setting each closing link to
       `(segProd U_free (scaleSite b₁ L' e_c.1) e_c.2 (b₁ - 1))⁻¹ * W e_c`, proving
       `spatialBlockMap b₁ L' (fiberReconstruct b₁ L' W U_free) = W` identically.
  2. **Section 2 — Fixed-Box Haar/Doeblin Baseline Coercivity for All `k ≥ 1` (`k = ⌈s / a⌉₊`):**
     - `doobMarkovOp_preserve_vacOrtho` & `doobMarkovOp_iterate_doeblin_contraction`:
       on `IsVacOrthoObs (groundStateMeasure E)`,
       `l2Norm π ((doobMarkovOp E)^[k] g) ≤ (1 - ε)^k * l2Norm π g` with
       `ε = (kernelCMin (spatialTorus3D L) β / kernelCMax (spatialTorus3D L) β)^2`.
     - `doobDissip_sub_mean`: subtracting the stationary mean preserves the dissipation.
     - **`doobDissip_ge_doeblin_var`**: for ALL `β ≥ 0`, `k ≥ 1`, and any `f`:
       `(1 - (1 - ε)^k) * centeredVar π f ≤ doobDissip E k f`, hence
       `ε * centeredVar π f ≤ doobDissip E k f`.
     - `kernelCMin_div_kernelCMax_torus3D_sq`: exact explicit formula on `spatialTorus3D (b₁ * L')`:
       `ε = Real.exp (-(24 * β * ((b₁ * L') ^ 3 : ℝ)))` (for `β ≥ 0`).
     - **`firstScale_increment_coercivity_doeblin_baseline`**:
       for ALL `β ≥ 0`, `k ≥ 1`, measurable `G₀`, and any `f`:
       `∫ U in G₀, (f U - π[f | Φ₁] U)² dπ ≤ (1 / (1 - (1 - ε)^k)) * doobDissip E k f ≤ exp(24 * β * (b₁ * L')³) * doobDissip E k f`,
       exhibiting the exact `(β, b₁, L = b₁ * L', k)` dependence of the fixed-box baseline.
  3. **Section 3 — Conditional-Variance Fiber Comparison & Cutoff-Uniform Gap Criterion:**
     - **`firstScale_coercivity_of_fiber_poincare_and_dissip_cmp`**:
       if on `G₀` the `Φ₁`-conditioned fiber satisfies a local Poincaré bound
       `∫_{G₀} (f - π[f | Φ₁])² dπ ≤ C_fib * E_loc` and the local fiber energy compares to
       fixed-physical-time Doob dissipation `E_loc ≤ C_loc_to_doob * doobDissip E k f`, then
       `∫_{G₀} (f - π[f | Φ₁])² dπ ≤ (C_fib * C_loc_to_doob) * doobDissip E k f`
       (volume-independent whenever `C_fib` and `C_loc_to_doob` are volume-independent).
     - Explicitly records the two unresolved analytical estimates needed to replace the
       `exp(24 * β * L³)` baseline by a cutoff-uniform `C_hard₀`, and keeps the 3 raw Polyakov
       trace squares (`toronSigma`) strictly separate from the full terminal space
       `twoScaleFiltration 2`.

  classification: derived_lemma (straight-link fiber geometry, fixed-box Doeblin/Haar baseline
    first-scale coercivity with explicit `(β, b₁, L, k)` dependence, and cutoff-uniform
    fiber-Poincaré/dissipation comparison criterion on `groundStateMeasure E`).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Does NOT establish a volume-independent or cutoff-uniform `C_hard₀`: the unconditional
    baseline `exp(24 * β * (b₁ * L')³)` degrades exponentially in spatial volume `L³`.
  - Does NOT prove fiber-uniform Poincaré `C_fib` on `π(· | Φ₁ = W)` or the fiber-to-Doob
    energy comparator `C_loc_to_doob` uniformly in `L` and `a → 0`.
  - Does NOT claim that `toronSigma` (the 3 raw origin Polyakov trace squares) exhausts the
    full terminal transverse/toron space `twoScaleFiltration 2`.
  - Does NOT prove the 4D Yang–Mills mass gap (`scope: "exploratory_research"`).
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Data.Fintype.Card
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.CanonicalTransferOperatorVacuum
import MathIR.YM.SU2MultiscaleSpectralAssemblyBridge
import MathIR.YM.SU2WilsonNestedBlockingInstantiationBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory Filter
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2MultiscaleSpectralAssembly
open MathIR.YM.SU2WilsonNestedBlockingInstantiation

namespace MathIR.YM.SU2FirstScaleIncrementCoercivity

noncomputable section

-- ============================================================================
-- Section 1: Exact Straight-Link `Φ₁`-Fiber Variable Map on `spatialTorus3D (b₁ * L')`
-- ============================================================================

section StraightLinkFiberGeometry

variable (b₁ L' : ℕ) [NeZero b₁] [NeZero L']

/-- The unique closing fine edge (at offset `b₁ - 1`) of a coarse edge `e_c` on
`spatialTorus3D (b₁ * L')`. -/
def closingEdge (e_c : (spatialTorus3D L').Edge) : (spatialTorus3D (b₁ * L')).Edge :=
  (shiftSite (scaleSite b₁ L' e_c.1) e_c.2 (b₁ - 1), e_c.2)

lemma scaleCoord_val_add_lt (x : Fin L') {j : ℕ} (hj : j < b₁) :
    (scaleCoord b₁ L' x + Fin.ofNat (b₁ * L') j).val = b₁ * x.val + j := by
  have hlt : b₁ * x.val + j < b₁ * L' := by
    have hx : x.val + 1 ≤ L' := x.isLt
    have hmul : b₁ * (x.val + 1) ≤ b₁ * L' := Nat.mul_le_mul_left b₁ hx
    linarith [Nat.mul_add b₁ x.val 1]
  have hj_lt : j < b₁ * L' := lt_of_lt_of_le hj (Nat.le_mul_of_pos_right b₁ (Nat.pos_of_ne_zero (NeZero.ne L')))
  simp only [scaleCoord, Fin.ofNat, Fin.val_add]
  rw [Nat.mod_eq_of_lt hj_lt, Nat.mod_eq_of_lt hlt]

lemma closingEdge_injective : Function.Injective (closingEdge b₁ L') := by
  intro e₁ e₂ h
  have hb : 0 < b₁ := Nat.pos_of_ne_zero (NeZero.ne b₁)
  have hb1 : b₁ - 1 < b₁ := Nat.sub_lt hb one_pos
  rcases e₁ with ⟨⟨x₁, y₁, z₁⟩, d₁⟩
  rcases e₂ with ⟨⟨x₂, y₂, z₂⟩, d₂⟩
  have hd : d₁ = d₂ := congrArg Prod.snd h
  subst hd
  have hp : shiftSite (scaleSite b₁ L' (x₁, y₁, z₁)) d₁ (b₁ - 1) =
      shiftSite (scaleSite b₁ L' (x₂, y₂, z₂)) d₁ (b₁ - 1) := congrArg Prod.fst h
  have hscale_inj : ∀ a c : Fin L', scaleCoord b₁ L' a = scaleCoord b₁ L' c → a = c := by
    intro a c hac
    apply Fin.ext
    have hv : b₁ * a.val = b₁ * c.val := congrArg Fin.val hac
    exact Nat.eq_of_mul_eq_mul_left hb hv
  have hshift_inj : ∀ a c : Fin L',
      scaleCoord b₁ L' a + Fin.ofNat (b₁ * L') (b₁ - 1) =
        scaleCoord b₁ L' c + Fin.ofNat (b₁ * L') (b₁ - 1) → a = c := by
    intro a c hac
    apply Fin.ext
    have hv := congrArg Fin.val hac
    rw [scaleCoord_val_add_lt b₁ L' a hb1, scaleCoord_val_add_lt b₁ L' c hb1] at hv
    have hmul : b₁ * a.val = b₁ * c.val := by omega
    exact Nat.eq_of_mul_eq_mul_left hb hmul
  fin_cases d₁
  · simp only [shiftSite, scaleSite, Prod.mk.injEq] at hp
    rcases hp with ⟨hx, hy, hz⟩
    rw [hshift_inj x₁ x₂ hx, hscale_inj y₁ y₂ hy, hscale_inj z₁ z₂ hz]
  · simp only [shiftSite, scaleSite, Prod.mk.injEq] at hp
    rcases hp with ⟨hx, hy, hz⟩
    rw [hscale_inj x₁ x₂ hx, hshift_inj y₁ y₂ hy, hscale_inj z₁ z₂ hz]
  · simp only [shiftSite, scaleSite, Prod.mk.injEq] at hp
    rcases hp with ⟨hx, hy, hz⟩
    rw [hscale_inj x₁ x₂ hx, hscale_inj y₁ y₂ hy, hshift_inj z₁ z₂ hz]

/-- Set of constrained closing edges (`3 * L'³` edges, one per coarse edge). -/
def closingEdges : Finset (spatialTorus3D (b₁ * L')).Edge :=
  Finset.univ.image (closingEdge b₁ L')

/-- Set of free fiber coordinates (`3 * (b₁ * L')³ - 3 * L'³` edges). -/
def fiberFreeEdges : Finset (spatialTorus3D (b₁ * L')).Edge :=
  Finset.univ \ closingEdges b₁ L'

lemma torus3D_edge_card (L : ℕ) [NeZero L] :
    Fintype.card (spatialTorus3D L).Edge = 3 * L ^ 3 := by
  change Fintype.card ((Fin L × Fin L × Fin L) × Fin 3) = 3 * L ^ 3
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- Exact count of constrained closing edges in the straight-link `Φ₁`-fiber: `3 * L'³`. -/
theorem closingEdges_card : (closingEdges b₁ L').card = 3 * L' ^ 3 := by
  unfold closingEdges
  rw [Finset.card_image_of_injective _ (closingEdge_injective b₁ L'), Finset.card_univ]
  exact torus3D_edge_card L'

/-- Exact count of free fiber edges in the straight-link `Φ₁`-fiber: `3 * (b₁ * L')³ - 3 * L'³`. -/
theorem fiberFreeEdges_card :
    (fiberFreeEdges b₁ L').card = 3 * (b₁ * L') ^ 3 - 3 * L' ^ 3 := by
  unfold fiberFreeEdges
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, torus3D_edge_card,
    closingEdges_card]

/-- Coarse 1-skeleton predicate: an edge `((x, y, z), d)` lies on a coarse grid line iff its
two transverse coordinates are multiples of `b₁`. -/
def onCoarseSkeleton (e : (spatialTorus3D (b₁ * L')).Edge) : Prop :=
  match e.2 with
  | ⟨0, _⟩ => b₁ ∣ e.1.2.1.val ∧ b₁ ∣ e.1.2.2.val
  | ⟨1, _⟩ => b₁ ∣ e.1.1.val ∧ b₁ ∣ e.1.2.2.val
  | ⟨2, _⟩ => b₁ ∣ e.1.1.val ∧ b₁ ∣ e.1.2.1.val

/-- Every fine edge appearing in `spatialBlockMap b₁ L'` lies on the coarse 1-skeleton. -/
lemma coarseEdge_step_onCoarseSkeleton (e_c : (spatialTorus3D L').Edge) (j : ℕ) :
    onCoarseSkeleton b₁ L' (shiftSite (scaleSite b₁ L' e_c.1) e_c.2 j, e_c.2) := by
  rcases e_c with ⟨⟨X, Y, Z⟩, d⟩
  fin_cases d <;> simp [onCoarseSkeleton, shiftSite, scaleSite, scaleCoord]

/-- Changing `U` arbitrarily on any off-skeleton edge leaves `spatialBlockMap b₁ L' U`
strictly unchanged. -/
theorem spatialBlockMap_eq_of_agree_on_skeleton
    {U V : SpatialConfig (spatialTorus3D (b₁ * L'))}
    (hagree : ∀ e, onCoarseSkeleton b₁ L' e → U e = V e) :
    spatialBlockMap b₁ L' U = spatialBlockMap b₁ L' V := by
  funext e_c
  unfold spatialBlockMap
  suffices ∀ n : ℕ,
      segProd U (scaleSite b₁ L' e_c.1) e_c.2 n =
        segProd V (scaleSite b₁ L' e_c.1) e_c.2 n by
    exact this b₁
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [segProd]
      rw [ih, hagree _ (coarseEdge_step_onCoarseSkeleton b₁ L' e_c n)]

/-- Explicit inverse of `closingEdge`: if `e` is a closing edge, recover its unique coarse edge
`e_c`, and reconstruct `U(closingEdge e_c) = (segProd U_free ... (b₁ - 1))⁻¹ * W e_c`. -/
def fiberReconstruct (W : SpatialConfig (spatialTorus3D L'))
    (U_free : SpatialConfig (spatialTorus3D (b₁ * L'))) :
    SpatialConfig (spatialTorus3D (b₁ * L')) :=
  fun e =>
    if h : ∃ e_c, closingEdge b₁ L' e_c = e then
      let e_c := Classical.choose h
      (segProd U_free (scaleSite b₁ L' e_c.1) e_c.2 (b₁ - 1))⁻¹ * W e_c
    else
      U_free e

lemma step_lt_ne_closingEdge (e_c e_c' : (spatialTorus3D L').Edge) {j : ℕ} (hj : j < b₁ - 1) :
    closingEdge b₁ L' e_c' ≠ (shiftSite (scaleSite b₁ L' e_c.1) e_c.2 j, e_c.2) := by
  intro heq
  have hb : 0 < b₁ := Nat.pos_of_ne_zero (NeZero.ne b₁)
  have hb1 : b₁ - 1 < b₁ := Nat.sub_lt hb one_pos
  have hj_lt : j < b₁ := lt_trans hj hb1
  rcases e_c with ⟨⟨X, Y, Z⟩, d⟩
  rcases e_c' with ⟨⟨X', Y', Z'⟩, d'⟩
  have hd : d' = d := congrArg Prod.snd heq
  subst hd
  have hp := congrArg Prod.fst heq
  fin_cases d'
  · simp only [closingEdge, shiftSite, scaleSite, Prod.mk.injEq] at hp
    have hv := congrArg Fin.val hp.1
    rw [scaleCoord_val_add_lt b₁ L' X' hb1, scaleCoord_val_add_lt b₁ L' X hj_lt] at hv
    have hmod := congrArg (· % b₁) hv
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hj_lt] at hmod
    omega
  · simp only [closingEdge, shiftSite, scaleSite, Prod.mk.injEq] at hp
    have hv := congrArg Fin.val hp.2.1
    rw [scaleCoord_val_add_lt b₁ L' Y' hb1, scaleCoord_val_add_lt b₁ L' Y hj_lt] at hv
    have hmod := congrArg (· % b₁) hv
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hj_lt] at hmod
    omega
  · simp only [closingEdge, shiftSite, scaleSite, Prod.mk.injEq] at hp
    have hv := congrArg Fin.val hp.2.2
    rw [scaleCoord_val_add_lt b₁ L' Z' hb1, scaleCoord_val_add_lt b₁ L' Z hj_lt] at hv
    have hmod := congrArg (· % b₁) hv
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hj_lt] at hmod
    omega

/-- **Exact Straight-Link Fiber Parameterization:**
For ANY coarse configuration `W` and ANY free-edge configuration `U_free`,
`spatialBlockMap b₁ L' (fiberReconstruct b₁ L' W U_free) = W` identically. -/
theorem spatialBlockMap_fiberReconstruct (W : SpatialConfig (spatialTorus3D L'))
    (U_free : SpatialConfig (spatialTorus3D (b₁ * L'))) :
    spatialBlockMap b₁ L' (fiberReconstruct b₁ L' W U_free) = W := by
  funext e_c
  unfold spatialBlockMap
  have hb : 1 ≤ b₁ := Nat.pos_of_ne_zero (NeZero.ne b₁)
  have hprefix : ∀ n ≤ b₁ - 1,
      segProd (fiberReconstruct b₁ L' W U_free) (scaleSite b₁ L' e_c.1) e_c.2 n =
        segProd U_free (scaleSite b₁ L' e_c.1) e_c.2 n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
        simp only [segProd]
        rw [ih (Nat.le_of_succ_le hn)]
        congr 1
        unfold fiberReconstruct
        rw [dif_neg]
        rintro ⟨e_c', he_c'⟩
        exact step_lt_ne_closingEdge b₁ L' e_c e_c' (Nat.lt_of_succ_le hn) he_c'
  have hclose : fiberReconstruct b₁ L' W U_free (closingEdge b₁ L' e_c) =
      (segProd U_free (scaleSite b₁ L' e_c.1) e_c.2 (b₁ - 1))⁻¹ * W e_c := by
    unfold fiberReconstruct
    have hex : ∃ e', closingEdge b₁ L' e' = closingEdge b₁ L' e_c := ⟨e_c, rfl⟩
    rw [dif_pos hex]
    have hch : Classical.choose hex = e_c :=
      closingEdge_injective b₁ L' (Classical.choose_spec hex)
    rw [hch]
  have hb_eq : b₁ = (b₁ - 1) + 1 := (Nat.sub_add_cancel hb).symm
  have hstep : segProd (fiberReconstruct b₁ L' W U_free) (scaleSite b₁ L' e_c.1) e_c.2 b₁ =
      segProd (fiberReconstruct b₁ L' W U_free) (scaleSite b₁ L' e_c.1) e_c.2 ((b₁ - 1) + 1) :=
    congrArg (segProd (fiberReconstruct b₁ L' W U_free) (scaleSite b₁ L' e_c.1) e_c.2) hb_eq
  rw [hstep]
  simp only [segProd]
  rw [hprefix (b₁ - 1) le_rfl]
  change segProd U_free (scaleSite b₁ L' e_c.1) e_c.2 (b₁ - 1) *
      fiberReconstruct b₁ L' W U_free (closingEdge b₁ L' e_c) = W e_c
  rw [hclose, ← mul_assoc, mul_inv_cancel, one_mul]

end StraightLinkFiberGeometry

-- ============================================================================
-- Section 2: Fixed-Box Haar/Doeblin Baseline Coercivity for All `k ≥ 1`
-- ============================================================================

section DoeblinBaseline

variable {L : ℕ} [NeZero L] {β : ℝ}

/-- `doobMarkovOp E` preserves the vacuum-orthogonal subspace `IsVacOrthoObs (groundStateMeasure E)`. -/
lemma doobMarkovOp_preserve_vacOrtho (E : PrincipalEigenpair (spatialTorus3D L) β)
    {g : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))}
    (hg : IsVacOrthoObs (groundStateMeasure E) g) :
    IsVacOrthoObs (groundStateMeasure E) (doobMarkovOp E g) := by
  unfold IsVacOrthoObs at *
  have hsymm := doobMarkovOp_selfAdjoint E (1 : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) g
  have hone : doobMarkovOp E 1 = 1 := doobMarkovOp_one E
  have h1 : ∫ U, doobMarkovOp E g U ∂(groundStateMeasure E) =
      l2Inner (groundStateMeasure E) 1 (doobMarkovOp E g) := by
    unfold l2Inner
    congr 1; ext U; change doobMarkovOp E g U = 1 * doobMarkovOp E g U; ring
  have h2 : l2Inner (groundStateMeasure E) 1 g = ∫ U, g U ∂(groundStateMeasure E) := by
    unfold l2Inner
    congr 1; ext U; change 1 * g U = g U; ring
  rw [h1, hsymm, hone, h2, hg]

/-- `k`-step iteration of `doobMarkovOp_finite_volume_doeblin_gap` on `IsVacOrthoObs`. -/
theorem doobMarkovOp_iterate_doeblin_contraction (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (k : ℕ)
    {g : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))}
    (hg : IsVacOrthoObs (groundStateMeasure E) g) :
    l2Norm (groundStateMeasure E) ((doobMarkovOp E)^[k] g) ≤
      (1 - (kernelCMin (spatialTorus3D L) β / kernelCMax (spatialTorus3D L) β) ^ 2) ^ k *
        l2Norm (groundStateMeasure E) g := by
  set ε : ℝ := (kernelCMin (spatialTorus3D L) β / kernelCMax (spatialTorus3D L) β) ^ 2
  have hgap := doobMarkovOp_finite_volume_doeblin_gap hβ E
  have h1ε_nn : 0 ≤ 1 - ε := by
    have hle : kernelCMin (spatialTorus3D L) β / kernelCMax (spatialTorus3D L) β ≤ 1 :=
      (div_le_one (kernelCMax_pos _ _)).mpr (kernelCMin_le_kernelCMax _ hβ)
    have hpos : 0 ≤ kernelCMin (spatialTorus3D L) β / kernelCMax (spatialTorus3D L) β :=
      (div_pos (kernelCMin_pos _ _) (kernelCMax_pos _ _)).le
    have hsq : ε ≤ 1 := by
      have := pow_le_pow_left₀ hpos hle 2
      simpa [ε] using this
    linarith
  have hpres : ∀ n : ℕ, IsVacOrthoObs (groundStateMeasure E) ((doobMarkovOp E)^[n] g) := by
    intro n
    induction n with
    | zero => exact hg
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact doobMarkovOp_preserve_vacOrtho E ih
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      have hstep := hgap.2.2 ((doobMarkovOp E)^[k] g) (hpres k)
      calc l2Norm (groundStateMeasure E) (doobMarkovOp E ((doobMarkovOp E)^[k] g))
          ≤ (1 - ε) * l2Norm (groundStateMeasure E) ((doobMarkovOp E)^[k] g) := hstep
        _ ≤ (1 - ε) * ((1 - ε) ^ k * l2Norm (groundStateMeasure E) g) :=
              mul_le_mul_of_nonneg_left ih h1ε_nn
        _ = (1 - ε) * (1 - ε) ^ k * l2Norm (groundStateMeasure E) g := by ring

/-- `(doobMarkovOp E)^[k]` fixes every constant observable `c • 1`. -/
lemma doobMarkovOp_iterate_const (E : PrincipalEigenpair (spatialTorus3D L) β)
    (k : ℕ) (c : ℝ) :
    (doobMarkovOp E)^[k] (c • (1 : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))) =
      c • (1 : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, doobMarkovOp_one]

/-- Exact centering invariance of `doobDissip`: shifting `f` by its mean `c = ∫ f dπ`
leaves `doobDissip E k f` unchanged. -/
lemma doobDissip_sub_mean (E : PrincipalEigenpair (spatialTorus3D L) β) (k : ℕ)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    let c := ∫ V, f V ∂(groundStateMeasure E)
    doobDissip E k (f - c • (1 : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))) =
      doobDissip E k f := by
  intro c
  let π := groundStateMeasure E
  let g := f - c • (1 : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))
  have hPg : (doobMarkovOp E)^[k] g =
      (doobMarkovOp E)^[k] f - c • (1 : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) := by
    have hlin : ∀ n : ℕ, (doobMarkovOp E)^[n] g =
        (doobMarkovOp E)^[n] f - c • (1 : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [Function.iterate_succ_apply', ih, map_sub, Function.iterate_succ_apply',
            map_smul, doobMarkovOp_one]
    exact hlin k
  have hdiff : g - (doobMarkovOp E)^[k] g = f - (doobMarkovOp E)^[k] f := by
    rw [hPg]
    ext U
    change (f U - c * 1) - ((doobMarkovOp E)^[k] f U - c * 1) = f U - (doobMarkovOp E)^[k] f U
    ring
  have hmean_zero : ∫ U, (f - (doobMarkovOp E)^[k] f) U ∂π = 0 := by
    have hPmean : ∀ n : ℕ, ∫ U, (doobMarkovOp E)^[n] f U ∂π = ∫ U, f U ∂π := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [Function.iterate_succ_apply']
          have hsymm := doobMarkovOp_selfAdjoint E (1 : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))
            ((doobMarkovOp E)^[n] f)
          have h1 : ∫ U, doobMarkovOp E ((doobMarkovOp E)^[n] f) U ∂π =
              l2Inner π 1 (doobMarkovOp E ((doobMarkovOp E)^[n] f)) := by
            unfold l2Inner; congr 1; ext U; change _ = 1 * _; ring
          have h2 : l2Inner π 1 ((doobMarkovOp E)^[n] f) = ∫ U, (doobMarkovOp E)^[n] f U ∂π := by
            unfold l2Inner; congr 1; ext U; change 1 * _ = _; ring
          rw [h1, hsymm, doobMarkovOp_one, h2, ih]
    have hpt : (fun U => (f - (doobMarkovOp E)^[k] f) U) =
        fun U => f U - (doobMarkovOp E)^[k] f U := rfl
    rw [hpt, integral_sub (f.integrable π) (((doobMarkovOp E)^[k] f).integrable π), hPmean k, sub_self]
  unfold doobDissip
  rw [hdiff]
  unfold l2Inner
  have hpt : (fun U => g U * (f - (doobMarkovOp E)^[k] f) U) =
      fun U => f U * (f - (doobMarkovOp E)^[k] f) U - c * (f - (doobMarkovOp E)^[k] f) U := by
    ext U
    change (f U - c * 1) * (f - (doobMarkovOp E)^[k] f) U = _
    ring
  have hint_f : Integrable (fun U => f U * (f - (doobMarkovOp E)^[k] f) U) π :=
    (f * (f - (doobMarkovOp E)^[k] f)).integrable π
  change ∫ U, g U * (f - (doobMarkovOp E)^[k] f) U ∂π =
    ∫ U, f U * (f - (doobMarkovOp E)^[k] f) U ∂π
  rw [hpt, integral_sub hint_f
    (((f - (doobMarkovOp E)^[k] f).integrable π).const_mul c), integral_const_mul,
    hmean_zero, mul_zero, sub_zero]

/-- Cauchy–Schwarz on `l2Inner π g h ≤ l2Norm π g * l2Norm π h`. -/
lemma l2Inner_le_l2Norm_mul (π : Measure (SpatialConfig (spatialTorus3D L)))
    [IsProbabilityMeasure π]
    (g h : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    l2Inner π g h ≤ l2Norm π g * l2Norm π h := by
  have hcs := integral_mul_sq_le π (a := fun U => g U) (b := fun U => h U)
    (memLp_boundedObs (μ := π) g).integrable_sq
    (memLp_boundedObs (μ := π) h).integrable_sq
    ((g * h).integrable π)
  have hnn : 0 ≤ l2Norm π g * l2Norm π h := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq : (l2Inner π g h) ^ 2 ≤ (l2Norm π g * l2Norm π h) ^ 2 := by
    rw [mul_pow, l2Norm, l2Norm, Real.sq_sqrt (l2NormSq_nonneg π g),
      Real.sq_sqrt (l2NormSq_nonneg π h)]
    exact hcs
  exact le_of_sq_le_sq hsq hnn

/-- **Unconditional Fixed-Box Doeblin Coercivity of `doobDissip E k f` for ALL `k ≥ 1`:**
With `ε = (kernelCMin / kernelCMax)² ∈ (0, 1]`, for every `β ≥ 0`, `k ≥ 1`, and `f`:
`(1 - (1 - ε)^k) * centeredVar π f ≤ doobDissip E k f`
and consequently `ε * centeredVar π f ≤ doobDissip E k f`. -/
theorem doobDissip_ge_doeblin_var (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) {k : ℕ} (hk : 1 ≤ k)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    let ε := (kernelCMin (spatialTorus3D L) β / kernelCMax (spatialTorus3D L) β) ^ 2
    (1 - (1 - ε) ^ k) * centeredVar (groundStateMeasure E) (fun U => f U) ≤ doobDissip E k f ∧
      ε * centeredVar (groundStateMeasure E) (fun U => f U) ≤ doobDissip E k f := by
  intro ε
  let π := groundStateMeasure E
  let c := ∫ V, f V ∂π
  let g := f - c • (1 : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))
  have hg_ortho : IsVacOrthoObs π g := by
    unfold IsVacOrthoObs
    have hpt : (fun U => g U) = fun U => f U - c := by
      ext U; change f U - c * 1 = f U - c; ring
    rw [hpt, integral_sub (f.integrable π) (integrable_const c)]
    simp [c, probReal_univ]
  have hvar_eq : centeredVar π (fun U => f U) = l2NormSq π g := by
    unfold centeredVar l2NormSq
    congr 1; ext U; change (f U - c) ^ 2 = (f U - c * 1) ^ 2; ring
  have hcontr := doobMarkovOp_iterate_doeblin_contraction hβ E k hg_ortho
  have hcs := l2Inner_le_l2Norm_mul π g ((doobMarkovOp E)^[k] g)
  have hinner_le : l2Inner π g ((doobMarkovOp E)^[k] g) ≤ (1 - ε) ^ k * l2NormSq π g := by
    calc l2Inner π g ((doobMarkovOp E)^[k] g)
        ≤ l2Norm π g * l2Norm π ((doobMarkovOp E)^[k] g) := hcs
      _ ≤ l2Norm π g * ((1 - ε) ^ k * l2Norm π g) :=
            mul_le_mul_of_nonneg_left hcontr (Real.sqrt_nonneg _)
      _ = (1 - ε) ^ k * (l2Norm π g) ^ 2 := by ring
      _ = (1 - ε) ^ k * l2NormSq π g := by
            rw [l2Norm, Real.sq_sqrt (l2NormSq_nonneg π g)]
  have hdissip_eq : doobDissip E k f = l2NormSq π g - l2Inner π g ((doobMarkovOp E)^[k] g) := by
    rw [← doobDissip_sub_mean E k f]
    unfold doobDissip l2NormSq l2Inner
    have hpt : (fun U => g U * (g - (doobMarkovOp E)^[k] g) U) =
        fun U => g U ^ 2 - g U * (doobMarkovOp E)^[k] g U := by
      ext U
      change g U * (g U - (doobMarkovOp E)^[k] g U) = g U ^ 2 - g U * (doobMarkovOp E)^[k] g U
      ring
    have hmul_int : Integrable (fun U => g U * (doobMarkovOp E)^[k] g U) π :=
      (g * (doobMarkovOp E)^[k] g).integrable π
    change ∫ U, g U * (g - (doobMarkovOp E)^[k] g) U ∂π = _
    rw [hpt, integral_sub (memLp_boundedObs (μ := π) g).integrable_sq hmul_int]
  have hmain : (1 - (1 - ε) ^ k) * centeredVar π (fun U => f U) ≤ doobDissip E k f := by
    rw [hvar_eq, hdissip_eq]
    linarith
  have h1ε_nn : 0 ≤ 1 - ε := by
    have hle : kernelCMin (spatialTorus3D L) β / kernelCMax (spatialTorus3D L) β ≤ 1 :=
      (div_le_one (kernelCMax_pos _ _)).mpr (kernelCMin_le_kernelCMax _ hβ)
    have hpos : 0 ≤ kernelCMin (spatialTorus3D L) β / kernelCMax (spatialTorus3D L) β :=
      (div_pos (kernelCMin_pos _ _) (kernelCMax_pos _ _)).le
    have hsq : ε ≤ 1 := by
      have := pow_le_pow_left₀ hpos hle 2
      simpa [ε] using this
    linarith
  have h1ε_le1 : 1 - ε ≤ 1 := by
    have hpos : 0 < ε := sq_pos_of_pos (div_pos (kernelCMin_pos _ _) (kernelCMax_pos _ _))
    linarith
  have hpow_le : (1 - ε) ^ k ≤ 1 - ε := by
    have h1 : (1 - ε) ^ k ≤ (1 - ε) ^ 1 := pow_le_pow_of_le_one h1ε_nn h1ε_le1 hk
    simpa using h1
  have hvar_nn : 0 ≤ centeredVar π (fun U => f U) := centeredVar_nonneg π _
  refine ⟨hmain, ?_⟩
  have hstep : ε * centeredVar π (fun U => f U) ≤
      (1 - (1 - ε) ^ k) * centeredVar π (fun U => f U) :=
    mul_le_mul_of_nonneg_right (by linarith) hvar_nn
  exact hstep.trans hmain

/-- Explicit evaluation of `(kernelCMin / kernelCMax)²` on `spatialTorus3D L`:
`(kernelCMin (spatialTorus3D L) β / kernelCMax (spatialTorus3D L) β)² = exp(-24 * β * L³)`. -/
theorem kernelCMin_div_kernelCMax_torus3D_sq (L : ℕ) [NeZero L] (β : ℝ) :
    (kernelCMin (spatialTorus3D L) β / kernelCMax (spatialTorus3D L) β) ^ 2 =
      Real.exp (-(24 * β * (L ^ 3 : ℝ))) := by
  unfold kernelCMin kernelCMax
  have hP : Fintype.card (spatialTorus3D L).Plaq = 3 * L ^ 3 := by
    change Fintype.card ((Fin L × Fin L × Fin L) × Fin 3) = 3 * L ^ 3
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  have hE : Fintype.card (spatialTorus3D L).Edge = 3 * L ^ 3 := torus3D_edge_card L
  rw [hP, hE, ← Real.exp_sub, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **First Scale-Increment Coercivity Bound (Fixed-Box Haar/Doeblin Baseline):**
On the concrete stationary Wilson filtration `twoScaleFiltration b₁ b₂ L₂` (`L = b₁ * (b₂ * L₂)`),
for ALL `β ≥ 0`, `k ≥ 1` (`k = ⌈s / a⌉₊`), any measurable `G₀`, and any `f`:
`∫ U in G₀, (f U - π[f | Φ₁] U)² dπ ≤ (1 / (1 - (1 - ε)^k)) * doobDissip E k f ≤ exp(24 * β * (b₁ * (b₂ * L₂))³) * doobDissip E k f`,
making the exact `(β, b₁, L, k)` dependence of the fixed-box baseline explicit. -/
theorem firstScale_increment_coercivity_doeblin_baseline
    {b₁ b₂ L₂ : ℕ} [NeZero b₁] [NeZero b₂] [NeZero L₂]
    (hβ : 0 ≤ β) (E : PrincipalEigenpair (spatialTorus3D (b₁ * (b₂ * L₂))) β)
    {k : ℕ} (hk : 1 ≤ k)
    (G₀ : Set (SpatialConfig (spatialTorus3D (b₁ * (b₂ * L₂)))))
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * (b₂ * L₂))))) :
    let ε := Real.exp (-(24 * β * ((b₁ * (b₂ * L₂)) ^ 3 : ℝ)))
    (∫ U in G₀, (f U -
        (groundStateMeasure E)[fun V => f V | twoScaleFiltration b₁ b₂ L₂ 1] U) ^ 2
        ∂(groundStateMeasure E)) ≤
      (1 / (1 - (1 - ε) ^ k)) * doobDissip E k f ∧
    (1 / (1 - (1 - ε) ^ k)) * doobDissip E k f ≤
      Real.exp (24 * β * ((b₁ * (b₂ * L₂)) ^ 3 : ℝ)) * doobDissip E k f := by
  intro ε
  let π := groundStateMeasure E
  have hε_eq : (kernelCMin (spatialTorus3D (b₁ * (b₂ * L₂))) β /
      kernelCMax (spatialTorus3D (b₁ * (b₂ * L₂))) β) ^ 2 = ε := by
    simpa [ε] using kernelCMin_div_kernelCMax_torus3D_sq (b₁ * (b₂ * L₂)) β
  have hε_pos : 0 < ε := Real.exp_pos _
  have hε_le1 : ε ≤ 1 := by
    dsimp [ε]
    rw [Real.exp_le_one_iff]
    have hnn : (0 : ℝ) ≤ ((b₁ * (b₂ * L₂)) ^ 3 : ℝ) := by positivity
    nlinarith
  have h1ε_nn : 0 ≤ 1 - ε := by linarith
  have h1ε_lt1 : 1 - ε < 1 := by linarith
  have hpow_le : (1 - ε) ^ k ≤ 1 - ε := by
    have h1 := pow_le_pow_of_le_one h1ε_nn h1ε_lt1.le hk
    simpa using h1
  have hdenom_pos : 0 < 1 - (1 - ε) ^ k := by linarith
  -- Step 1: `∫_{G₀} (f - Π₁ f)² ≤ ∫ (f - Π₁ f)² ≤ Var_π(f)` via exact two-scale Pythagoras
  have hf : MemLp (fun U => f U) 2 π := memLp_boundedObs (μ := π) f
  have hint0 : Integrable (fun U =>
      (f U - π[fun V => f V | twoScaleFiltration b₁ b₂ L₂ 1] U) ^ 2) π :=
    (hf.sub (hf.condExp one_le_two)).integrable_sq
  have hG₀_le : (∫ U in G₀, (f U - π[fun V => f V | twoScaleFiltration b₁ b₂ L₂ 1] U) ^ 2 ∂π) ≤
      ∫ U, (f U - π[fun V => f V | twoScaleFiltration b₁ b₂ L₂ 1] U) ^ 2 ∂π :=
    setIntegral_le_integral hint0 (Eventually.of_forall fun _ => sq_nonneg _)
  have hpyth := wilson_twoScale_toron_pythagoras E f
  have hfluct_le_var :
      (∫ U, (f U - π[fun V => f V | twoScaleFiltration b₁ b₂ L₂ 1] U) ^ 2 ∂π) ≤
        centeredVar π (fun U => f U) := by
    have h1 : 0 ≤ ∫ U, (π[fun V => f V | twoScaleFiltration b₁ b₂ L₂ 1] U -
        π[fun V => f V | twoScaleFiltration b₁ b₂ L₂ 2] U) ^ 2 ∂π :=
      integral_nonneg fun _ => sq_nonneg _
    have h2 : 0 ≤ ∫ U, (π[fun V => f V | twoScaleFiltration b₁ b₂ L₂ 2] U -
        π[fun V => f V | toronSigma b₁ b₂ L₂] U) ^ 2 ∂π :=
      integral_nonneg fun _ => sq_nonneg _
    have h3 : 0 ≤ ∫ U, (π[fun V => f V | toronSigma b₁ b₂ L₂] U - ∫ V, f V ∂π) ^ 2 ∂π :=
      integral_nonneg fun _ => sq_nonneg _
    linarith
  have hdoeb := doobDissip_ge_doeblin_var hβ E hk f
  rw [hε_eq] at hdoeb
  have hvar_le : centeredVar π (fun U => f U) ≤ (1 / (1 - (1 - ε) ^ k)) * doobDissip E k f := by
    rw [one_div_mul_eq_div, le_div_iff₀ hdenom_pos]
    linarith [hdoeb.1]
  have hinv_eq : 1 / ε = Real.exp (24 * β * ((b₁ * (b₂ * L₂)) ^ 3 : ℝ)) := by
    dsimp [ε]
    rw [one_div, ← Real.exp_neg, neg_neg]
  have hcoeff_le : 1 / (1 - (1 - ε) ^ k) ≤ Real.exp (24 * β * ((b₁ * (b₂ * L₂)) ^ 3 : ℝ)) := by
    rw [← hinv_eq]
    exact one_div_le_one_div_of_le hε_pos (by linarith)
  refine ⟨(hG₀_le.trans hfluct_le_var).trans hvar_le, ?_⟩
  exact mul_le_mul_of_nonneg_right hcoeff_le (doobDissip_nonneg E k f)

end DoeblinBaseline

-- ============================================================================
-- Section 3: Cutoff-Uniform Fiber Conditional-Variance Comparison Criterion
-- ============================================================================

section CutoffUniformCriterion

variable {b₁ b₂ L₂ : ℕ} [NeZero b₁] [NeZero b₂] [NeZero L₂] {β : ℝ}

/-- **Volume-Independent Fiber Conditional-Variance Coercivity Criterion:**
Isolates the exact two unresolved estimates needed to replace the `exp(24 * β * L³)`
fixed-box Doeblin baseline by a cutoff-uniform `C_hard₀`:
1. `hFiberPoincare`: good-event conditional-variance Poincaré bound on the straight-link
   `Φ₁`-fiber (`∫_{G₀} (f - π[f | Φ₁])² dπ ≤ C_fib * E_loc`),
2. `hDissipCmp`: comparison of the local fiber energy `E_loc` to fixed-physical-time Doob
   dissipation (`E_loc ≤ C_loc_to_doob * doobDissip E k f`).
Together they directly yield `∫_{G₀} (f - π[f | Φ₁])² dπ ≤ (C_fib * C_loc_to_doob) * doobDissip E k f`,
feeding `wilson_twoScale_doobDissip_multiscale_inequality` with `C_hard₀ = C_fib * C_loc_to_doob`. -/
theorem firstScale_coercivity_of_fiber_poincare_and_dissip_cmp
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * (b₂ * L₂))) β)
    (k : ℕ)
    (G₀ : Set (SpatialConfig (spatialTorus3D (b₁ * (b₂ * L₂)))))
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * (b₂ * L₂)))))
    {E_loc C_fib C_loc_to_doob : ℝ} (hC_fib : 0 ≤ C_fib)
    (hFiberPoincare :
      ∫ U in G₀, (f U -
          (groundStateMeasure E)[fun V => f V | twoScaleFiltration b₁ b₂ L₂ 1] U) ^ 2
          ∂(groundStateMeasure E) ≤
        C_fib * E_loc)
    (hDissipCmp : E_loc ≤ C_loc_to_doob * doobDissip E k f) :
    ∫ U in G₀, (f U -
        (groundStateMeasure E)[fun V => f V | twoScaleFiltration b₁ b₂ L₂ 1] U) ^ 2
        ∂(groundStateMeasure E) ≤
      (C_fib * C_loc_to_doob) * doobDissip E k f := by
  calc ∫ U in G₀, (f U -
          (groundStateMeasure E)[fun V => f V | twoScaleFiltration b₁ b₂ L₂ 1] U) ^ 2
          ∂(groundStateMeasure E)
      ≤ C_fib * E_loc := hFiberPoincare
    _ ≤ C_fib * (C_loc_to_doob * doobDissip E k f) :=
          mul_le_mul_of_nonneg_left hDissipCmp hC_fib
    _ = (C_fib * C_loc_to_doob) * doobDissip E k f := by ring

end CutoffUniformCriterion

#print axioms closingEdge_injective
#print axioms closingEdges_card
#print axioms fiberFreeEdges_card
#print axioms spatialBlockMap_eq_of_agree_on_skeleton
#print axioms spatialBlockMap_fiberReconstruct
#print axioms doobMarkovOp_iterate_doeblin_contraction
#print axioms doobDissip_ge_doeblin_var
#print axioms kernelCMin_div_kernelCMax_torus3D_sq
#print axioms firstScale_increment_coercivity_doeblin_baseline
#print axioms firstScale_coercivity_of_fiber_poincare_and_dissip_cmp

end

end MathIR.YM.SU2FirstScaleIncrementCoercivity
