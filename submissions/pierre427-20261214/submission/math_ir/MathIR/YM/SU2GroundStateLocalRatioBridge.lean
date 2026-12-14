/-
  MathIR/YM/SU2GroundStateLocalRatioBridge.lean
  ---------------------------------------------
  Local ratio bound for the principal eigenfunction of the canonical SU(2) Wilson transfer
  operator (2026-12-09, fibre-variance premise audit).

  Setting. `CanonicalTransferOperatorVacuum` defines the temporal-gauge kernel
  `K(U, V) = exp((β/2) S(U)) * exp(β Kin(U, V)) * exp((β/2) S(V))` on a finite spatial slice,
  and `PrincipalEigenpair S β` packages `T ψ₀ = r₀ ψ₀` with `ψ₀ > 0`. The existing sandwich
  (`R2ZeroModeH2OddWitnessVarianceBridge`) bounds `ψ₀²` between `exp(∓24|β|L³)`, a loss that
  grows with the spatial volume and feeds the `exp(24βL³)` baseline in
  `SU2FirstScaleIncrementCoercivityBridge`.

  What is proved (kernel-checked).
  1. `wilsonTransferKernel_le_of_agree_off`: if `U'` agrees with `U` off one edge `e` and
     `β ≥ 0`, then `K(U', V) ≤ exp(β (touchCount S e + 2)) K(U, V)` for every `V`, where
     `touchCount S e` counts the plaquettes having `e` as one of their four edges.
  2. `psi0_le_of_agree_off`: the same factor bounds `ψ₀(U') / ψ₀(U)`. The proof uses only the
     eigen-equation and pointwise kernel domination, so it holds for every slice and volume.
  3. `psi0_le_of_agree_off_finset`: if `U'` agrees with `U` off a finite edge set `D`, then
     `ψ₀(U') ≤ exp(β ∑_{e ∈ D} (touchCount S e + 2)) ψ₀(U)`.
  4. `touchCount_torus3D_le`: on `spatialTorus3D L` every edge touches at most 4 plaquettes,
     so the factor is at most `exp(6 β |D|)` (`psi0_le_torus3D`), and the ground-state density
     ratio is at most `exp(12 β |D|)` (`psi0_sq_le_torus3D`).

  Scope and limits (read before citing).
  - This removes the volume factor from the *ψ₀ ratio* for local changes. It does NOT prove a
    fibre Poincaré inequality, a fibre-to-Doob comparison, or any spectral-gap statement.
  - The constant `exp(6β)` per changed edge is not cutoff-uniform along the weak-coupling
    trajectory: on the November run every coupling exceeds `exp(27/2)/2`
    (`HistoryBarBarrier.run_beta_gt`), so the factor is astronomically large there. It is a
    locality statement, not a weak-coupling statement.
  - `PrincipalEigenpair` is a supplied structure (existence is an explicit input upstream).

  scope: "exploratory_research".  verification_level: 2 (audited: false).
  classification: derived_lemma.
-/

import MathIR.YM.CanonicalTransferOperatorVacuum

set_option autoImplicit false

noncomputable section

namespace MathIR.YM.GroundStateLocalRatio

open scoped BigOperators
open MeasureTheory Set
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum

variable {S : SpatialSlice}

/-- Whether plaquette `p` has edge `e` among its four boundary edges. -/
def Touches (S : SpatialSlice) (e : S.Edge) (p : S.Plaq) : Prop :=
  S.p0 p = e ∨ S.p1 p = e ∨ S.p2 p = e ∨ S.p3 p = e

instance (S : SpatialSlice) (e : S.Edge) : DecidablePred (Touches S e) := by
  intro p; unfold Touches; infer_instance

/-- Number of plaquettes having `e` as a boundary edge. -/
def touchCount (S : SpatialSlice) (e : S.Edge) : ℕ :=
  (Finset.univ.filter (Touches S e)).card

lemma plaqHolonomy_eq_of_not_touches (U U' : SpatialConfig S) (e : S.Edge)
    (h : ∀ e', e' ≠ e → U' e' = U e') (p : S.Plaq) (hp : ¬ Touches S e p) :
    plaqHolonomy S U' p = plaqHolonomy S U p := by
  unfold Touches at hp
  simp only [not_or] at hp
  obtain ⟨h0, h1, h2, h3⟩ := hp
  unfold plaqHolonomy
  rw [h _ h0, h _ h1, h _ h2, h _ h3]

/-- Changing one edge moves the spatial Wilson action by at most `2 * touchCount`. -/
theorem spatialWilsonAction_sub_le (U U' : SpatialConfig S) (e : S.Edge)
    (h : ∀ e', e' ≠ e → U' e' = U e') :
    spatialWilsonAction S U' - spatialWilsonAction S U ≤ 2 * (touchCount S e : ℝ) := by
  unfold spatialWilsonAction touchCount
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ p : S.Plaq,
      halfReTr (plaqHolonomy S U' p) - halfReTr (plaqHolonomy S U p) ≤
        if Touches S e p then (2 : ℝ) else 0 := by
    intro p
    by_cases hp : Touches S e p
    · rw [if_pos hp]
      have a := halfReTr_mem_Icc (plaqHolonomy S U' p)
      have b := halfReTr_mem_Icc (plaqHolonomy S U p)
      linarith [a.2, b.1]
    · rw [if_neg hp, plaqHolonomy_eq_of_not_touches U U' e h p hp, sub_self]
  calc
    (∑ p : S.Plaq, (halfReTr (plaqHolonomy S U' p) - halfReTr (plaqHolonomy S U p)))
        ≤ ∑ p : S.Plaq, (if Touches S e p then (2 : ℝ) else 0) :=
          Finset.sum_le_sum fun p _ => hterm p
    _ = 2 * ((Finset.univ.filter (Touches S e)).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          ring

/-- Changing one edge in the first argument moves the inter-slice kinetic term by at most `2`. -/
theorem interSliceKinetic_sub_le (U U' V : SpatialConfig S) (e : S.Edge)
    (h : ∀ e', e' ≠ e → U' e' = U e') :
    interSliceKinetic S U' V - interSliceKinetic S U V ≤ 2 := by
  unfold interSliceKinetic
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ e' : S.Edge,
      halfReTr (U' e' * (V e')⁻¹) - halfReTr (U e' * (V e')⁻¹) ≤
        if e' = e then (2 : ℝ) else 0 := by
    intro e'
    by_cases he : e' = e
    · rw [if_pos he]
      have a := halfReTr_mem_Icc (U' e' * (V e')⁻¹)
      have b := halfReTr_mem_Icc (U e' * (V e')⁻¹)
      linarith [a.2, b.1]
    · rw [if_neg he, h e' he, sub_self]
  calc
    (∑ e' : S.Edge, (halfReTr (U' e' * (V e')⁻¹) - halfReTr (U e' * (V e')⁻¹)))
        ≤ ∑ e' : S.Edge, (if e' = e then (2 : ℝ) else 0) :=
          Finset.sum_le_sum fun e' _ => hterm e'
    _ = 2 := by simp

/-- **Single-edge kernel domination.** -/
theorem wilsonTransferKernel_le_of_agree_off {β : ℝ} (hβ : 0 ≤ β)
    (U U' : SpatialConfig S) (e : S.Edge) (h : ∀ e', e' ≠ e → U' e' = U e')
    (V : SpatialConfig S) :
    wilsonTransferKernel S β U' V ≤
      Real.exp (β * ((touchCount S e : ℝ) + 2)) * wilsonTransferKernel S β U V := by
  have hexp : ∀ X : SpatialConfig S, wilsonTransferKernel S β X V =
      Real.exp ((β / 2) * spatialWilsonAction S X + β * interSliceKinetic S X V +
        (β / 2) * spatialWilsonAction S V) := by
    intro X
    unfold wilsonTransferKernel
    rw [← Real.exp_add, ← Real.exp_add]
  rw [hexp U', hexp U, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hS := spatialWilsonAction_sub_le U U' e h
  have hK := interSliceKinetic_sub_le U U' V e h
  nlinarith [mul_le_mul_of_nonneg_left hS hβ, mul_le_mul_of_nonneg_left hK hβ]

/-- **Single-edge ratio bound for the principal eigenfunction.** -/
theorem psi0_le_of_agree_off {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (U U' : SpatialConfig S) (e : S.Edge) (h : ∀ e', e' ≠ e → U' e' = U e') :
    E.ψ0 U' ≤ Real.exp (β * ((touchCount S e : ℝ) + 2)) * E.ψ0 U := by
  set c := Real.exp (β * ((touchCount S e : ℝ) + 2))
  have heq : ∀ X, E.r0 * E.ψ0 X = ∫ W, wilsonTransferKernel S β X W * E.ψ0 W ∂(sliceHaar S) :=
    fun X => (congrArg (fun f : BoundedMeasurableObs (SpatialConfig S) => f X) E.eigen).symm
  have hmain : E.r0 * E.ψ0 U' ≤ E.r0 * (c * E.ψ0 U) := by
    rw [heq U', mul_left_comm, heq U, ← integral_const_mul]
    refine integral_mono
      (kernelOp_integrable_right (sliceHaar S) (wilsonTransferKernelBM S β) E.ψ0 U')
      ((kernelOp_integrable_right (sliceHaar S) (wilsonTransferKernelBM S β) E.ψ0 U).const_mul c)
      fun W => ?_
    have hk := wilsonTransferKernel_le_of_agree_off hβ U U' e h W
    calc wilsonTransferKernel S β U' W * E.ψ0 W
        ≤ (c * wilsonTransferKernel S β U W) * E.ψ0 W :=
          mul_le_mul_of_nonneg_right hk (E.ψ0_pos W).le
      _ = c * (wilsonTransferKernel S β U W * E.ψ0 W) := by ring
  exact le_of_mul_le_mul_left hmain E.r0_pos

/-- **Finite-set ratio bound.** If `U'` agrees with `U` off the finite edge set `D`, then
`ψ₀(U') ≤ exp(β ∑_{e ∈ D} (touchCount e + 2)) ψ₀(U)`. -/
theorem psi0_le_of_agree_off_finset {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (D : Finset S.Edge) :
    ∀ U U' : SpatialConfig S, (∀ e', e' ∉ D → U' e' = U e') →
      E.ψ0 U' ≤ Real.exp (β * ∑ e ∈ D, ((touchCount S e : ℝ) + 2)) * E.ψ0 U := by
  classical
  induction D using Finset.induction_on with
  | empty =>
      intro U U' h
      have hUU : U' = U := funext fun e' => h e' (Finset.notMem_empty e')
      simp [hUU]
  | insert a D ha ih =>
      intro U U' h
      -- intermediate configuration: undo the change at `a`
      let U'' : SpatialConfig S := Function.update U' a (U a)
      have h1 : ∀ e', e' ∉ D → U'' e' = U e' := by
        intro e' he'
        by_cases hea : e' = a
        · subst hea; simp [U'']
        · simp only [U'', Function.update_of_ne hea]
          exact h e' (by simp [hea, he'])
      have h2 : ∀ e', e' ≠ a → U' e' = U'' e' := by
        intro e' hea
        simp [U'', Function.update_of_ne hea]
      have step1 := psi0_le_of_agree_off hβ E U'' U' a h2
      have step2 := ih U U'' h1
      rw [Finset.sum_insert ha, mul_add, Real.exp_add]
      calc E.ψ0 U'
          ≤ Real.exp (β * ((touchCount S a : ℝ) + 2)) * E.ψ0 U'' := step1
        _ ≤ Real.exp (β * ((touchCount S a : ℝ) + 2)) *
              (Real.exp (β * ∑ e ∈ D, ((touchCount S e : ℝ) + 2)) * E.ψ0 U) :=
            mul_le_mul_of_nonneg_left step2 (Real.exp_pos _).le
        _ = _ := by ring

/-! ### The 3D torus: every edge touches at most four plaquettes -/

section Torus

variable (L : ℕ) [NeZero L]

private lemma card_filter_le_one_of_injective {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (b : β) :
    (Finset.univ.filter (fun a => f a = b)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  exact hf (hx.trans hy.symm)

lemma torus_p0_injective : Function.Injective (spatialTorus3D L).p0 := by
  rintro ⟨x, d⟩ ⟨x', d'⟩ hxy
  fin_cases d <;> fin_cases d' <;> simp_all [spatialTorus3D]

lemma torus_p1_injective : Function.Injective (spatialTorus3D L).p1 := by
  rintro ⟨⟨x, y, z⟩, d⟩ ⟨⟨x', y', z'⟩, d'⟩ hxy
  fin_cases d <;> fin_cases d' <;> simp_all [spatialTorus3D]

lemma torus_p2_injective : Function.Injective (spatialTorus3D L).p2 := by
  rintro ⟨⟨x, y, z⟩, d⟩ ⟨⟨x', y', z'⟩, d'⟩ hxy
  fin_cases d <;> fin_cases d' <;> simp_all [spatialTorus3D]

lemma torus_p3_injective : Function.Injective (spatialTorus3D L).p3 := by
  rintro ⟨x, d⟩ ⟨x', d'⟩ hxy
  fin_cases d <;> fin_cases d' <;> simp_all [spatialTorus3D]

theorem touchCount_torus3D_le (e : (spatialTorus3D L).Edge) :
    touchCount (spatialTorus3D L) e ≤ 4 := by
  classical
  let T := spatialTorus3D L
  have hsplit : Finset.univ.filter (Touches T e) =
      Finset.univ.filter (fun p => T.p0 p = e) ∪ (Finset.univ.filter (fun p => T.p1 p = e) ∪
        (Finset.univ.filter (fun p => T.p2 p = e) ∪ Finset.univ.filter (fun p => T.p3 p = e))) := by
    ext p; simp [Touches, T]
  unfold touchCount
  change (Finset.univ.filter (Touches T e)).card ≤ 4
  rw [hsplit]
  have a0 := card_filter_le_one_of_injective _ (torus_p0_injective L) e
  have a1 := card_filter_le_one_of_injective _ (torus_p1_injective L) e
  have a2 := card_filter_le_one_of_injective _ (torus_p2_injective L) e
  have a3 := card_filter_le_one_of_injective _ (torus_p3_injective L) e
  calc _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ _ := Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _
    _ ≤ 4 := by simp only [T] at a0 a1 a2 a3 ⊢; omega

/-- **Volume-free local ratio on the 3D torus:** `ψ₀(U') ≤ exp(6 β |D|) ψ₀(U)` whenever `U'`
agrees with `U` off `D`. The constant does not depend on `L`. -/
theorem psi0_le_torus3D {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (D : Finset (spatialTorus3D L).Edge) (U U' : SpatialConfig (spatialTorus3D L))
    (h : ∀ e', e' ∉ D → U' e' = U e') :
    E.ψ0 U' ≤ Real.exp (6 * β * D.card) * E.ψ0 U := by
  have hb := psi0_le_of_agree_off_finset hβ E D U U' h
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ (E.ψ0_pos U).le)
  apply Real.exp_le_exp.mpr
  have hsum : ∑ e ∈ D, ((touchCount (spatialTorus3D L) e : ℝ) + 2) ≤ ∑ _e ∈ D, (6 : ℝ) := by
    apply Finset.sum_le_sum
    intro e _
    have := touchCount_torus3D_le L e
    have : (touchCount (spatialTorus3D L) e : ℝ) ≤ 4 := by exact_mod_cast this
    linarith
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  nlinarith [mul_le_mul_of_nonneg_left hsum hβ]

/-- Ground-state density ratio: `ψ₀(U')² ≤ exp(12 β |D|) ψ₀(U)²`. -/
theorem psi0_sq_le_torus3D {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (D : Finset (spatialTorus3D L).Edge) (U U' : SpatialConfig (spatialTorus3D L))
    (h : ∀ e', e' ∉ D → U' e' = U e') :
    E.ψ0 U' ^ 2 ≤ Real.exp (12 * β * D.card) * E.ψ0 U ^ 2 := by
  have h1 := psi0_le_torus3D L hβ E D U U' h
  have hpos := (E.ψ0_pos U').le
  have hexp : Real.exp (12 * β * D.card) = Real.exp (6 * β * D.card) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [hexp]
  calc E.ψ0 U' ^ 2 ≤ (Real.exp (6 * β * D.card) * E.ψ0 U) ^ 2 :=
        pow_le_pow_left₀ hpos h1 2
    _ = Real.exp (6 * β * D.card) ^ 2 * E.ψ0 U ^ 2 := by ring

end Torus

end MathIR.YM.GroundStateLocalRatio

#print axioms MathIR.YM.GroundStateLocalRatio.psi0_le_of_agree_off
#print axioms MathIR.YM.GroundStateLocalRatio.psi0_le_of_agree_off_finset
#print axioms MathIR.YM.GroundStateLocalRatio.touchCount_torus3D_le
#print axioms MathIR.YM.GroundStateLocalRatio.psi0_le_torus3D
#print axioms MathIR.YM.GroundStateLocalRatio.psi0_sq_le_torus3D
