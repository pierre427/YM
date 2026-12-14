/-
  MathIR/YM/ResamplingTransferComparator.lean
  -------------------------------------------
  RS-1 (YM resampling sprint, 2026-12-01).  Kernel-checks the conditional-variance bound
  `∫ Var(f(Y₀) | m) ≤ (3/2) · ⟨ψ, (1 − T_norm) ψ⟩` (and the constant-2 version) on the canonical
  transfer objects, for any σ-field `m` making the neighbouring slice values measurable.  The
  passage to `E_T ≥ (2/3) E_R` (taking `m = G_S` and averaging over colours) is WRITTEN, not
  formalized: `E_R` is not defined in Lean.  Source: inequality (2a) of
  `proofs/reports/ym-wilson-vacuum-parallel-coercivity.md`, two-neighbour constant from the
  seq 3297 review (`leanprover/lean4:v4.32.0`, Mathlib).

  Obligations, each separately labelled:
  * (O1) `integral_condVar_le_predictor` — abstract: for `X, G ∈ L²` with `G` `m`-measurable,
    `∫ Var[X | m] ≤ ∫ (X − G)²`.  KERNEL-CHECKED.
  * (O2) `posContraction_sq_le` — abstract: for a symmetric positive semidefinite bilinear form
    and a self-adjoint `T` with `0 ≤ ⟨x, T x⟩` and `⟨T x, T x⟩ ≤ ⟨x, x⟩`,
    `⟨T x, T x⟩ ≤ ⟨x, T x⟩` (two Cauchy–Schwarz steps, no spectral theorem).  KERNEL-CHECKED.
    `condVar_le_two_of_moments` / `condVar_le_three_halves_of_moments`: the predictors
    `X₁` and `(Xₘ + X₁)/2` give `∫ Var ≤ 2(a − b)` and, if `c ≤ b`, `≤ (3/2)(a − b)`.
  * (O3) `transferOp_inner_nonneg` — POSITIVITY of the canonical temporal-gauge transfer
    operator, `0 ≤ ⟨g, T g⟩_{L²(Haar)}` for `β ≥ 0`, proved here on the canonical
    `wilsonTransferKernel` by identifying it as an Osterwalder–Seiler Boltzmann kernel
    (`wilsonTransferKernel_eq_boltzmann`, via `halfReTr (U V⁻¹) = dot4`) and applying the
    existing `osterwalder_seiler_boltzmann_reflection_positive`.  KERNEL-CHECKED (previously
    cited as an external Lüscher input).
  * (O4) Doob normalization `doob_dirichlet_eq` (exact, no constant lost), and the canonical
    positive contraction `doobMarkovOp_sq_le_inner : ‖P f‖²_π ≤ ⟨f, P f⟩_π`.  KERNEL-CHECKED.
    The realization of three consecutive vacuum slices as random variables with the Doob
    one- and two-step moments is the EXPLICIT PREMISE `VacuumThreeSliceLaw` (infinite-time
    vacuum only; thermal/finite-period laws are not covered).
  * Main: `vacuum_condVar_le_two_dirichlet` (constant ½, no positivity needed) and
    `vacuum_condVar_le_three_halves_dirichlet` (`β ≥ 0`, constant 2/3): for any σ-field `m`
    containing the neighbouring slice(s), `∫ Var(f(Y₀) | m) ≤ (3/2) ⟨ψ, (1 − T_norm) ψ⟩`,
    `ψ = ψ₀ f`.  With `m = G_S` and averaging over colours: `E_T ≥ (2/3) E_R`.
  * (O5) Temporal-link elimination is NOT a Lean obligation here: the canonical kernel is
    already temporal-gauge (no temporal links).  The equivalence with the temporal-link form
    of `G_S` is a WRITTEN argument (seq 3297 §5).

  classification: derived_lemma.  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - No lower bound on the colour-resampling form `E_R` (no `κ_R` estimate, at any coupling).
  - No construction of the vacuum three-slice probability space from the kernel
    (`VacuumThreeSliceLaw` is a hypothesis); no Fubini product form of the colour conditional
    law; no identification of `m` with a concrete colour σ-field `G_S`.
  - Nothing about finite-period (thermal) path laws or infinite spatial volume.
  - The colour resampling form `E_R`, the inclusion `σ(Yₘ, Y₁) ⊆ G_S` and the colour average are
    not formalized (written).
  - Existence of a `PrincipalEigenpair` is supplied by another module
    (`canonicalPrincipalEigenpair`); `r0` being the spectral radius is neither used nor proved.
  - Positivity is for bounded measurable observables on a finite slice (no `L²` closure).
  - No Lean witness of `VacuumThreeSliceLaw` (e.g. `π ⊗ P ⊗ P` via kernel composition) and no
    link to the infinite-time limit of the finite-period Wilson measure.
  - (O5) temporal-link elimination remains a written argument only.
  - UNPROVED REMARK: 3/2 is optimal among predictors `α (f(Yₘ) + f(Y₁))` (checked on paper by a
    fresh-context reviewer, not in Lean).
-/
import Mathlib.Probability.CondVar
import Mathlib.Algebra.QuadraticDiscriminant
import MathIR.YM.CanonicalTransferOperatorVacuum
import MathIR.YM.CanonicalSU2WilsonMeasure

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum

namespace MathIR.YM.ResamplingTransferComparator

noncomputable section

/-! ### Section A — the conditional-variance predictor lemma (O1) -/

section Predictor

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}

theorem integral_condVar_le_predictor [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {X G : Ω → ℝ} (hX : MemLp X 2 μ) (hG : MemLp G 2 μ) (hGm : StronglyMeasurable[m] G) :
    ∫ ω, Var[X; μ | m] ω ∂μ ≤ ∫ ω, (X ω - G ω) ^ 2 ∂μ := by
  set E := μ[X | m] with hEdef
  have hE2 : MemLp E 2 μ := hX.condExp one_le_two
  have hEm : StronglyMeasurable[m] E := stronglyMeasurable_condExp
  -- ∫ Var = ∫ (X - E)²
  have hVar : ∫ ω, Var[X; μ | m] ω ∂μ = ∫ ω, (X ω - E ω) ^ 2 ∂μ := by
    unfold condVar
    rw [integral_condExp hm]
    rfl
  set H : Ω → ℝ := fun ω => E ω - G ω with hHdef
  have hH2 : MemLp H 2 μ := hE2.sub hG
  have hHm : StronglyMeasurable[m] H := hEm.sub hGm
  have hXE2 : MemLp (fun ω => X ω - E ω) 2 μ := hX.sub hE2
  have hHX : Integrable (H * X) μ := hH2.integrable_mul hX
  have hHE : Integrable (H * E) μ := hH2.integrable_mul hE2
  -- orthogonality: ∫ H * X = ∫ H * E
  have horth : ∫ ω, (H * X) ω ∂μ = ∫ ω, (H * E) ω ∂μ := by
    rw [← integral_condExp hm (f := H * X)]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hHm hHX
      (hX.integrable one_le_two))
  have hcross : ∫ ω, H ω * (X ω - E ω) ∂μ = 0 := by
    have : (fun ω => H ω * (X ω - E ω)) = fun ω => (H * X) ω - (H * E) ω := by
      funext ω; simp [Pi.mul_apply]; ring
    rw [this, integral_sub hHX hHE, horth, sub_self]
  have hI1 : Integrable (fun ω => (X ω - E ω) ^ 2) μ := hXE2.integrable_sq
  have hI2 : Integrable (fun ω => H ω * (X ω - E ω)) μ := hH2.integrable_mul hXE2
  have hI3 : Integrable (fun ω => H ω ^ 2) μ := hH2.integrable_sq
  have hexp : (fun ω => (X ω - G ω) ^ 2) =
      fun ω => ((X ω - E ω) ^ 2 + 2 * (H ω * (X ω - E ω))) + H ω ^ 2 := by
    funext ω; simp only [hHdef]; ring
  have hsplit : ∫ ω, ((X ω - E ω) ^ 2 + 2 * (H ω * (X ω - E ω))) + H ω ^ 2 ∂μ =
      (∫ ω, (X ω - E ω) ^ 2 ∂μ + 2 * ∫ ω, H ω * (X ω - E ω) ∂μ) + ∫ ω, H ω ^ 2 ∂μ := by
    have hA : Integrable (fun ω => (X ω - E ω) ^ 2 + 2 * (H ω * (X ω - E ω))) μ :=
      hI1.add (hI2.const_mul 2)
    have e1 : ∫ ω, ((X ω - E ω) ^ 2 + 2 * (H ω * (X ω - E ω))) + H ω ^ 2 ∂μ =
        ∫ ω, ((X ω - E ω) ^ 2 + 2 * (H ω * (X ω - E ω))) ∂μ + ∫ ω, H ω ^ 2 ∂μ :=
      integral_add hA hI3
    have e2 : ∫ ω, ((X ω - E ω) ^ 2 + 2 * (H ω * (X ω - E ω))) ∂μ =
        ∫ ω, (X ω - E ω) ^ 2 ∂μ + ∫ ω, 2 * (H ω * (X ω - E ω)) ∂μ :=
      integral_add hI1 (hI2.const_mul 2)
    rw [e1, e2, integral_const_mul]
  rw [hVar, hexp, hsplit, hcross]
  have : 0 ≤ ∫ ω, H ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  linarith

end Predictor

/-! ### Section B — positive contractions: `‖T x‖² ≤ ⟨x, T x⟩` (O2, abstract) -/

section PosContraction

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem bilin_cauchySchwarz (B : LinearMap.BilinForm ℝ V) (hsymm : ∀ u v, B u v = B v u)
    (hpsd : ∀ u, 0 ≤ B u u) (u v : V) : (B u v) ^ 2 ≤ B u u * B v v := by
  have h : ∀ t : ℝ, 0 ≤ B v v * (t * t) + (2 * B u v) * t + B u u := by
    intro t
    have h1 := hpsd (u + t • v)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h1
    rw [hsymm v u] at h1
    nlinarith [h1]
  have hd := discrim_le_zero h
  unfold discrim at hd
  nlinarith [hd]

theorem posContraction_sq_le (ip : LinearMap.BilinForm ℝ V) (T : V →ₗ[ℝ] V)
    (hsymm : ∀ u v, ip u v = ip v u) (hpsd : ∀ u, 0 ≤ ip u u)
    (hT : ∀ u v, ip (T u) v = ip u (T v)) (hpos : ∀ u, 0 ≤ ip u (T u))
    (hcontr : ∀ u, ip (T u) (T u) ≤ ip u u) (x : V) :
    ip (T x) (T x) ≤ ip x (T x) := by
  let B : LinearMap.BilinForm ℝ V := ip.compl₂ T
  have hB : ∀ u v, B u v = ip u (T v) := fun u v => rfl
  have hBsymm : ∀ u v, B u v = B v u := by
    intro u v; rw [hB, hB, ← hT, hsymm]
  have hBpsd : ∀ u, 0 ≤ B u u := fun u => by rw [hB]; exact hpos u
  have cs1 := bilin_cauchySchwarz B hBsymm hBpsd x (T x)
  have e1 : B x (T x) = ip (T x) (T x) := by rw [hB, ← hT]
  have e2 : B (T x) (T x) = ip (T x) (T (T x)) := hB _ _
  have e3 : B x x = ip x (T x) := hB x x
  rw [e1, e2, e3] at cs1
  have cs2 := bilin_cauchySchwarz ip hsymm hpsd (T x) (T (T x))
  have hc := hcontr (T x)
  have hb : 0 ≤ ip x (T x) := hpos x
  have hd0 : 0 ≤ ip (T x) (T (T x)) := hpos (T x)
  have hc0 : 0 ≤ ip (T x) (T x) := hpsd _
  have hdc : ip (T x) (T (T x)) ≤ ip (T x) (T x) := by
    have hsq : ip (T x) (T (T x)) ^ 2 ≤ ip (T x) (T x) ^ 2 := by
      nlinarith [cs2, hc, hc0]
    nlinarith [hsq, hd0, hc0]
  nlinarith [cs1, hdc, hb, hc0, hd0]

end PosContraction

/-! ### Section C — comparators from slice moments (O1 + O2, abstract) -/

section Comparator

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}

theorem condVar_le_two_of_moments [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {X0 X1 : Ω → ℝ} (hX0 : MemLp X0 2 μ) (hX1 : MemLp X1 2 μ)
    (hX1m : StronglyMeasurable[m] X1) {a b : ℝ}
    (h00 : ∫ ω, X0 ω ^ 2 ∂μ = a) (h11 : ∫ ω, X1 ω ^ 2 ∂μ = a)
    (h01 : ∫ ω, X0 ω * X1 ω ∂μ = b) :
    ∫ ω, Var[X0; μ | m] ω ∂μ ≤ 2 * (a - b) := by
  have hP := integral_condVar_le_predictor hm hX0 hX1 hX1m
  have i0 : Integrable (fun ω => X0 ω ^ 2) μ := hX0.integrable_sq
  have i1 : Integrable (fun ω => X1 ω ^ 2) μ := hX1.integrable_sq
  have i01 : Integrable (fun ω => X0 ω * X1 ω) μ := hX0.integrable_mul hX1
  have hexp : (fun ω => (X0 ω - X1 ω) ^ 2) =
      fun ω => (X0 ω ^ 2 - 2 * (X0 ω * X1 ω)) + X1 ω ^ 2 := by funext ω; ring
  have e1 : ∫ ω, (X0 ω ^ 2 - 2 * (X0 ω * X1 ω)) + X1 ω ^ 2 ∂μ =
      ∫ ω, (X0 ω ^ 2 - 2 * (X0 ω * X1 ω)) ∂μ + ∫ ω, X1 ω ^ 2 ∂μ :=
    integral_add (i0.sub (i01.const_mul 2)) i1
  have e2 : ∫ ω, (X0 ω ^ 2 - 2 * (X0 ω * X1 ω)) ∂μ =
      ∫ ω, X0 ω ^ 2 ∂μ - ∫ ω, 2 * (X0 ω * X1 ω) ∂μ :=
    integral_sub i0 (i01.const_mul 2)
  rw [hexp, e1, e2, integral_const_mul, h00, h11, h01] at hP
  linarith

theorem condVar_le_three_halves_of_moments [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {Xm X0 X1 : Ω → ℝ} (hXm : MemLp Xm 2 μ) (hX0 : MemLp X0 2 μ) (hX1 : MemLp X1 2 μ)
    (hXmm : StronglyMeasurable[m] Xm) (hX1m : StronglyMeasurable[m] X1) {a b c : ℝ}
    (h00 : ∫ ω, X0 ω ^ 2 ∂μ = a) (hmm : ∫ ω, Xm ω ^ 2 ∂μ = a) (h11 : ∫ ω, X1 ω ^ 2 ∂μ = a)
    (h01 : ∫ ω, X0 ω * X1 ω ∂μ = b) (h0m : ∫ ω, X0 ω * Xm ω ∂μ = b)
    (hm1 : ∫ ω, Xm ω * X1 ω ∂μ = c) (hcb : c ≤ b) :
    ∫ ω, Var[X0; μ | m] ω ∂μ ≤ (3 / 2) * (a - b) := by
  set G : Ω → ℝ := fun ω => (1 / 2 : ℝ) * (Xm ω + X1 ω) with hGdef
  have hG2 : MemLp G 2 μ := (hXm.add hX1).const_mul (1 / 2 : ℝ)
  have hGm : StronglyMeasurable[m] G := (hXmm.add hX1m).const_mul (1 / 2 : ℝ)
  have hP := integral_condVar_le_predictor hm hX0 hG2 hGm
  have i0 : Integrable (fun ω => X0 ω ^ 2) μ := hX0.integrable_sq
  have im : Integrable (fun ω => Xm ω ^ 2) μ := hXm.integrable_sq
  have i1 : Integrable (fun ω => X1 ω ^ 2) μ := hX1.integrable_sq
  have i0m : Integrable (fun ω => X0 ω * Xm ω) μ := hX0.integrable_mul hXm
  have i01 : Integrable (fun ω => X0 ω * X1 ω) μ := hX0.integrable_mul hX1
  have im1 : Integrable (fun ω => Xm ω * X1 ω) μ := hXm.integrable_mul hX1
  have hexp : (fun ω => (X0 ω - G ω) ^ 2) = fun ω =>
      ((((X0 ω ^ 2 - X0 ω * Xm ω) - X0 ω * X1 ω) + (1 / 4) * Xm ω ^ 2)
        + (1 / 4) * X1 ω ^ 2) + (1 / 2) * (Xm ω * X1 ω) := by
    funext ω; simp only [hGdef]; ring
  have j1 : Integrable (fun ω => X0 ω ^ 2 - X0 ω * Xm ω) μ := i0.sub i0m
  have j2 : Integrable (fun ω => (X0 ω ^ 2 - X0 ω * Xm ω) - X0 ω * X1 ω) μ := j1.sub i01
  have j3 : Integrable (fun ω => ((X0 ω ^ 2 - X0 ω * Xm ω) - X0 ω * X1 ω)
      + (1 / 4) * Xm ω ^ 2) μ := j2.add (im.const_mul _)
  have j4 : Integrable (fun ω => (((X0 ω ^ 2 - X0 ω * Xm ω) - X0 ω * X1 ω)
      + (1 / 4) * Xm ω ^ 2) + (1 / 4) * X1 ω ^ 2) μ := j3.add (i1.const_mul _)
  have e5 := integral_add j4 (im1.const_mul (1 / 2))
  have e4 := integral_add j3 (i1.const_mul (1 / 4))
  have e3 := integral_add j2 (im.const_mul (1 / 4))
  have e2 := integral_sub j1 i01
  have e1 := integral_sub i0 i0m
  rw [hexp, e5, e4, e3, e2, e1, integral_const_mul, integral_const_mul, integral_const_mul,
    h00, hmm, h11, h01, h0m, hm1] at hP
  linarith

end Comparator

/-! ### Section D — positivity of the canonical transfer operator (O3) -/

section CanonicalPositivity

variable (S : SpatialSlice)

lemma measurable_su2Coord (k : Fin 4) : Measurable fun x : SU2Mat => (su2ToS3 x).1 k :=
  (measurable_pi_apply k).comp (measurable_subtype_coe.comp su2ToS3Homeomorph.continuous.measurable)

lemma abs_su2Coord_le_one (x : SU2Mat) (k : Fin 4) : |(su2ToS3 x).1 k| ≤ 1 := by
  have h : (su2ToS3 x).1 0 ^ 2 + (su2ToS3 x).1 1 ^ 2 + (su2ToS3 x).1 2 ^ 2 +
      (su2ToS3 x).1 3 ^ 2 = 1 := (su2ToS3 x).2
  have hs : ∑ j : Fin 4, (su2ToS3 x).1 j ^ 2 = 1 := by rw [Fin.sum_univ_four]; exact h
  have hk : (su2ToS3 x).1 k ^ 2 ≤ 1 := by
    exact (Finset.single_le_sum (f := fun j => (su2ToS3 x).1 j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ k)).trans hs.le
  exact (sq_le_one_iff_abs_le_one _).1 hk

/-- One real quaternion coordinate of one spatial link. -/
def linkCoordObs (p : S.Edge × Fin 4) : BoundedMeasurableObs (SpatialConfig S) where
  toFun U := (su2ToS3 (U p.1)).1 p.2
  measurable' := (measurable_su2Coord p.2).comp (measurable_pi_apply p.1)
  bounded' := ⟨1, fun _ => abs_su2Coord_le_one _ _⟩

/-- The negative half spatial action `-(β/2) S_sp` as a bounded observable. -/
def negHalfSpatialObs (β : ℝ) : BoundedMeasurableObs (SpatialConfig S) where
  toFun U := -((β / 2) * spatialWilsonAction S U)
  measurable' := ((measurable_spatialWilsonAction S).const_mul (β / 2)).neg
  bounded' := ⟨|β / 2| * (Fintype.card S.Plaq : ℝ), fun U => by
    rw [abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_spatialWilsonAction_le S U) (abs_nonneg _)⟩

/-- Enumeration of the `4 |E|` link coordinates. -/
def coordEquiv : S.Edge × Fin 4 ≃ Fin (Fintype.card (S.Edge × Fin 4)) := Fintype.equivFin _

theorem interSliceKinetic_eq_coordSum (U V : SpatialConfig S) :
    interSliceKinetic S U V =
      ∑ i : Fin (Fintype.card (S.Edge × Fin 4)),
        linkCoordObs S ((coordEquiv S).symm i) U * linkCoordObs S ((coordEquiv S).symm i) V := by
  rw [Equiv.sum_comp (coordEquiv S).symm
    (fun p => linkCoordObs S p U * linkCoordObs S p V)]
  rw [Fintype.sum_prod_type]
  unfold interSliceKinetic
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MathIR.YM.CanonicalSU2Wilson.halfReTr_mul_inv_eq_dot4]
  simp only [MathIR.YM.CanonicalSU2Wilson.dot4, Fin.sum_univ_four]
  rfl

/-- The canonical temporal-gauge Wilson transfer kernel is an Osterwalder–Seiler
Boltzmann kernel with nonnegative cross couplings when `β ≥ 0`. -/
theorem wilsonTransferKernel_eq_boltzmann (β : ℝ) (U V : SpatialConfig S) :
    wilsonTransferKernel S β U V =
      boltzmannKernel (negHalfSpatialObs S β) (fun _ => β)
        (fun i => linkCoordObs S ((coordEquiv S).symm i)) U V := by
  unfold wilsonTransferKernel boltzmannKernel
  rw [← Real.exp_add, ← Real.exp_add, interSliceKinetic_eq_coordSum, Finset.mul_sum]
  congr 1
  simp only [negHalfSpatialObs]
  change (β / 2) * spatialWilsonAction S U + _ + (β / 2) * spatialWilsonAction S V =
    -(-((β / 2) * spatialWilsonAction S U)) - -((β / 2) * spatialWilsonAction S V) + _
  have : ∀ i : Fin (Fintype.card (S.Edge × Fin 4)),
      β * (linkCoordObs S ((coordEquiv S).symm i) U * linkCoordObs S ((coordEquiv S).symm i) V) =
        β * linkCoordObs S ((coordEquiv S).symm i) U * linkCoordObs S ((coordEquiv S).symm i) V :=
    fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => this i]
  ring

/-- **Positivity of the canonical transfer operator** (Lüscher / Osterwalder–Seiler),
kernel-checked on the canonical objects: `0 ≤ ⟨g, T g⟩_{L²(Haar)}` for `β ≥ 0`. -/
theorem transferOp_inner_nonneg {β : ℝ} (hβ : 0 ≤ β) (g : BoundedMeasurableObs (SpatialConfig S)) :
    0 ≤ l2Inner (sliceHaar S) g (transferOp S β g) := by
  unfold transferOp
  rw [l2Inner_kernelOp_eq_osKernelPairing]
  have hRP := osterwalder_seiler_boltzmann_reflection_positive (sliceHaar S)
    (negHalfSpatialObs S β) (fun _ => β) (fun _ => hβ)
    (fun i => linkCoordObs S ((coordEquiv S).symm i))
  have hK : (⇑(wilsonTransferKernelBM S β) : SpatialConfig S → SpatialConfig S → ℝ) =
      boltzmannKernel (negHalfSpatialObs S β) (fun _ => β)
        (fun i => linkCoordObs S ((coordEquiv S).symm i)) := by
    funext U V; exact wilsonTransferKernel_eq_boltzmann S β U V
  rw [hK]
  exact hRP g

/-- Each dressed quaternion monomial contributes a squared moment to the quadratic
form of the actual canonical Wilson transfer on the same slice Haar measure. -/
theorem transferOp_mixedMoment_le_inner {β : ℝ} (hβ : 0 ≤ β)
    (n : Fin (Fintype.card (S.Edge × Fin 4)) → ℕ)
    (g : BoundedMeasurableObs (SpatialConfig S)) :
    (∏ i, β ^ n i / ((n i).factorial : ℝ)) *
      (∫ U, (g U * Real.exp (-negHalfSpatialObs S β U)) *
        ∏ i, (linkCoordObs S ((coordEquiv S).symm i) U) ^ n i ∂(sliceHaar S)) ^ 2 ≤
      l2Inner (sliceHaar S) g (transferOp S β g) := by
  unfold transferOp
  rw [l2Inner_kernelOp_eq_osKernelPairing]
  have hK : (⇑(wilsonTransferKernelBM S β) : SpatialConfig S → SpatialConfig S → ℝ) =
      boltzmannKernel (negHalfSpatialObs S β) (fun _ => β)
        (fun i => linkCoordObs S ((coordEquiv S).symm i)) := by
    funext U V
    exact wilsonTransferKernel_eq_boltzmann S β U V
  rw [hK]
  exact boltzmann_mixedMoment_le_pairing (sliceHaar S) (negHalfSpatialObs S β)
    (fun _ => β) (fun _ => hβ) (fun i => linkCoordObs S ((coordEquiv S).symm i)) n g

/-- Positivity of the normalized transfer operator `T_norm = r₀⁻¹ • T` (`β ≥ 0`), for every
bounded measurable `g`, in particular on the gauge-invariant sector. -/
theorem transferOpNorm_inner_nonneg {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (g : BoundedMeasurableObs (SpatialConfig S)) :
    0 ≤ l2Inner (sliceHaar S) g (transferOpNorm E g) := by
  unfold transferOpNorm
  change 0 ≤ l2Inner (sliceHaar S) g (E.r0⁻¹ • transferOp S β g)
  rw [l2Inner_smul_right]
  exact mul_nonneg (inv_nonneg.mpr E.r0_pos.le) (transferOp_inner_nonneg S hβ g)

end CanonicalPositivity

/-! ### Section E — Doob normalization and the canonical positive contraction -/

section CanonicalDoob

variable {S : SpatialSlice} {β : ℝ}

/-- The vacuum `L²(π)` inner product, `π = ψ₀² · Haar`, as a bilinear form on bounded
observables. -/
def vacuumInnerForm (E : PrincipalEigenpair S β) :
    LinearMap.BilinForm ℝ (BoundedMeasurableObs (SpatialConfig S)) :=
  LinearMap.mk₂ ℝ (l2Inner (groundStateMeasure E))
    (fun f g h => l2Inner_add_left _ f g h) (fun r f g => l2Inner_smul_left _ r f g)
    (fun f g h => l2Inner_add_right _ f g h) (fun r f g => l2Inner_smul_right _ r f g)

@[simp] lemma vacuumInnerForm_apply (E : PrincipalEigenpair S β)
    (f g : BoundedMeasurableObs (SpatialConfig S)) :
    vacuumInnerForm E f g = l2Inner (groundStateMeasure E) f g := rfl

/-- **Doob normalization (exact).**  For `ψ = ψ₀ · f`, the physical transfer Dirichlet form
`⟨ψ, ψ⟩ − ⟨ψ, T_norm ψ⟩` on `L²(Haar)` equals the Doob form `⟨f, f⟩_π − ⟨f, P f⟩_π`.
No constant is lost. -/
theorem doob_dirichlet_eq (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    l2Inner (sliceHaar S) (E.ψ0 * f) (E.ψ0 * f) -
        l2Inner (sliceHaar S) (E.ψ0 * f) (transferOpNorm E (E.ψ0 * f)) =
      l2Inner (groundStateMeasure E) f f -
        l2Inner (groundStateMeasure E) f (doobMarkovOp E f) := by
  rw [doobUnitary_intertwines, doobUnitary_inner, doobUnitary_inner]

/-- The Doob operator is positive in `L²(π)` for `β ≥ 0` (from `transferOp_inner_nonneg`). -/
theorem doobMarkovOp_inner_nonneg (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    0 ≤ l2Inner (groundStateMeasure E) f (doobMarkovOp E f) := by
  rw [← doobUnitary_inner, ← doobUnitary_intertwines]
  unfold transferOpNorm
  change 0 ≤ l2Inner (sliceHaar S) (E.ψ0 * f) (E.r0⁻¹ • transferOp S β (E.ψ0 * f))
  rw [l2Inner_smul_right]
  exact mul_nonneg (inv_nonneg.mpr E.r0_pos.le) (transferOp_inner_nonneg S hβ _)

/-- `‖P f‖²_π ≤ ‖f‖²_π`, from the existing `doobMarkovOp_l2_contraction`. -/
theorem doobMarkovOp_inner_self_le (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    l2Inner (groundStateMeasure E) (doobMarkovOp E f) (doobMarkovOp E f) ≤
      l2Inner (groundStateMeasure E) f f := by
  have h := doobMarkovOp_l2_contraction E f
  rw [l2Inner_self_eq_l2NormSq, l2Inner_self_eq_l2NormSq, ← l2Norm_sq, ← l2Norm_sq]
  exact pow_le_pow_left₀ (l2Norm_nonneg _ _) h 2

/-- **Canonical positive-contraction inequality** `‖P f‖²_π ≤ ⟨f, P f⟩_π` (`β ≥ 0`). -/
theorem doobMarkovOp_sq_le_inner (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    l2Inner (groundStateMeasure E) (doobMarkovOp E f) (doobMarkovOp E f) ≤
      l2Inner (groundStateMeasure E) f (doobMarkovOp E f) :=
  posContraction_sq_le (vacuumInnerForm E) (doobMarkovOp E)
    (fun u v => l2Inner_comm _ u v)
    (fun u => integral_nonneg fun U => mul_self_nonneg (u U))
    (fun u v => (doobMarkovOp_selfAdjoint E u v).symm)
    (fun u => doobMarkovOp_inner_nonneg hβ E u)
    (fun u => doobMarkovOp_inner_self_le E u) f

end CanonicalDoob

/-! ### Section F — the colour-resampling comparator on the infinite-time vacuum -/

section VacuumComparator

variable {S : SpatialSlice} {β : ℝ}

/-- **Explicit premise: three consecutive slices of the infinite-time vacuum chain.**
`Yₘ, Y₀, Y₁` are random slice configurations on a probability space whose one-slice
marginals are `π = ψ₀² · Haar` and whose one- and two-step correlations are those of the
stationary reversible Doob chain `P`.  This is the infinite-time vacuum.  A finite-period
(thermal, cyclic-trace) path law does NOT satisfy these identities in general. The
construction of such a probability space from the canonical kernel is not formalized here. -/
structure VacuumThreeSliceLaw (E : PrincipalEigenpair S β) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Ym Y0 Y1 : Ω → SpatialConfig S) : Prop where
  meas_m : Measurable Ym
  meas_0 : Measurable Y0
  meas_1 : Measurable Y1
  marg_m : ∀ g : BoundedMeasurableObs (SpatialConfig S),
    ∫ ω, g (Ym ω) ∂μ = ∫ U, g U ∂(groundStateMeasure E)
  marg_0 : ∀ g : BoundedMeasurableObs (SpatialConfig S),
    ∫ ω, g (Y0 ω) ∂μ = ∫ U, g U ∂(groundStateMeasure E)
  marg_1 : ∀ g : BoundedMeasurableObs (SpatialConfig S),
    ∫ ω, g (Y1 ω) ∂μ = ∫ U, g U ∂(groundStateMeasure E)
  step_01 : ∀ g h : BoundedMeasurableObs (SpatialConfig S),
    ∫ ω, g (Y0 ω) * h (Y1 ω) ∂μ = l2Inner (groundStateMeasure E) g (doobMarkovOp E h)
  step_0m : ∀ g h : BoundedMeasurableObs (SpatialConfig S),
    ∫ ω, g (Y0 ω) * h (Ym ω) ∂μ = l2Inner (groundStateMeasure E) g (doobMarkovOp E h)
  two_step : ∀ g h : BoundedMeasurableObs (SpatialConfig S),
    ∫ ω, g (Ym ω) * h (Y1 ω) ∂μ =
      l2Inner (groundStateMeasure E) (doobMarkovOp E g) (doobMarkovOp E h)

lemma memLp_two_obs_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (g : BoundedMeasurableObs (SpatialConfig S)) {Y : Ω → SpatialConfig S} (hY : Measurable Y) :
    MemLp (fun ω => g (Y ω)) 2 μ := by
  obtain ⟨M, hM⟩ := g.bounded'
  exact MemLp.of_bound (g.measurable'.comp hY).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hM (Y ω))

lemma integral_obs_sq_of_marg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (E : PrincipalEigenpair S β) (g : BoundedMeasurableObs (SpatialConfig S))
    {Y : Ω → SpatialConfig S}
    (hmarg : ∀ g : BoundedMeasurableObs (SpatialConfig S),
      ∫ ω, g (Y ω) ∂μ = ∫ U, g U ∂(groundStateMeasure E)) :
    ∫ ω, g (Y ω) ^ 2 ∂μ = l2Inner (groundStateMeasure E) g g := by
  have h := hmarg (g * g)
  simp only [BoundedMeasurableObs.coe_mul] at h
  unfold l2Inner
  rw [← h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => sq (g (Y ω)))

/-- **Plain comparator (constant ½, no positivity).**  If `σ(Y₁) ⊆ m`, then
`∫ Var(f(Y₀) | m) ≤ 2 · E_T(f)`, where `E_T(f) = ⟨ψ, (1 − T_norm) ψ⟩`, `ψ = ψ₀ f`. -/
theorem vacuum_condVar_le_two_dirichlet {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    (E : PrincipalEigenpair S β) {Ym Y0 Y1 : Ω → SpatialConfig S}
    (hY : VacuumThreeSliceLaw E μ Ym Y0 Y1) (f : BoundedMeasurableObs (SpatialConfig S))
    (hX1m : StronglyMeasurable[m] (fun ω => f (Y1 ω))) :
    ∫ ω, Var[(fun ω => f (Y0 ω)); μ | m] ω ∂μ ≤
      2 * (l2Inner (sliceHaar S) (E.ψ0 * f) (E.ψ0 * f) -
        l2Inner (sliceHaar S) (E.ψ0 * f) (transferOpNorm E (E.ψ0 * f))) := by
  rw [doob_dirichlet_eq]
  exact condVar_le_two_of_moments hm (memLp_two_obs_comp f hY.meas_0)
    (memLp_two_obs_comp f hY.meas_1) hX1m
    (integral_obs_sq_of_marg E f hY.marg_0) (integral_obs_sq_of_marg E f hY.marg_1)
    (hY.step_01 f f)

/-- **Two-neighbour comparator (constant 2/3), `β ≥ 0`.**  If `σ(Yₘ, Y₁) ⊆ m`, then
`∫ Var(f(Y₀) | m) ≤ (3/2) · E_T(f)`.  With `m = G_S` (the colour-`S` exterior field) and
averaging over colours this is `E_T ≥ (2/3) E_R`. -/
theorem vacuum_condVar_le_three_halves_dirichlet {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ] (hm : m ≤ m₀) (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) {Ym Y0 Y1 : Ω → SpatialConfig S}
    (hY : VacuumThreeSliceLaw E μ Ym Y0 Y1) (f : BoundedMeasurableObs (SpatialConfig S))
    (hXmm : StronglyMeasurable[m] (fun ω => f (Ym ω)))
    (hX1m : StronglyMeasurable[m] (fun ω => f (Y1 ω))) :
    ∫ ω, Var[(fun ω => f (Y0 ω)); μ | m] ω ∂μ ≤
      (3 / 2) * (l2Inner (sliceHaar S) (E.ψ0 * f) (E.ψ0 * f) -
        l2Inner (sliceHaar S) (E.ψ0 * f) (transferOpNorm E (E.ψ0 * f))) := by
  rw [doob_dirichlet_eq]
  exact condVar_le_three_halves_of_moments hm (memLp_two_obs_comp f hY.meas_m)
    (memLp_two_obs_comp f hY.meas_0) (memLp_two_obs_comp f hY.meas_1) hXmm hX1m
    (integral_obs_sq_of_marg E f hY.marg_0) (integral_obs_sq_of_marg E f hY.marg_m)
    (integral_obs_sq_of_marg E f hY.marg_1) (hY.step_01 f f) (hY.step_0m f f)
    (hY.two_step f f) (doobMarkovOp_sq_le_inner hβ E f)

end VacuumComparator

end

end MathIR.YM.ResamplingTransferComparator
#print axioms MathIR.YM.ResamplingTransferComparator.integral_condVar_le_predictor
#print axioms MathIR.YM.ResamplingTransferComparator.bilin_cauchySchwarz
#print axioms MathIR.YM.ResamplingTransferComparator.posContraction_sq_le
#print axioms MathIR.YM.ResamplingTransferComparator.condVar_le_two_of_moments
#print axioms MathIR.YM.ResamplingTransferComparator.condVar_le_three_halves_of_moments
#print axioms MathIR.YM.ResamplingTransferComparator.interSliceKinetic_eq_coordSum
#print axioms MathIR.YM.ResamplingTransferComparator.wilsonTransferKernel_eq_boltzmann
#print axioms MathIR.YM.ResamplingTransferComparator.transferOp_inner_nonneg
#print axioms MathIR.YM.ResamplingTransferComparator.transferOpNorm_inner_nonneg
#print axioms MathIR.YM.ResamplingTransferComparator.doob_dirichlet_eq
#print axioms MathIR.YM.ResamplingTransferComparator.doobMarkovOp_inner_nonneg
#print axioms MathIR.YM.ResamplingTransferComparator.doobMarkovOp_inner_self_le
#print axioms MathIR.YM.ResamplingTransferComparator.doobMarkovOp_sq_le_inner
#print axioms MathIR.YM.ResamplingTransferComparator.vacuum_condVar_le_two_dirichlet
#print axioms MathIR.YM.ResamplingTransferComparator.vacuum_condVar_le_three_halves_dirichlet
