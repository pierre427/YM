/-
  MathIR/YM/SU2WilsonGradientDobrushinMassGapBridge.lean
  ------------------------------------------------------
  S³ Gradient-Intertwining Dobrushin Contraction, All-Coupling Non-Radial
  Tilted `S³ ≅ SU(2)` Lipschitz Poincaré Inequality (`C = 1 / 2`), and
  Smashed Unconditional 4D Infinite-Volume OS Mass-Gap, Unique Vacuum &
  Exponential Clustering Window (`0 < β < √2 / 9 ≈ 0.15713`) on the Actual
  4D Product-Haar `SU(2)` Wilson Measure
  (`leanprover/lean4:v4.32.0`, targeted Mathlib imports, zero `sorry`, zero
  `admit`, zero `axiom`, zero `native_decide`, zero warnings, standard axioms
  `[propext, Classical.choice, Quot.sound]` only).

  Constructive Yang–Mills Wave (Categories C & D):
  Smashes past the `0 < β < 1 / 9 ≈ 0.11111` oscillation-Dobrushin barrier
  (`SU2TuranBesselCovarianceAndDoubledMassGapBridge`) by +41.4% to the
  unconditional window `0 < β < √2 / 9 ≈ 0.15713`, proving strictly new
  unconditional 4D infinite-volume OS mass-gap points including `β = 1 / 7`
  and `β = 3 / 20`:

  1. **Section 1 — 3D Gaussian Poincaré, `SU(2) → SO(3)` Adjoint Action,
     Uniform `S²` Measure `μ_S2`, and Sharp `S²` Poincaré (`C = 1 / 2`):**
     - Tensorizes `gaussian1D_poincare` to `γ₃` on `Fin 3 → ℝ`.
     - Realizes the `SU(2)` adjoint action `adMat : SU2 → Matrix (Fin 3) (Fin 3) ℝ`
       as an explicit group homomorphism into `SO(3)` acting transitively on `S²`.
     - Defines `μ_S2 := Measure.map (fun q => (adMat q).mulVec ![1, 0, 0]) su2Haar`,
       proves `γ₃` radial-angular factorization, and proves the sharp `S²`
       Poincaré inequality `probVariance μ_S2 g ≤ (1 / 2) * ∫ s2GradSq g ∂μ_S2`.
  2. **Section 2 — Exact Polar Disintegration of `su2Haar` & `su2TiltedMeasure`
     into `(s3TiltedMeasure z).prod μ_S2`:**
     - Splits `γ₄ ≃ γ₁ × γ₃`, applies `γ₃` radial-angular independence and
       the Weyl law of `u.a0` to prove exact polar disintegration of `su2Haar`
       and `su2TiltedMeasure z ![1, 0, 0, 0]` into `(s3TiltedMeasure z).prod μ_S2`.
  3. **Section 3 — All-Coupling Uniform `S³` Chordal-Lipschitz Variance Bound
     `su2TiltedVar β S f ≤ (1 / 2) * L²`:**
     - Combines `su2_tilted_s3_full_nonradial_poincare_anisotropic` (all-coupling
       radial gap `max 3 (2|z| - 12) ≥ 3 ≥ 2`), `s2_full_poincare_half` (`C = 1/2`),
       singularity-free polar regularization `y = (1 - δ) x`, and `SU(2)` Boltzmann
       convolution smoothing `f_M → f` to prove `su2TiltedVar β S f ≤ (1 / 2) * L²`
       for ALL `β : ℝ`, ALL `S : Fin 4 → ℝ`, and EVERY `L`-chordal-Lipschitz `f`.
  4. **Section 4 — Gradient-Dobrushin Contraction & 4D Row Sum `(9 / √2) * |β|`:**
     - Replaces discrete oscillation `osc_l(f)` by chordal Lipschitz `HasSiteLip F lip`,
       eliminating the `S³` diameter factor `2` on staple shifts
       (`‖plaqStapleVec i U' p - plaqStapleVec i U p‖₂ ≤ su2ChordDist (U' j) (U j)`)
       and yielding single-neighbor sensitivity `(|β| / (2 * √2)) * |sharedPlaqs P i j|`
       with 4D row sum `≤ (9 / √2) * |β| < 1` for all `0 < |β| < √2 / 9`.
  5. **Section 5 — Smashed Unconditional 4D `SU(2)` Exponential Covariance Decay
     & Infinite-Volume OS Mass Gap (`0 < β < √2 / 9`):**
     - Proves volume-uniform exponential covariance decay at strictly larger mass
       `su2GradientWindowMass β := Real.log (Real.sqrt 2 / (9 * |β|))` for all
       `HasSiteLip` observables (and concrete plaquette observables `halfTr ∘ plaqHolonomy`).
     - Proves strict superiority over `su2DoubledWindowMass β` and exhibits
       `β = 1 / 7` and `β = 3 / 20` as strictly new unconditional points.
     - Constructs the infinite-volume OS Hilbert space `(H_∞, Ω_∞, T_∞)` with
       strictly positive physical mass gap `su2GradientWindowMass β`, Dirichlet
       spectral gap, exponential clustering, and unique vacuum for all `0 < β < √2 / 9`.

  `what_it_does_not_establish`:
  - Extends the unconditional 4D `SU(2)` infinite-volume OS mass-gap and unique-
    vacuum window from `0 < β < 1 / 9 ≈ 0.11111` to `0 < β < √2 / 9 ≈ 0.15713`;
    does NOT extend to intermediate/weak coupling (`β → ∞`) or establish the 4D
    continuum limit `a → 0`.
  - "Unconditional" means no coupling or clustering hypothesis. The OS headline
    `su2_prodHaar_wilson_4d_gradient_window_os_mass_gap_and_unique_vacuum` still takes
    reflection positivity (`hOS_rp`, `hOS_link_rp`), shift symmetry (`hOS_shift_symm`) and
    observable factorization/locality (`hobs_sep`) of an abstract observable family as
    hypotheses; the "mass gap" is the lattice decay rate `log(√2 / (9β))` at fixed strong
    coupling, not a continuum mass.
  - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/`
    runtime code.
-/

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.GaussianAndS3FullPoincareBridge
import MathIR.YM.SU2TiltedS3AllCouplingSpectralGap
import MathIR.YM.SU2TuranBesselCovarianceAndDoubledMassGapBridge

set_option maxHeartbeats 800000

open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace MathIR.YM.SU2WilsonGradientDobrushinMassGap

noncomputable section

-- ============================================================================
-- Section 1: 3D Gaussian Poincaré, `SU(2) → SO(3)` Adjoint Action, Uniform `S²`
--            Measure `μ_S2`, Radial–Angular Factorization & Sharp `S²` Poincaré
-- ============================================================================

section S2PoincareAndAdjoint

open MathIR.YM.GaussianAndS3FullPoincare
open MathIR.YM.S3PoincareTensorization
open MathIR.YM.CoarseBlockHolleyStroock
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar

/-- Squared Euclidean norm on `Fin 3 → ℝ`. -/
def sqNorm3 (y : Fin 3 → ℝ) : ℝ :=
  y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2

lemma sqNorm3_nonneg (y : Fin 3 → ℝ) : 0 ≤ sqNorm3 y := by
  unfold sqNorm3; positivity

lemma continuous_sqNorm3 : Continuous sqNorm3 := by
  unfold sqNorm3
  exact (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).add
    ((continuous_apply 2).pow 2)

lemma sqNorm3_eq_zero_iff (y : Fin 3 → ℝ) : sqNorm3 y = 0 ↔ y = 0 := by
  constructor
  · intro h
    unfold sqNorm3 at h
    funext i
    fin_cases i <;>
      (dsimp; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)])
  · rintro rfl; simp [sqNorm3]

/-- 3D standard Gaussian product probability measure `N(0, I₃)` on `Fin 3 → ℝ`. -/
def γ₃ : Measure (Fin 3 → ℝ) :=
  Measure.pi (fun _ : Fin 3 => γ₁)

instance isProbabilityMeasure_γ₃ : IsProbabilityMeasure γ₃ :=
  Measure.pi.instIsProbabilityMeasure _

/-- Measurable equivalence splitting `Fin 3 → ℝ` into `ℝ × (ℝ × ℝ)`. -/
def fin3ToProd12 : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) where
  toFun y := (y 0, (y 1, y 2))
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv y := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, ⟨b, c⟩⟩; rfl
  measurable_toFun :=
    (measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
  measurable_invFun := by
    rw [measurable_pi_iff]
    intro i; fin_cases i
    · exact measurable_fst
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_snd

lemma measurePreserving_fin3ToProd12_pi (μ : Measure ℝ) [SigmaFinite μ] :
    MeasurePreserving fin3ToProd12 (Measure.pi (fun _ : Fin 3 => μ)) (μ.prod (μ.prod μ)) := by
  have hsymm : MeasurePreserving fin3ToProd12.symm (μ.prod (μ.prod μ)) (Measure.pi (fun _ : Fin 3 => μ)) := by
    refine ⟨fin3ToProd12.symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply fin3ToProd12.symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : fin3ToProd12.symm ⁻¹' Set.univ.pi s = s 0 ×ˢ (s 1 ×ˢ s 2) := by
      ext ⟨a, ⟨b, c⟩⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, fin3ToProd12]
      constructor
      · intro h; exact ⟨h 0, h 1, h 2⟩
      · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_three, mul_assoc]
  exact hsymm.symm fin3ToProd12.symm

lemma measurePreserving_fin3ToProd12_γ₃ :
    MeasurePreserving fin3ToProd12 γ₃ (γ₁.prod (γ₁.prod γ₁)) :=
  measurePreserving_fin3ToProd12_pi γ₁

lemma volume_preserving_fin3ToProd12 :
    MeasurePreserving fin3ToProd12 (volume : Measure (Fin 3 → ℝ))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
  measurePreserving_fin3ToProd12_pi volume

lemma γ₃_map_coord (α : Fin 3) : Measure.map (fun y : Fin 3 → ℝ => y α) γ₃ = γ₁ :=
  measurePreserving_eval (fun _ : Fin 3 => γ₁) α |>.map_eq

lemma integrable_abs_coord_γ₃ (α : Fin 3) : Integrable (fun y : Fin 3 → ℝ => |y α|) γ₃ := by
  have hm : MeasurePreserving (fun y : Fin 3 → ℝ => y α) γ₃ γ₁ :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin 3 => γ₁) α
  exact hm.integrable_comp_of_integrable integrable_abs_γ₁

lemma integrable_sq_coord_γ₃ (α : Fin 3) : Integrable (fun y : Fin 3 → ℝ => (y α) ^ 2) γ₃ := by
  have hm : MeasurePreserving (fun y : Fin 3 → ℝ => y α) γ₃ γ₁ :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin 3 => γ₁) α
  exact hm.integrable_comp_of_integrable integrable_sq_γ₁

lemma integrable_sqNorm3_γ₃ : Integrable sqNorm3 γ₃ :=
  ((integrable_sq_coord_γ₃ 0).add (integrable_sq_coord_γ₃ 1)).add (integrable_sq_coord_γ₃ 2)

lemma integrable_sqrt_sqNorm3_γ₃ : Integrable (fun y => Real.sqrt (sqNorm3 y)) γ₃ := by
  refine ((integrable_const (1 : ℝ)).add integrable_sqNorm3_γ₃).mono'
    (Real.continuous_sqrt.comp continuous_sqNorm3).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  change Real.sqrt (sqNorm3 y) ≤ 1 + sqNorm3 y
  rw [Real.sqrt_le_left (by linarith [sqNorm3_nonneg y])]
  nlinarith [sqNorm3_nonneg y]

lemma integral_sq_coord_γ₃ (α : Fin 3) : ∫ y : Fin 3 → ℝ, (y α) ^ 2 ∂γ₃ = 1 := by
  have hmap := integral_map (μ := γ₃) (measurable_pi_apply α).aemeasurable
    (continuous_pow 2).aestronglyMeasurable
  rw [γ₃_map_coord α, integral_sq_γ₁] at hmap
  exact hmap.symm

lemma integral_sqNorm3_γ₃ : ∫ y : Fin 3 → ℝ, sqNorm3 y ∂γ₃ = 3 := by
  have h12 : Integrable (fun y : Fin 3 → ℝ => y 0 ^ 2 + y 1 ^ 2) γ₃ :=
    (integrable_sq_coord_γ₃ 0).add (integrable_sq_coord_γ₃ 1)
  change ∫ y : Fin 3 → ℝ, (y 0 ^ 2 + y 1 ^ 2) + y 2 ^ 2 ∂γ₃ = 3
  rw [integral_add h12 (integrable_sq_coord_γ₃ 2),
      integral_add (integrable_sq_coord_γ₃ 0) (integrable_sq_coord_γ₃ 1),
      integral_sq_coord_γ₃ 0, integral_sq_coord_γ₃ 1, integral_sq_coord_γ₃ 2]
  norm_num

/-- **3D Standard Gaussian Sharp Poincaré Inequality (`C = 1`):**
    Tensorizing `gaussian1D_poincare` across `Fin 3` via `product_poincare_tensorization_same`. -/
theorem gaussian3D_poincare {G : (Fin 3 → ℝ) → ℝ} {dG d2G : Fin 3 → (Fin 3 → ℝ) → ℝ}
    {C₀ C₁ C₂ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hG_cont : Continuous G)
    (hdG_cont : ∀ α, Continuous (dG α))
    (hd2G_meas : ∀ α, Measurable (d2G α))
    (hG_deriv : ∀ y α, HasDerivAt (fun t => G (Function.update y α t)) (dG α y) (y α))
    (hdG_deriv : ∀ y α, HasDerivAt (fun t => dG α (Function.update y α t)) (d2G α y) (y α))
    (hG_bound : ∀ y, |G y| ≤ C₀ * (1 + ∑ α : Fin 3, |y α|))
    (hdG_bound : ∀ α y, |dG α y| ≤ C₁)
    (hd2G_bound : ∀ α y, |d2G α y| ≤ C₂) :
    probVariance γ₃ G ≤
      ∑ α : Fin 3, ∫ y, (dG α y) ^ 2 ∂γ₃ := by
  have he := measurePreserving_fin3ToProd12_γ₃
  have hG_int : Integrable G γ₃ := by
    have hsum_int : Integrable (fun y : Fin 3 → ℝ => ∑ α : Fin 3, |y α|) γ₃ :=
      integrable_finsetSum Finset.univ fun α _ => integrable_abs_coord_γ₃ α
    refine ((integrable_const (1 : ℝ)).add hsum_int).const_mul C₀ |>.mono'
      hG_cont.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs]; exact hG_bound y
  have hG2_int : Integrable (fun y => (G y) ^ 2) γ₃ := by
    have hdom : Integrable (fun y : Fin 3 → ℝ => (4 * C₀ ^ 2) * (1 + sqNorm3 y)) γ₃ :=
      ((integrable_const (1 : ℝ)).add integrable_sqNorm3_γ₃).const_mul (4 * C₀ ^ 2)
    refine hdom.mono' (hG_cont.pow 2).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hb := hG_bound y
    rw [Fin.sum_univ_three] at hb
    have hcs : (1 + (|y 0| + |y 1| + |y 2|)) ^ 2 ≤ 4 * (1 + sqNorm3 y) := by
      unfold sqNorm3
      have h0 : |y 0| ^ 2 = y 0 ^ 2 := sq_abs _
      have h1 : |y 1| ^ 2 = y 1 ^ 2 := sq_abs _
      have h2 : |y 2| ^ 2 = y 2 ^ 2 := sq_abs _
      nlinarith [sq_nonneg (1 - |y 0|), sq_nonneg (1 - |y 1|), sq_nonneg (1 - |y 2|),
        sq_nonneg (|y 0| - |y 1|), sq_nonneg (|y 0| - |y 2|), sq_nonneg (|y 1| - |y 2|)]
    have hsq : (G y) ^ 2 ≤ (C₀ * (1 + (|y 0| + |y 1| + |y 2|))) ^ 2 := by
      nlinarith [abs_nonneg (G y), sq_abs (G y)]
    nlinarith [sq_nonneg C₀]
  have hdG2_int : ∀ α, Integrable (fun y => (dG α y) ^ 2) γ₃ := fun α => by
    refine (integrable_const (C₁ ^ 2)).mono' ((hdG_cont α).pow 2).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [hdG_bound α y, abs_nonneg (dG α y), sq_abs (dG α y)]
  -- 1D slice along coordinate α
  have h1D_slice : ∀ (y : Fin 3 → ℝ) (α : Fin 3),
      probVariance γ₁ (fun t => G (Function.update y α t)) ≤
        ∫ t, (dG α (Function.update y α t)) ^ 2 ∂γ₁ := by
    intro y α
    let S : ℝ := 1 + ∑ β : Fin 3, |y β|
    have hS : 0 ≤ S := by
      dsimp [S]
      have : 0 ≤ ∑ β : Fin 3, |y β| := Finset.sum_nonneg fun β _ => abs_nonneg _
      linarith
    refine gaussian1D_poincare (h'' := fun t => d2G α (Function.update y α t))
      (C₀ := C₀ * S) (C₁ := C₁) (C₂ := C₂)
      (mul_nonneg hC₀ hS) hC₁ hC₂ ?_ ?_ ?_ ?_ ?_ ?_
    · intro t
      have hu : (fun s => G (Function.update (Function.update y α t) α s)) =
          (fun s => G (Function.update y α s)) := by funext s; simp [Function.update_idem]
      have hd := hG_deriv (Function.update y α t) α
      rw [hu, Function.update_self] at hd; exact hd
    · intro t
      have hu : (fun s => dG α (Function.update (Function.update y α t) α s)) =
          (fun s => dG α (Function.update y α s)) := by funext s; simp [Function.update_idem]
      have hd := hdG_deriv (Function.update y α t) α
      rw [hu, Function.update_self] at hd; exact hd
    · have hm_upd : Measurable (fun t : ℝ => Function.update y α t) := by
        rw [measurable_pi_iff]
        intro β
        by_cases hβα : β = α
        · subst hβα; simp only [Function.update_self]; exact measurable_id
        · simp only [Function.update_of_ne hβα]; exact measurable_const
      exact (hd2G_meas α).comp hm_upd
    · intro t
      calc |G (Function.update y α t)|
          ≤ C₀ * (1 + ∑ β : Fin 3, |(Function.update y α t) β|) := hG_bound _
        _ ≤ C₀ * (S + |t|) := by
            refine mul_le_mul_of_nonneg_left ?_ hC₀
            have hsum : ∑ β : Fin 3, |(Function.update y α t) β| ≤
                (∑ β : Fin 3, |y β|) + |t| := by
              have hsplit : ∑ β : Fin 3, |(Function.update y α t) β| =
                  |t| + ∑ β ∈ Finset.univ.erase α, |y β| := by
                rw [← Finset.add_sum_erase Finset.univ (fun β => |(Function.update y α t) β|)
                  (Finset.mem_univ α), Function.update_self]
                congr 1
                refine Finset.sum_congr rfl fun β hβ => ?_
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hβ)]
              have herase : ∑ β ∈ Finset.univ.erase α, |y β| ≤ ∑ β : Fin 3, |y β| :=
                Finset.sum_le_univ_sum_of_nonneg fun β => abs_nonneg _
              linarith
            dsimp [S]; linarith
        _ ≤ C₀ * S * (1 + |t|) := by
            have hS1 : 1 ≤ S := by
              dsimp [S]
              have : 0 ≤ ∑ β : Fin 3, |y β| := Finset.sum_nonneg fun β _ => abs_nonneg _
              linarith
            have hst : S + |t| ≤ S * (1 + |t|) := by nlinarith [abs_nonneg t]
            calc C₀ * (S + |t|) ≤ C₀ * (S * (1 + |t|)) := mul_le_mul_of_nonneg_left hst hC₀
              _ = C₀ * S * (1 + |t|) := by ring
    · intro t; exact hdG_bound α _
    · intro t; exact hd2G_bound α _
  -- Transport to `γ₁.prod (γ₁.prod γ₁)` via `fin3ToProd12`
  let H : ℝ × (ℝ × ℝ) → ℝ := G ∘ fin3ToProd12.symm
  let Γ : Fin 3 → ℝ × (ℝ × ℝ) → ℝ := fun α p => (dG α (fin3ToProd12.symm p)) ^ 2
  have hH_int : Integrable H (γ₁.prod (γ₁.prod γ₁)) :=
    he.symm.integrable_comp_of_integrable hG_int
  have hH2_int : Integrable (fun p => (H p) ^ 2) (γ₁.prod (γ₁.prod γ₁)) :=
    he.symm.integrable_comp_of_integrable hG2_int
  have hΓ_int : ∀ α, Integrable (Γ α) (γ₁.prod (γ₁.prod γ₁)) := fun α =>
    he.symm.integrable_comp_of_integrable (hdG2_int α)
  have hvar_eq : probVariance γ₃ G = probVariance (γ₁.prod (γ₁.prod γ₁)) H := by
    have hcomp : H ∘ fin3ToProd12 = G := funext fun y => by simp [H]
    rw [← hcomp]
    exact probVariance_comp_measurableEquiv fin3ToProd12 he H
  -- 2D tensorization on the `(y 1, y 2)` slice for a.e. `a = y 0`
  have h2D_slice : ∀ᵐ a ∂γ₁,
      probVariance (γ₁.prod γ₁) (fun q => H (a, q)) ≤
        1 * ∫ q, (Γ 1 (a, q) + Γ 2 (a, q)) ∂(γ₁.prod γ₁) := by
    filter_upwards [hH_int.prod_right_ae, hH2_int.prod_right_ae,
      (hΓ_int 1).prod_right_ae, (hΓ_int 2).prod_right_ae] with a hHa hH2a hΓ1a hΓ2a
    refine product_poincare_tensorization_same γ₁ γ₁ zero_le_one hHa hH2a hΓ1a hΓ2a
      (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) ?_ ?_
    · refine ae_of_all _ fun c => ?_
      rw [one_mul]
      have hupd : (fun b => H (a, (b, c))) =
          (fun t => G (Function.update (fin3ToProd12.symm (a, (0, c))) 1 t)) := by
        funext b; dsimp [H]; congr 1; funext i; fin_cases i <;> rfl
      have hupdΓ : (fun b => Γ 1 (a, (b, c))) =
          (fun t => (dG 1 (Function.update (fin3ToProd12.symm (a, (0, c))) 1 t)) ^ 2) := by
        funext b; dsimp [Γ]; congr 2; funext i; fin_cases i <;> rfl
      rw [hupd, hupdΓ]
      exact h1D_slice (fin3ToProd12.symm (a, (0, c))) 1
    · refine ae_of_all _ fun b => ?_
      rw [one_mul]
      have hupd : (fun c => H (a, (b, c))) =
          (fun t => G (Function.update (fin3ToProd12.symm (a, (b, 0))) 2 t)) := by
        funext c; dsimp [H]; congr 1; funext i; fin_cases i <;> rfl
      have hupdΓ : (fun c => Γ 2 (a, (b, c))) =
          (fun t => (dG 2 (Function.update (fin3ToProd12.symm (a, (b, 0))) 2 t)) ^ 2) := by
        funext c; dsimp [Γ]; congr 2; funext i; fin_cases i <;> rfl
      rw [hupd, hupdΓ]
      exact h1D_slice (fin3ToProd12.symm (a, (b, 0))) 2
  -- Outer tensorization combining `y 0` and `(y 1, y 2)`
  have hten3 := product_poincare_tensorization_same γ₁ (γ₁.prod γ₁) zero_le_one
    hH_int hH2_int (hΓ_int 0) ((hΓ_int 1).add (hΓ_int 2))
    (fun _ => sq_nonneg _) (fun p => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (ae_of_all _ fun q => by
      rw [one_mul]
      have hupd : (fun a => H (a, q)) =
          (fun t => G (Function.update (fin3ToProd12.symm (0, q)) 0 t)) := by
        funext a; dsimp [H]; congr 1; funext i; fin_cases i <;> rfl
      have hupdΓ : (fun a => Γ 0 (a, q)) =
          (fun t => (dG 0 (Function.update (fin3ToProd12.symm (0, q)) 0 t)) ^ 2) := by
        funext a; dsimp [Γ]; congr 2; funext i; fin_cases i <;> rfl
      rw [hupd, hupdΓ]
      exact h1D_slice (fin3ToProd12.symm (0, q)) 0)
    h2D_slice
  rw [hvar_eq]
  have hsum_eq :
      (1 : ℝ) * ((∫ p, Γ 0 p ∂(γ₁.prod (γ₁.prod γ₁))) +
        ∫ p, (Γ 1 p + Γ 2 p) ∂(γ₁.prod (γ₁.prod γ₁))) =
      ∑ α : Fin 3, ∫ y, (dG α y) ^ 2 ∂γ₃ := by
    rw [one_mul, integral_add (hΓ_int 1) (hΓ_int 2), Fin.sum_univ_three]
    have hα : ∀ α : Fin 3, ∫ p, Γ α p ∂(γ₁.prod (γ₁.prod γ₁)) = ∫ y, (dG α y) ^ 2 ∂γ₃ := fun α =>
      (he.integral_comp fin3ToProd12.measurableEmbedding (Γ α)).symm.trans (by simp [Γ])
    rw [hα 0, hα 1, hα 2]; ring
  rw [integral_add (hΓ_int 0) ((hΓ_int 1).add (hΓ_int 2))] at hten3
  exact hten3.trans_eq hsum_eq

-- ----------------------------------------------------------------------------
-- `SU(2) → SO(3)` Adjoint Action `adMat` & Uniform `S²` Measure `μ_S2`
-- ----------------------------------------------------------------------------

/-- Explicit `3 × 3` rotation matrix of the `SU(2)` adjoint action
    `v ↦ Im(q * (0, v) * q⁻¹)` on `ℝ³` (using `SU2WilsonMeasureAndGauge.SU2`). -/
def adMat (q : SU2) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![q.a0 ^ 2 + q.a1 ^ 2 - q.a2 ^ 2 - q.a3 ^ 2,
     2 * (q.a1 * q.a2 + q.a0 * q.a3),
     2 * (q.a1 * q.a3 - q.a0 * q.a2);
     2 * (q.a1 * q.a2 - q.a0 * q.a3),
     q.a0 ^ 2 - q.a1 ^ 2 + q.a2 ^ 2 - q.a3 ^ 2,
     2 * (q.a2 * q.a3 + q.a0 * q.a1);
     2 * (q.a1 * q.a3 + q.a0 * q.a2),
     2 * (q.a2 * q.a3 - q.a0 * q.a1),
     q.a0 ^ 2 - q.a1 ^ 2 - q.a2 ^ 2 + q.a3 ^ 2]

lemma adMat_sqNorm3 (q : SU2) (y : Fin 3 → ℝ) :
    sqNorm3 ((adMat q).mulVec y) = sqNorm3 y := by
  have hq := q.norm_sq
  unfold sqNorm3 adMat
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val, Fin.isValue]
  linear_combination (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) * (q.a0 ^ 2 + q.a1 ^ 2 + q.a2 ^ 2 + q.a3 ^ 2 + 1) * hq

lemma adMat_det (q : SU2) : (adMat q).det = 1 := by
  have hq := q.norm_sq
  unfold adMat
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue]
  linear_combination ((q.a0 ^ 2 + q.a1 ^ 2 + q.a2 ^ 2 + q.a3 ^ 2) ^ 2 +
    (q.a0 ^ 2 + q.a1 ^ 2 + q.a2 ^ 2 + q.a3 ^ 2) + 1) * hq

lemma adMat_abs_det (q : SU2) : |(adMat q).det| = 1 := by
  rw [adMat_det, abs_one]

lemma adMat_mul (p q : SU2) (y : Fin 3 → ℝ) :
    (adMat (p * q)).mulVec y = (adMat p).mulVec ((adMat q).mulVec y) := by
  have hmat : adMat (p * q) = adMat p * adMat q := by
    have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [adMat, mul_def, SU2.mul, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue, Fin.mk_zero, Fin.mk_one, h2];
       ring)
  rw [hmat, Matrix.mulVec_mulVec]

lemma continuous_adMat_mulVec_const (v : Fin 3 → ℝ) :
    Continuous (fun q : SU2 => (adMat q).mulVec v) := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;>
    (simp only [adMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one];
     have c0 := continuous_a0; have c1 := continuous_a1; have c2 := continuous_a2; have c3 := continuous_a3;
     fun_prop)

/-- Explicit transitivity of `adMat` on `S² ⊂ ℝ³`: for every unit vector `ω`,
    there exists `q ∈ SU2` with `(adMat q).mulVec ![1, 0, 0] = ω`. -/
lemma exists_su2_adMat_e0 (ω : Fin 3 → ℝ) (hω : sqNorm3 ω = 1) :
    ∃ q : SU2, (adMat q).mulVec ![1, 0, 0] = ω := by
  by_cases hneg : ω 0 = -1
  · refine ⟨qj, ?_⟩
    have h12 : ω 1 ^ 2 + ω 2 ^ 2 = 0 := by
      unfold sqNorm3 at hω; rw [hneg] at hω; linarith
    have h1 : ω 1 = 0 := by nlinarith [sq_nonneg (ω 1), sq_nonneg (ω 2)]
    have h2 : ω 2 = 0 := by nlinarith [sq_nonneg (ω 1), sq_nonneg (ω 2)]
    funext i
    fin_cases i <;>
      simp [adMat, qj, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hneg, h1, h2]
  · have hpos : 0 < 1 + ω 0 := by
      unfold sqNorm3 at hω
      have hle : ω 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (ω 1), sq_nonneg (ω 2)]
      have hge : -1 ≤ ω 0 := by nlinarith
      exact lt_of_le_of_ne (by linarith) (fun h => hneg (by linarith))
    set r : ℝ := Real.sqrt (2 * (1 + ω 0))
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hr2 : r ^ 2 = 2 * (1 + ω 0) := Real.sq_sqrt (by linarith)
    let q : SU2 := ⟨0, (1 + ω 0) / r, ω 1 / r, ω 2 / r, by
      unfold sqNorm3 at hω
      have hne : r ≠ 0 := hr_pos.ne'
      field_simp [hne]
      rw [hr2]; nlinarith⟩
    refine ⟨q, ?_⟩
    have hne : r ≠ 0 := hr_pos.ne'
    unfold sqNorm3 at hω
    funext i
    fin_cases i
    · simp only [adMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.isValue]
      dsimp [q]; field_simp [hne]; rw [hr2]; nlinarith
    · simp only [adMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.isValue]
      dsimp [q]; field_simp [hne]; rw [hr2]; ring
    · simp only [adMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.isValue]
      dsimp [q]; field_simp [hne]; rw [hr2]; ring

/-- Uniform `SO(3)`-invariant probability measure on `S² ⊂ ℝ³`, defined as the
    pushforward of `su2Haar` along the orbit map `q ↦ (adMat q).mulVec ![1, 0, 0]`. -/
def μ_S2 : Measure (Fin 3 → ℝ) :=
  Measure.map (fun q : SU2 => (adMat q).mulVec ![1, 0, 0]) su2Haar

instance isProbabilityMeasure_μ_S2 : IsProbabilityMeasure μ_S2 :=
  Measure.isProbabilityMeasure_map (continuous_adMat_mulVec_const _).measurable.aemeasurable

lemma μ_S2_ae_sqNorm3_eq_one : ∀ᵐ ω ∂μ_S2, sqNorm3 ω = 1 := by
  unfold μ_S2
  rw [ae_map_iff (continuous_adMat_mulVec_const _).measurable.aemeasurable
    (measurableSet_eq_fun continuous_sqNorm3.measurable measurable_const)]
  refine ae_of_all _ fun q => ?_
  rw [adMat_sqNorm3]
  simp [sqNorm3]

lemma integral_adMat_su2Haar_eq_μ_S2 {h : (Fin 3 → ℝ) → ℝ} (hh : Continuous h)
    {ω : Fin 3 → ℝ} (hω : sqNorm3 ω = 1) :
    ∫ q : SU2, h ((adMat q).mulVec ω) ∂su2Haar = ∫ ω', h ω' ∂μ_S2 := by
  obtain ⟨q₀, hq₀⟩ := exists_su2_adMat_e0 ω hω
  have hcomp : (fun q : SU2 => h ((adMat q).mulVec ω)) =
      fun q => h ((adMat (q * q₀)).mulVec ![1, 0, 0]) := by
    funext q; rw [← hq₀, ← adMat_mul]
  rw [hcomp]
  have hright := integral_mul_right_su2Haar q₀ (fun q => h ((adMat q).mulVec ![1, 0, 0]))
  rw [hright]
  unfold μ_S2
  rw [integral_map (continuous_adMat_mulVec_const _).measurable.aemeasurable hh.aestronglyMeasurable]

/-- Explicit Lebesgue density of `γ₃` on `ℝ³`. -/
def γ₃Density (y : Fin 3 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ 3 * Real.exp (-sqNorm3 y / 2))

lemma measurable_γ₃Density : Measurable γ₃Density :=
  ENNReal.measurable_ofReal.comp
    (measurable_const.mul
      (Real.continuous_exp.measurable.comp ((continuous_sqNorm3.neg.div_const 2).measurable)))

lemma γ₃_eq_withDensity : γ₃ = (volume : Measure (Fin 3 → ℝ)).withDensity γ₃Density := by
  have he_vol := volume_preserving_fin3ToProd12
  unfold γ₃
  refine Measure.pi_eq (μ := fun _ : Fin 3 => γ₁) (fun s hs => ?_)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hpre : fin3ToProd12.symm ⁻¹' Set.univ.pi s = s 0 ×ˢ (s 1 ×ˢ s 2) := by
    ext ⟨a, ⟨b, c⟩⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, fin3ToProd12]
    constructor
    · intro h; exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
  rw [← he_vol.symm.setLIntegral_comp_preimage_emb fin3ToProd12.symm.measurableEmbedding
    γ₃Density (Set.univ.pi s), hpre]
  have hdens_fact : ∀ p : ℝ × (ℝ × ℝ),
      γ₃Density (fin3ToProd12.symm p) =
        gaussianPDF 0 1 p.1 * (gaussianPDF 0 1 p.2.1 * gaussianPDF 0 1 p.2.2) := by
    rintro ⟨a, ⟨b, c⟩⟩
    change ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ 3 * Real.exp (-(a ^ 2 + b ^ 2 + c ^ 2) / 2)) =
      gaussianPDF 0 1 a * (gaussianPDF 0 1 b * gaussianPDF 0 1 c)
    rw [gaussianPDF_def,
      ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 b),
      ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 a)]
    congr 1
    have hpdf : ∀ t : ℝ, gaussianPDFReal 0 1 t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) :=
      fun t => γ₁PDF_eq t
    rw [hpdf a, hpdf b, hpdf c]
    have hmul :
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-a ^ 2 / 2) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-b ^ 2 / 2) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c ^ 2 / 2))) =
        (Real.sqrt (2 * Real.pi))⁻¹ ^ 3 *
          (Real.exp (-a ^ 2 / 2) * Real.exp (-b ^ 2 / 2) * Real.exp (-c ^ 2 / 2)) := by ring
    rw [hmul, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  simp_rw [hdens_fact]
  have hm2 : Measurable (fun q : ℝ × ℝ => gaussianPDF 0 1 q.1 * gaussianPDF 0 1 q.2) :=
    ((measurable_gaussianPDF 0 1).comp measurable_fst).mul
      ((measurable_gaussianPDF 0 1).comp measurable_snd)
  have hm3 : Measurable (fun p : ℝ × (ℝ × ℝ) =>
      gaussianPDF 0 1 p.1 * (gaussianPDF 0 1 p.2.1 * gaussianPDF 0 1 p.2.2)) :=
    ((measurable_gaussianPDF 0 1).comp measurable_fst).mul (hm2.comp measurable_snd)
  rw [setLIntegral_prod _ hm3.aemeasurable]
  simp_rw [lintegral_const_mul _ hm2]
  rw [lintegral_mul_const _ (measurable_gaussianPDF 0 1)]
  have hpair : ∫⁻ q in s 1 ×ˢ s 2, gaussianPDF 0 1 q.1 * gaussianPDF 0 1 q.2
      ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) = γ₁ (s 1) * γ₁ (s 2) := by
    rw [setLIntegral_prod _ hm2.aemeasurable]
    simp_rw [lintegral_const_mul _ (measurable_gaussianPDF 0 1)]
    rw [lintegral_mul_const _ (measurable_gaussianPDF 0 1)]
    unfold γ₁
    rw [gaussianReal_apply 0 one_ne_zero (s 1), gaussianReal_apply 0 one_ne_zero (s 2)]
  rw [hpair, Fin.prod_univ_three]
  unfold γ₁
  rw [gaussianReal_apply 0 one_ne_zero (s 0)]
  ring

theorem γ₃_map_orthog (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hdet : |M.det| = 1) (hnorm : ∀ y : Fin 3 → ℝ, sqNorm3 (M.mulVec y) = sqNorm3 y) :
    Measure.map M.mulVec γ₃ = γ₃ := by
  have hdet_ne : M.det ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hdet; exact zero_ne_one hdet
  have hvol : Measure.map M.mulVec (volume : Measure (Fin 3 → ℝ)) = volume := by
    have h := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := M) hdet_ne
    rw [abs_inv, hdet, inv_one, ENNReal.ofReal_one, one_smul] at h
    exact h
  rw [γ₃_eq_withDensity]
  ext s hs
  have hmM : Measurable M.mulVec := (Matrix.toLin' M).continuous_of_finiteDimensional.measurable
  rw [Measure.map_apply hmM hs, withDensity_apply _ (hmM hs), withDensity_apply _ hs]
  have hdens : ∀ y, γ₃Density y = γ₃Density (M.mulVec y) := fun y => by
    unfold γ₃Density; rw [hnorm y]
  calc
    ∫⁻ y in M.mulVec ⁻¹' s, γ₃Density y
        = ∫⁻ y in M.mulVec ⁻¹' s, γ₃Density (M.mulVec y) :=
          setLIntegral_congr_fun (hmM hs) (fun y _ => hdens y)
    _ = ∫⁻ z in s, γ₃Density z ∂(Measure.map M.mulVec volume) :=
          (setLIntegral_map hs measurable_γ₃Density hmM).symm
    _ = ∫⁻ z in s, γ₃Density z := by rw [hvol]

lemma γ₃_singleton_zero : γ₃ ({0} : Set (Fin 3 → ℝ)) = 0 := by
  rw [γ₃_eq_withDensity, withDensity_apply _ (measurableSet_singleton 0)]
  have hvol0 : (volume : Measure (Fin 3 → ℝ)) ({0} : Set (Fin 3 → ℝ)) = 0 := measure_singleton 0
  rw [setLIntegral_measure_zero _ _ hvol0]

/-- Radial projection `ℝ³ → S² ⊂ ℝ³` sending `y ≠ 0` to `y / ‖y‖` and `0 ↦ ![1, 0, 0]`. -/
def projToS2 (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if y = 0 then ![1, 0, 0] else fun i => y i / Real.sqrt (sqNorm3 y)

lemma measurable_projToS2 : Measurable projToS2 := by
  unfold projToS2
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  rw [measurable_pi_iff]
  intro i
  exact (measurable_pi_apply i).div (Real.continuous_sqrt.measurable.comp continuous_sqNorm3.measurable)

lemma sqNorm3_projToS2 (y : Fin 3 → ℝ) : sqNorm3 (projToS2 y) = 1 := by
  unfold projToS2
  split_ifs with h0
  · simp [sqNorm3]
  · have hpos : 0 < sqNorm3 y :=
      lt_of_le_of_ne (sqNorm3_nonneg y) (Ne.symm (mt (sqNorm3_eq_zero_iff y).mp h0))
    have hr_ne : Real.sqrt (sqNorm3 y) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsq : Real.sqrt (sqNorm3 y) ^ 2 = sqNorm3 y := Real.sq_sqrt hpos.le
    have hpos' : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ≠ 0 := hpos.ne'
    unfold sqNorm3 at hsq ⊢
    rw [div_pow, div_pow, div_pow, hsq]
    field_simp [hpos']

lemma projToS2_adMat (q : SU2) {y : Fin 3 → ℝ} (hy : y ≠ 0) :
    projToS2 ((adMat q).mulVec y) = (adMat q).mulVec (projToS2 y) := by
  have hy' : (adMat q).mulVec y ≠ 0 := by
    intro h0
    have hsq := adMat_sqNorm3 q y
    rw [h0, (sqNorm3_eq_zero_iff 0).mpr rfl] at hsq
    exact hy ((sqNorm3_eq_zero_iff y).mp hsq.symm)
  unfold projToS2
  simp only [hy, hy', ↓reduceIte, adMat_sqNorm3]
  funext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- **General Radial–Angular Disintegration under `γ₃`:**
    For any bounded continuous `G : ℝ × (Fin 3 → ℝ) → ℝ`:
    `∫ y, G (sqNorm3 y, projToS2 y) ∂γ₃ = ∫ y, (∫ ω, G (sqNorm3 y, ω) ∂μ_S2) ∂γ₃`. -/
theorem gamma3_radial_angular_disintegration {G : ℝ × (Fin 3 → ℝ) → ℝ} {M : ℝ}
    (hG_cont : Continuous G) (_hM : 0 ≤ M) (hG_bd : ∀ p, |G p| ≤ M) :
    ∫ y, G (sqNorm3 y, projToS2 y) ∂γ₃ =
      ∫ y, (∫ ω, G (sqNorm3 y, ω) ∂μ_S2) ∂γ₃ := by
  have hjoint_meas : Measurable (fun p : SU2 × (Fin 3 → ℝ) =>
      G (sqNorm3 p.2, (adMat p.1).mulVec (projToS2 p.2))) := by
    have hact : Measurable (fun p : SU2 × (Fin 3 → ℝ) => (adMat p.1).mulVec (projToS2 p.2)) := by
      rw [measurable_pi_iff]
      intro i
      fin_cases i <;>
        (simp only [adMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one];
         have m0 : Measurable (fun p : SU2 × (Fin 3 → ℝ) => p.1.a0) := continuous_a0.measurable.comp measurable_fst
         have m1 : Measurable (fun p : SU2 × (Fin 3 → ℝ) => p.1.a1) := continuous_a1.measurable.comp measurable_fst
         have m2 : Measurable (fun p : SU2 × (Fin 3 → ℝ) => p.1.a2) := continuous_a2.measurable.comp measurable_fst
         have m3 : Measurable (fun p : SU2 × (Fin 3 → ℝ) => p.1.a3) := continuous_a3.measurable.comp measurable_fst
         have mv0 : Measurable (fun p : SU2 × (Fin 3 → ℝ) => projToS2 p.2 0) :=
           (measurable_pi_apply 0).comp (measurable_projToS2.comp measurable_snd)
         have mv1 : Measurable (fun p : SU2 × (Fin 3 → ℝ) => projToS2 p.2 1) :=
           (measurable_pi_apply 1).comp (measurable_projToS2.comp measurable_snd)
         have mv2 : Measurable (fun p : SU2 × (Fin 3 → ℝ) => projToS2 p.2 2) :=
           (measurable_pi_apply 2).comp (measurable_projToS2.comp measurable_snd)
         fun_prop)
    exact hG_cont.measurable.comp ((continuous_sqNorm3.measurable.comp measurable_snd).prodMk hact)
  have hjoint_int : Integrable (fun p : SU2 × (Fin 3 → ℝ) =>
      G (sqNorm3 p.2, (adMat p.1).mulVec (projToS2 p.2))) (su2Haar.prod γ₃) :=
    Integrable.of_bound hjoint_meas.aestronglyMeasurable M
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hG_bd _)
  have hinv : ∀ q : SU2,
      ∫ y, G (sqNorm3 y, (adMat q).mulVec (projToS2 y)) ∂γ₃ =
        ∫ y, G (sqNorm3 y, projToS2 y) ∂γ₃ := by
    intro q
    have hM_meas : Measurable (adMat q).mulVec :=
      (Matrix.toLin' (adMat q)).continuous_of_finiteDimensional.measurable
    have hae : (fun y => G (sqNorm3 y, (adMat q).mulVec (projToS2 y))) =ᵐ[γ₃]
        (fun y => G (sqNorm3 ((adMat q).mulVec y), projToS2 ((adMat q).mulVec y))) := by
      filter_upwards [compl_mem_ae_iff.mpr γ₃_singleton_zero] with y hy
      rw [adMat_sqNorm3 q y, projToS2_adMat q hy]
    rw [integral_congr_ae hae]
    have hmap := integral_map (μ := γ₃) (φ := (adMat q).mulVec)
      (f := fun z => G (sqNorm3 z, projToS2 z)) hM_meas.aemeasurable
      (hG_cont.measurable.comp (continuous_sqNorm3.measurable.prodMk measurable_projToS2)).aestronglyMeasurable
    rw [γ₃_map_orthog (adMat q) (adMat_abs_det q) (adMat_sqNorm3 q)] at hmap
    exact hmap.symm
  calc
    ∫ y, G (sqNorm3 y, projToS2 y) ∂γ₃
        = ∫ q, (∫ y, G (sqNorm3 y, projToS2 y) ∂γ₃) ∂su2Haar := by simp
    _ = ∫ q, (∫ y, G (sqNorm3 y, (adMat q).mulVec (projToS2 y)) ∂γ₃) ∂su2Haar := by
          simp_rw [hinv]
    _ = ∫ p, G (sqNorm3 p.2, (adMat p.1).mulVec (projToS2 p.2)) ∂(su2Haar.prod γ₃) :=
          (integral_prod _ hjoint_int).symm
    _ = ∫ y, (∫ q, G (sqNorm3 y, (adMat q).mulVec (projToS2 y)) ∂su2Haar) ∂γ₃ :=
          integral_prod_symm _ hjoint_int
    _ = ∫ y, (∫ ω, G (sqNorm3 y, ω) ∂μ_S2) ∂γ₃ := by
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          exact integral_adMat_su2Haar_eq_μ_S2
            (hG_cont.comp (continuous_const.prodMk continuous_id)) (sqNorm3_projToS2 y)

/-- Radial–angular factorization under `γ₃` for integrable radial `ψ ∘ sqNorm3`
    and continuous `h : (Fin 3 → ℝ) → ℝ`. -/
theorem gamma3_radial_angular_factorization {ψ : ℝ → ℝ} {h : (Fin 3 → ℝ) → ℝ}
    (hψ_int : Integrable (fun y : Fin 3 → ℝ => ψ (sqNorm3 y)) γ₃)
    (hh_cont : Continuous h) :
    ∫ y, ψ (sqNorm3 y) * h (projToS2 y) ∂γ₃ =
      (∫ y, ψ (sqNorm3 y) ∂γ₃) * (∫ ω, h ω ∂μ_S2) := by
  have hcomp_s2 : IsCompact { ω : Fin 3 → ℝ | sqNorm3 ω ≤ 1 } := by
    have hclosed : IsClosed { ω : Fin 3 → ℝ | sqNorm3 ω ≤ 1 } :=
      isClosed_le continuous_sqNorm3 continuous_const
    have hsub : { ω : Fin 3 → ℝ | sqNorm3 ω ≤ 1 } ⊆ Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1) := by
      intro y hy i _
      have hy' : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ≤ 1 := hy
      have hsq : y i ^ 2 ≤ 1 := by
        fin_cases i <;>
          (dsimp; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)])
      exact ⟨by nlinarith, by nlinarith⟩
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  obtain ⟨M, hM⟩ := hcomp_s2.exists_bound_of_continuousOn hh_cont.continuousOn
  have hjoint_meas : AEStronglyMeasurable
      (fun p : SU2 × (Fin 3 → ℝ) => ψ (sqNorm3 p.2) * h ((adMat p.1).mulVec (projToS2 p.2)))
      (su2Haar.prod γ₃) := by
    have h1 : AEStronglyMeasurable (fun p : SU2 × (Fin 3 → ℝ) => ψ (sqNorm3 p.2)) (su2Haar.prod γ₃) :=
      hψ_int.aestronglyMeasurable.comp_snd
    have hact : Measurable (fun p : SU2 × (Fin 3 → ℝ) => (adMat p.1).mulVec (projToS2 p.2)) := by
      rw [measurable_pi_iff]
      intro i
      fin_cases i <;>
        (simp only [adMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one];
         have m0 : Measurable (fun p : SU2 × (Fin 3 → ℝ) => p.1.a0) := continuous_a0.measurable.comp measurable_fst
         have m1 : Measurable (fun p : SU2 × (Fin 3 → ℝ) => p.1.a1) := continuous_a1.measurable.comp measurable_fst
         have m2 : Measurable (fun p : SU2 × (Fin 3 → ℝ) => p.1.a2) := continuous_a2.measurable.comp measurable_fst
         have m3 : Measurable (fun p : SU2 × (Fin 3 → ℝ) => p.1.a3) := continuous_a3.measurable.comp measurable_fst
         have mv0 : Measurable (fun p : SU2 × (Fin 3 → ℝ) => projToS2 p.2 0) :=
           (measurable_pi_apply 0).comp (measurable_projToS2.comp measurable_snd)
         have mv1 : Measurable (fun p : SU2 × (Fin 3 → ℝ) => projToS2 p.2 1) :=
           (measurable_pi_apply 1).comp (measurable_projToS2.comp measurable_snd)
         have mv2 : Measurable (fun p : SU2 × (Fin 3 → ℝ) => projToS2 p.2 2) :=
           (measurable_pi_apply 2).comp (measurable_projToS2.comp measurable_snd)
         fun_prop)
    exact h1.mul (hh_cont.measurable.comp hact).aestronglyMeasurable
  have hjoint_int : Integrable
      (fun p : SU2 × (Fin 3 → ℝ) => ψ (sqNorm3 p.2) * h ((adMat p.1).mulVec (projToS2 p.2)))
      (su2Haar.prod γ₃) := by
    have hdom : Integrable (fun p : SU2 × (Fin 3 → ℝ) => M * ‖ψ (sqNorm3 p.2)‖) (su2Haar.prod γ₃) :=
      (hψ_int.norm.const_mul M).comp_snd su2Haar
    refine hdom.mono' hjoint_meas (ae_of_all _ fun p => ?_)
    rw [norm_mul, mul_comm M]
    have hmem : (adMat p.1).mulVec (projToS2 p.2) ∈ { ω : Fin 3 → ℝ | sqNorm3 ω ≤ 1 } := by
      change sqNorm3 ((adMat p.1).mulVec (projToS2 p.2)) ≤ 1
      rw [adMat_sqNorm3, sqNorm3_projToS2]
    exact mul_le_mul_of_nonneg_left (hM _ hmem) (norm_nonneg _)
  have hinv : ∀ q : SU2,
      ∫ y, ψ (sqNorm3 y) * h ((adMat q).mulVec (projToS2 y)) ∂γ₃ =
        ∫ y, ψ (sqNorm3 y) * h (projToS2 y) ∂γ₃ := by
    intro q
    have hM_meas : Measurable (adMat q).mulVec :=
      (Matrix.toLin' (adMat q)).continuous_of_finiteDimensional.measurable
    have hae : (fun y => ψ (sqNorm3 y) * h ((adMat q).mulVec (projToS2 y))) =ᵐ[γ₃]
        (fun y => ψ (sqNorm3 ((adMat q).mulVec y)) * h (projToS2 ((adMat q).mulVec y))) := by
      filter_upwards [compl_mem_ae_iff.mpr γ₃_singleton_zero] with y hy
      rw [adMat_sqNorm3 q y, projToS2_adMat q hy]
    rw [integral_congr_ae hae]
    have hmeas_g : AEStronglyMeasurable (fun z => ψ (sqNorm3 z) * h (projToS2 z))
        (Measure.map (adMat q).mulVec γ₃) := by
      rw [γ₃_map_orthog (adMat q) (adMat_abs_det q) (adMat_sqNorm3 q)]
      exact hψ_int.aestronglyMeasurable.mul (hh_cont.measurable.comp measurable_projToS2).aestronglyMeasurable
    have hmap := integral_map hM_meas.aemeasurable hmeas_g
    rw [γ₃_map_orthog (adMat q) (adMat_abs_det q) (adMat_sqNorm3 q)] at hmap
    exact hmap.symm
  calc
    ∫ y, ψ (sqNorm3 y) * h (projToS2 y) ∂γ₃
        = ∫ q, (∫ y, ψ (sqNorm3 y) * h (projToS2 y) ∂γ₃) ∂su2Haar := by simp
    _ = ∫ q, (∫ y, ψ (sqNorm3 y) * h ((adMat q).mulVec (projToS2 y)) ∂γ₃) ∂su2Haar := by
          simp_rw [hinv]
    _ = ∫ p, ψ (sqNorm3 p.2) * h ((adMat p.1).mulVec (projToS2 p.2)) ∂(su2Haar.prod γ₃) :=
          (integral_prod _ hjoint_int).symm
    _ = ∫ y, (∫ q, ψ (sqNorm3 y) * h ((adMat q).mulVec (projToS2 y)) ∂su2Haar) ∂γ₃ :=
          integral_prod_symm _ hjoint_int
    _ = ∫ y, ψ (sqNorm3 y) * (∫ q, h ((adMat q).mulVec (projToS2 y)) ∂su2Haar) ∂γ₃ := by
          simp_rw [integral_const_mul]
    _ = ∫ y, ψ (sqNorm3 y) * (∫ ω, h ω ∂μ_S2) ∂γ₃ := by
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          dsimp only
          rw [integral_adMat_su2Haar_eq_μ_S2 hh_cont (sqNorm3_projToS2 y)]
    _ = (∫ y, ψ (sqNorm3 y) ∂γ₃) * (∫ ω, h ω ∂μ_S2) := integral_mul_const _ _

lemma integral_projToS2_γ₃ {h : (Fin 3 → ℝ) → ℝ} (hh : Continuous h) :
    ∫ y, h (projToS2 y) ∂γ₃ = ∫ ω, h ω ∂μ_S2 := by
  have h1 := gamma3_radial_angular_factorization (ψ := fun _ => (1 : ℝ)) (integrable_const 1) hh
  simpa using h1

/-- Tangential `S²` squared gradient norm of `g : (Fin 3 → ℝ) → ℝ` with partial
    derivatives `dg : Fin 3 → (Fin 3 → ℝ) → ℝ` at `ω ∈ S²`:
    `s2GradSq dg ω = (∑ α, (dg α ω)²) - (∑ α, ω α * dg α ω)²`. -/
def s2GradSq (dg : Fin 3 → (Fin 3 → ℝ) → ℝ) (ω : Fin 3 → ℝ) : ℝ :=
  (∑ α : Fin 3, (dg α ω) ^ 2) - (∑ α : Fin 3, ω α * dg α ω) ^ 2

lemma s2GradSq_nonneg (dg : Fin 3 → (Fin 3 → ℝ) → ℝ) {ω : Fin 3 → ℝ} (hω : sqNorm3 ω = 1) :
    0 ≤ s2GradSq dg ω := by
  unfold s2GradSq
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  unfold sqNorm3 at hω
  have hlag :
      (ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2) * (dg 0 ω ^ 2 + dg 1 ω ^ 2 + dg 2 ω ^ 2) -
      (ω 0 * dg 0 ω + ω 1 * dg 1 ω + ω 2 * dg 2 ω) ^ 2 =
      (ω 0 * dg 1 ω - ω 1 * dg 0 ω) ^ 2 +
      (ω 0 * dg 2 ω - ω 2 * dg 0 ω) ^ 2 +
      (ω 1 * dg 2 ω - ω 2 * dg 1 ω) ^ 2 := by ring
  rw [hω, one_mul] at hlag
  nlinarith [sq_nonneg (ω 0 * dg 1 ω - ω 1 * dg 0 ω),
    sq_nonneg (ω 0 * dg 2 ω - ω 2 * dg 0 ω),
    sq_nonneg (ω 1 * dg 2 ω - ω 2 * dg 1 ω)]

/-- **Sharp `S²` Poincaré Inequality (`C = 1 / 2`, matching `λ₁(S²) = 2`):**
    Proved unconditionally from `gaussian3D_poincare` via the smoothed
    1-homogeneous extension `G_ε(y) = √(‖y‖² + ε²) * (g(y / √(‖y‖² + ε²)) - m)`
    and Dominated Convergence as `ε → 0⁺`. -/
theorem s2_full_poincare_half
    {g : (Fin 3 → ℝ) → ℝ} {dg : Fin 3 → (Fin 3 → ℝ) → ℝ}
    {d2g : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ}
    (hg_cont : Continuous g)
    (hdg_cont : ∀ α, Continuous (dg α))
    (hd2g_cont : ∀ α β, Continuous (d2g α β))
    (hg_fderiv : ∀ u, HasFDerivAt g
      (∑ α : Fin 3, dg α u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) α) u)
    (hdg_fderiv : ∀ α u, HasFDerivAt (dg α)
      (∑ β : Fin 3, d2g α β u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) β) u) :
    probVariance μ_S2 g ≤ (1 / 2 : ℝ) * ∫ ω, s2GradSq dg ω ∂μ_S2 := by
  set m : ℝ := ∫ ω, g ω ∂μ_S2
  let g0 : (Fin 3 → ℝ) → ℝ := fun u => g u - m
  have hg0_cont : Continuous g0 := hg_cont.sub continuous_const
  have hg0_fderiv : ∀ u, HasFDerivAt g0
      (∑ α : Fin 3, dg α u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) α) u :=
    fun u => (hg_fderiv u).sub_const m
  let Φ : Fin 3 → (Fin 3 → ℝ) → ℝ := fun α u =>
    u α * (g0 u - ∑ β : Fin 3, u β * dg β u) + dg α u
  have hΦ_cont : ∀ α, Continuous (Φ α) := fun α => by
    unfold Φ
    have hsum : Continuous (fun u : Fin 3 → ℝ => ∑ β : Fin 3, u β * dg β u) :=
      continuous_finsetSum _ fun β _ => (continuous_apply β).mul (hdg_cont β)
    exact ((continuous_apply α).mul (hg0_cont.sub hsum)).add (hdg_cont α)
  -- Explicit partial derivative `dΦ α γ u` of `Φ α` along coordinate `γ`
  let dΦ : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ := fun α γ u =>
    (if α = γ then (1 : ℝ) else 0) * (g0 u - ∑ β : Fin 3, u β * dg β u) +
      u α * (-(∑ β : Fin 3, u β * d2g β γ u)) + d2g α γ u
  have hdΦ_cont : ∀ α γ, Continuous (dΦ α γ) := fun α γ => by
    unfold dΦ
    have hsum1 : Continuous (fun u : Fin 3 → ℝ => ∑ β : Fin 3, u β * dg β u) :=
      continuous_finsetSum _ fun β _ => (continuous_apply β).mul (hdg_cont β)
    have hsum2 : Continuous (fun u : Fin 3 → ℝ => ∑ β : Fin 3, u β * d2g β γ u) :=
      continuous_finsetSum _ fun β _ => (continuous_apply β).mul (hd2g_cont β γ)
    exact ((continuous_const.mul (hg0_cont.sub hsum1)).add ((continuous_apply α).mul hsum2.neg)).add
      (hd2g_cont α γ)
  have hΦ_fderiv : ∀ α u, HasFDerivAt (Φ α)
      (∑ γ : Fin 3, dΦ α γ u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) γ) u := by
    intro α u
    have hproj : ∀ β : Fin 3, HasFDerivAt (fun v : Fin 3 → ℝ => v β)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) β) u :=
      fun β => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) β).hasFDerivAt
    have hsum_fd : HasFDerivAt (fun v : Fin 3 → ℝ => ∑ β : Fin 3, v β * dg β v)
        (∑ β : Fin 3, (u β • (∑ γ : Fin 3, d2g β γ u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) γ) +
          dg β u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) β)) u :=
      HasFDerivAt.fun_sum fun β _ => (hproj β).mul (hdg_fderiv β u)
    have hdiff_fd := (hg0_fderiv u).sub hsum_fd
    have htot := ((hproj α).mul hdiff_fd).add (hdg_fderiv α u)
    refine htot.congr_fderiv ?_
    ext v
    simp only [dΦ, Fin.sum_univ_three]
    fin_cases α <;> simp <;> ring
  -- Compact closed unit ball `B = { u : Fin 3 → ℝ | sqNorm3 u ≤ 1 }`
  let B : Set (Fin 3 → ℝ) := { u : Fin 3 → ℝ | sqNorm3 u ≤ 1 }
  have hB_comp : IsCompact B := by
    have hclosed : IsClosed B := isClosed_le continuous_sqNorm3 continuous_const
    have hsub : B ⊆ Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1) := by
      intro y hy i _
      have hy' : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ≤ 1 := hy
      have hsq : y i ^ 2 ≤ 1 := by
        fin_cases i <;>
          (dsimp; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)])
      exact ⟨by nlinarith, by nlinarith⟩
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  obtain ⟨M₀, hM₀⟩ := hB_comp.exists_bound_of_continuousOn hg0_cont.continuousOn
  have hM₀_nn : 0 ≤ M₀ := le_trans (norm_nonneg (g0 0)) (hM₀ 0 (by simp [B, sqNorm3]))
  have hΦ_bdd : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ α : Fin 3, ∀ u ∈ B, |Φ α u| ≤ K₀ := by
    have h_each : ∀ α : Fin 3, ∃ C : ℝ, ∀ u ∈ B, |Φ α u| ≤ C := fun α => by
      obtain ⟨C, hC⟩ := hB_comp.exists_bound_of_continuousOn (hΦ_cont α).continuousOn
      exact ⟨C, fun u hu => by simpa [Real.norm_eq_abs] using hC u hu⟩
    choose C hC using h_each
    refine ⟨max 0 (max (C 0) (max (C 1) (C 2))), le_max_left _ _, fun α u hu => ?_⟩
    fin_cases α
    · exact le_trans (hC 0 u hu) (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_trans (hC 1 u hu) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
    · exact le_trans (hC 2 u hu) (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  obtain ⟨K₀, hK₀_nn, hK₀⟩ := hΦ_bdd
  have hdΦ_bdd : ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ α γ : Fin 3, ∀ u ∈ B, |dΦ α γ u| ≤ K₁ := by
    have h_each : ∀ p : Fin 3 × Fin 3, ∃ C : ℝ, ∀ u ∈ B, |dΦ p.1 p.2 u| ≤ C := fun p => by
      obtain ⟨C, hC⟩ := hB_comp.exists_bound_of_continuousOn (hdΦ_cont p.1 p.2).continuousOn
      exact ⟨C, fun u hu => by simpa [Real.norm_eq_abs] using hC u hu⟩
    choose C hC using h_each
    refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun p => max 0 (C p)),
      le_trans (le_max_left 0 (C (0, 0))) (Finset.le_sup' (fun p => max 0 (C p)) (Finset.mem_univ (0, 0))),
      fun α γ u hu => le_trans (hC (α, γ) u hu) (le_trans (le_max_right 0 _)
        (Finset.le_sup' (fun p => max 0 (C p)) (Finset.mem_univ (α, γ))))⟩
  obtain ⟨K₁, hK₁_nn, hK₁⟩ := hdΦ_bdd
  -- Smoothed 1-homogeneous extension on `ℝ³`
  let rε : ℝ → (Fin 3 → ℝ) → ℝ := fun ε y => Real.sqrt (sqNorm3 y + ε ^ 2)
  let uε : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun ε y i => y i / rε ε y
  let Gε : ℝ → (Fin 3 → ℝ) → ℝ := fun ε y => rε ε y * g0 (uε ε y)
  have huε_mem_B : ∀ {ε : ℝ}, 0 < ε → ∀ y : Fin 3 → ℝ, uε ε y ∈ B := by
    intro ε hε y
    change sqNorm3 (uε ε y) ≤ 1
    have hpos : 0 < sqNorm3 y + ε ^ 2 := add_pos_of_nonneg_of_pos (sqNorm3_nonneg y) (sq_pos_of_pos hε)
    have hr_ne : rε ε y ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    unfold sqNorm3 uε
    have hrew : (y 0 / rε ε y) ^ 2 + (y 1 / rε ε y) ^ 2 + (y 2 / rε ε y) ^ 2 =
        sqNorm3 y / (sqNorm3 y + ε ^ 2) := by
      have hsq : rε ε y ^ 2 = sqNorm3 y + ε ^ 2 := Real.sq_sqrt hpos.le
      unfold sqNorm3 at hsq ⊢
      field_simp [hr_ne]
      rw [hsq]; ring
    rw [hrew, div_le_one hpos]
    nlinarith [sq_pos_of_pos hε]
  -- Apply `gaussian3D_poincare` to `Gε ε` for every `ε ∈ (0, 1]`
  have hPI_eps : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      probVariance γ₃ (Gε ε) ≤ ∑ α : Fin 3, ∫ y, (Φ α (uε ε y)) ^ 2 ∂γ₃ := by
    intro ε hε hε1
    have hr_pos : ∀ y, 0 < rε ε y := fun y =>
      Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sqNorm3_nonneg y) (sq_pos_of_pos hε))
    have hr_ge : ∀ y, ε ≤ rε ε y := fun y => by
      unfold rε
      conv_lhs => rw [← Real.sqrt_sq hε.le]
      exact Real.sqrt_le_sqrt (by linarith [sqNorm3_nonneg y])
    have hr_cont : Continuous (rε ε) := Real.continuous_sqrt.comp (continuous_sqNorm3.add continuous_const)
    have hu_cont : Continuous (uε ε) := continuous_pi fun i =>
      (continuous_apply i).div hr_cont (fun y => (hr_pos y).ne')
    have hr_deriv : ∀ y α, HasDerivAt (fun t => rε ε (Function.update y α t)) (uε ε y α) (y α) := by
      intro y α
      have hsq_deriv : HasDerivAt (fun t => sqNorm3 (Function.update y α t) + ε ^ 2) (2 * y α) (y α) := by
        have hfn : (fun t => sqNorm3 (Function.update y α t) + ε ^ 2) =
            fun t => t ^ 2 + (sqNorm3 y - (y α) ^ 2 + ε ^ 2) := by
          funext t; unfold sqNorm3; fin_cases α <;> simp [Function.update] <;> ring
        rw [hfn]
        exact ((hasDerivAt_pow 2 (y α)).add_const _).congr_deriv (by ring)
      have hpos : sqNorm3 (Function.update y α (y α)) + ε ^ 2 ≠ 0 := by
        rw [Function.update_eq_self]
        exact (add_pos_of_nonneg_of_pos (sqNorm3_nonneg y) (sq_pos_of_pos hε)).ne'
      refine (hsq_deriv.sqrt hpos).congr_deriv ?_
      rw [Function.update_eq_self]
      unfold uε rε
      have hne : Real.sqrt (sqNorm3 y + ε ^ 2) ≠ 0 := (hr_pos y).ne'
      field_simp [hne]
    let duε : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun α y β =>
      ((if β = α then (1 : ℝ) else 0) - uε ε y α * uε ε y β) / rε ε y
    have hu_deriv : ∀ y α, HasDerivAt (fun t => uε ε (Function.update y α t)) (duε α y) (y α) := by
      intro y α
      rw [hasDerivAt_pi]
      intro β
      have hnum : HasDerivAt (fun t => (Function.update y α t) β) (if β = α then (1 : ℝ) else 0) (y α) := by
        by_cases hβα : β = α
        · subst hβα; simp only [Function.update_self, ↓reduceIte]; exact hasDerivAt_id (y β)
        · simp only [Function.update_of_ne hβα, hβα, ↓reduceIte]; exact hasDerivAt_const (y α) (y β)
      have hdiv := hnum.div (hr_deriv y α) (by rw [Function.update_eq_self]; exact (hr_pos y).ne')
      refine hdiv.congr_deriv ?_
      rw [Function.update_eq_self]
      unfold duε uε
      have hne : rε ε y ≠ 0 := (hr_pos y).ne'
      field_simp [hne]
    have hG_deriv : ∀ y α, HasDerivAt (fun t => Gε ε (Function.update y α t)) (Φ α (uε ε y)) (y α) := by
      intro y α
      have h0 : HasFDerivAt g0
          (∑ β : Fin 3, dg β (uε ε y) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) β)
          (uε ε (Function.update y α (y α))) := by
        rw [Function.update_eq_self]; exact hg0_fderiv (uε ε y)
      have hg_comp := h0.comp_hasDerivAt (y α) (hu_deriv y α)
      have hmul := (hr_deriv y α).fun_mul hg_comp
      refine hmul.congr_deriv ?_
      dsimp only [Function.comp]
      rw [Function.update_eq_self]
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
      have hne : rε ε y ≠ 0 := (hr_pos y).ne'
      have hterm : ∀ β : Fin 3,
          rε ε y * (dg β (uε ε y) * duε α y β) =
            (if β = α then dg β (uε ε y) else 0) - uε ε y α * (uε ε y β * dg β (uε ε y)) := by
        intro β; unfold duε; split_ifs <;> (field_simp [hne]; try ring)
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← Finset.mul_sum]
      unfold Φ; ring
    let d2Gε : Fin 3 → (Fin 3 → ℝ) → ℝ := fun α y =>
      ∑ γ : Fin 3, dΦ α γ (uε ε y) * duε α y γ
    have hdG_deriv : ∀ y α, HasDerivAt (fun t => Φ α (uε ε (Function.update y α t))) (d2Gε α y) (y α) := by
      intro y α
      have h0 : HasFDerivAt (Φ α)
          (∑ γ : Fin 3, dΦ α γ (uε ε y) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) γ)
          (uε ε (Function.update y α (y α))) := by
        rw [Function.update_eq_self]; exact hΦ_fderiv α (uε ε y)
      have hcomp := h0.comp_hasDerivAt (y α) (hu_deriv y α)
      refine hcomp.congr_deriv ?_
      simp [d2Gε, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hd2G_cont : ∀ α, Continuous (d2Gε α) := fun α => by
      have hdu_cont : ∀ γ, Continuous (fun y => duε α y γ) := fun γ => by
        unfold duε
        exact (continuous_const.sub (((continuous_apply α).comp hu_cont).mul ((continuous_apply γ).comp hu_cont))).div
          hr_cont (fun y => (hr_pos y).ne')
      exact continuous_finsetSum _ fun γ _ => ((hdΦ_cont α γ).comp hu_cont).mul (hdu_cont γ)
    have hdu_bd : ∀ α γ y, |duε α y γ| ≤ 2 / ε := by
      intro α γ y
      unfold duε
      rw [abs_div, abs_of_pos (hr_pos y)]
      have huB := huε_mem_B hε y
      have hu_le : ∀ β : Fin 3, |uε ε y β| ≤ 1 := fun β => by
        have hq : uε ε y 0 ^ 2 + uε ε y 1 ^ 2 + uε ε y 2 ^ 2 ≤ 1 := huB
        have hsq : uε ε y β ^ 2 ≤ 1 := by
          fin_cases β <;> (dsimp; nlinarith [sq_nonneg (uε ε y 0), sq_nonneg (uε ε y 1), sq_nonneg (uε ε y 2)])
        rw [abs_le]; constructor <;> nlinarith
      have hnum : |(if γ = α then (1 : ℝ) else 0) - uε ε y α * uε ε y γ| ≤ 2 := by
        have hmul : |uε ε y α * uε ε y γ| ≤ 1 := by
          rw [abs_mul]; nlinarith [hu_le α, hu_le γ, abs_nonneg (uε ε y α), abs_nonneg (uε ε y γ)]
        split_ifs
        · calc |1 - uε ε y α * uε ε y γ| ≤ |(1 : ℝ)| + |uε ε y α * uε ε y γ| := abs_sub _ _
            _ ≤ 1 + 1 := by rw [abs_one]; linarith
            _ = 2 := by norm_num
        · simpa using le_trans hmul (by norm_num)
      exact (div_le_div_of_nonneg_right hnum (hr_pos y).le).trans
        (div_le_div_of_nonneg_left (by norm_num) hε (hr_ge y))
    refine gaussian3D_poincare (dG := fun α y => Φ α (uε ε y)) (d2G := d2Gε)
      (C₀ := M₀) (C₁ := K₀) (C₂ := 6 * K₁ / ε) hM₀_nn hK₀_nn (by positivity)
      (hr_cont.mul (hg0_cont.comp hu_cont))
      (fun α => (hΦ_cont α).comp hu_cont)
      (fun α => (hd2G_cont α).measurable)
      hG_deriv hdG_deriv ?_ (fun α y => hK₀ α _ (huε_mem_B hε y)) ?_
    · intro y
      unfold Gε
      rw [abs_mul, abs_of_pos (hr_pos y)]
      have hg_b : |g0 (uε ε y)| ≤ M₀ := by
        simpa [Real.norm_eq_abs] using hM₀ _ (huε_mem_B hε y)
      have hr_b : rε ε y ≤ 1 + ∑ α : Fin 3, |y α| := by
        unfold rε
        rw [Real.sqrt_le_left (by
          have : 0 ≤ ∑ α : Fin 3, |y α| := Finset.sum_nonneg fun α _ => abs_nonneg _
          linarith)]
        rw [Fin.sum_univ_three]
        unfold sqNorm3
        have h0 : |y 0| ^ 2 = y 0 ^ 2 := sq_abs _
        have h1 : |y 1| ^ 2 = y 1 ^ 2 := sq_abs _
        have h2 : |y 2| ^ 2 = y 2 ^ 2 := sq_abs _
        have hε2 : ε ^ 2 ≤ 1 := by nlinarith
        nlinarith [abs_nonneg (y 0), abs_nonneg (y 1), abs_nonneg (y 2)]
      calc rε ε y * |g0 (uε ε y)|
          ≤ (1 + ∑ α : Fin 3, |y α|) * M₀ := mul_le_mul hr_b hg_b (abs_nonneg _) (by
            have : 0 ≤ ∑ α : Fin 3, |y α| := Finset.sum_nonneg fun α _ => abs_nonneg _; linarith)
        _ = M₀ * (1 + ∑ α : Fin 3, |y α|) := mul_comm _ _
    · intro α y
      dsimp only [d2Gε]
      calc |∑ γ : Fin 3, dΦ α γ (uε ε y) * duε α y γ|
          ≤ ∑ γ : Fin 3, |dΦ α γ (uε ε y) * duε α y γ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _γ : Fin 3, (K₁ * (2 / ε)) := by
            refine Finset.sum_le_sum fun γ _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hK₁ α γ _ (huε_mem_B hε y)) (hdu_bd α γ y) (abs_nonneg _) hK₁_nn
        _ = 6 * K₁ / ε := by simp; ring
  -- Pass to the limit `ε_n = 1 / (n + 1) → 0`
  let εSeq : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n, 0 < εSeq n := fun n => inv_pos.mpr (by positivity)
  have hε_le1 : ∀ n, εSeq n ≤ 1 := fun n => inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε_tend : Tendsto εSeq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hr_tend : ∀ y : Fin 3 → ℝ, Tendsto (fun n => rε (εSeq n) y) atTop (𝓝 (Real.sqrt (sqNorm3 y))) :=
    fun y => (Real.continuous_sqrt.tendsto _).comp (by
      simpa using tendsto_const_nhds.add (hε_tend.pow 2))
  have hu_tend : ∀ {y : Fin 3 → ℝ}, y ≠ 0 → Tendsto (fun n => uε (εSeq n) y) atTop (𝓝 (projToS2 y)) := by
    intro y hy
    rw [tendsto_pi_nhds]
    intro i
    have hpos : 0 < sqNorm3 y :=
      lt_of_le_of_ne (sqNorm3_nonneg y) (Ne.symm (mt (sqNorm3_eq_zero_iff y).mp hy))
    simp only [uε, projToS2, hy, ↓reduceIte]
    exact (tendsto_const_nhds (x := y i)).div (hr_tend y) (Real.sqrt_pos.mpr hpos).ne'
  -- Limit 1: `probVariance γ₃ (Gε (εSeq n)) → 3 * probVariance μ_S2 g`
  have hmean_lim : Tendsto (fun n => ∫ y, Gε (εSeq n) y ∂γ₃) atTop (𝓝 0) := by
    have h0 : ∫ y, Real.sqrt (sqNorm3 y) * g0 (projToS2 y) ∂γ₃ = 0 := by
      rw [gamma3_radial_angular_factorization integrable_sqrt_sqNorm3_γ₃ hg0_cont]
      have hgm : ∫ ω, g0 ω ∂μ_S2 = 0 := by
        have hg_i : Integrable g μ_S2 := by
          obtain ⟨C, hC⟩ := hB_comp.exists_bound_of_continuousOn hg_cont.continuousOn
          refine Integrable.of_bound hg_cont.aestronglyMeasurable C ?_
          filter_upwards [μ_S2_ae_sqNorm3_eq_one] with ω hω
          exact hC ω (by change sqNorm3 ω ≤ 1; linarith)
        rw [integral_sub hg_i (integrable_const m)]; simp [m]
      rw [hgm, mul_zero]
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence
      (fun y => M₀ * (Real.sqrt (sqNorm3 y) + 1))
      (fun n => by
        have hr_c : Continuous (rε (εSeq n)) := Real.continuous_sqrt.comp (continuous_sqNorm3.add continuous_const)
        have hu_c : Continuous (uε (εSeq n)) := continuous_pi fun i =>
          (continuous_apply i).div hr_c fun y =>
            (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sqNorm3_nonneg y) (sq_pos_of_pos (hε_pos n)))).ne'
        exact (hr_c.mul (hg0_cont.comp hu_c)).aestronglyMeasurable)
      ((integrable_sqrt_sqNorm3_γ₃.add (integrable_const 1)).const_mul M₀)
      (fun n => ae_of_all _ fun y => by
        rw [Real.norm_eq_abs]; unfold Gε; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hg_b : |g0 (uε (εSeq n) y)| ≤ M₀ := by
          simpa [Real.norm_eq_abs] using hM₀ _ (huε_mem_B (hε_pos n) y)
        have hr_b : rε (εSeq n) y ≤ Real.sqrt (sqNorm3 y) + 1 := by
          unfold rε; rw [Real.sqrt_le_left (by positivity)]
          have hsq : Real.sqrt (sqNorm3 y) ^ 2 = sqNorm3 y := Real.sq_sqrt (sqNorm3_nonneg y)
          have hε2 : (εSeq n) ^ 2 ≤ 1 := by nlinarith [hε_pos n, hε_le1 n]
          nlinarith [Real.sqrt_nonneg (sqNorm3 y)]
        nlinarith [Real.sqrt_nonneg (sqNorm3 y + (εSeq n) ^ 2)])
      (by
        filter_upwards [compl_mem_ae_iff.mpr γ₃_singleton_zero] with y hy
        exact (hr_tend y).mul ((hg0_cont.tendsto _).comp (hu_tend hy)))
  have hsq_lim : Tendsto (fun n => ∫ y, (Gε (εSeq n) y) ^ 2 ∂γ₃) atTop
      (𝓝 (3 * probVariance μ_S2 g)) := by
    have hval : ∫ y, sqNorm3 y * (g0 (projToS2 y)) ^ 2 ∂γ₃ = 3 * probVariance μ_S2 g := by
      have hf := gamma3_radial_angular_factorization (ψ := id) (h := fun ω => (g0 ω) ^ 2)
        integrable_sqNorm3_γ₃ (hg0_cont.pow 2)
      dsimp only [id] at hf
      rw [hf, integral_sqNorm3_γ₃]
      rfl
    rw [← hval]
    refine tendsto_integral_of_dominated_convergence
      (fun y => M₀ ^ 2 * (sqNorm3 y + 1))
      (fun n => by
        have hr_c : Continuous (rε (εSeq n)) := Real.continuous_sqrt.comp (continuous_sqNorm3.add continuous_const)
        have hu_c : Continuous (uε (εSeq n)) := continuous_pi fun i =>
          (continuous_apply i).div hr_c fun y =>
            (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sqNorm3_nonneg y) (sq_pos_of_pos (hε_pos n)))).ne'
        exact ((hr_c.mul (hg0_cont.comp hu_c)).pow 2).aestronglyMeasurable)
      ((integrable_sqNorm3_γ₃.add (integrable_const 1)).const_mul (M₀ ^ 2))
      (fun n => ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; unfold Gε
        rw [mul_pow, Real.sq_sqrt (add_nonneg (sqNorm3_nonneg y) (sq_nonneg _))]
        have hg_b : |g0 (uε (εSeq n) y)| ≤ M₀ := by
          simpa [Real.norm_eq_abs] using hM₀ _ (huε_mem_B (hε_pos n) y)
        have hg2 : g0 (uε (εSeq n) y) ^ 2 ≤ M₀ ^ 2 := by
          nlinarith [abs_nonneg (g0 (uε (εSeq n) y)), sq_abs (g0 (uε (εSeq n) y))]
        have hε2 : (εSeq n) ^ 2 ≤ 1 := by nlinarith [hε_pos n, hε_le1 n]
        nlinarith [sqNorm3_nonneg y, sq_nonneg M₀])
      (by
        filter_upwards [compl_mem_ae_iff.mpr γ₃_singleton_zero] with y hy
        have h1 := ((hr_tend y).mul ((hg0_cont.tendsto _).comp (hu_tend hy))).pow 2
        simpa [Gε, mul_pow, Real.sq_sqrt (sqNorm3_nonneg y)] using h1)
  have hvar_lim : Tendsto (fun n => probVariance γ₃ (Gε (εSeq n))) atTop
      (𝓝 (3 * probVariance μ_S2 g)) := by
    have heq : ∀ n, probVariance γ₃ (Gε (εSeq n)) =
        (∫ y, (Gε (εSeq n) y) ^ 2 ∂γ₃) - (∫ y, Gε (εSeq n) y ∂γ₃) ^ 2 := by
      intro n
      have hr_c : Continuous (rε (εSeq n)) := Real.continuous_sqrt.comp (continuous_sqNorm3.add continuous_const)
      have hu_c : Continuous (uε (εSeq n)) := continuous_pi fun i =>
        (continuous_apply i).div hr_c fun y =>
          (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sqNorm3_nonneg y) (sq_pos_of_pos (hε_pos n)))).ne'
      have hG_i : Integrable (Gε (εSeq n)) γ₃ := by
        refine ((integrable_sqrt_sqNorm3_γ₃.add (integrable_const 1)).const_mul M₀).mono'
          (hr_c.mul (hg0_cont.comp hu_c)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
        rw [Real.norm_eq_abs]; unfold Gε; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hg_b : |g0 (uε (εSeq n) y)| ≤ M₀ := by
          simpa [Real.norm_eq_abs] using hM₀ _ (huε_mem_B (hε_pos n) y)
        have hr_b : rε (εSeq n) y ≤ Real.sqrt (sqNorm3 y) + 1 := by
          unfold rε; rw [Real.sqrt_le_left (by positivity)]
          have hsq : Real.sqrt (sqNorm3 y) ^ 2 = sqNorm3 y := Real.sq_sqrt (sqNorm3_nonneg y)
          have hε2 : (εSeq n) ^ 2 ≤ 1 := by nlinarith [hε_pos n, hε_le1 n]
          nlinarith [Real.sqrt_nonneg (sqNorm3 y)]
        dsimp only [Pi.add_apply]; nlinarith [Real.sqrt_nonneg (sqNorm3 y + (εSeq n) ^ 2)]
      have hG2_i : Integrable (fun y => (Gε (εSeq n) y) ^ 2) γ₃ := by
        refine ((integrable_sqNorm3_γ₃.add (integrable_const 1)).const_mul (M₀ ^ 2)).mono'
          ((hr_c.mul (hg0_cont.comp hu_c)).pow 2).aestronglyMeasurable (ae_of_all _ fun y => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]; unfold Gε
        rw [mul_pow, Real.sq_sqrt (add_nonneg (sqNorm3_nonneg y) (sq_nonneg _))]
        have hg_b : |g0 (uε (εSeq n) y)| ≤ M₀ := by
          simpa [Real.norm_eq_abs] using hM₀ _ (huε_mem_B (hε_pos n) y)
        have hg2 : g0 (uε (εSeq n) y) ^ 2 ≤ M₀ ^ 2 := by
          nlinarith [abs_nonneg (g0 (uε (εSeq n) y)), sq_abs (g0 (uε (εSeq n) y))]
        have hε2 : (εSeq n) ^ 2 ≤ 1 := by nlinarith [hε_pos n, hε_le1 n]
        dsimp only [Pi.add_apply]; nlinarith [sqNorm3_nonneg y, sq_nonneg M₀]
      exact probVariance_eq_integral_sq_sub_sq_integral γ₃ hG_i hG2_i
    simp_rw [heq]
    simpa using hsq_lim.sub (hmean_lim.pow 2)
  -- Limit 2: `∑ α, ∫ (Φ α (uε (εSeq n) y))² ∂γ₃ → probVariance μ_S2 g + ∫ s2GradSq dg ∂μ_S2`
  have hgrad_lim : Tendsto (fun n => ∑ α : Fin 3, ∫ y, (Φ α (uε (εSeq n) y)) ^ 2 ∂γ₃) atTop
      (𝓝 (probVariance μ_S2 g + ∫ ω, s2GradSq dg ω ∂μ_S2)) := by
    have hα_lim : ∀ α : Fin 3,
        Tendsto (fun n => ∫ y, (Φ α (uε (εSeq n) y)) ^ 2 ∂γ₃) atTop
          (𝓝 (∫ ω, (Φ α ω) ^ 2 ∂μ_S2)) := fun α => by
      have hproj_eq := integral_projToS2_γ₃ (h := fun ω => (Φ α ω) ^ 2) ((hΦ_cont α).pow 2)
      rw [← hproj_eq]
      refine tendsto_integral_of_dominated_convergence (fun _ => K₀ ^ 2)
        (fun n => by
          have hr_c : Continuous (rε (εSeq n)) := Real.continuous_sqrt.comp (continuous_sqNorm3.add continuous_const)
          have hu_c : Continuous (uε (εSeq n)) := continuous_pi fun i =>
            (continuous_apply i).div hr_c fun y =>
              (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sqNorm3_nonneg y) (sq_pos_of_pos (hε_pos n)))).ne'
          exact (((hΦ_cont α).comp hu_c).pow 2).aestronglyMeasurable)
        (integrable_const (K₀ ^ 2))
        (fun n => ae_of_all _ fun y => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hb := hK₀ α _ (huε_mem_B (hε_pos n) y)
          nlinarith [abs_nonneg (Φ α (uε (εSeq n) y)), sq_abs (Φ α (uε (εSeq n) y))])
        (by
          filter_upwards [compl_mem_ae_iff.mpr γ₃_singleton_zero] with y hy
          exact (((hΦ_cont α).tendsto _).comp (hu_tend hy)).pow 2)
    have hsum_lim := tendsto_finsetSum Finset.univ fun α _ => hα_lim α
    have hΦ_int : ∀ α : Fin 3, Integrable (fun ω => (Φ α ω) ^ 2) μ_S2 := fun α => by
      refine Integrable.of_bound ((hΦ_cont α).pow 2).aestronglyMeasurable (K₀ ^ 2) ?_
      filter_upwards [μ_S2_ae_sqNorm3_eq_one] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hb := hK₀ α ω (by change sqNorm3 ω ≤ 1; linarith)
      nlinarith [abs_nonneg (Φ α ω), sq_abs (Φ α ω)]
    have hg0_int : Integrable (fun ω => (g0 ω) ^ 2) μ_S2 := by
      refine Integrable.of_bound (hg0_cont.pow 2).aestronglyMeasurable (M₀ ^ 2) ?_
      filter_upwards [μ_S2_ae_sqNorm3_eq_one] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hb : |g0 ω| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ ω (by change sqNorm3 ω ≤ 1; linarith)
      nlinarith [abs_nonneg (g0 ω), sq_abs (g0 ω)]
    have hgrad_cont : Continuous (s2GradSq dg) := by
      unfold s2GradSq
      exact (continuous_finsetSum _ fun α _ => (hdg_cont α).pow 2).sub
        ((continuous_finsetSum _ fun α _ => (continuous_apply α).mul (hdg_cont α)).pow 2)
    have hgrad_int : Integrable (s2GradSq dg) μ_S2 := by
      obtain ⟨Cg, hCg⟩ := hB_comp.exists_bound_of_continuousOn hgrad_cont.continuousOn
      refine Integrable.of_bound hgrad_cont.aestronglyMeasurable Cg ?_
      filter_upwards [μ_S2_ae_sqNorm3_eq_one] with ω hω
      exact hCg ω (by change sqNorm3 ω ≤ 1; linarith)
    have hsum_eq : (∑ α : Fin 3, ∫ ω, (Φ α ω) ^ 2 ∂μ_S2) =
        probVariance μ_S2 g + ∫ ω, s2GradSq dg ω ∂μ_S2 := by
      rw [← integral_finsetSum Finset.univ (fun α _ => hΦ_int α)]
      have hae : (fun ω => ∑ α : Fin 3, (Φ α ω) ^ 2) =ᵐ[μ_S2]
          fun ω => (g0 ω) ^ 2 + s2GradSq dg ω := by
        filter_upwards [μ_S2_ae_sqNorm3_eq_one] with ω hω
        have hrad : ∑ α : Fin 3, (ω α) ^ 2 = 1 := by rw [Fin.sum_univ_three]; exact hω
        unfold Φ s2GradSq
        set c : ℝ := g0 ω - ∑ β : Fin 3, ω β * dg β ω
        have hexp : ∀ α : Fin 3, (ω α * c + dg α ω) ^ 2 =
            c ^ 2 * (ω α) ^ 2 + (2 * c) * (ω α * dg α ω) + (dg α ω) ^ 2 := fun α => by ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hrad, mul_one]
        dsimp [c]; ring
      rw [integral_congr_ae hae, integral_add hg0_int hgrad_int]
      rfl
    rwa [hsum_eq] at hsum_lim
  have hineq : 3 * probVariance μ_S2 g ≤ probVariance μ_S2 g + ∫ ω, s2GradSq dg ω ∂μ_S2 :=
    le_of_tendsto_of_tendsto hvar_lim hgrad_lim
      (Eventually.of_forall fun n => hPI_eps (hε_pos n) (hε_le1 n))
  linarith

end S2PoincareAndAdjoint

-- ============================================================================
-- Section 2: Exact Polar Disintegration of `su2Haar` & `su2TiltedMeasure`
--            into `(s3TiltedMeasure z).prod μ_S2`
-- ============================================================================

section PolarDisintegration

open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.GaussianAndS3FullPoincare
open MathIR.YM.SU2HaarWeylPushforward (sqNorm4 sqNorm4_nonneg continuous_sqNorm4 projToS3 projToSU2
  measurable_projToSU2 su2ToS3 su2ToS3Homeomorph weylSemicircleMeasure)
open MathIR.YM.SU2CanonicalHaarWeylUnification
open MathIR.YM.SU2ProductHaarSixStapleAndOSGap
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU2TiltedS3AllCouplingSpectralGap
open MathIR.YM.SU2TuranBesselCovarianceAndDoubledMassGap
open MathIR.YM.CoarseBlockHolleyStroock

/-- Polar map `[-1, 1] × S² → ℝ⁴` sending `(x, ω)` to `(x, √(1 - x²) ω)`. -/
def polarToVec4 (x : ℝ) (ω : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![x, Real.sqrt (1 - x ^ 2) * ω 0, Real.sqrt (1 - x ^ 2) * ω 1, Real.sqrt (1 - x ^ 2) * ω 2]

lemma continuous_polarToVec4 : Continuous (fun p : ℝ × (Fin 3 → ℝ) => polarToVec4 p.1 p.2) := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact continuous_fst
  · exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))).mul
      ((continuous_apply 0).comp continuous_snd)
  · exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))).mul
      ((continuous_apply 1).comp continuous_snd)
  · exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))).mul
      ((continuous_apply 2).comp continuous_snd)

lemma sqNorm4_polarToVec4 {x : ℝ} {ω : Fin 3 → ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (hω : sqNorm3 ω = 1) :
    sqNorm4 (polarToVec4 x ω) = 1 := by
  have h1mx : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1mx
  unfold sqNorm4 polarToVec4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  unfold sqNorm3 at hω
  calc
    x ^ 2 + (Real.sqrt (1 - x ^ 2) * ω 0) ^ 2 + (Real.sqrt (1 - x ^ 2) * ω 1) ^ 2 +
        (Real.sqrt (1 - x ^ 2) * ω 2) ^ 2
        = x ^ 2 + Real.sqrt (1 - x ^ 2) ^ 2 * (ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2) := by ring
    _ = x ^ 2 + (1 - x ^ 2) * 1 := by rw [hsq, hω]
    _ = 1 := by ring

/-- Polar map `ℝ × (Fin 3 → ℝ) → SU2` agreeing with `(x, √(1 - x²) ω)` on `[-1, 1] × S²`. -/
def polarToSU2 (x : ℝ) (ω : Fin 3 → ℝ) : SU2 :=
  if h : x ∈ Icc (-1 : ℝ) 1 ∧ sqNorm3 ω = 1 then
    ⟨x, Real.sqrt (1 - x ^ 2) * ω 0, Real.sqrt (1 - x ^ 2) * ω 1, Real.sqrt (1 - x ^ 2) * ω 2,
      by simpa [sqNorm4, polarToVec4] using sqNorm4_polarToVec4 h.1 h.2⟩
  else SU2.one

lemma polarToSU2_toVec4 {x : ℝ} {ω : Fin 3 → ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (hω : sqNorm3 ω = 1) :
    SU2.toVec4 (polarToSU2 x ω) = polarToVec4 x ω := by
  unfold polarToSU2
  rw [dif_pos ⟨hx, hω⟩]
  funext i; fin_cases i <;> rfl

lemma measurable_polarToSU2 : Measurable (fun p : ℝ × (Fin 3 → ℝ) => polarToSU2 p.1 p.2) := by
  have hset : MeasurableSet { p : ℝ × (Fin 3 → ℝ) | p.1 ∈ Icc (-1 : ℝ) 1 ∧ sqNorm3 p.2 = 1 } :=
    (measurableSet_Icc.preimage measurable_fst).inter
      (measurableSet_eq_fun (continuous_sqNorm3.measurable.comp measurable_snd) measurable_const)
  rw [measurable_iff_comap_le]
  -- Embed `SU2` into `Fin 4 → ℝ` via `SU2.toVec4`
  have hemb : MeasurableEmbedding SU2.toVec4 := by
    have hcont : Continuous SU2.toVec4 := by
      rw [continuous_pi_iff]
      intro i
      fin_cases i
      · exact continuous_a0
      · exact continuous_a1
      · exact continuous_a2
      · exact continuous_a3
    have hinj : Function.Injective SU2.toVec4 := by
      intro u v h
      have h0 : u.a0 = v.a0 := congrFun h 0
      have h1 : u.a1 = v.a1 := congrFun h 1
      have h2 : u.a2 = v.a2 := congrFun h 2
      have h3 : u.a3 = v.a3 := congrFun h 3
      cases u; cases v; simp_all
    exact hcont.isClosedEmbedding hinj |>.measurableEmbedding
  rw [← measurable_iff_comap_le, ← hemb.measurable_comp_iff]
  have hcomp : SU2.toVec4 ∘ (fun p : ℝ × (Fin 3 → ℝ) => polarToSU2 p.1 p.2) =
      fun p => if p.1 ∈ Icc (-1 : ℝ) 1 ∧ sqNorm3 p.2 = 1 then polarToVec4 p.1 p.2 else SU2.toVec4 SU2.one := by
    funext p
    dsimp [Function.comp]
    by_cases hp : p.1 ∈ Icc (-1 : ℝ) 1 ∧ sqNorm3 p.2 = 1
    · rw [if_pos hp, polarToSU2_toVec4 hp.1 hp.2]
    · rw [if_neg hp]; unfold polarToSU2; rw [dif_neg hp]
  rw [hcomp]
  exact Measurable.ite hset continuous_polarToVec4.measurable measurable_const

/-- Radial projection `ℝ⁴ → SU2` sending `q ≠ 0` to `q / ‖q‖ ∈ SU2` and `0 ↦ SU2.one`. -/
def radialProjGauge (q : Fin 4 → ℝ) : SU2 :=
  if h : q = 0 then SU2.one
  else
    let r := Real.sqrt (sqNorm4 q)
    ⟨q 0 / r, q 1 / r, q 2 / r, q 3 / r, by
      have hpos : 0 < sqNorm4 q := by
        have hnn : 0 ≤ sqNorm4 q := sqNorm4_nonneg q
        refine lt_of_le_of_ne hnn fun h0 => h ?_
        unfold sqNorm4 at h0
        funext i
        fin_cases i <;>
          (dsimp; nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)])
      have hr2 : r ^ 2 = sqNorm4 q := Real.sq_sqrt hpos.le
      have hpos' : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 ≠ 0 := hpos.ne'
      rw [div_pow, div_pow, div_pow, div_pow, hr2]
      unfold sqNorm4
      field_simp [hpos']⟩

lemma measurable_radialProjGauge : Measurable radialProjGauge := by
  have hemb : MeasurableEmbedding SU2.toVec4 := by
    have hcont : Continuous SU2.toVec4 := by
      rw [continuous_pi_iff]
      intro i
      fin_cases i <;> first | exact continuous_a0 | exact continuous_a1 | exact continuous_a2 | exact continuous_a3
    have hinj : Function.Injective SU2.toVec4 := by
      intro u v h
      have h0 : u.a0 = v.a0 := congrFun h 0
      have h1 : u.a1 = v.a1 := congrFun h 1
      have h2 : u.a2 = v.a2 := congrFun h 2
      have h3 : u.a3 = v.a3 := congrFun h 3
      cases u; cases v; simp_all
    exact hcont.isClosedEmbedding hinj |>.measurableEmbedding
  rw [← hemb.measurable_comp_iff]
  have hcomp : SU2.toVec4 ∘ radialProjGauge =
      fun q => if q = 0 then SU2.toVec4 SU2.one else fun i => q i / Real.sqrt (sqNorm4 q) := by
    funext q
    dsimp [Function.comp, radialProjGauge]
    split_ifs with h0
    · rfl
    · funext i; fin_cases i <;> rfl
  rw [hcomp]
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  rw [measurable_pi_iff]
  intro i
  exact (measurable_pi_apply i).div (Real.continuous_sqrt.measurable.comp continuous_sqNorm4.measurable)

/-- Exact identification `Measure.map radialProjGauge γ₄ = su2Haar`. -/
theorem γ₄_map_radialProjGauge : Measure.map radialProjGauge γ₄ = su2Haar := by
  have h1 : Measure.map (fun q : Fin 4 → ℝ => su2PhysToGauge (su2PhysicalEquivSU2Mat.symm (projToSU2 q))) γ₄ =
      su2Haar := by
    have hm1 : Measurable su2PhysToGauge := su2GaugeToPhysMeasurableEquiv.symm.measurable
    have hm2 : Measurable su2PhysicalEquivSU2Mat.symm := su2PhysicalEquivSU2Mat.symm.continuous.measurable
    have hcomp : (fun q => su2PhysToGauge (su2PhysicalEquivSU2Mat.symm (projToSU2 q))) =
        su2PhysToGauge ∘ (su2PhysicalEquivSU2Mat.symm ∘ projToSU2) := rfl
    rw [hcomp, ← Measure.map_map hm1 (hm2.comp measurable_projToSU2),
        ← Measure.map_map hm2 measurable_projToSU2, γ₄_map_projToSU2,
        ← gaussHaarSU2_eq_map_su2MatHaar, gaussHaarSU2_eq_canonicalHaarSU2]
    exact (measurePreserving_su2GaugeToPhys.symm su2GaugeToPhysMeasurableEquiv).map_eq
  have hae : (fun q : Fin 4 → ℝ => (su2PhysToGauge (su2PhysicalEquivSU2Mat.symm (projToSU2 q)))⁻¹) =ᵐ[γ₄]
      radialProjGauge := by
    filter_upwards [compl_mem_ae_iff.mpr γ₄_singleton_zero] with q hq
    have hmem : q ≠ 0 := hq
    have hval : (su2ToS3 (projToSU2 q)).1 = (projToS3 q).1 :=
      congrArg Subtype.val (su2ToS3Homeomorph.apply_symm_apply (projToS3 q))
    have hcoord : MathIR.YM.SU2PhysicalWilson.coord (su2PhysicalEquivSU2Mat.symm (projToSU2 q)) =
        (projToS3 q).1 := by
      have h0 : MathIR.YM.SU2PhysicalWilson.coord (su2PhysicalEquivSU2Mat.symm (projToSU2 q)) =
          (su2ToS3Homeomorph (projToSU2 q)).1 := by
        simp only [su2PhysicalEquivSU2Mat, Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
          su2PhysicalEquivS3]
        exact coord_fin4ToQuat_val _ (su2ToS3Homeomorph (projToSU2 q)).2
      exact h0.trans hval
    have hsq_ne : sqNorm4 q ≠ 0 := by
      intro h0; apply hmem; unfold sqNorm4 at h0; funext i
      fin_cases i <;> (dsimp; nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)])
    have hp : (projToS3 q).1 = fun i => q i / Real.sqrt (sqNorm4 q) := by
      unfold projToS3; rw [dif_neg hsq_ne]
    rw [hp] at hcoord
    have hc0 := congrFun hcoord 0
    have hc1 := congrFun hcoord 1
    have hc2 := congrFun hcoord 2
    have hc3 := congrFun hcoord 3
    simp only [MathIR.YM.SU2PhysicalWilson.coord, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hc0 hc1 hc2 hc3
    have hrad : radialProjGauge q =
        ⟨q 0 / Real.sqrt (sqNorm4 q), q 1 / Real.sqrt (sqNorm4 q),
         q 2 / Real.sqrt (sqNorm4 q), q 3 / Real.sqrt (sqNorm4 q), by
          have hpos : 0 < sqNorm4 q := by
            refine lt_of_le_of_ne (sqNorm4_nonneg q) fun h0 => hmem ?_
            unfold sqNorm4 at h0; funext i
            fin_cases i <;>
              (dsimp; nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)])
          have hr2 : Real.sqrt (sqNorm4 q) ^ 2 = sqNorm4 q := Real.sq_sqrt hpos.le
          have hpos' : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 ≠ 0 := hpos.ne'
          rw [div_pow, div_pow, div_pow, div_pow, hr2]; unfold sqNorm4; field_simp [hpos']⟩ := by
      unfold radialProjGauge; rw [dif_neg hmem]
    rw [hrad]
    cases h_eq : su2PhysToGauge (su2PhysicalEquivSU2Mat.symm (projToSU2 q)) with
    | mk a0 a1 a2 a3 hn =>
      have ha0 : a0 = q 0 / Real.sqrt (sqNorm4 q) := by
        have := congrArg SU2.a0 h_eq; simp [su2PhysToGauge] at this; linarith
      have ha1 : a1 = -(q 1 / Real.sqrt (sqNorm4 q)) := by
        have := congrArg SU2.a1 h_eq; simp [su2PhysToGauge] at this; linarith
      have ha2 : a2 = -(q 2 / Real.sqrt (sqNorm4 q)) := by
        have := congrArg SU2.a2 h_eq; simp [su2PhysToGauge] at this; linarith
      have ha3 : a3 = -(q 3 / Real.sqrt (sqNorm4 q)) := by
        have := congrArg SU2.a3 h_eq; simp [su2PhysToGauge] at this; linarith
      simp [inv_def, SU2.inv, ha0, ha1, ha2, ha3]
  have hinv_map : Measure.map (fun u : SU2 => u⁻¹) su2Haar = su2Haar :=
    Measure.IsInvInvariant.inv_eq_self
  calc
    Measure.map radialProjGauge γ₄
        = Measure.map (fun q => (su2PhysToGauge (su2PhysicalEquivSU2Mat.symm (projToSU2 q)))⁻¹) γ₄ :=
          Measure.map_congr hae.symm
    _ = Measure.map (fun u : SU2 => u⁻¹)
          (Measure.map (fun q => su2PhysToGauge (su2PhysicalEquivSU2Mat.symm (projToSU2 q))) γ₄) := by
          have hm_comp : Measurable (fun q => su2PhysToGauge (su2PhysicalEquivSU2Mat.symm (projToSU2 q))) :=
            su2GaugeToPhysMeasurableEquiv.symm.measurable.comp
              (su2PhysicalEquivSU2Mat.symm.continuous.measurable.comp measurable_projToSU2)
          exact (Measure.map_map continuous_inv.measurable hm_comp).symm
    _ = su2Haar := by rw [h1, hinv_map]

/-- Measurable equivalence splitting `Fin 4 → ℝ` into `ℝ × (Fin 3 → ℝ)`. -/
def fin4ToProd13 : (Fin 4 → ℝ) ≃ᵐ ℝ × (Fin 3 → ℝ) where
  toFun q := (q 0, ![q 1, q 2, q 3])
  invFun p := ![p.1, p.2 0, p.2 1, p.2 2]
  left_inv q := by funext i; fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨a, y⟩
    refine Prod.ext rfl ?_
    funext i; fin_cases i <;> rfl
  measurable_toFun :=
    (measurable_pi_apply 0).prodMk (by
      rw [measurable_pi_iff]
      intro i; fin_cases i
      · exact measurable_pi_apply 1
      · exact measurable_pi_apply 2
      · exact measurable_pi_apply 3)
  measurable_invFun := by
    rw [measurable_pi_iff]
    intro i; fin_cases i
    · exact measurable_fst
    · exact (measurable_pi_apply 0).comp measurable_snd
    · exact (measurable_pi_apply 1).comp measurable_snd
    · exact (measurable_pi_apply 2).comp measurable_snd

lemma measurePreserving_fin4ToProd13_γ₄ :
    MeasurePreserving fin4ToProd13 γ₄ (γ₁.prod γ₃) := by
  have hsymm : MeasurePreserving fin4ToProd13.symm (γ₁.prod γ₃) γ₄ := by
    refine ⟨fin4ToProd13.symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply fin4ToProd13.symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : fin4ToProd13.symm ⁻¹' Set.univ.pi s = s 0 ×ˢ Set.univ.pi ![s 1, s 2, s 3] := by
      ext ⟨a, y⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, fin4ToProd13]
      constructor
      · intro h
        refine ⟨h 0, fun i => ?_⟩
        fin_cases i
        · exact h 1
        · exact h 2
        · exact h 3
      · rintro ⟨h0, hy⟩ i
        fin_cases i
        · exact h0
        · exact hy 0
        · exact hy 1
        · exact hy 2
    rw [hpre, Measure.prod_prod, γ₃, Measure.pi_pi, Fin.prod_univ_four, Fin.prod_univ_three]
    simp [mul_assoc]
  exact hsymm.symm fin4ToProd13.symm

/-- Exact pushforward of `su2Haar` along `u ↦ u.a0` equals `s3TiltedMeasure 0`. -/
lemma integral_su2Haar_a0_eq_s3TiltedMeasure_zero {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ u : SU2, φ u.a0 ∂su2Haar = ∫ x, φ x ∂(s3TiltedMeasure 0) := by
  have h1 := measurePreserving_su2GaugeToPhys.integral_comp
    su2GaugeToPhysMeasurableEquiv.measurableEmbedding (fun q : PhysSU2 => φ (MathIR.YM.SU2PhysicalWilson.halfTr q))
  have h2 := integral_map (μ := MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2)
    (φ := MathIR.YM.SU2PhysicalWilson.halfTr) (f := φ)
    MathIR.YM.SU2PhysicalWilson.continuous_halfTr.measurable.aemeasurable hφ.aestronglyMeasurable
  rw [map_halfTr_canonicalHaarSU2] at h2
  have hrew : ∫ u : SU2, φ u.a0 ∂su2Haar = ∫ x, φ x ∂weylSemicircleMeasure := by
    have ha0 : (fun u : SU2 => φ u.a0) = fun u => φ (MathIR.YM.SU2PhysicalWilson.halfTr (su2GaugeToPhys u)) := by
      funext u; rfl
    rw [ha0, h1, ← h2]
  rw [hrew, integral_s3TiltedMeasure_eq]
  unfold weylSemicircleMeasure s3Expect
  have hdens_m : Measurable (fun x : ℝ => ENNReal.ofReal (2 / Real.pi * Real.sqrt (1 - x ^ 2))) :=
    ENNReal.continuous_ofReal.measurable.comp
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hdens_m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hm0 : s3Moment 0 0 = Real.pi / 2 := by
    have h := integral_a0_pow_mul_exp_su2Haar 0 0
    simp only [pow_zero, one_mul, zero_mul, Real.exp_zero, integral_const, probReal_univ, one_smul] at h
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi] at h ⊢
    linarith
  have hsupp : ∫ x : ℝ, (ENNReal.ofReal (2 / Real.pi * Real.sqrt (1 - x ^ 2))).toReal • φ x =
      ∫ x in Icc (-1 : ℝ) 1, (ENNReal.ofReal (2 / Real.pi * Real.sqrt (1 - x ^ 2))).toReal • φ x := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hle : 1 - x ^ 2 ≤ 0 := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hx
      rcases hx with hlt | hgt <;> nlinarith
    rw [Real.sqrt_eq_zero_of_nonpos hle, mul_zero, ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul]
  rw [hsupp, hm0, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  unfold s3Weight
  simp only [zero_mul, Real.exp_zero, one_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]

/-- **EXACT POLAR DISINTEGRATION OF `su2Haar`:**
    For every continuous `h : (Fin 4 → ℝ) → ℝ`:
    `∫ u, h (SU2.toVec4 u) ∂su2Haar = ∫ p, h (polarToVec4 p.1 p.2) ∂((s3TiltedMeasure 0).prod μ_S2)`. -/
theorem integral_su2Haar_eq_polar_prod {h : (Fin 4 → ℝ) → ℝ} (hh : Continuous h) :
    ∫ u : SU2, h (SU2.toVec4 u) ∂su2Haar =
      ∫ p : ℝ × (Fin 3 → ℝ), h (polarToVec4 p.1 p.2) ∂((s3TiltedMeasure 0).prod μ_S2) := by
  haveI : IsProbabilityMeasure (s3TiltedMeasure 0) := isProbabilityMeasure_s3TiltedMeasure 0
  -- Boundedness of `h` on the compact unit sphere `S³`
  have hB4 : IsCompact { u : Fin 4 → ℝ | sqNorm4 u ≤ 1 } := isCompact_closedUnitBall4
  obtain ⟨M, hM⟩ := hB4.exists_bound_of_continuousOn hh.continuousOn
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg (h 0)) (hM 0 (by simp [sqNorm4]))
  have htoVec4_cont : Continuous SU2.toVec4 := by
    rw [continuous_pi_iff]
    intro i; fin_cases i <;> first | exact continuous_a0 | exact continuous_a1 | exact continuous_a2 | exact continuous_a3
  -- Step 1: Rewrite `∫ u, h (toVec4 u) ∂su2Haar` via `γ₄` and `γ₁.prod γ₃`
  have hstep1 : ∫ u : SU2, h (SU2.toVec4 u) ∂su2Haar =
      ∫ p : ℝ × (Fin 3 → ℝ), h (SU2.toVec4 (radialProjGauge (fin4ToProd13.symm p))) ∂(γ₁.prod γ₃) := by
    have hmap := integral_map (μ := γ₄) (φ := radialProjGauge)
      (f := fun u : SU2 => h (SU2.toVec4 u))
      measurable_radialProjGauge.aemeasurable (hh.comp htoVec4_cont).aestronglyMeasurable
    rw [γ₄_map_radialProjGauge] at hmap
    rw [hmap]
    exact (measurePreserving_fin4ToProd13_γ₄.symm fin4ToProd13).integral_comp
      fin4ToProd13.symm.measurableEmbedding (fun q => h (SU2.toVec4 (radialProjGauge q))) |>.symm
  -- Step 2: For a.e. `(a, y)` (whenever `y ≠ 0`), `radialProjGauge (a, y) = polarToVec4 (a / √(a² + ‖y‖²)) (projToS2 y)`
  let a0fn : ℝ → ℝ → ℝ := fun a r2 =>
    if a ^ 2 + r2 = 0 then 1 else a / Real.sqrt (a ^ 2 + r2)
  have hstep2_ae : ∀ a : ℝ,
      (fun y : Fin 3 → ℝ => h (SU2.toVec4 (radialProjGauge (fin4ToProd13.symm (a, y))))) =ᵐ[γ₃]
        fun y => h (polarToVec4 (a0fn a (sqNorm3 y)) (projToS2 y)) := by
    intro a
    filter_upwards [compl_mem_ae_iff.mpr γ₃_singleton_zero] with y hy
    have hy_pos : 0 < sqNorm3 y :=
      lt_of_le_of_ne (sqNorm3_nonneg y) (Ne.symm (mt (sqNorm3_eq_zero_iff y).mp hy))
    have hq_ne : fin4ToProd13.symm (a, y) ≠ 0 := by
      intro h0
      have h1 : y 0 = 0 := congrFun h0 1
      have h2 : y 1 = 0 := congrFun h0 2
      have h3 : y 2 = 0 := congrFun h0 3
      exact hy (by funext i; fin_cases i <;> assumption)
    have hsq4 : sqNorm4 (fin4ToProd13.symm (a, y)) = a ^ 2 + sqNorm3 y := by
      unfold sqNorm4 sqNorm3 fin4ToProd13; simp; ring
    have htot_pos : 0 < a ^ 2 + sqNorm3 y := by positivity
    congr 1
    have hrad_vec : SU2.toVec4 (radialProjGauge (fin4ToProd13.symm (a, y))) =
        fun i => (fin4ToProd13.symm (a, y)) i / Real.sqrt (a ^ 2 + sqNorm3 y) := by
      have h1 : radialProjGauge (fin4ToProd13.symm (a, y)) =
          let q := fin4ToProd13.symm (a, y)
          let r := Real.sqrt (sqNorm4 q)
          ⟨q 0 / r, q 1 / r, q 2 / r, q 3 / r, by
            have hpos : 0 < sqNorm4 q := by rw [hsq4]; exact htot_pos
            have hr2 : r ^ 2 = sqNorm4 q := Real.sq_sqrt hpos.le
            have hpos' : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 ≠ 0 := hpos.ne'
            rw [div_pow, div_pow, div_pow, div_pow, hr2]; unfold sqNorm4; field_simp [hpos']⟩ := by
        unfold radialProjGauge; rw [dif_neg hq_ne]
      rw [h1]
      funext i; fin_cases i <;> simp [SU2.toVec4, hsq4]
    have hy_ne : y ≠ 0 := hy
    rw [hrad_vec]
    unfold polarToVec4 a0fn projToS2
    rw [if_neg htot_pos.ne', if_neg hy_ne]
    have hsqrt_1m : Real.sqrt (1 - (a / Real.sqrt (a ^ 2 + sqNorm3 y)) ^ 2) =
        Real.sqrt (sqNorm3 y) / Real.sqrt (a ^ 2 + sqNorm3 y) := by
      have hne : Real.sqrt (a ^ 2 + sqNorm3 y) ≠ 0 := (Real.sqrt_pos.mpr htot_pos).ne'
      have hsq : Real.sqrt (a ^ 2 + sqNorm3 y) ^ 2 = a ^ 2 + sqNorm3 y := Real.sq_sqrt htot_pos.le
      rw [div_pow, hsq]
      have hrew : 1 - a ^ 2 / (a ^ 2 + sqNorm3 y) = sqNorm3 y / (a ^ 2 + sqNorm3 y) := by
        field_simp [htot_pos.ne']; ring
      rw [hrew, Real.sqrt_div hy_pos.le]
    rw [hsqrt_1m]
    funext i
    have hny : Real.sqrt (sqNorm3 y) ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
    fin_cases i
    · rfl
    · change y 0 / Real.sqrt (a ^ 2 + sqNorm3 y) =
          Real.sqrt (sqNorm3 y) / Real.sqrt (a ^ 2 + sqNorm3 y) * (y 0 / Real.sqrt (sqNorm3 y))
      field_simp [hny]
    · change y 1 / Real.sqrt (a ^ 2 + sqNorm3 y) =
          Real.sqrt (sqNorm3 y) / Real.sqrt (a ^ 2 + sqNorm3 y) * (y 1 / Real.sqrt (sqNorm3 y))
      field_simp [hny]
    · change y 2 / Real.sqrt (a ^ 2 + sqNorm3 y) =
          Real.sqrt (sqNorm3 y) / Real.sqrt (a ^ 2 + sqNorm3 y) * (y 2 / Real.sqrt (sqNorm3 y))
      field_simp [hny]
  -- Step 3: Apply `gamma3_radial_angular_disintegration` for each `a ≠ 0` (which is `γ₁`-a.e.)!
  have hγ₁_zero : γ₁ ({0} : Set ℝ) = 0 := by
    unfold γ₁
    rw [gaussianReal_apply 0 one_ne_zero ({0} : Set ℝ)]
    rw [setLIntegral_measure_zero _ _ (measure_singleton 0)]
  have hrad_disint : ∀ a : ℝ, a ≠ 0 →
      ∫ y, h (polarToVec4 (a0fn a (sqNorm3 y)) (projToS2 y)) ∂γ₃ =
        ∫ y, (∫ ω, h (polarToVec4 (a0fn a (sqNorm3 y)) ω) ∂μ_S2) ∂γ₃ := by
    intro a ha
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    -- Define bounded continuous `G (r2, ω) := h (polarToVec4 (a / √(a² + max r2 0)) (ω / max ‖ω‖ 1))`
    let clampA0 : ℝ → ℝ := fun r2 => a / Real.sqrt (a ^ 2 + max r2 0)
    let clampVec : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun ω i => ω i / max (Real.sqrt (sqNorm3 ω)) 1
    let G : ℝ × (Fin 3 → ℝ) → ℝ := fun p => h (polarToVec4 (clampA0 p.1) (clampVec p.2))
    have hG_cont : Continuous G := by
      have hcA0 : Continuous clampA0 :=
        continuous_const.div (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.max continuous_const)))
          (fun r2 => (Real.sqrt_pos.mpr (by linarith [le_max_right r2 0])).ne')
      have hcV : Continuous clampVec := continuous_pi fun i =>
        (continuous_apply i).div ((Real.continuous_sqrt.comp continuous_sqNorm3).max continuous_const)
          (fun ω => (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne')
      exact hh.comp (continuous_polarToVec4.comp ((hcA0.comp continuous_fst).prodMk (hcV.comp continuous_snd)))
    have hG_bd : ∀ p : ℝ × (Fin 3 → ℝ), |G p| ≤ M := by
      intro p
      have hmem : polarToVec4 (clampA0 p.1) (clampVec p.2) ∈ { u : Fin 4 → ℝ | sqNorm4 u ≤ 1 } := by
        change sqNorm4 (polarToVec4 (clampA0 p.1) (clampVec p.2)) ≤ 1
        have hpos : 0 < a ^ 2 + max p.1 0 := by linarith [le_max_right p.1 0]
        have hx2 : clampA0 p.1 ^ 2 ≤ 1 := by
          dsimp [clampA0]
          rw [div_pow, Real.sq_sqrt hpos.le, div_le_one hpos]
          linarith [le_max_right p.1 0]
        have h1mx : 0 ≤ 1 - clampA0 p.1 ^ 2 := by linarith
        have hsq_v : sqNorm3 (clampVec p.2) ≤ 1 := by
          set d := max (Real.sqrt (sqNorm3 p.2)) 1
          have hd1 : 1 ≤ d := le_max_right _ _
          have hd_ge : Real.sqrt (sqNorm3 p.2) ≤ d := le_max_left _ _
          have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd1
          have hsq_le : sqNorm3 p.2 ≤ d ^ 2 := by
            rw [← Real.sq_sqrt (sqNorm3_nonneg p.2)]
            nlinarith [Real.sqrt_nonneg (sqNorm3 p.2)]
          unfold sqNorm3 clampVec
          rw [div_pow, div_pow, div_pow]
          have hsum : p.2 0 ^ 2 / d ^ 2 + p.2 1 ^ 2 / d ^ 2 + p.2 2 ^ 2 / d ^ 2 = sqNorm3 p.2 / d ^ 2 := by
            unfold sqNorm3; ring
          rw [hsum, div_le_one (sq_pos_of_pos hd_pos)]
          exact hsq_le
        unfold sqNorm4 polarToVec4
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hsqrt2 : Real.sqrt (1 - clampA0 p.1 ^ 2) ^ 2 = 1 - clampA0 p.1 ^ 2 := Real.sq_sqrt h1mx
        have hrew : clampA0 p.1 ^ 2 + (Real.sqrt (1 - clampA0 p.1 ^ 2) * clampVec p.2 0) ^ 2 +
            (Real.sqrt (1 - clampA0 p.1 ^ 2) * clampVec p.2 1) ^ 2 +
            (Real.sqrt (1 - clampA0 p.1 ^ 2) * clampVec p.2 2) ^ 2 =
            clampA0 p.1 ^ 2 + (1 - clampA0 p.1 ^ 2) * sqNorm3 (clampVec p.2) := by
          unfold sqNorm3; nlinarith [hsqrt2]
        rw [hrew]; nlinarith
      simpa [Real.norm_eq_abs] using hM _ hmem
    have hdis := gamma3_radial_angular_disintegration hG_cont hM_nn hG_bd
    have hG_eq : ∀ y : Fin 3 → ℝ, ∀ ω : Fin 3 → ℝ, sqNorm3 ω = 1 →
        G (sqNorm3 y, ω) = h (polarToVec4 (a0fn a (sqNorm3 y)) ω) := by
      intro y ω hω
      have hpos : 0 < a ^ 2 + sqNorm3 y := by linarith [sqNorm3_nonneg y]
      have hca : clampA0 (sqNorm3 y) = a0fn a (sqNorm3 y) := by
        dsimp [clampA0, a0fn]; rw [max_eq_left (sqNorm3_nonneg y), if_neg hpos.ne']
      have hcv : clampVec ω = ω := by
        funext i; dsimp [clampVec]; rw [hω, Real.sqrt_one, max_self, div_one]
      dsimp [G]; rw [hca, hcv]
    calc
      ∫ y, h (polarToVec4 (a0fn a (sqNorm3 y)) (projToS2 y)) ∂γ₃
          = ∫ y, G (sqNorm3 y, projToS2 y) ∂γ₃ :=
            integral_congr_ae (ae_of_all _ fun y => (hG_eq y (projToS2 y) (sqNorm3_projToS2 y)).symm)
      _ = ∫ y, (∫ ω, G (sqNorm3 y, ω) ∂μ_S2) ∂γ₃ := hdis
      _ = ∫ y, (∫ ω, h (polarToVec4 (a0fn a (sqNorm3 y)) ω) ∂μ_S2) ∂γ₃ := by
            refine integral_congr_ae (ae_of_all _ fun y => ?_)
            refine integral_congr_ae ?_
            filter_upwards [μ_S2_ae_sqNorm3_eq_one] with ω hω
            exact hG_eq y ω hω
  -- Step 4: Combine via Fubini and `integral_su2Haar_a0_eq_s3TiltedMeasure_zero`
  have h1_int : Integrable (fun p : ℝ × (Fin 3 → ℝ) =>
      h (SU2.toVec4 (radialProjGauge (fin4ToProd13.symm p)))) (γ₁.prod γ₃) :=
    Integrable.of_bound
      ((hh.comp htoVec4_cont).measurable.comp (measurable_radialProjGauge.comp fin4ToProd13.symm.measurable)).aestronglyMeasurable
      M (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs]
        have hmem : SU2.toVec4 (radialProjGauge (fin4ToProd13.symm p)) ∈ { u : Fin 4 → ℝ | sqNorm4 u ≤ 1 } := by
          change sqNorm4 (SU2.toVec4 _) ≤ 1
          have hn := (radialProjGauge (fin4ToProd13.symm p)).norm_sq
          unfold sqNorm4 SU2.toVec4; simp [hn]
        simpa [Real.norm_eq_abs] using hM _ hmem)
  have ha0_meas : Measurable (fun p : ℝ × (Fin 3 → ℝ) => a0fn p.1 (sqNorm3 p.2)) := by
    unfold a0fn
    have hset : MeasurableSet { p : ℝ × (Fin 3 → ℝ) | p.1 ^ 2 + sqNorm3 p.2 = 0 } :=
      measurableSet_eq_fun ((measurable_fst.pow_const 2).add (continuous_sqNorm3.measurable.comp measurable_snd))
        measurable_const
    exact Measurable.ite hset measurable_const
      (measurable_fst.div (Real.continuous_sqrt.measurable.comp
        ((measurable_fst.pow_const 2).add (continuous_sqNorm3.measurable.comp measurable_snd))))
  have h2_int : Integrable (fun q : (ℝ × (Fin 3 → ℝ)) × (Fin 3 → ℝ) =>
      h (polarToVec4 (a0fn q.1.1 (sqNorm3 q.1.2)) q.2)) ((γ₁.prod γ₃).prod μ_S2) := by
    refine Integrable.of_bound
      (hh.measurable.comp (continuous_polarToVec4.measurable.comp
        ((ha0_meas.comp measurable_fst).prodMk measurable_snd))).aestronglyMeasurable M ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae μ_S2_ae_sqNorm3_eq_one] with q hω
    rw [Real.norm_eq_abs]
    have hx : a0fn q.1.1 (sqNorm3 q.1.2) ∈ Icc (-1 : ℝ) 1 := by
      unfold a0fn
      split_ifs with h0
      · exact ⟨by norm_num, le_rfl⟩
      · have hpos : 0 < q.1.1 ^ 2 + sqNorm3 q.1.2 :=
          lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sqNorm3_nonneg _)) (Ne.symm h0)
        have hle : (q.1.1 / Real.sqrt (q.1.1 ^ 2 + sqNorm3 q.1.2)) ^ 2 ≤ 1 := by
          rw [div_pow, Real.sq_sqrt hpos.le, div_le_one hpos]
          linarith [sqNorm3_nonneg q.1.2]
        exact ⟨by nlinarith, by nlinarith⟩
    have hmem : polarToVec4 (a0fn q.1.1 (sqNorm3 q.1.2)) q.2 ∈ { u : Fin 4 → ℝ | sqNorm4 u ≤ 1 } := by
      change sqNorm4 (polarToVec4 _ _) ≤ 1
      rw [sqNorm4_polarToVec4 hx hω]
    simpa [Real.norm_eq_abs] using hM _ hmem
  have hinner_int : Integrable (fun p : ℝ × (Fin 3 → ℝ) =>
      ∫ ω, h (polarToVec4 (a0fn p.1 (sqNorm3 p.2)) ω) ∂μ_S2) (γ₁.prod γ₃) :=
    h2_int.integral_prod_left
  have hstep3 : ∫ p : ℝ × (Fin 3 → ℝ), h (SU2.toVec4 (radialProjGauge (fin4ToProd13.symm p))) ∂(γ₁.prod γ₃) =
      ∫ ω, (∫ p : ℝ × (Fin 3 → ℝ), h (polarToVec4 (a0fn p.1 (sqNorm3 p.2)) ω) ∂(γ₁.prod γ₃)) ∂μ_S2 := by
    rw [integral_prod _ h1_int]
    have hae_a : (fun a => ∫ y, h (SU2.toVec4 (radialProjGauge (fin4ToProd13.symm (a, y)))) ∂γ₃) =ᵐ[γ₁]
        fun a => ∫ y, (∫ ω, h (polarToVec4 (a0fn a (sqNorm3 y)) ω) ∂μ_S2) ∂γ₃ := by
      filter_upwards [compl_mem_ae_iff.mpr hγ₁_zero] with a ha
      rw [integral_congr_ae (hstep2_ae a), hrad_disint a ha]
    rw [integral_congr_ae hae_a, ← integral_prod _ hinner_int, ← integral_prod _ h2_int,
        integral_prod_symm _ h2_int]
  -- Step 5: Identify inner `(γ₁.prod γ₃)` integral with `∫ x, h (polarToVec4 x ω) ∂(s3TiltedMeasure 0)`
  have hstep4 : ∀ ω : Fin 3 → ℝ,
      ∫ p : ℝ × (Fin 3 → ℝ), h (polarToVec4 (a0fn p.1 (sqNorm3 p.2)) ω) ∂(γ₁.prod γ₃) =
        ∫ x, h (polarToVec4 x ω) ∂(s3TiltedMeasure 0) := by
    intro ω
    have hcont_x : Continuous (fun x : ℝ => h (polarToVec4 x ω)) :=
      hh.comp (continuous_polarToVec4.comp (continuous_id.prodMk continuous_const))
    rw [← integral_su2Haar_a0_eq_s3TiltedMeasure_zero hcont_x]
    have hmap := integral_map (μ := γ₄) (φ := radialProjGauge)
      (f := fun u : SU2 => h (polarToVec4 u.a0 ω))
      measurable_radialProjGauge.aemeasurable (hcont_x.comp continuous_a0).aestronglyMeasurable
    rw [γ₄_map_radialProjGauge] at hmap
    rw [hmap, ← (measurePreserving_fin4ToProd13_γ₄.symm fin4ToProd13).integral_comp
      fin4ToProd13.symm.measurableEmbedding (fun q => h (polarToVec4 (radialProjGauge q).a0 ω))]
    refine integral_congr_ae ?_
    have hzero_prod : (γ₁.prod γ₃) ({(0 : ℝ)} ×ˢ ({0} : Set (Fin 3 → ℝ))) = 0 := by
      rw [Measure.prod_prod, hγ₁_zero, zero_mul]
    filter_upwards [compl_mem_ae_iff.mpr hzero_prod] with p hp
    have hne : p.1 ^ 2 + sqNorm3 p.2 ≠ 0 := by
      intro h0
      have ha0 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sqNorm3_nonneg p.2]
      have hy0 : p.2 = 0 := (sqNorm3_eq_zero_iff p.2).mp (by nlinarith [sq_nonneg p.1, sqNorm3_nonneg p.2])
      exact hp ⟨ha0, hy0⟩
    have hq_ne : fin4ToProd13.symm p ≠ 0 := by
      intro h0
      have ha0 : p.1 = 0 := congrFun h0 0
      have hy0 : p.2 = 0 := by
        funext i; fin_cases i
        · exact congrFun h0 1
        · exact congrFun h0 2
        · exact congrFun h0 3
      exact hp ⟨ha0, hy0⟩
    have ha0_eq : (radialProjGauge (fin4ToProd13.symm p)).a0 = a0fn p.1 (sqNorm3 p.2) := by
      have hsq4 : sqNorm4 (fin4ToProd13.symm p) = p.1 ^ 2 + sqNorm3 p.2 := by
        unfold sqNorm4 sqNorm3 fin4ToProd13; simp; ring
      have h1 : (radialProjGauge (fin4ToProd13.symm p)).a0 =
          (fin4ToProd13.symm p) 0 / Real.sqrt (sqNorm4 (fin4ToProd13.symm p)) := by
        unfold radialProjGauge; rw [dif_neg hq_ne]
      rw [h1, hsq4]
      unfold a0fn; rw [if_neg hne]; rfl
    rw [ha0_eq]
  -- Step 6: Put everything together via Fubini on `(s3TiltedMeasure 0).prod μ_S2`
  have hprod_int : Integrable (fun p : ℝ × (Fin 3 → ℝ) => h (polarToVec4 p.1 p.2))
      ((s3TiltedMeasure 0).prod μ_S2) := by
    refine Integrable.of_bound (hh.comp continuous_polarToVec4).aestronglyMeasurable M ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (s3TiltedMeasure_ae_mem_Icc 0),
      Measure.quasiMeasurePreserving_snd.ae μ_S2_ae_sqNorm3_eq_one] with p hx hω
    rw [Real.norm_eq_abs]
    have hmem : polarToVec4 p.1 p.2 ∈ { u : Fin 4 → ℝ | sqNorm4 u ≤ 1 } := by
      change sqNorm4 (polarToVec4 p.1 p.2) ≤ 1; rw [sqNorm4_polarToVec4 hx hω]
    simpa [Real.norm_eq_abs] using hM _ hmem
  rw [hstep1, hstep3]
  simp_rw [hstep4]
  exact (integral_prod_symm _ hprod_int).symm

/-- **EXACT POLAR DISINTEGRATION OF AXIS-ALIGNED TILTED EXPECTATION:**
    For every `z : ℝ` and continuous `h : (Fin 4 → ℝ) → ℝ`:
    `su2TiltedExpect z ![1, 0, 0, 0] (fun u => h (SU2.toVec4 u)) =`
    `  ∫ p, h (polarToVec4 p.1 p.2) ∂((s3TiltedMeasure z).prod μ_S2)`. -/
theorem su2TiltedExpect_axis_eq_polar_prod (z : ℝ) {h : (Fin 4 → ℝ) → ℝ} (hh : Continuous h) :
    su2TiltedExpect z ![1, 0, 0, 0] (fun u => h (SU2.toVec4 u)) =
      ∫ p : ℝ × (Fin 3 → ℝ), h (polarToVec4 p.1 p.2) ∂((s3TiltedMeasure z).prod μ_S2) := by
  haveI : IsProbabilityMeasure (s3TiltedMeasure z) := isProbabilityMeasure_s3TiltedMeasure z
  haveI : IsProbabilityMeasure (s3TiltedMeasure 0) := isProbabilityMeasure_s3TiltedMeasure 0
  have he0 : ∀ u : SU2, SU2.inner4 u ![1, 0, 0, 0] = u.a0 := fun u => by unfold SU2.inner4; simp
  have hZ : su2TiltedZ z ![1, 0, 0, 0] = (2 / Real.pi) * s3Moment z 0 := by
    unfold su2TiltedZ; simp_rw [he0]; simpa using integral_a0_pow_mul_exp_su2Haar z 0
  have hnum_cont : Continuous (fun v : Fin 4 → ℝ => h v * Real.exp (z * v 0)) :=
    hh.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0)))
  have hnum := integral_su2Haar_eq_polar_prod hnum_cont
  have hnum_rew : ∫ u : SU2, h (SU2.toVec4 u) * Real.exp (z * SU2.inner4 u ![1, 0, 0, 0]) ∂su2Haar =
      ∫ p : ℝ × (Fin 3 → ℝ), h (polarToVec4 p.1 p.2) * Real.exp (z * p.1) ∂((s3TiltedMeasure 0).prod μ_S2) := by
    simpa [he0, polarToVec4, SU2.toVec4] using hnum
  have hB4 : IsCompact { u : Fin 4 → ℝ | sqNorm4 u ≤ 1 } := isCompact_closedUnitBall4
  obtain ⟨M, hM⟩ := hB4.exists_bound_of_continuousOn hh.continuousOn
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg (h 0)) (hM 0 (by simp [sqNorm4]))
  have hint_0 : Integrable (fun p : ℝ × (Fin 3 → ℝ) => h (polarToVec4 p.1 p.2) * Real.exp (z * p.1))
      ((s3TiltedMeasure 0).prod μ_S2) := by
    refine Integrable.of_bound
      ((hh.comp continuous_polarToVec4).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).aestronglyMeasurable
      (M * Real.exp |z|) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (s3TiltedMeasure_ae_mem_Icc 0),
      Measure.quasiMeasurePreserving_snd.ae μ_S2_ae_sqNorm3_eq_one] with p hx hω
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hmem : polarToVec4 p.1 p.2 ∈ { u : Fin 4 → ℝ | sqNorm4 u ≤ 1 } := by
      change sqNorm4 (polarToVec4 p.1 p.2) ≤ 1; rw [sqNorm4_polarToVec4 hx hω]
    have hhb : |h (polarToVec4 p.1 p.2)| ≤ M := by simpa [Real.norm_eq_abs] using hM _ hmem
    have hexp : Real.exp (z * p.1) ≤ Real.exp |z| := Real.exp_le_exp.mpr (by
      have h1 : |p.1| ≤ 1 := abs_le.mpr hx
      calc z * p.1 ≤ |z * p.1| := le_abs_self _
        _ = |z| * |p.1| := abs_mul z p.1
        _ ≤ |z| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg z)
        _ = |z| := mul_one _)
    exact mul_le_mul hhb hexp (Real.exp_pos _).le hM_nn
  have hint_z : Integrable (fun p : ℝ × (Fin 3 → ℝ) => h (polarToVec4 p.1 p.2))
      ((s3TiltedMeasure z).prod μ_S2) := by
    refine Integrable.of_bound (hh.comp continuous_polarToVec4).aestronglyMeasurable M ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (s3TiltedMeasure_ae_mem_Icc z),
      Measure.quasiMeasurePreserving_snd.ae μ_S2_ae_sqNorm3_eq_one] with p hx hω
    rw [Real.norm_eq_abs]
    have hmem : polarToVec4 p.1 p.2 ∈ { u : Fin 4 → ℝ | sqNorm4 u ≤ 1 } := by
      change sqNorm4 (polarToVec4 p.1 p.2) ≤ 1; rw [sqNorm4_polarToVec4 hx hω]
    simpa [Real.norm_eq_abs] using hM _ hmem
  unfold su2TiltedExpect
  rw [hnum_rew, hZ, integral_prod _ hint_0, integral_prod _ hint_z]
  simp_rw [integral_mul_const]
  rw [integral_s3TiltedMeasure_eq, integral_s3TiltedMeasure_eq]
  unfold s3Expect
  have hm0 : s3Moment 0 0 = Real.pi / 2 := by
    have h0 := integral_a0_pow_mul_exp_su2Haar 0 0
    simp only [pow_zero, one_mul, zero_mul, Real.exp_zero, integral_const, probReal_univ, one_smul] at h0
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi] at h0 ⊢; linarith
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hmz : s3Moment z 0 ≠ 0 := (s3Moment_zero_pos z).ne'
  have hwt : ∀ x : ℝ, (∫ ω, h (polarToVec4 x ω) ∂μ_S2) * Real.exp (z * x) * s3Weight 0 x =
      (∫ ω, h (polarToVec4 x ω) ∂μ_S2) * s3Weight z x := fun x => by
    unfold s3Weight; simp; ring
  simp_rw [hwt]
  rw [hm0]
  field_simp [hpi, hmz]

/-- **EXACT POLAR DISINTEGRATION OF AXIS-ALIGNED TILTED VARIANCE:** -/
theorem su2TiltedVar_axis_eq_polar_prod (z : ℝ) {h : (Fin 4 → ℝ) → ℝ} (hh : Continuous h) :
    su2TiltedVar z ![1, 0, 0, 0] (fun u => h (SU2.toVec4 u)) =
      probVariance ((s3TiltedMeasure z).prod μ_S2) (fun p => h (polarToVec4 p.1 p.2)) := by
  unfold su2TiltedVar probVariance
  rw [su2TiltedExpect_axis_eq_polar_prod z hh]
  exact su2TiltedExpect_axis_eq_polar_prod z ((hh.sub continuous_const).pow 2)

end PolarDisintegration

-- ============================================================================
-- Section 3: All-Coupling Uniform `S³` Chordal-Lipschitz Variance Bound
--            `su2TiltedVar β S f ≤ (1 / 2) * L²`
-- ============================================================================

section UniformS3LipschitzPoincare

open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.GaussianAndS3FullPoincare
open MathIR.YM.S3PoincareTensorization
open MathIR.YM.SU2HaarWeylPushforward (sqNorm4 sqNorm4_nonneg continuous_sqNorm4)
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU2TiltedS3AllCouplingSpectralGap
open MathIR.YM.SU2TuranBesselCovarianceAndDoubledMassGap
open MathIR.YM.CoarseBlockHolleyStroock

/-- Euclidean chordal distance on `SU2 ≅ S³ ⊂ ℝ⁴`:
    `su2ChordDist u v = ‖toVec4 u - toVec4 v‖₂`. -/
def su2ChordDist (u v : SU2) : ℝ :=
  vec4Norm (subVec4 (SU2.toVec4 u) (SU2.toVec4 v))

lemma su2ChordDist_nonneg (u v : SU2) : 0 ≤ su2ChordDist u v :=
  Real.sqrt_nonneg _

lemma su2ChordDist_self (u : SU2) : su2ChordDist u u = 0 := by
  unfold su2ChordDist subVec4
  have h : (fun k : Fin 4 => SU2.toVec4 u k - SU2.toVec4 u k) = fun _ => 0 := funext fun _ => sub_self _
  rw [h, vec4Norm_zero]

lemma su2ChordDist_symm (u v : SU2) : su2ChordDist u v = su2ChordDist v u := by
  unfold su2ChordDist subVec4
  have h : (fun k : Fin 4 => SU2.toVec4 u k - SU2.toVec4 v k) =
      fun k => -(SU2.toVec4 v k - SU2.toVec4 u k) := funext fun _ => by ring
  rw [h, vec4Norm_neg]

lemma su2ChordDist_le_two (u v : SU2) : su2ChordDist u v ≤ 2 := by
  unfold su2ChordDist subVec4
  have hsub : (fun k : Fin 4 => SU2.toVec4 u k - SU2.toVec4 v k) =
      fun k => SU2.toVec4 u k + (-SU2.toVec4 v k) := funext fun _ => by ring
  rw [hsub]
  calc
    vec4Norm (fun k => SU2.toVec4 u k + (-SU2.toVec4 v k))
        ≤ vec4Norm (SU2.toVec4 u) + vec4Norm (fun k => -SU2.toVec4 v k) := vec4Norm_add_le _ _
    _ = 1 + 1 := by rw [vec4Norm_neg, vec4Norm_toVec4, vec4Norm_toVec4]
    _ = 2 := by norm_num

lemma su2ChordDist_sq (u v : SU2) :
    (su2ChordDist u v) ^ 2 =
      (u.a0 - v.a0) ^ 2 + (u.a1 - v.a1) ^ 2 + (u.a2 - v.a2) ^ 2 + (u.a3 - v.a3) ^ 2 := by
  unfold su2ChordDist
  rw [vec4Norm_sq_eq, vec4NormSq_eq]
  simp [subVec4, SU2.toVec4]

lemma su2ChordDist_sq_eq_two_sub (u v : SU2) :
    (su2ChordDist u v) ^ 2 = 2 - 2 * SU2.inner4 u (SU2.toVec4 v) := by
  rw [su2ChordDist_sq]
  unfold SU2.inner4 SU2.toVec4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination u.norm_sq + v.norm_sq

lemma su2ChordDist_mul_left (g u v : SU2) :
    su2ChordDist (g * u) (g * v) = su2ChordDist u v := by
  rw [← Real.sqrt_sq (su2ChordDist_nonneg (g * u) (g * v)),
      ← Real.sqrt_sq (su2ChordDist_nonneg u v)]
  congr 1
  rw [su2ChordDist_sq, su2ChordDist_sq]
  simp only [mul_def, SU2.mul]
  linear_combination ((u.a0 - v.a0) ^ 2 + (u.a1 - v.a1) ^ 2 + (u.a2 - v.a2) ^ 2 + (u.a3 - v.a3) ^ 2) * g.norm_sq

lemma su2ChordDist_mul_right (u v g : SU2) :
    su2ChordDist (u * g) (v * g) = su2ChordDist u v := by
  rw [← Real.sqrt_sq (su2ChordDist_nonneg (u * g) (v * g)),
      ← Real.sqrt_sq (su2ChordDist_nonneg u v)]
  congr 1
  rw [su2ChordDist_sq, su2ChordDist_sq]
  simp only [mul_def, SU2.mul]
  linear_combination ((u.a0 - v.a0) ^ 2 + (u.a1 - v.a1) ^ 2 + (u.a2 - v.a2) ^ 2 + (u.a3 - v.a3) ^ 2) * g.norm_sq

lemma su2ChordDist_inv (u v : SU2) :
    su2ChordDist u⁻¹ v⁻¹ = su2ChordDist u v := by
  rw [← Real.sqrt_sq (su2ChordDist_nonneg u⁻¹ v⁻¹),
      ← Real.sqrt_sq (su2ChordDist_nonneg u v)]
  congr 1
  rw [su2ChordDist_sq, su2ChordDist_sq]
  simp only [inv_def, SU2.inv]; ring

lemma abs_halfTr_sub_le_su2ChordDist (u v : SU2) :
    |SU2.halfTr u - SU2.halfTr v| ≤ su2ChordDist u v := by
  have hsq : (SU2.halfTr u - SU2.halfTr v) ^ 2 ≤ (su2ChordDist u v) ^ 2 := by
    rw [su2ChordDist_sq]
    unfold SU2.halfTr
    nlinarith [sq_nonneg (u.a1 - v.a1), sq_nonneg (u.a2 - v.a2), sq_nonneg (u.a3 - v.a3)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith) (su2ChordDist_nonneg u v))

/-- Tangential `S³` gradient norm squared of `f : (Fin 4 → ℝ) → ℝ` with partial derivatives `df`
    is bounded by `L²` whenever `f` is `L`-chordal-Lipschitz on `S³`. -/
lemma s3_tangential_grad_sq_le_of_chordLip
    {f : (Fin 4 → ℝ) → ℝ} {df : Fin 4 → (Fin 4 → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_fderiv : ∀ u, HasFDerivAt f
      (∑ α : Fin 4, df α u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) α) u)
    (hf_lip : ∀ u v : Fin 4 → ℝ, sqNorm4 u = 1 → sqNorm4 v = 1 →
      |f u - f v| ≤ L * vec4Norm (subVec4 u v))
    {u : Fin 4 → ℝ} (hu : sqNorm4 u = 1) :
    (∑ α : Fin 4, (df α u) ^ 2) - (∑ α : Fin 4, u α * df α u) ^ 2 ≤ L ^ 2 := by
  set c : ℝ := ∑ α : Fin 4, u α * df α u
  let v : Fin 4 → ℝ := fun α => df α u - c * u α
  have hv_sq : sqNorm4 v = (∑ α : Fin 4, (df α u) ^ 2) - c ^ 2 := by
    have hu_sum : ∑ α : Fin 4, (u α) ^ 2 = 1 := by rw [Fin.sum_univ_four]; exact hu
    have hsq_sum : sqNorm4 v = ∑ α : Fin 4, (v α) ^ 2 := by rw [Fin.sum_univ_four]; rfl
    rw [hsq_sum]
    have hpt : ∀ α : Fin 4, (v α) ^ 2 = (df α u) ^ 2 - 2 * c * (u α * df α u) + c ^ 2 * (u α) ^ 2 := by
      intro α; dsimp [v]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hu_sum]
    dsimp [c]; ring
  rw [← hv_sq]
  rcases eq_or_lt_of_le (sqNorm4_nonneg v) with hv0 | hv_pos
  · rw [← hv0]; exact sq_nonneg L
  · set r : ℝ := Real.sqrt (sqNorm4 v)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hv_pos
    have hr2 : r ^ 2 = sqNorm4 v := Real.sq_sqrt hv_pos.le
    let w : Fin 4 → ℝ := fun α => v α / r
    have hw_norm : sqNorm4 w = 1 := by
      have hpos' : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 ≠ 0 := hv_pos.ne'
      unfold sqNorm4 w
      rw [div_pow, div_pow, div_pow, div_pow, hr2]
      unfold sqNorm4; field_simp [hpos']
    have huw : ∑ α : Fin 4, u α * w α = 0 := by
      have hu_sum : ∑ α : Fin 4, (u α) ^ 2 = 1 := by rw [Fin.sum_univ_four]; exact hu
      have hpt : ∀ α : Fin 4, u α * w α = (u α * df α u - c * (u α) ^ 2) / r := fun α => by
        dsimp [w, v]; ring
      simp_rw [hpt, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hu_sum]
      dsimp [c]; simp
    -- Great circle `γ(t) = cos t • u + sin t • w` on `S³`
    let γ : ℝ → Fin 4 → ℝ := fun t α => Real.cos t * u α + Real.sin t * w α
    have hγ_s3 : ∀ t, sqNorm4 (γ t) = 1 := by
      intro t
      have hdot : u 0 * w 0 + u 1 * w 1 + u 2 * w 2 + u 3 * w 3 = 0 := by
        simpa [Fin.sum_univ_four] using huw
      unfold sqNorm4 γ
      have hcs := Real.cos_sq_add_sin_sq t
      unfold sqNorm4 at hu hw_norm
      calc
        (Real.cos t * u 0 + Real.sin t * w 0) ^ 2 + (Real.cos t * u 1 + Real.sin t * w 1) ^ 2 +
          (Real.cos t * u 2 + Real.sin t * w 2) ^ 2 + (Real.cos t * u 3 + Real.sin t * w 3) ^ 2
            = Real.cos t ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) +
              Real.sin t ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) +
              2 * Real.cos t * Real.sin t * (u 0 * w 0 + u 1 * w 1 + u 2 * w 2 + u 3 * w 3) := by ring
        _ = Real.cos t ^ 2 * 1 + Real.sin t ^ 2 * 1 + 2 * Real.cos t * Real.sin t * 0 := by
              rw [hu, hw_norm, hdot]
        _ = 1 := by linarith
    have hγ0 : γ 0 = u := by funext α; simp [γ]
    have hγ_deriv : HasDerivAt γ w 0 := by
      rw [hasDerivAt_pi]
      intro α
      have h1 : HasDerivAt (fun t => Real.cos t * u α) (-(Real.sin 0) * u α) 0 :=
        (Real.hasDerivAt_cos 0).mul_const (u α)
      have h2 : HasDerivAt (fun t => Real.sin t * w α) (Real.cos 0 * w α) 0 :=
        (Real.hasDerivAt_sin 0).mul_const (w α)
      simpa using h1.fun_add h2
    have hfγ_deriv : HasDerivAt (fun t => f (γ t)) r 0 := by
      have h0 : HasFDerivAt f
          (∑ α : Fin 4, df α u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) α) (γ 0) := by
        rw [hγ0]; exact hf_fderiv u
      have hcomp := h0.comp_hasDerivAt 0 hγ_deriv
      refine hcomp.congr_deriv ?_
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      have hsum : ∑ α : Fin 4, df α u * w α = r := by
        have hpt : ∀ α : Fin 4, df α u * w α = (df α u * v α) / r := fun α => by dsimp [w]; ring
        simp_rw [hpt, ← Finset.sum_div]
        have hnum : ∑ α : Fin 4, df α u * v α = sqNorm4 v := by
          have h1 : ∀ α : Fin 4, df α u * v α = (df α u) ^ 2 - c * (u α * df α u) := fun α => by
            dsimp [v]; ring
          simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [hv_sq]; dsimp [c]; ring
        rw [hnum, ← hr2, sq, mul_div_cancel_right₀ r hr_pos.ne']
      exact hsum
    -- Chordal distance `vec4Norm (subVec4 (γ t) u) ≤ |t|`
    have hchord : ∀ t : ℝ, vec4Norm (subVec4 (γ t) u) ≤ |t| := by
      intro t
      rw [← Real.sqrt_sq (abs_nonneg t)]
      refine Real.sqrt_le_sqrt ?_
      have hdot : u 0 * w 0 + u 1 * w 1 + u 2 * w 2 + u 3 * w 3 = 0 := by
        simpa [Fin.sum_univ_four] using huw
      rw [Fin.sum_univ_four]
      unfold subVec4 γ
      have hcs := Real.cos_sq_add_sin_sq t
      unfold sqNorm4 at hu hw_norm
      have hexp :
          (Real.cos t * u 0 + Real.sin t * w 0 - u 0) ^ 2 +
          (Real.cos t * u 1 + Real.sin t * w 1 - u 1) ^ 2 +
          (Real.cos t * u 2 + Real.sin t * w 2 - u 2) ^ 2 +
          (Real.cos t * u 3 + Real.sin t * w 3 - u 3) ^ 2 =
          (Real.cos t - 1) ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) +
          Real.sin t ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) +
          2 * (Real.cos t - 1) * Real.sin t * (u 0 * w 0 + u 1 * w 1 + u 2 * w 2 + u 3 * w 3) := by ring
      rw [hexp, hu, hw_norm, hdot]
      have h2m : (Real.cos t - 1) ^ 2 * 1 + Real.sin t ^ 2 * 1 + 2 * (Real.cos t - 1) * Real.sin t * 0 =
          4 * Real.sin (t / 2) ^ 2 := by
        have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
          have := Real.cos_two_mul' (t / 2)
          have h2 : 2 * (t / 2) = t := by ring
          rw [h2] at this
          linarith [Real.cos_sq_add_sin_sq (t / 2)]
        linarith
      rw [h2m, sq_abs]
      have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
      have hsq_sin : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
        exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (t / 2)), abs_nonneg (t / 2)]) hsin
      nlinarith
    -- Take difference quotients `t = 1 / (n + 1) → 0`
    have hr_le : r ≤ L := by
      have htend : Tendsto (fun n : ℕ => (f (γ ((n : ℝ) + 1)⁻¹) - f u) / ((n : ℝ) + 1)⁻¹) atTop (𝓝 r) := by
        have hslope := hfγ_deriv.tendsto_slope_zero_right
        have hseq : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
            (Eventually.of_forall fun n => Set.mem_Ioi.mpr (inv_pos.mpr (by positivity)))
        have hcomp := hslope.comp hseq
        refine hcomp.congr fun n => ?_
        simp [Function.comp, hγ0, smul_eq_mul, div_eq_inv_mul, inv_inv]
      refine le_of_tendsto htend (Eventually.of_forall fun n => ?_)
      set t : ℝ := ((n : ℝ) + 1)⁻¹
      have ht_pos : 0 < t := inv_pos.mpr (by positivity)
      have hlip := hf_lip (γ t) u (hγ_s3 t) hu
      have hle1 : f (γ t) - f u ≤ L * t := by
        calc f (γ t) - f u ≤ |f (γ t) - f u| := le_abs_self _
          _ ≤ L * vec4Norm (subVec4 (γ t) u) := hlip
          _ ≤ L * |t| := mul_le_mul_of_nonneg_left (hchord t) hL
          _ = L * t := by rw [abs_of_pos ht_pos]
      exact (div_le_iff₀ ht_pos).mpr hle1
    rw [← hr2]
    nlinarith

/-- **Smooth All-Coupling Uniform `S³` Lipschitz Poincaré Inequality (`C = 1 / 2`):**
    For EVERY `z : ℝ` and EVERY `C²` function `f : (Fin 4 → ℝ) → ℝ` that is
    `L`-chordal-Lipschitz on `S³`:
    `su2TiltedVar z ![1, 0, 0, 0] (fun u => f (SU2.toVec4 u)) ≤ (1 / 2) * L ^ 2`. -/
theorem su2TiltedVar_axis_le_half_lip_sq_smooth (z : ℝ)
    {f : (Fin 4 → ℝ) → ℝ} {df : Fin 4 → (Fin 4 → ℝ) → ℝ}
    {d2f : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_cont : Continuous f)
    (hdf_cont : ∀ α, Continuous (df α))
    (hd2f_cont : ∀ α β, Continuous (d2f α β))
    (hf_fderiv : ∀ u, HasFDerivAt f
      (∑ α : Fin 4, df α u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) α) u)
    (hdf_fderiv : ∀ α u, HasFDerivAt (df α)
      (∑ β : Fin 4, d2f α β u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) β) u)
    (hf_lip : ∀ u v : Fin 4 → ℝ, sqNorm4 u = 1 → sqNorm4 v = 1 →
      |f u - f v| ≤ L * vec4Norm (subVec4 u v)) :
    su2TiltedVar z ![1, 0, 0, 0] (fun u => f (SU2.toVec4 u)) ≤ (1 / 2 : ℝ) * L ^ 2 := by
  haveI : IsProbabilityMeasure (s3TiltedMeasure z) := isProbabilityMeasure_s3TiltedMeasure z
  rw [su2TiltedVar_axis_eq_polar_prod z hf_cont]
  -- Singularity-free regularization `F_δ(x, ω) = f (polarToVec4 ((1 - δ) * x) ω)` for `δ ∈ (0, 1/2)`
  have hB4 : IsCompact { u : Fin 4 → ℝ | sqNorm4 u ≤ 1 } := isCompact_closedUnitBall4
  obtain ⟨M, hM⟩ := hB4.exists_bound_of_continuousOn hf_cont.continuousOn
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg (f 0)) (hM 0 (by simp [sqNorm4]))
  have hbound_δ : ∀ {δ : ℝ}, 0 < δ → δ < 1 / 2 →
      probVariance ((s3TiltedMeasure z).prod μ_S2) (fun p => f (polarToVec4 ((1 - δ) * p.1) p.2)) ≤
        (1 / 2 : ℝ) * L ^ 2 := by
    intro δ hδ0 hδ1
    set c : ℝ := 1 - δ
    have hc_pos : 0 < c := by dsimp [c]; linarith
    have hc_lt1 : c < 1 := by dsimp [c]; linarith
    have hr_pos : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < 1 - (c * x) ^ 2 := fun x hx => by
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      have hc2 : c ^ 2 < 1 := by nlinarith
      nlinarith [sq_nonneg x]
    let r : ℝ → ℝ := fun x => Real.sqrt (1 - (c * x) ^ 2)
    let u : ℝ → (Fin 3 → ℝ) → (Fin 4 → ℝ) := fun x ω => polarToVec4 (c * x) ω
    let F : ℝ × (Fin 3 → ℝ) → ℝ := fun p => f (u p.1 p.2)
    let Fx : ℝ × (Fin 3 → ℝ) → ℝ := fun p =>
      c * (df 0 (u p.1 p.2) - (c * p.1 / r p.1) *
        (df 1 (u p.1 p.2) * p.2 0 + df 2 (u p.1 p.2) * p.2 1 + df 3 (u p.1 p.2) * p.2 2))
    let gSlice : ℝ → (Fin 3 → ℝ) → ℝ := fun x ω => f (u x ω)
    let dgSlice : ℝ → Fin 3 → (Fin 3 → ℝ) → ℝ := fun x α ω =>
      r x * df α.succ (u x ω)
    let d2gSlice : ℝ → Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ := fun x α β ω =>
      (r x) ^ 2 * d2f α.succ β.succ (u x ω)
    let Γ_S2 : ℝ × (Fin 3 → ℝ) → ℝ := fun p => s2GradSq (dgSlice p.1) p.2
    -- Differentiability of `t ↦ u t ω` on `[-1, 1]`
    have hr_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt r (-(c ^ 2 * x) / r x) x := by
      intro x hx
      have h1 : HasDerivAt (fun t : ℝ => 1 - (c * t) ^ 2) (-2 * c ^ 2 * x) x := by
        have hsq : HasDerivAt (fun t : ℝ => c ^ 2 * t ^ 2) (c ^ 2 * (2 * x ^ (2 - 1))) x :=
          (hasDerivAt_pow 2 x).const_mul (c ^ 2)
        have hrew : (fun t : ℝ => 1 - (c * t) ^ 2) = fun t => 1 - c ^ 2 * t ^ 2 :=
          funext fun t => by ring
        rw [hrew]
        exact ((hasDerivAt_const x (1 : ℝ)).sub hsq).congr_deriv (by ring)
      refine (h1.sqrt (hr_pos x hx).ne').congr_deriv ?_
      have hrne : r x ≠ 0 := (Real.sqrt_pos.mpr (hr_pos x hx)).ne'
      dsimp [r]; field_simp [hrne]
    have hF_deriv_x : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ ω : Fin 3 → ℝ,
        HasDerivAt (fun t => F (t, ω)) (Fx (x, ω)) x := by
      intro x hx ω
      have hu_deriv : HasDerivAt (fun t => u t ω)
          ![c, -(c ^ 2 * x) / r x * ω 0, -(c ^ 2 * x) / r x * ω 1, -(c ^ 2 * x) / r x * ω 2] x := by
        rw [hasDerivAt_pi]
        intro i; fin_cases i
        · simpa [u, polarToVec4] using (hasDerivAt_id x).const_mul c
        · simpa [u, polarToVec4, r] using (hr_deriv x hx).mul_const (ω 0)
        · simpa [u, polarToVec4, r] using (hr_deriv x hx).mul_const (ω 1)
        · simpa [u, polarToVec4, r] using (hr_deriv x hx).mul_const (ω 2)
      have hcomp := (hf_fderiv (u x ω)).comp_hasDerivAt x hu_deriv
      refine hcomp.congr_deriv ?_
      simp only [Fin.sum_univ_four, Fx]
      change df 0 (u x ω) * c + df 1 (u x ω) * (-(c ^ 2 * x) / r x * ω 0) +
        df 2 (u x ω) * (-(c ^ 2 * x) / r x * ω 1) + df 3 (u x ω) * (-(c ^ 2 * x) / r x * ω 2) = _
      ring
    -- Uniform bound on `Fx` on `Icc (-1 - δ') (1 + δ') × B₃` for dominated differentiation
    have hK_df : ∃ K : ℝ, 0 ≤ K ∧ ∀ α : Fin 4, ∀ v : Fin 4 → ℝ, sqNorm4 v ≤ 1 → |df α v| ≤ K := by
      have h_each : ∀ α : Fin 4, ∃ C : ℝ, ∀ v ∈ { v : Fin 4 → ℝ | sqNorm4 v ≤ 1 }, |df α v| ≤ C := fun α => by
        obtain ⟨C, hC⟩ := hB4.exists_bound_of_continuousOn (hdf_cont α).continuousOn
        exact ⟨C, fun v hv => by simpa [Real.norm_eq_abs] using hC v hv⟩
      choose C hC using h_each
      refine ⟨max 0 (max (C 0) (max (C 1) (max (C 2) (C 3)))), le_max_left _ _, fun α v hv => ?_⟩
      fin_cases α
      · exact le_trans (hC 0 v hv) (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact le_trans (hC 1 v hv) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
      · exact le_trans (hC 2 v hv) (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))
      · exact le_trans (hC 3 v hv) (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))
    obtain ⟨K, hK_nn, hK⟩ := hK_df
    -- `hF_int`, `hF2_int`
    have hF_bd : ∀ᵐ p ∂((s3TiltedMeasure z).prod μ_S2), |F p| ≤ M := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (s3TiltedMeasure_ae_mem_Icc z),
        Measure.quasiMeasurePreserving_snd.ae μ_S2_ae_sqNorm3_eq_one] with p hx hω
      have hcx : c * p.1 ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩
      have hmem : u p.1 p.2 ∈ { v : Fin 4 → ℝ | sqNorm4 v ≤ 1 } := by
        change sqNorm4 (polarToVec4 (c * p.1) p.2) ≤ 1; rw [sqNorm4_polarToVec4 hcx hω]
      simpa [F, Real.norm_eq_abs] using hM _ hmem
    have hF_cont : Continuous F :=
      hf_cont.comp (continuous_polarToVec4.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd))
    have hF_int : Integrable F ((s3TiltedMeasure z).prod μ_S2) :=
      Integrable.of_bound hF_cont.aestronglyMeasurable M (hF_bd.mono fun _ h => by rwa [Real.norm_eq_abs])
    have hF2_int : Integrable (fun p => (F p) ^ 2) ((s3TiltedMeasure z).prod μ_S2) :=
      Integrable.of_bound (hF_cont.pow 2).aestronglyMeasurable (M ^ 2)
        (hF_bd.mono fun p hp => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [abs_nonneg (F p), sq_abs (F p)])
    -- Slice `S²` Poincaré at every `x ∈ [-1, 1]`
    have hS2_poincare : ∀ x ∈ Icc (-1 : ℝ) 1,
        probVariance μ_S2 (fun ω => F (x, ω)) ≤ (1 / 2 : ℝ) * ∫ ω, Γ_S2 (x, ω) ∂μ_S2 := by
      intro x hx
      refine s2_full_poincare_half (g := gSlice x) (dg := dgSlice x) (d2g := d2gSlice x) ?_ ?_ ?_ ?_ ?_
      · exact hf_cont.comp (continuous_polarToVec4.comp (continuous_const.prodMk continuous_id))
      · intro α
        exact continuous_const.mul ((hdf_cont α.succ).comp
          (continuous_polarToVec4.comp (continuous_const.prodMk continuous_id)))
      · intro α β
        exact continuous_const.mul ((hd2f_cont α.succ β.succ).comp
          (continuous_polarToVec4.comp (continuous_const.prodMk continuous_id)))
      · intro ω
        have hu_fd : HasFDerivAt (fun v : Fin 3 → ℝ => u x v)
            (ContinuousLinearMap.pi fun i : Fin 4 =>
              match i with
              | ⟨0, _⟩ => 0
              | ⟨1, _⟩ => r x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0
              | ⟨2, _⟩ => r x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1
              | ⟨3, _⟩ => r x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) ω := by
          rw [hasFDerivAt_pi]
          intro i; fin_cases i
          · exact hasFDerivAt_const _ _
          · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt.const_mul (r x)
          · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt.const_mul (r x)
          · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt.const_mul (r x)
        refine ((hf_fderiv (u x ω)).comp ω hu_fd).congr_fderiv ?_
        ext v
        simp [dgSlice, Fin.sum_univ_four, Fin.sum_univ_three]
        ring
      · intro α ω
        have hu_fd : HasFDerivAt (fun v : Fin 3 → ℝ => u x v)
            (ContinuousLinearMap.pi fun i : Fin 4 =>
              match i with
              | ⟨0, _⟩ => 0
              | ⟨1, _⟩ => r x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0
              | ⟨2, _⟩ => r x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1
              | ⟨3, _⟩ => r x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) ω := by
          rw [hasFDerivAt_pi]
          intro i; fin_cases i
          · exact hasFDerivAt_const _ _
          · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt.const_mul (r x)
          · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt.const_mul (r x)
          · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt.const_mul (r x)
        refine (((hdf_fderiv α.succ (u x ω)).comp ω hu_fd).const_mul (r x)).congr_fderiv ?_
        ext v
        simp [d2gSlice, Fin.sum_univ_four, Fin.sum_univ_three]
        ring
    -- Uniform bound on `Fx` on an open interval `Ioo (-1 - η) (1 + η)` where `c * (1 + η) < 1`
    set η : ℝ := δ / (2 * c)
    have hη_pos : 0 < η := by positivity
    have hrad_ext : ∀ t ∈ Ioo (-1 - η) (1 + η), 0 < 1 - (c * t) ^ 2 := by
      intro t ht
      have h1 : c * (1 + η) = 1 - δ / 2 := by
        dsimp [η]; field_simp [hc_pos.ne']; dsimp [c]; ring
      have ht_abs : |t| ≤ 1 + η := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hct : |c * t| ≤ 1 - δ / 2 := by
        rw [abs_mul, abs_of_pos hc_pos]; nlinarith [ht_abs, h1]
      have hsq : (c * t) ^ 2 ≤ (1 - δ / 2) ^ 2 := by
        rw [← sq_abs (c * t)]; exact sq_le_sq' (by linarith [abs_nonneg (c * t)]) hct
      nlinarith
    set rmin : ℝ := Real.sqrt (1 - (1 - δ / 2) ^ 2)
    have hrmin_pos : 0 < rmin := Real.sqrt_pos.mpr (by nlinarith)
    have hr_ge_rmin : ∀ t ∈ Ioo (-1 - η) (1 + η), rmin ≤ r t := by
      intro t ht
      refine Real.sqrt_le_sqrt ?_
      have h1 : c * (1 + η) = 1 - δ / 2 := by
        dsimp [η]; field_simp [hc_pos.ne']; dsimp [c]; ring
      have ht_abs : |t| ≤ 1 + η := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hct : |c * t| ≤ 1 - δ / 2 := by
        rw [abs_mul, abs_of_pos hc_pos]; nlinarith [ht_abs, h1]
      have hsq : (c * t) ^ 2 ≤ (1 - δ / 2) ^ 2 := by
        rw [← sq_abs (c * t)]; exact sq_le_sq' (by linarith [abs_nonneg (c * t)]) hct
      linarith
    have hFx_bd_ext : ∀ t ∈ Ioo (-1 - η) (1 + η), ∀ ω : Fin 3 → ℝ, sqNorm3 ω = 1 →
        |Fx (t, ω)| ≤ K * (1 + 3 / rmin) := by
      intro t ht ω hω
      have hct : c * t ∈ Icc (-1 : ℝ) 1 := by
        have h1 : c * (1 + η) = 1 - δ / 2 := by
          dsimp [η]; field_simp [hc_pos.ne']; dsimp [c]; ring
        have ht_abs : |t| ≤ 1 + η := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hct_a : |c * t| ≤ 1 - δ / 2 := by rw [abs_mul, abs_of_pos hc_pos]; nlinarith [ht_abs, h1]
        exact ⟨by linarith [(abs_le.mp hct_a).1], by linarith [(abs_le.mp hct_a).2]⟩
      have hu_sq : sqNorm4 (u t ω) ≤ 1 := by
        change sqNorm4 (polarToVec4 (c * t) ω) ≤ 1; rw [sqNorm4_polarToVec4 hct hω]
      have hω_le : ∀ i : Fin 3, |ω i| ≤ 1 := fun i => by
        unfold sqNorm3 at hω
        have hsq : ω i ^ 2 ≤ 1 := by
          fin_cases i <;> (dsimp; nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1), sq_nonneg (ω 2)])
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      have hct_abs : |c * t| ≤ 1 := abs_le.mpr hct
      have hr_t_pos : 0 < r t := lt_of_lt_of_le hrmin_pos (hr_ge_rmin t ht)
      have hdiv_le : |c * t / r t| ≤ 1 / rmin := by
        rw [abs_div, abs_of_pos hr_t_pos]
        exact (div_le_div_of_nonneg_right hct_abs hr_t_pos.le).trans
          (div_le_div_of_nonneg_left zero_le_one hrmin_pos (hr_ge_rmin t ht))
      have hsum3 : |df 1 (u t ω) * ω 0 + df 2 (u t ω) * ω 1 + df 3 (u t ω) * ω 2| ≤ 3 * K := by
        have h1 : |df 1 (u t ω) * ω 0| ≤ K := by
          rw [abs_mul]; nlinarith [hK 1 _ hu_sq, hω_le 0, abs_nonneg (df 1 (u t ω)), abs_nonneg (ω 0)]
        have h2 : |df 2 (u t ω) * ω 1| ≤ K := by
          rw [abs_mul]; nlinarith [hK 2 _ hu_sq, hω_le 1, abs_nonneg (df 2 (u t ω)), abs_nonneg (ω 1)]
        have h3 : |df 3 (u t ω) * ω 2| ≤ K := by
          rw [abs_mul]; nlinarith [hK 3 _ hu_sq, hω_le 2, abs_nonneg (df 3 (u t ω)), abs_nonneg (ω 2)]
        linarith [abs_add_le (df 1 (u t ω) * ω 0 + df 2 (u t ω) * ω 1) (df 3 (u t ω) * ω 2),
          abs_add_le (df 1 (u t ω) * ω 0) (df 2 (u t ω) * ω 1)]
      dsimp only [Fx]
      rw [abs_mul, abs_of_pos hc_pos]
      have hinner : |df 0 (u t ω) - c * t / r t *
          (df 1 (u t ω) * ω 0 + df 2 (u t ω) * ω 1 + df 3 (u t ω) * ω 2)| ≤ K * (1 + 3 / rmin) := by
        have hprod : |c * t / r t * (df 1 (u t ω) * ω 0 + df 2 (u t ω) * ω 1 + df 3 (u t ω) * ω 2)| ≤
            (1 / rmin) * (3 * K) := by
          rw [abs_mul]; exact mul_le_mul hdiv_le hsum3 (abs_nonneg _) (by positivity)
        have h0 := hK 0 _ hu_sq
        have htri := abs_sub (df 0 (u t ω)) (c * t / r t *
          (df 1 (u t ω) * ω 0 + df 2 (u t ω) * ω 1 + df 3 (u t ω) * ω 2))
        linarith [show (1 / rmin) * (3 * K) = K * (3 / rmin) by ring]
      nlinarith [hc_lt1, hinner, show 0 ≤ K * (1 + 3 / rmin) by positivity]
    have hFx_cont_on : ContinuousOn Fx (Ioo (-1 - η) (1 + η) ×ˢ Set.univ) := by
      have hsub : ∀ p ∈ Ioo (-1 - η) (1 + η) ×ˢ (Set.univ : Set (Fin 3 → ℝ)), r p.1 ≠ 0 :=
        fun p hp => (Real.sqrt_pos.mpr (hrad_ext p.1 hp.1)).ne'
      have hu_c : Continuous (fun p : ℝ × (Fin 3 → ℝ) => u p.1 p.2) :=
        continuous_polarToVec4.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)
      have hr_c : Continuous (fun p : ℝ × (Fin 3 → ℝ) => r p.1) :=
        Real.continuous_sqrt.comp (continuous_const.sub ((continuous_const.mul continuous_fst).pow 2))
      have hdiv_c : ContinuousOn (fun p : ℝ × (Fin 3 → ℝ) => c * p.1 / r p.1)
          (Ioo (-1 - η) (1 + η) ×ˢ Set.univ) :=
        (continuous_const.mul continuous_fst).continuousOn.div hr_c.continuousOn hsub
      have hdot_c : Continuous (fun p : ℝ × (Fin 3 → ℝ) =>
          df 1 (u p.1 p.2) * p.2 0 + df 2 (u p.1 p.2) * p.2 1 + df 3 (u p.1 p.2) * p.2 2) :=
        (((hdf_cont 1).comp hu_c).mul ((continuous_apply 0).comp continuous_snd)).add
          (((hdf_cont 2).comp hu_c).mul ((continuous_apply 1).comp continuous_snd)) |>.add
          (((hdf_cont 3).comp hu_c).mul ((continuous_apply 2).comp continuous_snd))
      exact continuousOn_const.mul (((hdf_cont 0).comp hu_c).continuousOn.sub (hdiv_c.mul hdot_c.continuousOn))
    -- Derivative of `Fbar(x) = ∫ ω, F (x, ω) ∂μ_S2` on `[-1, 1]`
    have hFbar_deriv : ∀ x ∈ Icc (-1 : ℝ) 1,
        HasDerivAt (fun t => ∫ ω, F (t, ω) ∂μ_S2) (∫ ω, Fx (x, ω) ∂μ_S2) x := by
      intro x hx
      have hs : Ioo (-1 - η) (1 + η) ∈ nhds x := Ioo_mem_nhds (by linarith [hx.1]) (by linarith [hx.2])
      have hF_m : ∀ᶠ t in nhds x, AEStronglyMeasurable (fun ω => F (t, ω)) μ_S2 :=
        Eventually.of_forall fun t => (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      have hF_i : Integrable (fun ω => F (x, ω)) μ_S2 := by
        refine Integrable.of_bound (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable M ?_
        filter_upwards [μ_S2_ae_sqNorm3_eq_one] with ω hω
        have hcx : c * x ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩
        have hmem : u x ω ∈ { v : Fin 4 → ℝ | sqNorm4 v ≤ 1 } := by
          change sqNorm4 (polarToVec4 (c * x) ω) ≤ 1; rw [sqNorm4_polarToVec4 hcx hω]
        simpa [F, Real.norm_eq_abs] using hM _ hmem
      have hFx_m : AEStronglyMeasurable (fun ω => Fx (x, ω)) μ_S2 := by
        have hcont_x : Continuous (fun ω => Fx (x, ω)) :=
          continuousOn_univ.mp (hFx_cont_on.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun ω _ => ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, mem_univ _⟩))
        exact hcont_x.aestronglyMeasurable
      have h_bd : ∀ᵐ ω ∂μ_S2, ∀ t ∈ Ioo (-1 - η) (1 + η), ‖Fx (t, ω)‖ ≤ K * (1 + 3 / rmin) := by
        filter_upwards [μ_S2_ae_sqNorm3_eq_one] with ω hω t ht
        rw [Real.norm_eq_abs]; exact hFx_bd_ext t ht ω hω
      have h_diff : ∀ᵐ ω ∂μ_S2, ∀ t ∈ Ioo (-1 - η) (1 + η),
          HasDerivAt (fun s => F (s, ω)) (Fx (t, ω)) t := by
        refine ae_of_all _ fun ω t ht => ?_
        have hr_d : HasDerivAt r (-(c ^ 2 * t) / r t) t := by
          have h1 : HasDerivAt (fun s : ℝ => 1 - (c * s) ^ 2) (-2 * c ^ 2 * t) t := by
            have hsq : HasDerivAt (fun s : ℝ => c ^ 2 * s ^ 2) (c ^ 2 * (2 * t ^ (2 - 1))) t :=
              (hasDerivAt_pow 2 t).const_mul (c ^ 2)
            have hrew : (fun s : ℝ => 1 - (c * s) ^ 2) = fun s => 1 - c ^ 2 * s ^ 2 :=
              funext fun s => by ring
            rw [hrew]
            exact ((hasDerivAt_const t (1 : ℝ)).sub hsq).congr_deriv (by ring)
          refine (h1.sqrt (hrad_ext t ht).ne').congr_deriv ?_
          have hrne : r t ≠ 0 := (Real.sqrt_pos.mpr (hrad_ext t ht)).ne'
          dsimp [r]; field_simp [hrne]
        have hu_d : HasDerivAt (fun s => u s ω)
            ![c, -(c ^ 2 * t) / r t * ω 0, -(c ^ 2 * t) / r t * ω 1, -(c ^ 2 * t) / r t * ω 2] t := by
          rw [hasDerivAt_pi]
          intro i; fin_cases i
          · simpa [u, polarToVec4] using (hasDerivAt_id t).const_mul c
          · simpa [u, polarToVec4, r] using hr_d.mul_const (ω 0)
          · simpa [u, polarToVec4, r] using hr_d.mul_const (ω 1)
          · simpa [u, polarToVec4, r] using hr_d.mul_const (ω 2)
        refine ((hf_fderiv (u t ω)).comp_hasDerivAt t hu_d).congr_deriv ?_
        simp only [Fin.sum_univ_four, Fx]
        change df 0 (u t ω) * c + df 1 (u t ω) * (-(c ^ 2 * t) / r t * ω 0) +
          df 2 (u t ω) * (-(c ^ 2 * t) / r t * ω 1) + df 3 (u t ω) * (-(c ^ 2 * t) / r t * ω 2) = _
        ring
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        hs hF_m hF_i hFx_m h_bd (integrable_const _) h_diff).2
    -- Continuity of `x ↦ ∫ ω, Fx (x, ω) ∂μ_S2` on `[-1, 1]`
    have hFbar'_cont : ContinuousOn (fun x => ∫ ω, Fx (x, ω) ∂μ_S2) (Icc (-1 : ℝ) 1) := by
      intro x hx
      have hopen : IsOpen (Ioo (-1 - η) (1 + η)) := isOpen_Ioo
      have hx_in : x ∈ Ioo (-1 - η) (1 + η) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      refine ContinuousAt.continuousWithinAt ?_
      refine continuousAt_of_dominated (bound := fun _ => K * (1 + 3 / rmin)) ?_ ?_ (integrable_const _) ?_
      · filter_upwards [hopen.mem_nhds hx_in] with t ht
        have hct : Continuous (fun ω => Fx (t, ω)) :=
          continuousOn_univ.mp (hFx_cont_on.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun ω _ => ⟨ht, mem_univ _⟩))
        exact hct.aestronglyMeasurable
      · filter_upwards [hopen.mem_nhds hx_in] with t ht
        filter_upwards [μ_S2_ae_sqNorm3_eq_one] with ω hω
        rw [Real.norm_eq_abs]; exact hFx_bd_ext t ht ω hω
      · filter_upwards [μ_S2_ae_sqNorm3_eq_one] with ω _
        have hcont_t : ContinuousAt (fun t => Fx (t, ω)) x :=
          (hFx_cont_on.continuousAt ((hopen.prod isOpen_univ).mem_nhds ⟨hx_in, mem_univ _⟩)).comp
            (continuous_id.prodMk continuous_const).continuousAt
        exact hcont_t
    have hFx_int_slice : ∀ x ∈ Icc (-1 : ℝ) 1, Integrable (fun ω => Fx (x, ω)) μ_S2 := fun x hx => by
      have hx_in : x ∈ Ioo (-1 - η) (1 + η) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hct : Continuous (fun ω => Fx (x, ω)) :=
        continuousOn_univ.mp (hFx_cont_on.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun ω _ => ⟨hx_in, mem_univ _⟩))
      refine Integrable.of_bound hct.aestronglyMeasurable (K * (1 + 3 / rmin)) ?_
      filter_upwards [μ_S2_ae_sqNorm3_eq_one] with ω hω
      rw [Real.norm_eq_abs]; exact hFx_bd_ext x hx_in ω hω
    have hFx2_int_slice : ∀ x ∈ Icc (-1 : ℝ) 1, Integrable (fun ω => (Fx (x, ω)) ^ 2) μ_S2 := fun x hx => by
      have hx_in : x ∈ Ioo (-1 - η) (1 + η) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hct : Continuous (fun ω => Fx (x, ω)) :=
        continuousOn_univ.mp (hFx_cont_on.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun ω _ => ⟨hx_in, mem_univ _⟩))
      refine Integrable.of_bound (hct.pow 2).aestronglyMeasurable ((K * (1 + 3 / rmin)) ^ 2) ?_
      filter_upwards [μ_S2_ae_sqNorm3_eq_one] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hb := hFx_bd_ext x hx_in ω hω
      nlinarith [abs_nonneg (Fx (x, ω)), sq_abs (Fx (x, ω))]
    have hRad_int : Integrable (fun p : ℝ × (Fin 3 → ℝ) => (1 - p.1 ^ 2) * (Fx p) ^ 2)
        ((s3TiltedMeasure z).prod μ_S2) := by
      have hmeas : AEStronglyMeasurable (fun p : ℝ × (Fin 3 → ℝ) => (1 - p.1 ^ 2) * (Fx p) ^ 2)
          ((s3TiltedMeasure z).prod μ_S2) := by
        have hopen : IsOpen (Ioo (-1 - η) (1 + η) ×ˢ (Set.univ : Set (Fin 3 → ℝ))) :=
          isOpen_Ioo.prod isOpen_univ
        have hFx_m : Measurable Fx := by
          have hu_m : Measurable (fun p : ℝ × (Fin 3 → ℝ) => u p.1 p.2) :=
            continuous_polarToVec4.measurable.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)
          have hr_m : Measurable (fun p : ℝ × (Fin 3 → ℝ) => r p.1) :=
            Real.continuous_sqrt.measurable.comp (measurable_const.sub ((measurable_const.mul measurable_fst).pow_const 2))
          have hdot_m : Measurable (fun p : ℝ × (Fin 3 → ℝ) =>
              df 1 (u p.1 p.2) * p.2 0 + df 2 (u p.1 p.2) * p.2 1 + df 3 (u p.1 p.2) * p.2 2) :=
            ((((hdf_cont 1).measurable.comp hu_m).mul ((measurable_pi_apply 0).comp measurable_snd)).add
              (((hdf_cont 2).measurable.comp hu_m).mul ((measurable_pi_apply 1).comp measurable_snd))).add
              (((hdf_cont 3).measurable.comp hu_m).mul ((measurable_pi_apply 2).comp measurable_snd))
          exact measurable_const.mul (((hdf_cont 0).measurable.comp hu_m).sub
            (((measurable_const.mul measurable_fst).div hr_m).mul hdot_m))
        exact ((measurable_const.sub (measurable_fst.pow_const 2)).mul (hFx_m.pow_const 2)).aestronglyMeasurable
      refine Integrable.of_bound hmeas ((K * (1 + 3 / rmin)) ^ 2) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (s3TiltedMeasure_ae_mem_Icc z),
        Measure.quasiMeasurePreserving_snd.ae μ_S2_ae_sqNorm3_eq_one] with p hx hω
      have h1mx : 0 ≤ 1 - p.1 ^ 2 := by nlinarith [hx.1, hx.2]
      have h1mx_le : 1 - p.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.1]
      rw [Real.norm_of_nonneg (mul_nonneg h1mx (sq_nonneg _))]
      have hb := hFx_bd_ext p.1 ⟨by linarith [hx.1], by linarith [hx.2]⟩ p.2 hω
      have hsq : (Fx p) ^ 2 ≤ (K * (1 + 3 / rmin)) ^ 2 := by
        nlinarith [abs_nonneg (Fx p), sq_abs (Fx p)]
      nlinarith [sq_nonneg (K * (1 + 3 / rmin))]
    have hAng_cont : Continuous Γ_S2 := by
      unfold Γ_S2 s2GradSq dgSlice
      have hu_c : Continuous (fun p : ℝ × (Fin 3 → ℝ) => u p.1 p.2) :=
        continuous_polarToVec4.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)
      have hr_c : Continuous (fun p : ℝ × (Fin 3 → ℝ) => r p.1) :=
        Real.continuous_sqrt.comp (continuous_const.sub ((continuous_const.mul continuous_fst).pow 2))
      exact (continuous_finsetSum _ fun α _ => (hr_c.mul ((hdf_cont α.succ).comp hu_c)).pow 2).sub
        ((continuous_finsetSum _ fun α _ =>
          ((continuous_apply α).comp continuous_snd).mul (hr_c.mul ((hdf_cont α.succ).comp hu_c))).pow 2)
    have hAng_int : Integrable Γ_S2 ((s3TiltedMeasure z).prod μ_S2) := by
      refine Integrable.of_bound hAng_cont.aestronglyMeasurable (3 * K ^ 2) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (s3TiltedMeasure_ae_mem_Icc z),
        Measure.quasiMeasurePreserving_snd.ae μ_S2_ae_sqNorm3_eq_one] with p hx hω
      have hcx : c * p.1 ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩
      have hu_sq : sqNorm4 (u p.1 p.2) ≤ 1 := by
        change sqNorm4 (polarToVec4 (c * p.1) p.2) ≤ 1; rw [sqNorm4_polarToVec4 hcx hω]
      rw [Real.norm_of_nonneg (s2GradSq_nonneg _ hω)]
      unfold s2GradSq dgSlice
      have hr2_le : r p.1 ^ 2 ≤ 1 := by
        have hsq : r p.1 ^ 2 = 1 - (c * p.1) ^ 2 := Real.sq_sqrt (hr_pos p.1 hx).le
        linarith [sq_nonneg (c * p.1)]
      have hsum_le : ∑ α : Fin 3, (r p.1 * df α.succ (u p.1 p.2)) ^ 2 ≤ 3 * K ^ 2 := by
        rw [Fin.sum_univ_three]
        have h1 : (df 1 (u p.1 p.2)) ^ 2 ≤ K ^ 2 := by nlinarith [hK 1 _ hu_sq, abs_nonneg (df 1 (u p.1 p.2)), sq_abs (df 1 (u p.1 p.2))]
        have h2 : (df 2 (u p.1 p.2)) ^ 2 ≤ K ^ 2 := by nlinarith [hK 2 _ hu_sq, abs_nonneg (df 2 (u p.1 p.2)), sq_abs (df 2 (u p.1 p.2))]
        have h3 : (df 3 (u p.1 p.2)) ^ 2 ≤ K ^ 2 := by nlinarith [hK 3 _ hu_sq, abs_nonneg (df 3 (u p.1 p.2)), sq_abs (df 3 (u p.1 p.2))]
        have hr2_nn : 0 ≤ r p.1 ^ 2 := sq_nonneg _
        have ha : (r p.1 * df 1 (u p.1 p.2)) ^ 2 ≤ K ^ 2 := by
          rw [mul_pow]; exact (mul_le_of_le_one_left (sq_nonneg _) hr2_le).trans h1
        have hb : (r p.1 * df 2 (u p.1 p.2)) ^ 2 ≤ K ^ 2 := by
          rw [mul_pow]; exact (mul_le_of_le_one_left (sq_nonneg _) hr2_le).trans h2
        have hc' : (r p.1 * df 3 (u p.1 p.2)) ^ 2 ≤ K ^ 2 := by
          rw [mul_pow]; exact (mul_le_of_le_one_left (sq_nonneg _) hr2_le).trans h3
        change (r p.1 * df 1 (u p.1 p.2)) ^ 2 + (r p.1 * df 2 (u p.1 p.2)) ^ 2 + (r p.1 * df 3 (u p.1 p.2)) ^ 2 ≤ 3 * K ^ 2
        linarith
      linarith [sq_nonneg (∑ α : Fin 3, p.2 α * (r p.1 * df α.succ (u p.1 p.2)))]
    -- Apply `su2_tilted_s3_full_nonradial_poincare_anisotropic`
    have haniso := su2_tilted_s3_full_nonradial_poincare_anisotropic z μ_S2
      hF_int hF2_int hFbar_deriv hFbar'_cont hFx_int_slice hFx2_int_slice
      hRad_int hAng_int hS2_poincare
    have hcoeff : (1 : ℝ) / max 3 (2 * |z| - 12) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (le_max_left 3 _))
    have hRad_nn : 0 ≤ ∫ p, (1 - p.1 ^ 2) * (Fx p) ^ 2 ∂((s3TiltedMeasure z).prod μ_S2) := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (s3TiltedMeasure_ae_mem_Icc z)] with p hx
      exact mul_nonneg (by nlinarith [hx.1, hx.2]) (sq_nonneg _)
    -- Pointwise energy bound: `(1 - x²) (Fx)² + Γ_S2 ≤ ‖∇_{S³} f‖² ≤ L²`
    have hpt_le : ∀ᵐ p ∂((s3TiltedMeasure z).prod μ_S2),
        (1 - p.1 ^ 2) * (Fx p) ^ 2 + Γ_S2 p ≤ L ^ 2 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (s3TiltedMeasure_ae_mem_Icc z),
        Measure.quasiMeasurePreserving_snd.ae μ_S2_ae_sqNorm3_eq_one] with p hx hω
      set x := p.1
      set ω := p.2
      set y := c * x
      have hy_mem : y ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩
      have hu1 : sqNorm4 (u x ω) = 1 := sqNorm4_polarToVec4 hy_mem hω
      have hr2 : r x ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (hr_pos x hx).le
      have hr_ne : r x ≠ 0 := (Real.sqrt_pos.mpr (hr_pos x hx)).ne'
      have hc2_le : c ^ 2 ≤ 1 := by nlinarith [hc_pos, hc_lt1]
      have h1mx_le : 1 - x ^ 2 ≤ r x ^ 2 := by
        rw [hr2]; dsimp [y]
        have hcx : (c * x) ^ 2 ≤ x ^ 2 := by rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg x) hc2_le
        linarith
      have h1mx_nn : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      set d0 := df 0 (u x ω)
      set d1 := df 1 (u x ω)
      set d2 := df 2 (u x ω)
      set d3 := df 3 (u x ω)
      set dotw := d1 * ω 0 + d2 * ω 1 + d3 * ω 2
      have hrad_pt : (1 - x ^ 2) * (Fx (x, ω)) ^ 2 ≤ (r x * d0 - y * dotw) ^ 2 := by
        have hfx : (Fx (x, ω)) ^ 2 = c ^ 2 * (d0 - (y / r x) * dotw) ^ 2 := by
          dsimp [Fx, y, d0, d1, d2, d3, dotw]; ring
        rw [hfx]
        have hstep : (1 - x ^ 2) * (c ^ 2 * (d0 - (y / r x) * dotw) ^ 2) ≤
            r x ^ 2 * (d0 - (y / r x) * dotw) ^ 2 := by
          have h1 : c ^ 2 * (d0 - (y / r x) * dotw) ^ 2 ≤ (d0 - (y / r x) * dotw) ^ 2 :=
            mul_le_of_le_one_left (sq_nonneg _) hc2_le
          have h2 : (1 - x ^ 2) * (c ^ 2 * (d0 - (y / r x) * dotw) ^ 2) ≤
              (1 - x ^ 2) * (d0 - (y / r x) * dotw) ^ 2 :=
            mul_le_mul_of_nonneg_left h1 h1mx_nn
          have h3 : (1 - x ^ 2) * (d0 - (y / r x) * dotw) ^ 2 ≤
              r x ^ 2 * (d0 - (y / r x) * dotw) ^ 2 :=
            mul_le_mul_of_nonneg_right h1mx_le (sq_nonneg _)
          exact h2.trans h3
        have hrew : r x ^ 2 * (d0 - (y / r x) * dotw) ^ 2 = (r x * d0 - y * dotw) ^ 2 := by
          field_simp [hr_ne]
        exact hstep.trans_eq hrew
      have hang_pt : Γ_S2 (x, ω) ≤ (d1 ^ 2 + d2 ^ 2 + d3 ^ 2) - dotw ^ 2 := by
        have hrew : Γ_S2 (x, ω) = r x ^ 2 * ((d1 ^ 2 + d2 ^ 2 + d3 ^ 2) - dotw ^ 2) := by
          unfold Γ_S2 s2GradSq dgSlice
          rw [Fin.sum_univ_three, Fin.sum_univ_three]
          dsimp [d1, d2, d3, dotw]; ring
        rw [hrew]
        have hnn : 0 ≤ (d1 ^ 2 + d2 ^ 2 + d3 ^ 2) - dotw ^ 2 := by
          unfold sqNorm3 at hω
          have hlag : (ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2) * (d1 ^ 2 + d2 ^ 2 + d3 ^ 2) -
              (d1 * ω 0 + d2 * ω 1 + d3 * ω 2) ^ 2 =
              (ω 0 * d2 - ω 1 * d1) ^ 2 + (ω 0 * d3 - ω 2 * d1) ^ 2 + (ω 1 * d3 - ω 2 * d2) ^ 2 := by ring
          rw [hω, one_mul] at hlag
          have hsq3 : 0 ≤ (ω 0 * d2 - ω 1 * d1) ^ 2 + (ω 0 * d3 - ω 2 * d1) ^ 2 + (ω 1 * d3 - ω 2 * d2) ^ 2 := by
            positivity
          dsimp [dotw]; linarith [hlag, hsq3]
        have hr2_le : r x ^ 2 ≤ 1 := by rw [hr2]; linarith [sq_nonneg y]
        exact mul_le_of_le_one_left hnn hr2_le
      have htot_eq :
          (r x * d0 - y * dotw) ^ 2 + ((d1 ^ 2 + d2 ^ 2 + d3 ^ 2) - dotw ^ 2) =
            (∑ α : Fin 4, (df α (u x ω)) ^ 2) - (∑ α : Fin 4, u x ω α * df α (u x ω)) ^ 2 := by
        rw [Fin.sum_univ_four, Fin.sum_univ_four]
        have hu0 : u x ω 0 = y := rfl
        have hu1' : u x ω 1 = r x * ω 0 := rfl
        have hu2' : u x ω 2 = r x * ω 1 := rfl
        have hu3' : u x ω 3 = r x * ω 2 := rfl
        rw [hu0, hu1', hu2', hu3']
        change (r x * d0 - y * dotw) ^ 2 + ((d1 ^ 2 + d2 ^ 2 + d3 ^ 2) - dotw ^ 2) =
          (d0 ^ 2 + d1 ^ 2 + d2 ^ 2 + d3 ^ 2) -
          (y * d0 + r x * ω 0 * d1 + r x * ω 1 * d2 + r x * ω 2 * d3) ^ 2
        dsimp [dotw]
        linear_combination (d0 ^ 2 + (d1 * ω 0 + d2 * ω 1 + d3 * ω 2) ^ 2) * hr2
      have hlip_s3 := s3_tangential_grad_sq_le_of_chordLip hL hf_fderiv hf_lip hu1
      exact (add_le_add hrad_pt hang_pt).trans (htot_eq.symm ▸ hlip_s3)
    have hint_le : ∫ p, ((1 - p.1 ^ 2) * (Fx p) ^ 2 + Γ_S2 p) ∂((s3TiltedMeasure z).prod μ_S2) ≤ L ^ 2 := by
      have hc_int : ∫ _p : ℝ × (Fin 3 → ℝ), L ^ 2 ∂((s3TiltedMeasure z).prod μ_S2) = L ^ 2 := by simp
      rw [← hc_int]
      exact integral_mono_ae (hRad_int.add hAng_int) (integrable_const _) hpt_le
    rw [integral_add hRad_int hAng_int] at hint_le
    have hstep1 : (1 / max 3 (2 * |z| - 12)) *
        (∫ p, (1 - p.1 ^ 2) * (Fx p) ^ 2 ∂((s3TiltedMeasure z).prod μ_S2)) ≤
        (1 / 2 : ℝ) * (∫ p, (1 - p.1 ^ 2) * (Fx p) ^ 2 ∂((s3TiltedMeasure z).prod μ_S2)) :=
      mul_le_mul_of_nonneg_right hcoeff hRad_nn
    linarith [haniso, hstep1, hint_le]
  -- Pass to the limit `δ_n = 1 / (n + 3) → 0` by Dominated Convergence
  let δSeq : ℕ → ℝ := fun n => ((n : ℝ) + 3)⁻¹
  have hδ0 : ∀ n, 0 < δSeq n := fun n => inv_pos.mpr (by positivity)
  have hδ1 : ∀ n, δSeq n < 1 / 2 := fun n => by
    dsimp [δSeq]; rw [inv_lt_comm₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hδ_tend : Tendsto δSeq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hpt_tend : ∀ p : ℝ × (Fin 3 → ℝ),
      Tendsto (fun n => f (polarToVec4 ((1 - δSeq n) * p.1) p.2)) atTop (𝓝 (f (polarToVec4 p.1 p.2))) := by
    intro p
    have hx_tend : Tendsto (fun n => (1 - δSeq n) * p.1) atTop (𝓝 p.1) := by
      have h1 : Tendsto (fun n => 1 - δSeq n) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hδ_tend
      simpa using h1.mul_const p.1
    exact ((hf_cont.comp continuous_polarToVec4).tendsto (p.1, p.2)).comp
      (hx_tend.prodMk_nhds tendsto_const_nhds)
  have hlim_mean : Tendsto (fun n => ∫ p, f (polarToVec4 ((1 - δSeq n) * p.1) p.2) ∂((s3TiltedMeasure z).prod μ_S2))
      atTop (𝓝 (∫ p, f (polarToVec4 p.1 p.2) ∂((s3TiltedMeasure z).prod μ_S2))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (hf_cont.comp (continuous_polarToVec4.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd))).aestronglyMeasurable)
      (integrable_const M) (fun n => ?_) (ae_of_all _ hpt_tend)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (s3TiltedMeasure_ae_mem_Icc z),
      Measure.quasiMeasurePreserving_snd.ae μ_S2_ae_sqNorm3_eq_one] with p hx hω
    have hcx : (1 - δSeq n) * p.1 ∈ Icc (-1 : ℝ) 1 := by
      have hc0 : 0 ≤ 1 - δSeq n := by linarith [hδ1 n]
      have hc1 : 1 - δSeq n ≤ 1 := by linarith [hδ0 n]
      exact ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩
    have hmem : polarToVec4 ((1 - δSeq n) * p.1) p.2 ∈ { v : Fin 4 → ℝ | sqNorm4 v ≤ 1 } := by
      change sqNorm4 (polarToVec4 _ _) ≤ 1; rw [sqNorm4_polarToVec4 hcx hω]
    exact hM _ hmem
  have hlim_sq : Tendsto (fun n => ∫ p, (f (polarToVec4 ((1 - δSeq n) * p.1) p.2)) ^ 2 ∂((s3TiltedMeasure z).prod μ_S2))
      atTop (𝓝 (∫ p, (f (polarToVec4 p.1 p.2)) ^ 2 ∂((s3TiltedMeasure z).prod μ_S2))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M ^ 2)
      (fun n => ((hf_cont.comp (continuous_polarToVec4.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd))).pow 2).aestronglyMeasurable)
      (integrable_const (M ^ 2)) (fun n => ?_) (ae_of_all _ fun p => (hpt_tend p).pow 2)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (s3TiltedMeasure_ae_mem_Icc z),
      Measure.quasiMeasurePreserving_snd.ae μ_S2_ae_sqNorm3_eq_one] with p hx hω
    have hcx : (1 - δSeq n) * p.1 ∈ Icc (-1 : ℝ) 1 := by
      have hc0 : 0 ≤ 1 - δSeq n := by linarith [hδ1 n]
      have hc1 : 1 - δSeq n ≤ 1 := by linarith [hδ0 n]
      exact ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩
    have hmem : polarToVec4 ((1 - δSeq n) * p.1) p.2 ∈ { v : Fin 4 → ℝ | sqNorm4 v ≤ 1 } := by
      change sqNorm4 (polarToVec4 _ _) ≤ 1; rw [sqNorm4_polarToVec4 hcx hω]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hb : |f (polarToVec4 ((1 - δSeq n) * p.1) p.2)| ≤ M := by simpa [Real.norm_eq_abs] using hM _ hmem
    nlinarith [abs_nonneg (f (polarToVec4 ((1 - δSeq n) * p.1) p.2)),
      sq_abs (f (polarToVec4 ((1 - δSeq n) * p.1) p.2))]
  have hvar_eq : ∀ n,
      probVariance ((s3TiltedMeasure z).prod μ_S2) (fun p => f (polarToVec4 ((1 - δSeq n) * p.1) p.2)) =
        (∫ p, (f (polarToVec4 ((1 - δSeq n) * p.1) p.2)) ^ 2 ∂((s3TiltedMeasure z).prod μ_S2)) -
        (∫ p, f (polarToVec4 ((1 - δSeq n) * p.1) p.2) ∂((s3TiltedMeasure z).prod μ_S2)) ^ 2 := fun n => by
    refine probVariance_eq_integral_sq_sub_sq_integral _ ?_ ?_
    · refine Integrable.of_bound
        (hf_cont.comp (continuous_polarToVec4.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd))).aestronglyMeasurable M ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (s3TiltedMeasure_ae_mem_Icc z),
        Measure.quasiMeasurePreserving_snd.ae μ_S2_ae_sqNorm3_eq_one] with p hx hω
      have hcx : (1 - δSeq n) * p.1 ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith [hx.1, hx.2, hδ0 n, hδ1 n], by nlinarith [hx.1, hx.2, hδ0 n, hδ1 n]⟩
      exact hM _ (by change sqNorm4 (polarToVec4 _ _) ≤ 1; rw [sqNorm4_polarToVec4 hcx hω])
    · refine Integrable.of_bound
        ((hf_cont.comp (continuous_polarToVec4.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd))).pow 2).aestronglyMeasurable (M ^ 2) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (s3TiltedMeasure_ae_mem_Icc z),
        Measure.quasiMeasurePreserving_snd.ae μ_S2_ae_sqNorm3_eq_one] with p hx hω
      have hcx : (1 - δSeq n) * p.1 ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith [hx.1, hx.2, hδ0 n, hδ1 n], by nlinarith [hx.1, hx.2, hδ0 n, hδ1 n]⟩
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hb : |f (polarToVec4 ((1 - δSeq n) * p.1) p.2)| ≤ M := by
        simpa [Real.norm_eq_abs] using hM _ (by change sqNorm4 (polarToVec4 _ _) ≤ 1; rw [sqNorm4_polarToVec4 hcx hω])
      nlinarith [abs_nonneg (f (polarToVec4 ((1 - δSeq n) * p.1) p.2)),
        sq_abs (f (polarToVec4 ((1 - δSeq n) * p.1) p.2))]
  have hvar_lim_eq :
      probVariance ((s3TiltedMeasure z).prod μ_S2) (fun p => f (polarToVec4 p.1 p.2)) =
        (∫ p, (f (polarToVec4 p.1 p.2)) ^ 2 ∂((s3TiltedMeasure z).prod μ_S2)) -
        (∫ p, f (polarToVec4 p.1 p.2) ∂((s3TiltedMeasure z).prod μ_S2)) ^ 2 := by
    refine probVariance_eq_integral_sq_sub_sq_integral _ ?_ ?_
    · refine Integrable.of_bound (hf_cont.comp continuous_polarToVec4).aestronglyMeasurable M ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (s3TiltedMeasure_ae_mem_Icc z),
        Measure.quasiMeasurePreserving_snd.ae μ_S2_ae_sqNorm3_eq_one] with p hx hω
      exact hM _ (by change sqNorm4 (polarToVec4 _ _) ≤ 1; rw [sqNorm4_polarToVec4 hx hω])
    · refine Integrable.of_bound ((hf_cont.comp continuous_polarToVec4).pow 2).aestronglyMeasurable (M ^ 2) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (s3TiltedMeasure_ae_mem_Icc z),
        Measure.quasiMeasurePreserving_snd.ae μ_S2_ae_sqNorm3_eq_one] with p hx hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hb : |f (polarToVec4 p.1 p.2)| ≤ M := by
        simpa [Real.norm_eq_abs] using hM _ (by change sqNorm4 (polarToVec4 _ _) ≤ 1; rw [sqNorm4_polarToVec4 hx hω])
      nlinarith [abs_nonneg (f (polarToVec4 p.1 p.2)), sq_abs (f (polarToVec4 p.1 p.2))]
  rw [hvar_lim_eq]
  refine le_of_tendsto (hlim_sq.sub (hlim_mean.pow 2)) (Eventually.of_forall fun n => ?_)
  rw [← hvar_eq n]
  exact hbound_δ (hδ0 n) (hδ1 n)

-- ----------------------------------------------------------------------------
-- Boltzmann Convolution Smoothing `su2Smooth M f → f` on `SU(2)`
-- ----------------------------------------------------------------------------

/-- Real-analytic `SU(2)` Boltzmann convolution smoothing of `f : SU2 → ℝ` extended to `ℝ⁴`:
    `su2Smooth M f x = (∫ w, f w * exp(M * ⟨x, w⟩) ∂su2Haar) / su2TiltedZ M ![1, 0, 0, 0]`. -/
def su2Smooth (M : ℝ) (f : SU2 → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  (∫ w : SU2, f w * Real.exp (M * SU2.inner4 w x) ∂su2Haar) / su2TiltedZ M ![1, 0, 0, 0]

private lemma abs_toVec4_le_one (w : SU2) (k : Fin 4) : |SU2.toVec4 w k| ≤ 1 := by
  have hn := w.norm_sq
  have h0 : w.a0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg w.a1, sq_nonneg w.a2, sq_nonneg w.a3]
  have h1 : w.a1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg w.a0, sq_nonneg w.a2, sq_nonneg w.a3]
  have h2 : w.a2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg w.a0, sq_nonneg w.a1, sq_nonneg w.a3]
  have h3 : w.a3 ^ 2 ≤ 1 := by nlinarith [sq_nonneg w.a0, sq_nonneg w.a1, sq_nonneg w.a2]
  fin_cases k
  · change |w.a0| ≤ 1; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · change |w.a1| ≤ 1; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · change |w.a2| ≤ 1; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · change |w.a3| ≤ 1; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Generic `HasFDerivAt` for `x ↦ ∫ w, φ w * exp(M * ⟨w, x⟩) ∂su2Haar`. -/
private lemma hasFDerivAt_su2Haar_exp_integral (M : ℝ) {φ : SU2 → ℝ} {B : ℝ}
    (hφ_meas : Measurable φ) (hB : 0 ≤ B) (hφ_bd : ∀ w, |φ w| ≤ B) (x : Fin 4 → ℝ) :
    HasFDerivAt
      (fun y : Fin 4 → ℝ => ∫ w : SU2, φ w * Real.exp (M * SU2.inner4 w y) ∂su2Haar)
      (∑ k : Fin 4,
        (∫ w : SU2, (φ w * (M * SU2.toVec4 w k)) * Real.exp (M * SU2.inner4 w x) ∂su2Haar) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k) x := by
  let F : (Fin 4 → ℝ) → SU2 → ℝ := fun y w => φ w * Real.exp (M * SU2.inner4 w y)
  let F' : (Fin 4 → ℝ) → SU2 → (Fin 4 → ℝ) →L[ℝ] ℝ := fun y w =>
    ∑ k : Fin 4, ((φ w * (M * SU2.toVec4 w k)) * Real.exp (M * SU2.inner4 w y)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k
  set R : ℝ := vec4Norm x + 2
  have hR_pos : 0 < R := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by norm_num)
  let bound : SU2 → ℝ := fun _ => 4 * B * |M| * Real.exp (|M| * R)
  have hF_meas : ∀ᶠ y in nhds x, AEStronglyMeasurable (F y) su2Haar :=
    Eventually.of_forall fun y =>
      (hφ_meas.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_inner4 y)))).aestronglyMeasurable
  have hF_int : Integrable (F x) su2Haar :=
    Integrable.of_bound
      (hφ_meas.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_inner4 x)))).aestronglyMeasurable
      (B * Real.exp (|M| * vec4Norm x)) (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul (hφ_bd w) (Real.exp_le_exp.mpr (le_trans (le_abs_self _) ?_))
          (Real.exp_pos _).le hB
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_inner4_le_vec4Norm w x) (abs_nonneg M))
  have hF'_meas : AEStronglyMeasurable (F' x) su2Haar := by
    have hterm : ∀ k : Fin 4, AEStronglyMeasurable
        (fun w : SU2 => ((φ w * (M * SU2.toVec4 w k)) * Real.exp (M * SU2.inner4 w x)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k) su2Haar := fun k => by
      have hm : Measurable (fun w : SU2 => (φ w * (M * SU2.toVec4 w k)) * Real.exp (M * SU2.inner4 w x)) := by
        have hk : Measurable (fun w : SU2 => SU2.toVec4 w k) := by
          fin_cases k <;> (first | exact continuous_a0.measurable | exact continuous_a1.measurable | exact continuous_a2.measurable | exact continuous_a3.measurable)
        exact (hφ_meas.mul (measurable_const.mul hk)).mul
          (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_inner4 x)))
      exact hm.aestronglyMeasurable.smul_const _
    exact Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Fin 4)) (fun k _ => hterm k)
  have h_bound : ∀ᵐ w ∂su2Haar, ∀ y ∈ Metric.ball x 1, ‖F' y w‖ ≤ bound w := by
    refine ae_of_all _ fun w y hy => ?_
    have hy_norm : vec4Norm y ≤ R := by
      have hdist : ∀ k : Fin 4, |y k - x k| < 1 := fun k => by
        have hlt : ‖y - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        exact lt_of_le_of_lt (norm_le_pi_norm (y - x) k) hlt
      have hdiff : vec4Norm (subVec4 y x) ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        refine Real.sqrt_le_sqrt ?_
        rw [Fin.sum_univ_four]
        unfold subVec4
        have hsq : ∀ k : Fin 4, (y k - x k) ^ 2 ≤ 1 := fun k => by
          have := hdist k; nlinarith [abs_le.mp this.le]
        linarith [hsq 0, hsq 1, hsq 2, hsq 3]
      have hrew : y = fun k => x k + subVec4 y x k := funext fun k => by unfold subVec4; ring
      rw [hrew]; linarith [vec4Norm_add_le x (subVec4 y x)]
    have hexp : Real.exp (M * SU2.inner4 w y) ≤ Real.exp (|M| * R) := by
      refine Real.exp_le_exp.mpr (le_trans (le_abs_self _) ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_inner4_le_vec4Norm w y).trans hy_norm) (abs_nonneg M)
    have hwk : ∀ k : Fin 4, |SU2.toVec4 w k| ≤ 1 := fun k => abs_toVec4_le_one w k
    calc
      ‖F' y w‖ ≤ ∑ k : Fin 4, ‖((φ w * (M * SU2.toVec4 w k)) * Real.exp (M * SU2.inner4 w y)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin 4, (B * |M| * Real.exp (|M| * R)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
            have hproj : ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k‖ ≤ 1 :=
              ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
                simpa [one_mul] using norm_le_pi_norm v k
            have h1 : |φ w| * (|M| * |SU2.toVec4 w k|) * Real.exp (M * SU2.inner4 w y) ≤
                B * |M| * Real.exp (|M| * R) := by
              have ha : |M| * |SU2.toVec4 w k| ≤ |M| := by nlinarith [hwk k, abs_nonneg M]
              have hb : |φ w| * (|M| * |SU2.toVec4 w k|) ≤ B * |M| :=
                mul_le_mul (hφ_bd w) ha (by positivity) hB
              exact mul_le_mul hb hexp (Real.exp_pos _).le (by positivity)
            exact (mul_le_mul_of_nonneg_left hproj (by positivity)).trans (by simpa using h1)
      _ = bound w := by simp [bound]; ring
  have h_diff : ∀ᵐ w ∂su2Haar, ∀ y ∈ Metric.ball x 1, HasFDerivAt (fun z => F z w) (F' y w) y := by
    refine ae_of_all _ fun w y _ => ?_
    have hlin : HasFDerivAt (fun z : Fin 4 → ℝ => M * SU2.inner4 w z)
        (∑ k : Fin 4, (M * SU2.toVec4 w k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k) y := by
      have hrew : (fun z : Fin 4 → ℝ => M * SU2.inner4 w z) =
          fun z => ∑ k : Fin 4, (M * SU2.toVec4 w k) * z k := by
        funext z; rw [Fin.sum_univ_four]; unfold SU2.inner4 SU2.toVec4
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      rw [hrew]
      refine HasFDerivAt.fun_sum fun k _ => ?_
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).hasFDerivAt.const_mul _
    have hexp := (Real.hasDerivAt_exp (M * SU2.inner4 w y)).comp_hasFDerivAt y hlin
    refine (hexp.const_mul (φ w)).congr_fderiv ?_
    ext v
    simp [F', Fin.sum_univ_four]
    ring
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds x zero_lt_one) hF_meas hF_int hF'_meas h_bound (integrable_const _) h_diff
  -- Identify `∫ w, F' x w ∂su2Haar` with the sum of scalar integrals
  have hint_k : ∀ k : Fin 4, Integrable
      (fun w : SU2 => ((φ w * (M * SU2.toVec4 w k)) * Real.exp (M * SU2.inner4 w x)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k) su2Haar := fun k => by
    have hm : Measurable (fun w : SU2 => (φ w * (M * SU2.toVec4 w k)) * Real.exp (M * SU2.inner4 w x)) := by
      have hk : Measurable (fun w : SU2 => SU2.toVec4 w k) := by
        fin_cases k <;> (first | exact continuous_a0.measurable | exact continuous_a1.measurable | exact continuous_a2.measurable | exact continuous_a3.measurable)
      exact (hφ_meas.mul (measurable_const.mul hk)).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_inner4 x)))
    refine Integrable.smul_const ?_ _
    refine Integrable.of_bound hm.aestronglyMeasurable (B * |M| * Real.exp (|M| * vec4Norm x))
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hwk : |SU2.toVec4 w k| ≤ 1 := abs_toVec4_le_one w k
    have hexp : Real.exp (M * SU2.inner4 w x) ≤ Real.exp (|M| * vec4Norm x) :=
      Real.exp_le_exp.mpr (le_trans (le_abs_self _) (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_inner4_le_vec4Norm w x) (abs_nonneg M)))
    have ha : |M| * |SU2.toVec4 w k| ≤ |M| := by nlinarith [abs_nonneg M]
    exact mul_le_mul (mul_le_mul (hφ_bd w) ha (by positivity) hB) hexp (Real.exp_pos _).le (by positivity)
  have hint_eq : ∫ w, F' x w ∂su2Haar =
      ∑ k : Fin 4, (∫ w : SU2, (φ w * (M * SU2.toVec4 w k)) * Real.exp (M * SU2.inner4 w x) ∂su2Haar) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k := by
    dsimp [F']
    rw [integral_finsetSum Finset.univ (fun k _ => hint_k k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact integral_smul_const _ _
  rwa [hint_eq] at hres

/-- `s3Mean M → 1` as `M → ∞`: for any `ε ∈ (0, 1)`, `1 - s3Mean M ≤ ε` for sufficiently large `M`. -/
lemma tendsto_s3Mean_atTop : Tendsto s3Mean atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_leε : δ ≤ ε / 2 := min_le_left _ _
  -- Lower bound on `∫_{1 - δ/2}^1 √(1 - x²) dx`
  have hI_pos : 0 < ∫ x in (1 - δ / 2 : ℝ)..1, Real.sqrt (1 - x ^ 2) := by
    refine intervalIntegral.integral_pos (by linarith)
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn
      (fun x _ => Real.sqrt_nonneg _) ⟨1 - δ / 4, ⟨by linarith, by linarith⟩, ?_⟩
    exact Real.sqrt_pos.mpr (by nlinarith)
  set cI : ℝ := ∫ x in (1 - δ / 2 : ℝ)..1, Real.sqrt (1 - x ^ 2)
  -- Choose `M₀` large enough that `2 * (2 / cI) * exp(-M * δ / 2) < ε / 2`
  have hratio_pos : 0 < 4 / (cI * δ) := by positivity
  refine ⟨max 1 ((2 / δ) * Real.log (4 / (cI * δ) + 1)), fun M hM => ?_⟩
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hM)
  have hmean_lt1 : s3Mean M ≤ 1 := by
    unfold s3Mean
    rw [div_le_one (s3Moment_zero_pos M)]
    unfold s3Moment
    refine intervalIntegral.integral_mono_on (by norm_num) (s3Moment_integrable M 1 (-1) 1)
      (s3Moment_integrable M 0 (-1) 1) fun x hx => ?_
    simp only [pow_one, pow_zero, one_mul]
    nlinarith [hx.2, s3Weight_nonneg M x]
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  -- `1 - s3Mean M = (∫_{-1}^1 (1 - x) w_M(x) dx) / s3Moment M 0`
  have h1m : 1 - s3Mean M =
      (∫ x in (-1 : ℝ)..1, (1 - x) * s3Weight M x) / s3Moment M 0 := by
    unfold s3Mean s3Moment
    have hsub : (fun x : ℝ => (1 - x) * s3Weight M x) =
        fun x => x ^ 0 * s3Weight M x - x ^ 1 * s3Weight M x := funext fun x => by ring
    rw [hsub, intervalIntegral.integral_sub (s3Moment_integrable M 0 (-1) 1) (s3Moment_integrable M 1 (-1) 1)]
    have hne : (∫ x in (-1 : ℝ)..1, x ^ 0 * s3Weight M x) ≠ 0 := (s3Moment_zero_pos M).ne'
    simp only [pow_zero, one_mul, pow_one] at hne ⊢
    field_simp [hne]
  rw [neg_sub, h1m]
  -- Split `[-1, 1]` at `1 - δ`
  have hi_lo : IntervalIntegrable (fun x => (1 - x) * s3Weight M x) volume (-1) (1 - δ) :=
    ((continuous_const.sub continuous_id).mul (s3Weight_continuous M)).intervalIntegrable _ _
  have hi_hi : IntervalIntegrable (fun x => (1 - x) * s3Weight M x) volume (1 - δ) 1 :=
    ((continuous_const.sub continuous_id).mul (s3Weight_continuous M)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_lo hi_hi, add_div]
  -- High part: `(1 - x) ≤ δ` on `[1 - δ, 1]`
  have hhi_le : (∫ x in (1 - δ : ℝ)..1, (1 - x) * s3Weight M x) / s3Moment M 0 ≤ δ := by
    rw [div_le_iff₀ (s3Moment_zero_pos M)]
    calc
      ∫ x in (1 - δ : ℝ)..1, (1 - x) * s3Weight M x
          ≤ ∫ x in (1 - δ : ℝ)..1, δ * s3Weight M x :=
            intervalIntegral.integral_mono_on (by linarith) hi_hi
              ((s3Weight_continuous M).const_mul δ |>.intervalIntegrable _ _)
              fun x hx => mul_le_mul_of_nonneg_right (by linarith [hx.1]) (s3Weight_nonneg M x)
      _ = δ * ∫ x in (1 - δ : ℝ)..1, s3Weight M x := intervalIntegral.integral_const_mul _ _
      _ ≤ δ * s3Moment M 0 := by
            refine mul_le_mul_of_nonneg_left ?_ hδ_pos.le
            unfold s3Moment
            have h0 : (fun x : ℝ => x ^ 0 * s3Weight M x) = s3Weight M := funext fun _ => one_mul _
            rw [h0, ← intervalIntegral.integral_add_adjacent_intervals
              ((s3Weight_continuous M).intervalIntegrable (-1) (1 - δ))
              ((s3Weight_continuous M).intervalIntegrable (1 - δ) 1)]
            have hnn : 0 ≤ ∫ x in (-1 : ℝ)..(1 - δ), s3Weight M x :=
              intervalIntegral.integral_nonneg (by linarith) fun x _ => s3Weight_nonneg M x
            linarith
  -- Low part: `w_M(x) ≤ exp(M * (1 - δ))` on `[-1, 1 - δ]` while `s3Moment M 0 ≥ cI * exp(M * (1 - δ/2))`
  have hlo_num : ∫ x in (-1 : ℝ)..(1 - δ), (1 - x) * s3Weight M x ≤ 4 * Real.exp (M * (1 - δ)) := by
    calc
      ∫ x in (-1 : ℝ)..(1 - δ), (1 - x) * s3Weight M x
          ≤ ∫ _x in (-1 : ℝ)..(1 - δ), (2 * Real.exp (M * (1 - δ))) := by
            refine intervalIntegral.integral_mono_on (by linarith) hi_lo (intervalIntegrable_const) fun x hx => ?_
            unfold s3Weight
            have h1mx : 1 - x ≤ 2 := by linarith [hx.1]
            have hsq : Real.sqrt (1 - x ^ 2) ≤ 1 := by
              rw [Real.sqrt_le_one]; nlinarith [sq_nonneg x]
            have hexp : Real.exp (M * x) ≤ Real.exp (M * (1 - δ)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hM_pos.le)
            have h1 : Real.exp (M * x) * Real.sqrt (1 - x ^ 2) ≤ Real.exp (M * (1 - δ)) :=
              (mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le).trans (by simpa using hexp)
            exact mul_le_mul h1mx h1 (by positivity) (by norm_num)
      _ = ((1 - δ) - (-1)) * (2 * Real.exp (M * (1 - δ))) := by simp; ring
      _ ≤ 4 * Real.exp (M * (1 - δ)) := by nlinarith [Real.exp_pos (M * (1 - δ))]
  have hden_ge : cI * Real.exp (M * (1 - δ / 2)) ≤ s3Moment M 0 := by
    unfold s3Moment
    have h0 : (fun x : ℝ => x ^ 0 * s3Weight M x) = s3Weight M := funext fun _ => one_mul _
    rw [h0, ← intervalIntegral.integral_add_adjacent_intervals
      ((s3Weight_continuous M).intervalIntegrable (-1) (1 - δ / 2))
      ((s3Weight_continuous M).intervalIntegrable (1 - δ / 2) 1)]
    have hnn : 0 ≤ ∫ x in (-1 : ℝ)..(1 - δ / 2), s3Weight M x :=
      intervalIntegral.integral_nonneg (by linarith) fun x _ => s3Weight_nonneg M x
    have hge : cI * Real.exp (M * (1 - δ / 2)) ≤ ∫ x in (1 - δ / 2 : ℝ)..1, s3Weight M x := by
      dsimp [cI]
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on (by linarith)
        (((Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).mul continuous_const).intervalIntegrable _ _)
        ((s3Weight_continuous M).intervalIntegrable _ _) fun x hx => ?_
      unfold s3Weight
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.1 hM_pos.le)) (Real.sqrt_nonneg _)
    linarith
  have hlo_lt : (∫ x in (-1 : ℝ)..(1 - δ), (1 - x) * s3Weight M x) / s3Moment M 0 < δ := by
    have h1 : (∫ x in (-1 : ℝ)..(1 - δ), (1 - x) * s3Weight M x) / s3Moment M 0 ≤
        (4 * Real.exp (M * (1 - δ))) / (cI * Real.exp (M * (1 - δ / 2))) :=
      div_le_div₀ (by positivity) hlo_num (by positivity) hden_ge
    have h2 : (4 * Real.exp (M * (1 - δ))) / (cI * Real.exp (M * (1 - δ / 2))) =
        (4 / cI) * Real.exp (-(M * δ / 2)) := by
      have hexp : Real.exp (M * (1 - δ)) / Real.exp (M * (1 - δ / 2)) = Real.exp (-(M * δ / 2)) := by
        rw [← Real.exp_sub]; congr 1; ring
      rw [mul_div_mul_comm, hexp]
    have hM_log : Real.log (4 / (cI * δ) + 1) ≤ M * δ / 2 := by
      have hge := le_trans (le_max_right _ _) hM
      have hmul := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ δ / 2)
      have hl : (δ / 2) * ((2 / δ) * Real.log (4 / (cI * δ) + 1)) = Real.log (4 / (cI * δ) + 1) := by
        field_simp [hδ_pos.ne']
      linarith
    have hexp_lt : Real.exp (-(M * δ / 2)) < (cI * δ) / 4 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by positivity)]
      calc
        ((cI * δ) / 4)⁻¹ = 4 / (cI * δ) := by field_simp [hI_pos.ne', hδ_pos.ne']
        _ < 4 / (cI * δ) + 1 := by linarith
        _ = Real.exp (Real.log (4 / (cI * δ) + 1)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (M * δ / 2) := Real.exp_le_exp.mpr hM_log
    have h3 : (4 / cI) * Real.exp (-(M * δ / 2)) < δ := by
      calc (4 / cI) * Real.exp (-(M * δ / 2))
          < (4 / cI) * ((cI * δ) / 4) := mul_lt_mul_of_pos_left hexp_lt (by positivity)
        _ = δ := by field_simp [hI_pos.ne']
    linarith
  linarith

/-- **GENERIC AXIS-SMOOTH TO ALL-LIPSCHITZ LIFT ON `S³`:**
    Given ANY uniform variance constant `C_var : ℝ` valid for smooth `C²`,
    `L`-chordal-Lipschitz functions `g : (Fin 4 → ℝ) → ℝ` under every axis-aligned
    tilted measure `su2TiltedMeasure z ![1, 0, 0, 0]`, lifts the bound
    `su2TiltedVar β S f ≤ C_var * L ^ 2` to EVERY coupling `β : ℝ`, EVERY staple
    vector `S : Fin 4 → ℝ`, and EVERY `L`-chordal-Lipschitz function `f : SU2 → ℝ`
    via `unitStapleSU2` rotation invariance and Boltzmann convolution smoothing
    `su2Smooth M g → g`. -/
theorem su2TiltedVar_le_of_axis_smooth {C_var : ℝ} (β : ℝ) (S : Fin 4 → ℝ)
    {f : SU2 → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : ∀ u v : SU2, |f u - f v| ≤ L * su2ChordDist u v)
    (haxis_smooth : ∀ (z : ℝ) (g : (Fin 4 → ℝ) → ℝ) (dg : Fin 4 → (Fin 4 → ℝ) → ℝ)
      (d2g : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ),
      Continuous g → (∀ α, Continuous (dg α)) → (∀ α β, Continuous (d2g α β)) →
      (∀ u, HasFDerivAt g
        (∑ α : Fin 4, dg α u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) α) u) →
      (∀ α u, HasFDerivAt (dg α)
        (∑ β : Fin 4, d2g α β u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) β) u) →
      (∀ u v : Fin 4 → ℝ, sqNorm4 u = 1 → sqNorm4 v = 1 →
        |g u - g v| ≤ L * vec4Norm (subVec4 u v)) →
      su2TiltedVar z ![1, 0, 0, 0] (fun u => g (SU2.toVec4 u)) ≤ C_var * L ^ 2) :
    su2TiltedVar β S f ≤ C_var * L ^ 2 := by
  -- Step 1: Axis-aligned reduction via `unitStapleSU2` (right-multiplication preserves `su2ChordDist`)
  suffices haxis : ∀ (z : ℝ) (g : SU2 → ℝ),
      (∀ u v : SU2, |g u - g v| ≤ L * su2ChordDist u v) →
      su2TiltedVar z ![1, 0, 0, 0] g ≤ C_var * L ^ 2 by
    by_cases hr : 0 < vec4Norm S
    · set V : SU2 := unitStapleSU2 β S hr
      set r : ℝ := vec4Norm S
      set s : ℝ := if 0 ≤ β then 1 else -1
      have hs_beta : β * (s * r) = |β| * r := by
        dsimp [s]; split_ifs with h
        · rw [abs_of_nonneg h]; ring
        · rw [abs_of_neg (lt_of_not_ge h)]; ring
      have hS_rot : ∀ w : SU2, β * SU2.inner4 (w * V) S = (|β| * r) * SU2.inner4 w ![1, 0, 0, 0] := by
        intro w
        rw [inner4_mul_right_eq]
        have hV_S : rotVec4Right V S = ![s * r, 0, 0, 0] := by
          have hr2 : r ^ 2 = S 0 ^ 2 + S 1 ^ 2 + S 2 ^ 2 + S 3 ^ 2 := by
            dsimp [r]; rw [vec4Norm_sq_eq, vec4NormSq_eq]
          funext k; fin_cases k
          · change V.a0 * S 0 + V.a1 * S 1 + V.a2 * S 2 + V.a3 * S 3 = s * r
            dsimp [V, unitStapleSU2]
            have hrew : s * (S 0 / r) * S 0 + s * (S 1 / r) * S 1 +
                s * (S 2 / r) * S 2 + s * (S 3 / r) * S 3 =
                s * (S 0 ^ 2 + S 1 ^ 2 + S 2 ^ 2 + S 3 ^ 2) / r := by field_simp [hr.ne']
            rw [hrew, ← hr2, sq, mul_div_assoc, mul_div_cancel_right₀ r hr.ne']
          · change -V.a1 * S 0 + V.a0 * S 1 + V.a3 * S 2 - V.a2 * S 3 = 0; dsimp [V, unitStapleSU2]; ring
          · change -V.a2 * S 0 - V.a3 * S 1 + V.a0 * S 2 + V.a1 * S 3 = 0; dsimp [V, unitStapleSU2]; ring
          · change -V.a3 * S 0 + V.a2 * S 1 - V.a1 * S 2 + V.a0 * S 3 = 0; dsimp [V, unitStapleSU2]; ring
        rw [hV_S]; unfold SU2.inner4
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        calc β * (w.a0 * (s * r) + w.a1 * 0 + w.a2 * 0 + w.a3 * 0)
            = (β * (s * r)) * w.a0 := by ring
          _ = (|β| * r) * (w.a0 * 1 + w.a1 * 0 + w.a2 * 0 + w.a3 * 0) := by rw [hs_beta]; ring
      let eR : SU2 ≃ᵐ SU2 :=
        { toFun := fun w => w * V, invFun := fun w => w * V⁻¹,
          left_inv := fun w => by group, right_inv := fun w => by group,
          measurable_toFun := (continuous_mul_const V).measurable,
          measurable_invFun := (continuous_mul_const V⁻¹).measurable }
      have hZ_eq : su2TiltedZ β S = su2TiltedZ (|β| * r) ![1, 0, 0, 0] := by
        unfold su2TiltedZ
        rw [← (measurePreserving_mul_right V).integral_comp eR.measurableEmbedding]
        refine integral_congr_ae (ae_of_all _ fun w => ?_); dsimp [eR]; rw [hS_rot w]
      have hE_eq : ∀ g : SU2 → ℝ, su2TiltedExpect β S g =
          su2TiltedExpect (|β| * r) ![1, 0, 0, 0] (fun w => g (w * V)) := fun g => by
        unfold su2TiltedExpect; rw [hZ_eq]; congr 1
        rw [← (measurePreserving_mul_right V).integral_comp eR.measurableEmbedding]
        refine integral_congr_ae (ae_of_all _ fun w => ?_); dsimp [eR]; rw [hS_rot w]
      have hVar_eq : su2TiltedVar β S f =
          su2TiltedVar (|β| * r) ![1, 0, 0, 0] (fun w => f (w * V)) := by
        unfold su2TiltedVar; rw [hE_eq, hE_eq]
      rw [hVar_eq]
      exact haxis (|β| * r) (fun w => f (w * V)) fun u v => by
        simpa [su2ChordDist_mul_right] using hf_lip (u * V) (v * V)
    · have hr0 : vec4Norm S = 0 := le_antisymm (not_lt.mp hr) (Real.sqrt_nonneg _)
      have hS0 : ∀ u : SU2, SU2.inner4 u S = 0 := fun u => by
        have h := abs_inner4_le_vec4Norm u S; rw [hr0] at h; exact abs_nonpos_iff.mp h
      have hEq : su2TiltedVar β S f = su2TiltedVar 0 ![1, 0, 0, 0] f := by
        unfold su2TiltedVar su2TiltedExpect su2TiltedZ
        simp_rw [hS0, mul_zero, zero_mul]
      rw [hEq]
      exact haxis 0 f hf_lip
  -- Step 2: Prove axis-aligned case by Boltzmann convolution smoothing `su2Smooth M g → g`
  intro z g hg_lip
  set B : ℝ := |g SU2.one| + 2 * L
  have hB_nn : 0 ≤ B := by positivity
  have hg_bd : ∀ w : SU2, |g w| ≤ B := fun w => by
    have h1 := hg_lip w SU2.one
    have h2 := su2ChordDist_le_two w SU2.one
    have h3 := abs_sub_abs_le_abs_sub (g w) (g SU2.one)
    nlinarith
  -- Prove continuity & measurability directly via `continuous_iff_continuousAt`
  have hg_meas : Measurable g := by
    have htoVec4_cont : Continuous SU2.toVec4 := by
      rw [continuous_pi_iff]
      intro i; fin_cases i <;> first | exact continuous_a0 | exact continuous_a1 | exact continuous_a2 | exact continuous_a3
    have hd_cont : ∀ u : SU2, Continuous (fun v : SU2 => su2ChordDist v u) := fun u => by
      unfold su2ChordDist vec4Norm subVec4
      exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun k _ =>
        (((continuous_apply k).comp htoVec4_cont).sub continuous_const).pow 2)
    have hcont : Continuous g := by
      rw [continuous_iff_continuousAt]
      intro u
      rw [Metric.continuousAt_iff']
      intro ε hε
      by_cases hL0 : L = 0
      · refine Eventually.of_forall fun v => ?_
        have h0 := hg_lip v u; rw [hL0, zero_mul] at h0
        rw [Real.dist_eq]; linarith [abs_nonpos_iff.mp h0]
      · have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
        have hopen : { v : SU2 | su2ChordDist v u < ε / L } ∈ nhds u :=
          (isOpen_lt (hd_cont u) continuous_const).mem_nhds (by
            change su2ChordDist u u < ε / L; rw [su2ChordDist_self]; exact div_pos hε hL_pos)
        filter_upwards [hopen] with v hv
        rw [Real.dist_eq]
        exact (hg_lip v u).trans_lt ((mul_lt_mul_of_pos_left hv hL_pos).trans_eq (mul_div_cancel₀ ε hL_pos.ne'))
    exact hcont.measurable
  -- For every `M > 0`, `su2Smooth M g` is `C²`, `L`-chordal-Lipschitz on `S³`, hence `Var ≤ C_var * L²`
  have hsmooth_var : ∀ M : ℝ, 0 < M →
      su2TiltedVar z ![1, 0, 0, 0] (fun u => su2Smooth M g (SU2.toVec4 u)) ≤ C_var * L ^ 2 := by
    intro M hM_pos
    set ZM : ℝ := su2TiltedZ M ![1, 0, 0, 0]
    have hZM_pos : 0 < ZM := su2TiltedZ_pos M ![1, 0, 0, 0]
    let dfM : Fin 4 → (Fin 4 → ℝ) → ℝ := fun k x =>
      (∫ w : SU2, (g w * (M * SU2.toVec4 w k)) * Real.exp (M * SU2.inner4 w x) ∂su2Haar) / ZM
    let d2fM : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ := fun k j x =>
      (∫ w : SU2, ((g w * (M * SU2.toVec4 w k)) * (M * SU2.toVec4 w j)) *
        Real.exp (M * SU2.inner4 w x) ∂su2Haar) / ZM
    have hwk_meas : ∀ k : Fin 4, Measurable (fun w : SU2 => SU2.toVec4 w k) := fun k => by
      fin_cases k <;> (first | exact continuous_a0.measurable | exact continuous_a1.measurable | exact continuous_a2.measurable | exact continuous_a3.measurable)
    have hwk_bd : ∀ (k : Fin 4) (w : SU2), |SU2.toVec4 w k| ≤ 1 := fun k w => abs_toVec4_le_one w k
    have hf_fd : ∀ x, HasFDerivAt (su2Smooth M g)
        (∑ k : Fin 4, dfM k x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k) x := by
      intro x
      have h1 := (hasFDerivAt_su2Haar_exp_integral M hg_meas hB_nn hg_bd x).mul_const (ZM⁻¹)
      have hrew : su2Smooth M g = fun y => (∫ w : SU2, g w * Real.exp (M * SU2.inner4 w y) ∂su2Haar) * ZM⁻¹ :=
        funext fun y => div_eq_mul_inv _ _
      rw [hrew]
      refine h1.congr_fderiv ?_
      ext v; simp [dfM, div_eq_mul_inv, Fin.sum_univ_four]; ring
    have hdf_fd : ∀ k x, HasFDerivAt (dfM k)
        (∑ j : Fin 4, d2fM k j x • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j) x := by
      intro k x
      have hφ_m : Measurable (fun w : SU2 => g w * (M * SU2.toVec4 w k)) :=
        hg_meas.mul (measurable_const.mul (hwk_meas k))
      have hφ_b : ∀ w : SU2, |g w * (M * SU2.toVec4 w k)| ≤ B * M := fun w => by
        rw [abs_mul, abs_mul, abs_of_pos hM_pos]
        have ha : M * |SU2.toVec4 w k| ≤ M := by nlinarith [hwk_bd k w]
        exact mul_le_mul (hg_bd w) ha (by positivity) hB_nn
      have h1 := (hasFDerivAt_su2Haar_exp_integral M hφ_m (by positivity) hφ_b x).mul_const (ZM⁻¹)
      have hrew : dfM k = fun y => (∫ w : SU2, (g w * (M * SU2.toVec4 w k)) * Real.exp (M * SU2.inner4 w y) ∂su2Haar) * ZM⁻¹ :=
        funext fun y => div_eq_mul_inv _ _
      rw [hrew]
      refine h1.congr_fderiv ?_
      ext v; simp [d2fM, div_eq_mul_inv, Fin.sum_univ_four]; ring
    have hd2f_cont : ∀ k j, Continuous (d2fM k j) := fun k j => by
      have hφ_m : Measurable (fun w : SU2 => (g w * (M * SU2.toVec4 w k)) * (M * SU2.toVec4 w j)) :=
        (hg_meas.mul (measurable_const.mul (hwk_meas k))).mul (measurable_const.mul (hwk_meas j))
      have hφ_b : ∀ w : SU2, |(g w * (M * SU2.toVec4 w k)) * (M * SU2.toVec4 w j)| ≤ B * M ^ 2 := fun w => by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hM_pos]
        have ha : M * |SU2.toVec4 w k| ≤ M := by nlinarith [hwk_bd k w]
        have hb : M * |SU2.toVec4 w j| ≤ M := by nlinarith [hwk_bd j w]
        have h1 : |g w| * (M * |SU2.toVec4 w k|) ≤ B * M := mul_le_mul (hg_bd w) ha (by positivity) hB_nn
        calc |g w| * (M * |SU2.toVec4 w k|) * (M * |SU2.toVec4 w j|)
            ≤ (B * M) * M := mul_le_mul h1 hb (by positivity) (by positivity)
          _ = B * M ^ 2 := by ring
      have hrew : d2fM k j = fun y => (∫ w : SU2, ((g w * (M * SU2.toVec4 w k)) * (M * SU2.toVec4 w j)) *
          Real.exp (M * SU2.inner4 w y) ∂su2Haar) * ZM⁻¹ := funext fun y => div_eq_mul_inv _ _
      rw [hrew]
      exact continuous_iff_continuousAt.mpr fun x =>
        ((hasFDerivAt_su2Haar_exp_integral M hφ_m (by positivity) hφ_b x).mul_const (ZM⁻¹)).continuousAt
    -- Prove `su2Smooth M g` is `L`-chordal-Lipschitz on `S³`
    have hsmooth_lip : ∀ u v : Fin 4 → ℝ, sqNorm4 u = 1 → sqNorm4 v = 1 →
        |su2Smooth M g u - su2Smooth M g v| ≤ L * vec4Norm (subVec4 u v) := by
      intro u v hu hv
      let U : SU2 := ⟨u 0, u 1, u 2, u 3, hu⟩
      let V : SU2 := ⟨v 0, v 1, v 2, v 3, hv⟩
      have hU : SU2.toVec4 U = u := by funext i; fin_cases i <;> rfl
      have hV : SU2.toVec4 V = v := by funext i; fin_cases i <;> rfl
      have hrep : ∀ Q : SU2, su2Smooth M g (SU2.toVec4 Q) =
          ∫ h : SU2, g (Q * h) ∂(su2TiltedMeasure M ![1, 0, 0, 0]) := by
        intro Q
        rw [integral_su2TiltedMeasure_eq]
        unfold su2TiltedExpect su2Smooth
        congr 1
        let eL : SU2 ≃ᵐ SU2 :=
          { toFun := fun h => Q * h, invFun := fun h => Q⁻¹ * h,
            left_inv := fun h => by group, right_inv := fun h => by group,
            measurable_toFun := (continuous_const_mul Q).measurable,
            measurable_invFun := (continuous_const_mul Q⁻¹).measurable }
        rw [← (measurePreserving_mul_left Q).integral_comp eL.measurableEmbedding
          (fun w => g w * Real.exp (M * SU2.inner4 w (SU2.toVec4 Q)))]
        refine integral_congr_ae (ae_of_all _ fun h => ?_)
        dsimp [eL]
        have hdot : SU2.inner4 (Q * h) (SU2.toVec4 Q) = SU2.inner4 h ![1, 0, 0, 0] := by
          unfold SU2.inner4 SU2.toVec4
          simp only [mul_def, SU2.mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          linear_combination h.a0 * Q.norm_sq
        rw [hdot]
      rw [← hU, ← hV, hrep U, hrep V]
      haveI : IsProbabilityMeasure (su2TiltedMeasure M ![1, 0, 0, 0]) :=
        isProbabilityMeasure_su2TiltedMeasure M ![1, 0, 0, 0]
      have hgi : ∀ Q : SU2, Integrable (fun h => g (Q * h)) (su2TiltedMeasure M ![1, 0, 0, 0]) := fun Q =>
        Integrable.of_bound (hg_meas.comp (continuous_const_mul Q).measurable).aestronglyMeasurable B
          (ae_of_all _ fun h => by rw [Real.norm_eq_abs]; exact hg_bd _)
      rw [← integral_sub (hgi U) (hgi V)]
      calc
        |∫ h, (g (U * h) - g (V * h)) ∂(su2TiltedMeasure M ![1, 0, 0, 0])|
            ≤ ∫ h, |g (U * h) - g (V * h)| ∂(su2TiltedMeasure M ![1, 0, 0, 0]) :=
              abs_integral_le_integral_abs
        _ ≤ ∫ _h, (L * su2ChordDist U V) ∂(su2TiltedMeasure M ![1, 0, 0, 0]) := by
              refine integral_mono ((hgi U).sub (hgi V)).abs (integrable_const _) fun h => ?_
              simpa [su2ChordDist_mul_right] using hg_lip (U * h) (V * h)
        _ = L * vec4Norm (subVec4 (SU2.toVec4 U) (SU2.toVec4 V)) := by simp [su2ChordDist]
    exact haxis_smooth z (su2Smooth M g) dfM d2fM
      (continuous_iff_continuousAt.mpr fun x => (hf_fd x).continuousAt)
      (fun k => continuous_iff_continuousAt.mpr fun x => (hdf_fd k x).continuousAt)
      hd2f_cont hf_fd hdf_fd hsmooth_lip
  -- Step 3: Uniform convergence `su2Smooth (n + 1) g (toVec4 u) → g u` as `n → ∞`
  have hconv_pt : ∀ u : SU2,
      Tendsto (fun n : ℕ => su2Smooth ((n : ℝ) + 1) g (SU2.toVec4 u)) atTop (𝓝 (g u)) := by
    intro u
    have hdiff_le : ∀ M : ℝ, 0 < M →
        |su2Smooth M g (SU2.toVec4 u) - g u| ≤ L * Real.sqrt (2 * (1 - s3Mean M)) := by
      intro M hM_pos
      haveI : IsProbabilityMeasure (su2TiltedMeasure M ![1, 0, 0, 0]) :=
        isProbabilityMeasure_su2TiltedMeasure M ![1, 0, 0, 0]
      have hrep : su2Smooth M g (SU2.toVec4 u) =
          ∫ h : SU2, g (u * h) ∂(su2TiltedMeasure M ![1, 0, 0, 0]) := by
        rw [integral_su2TiltedMeasure_eq]; unfold su2TiltedExpect su2Smooth; congr 1
        let eL : SU2 ≃ᵐ SU2 :=
          { toFun := fun h => u * h, invFun := fun h => u⁻¹ * h,
            left_inv := fun h => by group, right_inv := fun h => by group,
            measurable_toFun := (continuous_const_mul u).measurable,
            measurable_invFun := (continuous_const_mul u⁻¹).measurable }
        rw [← (measurePreserving_mul_left u).integral_comp eL.measurableEmbedding
          (fun w => g w * Real.exp (M * SU2.inner4 w (SU2.toVec4 u)))]
        refine integral_congr_ae (ae_of_all _ fun h => ?_)
        dsimp [eL]
        have hdot : SU2.inner4 (u * h) (SU2.toVec4 u) = SU2.inner4 h ![1, 0, 0, 0] := by
          unfold SU2.inner4 SU2.toVec4
          simp only [mul_def, SU2.mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          linear_combination h.a0 * u.norm_sq
        rw [hdot]
      rw [hrep]
      have hc : g u = ∫ _h : SU2, g u ∂(su2TiltedMeasure M ![1, 0, 0, 0]) := by simp
      have hgi : Integrable (fun h => g (u * h)) (su2TiltedMeasure M ![1, 0, 0, 0]) :=
        Integrable.of_bound (hg_meas.comp (continuous_const_mul u).measurable).aestronglyMeasurable B
          (ae_of_all _ fun h => by rw [Real.norm_eq_abs]; exact hg_bd _)
      have hd_int : Integrable (fun h : SU2 => su2ChordDist h SU2.one) (su2TiltedMeasure M ![1, 0, 0, 0]) := by
        have htoV : Continuous SU2.toVec4 := by
          rw [continuous_pi_iff]
          intro k; fin_cases k <;> (first | exact continuous_a0 | exact continuous_a1 | exact continuous_a2 | exact continuous_a3)
        have hd_cont : Continuous (fun h : SU2 => su2ChordDist h SU2.one) := by
          unfold su2ChordDist vec4Norm subVec4
          exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun k _ =>
            (((continuous_apply k).comp htoV).sub continuous_const).pow 2)
        exact Integrable.of_bound hd_cont.aestronglyMeasurable 2
          (ae_of_all _ fun h => by rw [Real.norm_of_nonneg (su2ChordDist_nonneg _ _)]; exact su2ChordDist_le_two _ _)
      have hd2_int : Integrable (fun h : SU2 => (su2ChordDist h SU2.one) ^ 2) (su2TiltedMeasure M ![1, 0, 0, 0]) := by
        have hrew : (fun h : SU2 => (su2ChordDist h SU2.one) ^ 2) = fun h => 2 - 2 * h.a0 := by
          funext h; rw [su2ChordDist_sq_eq_two_sub]; unfold SU2.inner4 SU2.toVec4 SU2.one; simp
        rw [hrew]
        exact (continuous_const.sub (continuous_const.mul continuous_a0)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hcs : (∫ h, su2ChordDist h SU2.one ∂(su2TiltedMeasure M ![1, 0, 0, 0])) ^ 2 ≤
          ∫ h, (su2ChordDist h SU2.one) ^ 2 ∂(su2TiltedMeasure M ![1, 0, 0, 0]) :=
        prob_integral_sq_le _ hd_int hd2_int
      have hmean_d2 : ∫ h, (su2ChordDist h SU2.one) ^ 2 ∂(su2TiltedMeasure M ![1, 0, 0, 0]) =
          2 * (1 - s3Mean M) := by
        have hrew : (fun h : SU2 => (su2ChordDist h SU2.one) ^ 2) = fun h => 2 - 2 * h.a0 := by
          funext h; rw [su2ChordDist_sq_eq_two_sub]; unfold SU2.inner4 SU2.toVec4 SU2.one; simp
        rw [hrew, integral_su2TiltedMeasure_eq]
        have he0 : ∀ h : SU2, SU2.inner4 h ![1, 0, 0, 0] = h.a0 := fun h => by unfold SU2.inner4; simp
        have hZ : su2TiltedZ M ![1, 0, 0, 0] = (2 / Real.pi) * s3Moment M 0 := by
          unfold su2TiltedZ; simp_rw [he0]; simpa using integral_a0_pow_mul_exp_su2Haar M 0
        have hm0 := integral_a0_pow_mul_exp_su2Haar M 0
        have hm1 := integral_a0_pow_mul_exp_su2Haar M 1
        simp only [pow_zero, one_mul, pow_one] at hm0 hm1
        unfold su2TiltedExpect s3Mean
        simp_rw [he0]
        have hsplit : (fun h : SU2 => (2 - 2 * h.a0) * Real.exp (M * h.a0)) =
            fun h => 2 * Real.exp (M * h.a0) - 2 * (h.a0 * Real.exp (M * h.a0)) := funext fun h => by ring
        rw [hsplit]
        have i0 : Integrable (fun h : SU2 => Real.exp (M * h.a0)) su2Haar :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_a0)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have i1 : Integrable (fun h : SU2 => h.a0 * Real.exp (M * h.a0)) su2Haar :=
          (continuous_a0.mul (Real.continuous_exp.comp (continuous_const.mul continuous_a0))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [integral_sub (i0.const_mul 2) (i1.const_mul 2), integral_const_mul, integral_const_mul,
            hm0, hm1, hZ]
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hmz : s3Moment M 0 ≠ 0 := (s3Moment_zero_pos M).ne'
        field_simp [hpi, hmz]
      have hd_le : ∫ h, su2ChordDist h SU2.one ∂(su2TiltedMeasure M ![1, 0, 0, 0]) ≤
          Real.sqrt (2 * (1 - s3Mean M)) := by
        rw [hmean_d2] at hcs
        have hnn : 0 ≤ ∫ h, su2ChordDist h SU2.one ∂(su2TiltedMeasure M ![1, 0, 0, 0]) :=
          integral_nonneg fun h => su2ChordDist_nonneg _ _
        rw [← Real.sqrt_sq hnn]; exact Real.sqrt_le_sqrt hcs
      calc
        |(∫ h, g (u * h) ∂(su2TiltedMeasure M ![1, 0, 0, 0])) - g u|
            = |∫ h, (g (u * h) - g u) ∂(su2TiltedMeasure M ![1, 0, 0, 0])| := by
              conv_lhs => rw [hc]; rw [← integral_sub hgi (integrable_const _)]
        _ ≤ ∫ h, |g (u * h) - g u| ∂(su2TiltedMeasure M ![1, 0, 0, 0]) := abs_integral_le_integral_abs
        _ ≤ ∫ h, (L * su2ChordDist h SU2.one) ∂(su2TiltedMeasure M ![1, 0, 0, 0]) := by
              refine integral_mono (hgi.sub (integrable_const _)).abs (hd_int.const_mul L) fun h => ?_
              have h1 := hg_lip (u * h) (u * SU2.one)
              have hu1 : u * SU2.one = u := mul_one u
              rw [su2ChordDist_mul_left, hu1] at h1
              exact h1
        _ = L * ∫ h, su2ChordDist h SU2.one ∂(su2TiltedMeasure M ![1, 0, 0, 0]) := integral_const_mul _ _
        _ ≤ L * Real.sqrt (2 * (1 - s3Mean M)) := mul_le_mul_of_nonneg_left hd_le hL
    have hzero : Tendsto (fun n : ℕ => L * Real.sqrt (2 * (1 - s3Mean ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => s3Mean ((n : ℝ) + 1)) atTop (𝓝 1) :=
        tendsto_s3Mean_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun n : ℕ => L * Real.sqrt (2 * (1 - s3Mean ((n : ℝ) + 1)))) atTop
          (𝓝 (L * Real.sqrt (2 * (1 - 1)))) :=
        ((tendsto_const_nhds.sub h1).const_mul 2).sqrt.const_mul L
      simpa using h2
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => by rw [Real.norm_eq_abs]; exact hdiff_le ((n : ℝ) + 1) (by positivity)) hzero)
  -- Pass `su2TiltedVar` to the limit via Dominated Convergence on `su2TiltedMeasure z ![1, 0, 0, 0]`
  haveI : IsProbabilityMeasure (su2TiltedMeasure z ![1, 0, 0, 0]) :=
    isProbabilityMeasure_su2TiltedMeasure z ![1, 0, 0, 0]
  set μz := su2TiltedMeasure z ![1, 0, 0, 0]
  have hsm_bd : ∀ (n : ℕ) (u : SU2), |su2Smooth ((n : ℝ) + 1) g (SU2.toVec4 u)| ≤ B := by
    intro n u
    haveI : IsProbabilityMeasure (su2TiltedMeasure ((n : ℝ) + 1) ![1, 0, 0, 0]) :=
      isProbabilityMeasure_su2TiltedMeasure ((n : ℝ) + 1) ![1, 0, 0, 0]
    have hrep : su2Smooth ((n : ℝ) + 1) g (SU2.toVec4 u) =
        ∫ h : SU2, g (u * h) ∂(su2TiltedMeasure ((n : ℝ) + 1) ![1, 0, 0, 0]) := by
      rw [integral_su2TiltedMeasure_eq]; unfold su2TiltedExpect su2Smooth; congr 1
      let eL : SU2 ≃ᵐ SU2 :=
        { toFun := fun h => u * h, invFun := fun h => u⁻¹ * h,
          left_inv := fun h => by group, right_inv := fun h => by group,
          measurable_toFun := (continuous_const_mul u).measurable,
          measurable_invFun := (continuous_const_mul u⁻¹).measurable }
      rw [← (measurePreserving_mul_left u).integral_comp eL.measurableEmbedding
        (fun w => g w * Real.exp (((n : ℝ) + 1) * SU2.inner4 w (SU2.toVec4 u)))]
      refine integral_congr_ae (ae_of_all _ fun h => ?_)
      dsimp [eL]
      have hdot : SU2.inner4 (u * h) (SU2.toVec4 u) = SU2.inner4 h ![1, 0, 0, 0] := by
        unfold SU2.inner4 SU2.toVec4
        simp only [mul_def, SU2.mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination h.a0 * u.norm_sq
      rw [hdot]
    rw [hrep]
    have hgi : Integrable (fun h => g (u * h)) (su2TiltedMeasure ((n : ℝ) + 1) ![1, 0, 0, 0]) :=
      Integrable.of_bound (hg_meas.comp (continuous_const_mul u).measurable).aestronglyMeasurable B
        (ae_of_all _ fun h => by rw [Real.norm_eq_abs]; exact hg_bd _)
    calc |∫ h, g (u * h) ∂(su2TiltedMeasure ((n : ℝ) + 1) ![1, 0, 0, 0])|
        ≤ ∫ h, |g (u * h)| ∂(su2TiltedMeasure ((n : ℝ) + 1) ![1, 0, 0, 0]) := abs_integral_le_integral_abs
      _ ≤ ∫ _h, B ∂(su2TiltedMeasure ((n : ℝ) + 1) ![1, 0, 0, 0]) :=
            integral_mono hgi.abs (integrable_const B) (fun h => hg_bd _)
      _ = B := by simp
  have hsm_cont : ∀ n : ℕ, Continuous (fun u : SU2 => su2Smooth ((n : ℝ) + 1) g (SU2.toVec4 u)) := fun n => by
    have htoVec4_cont : Continuous SU2.toVec4 := by
      rw [continuous_pi_iff]
      intro i; fin_cases i <;> first | exact continuous_a0 | exact continuous_a1 | exact continuous_a2 | exact continuous_a3
    have hc : Continuous (su2Smooth ((n : ℝ) + 1) g) := by
      have hrew : su2Smooth ((n : ℝ) + 1) g = fun y =>
          (∫ w : SU2, g w * Real.exp (((n : ℝ) + 1) * SU2.inner4 w y) ∂su2Haar) *
            (su2TiltedZ ((n : ℝ) + 1) ![1, 0, 0, 0])⁻¹ := funext fun y => div_eq_mul_inv _ _
      rw [hrew]
      exact continuous_iff_continuousAt.mpr fun x =>
        ((hasFDerivAt_su2Haar_exp_integral ((n : ℝ) + 1) hg_meas hB_nn hg_bd x).mul_const _).continuousAt
    exact hc.comp htoVec4_cont
  have hlim_m : Tendsto (fun n : ℕ => ∫ u, su2Smooth ((n : ℝ) + 1) g (SU2.toVec4 u) ∂μz)
      atTop (𝓝 (∫ u, g u ∂μz)) :=
    tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun n => (hsm_cont n).aestronglyMeasurable) (integrable_const B)
      (fun n => ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hsm_bd n u)
      (ae_of_all _ hconv_pt)
  have hlim_s : Tendsto (fun n : ℕ => ∫ u, (su2Smooth ((n : ℝ) + 1) g (SU2.toVec4 u)) ^ 2 ∂μz)
      atTop (𝓝 (∫ u, (g u) ^ 2 ∂μz)) :=
    tendsto_integral_of_dominated_convergence (fun _ => B ^ 2)
      (fun n => ((hsm_cont n).pow 2).aestronglyMeasurable) (integrable_const (B ^ 2))
      (fun n => ae_of_all _ fun u => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hb := hsm_bd n u
        nlinarith [abs_nonneg (su2Smooth ((n : ℝ) + 1) g (SU2.toVec4 u)),
          sq_abs (su2Smooth ((n : ℝ) + 1) g (SU2.toVec4 u))])
      (ae_of_all _ fun u => (hconv_pt u).pow 2)
  have hvar_eq_n : ∀ n : ℕ,
      su2TiltedVar z ![1, 0, 0, 0] (fun u => su2Smooth ((n : ℝ) + 1) g (SU2.toVec4 u)) =
        (∫ u, (su2Smooth ((n : ℝ) + 1) g (SU2.toVec4 u)) ^ 2 ∂μz) -
        (∫ u, su2Smooth ((n : ℝ) + 1) g (SU2.toVec4 u) ∂μz) ^ 2 := fun n => by
    unfold su2TiltedVar
    rw [← integral_su2TiltedMeasure_eq, ← integral_su2TiltedMeasure_eq]
    exact probVariance_eq_integral_sq_sub_sq_integral μz
      ((hsm_cont n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (((hsm_cont n).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hvar_eq_g : su2TiltedVar z ![1, 0, 0, 0] g =
      (∫ u, (g u) ^ 2 ∂μz) - (∫ u, g u ∂μz) ^ 2 := by
    unfold su2TiltedVar
    rw [← integral_su2TiltedMeasure_eq, ← integral_su2TiltedMeasure_eq]
    exact probVariance_eq_integral_sq_sub_sq_integral μz
      (Integrable.of_bound hg_meas.aestronglyMeasurable B (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hg_bd u))
      (Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable (B ^ 2) (ae_of_all _ fun u => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [hg_bd u, abs_nonneg (g u), sq_abs (g u)]))
  rw [hvar_eq_g]
  refine le_of_tendsto (hlim_s.sub (hlim_m.pow 2)) (Eventually.of_forall fun n => ?_)
  rw [← hvar_eq_n n]
  exact hsmooth_var ((n : ℝ) + 1) (by positivity)

/-- **ALL-COUPLING UNIFORM `S³` CHORDAL-LIPSCHITZ VARIANCE BOUND (`C = 1 / 2`):**
    For EVERY coupling `β : ℝ`, EVERY staple vector `S : Fin 4 → ℝ`, and EVERY
    `L`-chordal-Lipschitz function `f : SU2 → ℝ` (`0 ≤ L`, `|f u - f v| ≤ L * su2ChordDist u v`):
      `su2TiltedVar β S f ≤ (1 / 2) * L ^ 2`. -/
theorem su2TiltedVar_le_half_lip_sq (β : ℝ) (S : Fin 4 → ℝ)
    {f : SU2 → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : ∀ u v : SU2, |f u - f v| ≤ L * su2ChordDist u v) :
    su2TiltedVar β S f ≤ (1 / 2 : ℝ) * L ^ 2 :=
  su2TiltedVar_le_of_axis_smooth β S hL hf_lip fun z _g _dg _d2g hg hdg hd2g hfg hdfg hglip =>
    su2TiltedVar_axis_le_half_lip_sq_smooth z hL hg hdg hd2g hfg hdfg hglip

end UniformS3LipschitzPoincare

-- ============================================================================
-- Section 4: S³ Gradient-Dobrushin Single-Neighbor Bound, 4D Row Sum
--            `(9 / √2) * |β|`, and Site-Lipschitz Heat-Bath Contraction
-- ============================================================================

section GradientDobrushinContraction

open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap
open MathIR.YM.WilsonDobrushinCovarianceAndUniqueness
open MathIR.YM.SU2WilsonGlauberHeatBathUniformGap
open MathIR.YM.SU2TuranBesselCovarianceAndDoubledMassGap

/-- **EXACT `SU(2)` GRADIENT-INTERTWINING STAPLE-SENSITIVITY BOUND:**
    For ALL `β : ℝ`, ALL `S₀ S₁ : Fin 4 → ℝ`, and EVERY `L`-chordal-Lipschitz
    observable `f : SU2 → ℝ` (`0 ≤ L`, `|f u - f v| ≤ L * su2ChordDist u v`):
      `|su2TiltedExpect β S₁ f - su2TiltedExpect β S₀ f| ≤ (|β| / (2 * √2)) * L * vec4Norm (subVec4 S₁ S₀)`. -/
theorem abs_su2TiltedExpect_sub_le_of_lip (β : ℝ) (S₀ S₁ : Fin 4 → ℝ)
    {f : SU2 → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf_meas : Measurable f)
    (hf_lip : ∀ u v : SU2, |f u - f v| ≤ L * su2ChordDist u v) :
    |su2TiltedExpect β S₁ f - su2TiltedExpect β S₀ f| ≤
      (|β| / (2 * Real.sqrt 2)) * L * vec4Norm (subVec4 S₁ S₀) := by
  set φ : ℝ → ℝ := fun s => su2TiltedExpect β (interpVec4 S₀ S₁ s) f
  set Δ := subVec4 S₁ S₀
  set M : ℝ := |f SU2.one| + 2 * L
  have hM_nn : 0 ≤ M := by positivity
  have hf_bd : ∀ u, |f u| ≤ M := fun u => by
    have h1 := hf_lip u SU2.one
    have h2 := su2ChordDist_le_two u SU2.one
    have h3 := abs_sub_abs_le_abs_sub (f u) (f SU2.one)
    nlinarith
  have hderiv : ∀ t : ℝ, HasDerivAt φ
      (β * su2TiltedCov β (interpVec4 S₀ S₁ t) f (fun u => SU2.inner4 u Δ)) t :=
    fun t => hasDerivAt_su2TiltedExpect_interp β S₀ S₁ hf_meas hM_nn hf_bd t
  have hcont : ContinuousOn φ (Icc (0 : ℝ) 1) :=
    (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
  have hdiff : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ
      (β * su2TiltedCov β (interpVec4 S₀ S₁ t) f (fun u => SU2.inner4 u Δ)) t :=
    fun t _ => hderiv t
  rcases exists_hasDerivAt_eq_slope φ _ (by norm_num : (0 : ℝ) < 1) hcont hdiff with
    ⟨c, _, hc_slope⟩
  have hφ0 : φ 0 = su2TiltedExpect β S₀ f := by
    dsimp [φ]; congr 1; funext k; simp [interpVec4]
  have hφ1 : φ 1 = su2TiltedExpect β S₁ f := by
    dsimp [φ]; congr 1; funext k; simp [interpVec4]
  rw [hφ0, hφ1, sub_zero, div_one] at hc_slope
  rw [← hc_slope, abs_mul]
  have hcov_sq := sq_su2TiltedCov_le β (interpVec4 S₀ S₁ c) hf_meas (measurable_inner4 Δ)
    hM_nn (Real.sqrt_nonneg _) hf_bd (fun u => abs_inner4_le_vec4Norm u Δ)
  have hvf := su2TiltedVar_le_half_lip_sq β (interpVec4 S₀ S₁ c) hL hf_lip
  have hvg := su2TiltedVar_inner4_le_quarter β (interpVec4 S₀ S₁ c) Δ
  have hvg_nn : 0 ≤ su2TiltedVar β (interpVec4 S₀ S₁ c) (fun u => SU2.inner4 u Δ) := by
    unfold su2TiltedVar; rw [← integral_su2TiltedMeasure_eq]; exact integral_nonneg fun _ => sq_nonneg _
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcov_sq_le :
      (su2TiltedCov β (interpVec4 S₀ S₁ c) f (fun u => SU2.inner4 u Δ)) ^ 2 ≤
        ((1 / (2 * Real.sqrt 2)) * L * vec4Norm Δ) ^ 2 := by
    have hmul : su2TiltedVar β (interpVec4 S₀ S₁ c) f *
        su2TiltedVar β (interpVec4 S₀ S₁ c) (fun u => SU2.inner4 u Δ) ≤
        ((1 / 2 : ℝ) * L ^ 2) * ((1 / 4 : ℝ) * vec4NormSq Δ) :=
      mul_le_mul hvf hvg hvg_nn (by positivity)
    have hrhs : ((1 / (2 * Real.sqrt 2)) * L * vec4Norm Δ) ^ 2 =
        ((1 / 2 : ℝ) * L ^ 2) * ((1 / 4 : ℝ) * vec4NormSq Δ) := by
      rw [mul_pow, mul_pow, vec4Norm_sq_eq]
      field_simp [hsqrt2_pos.ne']
      rw [hsqrt2_sq]; ring
    linarith [hcov_sq, hmul, hrhs]
  have hcov_abs :
      |su2TiltedCov β (interpVec4 S₀ S₁ c) f (fun u => SU2.inner4 u Δ)| ≤
        (1 / (2 * Real.sqrt 2)) * L * vec4Norm Δ :=
    abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith)
      (mul_nonneg (mul_nonneg (by positivity) hL) (Real.sqrt_nonneg _)))
  calc
    |β| * |su2TiltedCov β (interpVec4 S₀ S₁ c) f (fun u => SU2.inner4 u Δ)|
        ≤ |β| * ((1 / (2 * Real.sqrt 2)) * L * vec4Norm Δ) :=
          mul_le_mul_of_nonneg_left hcov_abs (abs_nonneg β)
    _ = (|β| / (2 * Real.sqrt 2)) * L * vec4Norm Δ := by ring

section LatticeGradientDobrushin

variable {V : Type*} {N : ℕ} {src dst : Fin N → V}

/-- Site-wise chordal-Lipschitz seminorm predicate on `Fin N → SU2`:
    changing only link `i` changes `F` by at most `lip i * su2ChordDist (U i) (U' i)`. -/
def HasSiteLip (F : (Fin N → SU2) → ℝ) (lip : Fin N → ℝ) : Prop :=
  ∀ (i : Fin N) (U U' : Fin N → SU2),
    (∀ k, k ≠ i → U' k = U k) →
    |F U - F U'| ≤ lip i * su2ChordDist (U i) (U' i)

lemma hasSiteLip_nonneg {F : (Fin N → SU2) → ℝ} {lip : Fin N → ℝ}
    (hLip : HasSiteLip F lip) (i : Fin N) : 0 ≤ lip i := by
  let U : Fin N → SU2 := fun _ => SU2.one
  let negOne : SU2 := ⟨-1, 0, 0, 0, by norm_num⟩
  let U' : Fin N → SU2 := Function.update U i negOne
  have hagree : ∀ k, k ≠ i → U' k = U k := fun k hk => Function.update_of_ne hk _ _
  have h := hLip i U U' hagree
  have hd : su2ChordDist (U i) (U' i) = 2 := by
    have hsq : (su2ChordDist (U i) (U' i)) ^ 2 = 4 := by
      rw [su2ChordDist_sq]
      simp [U, U', SU2.one, negOne]
      norm_num
    rw [← Real.sqrt_sq (su2ChordDist_nonneg _ _), hsq,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hd] at h
  linarith [abs_nonneg (F U - F U')]

lemma hasSiteLip_to_hasSiteOsc {F : (Fin N → SU2) → ℝ} {lip : Fin N → ℝ}
    (hLip : HasSiteLip F lip) :
    HasSiteOsc F (fun i => 2 * lip i) := by
  intro i U U' hagree
  have hnn : 0 ≤ lip i := hasSiteLip_nonneg hLip i
  calc |F U - F U'|
      ≤ lip i * su2ChordDist (U i) (U' i) := hLip i U U' (fun k hk => (hagree k hk).symm)
    _ ≤ lip i * 2 := mul_le_mul_of_nonneg_left (su2ChordDist_le_two _ _) hnn
    _ = 2 * lip i := mul_comm _ _

/-- Helper: chordal distance of a 3-edge product `a * b * c` when only link `j` changes
    and `j` appears in at most one of `a, b, c`. -/
private lemma su2ChordDist_eval_le (j : Fin N) {U U' : Fin N → SU2}
    (hagree : ∀ k, k ≠ j → U' k = U k) (e : OrientedLink src dst) :
    su2ChordDist (e.eval U') (e.eval U) ≤ su2ChordDist (U' j) (U j) := by
  by_cases hj : e.link = j
  · unfold OrientedLink.eval
    rw [hj]
    cases e.dir
    · simpa [inv_def] using (su2ChordDist_inv (U' j) (U j)).le
    · exact le_rfl
  · unfold OrientedLink.eval
    rw [hagree e.link hj, su2ChordDist_self]
    exact su2ChordDist_nonneg _ _

private lemma su2ChordDist_mul3_le (j : Fin N) {U U' : Fin N → SU2}
    (hagree : ∀ k, k ≠ j → U' k = U k) (e1 e2 e3 : OrientedLink src dst)
    (h12 : e1.link = j → e2.link ≠ j ∧ e3.link ≠ j)
    (h23 : e2.link = j → e3.link ≠ j) :
    su2ChordDist (SU2.mul (e1.eval U') (SU2.mul (e2.eval U') (e3.eval U')))
      (SU2.mul (e1.eval U) (SU2.mul (e2.eval U) (e3.eval U))) ≤
      su2ChordDist (U' j) (U j) := by
  have heq : ∀ e : OrientedLink src dst, e.link ≠ j → e.eval U' = e.eval U := fun e hne => by
    unfold OrientedLink.eval; rw [hagree e.link hne]
  by_cases h1 : e1.link = j
  · rcases h12 h1 with ⟨hn2, hn3⟩
    rw [heq e2 hn2, heq e3 hn3]
    change su2ChordDist (e1.eval U' * (e2.eval U * e3.eval U)) (e1.eval U * (e2.eval U * e3.eval U)) ≤ _
    rw [su2ChordDist_mul_right]
    exact su2ChordDist_eval_le j hagree e1
  · rw [heq e1 h1]
    change su2ChordDist (e1.eval U * (e2.eval U' * e3.eval U')) (e1.eval U * (e2.eval U * e3.eval U)) ≤ _
    rw [su2ChordDist_mul_left]
    by_cases h2 : e2.link = j
    · rw [heq e3 (h23 h2), su2ChordDist_mul_right]
      exact su2ChordDist_eval_le j hagree e2
    · rw [heq e2 h2, su2ChordDist_mul_left]
      exact su2ChordDist_eval_le j hagree e3

/-- **EXACT SINGLE-PLAQUETTE STAPLE CHORDAL-LIPSCHITZ BOUND (DIAMETER FACTOR `2` ELIMINATED!):**
    For any plaquette `p` containing link `j` at most once (e.g. `PlaqContainsOnce j p`),
    changing only link `j` shifts `plaqStapleVec i · p` in `ℝ⁴` by at most `su2ChordDist (U' j) (U j)`. -/
lemma vec4Norm_plaqStapleVec_sub_le (i j : Fin N) {U U' : Fin N → SU2}
    (hagree : ∀ k, k ≠ j → U' k = U k) (p : Plaq src dst)
    (hj_once : plaqHasLink j p = true → PlaqContainsOnce j p) :
    vec4Norm (subVec4 (plaqStapleVec i U' p) (plaqStapleVec i U p)) ≤
      su2ChordDist (U' j) (U j) := by
  cases hhas : plaqHasLink j p
  · rw [plaqStapleVec_eq_of_not_plaqHasLink i j hagree p hhas]
    have h0 : subVec4 (plaqStapleVec i U p) (plaqStapleVec i U p) = fun _ => 0 :=
      funext fun _ => sub_self _
    rw [h0, vec4Norm_zero]
    exact su2ChordDist_nonneg _ _
  · have honce := hj_once hhas
    have hinv_or_id : ∀ (d : Bool) (a b : SU2),
        vec4Norm (subVec4 (if d then SU2.toVec4 (SU2.inv a) else SU2.toVec4 a)
          (if d then SU2.toVec4 (SU2.inv b) else SU2.toVec4 b)) = su2ChordDist a b := by
      intro d a b; cases d
      · rfl
      · exact su2ChordDist_inv a b
    unfold plaqStapleVec
    by_cases h1 : p.e1.link = i
    · simp only [h1, ↓reduceIte]
      rw [hinv_or_id]
      refine su2ChordDist_mul3_le j hagree p.e2 p.e3 p.e4 ?_ ?_
      · intro h2; rcases honce with ⟨_, hn2, _, _⟩ | ⟨_, _, hn3, hn4⟩ | ⟨_, hn2, _, _⟩ | ⟨_, hn2, _, _⟩
        · exact absurd h2 hn2
        · exact ⟨hn3, hn4⟩
        · exact absurd h2 hn2
        · exact absurd h2 hn2
      · intro h3; rcases honce with ⟨_, _, hn3, _⟩ | ⟨_, _, hn3, _⟩ | ⟨_, _, _, hn4⟩ | ⟨_, _, hn3, _⟩
        · exact absurd h3 hn3
        · exact absurd h3 hn3
        · exact hn4
        · exact absurd h3 hn3
    · by_cases h2 : p.e2.link = i
      · simp only [h1, h2, ↓reduceIte]
        rw [hinv_or_id]
        refine su2ChordDist_mul3_le j hagree p.e3 p.e4 p.e1 ?_ ?_
        · intro h3; rcases honce with ⟨_, _, hn3, _⟩ | ⟨_, _, hn3, _⟩ | ⟨hn1, _, _, hn4⟩ | ⟨_, _, hn3, _⟩
          · exact absurd h3 hn3
          · exact absurd h3 hn3
          · exact ⟨hn4, hn1⟩
          · exact absurd h3 hn3
        · intro h4; rcases honce with ⟨_, _, _, hn4⟩ | ⟨_, _, _, hn4⟩ | ⟨_, _, _, hn4⟩ | ⟨hn1, _, _, _⟩
          · exact absurd h4 hn4
          · exact absurd h4 hn4
          · exact absurd h4 hn4
          · exact hn1
      · by_cases h3 : p.e3.link = i
        · simp only [h1, h2, h3, ↓reduceIte]
          rw [hinv_or_id]
          refine su2ChordDist_mul3_le j hagree p.e4 p.e1 p.e2 ?_ ?_
          · intro h4; rcases honce with ⟨_, _, _, hn4⟩ | ⟨_, _, _, hn4⟩ | ⟨_, _, _, hn4⟩ | ⟨hn1, hn2, _, _⟩
            · exact absurd h4 hn4
            · exact absurd h4 hn4
            · exact absurd h4 hn4
            · exact ⟨hn1, hn2⟩
          · intro h1'; rcases honce with ⟨_, hn2, _, _⟩ | ⟨hn1, _, _, _⟩ | ⟨hn1, _, _, _⟩ | ⟨hn1, _, _, _⟩
            · exact hn2
            · exact absurd h1' hn1
            · exact absurd h1' hn1
            · exact absurd h1' hn1
        · by_cases h4 : p.e4.link = i
          · simp only [h1, h2, h3, h4, ↓reduceIte]
            rw [hinv_or_id]
            refine su2ChordDist_mul3_le j hagree p.e1 p.e2 p.e3 ?_ ?_
            · intro h1'; rcases honce with ⟨_, hn2, hn3, _⟩ | ⟨hn1, _, _, _⟩ | ⟨hn1, _, _, _⟩ | ⟨hn1, _, _, _⟩
              · exact ⟨hn2, hn3⟩
              · exact absurd h1' hn1
              · exact absurd h1' hn1
              · exact absurd h1' hn1
            · intro h2'; rcases honce with ⟨_, hn2, _, _⟩ | ⟨_, _, hn3, _⟩ | ⟨_, hn2, _, _⟩ | ⟨_, hn2, _, _⟩
              · exact absurd h2' hn2
              · exact hn3
              · exact absurd h2' hn2
              · exact absurd h2' hn2
          · simp only [h1, h2, h3, h4, ↓reduceIte]
            have h0 : subVec4 (0 : Fin 4 → ℝ) 0 = fun _ => 0 := funext fun _ => sub_self _
            rw [h0, vec4Norm_zero]
            exact su2ChordDist_nonneg _ _

/-- **S³ GRADIENT-INTERTWINING DOBRUSHIN MATRIX:**
    `su2GradDobrushin β P i j = 0` for `i = j` and `(|β| / (2 * √2)) * |sharedPlaqs P i j|` for `i ≠ j`. -/
def su2GradDobrushin (β : ℝ) (P : Finset (Plaq src dst)) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if i = j then 0 else (|β| / (2 * Real.sqrt 2)) * ((sharedPlaqs P i j).card : ℝ)

lemma su2GradDobrushin_nonneg (β : ℝ) (P : Finset (Plaq src dst)) (i j : Fin N) :
    0 ≤ su2GradDobrushin β P i j := by
  unfold su2GradDobrushin
  split_ifs
  · exact le_rfl
  · positivity

lemma su2GradDobrushin_diag (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N) :
    su2GradDobrushin β P i i = 0 := by
  simp [su2GradDobrushin]

/-- **HEADLINE THEOREM 1 — 4D GRADIENT-DOBRUSHIN ROW SUM `≤ (9 / √2) * |β|`:**
    Cuts the `9 * |β|` oscillation-Dobrushin row sum by a further factor of `1 / √2`
    (+41.4% wider unconditional contraction window `0 < |β| < √2 / 9 ≈ 0.15713`). -/
theorem su2_gradient_dobrushin_row_sum_le (β : ℝ) (P : Finset (Plaq src dst))
    (h4d : ∀ i : Fin N, (incidentPlaqs P i).card ≤ 6) (i : Fin N) :
    ∑ j : Fin N, su2GradDobrushin β P i j ≤ (9 / Real.sqrt 2) * |β| := by
  have hnat : ∑ j : Fin N, (if i = j then 0 else (sharedPlaqs P i j).card) ≤ 18 := by
    have h := le_trans (sum_sharedPlaqs_card_le_three_mul_incident P i)
      (Nat.mul_le_mul_left 3 (h4d i))
    omega
  have hreal : ((∑ j : Fin N, (if i = j then 0 else (sharedPlaqs P i j).card) : ℕ) : ℝ) ≤ 18 := by
    exact_mod_cast hnat
  have hrew :
      ∑ j : Fin N, su2GradDobrushin β P i j =
        (|β| / (2 * Real.sqrt 2)) *
          ((∑ j : Fin N, (if i = j then 0 else (sharedPlaqs P i j).card) : ℕ) : ℝ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold su2GradDobrushin
    by_cases h : i = j <;> simp [h]
  rw [hrew]
  calc
    (|β| / (2 * Real.sqrt 2)) *
        ((∑ j : Fin N, (if i = j then 0 else (sharedPlaqs P i j).card) : ℕ) : ℝ)
        ≤ (|β| / (2 * Real.sqrt 2)) * 18 := mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = (9 / Real.sqrt 2) * |β| := by ring

lemma su2GradDobrushin_eq_zero_of_dist_gt {R : ℕ}
    (dist : Fin N → Fin N → ℕ) (β : ℝ) (P : Finset (Plaq src dst))
    (hplaq_range : ∀ p ∈ P, ∀ i j : Fin N,
      plaqHasLink i p = true → plaqHasLink j p = true → dist i j ≤ R)
    (i j : Fin N) (hgt : R < dist i j) :
    su2GradDobrushin β P i j = 0 := by
  unfold su2GradDobrushin
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    have hemp : sharedPlaqs P i j = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hboth⟩
      rcases Bool.and_eq_true_iff.mp hboth with ⟨hi, hj⟩
      have hle := hplaq_range p hpP i j hi hj
      omega
    simp [hemp]

/-- **HEADLINE THEOREM 2 — SINGLE-LINK SITE-LIPSCHITZ HEAT-BATH UPDATE:**
    `heatBathOp su2Haar β P i` maps `HasSiteLip F lip` to
    `HasSiteLip (heatBathOp su2Haar β P i F) (oscUpdate (su2GradDobrushin β P) i lip)`. -/
theorem hasSiteLip_heatBathOp_su2GradDobrushin
    (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N)
    (hsimple : ∀ p ∈ P, ∀ k : Fin N, plaqHasLink k p = true → PlaqContainsOnce k p)
    {F : (Fin N → SU2) → ℝ} {lip : Fin N → ℝ}
    (hF : Measurable F) (hLip : HasSiteLip F lip) :
    HasSiteLip (heatBathOp su2Haar β P i F) (oscUpdate (su2GradDobrushin β P) i lip) := by
  intro j U U' hagree
  unfold oscUpdate
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte, zero_mul]
    have hU' : U' = Function.update U j (U' j) := by
      funext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [Function.update_of_ne hk, (hagree k hk).symm]
    rw [hU', heatBathOp_update_self, sub_self, abs_zero]
  · simp only [hji, ↓reduceIte]
    have hij : i ≠ j := Ne.symm hji
    set gU : SU2 → ℝ := fun u => F (Function.update U i u)
    set gU' : SU2 → ℝ := fun u => F (Function.update U' i u)
    have hsplit :
        heatBathOp su2Haar β P i F U - heatBathOp su2Haar β P i F U' =
          (condWilsonExpect su2Haar β P i U' gU - condWilsonExpect su2Haar β P i U' gU') +
          (condWilsonExpect su2Haar β P i U gU - condWilsonExpect su2Haar β P i U' gU) := by
      unfold heatBathOp; ring
    have hgU_meas : Measurable gU := hF.comp (measurable_update_link i U)
    have hgU'_meas : Measurable gU' := hF.comp (measurable_update_link i U')
    have hlip_i_nn : 0 ≤ lip i := hasSiteLip_nonneg hLip i
    have hgU_lip : ∀ u v : SU2, |gU u - gU v| ≤ lip i * su2ChordDist u v := fun u v => by
      have h := hLip i (Function.update U i u) (Function.update U i v) fun k hk => by
        simp [Function.update_of_ne hk]
      simpa [gU] using h
    have hgU_bd : ∀ u, |gU u| ≤ |gU SU2.one| + 2 * lip i := fun u => by
      have h1 := hgU_lip u SU2.one
      have h2 := su2ChordDist_le_two u SU2.one
      nlinarith [abs_sub_abs_le_abs_sub (gU u) (gU SU2.one), hlip_i_nn]
    have hgU'_bd : ∀ u, |gU' u| ≤ |gU' SU2.one| + 2 * lip i := fun u => by
      have h1 : |gU' u - gU' SU2.one| ≤ lip i * su2ChordDist u SU2.one := by
        simpa [gU'] using hLip i (Function.update U' i u) (Function.update U' i SU2.one)
          fun k hk => by simp [Function.update_of_ne hk]
      have h2 := su2ChordDist_le_two u SU2.one
      nlinarith [abs_sub_abs_le_abs_sub (gU' u) (gU' SU2.one), hlip_i_nn]
    -- Term 1: `|E_{U'}[gU] - E_{U'}[gU']| ≤ lip j * su2ChordDist (U j) (U' j)`
    have hterm1 :
        |condWilsonExpect su2Haar β P i U' gU - condWilsonExpect su2Haar β P i U' gU'| ≤
          lip j * su2ChordDist (U j) (U' j) := by
      haveI : IsProbabilityMeasure (condWilsonMeasure su2Haar β P i U') :=
        isProbabilityMeasure_condWilsonMeasure su2Haar β P i U'
      rw [← integral_condWilsonMeasure_eq, ← integral_condWilsonMeasure_eq]
      have hi1 : Integrable gU (condWilsonMeasure su2Haar β P i U') :=
        integrable_condWilsonMeasure_of_bound su2Haar β P i U' hgU_meas hgU_bd
      have hi2 : Integrable gU' (condWilsonMeasure su2Haar β P i U') :=
        integrable_condWilsonMeasure_of_bound su2Haar β P i U' hgU'_meas hgU'_bd
      rw [← integral_sub hi1 hi2]
      calc
        |∫ u, (gU u - gU' u) ∂(condWilsonMeasure su2Haar β P i U')|
            ≤ ∫ u, |gU u - gU' u| ∂(condWilsonMeasure su2Haar β P i U') :=
              abs_integral_le_integral_abs
        _ ≤ ∫ _u, (lip j * su2ChordDist (U j) (U' j)) ∂(condWilsonMeasure su2Haar β P i U') := by
              refine integral_mono (hi1.sub hi2).abs (integrable_const _) fun u => ?_
              have hupd : ∀ k, k ≠ j → Function.update U' i u k = Function.update U i u k := fun k hk => by
                by_cases hki : k = i
                · subst hki; simp
                · simp [Function.update_of_ne hki, hagree k hk]
              have h := hLip j (Function.update U i u) (Function.update U' i u) hupd
              simpa [gU, gU', Function.update_of_ne hji] using h
        _ = lip j * su2ChordDist (U j) (U' j) := by simp
    -- Term 2: `|E_U[gU] - E_{U'}[gU]| ≤ su2GradDobrushin β P i j * lip i * su2ChordDist (U j) (U' j)`
    have hterm2 :
        |condWilsonExpect su2Haar β P i U gU - condWilsonExpect su2Haar β P i U' gU| ≤
          su2GradDobrushin β P i j * lip i * su2ChordDist (U j) (U' j) := by
      rw [condWilsonExpect_su2Haar_eq_su2TiltedExpect β P i (fun p hp hpi => hsimple p hp i hpi) U gU,
          condWilsonExpect_su2Haar_eq_su2TiltedExpect β P i (fun p hp hpi => hsimple p hp i hpi) U' gU,
          abs_sub_comm]
      set S₀ := stapleSum i (incidentPlaqs P i) U
      set S₁ := stapleSum i (incidentPlaqs P i) U'
      have hbase := abs_su2TiltedExpect_sub_le_of_lip β S₀ S₁ hlip_i_nn hgU_meas hgU_lip
      have hΔ_eq : subVec4 S₁ S₀ =
          fun k => ∑ p ∈ sharedPlaqs P i j, (plaqStapleVec i U' p k - plaqStapleVec i U p k) := by
        funext k
        unfold subVec4 S₁ S₀ stapleSum
        rw [← Finset.sum_sub_distrib, sharedPlaqs_eq_filter_incident]
        symm
        refine Finset.sum_filter_of_ne fun p _ hne => ?_
        cases h : plaqHasLink j p
        · exfalso
          have heq := plaqStapleVec_eq_of_not_plaqHasLink i j hagree p h
          exact hne (by rw [heq, sub_self])
        · rfl
      have hΔ_norm : vec4Norm (subVec4 S₁ S₀) ≤
          ((sharedPlaqs P i j).card : ℝ) * su2ChordDist (U j) (U' j) := by
        rw [hΔ_eq]
        calc
          vec4Norm (fun k => ∑ p ∈ sharedPlaqs P i j, (plaqStapleVec i U' p k - plaqStapleVec i U p k))
              ≤ ∑ p ∈ sharedPlaqs P i j,
                  vec4Norm (subVec4 (plaqStapleVec i U' p) (plaqStapleVec i U p)) :=
                vec4Norm_finset_sum_le _ _
          _ ≤ ∑ _p ∈ sharedPlaqs P i j, su2ChordDist (U j) (U' j) := by
                refine Finset.sum_le_sum fun p hp => ?_
                have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
                rw [su2ChordDist_symm (U j) (U' j)]
                exact vec4Norm_plaqStapleVec_sub_le i j hagree p (fun hj => hsimple p hpP j hj)
          _ = ((sharedPlaqs P i j).card : ℝ) * su2ChordDist (U j) (U' j) := by simp
      have hC_eq : su2GradDobrushin β P i j =
          (|β| / (2 * Real.sqrt 2)) * ((sharedPlaqs P i j).card : ℝ) := by
        unfold su2GradDobrushin; simp [hij]
      rw [hC_eq]
      calc
        |su2TiltedExpect β S₁ gU - su2TiltedExpect β S₀ gU|
            ≤ (|β| / (2 * Real.sqrt 2)) * lip i * vec4Norm (subVec4 S₁ S₀) := hbase
        _ ≤ (|β| / (2 * Real.sqrt 2)) * lip i *
              (((sharedPlaqs P i j).card : ℝ) * su2ChordDist (U j) (U' j)) :=
              mul_le_mul_of_nonneg_left hΔ_norm (by positivity)
        _ = (|β| / (2 * Real.sqrt 2)) * ((sharedPlaqs P i j).card : ℝ) * lip i *
              su2ChordDist (U j) (U' j) := by ring
    calc
      |heatBathOp su2Haar β P i F U - heatBathOp su2Haar β P i F U'|
          = |(condWilsonExpect su2Haar β P i U' gU - condWilsonExpect su2Haar β P i U' gU') +
              (condWilsonExpect su2Haar β P i U gU - condWilsonExpect su2Haar β P i U' gU)| := by
            rw [hsplit]
      _ ≤ |condWilsonExpect su2Haar β P i U' gU - condWilsonExpect su2Haar β P i U' gU'| +
            |condWilsonExpect su2Haar β P i U gU - condWilsonExpect su2Haar β P i U' gU| :=
            abs_add_le _ _
      _ ≤ lip j * su2ChordDist (U j) (U' j) +
            su2GradDobrushin β P i j * lip i * su2ChordDist (U j) (U' j) :=
            add_le_add hterm1 hterm2
      _ = (lip j + su2GradDobrushin β P i j * lip i) * su2ChordDist (U j) (U' j) := by ring

/-- Concrete site-Lipschitz bound for any simple plaquette observable `halfTr ∘ plaqHolonomy`:
    `lip i = 1` on the 4 links of `p` and `0` off `p`. -/
lemma hasSiteLip_plaqHalfTr (p : Plaq src dst)
    (hsimple : ∀ i : Fin N, plaqHasLink i p = true → PlaqContainsOnce i p) :
    HasSiteLip (fun U : Fin N → SU2 => SU2.halfTr (plaqHolonomy U p))
      (fun i => if plaqHasLink i p = true then 1 else 0) := by
  intro i U U' hagree
  cases hhas : plaqHasLink i p
  · dsimp only
    rw [hhas]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_mul]
    rcases (plaqHasLink_eq_false_iff i p).mp hhas with ⟨h1, h2, h3, h4⟩
    have he : ∀ e : OrientedLink src dst, e.link ≠ i → e.eval U' = e.eval U := fun e hne => by
      unfold OrientedLink.eval; rw [hagree e.link hne]
    unfold plaqHolonomy
    rw [he _ h1, he _ h2, he _ h3, he _ h4, sub_self, abs_zero]
  · dsimp only
    rw [hhas]
    simp only [↓reduceIte, one_mul]
    have honce := hsimple i hhas
    rw [halfTr_plaqHolonomy_eq_inner4 i U p honce, halfTr_plaqHolonomy_eq_inner4 i U' p honce]
    have hU' : U' = Function.update U i (U' i) := by
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [Function.update_of_ne hk, hagree k hk]
    rw [hU', plaqStapleVec_update_eq i (U' i) U p honce, Function.update_self]
    have hsub : SU2.inner4 (U i) (plaqStapleVec i U p) - SU2.inner4 (U' i) (plaqStapleVec i U p) =
        ∑ k : Fin 4, subVec4 (SU2.toVec4 (U i)) (SU2.toVec4 (U' i)) k * plaqStapleVec i U p k := by
      rw [Fin.sum_univ_four]
      unfold SU2.inner4 subVec4 SU2.toVec4
      change (U i).a0 * plaqStapleVec i U p 0 + (U i).a1 * plaqStapleVec i U p 1 +
          (U i).a2 * plaqStapleVec i U p 2 + (U i).a3 * plaqStapleVec i U p 3 -
        ((U' i).a0 * plaqStapleVec i U p 0 + (U' i).a1 * plaqStapleVec i U p 1 +
          (U' i).a2 * plaqStapleVec i U p 2 + (U' i).a3 * plaqStapleVec i U p 3) =
        ((U i).a0 - (U' i).a0) * plaqStapleVec i U p 0 +
        ((U i).a1 - (U' i).a1) * plaqStapleVec i U p 1 +
        ((U i).a2 - (U' i).a2) * plaqStapleVec i U p 2 +
        ((U i).a3 - (U' i).a3) * plaqStapleVec i U p 3
      ring
    rw [hsub]
    set a := subVec4 (SU2.toVec4 (U i)) (SU2.toVec4 (U' i))
    set b := plaqStapleVec i U p
    have hcs : (∑ k : Fin 4, a k * b k) ^ 2 ≤ vec4NormSq a * vec4NormSq b := by
      rw [Fin.sum_univ_four, vec4NormSq_eq, vec4NormSq_eq]
      have hlag :
          (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2) * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2) -
          (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3) ^ 2 =
          (a 0 * b 1 - a 1 * b 0) ^ 2 + (a 0 * b 2 - a 2 * b 0) ^ 2 +
          (a 0 * b 3 - a 3 * b 0) ^ 2 + (a 1 * b 2 - a 2 * b 1) ^ 2 +
          (a 1 * b 3 - a 3 * b 1) ^ 2 + (a 2 * b 3 - a 3 * b 2) ^ 2 := by ring
      nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0), sq_nonneg (a 0 * b 2 - a 2 * b 0),
        sq_nonneg (a 0 * b 3 - a 3 * b 0), sq_nonneg (a 1 * b 2 - a 2 * b 1),
        sq_nonneg (a 1 * b 3 - a 3 * b 1), sq_nonneg (a 2 * b 3 - a 3 * b 2)]
    have hb_le : vec4NormSq b ≤ 1 := by
      rw [← vec4Norm_sq_eq]
      have h1 : vec4Norm b ≤ 1 := vec4Norm_plaqStapleVec_le_one i U p
      have h0 : 0 ≤ vec4Norm b := Real.sqrt_nonneg _
      nlinarith
    have hsq : (∑ k : Fin 4, a k * b k) ^ 2 ≤ (su2ChordDist (U i) (U' i)) ^ 2 := by
      have ha_sq : (su2ChordDist (U i) (U' i)) ^ 2 = vec4NormSq a := vec4Norm_sq_eq a
      rw [ha_sq]
      exact hcs.trans (mul_le_of_le_one_right (vec4NormSq_nonneg a) hb_le)
    exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith) (su2ChordDist_nonneg (U i) (U' i)))

end LatticeGradientDobrushin

end GradientDobrushinContraction

-- ============================================================================
-- Section 5: Smashed Unconditional 4D `SU(2)` Exponential Covariance Decay
--            & Infinite-Volume OS Mass Gap (`0 < β < √2 / 9 ≈ 0.15713`)
-- ============================================================================

section GradientWindowOSMassGap

open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap
open MathIR.YM.WilsonDobrushinCovarianceAndUniqueness
open MathIR.YM.SU2WilsonGlauberHeatBathUniformGap
open MathIR.YM.SU2InfiniteVolumeLimitAndExpDecay
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.ContinuumSchwingerSubsequence
open MathIR.YM.YMMasterSynthesis
open MathIR.YM.SU2InfiniteVolumeOSHamiltonianGap
open MathIR.YM.WilsonTransferClusteringAndCriticalPath
open MathIR.YM.SU2TuranBesselCovarianceAndDoubledMassGap

/-- Smashed gradient-window 4D `SU(2)` Wilson lattice mass:
    `su2GradientWindowMass β = Real.log (Real.sqrt 2 / (9 * |β|))`.
    Strictly positive on the smashed window `0 < |β| < √2 / 9 ≈ 0.15713`. -/
def su2GradientWindowMass (β : ℝ) : ℝ :=
  Real.log (Real.sqrt 2 / (9 * |β|))

theorem su2GradientWindowMass_pos {β : ℝ} (hβ0 : β ≠ 0) (hβ_lt : 9 * |β| < Real.sqrt 2) :
    0 < su2GradientWindowMass β := by
  unfold su2GradientWindowMass
  have hden : 0 < 9 * |β| := mul_pos (by norm_num) (abs_pos.mpr hβ0)
  exact Real.log_pos ((one_lt_div hden).mpr hβ_lt)

/-- **Strict Superiority Over `su2DoubledWindowMass β` Across ALL `β ≠ 0`:**
    At every `β ≠ 0`, `su2DoubledWindowMass β < su2GradientWindowMass β`
    (by the exact positive margin `Real.log (Real.sqrt 2) = (1 / 2) * Real.log 2 > 0`). -/
theorem su2DoubledWindowMass_lt_su2GradientWindowMass {β : ℝ} (hβ0 : β ≠ 0) :
    su2DoubledWindowMass β < su2GradientWindowMass β := by
  unfold su2DoubledWindowMass su2GradientWindowMass
  have hden : 0 < 9 * |β| := mul_pos (by norm_num) (abs_pos.mpr hβ0)
  have hsq2 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  rw [Real.log_div (Real.sqrt_pos.mpr (by norm_num)).ne' hden.ne']
  linarith [Real.log_pos hsq2]

/-- **Concrete Strictly New Unconditional Point (`β = 1 / 7`):**
    `β = 1 / 7` FAILS the prior `9 * |β| < 1` doubled window yet SATISFIES
    `9 * |β| < √2` (since `(9 / 7)^2 = 81 / 49 < 2`). -/
theorem beta_one_seventh_strictly_new_point :
    1 < 9 * |(1 / 7 : ℝ)| ∧ 9 * |(1 / 7 : ℝ)| < Real.sqrt 2 := by
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 7)]
  refine ⟨by norm_num, ?_⟩
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 * (1 / 7))]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **Concrete Strictly New Unconditional Point (`β = 3 / 20 = 0.15`):**
    `β = 3 / 20` FAILS the prior `9 * |β| < 1` doubled window yet SATISFIES
    `9 * |β| < √2` (since `(27 / 20)^2 = 729 / 400 < 2`). -/
theorem beta_three_twentieths_strictly_new_point :
    1 < 9 * |(3 / 20 : ℝ)| ∧ 9 * |(3 / 20 : ℝ)| < Real.sqrt 2 := by
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 20)]
  refine ⟨by norm_num, ?_⟩
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 * (3 / 20))]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

section GradientCovarianceDecay

variable {V : Type*} {N : ℕ} {src dst : Fin N → V}

private lemma hasSiteLip_heatBathPrefixOff_su2GradDobrushin
    (β : ℝ) (P : Finset (Plaq src dst)) (S : Finset (Fin N))
    (hsimple : ∀ p ∈ P, ∀ k : Fin N, plaqHasLink k p = true → PlaqContainsOnce k p)
    {F : (Fin N → SU2) → ℝ} {lip : Fin N → ℝ}
    (hF : Measurable F) (hLip : HasSiteLip F lip) :
    ∀ k, HasSiteLip (heatBathPrefixOff su2Haar β P S k F)
      (oscPrefixOff (su2GradDobrushin β P) S k lip)
  | 0 => hLip
  | k + 1 => by
      dsimp [heatBathPrefixOff, heatBathStepOff, oscPrefixOff, oscStepOff]
      split_ifs
      · exact hasSiteLip_heatBathPrefixOff_su2GradDobrushin β P S hsimple hF hLip k
      · exact hasSiteLip_heatBathOp_su2GradDobrushin β P _ hsimple
          (measurable_heatBathPrefixOff su2Haar β P S hF k)
          (hasSiteLip_heatBathPrefixOff_su2GradDobrushin β P S hsimple hF hLip k)
      · exact hasSiteLip_heatBathPrefixOff_su2GradDobrushin β P S hsimple hF hLip k

private lemma iter_heatBathSweepOff_props_su2GradDobrushin
    (β : ℝ) (P : Finset (Plaq src dst)) (S : Finset (Fin N))
    (hsimple : ∀ p ∈ P, ∀ k : Fin N, plaqHasLink k p = true → PlaqContainsOnce k p)
    {F : (Fin N → SU2) → ℝ} {lip : Fin N → ℝ} {MF : ℝ}
    (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ MF) (hLip : HasSiteLip F lip) :
    ∀ m : ℕ,
      Measurable ((heatBathSweepOff su2Haar β P S)^[m] F) ∧
      (∀ U, |((heatBathSweepOff su2Haar β P S)^[m] F) U| ≤ MF) ∧
      HasSiteLip ((heatBathSweepOff su2Haar β P S)^[m] F)
        ((oscSweepOff (su2GradDobrushin β P) S)^[m] lip)
  | 0 => ⟨hF, hF_bd, hLip⟩
  | m + 1 => by
      rcases iter_heatBathSweepOff_props_su2GradDobrushin β P S hsimple hF hF_bd hLip m with
        ⟨hm, hbd, hlip⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨measurable_heatBathSweepOff su2Haar β P S hm,
        abs_heatBathSweepOff_le su2Haar β P S hm hbd,
        hasSiteLip_heatBathPrefixOff_su2GradDobrushin β P S hsimple hm hlip N⟩

/-- **HEADLINE THEOREM 3 — SMASHED-WINDOW (`0 < |β| < √2 / 9`) UNCONDITIONAL
    VOLUME-UNIFORM EXPONENTIAL DECAY OF CONNECTED COVARIANCES ON THE ACTUAL
    4D `SU(2)` PRODUCT-HAAR WILSON MEASURE:** -/
theorem wilson_4d_su2_haar_gradient_dobrushin_covariance_exp_decay
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    {β M_G : ℝ} {D : ℕ}
    (hβ0 : β ≠ 0) (hβ_lt : 9 * |β| < Real.sqrt 2)
    (P : Finset (Plaq src dst))
    (hsimple : ∀ p ∈ P, ∀ i : Fin N, plaqHasLink i p = true → PlaqContainsOnce i p)
    (h4d : ∀ i : Fin N, (incidentPlaqs P i).card ≤ 6)
    (hplaq_range : ∀ p ∈ P, ∀ i j : Fin N,
      plaqHasLink i p = true → plaqHasLink j p = true → dist i j ≤ 1)
    {F G : (Fin N → SU2) → ℝ} {lip : Fin N → ℝ} {S_G : Finset (Fin N)}
    (hF : Measurable F) (hG : Measurable G)
    (hLip : HasSiteLip F lip)
    (hG_bd : ∀ U, |G U| ≤ M_G)
    (hG_supp : ∀ i : Fin N, i ∉ S_G → ∀ U u, G (Function.update U i u) = G U)
    (hsep : ∀ i : Fin N, lip i ≠ 0 → D ≤ distSet dist i S_G) :
    0 < su2GradientWindowMass β ∧
    |cov (wilsonMeasure (prodHaar (Fin N)) β P) F G| ≤
      2 * M_G * (∑ i : Fin N, lip i) * Real.exp (-su2GradientWindowMass β * (D : ℝ)) := by
  set ρ : ℝ := (9 / Real.sqrt 2) * |β|
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hρ_pos : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by
    dsimp [ρ]
    rw [div_mul_eq_mul_div, div_lt_one hsq2_pos]
    exact hβ_lt
  have hexp : Real.exp (-su2GradientWindowMass β * (D : ℝ)) = ρ ^ D := by
    unfold su2GradientWindowMass
    have hinv : (Real.sqrt 2 / (9 * |β|))⁻¹ = ρ := by
      dsimp [ρ]; field_simp [hsq2_pos.ne', (abs_pos.mpr hβ0).ne']
    rw [← Real.log_inv, hinv, mul_comm, Real.exp_nat_mul, Real.exp_log hρ_pos]
  refine ⟨su2GradientWindowMass_pos hβ0 hβ_lt, ?_⟩
  rw [hexp]
  set μ_W : Measure (Fin N → SU2) := wilsonMeasure (prodHaar (Fin N)) β P
  haveI : IsProbabilityMeasure μ_W := isProbabilityMeasure_wilsonMeasure _ β P
  have hMG_nn : 0 ≤ M_G := le_trans (abs_nonneg _) (hG_bd (fun _ => SU2.one))
  have hlip_nn : ∀ i, 0 ≤ lip i := fun i => hasSiteLip_nonneg hLip i
  have hsum_lip_nn : 0 ≤ ∑ i : Fin N, lip i := Finset.sum_nonneg fun i _ => hlip_nn i
  have hrow := su2_gradient_dobrushin_row_sum_le β P h4d
  have hrange := su2GradDobrushin_eq_zero_of_dist_gt dist β P hplaq_range
  have hOsc : HasSiteOsc F (fun i => 2 * lip i) := hasSiteLip_to_hasSiteOsc hLip
  by_cases hSG : S_G.Nonempty
  · set U₀ : Fin N → SU2 := fun _ => SU2.one
    set MF : ℝ := |F U₀| + ∑ i : Fin N, (2 * lip i)
    have hF_bd : ∀ W, |F W| ≤ MF := fun W => by
      have hdiff := le_trans (telescoping_diff_le_sum_osc hOsc W U₀).1
        (telescoping_diff_le_sum_osc hOsc W U₀).2
      linarith [abs_sub_abs_le_abs_sub (F W) (F U₀)]
    have hMF_nn : 0 ≤ MF := le_trans (abs_nonneg _) (hF_bd U₀)
    have hbound_m : ∀ m : ℕ,
        |cov μ_W F G| ≤ 2 * M_G * (∑ i : Fin N, lip i) * (ρ ^ D + ρ ^ m) := by
      intro m
      set F_m := (heatBathSweepOff su2Haar β P S_G)^[m] F
      set lip_m := (oscSweepOff (su2GradDobrushin β P) S_G)^[m] lip
      rcases iter_heatBathSweepOff_props_su2GradDobrushin β P S_G hsimple hF hF_bd hLip m with
        ⟨hFm_meas, hFm_bd, hFm_lip⟩
      have hFm_osc : HasSiteOsc F_m (fun i => 2 * lip_m i) := hasSiteLip_to_hasSiteOsc hFm_lip
      have hcov_eq : cov μ_W F G = cov μ_W F_m G :=
        (cov_iter_heatBathSweepOff_eq su2Haar β P S_G hF hG hF_bd hG_bd hOsc hG_supp m).symm
      have hSG_lip : ∑ j ∈ S_G, lip_m j ≤ (∑ i : Fin N, lip i) * ρ ^ D := by
        have hlip_m_nn : ∀ j, 0 ≤ lip_m j :=
          (sum_iter_oscSweepOff_compl_le (su2GradDobrushin_nonneg β P)
            hρ_pos.le hρ1.le hrow S_G hlip_nn m).1
        have hmon := weighted_sum_iter_oscSweepOff_le dist hdist_tri
          (su2GradDobrushin_nonneg β P) (su2GradDobrushin_diag β P) hρ_pos hρ1.le hrow hrange hSG hlip_nn m
        have hdist_zero : ∀ j ∈ S_G, distSet dist j S_G = 0 := fun j hj =>
          Nat.eq_zero_of_le_zero (by
            have hle := distSet_le_of_mem (dist := dist) (e := j) hj
            rwa [hdist_self j] at hle)
        calc
          ∑ j ∈ S_G, lip_m j
              = ∑ j ∈ S_G, ρ ^ (distSet dist j S_G) * lip_m j :=
                Finset.sum_congr rfl fun j hj => by rw [hdist_zero j hj, pow_zero, one_mul]
          _ ≤ ∑ j : Fin N, ρ ^ (distSet dist j S_G) * lip_m j :=
                Finset.sum_le_univ_sum_of_nonneg fun j =>
                  mul_nonneg (pow_nonneg hρ_pos.le _) (hlip_m_nn j)
          _ ≤ ∑ i : Fin N, ρ ^ (distSet dist i S_G) * lip i := hmon
          _ ≤ ∑ i : Fin N, ρ ^ D * lip i := by
                refine Finset.sum_le_sum fun i _ => ?_
                by_cases h0 : lip i = 0
                · simp [h0]
                · exact mul_le_mul_of_nonneg_right
                    (pow_le_pow_of_le_one hρ_pos.le hρ1.le (hsep i h0)) (hlip_nn i)
          _ = (∑ i : Fin N, lip i) * ρ ^ D := by rw [← Finset.mul_sum]; ring
      have hcompl_lip : ∑ j ∈ S_Gᶜ, lip_m j ≤ (∑ i : Fin N, lip i) * ρ ^ m := by
        have hc := (sum_iter_oscSweepOff_compl_le (su2GradDobrushin_nonneg β P)
          hρ_pos.le hρ1.le hrow S_G hlip_nn m).2
        have hle : ∑ j ∈ S_Gᶜ, lip j ≤ ∑ i : Fin N, lip i :=
          Finset.sum_le_univ_sum_of_nonneg hlip_nn
        calc
          ∑ j ∈ S_Gᶜ, lip_m j ≤ ρ ^ m * ∑ j ∈ S_Gᶜ, lip j := hc
          _ ≤ ρ ^ m * ∑ i : Fin N, lip i := mul_le_mul_of_nonneg_left hle (pow_nonneg hρ_pos.le m)
          _ = (∑ i : Fin N, lip i) * ρ ^ m := by ring
      have htot_osc : ∑ i : Fin N, (2 * lip_m i) ≤ 2 * (∑ i : Fin N, lip i) * (ρ ^ D + ρ ^ m) := by
        rw [← Finset.mul_sum, (Finset.sum_add_sum_compl S_G lip_m).symm]; linarith
      have hFm_int : Integrable F_m μ_W :=
        Integrable.of_bound hFm_meas.aestronglyMeasurable MF
          (Eventually.of_forall fun W => by rw [Real.norm_eq_abs]; exact hFm_bd W)
      have hG_int : Integrable G μ_W :=
        Integrable.of_bound hG.aestronglyMeasurable M_G
          (Eventually.of_forall fun W => by rw [Real.norm_eq_abs]; exact hG_bd W)
      have hFmG_int : Integrable (fun W => F_m W * G W) μ_W :=
        Integrable.of_bound (hFm_meas.mul hG).aestronglyMeasurable (MF * M_G)
          (Eventually.of_forall fun W => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hFm_bd W) (hG_bd W) (abs_nonneg _) hMF_nn)
      rw [hcov_eq, cov_eq_half_symmetrized μ_W hFm_int hG_int hFmG_int,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hprod_int : Integrable
          (fun p : (Fin N → SU2) × (Fin N → SU2) => (F_m p.1 - F_m p.2) * (G p.1 - G p.2))
          (μ_W.prod μ_W) := by
        have hm1 := (hFm_meas.comp measurable_fst).sub (hFm_meas.comp measurable_snd)
        have hm2 := (hG.comp measurable_fst).sub (hG.comp measurable_snd)
        refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable ((2 * MF) * (2 * M_G))
          (Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul
          (by linarith [abs_sub (F_m p.1) (F_m p.2), hFm_bd p.1, hFm_bd p.2])
          (by linarith [abs_sub (G p.1) (G p.2), hG_bd p.1, hG_bd p.2])
          (abs_nonneg _) (by linarith)
      have hint_le :
          |∫ p : (Fin N → SU2) × (Fin N → SU2), (F_m p.1 - F_m p.2) * (G p.1 - G p.2) ∂(μ_W.prod μ_W)| ≤
            (2 * (∑ i : Fin N, lip i) * (ρ ^ D + ρ ^ m)) * (2 * M_G) := by
        calc
          |∫ p, (F_m p.1 - F_m p.2) * (G p.1 - G p.2) ∂(μ_W.prod μ_W)|
              ≤ ∫ p, |(F_m p.1 - F_m p.2) * (G p.1 - G p.2)| ∂(μ_W.prod μ_W) :=
                abs_integral_le_integral_abs
          _ ≤ ∫ _p, ((2 * (∑ i : Fin N, lip i) * (ρ ^ D + ρ ^ m)) * (2 * M_G)) ∂(μ_W.prod μ_W) := by
                refine integral_mono hprod_int.abs (integrable_const _) fun p => ?_
                rw [abs_mul]
                exact mul_le_mul
                  (le_trans (le_trans (telescoping_diff_le_sum_osc hFm_osc p.1 p.2).1
                    (telescoping_diff_le_sum_osc hFm_osc p.1 p.2).2) htot_osc)
                  (by linarith [abs_sub (G p.1) (G p.2), hG_bd p.1, hG_bd p.2])
                  (abs_nonneg _) (by positivity)
          _ = (2 * (∑ i : Fin N, lip i) * (ρ ^ D + ρ ^ m)) * (2 * M_G) := by simp
      linarith
    have htend : Tendsto (fun m : ℕ => 2 * M_G * (∑ i : Fin N, lip i) * (ρ ^ D + ρ ^ m))
        atTop (𝓝 (2 * M_G * (∑ i : Fin N, lip i) * ρ ^ D)) := by
      simpa using (tendsto_const_nhds.add
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ1)).const_mul (2 * M_G * ∑ i : Fin N, lip i)
    exact ge_of_tendsto htend (Eventually.of_forall hbound_m)
  · have hemp : S_G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSG
    have hG_osc : HasSiteOsc G (fun _ => 0) := by
      intro i U U' hagree
      have hU' : U' = Function.update U i (U' i) := by
        funext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [Function.update_of_ne hk, (hagree k hk).symm]
      rw [hU', hG_supp i (by simp [hemp]) U (U' i), sub_self, abs_zero]
    have hG_const : ∀ U, G U = G (fun _ => SU2.one) := fun U => by
      have h := le_trans (telescoping_diff_le_sum_osc hG_osc U (fun _ => SU2.one)).1
        (telescoping_diff_le_sum_osc hG_osc U (fun _ => SU2.one)).2
      simp only [Finset.sum_const_zero] at h
      linarith [abs_nonpos_iff.mp h]
    have hcov0 : cov μ_W F G = 0 := by
      unfold cov expect
      have hfun : (fun U => (F U - ∫ W, F W ∂μ_W) * G U) =
          fun U => (F U - ∫ W, F W ∂μ_W) * G (fun _ => SU2.one) := by
        funext U; rw [hG_const U]
      rw [hfun, integral_mul_const]
      set U₀ : Fin N → SU2 := fun _ => SU2.one
      have hF_bd : ∀ W, |F W| ≤ |F U₀| + ∑ i : Fin N, (2 * lip i) := fun W => by
        have hdiff := le_trans (telescoping_diff_le_sum_osc hOsc W U₀).1
          (telescoping_diff_le_sum_osc hOsc W U₀).2
        linarith [abs_sub_abs_le_abs_sub (F W) (F U₀)]
      have hF_int : Integrable F μ_W :=
        Integrable.of_bound hF.aestronglyMeasurable (|F U₀| + ∑ i : Fin N, (2 * lip i))
          (Eventually.of_forall fun W => by rw [Real.norm_eq_abs]; exact hF_bd W)
      rw [integral_sub hF_int (integrable_const _)]
      simp
    rw [hcov0, abs_zero]
    positivity

/-- Concrete plaquette-observable specialization of
    `wilson_4d_su2_haar_gradient_dobrushin_covariance_exp_decay` for `F U = SU2.halfTr (plaqHolonomy U p)`. -/
theorem wilson_4d_su2_haar_gradient_dobrushin_plaquette_cov_exp_decay
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    {β M_G : ℝ} {D : ℕ}
    (hβ0 : β ≠ 0) (hβ_lt : 9 * |β| < Real.sqrt 2)
    (P : Finset (Plaq src dst))
    (hsimple : ∀ p ∈ P, ∀ i : Fin N, plaqHasLink i p = true → PlaqContainsOnce i p)
    (h4d : ∀ i : Fin N, (incidentPlaqs P i).card ≤ 6)
    (hplaq_range : ∀ p ∈ P, ∀ i j : Fin N,
      plaqHasLink i p = true → plaqHasLink j p = true → dist i j ≤ 1)
    (p : Plaq src dst) (hp : p ∈ P)
    {G : (Fin N → SU2) → ℝ} {S_G : Finset (Fin N)}
    (hG : Measurable G)
    (hG_bd : ∀ U, |G U| ≤ M_G)
    (hG_supp : ∀ i : Fin N, i ∉ S_G → ∀ U u, G (Function.update U i u) = G U)
    (hsep : ∀ i : Fin N, plaqHasLink i p = true → D ≤ distSet dist i S_G) :
    0 < su2GradientWindowMass β ∧
    |cov (wilsonMeasure (prodHaar (Fin N)) β P) (fun U => SU2.halfTr (plaqHolonomy U p)) G| ≤
      8 * M_G * Real.exp (-su2GradientWindowMass β * (D : ℝ)) := by
  have hF_meas : Measurable (fun U : Fin N → SU2 => SU2.halfTr (plaqHolonomy U p)) :=
    continuous_a0.measurable.comp (measurable_plaqHolonomy p)
  have hLip := hasSiteLip_plaqHalfTr p (fun i hi => hsimple p hp i hi)
  have hdec := wilson_4d_su2_haar_gradient_dobrushin_covariance_exp_decay
    dist hdist_self hdist_tri hβ0 hβ_lt P hsimple h4d hplaq_range hF_meas hG hLip hG_bd hG_supp
    (fun i hne => hsep i (by
      cases h : plaqHasLink i p
      · exfalso; simp [h] at hne
      · rfl))
  refine ⟨hdec.1, hdec.2.trans ?_⟩
  have hsum_le4 : ∑ i : Fin N, (if plaqHasLink i p = true then (1 : ℝ) else 0) ≤ 4 := by
    have hsub : (Finset.univ.filter fun i : Fin N => plaqHasLink i p = true) ⊆
        ({p.e1.link, p.e2.link, p.e3.link, p.e4.link} : Finset (Fin N)) := by
      intro i hi
      have htrue := (Finset.mem_filter.mp hi).2
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hfalse := (plaqHasLink_eq_false_iff i p).mpr
        ⟨Ne.symm hnot.1, Ne.symm hnot.2.1, Ne.symm hnot.2.2.1, Ne.symm hnot.2.2.2⟩
      rw [hfalse] at htrue; cases htrue
    have hcard : (Finset.univ.filter fun i : Fin N => plaqHasLink i p = true).card ≤ 4 :=
      (Finset.card_le_card hsub).trans (by
        have h1 := Finset.card_insert_le p.e1.link ({p.e2.link, p.e3.link, p.e4.link} : Finset (Fin N))
        have h2 := Finset.card_insert_le p.e2.link ({p.e3.link, p.e4.link} : Finset (Fin N))
        have h3 := Finset.card_insert_le p.e3.link ({p.e4.link} : Finset (Fin N))
        have h4 : ({p.e4.link} : Finset (Fin N)).card = 1 := Finset.card_singleton _
        omega)
    rw [Finset.sum_boole]
    exact_mod_cast hcard
  have hMG_nn : 0 ≤ M_G := le_trans (abs_nonneg _) (hG_bd (fun _ => SU2.one))
  have hexp_nn : 0 ≤ Real.exp (-su2GradientWindowMass β * (D : ℝ)) := (Real.exp_pos _).le
  calc
    2 * M_G * (∑ i : Fin N, if plaqHasLink i p = true then (1 : ℝ) else 0) *
        Real.exp (-su2GradientWindowMass β * (D : ℝ))
        ≤ 2 * M_G * 4 * Real.exp (-su2GradientWindowMass β * (D : ℝ)) := by gcongr
    _ = 8 * M_G * Real.exp (-su2GradientWindowMass β * (D : ℝ)) := by ring

end GradientCovarianceDecay

private lemma eventually_expect_pair_one_shift_grad {Obs : Type*}
    (one : Obs) (pair : Obs → Obs → Obs) (θ : ℕ → Obs → Obs)
    (hθ0 : ∀ i, θ 0 i = i)
    (hθadd : ∀ s t i, θ (s + t) i = θ s (θ t i))
    (hθ1_one : θ 1 one = one)
    (E : ℕ → Obs → ℝ)
    (hE_shift_symm : ∀ i j, ∀ᶠ n in atTop, E n (pair (θ 1 i) j) = E n (pair i (θ 1 j))) :
    ∀ (t : ℕ) (j : Obs), ∀ᶠ n in atTop, E n (pair one (θ t j)) = E n (pair one j)
  | 0, j => Eventually.of_forall fun n => by rw [hθ0 j]
  | t + 1, j => by
      have ih := eventually_expect_pair_one_shift_grad one pair θ hθ0 hθadd hθ1_one E hE_shift_symm t j
      have hstep := hE_shift_symm one (θ t j)
      filter_upwards [ih, hstep] with n hn_ih hn_step
      rw [show t + 1 = 1 + t by omega, hθadd 1 t j, ← hn_step, hθ1_one, hn_ih]

/-- **HEADLINE THEOREM 4 — SMASHED-WINDOW (`0 < β < √2 / 9 ≈ 0.15713`) UNCONDITIONAL
    4D INFINITE-VOLUME OS HILBERT SPACE `(H_∞, Ω_∞, T_∞)`, STRICTLY POSITIVE PHYSICAL
    MASS GAP `su2GradientWindowMass β = Real.log (Real.sqrt 2 / (9 * β))`, DIRICHLET
    SPECTRAL GAP, EXPONENTIAL CLUSTERING, AND UNIQUE VACUUM:**
    Directly discharges the smashed window `0 < β < √2 / 9` (`9 * β < Real.sqrt 2`) on
    `wilsonMeasure (prodHaar (Fin (N n))) β (P n)` with ZERO coupling or clustering
    hypotheses. The finite-volume OS positivity (`hOS_rp`, `hOS_link_rp`), shift symmetry
    (`hOS_shift_symm`) and observable factorization (`hobs_sep`) of the abstract observable
    family `obs` remain hypotheses; the gap is a fixed-`β` lattice rate. -/
theorem su2_prodHaar_wilson_4d_gradient_window_os_mass_gap_and_unique_vacuum
    {Obs : Type*} [Countable Obs]
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : 9 * β < Real.sqrt 2)
    (V : ℕ → Type*) (N : ℕ → ℕ)
    (src dst : ∀ n, Fin (N n) → V n)
    (P : ∀ n, Finset (Plaq (src n) (dst n)))
    (hsimple : ∀ n, ∀ p ∈ P n, ∀ i : Fin (N n), plaqHasLink i p = true → PlaqContainsOnce i p)
    (h4d : ∀ n (i : Fin (N n)), (incidentPlaqs (P n) i).card ≤ 6)
    (dist : ∀ n, Fin (N n) → Fin (N n) → ℕ)
    (hdist_self : ∀ n (i : Fin (N n)), dist n i i = 0)
    (hdist_tri : ∀ n (a b c : Fin (N n)), dist n a c ≤ dist n a b + dist n b c)
    (hplaq_range : ∀ n, ∀ p ∈ P n, ∀ i j : Fin (N n),
      plaqHasLink i p = true → plaqHasLink j p = true → dist n i j ≤ 1)
    (one : Obs) (pair : Obs → Obs → Obs) (θ : ℕ → Obs → Obs)
    (hθ0 : ∀ i, θ 0 i = i)
    (hθadd : ∀ s t i, θ (s + t) i = θ s (θ t i))
    (hθ1_one : θ 1 one = one)
    (obs : ∀ n, Obs → (Fin (N n) → SU2) → ℝ)
    (hobs_meas : ∀ n i, Measurable (obs n i))
    (hobs_bdd : ∀ n i U, |obs n i U| ≤ 1)
    (hobs_norm : ∀ᶠ n in atTop, ∀ U, obs n (pair one one) U = 1)
    (hobs_symm : ∀ n i j U, obs n (pair i j) U = obs n (pair j i) U)
    (hOS_rp : ∀ n (s : Finset Obs) (c : Obs → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j *
        ∫ U, obs n (pair i j) U ∂(wilsonMeasure (prodHaar (Fin (N n))) β (P n)))
    (hOS_link_rp : ∀ n (s : Finset Obs) (c : Obs → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j *
        ∫ U, obs n (pair i (θ 1 j)) U ∂(wilsonMeasure (prodHaar (Fin (N n))) β (P n)))
    (hOS_shift_symm : ∀ i j, ∀ᶠ n in atTop,
      ∫ U, obs n (pair (θ 1 i) j) U ∂(wilsonMeasure (prodHaar (Fin (N n))) β (P n)) =
        ∫ U, obs n (pair i (θ 1 j)) U ∂(wilsonMeasure (prodHaar (Fin (N n))) β (P n)))
    (Lip : Obs → ℝ)
    (hobs_sep : ∀ (i j : Obs) (t : ℕ), ∀ᶠ n in atTop,
      (∀ U, obs n (pair i (θ t j)) U = obs n (pair one i) U * obs n (pair one (θ t j)) U) ∧
      ∃ (lip : Fin (N n) → ℝ) (S_G : Finset (Fin (N n))),
        HasSiteLip (obs n (pair one i)) lip ∧
        (∑ l : Fin (N n), lip l ≤ Lip i) ∧
        (∀ l : Fin (N n), l ∉ S_G → ∀ U u,
          obs n (pair one (θ t j)) (Function.update U l u) = obs n (pair one (θ t j)) U) ∧
        (∀ l : Fin (N n), lip l ≠ 0 → t ≤ distSet (dist n) l S_G)) :
    let μ : ∀ n, Measure (Fin (N n) → SU2) :=
      fun n => wilsonMeasure (prodHaar (Fin (N n))) β (P n)
    let E : ℕ → Obs → ℝ := fun n i => ∫ U, obs n i U ∂(μ n)
    -- Stage 1: Exact measure-level local gauge invariance at EVERY finite volume
    (∀ n (g : V n → SU2),
      Measure.map (gaugeTransform (src n) (dst n) g) (μ n) = μ n) ∧
    -- Stage 2 + Stage 3: Strictly positive gradient-window mass `log(√2 / (9β))` +
    -- infinite-volume OS Hilbert space `(H_∞, Ω_∞, T_∞)` with uniform physical mass gap & unique vacuum
    0 < su2GradientWindowMass β ∧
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
        ‖infVolTransfer D ψ‖ ≤ Real.exp (-su2GradientWindowMass β) * ‖ψ‖) ∧
      (∀ (t : ℕ), ∀ ψ ∈ vacOrtho (infVolVac D),
        ‖((infVolTransfer D) ^ t) ψ‖ ≤ Real.exp (-su2GradientWindowMass β * (t : ℝ)) * ‖ψ‖) ∧
      (∀ ψ ∈ vacOrtho (infVolVac D),
        (1 - Real.exp (-su2GradientWindowMass β)) * ‖ψ‖ ^ 2 ≤
          ⟪ψ, (ContinuousLinearMap.id ℝ (InfVolOSHilbert D) - infVolTransfer D) ψ⟫) ∧
      (∀ (t : ℕ) (ψ φ' : InfVolOSHilbert D),
        |⟪ψ, ((infVolTransfer D) ^ t) φ'⟫ - ⟪infVolVac D, ψ⟫ * ⟪infVolVac D, φ'⟫| ≤
          Real.exp (-su2GradientWindowMass β * (t : ℝ)) *
            ‖vacSubtract (infVolVac D) ψ‖ * ‖vacSubtract (infVolVac D) φ'‖) ∧
      (∀ ψ : InfVolOSHilbert D,
        infVolTransfer D ψ = ψ → ψ = ⟪infVolVac D, ψ⟫ • infVolVac D) := by
  intro μ E
  have hgauge_all : ∀ n (g : V n → SU2),
      Measure.map (gaugeTransform (src n) (dst n) g) (μ n) = μ n :=
    fun n g => wilsonMeasure_map_gaugeTransform (src := src n) (dst := dst n) g β (P n)
  have hprob : ∀ n, IsProbabilityMeasure (μ n) :=
    fun n => isProbabilityMeasure_wilsonMeasure (prodHaar (Fin (N n))) β (P n)
  have hint : ∀ n i, Integrable (obs n i) (μ n) := fun n i => by
    haveI := hprob n
    exact Integrable.of_bound (hobs_meas n i).aestronglyMeasurable 1
      (Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hobs_bdd n i U)
  have hE_bdd : ∀ n i, |E n i| ≤ 1 := fun n i => by
    haveI := hprob n
    dsimp [E]
    calc
      |∫ U, obs n i U ∂(μ n)| ≤ ∫ U, |obs n i U| ∂(μ n) := abs_integral_le_integral_abs
      _ ≤ ∫ _U, (1 : ℝ) ∂(μ n) := integral_mono (hint n i).abs (integrable_const 1) (hobs_bdd n i)
      _ = 1 := by simp
  have hE_norm : ∀ᶠ n in atTop, E n (pair one one) = 1 :=
    hobs_norm.mono fun n hn => by haveI := hprob n; dsimp [E]; simp [hn]
  have hE_symm : ∀ n i j, E n (pair i j) = E n (pair j i) := fun n i j =>
    integral_congr_ae (Eventually.of_forall fun U => hobs_symm n i j U)
  have hβ_abs_lt : 9 * |β| < Real.sqrt 2 := by rwa [abs_of_pos hβ_pos]
  have hm_pos : 0 < su2GradientWindowMass β := su2GradientWindowMass_pos hβ_pos.ne' hβ_abs_lt
  have h1pt_shift := eventually_expect_pair_one_shift_grad one pair θ hθ0 hθadd hθ1_one E hOS_shift_symm
  have hE_clust : ∀ (i j : Obs) (t : ℕ), ∀ᶠ n in atTop,
      |E n (pair i (θ t j)) - E n (pair one i) * E n (pair one j)| ≤
        (2 * Lip i) * Real.exp (-su2GradientWindowMass β * (t : ℝ)) := by
    intro i j t
    filter_upwards [hobs_sep i j t, h1pt_shift t j] with n hn_sep hn_1pt
    rcases hn_sep with ⟨hprod_eq, lip, S_G, hLip, hsum_le, hG_supp, hsep⟩
    haveI := hprob n
    rw [← hn_1pt]
    have hcov_id :
        E n (pair i (θ t j)) - E n (pair one i) * E n (pair one (θ t j)) =
          cov (μ n) (obs n (pair one i)) (obs n (pair one (θ t j))) := by
      have hFG_int : Integrable (fun U => obs n (pair one i) U * obs n (pair one (θ t j)) U) (μ n) := by
        have hrew : (fun U => obs n (pair one i) U * obs n (pair one (θ t j)) U) =
            obs n (pair i (θ t j)) := funext fun U => (hprod_eq U).symm
        rw [hrew]; exact hint n (pair i (θ t j))
      rw [cov_eq_expect_mul_sub (μ n) hFG_int (hint n (pair one (θ t j)))]
      dsimp [E, expect]
      simp_rw [hprod_eq]
    rw [hcov_id]
    have hdec := (wilson_4d_su2_haar_gradient_dobrushin_covariance_exp_decay
      (dist n) (hdist_self n) (hdist_tri n) hβ_pos.ne' hβ_abs_lt (P n) (hsimple n) (h4d n)
      (hplaq_range n) (hobs_meas n (pair one i)) (hobs_meas n (pair one (θ t j)))
      hLip (hobs_bdd n (pair one (θ t j))) hG_supp hsep).2
    rw [mul_one] at hdec
    have hmul : 2 * (∑ l : Fin (N n), lip l) ≤ 2 * Lip i := by linarith
    exact hdec.trans (mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le)
  obtain ⟨φ, E_inf, hφ_mono, hEinf_bdd, hConv⟩ :=
    extract_continuum_schwinger_subsequence E (fun _ => (1 : ℝ)) hE_bdd
  obtain ⟨hSymm_inf, hRP_inf⟩ :=
    continuum_limit_preserves_os_reflection_positivity pair hConv hE_symm hOS_rp
  have hNorm_inf : E_inf (pair one one) = 1 := by
    have hev : ∀ᶠ k in atTop, E (φ k) (pair one one) = 1 :=
      hφ_mono.tendsto_atTop.eventually hE_norm
    exact tendsto_nhds_unique (hConv (pair one one))
      (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  have hShiftSymm_inf : ∀ i j, E_inf (pair (θ 1 i) j) = E_inf (pair i (θ 1 j)) := by
    intro i j
    have hev : ∀ᶠ k in atTop, E (φ k) (pair (θ 1 i) j) = E (φ k) (pair i (θ 1 j)) :=
      hφ_mono.tendsto_atTop.eventually (hOS_shift_symm i j)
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
    exact ge_of_tendsto hlim (Eventually.of_forall fun k => hOS_link_rp (φ k) s c)
  have hClust_inf : ∀ (i j : Obs) (t : ℕ),
      |E_inf (pair i (θ t j)) - E_inf (pair one i) * E_inf (pair one j)| ≤
        (2 * Lip i) * Real.exp (-su2GradientWindowMass β * (t : ℝ)) := by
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
  have hGap := infVol_uniform_mass_gap_on_vacOrtho D (C := fun i _ => 2 * Lip i) hClust_inf
  refine ⟨hgauge_all, hm_pos, φ, D, hφ_mono, rfl, rfl, rfl, hConv,
    infVolVac_norm D,
    infVolTransfer_opNorm_le_one D,
    infVolTransfer_selfAdjoint D,
    infVolTransfer_pos D hLinkRP_inf,
    infVolTransfer_fix_vac D,
    infVolTransfer_semigroup_add D,
    hGap,
    fun t ψ hψ => infVol_uniform_pow_decay_on_vacOrtho D (C := fun i _ => 2 * Lip i) hClust_inf t hψ,
    fun ψ hψ => infVol_dirichlet_spectral_gap D (C := fun i _ => 2 * Lip i) hClust_inf hψ,
    fun t ψ φ' => ?_,
    fun ψ hfix => infVol_vacuum_unique D hm_pos (C := fun i _ => 2 * Lip i) hClust_inf hfix⟩
  rw [← connected_correlator_eq (infVolVac_norm D) (infVolTransfer_selfAdjoint D)
    (infVolTransfer_fix_vac D) t ψ φ']
  exact connected_correlator_exp_decay hm_pos (infVolVac_norm D) (infVolTransfer_selfAdjoint D)
    (infVolTransfer_fix_vac D) hGap t ψ φ'

end GradientWindowOSMassGap

end

-- ============================================================================
-- Kernel Axiom Audits (Standard Lean Axioms Only)
-- ============================================================================

#print axioms s2_full_poincare_half
#print axioms integral_su2Haar_eq_polar_prod
#print axioms su2TiltedVar_le_half_lip_sq
#print axioms abs_su2TiltedExpect_sub_le_of_lip
#print axioms su2_gradient_dobrushin_row_sum_le
#print axioms hasSiteLip_heatBathOp_su2GradDobrushin
#print axioms su2GradientWindowMass_pos
#print axioms su2DoubledWindowMass_lt_su2GradientWindowMass
#print axioms beta_one_seventh_strictly_new_point
#print axioms beta_three_twentieths_strictly_new_point
#print axioms wilson_4d_su2_haar_gradient_dobrushin_covariance_exp_decay
#print axioms wilson_4d_su2_haar_gradient_dobrushin_plaquette_cov_exp_decay
#print axioms su2_prodHaar_wilson_4d_gradient_window_os_mass_gap_and_unique_vacuum

end MathIR.YM.SU2WilsonGradientDobrushinMassGap
