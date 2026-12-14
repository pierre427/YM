import MathIR.YM.SU2PeriodicPressureErrorBridge
import MathIR.YM.SU2WilsonBoxCouplingSensitivity
import MathIR.YM.SU2WilsonPlaquetteTensorConvolution
import MathIR.YM.SU2PeriodicTorus4DFreeEnergyAndConditionalGapBridge
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Local activity coefficients of the periodic Wilson pressure are
unchanged under doubling a cube at one fixed bare coupling. -/

set_option autoImplicit false

noncomputable section

namespace MathIR.YM.SU2WilsonCubeLocalCancellation

open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2WilsonRectangularAllLinks
open MathIR.YM.SU2PeriodicPolymerPartition
open MathIR.YM.SU2PeriodicCylinderClusterLift
open MathIR.YM.SU2PeriodicPressureError
open MathIR.YM.ComplexKPLogUniquenessAndUrsell
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.SU2WilsonBoxPurity
open MathIR.YM.SU2PeriodicAllLinksHaarBridge

private theorem sum_powerset_map {P Q K : Type*} [DecidableEq P] [DecidableEq Q]
    [AddCommMonoid K] (e : P ↪ Q) (A : Finset P) (f : Finset Q → K) :
    (∑ B ∈ (A.map e).powerset, f B) = ∑ B ∈ A.powerset, f (B.map e) := by
  have he : (A.map e).powerset = A.powerset.map ⟨_, Finset.map_injective e⟩ := by
    simp only [Finset.map_eq_image, Finset.powerset_image, Function.Embedding.coeFn_mk]
    congr 1
    funext B
    exact (Finset.map_eq_image e B).symm
  rw [he, Finset.sum_map]
  rfl

private theorem eq_of_powerset_sums {P : Type*} [DecidableEq P]
    {f g : Finset P → ℝ}
    (h : ∀ A : Finset P, (∑ B ∈ A.powerset, f B) = ∑ B ∈ A.powerset, g B) :
    ∀ A, f A = g A := by
  intro A
  induction A using Finset.strongInductionOn
  rename_i A ih
  have hA : A ∈ A.powerset := Finset.mem_powerset.mpr le_rfl
  have hEq : (∑ B ∈ A.powerset.erase A, f B) = ∑ B ∈ A.powerset.erase A, g B := by
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [Finset.mem_erase, Finset.mem_powerset] at hB
    exact ih B (lt_of_le_of_ne hB.2 hB.1)
  have hS := h A
  rw [← Finset.sum_erase_add _ _ hA, ← Finset.sum_erase_add A.powerset g hA, hEq] at hS
  exact add_left_cancel hS

section Rectangle

variable {R X Y Z : ℕ} [NeZero R] [NeZero X] [NeZero Y] [NeZero Z]

private theorem perWeight_cycle
    (hR : 2 ≤ R) (hX : 2 ≤ X) (hY : 2 ≤ Y) (hZ : 2 ≤ Z) (β : ℝ)
    (A : Finset (PerPlaq (spatialTorusRect3D X Y Z) R)) :
    perPolymerWeight (spatialTorusRect3D X Y Z) R β A =
      perPolymerWeight (spatialTorusRect3D Y Z R) X β
        (A.map (boxFaceCycle R X Y Z).toEmbedding) := by
  classical
  apply eq_of_powerset_sums _ A
  intro B
  let e := (boxFaceCycle R X Y Z).toEmbedding
  have hp := spatialTorusRect3D_p0_injective X Y Z
  have hp' := spatialTorusRect3D_p0_injective Y Z R
  rw [← sum_powerset_map e B,
    ← perWilsonZ_div_c0_pow_eq_perWeight_sum _ _ hp B β,
    ← perWilsonZ_div_c0_pow_eq_perWeight_sum _ _ hp' (B.map e) β, Finset.card_map]
  congr 1
  exact perRegionalWilsonZ_cycle hR hX hY hZ hp hp' β B

/-- Exact finite activity interpolation, starting at one and ending at the normalized Wilson partition. -/
def boxPolymerZ (R X Y Z : ℕ) [NeZero R] [NeZero X] [NeZero Y] [NeZero Z]
    (β : ℝ) : ℂ → ℂ := by
  classical
  exact perComplexPolymerZ (spatialTorusRect3D X Y Z) R β Finset.univ

private theorem boxPolymerZ_cycle
    (hR : 2 ≤ R) (hX : 2 ≤ X) (hY : 2 ≤ Y) (hZ : 2 ≤ Z) (β : ℝ) :
    boxPolymerZ R X Y Z β = boxPolymerZ X Y Z R β := by
  classical
  funext z
  unfold boxPolymerZ
  rw [perComplexPolymerZ_eq_weighted_powerset _ _ (spatialTorusRect3D_p0_injective X Y Z),
    perComplexPolymerZ_eq_weighted_powerset _ _ (spatialTorusRect3D_p0_injective Y Z R)]
  let C := boxFaceCycle R X Y Z
  calc
    _ = ∑ A ∈ Finset.univ.powerset,
        (fun B => z ^ B.card * (perPolymerWeight (spatialTorusRect3D Y Z R) X β B : ℂ))
          (A.map C.toEmbedding) := by
      apply Finset.sum_congr rfl
      intro A _
      dsimp only
      rw [Finset.card_map, ← perWeight_cycle hR hX hY hZ β]
    _ = _ := by
      rw [← sum_powerset_map C.toEmbedding Finset.univ
        (fun B => z ^ B.card * (perPolymerWeight (spatialTorusRect3D Y Z R) X β B : ℂ)),
        Finset.map_univ_equiv]


/-- At activity one the periodic interpolation is the Wilson partition divided by its plaquette normalization. -/
theorem boxPolymerZ_one
    (hR : 2 ≤ R) (hX : 2 ≤ X) (hY : 2 ≤ Y) (hZ : 2 ≤ Z) (β : ℝ) :
    (boxPolymerZ R X Y Z β 1).re =
      boxWilsonZ R X Y Z hR hX hY hZ β / (wilsonCharCoeff β 0) ^ (6*(R*X*Y*Z)) := by
  classical
  let S := spatialTorusRect3D X Y Z
  have hp := spatialTorusRect3D_p0_injective X Y Z
  have hA : (Finset.univ : Finset (PerPlaq S R)).image (perPlaqToPlaq S R) = allPerPlaqs S R := by
    ext p
    simp [allPerPlaqs]
  have hcard : (Finset.univ : Finset (PerPlaq S R)).card = 6*(R*X*Y*Z) := by
    rw [← Finset.card_image_of_injective _ (perPlaqToPlaq_injective S R hp)]
    rw [hA, allPerPlaqs_card S R hp]
    simp [S, spatialTorusRect3D]
    ring
  unfold boxPolymerZ
  rw [perComplexPolymerZ_one _ _ hp, Complex.ofReal_re, hcard, hA, boxWilsonZ, box_partition_eq]
  congr 1
  exact wilsonZ_perLink_eq_full4DPeriodicWilsonPartition S R hp β

end Rectangle

/-- Coefficient per lattice site of the log of the exact Wilson
plaquette-activity polynomial. -/
def pressureCoeff (R X Y Z : ℕ) [NeZero R] [NeZero X] [NeZero Y] [NeZero Z]
    (β : ℝ) (n : ℕ) : ℂ :=
  ((R : ℂ) * X * Y * Z)⁻¹ * canonicalLogCoeff (boxPolymerZ R X Y Z β) n

private theorem pressureCoeff_cycle {R X Y Z : ℕ}
    [NeZero R] [NeZero X] [NeZero Y] [NeZero Z]
    (hR : 2 ≤ R) (hX : 2 ≤ X) (hY : 2 ≤ Y) (hZ : 2 ≤ Z) (β : ℝ) (n : ℕ) :
    pressureCoeff R X Y Z β n = pressureCoeff X Y Z R β n := by
  unfold pressureCoeff
  rw [boxPolymerZ_cycle hR hX hY hZ]
  congr 2
  ring

private theorem pressureCoeff_time {R R' X Y Z : ℕ}
    [NeZero R] [NeZero R'] [NeZero X] [NeZero Y] [NeZero Z]
    (β : ℝ) {n : ℕ} (hR : n + 2 ≤ R) (hR' : n + 2 ≤ R') :
    pressureCoeff R X Y Z β n = pressureCoeff R' X Y Z β n := by
  classical
  have h := per_time_canonicalLogCoeff_eq_of_ge (spatialTorusRect3D X Y Z)
    (spatialTorusRect3D_p0_injective X Y Z) β hR hR'
  unfold pressureCoeff
  simp only [mul_inv_rev]
  simp only [one_div] at h
  rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
  exact congrArg (fun v : ℂ => (Z : ℂ)⁻¹ * ((Y : ℂ)⁻¹ * ((X : ℂ)⁻¹ * v))) h

/-- For all bare couplings the logarithmic contrast of the activity
polynomials has exactly zero local coefficients up through order L-2. -/
theorem cube_pressureCoeff_eq_doubled {L : ℕ} [NeZero L] [NeZero (2*L)]
    (β : ℝ) {n : ℕ} (h : n + 2 ≤ L) :
    pressureCoeff L L L L β n = pressureCoeff (2*L) (2*L) (2*L) (2*L) β n := by
  have hL : 2 ≤ L := by omega
  have h₂ : 2 ≤ 2*L := by omega
  have hh : n+2 ≤ 2*L := by omega
  calc
    _ = pressureCoeff (2*L) L L L β n := pressureCoeff_time β h hh
    _ = pressureCoeff L L L (2*L) β n := pressureCoeff_cycle h₂ hL hL hL β n
    _ = pressureCoeff (2*L) L L (2*L) β n := pressureCoeff_time β h hh
    _ = pressureCoeff L L (2*L) (2*L) β n := pressureCoeff_cycle h₂ hL hL h₂ β n
    _ = pressureCoeff (2*L) L (2*L) (2*L) β n := pressureCoeff_time β h hh
    _ = pressureCoeff L (2*L) (2*L) (2*L) β n := pressureCoeff_cycle h₂ hL h₂ h₂ β n
    _ = _ := pressureCoeff_time β h hh


/-- At activity one the one-plaquette scalar normalization cancels between
the original cubes at the same coupling. -/
theorem cubeDeficit_eq_activityOne {L : ℕ} [NeZero L] [NeZero (2*L)]
    (hL : 2 ≤ L) (β : ℝ) :
    cubeDeficit L β = 16 * Real.log (boxPolymerZ L L L L β 1).re -
      Real.log (boxPolymerZ (2*L) (2*L) (2*L) (2*L) β 1).re := by
  have hl (i : Fin 4) : 2 ≤ cube L i := hL
  have h₂ : 2 ≤ 2*L := by omega
  have hll (i : Fin 4) : 2 ≤ cube (2*L) i := h₂
  have hc : 0 < wilsonCharCoeff β 0 := wilsonCharCoeff_zero_pos β
  have hp : 0 < boxWilsonZ L L L L hL hL hL hL β := by
    have h := partition_pos hl β
    rw [partition, dif_pos hl] at h
    exact h
  have hp₂ : 0 < boxWilsonZ (2*L) (2*L) (2*L) (2*L) h₂ h₂ h₂ h₂ β := by
    have h := partition_pos hll β
    rw [partition, dif_pos hll] at h
    exact h
  rw [boxPolymerZ_one hL hL hL hL, boxPolymerZ_one h₂ h₂ h₂ h₂,
    Real.log_div hp.ne' (pow_ne_zero _ hc.ne'), Real.log_div hp₂.ne' (pow_ne_zero _ hc.ne'),
    Real.log_pow, Real.log_pow, cubeDeficit]
  change 16 * Real.log (partition (cube L) β) - Real.log (partition (cube (2*L)) β) = _
  rw [partition, dif_pos hl, partition, dif_pos hll]
  simp only [cube]
  push_cast
  ring


open MathIR.YM.SU2PhysicalWilson MathIR.YM.SU2WilsonFreeEnergy
open MathIR.YM.SU2WilsonKineticEntropy MathIR.YM.SU2WilsonPlaquetteTensorConvolution
open MathIR.YM.SU2PeriodicTorus4D MathIR.YM.SU2PeriodicTorus4DFreeEnergyAndConditionalGap
open Filter Polynomial

private theorem norm_eval_one_le_of_roots {p : Polynomial ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ p.roots, r ≤ ‖z‖) :
    ‖p.eval 1‖ ≤ (1+1/r)^p.roots.card * ‖p.eval 0‖ := by
  have hs : p.Splits := IsAlgClosed.splits p
  rw [hs.eval_eq_prod_roots, hs.eval_eq_prod_roots, norm_mul, norm_mul]
  have hbound (s : Multiset ℂ) (ha : ∀ z ∈ s, r ≤ ‖z‖) :
      ‖(s.map (1 - ·)).prod‖ ≤ (1+1/r)^s.card * ‖(s.map (0 - ·)).prod‖ := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons z s ih =>
      have hz := ha z (Multiset.mem_cons_self z s)
      have hz' : ‖1 - z‖ ≤ (1+1/r) * ‖0 - z‖ := by
        calc
          _ ≤ ‖(1:ℂ)‖ + ‖z‖ := norm_sub_le _ _
          _ ≤ _ := by
            simp only [norm_one, zero_sub, norm_neg]
            have H : 1 ≤ ‖z‖/r := (one_le_div hr).2 hz
            linarith only [show (1+1/r)*‖z‖ = ‖z‖ + ‖z‖/r by ring, H]
      simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ]
      exact (mul_le_mul hz' (ih fun w hw => ha w (Multiset.mem_cons_of_mem hw))
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
  calc
    _ ≤ ‖p.leadingCoeff‖ * ((1+1/r)^p.roots.card * ‖(p.roots.map (0 - ·)).prod‖) :=
      mul_le_mul_of_nonneg_left (hbound _ h) (norm_nonneg _)
    _ = _ := by ring

private theorem exists_polynomial_boxPolymerZ (L : ℕ) [NeZero L] (β : ℝ) :
    ∃ p : Polynomial ℂ, p.eval = boxPolymerZ L L L L β ∧ p.natDegree ≤ 6*L^4 := by
  classical
  let S := spatialTorusRect3D L L L
  let A : Finset (PerPlaq S L) := Finset.univ
  let p : Polynomial ℂ := ∑ F ∈ A.powerset,
    Polynomial.C (perPolymerWeight S L β F : ℂ) * Polynomial.X ^ F.card
  refine ⟨p, ?_, ?_⟩
  · funext z
    unfold boxPolymerZ
    rw [perComplexPolymerZ_eq_weighted_powerset _ _ (spatialTorusRect3D_p0_injective L L L)]
    dsimp only [p, A, S]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun F _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_comm _ _
  · have hA : A.card = 6 * L^4 := by
      dsimp [A]
      rw [Fintype.card_congr (perPlaqEquivSum S L), Fintype.card_sum,
        Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
      simp [S, spatialTorusRect3D]
      ring
    refine natDegree_sum_le_of_forall_le _ _ fun F hF => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans ((Finset.card_le_card (Finset.mem_powerset.mp hF)).trans_eq hA)

/-- Constant from the flat-holonomy lower bound and one-link normalization. -/
def rootEntropyConstant : ℝ :=
  12 + 3 * Real.log (64 * Real.pi * Real.sqrt 2) + 6*Real.log (8/Real.pi) + 1

private theorem activity_one_large (M : ℝ) (hM : 0 < M) {β : ℝ} (hβ : 1 ≤ β)
    (hK : rootEntropyConstant + 6*Real.log M ≤ (9/2)*Real.log β)
    (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    M^(6*L^4) < (boxPolymerZ L L L L β 1).re := by
  let C : ℝ := 12 + 3 * Real.log (64 * Real.pi * Real.sqrt 2)
  let Λ := periodicTorus4D L L L L hL hL hL hL
  let μ := prodHaarMeasure Λ.E canonicalHaarSU2
  haveI : MeasureTheory.IsProbabilityMeasure μ := isProbabilityMeasure_prodHaarMeasure _ _
  let V : ℕ := L*L*L*L
  have hV : (0 : ℝ) < V := by dsimp [V]; positivity
  have hP : Λ.P = 6*V := rfl
  have hVp : V = L^4 := by dsimp [V]; ring
  have hB : 0 < β := by linarith
  have hc : 0 < wilsonCharCoeff β 0 := wilsonCharCoeff_zero_pos β
  have hk : defectKineticLinkZ β = Real.exp (-β) * wilsonCharCoeff β 0 := by
    rw [defectKineticLinkZ, kineticLinkZ_eq_wilsonCharCoeff_zero]
  have hkpos : 0 < defectKineticLinkZ β := by rw [hk]; positivity
  have hq : (boxPolymerZ L L L L β 1).re =
      smallFieldZ β Λ μ / defectKineticLinkZ β ^ (6*V) := by
    rw [boxPolymerZ_one hL hL hL hL, hk, smallFieldZ_eq_exp_mul_wilsonZ, hP,
      mul_pow, ← Real.exp_nat_mul]
    change wilsonZ β Λ μ / (wilsonCharCoeff β 0) ^ (6*V) = _
    rw [show (↑(6*V):ℝ) * -β = -β * ↑(6*V) by ring,
      mul_div_mul_left _ _ (Real.exp_pos _).ne']
  have hqpos : 0 < (boxPolymerZ L L L L β 1).re := by
    rw [hq]; exact div_pos (smallFieldZ_pos β Λ μ) (pow_pos hkpos _)
  have hs := periodicTorus4D_neg_log_smallFieldZ_flatHolonomy_le L L L L hL hL hL hL hβ
  change -(1 / (V:ℝ)) * Real.log (smallFieldZ β Λ μ) ≤ (9/2:ℝ)*Real.log β + C at hs
  have hs' : -Real.log (smallFieldZ β Λ μ) ≤ (V:ℝ) * ((9/2:ℝ)*Real.log β + C) := by
    rwa [show -(1/(V:ℝ)) * Real.log (smallFieldZ β Λ μ) =
      -Real.log (smallFieldZ β Λ μ) / (V:ℝ) by ring, div_le_iff₀ hV, mul_comm] at hs
  have hk' : Real.log (defectKineticLinkZ β) ≤ Real.log (8/Real.pi) - (3/2:ℝ)*Real.log β := by
    have h := Real.log_le_log hkpos (defectKineticLinkZ_le_inverse_beta_sqrt β hB)
    rw [← div_div, Real.log_div (by positivity) (by positivity), Real.log_mul hB.ne'
      (Real.sqrt_pos.2 hB).ne', Real.log_sqrt hB.le] at h
    linarith
  apply (Real.log_lt_log_iff (by positivity) hqpos).mp
  rw [hq, Real.log_div (smallFieldZ_pos β Λ μ).ne' (pow_ne_zero _ hkpos.ne'),
    Real.log_pow, Real.log_pow, ← hVp]
  push_cast
  have hp := mul_le_mul_of_nonneg_left hk' (show 0 ≤ 6 * (V:ℝ) by positivity)
  have hr := mul_le_mul_of_nonneg_left hK hV.le
  change (V:ℝ)*(C + 6*Real.log (8/Real.pi) + 1 + 6*Real.log M) ≤ _ at hr
  nlinarith only [hs', hp, hr, hV]

/-- Explicit finite-coupling condition forcing an activity zero inside radius
`r`, with the same constants for all side lengths. -/
theorem activity_root_of_entropy {β r : ℝ} (hβ : 1 ≤ β) (hr : 0 < r)
    (hK : rootEntropyConstant + 6*Real.log (1+1/r) ≤ (9/2)*Real.log β)
    (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    ∃ z : ℂ, ‖z‖ < r ∧ boxPolymerZ L L L L β z = 0 := by
  classical
  have hlarge := activity_one_large (1+1/r) (by positivity) hβ hK L hL
  obtain ⟨p, hp, hd⟩ := exists_polynomial_boxPolymerZ L β
  have hp0 : p.eval 0 = 1 := by
    rw [congrFun hp 0, boxPolymerZ]
    exact perComplexPolymerZ_zero _ _ _ _
  have hn : p ≠ 0 := by intro h; simp [h] at hp0
  by_contra! h
  have hroots : ∀ z ∈ p.roots, r ≤ ‖z‖ := by
    intro z hz
    exact le_of_not_gt fun hz' => h z hz' (hp ▸ (Polynomial.mem_roots hn).mp hz)
  have hnorm := norm_eval_one_le_of_roots hr hroots
  rw [hp0, norm_one, mul_one, congrFun hp 1] at hnorm
  exact (not_lt_of_ge ((Complex.re_le_norm _).trans (hnorm.trans
    (pow_le_pow_right₀ (by linarith [one_div_pos.mpr hr]) ((Polynomial.card_roots' p).trans hd))))) hlarge

/-- Whenever the effective growth factor exceeds one, the nearest zero
has modulus below `1/(factor-1)`. -/
theorem activity_root_explicit_radius {β : ℝ} (hb : 1 ≤ β)
    (hpos : 0 < (3/4)*Real.log β - rootEntropyConstant/6)
    (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    ∃ z : ℂ, ‖z‖ < 1/(Real.exp ((3/4)*Real.log β-rootEntropyConstant/6)-1) ∧
      boxPolymerZ L L L L β z = 0 := by
  let y := (3/4)*Real.log β-rootEntropyConstant/6
  have hd : 0 < Real.exp y-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)
  apply activity_root_of_entropy hb (one_div_pos.mpr hd) _ L hL
  rw [one_div_one_div, add_sub_cancel, Real.log_exp]
  dsimp [y]
  linarith

/-- Every fixed positive activity radius contains a zero at sufficiently
large bare coupling, with one coupling cutoff for all box sizes. -/
theorem eventually_activity_has_root_in_disk {r : ℝ} (hr : 0 < r) :
    ∀ᶠ β : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L], 2 ≤ L →
      ∃ z : ℂ, ‖z‖ < r ∧ boxPolymerZ L L L L β z = 0 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop
    ((2/9)*(rootEntropyConstant+6*Real.log (1+1/r)))] with β hb hK
  exact activity_root_of_entropy hb hr (by linarith)

/-- At large bare coupling, the individual activity polynomials have zeros
strictly inside the unit disk, uniformly in the cube side. -/
theorem eventually_activity_has_root_in_unit_disk :
    ∀ᶠ β : ℝ in atTop, ∀ L : ℕ, ∀ [NeZero L], 2 ≤ L →
      ∃ z : ℂ, ‖z‖ < 1 ∧ boxPolymerZ L L L L β z = 0 :=
  eventually_activity_has_root_in_disk zero_lt_one

/-! ### The canonical scalar and the one-box cutoff obstruction -/

open MathIR.YM.SU2WilsonBoxCouplingSensitivity (defectLogZ)

/-- The exact one-plaquette vacuum scalar in the Wilson defect convention. -/
def plaquetteVacuum (β : ℝ) : ℝ := Real.log (wilsonCharCoeff β 0) - β

/-- The character-normalized Wilson free energy at activity one. -/
def activityLog (L : ℕ) [NeZero L] (β : ℝ) : ℝ :=
  Real.log (boxPolymerZ L L L L β 1).re

theorem defectLogZ_eq_vacuum_add_activity (L : ℕ) [NeZero L] (hL : 2 ≤ L) (β : ℝ) :
    defectLogZ L β = 6 * (L : ℝ)^4 * plaquetteVacuum β + activityLog L β := by
  have hs (i : Fin 4) : 2 ≤ cube L i := hL
  have hp := partition_pos hs β
  rw [partition, dif_pos hs] at hp
  unfold activityLog plaquetteVacuum defectLogZ
  rw [boxPolymerZ_one hL hL hL hL, partition, dif_pos hs]
  dsimp only [cube] at hp ⊢
  rw [Real.log_div hp.ne' (pow_ne_zero _ (wilsonCharCoeff_zero_pos β).ne'), Real.log_pow]
  push_cast
  ring

/-- Exact bare contrast at independent couplings on the two periods.
The scalar cancels at each cutoff when the two couplings coincide. -/
theorem bare_pair_eq_vacuum_add_activity (L : ℕ) [NeZero L] [NeZero (2*L)]
    (hL : 2 ≤ L) (β γ : ℝ) :
    16 * defectLogZ L β - defectLogZ (2*L) γ =
      96 * (L : ℝ)^4 * (plaquetteVacuum β - plaquetteVacuum γ) +
        (16 * activityLog L β - activityLog (2*L) γ) := by
  rw [defectLogZ_eq_vacuum_add_activity L hL, defectLogZ_eq_vacuum_add_activity (2*L) (by omega)]
  push_cast
  ring

/-- The canonical single-plaquette subtraction leaves an extensive positive
one-box residual at weak coupling. The lower bound is uniform in the side. -/
theorem activityLog_density_lower (L : ℕ) [NeZero L] (hL : 2 ≤ L) {β : ℝ} (hβ : 1 ≤ β) :
    (L : ℝ)^4 * ((9/2) * Real.log β - rootEntropyConstant) < activityLog L β := by
  let y := ((9/2) * Real.log β - rootEntropyConstant) / 6
  have hk : rootEntropyConstant + 6 * Real.log (Real.exp y) ≤ (9/2) * Real.log β := by
    rw [Real.log_exp]
    unfold y
    linarith
  have hp := activity_one_large (Real.exp y) (Real.exp_pos _) hβ hk L hL
  have he := Real.log_lt_log (pow_pos (Real.exp_pos y) _) hp
  rw [Real.log_pow, Real.log_exp] at he
  unfold activityLog
  convert he using 1
  push_cast
  unfold y
  ring

/-- Along any weak-coupling schedule the one-box activity log diverges, including
when the spatial side varies with the cutoff. Its paired contrast can still
cancel. This excludes bounded one-box endpoint errors in this normalization. -/
theorem tendsto_activityLog_atTop {ι : Type*} {l : Filter ι} (L : ι → ℕ) [∀ i, NeZero (L i)]
    (hL : ∀ i, 2 ≤ L i) (β : ι → ℝ) (hβ : Tendsto β l atTop) :
    Tendsto (fun i => activityLog (L i) (β i)) l atTop := by
  apply Filter.tendsto_atTop.2
  intro R
  filter_upwards [hβ.eventually_ge_atTop (1:ℝ),
    (Real.tendsto_log_atTop.comp hβ).eventually_ge_atTop ((2/9)*(max R 0 + rootEntropyConstant))]
    with i hb hi
  change (2/9)*(max R 0 + rootEntropyConstant) ≤ Real.log (β i) at hi
  have hy : max R 0 ≤ (9/2:ℝ)*Real.log (β i) - rootEntropyConstant := by linarith
  have hn : (1:ℝ) ≤ L i := by exact_mod_cast (show 1 ≤ L i by have := hL i; omega)
  have hn' : (1:ℝ) ≤ (L i : ℝ)^4 := one_le_pow₀ hn
  exact (le_max_left R 0).trans (((le_mul_of_one_le_left (le_max_right R 0) hn').trans
    (mul_le_mul_of_nonneg_left hy (by positivity))).trans (activityLog_density_lower _ (hL i) hb).le)

/-- The one-box endpoint difference eventually exceeds every fixed budget.
In particular this applies to any fixed physical side P with lattice sides
P times the cutoff denominators, as long as the sides are at least two. -/
theorem eventually_activityLog_endpoint_gt (L : ℕ → ℕ) [∀ i, NeZero (L i)]
    (hL : ∀ i, 2 ≤ L i)
    (β : ℕ → ℝ) (hβ : Tendsto β atTop atTop) (K : ℕ) (budget : ℝ) :
    ∀ᶠ N in atTop, K ≤ N ∧ budget < |activityLog (L N) (β N) - activityLog (L K) (β K)| := by
  have h := tendsto_activityLog_atTop L hL β hβ
  filter_upwards [eventually_ge_atTop K, h.eventually_gt_atTop
    (budget + activityLog (L K) (β K))] with N hN ht
  exact ⟨hN, (lt_sub_iff_add_lt.mpr ht).trans_le (le_abs_self _)⟩

#check @bare_pair_eq_vacuum_add_activity
#check @activityLog_density_lower
#check @tendsto_activityLog_atTop
#print axioms bare_pair_eq_vacuum_add_activity
#print axioms eventually_activityLog_endpoint_gt

end MathIR.YM.SU2WilsonCubeLocalCancellation

#print axioms MathIR.YM.SU2WilsonCubeLocalCancellation.cube_pressureCoeff_eq_doubled

#print axioms MathIR.YM.SU2WilsonCubeLocalCancellation.cubeDeficit_eq_activityOne

#print axioms MathIR.YM.SU2WilsonCubeLocalCancellation.eventually_activity_has_root_in_unit_disk
