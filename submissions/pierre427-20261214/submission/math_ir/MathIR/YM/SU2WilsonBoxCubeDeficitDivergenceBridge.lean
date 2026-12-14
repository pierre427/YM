/-
  MathIR/YM/SU2WilsonBoxCubeDeficitDivergenceBridge.lean
  -------------------------------------------------------
  Unconditional fixed-side large-coupling divergence of the 4D periodic `SU(2)` Wilson
  cube deficit (`∀ L : ℕ, 2 ≤ L → Tendsto (cubeDeficit L) atTop atTop`), discharging
  `NovemberBridge.WilsonCubeSeedFixedSide.FixedSideDivergence`.

  Proof architecture (exact all-links 4D `SU(2)` Wilson partition `Z(L^4, β)` for `L ≥ 2`, `β ≥ 1`):
  1. Upper bound `Z_defect(L'^4, β) ≤ (8 / (π β √β))^(3 L'^4 - 3)` (`L' = 2L`): peel the `3 V' - 3`
     non-base links outward from the `(V' + 3)`-link base `S₀` via Fubini and bi-invariant Haar.
  2. Lower bound `Z_defect(L^4, β) ≥ c_L β^(-(9 L^4 - 3)/2)`: split maximal-tree gauge into the
     `4` root closing links `h_μ ∈ su2Ball ((1/2) β^(-1/4))` and `3 V - 3` shifted links in `su2Ball ((1/2) β^(-1/2))`.
  3. Divergence `cubeDeficit L β ≥ (39/2) log β - K_L`: bare plaquette terms cancel identically.
     `39/2` is a proved lower-bound coefficient, not the sharp one. A degree-of-freedom count
     (not Lean) gives the expected exact coefficient `45/2`: the upper bound in step 1 omits the
     `β^(-3)` from the six commutator-lifted harmonic modes that the lower bound includes. The
     leading fixed-box asymptotics are folklore (torus zero modes / torons: Coste et al.,
     Nucl. Phys. B262 (1985); extensive term: Chatterjee, arXiv:1602.01222).

  scope: "exploratory_research".
  what_it_does_not_establish:
  - Does NOT solve `YM-November-cube-seed-on-matched-run` (fixed physical side `a L ≤ ℓ`, `L → ∞`).
  - Does NOT establish the 4D continuum limit or 4D Yang-Mills mass gap.
-/

import MathIR.YM.SU2WilsonBoxPurity
import MathIR.YM.SU2WilsonKineticEntropy
import MathIR.YM.SU2PeriodicTorus4DFreeEnergyAndConditionalGapBridge

set_option autoImplicit false
set_option maxHeartbeats 400000

open scoped BigOperators ENNReal
open MeasureTheory Set Filter
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2WilsonFreeEnergy
open MathIR.YM.SU2SmallFieldHaarVolume
open MathIR.YM.SU2MaximalTreeAndExact2DWilson
open MathIR.YM.SU2GaugeFixedFreeEnergy
open MathIR.YM.SU2PeriodicTorus4D
open MathIR.YM.SU2PeriodicTorus4DReflectionPositivity
open MathIR.YM.SU2PeriodicTorus4DFreeEnergyAndConditionalGap
open MathIR.YM.SU2WilsonKineticEntropy
open MathIR.YM.SU2WilsonConjugatedGroundSmallCoupling
open MathIR.YM.SU2WilsonBoxPurity

namespace MathIR.YM.SU2WilsonBoxCubeDeficitDivergence

noncomputable section

-- ============================================================================
-- Section 1: Single-Plaquette Bound & Generic Fubini Peeling
-- ============================================================================

private lemma integral_exp_neg_defect_le {β : ℝ} (hβ : 0 < β) :
    ∫ u : SU2, Real.exp (-β * (1 - halfTr u)) ∂canonicalHaarSU2 ≤
      8 / (Real.pi * (β * Real.sqrt β)) := by
  have htr : ∀ U : SU2Mat,
      halfTr (MathIR.YM.CanonicalSU2Wilson.su2MatHomeomorphQuatSU2 U) = halfReTr U := by
    intro U; rw [halfReTr_eq_coord0]; rfl
  have hcont : Continuous (fun u : SU2 => Real.exp (-β * (1 - halfTr u))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_halfTr))
  have hmap : (∫ u : SU2, Real.exp (-β * (1 - halfTr u)) ∂canonicalHaarSU2) =
      ∫ U : SU2Mat, Real.exp (-β * (1 - halfReTr U)) ∂su2Haar := by
    conv_lhs => rw [← MathIR.YM.CanonicalSU2Wilson.su2Haar_map_toQuatSU2_eq_canonicalHaarSU2]
    rw [integral_map
      MathIR.YM.CanonicalSU2Wilson.su2MatHomeomorphQuatSU2.continuous.measurable.aemeasurable
      hcont.measurable.aestronglyMeasurable]
    simp_rw [htr]
  have hfact : (fun U : SU2Mat => Real.exp (-β * (1 - halfReTr U))) =
      fun U : SU2Mat => Real.exp (-β) * Real.exp (β * halfReTr U) := by
    funext U; rw [← Real.exp_add]; congr 1; ring
  rw [hmap, hfact, integral_const_mul]
  exact defectKineticLinkZ_le_inverse_beta_sqrt β hβ

private lemma integral_exp_neg_defect_mul_conj {a b : SU2} {β : ℝ} (hβ : 0 < β) :
    ∫ u : SU2, Real.exp (-β * (1 - halfTr (a * u * b))) ∂canonicalHaarSU2 ≤
      8 / (Real.pi * (β * Real.sqrt β)) := by
  have hf_cont : Continuous (fun u : SU2 => Real.exp (-β * (1 - halfTr u))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_halfTr))
  have hm_r := measurePreserving_mul_right canonicalHaarSU2 b
  have hm_l := measurePreserving_mul_left canonicalHaarSU2 a
  have heq : (∫ u : SU2, Real.exp (-β * (1 - halfTr (a * u * b))) ∂canonicalHaarSU2) =
      ∫ u : SU2, Real.exp (-β * (1 - halfTr u)) ∂canonicalHaarSU2 := by
    calc (∫ u : SU2, Real.exp (-β * (1 - halfTr (a * u * b))) ∂canonicalHaarSU2)
        = ∫ u : SU2, Real.exp (-β * (1 - halfTr ((a * u) * b))) ∂canonicalHaarSU2 := by
          simp only [mul_assoc]
      _ = ∫ u : SU2, Real.exp (-β * (1 - halfTr (u * b))) ∂canonicalHaarSU2 := by
          conv_rhs => rw [← hm_l.map_eq]
          exact (integral_map hm_l.measurable.aemeasurable
            (hf_cont.comp (continuous_mul_const b)).measurable.aestronglyMeasurable).symm
      _ = ∫ u : SU2, Real.exp (-β * (1 - halfTr u)) ∂canonicalHaarSU2 := by
          conv_rhs => rw [← hm_r.map_eq]
          exact (integral_map hm_r.measurable.aemeasurable
            hf_cont.measurable.aestronglyMeasurable).symm
  rw [heq]; exact integral_exp_neg_defect_le hβ

private lemma integral_exp_neg_defect_mul_inv_conj {a b : SU2} {β : ℝ} (hβ : 0 < β) :
    ∫ u : SU2, Real.exp (-β * (1 - halfTr (a * u⁻¹ * b))) ∂canonicalHaarSU2 ≤
      8 / (Real.pi * (β * Real.sqrt β)) := by
  have hf_cont : Continuous (fun u : SU2 => Real.exp (-β * (1 - halfTr (a * u * b)))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
      (continuous_halfTr.comp ((continuous_const_mul a).mul_const b))))
  have heq : (∫ u : SU2, Real.exp (-β * (1 - halfTr (a * u⁻¹ * b))) ∂canonicalHaarSU2) =
      ∫ u : SU2, Real.exp (-β * (1 - halfTr (a * u * b))) ∂canonicalHaarSU2 := by
    conv_rhs => rw [← measurePreserving_inv_canonicalHaarSU2.map_eq]
    exact (integral_map measurePreserving_inv_canonicalHaarSU2.measurable.aemeasurable
      hf_cont.measurable.aestronglyMeasurable).symm
  rw [heq]; exact integral_exp_neg_defect_mul_conj hβ

private lemma integral_plaqWeight_updateLink_le
    (Λ : FiniteLattice) (p : Fin Λ.P) (k : Fin 4)
    (hinj : Function.Injective (Λ.plaqEdges p))
    (hs0 : Λ.plaqSigns p 0 = true) (hs1 : Λ.plaqSigns p 1 = true)
    (hs2 : Λ.plaqSigns p 2 = false) (hs3 : Λ.plaqSigns p 3 = false)
    (V : {e' : Fin Λ.E // e' ≠ Λ.plaqEdges p k} → SU2) {β : ℝ} (hβ : 0 < β) :
    ∫ u : SU2,
        Real.exp (-β * (1 - halfTr (plaqHolonomy Λ (updateLink (Λ.plaqEdges p k) u V) p)))
        ∂canonicalHaarSU2 ≤
      8 / (Real.pi * (β * Real.sqrt β)) := by
  have hhol (u : SU2) :
      plaqHolonomy Λ (updateLink (Λ.plaqEdges p k) u V) p =
        updateLink (Λ.plaqEdges p k) u V (Λ.plaqEdges p 0) *
          updateLink (Λ.plaqEdges p k) u V (Λ.plaqEdges p 1) *
          (updateLink (Λ.plaqEdges p k) u V (Λ.plaqEdges p 2))⁻¹ *
          (updateLink (Λ.plaqEdges p k) u V (Λ.plaqEdges p 3))⁻¹ := by
    simp only [plaqHolonomy, orientedLink, hs0, hs1, hs2, hs3, ↓reduceIte, Bool.false_eq_true]
  simp_rw [hhol]
  have hne : ∀ {i j : Fin 4}, i ≠ j → Λ.plaqEdges p i ≠ Λ.plaqEdges p j := fun h => hinj.ne h
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · have h01 := hne (by decide : (1 : Fin 4) ≠ 0); have h02 := hne (by decide : (2 : Fin 4) ≠ 0)
    have h03 := hne (by decide : (3 : Fin 4) ≠ 0)
    simpa [updateLink, h01, h02, h03, mul_assoc] using integral_exp_neg_defect_mul_conj
      (a := 1) (b := V ⟨Λ.plaqEdges p 1, h01⟩ * (V ⟨Λ.plaqEdges p 2, h02⟩)⁻¹ * (V ⟨Λ.plaqEdges p 3, h03⟩)⁻¹) hβ
  · have h10 := hne (by decide : (0 : Fin 4) ≠ 1); have h12 := hne (by decide : (2 : Fin 4) ≠ 1)
    have h13 := hne (by decide : (3 : Fin 4) ≠ 1)
    simpa [updateLink, h10, h12, h13, mul_assoc] using integral_exp_neg_defect_mul_conj
      (a := V ⟨Λ.plaqEdges p 0, h10⟩) (b := (V ⟨Λ.plaqEdges p 2, h12⟩)⁻¹ * (V ⟨Λ.plaqEdges p 3, h13⟩)⁻¹) hβ
  · have h20 := hne (by decide : (0 : Fin 4) ≠ 2); have h21 := hne (by decide : (1 : Fin 4) ≠ 2)
    have h23 := hne (by decide : (3 : Fin 4) ≠ 2)
    simpa [updateLink, h20, h21, h23, mul_assoc] using integral_exp_neg_defect_mul_inv_conj
      (a := V ⟨Λ.plaqEdges p 0, h20⟩ * V ⟨Λ.plaqEdges p 1, h21⟩) (b := (V ⟨Λ.plaqEdges p 3, h23⟩)⁻¹) hβ
  · have h30 := hne (by decide : (0 : Fin 4) ≠ 3); have h31 := hne (by decide : (1 : Fin 4) ≠ 3)
    have h32 := hne (by decide : (2 : Fin 4) ≠ 3)
    simpa [updateLink, h30, h31, h32, mul_assoc] using integral_exp_neg_defect_mul_inv_conj
      (a := V ⟨Λ.plaqEdges p 0, h30⟩ * V ⟨Λ.plaqEdges p 1, h31⟩ * (V ⟨Λ.plaqEdges p 2, h32⟩)⁻¹) (b := 1) hβ

private def plaqProdDefect (Λ : FiniteLattice) (β : ℝ) (S : Finset (Fin Λ.P))
    (U : GaugeConfig Λ.E) : ℝ :=
  ∏ p ∈ S, Real.exp (-β * (1 - halfTr (plaqHolonomy Λ U p)))

private lemma continuous_plaqProdDefect (Λ : FiniteLattice) (β : ℝ) (S : Finset (Fin Λ.P)) :
    Continuous (plaqProdDefect Λ β S) :=
  continuous_finsetProd S fun p _ =>
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
      (continuous_halfTr.comp (continuous_plaqHolonomy Λ p))))

private lemma plaqProdDefect_nonneg (Λ : FiniteLattice) (β : ℝ) (S : Finset (Fin Λ.P))
    (U : GaugeConfig Λ.E) : 0 ≤ plaqProdDefect Λ β S U :=
  Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le

private lemma plaqProdDefect_le_of_subset (Λ : FiniteLattice) {β : ℝ} (hβ : 0 ≤ β)
    {S₁ S₂ : Finset (Fin Λ.P)} (hsub : S₁ ⊆ S₂) (U : GaugeConfig Λ.E) :
    plaqProdDefect Λ β S₂ U ≤ plaqProdDefect Λ β S₁ U := by
  unfold plaqProdDefect; rw [← Finset.prod_sdiff hsub]
  refine mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) ?_
  refine Finset.prod_le_one (fun _ _ => (Real.exp_pos _).le) fun p _ => ?_
  rw [Real.exp_le_one_iff]
  nlinarith [sub_nonneg.mpr (halfTr_mem_Icc (plaqHolonomy Λ U p)).2]

private lemma smallFieldZ_eq_integral_plaqProdDefect (β : ℝ) (Λ : FiniteLattice)
    (μ : Measure (GaugeConfig Λ.E)) :
    smallFieldZ β Λ μ = ∫ U, plaqProdDefect Λ β Finset.univ U ∂μ := by
  unfold smallFieldZ plaqProdDefect wilsonDefect
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only; rw [Finset.mul_sum, Real.exp_sum]

private lemma plaqHolonomy_updateLink_of_disjoint (Λ : FiniteLattice)
    {q : Fin Λ.P} {e : Fin Λ.E} (hdisj : ∀ j : Fin 4, Λ.plaqEdges q j ≠ e)
    (u v : SU2) (V : {e' : Fin Λ.E // e' ≠ e} → SU2) :
    plaqHolonomy Λ (updateLink e u V) q = plaqHolonomy Λ (updateLink e v V) q := by
  unfold plaqHolonomy; simp [orientedLink, updateLink, hdisj 0, hdisj 1, hdisj 2, hdisj 3]

private lemma peel_one_plaquette (Λ : FiniteLattice) {β : ℝ} (hβ : 0 < β)
    (hs : ∀ (p : Fin Λ.P) (j : Fin 4), Λ.plaqSigns p j = ![true, true, false, false] j)
    (hinj : ∀ p : Fin Λ.P, Function.Injective (Λ.plaqEdges p))
    (S : Finset (Fin Λ.P)) (p : Fin Λ.P) (hp : p ∈ S) (k : Fin 4)
    (hdisj : ∀ q ∈ S.erase p, ∀ j : Fin 4, Λ.plaqEdges q j ≠ Λ.plaqEdges p k) :
    ∫ U, plaqProdDefect Λ β S U ∂(prodHaarMeasure Λ.E canonicalHaarSU2) ≤
      (8 / (Real.pi * (β * Real.sqrt β))) *
        ∫ U, plaqProdDefect Λ β (S.erase p) U ∂(prodHaarMeasure Λ.E canonicalHaarSU2) := by
  let e := Λ.plaqEdges p k; let μ := prodHaarMeasure Λ.E canonicalHaarSU2
  let μRem : Measure ({e' : Fin Λ.E // e' ≠ e} → SU2) := Measure.pi (fun _ => canonicalHaarSU2)
  haveI : IsProbabilityMeasure μRem := by unfold μRem; infer_instance
  let ins : SU2 × ({e' : Fin Λ.E // e' ≠ e} → SU2) → GaugeConfig Λ.E :=
    fun pr => updateLink e pr.1 pr.2
  have hmp : MeasurePreserving ins (canonicalHaarSU2.prod μRem) μ :=
    measurePreserving_updateLink e canonicalHaarSU2
  have hmap (T : Finset (Fin Λ.P)) : (∫ U, plaqProdDefect Λ β T U ∂μ) =
      ∫ V : {e' : Fin Λ.E // e' ≠ e} → SU2, (∫ u : SU2, plaqProdDefect Λ β T (updateLink e u V) ∂canonicalHaarSU2) ∂μRem := by
    have h1 : (∫ U, plaqProdDefect Λ β T U ∂μ) = ∫ pr : SU2 × ({e' : Fin Λ.E // e' ≠ e} → SU2),
        plaqProdDefect Λ β T (ins pr) ∂(canonicalHaarSU2.prod μRem) := by
      conv_lhs => rw [← hmp.map_eq]
      exact integral_map hmp.measurable.aemeasurable (continuous_plaqProdDefect Λ β T).measurable.aestronglyMeasurable
    rw [h1]
    exact integral_prod_symm (fun pr : SU2 × ({e' : Fin Λ.E // e' ≠ e} → SU2) => plaqProdDefect Λ β T (updateLink e pr.1 pr.2))
      (((continuous_plaqProdDefect Λ β T).comp (continuous_updateLink e)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  have hrhs (V : {e' : Fin Λ.E // e' ≠ e} → SU2) :
      (∫ u : SU2, plaqProdDefect Λ β (S.erase p) (updateLink e u V) ∂canonicalHaarSU2) =
        plaqProdDefect Λ β (S.erase p) (updateLink e 1 V) := by
    have hconst (u : SU2) : plaqProdDefect Λ β (S.erase p) (updateLink e u V) =
        plaqProdDefect Λ β (S.erase p) (updateLink e 1 V) :=
      Finset.prod_congr rfl fun q hq => by rw [plaqHolonomy_updateLink_of_disjoint Λ (hdisj q hq) u 1 V]
    simp_rw [hconst, integral_const, probReal_univ, one_smul]
  rw [hmap S, hmap (S.erase p)]; simp_rw [hrhs]; rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => integral_nonneg fun _ => plaqProdDefect_nonneg Λ β S _)
    (((continuous_plaqProdDefect Λ β (S.erase p)).comp ?_).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) |>.const_mul _) ?_
  · refine continuous_pi fun e' => ?_
    by_cases h : e' = e
    · subst h; simp only [updateLink, ↓reduceDIte]; exact continuous_const
    · simp only [updateLink, h, ↓reduceDIte]; exact continuous_apply _
  · refine Eventually.of_forall fun V => ?_
    have hsplit (u : SU2) : plaqProdDefect Λ β S (updateLink e u V) =
        Real.exp (-β * (1 - halfTr (plaqHolonomy Λ (updateLink e u V) p))) *
          plaqProdDefect Λ β (S.erase p) (updateLink e 1 V) := by
      unfold plaqProdDefect; rw [← Finset.mul_prod_erase S _ hp]; congr 1
      exact Finset.prod_congr rfl fun q hq => by rw [plaqHolonomy_updateLink_of_disjoint Λ (hdisj q hq) u 1 V]
    simp_rw [hsplit, integral_mul_const]
    exact mul_le_mul_of_nonneg_right
      (integral_plaqWeight_updateLink_le Λ p k (hinj p) (hs p 0) (hs p 1) (hs p 2) (hs p 3) V hβ)
      (plaqProdDefect_nonneg Λ β (S.erase p) _)

-- ============================================================================
-- Section 2: Explicit `3V - 3` Peeling Order & Rectangular Upper Bound
-- ============================================================================

private def decFin {n : ℕ} (i : Fin n) : Fin n := ⟨i.val - 1, by omega⟩

private lemma incFin_decFin {n : ℕ} {i : Fin n} (hi : 0 < i.val) : incFin (decFin i) = i := by
  ext; simp only [incFin, decFin]
  have : i.val - 1 + 1 = i.val := by omega
  rw [this, Nat.mod_eq_of_lt i.isLt]

private def isRootEdge (A0 A1 A2 A3 : ℕ) (x : TorusVert A0 A1 A2 A3) : Fin 4 → Bool
  | ⟨0, _⟩ => decide (x.1.val + 1 = A0 ∧ x.2.1.val = 0 ∧ x.2.2.1.val = 0 ∧ x.2.2.2.val = 0)
  | ⟨1, _⟩ => decide (x.1.val = 0 ∧ x.2.1.val + 1 = A1 ∧ x.2.2.1.val = 0 ∧ x.2.2.2.val = 0)
  | ⟨2, _⟩ => decide (x.1.val = 0 ∧ x.2.1.val = 0 ∧ x.2.2.1.val + 1 = A2 ∧ x.2.2.2.val = 0)
  | ⟨3, _⟩ => decide (x.1.val = 0 ∧ x.2.1.val = 0 ∧ x.2.2.1.val = 0 ∧ x.2.2.2.val + 1 = A3)

private def isBaseEdge (A0 A1 A2 A3 : ℕ) (x : TorusVert A0 A1 A2 A3) (μ : Fin 4) : Bool :=
  isTreeEdge x μ || isRootEdge A0 A1 A2 A3 x μ

private def isRootFin (A0 A1 A2 A3 : ℕ) (e : Fin (4 * (A0 * A1 * A2 * A3))) : Prop :=
  let em := (torusEdgeEquiv A0 A1 A2 A3).symm e; isRootEdge A0 A1 A2 A3 em.1 em.2 = true

private instance decidablePred_isRootFin (A0 A1 A2 A3 : ℕ) : DecidablePred (isRootFin A0 A1 A2 A3) := fun _ => by
  unfold isRootFin; infer_instance

private def isBaseFin (A0 A1 A2 A3 : ℕ) (e : Fin (4 * (A0 * A1 * A2 * A3))) : Prop :=
  let em := (torusEdgeEquiv A0 A1 A2 A3).symm e; isBaseEdge A0 A1 A2 A3 em.1 em.2 = true

private instance decidablePred_isBaseFin (A0 A1 A2 A3 : ℕ) : DecidablePred (isBaseFin A0 A1 A2 A3) := fun _ => by
  unfold isBaseFin; infer_instance

private def rootVertOfDir (A0 A1 A2 A3 : ℕ) (hA0 : 2 ≤ A0) (hA1 : 2 ≤ A1) (hA2 : 2 ≤ A2) (hA3 : 2 ≤ A3) : Fin 4 → TorusVert A0 A1 A2 A3
  | ⟨0, _⟩ => (⟨A0 - 1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
  | ⟨1, _⟩ => (⟨0, by omega⟩, ⟨A1 - 1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
  | ⟨2, _⟩ => (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨A2 - 1, by omega⟩, ⟨0, by omega⟩)
  | ⟨3, _⟩ => (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨A3 - 1, by omega⟩)

private def rootEdgeFin (A0 A1 A2 A3 : ℕ) (hA0 : 2 ≤ A0) (hA1 : 2 ≤ A1) (hA2 : 2 ≤ A2) (hA3 : 2 ≤ A3) (μ : Fin 4) : Fin (4 * (A0 * A1 * A2 * A3)) :=
  torusEdgeEquiv A0 A1 A2 A3 (rootVertOfDir A0 A1 A2 A3 hA0 hA1 hA2 hA3 μ, μ)

private lemma isRootEdge_iff {A0 A1 A2 A3 : ℕ} (hA0 : 2 ≤ A0) (hA1 : 2 ≤ A1) (hA2 : 2 ≤ A2) (hA3 : 2 ≤ A3) (x : TorusVert A0 A1 A2 A3) (μ : Fin 4) :
    isRootEdge A0 A1 A2 A3 x μ = true ↔ x = rootVertOfDir A0 A1 A2 A3 hA0 hA1 hA2 hA3 μ := by
  fin_cases μ <;>
    simp only [isRootEdge, decide_eq_true_eq, rootVertOfDir, Prod.ext_iff, Fin.ext_iff] <;> omega

private lemma isRootFin_rootEdgeFin (A0 A1 A2 A3 : ℕ) (hA0 : 2 ≤ A0) (hA1 : 2 ≤ A1) (hA2 : 2 ≤ A2) (hA3 : 2 ≤ A3) (μ : Fin 4) :
    isRootFin A0 A1 A2 A3 (rootEdgeFin A0 A1 A2 A3 hA0 hA1 hA2 hA3 μ) := by
  simp only [isRootFin, rootEdgeFin, Equiv.symm_apply_apply]
  exact (isRootEdge_iff hA0 hA1 hA2 hA3 _ _).mpr rfl

private lemma isRootFin_card (A0 A1 A2 A3 : ℕ) (hA0 : 2 ≤ A0) (hA1 : 2 ≤ A1) (hA2 : 2 ≤ A2) (hA3 : 2 ≤ A3) :
    (Finset.univ.filter (isRootFin A0 A1 A2 A3)).card = 4 := by
  let eBij : Fin 4 ≃ { e : Fin (4 * (A0 * A1 * A2 * A3)) // isRootFin A0 A1 A2 A3 e } :=
    { toFun := fun μ => ⟨rootEdgeFin A0 A1 A2 A3 hA0 hA1 hA2 hA3 μ, isRootFin_rootEdgeFin A0 A1 A2 A3 hA0 hA1 hA2 hA3 μ⟩
      invFun := fun e => ((torusEdgeEquiv A0 A1 A2 A3).symm e.1).2
      left_inv := fun μ => by simp [rootEdgeFin]
      right_inv := fun ⟨e, he⟩ => by
        apply Subtype.ext; apply (torusEdgeEquiv A0 A1 A2 A3).symm.injective
        have h1 := (isRootEdge_iff hA0 hA1 hA2 hA3 ((torusEdgeEquiv A0 A1 A2 A3).symm e).1
          ((torusEdgeEquiv A0 A1 A2 A3).symm e).2).mp he
        simp only [rootEdgeFin, Equiv.symm_apply_apply]
        exact Prod.ext h1.symm rfl }
  rw [show (Finset.univ.filter (isRootFin A0 A1 A2 A3)).card = Fintype.card { e // isRootFin A0 A1 A2 A3 e } from
      (Fintype.card_subtype _).symm, ← Fintype.card_congr eBij, Fintype.card_fin]

private lemma not_isTreeAndRoot {A0 A1 A2 A3 : ℕ} (e : Fin (4 * (A0 * A1 * A2 * A3))) :
    ¬ (isTreeFin A0 A1 A2 A3 e ∧ isRootFin A0 A1 A2 A3 e) := by
  rintro ⟨ht, hr⟩; have h := And.intro ht hr
  rcases hm : (torusEdgeEquiv A0 A1 A2 A3).symm e with ⟨x, μ⟩
  simp only [isTreeFin, isRootFin, hm] at h
  fin_cases μ <;> simp only [isTreeEdge, isRootEdge, decide_eq_true_eq] at h <;> omega

private lemma nonBaseFin_card (A0 A1 A2 A3 : ℕ) (hA0 : 2 ≤ A0) (hA1 : 2 ≤ A1) (hA2 : 2 ≤ A2) (hA3 : 2 ≤ A3) :
    (Finset.univ.filter (fun e => ¬ isBaseFin A0 A1 A2 A3 e)).card = 3 * (A0 * A1 * A2 * A3) - 3 := by
  have hsplit : Finset.univ.filter (isBaseFin A0 A1 A2 A3) =
      Finset.univ.filter (isTreeFin A0 A1 A2 A3) ∪ Finset.univ.filter (isRootFin A0 A1 A2 A3) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      isBaseFin, isBaseEdge, Bool.or_eq_true, isTreeFin, isRootFin]
  have hdisj : Disjoint (Finset.univ.filter (isTreeFin A0 A1 A2 A3)) (Finset.univ.filter (isRootFin A0 A1 A2 A3)) :=
    Finset.disjoint_left.mpr fun e he1 he2 =>
      not_isTreeAndRoot e ⟨(Finset.mem_filter.mp he1).2, (Finset.mem_filter.mp he2).2⟩
  have hbase_card : (Finset.univ.filter (isBaseFin A0 A1 A2 A3)).card = A0 * A1 * A2 * A3 + 3 := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj, torusSpanningTree_card A0 A1 A2 A3 hA0 hA1 hA2 hA3,
      isRootFin_card A0 A1 A2 A3 hA0 hA1 hA2 hA3]
    have : 2 * 2 * 2 * 2 ≤ A0 * A1 * A2 * A3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hA0 hA1) hA2) hA3
    omega
  have hcomp := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := isBaseFin A0 A1 A2 A3)
  rw [Finset.card_univ, Fintype.card_fin, hbase_card] at hcomp; omega

-- Separate the peeling stages by the sum of the periods. Every coordinate
-- offset within a stage is smaller than this stride even for thin boxes.
private def peelLevelEdge {A0 A1 A2 A3 : ℕ} (x : TorusVert A0 A1 A2 A3) (μ : Fin 4) : ℕ :=
  if 0 < x.2.2.2.val ∧ μ.val < 3 then 10 * (A0 + A1 + A2 + A3) + x.2.2.2.val
  else if x.2.2.2.val = 0 ∧ 0 < x.2.2.1.val ∧ μ.val < 2 then 4 * (A0 + A1 + A2 + A3) + x.2.2.1.val
  else match μ with
    | ⟨0, _⟩ => x.2.1.val | ⟨1, _⟩ => (A0 + A1 + A2 + A3) + x.1.val
    | ⟨2, _⟩ => 6 * (A0 + A1 + A2 + A3) + x.1.val + x.2.1.val
    | ⟨3, _⟩ => 12 * (A0 + A1 + A2 + A3) + x.1.val + x.2.1.val + x.2.2.1.val

private def peelPlaqEdge {A0 A1 A2 A3 : ℕ} (x : TorusVert A0 A1 A2 A3) (μ : Fin 4) : TorusPlaq A0 A1 A2 A3 :=
  if 0 < x.2.2.2.val ∧ μ.val < 3 then
    ((x.1, x.2.1, x.2.2.1, decFin x.2.2.2), if μ = 0 then 2 else if μ = 1 then 4 else 5)
  else if x.2.2.2.val = 0 ∧ 0 < x.2.2.1.val ∧ μ.val < 2 then
    ((x.1, x.2.1, decFin x.2.2.1, x.2.2.2), if μ = 0 then 1 else 3)
  else match μ with
    | ⟨0, _⟩ => ((x.1, decFin x.2.1, x.2.2.1, x.2.2.2), 0)
    | ⟨1, _⟩ => ((decFin x.1, x.2.1, x.2.2.1, x.2.2.2), 0)
    | ⟨2, _⟩ => if 0 < x.1.val then ((decFin x.1, x.2.1, x.2.2.1, x.2.2.2), 1)
                else ((x.1, decFin x.2.1, x.2.2.1, x.2.2.2), 3)
    | ⟨3, _⟩ => if 0 < x.1.val then ((decFin x.1, x.2.1, x.2.2.1, x.2.2.2), 2)
                else if 0 < x.2.1.val then ((x.1, decFin x.2.1, x.2.2.1, x.2.2.2), 4)
                else ((x.1, x.2.1, decFin x.2.2.1, x.2.2.2), 5)

private def peelSlot {A0 A1 A2 A3 : ℕ} (x : TorusVert A0 A1 A2 A3) (μ : Fin 4) : Fin 4 :=
  if 0 < x.2.2.2.val ∧ μ.val < 3 then 2
  else if x.2.2.2.val = 0 ∧ 0 < x.2.2.1.val ∧ μ.val < 2 then 2
  else if μ = 0 then 2 else 1

private lemma peelPlaqEdge_mem {A0 A1 A2 A3 : ℕ} {x : TorusVert A0 A1 A2 A3} {μ : Fin 4}
    (hbase : isBaseEdge A0 A1 A2 A3 x μ = false) :
    torusPlaqEdge (peelPlaqEdge x μ) (peelSlot x μ) = (x, μ) := by
  fin_cases μ <;>
    simp only [isBaseEdge, isTreeEdge, isRootEdge, Bool.or_eq_false_iff,
      decide_eq_false_iff_not, not_and] at hbase <;>
    simp only [peelPlaqEdge, peelSlot]
  · by_cases h3 : 0 < x.2.2.2.val
    · simp [h3, torusPlaqEdge, plaqAxes, shiftAxis, incFin_decFin]
    · have h30 : x.2.2.2.val = 0 := by omega
      by_cases h2 : 0 < x.2.2.1.val
      · simp [h30, h2, torusPlaqEdge, plaqAxes, shiftAxis, incFin_decFin]
      · have h1pos : 0 < x.2.1.val := by
          by_contra hc; rcases lt_or_eq_of_le (Nat.lt_iff_add_one_le.mp x.1.isLt) with hlt | heq
          · exact hbase.1 hlt (by omega) (by omega) h30
          · exact hbase.2 heq (by omega) (by omega) h30
        simp [h30, h2, torusPlaqEdge, plaqAxes, shiftAxis, incFin_decFin h1pos]
  · by_cases h3 : 0 < x.2.2.2.val
    · simp [h3, torusPlaqEdge, plaqAxes, shiftAxis, incFin_decFin]
    · have h30 : x.2.2.2.val = 0 := by omega
      by_cases h2 : 0 < x.2.2.1.val
      · simp [h30, h2, torusPlaqEdge, plaqAxes, shiftAxis, incFin_decFin]
      · have h0pos : 0 < x.1.val := by
          have h1eq : x.2.1.val + 1 = A1 := by have := fun h => hbase.1 h (by omega) h30; omega
          by_contra hc; exact hbase.2 (by omega) h1eq (by omega) h30
        simp [h30, h2, torusPlaqEdge, plaqAxes, shiftAxis, incFin_decFin h0pos]
  · by_cases h3 : 0 < x.2.2.2.val
    · simp [h3, torusPlaqEdge, plaqAxes, shiftAxis, incFin_decFin]
    · have h30 : x.2.2.2.val = 0 := by omega
      have h2eq : x.2.2.1.val + 1 = A2 := by have := fun h => hbase.1 h h30; omega
      by_cases h0 : 0 < x.1.val
      · simp [h30, h0, torusPlaqEdge, plaqAxes, shiftAxis, incFin_decFin]
      · have h1pos : 0 < x.2.1.val := by
          by_contra hc; exact hbase.2 (by omega) (by omega) h2eq h30
        simp [h30, h0, torusPlaqEdge, plaqAxes, shiftAxis, incFin_decFin h1pos]
  · have h3eq : x.2.2.2.val + 1 = A3 := by have := hbase.1; omega
    by_cases h0 : 0 < x.1.val
    · simp [h0, torusPlaqEdge, plaqAxes, shiftAxis, incFin_decFin]
    · by_cases h1 : 0 < x.2.1.val
      · simp [h0, h1, torusPlaqEdge, plaqAxes, shiftAxis, incFin_decFin]
      · have h2pos : 0 < x.2.2.1.val := by
          by_contra hc; exact hbase.2 (by omega) (by omega) (by omega) h3eq
        simp [h0, h1, torusPlaqEdge, plaqAxes, shiftAxis, incFin_decFin h2pos]

set_option maxHeartbeats 1200000 in
private lemma peelPlaqEdge_other_lt {A0 A1 A2 A3 : ℕ} (hA0 : 2 ≤ A0) (hA1 : 2 ≤ A1) (hA2 : 2 ≤ A2) (hA3 : 2 ≤ A3) {x : TorusVert A0 A1 A2 A3} {μ : Fin 4}
    (hbase : isBaseEdge A0 A1 A2 A3 x μ = false) (k : Fin 4) :
    isBaseEdge A0 A1 A2 A3 (torusPlaqEdge (peelPlaqEdge x μ) k).1
      (torusPlaqEdge (peelPlaqEdge x μ) k).2 = true ∨
    torusPlaqEdge (peelPlaqEdge x μ) k = (x, μ) ∨
    peelLevelEdge (torusPlaqEdge (peelPlaqEdge x μ) k).1
      (torusPlaqEdge (peelPlaqEdge x μ) k).2 < peelLevelEdge x μ := by
  have hx0 := x.1.isLt; have hx1 := x.2.1.isLt; have hx2 := x.2.2.1.isLt; have hx3 := x.2.2.2.isLt
  rcases (by fin_cases μ <;> simp : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3) with rfl | rfl | rfl | rfl <;>
    simp only [isBaseEdge, isTreeEdge, isRootEdge, Bool.or_eq_false_iff,
      decide_eq_false_iff_not, not_and] at hbase
  · by_cases h3 : 0 < x.2.2.2.val
    · rw [show peelPlaqEdge x 0 = ((x.1, x.2.1, x.2.2.1, decFin x.2.2.2), 2) from by simp [peelPlaqEdge, h3]]
      fin_cases k <;> (simp only [torusPlaqEdge, plaqAxes, shiftAxis]; try rw [incFin_decFin h3]) <;>
        (simp [decFin, incFin, isBaseEdge, isTreeEdge, isRootEdge, peelLevelEdge]; try split_ifs) <;> omega
    · have h30 : x.2.2.2.val = 0 := by omega
      by_cases h2 : 0 < x.2.2.1.val
      · rw [show peelPlaqEdge x 0 = ((x.1, x.2.1, decFin x.2.2.1, x.2.2.2), 1) from by simp [peelPlaqEdge, h30, h2]]
        fin_cases k <;> (simp only [torusPlaqEdge, plaqAxes, shiftAxis]; try rw [incFin_decFin h2]) <;>
          (simp [decFin, incFin, isBaseEdge, isTreeEdge, isRootEdge, peelLevelEdge, h30]; try split_ifs) <;> omega
      · have h20 : x.2.2.1.val = 0 := by omega
        have h1pos : 0 < x.2.1.val := by
          by_contra hc; rcases lt_or_eq_of_le (Nat.lt_iff_add_one_le.mp hx0) with h | h
          · exact hbase.1 h (by omega) h20 h30
          · exact hbase.2 h (by omega) h20 h30
        rw [show peelPlaqEdge x 0 = ((x.1, decFin x.2.1, x.2.2.1, x.2.2.2), 0) from by simp [peelPlaqEdge, h30, h2]]
        fin_cases k <;> (simp only [torusPlaqEdge, plaqAxes, shiftAxis]; try rw [incFin_decFin h1pos]) <;>
          (simp [decFin, incFin, isBaseEdge, isTreeEdge, isRootEdge, peelLevelEdge, h30, h20]; try split_ifs) <;> omega
  · by_cases h3 : 0 < x.2.2.2.val
    · rw [show peelPlaqEdge x 1 = ((x.1, x.2.1, x.2.2.1, decFin x.2.2.2), 4) from by simp [peelPlaqEdge, h3]]
      fin_cases k <;> (simp only [torusPlaqEdge, plaqAxes, shiftAxis]; try rw [incFin_decFin h3]) <;>
        (simp [decFin, incFin, isBaseEdge, isTreeEdge, isRootEdge, peelLevelEdge]; try split_ifs) <;> omega
    · have h30 : x.2.2.2.val = 0 := by omega
      by_cases h2 : 0 < x.2.2.1.val
      · rw [show peelPlaqEdge x 1 = ((x.1, x.2.1, decFin x.2.2.1, x.2.2.2), 3) from by simp [peelPlaqEdge, h30, h2]]
        fin_cases k <;> (simp only [torusPlaqEdge, plaqAxes, shiftAxis]; try rw [incFin_decFin h2]) <;>
          (simp [decFin, incFin, isBaseEdge, isTreeEdge, isRootEdge, peelLevelEdge, h30]; try split_ifs) <;> omega
      · have h20 : x.2.2.1.val = 0 := by omega
        have h1eq : x.2.1.val + 1 = A1 := by have := fun h => hbase.1 h h20 h30; omega
        have h0pos : 0 < x.1.val := by by_contra hc; exact hbase.2 (by omega) h1eq h20 h30
        rw [show peelPlaqEdge x 1 = ((decFin x.1, x.2.1, x.2.2.1, x.2.2.2), 0) from by simp [peelPlaqEdge, h30, h2]]
        rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
          (simp only [torusPlaqEdge, plaqAxes, shiftAxis]; try rw [incFin_decFin h0pos]) <;>
          (simp [decFin, incFin, isBaseEdge, isTreeEdge, isRootEdge, peelLevelEdge, h30, h20, h1eq]; try split_ifs) <;> omega
  · by_cases h3 : 0 < x.2.2.2.val
    · rw [show peelPlaqEdge x 2 = ((x.1, x.2.1, x.2.2.1, decFin x.2.2.2), 5) from by simp [peelPlaqEdge, h3]]
      fin_cases k <;> (simp only [torusPlaqEdge, plaqAxes, shiftAxis]; try rw [incFin_decFin h3]) <;>
        (simp [decFin, incFin, isBaseEdge, isTreeEdge, isRootEdge, peelLevelEdge]; try split_ifs) <;> omega
    · have h30 : x.2.2.2.val = 0 := by omega
      have h2eq : x.2.2.1.val + 1 = A2 := by have := fun h => hbase.1 h h30; omega
      by_cases h0 : 0 < x.1.val
      · rw [show peelPlaqEdge x 2 = ((decFin x.1, x.2.1, x.2.2.1, x.2.2.2), 1) from by simp [peelPlaqEdge, h30, h0]]
        rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
          (simp only [torusPlaqEdge, plaqAxes, shiftAxis]; try rw [incFin_decFin h0]) <;>
          (simp [decFin, incFin, isBaseEdge, isTreeEdge, isRootEdge, peelLevelEdge, h30, h2eq]; try split_ifs) <;> omega
      · have h00 : x.1.val = 0 := by omega
        have h1pos : 0 < x.2.1.val := by by_contra hc; exact hbase.2 h00 (by omega) h2eq h30
        rw [show peelPlaqEdge x 2 = ((x.1, decFin x.2.1, x.2.2.1, x.2.2.2), 3) from by simp [peelPlaqEdge, h30, h0]]
        rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
          (simp only [torusPlaqEdge, plaqAxes, shiftAxis]; try rw [incFin_decFin h1pos]) <;>
          (simp [decFin, incFin, isBaseEdge, isTreeEdge, isRootEdge, peelLevelEdge, h30, h00, h2eq]; try split_ifs) <;> omega
  · have h3eq : x.2.2.2.val + 1 = A3 := by have := hbase.1; omega
    by_cases h0 : 0 < x.1.val
    · rw [show peelPlaqEdge x 3 = ((decFin x.1, x.2.1, x.2.2.1, x.2.2.2), 2) from by simp [peelPlaqEdge, h0]]
      rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
        (simp only [torusPlaqEdge, plaqAxes, shiftAxis]; try rw [incFin_decFin h0]) <;>
        (simp [decFin, incFin, isBaseEdge, isTreeEdge, isRootEdge, peelLevelEdge, h3eq]; try split_ifs) <;> omega
    · have h00 : x.1.val = 0 := by omega
      by_cases h1 : 0 < x.2.1.val
      · rw [show peelPlaqEdge x 3 = ((x.1, decFin x.2.1, x.2.2.1, x.2.2.2), 4) from by simp [peelPlaqEdge, h0, h1]]
        rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
          (simp only [torusPlaqEdge, plaqAxes, shiftAxis]; try rw [incFin_decFin h1]) <;>
          (simp [decFin, incFin, isBaseEdge, isTreeEdge, isRootEdge, peelLevelEdge, h00, h3eq]; try split_ifs) <;> omega
      · have h10 : x.2.1.val = 0 := by omega
        have h2pos : 0 < x.2.2.1.val := by by_contra hc; exact hbase.2 h00 h10 (by omega) h3eq
        rw [show peelPlaqEdge x 3 = ((x.1, x.2.1, decFin x.2.2.1, x.2.2.2), 5) from by simp [peelPlaqEdge, h0, h1]]
        rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
          (simp only [torusPlaqEdge, plaqAxes, shiftAxis]; try rw [incFin_decFin h2pos]) <;>
          (simp [decFin, incFin, isBaseEdge, isTreeEdge, isRootEdge, peelLevelEdge, h00, h10, h3eq]; try split_ifs) <;> omega

private def peelPlaqFin (A0 A1 A2 A3 : ℕ) (e : Fin (4 * (A0 * A1 * A2 * A3))) : Fin (6 * (A0 * A1 * A2 * A3)) :=
  let em := (torusEdgeEquiv A0 A1 A2 A3).symm e; torusPlaqEquiv A0 A1 A2 A3 (peelPlaqEdge em.1 em.2)

private def peelSlotFin (A0 A1 A2 A3 : ℕ) (e : Fin (4 * (A0 * A1 * A2 * A3))) : Fin 4 :=
  let em := (torusEdgeEquiv A0 A1 A2 A3).symm e; peelSlot em.1 em.2

private def peelLevelFin (A0 A1 A2 A3 : ℕ) (e : Fin (4 * (A0 * A1 * A2 * A3))) : ℕ :=
  let em := (torusEdgeEquiv A0 A1 A2 A3).symm e; peelLevelEdge em.1 em.2

private lemma peelPlaqFin_mem {A0 A1 A2 A3 : ℕ} (hA0 : 2 ≤ A0) (hA1 : 2 ≤ A1) (hA2 : 2 ≤ A2) (hA3 : 2 ≤ A3) {e : Fin (4 * (A0 * A1 * A2 * A3))}
    (hbase : ¬ isBaseFin A0 A1 A2 A3 e) :
    (periodicTorus4D A0 A1 A2 A3 hA0 hA1 hA2 hA3).plaqEdges (peelPlaqFin A0 A1 A2 A3 e) (peelSlotFin A0 A1 A2 A3 e) = e := by
  have hb := Bool.eq_false_iff.mpr hbase
  simp only [periodicTorus4D, peelPlaqFin, peelSlotFin, Equiv.symm_apply_apply]
  rw [peelPlaqEdge_mem hb, Equiv.apply_symm_apply]

private lemma peelPlaqFin_other_lt {A0 A1 A2 A3 : ℕ} (hA0 : 2 ≤ A0) (hA1 : 2 ≤ A1) (hA2 : 2 ≤ A2) (hA3 : 2 ≤ A3) {e : Fin (4 * (A0 * A1 * A2 * A3))}
    (hbase : ¬ isBaseFin A0 A1 A2 A3 e) (k : Fin 4) :
    isBaseFin A0 A1 A2 A3 ((periodicTorus4D A0 A1 A2 A3 hA0 hA1 hA2 hA3).plaqEdges (peelPlaqFin A0 A1 A2 A3 e) k) ∨
    (periodicTorus4D A0 A1 A2 A3 hA0 hA1 hA2 hA3).plaqEdges (peelPlaqFin A0 A1 A2 A3 e) k = e ∨
    peelLevelFin A0 A1 A2 A3 ((periodicTorus4D A0 A1 A2 A3 hA0 hA1 hA2 hA3).plaqEdges (peelPlaqFin A0 A1 A2 A3 e) k) <
      peelLevelFin A0 A1 A2 A3 e := by
  have hb := Bool.eq_false_iff.mpr hbase
  rcases peelPlaqEdge_other_lt hA0 hA1 hA2 hA3 hb k with h1 | h2 | h3
  · exact Or.inl (by simpa [periodicTorus4D, peelPlaqFin, isBaseFin] using h1)
  · exact Or.inr (Or.inl (by simp [periodicTorus4D, peelPlaqFin, h2]))
  · exact Or.inr (Or.inr (by simpa [periodicTorus4D, peelPlaqFin, peelLevelFin] using h3))

private lemma peelPlaqFin_injOn {A0 A1 A2 A3 : ℕ} (hA0 : 2 ≤ A0) (hA1 : 2 ≤ A1) (hA2 : 2 ≤ A2) (hA3 : 2 ≤ A3)
    {e₁ e₂ : Fin (4 * (A0 * A1 * A2 * A3))} (h1 : ¬ isBaseFin A0 A1 A2 A3 e₁) (h2 : ¬ isBaseFin A0 A1 A2 A3 e₂)
    (heq : peelPlaqFin A0 A1 A2 A3 e₁ = peelPlaqFin A0 A1 A2 A3 e₂) : e₁ = e₂ := by
  by_contra hne
  have hm1 : (periodicTorus4D A0 A1 A2 A3 hA0 hA1 hA2 hA3).plaqEdges (peelPlaqFin A0 A1 A2 A3 e₂) (peelSlotFin A0 A1 A2 A3 e₁) = e₁ := by
    rw [← heq]; exact peelPlaqFin_mem hA0 hA1 hA2 hA3 h1
  have hm2 : (periodicTorus4D A0 A1 A2 A3 hA0 hA1 hA2 hA3).plaqEdges (peelPlaqFin A0 A1 A2 A3 e₁) (peelSlotFin A0 A1 A2 A3 e₂) = e₂ := by
    rw [heq]; exact peelPlaqFin_mem hA0 hA1 hA2 hA3 h2
  have hl1 : peelLevelFin A0 A1 A2 A3 e₁ < peelLevelFin A0 A1 A2 A3 e₂ := by
    rcases (hm1 ▸ peelPlaqFin_other_lt hA0 hA1 hA2 hA3 h2 (peelSlotFin A0 A1 A2 A3 e₁)) with hb | rfl | hl
    · exact absurd hb h1
    · exact absurd rfl hne
    · exact hl
  have hl2 : peelLevelFin A0 A1 A2 A3 e₂ < peelLevelFin A0 A1 A2 A3 e₁ := by
    rcases (hm2 ▸ peelPlaqFin_other_lt hA0 hA1 hA2 hA3 h1 (peelSlotFin A0 A1 A2 A3 e₂)) with hb | h21 | hl
    · exact absurd hb h2
    · exact absurd h21.symm hne
    · exact hl
  omega

private lemma peel_finset_le {A0 A1 A2 A3 : ℕ} (hA0 : 2 ≤ A0) (hA1 : 2 ≤ A1) (hA2 : 2 ≤ A2) (hA3 : 2 ≤ A3) {β : ℝ} (hβ : 0 < β) :
    ∀ (n : ℕ) (A : Finset (Fin (4 * (A0 * A1 * A2 * A3)))), A.card = n → (∀ e ∈ A, ¬ isBaseFin A0 A1 A2 A3 e) →
      ∫ U, plaqProdDefect (periodicTorus4D A0 A1 A2 A3 hA0 hA1 hA2 hA3) β (A.image (peelPlaqFin A0 A1 A2 A3)) U
        ∂(prodHaarMeasure (periodicTorus4D A0 A1 A2 A3 hA0 hA1 hA2 hA3).E canonicalHaarSU2) ≤
        (8 / (Real.pi * (β * Real.sqrt β))) ^ n := by
  intro n; induction n with
  | zero =>
    intro A hcard _; have hA := Finset.card_eq_zero.mp hcard; subst hA
    simp only [Finset.image_empty, plaqProdDefect, Finset.prod_empty, pow_zero,
      integral_const, smul_eq_mul, mul_one, measureReal_def, measure_univ, ENNReal.toReal_one, le_refl]
  | succ n ih =>
    intro A hcard hnonbase
    let Λ := periodicTorus4D A0 A1 A2 A3 hA0 hA1 hA2 hA3
    obtain ⟨e, he, hmax⟩ := Finset.exists_max_image A (peelLevelFin A0 A1 A2 A3) (Finset.card_pos.mp (by omega))
    let p : Fin Λ.P := peelPlaqFin A0 A1 A2 A3 e; let k := peelSlotFin A0 A1 A2 A3 e
    have hep : Λ.plaqEdges p k = e := peelPlaqFin_mem hA0 hA1 hA2 hA3 (hnonbase e he)
    let S : Finset (Fin Λ.P) := A.image (peelPlaqFin A0 A1 A2 A3)
    have hS_erase : S.erase p = (A.erase e).image (peelPlaqFin A0 A1 A2 A3) := by
      ext q; constructor
      · intro hq; rcases Finset.mem_erase.mp hq with ⟨hne_p, hmem⟩
        rcases Finset.mem_image.mp hmem with ⟨e', he', rfl⟩
        exact Finset.mem_image.mpr ⟨e', Finset.mem_erase.mpr ⟨fun hee => hne_p (congrArg _ hee), he'⟩, rfl⟩
      · intro hq; rcases Finset.mem_image.mp hq with ⟨e', he', rfl⟩
        rcases Finset.mem_erase.mp he' with ⟨hne, he'A⟩
        exact Finset.mem_erase.mpr ⟨fun heq => hne (peelPlaqFin_injOn hA0 hA1 hA2 hA3 (hnonbase e' he'A) (hnonbase e he) heq),
          Finset.mem_image_of_mem _ he'A⟩
    have hdisj : ∀ q ∈ S.erase p, ∀ j : Fin 4, Λ.plaqEdges q j ≠ Λ.plaqEdges p k := by
      intro q hq j heq; rw [hS_erase] at hq; rcases Finset.mem_image.mp hq with ⟨e', he', rfl⟩
      obtain ⟨hne, he'A⟩ := Finset.mem_erase.mp he'
      have ho := peelPlaqFin_other_lt hA0 hA1 hA2 hA3 (hnonbase e' he'A) j; rw [hep] at heq; rw [heq] at ho
      rcases ho with hb | rfl | hl
      · exact hnonbase e he hb
      · exact hne rfl
      · exact absurd hl (not_lt.mpr (hmax e' he'A))
    have hpeel := peel_one_plaquette Λ hβ (fun _ j => by fin_cases j <;> rfl)
      (fun q => (torusEdgeEquiv A0 A1 A2 A3).injective.comp (torusPlaqEdge_injective hA0 hA1 hA2 hA3 _))
      S p (Finset.mem_image_of_mem _ he) k hdisj
    rw [hS_erase] at hpeel
    have hih := ih (A.erase e) (by rw [Finset.card_erase_of_mem he, hcard]; simp)
      (fun e' he' => hnonbase e' (Finset.mem_of_mem_erase he'))
    calc _ ≤ (8 / (Real.pi * (β * Real.sqrt β))) *
              ∫ U, plaqProdDefect Λ β ((A.erase e).image (peelPlaqFin A0 A1 A2 A3)) U
                ∂(prodHaarMeasure Λ.E canonicalHaarSU2) := hpeel
      _ ≤ (8 / (Real.pi * (β * Real.sqrt β))) * (8 / (Real.pi * (β * Real.sqrt β))) ^ n :=
            mul_le_mul_of_nonneg_left hih (by positivity)
      _ = (8 / (Real.pi * (β * Real.sqrt β))) ^ (n + 1) := by rw [← pow_succ']

/-- Rectangular Wilson peeling leaves V−1 tree links and four root closing
links, so the upper bound uses exactly 3V−3 Haar factors. -/
theorem rectangular_smallFieldZ_le (A0 A1 A2 A3 : ℕ) (hA0 : 2 ≤ A0) (hA1 : 2 ≤ A1) (hA2 : 2 ≤ A2) (hA3 : 2 ≤ A3) {β : ℝ} (hβ : 0 < β) :
    let Λ := periodicTorus4D A0 A1 A2 A3 hA0 hA1 hA2 hA3
    smallFieldZ β Λ (prodHaarMeasure Λ.E canonicalHaarSU2) ≤
      (8 / (Real.pi * (β * Real.sqrt β))) ^ (3 * (A0 * A1 * A2 * A3) - 3) := by
  intro Λ; let μ := prodHaarMeasure Λ.E canonicalHaarSU2
  let A₀ := Finset.univ.filter (fun e : Fin (4 * (A0 * A1 * A2 * A3)) => ¬ isBaseFin A0 A1 A2 A3 e)
  have h1 : smallFieldZ β Λ μ ≤ ∫ U, plaqProdDefect Λ β (A₀.image (peelPlaqFin A0 A1 A2 A3)) U ∂μ := by
    rw [smallFieldZ_eq_integral_plaqProdDefect]
    exact integral_mono_of_nonneg
      (Eventually.of_forall fun U => plaqProdDefect_nonneg Λ β _ U)
      ((continuous_plaqProdDefect Λ β _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall fun U => plaqProdDefect_le_of_subset Λ hβ.le (Finset.subset_univ _) U)
  exact h1.trans (peel_finset_le hA0 hA1 hA2 hA3 hβ (3 * (A0 * A1 * A2 * A3) - 3) A₀ (nonBaseFin_card A0 A1 A2 A3 hA0 hA1 hA2 hA3)
    (fun e he => (Finset.mem_filter.mp he).2))

theorem periodicTorus4D_smallFieldZ_le (L : ℕ) (hL : 2 ≤ L) {β : ℝ} (hβ : 0 < β) :
    let Λ := periodicTorus4D L L L L hL hL hL hL
    smallFieldZ β Λ (prodHaarMeasure Λ.E canonicalHaarSU2) ≤
      (8 / (Real.pi * (β * Real.sqrt β))) ^ (3 * (L * L * L * L) - 3) :=
  rectangular_smallFieldZ_le L L L L hL hL hL hL hβ

-- ============================================================================
-- Section 3: Commutator Plaquette Estimate & Sharp Lower Bound on `Z(L^4, β)`
-- ============================================================================

private lemma su2_norm_conj_sub_one (h w : SU2) :
    ‖(h * w * h⁻¹).val - 1‖ = ‖w.val - 1‖ := by
  have hsq1 := su2_norm_sub_one_sq (h * w * h⁻¹); have hsq2 := su2_norm_sub_one_sq w
  rw [halfTr_conj] at hsq1
  nlinarith [norm_nonneg ((h * w * h⁻¹).val - 1), norm_nonneg (w.val - 1)]

private lemma su2_norm_commutator_sub_one_le (a b : SU2) :
    ‖(a * b * a⁻¹ * b⁻¹).val - 1‖ ≤ 2 * ‖a.val - 1‖ * ‖b.val - 1‖ := by
  let c : SU2 := b * a
  have hconj : c⁻¹ * (a * b * a⁻¹ * b⁻¹) * (c⁻¹)⁻¹ = c⁻¹ * (a * b) := by dsimp only [c]; group
  have h1 : ‖(a * b * a⁻¹ * b⁻¹).val - 1‖ = ‖(c⁻¹ * (a * b)).val - 1‖ := by
    rw [← su2_norm_conj_sub_one c⁻¹ (a * b * a⁻¹ * b⁻¹), hconj]
  have h2 : (c⁻¹ * (a * b)).val - 1 = c⁻¹.val * (a.val * b.val - b.val * a.val) := by
    have hc : (c⁻¹ * c).val = (1 : SU2).val := by simp [inv_mul_cancel]
    calc (c⁻¹ * (a * b)).val - 1 = (c⁻¹ * (a * b)).val - (c⁻¹ * c).val := by rw [hc]; rfl
      _ = c⁻¹.val * (a.val * b.val - b.val * a.val) := by simp only [SU2.val_mul, c, mul_sub]
  have h3 : a.val * b.val - b.val * a.val = (a.val - 1) * (b.val - 1) - (b.val - 1) * (a.val - 1) := by
    noncomm_ring
  rw [h1, h2, su2_norm_mul_left, h3]
  calc ‖(a.val - 1) * (b.val - 1) - (b.val - 1) * (a.val - 1)‖
      ≤ ‖(a.val - 1) * (b.val - 1)‖ + ‖(b.val - 1) * (a.val - 1)‖ := norm_sub_le _ _
    _ ≤ ‖a.val - 1‖ * ‖b.val - 1‖ + ‖b.val - 1‖ * ‖a.val - 1‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖a.val - 1‖ * ‖b.val - 1‖ := by ring

private lemma plaq_defect_refHolonomy_le {r rh : ℝ} (hr : 0 ≤ r) (hrh : 0 ≤ rh)
    (a b u₀ u₁ u₂ u₃ : SU2) (ha : a ∈ su2Ball rh) (hb : b ∈ su2Ball rh)
    (h0 : u₀ ∈ su2Ball r) (h1 : u₁ ∈ su2Ball r) (h2 : u₂ ∈ su2Ball r) (h3 : u₃ ∈ su2Ball r) :
    1 - halfTr ((a * u₀) * (b * u₁) * (a * u₂)⁻¹ * (b * u₃)⁻¹) ≤
      (4 * r + 2 * rh ^ 2) ^ 2 / 2 := by
  rw [mem_su2Ball_iff_norm_le hrh] at ha hb; rw [mem_su2Ball_iff_norm_le hr] at h0 h1 h2 h3
  set P : SU2 := (a * u₀) * (b * u₁) * (a * u₂)⁻¹ * (b * u₃)⁻¹
  have hP : P = (a * u₀ * a⁻¹) * ((a * b) * (u₁ * u₂⁻¹) * (a * b)⁻¹) *
      (a * b * a⁻¹ * b⁻¹) * (b * u₃⁻¹ * b⁻¹) := by dsimp only [P]; group
  have hcomm : ‖(a * b * a⁻¹ * b⁻¹).val - 1‖ ≤ 2 * rh ^ 2 := by
    calc ‖(a * b * a⁻¹ * b⁻¹).val - 1‖ ≤ 2 * ‖a.val - 1‖ * ‖b.val - 1‖ :=
          su2_norm_commutator_sub_one_le a b
      _ ≤ 2 * rh * rh := mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hb
            (norm_nonneg _) (by positivity)
      _ = 2 * rh ^ 2 := by ring
  have hnorm : ‖P.val - 1‖ ≤ 4 * r + 2 * rh ^ 2 := by
    rw [hP]
    have h4 := su2_norm_mul_sub_one_le
      ((a * u₀ * a⁻¹) * ((a * b) * (u₁ * u₂⁻¹) * (a * b)⁻¹) * (a * b * a⁻¹ * b⁻¹)) (b * u₃⁻¹ * b⁻¹)
    have h3' := su2_norm_mul_sub_one_le
      ((a * u₀ * a⁻¹) * ((a * b) * (u₁ * u₂⁻¹) * (a * b)⁻¹)) (a * b * a⁻¹ * b⁻¹)
    have h2' := su2_norm_mul_sub_one_le (a * u₀ * a⁻¹) ((a * b) * (u₁ * u₂⁻¹) * (a * b)⁻¹)
    have h1' := su2_norm_mul_sub_one_le u₁ u₂⁻¹
    simp_rw [su2_norm_conj_sub_one, su2_norm_inv_sub_one] at h4 h3' h2' h1'
    linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg (P.val - 1)) hnorm 2
  linarith [su2_norm_sub_one_sq P]

private def vertCoord {L : ℕ} (x : TorusVert L L L L) : Fin 4 → ℕ
  | ⟨0, _⟩ => x.1.val | ⟨1, _⟩ => x.2.1.val | ⟨2, _⟩ => x.2.2.1.val | ⟨3, _⟩ => x.2.2.2.val

private lemma vertCoord_shiftAxis_of_ne {L : ℕ} (y : TorusVert L L L L) {μ ν : Fin 4}
    (hne : μ ≠ ν) : vertCoord (shiftAxis y μ) ν = vertCoord y ν := by
  fin_cases μ <;> fin_cases ν <;> first | exact absurd rfl hne | rfl

private lemma not_isTreeEdge_of_vertCoord_eq {L : ℕ} {x : TorusVert L L L L} {μ : Fin 4}
    (h : vertCoord x μ = L - 1) : isTreeEdge x μ = false := by
  fin_cases μ <;> simp only [vertCoord] at h <;> simp only [isTreeEdge, decide_eq_false_iff_not] <;> omega

private lemma wilsonDefect_refShift_le {L : ℕ} (hL : 2 ≤ L) {β r rh : ℝ} (hβ : 0 < β) (hr0 : 0 ≤ r) (hrh0 : 0 ≤ rh)
    (hcalc : (4 * r + 2 * rh ^ 2) ^ 2 / 2 = (25 / 8 : ℝ) * β⁻¹) (hDir : Fin 4 → SU2) (hDirB : ∀ μ, hDir μ ∈ su2Ball rh)
    (U : GaugeConfig (periodicTorus4D L L L L hL hL hL hL).E)
    (hU_rep : ∀ e : Fin (periodicTorus4D L L L L hL hL hL hL).E,
      let em := (torusEdgeEquiv L L L L).symm e
      ∃ u ∈ su2Ball r, U e = (if vertCoord em.1 em.2 = L - 1 then hDir em.2 else 1) * u) :
    β * wilsonDefect (periodicTorus4D L L L L hL hL hL hL) U ≤ (75 / 4 : ℝ) * ((L * L * L * L : ℕ) : ℝ) := by
  let Λ := periodicTorus4D L L L L hL hL hL hL
  have hplaq : ∀ p : Fin Λ.P, 1 - halfTr (plaqHolonomy Λ U p) ≤ (25 / 8 : ℝ) * β⁻¹ := by
    intro p; rcases hq : (torusPlaqEquiv L L L L).symm p with ⟨y, π⟩
    let μ := (plaqAxes π).1; let ν := (plaqAxes π).2
    have hμν : μ ≠ ν := by fin_cases π <;> decide
    have hhol : plaqHolonomy Λ U p = U (Λ.plaqEdges p 0) * U (Λ.plaqEdges p 1) *
        (U (Λ.plaqEdges p 2))⁻¹ * (U (Λ.plaqEdges p 3))⁻¹ := by
      simp only [plaqHolonomy, Λ, periodicTorus4D, torusPlaqSign, orientedLink, ↓reduceIte, Bool.false_eq_true]
    obtain ⟨u₀, hu₀, hU₀⟩ := hU_rep (Λ.plaqEdges p 0); obtain ⟨u₁, hu₁, hU₁⟩ := hU_rep (Λ.plaqEdges p 1)
    obtain ⟨u₂, hu₂, hU₂⟩ := hU_rep (Λ.plaqEdges p 2); obtain ⟨u₃, hu₃, hU₃⟩ := hU_rep (Λ.plaqEdges p 3)
    rw [show (torusEdgeEquiv L L L L).symm (Λ.plaqEdges p 0) = (y, μ) from by simp [Λ, periodicTorus4D, hq, torusPlaqEdge, μ]] at hU₀
    rw [show (torusEdgeEquiv L L L L).symm (Λ.plaqEdges p 1) = (shiftAxis y μ, ν) from by simp [Λ, periodicTorus4D, hq, torusPlaqEdge, μ, ν],
      vertCoord_shiftAxis_of_ne y hμν] at hU₁
    rw [show (torusEdgeEquiv L L L L).symm (Λ.plaqEdges p 2) = (shiftAxis y ν, μ) from by simp [Λ, periodicTorus4D, hq, torusPlaqEdge, μ, ν],
      vertCoord_shiftAxis_of_ne y hμν.symm] at hU₂
    rw [show (torusEdgeEquiv L L L L).symm (Λ.plaqEdges p 3) = (y, ν) from by simp [Λ, periodicTorus4D, hq, torusPlaqEdge, ν]] at hU₃
    let a := if vertCoord y μ = L - 1 then hDir μ else 1; let b := if vertCoord y ν = L - 1 then hDir ν else 1
    have ha : a ∈ su2Ball rh := by dsimp only [a]; split_ifs <;> [exact hDirB μ; exact one_mem_su2Ball rh]
    have hb : b ∈ su2Ball rh := by dsimp only [b]; split_ifs <;> [exact hDirB ν; exact one_mem_su2Ball rh]
    rw [hhol, hU₀, hU₁, hU₂, hU₃]
    exact (plaq_defect_refHolonomy_le hr0 hrh0 a b u₀ u₁ u₂ u₃ ha hb hu₀ hu₁ hu₂ hu₃).trans_eq hcalc
  unfold wilsonDefect
  have hsum : ∑ p : Fin Λ.P, (1 - halfTr (plaqHolonomy Λ U p)) ≤ (Λ.P : ℝ) * ((25 / 8 : ℝ) * β⁻¹) := by
    calc _ ≤ ∑ _p : Fin Λ.P, ((25 / 8 : ℝ) * β⁻¹) := Finset.sum_le_sum fun p _ => hplaq p
      _ = _ := by simp
  have hP : (Λ.P : ℝ) = 6 * ((L * L * L * L : ℕ) : ℝ) := by change ((6 * (L * L * L * L) : ℕ) : ℝ) = _; push_cast; ring
  have hmul := mul_le_mul_of_nonneg_left hsum hβ.le; rw [hP] at hmul
  calc β * ∑ p : Fin Λ.P, (1 - halfTr (plaqHolonomy Λ U p)) ≤ β * (6 * ((L * L * L * L : ℕ) : ℝ) * ((25 / 8 : ℝ) * β⁻¹)) := hmul
    _ = (75 / 4 : ℝ) * ((L * L * L * L : ℕ) : ℝ) := by field_simp [hβ.ne']; ring

theorem periodicTorus4D_smallFieldZ_ge (L : ℕ) (hL : 2 ≤ L) {β : ℝ} (hβ : 1 ≤ β) :
    let Λ := periodicTorus4D L L L L hL hL hL hL
    let V := L * L * L * L
    let c0 := 1 / (8 * Real.pi * Real.sqrt 2)
    Real.exp (-((75 / 4 : ℝ) * (V : ℝ))) * (c0 / 8) ^ (3 * V + 1) *
        (β⁻¹ ^ 3 * (Real.sqrt β)⁻¹ ^ (3 * (3 * V - 3))) ≤
      smallFieldZ β Λ (prodHaarMeasure Λ.E canonicalHaarSU2) := by
  intro Λ V c0
  rw [smallFieldZ_maximalTree_reduction β Λ canonicalHaarSU2 (isTreeFin L L L L)
    (torusSpanningTree L L L L hL hL hL hL).toTreeGaugeFixing]
  let E_nt := { e : Fin Λ.E // ¬ isTreeFin L L L L e }
  let isRootNT : E_nt → Prop := fun a => isRootFin L L L L a.1
  let E_H := { a : E_nt // isRootNT a }
  let E_R := { a : E_nt // ¬ isRootNT a }
  let μNT : Measure (E_nt → SU2) := Measure.pi (fun _ => canonicalHaarSU2)
  let μH : Measure (E_H → SU2) := Measure.pi (fun _ => canonicalHaarSU2)
  let μR : Measure (E_R → SU2) := Measure.pi (fun _ => canonicalHaarSU2)
  haveI : IsProbabilityMeasure μNT := by unfold μNT; infer_instance
  haveI : IsProbabilityMeasure μH := by unfold μH; infer_instance
  haveI : IsProbabilityMeasure μR := by unfold μR; infer_instance
  let eSplit : (E_nt → SU2) ≃ᵐ ((E_H → SU2) × (E_R → SU2)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : E_nt => SU2) isRootNT
  have hmp_split : MeasurePreserving eSplit.symm (μH.prod μR) μNT :=
    (measurePreserving_piEquivPiSubtypeProd (fun _ : E_nt => canonicalHaarSU2) isRootNT).symm
  have hcomb_cont : Continuous (fun W : E_nt → SU2 => combineTreeNonTree (isTreeFin L L L L) (fun _ => 1) W) :=
    continuous_pi fun e => by
      by_cases h : isTreeFin L L L L e <;> simp only [combineTreeNonTree, h, ↓reduceDIte]
      · exact continuous_const
      · exact continuous_apply (⟨e, h⟩ : E_nt)
  have hf_cont : Continuous (fun W : E_nt → SU2 =>
      Real.exp (-β * wilsonDefect Λ (combineTreeNonTree (isTreeFin L L L L) (fun _ => 1) W))) :=
    Real.continuous_exp.comp (continuous_const.mul ((continuous_wilsonDefect Λ).comp hcomb_cont))
  have heSplit_apply : ∀ (p : (E_H → SU2) × (E_R → SU2)) (a : E_nt),
      eSplit.symm p a = if ha : isRootNT a then p.1 ⟨a, ha⟩ else p.2 ⟨a, ha⟩ := fun _ _ => rfl
  have hsplit_cont : Continuous (fun p : (E_H → SU2) × (E_R → SU2) => eSplit.symm p) :=
    continuous_pi fun a => by
      simp_rw [heSplit_apply]; by_cases ha : isRootNT a <;> simp only [ha, ↓reduceDIte]
      · exact (continuous_apply (⟨a, ha⟩ : E_H)).comp continuous_fst
      · exact (continuous_apply (⟨a, ha⟩ : E_R)).comp continuous_snd
  have hsplit : (∫ W : E_nt → SU2, Real.exp (-β * wilsonDefect Λ (combineTreeNonTree (isTreeFin L L L L) (fun _ => 1) W)) ∂μNT) =
      ∫ h : E_H → SU2, ∫ W : E_R → SU2,
        Real.exp (-β * wilsonDefect Λ (combineTreeNonTree (isTreeFin L L L L) (fun _ => 1) (eSplit.symm (h, W)))) ∂μR ∂μH := by
    have hmap : (∫ W : E_nt → SU2, Real.exp (-β * wilsonDefect Λ (combineTreeNonTree (isTreeFin L L L L) (fun _ => 1) W)) ∂μNT) =
        ∫ p : (E_H → SU2) × (E_R → SU2),
          Real.exp (-β * wilsonDefect Λ (combineTreeNonTree (isTreeFin L L L L) (fun _ => 1) (eSplit.symm p))) ∂(μH.prod μR) := by
      conv_lhs => rw [← hmp_split.map_eq]
      exact integral_map hmp_split.measurable.aemeasurable hf_cont.measurable.aestronglyMeasurable
    rw [hmap]
    exact integral_prod _ ((hf_cont.comp hsplit_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [hsplit]
  have hcard_H : Fintype.card E_H = 4 := by
    let eH : E_H ≃ { e : Fin Λ.E // isRootFin L L L L e } :=
      { toFun := fun a => ⟨a.1.1, a.2⟩
        invFun := fun e => ⟨⟨e.1, fun ht => not_isTreeAndRoot e.1 ⟨ht, e.2⟩⟩, e.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Fintype.card_congr eH, Fintype.card_subtype]; exact isRootFin_card L L L L hL hL hL hL
  have hcard_R : Fintype.card E_R = 3 * V - 3 := by
    let eR : E_R ≃ { e : Fin Λ.E // ¬ isBaseFin L L L L e } :=
      { toFun := fun a => ⟨a.1.1, fun hb => by
          simp only [isBaseFin, isBaseEdge, Bool.or_eq_true] at hb
          rcases hb with ht | hr; exact a.1.2 ht; exact a.2 hr⟩
        invFun := fun e => ⟨⟨e.1, fun ht => e.2 (by rw [isBaseFin, isBaseEdge, Bool.or_eq_true]; exact Or.inl ht)⟩,
          fun hr => e.2 (by rw [isBaseFin, isBaseEdge, Bool.or_eq_true]; exact Or.inr hr)⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Fintype.card_congr eR, Fintype.card_subtype]; exact nonBaseFin_card L L L L hL hL hL hL
  let rootE (μ : Fin 4) : E_H :=
    ⟨⟨rootEdgeFin L L L L hL hL hL hL μ, fun ht => not_isTreeAndRoot (A0 := L) (A1 := L) (A2 := L) (A3 := L) _ ⟨ht, isRootFin_rootEdgeFin L L L L hL hL hL hL μ⟩⟩,
      isRootFin_rootEdgeFin L L L L hL hL hL hL μ⟩
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  let s := Real.sqrt β; let t := Real.sqrt s
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr hβ; have ht1 : 1 ≤ t := Real.one_le_sqrt.mpr hs1
  let r : ℝ := (1 / 2 : ℝ) * s⁻¹; let rh : ℝ := (1 / 2 : ℝ) * t⁻¹
  have hr0 : 0 < r := by positivity
  have hrh0 : 0 < rh := by positivity
  have hr1 : r ≤ 1 := by have : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1; dsimp only [r]; linarith
  have hrh1 : rh ≤ 1 := by have : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1; dsimp only [rh]; linarith
  let B_H : Set (E_H → SU2) := Set.pi Set.univ (fun _ => su2Ball rh)
  let B_R : Set (E_R → SU2) := Set.pi Set.univ (fun _ => su2Ball r)
  have hBH_meas : MeasurableSet B_H := MeasurableSet.univ_pi fun _ => measurableSet_su2Ball rh
  have hBR_meas : MeasurableSet B_R := MeasurableSet.univ_pi fun _ => measurableSet_su2Ball r
  have hcalc : (4 * r + 2 * rh ^ 2) ^ 2 / 2 = (25 / 8 : ℝ) * β⁻¹ := by
    have htsq : t ^ 2 = s := Real.sq_sqrt (by positivity); have hssq : s ^ 2 = β := Real.sq_sqrt hβpos.le
    have hsum : 4 * r + 2 * rh ^ 2 = (5 / 2 : ℝ) * s⁻¹ := by
      dsimp only [r, rh]; rw [mul_pow, inv_pow, htsq]; ring
    rw [hsum, mul_pow, inv_pow, hssq]; ring
  have hroot_coord : ∀ μ : Fin 4, vertCoord (rootVertOfDir L L L L hL hL hL hL μ) μ = L - 1 := fun μ => by
    fin_cases μ <;> rfl
  have hfiber : ∀ h ∈ B_H, Real.exp (-((75 / 4 : ℝ) * (V : ℝ))) * (c0 * r ^ 3) ^ (3 * V - 3) ≤
      ∫ W : E_R → SU2,
        Real.exp (-β * wilsonDefect Λ (combineTreeNonTree (isTreeFin L L L L) (fun _ => 1) (eSplit.symm (h, W)))) ∂μR := by
    intro h hh
    let hDir (μ : Fin 4) : SU2 := h (rootE μ)
    let stepH (b : E_R) (u : SU2) : SU2 :=
      let em := (torusEdgeEquiv L L L L).symm b.1.1
      if vertCoord em.1 em.2 = L - 1 then hDir em.2 * u else u
    let shiftH : (E_R → SU2) → (E_R → SU2) := fun W b => stepH b (W b)
    have hmp_shift : MeasurePreserving shiftH μR μR :=
      MeasureTheory.measurePreserving_pi (fun _ => canonicalHaarSU2) (fun _ => canonicalHaarSU2)
        fun b => by dsimp only [stepH]; split_ifs <;>
          [exact measurePreserving_mul_left canonicalHaarSU2 _; exact MeasurePreserving.id _]
    have hshift_cont : Continuous shiftH := by
      rw [continuous_pi_iff]; intro b; dsimp only [shiftH, stepH]; split_ifs <;>
        [exact (continuous_const_mul _).comp (continuous_apply b); exact continuous_apply b]
    have hmap_h :
        (∫ W : E_R → SU2, Real.exp (-β * wilsonDefect Λ (combineTreeNonTree (isTreeFin L L L L) (fun _ => 1) (eSplit.symm (h, W)))) ∂μR) =
          ∫ W : E_R → SU2, Real.exp (-β * wilsonDefect Λ (combineTreeNonTree (isTreeFin L L L L) (fun _ => 1) (eSplit.symm (h, shiftH W)))) ∂μR := by
      conv_lhs => rw [← hmp_shift.map_eq]
      exact integral_map hmp_shift.measurable.aemeasurable
        (hf_cont.comp (hsplit_cont.comp (continuous_const.prodMk continuous_id))).measurable.aestronglyMeasurable
    rw [hmap_h]
    have hg_int : Integrable (fun W : E_R → SU2 =>
        Real.exp (-β * wilsonDefect Λ (combineTreeNonTree (isTreeFin L L L L) (fun _ => 1) (eSplit.symm (h, shiftH W))))) μR :=
      (hf_cont.comp (hsplit_cont.comp (continuous_const.prodMk hshift_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpt : ∀ W ∈ B_R, Real.exp (-((75 / 4 : ℝ) * (V : ℝ))) ≤
        Real.exp (-β * wilsonDefect Λ (combineTreeNonTree (isTreeFin L L L L) (fun _ => 1) (eSplit.symm (h, shiftH W)))) := by
      intro W hW; set U := combineTreeNonTree (isTreeFin L L L L) (fun _ => 1) (eSplit.symm (h, shiftH W))
      have hU_rep : ∀ e : Fin Λ.E, let em := (torusEdgeEquiv L L L L).symm e
          ∃ u ∈ su2Ball r, U e = (if vertCoord em.1 em.2 = L - 1 then hDir em.2 else 1) * u := by
        intro e; dsimp only; set em := (torusEdgeEquiv L L L L).symm e
        by_cases ht : isTreeFin L L L L e
        · have hne : vertCoord em.1 em.2 ≠ L - 1 := fun hc =>
            absurd ht (by simp [isTreeFin, em, not_isTreeEdge_of_vertCoord_eq hc])
          exact ⟨1, one_mem_su2Ball r, by simp [U, combineTreeNonTree, ht, hne]⟩
        · by_cases hr_nt : isRootNT ⟨e, ht⟩
          · have h1 := (isRootEdge_iff hL hL hL hL em.1 em.2).mp hr_nt
            have he_root : ⟨⟨e, ht⟩, hr_nt⟩ = rootE em.2 := by
              apply Subtype.ext; apply Subtype.ext; apply (torusEdgeEquiv L L L L).symm.injective
              simp only [rootE, rootEdgeFin, Equiv.symm_apply_apply]; rw [← h1]
            have hce : vertCoord em.1 em.2 = L - 1 := by rw [h1]; exact hroot_coord em.2
            have hval : U e = h ⟨⟨e, ht⟩, hr_nt⟩ := by
              rw [show U e = eSplit.symm (h, shiftH W) ⟨e, ht⟩ from by
                dsimp only [U, combineTreeNonTree]; split_ifs; rfl, heSplit_apply, dif_pos hr_nt]
            rw [hval, he_root, if_pos hce]; exact ⟨1, one_mem_su2Ball r, (mul_one _).symm⟩
          · have hval : U e = shiftH W ⟨⟨e, ht⟩, hr_nt⟩ := by
              rw [show U e = eSplit.symm (h, shiftH W) ⟨e, ht⟩ from by
                dsimp only [U, combineTreeNonTree]; split_ifs; rfl, heSplit_apply, dif_neg hr_nt]
            rw [hval]; refine ⟨W ⟨⟨e, ht⟩, hr_nt⟩, hW _ (Set.mem_univ _), ?_⟩
            dsimp only [shiftH, stepH, em]; split_ifs <;> simp
      have hdef := wilsonDefect_refShift_le hL hβpos hr0.le hrh0.le hcalc hDir
        (fun μ => hh (rootE μ) (Set.mem_univ _)) U hU_rep
      dsimp only [U] at hdef
      refine Real.exp_le_exp.mpr ?_
      rw [neg_mul]
      exact neg_le_neg hdef
    have hvolR : (c0 * r ^ 3) ^ (3 * V - 3) ≤ (μR B_R).toReal := by
      rw [show (μR B_R).toReal = (canonicalHaarSU2 (su2Ball r)).toReal ^ (3 * V - 3) from by
        simp [μR, B_R, Measure.pi_pi, hcard_R]]
      exact pow_le_pow_left₀ (by positivity) (su2Ball_measure_ge canonicalHaarSU2
        MathIR.YM.CanonicalSU2Wilson.hasWeylSemicircleLaw_canonicalHaarSU2 hr0 hr1) _
    calc _ ≤ Real.exp (-((75 / 4 : ℝ) * (V : ℝ))) * (μR B_R).toReal :=
          mul_le_mul_of_nonneg_left hvolR (Real.exp_pos _).le
      _ = ∫ _W in B_R, Real.exp (-((75 / 4 : ℝ) * (V : ℝ))) ∂μR := by
          rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
      _ ≤ ∫ W in B_R, Real.exp (-β * wilsonDefect Λ (combineTreeNonTree (isTreeFin L L L L) (fun _ => 1) (eSplit.symm (h, shiftH W)))) ∂μR :=
          setIntegral_mono_on (integrableOn_const (C := _)) hg_int.integrableOn hBR_meas hpt
      _ ≤ _ := setIntegral_le_integral hg_int (Eventually.of_forall fun _ => (Real.exp_pos _).le)
  have houter_cont : Continuous (fun h : E_H → SU2 => ∫ W : E_R → SU2,
      Real.exp (-β * wilsonDefect Λ (combineTreeNonTree (isTreeFin L L L L) (fun _ => 1) (eSplit.symm (h, W)))) ∂μR) :=
    continuous_of_dominated (F := fun h W =>
        Real.exp (-β * wilsonDefect Λ (combineTreeNonTree (isTreeFin L L L L) (fun _ => 1) (eSplit.symm (h, W)))))
      (bound := fun _ => (1 : ℝ))
      (fun h => (hf_cont.comp (hsplit_cont.comp (continuous_const.prodMk continuous_id))).measurable.aestronglyMeasurable)
      (fun h => Eventually.of_forall fun W => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        nlinarith [wilsonDefect_nonneg Λ (combineTreeNonTree (isTreeFin L L L L) (fun _ => 1) (eSplit.symm (h, W)))])
      (integrable_const (1 : ℝ))
      (Eventually.of_forall fun W => hf_cont.comp (hsplit_cont.comp (continuous_id.prodMk continuous_const)))
  have houter_int : Integrable (fun h : E_H → SU2 => ∫ W : E_R → SU2,
      Real.exp (-β * wilsonDefect Λ (combineTreeNonTree (isTreeFin L L L L) (fun _ => 1) (eSplit.symm (h, W)))) ∂μR) μH :=
    houter_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hvolH : (c0 * rh ^ 3) ^ 4 ≤ (μH B_H).toReal := by
    rw [show (μH B_H).toReal = (canonicalHaarSU2 (su2Ball rh)).toReal ^ 4 from by simp [μH, B_H, Measure.pi_pi, hcard_H]]
    exact pow_le_pow_left₀ (by positivity) (su2Ball_measure_ge canonicalHaarSU2
      MathIR.YM.CanonicalSU2Wilson.hasWeylSemicircleLaw_canonicalHaarSU2 hrh0 hrh1) _
  have hlower : Real.exp (-((75 / 4 : ℝ) * (V : ℝ))) * (c0 * r ^ 3) ^ (3 * V - 3) * (c0 * rh ^ 3) ^ 4 ≤
      ∫ h : E_H → SU2, ∫ W : E_R → SU2,
        Real.exp (-β * wilsonDefect Λ (combineTreeNonTree (isTreeFin L L L L) (fun _ => 1) (eSplit.symm (h, W)))) ∂μR ∂μH := by
    calc _ ≤ (Real.exp (-((75 / 4 : ℝ) * (V : ℝ))) * (c0 * r ^ 3) ^ (3 * V - 3)) * (μH B_H).toReal :=
          mul_le_mul_of_nonneg_left hvolH (by positivity)
      _ = ∫ _h in B_H, Real.exp (-((75 / 4 : ℝ) * (V : ℝ))) * (c0 * r ^ 3) ^ (3 * V - 3) ∂μH := by
          rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
      _ ≤ ∫ h in B_H, ∫ W : E_R → SU2,
            Real.exp (-β * wilsonDefect Λ (combineTreeNonTree (isTreeFin L L L L) (fun _ => 1) (eSplit.symm (h, W)))) ∂μR ∂μH :=
          setIntegral_mono_on (integrableOn_const (C := _)) houter_int.integrableOn hBH_meas hfiber
      _ ≤ _ := setIntegral_le_integral houter_int (Eventually.of_forall fun _ => integral_nonneg fun _ => (Real.exp_pos _).le)
  refine le_trans (le_of_eq ?_) hlower
  have ht4 : t ^ 4 = β := by
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = s ^ 2 := by rw [Real.sq_sqrt (by positivity)]
      _ = β := Real.sq_sqrt hβpos.le
  have hrh12 : (rh ^ 3) ^ 4 = ((1 / 8 : ℝ) ^ 4) * β⁻¹ ^ 3 := by
    dsimp only [rh]; calc (((1 / 2 : ℝ) * t⁻¹) ^ 3) ^ 4 = ((1 / 8 : ℝ) ^ 4) * ((t ^ 4)⁻¹) ^ 3 := by ring
      _ = ((1 / 8 : ℝ) ^ 4) * β⁻¹ ^ 3 := by rw [ht4]
  have hr3 : (c0 * r ^ 3) ^ (3 * V - 3) = (c0 / 8) ^ (3 * V - 3) * (s⁻¹) ^ (3 * (3 * V - 3)) := by
    dsimp only [r]
    calc (c0 * ((1 / 2 : ℝ) * s⁻¹) ^ 3) ^ (3 * V - 3)
        = ((c0 / 8) * s⁻¹ ^ 3) ^ (3 * V - 3) := by congr 1; ring
      _ = (c0 / 8) ^ (3 * V - 3) * (s⁻¹) ^ (3 * (3 * V - 3)) := by rw [mul_pow, ← pow_mul]
  have hexp_eq : 3 * V - 3 + 4 = 3 * V + 1 := by
    have : 2 * 2 * 2 * 2 ≤ V := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hL hL) hL) hL; omega
  rw [← hexp_eq, pow_add]
  calc Real.exp (-((75 / 4 : ℝ) * (V : ℝ))) * ((c0 / 8) ^ (3 * V - 3) * (c0 / 8) ^ 4) * (β⁻¹ ^ 3 * s⁻¹ ^ (3 * (3 * V - 3)))
      = Real.exp (-((75 / 4 : ℝ) * (V : ℝ))) * ((c0 / 8) ^ (3 * V - 3) * s⁻¹ ^ (3 * (3 * V - 3))) *
          (c0 ^ 4 * (((1 / 8 : ℝ) ^ 4) * β⁻¹ ^ 3)) := by ring
    _ = _ := by rw [← hr3, ← hrh12, ← mul_pow]

-- ============================================================================
-- Section 4: Unconditional `cubeDeficit L β → +∞` (`FixedSideDivergence`)
-- ============================================================================

private lemma partition_cube_eq_wilsonZ {L : ℕ} (hL : 2 ≤ L) (β : ℝ) :
    partition (cube L) β =
      wilsonZ β (periodicTorus4D L L L L hL hL hL hL)
        (prodHaarMeasure (periodicTorus4D L L L L hL hL hL hL).E canonicalHaarSU2) := by
  rw [partition, dif_pos (fun i => by simpa [cube] using hL)]
  rfl

private lemma cubeDeficit_eq_smallField {L : ℕ} (hL : 2 ≤ L) (β : ℝ) :
    let h2L : 2 ≤ 2 * L := by omega
    let Λ₁ := periodicTorus4D L L L L hL hL hL hL
    let Λ₂ := periodicTorus4D (2 * L) (2 * L) (2 * L) (2 * L) h2L h2L h2L h2L
    cubeDeficit L β =
      16 * Real.log (smallFieldZ β Λ₁ (prodHaarMeasure Λ₁.E canonicalHaarSU2)) -
        Real.log (smallFieldZ β Λ₂ (prodHaarMeasure Λ₂.E canonicalHaarSU2)) := by
  intro h2L Λ₁ Λ₂
  change 16 * Real.log (partition (cube L) β) - Real.log (partition (cube (2 * L)) β) = _
  rw [partition_cube_eq_wilsonZ hL, partition_cube_eq_wilsonZ h2L]
  have h1 := smallFieldZ_eq_exp_mul_wilsonZ β Λ₁ (prodHaarMeasure Λ₁.E canonicalHaarSU2)
  have h2 := smallFieldZ_eq_exp_mul_wilsonZ β Λ₂ (prodHaarMeasure Λ₂.E canonicalHaarSU2)
  have hP : (Λ₂.P : ℝ) = 16 * (Λ₁.P : ℝ) := by
    change ((6 * ((2 * L) * (2 * L) * (2 * L) * (2 * L)) : ℕ) : ℝ) =
      16 * ((6 * (L * L * L * L) : ℕ) : ℝ)
    push_cast; ring
  have hw1 := wilsonZ_pos β Λ₁ (prodHaarMeasure Λ₁.E canonicalHaarSU2)
  have hw2 := wilsonZ_pos β Λ₂ (prodHaarMeasure Λ₂.E canonicalHaarSU2)
  rw [h1, h2, Real.log_mul (Real.exp_pos _).ne' hw1.ne', Real.log_mul (Real.exp_pos _).ne' hw2.ne',
    Real.log_exp, Real.log_exp, hP]
  ring

/-- The uniform-in-coupling error of the cube small-field comparison.
The side dependence is retained here for moving-side tests. -/
def cubeGrowthCost (L : ℕ) : ℝ :=
  let V := L * L * L * L
  let V' := (2 * L) * (2 * L) * (2 * L) * (2 * L)
  let c0 := 1 / (8 * Real.pi * Real.sqrt 2)
  16 * ((75 / 4 : ℝ) * (V : ℝ) - ((3 * V + 1 : ℕ) : ℝ) * Real.log (c0 / 8)) +
    ((3 * V' - 3 : ℕ) : ℝ) * Real.log (8 / Real.pi)

theorem cubeDeficit_ge_log_sub_growthCost {L : ℕ} (hL : 2 ≤ L) {β : ℝ} (hβ : 1 ≤ β) :
    (39 / 2 : ℝ) * Real.log β - cubeGrowthCost L ≤ cubeDeficit L β := by
  have h2L : 2 ≤ 2 * L := by omega
  let V := L * L * L * L; let V' := (2 * L) * (2 * L) * (2 * L) * (2 * L)
  let c0 := 1 / (8 * Real.pi * Real.sqrt 2)
  change (39 / 2 : ℝ) * Real.log β -
    (16 * ((75 / 4 : ℝ) * (V : ℝ) - ((3 * V + 1 : ℕ) : ℝ) * Real.log (c0 / 8)) +
      ((3 * V' - 3 : ℕ) : ℝ) * Real.log (8 / Real.pi)) ≤ _
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  let Λ₁ := periodicTorus4D L L L L hL hL hL hL
  let Λ₂ := periodicTorus4D (2 * L) (2 * L) (2 * L) (2 * L) h2L h2L h2L h2L
  let μ₁ := prodHaarMeasure Λ₁.E canonicalHaarSU2
  let μ₂ := prodHaarMeasure Λ₂.E canonicalHaarSU2
  have hz2 : 0 < smallFieldZ β Λ₂ μ₂ := smallFieldZ_pos β Λ₂ μ₂
  have hc0 : 0 < c0 / 8 := by dsimp only [c0]; positivity
  have hlog_low := Real.log_le_log (by positivity :
      0 < Real.exp (-((75 / 4 : ℝ) * (V : ℝ))) * (c0 / 8) ^ (3 * V + 1) *
        (β⁻¹ ^ 3 * (Real.sqrt β)⁻¹ ^ (3 * (3 * V - 3))))
    (periodicTorus4D_smallFieldZ_ge L hL hβ)
  have hlog_up := Real.log_le_log hz2 (periodicTorus4D_smallFieldZ_le (2 * L) h2L hβpos)
  have hl_lhs : Real.log (Real.exp (-((75 / 4 : ℝ) * (V : ℝ))) * (c0 / 8) ^ (3 * V + 1) *
      (β⁻¹ ^ 3 * (Real.sqrt β)⁻¹ ^ (3 * (3 * V - 3)))) =
      -((75 / 4 : ℝ) * (V : ℝ)) + ((3 * V + 1 : ℕ) : ℝ) * Real.log (c0 / 8) -
        (3 + (3 * ((3 * V - 3 : ℕ) : ℝ)) / 2) * Real.log β := by
    rw [Real.log_mul (mul_pos (Real.exp_pos _) (pow_pos hc0 _)).ne' (by positivity),
      Real.log_mul (Real.exp_pos _).ne' (pow_pos hc0 _).ne',
      Real.log_mul (pow_pos (inv_pos.mpr hβpos) _).ne' (by positivity),
      Real.log_exp, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_inv, Real.log_inv,
      Real.log_sqrt hβpos.le, Nat.cast_mul]; push_cast; ring
  have hu_rhs : Real.log ((8 / (Real.pi * (β * Real.sqrt β))) ^ (3 * V' - 3)) =
      ((3 * V' - 3 : ℕ) : ℝ) * Real.log (8 / Real.pi) - (3 * ((3 * V' - 3 : ℕ) : ℝ) / 2) * Real.log β := by
    rw [Real.log_pow, Real.log_div (by norm_num) (by positivity), Real.log_mul Real.pi_pos.ne' (by positivity),
      Real.log_mul hβpos.ne' (Real.sqrt_pos.mpr hβpos).ne', Real.log_sqrt hβpos.le,
      Real.log_div (by norm_num) Real.pi_pos.ne']; ring
  rw [hl_lhs] at hlog_low; rw [hu_rhs] at hlog_up
  have hV_ge : 16 ≤ V := by have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hL hL) hL) hL; omega
  have hV'_eq : V' = 16 * V := by dsimp only [V, V']; ring
  have h3V : ((3 * V - 3 : ℕ) : ℝ) = 3 * (V : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h3V' : ((3 * V' - 3 : ℕ) : ℝ) = 48 * (V : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega), hV'_eq]; push_cast; ring
  rw [cubeDeficit_eq_smallField hL]
  rw [h3V] at hlog_low; rw [h3V'] at hlog_up ⊢; linarith

theorem cubeDeficit_ge_log_sub_const {L : ℕ} (hL : 2 ≤ L) :
    ∃ K : ℝ, ∀ {β : ℝ}, 1 ≤ β → (39 / 2 : ℝ) * Real.log β - K ≤ cubeDeficit L β :=
  ⟨cubeGrowthCost L, fun {_} hβ => cubeDeficit_ge_log_sub_growthCost hL hβ⟩

/-- **Unconditional Fixed-Side Divergence of the 4D `SU(2)` Cube Deficit:**
    For every fixed lattice side `L ≥ 2`, `cubeDeficit L β → +∞` as `β → +∞`. -/
theorem fixedSideDivergence :
    ∀ L : ℕ, 2 ≤ L → Tendsto (cubeDeficit L) atTop atTop := by
  intro L hL
  obtain ⟨K, hK⟩ := cubeDeficit_ge_log_sub_const hL
  have hlin : Tendsto (fun β : ℝ => (39 / 2 : ℝ) * Real.log β - K) atTop atTop :=
    ((Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 39 / 2)).atTop_add
      tendsto_const_nhds).congr (fun _ => by rw [mul_comm, ← sub_eq_add_neg])
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
  exact hK hβ

end

end MathIR.YM.SU2WilsonBoxCubeDeficitDivergence

#check @MathIR.YM.SU2WilsonBoxCubeDeficitDivergence.rectangular_smallFieldZ_le
#print axioms MathIR.YM.SU2WilsonBoxCubeDeficitDivergence.rectangular_smallFieldZ_le
#print axioms MathIR.YM.SU2WilsonBoxCubeDeficitDivergence.periodicTorus4D_smallFieldZ_le
#print axioms MathIR.YM.SU2WilsonBoxCubeDeficitDivergence.periodicTorus4D_smallFieldZ_ge
#print axioms MathIR.YM.SU2WilsonBoxCubeDeficitDivergence.cubeDeficit_ge_log_sub_const
#print axioms MathIR.YM.SU2WilsonBoxCubeDeficitDivergence.fixedSideDivergence
