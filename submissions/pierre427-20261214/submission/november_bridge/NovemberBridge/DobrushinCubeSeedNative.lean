import MathIR.YM.SU2PeriodicIntegerBoxComparison
import MathIR.YM.SU2NativePeriodicTranslatedEnergyTail
import MathIR.YM.CompactLaplaceMoments

/-! # Native-torus ingredients for the Dobrushin cube seed

All statements are on the native even torus `Torus4D N = (ZMod (2N))^4`
(`SU24DTorusReflectionPositivityAndLargeField`), with weight `exp(-β Σ_p (1 - halfTr U_p))`.

* `hasDerivAt_log_torusWilsonZ`: `d/dβ log Z_N(β) = ⟨nativeAction N⟩_β`, where
  `nativeAction N = -Σ_p (1 - halfTr U_p)`.
* `expect_nativeAction_eq`: by translation invariance (`torusWilsonExpect_translate`),
  `⟨nativeAction N⟩ = (2N)^4 Σ_o (⟨halfTr U_(c,o)⟩ - 1)` for any base site `c`.
* `plaqObs o`: the origin plaquette of orientation `o` as a `LocalObs4D` on `ℤ⁴`, with
  `localOscNorm ≤ 8` (`localOscNorm_plaqObs_le`).
* `native_plaq_eq_boxObservable`: the native plaquette at `reduceSite N n 0` is the box
  observable of `plaqObs o` read through `nativeActive`.
* `plaqMean_mem_Icc`: from `fullExpect_mem_integerBoxInterval` (DLR sandwich + Dobrushin
  boundary insensitivity), for `2n+2 < N`, `1 ≤ n`, `0 ≤ β < artanh(1/18)`, the native plaquette
  mean lies within `localOscNorm · ρ^(n-2)/(1-ρ)` of one integer-box value that does not depend
  on `N` (`ρ = 18 tanh β`).
* `abs_plaqMean_sub_le`: two tori `N, N' > 2n+2` give means within `16 ρ^(n-2)/(1-ρ)`.

scope: "exploratory_research". classification: formalization of known strong-coupling mathematics.
-/

set_option autoImplicit false
noncomputable section

open scoped Classical
open MeasureTheory
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.YM.SU2WilsonMeasureAndGauge (SU2)
open MathIR.YM.SU2WilsonPhysicalMixingAndGap (Link4D Plaquette4D plaquetteLinks step4D)
open MathIR.YM.CanonicalStrongCouplingMixing hiding TorusLink TorusPlaq torusPlaqHolonomy torusStep
open MathIR.YM.SU24DTorusReflectionPositivityAndLargeField
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU2HaarWeylPushforward (halfReTr continuous_halfReTr halfReTr_mem_Icc)
open MathIR.YM.SU2DiamondPeriodicBoxSpecification
open MathIR.YM.SU2PeriodicIntegerBoxGeometry
open MathIR.YM.SU2PeriodicIntegerBoxComparison
open MathIR.YM.SU2NativePeriodicTranslatedEnergyTail

namespace NovemberBridge.DobrushinCubeSeedNative

/-- Continuity of a native plaquette holonomy. -/
theorem continuous_holonomy {N : ℕ} (p : TorusPlaq N) :
    Continuous (fun U : TorusLink N → SU2 => torusPlaqHolonomy U p) := by
  unfold torusPlaqHolonomy
  fun_prop

theorem continuous_halfTr_holonomy {N : ℕ} (p : TorusPlaq N) :
    Continuous (fun U : TorusLink N → SU2 => SU2.halfTr (torusPlaqHolonomy U p)) :=
  continuous_a0.comp (continuous_holonomy p)

/-- The negative bare plaquette defect, the exponent of the native weight per unit coupling. -/
def nativeAction (N : ℕ) [NeZero N] (U : TorusLink N → SU2) : ℝ :=
  -∑ p : TorusPlaq N, (1 - SU2.halfTr (torusPlaqHolonomy U p))

theorem continuous_nativeAction (N : ℕ) [NeZero N] : Continuous (nativeAction N) := by
  unfold nativeAction
  exact (continuous_finsetSum _ fun p _ => continuous_const.sub (continuous_halfTr_holonomy p)).neg

theorem hasDerivAt_log_torusWilsonZ (N : ℕ) [NeZero N] (β : ℝ) :
    HasDerivAt (fun b => Real.log (torusWilsonZ N b))
      (torusWilsonExpect N β (nativeAction N)) β := by
  have h := MathIR.YM.CompactLaplaceMoments.hasDerivAt_integral_weight_mul_exp
    (prodHaar (TorusLink N)) (fun _ => (1 : ℝ)) (nativeAction N) continuous_const
    (continuous_nativeAction N) β
  have hw (b : ℝ) (U : TorusLink N → SU2) :
      torusWilsonWeight N b U = Real.exp (b * nativeAction N U) := by
    unfold torusWilsonWeight nativeAction; ring_nf
  have hZ : (fun b : ℝ => ∫ U, (1 : ℝ) * Real.exp (b * nativeAction N U) ∂prodHaar (TorusLink N)) =
      fun b => torusWilsonZ N b := by
    funext b; unfold torusWilsonZ; simp only [one_mul, hw]
  rw [hZ] at h
  have hl := h.log (torusWilsonZ_pos N β).ne'
  convert hl using 1
  unfold torusWilsonExpect
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [hw, one_mul]; ring


open private translate holonomy_translate from MathIR.YM.SU2NativePeriodicTranslatedEnergyTail

/-- Native expectation of one plaquette's half-trace. -/
def plaqMean (N : ℕ) [NeZero N] (β : ℝ) (p : TorusPlaq N) : ℝ :=
  torusWilsonExpect N β (fun U => SU2.halfTr (torusPlaqHolonomy U p))

theorem integrable_mul_weight {N : ℕ} [NeZero N] (β : ℝ) {F : (TorusLink N → SU2) → ℝ}
    (hF : Continuous F) :
    Integrable (fun U => F U * torusWilsonWeight N β U) (prodHaar (TorusLink N)) := by
  have hw : Continuous (torusWilsonWeight N β) := by
    unfold torusWilsonWeight
    exact Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun p _ => continuous_const.sub (continuous_halfTr_holonomy p)))
  exact (hF.mul hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem expect_nativeAction (N : ℕ) [NeZero N] (β : ℝ) :
    torusWilsonExpect N β (nativeAction N) = ∑ p : TorusPlaq N, (plaqMean N β p - 1) := by
  have hZ := (torusWilsonZ_pos N β).ne'
  have hpt (U : TorusLink N → SU2) : nativeAction N U * torusWilsonWeight N β U =
      ∑ p : TorusPlaq N, (SU2.halfTr (torusPlaqHolonomy U p) * torusWilsonWeight N β U -
        torusWilsonWeight N β U) := by
    unfold nativeAction
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
  unfold torusWilsonExpect plaqMean torusWilsonExpect
  simp_rw [hpt]
  have h1 : Integrable (torusWilsonWeight N β) (prodHaar (TorusLink N)) := by
    simpa using integrable_mul_weight β (F := fun _ => (1:ℝ)) continuous_const
  rw [integral_finsetSum, Finset.sum_div]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_sub (integrable_mul_weight β (continuous_halfTr_holonomy p)) h1, sub_div]
    congr 1
    exact div_self hZ
  · intro p _
    exact (integrable_mul_weight β (continuous_halfTr_holonomy p)).sub h1

/-- Translation invariance: every plaquette of a given orientation has the same mean. -/
theorem plaqMean_translate (N : ℕ) [NeZero N] (β : ℝ) (x c : Torus4D N) (o : Orient4D) :
    plaqMean N β (x, o) = plaqMean N β (c, o) := by
  have h := torusWilsonExpect_translate β (x - c)
    (fun U => SU2.halfTr (torusPlaqHolonomy U (c, o)))
  unfold plaqMean
  rw [← h]
  congr 1
  funext U
  rw [holonomy_translate]
  congr 2
  change (x, o) = (c + (x - c), o)
  rw [add_sub_cancel]

theorem expect_nativeAction_eq (N : ℕ) [NeZero N] (β : ℝ) (c : Torus4D N) :
    torusWilsonExpect N β (nativeAction N) =
      ((2*N : ℕ) : ℝ)^4 * ∑ o : Orient4D, (plaqMean N β (c, o) - 1) := by
  rw [expect_nativeAction, Fintype.sum_prod_type]
  simp_rw [plaqMean_translate N β _ c]
  rw [Finset.sum_const, Finset.card_univ, card_torus4D, nsmul_eq_mul]
  push_cast; ring

/-- The integer plaquette at the origin with orientation `o`. -/
def originPlaq (o : Orient4D) : Plaquette4D := ⟨0, o.1.1, o.1.2, o.2⟩

/-- The half-trace of the origin plaquette as a local observable on `ℤ⁴`. -/
def plaqObs (o : Orient4D) : LocalObs4D where
  supp := Finset.univ.image (plaquetteLinks (originPlaq o))
  toFun ω := halfReTr (plaqHolonomy4D ω (originPlaq o))
  depends_only ω ω' h := by
    have hk (k : Fin 4) : ω (plaquetteLinks (originPlaq o) k) = ω' (plaquetteLinks (originPlaq o) k) :=
      h _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    unfold plaqHolonomy4D
    rw [hk 0, hk 1, hk 2, hk 3]
  continuous_restrict η := by
    unfold plaqHolonomy4D
    have hc (k : Fin 4) := continuous_extendBox_apply
      (Finset.univ.image (plaquetteLinks (originPlaq o))) η (plaquetteLinks (originPlaq o) k)
    exact continuous_halfReTr.comp ((((hc 0).mul (hc 1)).mul (hc 2).inv).mul (hc 3).inv)

theorem plaqLink_mem_cubeBox (o : Orient4D) (k : Fin 4) {n : ℕ} (hn : 1 ≤ n) :
    plaquetteLinks (originPlaq o) k ∈ cubeBox n := by
  rw [mem_cubeBox_iff]
  intro μ
  fin_cases k <;>
    simp [plaquetteLinks, originPlaq, step4D, Function.update_apply] <;>
    split_ifs <;> omega

theorem plaqObs_supp_subset (o : Orient4D) {n : ℕ} (hn : 1 ≤ n) : (plaqObs o).supp ⊆ cubeBox n := by
  intro e he
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp he
  exact plaqLink_mem_cubeBox o k hn

theorem localOscNorm_plaqObs_le (o : Orient4D) : localOscNorm (plaqObs o) ≤ 8 := by
  unfold localOscNorm
  have hb (e : (plaqObs o).supp) : coordOsc (fun ω : (plaqObs o).supp → SU2Mat =>
      (plaqObs o).toFun (extendBox (plaqObs o).supp (fun _ => 1) ω)) e ≤ 2 := by
    refine coordOsc_le fun ω u => ?_
    have h1 := halfReTr_mem_Icc (plaqHolonomy4D (extendBox (plaqObs o).supp (fun _ => 1) ω) (originPlaq o))
    have h2 := halfReTr_mem_Icc (plaqHolonomy4D (extendBox (plaqObs o).supp (fun _ => 1)
      (Function.update ω e u)) (originPlaq o))
    change |halfReTr _ - halfReTr _| ≤ 2
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hcard : Fintype.card (plaqObs o).supp ≤ 4 := by
    rw [Fintype.card_coe]
    exact (Finset.card_image_le).trans (by simp)
  calc _ ≤ ∑ _e : (plaqObs o).supp, (2 : ℝ) := Finset.sum_le_sum fun e _ => hb e
    _ = 2 * Fintype.card (plaqObs o).supp := by rw [Finset.sum_const, Finset.card_univ]; ring
    _ ≤ 8 := by have : (Fintype.card (plaqObs o).supp : ℝ) ≤ 4 := by exact_mod_cast hcard
                linarith

/-- The native plaquette observable is the box observable of `plaqObs`. -/
theorem native_plaq_eq_boxObservable {N n : ℕ} [NeZero N] (hn : 1 ≤ n) (o : Orient4D)
    (U : TorusLink N → SU2) :
    SU2.halfTr (torusPlaqHolonomy U (reducePlaq N n (originPlaq o))) =
      boxObservable n (plaqObs o) (U ∘ nativeActive N) := by
  rw [← pullbackMatrixField_halfTr]
  unfold boxObservable
  refine (plaqObs o).depends_only _ _ fun e he => ?_
  have he' := plaqObs_supp_subset o hn he
  let a := (activeCubeEquiv n).symm ⟨e, he'⟩
  have ha : reduceLink N n e = nativeActive N a := by
    simpa only [a, Equiv.apply_symm_apply] using reduce_activeCubeEquiv N n a
  simp only [extendBox, dif_pos he', matrixActiveFill, pullbackMatrixField, ha, Function.comp_apply]
  rfl

/-- **Box sandwich for one native plaquette.** -/
theorem plaqMean_mem_Icc {N n : ℕ} [NeZero N] (h : 2*n+2 < N) (hn : 1 ≤ n) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβlt : β < su2SharpDobrushinThreshold) (o : Orient4D) :
    let c := boxWilsonExp β (cubeBox n) (fun _ => 1) (plaqObs o).toFun
    let b := localOscNorm (plaqObs o) * ((18 * Real.tanh β) ^ (n-1-1) / (1 - 18 * Real.tanh β))
    plaqMean N β (reducePlaq N n (originPlaq o)) ∈ Set.Icc (c-b) (c+b) := by
  intro c b
  have hd : ∀ i ∈ (plaqObs o).supp, ∀ j ∈ innerBoundary (cubeBox n), n-1-1 ≤ link4DDist i j :=
    fun i hi j hj => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨r, hr⟩ : ∃ r : ℕ, r = 1 := ⟨1, rfl⟩
      have h1 := plaqLink_mem_cubeBox o k (n := r) (by omega)
      have h2 := dist_to_innerBoundary_cubeBox h1 hj
      omega
  have hm := (fullExpect_mem_integerBoxInterval h hβ0 hβlt (plaqObs o)
    (plaqObs_supp_subset o hn) hd (fun _ => 1)).1
  unfold plaqMean
  simp_rw [native_plaq_eq_boxObservable hn o]
  exact hm

/-- **Finite-size bound.** Two native tori larger than the same box give origin-plaquette means
within `16 ρ^(n-2)/(1-ρ)`, `ρ = 18 tanh β`. -/
theorem abs_plaqMean_sub_le {N N' n : ℕ} [NeZero N] [NeZero N'] (h : 2*n+2 < N) (h' : 2*n+2 < N')
    (hn : 1 ≤ n) {β : ℝ} (hβ0 : 0 ≤ β) (hβlt : β < su2SharpDobrushinThreshold) (o : Orient4D) :
    |plaqMean N β (reducePlaq N n (originPlaq o)) - plaqMean N' β (reducePlaq N' n (originPlaq o))| ≤
      16 * ((18 * Real.tanh β) ^ (n-1-1) / (1 - 18 * Real.tanh β)) := by
  obtain ⟨hρ0, hρ1⟩ := su2_sharp_dobrushin_contraction hβ0 hβlt
  have hq : 0 ≤ (18 * Real.tanh β) ^ (n-1-1) / (1 - 18 * Real.tanh β) :=
    div_nonneg (pow_nonneg hρ0 _) (by linarith)
  have h1 := plaqMean_mem_Icc h hn hβ0 hβlt o
  have h2 := plaqMean_mem_Icc h' hn hβ0 hβlt o
  have hb := mul_le_mul_of_nonneg_right (localOscNorm_plaqObs_le o) hq
  simp only [Set.mem_Icc] at h1 h2
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem torusWilsonZ_zero (N : ℕ) [NeZero N] : torusWilsonZ N 0 = 1 := by
  unfold torusWilsonZ torusWilsonWeight
  simp

end NovemberBridge.DobrushinCubeSeedNative

#print axioms NovemberBridge.DobrushinCubeSeedNative.hasDerivAt_log_torusWilsonZ
#print axioms NovemberBridge.DobrushinCubeSeedNative.expect_nativeAction_eq
#print axioms NovemberBridge.DobrushinCubeSeedNative.plaqMean_translate
#print axioms NovemberBridge.DobrushinCubeSeedNative.localOscNorm_plaqObs_le
#print axioms NovemberBridge.DobrushinCubeSeedNative.native_plaq_eq_boxObservable
#print axioms NovemberBridge.DobrushinCubeSeedNative.plaqMean_mem_Icc
#print axioms NovemberBridge.DobrushinCubeSeedNative.abs_plaqMean_sub_le
#print axioms NovemberBridge.DobrushinCubeSeedNative.torusWilsonZ_zero
