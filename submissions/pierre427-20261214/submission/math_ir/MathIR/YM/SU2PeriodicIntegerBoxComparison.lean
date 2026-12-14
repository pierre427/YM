import MathIR.YM.SU2PeriodicIntegerBoxGeometry
import MathIR.YM.SU2DiamondPeriodicBoxResampling

/-! # The integer-box exterior estimate on both true Wilson torus laws -/

open scoped Classical
open MeasureTheory Filter
open scoped Topology
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.YM.SU2WilsonMeasureAndGauge (SU2)
open MathIR.YM.SU2WilsonPhysicalMixingAndGap (Link4D)
open MathIR.YM.CanonicalStrongCouplingMixing hiding TorusLink TorusPlaq
open MathIR.YM.SU24DTorusReflectionPositivityAndLargeField
open MathIR.YM.SU2DiamondTorusDiagonalReflectionPositivityBridge
open MathIR.YM.SU2DiamondPeriodicPlaquetteIncidence (nativeEdge)
open MathIR.YM.SU2DiamondPeriodicBoxSpecification
open MathIR.YM.SU2DiamondPeriodicBoxResampling
open MathIR.YM.SU2PeriodicIntegerBoxGeometry
open MathIR.YM.CanonicalSU2WilsonTrunkBridge (continuous_gaugeToPhys)
open MathIR.YM.SU2CanonicalHaarWeylUnification (su2PhysicalEquivSU2Mat)

namespace MathIR.YM.SU2PeriodicIntegerBoxComparison

variable {N n : ℕ} [NeZero N]

omit [NeZero N] in
private theorem torusHolonomy_extend_off (U : TorusLink N → SU2)
    (u : ActiveLink (2*n+2) → SU2) (p : TorusPlaq N)
    (hp : p ∉ (boxPlaqs (cubeBox n)).image (reducePlaq N n)) :
    torusPlaqHolonomy (Function.extend (nativeActive N) u U) p = torusPlaqHolonomy U p := by
  have ho (k : Fin 4) :
      Function.extend (nativeActive N) u U (nativeEdge p k) = U (nativeEdge p k) := by
    apply Function.extend_apply'
    rintro ⟨a,ha⟩
    exact hp ((mem_nativeActive_plaquettes_iff (n := n) p).mp ⟨a,k,ha.symm⟩)
  change Function.extend (nativeActive N) u U (nativeEdge p 0) *
    Function.extend (nativeActive N) u U (nativeEdge p 1) *
    (Function.extend (nativeActive N) u U (nativeEdge p 2))⁻¹ *
    (Function.extend (nativeActive N) u U (nativeEdge p 3))⁻¹ =
      U (nativeEdge p 0) * U (nativeEdge p 1) * (U (nativeEdge p 2))⁻¹ * (U (nativeEdge p 3))⁻¹
  rw [ho 0, ho 1, ho 2, ho 3]

private noncomputable def outsideExponent (N n : ℕ) [NeZero N]
    (β : ℝ) (U : TorusLink N → SU2) : ℝ :=
  -β * (Fintype.card (TorusPlaq N) : ℝ) +
    β * ∑ p ∈ (Finset.univ \ (boxPlaqs (cubeBox n)).image (reducePlaq N n)),
      SU2.halfTr (torusPlaqHolonomy U p)

/-- The native full Boltzmann weight factors into the exact integer-box
weight and a positive factor independent of the active box fill. -/
theorem fullWeight_factor_box (h : 2*n+2 < N) (β : ℝ)
    (U : TorusLink N → SU2) (u : ActiveLink (2*n+2) → SU2) :
    torusWilsonWeight N β (Function.extend (nativeActive N) u U) =
      Real.exp (outsideExponent N n β U) *
        Real.exp (boxWilsonAction β (cubeBox n) (pullbackMatrixField n U) (matrixActiveFill u)) := by
  rw [← Real.exp_add, torusWilsonWeight, boxWilsonAction_activeFill h, outsideExponent]
  congr 1
  let P := (boxPlaqs (cubeBox n)).image (reducePlaq N n)
  let f := fun p => SU2.halfTr (torusPlaqHolonomy (Function.extend (nativeActive N) u U) p)
  let g := fun p => SU2.halfTr (torusPlaqHolonomy U p)
  have hs : ∑ p ∈ Finset.univ \ P, f p = ∑ p ∈ Finset.univ \ P, g p :=
    Finset.sum_congr rfl (fun p hp => congrArg SU2.halfTr
      (torusHolonomy_extend_off U u p (Finset.mem_sdiff.mp hp).2))
  have hsplit : (∑ p ∈ Finset.univ \ P, f p) + (∑ p ∈ P, f p) = ∑ p, f p :=
    Finset.sum_sdiff (Finset.subset_univ _)
  change -β * (∑ p : TorusPlaq N, (1 - f p)) =
    -β * (Fintype.card (TorusPlaq N) : ℝ) + β * (∑ p ∈ Finset.univ \ P, g p) +
      β * (∑ p ∈ P, f p)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← hsplit, hs]
  ring

/-- Read a fixed integer-lattice observable through the active-link and
group equivalence. The integer exterior here is a placeholder. -/
noncomputable def boxObservable (n : ℕ) (f : LocalObs4D) :
    (ActiveLink (2*n+2) → SU2) → ℝ :=
  fun u => f.toFun (extendBox (cubeBox n) (fun _ => 1) (matrixActiveFill u))

private theorem obs_exterior_independent (f : LocalObs4D) (hf : f.supp ⊆ cubeBox n)
    (η η' : Link4D → SU2Mat) (u : ↥(cubeBox n) → SU2Mat) :
    f.toFun (extendBox (cubeBox n) η u) = f.toFun (extendBox (cubeBox n) η' u) := by
  apply f.depends_only
  intro l hl
  simp only [extendBox, dif_pos (hf hl)]

/-- Normalizations and observable agree between the native frozen box
and the existing integer-lattice Wilson specification. -/
theorem nativeBoxExpect_eq_boxWilsonExp (h : 2*n+2 < N) (β : ℝ)
    (U : TorusLink N → SU2) (f : LocalObs4D) (hf : f.supp ⊆ cubeBox n) :
    nativeBoxExpect β U (boxObservable n f) =
      boxWilsonExp β (cubeBox n) (pullbackMatrixField n U) f.toFun := by
  let η := pullbackMatrixField n U
  let H := boxWilsonAction β (cubeBox n) η
  let G := fun u => f.toFun (extendBox (cubeBox n) η u)
  let c := Real.exp (outsideExponent N n β U)
  have hc : c ≠ 0 := (Real.exp_pos _).ne'
  have hg : Continuous G := f.continuous_on_box hf η
  have hw : Continuous (fun u => Real.exp (H u)) :=
    Real.continuous_exp.comp (continuous_boxWilsonAction β (cubeBox n) η)
  have hmp := matrixActiveFill_measurePreserving n
  have transfer (K : (↥(cubeBox n) → SU2Mat) → ℝ) (hK : Continuous K) :
      (∫ u, K (matrixActiveFill u) ∂dProdHaar (ActiveLink (2*n+2))) =
        ∫ u, K u ∂productHaar ↥(cubeBox n) := by
    rw [← integral_map hmp.measurable.aemeasurable hK.measurable.aestronglyMeasurable, hmp.map_eq]
  have htest (u : ActiveLink (2*n+2) → SU2) : boxObservable n f u = G (matrixActiveFill u) :=
    obs_exterior_independent f hf _ _ _
  have hweight (u : ActiveLink (2*n+2) → SU2) :
      torusWilsonWeight N β (Function.extend (nativeActive N) u U) =
        c * Real.exp (H (matrixActiveFill u)) :=
    fullWeight_factor_box h β U u
  change ((∫ u, boxObservable n f u * torusWilsonWeight N β (Function.extend (nativeActive N) u U)
      ∂dProdHaar (ActiveLink (2*n+2))) /
      ∫ u, torusWilsonWeight N β (Function.extend (nativeActive N) u U)
        ∂dProdHaar (ActiveLink (2*n+2))) = _
  simp_rw [htest, hweight, ← mul_assoc, mul_comm _ c, mul_assoc]
  rw [integral_const_mul, integral_const_mul, mul_div_mul_left _ _ hc]
  rw [transfer (fun u => G u * Real.exp (H u)) (hg.mul hw), transfer _ hw]
  change _ = ∫ u, G u * (Real.exp (H u) / tiltZ (productHaar ↥(cubeBox n)) H)
    ∂productHaar ↥(cubeBox n)
  simp only [← mul_div_assoc, integral_div, tiltZ]

/-- The existing small-beta exterior-insensitivity estimate now encloses
both full Wilson expectations for the same integer-lattice observable. -/
theorem fullExpect_mem_integerBoxInterval (h : 2*n+2 < N)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβlt : β < su2SharpDobrushinThreshold)
    (f : LocalObs4D) (hf : f.supp ⊆ cubeBox n) {d : ℕ}
    (hd : ∀ i ∈ f.supp, ∀ j ∈ innerBoundary (cubeBox n), d ≤ link4DDist i j)
    (η : Link4D → SU2Mat) :
    let c := boxWilsonExp β (cubeBox n) η f.toFun
    let b := localOscNorm f * ((18 * Real.tanh β) ^ d / (1 - 18 * Real.tanh β))
    torusWilsonExpect N β (fun U => boxObservable n f (U ∘ nativeActive N)) ∈ Set.Icc (c-b) (c+b) ∧
    diamondWilsonExpect β untwistedSign (fun U => boxObservable n f (U ∘ diamondActive N))
      ∈ Set.Icc (c-b) (c+b) := by
  dsimp only
  have hF : Continuous (boxObservable n f) :=
    (f.continuous_on_box hf (fun _ => 1)).comp (continuous_pi (fun i =>
      su2PhysicalEquivSU2Mat.continuous.comp (continuous_gaugeToPhys.comp (continuous_apply _))))
  apply torusWilsonExpect_mem_Icc_of_nativeBoxExpect_mem_Icc h β _ hF
  intro U
  rw [nativeBoxExpect_eq_boxWilsonExp h β U f hf]
  have hb := abs_le.mp (box_wilson_bc_insensitivity hβ0 hβlt f hf hd
    (pullbackMatrixField n U) η)
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- The disagreement of the two full expectations is at most twice the
integer-box boundary error. The bound depends on the distance of the
observable support to the active boundary, with no full-volume factor. -/
theorem fullExpect_difference_le (h : 2*n+2 < N)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβlt : β < su2SharpDobrushinThreshold)
    (f : LocalObs4D) (hf : f.supp ⊆ cubeBox n) {d : ℕ}
    (hd : ∀ i ∈ f.supp, ∀ j ∈ innerBoundary (cubeBox n), d ≤ link4DDist i j) :
    |torusWilsonExpect N β (fun U => boxObservable n f (U ∘ nativeActive N)) -
      diamondWilsonExpect β untwistedSign (fun U => boxObservable n f (U ∘ diamondActive N))| ≤
      2 * (localOscNorm f * ((18 * Real.tanh β) ^ d / (1 - 18 * Real.tanh β))) := by
  obtain ⟨⟨hnl,hnu⟩, ⟨hdl,hdu⟩⟩ := fullExpect_mem_integerBoxInterval h hβ0 hβlt f hf hd (fun _ => 1)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

local instance (k : ℕ) : NeZero (2*k+3) := ⟨by omega⟩

/-- The periodic-volume sequence associated to the centered integer boxes.
The native half-period is `2k + 3` at integer-box radius `k`. -/
noncomputable def nativeExhaustionExpect (β : ℝ) (f : LocalObs4D) (k : ℕ) : ℝ :=
  torusWilsonExpect (2*k+3) β (fun U => boxObservable k f (U ∘ nativeActive (2*k+3)))

/-- The corresponding equal-period diamond-volume sequence. -/
noncomputable def diamondExhaustionExpect (β : ℝ) (f : LocalObs4D) (k : ℕ) : ℝ :=
  diamondWilsonExpect β untwistedSign (fun U => boxObservable k f (U ∘ diamondActive (2*k+3)))

/-- The two actual torus exhaustions converge to the same canonical
infinite-volume expectation for every local observable in the existing
quantitative strong-coupling range. -/
theorem tendsto_torusExhaustionExpect {β : ℝ} (hβ0 : 0 ≤ β)
    (hβlt : β < su2SharpDobrushinThreshold) (f : LocalObs4D) :
    Tendsto (nativeExhaustionExpect β f) atTop (𝓝 (infiniteVolumeWilsonExp β f)) ∧
    Tendsto (diamondExhaustionExpect β f) atTop (𝓝 (infiniteVolumeWilsonExp β f)) := by
  obtain ⟨R, hR⟩ := exists_radius_of_finset f.supp
  let ρ := 18 * Real.tanh β
  let B := fun k : ℕ => localOscNorm f * (ρ ^ (k-R-1) / (1-ρ))
  let C := fun k : ℕ => boxWilsonExp β (cubeBox k) (fun _ => 1) f.toFun
  have hC : Tendsto C atTop (𝓝 (infiniteVolumeWilsonExp β f)) :=
    tendsto_infiniteVolumeWilsonExp hβ0 hβlt f (fun _ _ => 1)
  obtain ⟨hρ0,hρ1⟩ := su2_sharp_dobrushin_contraction hβ0 hβlt
  have hshift : Tendsto (fun k : ℕ => k-R-1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨b+R+1, fun k hk => by omega⟩
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp hshift
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa [B, Function.comp_def] using (hpow.div_const (1-ρ)).const_mul (localOscNorm f)
  have hl : Tendsto (fun k => C k - B k) atTop (𝓝 (infiniteVolumeWilsonExp β f)) := by
    simpa only [sub_zero] using hC.sub hB
  have hu : Tendsto (fun k => C k + B k) atTop (𝓝 (infiniteVolumeWilsonExp β f)) := by
    simpa only [add_zero] using hC.add hB
  have hI : ∀ᶠ k : ℕ in atTop,
      nativeExhaustionExpect β f k ∈ Set.Icc (C k - B k) (C k + B k) ∧
      diamondExhaustionExpect β f k ∈ Set.Icc (C k - B k) (C k + B k) := by
    filter_upwards [eventually_ge_atTop R] with k hk
    exact fullExpect_mem_integerBoxInterval (by omega : 2*k+2 < 2*k+3)
      hβ0 hβlt f (hR.trans (cubeBox_mono hk))
      (fun i hi j hj => dist_to_innerBoundary_cubeBox (hR hi) hj) (fun _ => 1)
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
      (hI.mono (fun _ hk => hk.1.1)) (hI.mono (fun _ hk => hk.1.2)),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
      (hI.mono (fun _ hk => hk.2.1)) (hI.mono (fun _ hk => hk.2.2))⟩

#print axioms fullWeight_factor_box
#print axioms nativeBoxExpect_eq_boxWilsonExp
#print axioms fullExpect_difference_le
#print axioms tendsto_torusExhaustionExpect

end MathIR.YM.SU2PeriodicIntegerBoxComparison
