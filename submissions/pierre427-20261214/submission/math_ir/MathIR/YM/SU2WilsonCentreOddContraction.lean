import MathIR.YM.SU2WilsonWindingCentreCrossing
import MathIR.YM.SU2ToronCapTwoTime

/-!
# Center-odd contraction on the stationary Wilson slice

Pairing a final slice with its center transform cancels the vacuum and
spatial-action contributions in the likelihood ratio. The remaining
kinetic comparison charges only the transverse seam area.
-/

set_option autoImplicit false

namespace MathIR.YM.SU2WilsonCentreOddContraction

open MeasureTheory
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.BridgeOneSoftModes
open MathIR.YM.SU2HaarWeylPushforward (halfReTr)
open MathIR.YM.SU2SlabLocalDensityRatio
open MathIR.YM.SU2WilsonPacketSlowModeExclusion
  (principalEigenpair_psi0_symm_invariant l2Inner_eq_zero_of_even_odd plaqPacket)
open MathIR.YM.SU2WilsonWindingOrbitChord
open MathIR.YM.SU2WilsonWindingCentreCrossing
open MathIR.YM.R2ZeroModeH2TransverseBandBridge (groundStateMeasure_open_pos indicatorObs)
open MathIR.YM.R2ZeroModeH2CoarseTransitionBridge (doobMarkovOp_iterate_nonneg)
open MathIR.YM.SU2ToronCapTwoTime (rectangleFlow sq_real_measure_le_rectangleFlow)
open MathIR.YM.SU2WilsonNestedBlockingInstantiation (doobDissip)

noncomputable section

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "S" => spatialTorus3D L
local notation "Cfg" => SpatialConfig S
local notation "Obs" => BoundedMeasurableObs Cfg
local notation "T[" d "," c "]" => flipOn (centreSet d c)

/-- A ratio bound of exp(2 β L²) gives this signed-to-positive kernel bound. -/
def oddSeamFactor (L : ℕ) (β : ℝ) : ℝ :=
  (Real.exp (2 * β * (L : ℝ)^2) - 1) / (Real.exp (2 * β * (L : ℝ)^2) + 1)

theorem oddSeamFactor_eq_tanh (L : ℕ) (β : ℝ) :
    oddSeamFactor L β = Real.tanh (β * (L : ℝ)^2) := by
  let x := β * (L : ℝ)^2
  have hx : 2 * β * (L : ℝ)^2 = x + x := by dsimp [x]; ring
  unfold oddSeamFactor
  rw [hx, Real.exp_add, Real.tanh_eq, Real.exp_neg]
  have he : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have heSum : Real.exp x + (Real.exp x)⁻¹ ≠ 0 := by positivity
  have heSq : Real.exp x * Real.exp x + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem oddSeamFactor_nonneg (L : ℕ) (hβ : 0 ≤ β) : 0 ≤ oddSeamFactor L β := by
  unfold oddSeamFactor
  exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (by positivity)

theorem one_sub_oddSeamFactor (L : ℕ) (β : ℝ) :
    1 - oddSeamFactor L β = 2 / (Real.exp (2 * β * (L : ℝ)^2) + 1) := by
  unfold oddSeamFactor
  have h : Real.exp (2 * β * (L : ℝ)^2) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem oddSeamFactor_lt_one (L : ℕ) (β : ℝ) : oddSeamFactor L β < 1 := by
  have h : 0 < 1 - oddSeamFactor L β := by
    rw [one_sub_oddSeamFactor]
    positivity
  exact sub_pos.mp h

/-- The all-layer kinetic cap can certify at most this logarithmic lattice
rate. This estimates the cap itself, independently of the actual spectrum. -/
theorem neg_log_oddSeamFactor_pow_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ} (hβ : 1 ≤ β) :
    -Real.log (oddSeamFactor L β ^ L) ≤
      4 * (L : ℝ) * Real.exp (-(2 * β * (L : ℝ)^2)) := by
  let x := 2 * β * (L : ℝ)^2
  let e := Real.exp x
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hx : 2 ≤ x := by
    dsimp [x]
    nlinarith [mul_nonneg (sub_nonneg.mpr hβ) (sq_nonneg (L : ℝ))]
  have he : 2 ≤ e := by
    dsimp [e]
    linarith [Real.add_one_le_exp x]
  have he₁ : 0 < e - 1 := by linarith
  have he₂ : 0 < e + 1 := by linarith
  have hq : 0 < oddSeamFactor L β := div_pos he₁ he₂
  have hlog : -Real.log (oddSeamFactor L β) ≤ 4 * Real.exp (-x) := by
    rw [← Real.log_inv]
    refine (Real.log_le_sub_one_of_pos (inv_pos.mpr hq)).trans ?_
    change ((e - 1) / (e + 1))⁻¹ - 1 ≤ 4 * Real.exp (-x)
    rw [inv_div, Real.exp_neg]
    change (e + 1) / (e - 1) - 1 ≤ 4 * e⁻¹
    rw [← div_eq_mul_inv, div_sub_one he₁.ne']
    apply (div_le_div_iff₀ he₁ (by linarith : 0 < e)).2
    linarith
  rw [Real.log_pow, ← mul_neg]
  exact (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg L)).trans
    (by dsimp [x]; ring_nf; exact le_rfl)

open Filter Topology in
/-- At a positive physical box size, the decay rate certified by the product
of coarse seam-area factors vanishes as the longitudinal side grows. -/
theorem tendsto_neg_log_oddSeamFactor_pow_div_mesh
    {n : ℕ → ℕ} {a β : ℕ → ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hn : Tendsto n atTop atTop)
    (hn₁ : ∀ k, 1 ≤ n k) (ha : ∀ k, 0 < a k) (hβ : ∀ k, 1 ≤ β k)
    (hsize : ∀ k, ℓ ≤ a k * (n k : ℝ)) :
    Tendsto (fun k => -Real.log (oddSeamFactor (n k) (β k) ^ n k) / a k)
      atTop (𝓝 0) := by
  have hnR : Tendsto (fun k => (n k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hu : Tendsto (fun k => (4 / ℓ) * ((n k : ℝ)^2 * Real.exp (-(n k : ℝ))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      tendsto_const_nhds.mul ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hnR)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  · intro k
    apply div_nonneg _ (ha k).le
    exact neg_nonneg.mpr (Real.log_nonpos
      (pow_nonneg (oddSeamFactor_nonneg _ (by linarith [hβ k])) _)
      (pow_le_one₀ (oddSeamFactor_nonneg _ (by linarith [hβ k]))
        (oddSeamFactor_lt_one _ _).le))
  · intro k
    have hn' : (1 : ℝ) ≤ n k := by exact_mod_cast hn₁ k
    have hx : (n k : ℝ) ≤ 2 * β k * (n k : ℝ)^2 := by
      have hh := mul_nonneg (sub_nonneg.mpr (hβ k)) (sq_nonneg (n k : ℝ))
      nlinarith
    have hscale : 1 / a k ≤ (n k : ℝ) / ℓ := by
      apply (div_le_div_iff₀ (ha k) hℓ).2
      simpa only [one_mul, mul_one, mul_comm] using hsize k
    calc
      _ ≤ (4 * (n k : ℝ) * Real.exp (-(2 * β k * (n k : ℝ)^2))) / a k :=
        div_le_div_of_nonneg_right (neg_log_oddSeamFactor_pow_le (hn₁ k) (hβ k)) (ha k).le
      _ = (4 * (n k : ℝ) * Real.exp (-(2 * β k * (n k : ℝ)^2))) * (1 / a k) := by ring
      _ ≤ (4 * (n k : ℝ) * Real.exp (-(n k : ℝ))) * ((n k : ℝ) / ℓ) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hx)) (by positivity))
          hscale (one_div_nonneg.mpr (ha k).le) (by positivity)
      _ = _ := by ring

open Filter Topology in
/-- The coarse all-layer cap eventually exceeds every cap corresponding to
a fixed positive physical decay rate at this box scale. -/
theorem eventually_exp_neg_rate_mesh_lt_oddSeamFactor_pow
    {n : ℕ → ℕ} {a β : ℕ → ℝ} {ℓ M : ℝ} (hℓ : 0 < ℓ) (hM : 0 < M)
    (hn : Tendsto n atTop atTop)
    (hn₁ : ∀ k, 1 ≤ n k) (ha : ∀ k, 0 < a k) (hβ : ∀ k, 1 ≤ β k)
    (hsize : ∀ k, ℓ ≤ a k * (n k : ℝ)) :
    ∀ᶠ k in atTop, Real.exp (-M * a k) < oddSeamFactor (n k) (β k) ^ n k := by
  have hlimit := tendsto_neg_log_oddSeamFactor_pow_div_mesh hℓ hn hn₁ ha hβ hsize
  filter_upwards [hlimit.eventually_lt_const hM] with k hk
  have hn' : (0 : ℝ) < n k := by exact_mod_cast (show 0 < n k by have := hn₁ k; omega)
  have hβ' : 0 < β k := by linarith [hβ k]
  have hq : 0 < oddSeamFactor (n k) (β k) := by
    unfold oddSeamFactor
    exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))) (by positivity)
  have hlog := (div_lt_iff₀ (ha k)).mp hk
  rw [← Real.exp_log (pow_pos hq (n k))]
  exact Real.exp_lt_exp.mpr (by linarith)

private theorem psi0_centreSeam (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (d : Fin 3) (c : Fin L) (U : Cfg) :
    E.ψ0 (T[d,c] U) = E.ψ0 U :=
  principalEigenpair_psi0_symm_invariant hβ E
    (measurePreserving_flipOn (centreSet d c)).measurable
    (measurePreserving_flipOn (centreSet d c))
    (wilsonTransferKernel_flipOn (centreSet d c) (centreSet_plaqEven d c) β) U

/-- The log likelihood change under the endpoint seam is exactly the
change of the temporal kinetic term. -/
theorem doobKernel_centreSeam_eq (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (d : Fin 3) (c : Fin L) (U V : Cfg) :
    doobKernel E U (T[d,c] V) =
      Real.exp (β * (interSliceKinetic S U (T[d,c] V) - interSliceKinetic S U V)) *
        doobKernel E U V := by
  unfold doobKernel wilsonTransferKernel
  rw [psi0_centreSeam E hβ d c, spatialWilsonAction_flipOn _ (centreSet_plaqEven d c)]
  have he : Real.exp (β * interSliceKinetic S U (T[d,c] V)) =
      Real.exp (β * (interSliceKinetic S U (T[d,c] V) - interSliceKinetic S U V)) *
        Real.exp (β * interSliceKinetic S U V) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  simp only [div_eq_mul_inv]
  ring

private theorem doobKernel_centreSeam_both (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (d : Fin 3) (c : Fin L) (U V : Cfg) :
    doobKernel E (T[d,c] U) (T[d,c] V) = doobKernel E U V := by
  unfold doobKernel
  rw [psi0_centreSeam E hβ d c, psi0_centreSeam E hβ d c,
    wilsonTransferKernel_flipOn _ (centreSet_plaqEven d c)]

/-- A single endpoint seam charges only its transverse kinetic area. -/
theorem centreSeam_kernel_ratio (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (d : Fin 3) (c : Fin L) (U V : Cfg) :
    doobKernel E U (T[d,c] V) ≤
      Real.exp (2 * β * (L : ℝ)^2) * doobKernel E U V := by
  rw [doobKernel_centreSeam_eq E hβ d c]
  refine mul_le_mul_of_nonneg_right ?_ (doobKernel_pos E _ _).le
  have h := (kinetic_start_tilt_bounds hβ V (T[d,c] V) U).2
  rw [interSliceKinetic_symm S (T[d,c] V) U, interSliceKinetic_symm S V U,
    edgeChordSum_centreSeam] at h
  rw [show β * (2 * (L : ℝ)^2) = 2 * β * (L : ℝ)^2 by ring] at h
  exact h

/-- On the odd sector the paired kernel has transverse-area domination. -/
theorem abs_doobKernel_centreSeam_sub_le (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (d : Fin 3) (c : Fin L) (U V : Cfg) :
    |doobKernel E U V - doobKernel E U (T[d,c] V)| ≤
      oddSeamFactor L β * (doobKernel E U V + doobKernel E U (T[d,c] V)) := by
  let a := doobKernel E U V
  let b := doobKernel E U (T[d,c] V)
  let r := Real.exp (2 * β * (L : ℝ)^2)
  have hb : b ≤ r * a := centreSeam_kernel_ratio E hβ d c U V
  have ha : a ≤ r * b := by
    simpa only [flipOn_flipOn] using centreSeam_kernel_ratio E hβ d c U (T[d,c] V)
  have hr : 0 < r + 1 := by dsimp [r]; positivity
  change |a - b| ≤ ((r-1)/(r+1)) * (a+b)
  rw [div_mul_eq_mul_div]
  refine (le_div_iff₀ hr).mpr ?_
  by_cases h : 0 ≤ a-b
  · rw [abs_of_nonneg h]
    linarith only [ha]
  · rw [abs_of_neg (lt_of_not_ge h)]
    linarith only [hb]

private def absObs (f : Obs) : Obs where
  toFun U := |f U|
  measurable' := f.measurable'.abs
  bounded' := by
    obtain ⟨C, hC⟩ := f.bounded'
    exact ⟨C, fun U => by change abs (abs (f.toFun U)) ≤ C; rw [abs_abs]; exact hC U⟩

private theorem integral_doobKernel_centreSeam (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (d : Fin 3) (c : Fin L) (U : Cfg) (f : Obs) :
    (∫ V, doobKernel E U (T[d,c] V) * f (T[d,c] V) ∂(groundStateMeasure E)) =
      ∫ V, doobKernel E U V * f V ∂(groundStateMeasure E) := by
  have hM := measurePreserving_centreSeam E hβ d c
  have hm : Measurable (fun V => doobKernel E U V * f V) :=
    ((doobKernelBM E).measurable'.comp (measurable_const.prodMk measurable_id)).mul f.measurable'
  rw [← integral_map hM.measurable.aemeasurable hm.aestronglyMeasurable, hM.map_eq]

/-- The actual Doob transfer preserves either center parity. -/
theorem doobMarkovOp_preserves_centreParity (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (d : Fin 3) (c : Fin L) (f : Obs) (s : ℝ)
    (hf : ∀ U, f (T[d,c] U) = s * f U) (U : Cfg) :
    doobMarkovOp E f (T[d,c] U) = s * doobMarkovOp E f U := by
  rw [doobMarkovOp_eq_kernelOp]
  change (∫ V, doobKernel E (T[d,c] U) V * f V ∂(groundStateMeasure E)) =
    s * ∫ V, doobKernel E U V * f V ∂(groundStateMeasure E)
  rw [← integral_doobKernel_centreSeam E hβ d c (T[d,c] U) f, ← integral_const_mul]
  congr 1
  funext V
  rw [doobKernel_centreSeam_both E hβ d c, hf]
  ring

/-- A uniform pointwise bound on the signed transfer by the positive one. -/
private theorem abs_doobMarkovOp_centreOdd_le (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (d : Fin 3) (c : Fin L) (f : Obs)
    (hf : ∀ U, f (T[d,c] U) = -f U) (U : Cfg) :
    |doobMarkovOp E f U| ≤ oddSeamFactor L β * doobMarkovOp E (absObs f) U := by
  let π := groundStateMeasure E
  let K := doobKernel E
  let ρ := oddSeamFactor L β
  have hf₁ : Integrable (fun V => K U V * f V) π :=
    kernelOp_integrable_right π (doobKernelBM E) f U
  have hg₁ : Integrable (fun V => K U V * |f V|) π :=
    kernelOp_integrable_right π (doobKernelBM E) (absObs f) U
  have hm : MeasurePreserving (T[d,c]) π π := measurePreserving_centreSeam E hβ d c
  have hf₂ : Integrable (fun V => K U (T[d,c] V) * f V) π := by
    have hh := hm.integrable_comp_of_integrable hf₁
    change Integrable (fun V => K U (T[d,c] V) * f (T[d,c] V)) π at hh
    simp only [hf, mul_neg] at hh
    change Integrable (-(fun V => K U (T[d,c] V) * f V)) π at hh
    simpa only [neg_neg] using hh.neg
  have hg₂ : Integrable (fun V => K U (T[d,c] V) * |f V|) π := by
    have hh := hm.integrable_comp_of_integrable hg₁
    change Integrable (fun V => K U (T[d,c] V) * |f (T[d,c] V)|) π at hh
    simpa only [hf, abs_neg] using hh
  have hfSwap := integral_doobKernel_centreSeam E hβ d c U f
  have hgSwap := integral_doobKernel_centreSeam E hβ d c U (absObs f)
  change (∫ V, K U (T[d,c] V) * f (T[d,c] V) ∂π) = ∫ V, K U V * f V ∂π at hfSwap
  change (∫ V, K U (T[d,c] V) * |f (T[d,c] V)| ∂π) = ∫ V, K U V * |f V| ∂π at hgSwap
  simp only [hf, mul_neg, integral_neg] at hfSwap
  simp only [hf, abs_neg] at hgSwap
  have hS : Integrable (fun V => (K U V - K U (T[d,c] V)) * f V) π := by
    simp only [sub_mul]
    exact hf₁.sub hf₂
  have hA : Integrable (fun V => (K U V + K U (T[d,c] V)) * |f V|) π := by
    simp only [add_mul]
    exact hg₁.add hg₂
  have hSide : (∫ V, (K U V - K U (T[d,c] V)) * f V ∂π) =
      2 * ∫ V, K U V * f V ∂π := by
    simp_rw [sub_mul]
    rw [integral_sub hf₁ hf₂]
    linarith only [hfSwap]
  have hAbsSide : (∫ V, (K U V + K U (T[d,c] V)) * |f V| ∂π) =
      2 * ∫ V, K U V * |f V| ∂π := by
    simp_rw [add_mul]
    rw [integral_add hg₁ hg₂, hgSwap]
    ring
  have hbound : |∫ V, (K U V - K U (T[d,c] V)) * f V ∂π| ≤
      ρ * ∫ V, (K U V + K U (T[d,c] V)) * |f V| ∂π := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    refine integral_mono hS.abs (hA.const_mul ρ) fun V => ?_
    rw [abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_doobKernel_centreSeam_sub_le E hβ d c U V)
      (abs_nonneg _)
  rw [hSide, hAbsSide, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hbound
  rw [doobMarkovOp_eq_kernelOp E f, doobMarkovOp_eq_kernelOp E (absObs f)]
  change |∫ V, K U V * f V ∂π| ≤ ρ * ∫ V, K U V * |f V| ∂π
  linarith only [hbound]

/-- Squared stationary L² contraction for the actual center-odd Wilson transfer. -/
theorem doobMarkovOp_l2NormSq_centreOdd_le (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (d : Fin 3) (c : Fin L) (f : Obs)
    (hf : ∀ U, f (T[d,c] U) = -f U) :
    l2NormSq (groundStateMeasure E) (doobMarkovOp E f) ≤
      (oddSeamFactor L β)^2 * l2NormSq (groundStateMeasure E) f := by
  let π := groundStateMeasure E
  let g := absObs f
  let ρ := oddSeamFactor L β
  have hL2 : l2NormSq π (doobMarkovOp E g) ≤ l2NormSq π g := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (doobMarkovOp_l2_contraction E g) 2
    simpa only [l2Norm, Real.sq_sqrt (l2NormSq_nonneg _ _)] using h
  have habs : l2NormSq π g = l2NormSq π f := by
    unfold l2NormSq
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun U => sq_abs (f U)
  calc
    _ ≤ ρ^2 * l2NormSq π (doobMarkovOp E g) := by
      unfold l2NormSq
      rw [← integral_const_mul]
      refine integral_mono (((doobMarkovOp E f).pow 2).integrable π)
        ((((doobMarkovOp E g).pow 2).integrable π).const_mul (ρ^2)) fun U => ?_
      rw [← mul_pow]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (abs_doobMarkovOp_centreOdd_le E hβ d c f hf U) 2
    _ ≤ _ := by rw [← habs]; exact mul_le_mul_of_nonneg_left hL2 (sq_nonneg _)

theorem doobMarkovOp_iterate_preserves_centreOdd (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (d : Fin 3) (c : Fin L) (k : ℕ) (f : Obs)
    (hf : ∀ U, f (T[d,c] U) = -f U) (U : Cfg) :
    (doobMarkovOp E)^[k] f (T[d,c] U) = -(doobMarkovOp E)^[k] f U := by
  induction k generalizing U with
  | zero => exact hf U
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hi (V : Cfg) : (doobMarkovOp E)^[k] f (T[d,c] V) =
        (-1 : ℝ) * (doobMarkovOp E)^[k] f V := by
      rw [ih V, neg_one_mul]
    simpa only [neg_one_mul] using
      doobMarkovOp_preserves_centreParity E hβ d c ((doobMarkovOp E)^[k] f) (-1) hi U

/-- The normalized lagged Wilson transfer contracts the same odd sector at
every step. -/
theorem doobMarkovOp_iterate_l2NormSq_centreOdd_le (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (d : Fin 3) (c : Fin L) (k : ℕ) (f : Obs)
    (hf : ∀ U, f (T[d,c] U) = -f U) :
    l2NormSq (groundStateMeasure E) ((doobMarkovOp E)^[k] f) ≤
      ((oddSeamFactor L β)^2)^k * l2NormSq (groundStateMeasure E) f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc
      _ ≤ (oddSeamFactor L β)^2 *
          l2NormSq (groundStateMeasure E) ((doobMarkovOp E)^[k] f) :=
        doobMarkovOp_l2NormSq_centreOdd_le E hβ d c _
          (doobMarkovOp_iterate_preserves_centreOdd E hβ d c k f hf)
      _ ≤ (oddSeamFactor L β)^2 *
          (((oddSeamFactor L β)^2)^k * l2NormSq (groundStateMeasure E) f) :=
        mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = _ := by rw [pow_succ]; ring

/-- A transverse-area lower bound on the actual Wilson lagged Dirichlet
form of bounded center-odd tests. -/
theorem doobDissip_centreOdd_ge (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (d : Fin 3) (c : Fin L) (k : ℕ) (f : Obs)
    (hf : ∀ U, f (T[d,c] U) = -f U) :
    (1 - (oddSeamFactor L β)^k) * l2NormSq (groundStateMeasure E) f ≤ doobDissip E k f := by
  let π := groundStateMeasure E
  let g := (doobMarkovOp E)^[k] f
  let q := (oddSeamFactor L β)^k
  have hq : 0 ≤ q := pow_nonneg (oddSeamFactor_nonneg L hβ) _
  have hL2 : l2Norm π g ≤ q * l2Norm π f := by
    have h := doobMarkovOp_iterate_l2NormSq_centreOdd_le E hβ d c k f hf
    rw [← pow_mul, mul_comm 2, pow_mul] at h
    unfold l2Norm
    calc
      _ ≤ Real.sqrt (q^2 * l2NormSq π f) := Real.sqrt_le_sqrt h
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq]
  have hinner : l2Inner π f g ≤ q * l2NormSq π f := by
    calc
      _ ≤ |l2Inner π f g| := le_abs_self _
      _ ≤ l2Norm π f * l2Norm π g := abs_l2Inner_le π f g
      _ ≤ l2Norm π f * (q * l2Norm π f) :=
        mul_le_mul_of_nonneg_left hL2 (Real.sqrt_nonneg _)
      _ = _ := by rw [← l2Norm_sq]; ring
  unfold doobDissip
  rw [l2Inner_sub_right, l2Inner_self_eq_l2NormSq]
  change (1 - q) * l2NormSq π f ≤ l2NormSq π f - l2Inner π f g
  linarith only [hinner]

/-- A nonzero center-odd eigenmode of the normalized Wilson transfer has
absolute eigenvalue at most the transverse-area coefficient. -/
theorem abs_centreOdd_eigenvalue_le (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (d : Fin 3) (c : Fin L) (f : Obs) (r : ℝ)
    (hf : ∀ U, f (T[d,c] U) = -f U)
    (hnz : 0 < l2NormSq (groundStateMeasure E) f)
    (heig : doobMarkovOp E f = r • f) : |r| ≤ oddSeamFactor L β := by
  let π := groundStateMeasure E
  have h := doobMarkovOp_l2NormSq_centreOdd_le E hβ d c f hf
  rw [heig] at h
  have hscale : l2NormSq π (r • f) = r^2 * l2NormSq π f := by
    unfold l2NormSq
    rw [← integral_const_mul]
    congr 1
    funext U
    change (r * f U)^2 = r^2 * (f U)^2
    ring
  change l2NormSq π (r • f) ≤ (oddSeamFactor L β)^2 * l2NormSq π f at h
  rw [hscale] at h
  have hs := le_of_mul_le_mul_right h hnz
  have hh : |r|^2 ≤ (oddSeamFactor L β)^2 := by simpa only [sq_abs] using hs
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (oddSeamFactor_nonneg L hβ) hh

/-- The winding observable supplies a nonzero gauge-invariant odd test on
the actual stationary Wilson slice. -/
theorem meanWindingObs_l2NormSq_pos (E : PrincipalEigenpair S β) (d : Fin 3) :
    0 < l2NormSq (groundStateMeasure E) (meanWindingObs d) := by
  by_contra! h
  have hz := le_antisymm h (l2NormSq_nonneg _ _)
  have hs := (integral_eq_zero_iff_of_nonneg (fun U => sq_nonneg (meanWinding d U))
    (((meanWindingObs d).pow 2).integrable (groundStateMeasure E))).mp hz
  have hae : ∀ᵐ U ∂(groundStateMeasure E), meanWinding d U = 0 := by
    filter_upwards [hs] with U hU
    exact sq_eq_zero_iff.mp hU
  rw [ae_iff] at hae
  have hopen : IsOpen {U : Cfg | meanWinding d U ≠ 0} :=
    isOpen_ne_fun (continuous_meanWinding d) continuous_const
  have hnz : {U : Cfg | meanWinding d U ≠ 0}.Nonempty := by
    refine ⟨fun _ => 1, ?_⟩
    change meanWinding d (fun _ => 1) ≠ 0
    rw [meanWinding_one]
    exact one_ne_zero
  exact (groundStateMeasure_open_pos E hopen hnz).ne' hae

theorem doobDissip_meanWinding_ge (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (d : Fin 3) (k : ℕ) :
    (1 - (oddSeamFactor L β)^k) * l2NormSq (groundStateMeasure E) (meanWindingObs d) ≤
      doobDissip E k (meanWindingObs d) :=
  doobDissip_centreOdd_ge E hβ d 0 k (meanWindingObs d) (meanWinding_centreFlip d 0)

/-- The exact winding–plaquette selection rule persists at every native
Wilson lag. -/
theorem l2Inner_plaqPacket_iterate_meanWinding_eq_zero (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (d : Fin 3) (c : Fin L) (k : ℕ)
    (w : (spatialTorus3D L).Plaq → ℝ) :
    l2Inner (groundStateMeasure E) (plaqPacket S w)
      ((doobMarkovOp E)^[k] (meanWindingObs d)) = 0 := by
  apply l2Inner_eq_zero_of_even_odd E (measurePreserving_centreSeam E hβ d c)
  · refine Filter.Eventually.of_forall fun U => ?_
    change (∑ p, w p * halfReTr (plaqHolonomy S (T[d,c] U) p)) =
      ∑ p, w p * halfReTr (plaqHolonomy S U p)
    simp only [plaqHolonomy_flipOn _ (centreSet_plaqEven d c)]
  · exact Filter.Eventually.of_forall
      (doobMarkovOp_iterate_preserves_centreOdd E hβ d c k
        (meanWindingObs d) (meanWinding_centreFlip d c))

/-- Every positive iterate retains the same seam likelihood comparison. -/
theorem doobMarkovOp_iterate_centreSeam_ge (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (d : Fin 3) (c : Fin L) {k : ℕ} (hk : 0 < k)
    (f : Obs) (hf : ∀ U, 0 ≤ f U) (U : Cfg) :
    Real.exp (-(2 * β * (L : ℝ)^2)) * (doobMarkovOp E)^[k] f U ≤
      (doobMarkovOp E)^[k] f (T[d,c] U) := by
  let r := Real.exp (2 * β * (L : ℝ)^2)
  have hr : 0 < r := Real.exp_pos _
  rw [Real.exp_neg]
  change r⁻¹ * _ ≤ _
  rw [← div_eq_inv_mul, div_le_iff₀ hr]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Function.iterate_succ_apply']
  let g := (doobMarkovOp E)^[j] f
  have hg := doobMarkovOp_iterate_nonneg E j hf
  rw [doobMarkovOp_eq_kernelOp E g]
  change (∫ V, doobKernel E U V * g V ∂(groundStateMeasure E)) ≤
    (∫ V, doobKernel E (T[d,c] U) V * g V ∂(groundStateMeasure E)) * r
  rw [← integral_mul_const]
  refine integral_mono (kernelOp_integrable_right _ (doobKernelBM E) g U)
    ((kernelOp_integrable_right _ (doobKernelBM E) g (T[d,c] U)).mul_const r) fun V => ?_
  have h := centreSeam_kernel_ratio E hβ d c V (T[d,c] U)
  rw [flipOn_flipOn, doobKernel_symm E V U, doobKernel_symm E V (T[d,c] U)] at h
  change doobKernel E U V ≤ r * doobKernel E (T[d,c] U) V at h
  exact (mul_le_mul_of_nonneg_right h (hg V)).trans_eq (by ring)

/-- A source containing the seam preimage of the target feeds that
target with a bound in terms of its return mass. -/
theorem rectangleFlow_ge_return_of_seam_preimage_subset (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (d : Fin 3) (c : Fin L) {k : ℕ} (hk : 0 < k)
    {A B : Set Cfg} (hB : MeasurableSet B) (hsub : T[d,c] ⁻¹' B ⊆ A) :
    Real.exp (-(2 * β * (L : ℝ)^2)) * rectangleFlow E k B B hB ≤
      rectangleFlow E k A B hB := by
  let π := groundStateMeasure E
  let C := T[d,c] ⁻¹' B
  let g := (doobMarkovOp E)^[k] (indicatorObs B hB)
  have hM : MeasurePreserving T[d,c] π π := measurePreserving_centreSeam E hβ d c
  have hC : MeasurableSet C := hM.measurable hB
  have hCC : T[d,c] ⁻¹' C = B := by
    ext U
    change T[d,c] (T[d,c] U) ∈ B ↔ U ∈ B
    rw [flipOn_flipOn]
  have hg (U : Cfg) : 0 ≤ g U :=
    doobMarkovOp_iterate_nonneg E k
      (fun X => Set.indicator_nonneg (fun _ _ => zero_le_one) X) U
  have hmap : (∫ U in B, g (T[d,c] U) ∂π) = ∫ U in C, g U ∂π := by
    have he := setIntegral_map (μ := π) (g := T[d,c]) (f := fun U => g U) hC
      g.measurable'.aestronglyMeasurable hM.measurable.aemeasurable
    rw [hM.map_eq, hCC] at he
    exact he.symm
  have hcomp : Integrable (fun U => g (T[d,c] U)) π :=
    hM.integrable_comp_of_integrable (g.integrable π)
  calc
    _ = ∫ U in B, Real.exp (-(2 * β * (L : ℝ)^2)) * g U ∂π := by
      rw [integral_const_mul]
      rfl
    _ ≤ ∫ U in B, g (T[d,c] U) ∂π := by
      refine setIntegral_mono ((g.integrable π).const_mul _).integrableOn hcomp.integrableOn ?_
      intro U
      exact doobMarkovOp_iterate_centreSeam_ge E hβ d c hk _
        (fun X => Set.indicator_nonneg (fun _ _ => zero_le_one) X) U
    _ = ∫ U in C, g U ∂π := hmap
    _ ≤ _ := setIntegral_mono_set (g.integrable π).integrableOn
      (Filter.Eventually.of_forall hg) (Filter.Eventually.of_forall fun _ hU => hsub hU)

/-- The high-winding part of a seam-invariant good region receives
positive even-lag Wilson flow from its complement in that region. -/
theorem rectangleFlow_ge_highWinding_even_lag (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (d : Fin 3) (c : Fin L) {M : ℕ} (hM : 0 < M)
    {G : Set Cfg} (hG : MeasurableSet G)
    (hGinv : ∀ U, T[d,c] U ∈ G ↔ U ∈ G) {t : ℝ} (ht : 0 ≤ t) :
    let B := G ∩ {U | t < meanWinding d U}
    let hB : MeasurableSet B :=
      hG.inter (measurableSet_lt measurable_const (continuous_meanWinding d).measurable)
    Real.exp (-(2 * β * (L : ℝ)^2)) * ((groundStateMeasure E).real B)^2 ≤
      rectangleFlow E (2 * M) (G \ B) B hB := by
  intro B hB
  have hsub : T[d,c] ⁻¹' B ⊆ G \ B := by
    intro U hU
    change T[d,c] U ∈ G ∧ t < meanWinding d (T[d,c] U) at hU
    refine ⟨(hGinv U).mp hU.1, ?_⟩
    intro hUB
    change U ∈ G ∧ t < meanWinding d U at hUB
    have hw := hU.2
    rw [meanWinding_centreFlip] at hw
    linarith only [hw, hUB.2, ht]
  exact (mul_le_mul_of_nonneg_left (sq_real_measure_le_rectangleFlow E M B hB)
    (Real.exp_pos _).le).trans
      (rectangleFlow_ge_return_of_seam_preimage_subset E hβ d c (by omega) hB hsub)

#print axioms oddSeamFactor_eq_tanh
#print axioms neg_log_oddSeamFactor_pow_le
#print axioms tendsto_neg_log_oddSeamFactor_pow_div_mesh
#print axioms eventually_exp_neg_rate_mesh_lt_oddSeamFactor_pow
#print axioms abs_doobKernel_centreSeam_sub_le
#print axioms doobMarkovOp_preserves_centreParity
#print axioms doobMarkovOp_l2NormSq_centreOdd_le
#print axioms abs_centreOdd_eigenvalue_le
#print axioms doobDissip_meanWinding_ge
#print axioms l2Inner_plaqPacket_iterate_meanWinding_eq_zero
#print axioms rectangleFlow_ge_highWinding_even_lag

end

end MathIR.YM.SU2WilsonCentreOddContraction
