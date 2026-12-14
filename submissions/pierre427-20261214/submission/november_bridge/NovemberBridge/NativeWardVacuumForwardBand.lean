import NovemberBridge.NativeWardForwardBandMass

/-! The stationary vacuum row of the same normalized Wilson cylinder is a
positive submeasure of its clipped transition measure. On that row the
stride ratio gives the absolute outgoing energy. -/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.NativeWardVacuumForwardBand

open MeasureTheory Set Filter
open ReflectedSlabTransferTrace WilsonThermalTransitionWindow WilsonClippedWindowMeasure
open NativeWardTraceWord NativeWardForwardBandMass
open MathIR.YM.OsterwalderSeiler
open scoped ENNReal NNReal Topology

/-- The normalized vacuum row at separation `d`, in the stride coordinate
`x = ρⱼ ^ s`. The diagonal term stays at `x = 1`. -/
def vacuumLaunchRatioMeasure {ι : Type*} (D : SpectralPairData ι)
    (d s : ℕ) (Z : ℝ) : Measure ℝ :=
  Measure.sum fun j : ι =>
    ENNReal.ofReal (D.ρ j ^ d * D.c D.i₀ j / Z) • Measure.dirac (D.ρ j ^ s)

theorem vacuumLaunchRatioMeasure_le_clippedRatioMeasure
    {ι : Type*} [DecidableEq ι] (D : SpectralPairData ι) (L d s : ℕ) (Z : ℝ) :
    vacuumLaunchRatioMeasure D d s Z ≤ clippedRatioMeasure D L d s Z := by
  unfold vacuumLaunchRatioMeasure clippedRatioMeasure
  convert Measure.le_sum (fun i : ι => Measure.sum fun j : ι =>
    ENNReal.ofReal (pairWeight D L d i j / Z) • Measure.dirac (clippedRatioPoint D s i j)) D.i₀ using 1
  congr 1
  funext j
  simp only [pairWeight, clippedRatioPoint, D.ρ_i₀, one_pow, one_mul, div_one,
    min_eq_right (D.pow_le_one' j s)]

/-- The real and imaginary components use the same physical vacuum and
the original periodic Wilson partition. -/
def nativeVacuumLaunchRatioMeasure (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (d s : ℕ) : Measure ℝ :=
  vacuumLaunchRatioMeasure (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant)
    d s (normPartition l hβ l.val) +
  vacuumLaunchRatioMeasure (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant)
    d s (normPartition l hβ l.val)

theorem nativeVacuumLaunchRatioMeasure_le_nativeClippedRatioMeasure
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (d s : ℕ) :
    nativeVacuumLaunchRatioMeasure l hβ F d s ≤ nativeClippedRatioMeasure l hβ F d s := by
  unfold nativeVacuumLaunchRatioMeasure nativeClippedRatioMeasure
  exact add_le_add (vacuumLaunchRatioMeasure_le_clippedRatioMeasure _ _ _ _ _)
    (vacuumLaunchRatioMeasure_le_clippedRatioMeasure _ _ _ _ _)

private theorem vacuumLaunchRatioMeasure_eq_zero_above_cap {ι : Type*}
    (D : SpectralPairData ι) (d s : ℕ) (Z : ℝ) {E : Set ℝ} (hE : MeasurableSet E)
    (hcap : E ⊆ Ioo (D.q ^ s) 1) :
    vacuumLaunchRatioMeasure D d s Z E = 0 := by
  unfold vacuumLaunchRatioMeasure
  rw [Measure.sum_apply _ hE]
  have hnot (i : ι) : D.ρ i ^ s ∉ E := by
    intro hi
    have hx := hcap hi
    by_cases he : i = D.i₀
    · subst i
      rw [D.ρ_i₀, one_pow] at hx
      exact (lt_irrefl 1) hx.2
    · exact (not_lt_of_ge (pow_le_pow_left₀ (D.ρ_nonneg i) (D.gap i he) s)) hx.1
  simp [Measure.smul_apply, Measure.dirac_apply' _ hE, hnot]

/-- With a physical transfer gap at the given Wilson cutoff, the vacuum
row has no mass in the strictly positive increment below the gap. This
uses the original partition and holds for every lag, including zero. -/
theorem nativeVacuumLaunchRatioMeasure_subgap_eq_zero
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}
    (mark : ComplexSlabMark (NovSpatialTorus l) w) (d s : ℕ)
    {μ : ℝ} (hμ : 0 ≤ μ) (hgap : PhysTransferGap l hβ μ) :
    nativeVacuumLaunchRatioMeasure l hβ mark d s (Ioo (Real.exp (-μ * (s : ℝ))) 1) = 0 := by
  let D₁ := specData l hβ mark.rePart mark.re_gaugeInvariant μ hμ hgap
  let D₂ := specData l hβ mark.imPart mark.im_gaugeInvariant μ hμ hgap
  let Z := normPartition l hβ l.val
  let E := Ioo (Real.exp (-μ * (s : ℝ))) 1
  have hpow : Real.exp (-μ) ^ s = Real.exp (-μ * (s : ℝ)) := by
    rw [← Real.exp_nat_mul, mul_comm]
  change (vacuumLaunchRatioMeasure D₁ d s Z + vacuumLaunchRatioMeasure D₂ d s Z) E = 0
  rw [Measure.add_apply, vacuumLaunchRatioMeasure_eq_zero_above_cap D₁ d s Z measurableSet_Ioo,
    vacuumLaunchRatioMeasure_eq_zero_above_cap D₂ d s Z measurableSet_Ioo, add_zero]
  all_goals
    simpa only [D₁, D₂, E, specData, hpow] using
      (Subset.rfl : Ioo (Real.exp (-μ * (s : ℝ))) 1 ⊆ Ioo (Real.exp (-μ * (s : ℝ))) 1)

/-- In the same normalized periodic Wilson model, every mark has zero
vacuum shell mass at strong coupling when the upper endpoint is
strictly below the transfer gap in stride units. -/
theorem nativeVacuumLaunchRatioMeasure_forwardBand_eq_zero_strongCoupling
    (l : ℕ+) {β : ℝ} (hβ : 0 < β) (h7 : 7 * β < Real.sqrt 3) (hl : 3 ≤ l.val)
    {w : ℕ} (mark : ComplexSlabMark (NovSpatialTorus l) w) (d s : ℕ)
    {τ L U : ℝ} (hτ : 0 < τ) (hL : 0 < L)
    (hU : τ * U < -Real.log (MathIR.YM.SU2PhysicalStrongCouplingGap.scRate β) * (s : ℝ)) :
    nativeVacuumLaunchRatioMeasure l hβ.le mark d s (forwardRatioBand τ L U) = 0 := by
  obtain ⟨hμ, hgap⟩ := physTransferGap_strongCoupling l hl hβ h7
  have hzero := nativeVacuumLaunchRatioMeasure_subgap_eq_zero l hβ.le mark d s hμ.le hgap
  have hsub : forwardRatioBand τ L U ⊆
      Ioo (Real.exp (-(-Real.log (MathIR.YM.SU2PhysicalStrongCouplingGap.scRate β)) *
        (s : ℝ))) 1 := by
    intro x hx
    refine ⟨lt_of_lt_of_le (Real.exp_lt_exp.mpr (by linarith only [hU])) hx.1, ?_⟩
    exact hx.2.trans_lt (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hτ) hL))
  exact le_antisymm ((measure_mono hsub).trans_eq hzero) bot_le

/-- In the fixed strong-coupling window, a stride rounded upward from
the design value excludes every actual vacuum shell whose upper
physical endpoint times the mesh is strictly below log 2. In particular,
each fixed positive-energy shell is excluded at sufficiently fine mesh. -/
theorem nativeVacuumLaunchRatioMeasure_forwardBand_eq_zero_strongCoupling_log_two
    (l : ℕ+) {β : ℝ} (hβ : 0 < β) (hβmax : 14 * β ≤ Real.sqrt 3) (hl : 3 ≤ l.val)
    {w : ℕ} (mark : ComplexSlabMark (NovSpatialTorus l) w) (d s : ℕ)
    {a τ L U : ℝ} (hτ : 0 < τ) (hStride : τ ≤ a * (s : ℝ))
    (hL : 0 < L) (hLU : L ≤ U) (hU : a * U < Real.log 2) :
    nativeVacuumLaunchRatioMeasure l hβ.le mark d s (forwardRatioBand τ L U) = 0 := by
  have h7 : 7 * β < Real.sqrt 3 := by linarith
  have hs : MathIR.YM.SU2PhysicalStrongCouplingGap.scRate β ≤ (1 / 2 : ℝ) := by
    unfold MathIR.YM.SU2PhysicalStrongCouplingGap.scRate
    rw [div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos_of_pos (by norm_num : (0 : ℝ) < 3))]
    linarith only [hβmax]
  have hlog : Real.log 2 ≤ -Real.log (MathIR.YM.SU2PhysicalStrongCouplingGap.scRate β) := by
    rw [← neg_le_neg_iff, neg_neg, ← Real.log_inv]
    exact Real.log_le_log (MathIR.YM.SU2PhysicalStrongCouplingGap.scRate_pos hβ)
      (by simpa only [one_div] using hs)
  have hspos : 0 < (s : ℝ) := by
    by_contra! hs₀
    have hsz := le_antisymm hs₀ (Nat.cast_nonneg s)
    rw [hsz, mul_zero] at hStride
    exact hτ.not_ge hStride
  apply nativeVacuumLaunchRatioMeasure_forwardBand_eq_zero_strongCoupling l hβ h7 hl mark d s hτ hL
  calc
    τ * U ≤ (a * (s : ℝ)) * U := mul_le_mul_of_nonneg_right hStride (hL.le.trans hLU)
    _ = (a * U) * (s : ℝ) := mul_right_comm _ _ _
    _ < Real.log 2 * (s : ℝ) := mul_lt_mul_of_pos_right hU hspos
    _ ≤ _ := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg s)

open MathIR.YM.CanonicalSU2Wilson MathIR.YM.CanonicalTransferOperatorVacuum
  MathIR.YM.SU2PhysicalTransferEigenbasis
  MathIR.YM.SU2PhysicalTransferOperatorTrace MathIR.YM.SU2MarkedSliceMulPeriodicTrace
  MathIR.YM.PhysicalWilsonTransferOperator
open scoped RealInnerProductSpace

private theorem slabMarkKernel_sub_eq_const_mul
    (S : SpatialSlice) (β : ℝ) {m : ℕ} {A B : BoundedSlabMark S (m + 1)}
    {c : ℝ} (hMark : ∀ U V, A.toFun U V - B.toFun U V = c)
    (p : SpatialConfig S × SpatialConfig S) :
    slabMarkKernel S β A p - slabMarkKernel S β B p =
      c * physIterKernel S β (m + 1) p := by
  have hPath (M : BoundedSlabMark S (m + 1)) (x y : SpatialConfig S) :
      Integrable (fun u : Fin m → SpatialConfig S =>
        M.toFun (slabSlices S x u y) (fun _ => 1) * slabPathWeight S β m x u y)
        (pathHaar S m) := by
    apply Integrable.of_bound
      ((M.measurable'.comp ((measurable_slabSlices_int S x y).prodMk measurable_const)).mul
        (measurable_slabPathWeight_int S β x y)).aestronglyMeasurable
      (M.bound * (kernelCMax S |β|) ^ (m + 1))
    exact Eventually.of_forall fun u => by
      change ‖M.toFun (slabSlices S x u y) (fun _ => 1) * slabPathWeight S β m x u y‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (slabPathWeight_pos S β m x u y)]
      exact mul_le_mul (M.abs_le _ _) (slabPathWeight_le S β m x u y)
        (slabPathWeight_pos S β m x u y).le M.bound_nonneg
  have hTF (M : BoundedSlabMark S (m + 1)) :
      Integrable (fun v : GaugeGroup S => slabMarkKernelTF S β M (p.1, gaugeAct S v p.2))
        (gaugeHaar S) :=
    Integrable.of_bound
      (measurable_slabMarkKernelTF_comp S β M measurable_const
        ((measurable_gaugeAct_swap S).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (M.bound * (kernelCMax S |β|) ^ (m + 1))
      (Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs]
        exact slabMarkKernelTF_abs_le_const S β M p.1 (gaugeAct S v p.2))
  rw [slabMarkKernel, slabMarkKernel, ← integral_sub (hTF A) (hTF B),
    physIterKernel, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with v
  let y := gaugeAct S v p.2
  change slabMarkKernelTF S β A (p.1, y) - slabMarkKernelTF S β B (p.1, y) =
    c * iterKernel S β (m + 1) p.1 y
  unfold slabMarkKernelTF
  rw [← integral_sub (hPath A p.1 y) (hPath B p.1 y), ← integral_slabPathWeight_eq_iterKernel,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [← sub_mul, hMark]

private theorem slabMarkPhysOp_sub_apply_of_const
    (S : SpatialSlice) (β : ℝ) {m : ℕ} {A B : BoundedSlabMark S (m + 1)}
    (hA : IsSlabGaugeInvariant S A) (hB : IsSlabGaugeInvariant S B)
    {c : ℝ} (hMark : ∀ U V, A.toFun U V - B.toFun U V = c) (f : physSubspace S) :
    slabMarkPhysOp S β A hA f - slabMarkPhysOp S β B hB f =
      c • ((physTransferOpL2 S β) ^ (m + 1)) f := by
  let n := m + 1
  have hn : 1 ≤ n := Nat.succ_pos m
  let T := kernelOp (sliceHaar S) (physIterKernel S β n) (measurable_physIterKernel S β n hn)
    (pow_nonneg (kernelCMax_pos S |β|).le n) (physIterKernel_abs_le S β n hn)
  have hT : (((physTransferOpL2 S β) ^ n) f : Lp ℝ 2 (sliceHaar S)) = T f.1 := by
    unfold T
    rw [← gaugeProjL2_comp_transferOpL2_pow S β n hn, physTransferOpL2_pow_coe]
    have hc := (ContinuousLinearMap.ext_iff.mp
      (gaugeProjL2_comp_transferOpL2_pow_eq_all_orders S β n hn).1 f.1).symm
    simpa only [ContinuousLinearMap.comp_apply, (mem_physSubspace_iff S f.1).mp f.2]
      using hc
  apply Subtype.ext
  change slabMarkOpL2 S β A f.1 - slabMarkOpL2 S β B f.1 =
    c • ((((physTransferOpL2 S β) ^ n) f : physSubspace S) : Lp ℝ 2 (sliceHaar S))
  rw [hT]
  let K (M : BoundedSlabMark S (m + 1)) :=
    kernelOp (sliceHaar S) (slabMarkKernel S β M) (measurable_slabMarkKernel S β M)
      (mul_nonneg M.bound_nonneg (pow_nonneg (kernelCMax_pos S |β|).le n))
      (slabMarkKernel_abs_le_const S β M)
  change K A f.1 - K B f.1 = c • T f.1
  apply Lp.ext
  have hK (M : BoundedSlabMark S (m + 1)) := kernelOp_coeFn_ae (sliceHaar S)
    (slabMarkKernel S β M) (measurable_slabMarkKernel S β M)
    (mul_nonneg M.bound_nonneg (pow_nonneg (kernelCMax_pos S |β|).le n))
    (slabMarkKernel_abs_le_const S β M) f.1
  have hTop := kernelOp_coeFn_ae (sliceHaar S) (physIterKernel S β n)
    (measurable_physIterKernel S β n hn) (pow_nonneg (kernelCMax_pos S |β|).le n)
    (physIterKernel_abs_le S β n hn) f.1
  filter_upwards [Lp.coeFn_sub (K A f.1) (K B f.1), Lp.coeFn_smul c (T f.1),
    hK A, hK B, hTop] with x hSub hSmul hKA hKB hTx
  rw [hSub, hSmul, Pi.sub_apply, Pi.smul_apply, hKA, hKB, hTx,
    inner_kernelSlice_eq_integral, inner_kernelSlice_eq_integral, inner_kernelSlice_eq_integral]
  have hint (M : BoundedSlabMark S (m + 1)) :
      Integrable (fun y => slabMarkKernel S β M (x, y) * (f.1 : SpatialConfig S → ℝ) y)
        (sliceHaar S) := by
    have hf := ((Lp.memLp f.1).integrable one_le_two).norm
    have hmeas : Measurable (fun y => slabMarkKernel S β M (x, y)) :=
      (measurable_slabMarkKernel S β M).comp (measurable_const.prodMk measurable_id)
    refine (hf.const_mul (M.bound * (kernelCMax S |β|) ^ n)).mono'
      (hmeas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f.1)) ?_
    exact Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (slabMarkKernel_abs_le_const S β M x y) (abs_nonneg _)
  rw [← integral_sub (hint A) (hint B), smul_eq_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [← sub_mul, slabMarkKernel_sub_eq_const_mul S β hMark]
  ring

private theorem normCoef_vacuum_eq_of_const_sub
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    {A B : BoundedSlabMark (NovSpatialTorus l) (m + 1)}
    (hA : IsSlabGaugeInvariant (NovSpatialTorus l) A)
    (hB : IsSlabGaugeInvariant (NovSpatialTorus l) B)
    {c : ℝ} (hMark : ∀ U V, A.toFun U V - B.toFun U V = c)
    (j : physPosIdx (NovSpatialTorus l) hβ) (hj : j ≠ topIdx l hβ) :
    normCoef l hβ A hA (topIdx l hβ) j = normCoef l hβ B hB (topIdx l hβ) j := by
  let S := NovSpatialTorus l
  let ψ := physEigenvec S hβ 0
  let T := physTransferOpL2 S β
  let r₀ := physEigenval S hβ 0
  have hv : T ψ = r₀ • ψ := (physTransferOpL2_spectral S hβ).2.2.2.1 0
  have hpow (n : ℕ) : (T ^ n) ψ = r₀ ^ n • ψ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
        map_smul, hv, smul_smul, pow_succ]
  have h := slabMarkPhysOp_sub_apply_of_const S β hA hB hMark ψ
  rw [hpow, smul_smul] at h
  have horth : ⟪physEigenvec S hβ j.1, ψ⟫ = 0 :=
    (physTransferOpL2_spectral S hβ).2.2.2.2.1.2 hj
  have hscale (a : ℝ) : ⟪physEigenvec S hβ j.1, a • ψ⟫ = 0 := by
    exact (real_inner_smul_right (physEigenvec S hβ j.1) ψ a).trans (by rw [horth, mul_zero])
  have he := congrArg (fun v => ⟪physEigenvec S hβ j.1, v⟫) h
  change ⟪physEigenvec S hβ j.1, slabMarkPhysOp S β A hA ψ -
    slabMarkPhysOp S β B hB ψ⟫ = ⟪physEigenvec S hβ j.1, (c * r₀ ^ (m + 1)) • ψ⟫ at he
  rw [inner_sub_right, hscale, sub_eq_zero] at he
  unfold normCoef
  change ⟪physEigenvec S hβ j.1, slabMarkPhysOp S β A hA ψ⟫ ^ 2 / _ =
    ⟪physEigenvec S hβ j.1, slabMarkPhysOp S β B hB ψ⟫ ^ 2 / _
  rw [he]

/-- A constant shift of either component of the actual finite Wilson slab
mark leaves its normalized vacuum launch unchanged on any measured set
excluding ratio one. The original periodic normalization and slab width
are fixed. -/
theorem nativeVacuumLaunchRatioMeasure_apply_eq_of_const_sub
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    (A B : ComplexSlabMark (NovSpatialTorus l) (m + 1))
    {cRe cIm : ℝ}
    (hRe : ∀ U V, A.rePart.toFun U V - B.rePart.toFun U V = cRe)
    (hIm : ∀ U V, A.imPart.toFun U V - B.imPart.toFun U V = cIm)
    (d s : ℕ) {E : Set ℝ} (hE : MeasurableSet E) (hOne : (1 : ℝ) ∉ E) :
    nativeVacuumLaunchRatioMeasure l hβ A d s E =
      nativeVacuumLaunchRatioMeasure l hβ B d s E := by
  have hPart (P Q : BoundedSlabMark (NovSpatialTorus l) (m + 1))
      (hP : IsSlabGaugeInvariant (NovSpatialTorus l) P)
      (hQ : IsSlabGaugeInvariant (NovSpatialTorus l) Q) {c : ℝ}
      (hConst : ∀ U V, P.toFun U V - Q.toFun U V = c) :
      vacuumLaunchRatioMeasure (unitCapSpecData l hβ P hP) d s (normPartition l hβ l.val) E =
        vacuumLaunchRatioMeasure (unitCapSpecData l hβ Q hQ) d s (normPartition l hβ l.val) E := by
    unfold vacuumLaunchRatioMeasure
    rw [Measure.sum_apply _ hE, Measure.sum_apply _ hE]
    apply tsum_congr
    intro j
    simp only [Measure.smul_apply, smul_eq_mul, unitCapSpecData, specData]
    by_cases hj : j = topIdx l hβ
    · subst j
      simp [normEig, topIdx, (physEigenval_zero_pos l hβ).ne', Measure.dirac_apply' _ hE, hOne]
    · rw [normCoef_vacuum_eq_of_const_sub l hβ hP hQ hConst j hj]
  unfold nativeVacuumLaunchRatioMeasure
  rw [Measure.add_apply, Measure.add_apply,
    hPart _ _ A.re_gaugeInvariant B.re_gaugeInvariant hRe,
    hPart _ _ A.im_gaugeInvariant B.im_gaugeInvariant hIm]

private theorem undampingCoefficient_mul_pow_ge_one {ρ v : ℝ} {d s : ℕ}
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hv : Real.exp (-v) ≤ ρ ^ s) :
    1 ≤ Real.exp (v * ((d : ℝ) / s)) * ρ ^ d := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hpos : 0 < ρ := by
    by_contra! h
    have hz : ρ = 0 := le_antisymm h hρ
    simpa [hz, zero_pow hs.ne'] using (Real.exp_pos (-v)).trans_le hv
  have hl : -v ≤ (s : ℝ) * Real.log ρ := by
    have h := Real.log_le_log (Real.exp_pos _) hv
    rwa [Real.log_exp, Real.log_pow] at h
  have hvd : 0 ≤ v * ((d : ℝ) / s) + (d : ℝ) * Real.log ρ := by
    have h := mul_nonneg (div_nonneg (Nat.cast_nonneg d) hs'.le) (show 0 ≤ v + s * Real.log ρ by linarith)
    rw [mul_add, mul_comm _ v, ← mul_assoc, div_mul_cancel₀ _ hs'.ne'] at h
    exact h
  calc
    1 ≤ Real.exp (v * ((d : ℝ) / s) + (d : ℝ) * Real.log ρ) := Real.one_le_exp_iff.mpr hvd
    _ = _ := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hpos]

private theorem vacuumLaunchRatioMeasure_zero_le_damped
    {ι : Type*} (D : SpectralPairData ι) {d s : ℕ} (hs : 0 < s) {v Z : ℝ} (hZ : 0 ≤ Z)
    {E : Set ℝ} (hE : MeasurableSet E) (hband : E ⊆ Ici (Real.exp (-v))) :
    vacuumLaunchRatioMeasure D 0 s Z E ≤
      ENNReal.ofReal (Real.exp (v * ((d : ℝ) / s))) * vacuumLaunchRatioMeasure D d s Z E := by
  unfold vacuumLaunchRatioMeasure
  rw [Measure.sum_apply _ hE, Measure.sum_apply _ hE, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro j
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hE]
  by_cases hj : D.ρ j ^ s ∈ E
  · have hC := undampingCoefficient_mul_pow_ge_one (D.ρ_nonneg j) hs (hband hj) (d := d)
    have hj' : 0 ≤ D.c D.i₀ j / Z := div_nonneg (D.c_nonneg _ _) hZ
    simp only [Set.indicator_of_mem hj, Pi.one_apply, mul_one, pow_zero, one_mul]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_div_assoc, ← mul_assoc]
    apply ENNReal.ofReal_le_ofReal
    simpa using (mul_le_mul_of_nonneg_right hC hj')
  · simp [Set.indicator_of_notMem hj]

/-- At a positive ratio, the undamped vacuum launch is bounded by the
entire positive clipped mass after paying the worst attenuation at the
upper endpoint. The period, mark, and partition in this inequality are identical. -/
theorem nativeVacuumLaunchRatioMeasure_zero_band_le_clipped
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w d s : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (hfit : 2 * w + d + 2 ≤ l.val) (hs : 0 < s)
    (τ L U : ℝ) :
    (nativeVacuumLaunchRatioMeasure l hβ F 0 s).real (forwardRatioBand τ L U) ≤
      Real.exp ((τ * U) * ((d : ℝ) / s)) *
        (nativeClippedRatioMeasure l hβ F d s).real (forwardRatioBand τ L U) := by
  let E := forwardRatioBand τ L U
  let μ := nativeClippedRatioMeasure l hβ F d s
  letI : IsFiniteMeasure μ := nativeClippedRatioMeasure_isFinite l hβ F hfit s
  let k := Real.exp ((τ * U) * ((d : ℝ) / s))
  have hk : 0 ≤ k := Real.exp_nonneg _
  have hE : MeasurableSet E := measurableSet_Icc
  have hband : E ⊆ Ici (Real.exp (-(τ * U))) := by
    intro x hx
    change Real.exp (-(τ * U)) ≤ x
    simpa only [neg_mul] using hx.1
  have hZ : 0 ≤ normPartition l hβ l.val :=
    tsum_nonneg (fun i => (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant).pow_nonneg' i _)
  have hrow : nativeVacuumLaunchRatioMeasure l hβ F 0 s E ≤
      ENNReal.ofReal k * nativeVacuumLaunchRatioMeasure l hβ F d s E := by
    simp only [nativeVacuumLaunchRatioMeasure, Measure.add_apply, mul_add]
    exact add_le_add (vacuumLaunchRatioMeasure_zero_le_damped _ hs hZ hE hband)
      (vacuumLaunchRatioMeasure_zero_le_damped _ hs hZ hE hband)
  have hclipped : nativeVacuumLaunchRatioMeasure l hβ F d s E ≤ μ E :=
    (Measure.le_iff'.mp (nativeVacuumLaunchRatioMeasure_le_nativeClippedRatioMeasure l hβ F d s)) E
  have ht := hrow.trans (show ENNReal.ofReal k * nativeVacuumLaunchRatioMeasure l hβ F d s E ≤
      ENNReal.ofReal k * μ E by gcongr)
  have htop : ENNReal.ofReal k * μ E ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ E)
  have hreal := ENNReal.toReal_mono htop ht
  change (nativeVacuumLaunchRatioMeasure l hβ F 0 s).real E ≤ k * μ.real E
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hk] using hreal

/-- On the same fitted Ward mark the original-period-normalized,
undamped vacuum launch into an absolute energy band is controlled by the
sharp Ward estimate at the actual separation, with an explicit cutoff
factor for undoing that separation. -/
theorem eventually_matched_nativeWard_vacuumForwardBand_zero_le_quadratic_exp
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    (hβ : ∀ N J, 0 ≤ (YangMills.wilsonFamily C).beta N J) :
    ∃ B M₀ : ℝ, 0 ≤ B ∧ 0 < M₀ ∧
      ∀ (t τ : ℝ≥0) (ht : 0 < t), 0 < τ →
        ∀ (horizon : ℕ) (L U : ℝ), 0 < L → L ≤ U → U < M₀ → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ j in atTop, ∀ᶠ N in atTop,
          let J := (periods ∘ (refine periods hp).indices) j
          let W := YangMills.wilsonFamily C
          let l := W.period J * W.denominator N
          let s := ⌈(τ : ℝ) / W.mesh N⌉₊
          ∃ (w d : ℕ) (mark : ComplexSlabMark (NovSpatialTorus l) w),
            3 ≤ l.val ∧ 2 ≤ d ∧ 2 * w + d + max 3 horizon * s + 2 ≤ l.val ∧
            (∀ n ≤ max 3 horizon, alignedNativeWordMoment (nativeWardTraceWord F t ht) τ n J N =
              nativeComplexSlabRay l (W.beta N J) mark d s n) ∧
            (nativeVacuumLaunchRatioMeasure l (hβ N J) mark 0 s).real (forwardRatioBand τ L U) <
              Real.exp (((τ : ℝ) * U) * ((d : ℝ) / s)) *
                (B * U ^ 2 * Real.exp (-(2 * (t : ℝ)) * L) + ε) := by
  obtain ⟨B, M₀, hB, hM₀, hShell⟩ :=
    eventually_matched_nativeWard_forwardBand_le_quadratic_exp F matched hg hp hChosen hβ
  refine ⟨B, M₀, hB, hM₀, fun t τ ht hτ horizon L U hL hLU hUM ε hε => ?_⟩
  refine (hShell t τ ht hτ horizon L U hL hLU hUM ε hε).mono fun j hj =>
    hj.mono fun N hN => ?_
  let J := (periods ∘ (refine periods hp).indices) j
  let W := YangMills.wilsonFamily C
  let l := W.period J * W.denominator N
  let s := ⌈(τ : ℝ) / W.mesh N⌉₊
  obtain ⟨w, d, mark, hl, hd, hfit, hread, hmass⟩ := hN
  change 2 * w + d + max 3 horizon * s + 2 ≤ l.val at hfit
  have hτ' : 0 < (τ : ℝ) := by exact_mod_cast hτ
  have hs : 0 < s := by
    have hMesh : 0 < W.mesh N := by unfold W YangMills.WilsonFamily.mesh; positivity
    have hStride := (div_pos hτ' hMesh).trans_le (Nat.le_ceil _)
    exact_mod_cast hStride
  refine ⟨w, d, mark, hl, hd, hfit, hread, ?_⟩
  have hBaseFit : 2 * w + d + 2 ≤ l.val := by omega
  have h := nativeVacuumLaunchRatioMeasure_zero_band_le_clipped l (hβ N J) (d := d) (s := s) mark
    hBaseFit hs τ L U
  exact h.trans_lt (mul_lt_mul_of_pos_left hmass (Real.exp_pos _))

/-- Retaining the exact fitted lag absorbs the lattice-dependent undamping
factor in the ordered cutoff limits. The normalized vacuum mass on the
same mark has an explicit bound depending only on the physical anchor. -/
theorem eventually_matched_nativeWard_vacuumForwardBand_zero_le_quadratic_anchor
    {g : YangMills.GaugeGroup} {C : YM.Family g.core}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      YangMills.Wilson.VolumeChoice (YangMills.wilsonFamily C)}
    (matched : YangMills.PerturbativeMatching.MatchedRun ⟨YangMills.wilsonFamily C, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : p.per.choose = periods ∘ (refine periods hp).indices)
    (hβ : ∀ N J, 0 ≤ (YangMills.wilsonFamily C).beta N J) :
    ∃ B M₀ : ℝ, 0 ≤ B ∧ 0 < M₀ ∧
      ∀ (t τ : ℝ≥0) (ht : 0 < t), 0 < τ →
        ∀ (horizon : ℕ) (L U : ℝ), 0 < L → L ≤ U → U < M₀ → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ j in atTop, ∀ᶠ N in atTop,
          let J := (periods ∘ (refine periods hp).indices) j
          let W := YangMills.wilsonFamily C
          let l := W.period J * W.denominator N
          let s := ⌈(τ : ℝ) / W.mesh N⌉₊
          ∃ (w d : ℕ) (mark : ComplexSlabMark (NovSpatialTorus l) w),
            3 ≤ l.val ∧ 2 ≤ d ∧
            d = 2 * (⌈(t : ℝ) / W.mesh N⌉₊ -
              nativePacketRadius C (YM.Word.tokens (nativeWardTraceWord F t ht).val)) ∧
            2 * w + d + max 3 horizon * s + 2 ≤ l.val ∧
            (∀ n ≤ max 3 horizon, alignedNativeWordMoment (nativeWardTraceWord F t ht) τ n J N =
              nativeComplexSlabRay l (W.beta N J) mark d s n) ∧
            (nativeVacuumLaunchRatioMeasure l (hβ N J) mark 0 s).real (forwardRatioBand τ L U) <
              B * U ^ 2 * Real.exp (2 * (t : ℝ) * (U - L)) + ε := by
  obtain ⟨B, M₀, hB, hM₀, hShell⟩ :=
    eventually_matched_nativeWard_forwardBand_le_quadratic_exp_with_gap F matched hg hp hChosen hβ
  refine ⟨B, M₀, hB, hM₀, fun t τ ht hτ horizon L U hL hLU hUM ε hε => ?_⟩
  let W := YangMills.wilsonFamily C
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hτ' : 0 < (τ : ℝ) := by exact_mod_cast hτ
  have hU : 0 < U := hL.trans_le hLU
  have hmesh (N : ℕ) : 0 < W.mesh N := by unfold W YangMills.WilsonFamily.mesh; positivity
  let anchor (N : ℕ) := (⌈(t : ℝ) / W.mesh N⌉₊ : ℝ) * W.mesh N
  have hanchor : Tendsto anchor atTop (𝓝 (t : ℝ)) := by
    refine (latticeTimeShift_ceiling_tendsto W t).congr fun N => ?_
    have hcast := Int.natCast_ceil_eq_ceil (div_nonneg ht'.le (hmesh N).le)
    dsimp [anchor]
    rw [← hcast, Int.cast_natCast]
  let A := B * U ^ 2 * Real.exp (-(2 * (t : ℝ)) * L)
  let cost := Real.exp (2 * (t : ℝ) * U)
  let δ := (ε / 2) / cost
  have hcost : 0 < cost := Real.exp_pos _
  have hδ : 0 < δ := div_pos (half_pos hε) hcost
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hcostLimit : Tendsto (fun N => Real.exp (2 * anchor N * U)) atTop (𝓝 cost) :=
    Real.continuous_exp.continuousAt.tendsto.comp ((hanchor.const_mul 2).mul_const U)
  have hExact : cost * A = B * U ^ 2 * Real.exp (2 * (t : ℝ) * (U - L)) := by
    dsimp [A, cost]
    rw [show Real.exp (2 * (t : ℝ) * U) * (B * U ^ 2 * Real.exp (-(2 * (t : ℝ)) * L)) =
      B * U ^ 2 * (Real.exp (2 * (t : ℝ) * U) * Real.exp (-(2 * (t : ℝ)) * L)) by ring,
      ← Real.exp_add,
      show 2 * (t : ℝ) * U + -(2 * (t : ℝ)) * L = 2 * (t : ℝ) * (U - L) by ring]
  have hδCost : cost * δ = ε / 2 := by
    dsimp [δ]
    rw [mul_comm, div_mul_cancel₀ _ hcost.ne']
  have hLimit_lt : cost * (A + δ) <
      B * U ^ 2 * Real.exp (2 * (t : ℝ) * (U - L)) + ε := by
    rw [mul_add, hExact, hδCost]
    linarith
  have hCost := (hcostLimit.mul_const (A + δ)).eventually_lt_const hLimit_lt
  filter_upwards [hShell t τ ht hτ horizon L U hL hLU hUM δ hδ] with j hj
  filter_upwards [hj, hCost] with N hN hNCost
  let J := (periods ∘ (refine periods hp).indices) j
  let l := W.period J * W.denominator N
  let s := ⌈(τ : ℝ) / W.mesh N⌉₊
  obtain ⟨w, d, mark, hl, hd, hgap, hfit, hread, hmass⟩ := hN
  change 2 * w + d + max 3 horizon * s + 2 ≤ l.val at hfit
  have hStride : (τ : ℝ) ≤ (s : ℝ) * W.mesh N :=
    (div_le_iff₀ (hmesh N)).mp (Nat.le_ceil _)
  have hs' : 0 < (s : ℝ) := (div_pos hτ' (hmesh N)).trans_le (Nat.le_ceil _)
  have hs : 0 < s := by exact_mod_cast hs'
  have hdCeil : (d : ℝ) ≤ 2 * (⌈(t : ℝ) / W.mesh N⌉₊ : ℕ) := by
    change d = 2 * (⌈(t : ℝ) / W.mesh N⌉₊ -
      nativePacketRadius C (YM.Word.tokens (nativeWardTraceWord F t ht).val)) at hgap
    exact_mod_cast (show d ≤ 2 * ⌈(t : ℝ) / W.mesh N⌉₊ by omega)
  have hLag : (τ : ℝ) * ((d : ℝ) / s) ≤ 2 * anchor N := calc
    (τ : ℝ) * ((d : ℝ) / s) = (d : ℝ) * ((τ : ℝ) / s) := by ring
    _ ≤ (d : ℝ) * W.mesh N := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hs').mpr (by simpa only [mul_comm] using hStride)) (Nat.cast_nonneg d)
    _ ≤ (2 * (⌈(t : ℝ) / W.mesh N⌉₊ : ℕ) : ℝ) * W.mesh N :=
      mul_le_mul_of_nonneg_right hdCeil (hmesh N).le
    _ = 2 * anchor N := by dsimp [anchor]; ring
  have hExp : Real.exp (((τ : ℝ) * U) * ((d : ℝ) / s)) ≤ Real.exp (2 * anchor N * U) := by
    apply Real.exp_le_exp.mpr
    rw [mul_right_comm (τ : ℝ) U]
    exact mul_le_mul_of_nonneg_right hLag hU.le
  refine ⟨w, d, mark, hl, hd, hgap, hfit, hread, ?_⟩
  have hBaseFit : 2 * w + d + 2 ≤ l.val := by omega
  have hCompare := nativeVacuumLaunchRatioMeasure_zero_band_le_clipped l (hβ N J)
    (d := d) (s := s) mark hBaseFit hs τ L U
  have hStep := hCompare.trans_lt (mul_lt_mul_of_pos_left hmass (Real.exp_pos _))
  exact (hStep.trans_le
    (mul_le_mul_of_nonneg_right hExp (add_nonneg hA hδ.le))).trans hNCost

#print axioms eventually_matched_nativeWard_vacuumForwardBand_zero_le_quadratic_anchor

#print axioms eventually_matched_nativeWard_vacuumForwardBand_zero_le_quadratic_exp
#print axioms nativeVacuumLaunchRatioMeasure_le_nativeClippedRatioMeasure
#print axioms nativeVacuumLaunchRatioMeasure_zero_band_le_clipped
#print axioms nativeVacuumLaunchRatioMeasure_apply_eq_of_const_sub
#print axioms nativeVacuumLaunchRatioMeasure_subgap_eq_zero
#print axioms nativeVacuumLaunchRatioMeasure_forwardBand_eq_zero_strongCoupling_log_two

end NovemberBridge.NativeWardVacuumForwardBand
