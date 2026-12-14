import YangMills.CorrelationHierarchy

/-!
# Spectral gap on the November Wightman interface

Ported from the verified October bridge to the November submission's native
`YangMills.WightmanTheory` and `Hierarchy.Reconstructed`. The scalar and
spectral arguments use the same definitions and proof terms where the public
interfaces agree. The November and October vendor libraries define overlapping
module namespaces and are checked in separate packages.

`MassGap` is the spectral gap above the unique normalized vacuum.
`massGap_iff_fieldWord_firstDiff` identifies it with common-rate decay of
spectral Laplace first differences. The proof allows a constant depending on
the word. The decay rate for the actual November theory remains a research
obligation.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge

open MeasureTheory Set Filter YangMills
open scoped Topology InnerProductSpace ENNReal NNReal

/-! ## The scalar criterion (pure measure theory on `ℝ`) -/

/-- The first-difference kernel `e^{-2ksE} (1 - e^{-sE})`. -/
def firstDiffKernel (s : ℝ) (k : ℕ) (E : ℝ) : ℝ :=
  Real.exp (-(2 * k * s * E)) * (1 - Real.exp (-(s * E)))

lemma firstDiffKernel_eq (s : ℝ) (k : ℕ) (E : ℝ) :
    Real.exp (-(2 * k * s * E)) - Real.exp (-((2 * k + 1) * s * E)) =
      firstDiffKernel s k E := by
  unfold firstDiffKernel
  rw [mul_sub, mul_one, ← Real.exp_add]
  congr 2
  ring

lemma continuous_firstDiffKernel (s : ℝ) (k : ℕ) : Continuous (firstDiffKernel s k) := by
  unfold firstDiffKernel; fun_prop

lemma ae_nonneg_of_Iio {ν : Measure ℝ} (h0 : ν (Iio 0) = 0) : ∀ᵐ E ∂ν, 0 ≤ E := by
  refine ae_iff.2 (measure_mono_null (fun E hE => ?_) h0)
  simp only [mem_setOf_eq, not_le] at hE
  exact hE

lemma firstDiffKernel_nonneg {s : ℝ} (hs : 0 ≤ s) (k : ℕ) {E : ℝ} (hE : 0 ≤ E) :
    0 ≤ firstDiffKernel s k E := by
  unfold firstDiffKernel
  have : Real.exp (-(s * E)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  exact mul_nonneg (Real.exp_pos _).le (by linarith)

lemma firstDiffKernel_le_one {s : ℝ} (hs : 0 ≤ s) (k : ℕ) {E : ℝ} (hE : 0 ≤ E) :
    firstDiffKernel s k E ≤ 1 := by
  unfold firstDiffKernel
  have h1 : Real.exp (-(2 * k * s * E)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have h2 : 1 - Real.exp (-(s * E)) ≤ 1 := by linarith [Real.exp_pos (-(s * E))]
  have h3 : 0 ≤ 1 - Real.exp (-(s * E)) := by
    have : Real.exp (-(s * E)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    linarith
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 h3 zero_le_one
    _ = 1 := one_mul 1

lemma integrable_firstDiffKernel {ν : Measure ℝ} [IsFiniteMeasure ν] (h0 : ν (Iio 0) = 0)
    {s : ℝ} (hs : 0 ≤ s) (k : ℕ) : Integrable (firstDiffKernel s k) ν := by
  refine Integrable.of_bound (continuous_firstDiffKernel s k).aestronglyMeasurable 1 ?_
  filter_upwards [ae_nonneg_of_Iio h0] with E hE
  rw [Real.norm_eq_abs, abs_of_nonneg (firstDiffKernel_nonneg hs k hE)]
  exact firstDiffKernel_le_one hs k hE

lemma integrable_exp_neg_mul {ν : Measure ℝ} [IsFiniteMeasure ν] (h0 : ν (Iio 0) = 0)
    {t : ℝ} (ht : 0 ≤ t) : Integrable (fun E => Real.exp (-(t * E))) ν := by
  refine Integrable.of_bound
    (Continuous.aestronglyMeasurable (by fun_prop : Continuous fun E : ℝ => Real.exp (-(t * E))))
    1 ?_
  filter_upwards [ae_nonneg_of_Iio h0] with E hE
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ht hE))

/-- **Hole ⇒ decay.**  If `ν` lives on `[0,∞)` and gives no mass to `(0, M)`, the first
differences decay at rate `e^{-2ksM}` with constant the total mass (the atom at `0` contributes
nothing since `1 - e⁰ = 0`). -/
theorem firstDiff_le_of_hole {ν : Measure ℝ} [IsFiniteMeasure ν] (h0 : ν (Iio 0) = 0)
    {s M : ℝ} (hs : 0 < s) (hM : 0 < M) (hhole : ν (Ioo 0 M) = 0) (k : ℕ) :
    ∫ E, firstDiffKernel s k E ∂ν ≤ ν.real univ * Real.exp (-(2 * k * s * M)) := by
  have hae : ∀ᵐ E ∂ν, E = 0 ∨ M ≤ E := by
    refine ae_iff.2 (measure_mono_null (fun E hE => ?_) (measure_union_null h0 hhole))
    simp only [mem_setOf_eq, not_or, not_le] at hE
    rcases lt_trichotomy E 0 with h | h | h
    · exact Or.inl h
    · exact absurd h hE.1
    · exact Or.inr ⟨h, hE.2⟩
  calc ∫ E, firstDiffKernel s k E ∂ν ≤ ∫ _E, Real.exp (-(2 * k * s * M)) ∂ν := by
        refine integral_mono_ae (integrable_firstDiffKernel h0 hs.le k) (integrable_const _)
          (hae.mono fun E hE => ?_)
        rcases hE with rfl | hE
        · simp [firstDiffKernel, Real.exp_nonneg]
        · have hE0 : 0 ≤ E := hM.le.trans hE
          have h1 : 1 - Real.exp (-(s * E)) ≤ 1 := by linarith [Real.exp_pos (-(s * E))]
          have h3 : Real.exp (-(2 * k * s * E)) ≤ Real.exp (-(2 * k * s * M)) := by
            apply Real.exp_le_exp.2
            have : (0 : ℝ) ≤ 2 * k * s := by positivity
            nlinarith
          calc firstDiffKernel s k E ≤ Real.exp (-(2 * k * s * E)) * 1 :=
                mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
            _ ≤ _ := by rw [mul_one]; exact h3
    _ = ν.real univ * Real.exp (-(2 * k * s * M)) := by
        rw [integral_const, smul_eq_mul]

/-- **Decay ⇒ hole.**  If `ν` lives on `[0,∞)` and the first differences decay at the common
rate `e^{-2ksM}`, then `ν (Ioo 0 M) = 0`.  Otherwise some `[a, b] ⊆ (0, M)` has positive mass,
which forces the integral above `c · e^{-2ksb}`, decaying strictly slower. -/
theorem hole_of_frequently_firstDiff_le {ν : Measure ℝ} [IsFiniteMeasure ν] (h0 : ν (Iio 0) = 0)
    {s M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (hdec : ∃ C : ℝ, ∃ᶠ k : ℕ in atTop,
      ∫ E, firstDiffKernel s k E ∂ν ≤ C * Real.exp (-(2 * k * s * M))) :
    ν (Ioo 0 M) = 0 := by
  by_contra hpos
  obtain ⟨C, hC⟩ := hdec
  have hcover : Ioo 0 M ⊆ ⋃ n : ℕ, Icc (M / (n + 2)) (M - M / (n + 2)) := by
    intro x hx
    have hm : 0 < min x (M - x) := lt_min hx.1 (by linarith [hx.2])
    obtain ⟨n, hn⟩ := exists_nat_gt (M / min x (M - x))
    have key : M / (n + 2) ≤ min x (M - x) := by
      rw [div_lt_iff₀ hm] at hn
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact mem_iUnion.2 ⟨n, key.trans (min_le_left _ _), by
      linarith [min_le_right x (M - x)]⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ν (Icc (M / (n + 2)) (M - M / (n + 2))) ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact hpos (measure_mono_null hcover (measure_iUnion_null hall))
  set a : ℝ := M / (n + 2) with ha_def
  set b : ℝ := M - a with hb_def
  have ha : 0 < a := by positivity
  have hbM : 0 < M - b := by rw [hb_def]; linarith
  have hmass : 0 < ν.real (Icc a b) := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hn (measure_ne_top _ _)
  have hea : Real.exp (-(s * a)) < 1 := by
    have := Real.exp_lt_exp.2 (show -(s * a) < 0 by nlinarith)
    rwa [Real.exp_zero] at this
  set c₀ : ℝ := ν.real (Icc a b) * (1 - Real.exp (-(s * a))) with hc₀
  have hc₀pos : 0 < c₀ := mul_pos hmass (by linarith)
  have hlow : ∀ k : ℕ, c₀ * Real.exp (-(2 * k * s * b)) ≤ ∫ E, firstDiffKernel s k E ∂ν := by
    intro k
    have hint := integrable_firstDiffKernel h0 hs.le k
    calc c₀ * Real.exp (-(2 * k * s * b))
        = ν.real (Icc a b) • (Real.exp (-(2 * k * s * b)) * (1 - Real.exp (-(s * a)))) := by
          rw [smul_eq_mul, hc₀]; ring
      _ ≤ ∫ E in Icc a b, firstDiffKernel s k E ∂ν := by
          refine setIntegral_ge_of_const_le measurableSet_Icc (measure_ne_top _ _)
            (fun E hE => ?_) hint.integrableOn
          have hE0 : 0 ≤ E := ha.le.trans hE.1
          have h1 : Real.exp (-(2 * k * s * b)) ≤ Real.exp (-(2 * k * s * E)) := by
            apply Real.exp_le_exp.2
            have : (0 : ℝ) ≤ 2 * k * s := by positivity
            nlinarith [hE.2]
          have h2 : 1 - Real.exp (-(s * a)) ≤ 1 - Real.exp (-(s * E)) := by
            have : Real.exp (-(s * E)) ≤ Real.exp (-(s * a)) :=
              Real.exp_le_exp.2 (by nlinarith [hE.1])
            linarith
          exact mul_le_mul h1 h2 (by linarith) (Real.exp_pos _).le
      _ ≤ ∫ E, firstDiffKernel s k E ∂ν := by
          refine setIntegral_le_integral hint ?_
          filter_upwards [ae_nonneg_of_Iio h0] with E hE
          exact firstDiffKernel_nonneg hs.le k hE
  have hlim : Tendsto (fun k : ℕ => C * Real.exp (-(2 * k * s * (M - b)))) atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ => 2 * k * s * (M - b)) atTop atTop := by
      have hc : 0 < 2 * s * (M - b) := by positivity
      refine (tendsto_natCast_atTop_atTop.atTop_mul_const hc).congr fun k => ?_
      ring_nf
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul C
  obtain ⟨k, hk1, hk2⟩ := (hC.and_eventually (hlim.eventually_lt_const hc₀pos)).exists
  have hsplit : Real.exp (-(2 * k * s * M)) =
      Real.exp (-(2 * k * s * b)) * Real.exp (-(2 * k * s * (M - b))) := by
    rw [← Real.exp_add]; congr 1; ring
  have heb := Real.exp_pos (-(2 * k * s * b))
  have key := mul_lt_mul_of_pos_left hk2 heb
  have := (hlow k).trans hk1
  rw [hsplit] at this
  nlinarith

/-- Eventual first-difference decay also rules out spectral mass below the rate. -/
theorem hole_of_firstDiff_le {ν : Measure ℝ} [IsFiniteMeasure ν] (h0 : ν (Iio 0) = 0)
    {s M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (hdec : ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
      ∫ E, firstDiffKernel s k E ∂ν ≤ C * Real.exp (-(2 * k * s * M))) :
    ν (Ioo 0 M) = 0 := by
  obtain ⟨C, hC⟩ := hdec
  exact hole_of_frequently_firstDiff_le h0 hs hM ⟨C, hC.frequently⟩

/-- A bound on the average first differences of positive energy measures at
arbitrarily late times passes at the same rate to every phase at every time sample. Continuity of the scalar first differences
and zero-time data suffices. The measures need no joint measurability assumption. -/
theorem firstDiff_le_of_mixture {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [μ.IsOpenPosMeasure]
    (ν : X → Measure ℝ) [∀ i, IsFiniteMeasure (ν i)]
    (hnonneg : ∀ i, ν i (Iio 0) = 0)
    {s M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (hMass : Continuous fun i => (ν i).real univ)
    (hDiff : ∀ k : ℕ, Continuous fun i => ∫ E, firstDiffKernel s k E ∂ν i)
    (hInt : ∀ k : ℕ, Integrable (fun i => ∫ E, firstDiffKernel s k E ∂ν i) μ)
    (hDecay : ∃ C : ℝ, ∃ᶠ k : ℕ in atTop,
      (∫ i, ∫ E, firstDiffKernel s k E ∂ν i ∂μ) ≤ C * Real.exp (-(2 * k * s * M))) :
    ∀ i k, (∫ E, firstDiffKernel s k E ∂ν i) ≤
      (ν i).real univ * Real.exp (-(2 * k * s * M)) := by
  let D (k : ℕ) (i : X) := ∫ E, firstDiffKernel s k E ∂ν i
  let a (k : ℕ) := 2 * (k : ℝ) * s * M
  let F (k : ℕ) (i : X) := Real.exp (a k) * D k i
  have hD (k i) : 0 ≤ D k i :=
    integral_nonneg_of_ae ((ae_nonneg_of_Iio (hnonneg i)).mono
      fun _ hE => firstDiffKernel_nonneg hs.le k hE)
  have hF (k i) : 0 ≤ F k i := mul_nonneg (Real.exp_pos _).le (hD k i)
  have hMeas (k) : Measurable (fun i => ENNReal.ofReal (F k i)) :=
    (continuous_const.mul (hDiff k)).measurable.ennreal_ofReal
  obtain ⟨C, hC⟩ := hDecay
  have hscaled : ∃ᶠ k in atTop,
      (∫⁻ i, ENNReal.ofReal (F k i) ∂μ) ≤ ENNReal.ofReal C := by
    refine hC.mono fun k hk => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal ((hInt k).const_mul _) (ae_of_all _ (hF k))]
    apply ENNReal.ofReal_le_ofReal
    change (∫ i, Real.exp (a k) * D k i ∂μ) ≤ C
    rw [integral_const_mul]
    calc
      _ ≤ Real.exp (a k) * (C * Real.exp (-(a k))) :=
        mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le
      _ = C := by rw [← mul_assoc, mul_comm (Real.exp (a k)) C, mul_assoc,
                       ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hAvg : liminf (fun k => ∫⁻ i, ENNReal.ofReal (F k i) ∂μ) atTop ≤
      ENNReal.ofReal C :=
    liminf_le_of_frequently_le' hscaled
  have hFinite : (∫⁻ i, liminf (fun k => ENNReal.ofReal (F k i)) atTop ∂μ) ≠ ∞ :=
    ne_of_lt ((lintegral_liminf_le hMeas).trans_lt (hAvg.trans_lt ENNReal.ofReal_lt_top))
  have hHole : ∀ᵐ i ∂μ, ν i (Ioo 0 M) = 0 := by
    filter_upwards [ae_lt_top (Measurable.liminf hMeas) hFinite] with i hi
    have habs (k) : (Real.nnabs (F k i) : ℝ≥0∞) = ENNReal.ofReal (F k i) := by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_nnabs, abs_of_nonneg (hF k i)]
    obtain ⟨C', hC'⟩ := ENNReal.exists_frequently_lt_of_liminf_ne_top
      (show liminf (fun k => (Real.nnabs (F k i) : ℝ≥0∞)) atTop ≠ ∞ by simpa only [habs] using hi.ne)
    refine hole_of_frequently_firstDiff_le (hnonneg i) hs hM ⟨C', hC'.mono fun k hk => ?_⟩
    have hpos := Real.exp_pos (a k)
    change F k i < C' at hk
    change D k i ≤ C' * Real.exp (-(a k))
    rw [Real.exp_neg]
    exact (le_div_iff₀ hpos).2 (by simpa [F, mul_comm] using hk.le)
  intro i k
  let B (j : X) := (ν j).real univ * Real.exp (-(a k))
  have hBound : ∀ᵐ j ∂μ, D k j ≤ B j :=
    hHole.mono fun j hj => firstDiff_le_of_hole (hnonneg j) hs hM hj k
  have hEq : (fun j => max (D k j) (B j)) = B :=
    Measure.eq_of_ae_eq (hBound.mono fun j hj => max_eq_right hj)
      ((hDiff k).max (hMass.mul continuous_const)) (hMass.mul continuous_const)
  exact max_eq_right_iff.mp (congrFun hEq i)

/-! ## Spectral data of the November Wightman interface -/

variable {H : HilbertSpace} {Labels : FieldLabels}

lemma continuous_time : Continuous YangMills.time := by unfold YangMills.time; fun_prop

lemma measurable_time : Measurable YangMills.time := continuous_time.measurable

lemma continuous_spatial : Continuous YangMills.spatial := by
  unfold YangMills.spatial; fun_prop

lemma measurableSet_forwardCone : MeasurableSet forwardCone :=
  (isClosed_le (continuous_norm.comp continuous_spatial) continuous_time).measurableSet

/-- The energy spectral measure of a state: the joint spectral measure pushed to `p⁰`. -/
def energyMeasure (θ : WightmanTheory H Labels) (ψ : H.carrier) : Measure ℝ :=
  (θ.energyMomentum.diagonal ψ).map YangMills.time

instance (θ : WightmanTheory H Labels) (ψ : H.carrier) : IsFiniteMeasure (energyMeasure θ ψ) := by
  unfold energyMeasure; infer_instance

/-- Energy Laplace data, formally `⟨ψ, e^{-tH} ψ⟩`; the interface defines no `e^{-tH}`, so it is
defined here as the integral `∫ e^{-tE} dμ_ψ(E)`. -/
def laplace (θ : WightmanTheory H Labels) (ψ : H.carrier) (t : ℝ) : ℝ :=
  ∫ E, Real.exp (-(t * E)) ∂(energyMeasure θ ψ)

/-- The spectral region whose projection must vanish for a gap `Δ`. -/
def gapRegion (Δ : ℝ) : Set Spacetime := {p | p ≠ 0 ∧ YangMills.time p < Δ}

lemma measurableSet_gapRegion (Δ : ℝ) : MeasurableSet (gapRegion Δ) := by
  have : IsOpen ({p : Spacetime | p ≠ 0} ∩ {p | YangMills.time p < Δ}) :=
    isOpen_ne.inter (isOpen_lt continuous_time continuous_const)
  exact this.measurableSet

/-- **Clay mass gap, energy form.**  `E({p ≠ 0, p⁰ < Δ}) = 0`.  Under `θ.Axioms` (W0 spectral
representation and unique vacuum, W2 vacuum invariance) the range of `E({0})` is `ℂΩ`, so
the projector on `{p ≠ 0}` projects onto `Ω^⊥`. By positive energy (W0) the spectrum lies in the closed forward cone, where `p ≠ 0`
forces `p⁰ > 0`.  Hence this says the energy `H = P⁰` restricted to `Ω^⊥` has spectrum in
`[Δ, ∞)`. -/
def MassGap (θ : WightmanTheory H Labels) (Δ : ℝ) : Prop :=
  θ.energyMomentum.projection (gapRegion Δ) = 0

/-- The Clay requirement: a gap of some positive size.  (`MassGap θ Δ` is trivial for `Δ ≤ 0`
under positive energy; the theorems below take `0 < M`.) -/
def HasMassGap (θ : WightmanTheory H Labels) : Prop := ∃ Δ > 0, MassGap θ Δ

/-- N3 for one state: common-rate first-difference decay of the energy Laplace data. -/
def FirstDiffDecay (θ : WightmanTheory H Labels) (s M : ℝ) (u : H.carrier) : Prop :=
  ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
    laplace θ u (2 * k * s) - laplace θ u ((2 * k + 1) * s) ≤ C * Real.exp (-(2 * k * s * M))

/-! ### Projection lemmas -/

private theorem projection_idem_apply (μ : EnergyMomentumMeasure H) {S : Set Spacetime}
    (hS : MeasurableSet S) (u : H.carrier) :
    μ.projection S (μ.projection S u) = μ.projection S u := by
  simpa using congrArg (fun A : H.Operator => A u) (μ.intersection hS hS)

theorem diagonal_real_eq_norm_sq (μ : EnergyMomentumMeasure H) {S : Set Spacetime}
    (hS : MeasurableSet S) (u : H.carrier) :
    (μ.diagonal u).real S = ‖μ.projection S u‖ ^ 2 := by
  have h := μ.diagonalIdentity hS u
  have hin : inner ℂ u (μ.projection S u) = ((‖μ.projection S u‖ ^ 2 : ℝ) : ℂ) := by
    calc inner ℂ u (μ.projection S u) = inner ℂ u (μ.projection S (μ.projection S u)) := by
          rw [projection_idem_apply μ hS]
      _ = inner ℂ ((μ.projection S).adjoint u) (μ.projection S u) :=
          (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      _ = inner ℂ (μ.projection S u) (μ.projection S u) := by rw [μ.selfAdjoint hS]
      _ = ((‖μ.projection S u‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  exact_mod_cast h.trans hin

theorem diagonal_eq_zero_iff (μ : EnergyMomentumMeasure H) {S : Set Spacetime}
    (hS : MeasurableSet S) (u : H.carrier) :
    μ.diagonal u S = 0 ↔ μ.projection S u = 0 := by
  rw [← measureReal_eq_zero_iff (measure_ne_top _ _), diagonal_real_eq_norm_sq μ hS,
    pow_eq_zero_iff two_ne_zero, norm_eq_zero]

private theorem projection_apply_eq_self_iff (μ : EnergyMomentumMeasure H) {S : Set Spacetime}
    (hS : MeasurableSet S) (u : H.carrier) :
    μ.projection S u = u ↔ μ.diagonal u Sᶜ = 0 := by
  constructor
  · intro hu
    apply (diagonal_eq_zero_iff μ hS.compl u).2
    rw [← hu, ← ContinuousLinearMap.comp_apply, μ.intersection hS.compl hS,
      compl_inter_self, μ.empty]
    simp
  · intro hc
    have hmass := measure_inter_conull (s := univ) hc
    rw [univ_inter] at hmass
    have hdiag : (μ.diagonal u).real S = ‖u‖ ^ 2 := by
      rw [measureReal_def, hmass, ← measureReal_def,
        diagonal_real_eq_norm_sq μ MeasurableSet.univ, μ.univ]
      rfl
    have hi : (inner ℂ u (μ.projection S u)).re = ‖u‖ ^ 2 := by
      rw [← μ.diagonalIdentity hS, Complex.ofReal_re, hdiag]
    have hnorm : ‖μ.projection S u‖ ^ 2 = ‖u‖ ^ 2 :=
      (diagonal_real_eq_norm_sq μ hS u).symm.trans hdiag
    have hsub : ‖u - μ.projection S u‖ ^ 2 = 0 := by
      rw [norm_sub_sq (𝕜 := ℂ), show RCLike.re (inner ℂ u (μ.projection S u)) =
        (inner ℂ u (μ.projection S u)).re from rfl, hi, hnorm]
      ring
    exact (sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hsub))).symm

/-! ### The vacuum spectral subspace -/

variable {θ : WightmanTheory H Labels}

private theorem charFun_smul_dirac_zero (c : ENNReal) (x : Spacetime) :
    charFun (c • Measure.dirac (0 : Spacetime)) x = (c.toReal : ℂ) := by
  simp [charFun_apply, integral_smul_measure]

/-- A state is fixed by the projection at zero joint energy–momentum exactly when every
spacetime translation fixes it. -/
theorem projection_zeroMomentum_eq_self_iff (h0 : θ.W0) (u : H.carrier) :
    θ.energyMomentum.projection ({0} : Set Spacetime) u = u ↔
      ∀ x, θ.translations.operator x u = u := by
  let μ := θ.energyMomentum.diagonal u
  have htotal : (μ.real univ : ℂ) = inner ℂ u u := by
    simpa only [charFun_zero, θ.translations.identity, ContinuousLinearMap.id_apply]
      using h0.spectralRepresentation u 0
  rw [projection_apply_eq_self_iff _ (measurableSet_singleton _)]
  change μ ({0} : Set Spacetime)ᶜ = 0 ↔ _
  constructor
  · intro hμ x
    have hmass : μ ({0} : Set Spacetime) = μ univ := by
      simpa only [univ_inter] using measure_inter_conull (s := univ) hμ
    have hdirac : μ = μ univ • Measure.dirac 0 := by
      have hae : ∀ᵐ p ∂μ, p ∈ ({0} : Set Spacetime) := by
        exact ae_iff.2 hμ
      calc μ = μ.restrict {0} := (Measure.restrict_eq_self_of_ae_mem hae).symm
        _ = μ univ • Measure.dirac 0 := by rw [Measure.restrict_singleton, hmass]
    have hi : inner ℂ u (θ.translations.operator x u) = inner ℂ u u := by
      rw [← h0.spectralRepresentation u x]
      change charFun μ x = _
      rw [hdirac, charFun_smul_dirac_zero]
      exact htotal
    have hsub : ‖u - θ.translations.operator x u‖ ^ 2 = 0 := by
      rw [norm_sub_sq (𝕜 := ℂ), hi, inner_self_eq_norm_sq, θ.translations.unitary]
      ring
    exact (sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hsub))).symm
  · intro hu
    haveI : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (θ.energyMomentum.diagonal u))
    haveI : IsFiniteMeasure (μ univ • Measure.dirac (0 : Spacetime)) :=
      (Measure.dirac (0 : Spacetime)).smul_finite (measure_ne_top μ _)
    have hdirac : μ = μ univ • Measure.dirac 0 := by
      apply Measure.ext_of_charFun
      funext x
      rw [charFun_smul_dirac_zero, show charFun μ x = _ from h0.spectralRepresentation u x,
        hu x]
      exact htotal.symm
    conv_lhs => rw [hdirac]
    simp [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _).compl]

private theorem projection_zeroMomentum_vacuum (h0 : θ.W0) (h2 : θ.W2) :
    θ.energyMomentum.projection ({0} : Set Spacetime) θ.fields.vacuum.1 =
      θ.fields.vacuum.1 := by
  apply (projection_zeroMomentum_eq_self_iff h0 _).2
  intro x
  rw [← θ.translationCompatibility x]
  exact h2.vacuumInvariant (θ.poincare.pureTranslation x)

/-- The range of the joint spectral projection at zero momentum is the vacuum line. -/
theorem range_projection_zeroMomentum (h0 : θ.W0) (h2 : θ.W2) :
    (θ.energyMomentum.projection ({0} : Set Spacetime)).toLinearMap.range =
      ℂ ∙ θ.fields.vacuum.1 := by
  let P := θ.energyMomentum.projection ({0} : Set Spacetime)
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    have hidem : P (P u) = P u := by
      exact projection_idem_apply θ.energyMomentum (measurableSet_singleton _) u
    exact Submodule.mem_span_singleton.2
      (h0.uniqueVacuum (P u) ((projection_zeroMomentum_eq_self_iff h0 (P u)).1 hidem))
  · exact (Submodule.span_singleton_le_iff_mem _ _).2
      ⟨θ.fields.vacuum.1, projection_zeroMomentum_vacuum h0 h2⟩

/-- The projection at zero joint energy–momentum is the orthogonal projection onto the
normalized vacuum. -/
theorem projection_zeroMomentum_apply (hA : θ.Axioms) (u : H.carrier) :
    θ.energyMomentum.projection ({0} : Set Spacetime) u =
      inner ℂ θ.fields.vacuum.1 u • θ.fields.vacuum.1 := by
  let P := θ.energyMomentum.projection ({0} : Set Spacetime)
  let Ω := θ.fields.vacuum.1
  have hline := range_projection_zeroMomentum hA.w0 hA.w2
  have hrange : P u ∈ P.toLinearMap.range := ⟨u, rfl⟩
  change P.toLinearMap.range = ℂ ∙ Ω at hline
  rw [hline] at hrange
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hrange
  have hfix : P Ω = Ω := projection_zeroMomentum_vacuum hA.w0 hA.w2
  have hinner : inner ℂ Ω (P u) = inner ℂ Ω u := by
    rw [← ContinuousLinearMap.adjoint_inner_left, show P.adjoint = P from
      θ.energyMomentum.selfAdjoint (measurableSet_singleton _), hfix]
  have hone : inner ℂ Ω Ω = 1 := by
    rw [inner_self_eq_norm_sq_to_K, show ‖Ω‖ = 1 from hA.w1.domain.normalizedVacuum]
    norm_num
  have hcoef : c = inner ℂ Ω u := by
    rw [← hinner, ← hc, inner_smul_right, hone, mul_one]
  exact hc.symm.trans (congrArg (· • Ω) hcoef)

/-! ### Positive energy: spectral measures live on the forward cone -/

lemma time_nonneg_of_mem_cone {p : Spacetime} (hp : p ∈ forwardCone) : 0 ≤ YangMills.time p :=
  (norm_nonneg _).trans hp

lemma time_pos_of_mem_cone {p : Spacetime} (hp : p ∈ forwardCone) (h0 : p ≠ 0) :
    0 < YangMills.time p := by
  have hp' : ‖spatial p‖ ≤ YangMills.time p := hp
  by_contra hle
  replace hle := not_lt.1 hle
  apply h0
  have ht : YangMills.time p = 0 := le_antisymm hle (time_nonneg_of_mem_cone hp)
  have hs : spatial p = 0 := norm_eq_zero.1 (le_antisymm (hp'.trans hle) (norm_nonneg _))
  refine PiLp.ext fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact ht
  · have := congrArg (fun v : Space => v j) hs
    simpa [spatial] using this

lemma diagonal_cone_compl (hpos : θ.energyMomentum.projection forwardConeᶜ = 0)
    (u : H.carrier) : θ.energyMomentum.diagonal u forwardConeᶜ = 0 :=
  (diagonal_eq_zero_iff _ measurableSet_forwardCone.compl u).2 (by rw [hpos]; rfl)

/-- At zero energy the forward-cone condition forces all spatial momentum coordinates to
vanish as well. Hence the two spectral projections agree. -/
theorem projection_zeroEnergy_eq_zeroMomentum (h0 : θ.W0) :
    θ.energyMomentum.projection (YangMills.time ⁻¹' ({0} : Set ℝ)) =
      θ.energyMomentum.projection ({0} : Set Spacetime) := by
  let S : Set Spacetime := {0}
  let T := YangMills.time ⁻¹' ({0} : Set ℝ)
  let μ := θ.energyMomentum
  have hS : MeasurableSet S := measurableSet_singleton _
  have hT : MeasurableSet T := measurable_time (measurableSet_singleton _)
  have hST : S ⊆ T := by
    intro p hp
    obtain rfl : p = 0 := by simpa [S] using hp
    simp [T, YangMills.time]
  have hcone : Sᶜ ∩ T ⊆ forwardConeᶜ := by
    intro p hp hc
    have hne : p ≠ 0 := by simpa [S] using hp.1
    have ht : YangMills.time p = 0 := by simpa [T] using hp.2
    exact (time_pos_of_mem_cone hc hne).ne' ht
  ext u
  have hnull : μ.projection (Sᶜ ∩ T) u = 0 :=
    (diagonal_eq_zero_iff μ (hS.compl.inter hT) u).1
      (measure_mono_null hcone (diagonal_cone_compl h0.positiveEnergy u))
  have hfix : μ.projection S (μ.projection T u) = μ.projection T u := by
    apply (projection_apply_eq_self_iff μ hS _).2
    apply (diagonal_eq_zero_iff μ hS.compl _).2
    rwa [← ContinuousLinearMap.comp_apply, μ.intersection hS.compl hT]
  calc μ.projection T u = μ.projection S (μ.projection T u) := hfix.symm
    _ = μ.projection S u := by
      rw [← ContinuousLinearMap.comp_apply, μ.intersection hS hT, inter_eq_left.2 hST]

/-- The atom at zero in a state's energy spectral measure is its squared vacuum overlap. -/
theorem energyMeasure_zero (hA : θ.Axioms) (u : H.carrier) :
    (energyMeasure θ u).real ({0} : Set ℝ) = ‖inner ℂ θ.fields.vacuum.1 u‖ ^ 2 := by
  have hS : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton _
  rw [measureReal_def, energyMeasure, Measure.map_apply measurable_time hS, ← measureReal_def,
    diagonal_real_eq_norm_sq _ (measurable_time hS),
    projection_zeroEnergy_eq_zeroMomentum hA.w0, projection_zeroMomentum_apply hA,
    norm_smul, hA.w1.domain.normalizedVacuum, mul_one]

lemma energyMeasure_Iio (hpos : θ.energyMomentum.projection forwardConeᶜ = 0)
    (u : H.carrier) : energyMeasure θ u (Iio 0) = 0 := by
  rw [energyMeasure, Measure.map_apply measurable_time measurableSet_Iio]
  exact measure_mono_null (show YangMills.time ⁻¹' Iio 0 ⊆ forwardConeᶜ from
    fun p hp hc => absurd (time_nonneg_of_mem_cone hc) (not_le.2 hp))
    (diagonal_cone_compl hpos u)

/-- On the forward cone the gap region is exactly `{0 < p⁰ < Δ}`. -/
theorem diagonal_gapRegion_eq (hpos : θ.energyMomentum.projection forwardConeᶜ = 0)
    (u : H.carrier) (Δ : ℝ) :
    θ.energyMomentum.diagonal u (gapRegion Δ) = energyMeasure θ u (Ioo 0 Δ) := by
  have hc := diagonal_cone_compl hpos u
  rw [energyMeasure, Measure.map_apply measurable_time measurableSet_Ioo,
    ← measure_inter_conull (s := gapRegion Δ) hc,
    ← measure_inter_conull (s := YangMills.time ⁻¹' Ioo 0 Δ) hc]
  congr 1
  ext p
  constructor
  · rintro ⟨⟨hne, hlt⟩, hcone⟩
    exact ⟨⟨time_pos_of_mem_cone hcone hne, hlt⟩, hcone⟩
  · rintro ⟨⟨hgt, hlt⟩, hcone⟩
    refine ⟨⟨fun h => ?_, hlt⟩, hcone⟩
    subst h
    simp [YangMills.time] at hgt

theorem energyMeasure_real_univ (u : H.carrier) :
    (energyMeasure θ u).real univ = ‖u‖ ^ 2 := by
  rw [measureReal_def, energyMeasure, Measure.map_apply measurable_time MeasurableSet.univ,
    preimage_univ, ← measureReal_def,
    diagonal_real_eq_norm_sq _ MeasurableSet.univ, θ.energyMomentum.univ]
  rfl

theorem laplace_firstDiff (hpos : θ.energyMomentum.projection forwardConeᶜ = 0)
    (u : H.carrier) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    laplace θ u (2 * k * s) - laplace θ u ((2 * k + 1) * s) =
      ∫ E, firstDiffKernel s k E ∂(energyMeasure θ u) := by
  have h0 := energyMeasure_Iio hpos u
  unfold laplace
  rw [← integral_sub (integrable_exp_neg_mul h0 (by positivity))
    (integrable_exp_neg_mul h0 (by positivity))]
  congr 1
  ext E
  exact firstDiffKernel_eq s k E

/-! ### Per-state equivalence -/

theorem projection_zero_of_firstDiffDecay
    (hpos : θ.energyMomentum.projection forwardConeᶜ = 0) {s M : ℝ} (hs : 0 < s) (hM : 0 < M)
    {u : H.carrier} (h : FirstDiffDecay θ s M u) :
    θ.energyMomentum.projection (gapRegion M) u = 0 := by
  rw [← diagonal_eq_zero_iff _ (measurableSet_gapRegion M), diagonal_gapRegion_eq hpos]
  obtain ⟨C, hC⟩ := h
  exact hole_of_firstDiff_le (energyMeasure_Iio hpos u) hs hM
    ⟨C, hC.mono fun k hk => by rwa [laplace_firstDiff hpos u hs] at hk⟩

theorem firstDiff_le_of_projection_zero
    (hpos : θ.energyMomentum.projection forwardConeᶜ = 0) {s M : ℝ} (hs : 0 < s) (hM : 0 < M)
    {u : H.carrier} (h : θ.energyMomentum.projection (gapRegion M) u = 0) (k : ℕ) :
    laplace θ u (2 * k * s) - laplace θ u ((2 * k + 1) * s) ≤
      ‖u‖ ^ 2 * Real.exp (-(2 * k * s * M)) := by
  have hhole : energyMeasure θ u (Ioo 0 M) = 0 := by
    rw [← diagonal_gapRegion_eq hpos, diagonal_eq_zero_iff _ (measurableSet_gapRegion M)]
    exact h
  rw [laplace_firstDiff hpos u hs, ← energyMeasure_real_univ]
  exact firstDiff_le_of_hole (energyMeasure_Iio hpos u) hs hM hhole k

/-- Forward direction for **every** state, with the explicit constant `C = ‖u‖²`. -/
theorem firstDiffDecay_of_massGap
    (hpos : θ.energyMomentum.projection forwardConeᶜ = 0) {s M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (hgap : MassGap θ M) (u : H.carrier) : FirstDiffDecay θ s M u :=
  ⟨‖u‖ ^ 2, Eventually.of_forall fun k =>
    firstDiff_le_of_projection_zero hpos hs hM (by rw [hgap]; rfl) k⟩

/-- Backward direction for any set of states with dense linear span. -/
theorem massGap_of_denseSpan
    (hpos : θ.energyMomentum.projection forwardConeᶜ = 0) {s M : ℝ} (hs : 0 < s) (hM : 0 < M)
    {G : Set H.carrier} (hG : Dense (Submodule.span ℂ G : Set H.carrier))
    (h : ∀ u ∈ G, FirstDiffDecay θ s M u) : MassGap θ M := by
  set P := θ.energyMomentum.projection (gapRegion M) with hP
  have hker : Submodule.span ℂ G ≤ LinearMap.ker (P : H.carrier →ₗ[ℂ] H.carrier) :=
    Submodule.span_le.2 fun u hu => projection_zero_of_firstDiffDecay hpos hs hM (h u hu)
  have hclosed : IsClosed ((LinearMap.ker (P : H.carrier →ₗ[ℂ] H.carrier)) : Set H.carrier) :=
    P.isClosed_ker
  show P = 0
  ext v
  have hv : v ∈ closure (Submodule.span ℂ G : Set H.carrier) := hG v
  have := closure_minimal hker hclosed hv
  simpa using this

/-- The criterion using only W0's positive energy and W1's domain axioms. -/
theorem massGap_iff_of_positiveEnergy
    (hpos : θ.energyMomentum.projection forwardConeᶜ = 0) (hdom : θ.fields.DomainAxioms)
    {s M : ℝ} (hs : 0 < s) (hM : 0 < M) :
    MassGap θ M ↔ ∀ word, FirstDiffDecay θ s M (θ.fields.vector word).1 := by
  refine ⟨fun hgap word => firstDiffDecay_of_massGap hpos hs hM hgap _, fun h => ?_⟩
  have hG : Dense (Submodule.span ℂ (Set.range fun word => (θ.fields.vector word).1) :
      Set H.carrier) := by
    rw [← hdom.cyclicVacuum]; exact hdom.denseDomain
  exact massGap_of_denseSpan hpos hs hM hG (by rintro _ ⟨w, rfl⟩; exact h w)

/-- **Main theorem (R0 on the interface).**  Under the Wightman axioms, the Clay energy gap
`M` holds iff every field word has common-rate (`e^{-2ksM}`) first-difference decay of its
energy Laplace data. -/
theorem massGap_iff_fieldWord_firstDiff (θ : WightmanTheory H Labels) (hax : θ.Axioms)
    {s M : ℝ} (hs : 0 < s) (hM : 0 < M) :
    MassGap θ M ↔ ∀ word : List (Labels.carrier × TestFunction), ∃ C : ℝ,
      ∀ᶠ k : ℕ in atTop,
        laplace θ (θ.fields.vector word).1 (2 * k * s) -
            laplace θ (θ.fields.vector word).1 ((2 * k + 1) * s) ≤
          C * Real.exp (-(2 * k * s * M)) :=
  massGap_iff_of_positiveEnergy hax.w0.positiveEnergy hax.w1.domain hs hM

/-! ## Instantiation on the November objects -/

/-- The criterion for the Wightman theory `T.theory` of a reconstructed November hierarchy. -/
theorem hierarchy_massGap_iff {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hR : T.Reconstructed) {s M : ℝ} (hs : 0 < s) (hM : 0 < M) :
    MassGap T.theory M ↔ ∀ word, FirstDiffDecay T.theory s M (T.theory.fields.vector word).1 :=
  massGap_iff_fieldWord_firstDiff T.theory hR.axioms hs hM

/-! ## Non-vacuity of the scalar criterion -/

/-- Two atoms `δ₀ + δ₁` (vacuum-like atom plus mass `1`): the hole `(0,1)` is empty, so the
decay bound holds with constant `2` at every `k`. -/
example (k : ℕ) :
    ∫ E, firstDiffKernel 1 k E ∂(Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ) : Measure ℝ) ≤
      2 * Real.exp (-(2 * k * 1 * 1)) := by
  have h0 : (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ) : Measure ℝ) (Iio 0) = 0 := by
    simp [Measure.add_apply, measurableSet_Iio]
  have hhole : (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ) : Measure ℝ) (Ioo 0 1) = 0 := by
    simp [Measure.add_apply, measurableSet_Ioo]
  have := firstDiff_le_of_hole h0 one_pos one_pos hhole k
  have hmass : (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ) : Measure ℝ).real univ = 2 := by
    simp [measureReal_def, Measure.add_apply]; norm_num
  rwa [hmass] at this

/-- Two atoms `δ₀ + δ_{1/2}` with target gap `1`: the hole fails, so **no** constant gives the
`e^{-2k}` decay — the criterion is not vacuously satisfied. -/
example : ¬ ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
    ∫ E, firstDiffKernel 1 k E ∂(Measure.dirac (0 : ℝ) + Measure.dirac (1 / 2 : ℝ) : Measure ℝ) ≤
      C * Real.exp (-(2 * k * 1 * 1)) := by
  intro h
  have h0 : (Measure.dirac (0 : ℝ) + Measure.dirac (1 / 2 : ℝ) : Measure ℝ) (Iio 0) = 0 := by
    simp [Measure.add_apply, measurableSet_Iio]
  have := hole_of_firstDiff_le h0 one_pos one_pos h
  simp [Measure.add_apply, measurableSet_Ioo] at this
  norm_num at this

end NovemberBridge

end

#print axioms NovemberBridge.massGap_iff_fieldWord_firstDiff
#print axioms NovemberBridge.hole_of_firstDiff_le
#print axioms NovemberBridge.firstDiff_le_of_hole
#print axioms NovemberBridge.range_projection_zeroMomentum
#print axioms NovemberBridge.projection_zeroMomentum_apply
#print axioms NovemberBridge.projection_zeroEnergy_eq_zeroMomentum
#print axioms NovemberBridge.energyMeasure_zero
#print axioms NovemberBridge.firstDiff_le_of_mixture
