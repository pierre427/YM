import OctoberBridge.SelectedPhaseGram
import PublicWilson
import YM.Phase.Mixture
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Transport of Periodic Wilson Cutoff Inequalities to the Selected October Phase

This module connects the pinned October periodic Wilson cutoff family
(`YangMills.WilsonFamily.Converges` / `YM.Extraction.Order.Ordered`) to the
selected-phase Euclidean Gram criterion in `OctoberBridge.SelectedPhaseGram`
(`final_massGap_of_selected_word_firstDiff`), retaining the periodic cutoff
three-shift inequality at a common positive rate `M > 0` as an explicit open
hypothesis and introducing no alternate lattice law.

The transport has three stages:
1. **Mesh-then-volume and bump-to-point transport**: signed real linear
   inequalities on finite combinations of cutoff smeared correlations pass
   through the full mesh limit followed by the refined volume limit, and then
   through shrinking separated bumps to unselected point-word pairings.
2. **Character-spectator phase localization**: using the actual October slab
   algebra (`YM.OS.Spread`, `YM.OS.Spread.Resolution`, `YM.OS.Semigroup.emerges`),
   spectator words separated by empty slabs of width `R → ∞` localize an
   unselected-packet inequality to a weighted integral over the compact
   character space; Stone–Weierstrass and full support of the phase measure
   extract the pointwise inequality at every character, including `F.α.atPoint`.
3. **Three-shift contraction to `MassGap`**: semigroup shift symmetry turns the
   selected-phase three-shift defect inequality at shifts `(0, s, 2s)` into
   exponential first-difference decay at rate `M`, closing directly into
   `final_massGap_of_selected_word_firstDiff`.
-/

set_option autoImplicit false

noncomputable section

namespace OctoberBridge

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace NNReal Topology

/-! ### Section 1: Mesh-then-volume and bump-to-point transport -/

section LimitTransport

/-- Finite complex-linear combinations preserve the mesh-then-volume limit
`YM.Extraction.Order.limits`. -/
theorem order_limits_linearComb {ι : Type*} [Fintype ι] (f : YM.Extraction.Order)
    (A : ι → ℕ → Prop) (W : ι → ℕ → ℕ → ℂ) (L : ι → ℂ) (a : ι → ℂ)
    (hW : ∀ j, f.limits (A j) (W j) (L j)) :
    f.limits (fun p => ∀ j, A j p)
      (fun N p => ∑ j, a j * W j N p)
      (∑ j, a j * L j) := by
  classical
  have hA : ∀ᶠ k : ℕ in atTop, ∀ j, A j (f.per k) := by
    simpa only [eventually_all] using fun j => (hW j).1
  choose v hvRow hvLim using fun j => (hW j).2
  refine ⟨hA, fun p => ∑ j, a j * v j p, ?_, ?_⟩
  · intro p hp
    exact tendsto_finsetSum Finset.univ fun j _ =>
      tendsto_const_nhds.mul (hvRow j p (hp j))
  · exact tendsto_finsetSum Finset.univ fun j _ =>
      tendsto_const_nhds.mul (hvLim j)

/-- Taking real parts preserves `YM.Extraction.Order.limits`. -/
theorem order_limits_re {f : YM.Extraction.Order} {A : ℕ → Prop}
    {W : ℕ → ℕ → ℂ} {L : ℂ} (hW : f.limits A W L) :
    f.limits A (fun N p => (W N p).re) L.re := by
  obtain ⟨hA, v, hvRow, hvLim⟩ := hW
  exact ⟨hA, fun p => (v p).re,
    fun p hp => Complex.continuous_re.continuousAt.tendsto.comp (hvRow p hp),
    Complex.continuous_re.continuousAt.tendsto.comp hvLim⟩

/-- An `Order.upper` bound passes to the mesh-then-volume limit. -/
theorem order_limit_le_of_upper {f : YM.Extraction.Order} {A : ℕ → Prop}
    {X : ℕ → ℕ → ℝ} {x b : ℝ}
    (hLim : f.limits A X x) (hUp : f.upper X b) : x ≤ b := by
  by_contra hlt
  push Not at hlt
  set ε : ℝ := (x - b) / 2
  have hε : 0 < ε := by positivity
  have hLateLt : f.late fun N p => b + ε < X N p :=
    YM.Extraction.Order.neighborhood hLim (Ioi_mem_nhds (by dsimp only [ε]; linarith))
  have hLateLe : f.late fun N p => X N p ≤ b + ε := hUp ε hε
  have hFalse : f.late fun _ _ => False := by
    filter_upwards [hLateLt, hLateLe] with k hk1 hk2
    filter_upwards [hk1, hk2] with j hj1 hj2
    linarith
  obtain ⟨k, hk⟩ := hFalse.exists
  obtain ⟨_, hj⟩ := hk.exists
  exact hj

/-- Iterated `Filter.limsup` upper bounds in the mesh-then-volume order imply
the filter predicate `YM.Extraction.Order.upper`. -/
theorem order_upper_of_limsup_le {f : YM.Extraction.Order} {X : ℕ → ℕ → ℝ} {b : ℝ}
    (hBdd : ∀ᶠ k : ℕ in atTop,
      IsBoundedUnder (· ≤ ·) atTop (fun j => X (f.mesh j) (f.per k)))
    (hBddOuter : IsBoundedUnder (· ≤ ·) atTop
      (fun k => limsup (fun j => X (f.mesh j) (f.per k)) atTop))
    (hLimsup : limsup (fun k => limsup (fun j => X (f.mesh j) (f.per k)) atTop) atTop ≤ b) :
    f.upper X b := by
  intro ε hε
  have hOuter : ∀ᶠ k : ℕ in atTop,
      limsup (fun j => X (f.mesh j) (f.per k)) atTop < b + ε :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt hLimsup (lt_add_of_pos_right b hε)) hBddOuter
  filter_upwards [hOuter, hBdd] with k hk hbk
  exact (eventually_lt_of_limsup_lt hk hbk).mono fun _ hj => hj.le

/-- Any finite real-part linear combination of mesh-then-volume convergent
complex sequences inherits an `Order.upper` bound in the limit. -/
theorem order_linearComb_le_of_upper {ι : Type*} [Fintype ι] (f : YM.Extraction.Order)
    (A : ι → ℕ → Prop) (W : ι → ℕ → ℕ → ℂ) (L : ι → ℂ) (a : ι → ℂ) {b : ℝ}
    (hW : ∀ j, f.limits (A j) (W j) (L j))
    (hUp : f.upper (fun N p => (∑ j, a j * W j N p).re) b) :
    (∑ j, a j * L j).re ≤ b :=
  order_limit_le_of_upper (order_limits_re (order_limits_linearComb f A W L a hW)) hUp

/-- Direct transport for the public `YangMills.WilsonFamily.Converges` interface. -/
theorem wilson_converges_linearComb_le_of_upper {g : YangMills.GaugeGroup}
    (C : YangMills.WilsonFamily g) {volumeOrder : YM.Extraction.Sequence}
    {unselected : {n : ℕ} → (Fin n → C.Token) → YangMills.Points n → ℂ}
    (hConv : C.Converges volumeOrder unselected)
    {ι : Type*} [Fintype ι] (n : ι → ℕ)
    (v : ∀ j, Fin (n j) → C.Token) (t : ∀ j, YangMills.WilsonFamily.SeparatedTest (n j))
    (a : ι → ℂ) {b : ℝ}
    (hUp : (YM.Extraction.Order.mk .full volumeOrder).upper
      (fun N p => (∑ j, a j * C.smear N p (v j) (t j)).re) b) :
    (∑ j, a j * ∫ x, t j x * unselected (v j) x).re ≤ b :=
  order_linearComb_le_of_upper (YM.Extraction.Order.mk .full volumeOrder)
    (fun j p => C.suitable p (t j))
    (fun j N p => C.smear N p (v j) (t j))
    (fun j => ∫ x, t j x * unselected (v j) x)
    a
    (fun j => hConv (n j) (v j) (t j))
    hUp

/-- Direct transport for the `YM.Spec.Final` ordered Wilson smearing interface. -/
theorem final_smears_linearComb_le_of_upper {g : YM.Gauge} {C : YM.Family g}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {ι : Type*} [Fintype ι] (n : ι → ℕ)
    (v : ∀ j, Fin (n j) → C.book.Token) (t : ∀ j, YM.Test (n j))
    (a : ι → ℂ) {b : ℝ}
    (hUp : p.upper
      (fun N q => (∑ j, a j * YM.Extraction.Order.smears C N q (v j) (t j)).re) b) :
    (∑ j, a j * (t j).applyTo (fun x => S.read x (v j))).re ≤ b :=
  order_linearComb_le_of_upper p
    (fun j q => YM.Extraction.suitable C.S q (t j))
    (fun j N q => YM.Extraction.Order.smears C N q (v j) (t j))
    (fun j => (t j).applyTo (fun x => S.read x (v j)))
    a
    (fun j => F.room.ordered.reads (n j) (v j) (t j))
    hUp

/-- A sequence of nonnegative, real-valued, unit-integral separated tests whose
supports shrink to a separated point `x₀ ∈ YM.conf n` evaluates any continuous
separated kernel at `x₀` in the limit. -/
theorem bump_applyTo_tendsto {n : ℕ} {x₀ : YM.Points n} (hx₀ : x₀ ∈ YM.conf n)
    {K : YM.Points n → ℂ} (hK : ContinuousOn K (YM.conf n))
    (t : ℕ → YM.Test n)
    (hReal : ∀ r y, 0 ≤ (t r y).re ∧ (t r y).im = 0)
    (hMass : ∀ r, ∫ y, (t r y).re = 1)
    (hShrink : ∀ δ : ℝ, 0 < δ → ∀ᶠ r : ℕ in atTop, tsupport (t r) ⊆ Metric.ball x₀ δ) :
    Tendsto (fun r => (t r).applyTo K) atTop (𝓝 (K x₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hContAt : ContinuousAt K x₀ := hK.continuousAt ((YM.conf_open n).mem_nhds hx₀)
  obtain ⟨δ, hδ, hδK⟩ := Metric.continuousAt_iff.mp hContAt (ε / 2) (half_pos hε)
  filter_upwards [hShrink δ hδ] with r hr
  have hIntT : Integrable (fun y => (t r y : ℂ)) :=
    (t r).continuous.integrable_of_hasCompactSupport (t r).hasCompactSupport
  have hIntRe : Integrable (fun y => (t r y).re) := hIntT.re
  have hEqOfReal : ∀ y, (t r y : ℂ) = ((t r y).re : ℂ) := fun y =>
    Complex.ext rfl (hReal r y).2
  have hUnitC : (∫ y, (t r y : ℂ)) = 1 := by
    calc
      (∫ y, (t r y : ℂ)) = ∫ y, ((t r y).re : ℂ) := by
        simp_rw [← hEqOfReal]
      _ = ((∫ y, (t r y).re : ℝ) : ℂ) := integral_ofReal
      _ = 1 := by rw [hMass r]; norm_num
  have hDiff : (t r).applyTo K - K x₀ = ∫ y, (t r y : ℂ) * (K y - K x₀) := by
    have h1 : Integrable (fun y => (t r y : ℂ) * K y) := (t r).smearing hK
    have h2 : Integrable (fun y => (t r y : ℂ) * K x₀) := hIntT.mul_const (K x₀)
    calc
      (t r).applyTo K - K x₀
          = (∫ y, (t r y : ℂ) * K y) - (∫ y, (t r y : ℂ)) * K x₀ := by
              rw [YM.Test.applyTo, hUnitC, one_mul]
      _ = (∫ y, (t r y : ℂ) * K y) - ∫ y, (t r y : ℂ) * K x₀ := by
              rw [integral_mul_const]
      _ = ∫ y, ((t r y : ℂ) * K y - (t r y : ℂ) * K x₀) := (integral_sub h1 h2).symm
      _ = ∫ y, (t r y : ℂ) * (K y - K x₀) := by
              congr 1; ext y; ring
  have hBound : ∀ y, ‖(t r y : ℂ) * (K y - K x₀)‖ ≤ (t r y).re * (ε / 2) := by
    intro y
    by_cases hy : t r y = 0
    · simp [hy]
    · have hyMem : y ∈ Metric.ball x₀ δ := hr (subset_closure hy)
      have hKy : ‖K y - K x₀‖ ≤ ε / 2 := (dist_eq_norm (K y) (K x₀) ▸ hδK hyMem).le
      have hNormT : ‖(t r y : ℂ)‖ = (t r y).re := by
        conv_lhs => rw [hEqOfReal y]
        rw [Complex.norm_real, Real.norm_of_nonneg (hReal r y).1]
      rw [norm_mul, hNormT]
      exact mul_le_mul_of_nonneg_left hKy (hReal r y).1
  rw [dist_eq_norm, hDiff]
  have hIntDiff : Integrable (fun y => (t r y : ℂ) * (K y - K x₀)) :=
    (((t r).smearing hK).sub (hIntT.mul_const (K x₀))).congr
      (Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring)
  have hNormLe : ‖∫ y, (t r y : ℂ) * (K y - K x₀)‖ ≤ ∫ y, (t r y).re * (ε / 2) :=
    (norm_integral_le_integral_norm _).trans
      (integral_mono hIntDiff.norm (hIntRe.mul_const (ε / 2)) hBound)
  have hEval : (∫ y, (t r y).re * (ε / 2)) = ε / 2 := by
    rw [integral_mul_const, hMass r, one_mul]
  linarith

/-- Passing a shrinking-bump limit preserves signed linear inequalities onto
unselected point correlations. -/
theorem bump_to_point_linearComb_le {g : YM.Gauge} {L : YM.Register g} (S : YM.Table L)
    {ι : Type*} [Fintype ι] (n : ι → ℕ)
    (v : ∀ j, Fin (n j) → L.Token) (x : ∀ j, YM.Points (n j))
    (t : ∀ j, ℕ → YM.Test (n j)) (a : ι → ℂ) {b : ℝ}
    (hTendsto : ∀ j,
      Tendsto (fun r => (t j r).applyTo (fun y => S.read y (v j)))
        atTop (𝓝 (S.read (x j) (v j))))
    (hLe : ∀ r, (∑ j, a j * (t j r).applyTo (fun y => S.read y (v j))).re ≤ b) :
    (∑ j, a j * S.read (x j) (v j)).re ≤ b := by
  have hSum : Tendsto
      (fun r => (∑ j, a j * (t j r).applyTo (fun y => S.read y (v j))).re)
      atTop (𝓝 (∑ j, a j * S.read (x j) (v j)).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_finsetSum Finset.univ fun j _ => tendsto_const_nhds.mul (hTendsto j))
  exact le_of_tendsto hSum (Eventually.of_forall hLe)

/-- Combined mesh-then-volume and bump-to-point transport directly on
`YM.Spec.Final`. -/
theorem final_point_linearComb_le_of_smears_upper {g : YM.Gauge} {C : YM.Family g}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    {ι : Type*} [Fintype ι] (n : ι → ℕ)
    (v : ∀ j, Fin (n j) → C.book.Token) (x : ∀ j, YM.Points (n j))
    (t : ∀ j, ℕ → YM.Test (n j)) (a : ι → ℂ) {b : ℝ}
    (hTendsto : ∀ j,
      Tendsto (fun r => (t j r).applyTo (fun y => S.read y (v j)))
        atTop (𝓝 (S.read (x j) (v j))))
    (hUp : ∀ r, p.upper
      (fun N q => (∑ j, a j * YM.Extraction.Order.smears C N q (v j) (t j r)).re) b) :
    (∑ j, a j * S.read (x j) (v j)).re ≤ b :=
  bump_to_point_linearComb_le S n v x t a hTendsto fun r =>
    final_smears_linearComb_le_of_upper F n v (fun j => t j r) a (hUp r)

end LimitTransport

/-! ### Section 2: Character-spectator phase localization -/

section PhaseLocalization

/-- If a continuous real defect `g` on a metric space with a finite full-support
Borel measure satisfies `∫ ‖f x‖^2 * g x ∂μ ≤ 0` for every continuous
`f : C(X, ℂ)`, then `g x ≤ 0` everywhere. -/
theorem le_zero_of_continuous_sq_integral_le_zero {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {g : X → ℝ} (hg : Continuous g)
    (hInt : ∀ f : C(X, ℂ), (∫ x, ‖f x‖ ^ 2 * g x ∂μ) ≤ 0) :
    ∀ x : X, g x ≤ 0 := by
  intro x₀
  by_contra hpos
  push Not at hpos
  have hOpen : IsOpen {x : X | g x₀ / 2 < g x} := isOpen_lt continuous_const hg
  have hx₀ : x₀ ∈ {x : X | g x₀ / 2 < g x} := by
    change g x₀ / 2 < g x₀
    linarith
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hOpen x₀ hx₀
  let φ : X → ℝ := fun x => max 0 (r - dist x x₀)
  have hφCont : Continuous φ :=
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  let f : C(X, ℂ) := ⟨fun x => (φ x : ℂ), Complex.continuous_ofReal.comp hφCont⟩
  have hFNorm : ∀ x, ‖f x‖ = φ x := fun x => by
    change ‖(φ x : ℂ)‖ = φ x
    rw [Complex.norm_real, Real.norm_of_nonneg (le_max_left 0 _)]
  have hNonneg : ∀ x, 0 ≤ ‖f x‖ ^ 2 * g x := by
    intro x
    rw [hFNorm x]
    by_cases hx : x ∈ Metric.ball x₀ r
    · have hgx : 0 < g x := lt_trans (half_pos hpos) (hBall hx)
      exact mul_nonneg (sq_nonneg _) hgx.le
    · have hdist : r ≤ dist x x₀ := not_lt.mp hx
      have hφ0 : φ x = 0 := max_eq_left (sub_nonpos.mpr hdist)
      simp [hφ0]
  have hIntegrandCont : Continuous (fun x => ‖f x‖ ^ 2 * g x) :=
    ((f.continuous.norm.pow 2).mul hg)
  have hIntegrable : Integrable (fun x => ‖f x‖ ^ 2 * g x) μ :=
    hIntegrandCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let s : Set X := Metric.ball x₀ (r / 2)
  have hsOpen : IsOpen s := Metric.isOpen_ball
  have hsNonempty : s.Nonempty := ⟨x₀, Metric.mem_ball_self (half_pos hr)⟩
  have hsPos : 0 < μ.real s :=
    ENNReal.toReal_pos (hsOpen.measure_ne_zero μ hsNonempty) (measure_ne_top μ s)
  let c : ℝ := (r / 2) ^ 2 * (g x₀ / 2)
  have hcPos : 0 < c := mul_pos (pow_pos (half_pos hr) 2) (half_pos hpos)
  have hLowerOnS : ∀ x ∈ s, c ≤ ‖f x‖ ^ 2 * g x := by
    intro x hx
    rw [hFNorm x]
    have hxBall : x ∈ Metric.ball x₀ r :=
      Metric.ball_subset_ball (by linarith) hx
    have hgx : g x₀ / 2 ≤ g x := (hBall hxBall).le
    have hφGe : r / 2 ≤ φ x := by
      have hdist : dist x x₀ < r / 2 := hx
      exact le_trans (by linarith) (le_max_right 0 (r - dist x x₀))
    have hSq : (r / 2) ^ 2 ≤ (φ x) ^ 2 :=
      pow_le_pow_left₀ (half_pos hr).le hφGe 2
    exact mul_le_mul hSq hgx (half_pos hpos).le (sq_nonneg _)
  have hIntPos : c * μ.real s ≤ ∫ x, ‖f x‖ ^ 2 * g x ∂μ := by
    calc
      c * μ.real s = ∫ _ in s, c ∂μ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in s, ‖f x‖ ^ 2 * g x ∂μ :=
        setIntegral_mono_on (integrableOn_const (measure_ne_top μ s))
          hIntegrable.integrableOn hsOpen.measurableSet hLowerOnS
      _ ≤ ∫ x, ‖f x‖ ^ 2 * g x ∂μ :=
        setIntegral_le_integral hIntegrable (Eventually.of_forall hNonneg)
  have hStrict : 0 < ∫ x, ‖f x‖ ^ 2 * g x ∂μ :=
    lt_of_lt_of_le (mul_pos hcPos hsPos) hIntPos
  linarith [hInt f]

/-- Stone–Weierstrass extension: if a star-subalgebra `A` of `C(X, ℂ)` on a
compact metric space separates points, then nonpositivity of `∫ ‖p x‖^2 * g x ∂μ`
for all `p ∈ A` implies `g x ≤ 0` everywhere. -/
theorem le_zero_of_starSubalgebra_sq_integral_le_zero {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (A : StarSubalgebra ℂ C(X, ℂ)) (hSep : A.SeparatesPoints)
    {g : X → ℝ} (hg : Continuous g)
    (hInt : ∀ p ∈ A, (∫ x, ‖p x‖ ^ 2 * g x ∂μ) ≤ 0) :
    ∀ x : X, g x ≤ 0 := by
  have hDense : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hSep
  refine le_zero_of_continuous_sq_integral_le_zero (μ := μ) hg fun f => ?_
  have hfMem : f ∈ closure (A : Set C(X, ℂ)) := by
    have : f ∈ (A.topologicalClosure : Set C(X, ℂ)) := by rw [hDense]; trivial
    exact this
  obtain ⟨u, huA, huTendsto⟩ := mem_closure_iff_seq_limit.mp hfMem
  have hIntTendsto :
      Tendsto (fun n => ∫ x, ‖u n x‖ ^ 2 * g x ∂μ) atTop
        (𝓝 (∫ x, ‖f x‖ ^ 2 * g x ∂μ)) := by
    -- Uniform convergence of `u n` to `f` yields uniform convergence of `‖u n x‖^2 * g x`.
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
    have hB0 : 0 ≤ max B 0 := le_max_right B 0
    set M : ℝ := max B 0
    have hgBound : ∀ x, |g x| ≤ M := fun x =>
      (Real.norm_eq_abs (g x) ▸ hB x (mem_univ x)).trans (le_max_left B 0)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hMu : 0 ≤ μ.real univ := ENNReal.toReal_nonneg
    have hDenPos : 0 < (2 * ‖f‖ + 1) * (M + 1) * (μ.real univ + 1) := by
      positivity
    set δ : ℝ := min 1 (ε / (2 * ((2 * ‖f‖ + 1) * (M + 1) * (μ.real univ + 1))))
    have hδPos : 0 < δ := lt_min zero_lt_one (by positivity)
    filter_upwards [Metric.tendsto_nhds.mp huTendsto δ hδPos] with n hn
    have hNormDiff : ‖u n - f‖ < δ := by rwa [dist_eq_norm] at hn
    have hδLe1 : δ ≤ 1 := min_le_left _ _
    have hIntegrableU : Integrable (fun x => ‖u n x‖ ^ 2 * g x) μ :=
      (((u n).continuous.norm.pow 2).mul hg).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hIntegrableF : Integrable (fun x => ‖f x‖ ^ 2 * g x) μ :=
      ((f.continuous.norm.pow 2).mul hg).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hPtBound : ∀ x, ‖‖u n x‖ ^ 2 * g x - ‖f x‖ ^ 2 * g x‖ ≤
        δ * ((2 * ‖f‖ + 1) * (M + 1)) := by
      intro x
      have hxDiff : ‖u n x - f x‖ ≤ δ :=
        (ContinuousMap.norm_coe_le_norm (u n - f) x).trans hNormDiff.le
      have hxF : ‖f x‖ ≤ ‖f‖ := ContinuousMap.norm_coe_le_norm f x
      have hxU : ‖u n x‖ ≤ ‖f‖ + 1 := by
        have := norm_sub_norm_le (u n x) (f x)
        linarith
      have hAbsNorm : |‖u n x‖ - ‖f x‖| ≤ δ :=
        (abs_norm_sub_norm_le (u n x) (f x)).trans hxDiff
      have hSqDiff : |‖u n x‖ ^ 2 - ‖f x‖ ^ 2| ≤ δ * (2 * ‖f‖ + 1) := by
        have hfac : ‖u n x‖ ^ 2 - ‖f x‖ ^ 2 = (‖u n x‖ - ‖f x‖) * (‖u n x‖ + ‖f x‖) := by ring
        rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul hAbsNorm (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _)) hδPos.le
      have hFac2 : ‖u n x‖ ^ 2 * g x - ‖f x‖ ^ 2 * g x =
          (‖u n x‖ ^ 2 - ‖f x‖ ^ 2) * g x := by ring
      rw [Real.norm_eq_abs, hFac2, abs_mul]
      calc
        |‖u n x‖ ^ 2 - ‖f x‖ ^ 2| * |g x|
            ≤ (δ * (2 * ‖f‖ + 1)) * (M + 1) :=
              mul_le_mul hSqDiff (by linarith [hgBound x]) (abs_nonneg _) (by positivity)
        _ = δ * ((2 * ‖f‖ + 1) * (M + 1)) := by ring
    rw [Real.dist_eq, ← integral_sub hIntegrableU hIntegrableF]
    have hIntLe :
        |∫ x, (‖u n x‖ ^ 2 * g x - ‖f x‖ ^ 2 * g x) ∂μ| ≤
          (δ * ((2 * ‖f‖ + 1) * (M + 1))) * μ.real univ := by
      calc
        |∫ x, (‖u n x‖ ^ 2 * g x - ‖f x‖ ^ 2 * g x) ∂μ|
            = ‖∫ x, (‖u n x‖ ^ 2 * g x - ‖f x‖ ^ 2 * g x) ∂μ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x, ‖‖u n x‖ ^ 2 * g x - ‖f x‖ ^ 2 * g x‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ : X, (δ * ((2 * ‖f‖ + 1) * (M + 1))) ∂μ :=
            integral_mono (hIntegrableU.sub hIntegrableF).norm (integrable_const _) hPtBound
        _ = (δ * ((2 * ‖f‖ + 1) * (M + 1))) * μ.real univ := by
            rw [integral_const, smul_eq_mul, mul_comm]
    have hFinal : (δ * ((2 * ‖f‖ + 1) * (M + 1))) * μ.real univ < ε := by
      have hδBound : δ ≤ ε / (2 * ((2 * ‖f‖ + 1) * (M + 1) * (μ.real univ + 1))) :=
        min_le_right _ _
      have h1 : (δ * ((2 * ‖f‖ + 1) * (M + 1))) * μ.real univ ≤
          δ * ((2 * ‖f‖ + 1) * (M + 1) * (μ.real univ + 1)) := by
        nlinarith [hδPos, hB0, norm_nonneg f]
      have h2 : δ * ((2 * ‖f‖ + 1) * (M + 1) * (μ.real univ + 1)) ≤ ε / 2 := by
        have hmul := mul_le_mul_of_nonneg_right hδBound hDenPos.le
        have hEq : ε / (2 * ((2 * ‖f‖ + 1) * (M + 1) * (μ.real univ + 1))) *
            ((2 * ‖f‖ + 1) * (M + 1) * (μ.real univ + 1)) = ε / 2 := by
          field_simp [hDenPos.ne']
        linarith
      linarith
    exact lt_of_le_of_lt hIntLe hFinal
  exact le_of_tendsto hIntTendsto (Eventually.of_forall fun n => hInt (u n) (huA n))

/-! #### Slab-word spectator polynomials on `YM.OS.Spread` -/

variable {G : YM.Gauge} {L : YM.Register G} {S : YM.Table L}

/-- A single slab word on `YM.timeAxis`. -/
abbrev SlabWord (L : YM.Register G) :=
  Σ d : ℝ≥0, {w : L.Word // YM.OS.Slab YM.timeAxis d w}

/-- A finite product (monomial) of slab words. -/
abbrev SlabMonomial (L : YM.Register G) := List (SlabWord L)

/-- Evaluate a slab monomial inside the phase compression algebra `P.algebra`. -/
def slabMonomialEval {V : YM.OS.Chamber S YM.timeAxis} (P : YM.OS.Spread V) :
    SlabMonomial L → P.algebra
  | [] => 1
  | ⟨d, w, hw⟩ :: rest => P.slot w d hw * slabMonomialEval P rest

/-- The adjoint of a compressed slab atom is the compressed reflected slab atom. -/
lemma slabAtom_adjoint {V : YM.OS.Chamber S YM.timeAxis} (P : YM.OS.Spread V)
    (hHom : S.Homogeneous) {d : ℝ≥0} {w : L.Word} (hw : YM.OS.Slab YM.timeAxis d w) :
    (P.atom w d).adjoint = P.atom (YM.OS.opposite YM.timeAxis d w) d := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  change inner ℂ (V.D.orthogonalProjectionOnto (P.place d (YM.OS.opposite YM.timeAxis d w) x.1)) y =
    inner ℂ x (V.D.orthogonalProjectionOnto (P.place d w y.1))
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  change inner ℂ (P.place d (YM.OS.opposite YM.timeAxis d w) x.1) y.1 = inner ℂ x.1 (P.place d w y.1)
  rw [← P.adjoints hw hHom, ContinuousLinearMap.adjoint_inner_left]

/-- The star of a `P.slot` generator is the `P.slot` of its reflected slab word. -/
lemma slabSlot_star {V : YM.OS.Chamber S YM.timeAxis} (P : YM.OS.Spread V)
    (hHom : S.Homogeneous) {d : ℝ≥0} {w : L.Word} (hw : YM.OS.Slab YM.timeAxis d w) :
    star (P.slot w d hw) = P.slot (YM.OS.opposite YM.timeAxis d w) d (YM.OS.mirrorsSlab hw) := by
  apply Subtype.ext
  exact slabAtom_adjoint P hHom hw

/-- Reflect and reverse a slab monomial so that `slabMonomialEval` commutes with `star`. -/
def slabMonomialStar : SlabMonomial L → SlabMonomial L
  | [] => []
  | ⟨d, w, hw⟩ :: rest =>
      slabMonomialStar rest ++ [⟨d, YM.OS.opposite YM.timeAxis d w, YM.OS.mirrorsSlab hw⟩]

lemma slabMonomialEval_append {V : YM.OS.Chamber S YM.timeAxis} (P : YM.OS.Spread V)
    (m₁ m₂ : SlabMonomial L) :
    slabMonomialEval P (m₁ ++ m₂) = slabMonomialEval P m₁ * slabMonomialEval P m₂ := by
  induction m₁ with
  | nil => simp [slabMonomialEval]
  | cons hd tl ih =>
    rcases hd with ⟨d, w, hw⟩
    simp [slabMonomialEval, ih, mul_assoc]

lemma slabMonomialEval_star {V : YM.OS.Chamber S YM.timeAxis} (P : YM.OS.Spread V)
    (hHom : S.Homogeneous) (m : SlabMonomial L) :
    star (slabMonomialEval P m) = slabMonomialEval P (slabMonomialStar m) := by
  induction m with
  | nil => simp [slabMonomialEval, slabMonomialStar]
  | cons hd tl ih =>
    rcases hd with ⟨d, w, hw⟩
    simp only [slabMonomialEval, slabMonomialStar, star_mul, ih, slabMonomialEval_append,
      mul_one, slabSlot_star P hHom hw]

private lemma slabPoly_star_mem {V : YM.OS.Chamber S YM.timeAxis} (P : YM.OS.Spread V)
    (hHom : S.Homogeneous) {x : P.algebra}
    (hx : x ∈ Submodule.span ℂ (Set.range (slabMonomialEval P))) :
    star x ∈ Submodule.span ℂ (Set.range (slabMonomialEval P)) := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨m, rfl⟩
    rw [slabMonomialEval_star P hHom m]
    exact Submodule.subset_span ⟨slabMonomialStar m, rfl⟩
  | zero =>
    rw [star_zero]
    exact Submodule.zero_mem _
  | add u₁ u₂ _ _ h₁ h₂ =>
    rw [star_add]
    exact Submodule.add_mem _ h₁ h₂
  | smul c u _ hu =>
    rw [star_smul]
    exact Submodule.smul_mem _ (star c) hu

/-- The unclosed `ℂ`-linear span of slab monomials in `P.algebra`, equipped
as a `StarSubalgebra ℂ P.algebra`. -/
def slabPolySubalgebra {V : YM.OS.Chamber S YM.timeAxis} (P : YM.OS.Spread V)
    (hHom : S.Homogeneous) : StarSubalgebra ℂ P.algebra where
  carrier := (Submodule.span ℂ (Set.range (slabMonomialEval P)) : Set P.algebra)
  mul_mem' {x y} hx hy := by
    induction hx using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨m₁, rfl⟩
      induction hy using Submodule.span_induction with
      | mem v hv =>
        rcases hv with ⟨m₂, rfl⟩
        rw [← slabMonomialEval_append]
        exact Submodule.subset_span ⟨m₁ ++ m₂, rfl⟩
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add v₁ v₂ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
      | smul c v _ hv => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hv
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add u₁ u₂ _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
    | smul c u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu
  one_mem' := Submodule.subset_span ⟨[], rfl⟩
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨[], rfl⟩)
  star_mem' hx := slabPoly_star_mem P hHom hx

/-- The Gelfand star-algebra homomorphism `P.algebra →⋆ₐ[ℂ] C(R.X, ℂ)`. -/
def gelfandHom {V : YM.OS.Chamber S YM.timeAxis} {P : YM.OS.Spread V}
    (R : P.Resolution) (hR : R.Out) : P.algebra →⋆ₐ[ℂ] C(R.X, ℂ) where
  toFun a := ⟨fun i => R.character i a, hR.weak a⟩
  map_one' := by ext i; exact map_one (R.character i)
  map_mul' a b := by ext i; exact map_mul (R.character i) a b
  map_zero' := by ext i; exact map_zero (R.character i)
  map_add' a b := by ext i; exact map_add (R.character i) a b
  commutes' c := by ext i; exact (R.character i).commutes c
  map_star' a := by ext i; exact map_star (R.character i) a

/-- The Gelfand image of the unclosed slab-polynomial star-subalgebra separates
points of the compact character space `R.X`. -/
theorem gelfand_slabPoly_separatesPoints {V : YM.OS.Chamber S YM.timeAxis}
    {P : YM.OS.Spread V} (R : P.Resolution) (hR : R.Out) (hHom : S.Homogeneous) :
    ((slabPolySubalgebra P hHom).map (gelfandHom R hR)).SeparatesPoints := by
  intro i j hij
  by_contra hEq
  push Not at hEq
  have hSub : ∀ b ∈ StarAlgebra.adjoin ℂ P.generators,
      ∃ a ∈ slabPolySubalgebra P hHom, a.1 = b := by
    intro b hb
    induction hb using StarAlgebra.adjoin_induction with
    | mem g hg =>
      rcases hg with ⟨w, d, hw, rfl⟩
      refine ⟨P.slot w d hw, ?_, rfl⟩
      change P.slot w d hw ∈ Submodule.span ℂ (Set.range (slabMonomialEval P))
      have h1 : P.slot w d hw = slabMonomialEval P [⟨d, w, hw⟩] := by
        simp [slabMonomialEval]
      rw [h1]
      exact Submodule.subset_span ⟨[⟨d, w, hw⟩], rfl⟩
    | algebraMap c =>
      exact ⟨algebraMap ℂ P.algebra c, (slabPolySubalgebra P hHom).algebraMap_mem c, rfl⟩
    | add x y _ _ hxI hyI =>
      obtain ⟨a₁, ha₁, rfl⟩ := hxI
      obtain ⟨a₂, ha₂, rfl⟩ := hyI
      exact ⟨a₁ + a₂, (slabPolySubalgebra P hHom).add_mem ha₁ ha₂, rfl⟩
    | mul x y _ _ hxI hyI =>
      obtain ⟨a₁, ha₁, rfl⟩ := hxI
      obtain ⟨a₂, ha₂, rfl⟩ := hyI
      exact ⟨a₁ * a₂, (slabPolySubalgebra P hHom).mul_mem ha₁ ha₂, rfl⟩
    | star x _ hxI =>
      obtain ⟨a₁, ha₁, rfl⟩ := hxI
      exact ⟨star a₁, (slabPolySubalgebra P hHom).star_mem' ha₁, rfl⟩
  let S₀ : Set P.algebra := {x | x.1 ∈ StarAlgebra.adjoin ℂ P.generators}
  have hDenseS₀ : Dense S₀ := by
    intro x
    rw [mem_closure_iff]
    intro U hU hxU
    rw [isOpen_induced_iff] at hU
    obtain ⟨V₀, hV₀, rfl⟩ := hU
    have hxClos : x.1 ∈ closure (StarAlgebra.adjoin ℂ P.generators : Set V.VacuumOp) := x.2
    obtain ⟨y, hyV₀, hyA⟩ := mem_closure_iff.mp hxClos V₀ hV₀ hxU
    exact ⟨⟨y, StarSubalgebra.le_topologicalClosure _ hyA⟩, hyV₀, hyA⟩
  have hEqOn : EqOn (R.character i) (R.character j) S₀ := by
    intro x hx
    obtain ⟨a, ha, hax⟩ := hSub x.1 hx
    have hxa : x = a := Subtype.ext hax.symm
    rw [hxa]
    exact hEq (gelfandHom R hR a) ⟨gelfandHom R hR a, ⟨a, ha, rfl⟩, rfl⟩
  have hCharEq : R.character i = R.character j := by
    ext a
    exact congr_fun (Continuous.ext_on hDenseS₀ (hR.values i) (hR.values j) hEqOn) a
  exact hij (hR.onto.1 hCharEq)

/-- Construct the future word realizing a slab monomial with empty-slab
separations of width `R : ℝ≥0`. -/
def spectatorFuture (R : ℝ≥0) : SlabMonomial L → YM.OS.Future L YM.timeAxis
  | [] => YM.OS.air YM.timeAxis
  | ⟨_, _, hw⟩ :: rest => YM.OS.travel (YM.OS.entering hw (spectatorFuture R rest)) R

/-- Strong convergence of the spectator future-word state as the empty-slab
separation `R → ∞`:
`V.GNS.plant (spectatorFuture R m) → ((slabMonomialEval P m).val V.omega0 : V.H)`. -/
theorem spectatorFuture_plant_tendsto {V : YM.OS.Chamber S YM.timeAxis} (P : YM.OS.Spread V)
    (m : SlabMonomial L) :
    Tendsto (fun R : ℝ≥0 => V.GNS.plant (spectatorFuture R m)) atTop
      (𝓝 (((slabMonomialEval P m).val V.omega0 : V.D) : V.H)) := by
  induction m with
  | nil =>
    simp [spectatorFuture, slabMonomialEval, YM.OS.Chamber.omega0, YM.OS.Chamber.omega]
  | cons hd tl ih =>
    rcases hd with ⟨d, w, hw⟩
    set z : V.D := (slabMonomialEval P tl).val V.omega0
    have hStep : ∀ R : ℝ≥0,
        V.GNS.plant (spectatorFuture R (⟨d, w, hw⟩ :: tl)) =
          V.flow.E R (P.place d w (V.GNS.plant (spectatorFuture R tl))) := fun R => by
      simp only [spectatorFuture, V.atBirth, P.reads hw]
    simp_rw [hStep]
    have hTarget :
        (((slabMonomialEval P (⟨d, w, hw⟩ :: tl)).val V.omega0 : V.D) : V.H) =
          V.flow.orth (P.place d w z.1) := by
      change (V.D.orthogonalProjectionOnto (P.place d w z.1) : V.H) =
        V.flow.orth (P.place d w z.1)
      rfl
    rw [hTarget]
    have hEmerges : Tendsto (fun R : ℝ≥0 => V.flow.E R (P.place d w z.1)) atTop
        (𝓝 (V.flow.orth (P.place d w z.1))) :=
      V.flow.emerges (P.place d w z.1)
    have hDiffZero : Tendsto
        (fun R : ℝ≥0 =>
          V.flow.E R (P.place d w (V.GNS.plant (spectatorFuture R tl))) -
            V.flow.E R (P.place d w z.1))
        atTop (𝓝 (0 : V.H)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hUpper : Tendsto
          (fun R : ℝ≥0 => ‖P.place d w‖ * ‖V.GNS.plant (spectatorFuture R tl) - z.1‖)
          atTop (𝓝 (0 : ℝ)) := by
        have hNormZero : Tendsto (fun R : ℝ≥0 => ‖V.GNS.plant (spectatorFuture R tl) - z.1‖)
            atTop (𝓝 (0 : ℝ)) :=
          tendsto_zero_iff_norm_tendsto_zero.mp (sub_self z.1 ▸ ih.sub tendsto_const_nhds)
        simpa using tendsto_const_nhds.mul hNormZero
      refine squeeze_zero (fun _ => norm_nonneg _) (fun R => ?_) hUpper
      rw [← map_sub, ← map_sub]
      calc
        ‖V.flow.E R (P.place d w (V.GNS.plant (spectatorFuture R tl) - z.1))‖
            ≤ ‖V.flow.E R‖ * ‖P.place d w (V.GNS.plant (spectatorFuture R tl) - z.1)‖ :=
              (V.flow.E R).le_opNorm _
        _ ≤ 1 * (‖P.place d w‖ * ‖V.GNS.plant (spectatorFuture R tl) - z.1‖) :=
              mul_le_mul (V.flow.shrinks R) ((P.place d w).le_opNorm _)
                (norm_nonneg _) zero_le_one
        _ = ‖P.place d w‖ * ‖V.GNS.plant (spectatorFuture R tl) - z.1‖ := one_mul _
    simpa using hDiffZero.add hEmerges

/-- Every future word fits inside some positive-width slab on `YM.timeAxis`. -/
lemma future_slab_exists (w : YM.OS.Future L YM.timeAxis) :
    ∃ d : ℝ≥0, YM.OS.Slab YM.timeAxis d w.val := by
  classical
  have hh : ∀ᶠ d : ℝ≥0 in atTop, ∀ p ∈ w.val, p.1 YM.timeAxis < (d : ℝ) := by
    have hu : ∀ p ∈ w.val.toFinset, ∀ᶠ d : ℝ≥0 in atTop, p.1 YM.timeAxis < (d : ℝ) :=
      fun p _ => (NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually (eventually_gt_atTop _)
    simpa using (eventually_all_finset w.val.toFinset).mpr hu
  obtain ⟨d, hdPos, hdBound⟩ := ((eventually_gt_atTop (0 : ℝ≥0)).and hh).exists
  exact ⟨d, hdPos, w.property, hdBound⟩

/-- For any future word `w` fitting in a slab of width `d` and any shift
`t : ℝ≥0`, the compressed shifted Gram operator `P (A_w^* E(t) A_w) P` lies in
the phase compression algebra `P.algebra`. -/
def gramOp {V : YM.OS.Chamber S YM.timeAxis} (P : YM.OS.Spread V)
    {w : YM.OS.Future L YM.timeAxis} {d : ℝ≥0} (hw : YM.OS.Slab YM.timeAxis d w.val)
    (t : ℝ≥0) : P.algebra :=
  if ht : 0 < t then
    P.slot
      (YM.OS.linked YM.timeAxis d (YM.OS.opposite YM.timeAxis d w.val)
        (YM.OS.linked YM.timeAxis t [] w.val))
      (d + (t + d))
      (YM.OS.connects (YM.OS.mirrorsSlab hw) (YM.OS.connects (YM.OS.vacuum_width ht) hw))
  else
    P.slot
      (YM.OS.linked YM.timeAxis d (YM.OS.opposite YM.timeAxis d w.val) w.val)
      (d + d)
      (YM.OS.connects (YM.OS.mirrorsSlab hw) hw)

/-- The operator `gramOp P hw t` computes the shifted unselected Gram on any
ground vector `z : V.D`. -/
lemma gramOp_inner {V : YM.OS.Chamber S YM.timeAxis} (P : YM.OS.Spread V)
    (hHom : S.Homogeneous) {w : YM.OS.Future L YM.timeAxis} {d : ℝ≥0}
    (hw : YM.OS.Slab YM.timeAxis d w.val) (t : ℝ≥0) (z : V.D) :
    inner ℂ (P.place d w.val z.1) (V.flow.E t (P.place d w.val z.1)) =
      inner ℂ z ((gramOp P hw t).val z) := by
  have hOpEq : ∀ x : V.H,
      (P.place d w.val).adjoint (V.flow.E t (P.place d w.val x)) =
        if ht : 0 < t then
          P.place (d + (t + d))
            (YM.OS.linked YM.timeAxis d (YM.OS.opposite YM.timeAxis d w.val)
              (YM.OS.linked YM.timeAxis t [] w.val)) x
        else
          P.place (d + d)
            (YM.OS.linked YM.timeAxis d (YM.OS.opposite YM.timeAxis d w.val) w.val) x := by
    intro x
    by_cases ht : 0 < t
    · rw [dif_pos ht, P.concatenate (YM.OS.mirrorsSlab hw)
        (YM.OS.connects (YM.OS.vacuum_width ht) hw),
        P.concatenate (YM.OS.vacuum_width ht) hw, P.blank ht, ← P.adjoints hw hHom]
      rfl
    · have ht0 : t = 0 := le_antisymm (not_lt.mp ht) bot_le
      rw [dif_neg ht, ht0, V.flow.eZero, ContinuousLinearMap.id_apply,
        P.concatenate (YM.OS.mirrorsSlab hw) hw, ← P.adjoints hw hHom]
      rfl
  rw [← ContinuousLinearMap.adjoint_inner_right, hOpEq z.1]
  by_cases ht : 0 < t
  · rw [dif_pos ht]
    unfold gramOp
    rw [dif_pos ht]
    change inner ℂ z.1 _ = inner ℂ z (V.D.orthogonalProjectionOnto _)
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    rfl
  · rw [dif_neg ht]
    unfold gramOp
    rw [dif_neg ht]
    change inner ℂ z.1 _ = inner ℂ z (V.D.orthogonalProjectionOnto _)
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    rfl

/-- Evaluating a character `R.character i` on `gramOp P hw t` returns the
character table's shifted reflection Gram
`T.gram YM.timeAxis w.val (YM.OS.travel w t).val`. -/
lemma gramOp_character {V : YM.OS.Chamber S YM.timeAxis} {P : YM.OS.Spread V}
    (R : P.Resolution) {T : YM.Table L} {i : R.X} (hRec : R.receives T i)
    {w : YM.OS.Future L YM.timeAxis} {d : ℝ≥0} (hw : YM.OS.Slab YM.timeAxis d w.val)
    (t : ℝ≥0) :
    R.character i (gramOp P hw t) =
      T.gram YM.timeAxis w.val (YM.OS.travel w t).val := by
  have hDist : YM.Word.distinct (YM.Word.reflect w.val YM.timeAxis ++ (YM.OS.travel w t).val) :=
    YM.Word.twoSides w.property (YM.OS.travel w t).property
  have hCarry :
      YM.Word.carry (YM.Word.reflect w.val YM.timeAxis ++ (YM.OS.travel w t).val)
          ((d : ℝ) • YM.basis YM.timeAxis) =
        YM.OS.linked YM.timeAxis d (YM.OS.opposite YM.timeAxis d w.val)
          (YM.OS.linked YM.timeAxis t [] w.val) := by
    simp only [YM.OS.distribute, YM.OS.linked, YM.OS.opposite, YM.OS.raised,
      YM.OS.travel, List.nil_append, YM.OS.paths, ← add_smul, add_comm]
  by_cases ht : 0 < t
  · unfold gramOp YM.Table.gram
    rw [dif_pos ht]
    have hSlab : YM.OS.Slab YM.timeAxis (d + (t + d))
        (YM.Word.carry (YM.Word.reflect w.val YM.timeAxis ++ (YM.OS.travel w t).val)
          ((d : ℝ) • YM.basis YM.timeAxis)) := by
      rw [hCarry]
      exact YM.OS.connects (YM.OS.mirrorsSlab hw) (YM.OS.connects (YM.OS.vacuum_width ht) hw)
    have hEq := hRec (YM.Word.reflect w.val YM.timeAxis ++ (YM.OS.travel w t).val)
      hDist ((d : ℝ) • YM.basis YM.timeAxis) (d + (t + d)) hSlab
    rw [hEq]
    congr 1
    apply Subtype.ext
    change P.atom _ _ = P.atom _ _
    rw [hCarry]
  · have ht0 : t = 0 := le_antisymm (not_lt.mp ht) bot_le
    unfold gramOp YM.Table.gram
    rw [dif_neg ht]
    have hCarry0 :
        YM.Word.carry (YM.Word.reflect w.val YM.timeAxis ++ (YM.OS.travel w t).val)
            ((d : ℝ) • YM.basis YM.timeAxis) =
          YM.OS.linked YM.timeAxis d (YM.OS.opposite YM.timeAxis d w.val) w.val := by
      subst ht0
      simp only [YM.OS.distribute, YM.OS.linked, YM.OS.opposite, YM.OS.raised,
        YM.OS.travel, NNReal.coe_zero, zero_smul, YM.OS.rest]
    have hSlab : YM.OS.Slab YM.timeAxis (d + d)
        (YM.Word.carry (YM.Word.reflect w.val YM.timeAxis ++ (YM.OS.travel w t).val)
          ((d : ℝ) • YM.basis YM.timeAxis)) := by
      rw [hCarry0]
      exact YM.OS.connects (YM.OS.mirrorsSlab hw) hw
    have hEq := hRec (YM.Word.reflect w.val YM.timeAxis ++ (YM.OS.travel w t).val)
      hDist ((d : ℝ) • YM.basis YM.timeAxis) (d + d) hSlab
    rw [hEq]
    congr 1
    apply Subtype.ext
    change P.atom _ _ = P.atom _ _
    rw [hCarry0]

/-- Sending the empty-slab separation `R → ∞` for a finite linear combination
of spectator-extended future words converges to the character-space integral
weighted by `‖R.character i p‖^2`. -/
theorem spectator_packet_gram_tendsto {V : YM.OS.Chamber S YM.timeAxis}
    {P : YM.OS.Spread V} (R : P.Resolution) (hR : R.Out) (hHom : S.Homogeneous)
    (T : R.X → YM.Table L) (hRec : ∀ i, R.receives (T i) i)
    {w : YM.OS.Future L YM.timeAxis} {d : ℝ≥0} (hw : YM.OS.Slab YM.timeAxis d w.val)
    {K : ℕ} (α : Fin K → ℂ) (m : Fin K → SlabMonomial L) (t : ℝ≥0) :
    let p : P.algebra := ∑ k, α k • slabMonomialEval P (m k)
    let u (r : ℝ≥0) (k : Fin K) : YM.OS.Future L YM.timeAxis :=
      YM.OS.entering hw (spectatorFuture r (m k))
    Tendsto
      (fun r : ℝ≥0 =>
        inner ℂ (∑ k, α k • V.GNS.plant (u r k))
          (V.flow.E t (∑ k, α k • V.GNS.plant (u r k))))
      atTop
      (𝓝 (MeasureTheory.integral R.μ fun i =>
        ((‖R.character i p‖ ^ 2 : ℝ) : ℂ) *
          (T i).gram YM.timeAxis w.val (YM.OS.travel w t).val)) := by
  intro p u
  set z : V.D := p.val V.omega0
  have hVecTendsto :
      Tendsto (fun r : ℝ≥0 => ∑ k, α k • V.GNS.plant (spectatorFuture r (m k)))
        atTop (𝓝 (z.1 : V.H)) := by
    have hSum : Tendsto
        (fun r : ℝ≥0 => ∑ k, α k • V.GNS.plant (spectatorFuture r (m k)))
        atTop
        (𝓝 (∑ k, α k • (((slabMonomialEval P (m k)).val V.omega0 : V.D) : V.H))) :=
      tendsto_finsetSum Finset.univ fun k _ =>
        tendsto_const_nhds.smul (spectatorFuture_plant_tendsto P (m k))
    have hZeq : (z.1 : V.H) =
        ∑ k, α k • (((slabMonomialEval P (m k)).val V.omega0 : V.D) : V.H) := by
      simp only [z, p, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
        FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
    rwa [hZeq]
  have hPacketEq : ∀ r : ℝ≥0,
      (∑ k, α k • V.GNS.plant (u r k)) =
        P.place d w.val (∑ k, α k • V.GNS.plant (spectatorFuture r (m k))) := fun r => by
    simp only [u, map_sum, map_smul, P.reads hw]
  simp_rw [hPacketEq]
  have hInnerTendsto :
      Tendsto
        (fun r : ℝ≥0 =>
          inner ℂ (P.place d w.val (∑ k, α k • V.GNS.plant (spectatorFuture r (m k))))
            (V.flow.E t (P.place d w.val (∑ k, α k • V.GNS.plant (spectatorFuture r (m k))))))
        atTop
        (𝓝 (inner ℂ (P.place d w.val z.1) (V.flow.E t (P.place d w.val z.1)))) := by
    have hA : Tendsto (fun r : ℝ≥0 =>
        P.place d w.val (∑ k, α k • V.GNS.plant (spectatorFuture r (m k))))
        atTop (𝓝 (P.place d w.val z.1)) :=
      (P.place d w.val).continuous.continuousAt.tendsto.comp hVecTendsto
    exact hA.inner ((V.flow.E t).continuous.continuousAt.tendsto.comp hA)
  have hTargetEq :
      inner ℂ (P.place d w.val z.1) (V.flow.E t (P.place d w.val z.1)) =
        MeasureTheory.integral R.μ fun i =>
          ((‖R.character i p‖ ^ 2 : ℝ) : ℂ) *
            (T i).gram YM.timeAxis w.val (YM.OS.travel w t).val := by
    rw [gramOp_inner P hHom hw t z]
    have hAdj : inner ℂ (p.val V.omega0) ((gramOp P hw t).val (p.val V.omega0)) =
        inner ℂ V.omega0 ((star p * gramOp P hw t * p).val V.omega0) := by
      change inner ℂ (p.val V.omega0) ((gramOp P hw t).val (p.val V.omega0)) =
        inner ℂ V.omega0 (p.val.adjoint ((gramOp P hw t).val (p.val V.omega0)))
      rw [ContinuousLinearMap.adjoint_inner_right]
    rw [hAdj, ← hR.ground (star p * gramOp P hw t * p)]
    refine integral_congr_ae (Eventually.of_forall fun i => ?_)
    dsimp only
    rw [map_mul, map_mul, map_star, gramOp_character R (hRec i) hw t]
    have hNormSq : star (R.character i p) * R.character i p = ((‖R.character i p‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc
      star (R.character i p) * (T i).gram YM.timeAxis w.val (YM.OS.travel w t).val *
          R.character i p
          = (star (R.character i p) * R.character i p) *
              (T i).gram YM.timeAxis w.val (YM.OS.travel w t).val := by ring
      _ = ((‖R.character i p‖ ^ 2 : ℝ) : ℂ) *
            (T i).gram YM.timeAxis w.val (YM.OS.travel w t).val := by rw [hNormSq]
  rwa [hTargetEq] at hInnerTendsto

private theorem all_character_linearComb_le_zero_of_spread {V : YM.OS.Chamber S YM.timeAxis}
    {P : YM.OS.Spread V} (R : P.Resolution) (hR : R.Out) (hHom : S.Homogeneous)
    (T : R.X → YM.Table L) (hRec : ∀ i, R.receives (T i) i)
    {m : ℕ} (t : Fin m → ℝ≥0) (c : Fin m → ℝ)
    (hUnselected : ∀ (K : ℕ) (u : Fin K → YM.OS.Future L YM.timeAxis) (α : Fin K → ℂ),
      (∑ j, c j *
        (inner ℂ (∑ k, α k • V.GNS.plant (u k))
          (V.flow.E (t j) (∑ k, α k • V.GNS.plant (u k)))).re) ≤ 0)
    (w : YM.OS.Future L YM.timeAxis) :
    ∀ i : R.X,
      (∑ j, c j * ((T i).gram YM.timeAxis w.val (YM.OS.travel w (t j)).val).re) ≤ 0 := by
  haveI : IsProbabilityMeasure R.μ := hR.normalized
  haveI : R.μ.IsOpenPosMeasure := hR.support
  obtain ⟨d, hw⟩ := future_slab_exists w
  let gramVal (j : Fin m) (i : R.X) : ℂ :=
    (T i).gram YM.timeAxis w.val (YM.OS.travel w (t j)).val
  have hGramCont (j : Fin m) : Continuous (gramVal j) := by
    have hEq : gramVal j = fun i => R.character i (gramOp P hw (t j)) := by
      ext i; exact (gramOp_character R (hRec i) hw (t j)).symm
    rw [hEq]
    exact hR.weak (gramOp P hw (t j))
  let defect : R.X → ℝ := fun i => ∑ j, c j * (gramVal j i).re
  have hDefectCont : Continuous defect :=
    continuous_finsetSum Finset.univ fun j _ =>
      continuous_const.mul (Complex.continuous_re.comp (hGramCont j))
  refine le_zero_of_starSubalgebra_sq_integral_le_zero (μ := R.μ)
    ((slabPolySubalgebra P hHom).map (gelfandHom R hR))
    (gelfand_slabPoly_separatesPoints R hR hHom) hDefectCont ?_
  rintro q ⟨a, ha, rfl⟩
  have haSpan : a ∈ Submodule.span ℂ (Set.range (slabMonomialEval P)) := ha
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at haSpan
  obtain ⟨coeffs, hCoeffs⟩ := haSpan
  let supp := coeffs.support
  let K := supp.card
  let e : Fin K ≃ supp := (Fintype.equivFinOfCardEq (Fintype.card_coe supp)).symm
  let α : Fin K → ℂ := fun k => coeffs (e k).1
  let mons : Fin K → SlabMonomial L := fun k => (e k).1
  have haEq : a = ∑ k : Fin K, α k • slabMonomialEval P (mons k) := by
    rw [← hCoeffs, Finsupp.sum]
    rw [← Finset.sum_coe_sort supp (fun x => coeffs x • slabMonomialEval P x)]
    exact (Equiv.sum_comp e (fun x : supp => coeffs x.1 • slabMonomialEval P x.1)).symm
  have hLimit (j : Fin m) :
      Tendsto
        (fun r : ℝ≥0 =>
          (inner ℂ (∑ k, α k • V.GNS.plant (YM.OS.entering hw (spectatorFuture r (mons k))))
            (V.flow.E (t j)
              (∑ k, α k • V.GNS.plant (YM.OS.entering hw (spectatorFuture r (mons k)))))).re)
        atTop
        (𝓝 (MeasureTheory.integral R.μ fun i => ‖R.character i a‖ ^ 2 * (gramVal j i).re)) := by
    have hC := spectator_packet_gram_tendsto R hR hHom T hRec hw α mons (t j)
    have hRe := Complex.continuous_re.continuousAt.tendsto.comp hC
    rw [← haEq] at hRe
    have hIntRe :
        (MeasureTheory.integral R.μ fun i =>
            ((‖R.character i a‖ ^ 2 : ℝ) : ℂ) * gramVal j i).re =
          MeasureTheory.integral R.μ fun i => ‖R.character i a‖ ^ 2 * (gramVal j i).re := by
      have hIntC : Integrable (fun i : R.X =>
          ((‖R.character i a‖ ^ 2 : ℝ) : ℂ) * gramVal j i) R.μ :=
        ((Complex.continuous_ofReal.comp ((hR.weak a).norm.pow 2)).mul (hGramCont j)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hIntC]
      refine integral_congr_ae (Eventually.of_forall fun i => ?_)
      change (((‖R.character i a‖ ^ 2 : ℝ) : ℂ) * gramVal j i).re = _
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rwa [hIntRe] at hRe
  have hSumLimit :
      Tendsto
        (fun r : ℝ≥0 =>
          ∑ j, c j *
            (inner ℂ (∑ k, α k • V.GNS.plant (YM.OS.entering hw (spectatorFuture r (mons k))))
              (V.flow.E (t j)
                (∑ k, α k • V.GNS.plant (YM.OS.entering hw (spectatorFuture r (mons k)))))).re)
        atTop
        (𝓝 (∑ j, c j * MeasureTheory.integral R.μ fun i =>
          ‖R.character i a‖ ^ 2 * (gramVal j i).re)) :=
    tendsto_finsetSum Finset.univ fun j _ => tendsto_const_nhds.mul (hLimit j)
  have hSumLe :
      (∑ j, c j * MeasureTheory.integral R.μ fun i =>
        ‖R.character i a‖ ^ 2 * (gramVal j i).re) ≤ 0 :=
    le_of_tendsto hSumLimit (Eventually.of_forall fun r =>
      hUnselected K (fun k => YM.OS.entering hw (spectatorFuture r (mons k))) α)
  have hIntJ (j : Fin m) : Integrable (fun i : R.X =>
      c j * (‖R.character i a‖ ^ 2 * (gramVal j i).re)) R.μ :=
    (continuous_const.mul (((hR.weak a).norm.pow 2).mul
      (Complex.continuous_re.comp (hGramCont j)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hPullIn :
      (MeasureTheory.integral R.μ fun i => ‖(gelfandHom R hR a) i‖ ^ 2 * defect i) =
        ∑ j, c j * MeasureTheory.integral R.μ fun i =>
          ‖R.character i a‖ ^ 2 * (gramVal j i).re := by
    have h1 :
        (MeasureTheory.integral R.μ fun i => ‖(gelfandHom R hR a) i‖ ^ 2 * defect i) =
          MeasureTheory.integral R.μ fun i =>
            ∑ j, c j * (‖R.character i a‖ ^ 2 * (gramVal j i).re) := by
      refine integral_congr_ae (Eventually.of_forall fun i => ?_)
      change ‖R.character i a‖ ^ 2 * (∑ j, c j * (gramVal j i).re) = _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, integral_finsetSum Finset.univ fun j _ => hIntJ j]
    refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  exact hPullIn.trans_le hSumLe

/-- Phase localization on `YM.Spec.Final`: any finite-shift signed real linear
inequality satisfied by all finite-packet unselected OS Grams holds pointwise
at every character `i : F.α.space.X`, and in particular on the selected phase
`F.α.ensemble F.α.atPoint`. -/
theorem all_character_linearComb_le_zero_of_unselected_packets {g : YM.Gauge}
    {C : YM.Family g} {p : YM.Extraction.Order} {S : YM.Table C.book}
    (F : YM.Spec.Final C p S) {m : ℕ} (t : Fin m → ℝ≥0) (c : Fin m → ℝ)
    (hUnselected : ∀ (K : ℕ) (u : Fin K → YM.OS.Future C.book YM.timeAxis) (α : Fin K → ℂ),
      (∑ j, c j *
        (inner ℂ (∑ k, α k • F.α.room.GNS.plant (u k))
          (F.α.room.flow.E (t j) (∑ k, α k • F.α.room.GNS.plant (u k)))).re) ≤ 0)
    (w : YM.OS.Future C.book YM.timeAxis) :
    ∀ i : F.α.space.X,
      (∑ j, c j * ((F.α.ensemble i).gram YM.timeAxis w.val (YM.OS.travel w (t j)).val).re) ≤ 0 :=
  all_character_linearComb_le_zero_of_spread F.α.space F.phase.phase.decomposition
    F.room.kernel.translations F.α.ensemble F.phase.phase.chosen t c hUnselected w

/-- Specialization of `all_character_linearComb_le_zero_of_unselected_packets`
to the selected character `F.α.atPoint`. -/
theorem selected_linearComb_le_zero_of_unselected_packets {g : YM.Gauge}
    {C : YM.Family g} {p : YM.Extraction.Order} {S : YM.Table C.book}
    (F : YM.Spec.Final C p S) {m : ℕ} (t : Fin m → ℝ≥0) (c : Fin m → ℝ)
    (hUnselected : ∀ (K : ℕ) (u : Fin K → YM.OS.Future C.book YM.timeAxis) (α : Fin K → ℂ),
      (∑ j, c j *
        (inner ℂ (∑ k, α k • F.α.room.GNS.plant (u k))
          (F.α.room.flow.E (t j) (∑ k, α k • F.α.room.GNS.plant (u k)))).re) ≤ 0)
    (w : YM.OS.Future C.book YM.timeAxis) :
    (∑ j, c j * selectedWordGram F w (t j)) ≤ 0 :=
  all_character_linearComb_le_zero_of_unselected_packets F t c hUnselected w F.α.atPoint

end PhaseLocalization

/-! ### Section 3: Three-shift first-difference contraction to `MassGap` -/

section ThreeShiftMassGap

/-- Exact reflection-translation semigroup shift identity on `selectedWordGram`. -/
theorem selectedWordGram_travel {g : YM.Gauge} {C : YM.Family g}
    {p : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C p S)
    (w : YM.OS.Future C.book YM.timeAxis) (u t : ℝ≥0) :
    selectedWordGram F (YM.OS.travel w u) t = selectedWordGram F w (2 * u + t) := by
  unfold selectedWordGram
  have hHom : (F.α.ensemble F.α.atPoint).Homogeneous :=
    (F.phase.phase.states F.α.atPoint).translations
  rw [YM.OS.sym_time hHom YM.timeAxis w (YM.OS.travel (YM.OS.travel w u) t) u]
  have hTravel : YM.OS.travel (YM.OS.travel (YM.OS.travel w u) t) u =
      YM.OS.travel w (2 * u + t) := by
    apply Subtype.ext
    simp only [YM.OS.travel, YM.OS.paths, ← add_smul]
    congr 2
    push_cast
    ring
  rw [hTravel]

/-- The three shifts `(0, s, 2s)` for the finite-time first-difference defect. -/
def threeShiftTimes (s : ℝ≥0) : Fin 3 → ℝ≥0 := ![0, s, 2 * s]

/-- The real coefficients `(-exp(-M*s), 1 + exp(-M*s), -1)` for the three-shift
first-difference defect `Δ_s D(s) - exp(-M*s) * Δ_s D(0)`. -/
def threeShiftCoeffs (s : ℝ≥0) (M : ℝ) : Fin 3 → ℝ :=
  ![-(Real.exp (-(M * (s : ℝ)))), 1 + Real.exp (-(M * (s : ℝ))), -1]

lemma threeShift_sum_eq (s : ℝ≥0) (M : ℝ) (D : ℝ≥0 → ℝ) :
    (∑ j : Fin 3, threeShiftCoeffs s M j * D (threeShiftTimes s j)) =
      (D s - D (2 * s)) - Real.exp (-(M * (s : ℝ))) * (D 0 - D s) := by
  simp [Fin.sum_univ_three, threeShiftCoeffs, threeShiftTimes]
  ring

/-- A uniform three-shift defect bound on all future words implies exponential
decay of first differences at every integer multiple of `s`.

Note: this iteration uses the continuum half-shift `u = n * s / 2` in the
selected chamber via `selectedWordGram_travel`, which is distinct from the
integer physical shifts used for exact lattice-step translations at finite
cutoff (where choosing an integer `s` makes `0, s, 2s` exact lattice multiples
while the continuum chamber supplies all half-integer shifts `n * s / 2`). -/
theorem selectedWordGram_firstDiff_decay_of_threeShift {g : YM.Gauge}
    {C : YM.Family g} {p : YM.Extraction.Order} {S : YM.Table C.book}
    (F : YM.Spec.Final C p S) {s : ℝ≥0} {M : ℝ}
    (hThree : ∀ v : YM.OS.Future C.book YM.timeAxis,
      (∑ j : Fin 3, threeShiftCoeffs s M j * selectedWordGram F v (threeShiftTimes s j)) ≤ 0)
    (w : YM.OS.Future C.book YM.timeAxis) :
    ∀ n : ℕ,
      selectedWordGram F w (n * s) - selectedWordGram F w ((n + 1) * s) ≤
        (selectedWordGram F w 0 - selectedWordGram F w s) *
          Real.exp (-(n * (s : ℝ) * M)) := by
  intro n
  induction n with
  | zero =>
    simp
  | succ n ih =>
    let u : ℝ≥0 := (n : ℝ≥0) * s / 2
    have h2u : 2 * u = (n : ℝ≥0) * s := by
      dsimp only [u]
      exact mul_div_cancel₀ ((n : ℝ≥0) * s) two_ne_zero
    have hStep := hThree (YM.OS.travel w u)
    rw [threeShift_sum_eq] at hStep
    have h0 : selectedWordGram F (YM.OS.travel w u) 0 = selectedWordGram F w (n * s) := by
      rw [selectedWordGram_travel, h2u, add_zero]
    have h1 : selectedWordGram F (YM.OS.travel w u) s = selectedWordGram F w ((n + 1) * s) := by
      rw [selectedWordGram_travel, h2u]
      congr 1; ring
    have h2 : selectedWordGram F (YM.OS.travel w u) (2 * s) =
        selectedWordGram F w ((n + 2) * s) := by
      rw [selectedWordGram_travel, h2u]
      congr 1; ring
    rw [h0, h1, h2] at hStep
    have hStep' :
        selectedWordGram F w ((n + 1) * s) - selectedWordGram F w ((n + 2) * s) ≤
          Real.exp (-(M * (s : ℝ))) *
            (selectedWordGram F w (n * s) - selectedWordGram F w ((n + 1) * s)) := by
      linarith
    calc
      selectedWordGram F w (↑(n + 1) * s) - selectedWordGram F w ((↑(n + 1) + 1) * s)
          = selectedWordGram F w ((n + 1) * s) - selectedWordGram F w ((n + 2) * s) := by
              push_cast; congr 2; ring
      _ ≤ Real.exp (-(M * (s : ℝ))) *
            (selectedWordGram F w (n * s) - selectedWordGram F w ((n + 1) * s)) := hStep'
      _ ≤ Real.exp (-(M * (s : ℝ))) *
            ((selectedWordGram F w 0 - selectedWordGram F w s) *
              Real.exp (-(↑n * (s : ℝ) * M))) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _)
      _ = (selectedWordGram F w 0 - selectedWordGram F w s) *
            Real.exp (-(↑(n + 1) * (s : ℝ) * M)) := by
            rw [mul_left_comm, ← Real.exp_add]
            congr 2
            push_cast
            ring

/-- Selected-phase three-shift contraction implies `MassGap (YangMills.view F.action) M`. -/
theorem final_massGap_of_selected_threeShift {g : YM.Gauge}
    {C : YM.Family g} {p : YM.Extraction.Order} {S : YM.Table C.book}
    (F : YM.Spec.Final C p S) {s : ℝ≥0} {M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (hThree : ∀ v : YM.OS.Future C.book YM.timeAxis,
      (∑ j : Fin 3, threeShiftCoeffs s M j * selectedWordGram F v (threeShiftTimes s j)) ≤ 0) :
    MassGap (YangMills.view F.action) M := by
  refine final_massGap_of_selected_word_firstDiff F hs hM fun w => ?_
  refine ⟨selectedWordGram F w 0 - selectedWordGram F w s, Eventually.of_forall fun k => ?_⟩
  have h2k := selectedWordGram_firstDiff_decay_of_threeShift F hThree w (2 * k)
  simpa [Nat.cast_mul, mul_assoc] using h2k

/-- Unselected-packet three-shift contraction implies `MassGap (YangMills.view F.action) M`
via character-spectator phase localization (`R → ∞` + Stone–Weierstrass + full support). -/
theorem final_massGap_of_unselected_packet_threeShift {g : YM.Gauge}
    {C : YM.Family g} {p : YM.Extraction.Order} {S : YM.Table C.book}
    (F : YM.Spec.Final C p S) {s : ℝ≥0} {M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (hUnselected : ∀ (K : ℕ) (u : Fin K → YM.OS.Future C.book YM.timeAxis) (α : Fin K → ℂ),
      (∑ j : Fin 3, threeShiftCoeffs s M j *
        (inner ℂ (∑ k, α k • F.α.room.GNS.plant (u k))
          (F.α.room.flow.E (threeShiftTimes s j)
            (∑ k, α k • F.α.room.GNS.plant (u k)))).re) ≤ 0) :
    MassGap (YangMills.view F.action) M :=
  final_massGap_of_selected_threeShift F hs hM fun w =>
    selected_linearComb_le_zero_of_unselected_packets F
      (threeShiftTimes s) (threeShiftCoeffs s M) hUnselected w

/-- End-to-end periodic Wilson cutoff transport to `MassGap`:
if for every finite future packet `(u, α)` there exist separated test sequences
approximating the packet's reflected-shifted point correlations at shifts
`(0, s, 2s)` whose periodic Wilson cutoff three-shift defect satisfies the
mesh-then-volume upper bound `p.upper (...) 0` at common rate `M > 0`, then
the selected Wightman theory `YangMills.view F.action` has `MassGap` `M`. -/
theorem final_massGap_of_wilson_cutoff_threeShift {g : YM.Gauge}
    {C : YM.Family g} {p : YM.Extraction.Order} {S : YM.Table C.book}
    (F : YM.Spec.Final C p S) {s : ℝ≥0} {M : ℝ} (hs : 0 < s) (hM : 0 < M)
    (hCutoff : ∀ (K : ℕ) (u : Fin K → YM.OS.Future C.book YM.timeAxis) (α : Fin K → ℂ),
      ∃ (t : ∀ (j : Fin 3) (k l : Fin K), ℕ →
          YM.Test (YM.Word.reflect (u k).val YM.timeAxis ++
            (YM.OS.travel (u l) (threeShiftTimes s j)).val).length),
        (∀ (j : Fin 3) (k l : Fin K),
          let w := YM.Word.reflect (u k).val YM.timeAxis ++
            (YM.OS.travel (u l) (threeShiftTimes s j)).val
          Tendsto (fun r => (t j k l r).applyTo (fun y => S.read y (YM.Word.tokens w)))
            atTop (𝓝 (S.read (YM.Word.positions w) (YM.Word.tokens w)))) ∧
        (∀ r : ℕ, p.upper
          (fun N q =>
            (∑ idx : Fin 3 × Fin K × Fin K,
              ((threeShiftCoeffs s M idx.1 : ℂ) * star (α idx.2.1) * α idx.2.2) *
                YM.Extraction.Order.smears C N q
                  (YM.Word.tokens (YM.Word.reflect (u idx.2.1).val YM.timeAxis ++
                    (YM.OS.travel (u idx.2.2) (threeShiftTimes s idx.1)).val))
                  (t idx.1 idx.2.1 idx.2.2 r)).re)
          0)) :
    MassGap (YangMills.view F.action) M := by
  refine final_massGap_of_unselected_packet_threeShift F hs hM fun K u α => ?_
  obtain ⟨t, hTendsto, hUp⟩ := hCutoff K u α
  let w : Fin 3 × Fin K × Fin K → C.book.Word := fun idx =>
    YM.Word.reflect (u idx.2.1).val YM.timeAxis ++
      (YM.OS.travel (u idx.2.2) (threeShiftTimes s idx.1)).val
  have hPt :
      (∑ idx : Fin 3 × Fin K × Fin K,
        ((threeShiftCoeffs s M idx.1 : ℂ) * star (α idx.2.1) * α idx.2.2) *
          S.read (YM.Word.positions (w idx)) (YM.Word.tokens (w idx))).re ≤ 0 :=
    final_point_linearComb_le_of_smears_upper F
      (fun idx => (w idx).length)
      (fun idx => YM.Word.tokens (w idx))
      (fun idx => YM.Word.positions (w idx))
      (fun idx => t idx.1 idx.2.1 idx.2.2)
      (fun idx => (threeShiftCoeffs s M idx.1 : ℂ) * star (α idx.2.1) * α idx.2.2)
      (fun idx => hTendsto idx.1 idx.2.1 idx.2.2)
      hUp
  have hEq :
      (∑ j : Fin 3, threeShiftCoeffs s M j *
        (inner ℂ (∑ k, α k • F.α.room.GNS.plant (u k))
          (F.α.room.flow.E (threeShiftTimes s j)
            (∑ k, α k • F.α.room.GNS.plant (u k)))).re) =
      (∑ idx : Fin 3 × Fin K × Fin K,
        ((threeShiftCoeffs s M idx.1 : ℂ) * star (α idx.2.1) * α idx.2.2) *
          S.read (YM.Word.positions (w idx)) (YM.Word.tokens (w idx))).re := by
    have hGram (j : Fin 3) :
        inner ℂ (∑ k, α k • F.α.room.GNS.plant (u k))
          (F.α.room.flow.E (threeShiftTimes s j)
            (∑ k, α k • F.α.room.GNS.plant (u k))) =
          ∑ k : Fin K, ∑ l : Fin K,
            star (α k) * α l *
              S.read (YM.Word.positions (w (j, k, l))) (YM.Word.tokens (w (j, k, l))) := by
      rw [selected_heat_packet_pairing]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rfl
    simp_rw [hGram]
    have hReMul : ∀ j : Fin 3,
        threeShiftCoeffs s M j *
          (∑ k : Fin K, ∑ l : Fin K,
            star (α k) * α l *
              S.read (YM.Word.positions (w (j, k, l))) (YM.Word.tokens (w (j, k, l)))).re =
        ((threeShiftCoeffs s M j : ℂ) *
          (∑ k : Fin K, ∑ l : Fin K,
            star (α k) * α l *
              S.read (YM.Word.positions (w (j, k, l))) (YM.Word.tokens (w (j, k, l))))).re :=
      fun j => by simp [Complex.mul_re]
    simp_rw [hReMul, ← Complex.re_sum]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [hEq]
  exact hPt

end ThreeShiftMassGap

end OctoberBridge

#print axioms OctoberBridge.order_limit_le_of_upper
#print axioms OctoberBridge.order_upper_of_limsup_le
#print axioms OctoberBridge.wilson_converges_linearComb_le_of_upper
#print axioms OctoberBridge.final_smears_linearComb_le_of_upper
#print axioms OctoberBridge.bump_applyTo_tendsto
#print axioms OctoberBridge.final_point_linearComb_le_of_smears_upper
#print axioms OctoberBridge.le_zero_of_starSubalgebra_sq_integral_le_zero
#print axioms OctoberBridge.spectatorFuture_plant_tendsto
#print axioms OctoberBridge.spectator_packet_gram_tendsto
#print axioms OctoberBridge.all_character_linearComb_le_zero_of_unselected_packets
#print axioms OctoberBridge.selected_linearComb_le_zero_of_unselected_packets
#print axioms OctoberBridge.selectedWordGram_travel
#print axioms OctoberBridge.selectedWordGram_firstDiff_decay_of_threeShift
#print axioms OctoberBridge.final_massGap_of_selected_threeShift
#print axioms OctoberBridge.final_massGap_of_unselected_packet_threeShift
#print axioms OctoberBridge.final_massGap_of_wilson_cutoff_threeShift
