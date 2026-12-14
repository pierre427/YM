import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Late-Translate Spectral-Exclusion Converse for Relative Low-Frequency Dissipation

Toolchain: Lean 4.32.0 (MathIR quarantined Mathlib package).

For a finite positive Borel spectral measure `ν` on `[0, ∞)` associated with a matched
Wilson packet `F` at a fixed physical shift `s > 0`, the dissipative measure is
`λ_F(dE) = (1 - exp(-s E)) ν(dE)` and its integer time-translate by `t : ℕ` is
`λ_{F_t}(dE) = exp(-2 t E) λ_F(dE)`, with total dissipation
`Q_{F_t} = ∫_{E ≥ 0} exp(-2 t E) (1 - exp(-s E)) dν(E)`
and soft-band dissipation below threshold `M > 0`
`B_{F_t}(M) = ∫_{0 < E < M} exp(-2 t E) (1 - exp(-s E)) dν(E)`.

This module kernel-verifies:
1. **Quantitative late-translate gap ratio (`late_translate_dissipation_gap_ratio_le`)**:
   If `w := λ_F((0, u]) > 0` for some `0 < u < M`, then for every `t : ℕ`,
   `1 - B_{F_t}(M) / Q_{F_t} ≤ (Q_F / w) * exp(-2 t (M - u))`.
2. **Exact spectral-exclusion converse (`uniform_relative_dissipation_bound_forces_spectral_hole`)**:
   Any common relative bound `B_{F_t}(M) ≤ b * Q_{F_t}` with `b < 1` across all translates
   `t : ℕ` forces `ν((0, M)) = 0` (a genuine spectral support hole on `(0, M)`).
3. **Full equivalence (`spectral_hole_iff_uniform_relative_dissipation_bound`)** and
   **exponential correlator decay (`spectral_hole_implies_exp_correlator_decay`)**.
4. **Fixed-packet adversarial counterexample (`fixed_packet_bound_does_not_exclude_soft_spectrum`)**:
   At fixed `t = 0`, `B_F(M) ≤ b * Q_F` with any `0 < b < 1` does NOT exclude positive
   spectral weight in `(0, M)` (explicit two-atom witness `δ_{M/2} + C δ_{2M}`).

`what_it_does_not_establish`:
This is a spectral-measure test and equivalence for the proposed relative dissipation
estimate `B_{F_t}(M) ≤ b Q_{F_t}`; it does not derive the support gap `ν((0, M)) = 0`
or construct the matched continuum limit of 4D SU(2) Yang-Mills theory.
-/

open MeasureTheory Set Filter Topology

namespace MathIR.YM.WilsonLateTranslateSpectralExclusion

/-- Dissipative kernel `1 - exp(-s E)` for a fixed physical time shift `s > 0`. -/
noncomputable def dissipWeight (s E : ℝ) : ℝ :=
  1 - Real.exp (-(s * E))

/-- Time-translated dissipative kernel `exp(-2 t E) * (1 - exp(-s E))`. -/
noncomputable def transDissipWeight (s : ℝ) (t : ℕ) (E : ℝ) : ℝ :=
  Real.exp (-(2 * (t : ℝ) * E)) * dissipWeight s E

/-- Total dissipation `Q_{F_t}` of the `t`-th translate on `[0, ∞)`. -/
noncomputable def totalDissip (ν : Measure ℝ) (s : ℝ) (t : ℕ) : ℝ :=
  ∫ E in Ici (0 : ℝ), transDissipWeight s t E ∂ν

/-- Low-frequency dissipation `B_{F_t}(M)` of the `t`-th translate on `(0, M)`. -/
noncomputable def lowFreqDissip (ν : Measure ℝ) (s M : ℝ) (t : ℕ) : ℝ :=
  ∫ E in Ioo (0 : ℝ) M, transDissipWeight s t E ∂ν

/-- Unshifted dissipative weight `w = λ_F((0, u])` on `(0, u]`. -/
noncomputable def bandDissip (ν : Measure ℝ) (s u : ℝ) : ℝ :=
  ∫ E in Ioc (0 : ℝ) u, dissipWeight s E ∂ν

lemma dissipWeight_zero (s : ℝ) : dissipWeight s 0 = 0 := by
  simp [dissipWeight]

lemma dissipWeight_nonneg {s E : ℝ} (hs : 0 ≤ s) (hE : 0 ≤ E) :
    0 ≤ dissipWeight s E := by
  unfold dissipWeight
  have hle : Real.exp (-(s * E)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  linarith

lemma dissipWeight_pos {s E : ℝ} (hs : 0 < s) (hE : 0 < E) :
    0 < dissipWeight s E := by
  unfold dissipWeight
  have hlt : Real.exp (-(s * E)) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith
  linarith

lemma dissipWeight_le_one (s E : ℝ) : dissipWeight s E ≤ 1 := by
  unfold dissipWeight
  linarith [Real.exp_pos (-(s * E))]

lemma transDissipWeight_zero_t (s E : ℝ) :
    transDissipWeight s 0 E = dissipWeight s E := by
  simp [transDissipWeight]

lemma transDissipWeight_zero_E (s : ℝ) (t : ℕ) :
    transDissipWeight s t 0 = 0 := by
  simp [transDissipWeight, dissipWeight]

lemma transDissipWeight_nonneg {s E : ℝ} (t : ℕ) (hs : 0 ≤ s) (hE : 0 ≤ E) :
    0 ≤ transDissipWeight s t E :=
  mul_nonneg (Real.exp_pos _).le (dissipWeight_nonneg hs hE)

lemma transDissipWeight_le_one {s E : ℝ} (t : ℕ) (hs : 0 ≤ s) (hE : 0 ≤ E) :
    transDissipWeight s t E ≤ 1 := by
  unfold transDissipWeight
  have hexp : Real.exp (-(2 * (t : ℝ) * E)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    nlinarith
  have hd_nn : 0 ≤ dissipWeight s E := dissipWeight_nonneg hs hE
  have hd_le : dissipWeight s E ≤ 1 := dissipWeight_le_one s E
  calc
    Real.exp (-(2 * (t : ℝ) * E)) * dissipWeight s E ≤ 1 * 1 :=
      mul_le_mul hexp hd_le hd_nn zero_le_one
    _ = 1 := one_mul 1

lemma continuous_dissipWeight (s : ℝ) : Continuous (dissipWeight s) := by
  unfold dissipWeight
  fun_prop

lemma continuous_transDissipWeight (s : ℝ) (t : ℕ) : Continuous (transDissipWeight s t) := by
  unfold transDissipWeight
  exact (Real.continuous_exp.comp (by fun_prop)).mul (continuous_dissipWeight s)

lemma integrableOn_transDissipWeight (ν : Measure ℝ) [IsFiniteMeasure ν]
    {s : ℝ} (hs : 0 ≤ s) (t : ℕ) {A : Set ℝ} (hAm : MeasurableSet A) (hA : A ⊆ Ici (0 : ℝ)) :
    IntegrableOn (transDissipWeight s t) A ν := by
  refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top ν A))
    (continuous_transDissipWeight s t).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hAm] with E hE
  have hE0 : 0 ≤ E := hA hE
  rw [Real.norm_of_nonneg (transDissipWeight_nonneg t hs hE0)]
  exact transDissipWeight_le_one t hs hE0

lemma integrableOn_dissipWeight (ν : Measure ℝ) [IsFiniteMeasure ν]
    {s : ℝ} (hs : 0 ≤ s) {A : Set ℝ} (hAm : MeasurableSet A) (hA : A ⊆ Ici (0 : ℝ)) :
    IntegrableOn (dissipWeight s) A ν := by
  have heq : transDissipWeight s 0 = dissipWeight s := funext (transDissipWeight_zero_t s)
  rw [← heq]
  exact integrableOn_transDissipWeight ν hs 0 hAm hA

lemma totalDissip_nonneg (ν : Measure ℝ) {s : ℝ} (hs : 0 ≤ s) (t : ℕ) :
    0 ≤ totalDissip ν s t := by
  unfold totalDissip
  refine setIntegral_nonneg measurableSet_Ici fun E hE => ?_
  exact transDissipWeight_nonneg t hs hE

lemma lowFreqDissip_nonneg (ν : Measure ℝ) {s : ℝ} (hs : 0 ≤ s) (M : ℝ) (t : ℕ) :
    0 ≤ lowFreqDissip ν s M t := by
  unfold lowFreqDissip
  refine setIntegral_nonneg measurableSet_Ioo fun E hE => ?_
  exact transDissipWeight_nonneg t hs hE.1.le

lemma bandDissip_nonneg (ν : Measure ℝ) {s : ℝ} (hs : 0 ≤ s) (u : ℝ) :
    0 ≤ bandDissip ν s u := by
  unfold bandDissip
  refine setIntegral_nonneg measurableSet_Ioc fun E hE => ?_
  exact dissipWeight_nonneg hs hE.1.le

/-- `Q_{F_t} - B_{F_t}(M)` equals the high-energy dissipative integral on `[M, ∞)`. -/
lemma totalDissip_sub_lowFreqDissip_eq_high (ν : Measure ℝ) [IsFiniteMeasure ν]
    {s M : ℝ} (hs : 0 ≤ s) (hM : 0 < M) (t : ℕ) :
    totalDissip ν s t - lowFreqDissip ν s M t =
      ∫ E in Ici M, transDissipWeight s t E ∂ν := by
  unfold totalDissip lowFreqDissip
  have hsplit1 : Ici (0 : ℝ) = Ico (0 : ℝ) M ∪ Ici M :=
    (Ico_union_Ici_eq_Ici hM.le).symm
  have hdisj1 : Disjoint (Ico (0 : ℝ) M) (Ici M) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_le_of_gt h1.2 h2
  have hint_Ico : IntegrableOn (transDissipWeight s t) (Ico (0 : ℝ) M) ν :=
    integrableOn_transDissipWeight ν hs t measurableSet_Ico Ico_subset_Ici_self
  have hint_Ici : IntegrableOn (transDissipWeight s t) (Ici M) ν :=
    integrableOn_transDissipWeight ν hs t measurableSet_Ici (Ici_subset_Ici.mpr hM.le)
  have h1 : (∫ E in Ici (0 : ℝ), transDissipWeight s t E ∂ν) =
      (∫ E in Ico (0 : ℝ) M, transDissipWeight s t E ∂ν) +
        ∫ E in Ici M, transDissipWeight s t E ∂ν := by
    rw [hsplit1, setIntegral_union hdisj1 measurableSet_Ici hint_Ico hint_Ici]
  have hsplit2 : Ico (0 : ℝ) M = ({(0 : ℝ)} : Set ℝ) ∪ Ioo (0 : ℝ) M := by
    ext x
    simp only [mem_Ico, mem_union, mem_singleton_iff, mem_Ioo]
    constructor
    · rintro ⟨hx0, hxM⟩
      rcases eq_or_lt_of_le hx0 with rfl | hpos
      · exact Or.inl rfl
      · exact Or.inr ⟨hpos, hxM⟩
    · rintro (rfl | ⟨hpos, hxM⟩)
      · exact ⟨le_rfl, hM⟩
      · exact ⟨hpos.le, hxM⟩
  have hdisj2 : Disjoint ({(0 : ℝ)} : Set ℝ) (Ioo (0 : ℝ) M) := by
    rw [Set.disjoint_singleton_left]
    simp
  have hint_zero : IntegrableOn (transDissipWeight s t) ({(0 : ℝ)} : Set ℝ) ν :=
    integrableOn_transDissipWeight ν hs t (measurableSet_singleton 0) (by simp)
  have hint_Ioo : IntegrableOn (transDissipWeight s t) (Ioo (0 : ℝ) M) ν :=
    integrableOn_transDissipWeight ν hs t measurableSet_Ioo (fun _ h => h.1.le)
  have h2 : (∫ E in Ico (0 : ℝ) M, transDissipWeight s t E ∂ν) =
      ∫ E in Ioo (0 : ℝ) M, transDissipWeight s t E ∂ν := by
    rw [hsplit2, setIntegral_union hdisj2 measurableSet_Ioo hint_zero hint_Ioo]
    have hz : (∫ E in ({(0 : ℝ)} : Set ℝ), transDissipWeight s t E ∂ν) = 0 := by
      simp [transDissipWeight_zero_E]
    rw [hz, zero_add]
  linarith

/-- High-frequency tail bound: `Q_{F_t} - B_{F_t}(M) ≤ exp(-2 t M) Q_F`. -/
theorem totalDissip_sub_lowFreqDissip_le (ν : Measure ℝ) [IsFiniteMeasure ν]
    {s M : ℝ} (hs : 0 ≤ s) (hM : 0 < M) (t : ℕ) :
    totalDissip ν s t - lowFreqDissip ν s M t ≤
      Real.exp (-(2 * (t : ℝ) * M)) * totalDissip ν s 0 := by
  rw [totalDissip_sub_lowFreqDissip_eq_high ν hs hM t]
  have hint_high : IntegrableOn (transDissipWeight s t) (Ici M) ν :=
    integrableOn_transDissipWeight ν hs t measurableSet_Ici (Ici_subset_Ici.mpr hM.le)
  have hint_d_high : IntegrableOn (dissipWeight s) (Ici M) ν :=
    integrableOn_dissipWeight ν hs measurableSet_Ici (Ici_subset_Ici.mpr hM.le)
  have hint_d_all : IntegrableOn (dissipWeight s) (Ici (0 : ℝ)) ν :=
    integrableOn_dissipWeight ν hs measurableSet_Ici Subset.rfl
  have hstep1 : (∫ E in Ici M, transDissipWeight s t E ∂ν) ≤
      ∫ E in Ici M, (Real.exp (-(2 * (t : ℝ) * M)) * dissipWeight s E) ∂ν := by
    refine setIntegral_mono_on hint_high (hint_d_high.const_mul _) measurableSet_Ici ?_
    intro E hE
    have hE0 : 0 ≤ E := hM.le.trans hE
    unfold transDissipWeight
    refine mul_le_mul_of_nonneg_right ?_ (dissipWeight_nonneg hs hE0)
    apply Real.exp_le_exp.mpr
    have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    nlinarith [mem_Ici.mp hE]
  rw [integral_const_mul] at hstep1
  have hstep2 : (∫ E in Ici M, dissipWeight s E ∂ν) ≤
      ∫ E in Ici (0 : ℝ), dissipWeight s E ∂ν := by
    refine setIntegral_mono_set hint_d_all ?_ (Eventually.of_forall (Ici_subset_Ici.mpr hM.le))
    filter_upwards [ae_restrict_mem measurableSet_Ici] with E hE
    exact dissipWeight_nonneg hs hE
  have htotal0 : totalDissip ν s 0 = ∫ E in Ici (0 : ℝ), dissipWeight s E ∂ν := by
    unfold totalDissip
    simp [transDissipWeight_zero_t]
  rw [htotal0]
  exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (Real.exp_pos _).le)

/-- Lower bound on `Q_{F_t}` from any soft-band weight `w = λ_F((0, u])`. -/
theorem bandDissip_mul_exp_le_totalDissip (ν : Measure ℝ) [IsFiniteMeasure ν]
    {s u : ℝ} (hs : 0 ≤ s) (t : ℕ) :
    Real.exp (-(2 * (t : ℝ) * u)) * bandDissip ν s u ≤ totalDissip ν s t := by
  unfold bandDissip totalDissip
  have hint_Ioc : IntegrableOn (transDissipWeight s t) (Ioc (0 : ℝ) u) ν :=
    integrableOn_transDissipWeight ν hs t measurableSet_Ioc (fun _ h => h.1.le)
  have hint_all : IntegrableOn (transDissipWeight s t) (Ici (0 : ℝ)) ν :=
    integrableOn_transDissipWeight ν hs t measurableSet_Ici Subset.rfl
  have hint_d_Ioc : IntegrableOn (dissipWeight s) (Ioc (0 : ℝ) u) ν :=
    integrableOn_dissipWeight ν hs measurableSet_Ioc (fun _ h => h.1.le)
  have h1 : Real.exp (-(2 * (t : ℝ) * u)) * (∫ E in Ioc (0 : ℝ) u, dissipWeight s E ∂ν) ≤
      ∫ E in Ioc (0 : ℝ) u, transDissipWeight s t E ∂ν := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hint_d_Ioc.const_mul _) hint_Ioc measurableSet_Ioc ?_
    intro E hE
    unfold transDissipWeight
    refine mul_le_mul_of_nonneg_right ?_ (dissipWeight_nonneg hs hE.1.le)
    apply Real.exp_le_exp.mpr
    have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    nlinarith [hE.2]
  have h2 : (∫ E in Ioc (0 : ℝ) u, transDissipWeight s t E ∂ν) ≤
      ∫ E in Ici (0 : ℝ), transDissipWeight s t E ∂ν := by
    refine setIntegral_mono_set hint_all ?_ (Eventually.of_forall (fun _ h => h.1.le))
    filter_upwards [ae_restrict_mem measurableSet_Ici] with E hE
    exact transDissipWeight_nonneg t hs hE
  exact h1.trans h2

/-- **Quantitative Late-Translate Gap Ratio (`codex-dispatch` `seq 3193`):**
If `w = λ_F((0, u]) > 0` for some `0 < u < M`, then for every integer translate `t : ℕ`,
`Q_{F_t} > 0` and `1 - B_{F_t}(M) / Q_{F_t} ≤ (Q_F / w) * exp(-2 t (M - u))`. -/
theorem late_translate_dissipation_gap_ratio_le (ν : Measure ℝ) [IsFiniteMeasure ν]
    {s u M : ℝ} (hs : 0 ≤ s) (hu : 0 < u) (huM : u < M)
    (hw : 0 < bandDissip ν s u) (t : ℕ) :
    0 < totalDissip ν s t ∧
      1 - lowFreqDissip ν s M t / totalDissip ν s t ≤
        (totalDissip ν s 0 / bandDissip ν s u) * Real.exp (-(2 * (t : ℝ) * (M - u))) := by
  have hM : 0 < M := hu.trans huM
  have hlow : Real.exp (-(2 * (t : ℝ) * u)) * bandDissip ν s u ≤ totalDissip ν s t :=
    bandDissip_mul_exp_le_totalDissip ν hs t
  have hpos_low : 0 < Real.exp (-(2 * (t : ℝ) * u)) * bandDissip ν s u :=
    mul_pos (Real.exp_pos _) hw
  have hQpos : 0 < totalDissip ν s t := lt_of_lt_of_le hpos_low hlow
  refine ⟨hQpos, ?_⟩
  have hsub : totalDissip ν s t - lowFreqDissip ν s M t ≤
      Real.exp (-(2 * (t : ℝ) * M)) * totalDissip ν s 0 :=
    totalDissip_sub_lowFreqDissip_le ν hs hM t
  have hQ0_nn : 0 ≤ totalDissip ν s 0 := totalDissip_nonneg ν hs 0
  have hfrac : 1 - lowFreqDissip ν s M t / totalDissip ν s t =
      (totalDissip ν s t - lowFreqDissip ν s M t) / totalDissip ν s t := by
    field_simp [hQpos.ne']
  rw [hfrac]
  have h1 : (totalDissip ν s t - lowFreqDissip ν s M t) / totalDissip ν s t ≤
      (Real.exp (-(2 * (t : ℝ) * M)) * totalDissip ν s 0) / totalDissip ν s t :=
    div_le_div_of_nonneg_right hsub hQpos.le
  have h2 : (Real.exp (-(2 * (t : ℝ) * M)) * totalDissip ν s 0) / totalDissip ν s t ≤
      (Real.exp (-(2 * (t : ℝ) * M)) * totalDissip ν s 0) /
        (Real.exp (-(2 * (t : ℝ) * u)) * bandDissip ν s u) :=
    div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos _).le hQ0_nn) hpos_low hlow
  have h3 : (Real.exp (-(2 * (t : ℝ) * M)) * totalDissip ν s 0) /
      (Real.exp (-(2 * (t : ℝ) * u)) * bandDissip ν s u) =
      (totalDissip ν s 0 / bandDissip ν s u) * Real.exp (-(2 * (t : ℝ) * (M - u))) := by
    have hexp : Real.exp (-(2 * (t : ℝ) * M)) / Real.exp (-(2 * (t : ℝ) * u)) =
        Real.exp (-(2 * (t : ℝ) * (M - u))) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    calc
      (Real.exp (-(2 * (t : ℝ) * M)) * totalDissip ν s 0) /
          (Real.exp (-(2 * (t : ℝ) * u)) * bandDissip ν s u)
        = (totalDissip ν s 0 / bandDissip ν s u) *
            (Real.exp (-(2 * (t : ℝ) * M)) / Real.exp (-(2 * (t : ℝ) * u))) := by
          ring
      _ = (totalDissip ν s 0 / bandDissip ν s u) * Real.exp (-(2 * (t : ℝ) * (M - u))) := by
          rw [hexp]
  exact (h1.trans h2).trans_eq h3

/-- Any common relative bound `B_{F_t}(M) ≤ b * Q_{F_t}` (`b < 1`) across all integer
translates `t : ℕ` forces `λ_F((0, u]) = 0` for every `0 < u < M`. -/
theorem uniform_relative_dissipation_bound_forces_bandDissip_zero
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    {s M b : ℝ} (hs : 0 ≤ s) (hb : b < 1)
    (hbound : ∀ t : ℕ, lowFreqDissip ν s M t ≤ b * totalDissip ν s t)
    {u : ℝ} (hu : 0 < u) (huM : u < M) :
    bandDissip ν s u = 0 := by
  by_contra hne
  have hw_nn : 0 ≤ bandDissip ν s u := bandDissip_nonneg ν hs u
  have hw : 0 < bandDissip ν s u := lt_of_le_of_ne hw_nn (Ne.symm hne)
  have hgap : 0 < 1 - b := by linarith
  have hc : 0 < 2 * (M - u) := by linarith
  -- Since `exp(-2 t (M - u)) → 0` as `t → ∞`, choose `t : ℕ` where RHS < `1 - b`.
  have htend : Tendsto (fun t : ℕ =>
      (totalDissip ν s 0 / bandDissip ν s u) * Real.exp (-(2 * (t : ℝ) * (M - u))))
      atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℕ => -(2 * (M - u)) * (t : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
    have hexp : Tendsto (fun t : ℕ => Real.exp (-(2 * (t : ℝ) * (M - u)))) atTop (𝓝 0) := by
      have harg : (fun t : ℕ => Real.exp (-(2 * (t : ℝ) * (M - u)))) =
          fun t : ℕ => Real.exp (-(2 * (M - u)) * (t : ℝ)) := by
        funext t; congr 1; ring
      rw [harg]
      exact Real.tendsto_exp_atBot.comp hlin
    simpa using hexp.const_mul (totalDissip ν s 0 / bandDissip ν s u)
  obtain ⟨t, ht⟩ := (htend.eventually (gt_mem_nhds hgap)).exists
  obtain ⟨hQpos, hratio⟩ := late_translate_dissipation_gap_ratio_le ν hs hu huM hw t
  have hle_b : lowFreqDissip ν s M t / totalDissip ν s t ≤ b :=
    (div_le_iff₀ hQpos).mpr (hbound t)
  linarith

/-- **Exact Spectral-Exclusion Converse:**
For `s > 0` and `M > 0`, if there exists `b < 1` such that `B_{F_t}(M) ≤ b * Q_{F_t}`
holds for every integer translate `t : ℕ`, then `ν` has a genuine spectral support hole
on `(0, M)`: `ν((0, M)) = 0`. -/
theorem uniform_relative_dissipation_bound_forces_spectral_hole
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    {s M b : ℝ} (hs : 0 < s) (hM : 0 < M) (hb : b < 1)
    (hbound : ∀ t : ℕ, lowFreqDissip ν s M t ≤ b * totalDissip ν s t) :
    ν (Ioo (0 : ℝ) M) = 0 := by
  let u : ℕ → ℝ := fun n => M * (1 - 1 / ((n : ℝ) + 2))
  have hcov : Ioo (0 : ℝ) M = ⋃ n : ℕ, Ioc (0 : ℝ) (u n) := by
    ext E
    simp only [mem_Ioo, mem_iUnion, mem_Ioc]
    constructor
    · rintro ⟨hE0, hEM⟩
      have hdiff : 0 < M - E := by linarith
      obtain ⟨n, hn⟩ := exists_nat_gt (M / (M - E))
      refine ⟨n, hE0, ?_⟩
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hdiv : M / ((n : ℝ) + 2) ≤ M - E := by
        rw [div_le_iff₀ hn2]
        have h1 : M < (M - E) * (n : ℝ) := by
          have := (div_lt_iff₀ hdiff).mp hn
          linarith
        nlinarith
      dsimp [u]
      have hrewrite : M * (1 - 1 / ((n : ℝ) + 2)) = M - M / ((n : ℝ) + 2) := by ring
      linarith
    · rintro ⟨n, hE0, hEu⟩
      refine ⟨hE0, ?_⟩
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hlt : u n < M := by
        dsimp [u]
        have h1 : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn2
        nlinarith
      exact hEu.trans_lt hlt
  rw [hcov]
  refine measure_iUnion_null fun n => ?_
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hu_pos : 0 < u n := by
    dsimp [u]
    have h1 : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one hn2]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  have hu_lt : u n < M := by
    dsimp [u]
    have h1 : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn2
    nlinarith
  have hzero : bandDissip ν s (u n) = 0 :=
    uniform_relative_dissipation_bound_forces_bandDissip_zero ν hs.le hb hbound hu_pos hu_lt
  unfold bandDissip at hzero
  have hint : IntegrableOn (dissipWeight s) (Ioc (0 : ℝ) (u n)) ν :=
    integrableOn_dissipWeight ν hs.le measurableSet_Ioc (fun _ h => h.1.le)
  have hae : ∀ᵐ E ∂(ν.restrict (Ioc (0 : ℝ) (u n))), dissipWeight s E = 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ hint).mp hzero
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with E hE
    exact dissipWeight_nonneg hs.le hE.1.le
  have hfalse : ∀ᵐ E ∂(ν.restrict (Ioc (0 : ℝ) (u n))), False := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with E hEq hE
    exact (dissipWeight_pos hs hE.1).ne' hEq
  rw [ae_iff] at hfalse
  simpa [Measure.restrict_apply_univ] using hfalse

/-- **Full Equivalence:**
A finite positive spectral measure `ν` has a spectral support hole `ν((0, M)) = 0`
if and only if there exists a common `b < 1` with `B_{F_t}(M) ≤ b * Q_{F_t}` for all
integer translates `t : ℕ`. -/
theorem spectral_hole_iff_uniform_relative_dissipation_bound
    (ν : Measure ℝ) [IsFiniteMeasure ν] {s M : ℝ} (hs : 0 < s) (hM : 0 < M) :
    ν (Ioo (0 : ℝ) M) = 0 ↔
      ∃ b < (1 : ℝ), ∀ t : ℕ, lowFreqDissip ν s M t ≤ b * totalDissip ν s t := by
  constructor
  · intro hhole
    refine ⟨0, zero_lt_one, fun t => ?_⟩
    rw [zero_mul]
    unfold lowFreqDissip
    rw [Measure.restrict_eq_zero.mpr hhole, integral_zero_measure]
  · rintro ⟨b, hb, hbound⟩
    exact uniform_relative_dissipation_bound_forces_spectral_hole ν hs hM hb hbound

/-- **Exponential Correlator Decay from the Spectral Support Hole:**
If `ν((0, M)) = 0`, then the Laplace two-point correlator decays at rate `M` toward the
vacuum weight `ν({0})` for all `t ≥ 0`. -/
theorem spectral_hole_implies_exp_correlator_decay
    (ν : Measure ℝ) [IsFiniteMeasure ν] {M t : ℝ} (hM : 0 < M) (ht : 0 ≤ t)
    (hhole : ν (Ioo (0 : ℝ) M) = 0) :
    0 ≤ (∫ E in Ici (0 : ℝ), Real.exp (-(t * E)) ∂ν) - (ν {(0 : ℝ)}).toReal ∧
      (∫ E in Ici (0 : ℝ), Real.exp (-(t * E)) ∂ν) - (ν {(0 : ℝ)}).toReal ≤
        (ν (Ici M)).toReal * Real.exp (-(t * M)) := by
  have hint_fn : ∀ {A : Set ℝ}, MeasurableSet A → A ⊆ Ici (0 : ℝ) →
      IntegrableOn (fun E => Real.exp (-(t * E))) A ν := by
    intro A hAm hA
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top ν A))
      (by fun_prop : Continuous (fun E => Real.exp (-(t * E)))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hAm] with E hE
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have hE0 : 0 ≤ E := hA hE
    nlinarith
  have hsplit1 : Ici (0 : ℝ) = Ico (0 : ℝ) M ∪ Ici M :=
    (Ico_union_Ici_eq_Ici hM.le).symm
  have hdisj1 : Disjoint (Ico (0 : ℝ) M) (Ici M) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_le_of_gt h1.2 h2
  have hsplit2 : Ico (0 : ℝ) M = ({(0 : ℝ)} : Set ℝ) ∪ Ioo (0 : ℝ) M := by
    ext x
    simp only [mem_Ico, mem_union, mem_singleton_iff, mem_Ioo]
    constructor
    · rintro ⟨hx0, hxM⟩
      rcases eq_or_lt_of_le hx0 with rfl | hpos
      · exact Or.inl rfl
      · exact Or.inr ⟨hpos, hxM⟩
    · rintro (rfl | ⟨hpos, hxM⟩)
      · exact ⟨le_rfl, hM⟩
      · exact ⟨hpos.le, hxM⟩
  have hdisj2 : Disjoint ({(0 : ℝ)} : Set ℝ) (Ioo (0 : ℝ) M) := by
    rw [Set.disjoint_singleton_left]; simp
  have hdecomp : (∫ E in Ici (0 : ℝ), Real.exp (-(t * E)) ∂ν) =
      (ν {(0 : ℝ)}).toReal + ∫ E in Ici M, Real.exp (-(t * E)) ∂ν := by
    rw [hsplit1, setIntegral_union hdisj1 measurableSet_Ici
      (hint_fn measurableSet_Ico Ico_subset_Ici_self)
      (hint_fn measurableSet_Ici (Ici_subset_Ici.mpr hM.le))]
    rw [hsplit2, setIntegral_union hdisj2 measurableSet_Ioo
      (hint_fn (measurableSet_singleton 0) (by simp))
      (hint_fn measurableSet_Ioo (fun _ h => h.1.le))]
    have hIoo : (∫ E in Ioo (0 : ℝ) M, Real.exp (-(t * E)) ∂ν) = 0 := by
      rw [Measure.restrict_eq_zero.mpr hhole, integral_zero_measure]
    have hzero : (∫ E in ({(0 : ℝ)} : Set ℝ), Real.exp (-(t * E)) ∂ν) = (ν {(0 : ℝ)}).toReal := by
      simp
    rw [hIoo, add_zero, hzero]
  rw [hdecomp, add_sub_cancel_left]
  refine ⟨setIntegral_nonneg measurableSet_Ici fun E _ => (Real.exp_pos _).le, ?_⟩
  have hbound : (∫ E in Ici M, Real.exp (-(t * E)) ∂ν) ≤
      ∫ _ in Ici M, Real.exp (-(t * M)) ∂ν := by
    refine setIntegral_mono_on (hint_fn measurableSet_Ici (Ici_subset_Ici.mpr hM.le))
      (integrableOn_const (hs := measure_ne_top ν (Ici M))) measurableSet_Ici fun E hE => ?_
    apply Real.exp_le_exp.mpr
    nlinarith [mem_Ici.mp hE]
  simpa [setIntegral_const, smul_eq_mul, Measure.real] using hbound

/-- **Fixed-Packet Adversarial Counterexample (`t = 0` only):**
For ANY `s > 0`, `M > 0`, and `0 < b < 1`, there exists a finite positive Borel measure `ν`
on `[0, ∞)` satisfying the fixed-packet bound `B_F(M) ≤ b * Q_F` at `t = 0` that STILL has
strictly positive soft-band spectral weight `ν((0, M)) ≠ 0`. This proves rigorously why
late translates (`t → ∞`) are essential before inferring a spectral gap from `B_F(M) ≤ b Q_F`. -/
theorem fixed_packet_bound_does_not_exclude_soft_spectrum
    {s M b : ℝ} (hs : 0 < s) (hM : 0 < M) (hb0 : 0 < b) (hb1 : b < 1) :
    ∃ (ν : Measure ℝ), IsFiniteMeasure ν ∧ ν (Ici (0 : ℝ))ᶜ = 0 ∧
      lowFreqDissip ν s M 0 ≤ b * totalDissip ν s 0 ∧ ν (Ioo (0 : ℝ) M) ≠ 0 := by
  let w1 : ℝ := dissipWeight s (M / 2)
  let w2 : ℝ := dissipWeight s (2 * M)
  have hw1 : 0 < w1 := dissipWeight_pos hs (by linarith)
  have hw2 : 0 < w2 := dissipWeight_pos hs (by linarith)
  let C : ℝ := ((1 - b) * w1) / (b * w2)
  have hC_pos : 0 < C := div_pos (mul_pos (by linarith) hw1) (mul_pos hb0 hw2)
  let μ2 : Measure ℝ := ENNReal.ofReal C • Measure.dirac (2 * M)
  haveI : IsFiniteMeasure μ2 := ⟨by dsimp [μ2]; simp⟩
  let ν : Measure ℝ := Measure.dirac (M / 2) + μ2
  haveI : IsFiniteMeasure ν := ⟨by dsimp [ν, μ2]; simp⟩
  refine ⟨ν, inferInstance, ?_, ?_, ?_⟩
  · -- Support inside `[0, ∞)`
    dsimp [ν, μ2]
    simp
    exact ⟨by linarith, Or.inr hM.le⟩
  · -- `B_F(M) ≤ b * Q_F` at `t = 0`
    have hB : lowFreqDissip ν s M 0 = w1 := by
      unfold lowFreqDissip
      dsimp [ν]
      have hadd := integral_add_measure
        (μ := (Measure.dirac (M / 2)).restrict (Ioo (0 : ℝ) M))
        (ν := μ2.restrict (Ioo (0 : ℝ) M))
        (integrableOn_transDissipWeight (Measure.dirac (M / 2)) hs.le 0
          measurableSet_Ioo (fun _ h => h.1.le))
        (integrableOn_transDissipWeight μ2 hs.le 0
          measurableSet_Ioo (fun _ h => h.1.le))
      rw [Measure.restrict_add, hadd]
      dsimp [μ2]
      rw [Measure.restrict_smul, integral_smul_measure]
      rw [setIntegral_dirac' (continuous_transDissipWeight s 0).stronglyMeasurable
        (M / 2) measurableSet_Ioo]
      rw [setIntegral_dirac' (continuous_transDissipWeight s 0).stronglyMeasurable
        (2 * M) measurableSet_Ioo]
      simp only [mem_Ioo, transDissipWeight_zero_t, smul_eq_mul, w1]
      rw [if_pos ⟨by linarith, by linarith⟩, if_neg (by intro h; linarith)]
      ring
    have hQ : totalDissip ν s 0 = w1 + C * w2 := by
      unfold totalDissip
      dsimp [ν]
      have hadd := integral_add_measure
        (μ := (Measure.dirac (M / 2)).restrict (Ici (0 : ℝ)))
        (ν := μ2.restrict (Ici (0 : ℝ)))
        (integrableOn_transDissipWeight (Measure.dirac (M / 2)) hs.le 0
          measurableSet_Ici Subset.rfl)
        (integrableOn_transDissipWeight μ2 hs.le 0
          measurableSet_Ici Subset.rfl)
      rw [Measure.restrict_add, hadd]
      dsimp [μ2]
      rw [Measure.restrict_smul, integral_smul_measure]
      rw [setIntegral_dirac' (continuous_transDissipWeight s 0).stronglyMeasurable
        (M / 2) measurableSet_Ici]
      rw [setIntegral_dirac' (continuous_transDissipWeight s 0).stronglyMeasurable
        (2 * M) measurableSet_Ici]
      simp only [mem_Ici, transDissipWeight_zero_t,
        ENNReal.toReal_ofReal hC_pos.le, smul_eq_mul, w1, w2]
      rw [if_pos (by linarith), if_pos (by linarith)]
    rw [hB, hQ]
    have hmul : b * (w1 + C * w2) = w1 := by
      dsimp [C]
      field_simp [hb0.ne', hw2.ne']
      ring
    linarith
  · -- Strictly positive spectral weight in `(0, M)`
    dsimp [ν, μ2]
    have h1_Ioo : M / 2 ∈ Ioo (0 : ℝ) M := ⟨by linarith, by linarith⟩
    simp [Measure.dirac_apply' _ measurableSet_Ioo, h1_Ioo]

#print axioms late_translate_dissipation_gap_ratio_le
#print axioms uniform_relative_dissipation_bound_forces_bandDissip_zero
#print axioms uniform_relative_dissipation_bound_forces_spectral_hole
#print axioms spectral_hole_iff_uniform_relative_dissipation_bound
#print axioms spectral_hole_implies_exp_correlator_decay
/-- A positive two-atom first-difference sequence can meet the ratio ceiling
through any prescribed index and violate it at the very next index.
The faster and slower one-step factors are on opposite sides of the ceiling. -/
theorem twoAtom_firstDifference_ratio_crosses_after
    {fast cap slow : ℝ} (hf : 0 < fast) (hfc : fast < cap) (hcs : cap < slow)
    (K : ℕ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      let D (j : ℕ) := a * fast ^ j + b * slow ^ j
      (∀ j ≤ K, D (j + 1) ≤ cap * D j) ∧
        cap * D (K + 1) < D (K + 2) := by
  let a := (slow - cap) * slow ^ K
  let b := (cap - fast) * fast ^ K
  let D (j : ℕ) := a * fast ^ j + b * slow ^ j
  have hslow := hf.trans (hfc.trans hcs)
  have hprod : 0 < (slow - cap) * (cap - fast) :=
    mul_pos (sub_pos.mpr hcs) (sub_pos.mpr hfc)
  have hd (j : ℕ) : D (j + 1) - cap * D j =
      (slow - cap) * (cap - fast) * (fast ^ K * slow ^ j - slow ^ K * fast ^ j) := by
    simp only [D, a, b, pow_succ]
    ring
  refine ⟨a, b, mul_pos (sub_pos.mpr hcs) (pow_pos hslow _),
    mul_pos (sub_pos.mpr hfc) (pow_pos hf _), ?_, ?_⟩
  · intro j hj
    change D (j + 1) ≤ cap * D j
    apply sub_nonpos.mp
    rw [hd]
    apply mul_nonpos_of_nonneg_of_nonpos hprod.le
    apply sub_nonpos.mpr
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [pow_add, pow_add]
    calc
      fast ^ j * fast ^ d * slow ^ j = (fast ^ j * slow ^ j) * fast ^ d := by ring
      _ ≤ (fast ^ j * slow ^ j) * slow ^ d := by gcongr; exact (hfc.trans hcs).le
      _ = slow ^ j * slow ^ d * fast ^ j := by ring
  · change cap * D (K + 1) < D ((K + 1) + 1)
    apply sub_pos.mp
    rw [hd]
    apply mul_pos hprod
    rw [pow_succ, pow_succ, show
      fast ^ K * (slow ^ K * slow) - slow ^ K * (fast ^ K * fast) =
        (fast ^ K * slow ^ K) * (slow - fast) by ring]
    exact mul_pos (mul_pos (pow_pos hf _) (pow_pos hslow _)) (sub_pos.mpr (hfc.trans hcs))

#print axioms twoAtom_firstDifference_ratio_crosses_after
#print axioms fixed_packet_bound_does_not_exclude_soft_spectrum

end MathIR.YM.WilsonLateTranslateSpectralExclusion
