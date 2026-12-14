/-
  MathIR/YM/StrongCouplingTransferGapClosure.lean
  -----------------------------------------------
  Extension of the strong-coupling transfer contraction of
  `MathIR/YM/StrongCouplingTransferGap.lean` from the vectors `ψ₀ f − ⟨ψ₀ f, ψ₀⟩ ψ₀`
  (`f` continuous, gauge invariant) to every bounded measurable gauge-invariant
  vacuum-orthogonal slice observable (`leanprover/lean4:v4.32.0`, Mathlib).

  Setting.  Spatial slice `S = spatialTorus3D N` (`N ≥ 3`), coupling `0 < β`, `7β < 1`,
  `μ = sliceHaar S`, `E = canonicalPrincipalEigenpair S β` (vacuum `ψ₀ = E.ψ0`), and
  `T_norm = transferOpNorm E = r₀⁻¹ T`.

  Main theorem (`strongCoupling_transfer_gap_physical`).  For every
  `φ : BoundedMeasurableObs (SpatialConfig S)` with `IsGaugeInvariantObs S φ` and
  `l2Inner μ φ ψ₀ = 0`,
    `l2Norm μ (transferOpNorm E φ) ≤ 7 * β * l2Norm μ φ`.
  No continuity is assumed on `φ`.  The rate `7β` does not depend on `N`.

  Proof.
  1. Density (`exists_continuous_l2_approx`): `MemLp.exists_boundedContinuous_eLpNorm_sub_le`
     on the compact metrizable configuration space, transported to the repository's
     `l2Norm` by `l2Norm_eq_eLpNorm_toReal`.
  2. Gauge averaging: `gaugeProj` is self-adjoint and idempotent, hence an `L²` contraction
     (`l2Norm_le_of_selfAdjoint_idem`), fixes `φ`, and preserves continuity
     (`continuous_gaugeProj`, parametric integral over the compact gauge group).
  3. Vacuum removal (`exists_continuous_vacuumOrtho_approx`): `h = P g − ⟨P g, ψ₀⟩ ψ₀` is
     continuous, gauge invariant, orthogonal to `ψ₀`, and `‖φ − h‖ ≤ 2 ‖φ − g‖`.
  4. `h = ψ₀ · (h / ψ₀)` with `h / ψ₀` continuous and gauge invariant (`ψ₀ ≥ m_ψ > 0`), so
     `strongCoupling_transfer_gap` gives `‖T_norm h‖ ≤ 7β ‖h‖`.
  5. `T_norm` is an `L²` contraction (`transferOpNorm_l2_contraction`), so
     `‖T_norm φ‖ ≤ 7β ‖φ‖ + (7β + 1) ‖φ − h‖` with `‖φ − h‖` arbitrarily small.

  Classification: Category A.  A volume-uniform strong-coupling transfer-matrix gap for the
  SU(2) Wilson lattice theory is classical (Osterwalder–Seiler); this module closes the
  density step left open in `StrongCouplingTransferGap.lean`.

  what_it_does_not_establish:
  - Strong coupling only (`7β < 1`); nothing at intermediate or weak coupling.
  - Finite spatial torus `spatialTorus3D N` for each `N ≥ 3`; the rate `7β` is uniform in
    `N`, but no infinite-volume transfer operator or Hamiltonian is constructed.
  - Gauge-invariant sector only; nothing is stated for non-invariant observables.
  - The statement is on bounded measurable observables with the repository's `l2Norm`; the
    extension to the Hilbert-space completion `L²(μ)` is not formalized here.
  - Nothing about a continuum limit or the mass gap of the continuum theory.
-/
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Set
import MathIR.YM.StrongCouplingTransferGap

set_option maxHeartbeats 400000
set_option autoImplicit false

open MeasureTheory Filter Topology

namespace MathIR.YM.StrongCouplingTransferGapClosure

open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.StrongCouplingTransferGap

noncomputable section

section L2Generic

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

lemma l2NormSq_add (u v : BoundedMeasurableObs Ω) :
    l2NormSq μ (u + v) = l2NormSq μ u + 2 * l2Inner μ u v + l2NormSq μ v := by
  rw [← l2Inner_self_eq_l2NormSq, l2Inner_add_left, l2Inner_add_right, l2Inner_add_right,
    l2Inner_self_eq_l2NormSq, l2Inner_self_eq_l2NormSq, l2Inner_comm μ v u]
  ring

/-- Triangle inequality for `l2Norm`. -/
lemma l2Norm_add_le (u v : BoundedMeasurableObs Ω) :
    l2Norm μ (u + v) ≤ l2Norm μ u + l2Norm μ v := by
  have hcs := abs_l2Inner_le μ u v
  have hsq : l2Norm μ (u + v) ^ 2 ≤ (l2Norm μ u + l2Norm μ v) ^ 2 := by
    rw [l2Norm_sq, l2NormSq_add, add_sq, l2Norm_sq, l2Norm_sq]
    nlinarith [le_abs_self (l2Inner μ u v)]
  exact (pow_le_pow_iff_left₀ (l2Norm_nonneg μ _)
    (add_nonneg (l2Norm_nonneg μ u) (l2Norm_nonneg μ v)) two_ne_zero).mp hsq

lemma l2Norm_sub_le (u v : BoundedMeasurableObs Ω) :
    l2Norm μ u ≤ l2Norm μ v + l2Norm μ (u - v) := by
  have := l2Norm_add_le μ v (u - v)
  rwa [add_sub_cancel] at this

omit [IsFiniteMeasure μ] in
lemma l2Norm_neg (u : BoundedMeasurableObs Ω) : l2Norm μ (-u) = l2Norm μ u := by
  have := l2Norm_smul μ (-1) u
  rwa [neg_one_smul, abs_neg, abs_one, one_mul] at this

omit [IsFiniteMeasure μ] in
lemma l2Norm_sub_comm (u v : BoundedMeasurableObs Ω) : l2Norm μ (u - v) = l2Norm μ (v - u) := by
  rw [← neg_sub, l2Norm_neg]

/-- A self-adjoint idempotent linear map is an `L²` contraction. -/
lemma l2Norm_le_of_selfAdjoint_idem
    (P : BoundedMeasurableObs Ω →ₗ[ℝ] BoundedMeasurableObs Ω)
    (hsa : ∀ f g, l2Inner μ f (P g) = l2Inner μ (P f) g) (hid : ∀ f, P (P f) = P f)
    (u : BoundedMeasurableObs Ω) : l2Norm μ (P u) ≤ l2Norm μ u := by
  have h1 : l2Norm μ (P u) ^ 2 = l2Inner μ u (P u) := by
    rw [l2Norm_sq, ← l2Inner_self_eq_l2NormSq, ← hsa, hid]
  have h2 : l2Norm μ (P u) ^ 2 ≤ l2Norm μ u * l2Norm μ (P u) :=
    h1 ▸ (le_abs_self _).trans (abs_l2Inner_le μ u (P u))
  rcases (l2Norm_nonneg μ (P u)).lt_or_eq with hp | hp
  · nlinarith
  · rw [← hp]; exact l2Norm_nonneg μ u

/-- `l2Norm` agrees with the real part of `eLpNorm · 2`. -/
lemma l2Norm_eq_eLpNorm_toReal (u : BoundedMeasurableObs Ω) :
    l2Norm μ u = (eLpNorm u 2 μ).toReal := by
  obtain ⟨M, -, hM⟩ := u.nonneg_bound
  have hmem : MemLp (u : Ω → ℝ) 2 μ :=
    MemLp.of_bound (u.aestronglyMeasurable μ) M (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hM x)
  rw [hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity)]
  unfold l2Norm l2NormSq
  rw [Real.sqrt_eq_rpow]
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
    rw [Real.rpow_two, sq_abs]
  · simp

end L2Generic

section Slice

variable (S : SpatialSlice)

/-- Gauge averaging preserves continuity (parametric integral over the compact gauge group
    of a jointly continuous integrand). -/
lemma continuous_gaugeProj (f : BoundedMeasurableObs (SpatialConfig S)) (hf : Continuous f) :
    Continuous (gaugeProj S f) := by
  have h2 : Continuous (fun p : SpatialConfig S × GaugeGroup S => gaugeAct S p.2 p.1) := by
    rw [continuous_pi_iff]
    intro e
    exact (((continuous_apply (S.src e)).comp continuous_snd).mul
      ((continuous_apply e).comp continuous_fst)).mul
      (((continuous_apply (S.dst e)).comp continuous_snd).inv)
  have hj : Continuous (Function.uncurry
      fun (U : SpatialConfig S) (g : GaugeGroup S) => f (gaugeAct S g U)) :=
    hf.comp h2
  have h : Continuous (fun U : SpatialConfig S =>
      ∫ g in Set.univ, f (gaugeAct S g U) ∂(gaugeHaar S)) :=
    continuous_parametric_integral_of_continuous hj isCompact_univ
  refine h.congr fun U => ?_
  rw [Measure.restrict_univ]
  rfl

/-- Continuous observables are `L²(sliceHaar)`-dense in bounded measurable observables. -/
lemma exists_continuous_l2_approx (φ : BoundedMeasurableObs (SpatialConfig S)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ G : BoundedMeasurableObs (SpatialConfig S), Continuous G ∧
      l2Norm (sliceHaar S) (φ - G) ≤ δ := by
  obtain ⟨M, -, hM⟩ := φ.nonneg_bound
  have hmem : MemLp (φ : SpatialConfig S → ℝ) 2 (sliceHaar S) :=
    MemLp.of_bound (φ.aestronglyMeasurable _) M (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hM x)
  obtain ⟨g, hg, -⟩ := hmem.exists_boundedContinuous_eLpNorm_sub_le ENNReal.ofNat_ne_top
    (ENNReal.ofReal_pos.mpr hδ).ne'
  let G : BoundedMeasurableObs (SpatialConfig S) :=
    { toFun := g
      measurable' := g.continuous.measurable
      bounded' := ⟨‖g‖, fun x => by rw [← Real.norm_eq_abs]; exact g.norm_coe_le_norm x⟩ }
  refine ⟨G, g.continuous, ?_⟩
  rw [l2Norm_eq_eLpNorm_toReal]
  have hco : ((φ - G : BoundedMeasurableObs (SpatialConfig S)) : SpatialConfig S → ℝ) =
      (φ : SpatialConfig S → ℝ) - g := rfl
  rw [hco]
  exact ENNReal.toReal_le_of_le_ofReal hδ.le hg

/-- Gauge-invariant, vacuum-orthogonal, continuous approximation of a gauge-invariant
    vacuum-orthogonal bounded measurable observable, for any eigenpair whose vacuum is
    continuous and gauge invariant. -/
lemma exists_continuous_vacuumOrtho_approx {β : ℝ} (E : PrincipalEigenpair S β)
    (hψc : Continuous E.ψ0) (hψi : IsGaugeInvariantObs S E.ψ0)
    (φ : BoundedMeasurableObs (SpatialConfig S)) (hφi : IsGaugeInvariantObs S φ)
    (hφo : l2Inner (sliceHaar S) φ E.ψ0 = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : BoundedMeasurableObs (SpatialConfig S), Continuous h ∧ IsGaugeInvariantObs S h ∧
      l2Inner (sliceHaar S) h E.ψ0 = 0 ∧ l2Norm (sliceHaar S) (φ - h) ≤ 2 * δ := by
  set μ := sliceHaar S
  obtain ⟨G, hGc, hG⟩ := exists_continuous_l2_approx S φ hδ
  set PG := gaugeProj S G
  have hPGc : Continuous PG := continuous_gaugeProj S G hGc
  have hPGi : IsGaugeInvariantObs S PG := gaugeProj_gauge_invariant S G
  -- `‖φ − P G‖ ≤ δ`
  have hPG : l2Norm μ (φ - PG) ≤ δ := by
    have e : φ - PG = gaugeProj S (φ - G) := by
      rw [map_sub, gaugeProj_eq_self_of_invariant S φ hφi]
    rw [e]
    exact (l2Norm_le_of_selfAdjoint_idem μ (gaugeProj S) (gaugeProj_selfAdjoint S)
      (gaugeProj_idem S) _).trans hG
  have hψψ : l2Inner μ E.ψ0 E.ψ0 = 1 := by
    rw [l2Inner_self_eq_l2NormSq]; exact E.norm_sq_eq_one
  have hψn : l2Norm μ E.ψ0 = 1 := by
    unfold l2Norm; rw [E.norm_sq_eq_one, Real.sqrt_one]
  set c := l2Inner μ PG E.ψ0
  refine ⟨PG - c • E.ψ0, ?_, ?_, ?_, ?_⟩
  · show Continuous (fun U => PG U - c * E.ψ0 U)
    exact hPGc.sub (continuous_const.mul hψc)
  · intro g U
    show PG (gaugeAct S g U) - c * E.ψ0 (gaugeAct S g U) = PG U - c * E.ψ0 U
    rw [hPGi g U, hψi g U]
  · rw [l2Inner_sub_left, l2Inner_smul_left, hψψ, mul_one, sub_self]
  · have hc : |c| ≤ l2Norm μ (φ - PG) := by
      have e : c = -l2Inner μ (φ - PG) E.ψ0 := by
        rw [l2Inner_sub_left, hφo]; ring
      rw [e, abs_neg]
      exact (abs_l2Inner_le μ _ _).trans (by rw [hψn, mul_one])
    have e : φ - (PG - c • E.ψ0) = (φ - PG) + c • E.ψ0 := by abel
    rw [e]
    calc l2Norm μ ((φ - PG) + c • E.ψ0)
        ≤ l2Norm μ (φ - PG) + l2Norm μ (c • E.ψ0) := l2Norm_add_le μ _ _
      _ = l2Norm μ (φ - PG) + |c| := by rw [l2Norm_smul, hψn, mul_one]
      _ ≤ δ + δ := add_le_add hPG (hc.trans hPG)
      _ = 2 * δ := by ring

end Slice

variable {N : ℕ} [NeZero N]

/-- **Strong-coupling transfer contraction on all bounded measurable gauge-invariant
    vacuum-orthogonal observables.**  For `N ≥ 3`, `0 < β`, `7β < 1`, and every bounded measurable spatially
    gauge-invariant slice observable `φ` with `⟨φ, ψ₀⟩ = 0` in `L²(sliceHaar)`,
    `‖T_norm φ‖₂ ≤ 7β ‖φ‖₂`.  No continuity is assumed on `φ`. -/
theorem strongCoupling_transfer_gap_physical (hN : 3 ≤ N) {β : ℝ} (hβ : 0 < β) (h7 : 7 * β < 1)
    (φ : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N)))
    (hφi : IsGaugeInvariantObs (spatialTorus3D N) φ)
    (hφo : l2Inner (sliceHaar (spatialTorus3D N)) φ
      (canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 = 0) :
    l2Norm (sliceHaar (spatialTorus3D N))
        (transferOpNorm (canonicalPrincipalEigenpair (spatialTorus3D N) β) φ) ≤
      7 * β * l2Norm (sliceHaar (spatialTorus3D N)) φ := by
  set E := canonicalPrincipalEigenpair (spatialTorus3D N) β
  set μ := sliceHaar (spatialTorus3D N)
  have hψc : Continuous E.ψ0 := continuous_canonicalPrincipalEigenpair_ψ0 _ β
  have hψi : IsGaugeInvariantObs (spatialTorus3D N) E.ψ0 :=
    canonicalPrincipalEigenpair_gaugeInvariant _ β
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨h, hhc, hhi, hho, hφh⟩ :=
    exists_continuous_vacuumOrtho_approx (spatialTorus3D N) E hψc hψi φ hφi hφo (δ := ε / 4) (by positivity)
  -- `h = ψ₀ f` with `f = h / ψ₀` continuous and gauge invariant
  set f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N)) := invPsi0 E * h
  have hfc : Continuous f := by
    show Continuous (fun U => (E.ψ0 U)⁻¹ * h U)
    exact (hψc.inv₀ fun U => (E.ψ0_pos U).ne').mul hhc
  have hfi : IsGaugeInvariantObs (spatialTorus3D N) f := by
    intro g U
    show (E.ψ0 (gaugeAct _ g U))⁻¹ * h (gaugeAct _ g U) = (E.ψ0 U)⁻¹ * h U
    rw [hψi g U, hhi g U]
  have hfg : E.ψ0 * f = h := by
    ext U
    change E.ψ0 U * ((E.ψ0 U)⁻¹ * h U) = h U
    rw [← mul_assoc, mul_inv_cancel₀ (E.ψ0_pos U).ne', one_mul]
  have hgap : l2Norm μ (transferOpNorm E (E.ψ0 * f - l2Inner μ (E.ψ0 * f) E.ψ0 • E.ψ0)) ≤
      7 * β * l2Norm μ (E.ψ0 * f - l2Inner μ (E.ψ0 * f) E.ψ0 • E.ψ0) :=
    strongCoupling_transfer_gap hN hβ h7 f hfc hfi
  rw [hfg, hho, zero_smul, sub_zero] at hgap
  -- assemble
  have hsplit : transferOpNorm E φ = transferOpNorm E h + transferOpNorm E (φ - h) := by
    rw [← map_add, add_sub_cancel]
  have hT : l2Norm μ (transferOpNorm E (φ - h)) ≤ l2Norm μ (φ - h) :=
    transferOpNorm_l2_contraction E _
  have hh : l2Norm μ h ≤ l2Norm μ φ + l2Norm μ (φ - h) := by
    have := l2Norm_sub_le μ h φ
    rwa [l2Norm_sub_comm μ h φ] at this
  have hd0 : 0 ≤ l2Norm μ (φ - h) := l2Norm_nonneg μ _
  rw [hsplit]
  calc l2Norm μ (transferOpNorm E h + transferOpNorm E (φ - h))
      ≤ l2Norm μ (transferOpNorm E h) + l2Norm μ (transferOpNorm E (φ - h)) :=
        l2Norm_add_le μ _ _
    _ ≤ 7 * β * (l2Norm μ φ + l2Norm μ (φ - h)) + l2Norm μ (φ - h) := by
        have := mul_le_mul_of_nonneg_left hh (by linarith : (0 : ℝ) ≤ 7 * β)
        linarith
    _ = 7 * β * l2Norm μ φ + (7 * β + 1) * l2Norm μ (φ - h) := by ring
    _ ≤ 7 * β * l2Norm μ φ + 2 * (2 * (ε / 4)) := by
        have hφh' : l2Norm μ (φ - h) ≤ 2 * (ε / 4) := hφh
        have h1 : (7 * β + 1) * l2Norm μ (φ - h) ≤ 2 * l2Norm μ (φ - h) :=
          mul_le_mul_of_nonneg_right (by linarith) hd0
        linarith
    _ = 7 * β * l2Norm μ φ + ε := by ring

/-- **Non-vacuity of `strongCoupling_transfer_gap_physical`:** its hypotheses are met by a
    nonzero vector (built from the plaquette trace `plaqObs N`). -/
theorem strongCoupling_transfer_gap_physical_nonvacuous (hN : 3 ≤ N) (β : ℝ) :
    ∃ φ : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N)),
      IsGaugeInvariantObs (spatialTorus3D N) φ ∧
      l2Inner (sliceHaar (spatialTorus3D N)) φ
        (canonicalPrincipalEigenpair (spatialTorus3D N) β).ψ0 = 0 ∧
      0 < l2Norm (sliceHaar (spatialTorus3D N)) φ := by
  set E := canonicalPrincipalEigenpair (spatialTorus3D N) β
  set μ := sliceHaar (spatialTorus3D N)
  set c := l2Inner μ (E.ψ0 * plaqObs N) E.ψ0
  refine ⟨E.ψ0 * plaqObs N - c • E.ψ0, ?_, ?_, plaqObs_vacuumOrtho_ne_zero hN β⟩
  · intro g U
    have hψi := canonicalPrincipalEigenpair_gaugeInvariant (spatialTorus3D N) β
    show E.ψ0 (gaugeAct _ g U) * plaqObs N (gaugeAct _ g U) - c * E.ψ0 (gaugeAct _ g U) =
      E.ψ0 U * plaqObs N U - c * E.ψ0 U
    rw [hψi g U, plaqObs_gaugeInvariant g U]
  · have hψψ : l2Inner μ E.ψ0 E.ψ0 = 1 := by
      rw [l2Inner_self_eq_l2NormSq]; exact E.norm_sq_eq_one
    rw [l2Inner_sub_left, l2Inner_smul_left, hψψ, mul_one, sub_self]

end

end MathIR.YM.StrongCouplingTransferGapClosure

#print axioms MathIR.YM.StrongCouplingTransferGapClosure.exists_continuous_vacuumOrtho_approx
#print axioms MathIR.YM.StrongCouplingTransferGapClosure.strongCoupling_transfer_gap_physical
#print axioms MathIR.YM.StrongCouplingTransferGapClosure.strongCoupling_transfer_gap_physical_nonvacuous
