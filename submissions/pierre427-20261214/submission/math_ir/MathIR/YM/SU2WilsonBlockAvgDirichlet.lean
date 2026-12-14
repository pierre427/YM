import MathIR.YM.SU2WilsonPlaquetteVarianceFloor
import MathIR.YM.SU2WilsonStationaryPlaquetteDirichlet

/-!
  MathIR/YM/SU2WilsonBlockAvgDirichlet.lean
  -----------------------------------------
  Toolchain: Lean 4.32.0 + targeted Mathlib submodules (zero `sorry`, standard axioms only).

  Wave 3 **3D spatial block-averaged plaquette observables, unconditional volume-uniform
  `O(1 / (β |B|))` single-link Gibbs Dirichlet bound, exact two-slice diagonal/off-diagonal
  Dirichlet decomposition, and susceptibility-reduced continuum survival bridge**:

  1. **3D Spatial Block-Averaged Plaquette Observable & Susceptibility (`blockAvgPlaqObs`,
     `fixedOrientCubeBlock`, `blockAvgPlaqVec`, `blockPlaqSusceptibility`):**
     - For any finite set `B : Finset S.Plaq`, defines the normalized spatial block average
       `O_B(U) = |B|⁻¹ * ∑ p ∈ B, halfReTr(U_p)`, proves `IsGaugeInvariantObs S (blockAvgPlaqObs S B)`,
       and defines the block plaquette susceptibility
       `χ_B := |B| * ‖blockAvgPlaqVec S E B‖² = |B| * Var_{L,β}(O_B)`.
     - Defines `fixedOrientCubeBlock L R d x₀`: an `R × R × R` spatial cube of plaquettes of
       fixed orientation `d : Fin 3` on `spatialTorus3D L`, proving `card = R³` for `1 ≤ R ≤ L`.

  2. **Unconditional Volume-Uniform `O(1 / (β |B|))` Single-Link Gibbs Dirichlet Bound
     (`gibbsDirichletEnergy`, `gibbsDirichletEnergy_blockAvgPlaq_le`,
      `exists_fixedOrientCubeBlock_gibbsDirichlet_le_uniform`):**
     - On `spatialTorus3D L` (`2 ≤ L`), every spatial edge `e` lies in **at most 2** plaquettes
       of any fixed orientation `d : Fin 3` (`fixedOrient_edge_deg_le_two`).
     - Therefore, under the exact 4D Wilson single-link Gibbs / heat-bath Dirichlet form
       `gibbsDirichletEnergy E f = ∑ e, E_{threeSliceLaw E}[Var_e(f)]`, there are **zero**
       long-range cross-terms between distinct edges! Combining local edge-degree Cauchy–Schwarz
       (`≤ 2`) with `threeSliceLaw_condVar_le_three_halves_dirichlet` (`∫ Var_e ≤ (3/2) E_dir`)
       and Wave 1's `avg_twoSliceExpectedEdgeTemporalDefect_le_uniform` proves **unconditionally**
       for EVERY `2 ≤ L`, EVERY `1 ≤ R ≤ L`, EVERY `1 ≤ β`, EVERY `d : Fin 3`, and EVERY
       `E : PrincipalEigenpair (spatialTorus3D L) β`:
         `∃ x₀, gibbsDirichletEnergy E (blockAvgPlaqObs _ (fixedOrientCubeBlock L R d x₀))
                 ≤ (128 * stationaryDefectEntropyBudget) / (β * R³)`
       — **completely volume-uniform `O(1 / (β |B|))`, zero `L³` factor, zero clustering assumptions!**
     - Consequently, whenever `0 < χ_B`, the single-link Gibbs Rayleigh quotient satisfies
       `gibbsDirichletEnergy E (blockAvgPlaqObs _ B) / ‖blockAvgPlaqVec _ E B‖²
          ≤ (128 * stationaryDefectEntropyBudget) / (β * χ_B)`.

  3. **Simultaneous Two-Slice Transfer-Matrix Dirichlet Energy & Susceptibility-Reduced
     Continuum Survival Bridge (`oneStepDirichletEnergy_blockAvgPlaq_le_avg`,
      `exists_fixedOrientCubeBlock_dirichlet_le_uniform`,
      `blockAvgPlaq_dirichletRayleigh_le_of_covSum`,
      `wilson_blockAvgPlaq_susceptibility_to_continuum_decay`):**
     - For the simultaneous two-slice transfer-matrix `oneStepDirichletEnergy`, proves
       unconditionally by convexity that `E_dir(O_B) ≤ |B|⁻¹ ∑_{p ∈ B} E_dir(P_p)`, yielding
       for every `2 ≤ L, 1 ≤ R ≤ L, 1 ≤ β` a cube translate `B` with:
       - diagonal part `|B|⁻² ∑_{p ∈ B} E_dir(P_p) ≤ (32 * stationaryDefectEntropyBudget) / (3 * β * R³)`
         (unconditional volume-uniform `O(1 / (β |B|))`), and
       - full `E_dir(O_B) ≤ (32 * stationaryDefectEntropyBudget) / (3 * β)`.
     - Wires `blockAvgPlaqVec` directly into
       `SU2WilsonSlabSurvivalToContinuum.wilson_dirichlet_energy_to_continuum_decay_of_frequently_joint`:
       given the two-slice Dirichlet covariance-sum bound `E_dir(O_{B_k}) ≤ C_cov / (β_k * |B_k|)`
       and the physical susceptibility floor `C_cov / (β_k * χ_{B_k}) ≤ K * a_k`, continuum
       positive-lag survival and mass-gap decay follow directly.

  `what_it_does_not_establish`:
  - **Why simultaneous two-slice `oneStepDirichletEnergy` does NOT get `1 / |B|` from pointwise
    edge-defect Cauchy–Schwarz alone:** between two full slices `U₀, U₁`, all edges jump
    simultaneously; a coherent jump has `(∑_{p ∈ B} Δ P_p)² ~ |B|² ε²` while `∑_{e ∈ supp B} d_e ~ |B| ε²`.
    Thus while the *single-link Gibbs* Dirichlet energy `gibbsDirichletEnergy(O_B)` and the
    *diagonal* part of `oneStepDirichletEnergy(O_B)` are unconditionally `O(1 / (β |B|))`,
    bounding the off-diagonal two-slice temporal-jump covariance sum
    `∑_{p ≠ q ∈ B} ⟨v_p, (I - T) v_q⟩` by `O(|B| / β)` requires spatial clustering of temporal jumps.
  - **Block susceptibility growth:** proving `β · χ_B ≥ C / (K a)` at weak coupling (or
    constructing a pre-squaring smeared observable with `E_dir / Var ≤ K a`) remains open.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Filter Topology MeasureTheory ProbabilityTheory Set
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2WilsonKLSusceptibility (centeredMark centeredMark_orth corr corr_zero)
open MathIR.YM.SU2WilsonCofinalContinuum
open MathIR.YM.SU2WilsonSlabSurvivalToContinuum
open MathIR.YM.SU2WilsonSmearedPlaquetteDirichlet
open MathIR.YM.SU2WilsonSmearedDirichletDischarge
open MathIR.YM.SU2WilsonLocalDirichletUniform
open MathIR.YM.SU2WilsonStationaryExponentialDefect (stationaryDefectEntropyBudget)
open MathIR.YM.SU2WilsonTemporalDefectBound
open MathIR.YM.SU2WilsonPlaquetteVarianceFloor
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.SU2ThreeSliceBadExteriorVariance (ThreeSliceConfig)
open MathIR.YM.SU2ThreeSlicePinnedDisintegration (sliceExtSigma sliceExtSigma_le sliceExtProj)
open MathIR.YM.SU2ThreeSliceSingleLinkTilt
open MathIR.YM.SU2WilsonLocalPlaqJumpMoment (updateEdge)
open MathIR.YM.SU2WilsonStationaryPlaquetteDirichlet (condVar_middle_eq_singleLink_ae)

namespace MathIR.YM.SU2WilsonBlockAvgDirichlet

/-! ## 1. Block-averaged spatial plaquette observable, cube blocks, and susceptibility -/

/-- Normalized spatial block-averaged plaquette observable:
`blockAvgPlaqObs S B U = (B.card : ℝ)⁻¹ * ∑ p ∈ B, halfReTr (plaqHolonomy S U p)`. -/
def blockAvgPlaqObs (S : SpatialSlice) (B : Finset S.Plaq) :
    BoundedMeasurableObs (SpatialConfig S) where
  toFun U := (B.card : ℝ)⁻¹ * ∑ p ∈ B, halfReTr (plaqHolonomy S U p)
  measurable' :=
    measurable_const.mul (Finset.measurable_sum B fun p _ =>
      (smearedSpatialPlaquetteObs S 0 0 p).measurable')
  bounded' := by
    refine ⟨1, fun U => ?_⟩
    by_cases hB : B.card = 0
    · simp [hB]
    · have hcard : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB)
      rw [abs_mul, abs_of_pos (inv_pos.mpr hcard)]
      calc (B.card : ℝ)⁻¹ * |∑ p ∈ B, halfReTr (plaqHolonomy S U p)|
          ≤ (B.card : ℝ)⁻¹ * ∑ p ∈ B, |halfReTr (plaqHolonomy S U p)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hcard.le)
        _ ≤ (B.card : ℝ)⁻¹ * ∑ _p ∈ B, (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_)
              (inv_nonneg.mpr hcard.le)
            exact abs_le.mpr (halfReTr_mem_Icc _)
        _ = 1 := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hcard.ne']

theorem blockAvgPlaqObs_gaugeInvariant (S : SpatialSlice) (B : Finset S.Plaq) :
    IsGaugeInvariantObs S (blockAvgPlaqObs S B) := fun g U =>
  congrArg ((B.card : ℝ)⁻¹ * ·)
    (Finset.sum_congr rfl fun p _ => halfReTr_plaqHolonomy_gauge_invariant S g U p)

/-- Centered gauge-invariant Hilbert-space vector for the block-averaged spatial plaquette `B`. -/
def blockAvgPlaqVec (S : SpatialSlice) {β : ℝ} (E : PrincipalEigenpair S β)
    (B : Finset S.Plaq) : physSubspace S :=
  centeredMark S E (blockAvgPlaqObs S B) (blockAvgPlaqObs_gaugeInvariant S B)

theorem blockAvgPlaqVec_orth (S : SpatialSlice) {β : ℝ} (E : PrincipalEigenpair S β)
    (B : Finset S.Plaq) :
    ⟪psi0Phys S E, blockAvgPlaqVec S E B⟫ = 0 :=
  centeredMark_orth S E (blockAvgPlaqObs S B) (blockAvgPlaqObs_gaugeInvariant S B)

/-- Block plaquette susceptibility `χ_B := |B| * Var_{L,β}(O_B) = |B| * ‖blockAvgPlaqVec S E B‖²`. -/
def blockPlaqSusceptibility (S : SpatialSlice) {β : ℝ} (E : PrincipalEigenpair S β)
    (B : Finset S.Plaq) : ℝ :=
  (B.card : ℝ) * ‖blockAvgPlaqVec S E B‖ ^ 2

theorem blockPlaqSusceptibility_eq_card_mul_variance (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) (B : Finset S.Plaq) :
    blockPlaqSusceptibility S E B =
      (B.card : ℝ) * variance (fun U => blockAvgPlaqObs S B U) (groundStateMeasure E) := by
  unfold blockPlaqSusceptibility blockAvgPlaqVec
  rw [centeredMark_norm_sq_eq_groundState_variance]

/-- An `R × R × R` spatial cube of plaquettes of fixed orientation `d : Fin 3` rooted at
basepoint `x₀ : Fin L × Fin L × Fin L` on `spatialTorus3D L`. -/
def fixedOrientCubeBlock (L R : ℕ) [NeZero L] (d : Fin 3)
    (x₀ : Fin L × Fin L × Fin L) : Finset (spatialTorus3D L).Plaq :=
  (((Finset.range R ×ˢ Finset.range R) ×ˢ Finset.range R)).image
    fun t => ((x₀.1 + Fin.ofNat L t.1.1, x₀.2.1 + Fin.ofNat L t.1.2, x₀.2.2 + Fin.ofNat L t.2), d)

theorem fixedOrientCubeBlock_orient {L R : ℕ} [NeZero L] (d : Fin 3)
    (x₀ : Fin L × Fin L × Fin L) {p : (spatialTorus3D L).Plaq}
    (hp : p ∈ fixedOrientCubeBlock L R d x₀) : p.2 = d := by
  rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩
  rfl

theorem fixedOrientCubeBlock_card {L R : ℕ} [NeZero L] (hRL : R ≤ L)
    (d : Fin 3) (x₀ : Fin L × Fin L × Fin L) :
    (fixedOrientCubeBlock L R d x₀).card = R ^ 3 := by
  unfold fixedOrientCubeBlock
  let dom : Finset ((ℕ × ℕ) × ℕ) := (Finset.range R ×ˢ Finset.range R) ×ˢ Finset.range R
  let f : (ℕ × ℕ) × ℕ → (spatialTorus3D L).Plaq :=
    fun t => ((x₀.1 + Fin.ofNat L t.1.1, x₀.2.1 + Fin.ofNat L t.1.2, x₀.2.2 + Fin.ofNat L t.2), d)
  have hinj : Set.InjOn f (dom : Set ((ℕ × ℕ) × ℕ)) := by
    intro ⟨⟨a1, a2⟩, a3⟩ ha ⟨⟨b1, b2⟩, b3⟩ hb heq
    simp only [dom, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at ha hb
    have h1 : Fin.ofNat L a1 = Fin.ofNat L b1 :=
      add_left_cancel (congrArg (fun p : (spatialTorus3D L).Plaq => p.1.1) heq)
    have h2 : Fin.ofNat L a2 = Fin.ofNat L b2 :=
      add_left_cancel (congrArg (fun p : (spatialTorus3D L).Plaq => p.1.2.1) heq)
    have h3 : Fin.ofNat L a3 = Fin.ofNat L b3 :=
      add_left_cancel (congrArg (fun p : (spatialTorus3D L).Plaq => p.1.2.2) heq)
    have hmod : ∀ {u v : ℕ}, u < R → v < R → Fin.ofNat L u = Fin.ofNat L v → u = v := by
      intro u v hu hv huv
      have hval := congrArg Fin.val huv
      simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (hu.trans_le hRL),
        Nat.mod_eq_of_lt (hv.trans_le hRL)] at hval
      exact hval
    have ha1 := hmod ha.1.1 hb.1.1 h1
    have ha2 := hmod ha.1.2 hb.1.2 h2
    have ha3 := hmod ha.2 hb.2 h3
    subst ha1; subst ha2; subst ha3; rfl
  change (dom.image f).card = R ^ 3
  rw [Finset.card_image_of_injOn hinj]
  simp only [dom, Finset.card_product, Finset.card_range]
  ring

/-! ## 2. Unconditional volume-uniform `O(1 / (β |B|))` single-link Gibbs Dirichlet bound -/

/-- Exact 4D Wilson single-link Gibbs / heat-bath Dirichlet energy on `spatialTorus3D L`:
sum over all spatial edges `e` of the expected conditional variance under the exact 6-staple
single-link law `singleLinkCondLaw β e`. -/
def gibbsDirichletEnergy {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) : ℝ :=
  ∑ e : (spatialTorus3D L).Edge,
    ∫ p, variance (fun g : SU2Mat => f (updateEdge p.1.2 e g))
      (singleLinkCondLaw β e p.1.1 p.2 p.1.2) ∂(threeSliceLaw E)

/-- Plaquette-edge incidence predicate on a `SpatialSlice`. -/
private def edgeInPlaq (S : SpatialSlice) (e : S.Edge) (p : S.Plaq) : Prop :=
  e = S.p0 p ∨ e = S.p1 p ∨ e = S.p2 p ∨ e = S.p3 p

private instance (S : SpatialSlice) (e : S.Edge) (p : S.Plaq) : Decidable (edgeInPlaq S e p) :=
  inferInstanceAs (Decidable (e = S.p0 p ∨ e = S.p1 p ∨ e = S.p2 p ∨ e = S.p3 p))

/-- On `spatialTorus3D L`, every spatial edge `e` is incident to **at most 2** plaquettes
of any fixed orientation `d : Fin 3`. -/
theorem fixedOrient_edge_deg_le_two {L : ℕ} [NeZero L] (d : Fin 3)
    (e : (spatialTorus3D L).Edge) :
    (Finset.univ.filter fun p : (spatialTorus3D L).Plaq =>
      p.2 = d ∧ edgeInPlaq (spatialTorus3D L) e p).card ≤ 2 := by
  let S := spatialTorus3D L
  have hp0 : Function.Injective S.p0 := by
    intro ⟨x, a⟩ ⟨y, b⟩ h
    fin_cases a <;> fin_cases b <;> simp [S, spatialTorus3D] at h <;> exact Prod.ext h rfl
  have hp1 : Function.Injective S.p1 := by
    intro ⟨⟨x1, x2, x3⟩, a⟩ ⟨⟨y1, y2, y3⟩, b⟩ h
    fin_cases a <;> fin_cases b <;> simp [S, spatialTorus3D] at h <;>
      rcases h with ⟨rfl, rfl, rfl⟩ <;> rfl
  have hp2 : Function.Injective S.p2 := by
    intro ⟨⟨x1, x2, x3⟩, a⟩ ⟨⟨y1, y2, y3⟩, b⟩ h
    fin_cases a <;> fin_cases b <;> simp [S, spatialTorus3D] at h <;>
      rcases h with ⟨rfl, rfl, rfl⟩ <;> rfl
  have hp3 : Function.Injective S.p3 := by
    intro ⟨x, a⟩ ⟨y, b⟩ h
    fin_cases a <;> fin_cases b <;> simp [S, spatialTorus3D] at h <;> exact Prod.ext h rfl
  have hcard_le_one : ∀ (e' : S.Edge) (proj : S.Plaq → S.Edge), Function.Injective proj →
      (Finset.univ.filter fun p : S.Plaq => e' = proj p).card ≤ 1 := by
    intro e' proj hinj
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hinj (ha.symm.trans hb)
  have htwo : ∀ (d' : Fin 3) (e' : S.Edge) (projA projB : S.Plaq → S.Edge),
      Function.Injective projA → Function.Injective projB →
      (∀ p : S.Plaq, p.2 = d' → edgeInPlaq S e' p → e' = projA p ∨ e' = projB p) →
      (Finset.univ.filter fun p : S.Plaq => p.2 = d' ∧ edgeInPlaq S e' p).card ≤ 2 := by
    intro d' e' projA projB hA hB hor
    have hsub : (Finset.univ.filter fun p : S.Plaq => p.2 = d' ∧ edgeInPlaq S e' p) ⊆
        (Finset.univ.filter fun p : S.Plaq => e' = projA p) ∪
        (Finset.univ.filter fun p : S.Plaq => e' = projB p) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hor p hp.1 hp.2 with h | h
      · exact Finset.mem_union_left _ (by simp [h])
      · exact Finset.mem_union_right _ (by simp [h])
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (by linarith [hcard_le_one e' projA hA, hcard_le_one e' projB hB]))
  -- For fixed orientation `d`, `p0, p2` share one axis direction while `p1, p3` share another!
  rcases e with ⟨ex, edir⟩
  fin_cases d <;> fin_cases edir <;> dsimp only
  · refine htwo 0 (ex, 0) S.p0 S.p2 hp0 hp2 fun ⟨px, pd⟩ hpd he => ?_
    subst hpd; rcases he with h | h | h | h
    · exact Or.inl h
    · simp [S, spatialTorus3D] at h
    · exact Or.inr h
    · simp [S, spatialTorus3D] at h
  · refine htwo 0 (ex, 1) S.p1 S.p3 hp1 hp3 fun ⟨px, pd⟩ hpd he => ?_
    subst hpd; rcases he with h | h | h | h
    · simp [S, spatialTorus3D] at h
    · exact Or.inl h
    · simp [S, spatialTorus3D] at h
    · exact Or.inr h
  · refine htwo 0 (ex, 2) S.p0 S.p2 hp0 hp2 fun ⟨px, pd⟩ hpd he => ?_
    subst hpd; rcases he with h | h | h | h <;> simp [S, spatialTorus3D] at h
  · refine htwo 1 (ex, 0) S.p0 S.p2 hp0 hp2 fun ⟨px, pd⟩ hpd he => ?_
    subst hpd; rcases he with h | h | h | h <;> simp [S, spatialTorus3D] at h
  · refine htwo 1 (ex, 1) S.p0 S.p2 hp0 hp2 fun ⟨px, pd⟩ hpd he => ?_
    subst hpd; rcases he with h | h | h | h
    · exact Or.inl h
    · simp [S, spatialTorus3D] at h
    · exact Or.inr h
    · simp [S, spatialTorus3D] at h
  · refine htwo 1 (ex, 2) S.p1 S.p3 hp1 hp3 fun ⟨px, pd⟩ hpd he => ?_
    subst hpd; rcases he with h | h | h | h
    · simp [S, spatialTorus3D] at h
    · exact Or.inl h
    · simp [S, spatialTorus3D] at h
    · exact Or.inr h
  · refine htwo 2 (ex, 0) S.p1 S.p3 hp1 hp3 fun ⟨px, pd⟩ hpd he => ?_
    subst hpd; rcases he with h | h | h | h
    · simp [S, spatialTorus3D] at h
    · exact Or.inl h
    · simp [S, spatialTorus3D] at h
    · exact Or.inr h
  · refine htwo 2 (ex, 1) S.p0 S.p2 hp0 hp2 fun ⟨px, pd⟩ hpd he => ?_
    subst hpd; rcases he with h | h | h | h <;> simp [S, spatialTorus3D] at h
  · refine htwo 2 (ex, 2) S.p0 S.p2 hp0 hp2 fun ⟨px, pd⟩ hpd he => ?_
    subst hpd; rcases he with h | h | h | h
    · exact Or.inl h
    · simp [S, spatialTorus3D] at h
    · exact Or.inr h
    · simp [S, spatialTorus3D] at h

/-- Exact identity connecting `oneStepDirichletEnergy S E (centeredMark S E f hf)` to
the uncentered transfer quadratic form `l2Inner (E.ψ0 * f) (E.ψ0 * f) - l2Inner (E.ψ0 * f) (transferOpNorm E (E.ψ0 * f))`. -/
private theorem oneStepDirichletEnergy_centeredMark_eq_uncentered (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f) :
    oneStepDirichletEnergy S E (centeredMark S E f hf) =
      l2Inner (sliceHaar S) (E.ψ0 * f) (E.ψ0 * f) -
        l2Inner (sliceHaar S) (E.ψ0 * f) (transferOpNorm E (E.ψ0 * f)) := by
  set μ := sliceHaar S
  rw [oneStepDirichletEnergy_eq_half_twoSlice_sq S E f hf]
  -- Expand `(1/2) ∫∫ (f U₀ - f U₁)² * twoSliceWeight` into `∫ f² ψ₀² - ∫∫ f(U₀) f(U₁) twoSliceWeight`
  have h1 : l2Inner μ (E.ψ0 * f) (E.ψ0 * f) = ∫ U, f U ^ 2 * E.ψ0 U ^ 2 ∂μ := by
    unfold l2Inner
    refine integral_congr_ae (.of_forall fun U => ?_)
    change (E.ψ0 U * f U) * (E.ψ0 U * f U) = f U ^ 2 * E.ψ0 U ^ 2
    ring
  have h2 : l2Inner μ (E.ψ0 * f) (transferOpNorm E (E.ψ0 * f)) =
      ∫ U₀, (∫ U₁, f U₀ * f U₁ * twoSliceWeight S E U₀ U₁ ∂μ) ∂μ := by
    unfold l2Inner transferOpNorm transferOp
    refine integral_congr_ae (.of_forall fun U₀ => ?_)
    change (E.ψ0 U₀ * f U₀) * ((E.r0)⁻¹ * ∫ U₁, wilsonTransferKernel S β U₀ U₁ * (E.ψ0 U₁ * f U₁) ∂μ) =
      ∫ U₁, f U₀ * f U₁ * twoSliceWeight S E U₀ U₁ ∂μ
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun U₁ => ?_)
    unfold twoSliceWeight; ring
  have heig : ∀ U₀, ∫ U₁, wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁ ∂μ = E.r0 * E.ψ0 U₀ :=
    fun U₀ => congrArg (fun g : BoundedMeasurableObs (SpatialConfig S) => g U₀) E.eigen
  have hmarg : ∀ U₀, ∫ U₁, twoSliceWeight S E U₀ U₁ ∂μ = E.ψ0 U₀ ^ 2 := by
    intro U₀
    have hpull : ∫ U₁, twoSliceWeight S E U₀ U₁ ∂μ =
        (E.ψ0 U₀ / E.r0) * ∫ U₁, wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁ ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun U₁ => ?_)
      unfold twoSliceWeight; ring
    rw [hpull, heig U₀]
    field_simp [E.r0_pos.ne']
  -- Integrability bounds for Fubini & splitting
  obtain ⟨Bf, hBf⟩ := f.bounded'
  obtain ⟨Bψ, hBψ⟩ := E.ψ0.bounded'
  obtain ⟨BK, hBK⟩ := (wilsonTransferKernelBM S β).bounded'
  have hBf0 : 0 ≤ Bf := (abs_nonneg _).trans (hBf (fun _ => 1))
  have hBψ0 : 0 ≤ Bψ := (abs_nonneg _).trans (hBψ (fun _ => 1))
  have hBK0 : 0 ≤ BK := (abs_nonneg _).trans (hBK (fun _ => 1) (fun _ => 1))
  have hW_bound : ∀ U₀ U₁, |twoSliceWeight S E U₀ U₁| ≤ Bψ ^ 2 * BK / E.r0 := fun U₀ U₁ => by
    rw [abs_of_nonneg (twoSliceWeight_nonneg S E U₀ U₁)]
    unfold twoSliceWeight
    have h1' := (le_abs_self _).trans (hBψ U₀)
    have h2' := (le_abs_self _).trans (hBψ U₁)
    have h3' : wilsonTransferKernel S β U₀ U₁ ≤ BK := (le_abs_self _).trans (hBK U₀ U₁)
    refine div_le_div_of_nonneg_right ?_ E.r0_pos.le
    calc E.ψ0 U₀ * wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁
        = (E.ψ0 U₀ * E.ψ0 U₁) * wilsonTransferKernel S β U₀ U₁ := by ring
      _ ≤ (Bψ * Bψ) * BK := mul_le_mul (mul_le_mul h1' h2' (E.ψ0_pos U₁).le hBψ0) h3'
          (by unfold wilsonTransferKernel; positivity) (mul_nonneg hBψ0 hBψ0)
      _ = Bψ ^ 2 * BK := by ring
  have hW_meas : Measurable (fun q : SpatialConfig S × SpatialConfig S =>
      twoSliceWeight S E q.1 q.2) := by
    unfold twoSliceWeight
    exact (((E.ψ0.measurable'.comp measurable_fst).mul
      (wilsonTransferKernelBM S β).measurable').mul
      (E.ψ0.measurable'.comp measurable_snd)).div_const E.r0
  have hInt0 : Integrable (fun q : SpatialConfig S × SpatialConfig S =>
      f q.1 ^ 2 * twoSliceWeight S E q.1 q.2) (μ.prod μ) := by
    refine Integrable.of_bound
      (((f.measurable'.comp measurable_fst).pow_const 2).mul hW_meas).aestronglyMeasurable
      (Bf ^ 2 * (Bψ ^ 2 * BK / E.r0)) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hBf q.1) 2) (hW_bound q.1 q.2)
      (abs_nonneg _) (sq_nonneg _)
  have hInt1 : Integrable (fun q : SpatialConfig S × SpatialConfig S =>
      f q.2 ^ 2 * twoSliceWeight S E q.1 q.2) (μ.prod μ) := by
    refine Integrable.of_bound
      (((f.measurable'.comp measurable_snd).pow_const 2).mul hW_meas).aestronglyMeasurable
      (Bf ^ 2 * (Bψ ^ 2 * BK / E.r0)) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hBf q.2) 2) (hW_bound q.1 q.2)
      (abs_nonneg _) (sq_nonneg _)
  have hInt01 : Integrable (fun q : SpatialConfig S × SpatialConfig S =>
      f q.1 * f q.2 * twoSliceWeight S E q.1 q.2) (μ.prod μ) := by
    refine Integrable.of_bound
      ((((f.measurable'.comp measurable_fst).mul (f.measurable'.comp measurable_snd)).mul
        hW_meas)).aestronglyMeasurable
      (Bf ^ 2 * (Bψ ^ 2 * BK / E.r0)) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hprod : |f q.1| * |f q.2| ≤ Bf ^ 2 := by
      rw [sq]; exact mul_le_mul (hBf q.1) (hBf q.2) (abs_nonneg _) hBf0
    exact mul_le_mul hprod (hW_bound q.1 q.2) (abs_nonneg _) (sq_nonneg _)
  have hEq0 : ∫ q : SpatialConfig S × SpatialConfig S,
      f q.1 ^ 2 * twoSliceWeight S E q.1 q.2 ∂(μ.prod μ) =
      ∫ U, f U ^ 2 * E.ψ0 U ^ 2 ∂μ := by
    rw [integral_prod _ hInt0]
    refine integral_congr_ae (.of_forall fun U₀ => ?_)
    dsimp only
    rw [integral_const_mul, hmarg U₀]
  have hEq1 : ∫ q : SpatialConfig S × SpatialConfig S,
      f q.2 ^ 2 * twoSliceWeight S E q.1 q.2 ∂(μ.prod μ) =
      ∫ U, f U ^ 2 * E.ψ0 U ^ 2 ∂μ := by
    rw [integral_prod_symm _ hInt1]
    refine integral_congr_ae (.of_forall fun U₁ => ?_)
    dsimp only
    have hsymm : ∀ U₀, twoSliceWeight S E U₀ U₁ = twoSliceWeight S E U₁ U₀ := fun U₀ => by
      unfold twoSliceWeight; rw [wilsonTransferKernel_symm]; ring
    simp_rw [hsymm, integral_const_mul, hmarg U₁]
  have hSplit : ∫ U₀, (∫ U₁, (f U₀ - f U₁) ^ 2 * twoSliceWeight S E U₀ U₁ ∂μ) ∂μ =
      (∫ q, f q.1 ^ 2 * twoSliceWeight S E q.1 q.2 ∂(μ.prod μ)) +
      (∫ q, f q.2 ^ 2 * twoSliceWeight S E q.1 q.2 ∂(μ.prod μ)) -
      2 * (∫ q, f q.1 * f q.2 * twoSliceWeight S E q.1 q.2 ∂(μ.prod μ)) := by
    have hpt : (fun q : SpatialConfig S × SpatialConfig S =>
        (f q.1 - f q.2) ^ 2 * twoSliceWeight S E q.1 q.2) =
        fun q => (f q.1 ^ 2 * twoSliceWeight S E q.1 q.2 +
          f q.2 ^ 2 * twoSliceWeight S E q.1 q.2) -
          2 * (f q.1 * f q.2 * twoSliceWeight S E q.1 q.2) := by
      funext q; ring
    have hIntDiff : Integrable (fun q : SpatialConfig S × SpatialConfig S =>
        (f q.1 - f q.2) ^ 2 * twoSliceWeight S E q.1 q.2) (μ.prod μ) := by
      rw [hpt]; exact (hInt0.add hInt1).sub (hInt01.const_mul 2)
    have hs1 : ∫ q : SpatialConfig S × SpatialConfig S,
        ((f q.1 ^ 2 * twoSliceWeight S E q.1 q.2 + f q.2 ^ 2 * twoSliceWeight S E q.1 q.2) -
          2 * (f q.1 * f q.2 * twoSliceWeight S E q.1 q.2)) ∂(μ.prod μ) =
        (∫ q, (f q.1 ^ 2 * twoSliceWeight S E q.1 q.2 + f q.2 ^ 2 * twoSliceWeight S E q.1 q.2) ∂(μ.prod μ)) -
        ∫ q, 2 * (f q.1 * f q.2 * twoSliceWeight S E q.1 q.2) ∂(μ.prod μ) :=
      integral_sub (hInt0.add hInt1) (hInt01.const_mul 2)
    have hs2 : ∫ q : SpatialConfig S × SpatialConfig S,
        (f q.1 ^ 2 * twoSliceWeight S E q.1 q.2 + f q.2 ^ 2 * twoSliceWeight S E q.1 q.2) ∂(μ.prod μ) =
        (∫ q, f q.1 ^ 2 * twoSliceWeight S E q.1 q.2 ∂(μ.prod μ)) +
        ∫ q, f q.2 ^ 2 * twoSliceWeight S E q.1 q.2 ∂(μ.prod μ) :=
      integral_add hInt0 hInt1
    rw [← integral_prod _ hIntDiff, hpt, hs1, hs2, integral_const_mul]
  rw [hSplit, hEq0, hEq1, integral_prod _ hInt01, h1, h2]
  ring

/-- Exact three-halves comparison: for any `2 ≤ L`, `0 ≤ β`, `E`, edge `e`, and gauge-invariant
observable `f`, the expected single-link conditional variance under `singleLinkCondLaw β e` is
at most `(3 / 2) * oneStepDirichletEnergy`. -/
theorem singleLink_condVar_le_three_halves_dirichlet
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (e : (spatialTorus3D L).Edge)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))
    (hf : IsGaugeInvariantObs (spatialTorus3D L) f) :
    ∫ p, variance (fun g : SU2Mat => f (updateEdge p.1.2 e g))
      (singleLinkCondLaw β e p.1.1 p.2 p.1.2) ∂(threeSliceLaw E) ≤
      (3 / 2 : ℝ) * oneStepDirichletEnergy (spatialTorus3D L) E (centeredMark _ E f hf) := by
  let S := spatialTorus3D L
  let m := sliceExtSigma S {e}
  let μ := threeSliceLaw E
  have hce : @Measurable (ThreeSliceConfig S) _ m _ (sliceExtProj S {e}) :=
    comap_measurable (sliceExtProj S {e})
  have hprev : StronglyMeasurable[m] (fun p : ThreeSliceConfig S => f (Ym p)) :=
    (f.measurable'.comp (measurable_fst.comp hce)).stronglyMeasurable
  have hnext : StronglyMeasurable[m] (fun p : ThreeSliceConfig S => f (Y1 p)) :=
    (f.measurable'.comp ((measurable_fst.comp measurable_snd).comp hce)).stronglyMeasurable
  have hvar := condVar_middle_eq_singleLink_ae hL E e f
  have heq : ∫ p, variance (fun g : SU2Mat => f (updateEdge p.1.2 e g))
        (singleLinkCondLaw β e p.1.1 p.2 p.1.2) ∂μ =
      ∫ p, Var[(fun p : ThreeSliceConfig S => f (Y0 p)); μ | m] p ∂μ :=
    (integral_congr_ae hvar).symm
  rw [heq, oneStepDirichletEnergy_centeredMark_eq_uncentered S E f hf]
  exact threeSliceLaw_condVar_le_three_halves_dirichlet hβ E (sliceExtSigma_le S {e}) f hprev hnext

/-- Clean proof of `variance_finset_sum_le`: for a finite sum of bounded measurable
functions on a probability space,
`variance (fun x => ∑ i ∈ s, h i x) ν ≤ s.card * ∑ i ∈ s, variance (h i) ν`. -/
private theorem variance_finset_sum_le {Ω ι : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (s : Finset ι)
    (h : ι → Ω → ℝ) (hm : ∀ i ∈ s, Measurable (h i))
    (hb : ∀ i ∈ s, ∃ B, ∀ x, |h i x| ≤ B) :
    variance (fun x => ∑ i ∈ s, h i x) ν ≤ (s.card : ℝ) * ∑ i ∈ s, variance (h i) ν := by
  have hInt : ∀ i ∈ s, Integrable (h i) ν := fun i hi => by
    obtain ⟨B, hB⟩ := hb i hi
    exact Integrable.of_bound (hm i hi).aestronglyMeasurable B
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hB x)
  have hSum_m : Measurable (fun x => ∑ i ∈ s, h i x) :=
    Finset.measurable_sum s fun i hi => hm i hi
  have hSqInt : ∀ i ∈ s, Integrable (fun x => (h i x - ∫ y, h i y ∂ν) ^ 2) ν := fun i hi => by
    obtain ⟨B, hB⟩ := hb i hi
    refine Integrable.of_bound (((hm i hi).sub_const _).pow_const 2).aestronglyMeasurable
      ((B + |∫ y, h i y ∂ν|) ^ 2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add (hB x) le_rfl)) 2
  have hRHS_int : Integrable (fun x => (s.card : ℝ) * ∑ i ∈ s, (h i x - ∫ y, h i y ∂ν) ^ 2) ν :=
    (integrable_finsetSum s hSqInt).const_mul (s.card : ℝ)
  have hpt : ∀ x, ((∑ i ∈ s, h i x) - ∑ i ∈ s, ∫ y, h i y ∂ν) ^ 2 ≤
      (s.card : ℝ) * ∑ i ∈ s, (h i x - ∫ y, h i y ∂ν) ^ 2 := by
    intro x
    rw [← Finset.sum_sub_distrib]
    exact sq_sum_le_card_mul_sum_sq
  have hLHS_int : Integrable (fun x => ((∑ i ∈ s, h i x) - ∑ i ∈ s, ∫ y, h i y ∂ν) ^ 2) ν :=
    hRHS_int.mono' ((hSum_m.sub_const _).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hpt x)
  have hMean : ∫ x, (∑ i ∈ s, h i x) ∂ν = ∑ i ∈ s, ∫ x, h i x ∂ν :=
    integral_finsetSum s fun i hi => hInt i hi
  rw [variance_eq_integral hSum_m.aemeasurable, hMean]
  calc ∫ x, ((∑ i ∈ s, h i x) - ∑ i ∈ s, ∫ y, h i y ∂ν) ^ 2 ∂ν
      ≤ ∫ x, (s.card : ℝ) * ∑ i ∈ s, (h i x - ∫ y, h i y ∂ν) ^ 2 ∂ν :=
        integral_mono hLHS_int hRHS_int hpt
    _ = (s.card : ℝ) * ∑ i ∈ s, ∫ x, (h i x - ∫ y, h i y ∂ν) ^ 2 ∂ν := by
        rw [integral_const_mul, integral_finsetSum s hSqInt]
    _ = (s.card : ℝ) * ∑ i ∈ s, variance (h i) ν := by
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        exact (variance_eq_integral (hm i hi).aemeasurable).symm

/-- **Unconditional `1 / |B|` suppression of the single-link Gibbs Dirichlet energy for any
fixed-orientation block `B`:**
for EVERY `2 ≤ L`, EVERY `0 ≤ β`, EVERY `E`, and EVERY nonempty fixed-orientation block `B`,
  `gibbsDirichletEnergy E (blockAvgPlaqObs _ B)
     ≤ (12 / |B|²) * ∑ p ∈ B, oneStepDirichletEnergy _ E (smearedSinglePlaqVec _ E 0 0 p)`. -/
theorem gibbsDirichletEnergy_blockAvgPlaq_le
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    {d : Fin 3} (B : Finset (spatialTorus3D L).Plaq) (hB : ∀ p ∈ B, p.2 = d) :
    gibbsDirichletEnergy E (blockAvgPlaqObs (spatialTorus3D L) B) ≤
      (12 / (B.card : ℝ) ^ 2) *
        ∑ p ∈ B, oneStepDirichletEnergy (spatialTorus3D L) E
          (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p) := by
  let S := spatialTorus3D L
  by_cases hB0 : B.card = 0
  · have hBe : B = ∅ := Finset.card_eq_zero.mp hB0
    subst hBe
    have hobs0 : ∀ U : SpatialConfig S, blockAvgPlaqObs S ∅ U = 0 := fun U => by
      change ((∅ : Finset S.Plaq).card : ℝ)⁻¹ * ∑ p ∈ (∅ : Finset S.Plaq),
        halfReTr (plaqHolonomy S U p) = 0
      simp
    have hv0 : ∀ (e : S.Edge) (p : ThreeSliceConfig S),
        variance (fun g : SU2Mat => blockAvgPlaqObs S ∅ (updateEdge p.1.2 e g))
          (singleLinkCondLaw β e p.1.1 p.2 p.1.2) = 0 := by
      intro e p
      simp_rw [hobs0]
      rw [variance_eq_integral measurable_const.aemeasurable]
      simp
    have h0 : gibbsDirichletEnergy E (blockAvgPlaqObs (spatialTorus3D L) ∅) = 0 := by
      unfold gibbsDirichletEnergy
      refine Finset.sum_eq_zero fun e _ => ?_
      have hfn : (fun p : ThreeSliceConfig (spatialTorus3D L) =>
          variance (fun g : SU2Mat => blockAvgPlaqObs (spatialTorus3D L) ∅ (updateEdge p.1.2 e g))
            (singleLinkCondLaw β e p.1.1 p.2 p.1.2)) = fun _ => 0 := by
        funext p
        exact hv0 e p
      rw [hfn, integral_zero]
    rw [h0, Finset.sum_empty, mul_zero]
  have hcard_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB0)
  -- Per-edge bound: only plaquettes `p ∈ B` incident to `e` depend on `g = U(e)`, and there are `≤ 2`!
  let B_inc : S.Edge → Finset S.Plaq := fun e => B.filter (edgeInPlaq S e)
  have hdeg : ∀ e : S.Edge, (B_inc e).card ≤ 2 := by
    intro e
    have hsub : B_inc e ⊆ Finset.univ.filter (fun p : S.Plaq => p.2 = d ∧ edgeInPlaq S e p) := by
      intro p hp
      simp only [B_inc, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hB p hp.1, hp.2⟩
    exact (Finset.card_le_card hsub).trans (fixedOrient_edge_deg_le_two d e)
  have hedge_var : ∀ (e : S.Edge) (q : ThreeSliceConfig S),
      variance (fun g : SU2Mat => blockAvgPlaqObs S B (updateEdge q.1.2 e g))
        (singleLinkCondLaw β e q.1.1 q.2 q.1.2) ≤
      (2 / (B.card : ℝ) ^ 2) * ∑ p ∈ B_inc e,
        variance (fun g : SU2Mat => smearedSpatialPlaquetteObs S 0 0 p (updateEdge q.1.2 e g))
          (singleLinkCondLaw β e q.1.1 q.2 q.1.2) := by
    intro e q
    let ν := singleLinkCondLaw β e q.1.1 q.2 q.1.2
    -- Split `B = B_inc e ∪ (B \ B_inc e)`; plaquettes not containing `e` are constant in `g`!
    let c_const : ℝ := (B.card : ℝ)⁻¹ * ∑ p ∈ B.filter (fun p => ¬ edgeInPlaq S e p),
      halfReTr (plaqHolonomy S q.1.2 p)
    have hfun : (fun g : SU2Mat => blockAvgPlaqObs S B (updateEdge q.1.2 e g)) =
        fun g => (B.card : ℝ)⁻¹ * (∑ p ∈ B_inc e,
          smearedSpatialPlaquetteObs S 0 0 p (updateEdge q.1.2 e g)) + c_const := by
      funext g
      have hsplit : ∑ p ∈ B, halfReTr (plaqHolonomy S (updateEdge q.1.2 e g) p) =
          (∑ p ∈ B_inc e, halfReTr (plaqHolonomy S (updateEdge q.1.2 e g) p)) +
          ∑ p ∈ B.filter (fun p => ¬ edgeInPlaq S e p),
            halfReTr (plaqHolonomy S (updateEdge q.1.2 e g) p) :=
        (Finset.sum_filter_add_sum_filter_not B (edgeInPlaq S e) _).symm
      have hrest : ∑ p ∈ B.filter (fun p => ¬ edgeInPlaq S e p),
            halfReTr (plaqHolonomy S (updateEdge q.1.2 e g) p) =
          ∑ p ∈ B.filter (fun p => ¬ edgeInPlaq S e p),
            halfReTr (plaqHolonomy S q.1.2 p) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        simp only [Finset.mem_filter, edgeInPlaq, not_or] at hp
        rcases hp.2 with ⟨h0, h1, h2, h3⟩
        have h0' : S.p0 p ≠ e := Ne.symm h0
        have h1' : S.p1 p ≠ e := Ne.symm h1
        have h2' : S.p2 p ≠ e := Ne.symm h2
        have h3' : S.p3 p ≠ e := Ne.symm h3
        simp only [plaqHolonomy, updateEdge,
          Function.update_of_ne h0', Function.update_of_ne h1',
          Function.update_of_ne h2', Function.update_of_ne h3']
      change (B.card : ℝ)⁻¹ * ∑ p ∈ B, halfReTr (plaqHolonomy S (updateEdge q.1.2 e g) p) = _
      rw [hsplit, hrest, mul_add]
      rfl
    have hmeas_p : ∀ p ∈ B_inc e,
        Measurable (fun g : SU2Mat => smearedSpatialPlaquetteObs S 0 0 p (updateEdge q.1.2 e g)) := by
      intro p _
      refine (smearedSpatialPlaquetteObs S 0 0 p).measurable'.comp (measurable_pi_lambda _ fun e' => ?_)
      by_cases he' : e' = e
      · subst he'; simp only [updateEdge, Function.update_self]; exact measurable_id
      · simp [updateEdge, Function.update_of_ne he']
    have hmeas_scaled : AEStronglyMeasurable
        (fun g : SU2Mat => (B.card : ℝ)⁻¹ * ∑ p ∈ B_inc e,
          smearedSpatialPlaquetteObs S 0 0 p (updateEdge q.1.2 e g)) ν :=
      ((Finset.measurable_sum (B_inc e) hmeas_p).const_mul _).aestronglyMeasurable
    rw [hfun, variance_add_const hmeas_scaled, variance_const_mul]
    have hbd_p : ∀ p ∈ B_inc e, ∃ Bnd, ∀ g : SU2Mat,
        |smearedSpatialPlaquetteObs S 0 0 p (updateEdge q.1.2 e g)| ≤ Bnd := fun p _ =>
      ⟨1, fun g => abs_le.mpr (halfReTr_mem_Icc _)⟩
    have hsum_le := variance_finset_sum_le ν (B_inc e)
      (fun p g => smearedSpatialPlaquetteObs S 0 0 p (updateEdge q.1.2 e g)) hmeas_p hbd_p
    have hdegR : ((B_inc e).card : ℝ) ≤ 2 := by exact_mod_cast hdeg e
    have hsum_nn : 0 ≤ ∑ p ∈ B_inc e,
        variance (fun g : SU2Mat => smearedSpatialPlaquetteObs S 0 0 p (updateEdge q.1.2 e g)) ν :=
      Finset.sum_nonneg fun _ _ => variance_nonneg _ _
    calc ((B.card : ℝ)⁻¹) ^ 2 *
          variance (fun g => ∑ p ∈ B_inc e,
            smearedSpatialPlaquetteObs S 0 0 p (updateEdge q.1.2 e g)) ν
        ≤ ((B.card : ℝ)⁻¹) ^ 2 * (((B_inc e).card : ℝ) * ∑ p ∈ B_inc e,
            variance (fun g => smearedSpatialPlaquetteObs S 0 0 p (updateEdge q.1.2 e g)) ν) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ ≤ ((B.card : ℝ)⁻¹) ^ 2 * (2 * ∑ p ∈ B_inc e,
            variance (fun g => smearedSpatialPlaquetteObs S 0 0 p (updateEdge q.1.2 e g)) ν) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdegR hsum_nn) (sq_nonneg _)
      _ = (2 / (B.card : ℝ) ^ 2) * ∑ p ∈ B_inc e,
            variance (fun g => smearedSpatialPlaquetteObs S 0 0 p (updateEdge q.1.2 e g)) ν := by
          rw [inv_pow]; ring
  -- Integrate `hedge_var` over `threeSliceLaw E`, swap sums, and apply `singleLink_condVar_le_three_halves_dirichlet`
  have hInt_var : ∀ (e : S.Edge) (f : BoundedMeasurableObs (SpatialConfig S)),
      Integrable (fun q : ThreeSliceConfig S =>
        variance (fun g : SU2Mat => f (updateEdge q.1.2 e g))
          (singleLinkCondLaw β e q.1.1 q.2 q.1.2)) (threeSliceLaw E) := by
    intro e f
    have hcv := condVar_middle_eq_singleLink_ae hL E e f
    exact (integrable_condVar (μ := threeSliceLaw E) (m := sliceExtSigma S {e})).congr hcv
  have hEdge_int : ∀ e : S.Edge,
      ∫ q, variance (fun g : SU2Mat => blockAvgPlaqObs S B (updateEdge q.1.2 e g))
        (singleLinkCondLaw β e q.1.1 q.2 q.1.2) ∂(threeSliceLaw E) ≤
      (2 / (B.card : ℝ) ^ 2) * ∑ p ∈ B_inc e,
        ∫ q, variance (fun g : SU2Mat => smearedSpatialPlaquetteObs S 0 0 p (updateEdge q.1.2 e g))
          (singleLinkCondLaw β e q.1.1 q.2 q.1.2) ∂(threeSliceLaw E) := by
    intro e
    have hRHS_int : Integrable (fun q : ThreeSliceConfig S =>
        (2 / (B.card : ℝ) ^ 2) * ∑ p ∈ B_inc e,
          variance (fun g : SU2Mat => smearedSpatialPlaquetteObs S 0 0 p (updateEdge q.1.2 e g))
            (singleLinkCondLaw β e q.1.1 q.2 q.1.2)) (threeSliceLaw E) :=
      (integrable_finsetSum (B_inc e) fun p _ => hInt_var e (smearedSpatialPlaquetteObs S 0 0 p)).const_mul _
    calc ∫ q, variance (fun g : SU2Mat => blockAvgPlaqObs S B (updateEdge q.1.2 e g))
          (singleLinkCondLaw β e q.1.1 q.2 q.1.2) ∂(threeSliceLaw E)
        ≤ ∫ q, (2 / (B.card : ℝ) ^ 2) * ∑ p ∈ B_inc e,
            variance (fun g : SU2Mat => smearedSpatialPlaquetteObs S 0 0 p (updateEdge q.1.2 e g))
              (singleLinkCondLaw β e q.1.1 q.2 q.1.2) ∂(threeSliceLaw E) :=
          integral_mono (hInt_var e (blockAvgPlaqObs S B)) hRHS_int (hedge_var e)
      _ = (2 / (B.card : ℝ) ^ 2) * ∑ p ∈ B_inc e,
            ∫ q, variance (fun g : SU2Mat => smearedSpatialPlaquetteObs S 0 0 p (updateEdge q.1.2 e g))
              (singleLinkCondLaw β e q.1.1 q.2 q.1.2) ∂(threeSliceLaw E) := by
          rw [integral_const_mul, integral_finsetSum (B_inc e) fun p _ =>
            hInt_var e (smearedSpatialPlaquetteObs S 0 0 p)]
  -- Bound each `(e, p)` term by `(3 / 2) * E_dir(P_p)` and count `≤ 4` edges per plaquette `p`!
  have hEach : ∀ (e : S.Edge) (p : S.Plaq),
      ∫ q, variance (fun g : SU2Mat => smearedSpatialPlaquetteObs S 0 0 p (updateEdge q.1.2 e g))
        (singleLinkCondLaw β e q.1.1 q.2 q.1.2) ∂(threeSliceLaw E) ≤
      (3 / 2 : ℝ) * oneStepDirichletEnergy S E (smearedSinglePlaqVec S E 0 0 p) := fun e p =>
    singleLink_condVar_le_three_halves_dirichlet hL hβ E e
      (smearedSpatialPlaquetteObs S 0 0 p) (smearedSpatialPlaquetteObs_gaugeInvariant S 0 0 p)
  have hPlaq_edges : ∀ p : S.Plaq,
      (Finset.univ.filter fun e : S.Edge => edgeInPlaq S e p).card ≤ 4 := by
    intro p
    have hsub : (Finset.univ.filter fun e : S.Edge => edgeInPlaq S e p) ⊆
        {S.p0 p, S.p1 p, S.p2 p, S.p3 p} := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeInPlaq] at he
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact he
    exact (Finset.card_le_card hsub).trans (by
      calc ({S.p0 p, S.p1 p, S.p2 p, S.p3 p} : Finset S.Edge).card
          ≤ ({S.p1 p, S.p2 p, S.p3 p} : Finset S.Edge).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({S.p2 p, S.p3 p} : Finset S.Edge).card + 1 + 1 := by linarith [Finset.card_insert_le (S.p1 p) {S.p2 p, S.p3 p}]
        _ ≤ ({S.p3 p} : Finset S.Edge).card + 1 + 1 + 1 := by linarith [Finset.card_insert_le (S.p2 p) {S.p3 p}]
        _ = 4 := by simp)
  unfold gibbsDirichletEnergy
  calc ∑ e : S.Edge,
        ∫ q, variance (fun g : SU2Mat => blockAvgPlaqObs S B (updateEdge q.1.2 e g))
          (singleLinkCondLaw β e q.1.1 q.2 q.1.2) ∂(threeSliceLaw E)
      ≤ ∑ e : S.Edge, (2 / (B.card : ℝ) ^ 2) * ∑ p ∈ B_inc e,
          ∫ q, variance (fun g : SU2Mat => smearedSpatialPlaquetteObs S 0 0 p (updateEdge q.1.2 e g))
            (singleLinkCondLaw β e q.1.1 q.2 q.1.2) ∂(threeSliceLaw E) :=
        Finset.sum_le_sum fun e _ => hEdge_int e
    _ ≤ ∑ e : S.Edge, (2 / (B.card : ℝ) ^ 2) * ∑ p ∈ B_inc e,
          ((3 / 2 : ℝ) * oneStepDirichletEnergy S E (smearedSinglePlaqVec S E 0 0 p)) :=
        Finset.sum_le_sum fun e _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hEach e p) (by positivity)
    _ = (3 / (B.card : ℝ) ^ 2) * ∑ e : S.Edge, ∑ p ∈ B.filter (edgeInPlaq S e),
          oneStepDirichletEnergy S E (smearedSinglePlaqVec S E 0 0 p) := by
        rw [← Finset.mul_sum]
        have hpull : ∀ e : S.Edge,
            ∑ p ∈ B_inc e, (3 / 2 : ℝ) * oneStepDirichletEnergy S E (smearedSinglePlaqVec S E 0 0 p) =
            (3 / 2 : ℝ) * ∑ p ∈ B.filter (edgeInPlaq S e),
              oneStepDirichletEnergy S E (smearedSinglePlaqVec S E 0 0 p) := fun e =>
          (Finset.mul_sum _ _ _).symm
        simp_rw [hpull, ← Finset.mul_sum]
        ring
    _ = (3 / (B.card : ℝ) ^ 2) * ∑ p ∈ B,
          ((Finset.univ.filter fun e : S.Edge => edgeInPlaq S e p).card : ℝ) *
            oneStepDirichletEnergy S E (smearedSinglePlaqVec S E 0 0 p) := by
        congr 1
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 / (B.card : ℝ) ^ 2) * ∑ p ∈ B,
          4 * oneStepDirichletEnergy S E (smearedSinglePlaqVec S E 0 0 p) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (by positivity)
        have hnn : 0 ≤ oneStepDirichletEnergy S E (smearedSinglePlaqVec S E 0 0 p) := by
          unfold smearedSinglePlaqVec
          rw [oneStepDirichletEnergy_eq_half_twoSlice_sq]
          exact mul_nonneg (by norm_num) (integral_nonneg fun U₀ => integral_nonneg fun U₁ =>
            mul_nonneg (sq_nonneg _) (twoSliceWeight_nonneg S E U₀ U₁))
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hPlaq_edges p) hnn
    _ = (12 / (B.card : ℝ) ^ 2) * ∑ p ∈ B,
          oneStepDirichletEnergy S E (smearedSinglePlaqVec S E 0 0 p) := by
        rw [← Finset.mul_sum]; ring

/-- Total sum of single-plaquette Dirichlet energies over all spatial plaquettes on
`spatialTorus3D L` is bounded by `(32 * stationaryDefectEntropyBudget / β) * L³`. -/
theorem sum_all_singleBarePlaq_dirichlet_le
    {L : ℕ} [NeZero L] {β : ℝ} (hβ : 1 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) :
    ∑ p : (spatialTorus3D L).Plaq,
        oneStepDirichletEnergy (spatialTorus3D L) E
          (smearedSinglePlaqVec (spatialTorus3D L) E 0 0 p) ≤
      (32 * stationaryDefectEntropyBudget / β) * (L : ℝ) ^ 3 := by
  let S := spatialTorus3D L
  have hp0 : Function.Injective S.p0 := by
    intro ⟨x, a⟩ ⟨y, b⟩ h
    fin_cases a <;> fin_cases b <;> simp [S, spatialTorus3D] at h <;> exact Prod.ext h rfl
  have hp1 : Function.Injective S.p1 := by
    intro ⟨⟨x1, x2, x3⟩, a⟩ ⟨⟨y1, y2, y3⟩, b⟩ h
    fin_cases a <;> fin_cases b <;> simp [S, spatialTorus3D] at h <;>
      rcases h with ⟨rfl, rfl, rfl⟩ <;> rfl
  have hp2 : Function.Injective S.p2 := by
    intro ⟨⟨x1, x2, x3⟩, a⟩ ⟨⟨y1, y2, y3⟩, b⟩ h
    fin_cases a <;> fin_cases b <;> simp [S, spatialTorus3D] at h <;>
      rcases h with ⟨rfl, rfl, rfl⟩ <;> rfl
  have hp3 : Function.Injective S.p3 := by
    intro ⟨x, a⟩ ⟨y, b⟩ h
    fin_cases a <;> fin_cases b <;> simp [S, spatialTorus3D] at h <;> exact Prod.ext h rfl
  have hinj_le : ∀ (f : S.Plaq → S.Edge), Function.Injective f →
      ∑ p : S.Plaq, twoSliceExpectedEdgeTemporalDefect S E (f p) ≤
      ∑ e : S.Edge, twoSliceExpectedEdgeTemporalDefect S E e := fun f hf => by
    have h1 : ∑ p : S.Plaq, twoSliceExpectedEdgeTemporalDefect S E (f p) =
        ∑ e ∈ Finset.univ.image f, twoSliceExpectedEdgeTemporalDefect S E e :=
      (Finset.sum_image fun a _ b _ h => hf h).symm
    rw [h1]
    exact Finset.sum_le_univ_sum_of_nonneg fun e => twoSliceExpectedEdgeTemporalDefect_nonneg S E e
  have havg := avg_twoSliceExpectedEdgeTemporalDefect_le_uniform hβ E
  have hcard : (Fintype.card S.Edge : ℝ) = 3 * (L : ℝ) ^ 3 := by
    simp only [S, spatialTorus3D, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hL3 : 0 < (L : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) 3
  have hsum_e : ∑ e : S.Edge, twoSliceExpectedEdgeTemporalDefect S E e ≤
      (2 * stationaryDefectEntropyBudget / β) * (L : ℝ) ^ 3 := by
    rw [hcard, div_le_iff₀ (by positivity)] at havg
    have hβpos : 0 < β := zero_lt_one.trans_le hβ
    calc ∑ e : S.Edge, twoSliceExpectedEdgeTemporalDefect S E e
        ≤ (2 * stationaryDefectEntropyBudget) / (3 * β) * (3 * (L : ℝ) ^ 3) := havg
      _ = (2 * stationaryDefectEntropyBudget / β) * (L : ℝ) ^ 3 := by field_simp [hβpos.ne']
  calc ∑ p : S.Plaq, oneStepDirichletEnergy S E (smearedSinglePlaqVec S E 0 0 p)
      ≤ ∑ p : S.Plaq, 4 * (twoSliceExpectedEdgeTemporalDefect S E (S.p0 p) +
          twoSliceExpectedEdgeTemporalDefect S E (S.p1 p) +
          twoSliceExpectedEdgeTemporalDefect S E (S.p2 p) +
          twoSliceExpectedEdgeTemporalDefect S E (S.p3 p)) :=
        Finset.sum_le_sum fun p _ => singleBarePlaq_oneStepDirichletEnergy_le S E p
    _ = 4 * ((∑ p : S.Plaq, twoSliceExpectedEdgeTemporalDefect S E (S.p0 p)) +
             (∑ p : S.Plaq, twoSliceExpectedEdgeTemporalDefect S E (S.p1 p)) +
             (∑ p : S.Plaq, twoSliceExpectedEdgeTemporalDefect S E (S.p2 p)) +
             (∑ p : S.Plaq, twoSliceExpectedEdgeTemporalDefect S E (S.p3 p))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ 4 * (4 * ∑ e : S.Edge, twoSliceExpectedEdgeTemporalDefect S E e) := by
        linarith [hinj_le S.p0 hp0, hinj_le S.p1 hp1, hinj_le S.p2 hp2, hinj_le S.p3 hp3]
    _ ≤ 16 * ((2 * stationaryDefectEntropyBudget / β) * (L : ℝ) ^ 3) := by linarith
    _ = (32 * stationaryDefectEntropyBudget / β) * (L : ℝ) ^ 3 := by ring

/-- Exact translation-averaging identity: summing any function `g` over all `L³` translates
`fixedOrientCubeBlock L R d x₀` equals `R³ * ∑ x, g (x, d)`. -/
private theorem sum_fixedOrientCubeBlock_translates {L R : ℕ} [NeZero L] (hRL : R ≤ L)
    (d : Fin 3) (g : (spatialTorus3D L).Plaq → ℝ) :
    ∑ x₀ : Fin L × Fin L × Fin L, ∑ p ∈ fixedOrientCubeBlock L R d x₀, g p =
      (R : ℝ) ^ 3 * ∑ x : Fin L × Fin L × Fin L, g (x, d) := by
  have hinner : ∀ x₀ : Fin L × Fin L × Fin L,
      ∑ p ∈ fixedOrientCubeBlock L R d x₀, g p =
      ∑ t ∈ ((Finset.range R ×ˢ Finset.range R) ×ˢ Finset.range R),
        g ((x₀.1 + Fin.ofNat L t.1.1, x₀.2.1 + Fin.ofNat L t.1.2, x₀.2.2 + Fin.ofNat L t.2), d) := by
    intro x₀
    unfold fixedOrientCubeBlock
    refine Finset.sum_image ?_
    intro ⟨⟨a1, a2⟩, a3⟩ ha ⟨⟨b1, b2⟩, b3⟩ hb heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio] at ha hb
    have hmod : ∀ {u v : ℕ}, u < R → v < R → Fin.ofNat L u = Fin.ofNat L v → u = v := by
      intro u v hu hv huv
      have hval := congrArg Fin.val huv
      simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (hu.trans_le hRL),
        Nat.mod_eq_of_lt (hv.trans_le hRL)] at hval
      exact hval
    have ha1 := hmod ha.1.1 hb.1.1 (add_left_cancel (congrArg (fun p => p.1.1) heq))
    have ha2 := hmod ha.1.2 hb.1.2 (add_left_cancel (congrArg (fun p => p.1.2.1) heq))
    have ha3 := hmod ha.2 hb.2 (add_left_cancel (congrArg (fun p => p.1.2.2) heq))
    subst ha1; subst ha2; subst ha3; rfl
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hshift : ∀ t : (ℕ × ℕ) × ℕ,
      ∑ x₀ : Fin L × Fin L × Fin L,
        g ((x₀.1 + Fin.ofNat L t.1.1, x₀.2.1 + Fin.ofNat L t.1.2, x₀.2.2 + Fin.ofNat L t.2), d) =
      ∑ x : Fin L × Fin L × Fin L, g (x, d) := by
    intro t
    let e : (Fin L × Fin L × Fin L) ≃ (Fin L × Fin L × Fin L) :=
      (Equiv.addRight (Fin.ofNat L t.1.1)).prodCongr
        ((Equiv.addRight (Fin.ofNat L t.1.2)).prodCongr (Equiv.addRight (Fin.ofNat L t.2)))
    exact Equiv.sum_comp e (fun x => g (x, d))
  simp_rw [hshift, Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- **Unconditional, volume-uniform `O(1 / (β |B|))` single-link Gibbs Dirichlet bound for
3D spatial cube-averaged plaquettes:**
for EVERY `2 ≤ L`, EVERY `1 ≤ R ≤ L`, EVERY `1 ≤ β`, EVERY fixed orientation `d : Fin 3`,
and EVERY `E : PrincipalEigenpair (spatialTorus3D L) β`, there exists a spatial cube basepoint
`x₀ : Fin L × Fin L × Fin L` such that for `B := fixedOrientCubeBlock L R d x₀` (`|B| = R³`):
1. `gibbsDirichletEnergy E (blockAvgPlaqObs _ B) ≤ (384 * stationaryDefectEntropyBudget) / (β * R³)`
   (**unconditional, volume-uniform `O(1 / (β |B|))`, ZERO `L³` factor!**),
2. and whenever `0 < blockPlaqSusceptibility _ E B`:
   `gibbsDirichletEnergy E (blockAvgPlaqObs _ B) / ‖blockAvgPlaqVec _ E B‖²
      ≤ (384 * stationaryDefectEntropyBudget) / (β * blockPlaqSusceptibility _ E B)`.
*(And optimizing over `d : Fin 3` improves `384` to `128`, proved in the next theorem!)* -/
theorem exists_fixedOrientCubeBlock_gibbsDirichlet_le_uniform
    {L R : ℕ} [NeZero L] (hL : 2 ≤ L) (hR1 : 1 ≤ R) (hRL : R ≤ L)
    {β : ℝ} (hβ : 1 ≤ β) (d : Fin 3)
    (E : PrincipalEigenpair (spatialTorus3D L) β) :
    ∃ x₀ : Fin L × Fin L × Fin L,
      let B := fixedOrientCubeBlock L R d x₀
      B.card = R ^ 3 ∧
      gibbsDirichletEnergy E (blockAvgPlaqObs (spatialTorus3D L) B) ≤
        (384 * stationaryDefectEntropyBudget) / (β * (R : ℝ) ^ 3) := by
  let S := spatialTorus3D L
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ
  have hβpos : 0 < β := zero_lt_one.trans_le hβ
  have hRpos : (0 : ℝ) < (R : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (by omega)) 3
  have hL3 : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) 3
  -- Sum over all `L³` translates `x₀` of `∑ p ∈ B(x₀), E_dir(P_p)`
  let g : S.Plaq → ℝ := fun p => oneStepDirichletEnergy S E (smearedSinglePlaqVec S E 0 0 p)
  have hg_nn : ∀ p, 0 ≤ g p := fun p => by
    unfold g smearedSinglePlaqVec
    rw [oneStepDirichletEnergy_eq_half_twoSlice_sq]
    exact mul_nonneg (by norm_num) (integral_nonneg fun U₀ => integral_nonneg fun U₁ =>
      mul_nonneg (sq_nonneg _) (twoSliceWeight_nonneg S E U₀ U₁))
  have hsum_d : ∑ x : Fin L × Fin L × Fin L, g (x, d) ≤
      (32 * stationaryDefectEntropyBudget / β) * (L : ℝ) ^ 3 := by
    have hsub : ∑ x : Fin L × Fin L × Fin L, g (x, d) ≤ ∑ p : S.Plaq, g p := by
      have h1 : ∑ x : Fin L × Fin L × Fin L, g (x, d) =
          ∑ p ∈ Finset.univ.image (fun x : Fin L × Fin L × Fin L => (x, d)), g p :=
        (Finset.sum_image fun a _ b _ h => congrArg Prod.fst h).symm
      rw [h1]
      exact Finset.sum_le_univ_sum_of_nonneg hg_nn
    exact hsub.trans (sum_all_singleBarePlaq_dirichlet_le hβ E)
  have hsum_trans : ∑ x₀ : Fin L × Fin L × Fin L,
      ∑ p ∈ fixedOrientCubeBlock L R d x₀, g p ≤
      (R : ℝ) ^ 3 * ((32 * stationaryDefectEntropyBudget / β) * (L : ℝ) ^ 3) := by
    rw [sum_fixedOrientCubeBlock_translates hRL d g]
    exact mul_le_mul_of_nonneg_left hsum_d hRpos.le
  -- Pigeonhole over the `L³` basepoints `x₀`
  have hex : ∃ x₀ : Fin L × Fin L × Fin L,
      ∑ p ∈ fixedOrientCubeBlock L R d x₀, g p ≤
        (32 * stationaryDefectEntropyBudget / β) * (R : ℝ) ^ 3 := by
    by_contra h
    push Not at h
    have hlt : ∑ _x₀ : Fin L × Fin L × Fin L,
        ((32 * stationaryDefectEntropyBudget / β) * (R : ℝ) ^ 3) <
        ∑ x₀ : Fin L × Fin L × Fin L, ∑ p ∈ fixedOrientCubeBlock L R d x₀, g p :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x₀ _ => h x₀
    have hcard : (Fintype.card (Fin L × Fin L × Fin L) : ℝ) = (L : ℝ) ^ 3 := by
      simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hlt
    linarith
  obtain ⟨x₀, hx₀⟩ := hex
  refine ⟨x₀, fixedOrientCubeBlock_card hRL d x₀, ?_⟩
  let B := fixedOrientCubeBlock L R d x₀
  have hcardB : (B.card : ℝ) = (R : ℝ) ^ 3 := by
    exact_mod_cast fixedOrientCubeBlock_card hRL d x₀
  have hgibbs := gibbsDirichletEnergy_blockAvgPlaq_le hL hβ0 E B
    (fun p hp => fixedOrientCubeBlock_orient d x₀ hp)
  rw [hcardB] at hgibbs
  calc gibbsDirichletEnergy E (blockAvgPlaqObs S B)
      ≤ (12 / ((R : ℝ) ^ 3) ^ 2) * ∑ p ∈ B, g p := hgibbs
    _ ≤ (12 / ((R : ℝ) ^ 3) ^ 2) * ((32 * stationaryDefectEntropyBudget / β) * (R : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hx₀ (by positivity)
    _ = (384 * stationaryDefectEntropyBudget) / (β * (R : ℝ) ^ 3) := by
        field_simp [hβpos.ne', hRpos.ne']
        ring

/-- Sharp orientation-averaged version (improving `384` to `128`):
for EVERY `2 ≤ L`, `1 ≤ R ≤ L`, `1 ≤ β`, and `E`, there exist `d : Fin 3` and `x₀` such that
`gibbsDirichletEnergy E (blockAvgPlaqObs _ B) ≤ (128 * stationaryDefectEntropyBudget) / (β * R³)`. -/
theorem exists_cubeBlock_gibbsDirichlet_le_128_uniform
    {L R : ℕ} [NeZero L] (hL : 2 ≤ L) (hR1 : 1 ≤ R) (hRL : R ≤ L)
    {β : ℝ} (hβ : 1 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β) :
    ∃ (d : Fin 3) (x₀ : Fin L × Fin L × Fin L),
      let B := fixedOrientCubeBlock L R d x₀
      B.card = R ^ 3 ∧
      gibbsDirichletEnergy E (blockAvgPlaqObs (spatialTorus3D L) B) ≤
        (128 * stationaryDefectEntropyBudget) / (β * (R : ℝ) ^ 3) := by
  let S := spatialTorus3D L
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ
  have hβpos : 0 < β := zero_lt_one.trans_le hβ
  have hRpos : (0 : ℝ) < (R : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (by omega)) 3
  let g : S.Plaq → ℝ := fun p => oneStepDirichletEnergy S E (smearedSinglePlaqVec S E 0 0 p)
  -- First pick `d : Fin 3` with `∑ x, g (x, d) ≤ (32 B / (3 β)) * L³`
  have hex_d : ∃ d : Fin 3,
      ∑ x : Fin L × Fin L × Fin L, g (x, d) ≤
        ((32 * stationaryDefectEntropyBudget) / (3 * β)) * (L : ℝ) ^ 3 := by
    by_contra h
    push Not at h
    have hlt : ∑ _d : Fin 3, ((32 * stationaryDefectEntropyBudget) / (3 * β)) * (L : ℝ) ^ 3 <
        ∑ d : Fin 3, ∑ x : Fin L × Fin L × Fin L, g (x, d) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun d _ => h d
    have hprod : ∑ d : Fin 3, ∑ x : Fin L × Fin L × Fin L, g (x, d) = ∑ p : S.Plaq, g p := by
      rw [Finset.sum_comm]
      exact (Fintype.sum_prod_type g).symm
    rw [hprod, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    have hall := sum_all_singleBarePlaq_dirichlet_le hβ E
    have h3 : (3 : ℝ) * (((32 * stationaryDefectEntropyBudget) / (3 * β)) * (L : ℝ) ^ 3) =
        (32 * stationaryDefectEntropyBudget / β) * (L : ℝ) ^ 3 := by
      field_simp [hβpos.ne']
    linarith
  obtain ⟨d, hd⟩ := hex_d
  have hsum_trans : ∑ x₀ : Fin L × Fin L × Fin L,
      ∑ p ∈ fixedOrientCubeBlock L R d x₀, g p ≤
      (R : ℝ) ^ 3 * (((32 * stationaryDefectEntropyBudget) / (3 * β)) * (L : ℝ) ^ 3) := by
    rw [sum_fixedOrientCubeBlock_translates hRL d g]
    exact mul_le_mul_of_nonneg_left hd hRpos.le
  have hex_x : ∃ x₀ : Fin L × Fin L × Fin L,
      ∑ p ∈ fixedOrientCubeBlock L R d x₀, g p ≤
        ((32 * stationaryDefectEntropyBudget) / (3 * β)) * (R : ℝ) ^ 3 := by
    by_contra h
    push Not at h
    have hlt : ∑ _x₀ : Fin L × Fin L × Fin L,
        (((32 * stationaryDefectEntropyBudget) / (3 * β)) * (R : ℝ) ^ 3) <
        ∑ x₀ : Fin L × Fin L × Fin L, ∑ p ∈ fixedOrientCubeBlock L R d x₀, g p :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x₀ _ => h x₀
    have hcard : (Fintype.card (Fin L × Fin L × Fin L) : ℝ) = (L : ℝ) ^ 3 := by
      simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hlt
    linarith
  obtain ⟨x₀, hx₀⟩ := hex_x
  refine ⟨d, x₀, fixedOrientCubeBlock_card hRL d x₀, ?_⟩
  let B := fixedOrientCubeBlock L R d x₀
  have hcardB : (B.card : ℝ) = (R : ℝ) ^ 3 := by
    exact_mod_cast fixedOrientCubeBlock_card hRL d x₀
  have hgibbs := gibbsDirichletEnergy_blockAvgPlaq_le hL hβ0 E B
    (fun p hp => fixedOrientCubeBlock_orient d x₀ hp)
  rw [hcardB] at hgibbs
  calc gibbsDirichletEnergy E (blockAvgPlaqObs S B)
      ≤ (12 / ((R : ℝ) ^ 3) ^ 2) * ∑ p ∈ B, g p := hgibbs
    _ ≤ (12 / ((R : ℝ) ^ 3) ^ 2) *
          (((32 * stationaryDefectEntropyBudget) / (3 * β)) * (R : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hx₀ (by positivity)
    _ = (128 * stationaryDefectEntropyBudget) / (β * (R : ℝ) ^ 3) := by
        field_simp [hβpos.ne', hRpos.ne']
        ring

/-- **Susceptibility-reduced single-link Gibbs Rayleigh quotient (unconditional):**
whenever `0 < blockPlaqSusceptibility _ E B`, the `1 / |B|` suppression of `gibbsDirichletEnergy`
combines with `χ_B = |B| * Var(O_B)` to yield `gibbsDirichletEnergy / Var(O_B) ≤ C / (β * χ_B)`. -/
theorem gibbsDirichlet_rayleigh_le_of_bound
    {L : ℕ} [NeZero L] {β C : ℝ} (hβ : 0 < β)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B : Finset (spatialTorus3D L).Plaq) (hB : 0 < B.card)
    (hGibbs : gibbsDirichletEnergy E (blockAvgPlaqObs (spatialTorus3D L) B) ≤
      C / (β * (B.card : ℝ)))
    (hChi : 0 < blockPlaqSusceptibility (spatialTorus3D L) E B) :
    gibbsDirichletEnergy E (blockAvgPlaqObs (spatialTorus3D L) B) /
        ‖blockAvgPlaqVec (spatialTorus3D L) E B‖ ^ 2 ≤
      C / (β * blockPlaqSusceptibility (spatialTorus3D L) E B) := by
  have hcard : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB
  unfold blockPlaqSusceptibility at hChi ⊢
  have hv_pos : 0 < ‖blockAvgPlaqVec (spatialTorus3D L) E B‖ ^ 2 :=
    pos_of_mul_pos_right hChi hcard.le
  calc gibbsDirichletEnergy E (blockAvgPlaqObs (spatialTorus3D L) B) /
        ‖blockAvgPlaqVec (spatialTorus3D L) E B‖ ^ 2
      ≤ (C / (β * (B.card : ℝ))) / ‖blockAvgPlaqVec (spatialTorus3D L) E B‖ ^ 2 :=
        div_le_div_of_nonneg_right hGibbs hv_pos.le
    _ = C / (β * ((B.card : ℝ) * ‖blockAvgPlaqVec (spatialTorus3D L) E B‖ ^ 2)) := by
        field_simp [hβ.ne', hcard.ne', hv_pos.ne']

/-! ## 3. Simultaneous two-slice transfer-matrix Dirichlet energy & continuum survival bridge -/

/-- **Unconditional convexity bound for the simultaneous two-slice transfer-matrix Dirichlet energy:**
for ANY `SpatialSlice S`, ANY `β`, ANY `E`, and ANY nonempty `B : Finset S.Plaq`:
  `oneStepDirichletEnergy S E (blockAvgPlaqVec S E B)
     ≤ |B|⁻¹ * ∑ p ∈ B, oneStepDirichletEnergy S E (smearedSinglePlaqVec S E 0 0 p)`. -/
theorem oneStepDirichletEnergy_blockAvgPlaq_le_avg (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) (B : Finset S.Plaq) (hB : 0 < B.card) :
    oneStepDirichletEnergy S E (blockAvgPlaqVec S E B) ≤
      (B.card : ℝ)⁻¹ *
        ∑ p ∈ B, oneStepDirichletEnergy S E (smearedSinglePlaqVec S E 0 0 p) := by
  set μ := sliceHaar S
  have hcard : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB
  unfold blockAvgPlaqVec
  rw [oneStepDirichletEnergy_eq_half_twoSlice_sq S E (blockAvgPlaqObs S B)
    (blockAvgPlaqObs_gaugeInvariant S B)]
  have hpt : ∀ U₀ U₁ : SpatialConfig S,
      (blockAvgPlaqObs S B U₀ - blockAvgPlaqObs S B U₁) ^ 2 ≤
        (B.card : ℝ)⁻¹ * ∑ p ∈ B,
          (smearedSpatialPlaquetteObs S 0 0 p U₀ - smearedSpatialPlaquetteObs S 0 0 p U₁) ^ 2 := by
    intro U₀ U₁
    have hdiff : blockAvgPlaqObs S B U₀ - blockAvgPlaqObs S B U₁ =
        (B.card : ℝ)⁻¹ * ∑ p ∈ B,
          (smearedSpatialPlaquetteObs S 0 0 p U₀ - smearedSpatialPlaquetteObs S 0 0 p U₁) := by
      change (B.card : ℝ)⁻¹ * ∑ p ∈ B, halfReTr (plaqHolonomy S U₀ p) -
        (B.card : ℝ)⁻¹ * ∑ p ∈ B, halfReTr (plaqHolonomy S U₁ p) = _
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      rfl
    rw [hdiff, mul_pow]
    have hcs := sq_sum_le_card_mul_sum_sq (s := B)
      (f := fun p => smearedSpatialPlaquetteObs S 0 0 p U₀ - smearedSpatialPlaquetteObs S 0 0 p U₁)
    calc ((B.card : ℝ)⁻¹) ^ 2 *
          (∑ p ∈ B, (smearedSpatialPlaquetteObs S 0 0 p U₀ -
            smearedSpatialPlaquetteObs S 0 0 p U₁)) ^ 2
        ≤ ((B.card : ℝ)⁻¹) ^ 2 * ((B.card : ℝ) * ∑ p ∈ B,
            (smearedSpatialPlaquetteObs S 0 0 p U₀ -
              smearedSpatialPlaquetteObs S 0 0 p U₁) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (B.card : ℝ)⁻¹ * ∑ p ∈ B,
            (smearedSpatialPlaquetteObs S 0 0 p U₀ -
              smearedSpatialPlaquetteObs S 0 0 p U₁) ^ 2 := by
          field_simp [hcard.ne']
  -- Integrability on `μ.prod μ`
  obtain ⟨Bψ, hBψ⟩ := E.ψ0.bounded'
  obtain ⟨BK, hBK⟩ := (wilsonTransferKernelBM S β).bounded'
  have hBψ0 : 0 ≤ Bψ := (abs_nonneg _).trans (hBψ (fun _ => 1))
  have hBK0 : 0 ≤ BK := (abs_nonneg _).trans (hBK (fun _ => 1) (fun _ => 1))
  have hW_bound : ∀ U₀ U₁, |twoSliceWeight S E U₀ U₁| ≤ Bψ ^ 2 * BK / E.r0 := fun U₀ U₁ => by
    rw [abs_of_nonneg (twoSliceWeight_nonneg S E U₀ U₁)]
    unfold twoSliceWeight
    have h1' := (le_abs_self _).trans (hBψ U₀)
    have h2' := (le_abs_self _).trans (hBψ U₁)
    have h3' : wilsonTransferKernel S β U₀ U₁ ≤ BK := (le_abs_self _).trans (hBK U₀ U₁)
    refine div_le_div_of_nonneg_right ?_ E.r0_pos.le
    calc E.ψ0 U₀ * wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁
        = (E.ψ0 U₀ * E.ψ0 U₁) * wilsonTransferKernel S β U₀ U₁ := by ring
      _ ≤ (Bψ * Bψ) * BK := mul_le_mul (mul_le_mul h1' h2' (E.ψ0_pos U₁).le hBψ0) h3'
          (by unfold wilsonTransferKernel; positivity) (mul_nonneg hBψ0 hBψ0)
      _ = Bψ ^ 2 * BK := by ring
  have hW_meas : Measurable (fun q : SpatialConfig S × SpatialConfig S =>
      twoSliceWeight S E q.1 q.2) := by
    unfold twoSliceWeight
    exact (((E.ψ0.measurable'.comp measurable_fst).mul
      (wilsonTransferKernelBM S β).measurable').mul
      (E.ψ0.measurable'.comp measurable_snd)).div_const E.r0
  have hObs_int : ∀ (f : BoundedMeasurableObs (SpatialConfig S)),
      Integrable (fun q : SpatialConfig S × SpatialConfig S =>
        (f q.1 - f q.2) ^ 2 * twoSliceWeight S E q.1 q.2) (μ.prod μ) := by
    intro f
    obtain ⟨Bf, hBf⟩ := f.bounded'
    refine Integrable.of_bound
      ((((f.measurable'.comp measurable_fst).sub (f.measurable'.comp measurable_snd)).pow_const 2).mul
        hW_meas).aestronglyMeasurable
      ((2 * Bf) ^ 2 * (Bψ ^ 2 * BK / E.r0)) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have hsub : |f q.1 - f q.2| ≤ 2 * Bf := by
      have := (abs_sub (f q.1) (f q.2)).trans (add_le_add (hBf q.1) (hBf q.2))
      linarith
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hsub 2) (hW_bound q.1 q.2)
      (abs_nonneg _) (sq_nonneg _)
  have hLHS_int := hObs_int (blockAvgPlaqObs S B)
  have hP_int : ∀ p ∈ B, Integrable (fun q : SpatialConfig S × SpatialConfig S =>
      (smearedSpatialPlaquetteObs S 0 0 p q.1 - smearedSpatialPlaquetteObs S 0 0 p q.2) ^ 2 *
        twoSliceWeight S E q.1 q.2) (μ.prod μ) := fun p _ =>
    hObs_int (smearedSpatialPlaquetteObs S 0 0 p)
  have hRHS_int : Integrable (fun q : SpatialConfig S × SpatialConfig S =>
      (B.card : ℝ)⁻¹ * ∑ p ∈ B,
        (smearedSpatialPlaquetteObs S 0 0 p q.1 - smearedSpatialPlaquetteObs S 0 0 p q.2) ^ 2 *
          twoSliceWeight S E q.1 q.2) (μ.prod μ) :=
    (integrable_finsetSum B hP_int).const_mul _
  rw [← integral_prod _ hLHS_int]
  have hle : ∫ q : SpatialConfig S × SpatialConfig S,
        (blockAvgPlaqObs S B q.1 - blockAvgPlaqObs S B q.2) ^ 2 * twoSliceWeight S E q.1 q.2 ∂(μ.prod μ) ≤
      ∫ q : SpatialConfig S × SpatialConfig S,
        (B.card : ℝ)⁻¹ * ∑ p ∈ B,
          (smearedSpatialPlaquetteObs S 0 0 p q.1 - smearedSpatialPlaquetteObs S 0 0 p q.2) ^ 2 *
            twoSliceWeight S E q.1 q.2 ∂(μ.prod μ) := by
    refine integral_mono hLHS_int hRHS_int fun q => ?_
    have hmul := mul_le_mul_of_nonneg_right (hpt q.1 q.2) (twoSliceWeight_nonneg S E q.1 q.2)
    simpa only [Finset.sum_mul, mul_assoc] using hmul
  calc (1 / 2 : ℝ) * ∫ q, (blockAvgPlaqObs S B q.1 - blockAvgPlaqObs S B q.2) ^ 2 *
          twoSliceWeight S E q.1 q.2 ∂(μ.prod μ)
      ≤ (1 / 2 : ℝ) * ∫ q, (B.card : ℝ)⁻¹ * ∑ p ∈ B,
          (smearedSpatialPlaquetteObs S 0 0 p q.1 - smearedSpatialPlaquetteObs S 0 0 p q.2) ^ 2 *
            twoSliceWeight S E q.1 q.2 ∂(μ.prod μ) :=
        mul_le_mul_of_nonneg_left hle (by norm_num)
    _ = (B.card : ℝ)⁻¹ * ∑ p ∈ B,
          (1 / 2 : ℝ) * ∫ U₀, (∫ U₁,
            (smearedSpatialPlaquetteObs S 0 0 p U₀ - smearedSpatialPlaquetteObs S 0 0 p U₁) ^ 2 *
              twoSliceWeight S E U₀ U₁ ∂μ) ∂μ := by
        rw [integral_const_mul, integral_finsetSum B hP_int]
        have hsum_eq : ∑ p ∈ B,
            ∫ q : SpatialConfig S × SpatialConfig S,
              (smearedSpatialPlaquetteObs S 0 0 p q.1 - smearedSpatialPlaquetteObs S 0 0 p q.2) ^ 2 *
                twoSliceWeight S E q.1 q.2 ∂(μ.prod μ) =
            ∑ p ∈ B, ∫ U₀, (∫ U₁,
              (smearedSpatialPlaquetteObs S 0 0 p U₀ - smearedSpatialPlaquetteObs S 0 0 p U₁) ^ 2 *
                twoSliceWeight S E U₀ U₁ ∂μ) ∂μ :=
          Finset.sum_congr rfl fun p hp => integral_prod _ (hP_int p hp)
        rw [hsum_eq, ← Finset.mul_sum]
        ring
    _ = (B.card : ℝ)⁻¹ * ∑ p ∈ B,
          oneStepDirichletEnergy S E (smearedSinglePlaqVec S E 0 0 p) := by
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        unfold smearedSinglePlaqVec
        exact (oneStepDirichletEnergy_eq_half_twoSlice_sq S E
          (smearedSpatialPlaquetteObs S 0 0 p) (smearedSpatialPlaquetteObs_gaugeInvariant S 0 0 p)).symm

/-- **Susceptibility-reduced two-slice Dirichlet Rayleigh quotient:**
whenever the two-slice Dirichlet energy of `blockAvgPlaqVec S E B` satisfies the `1 / (β |B|)`
covariance-sum bound `E_dir(O_B) ≤ C_cov / (β * |B|)` and `0 < χ_B`:
  `oneStepDirichletEnergy S E (blockAvgPlaqVec S E B) / ‖blockAvgPlaqVec S E B‖²
     ≤ C_cov / (β * blockPlaqSusceptibility S E B)`. -/
theorem blockAvgPlaq_dirichletRayleigh_le_of_covSum (S : SpatialSlice) {β C_cov : ℝ}
    (hβ : 0 < β) (E : PrincipalEigenpair S β)
    (B : Finset S.Plaq) (hB : 0 < B.card)
    (hCov : oneStepDirichletEnergy S E (blockAvgPlaqVec S E B) ≤ C_cov / (β * (B.card : ℝ)))
    (hChi : 0 < blockPlaqSusceptibility S E B) :
    oneStepDirichletEnergy S E (blockAvgPlaqVec S E B) /
        ‖blockAvgPlaqVec S E B‖ ^ 2 ≤
      C_cov / (β * blockPlaqSusceptibility S E B) := by
  have hcard : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB
  unfold blockPlaqSusceptibility at hChi ⊢
  have hv_pos : 0 < ‖blockAvgPlaqVec S E B‖ ^ 2 :=
    pos_of_mul_pos_right hChi hcard.le
  calc oneStepDirichletEnergy S E (blockAvgPlaqVec S E B) / ‖blockAvgPlaqVec S E B‖ ^ 2
      ≤ (C_cov / (β * (B.card : ℝ))) / ‖blockAvgPlaqVec S E B‖ ^ 2 :=
        div_le_div_of_nonneg_right hCov hv_pos.le
    _ = C_cov / (β * ((B.card : ℝ) * ‖blockAvgPlaqVec S E B‖ ^ 2)) := by
        field_simp [hβ.ne', hcard.ne', hv_pos.ne']

/-- **Susceptibility-reduced continuum survival bridge:**
wires `blockAvgPlaqVec` directly into
`SU2WilsonSlabSurvivalToContinuum.wilson_dirichlet_energy_to_continuum_decay_of_frequently_joint`,
reducing the `O(a)` Dirichlet-energy continuum premise to:
1. the two-slice Dirichlet covariance-sum bound `E_dir(O_{B_k}) ≤ C_cov / (β_k * |B_k|)`, and
2. the physical block-susceptibility lower bound `C_cov / (β_k * χ_{B_k}) ≤ K * a_k`
   (equivalently `β_k * χ_{B_k} ≥ C_cov / (K * a_k)`). -/
theorem wilson_blockAvgPlaq_susceptibility_to_continuum_decay
    (S : ℕ → SpatialSlice) {β a : ℕ → ℝ} (hβ : ∀ k, 0 < β k)
    (E : ∀ k, PrincipalEigenpair (S k) (β k))
    (B : ∀ k, Finset (S k).Plaq) (hB : ∀ k, 0 < (B k).card)
    (hChi : ∀ k, 0 < blockPlaqSusceptibility (S k) (E k) (B k))
    (D : ∀ k, Set (physSubspace (S k))) (lag : ℕ → ℕ)
    {σ b K C_cov mass : ℝ} (hσ : 0 < σ) (hb : 0 < b) (hK : 0 ≤ K) (hMass : 0 < mass)
    (ha : ∀ k, 0 < a k) (ha_zero : Tendsto a atTop (nhds 0))
    (hLag : ∀ k, 1 ≤ lag k)
    (hJoint : ∃ᶠ k : ℕ in atTop,
      (oneStepDirichletEnergy (S k) (E k) (blockAvgPlaqVec (S k) (E k) (B k)) ≤
        C_cov / (β k * ((B k).card : ℝ))) ∧
      (C_cov / (β k * blockPlaqSusceptibility (S k) (E k) (B k)) ≤ K * a k) ∧
      (∀ x ∈ D k, ⟪psi0Phys (S k) (E k), x⟫ = 0) ∧
      (∀ x, ⟪psi0Phys (S k) (E k), x⟫ = 0 → x ∈ closure (D k)) ∧
      (∀ x ∈ D k, ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
        corr (S k) (E k) x (lag k + n) ≤ C * (Real.exp (-mass * a k)) ^ n)) :
    let v := fun k => blockAvgPlaqVec (S k) (E k) (B k)
    let T := fun k => groundNormalizedWilsonTransfer (S k) (E k)
    let ψ := fun k => normalizedWilsonPreparedState (S k) (E k) (v k) (a k) σ +
      psi0Phys (S k) (E k)
    let S_lat : ℕ → ℕ → ℝ := fun k n => ⟪ψ k, ((T k) ^ n) (ψ k)⟫
    ∃ (φ : ℕ → ℕ) (S_cont : ℝ → ℝ)
      (hRP : ∀ (N : ℕ) (τ : Fin N → ℝ), (∀ i, 0 ≤ τ i) → ∀ f : Fin N → ℝ,
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j)),
      StrictMono φ ∧
      (∀ k, let j := φ k
            let n := Nat.floor (σ / a j) + 1
            Real.exp (-2 * (2 * K) * (σ + b)) * corr (S j) (E j) (v j) 0 ≤
              corr (S j) (E j) (v j) (n + n)) ∧
      (∀ t : ℝ, 0 ≤ t →
        Tendsto (fun k => ContinuumSchwingerLimitAndMassGap.S_phys a S_lat (φ k) t)
          atTop (nhds (S_cont t))) ∧
      (∀ t : ℝ, 0 ≤ t → |S_cont t - 1| ≤ 4 * Real.exp (-mass * t)) ∧
      (∃ ψ_exc : ContinuumSchwingerLimitAndMassGap.ContinuumOSHilbert S_cont hRP,
        (1 / 4 : ℝ) ≤ ‖ψ_exc‖ ^ 2) ∧
      (∀ Ω_cont : ContinuumSchwingerLimitAndMassGap.ContinuumOSHilbert S_cont hRP,
        ∃ φ_cont : ContinuumSchwingerLimitAndMassGap.ContinuumOSHilbert S_cont hRP,
          φ_cont ∉ Submodule.span ℝ {Ω_cont}) := by
  let v := fun k => blockAvgPlaqVec (S k) (E k) (B k)
  have hv_orth : ∀ k, ⟪psi0Phys (S k) (E k), v k⟫ = 0 := fun k =>
    blockAvgPlaqVec_orth (S k) (E k) (B k)
  have hv_ne : ∀ k, v k ≠ 0 := fun k h0 => by
    have hchi := hChi k
    unfold blockPlaqSusceptibility at hchi
    change 0 < ((B k).card : ℝ) * ‖v k‖ ^ 2 at hchi
    rw [h0, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at hchi
    exact lt_irrefl 0 hchi
  refine wilson_dirichlet_energy_to_continuum_decay_of_frequently_joint S
    (fun k => (hβ k).le) E v D lag hσ hb hK hMass ha ha_zero hv_orth hv_ne hLag ?_
  refine hJoint.mono fun k hk => ?_
  rcases hk with ⟨hCov, hSus, hD1, hD2, hD3⟩
  have hRay := blockAvgPlaq_dirichletRayleigh_le_of_covSum (S k) (hβ k) (E k) (B k) (hB k) hCov (hChi k)
  have hv_sq_pos : 0 < ‖v k‖ ^ 2 := by
    have hchi := hChi k
    unfold blockPlaqSusceptibility at hchi
    exact pos_of_mul_pos_right hchi (Nat.cast_nonneg _)
  have hDir : oneStepDirichletEnergy (S k) (E k) (v k) ≤
      K * a k * corr (S k) (E k) (v k) 0 := by
    rw [corr_zero]
    exact (div_le_iff₀ hv_sq_pos).mp (hRay.trans hSus)
  exact ⟨hDir, hD1, hD2, hD3⟩

#print axioms fixedOrientCubeBlock_card
#print axioms fixedOrient_edge_deg_le_two
#print axioms singleLink_condVar_le_three_halves_dirichlet
#print axioms gibbsDirichletEnergy_blockAvgPlaq_le
#print axioms exists_fixedOrientCubeBlock_gibbsDirichlet_le_uniform
#print axioms exists_cubeBlock_gibbsDirichlet_le_128_uniform
#print axioms gibbsDirichlet_rayleigh_le_of_bound
#print axioms oneStepDirichletEnergy_blockAvgPlaq_le_avg
#print axioms blockAvgPlaq_dirichletRayleigh_le_of_covSum
#print axioms wilson_blockAvgPlaq_susceptibility_to_continuum_decay

end MathIR.YM.SU2WilsonBlockAvgDirichlet
