/-
  MathIR/YM/SlabTransferDecay.lean
  --------------------------------
  Reads the proved volume-uniform strong-coupling slab decay
  `wilson_4d_slab_gauge_invariant_unconditional_covariance_exp_decay` (`7|β| < 1`) as a decay
  bound for open-boundary transfer-operator matrix elements on the 3D spatial torus
  (stated unnormalized as `|Z·M_fg − M_f·M_g| ≤ Z²·C·(7|β|)^{b+1}`, equivalent to the
  normalized covariance)
  `spatialTorus3D N` (`leanprover/lean4:v4.32.0`, Mathlib).

  Notation: `T = transferOp (spatialTorus3D N) β`, `w = bdryObs β = exp((β/2) S₃)`,
  `⟨u, v⟩ = l2Inner (sliceHaar (spatialTorus3D N)) u v`, and for `a b r : ℕ`
    `Z    = ⟨w, T^{a+b+r+3} w⟩`,
    `M_fg = ⟨w, T^{a+1}(f · T^{b+1}(g · T^{r+1} w))⟩`,
    `M_f  = ⟨w, T^{a+1}(f · T^{b+r+2} w)⟩`        (f at slice a+1 alone),
    `M_g  = ⟨w, T^{a+b+2}(g · T^{r+1} w)⟩`        (g at slice a+b+2 alone).

  Results.
  * `liftSlice`, `liftSlice_embed`, `liftSlice_continuous`, `liftSlice_gauge`: a slice
    observable `f` at time `t` lifts to `slab4D`; after `embedSpatial` it is `f (pathOf U t)`;
    it is continuous when `f` is, and `slab4D` gauge invariant when `f` is spatially gauge
    invariant.
  * `liftSlice_embed_linkOsc_eq_zero`, `liftSlice_embed_update_of_ne`: the support hypotheses of
    the decay theorem for `A = sliceLinks (a+1)`, `B = sliceLinks (a+b+2)`.
  * `le_tempBlockDist_sliceLinks`: if `s + d ≤ s'` then `d ≤ tempBlockDist (sliceLinks s)
    (sliceLinks s')`; in particular `b + 1 ≤ tempBlockDist` between slices `a+1` and `a+b+2`.
  * `slab_Z_eq_transfer`, `slab_onePoint_left_eq_transfer`, `slab_onePoint_right_eq_transfer`,
    `slab_cov_eq_transfer`: `wilsonZ = Z`, the one-insertion integrals are `M_f`, `M_g`, and
      `wilsonCovCan β (slab4DTemporalFixed …) (F ∘ embedSpatial) (G ∘ embedSpatial)
         = (Z · M_fg − M_f · M_g) / Z²`.
  * `slab_lifted_cov_pow_decay`: `|Cov| ≤ C_slab · (7|β|)^(b+1)` with the decay theorem's own
    constant
      `C_slab = ¼ · globalOsc(G ∘ embedSpatial) · Σ_{j ∈ A} linkOsc(F ∘ embedSpatial) j`.
  * `transfer_matrix_element_pow_decay` (headline): for `N ≥ 3`, `0 < |β|`, `7|β| < 1`,
    continuous spatially gauge-invariant bounded measurable `f, g`, and all `a b r : ℕ`,
      `|Z · M_fg − M_f · M_g| ≤ Z² · transferDecayConst f g · (7|β|)^(b+1)`,
    where `transferDecayConst f g = ¼ · sliceOsc g · Σ_e sliceLinkOsc f e` is computed on one
    spatial slice and depends on `N, f, g` only (not on `a, b, r`).

  Classification: Category A (strong-coupling, known mathematics formalized; bookkeeping that
  transports an existing Dobrushin-type decay theorem to transfer-operator language).

  what_it_does_not_establish:
  - Finite `T = a + b + r + 3` with the boundary vector `w = exp((β/2) S₃)` at both ends; `w`
    is not the vacuum, and the bound is on boundary-state matrix elements, not vacuum
    correlations.
  - No infinite-time limit `a, r → ∞` and no identification of the limit with vacuum
    expectations.
  - No spectral gap of `T` yet (neither on the full space nor on the gauge-invariant sector);
    the infinite-time limit and the resulting contraction are in
    `StrongCouplingTransferGap.lean`.
  - Strong coupling only: `0 < |β|` and `7|β| < 1`; nothing about weak coupling or the
    continuum limit.
-/
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SlabTransferChainBridge

set_option maxHeartbeats 400000
set_option autoImplicit false

open MeasureTheory

namespace MathIR.YM.SlabTransferDecay

open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2CanonicalHaarWeylUnification
open MathIR.YM.SU2WilsonTemporalGaugeUnconditionalDecay
open MathIR.YM.SlabTransferChainBridge
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.SU2WilsonConditionalExpectationOperator hiding sharedPlaqCount
open MathIR.YM.SU2WilsonUnconditionalCovarianceDecay hiding sweepList sweepDrop sweepList_continuous
open MathIR.YM.SU2Wilson4DLatticeGraphDistanceBridge
open MathIR.Bridge.CompactGroupOSInstantiation

noncomputable section

variable {N : ℕ}

-- ============================================================================
-- Section 1: Lift of a slice observable to the full slab `slab4D`
-- ============================================================================

/-- Lift of a spatial observable `f` at time slice `t` to the full 4D slab `slab4D`. -/
def liftSlice [NeZero N] (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T) (t : Fin (T + 1))
    (f : SpatialConfig (spatialTorus3D N) → ℝ) : GaugeConfig (slab4D N hN T hT).E → ℝ :=
  fun U => f (fun e => su2PhysicalEquivSU2Mat (U (slabLinkEquiv N T (Sum.inl (e.1, t, e.2)))))

theorem liftSlice_embed [NeZero N] (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T) (t : Fin (T + 1))
    (f : SpatialConfig (spatialTorus3D N) → ℝ)
    (U : GaugeConfig (slab4DTemporalFixed N hN T hT).E) :
    liftSlice hN T hT t f (embedSpatial N T U) = f (pathOf hN hT U t) := by
  simp only [liftSlice, embedSpatial_inl, pathOf]
  rfl

theorem liftSlice_continuous [NeZero N] (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T) (t : Fin (T + 1))
    (f : SpatialConfig (spatialTorus3D N) → ℝ) (hf : Continuous f) :
    Continuous (liftSlice hN T hT t f) :=
  hf.comp (continuous_pi fun _ => su2PhysicalEquivSU2Mat.continuous.comp (continuous_apply _))

theorem liftSlice_gauge [NeZero N] (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T) (t : Fin (T + 1))
    (f : SpatialConfig (spatialTorus3D N) → ℝ)
    (hf : ∀ g U, f (gaugeAct (spatialTorus3D N) g U) = f U)
    (g : GaugeTransform (slab4D N hN T hT).V) (U : GaugeConfig (slab4D N hN T hT).E) :
    liftSlice hN T hT t f (applyGauge (slab4D N hN T hT) g U) = liftSlice hN T hT t f U := by
  have h2 : 2 ≤ N := by omega
  let g' : GaugeGroup (spatialTorus3D N) :=
    fun x => su2PhysicalEquivSU2Mat (g (slabSiteEquiv N T (x, t)))
  unfold liftSlice
  conv_rhs => rw [← hf g']
  congr 1
  funext e
  simp only [applyGauge, slab4D, Equiv.symm_apply_apply, gaugeAct, g']
  rw [su2PhysicalEquivSU2Mat_mul, su2PhysicalEquivSU2Mat_mul, su2PhysicalEquivSU2Mat_inv,
    shift3_eq h2]
  rfl

-- ============================================================================
-- Section 2: Slice link sets and support facts
-- ============================================================================

/-- Time coordinate of a link of the reduced slab. -/
def linkTime (N T : ℕ) (j : Fin (3 * N ^ 3 * (T + 1))) : Fin (T + 1) :=
  ((spatialLinkEquiv N T).symm j).2.1

/-- The `3 N³` spatial links of time slice `s`. -/
def sliceLinks (hN : 3 ≤ N) {T : ℕ} (hT : 1 ≤ T) (s : Fin (T + 1)) :
    Finset (Fin (slab4DTemporalFixed N hN T hT).E) :=
  Finset.univ.image (fun xμ : Site3 N × Fin 3 =>
    (spatialLinkEquiv N T (xμ.1, s, xμ.2) : Fin (slab4DTemporalFixed N hN T hT).E))

lemma linkTime_spatialLinkEquiv (T : ℕ) (x : Site3 N) (s : Fin (T + 1)) (μ : Fin 3) :
    linkTime N T (spatialLinkEquiv N T (x, s, μ)) = s := by
  simp [linkTime]

lemma linkTime_of_mem_sliceLinks {hN : 3 ≤ N} {T : ℕ} {hT : 1 ≤ T} {s : Fin (T + 1)}
    {j : Fin (slab4DTemporalFixed N hN T hT).E} (hj : j ∈ sliceLinks hN hT s) :
    linkTime N T j = s := by
  obtain ⟨xμ, _, rfl⟩ := Finset.mem_image.mp hj
  exact linkTime_spatialLinkEquiv T xμ.1 s xμ.2

lemma mem_sliceLinks_of_linkTime {hN : 3 ≤ N} {T : ℕ} {hT : 1 ≤ T} {s : Fin (T + 1)}
    {j : Fin (slab4DTemporalFixed N hN T hT).E} (hj : linkTime N T j = s) :
    j ∈ sliceLinks hN hT s := by
  refine Finset.mem_image.mpr ⟨(((spatialLinkEquiv N T).symm j).1,
    ((spatialLinkEquiv N T).symm j).2.2), Finset.mem_univ _, ?_⟩
  rw [← hj]
  simp [linkTime]

lemma sliceLinks_nonempty [NeZero N] (hN : 3 ≤ N) {T : ℕ} (hT : 1 ≤ T) (s : Fin (T + 1)) :
    (sliceLinks hN hT s).Nonempty :=
  ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ((0, 0, 0), 0))⟩

lemma sliceCfg_update_of_ne [NeZero N] (hN : 3 ≤ N) {T : ℕ} (hT : 1 ≤ T)
    (U : GaugeConfig (slab4DTemporalFixed N hN T hT).E) (j : Fin (slab4DTemporalFixed N hN T hT).E)
    (u : SU2) (t : Fin (T + 1)) (hj : linkTime N T j ≠ t) :
    sliceCfg hN hT (Function.update U j u) t = sliceCfg hN hT U t := by
  funext e
  simp only [sliceCfg]
  rw [Function.update_of_ne]
  intro h
  apply hj
  rw [← h, linkTime_spatialLinkEquiv]

lemma sliceCfg_update_slice [NeZero N] (hN : 3 ≤ N) {T : ℕ} (hT : 1 ≤ T)
    (U : GaugeConfig (slab4DTemporalFixed N hN T hT).E) (x : Site3 N) (t : Fin (T + 1))
    (μ : Fin 3) (u : SU2) :
    sliceCfg hN hT (Function.update U (spatialLinkEquiv N T (x, t, μ)) u) t =
      Function.update (sliceCfg hN hT U t) (x, μ) (su2PhysicalEquivSU2Mat u) := by
  funext e
  by_cases he : e = (x, μ)
  · subst he
    simp [sliceCfg]
  · rw [Function.update_of_ne he]
    simp only [sliceCfg]
    rw [Function.update_of_ne]
    intro h
    apply he
    have h' := (spatialLinkEquiv N T).injective h
    simp only [Prod.mk.injEq] at h'
    exact Prod.ext h'.1 h'.2.2

/-- Updating a link off slice `t` leaves the lifted slice-`t` observable unchanged. -/
theorem liftSlice_embed_update_of_ne [NeZero N] (hN : 3 ≤ N) {T : ℕ} (hT : 1 ≤ T)
    (t : Fin (T + 1))
    (f : SpatialConfig (spatialTorus3D N) → ℝ) {j : Fin (slab4DTemporalFixed N hN T hT).E}
    (hj : j ∉ sliceLinks hN hT t) (U : GaugeConfig (slab4DTemporalFixed N hN T hT).E) (u : SU2) :
    (liftSlice hN T hT t f ∘ embedSpatial N T) (Function.update U j u) =
      (liftSlice hN T hT t f ∘ embedSpatial N T) U := by
  simp only [Function.comp_apply, liftSlice_embed, pathOf]
  exact congrArg f
    (sliceCfg_update_of_ne hN hT U j u t (fun h => hj (mem_sliceLinks_of_linkTime h)))

/-- **Support fact (left observable):** the lifted slice-`t` observable has zero single-link
    oscillation off the links of slice `t`. -/
theorem liftSlice_embed_linkOsc_eq_zero [NeZero N] (hN : 3 ≤ N) {T : ℕ} (hT : 1 ≤ T)
    (t : Fin (T + 1))
    (f : SpatialConfig (spatialTorus3D N) → ℝ) (j : Fin (slab4DTemporalFixed N hN T hT).E)
    (hj : j ∉ sliceLinks hN hT t) :
    linkOsc (liftSlice hN T hT t f ∘ embedSpatial N T) j = 0 := by
  unfold linkOsc
  have h0 : (fun p : GaugeConfig (slab4DTemporalFixed N hN T hT).E × SU2 × SU2 =>
      |(liftSlice hN T hT t f ∘ embedSpatial N T) (Function.update p.1 j p.2.1) -
        (liftSlice hN T hT t f ∘ embedSpatial N T) (Function.update p.1 j p.2.2)|) =
      fun _ => 0 := by
    funext p
    rw [liftSlice_embed_update_of_ne hN hT t f hj, liftSlice_embed_update_of_ne hN hT t f hj,
      sub_self, abs_zero]
  exact (congrArg (fun φ => sSup (Set.range φ)) h0).trans (by
    simp only [Set.range_const, csSup_singleton])

-- ============================================================================
-- Section 3: Temporal separation bounds `tempBlockDist`
-- ============================================================================

/-- Every boundary link of a reduced-slab plaquette has time `t` or `t + 1` for a base time `t`
    of the plaquette (spatial plaquettes stay in one slice; temporal plaquettes join `t, t+1`). -/
lemma linkTime_plaqEdges (hN : 3 ≤ N) {T : ℕ} (hT : 1 ≤ T)
    (p : Fin (slab4DTemporalFixed N hN T hT).P) :
    ∃ lo : ℕ, ∀ r : Fin 4,
      (linkTime N T ((slab4DTemporalFixed N hN T hT).plaqEdges p r)).val = lo ∨
        (linkTime N T ((slab4DTemporalFixed N hN T hT).plaqEdges p r)).val = lo + 1 := by
  rcases h : (slabPlaqEquiv N T).symm p with ⟨x, t, q⟩ | ⟨x, t, μ⟩
  · refine ⟨t.val, fun r => Or.inl ?_⟩
    fin_cases r <;> simp [slab4DTemporalFixed, h, linkTime]
  · refine ⟨t.val, fun r => ?_⟩
    fin_cases r <;> simp [slab4DTemporalFixed, h, linkTime]

/-- Plaquette-adjacent links have times differing by at most one. -/
lemma linkTime_step_of_shared (hN : 3 ≤ N) {T : ℕ} (hT : 1 ≤ T)
    {i j : Fin (slab4DTemporalFixed N hN T hT).E}
    (h : 0 < sharedPlaqCount (slab4DTemporalFixed N hN T hT) i j) :
    (linkTime N T j).val ≤ (linkTime N T i).val + 1 ∧
      (linkTime N T i).val ≤ (linkTime N T j).val + 1 := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp h
  have hp' := (Finset.mem_filter.mp hp).2
  rw [Bool.and_eq_true] at hp'
  obtain ⟨ri, hri⟩ := (plaqHasLink_iff_exists _ p i).mp hp'.1
  obtain ⟨rj, hrj⟩ := (plaqHasLink_iff_exists _ p j).mp hp'.2
  obtain ⟨lo, hlo⟩ := linkTime_plaqEdges hN hT p
  have hi := hlo ri
  have hj := hlo rj
  rw [hri] at hi
  rw [hrj] at hj
  omega

/-- `k` plaquette steps change the link time by at most `k`. -/
lemma linkTime_le_of_plaqReachable (hN : 3 ≤ N) {T : ℕ} (hT : 1 ≤ T) :
    ∀ (k : ℕ) (i j : Fin (slab4DTemporalFixed N hN T hT).E),
      PlaqReachable (slab4DTemporalFixed N hN T hT) k i j →
        (linkTime N T j).val ≤ (linkTime N T i).val + k ∧
          (linkTime N T i).val ≤ (linkTime N T j).val + k
  | 0, i, j, h => by
    have hij : i = j := h
    subst hij
    omega
  | k + 1, i, j, ⟨m, hm, hstep⟩ => by
    have ih := linkTime_le_of_plaqReachable hN hT k i m hm
    rcases hstep with hmj | hadj
    · subst hmj
      omega
    · have h := linkTime_step_of_shared hN hT hadj.2
      omega

/-- **Temporal separation bound:** if slice `s` is at least `d` steps before slice `s'`, then
    `d ≤ tempBlockDist` between their link sets. -/
theorem le_tempBlockDist_sliceLinks [NeZero N] (hN : 3 ≤ N) {T : ℕ} (hT : 1 ≤ T)
    (s s' : Fin (T + 1))
    (d : ℕ) (hd : s.val + d ≤ s'.val) :
    d ≤ tempBlockDist N hN T hT (sliceLinks hN hT s) (sliceLinks hN hT s') := by
  have hA := sliceLinks_nonempty hN hT s
  unfold tempBlockDist
  rw [plaqBlockDist, dif_pos hA]
  refine Finset.le_inf' hA _ fun i hi => ?_
  unfold plaqSetDist
  split_ifs with hne
  · have hmem := Finset.min'_mem _ hne
    obtain ⟨j, hj, hreach⟩ := (Finset.mem_filter.mp hmem).2
    have h1 := linkTime_le_of_plaqReachable hN hT _ i j hreach
    rw [linkTime_of_mem_sliceLinks hi, linkTime_of_mem_sliceLinks hj] at h1
    omega
  · have hs' := s'.isLt
    have hN3 : 1 ≤ N ^ 3 := Nat.one_le_pow _ _ (by omega)
    have hE : T + 1 ≤ 3 * N ^ 3 * (T + 1) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    show d ≤ 3 * N ^ 3 * (T + 1) + 1
    omega

-- ============================================================================
-- Section 4: Partition function, one- and two-insertion integrals in transfer form
-- ============================================================================

lemma transferOp_pow_pow [NeZero N] (β : ℝ) (m n : ℕ)
    (x : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N))) :
    ((transferOp (spatialTorus3D N) β) ^ m) (((transferOp (spatialTorus3D N) β) ^ n) x) =
      ((transferOp (spatialTorus3D N) β) ^ (m + n)) x := by
  rw [pow_add, Module.End.mul_apply]

/-- Partition function of the reduced slab: `Z = ⟨w, T^{a+b+r+3} w⟩`. -/
theorem slab_Z_eq_transfer [NeZero N] (hN : 3 ≤ N) (a b r : ℕ) (β : ℝ) :
    wilsonZ β (slab4DTemporalFixed N hN (a + b + r + 3) (by omega))
        (prodHaarMeasure (slab4DTemporalFixed N hN (a + b + r + 3) (by omega)).E
          canonicalHaarSU2) =
      l2Inner (sliceHaar (spatialTorus3D N)) (bdryObs β)
        (((transferOp (spatialTorus3D N) β) ^ (a + b + r + 3)) (bdryObs β)) := by
  have h := slab_twoPoint_eq_transfer (N := N) hN a b r β 1 1
  simp only [BoundedMeasurableObs.coe_one, one_mul, one_mul_obs, transferOp_pow_pow] at h
  rw [show a + 1 + (b + 1 + (r + 1)) = a + b + r + 3 by omega] at h
  exact h

/-- One insertion `f` at slice `a + 1`:
    `∫ f(U_{a+1}) e^S = ⟨w, T^{a+1}(f · T^{b+r+2} w)⟩`. -/
theorem slab_onePoint_left_eq_transfer [NeZero N] (hN : 3 ≤ N) (a b r : ℕ) (β : ℝ)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N))) :
    ∫ U, f (pathOf hN (by omega : 1 ≤ a + b + r + 3) U ⟨a + 1, by omega⟩) *
        wilsonBoltzmann β (slab4DTemporalFixed N hN (a + b + r + 3) (by omega)) U
        ∂(prodHaarMeasure (slab4DTemporalFixed N hN (a + b + r + 3) (by omega)).E
          canonicalHaarSU2) =
      l2Inner (sliceHaar (spatialTorus3D N)) (bdryObs β)
        (((transferOp (spatialTorus3D N) β) ^ (a + 1))
          (f * ((transferOp (spatialTorus3D N) β) ^ (b + r + 2)) (bdryObs β))) := by
  have h := slab_twoPoint_eq_transfer (N := N) hN a b r β f 1
  simp only [BoundedMeasurableObs.coe_one, mul_one, one_mul_obs, transferOp_pow_pow] at h
  rw [show b + 1 + (r + 1) = b + r + 2 by omega] at h
  exact h

/-- One insertion `g` at slice `a + b + 2`:
    `∫ g(U_{a+b+2}) e^S = ⟨w, T^{a+b+2}(g · T^{r+1} w)⟩`. -/
theorem slab_onePoint_right_eq_transfer [NeZero N] (hN : 3 ≤ N) (a b r : ℕ) (β : ℝ)
    (g : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N))) :
    ∫ U, g (pathOf hN (by omega : 1 ≤ a + b + r + 3) U ⟨a + b + 2, by omega⟩) *
        wilsonBoltzmann β (slab4DTemporalFixed N hN (a + b + r + 3) (by omega)) U
        ∂(prodHaarMeasure (slab4DTemporalFixed N hN (a + b + r + 3) (by omega)).E
          canonicalHaarSU2) =
      l2Inner (sliceHaar (spatialTorus3D N)) (bdryObs β)
        (((transferOp (spatialTorus3D N) β) ^ (a + b + 2))
          (g * ((transferOp (spatialTorus3D N) β) ^ (r + 1)) (bdryObs β))) := by
  have h := slab_twoPoint_eq_transfer (N := N) hN a b r β 1 g
  simp only [BoundedMeasurableObs.coe_one, one_mul, one_mul_obs, transferOp_pow_pow] at h
  rw [show a + 1 + (b + 1) = a + b + 2 by omega] at h
  exact h

/-- **Covariance in matrix-element form.**  For the lifted observables at slices `a + 1` and
    `a + b + 2` of the reduced slab with `T = a + b + r + 3`,
      `Cov = (Z · M_{fg} − M_f · M_g) / Z²`. -/
theorem slab_cov_eq_transfer [NeZero N] (hN : 3 ≤ N) (a b r : ℕ) (β : ℝ)
    (f g : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N))) :
    wilsonCovCan β (slab4DTemporalFixed N hN (a + b + r + 3) (by omega))
        (liftSlice hN (a + b + r + 3) (by omega) ⟨a + 1, by omega⟩ f ∘
          embedSpatial N (a + b + r + 3))
        (liftSlice hN (a + b + r + 3) (by omega) ⟨a + b + 2, by omega⟩ g ∘
          embedSpatial N (a + b + r + 3)) =
      (l2Inner (sliceHaar (spatialTorus3D N)) (bdryObs β)
          (((transferOp (spatialTorus3D N) β) ^ (a + b + r + 3)) (bdryObs β)) *
        l2Inner (sliceHaar (spatialTorus3D N)) (bdryObs β)
          (((transferOp (spatialTorus3D N) β) ^ (a + 1))
            (f * ((transferOp (spatialTorus3D N) β) ^ (b + 1))
              (g * ((transferOp (spatialTorus3D N) β) ^ (r + 1)) (bdryObs β)))) -
        l2Inner (sliceHaar (spatialTorus3D N)) (bdryObs β)
            (((transferOp (spatialTorus3D N) β) ^ (a + 1))
              (f * ((transferOp (spatialTorus3D N) β) ^ (b + r + 2)) (bdryObs β))) *
          l2Inner (sliceHaar (spatialTorus3D N)) (bdryObs β)
            (((transferOp (spatialTorus3D N) β) ^ (a + b + 2))
              (g * ((transferOp (spatialTorus3D N) β) ^ (r + 1)) (bdryObs β)))) /
        (l2Inner (sliceHaar (spatialTorus3D N)) (bdryObs β)
          (((transferOp (spatialTorus3D N) β) ^ (a + b + r + 3)) (bdryObs β))) ^ 2 := by
  have hZpos : 0 < l2Inner (sliceHaar (spatialTorus3D N)) (bdryObs β)
      (((transferOp (spatialTorus3D N) β) ^ (a + b + r + 3)) (bdryObs β)) := by
    rw [← slab_Z_eq_transfer hN a b r β]
    exact wilsonZ_pos _ _ _
  unfold wilsonCovCan wilsonExpect
  simp only [Function.comp_apply, liftSlice_embed]
  rw [slab_Z_eq_transfer, slab_twoPoint_eq_transfer, slab_onePoint_left_eq_transfer,
    slab_onePoint_right_eq_transfer]
  field_simp

-- ============================================================================
-- Section 5: Volume-independent oscillation constants on the spatial slice
-- ============================================================================

/-- Global oscillation `sup_{U,V} |g U − g V|` of a spatial observable. -/
def sliceOsc {S : SpatialSlice} (g : SpatialConfig S → ℝ) : ℝ :=
  sSup (Set.range fun p : SpatialConfig S × SpatialConfig S => |g p.1 - g p.2|)

/-- Single-link oscillation `sup_{U,u,v} |f(U[e ↦ u]) − f(U[e ↦ v])|` of a spatial
    observable at the spatial link `e`. -/
def sliceLinkOsc {S : SpatialSlice} (f : SpatialConfig S → ℝ) (e : S.Edge) : ℝ :=
  sSup (Set.range fun p : SpatialConfig S × SU2Mat × SU2Mat =>
    |f (Function.update p.1 e p.2.1) - f (Function.update p.1 e p.2.2)|)

/-- The decay constant `C(f, g) = ¼ · osc(g) · Σ_e δ_e(f)`, computed on one spatial slice; it
    depends on `N`, `f`, `g` only. -/
def transferDecayConst {S : SpatialSlice} (f g : SpatialConfig S → ℝ) : ℝ :=
  (1 / 4) * sliceOsc g * ∑ e : S.Edge, sliceLinkOsc f e

lemma sliceOsc_bddAbove {S : SpatialSlice} (g : BoundedMeasurableObs (SpatialConfig S)) :
    BddAbove (Set.range fun p : SpatialConfig S × SpatialConfig S => |g p.1 - g p.2|) := by
  obtain ⟨M, hM⟩ := g.bounded'
  refine ⟨2 * M, ?_⟩
  rintro _ ⟨p, rfl⟩
  have h1 : |g p.1| ≤ M := hM p.1
  have h2 : |g p.2| ≤ M := hM p.2
  calc |g p.1 - g p.2| ≤ |g p.1| + |g p.2| := abs_sub _ _
    _ ≤ 2 * M := by linarith

lemma sliceLinkOsc_bddAbove {S : SpatialSlice} (f : BoundedMeasurableObs (SpatialConfig S))
    (e : S.Edge) :
    BddAbove (Set.range fun p : SpatialConfig S × SU2Mat × SU2Mat =>
      |f (Function.update p.1 e p.2.1) - f (Function.update p.1 e p.2.2)|) := by
  obtain ⟨M, hM⟩ := f.bounded'
  refine ⟨2 * M, ?_⟩
  rintro _ ⟨p, rfl⟩
  have h1 : |f (Function.update p.1 e p.2.1)| ≤ M := hM _
  have h2 : |f (Function.update p.1 e p.2.2)| ≤ M := hM _
  calc |f (Function.update p.1 e p.2.1) - f (Function.update p.1 e p.2.2)|
      ≤ |f (Function.update p.1 e p.2.1)| + |f (Function.update p.1 e p.2.2)| := abs_sub _ _
    _ ≤ 2 * M := by linarith

/-- The slab global oscillation of a lifted observable is at most its slice oscillation. -/
theorem globalOsc_liftSlice_le [NeZero N] (hN : 3 ≤ N) {T : ℕ} (hT : 1 ≤ T) (t : Fin (T + 1))
    (g : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N))) :
    globalOsc (liftSlice hN T hT t g ∘ embedSpatial N T) ≤
      sliceOsc (g : SpatialConfig _ → ℝ) := by
  unfold globalOsc
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨p, rfl⟩
  refine le_csSup (sliceOsc_bddAbove g) ⟨(pathOf hN hT p.1 t, pathOf hN hT p.2 t), ?_⟩
  simp only [Function.comp_apply, liftSlice_embed]

/-- The slab link oscillation of a lifted observable at a link of its slice is at most the
    slice link oscillation at the corresponding spatial link. -/
theorem linkOsc_liftSlice_le [NeZero N] (hN : 3 ≤ N) {T : ℕ} (hT : 1 ≤ T) (t : Fin (T + 1))
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N))) (x : Site3 N) (μ : Fin 3) :
    linkOsc (liftSlice hN T hT t f ∘ embedSpatial N T) (spatialLinkEquiv N T (x, t, μ)) ≤
      sliceLinkOsc (f : SpatialConfig _ → ℝ) (x, μ) := by
  unfold linkOsc
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨p, rfl⟩
  refine le_csSup (sliceLinkOsc_bddAbove f (x, μ))
    ⟨(pathOf hN hT p.1 t, su2PhysicalEquivSU2Mat p.2.1, su2PhysicalEquivSU2Mat p.2.2), ?_⟩
  have h1 := sliceCfg_update_slice hN hT p.1 x t μ p.2.1
  have h2 := sliceCfg_update_slice hN hT p.1 x t μ p.2.2
  simp only [Function.comp_apply, liftSlice_embed, pathOf]
  erw [h1, h2]

/-- Summed link oscillation over a slice is bounded by the slice constant. -/
theorem sum_linkOsc_liftSlice_le [NeZero N] (hN : 3 ≤ N) {T : ℕ} (hT : 1 ≤ T)
    (t : Fin (T + 1))
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N))) :
    ∑ j ∈ sliceLinks hN hT t, linkOsc (liftSlice hN T hT t f ∘ embedSpatial N T) j ≤
      ∑ e : (spatialTorus3D N).Edge, sliceLinkOsc (f : SpatialConfig _ → ℝ) e := by
  unfold sliceLinks
  rw [Finset.sum_image]
  · exact Finset.sum_le_sum fun xμ _ => linkOsc_liftSlice_le hN hT t f xμ.1 xμ.2
  · intro u _ v _ h
    have h' := (spatialLinkEquiv N T).injective h
    simp only [Prod.mk.injEq] at h'
    exact Prod.ext h'.1 h'.2.2

-- ============================================================================
-- Section 6: Headline — decay of normalized transfer-operator matrix elements
-- ============================================================================

/-- **Slab decay with the decay theorem's constant.**  For `N ≥ 3`, `0 < |β|`, `7|β| < 1`, and
    continuous spatially gauge-invariant `f, g`, the reduced-slab covariance of the lifted
    observables at slices `a + 1` and `a + b + 2` (with `T = a + b + r + 3`) satisfies
      `|Cov| ≤ C_slab · (7|β|)^(b+1)`,
    where
      `C_slab = ¼ · globalOsc(G ∘ embedSpatial) · Σ_{j ∈ A} linkOsc(F ∘ embedSpatial) j`
      with `A` the links of slice `a+1`
    is the constant of `wilson_4d_slab_gauge_invariant_unconditional_covariance_exp_decay`. -/
theorem slab_lifted_cov_pow_decay [NeZero N] (hN : 3 ≤ N) (β : ℝ) (hβ_pos : 0 < |β|)
    (hβ_lt : 7 * |β| < 1) (f g : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N)))
    (hf : Continuous f) (hg : Continuous g)
    (hf_inv : IsGaugeInvariantObs (spatialTorus3D N) f)
    (hg_inv : IsGaugeInvariantObs (spatialTorus3D N) g) (a b r : ℕ) :
    |wilsonCovCan β (slab4DTemporalFixed N hN (a + b + r + 3) (by omega))
        (liftSlice hN (a + b + r + 3) (by omega) ⟨a + 1, by omega⟩ f ∘
          embedSpatial N (a + b + r + 3))
        (liftSlice hN (a + b + r + 3) (by omega) ⟨a + b + 2, by omega⟩ g ∘
          embedSpatial N (a + b + r + 3))| ≤
      (1 / 4) *
        globalOsc (liftSlice hN (a + b + r + 3) (by omega) ⟨a + b + 2, by omega⟩ g ∘
          embedSpatial N (a + b + r + 3)) *
        (∑ j ∈ sliceLinks hN (by omega : 1 ≤ a + b + r + 3) ⟨a + 1, by omega⟩,
          linkOsc (liftSlice hN (a + b + r + 3) (by omega) ⟨a + 1, by omega⟩ f ∘
            embedSpatial N (a + b + r + 3)) j) *
        (7 * |β|) ^ (b + 1) := by
  have hT : 1 ≤ a + b + r + 3 := by omega
  set s : Fin (a + b + r + 3 + 1) := ⟨a + 1, by omega⟩ with hs
  set s' : Fin (a + b + r + 3 + 1) := ⟨a + b + 2, by omega⟩ with hs'
  have hFc := liftSlice_continuous hN (a + b + r + 3) hT s f hf
  have hGc := liftSlice_continuous hN (a + b + r + 3) hT s' g hg
  have hFi := liftSlice_gauge hN (a + b + r + 3) hT s f hf_inv
  have hGi := liftSlice_gauge hN (a + b + r + 3) hT s' g hg_inv
  obtain ⟨_, hdec⟩ := wilson_4d_slab_gauge_invariant_unconditional_covariance_exp_decay
    N hN (a + b + r + 3) hT β hβ_pos hβ_lt (sliceLinks hN hT s) (sliceLinks hN hT s')
    hFc hGc hFi hGi
    (fun j hj => liftSlice_embed_linkOsc_eq_zero hN hT s f j hj)
    (fun i hi U u => liftSlice_embed_update_of_ne hN hT s' g hi U u)
  rw [wilsonCovCan_slab4D_eq_temporalFixed β N hN _ hT hFc hGc hFi hGi] at hdec
  set ρ : ℝ := 7 * |β| with hρ
  have hρ_pos : 0 < ρ := by positivity
  set d := tempBlockDist N hN (a + b + r + 3) hT (sliceLinks hN hT s) (sliceLinks hN hT s')
  have hexp : Real.exp (-Real.log (1 / ρ) * (d : ℝ)) = ρ ^ d := by
    rw [one_div, Real.log_inv, neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hρ_pos]
  rw [hexp] at hdec
  have hd : b + 1 ≤ d :=
    le_tempBlockDist_sliceLinks hN hT s s' (b + 1) (by simp only [hs, hs']; omega)
  have hρd : ρ ^ d ≤ ρ ^ (b + 1) := pow_le_pow_of_le_one hρ_pos.le hβ_lt.le hd
  have hC : 0 ≤ (1 / 4) * globalOsc (liftSlice hN (a + b + r + 3) hT s' g ∘
        embedSpatial N (a + b + r + 3)) *
      (∑ j ∈ sliceLinks hN hT s,
        linkOsc (liftSlice hN (a + b + r + 3) hT s f ∘ embedSpatial N (a + b + r + 3)) j) := by
    have h1 := globalOsc_nonneg (hGc.comp (continuous_embedSpatial N (a + b + r + 3)))
    have h2 := Finset.sum_nonneg fun j (_ : j ∈ sliceLinks hN hT s) =>
      linkOsc_nonneg (hFc.comp (continuous_embedSpatial N (a + b + r + 3))) j
    positivity
  exact hdec.trans (mul_le_mul_of_nonneg_left hρd hC)

/-- **HEADLINE — decay of open-boundary transfer-operator matrix elements on the 3D spatial torus**
    (unnormalized form; dividing by `Z²` gives the normalized covariance).
    For `N ≥ 3`, `0 < |β|`, `7|β| < 1`, continuous spatially gauge-invariant bounded measurable
    `f, g` on `SpatialConfig (spatialTorus3D N)`, and all `a b r : ℕ`, write `T = transferOp`,
    `w = bdryObs β`, `⟨·,·⟩ = l2Inner (sliceHaar _)`, and
      `Z = ⟨w, T^{a+b+r+3} w⟩`,
      `M_fg = ⟨w, T^{a+1}(f · T^{b+1}(g · T^{r+1} w))⟩`,
      `M_f = ⟨w, T^{a+1}(f · T^{b+r+2} w)⟩`,  `M_g = ⟨w, T^{a+b+2}(g · T^{r+1} w)⟩`.
    Then
      `|Z · M_fg − M_f · M_g| ≤ Z² · C(f, g) · (7|β|)^(b+1)`,
    with `C(f, g) = transferDecayConst f g = ¼ · osc(g) · Σ_e δ_e(f)`, independent of
    `a, b, r`. -/
theorem transfer_matrix_element_pow_decay [NeZero N] (hN : 3 ≤ N) (β : ℝ) (hβ_pos : 0 < |β|)
    (hβ_lt : 7 * |β| < 1) (f g : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N)))
    (hf : Continuous f) (hg : Continuous g)
    (hf_inv : IsGaugeInvariantObs (spatialTorus3D N) f)
    (hg_inv : IsGaugeInvariantObs (spatialTorus3D N) g) (a b r : ℕ) :
    |l2Inner (sliceHaar (spatialTorus3D N)) (bdryObs β)
          (((transferOp (spatialTorus3D N) β) ^ (a + b + r + 3)) (bdryObs β)) *
        l2Inner (sliceHaar (spatialTorus3D N)) (bdryObs β)
          (((transferOp (spatialTorus3D N) β) ^ (a + 1))
            (f * ((transferOp (spatialTorus3D N) β) ^ (b + 1))
              (g * ((transferOp (spatialTorus3D N) β) ^ (r + 1)) (bdryObs β)))) -
      l2Inner (sliceHaar (spatialTorus3D N)) (bdryObs β)
          (((transferOp (spatialTorus3D N) β) ^ (a + 1))
            (f * ((transferOp (spatialTorus3D N) β) ^ (b + r + 2)) (bdryObs β))) *
        l2Inner (sliceHaar (spatialTorus3D N)) (bdryObs β)
          (((transferOp (spatialTorus3D N) β) ^ (a + b + 2))
            (g * ((transferOp (spatialTorus3D N) β) ^ (r + 1)) (bdryObs β)))| ≤
      (l2Inner (sliceHaar (spatialTorus3D N)) (bdryObs β)
          (((transferOp (spatialTorus3D N) β) ^ (a + b + r + 3)) (bdryObs β))) ^ 2 *
        transferDecayConst (f : SpatialConfig (spatialTorus3D N) → ℝ) g *
        (7 * |β|) ^ (b + 1) := by
  have hT : 1 ≤ a + b + r + 3 := by omega
  set s : Fin (a + b + r + 3 + 1) := ⟨a + 1, by omega⟩ with hs
  set s' : Fin (a + b + r + 3 + 1) := ⟨a + b + 2, by omega⟩ with hs'
  have hcov := slab_cov_eq_transfer hN a b r β f g
  have hdec := slab_lifted_cov_pow_decay hN β hβ_pos hβ_lt f g hf hg hf_inv hg_inv a b r
  rw [hcov] at hdec
  set Z := l2Inner (sliceHaar (spatialTorus3D N)) (bdryObs β)
    (((transferOp (spatialTorus3D N) β) ^ (a + b + r + 3)) (bdryObs β)) with hZ
  have hZpos : 0 < Z := by
    rw [hZ, ← slab_Z_eq_transfer hN a b r β]
    exact wilsonZ_pos _ _ _
  -- compare the slab constant with the slice constant
  have hFc := liftSlice_continuous hN (a + b + r + 3) hT s f hf
  have hGc := liftSlice_continuous hN (a + b + r + 3) hT s' g hg
  have hG0 := globalOsc_nonneg (hGc.comp (continuous_embedSpatial N (a + b + r + 3)))
  have hF0 := Finset.sum_nonneg fun j (_ : j ∈ sliceLinks hN hT s) =>
    linkOsc_nonneg (hFc.comp (continuous_embedSpatial N (a + b + r + 3))) j
  have hGle := globalOsc_liftSlice_le hN hT s' g
  have hFle := sum_linkOsc_liftSlice_le hN hT s f
  have hCle : (1 / 4) * globalOsc (liftSlice hN (a + b + r + 3) hT s' g ∘
        embedSpatial N (a + b + r + 3)) *
      (∑ j ∈ sliceLinks hN hT s,
        linkOsc (liftSlice hN (a + b + r + 3) hT s f ∘ embedSpatial N (a + b + r + 3)) j) ≤
      transferDecayConst (f : SpatialConfig (spatialTorus3D N) → ℝ) g := by
    unfold transferDecayConst
    have := mul_le_mul hGle hFle hF0 (hG0.trans hGle)
    linarith
  have hρ0 : 0 ≤ (7 * |β|) ^ (b + 1) := by positivity
  have hbound := hdec.trans (mul_le_mul_of_nonneg_right hCle hρ0)
  set X := Z * l2Inner (sliceHaar (spatialTorus3D N)) (bdryObs β)
          (((transferOp (spatialTorus3D N) β) ^ (a + 1))
            (f * ((transferOp (spatialTorus3D N) β) ^ (b + 1))
              (g * ((transferOp (spatialTorus3D N) β) ^ (r + 1)) (bdryObs β)))) -
      l2Inner (sliceHaar (spatialTorus3D N)) (bdryObs β)
          (((transferOp (spatialTorus3D N) β) ^ (a + 1))
            (f * ((transferOp (spatialTorus3D N) β) ^ (b + r + 2)) (bdryObs β))) *
        l2Inner (sliceHaar (spatialTorus3D N)) (bdryObs β)
          (((transferOp (spatialTorus3D N) β) ^ (a + b + 2))
            (g * ((transferOp (spatialTorus3D N) β) ^ (r + 1)) (bdryObs β))) with hX
  have hZ2 : 0 < Z ^ 2 := by positivity
  rw [abs_div, abs_of_pos hZ2, div_le_iff₀ hZ2] at hbound
  linarith

end

end MathIR.YM.SlabTransferDecay

#print axioms MathIR.YM.SlabTransferDecay.liftSlice_embed
#print axioms MathIR.YM.SlabTransferDecay.liftSlice_continuous
#print axioms MathIR.YM.SlabTransferDecay.liftSlice_gauge
#print axioms MathIR.YM.SlabTransferDecay.liftSlice_embed_linkOsc_eq_zero
#print axioms MathIR.YM.SlabTransferDecay.liftSlice_embed_update_of_ne
#print axioms MathIR.YM.SlabTransferDecay.le_tempBlockDist_sliceLinks
#print axioms MathIR.YM.SlabTransferDecay.slab_cov_eq_transfer
#print axioms MathIR.YM.SlabTransferDecay.slab_lifted_cov_pow_decay
#print axioms MathIR.YM.SlabTransferDecay.transfer_matrix_element_pow_decay
