import MathIR.YM.SU2WilsonCubeDeficitSchedule
import MathIR.YM.SU2WilsonBoxCubeDeficitDivergenceBridge
import MathIR.YM.WilsonCubeMomentSurface
import MathIR.YM.SU2WilsonCubeLocalCancellation

/-! Canonical thermodynamic bulk subtraction and its dyadic tail for the
probability-Haar Wilson partition. -/
set_option autoImplicit false
noncomputable section

open Filter MeasureTheory
open scoped Topology
open MathIR.YM.SU2WilsonBoxPurity MathIR.YM.SU2WilsonRectangularAllLinks
open MathIR.YM.SU2PeriodicTorus4D MathIR.YM.SU2WilsonFreeEnergy MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2PeriodicTorus4DFreeEnergyAndConditionalGap
open MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq
open MathIR.YM.SU2WilsonBoxCouplingSensitivity (defectLogZ)

namespace MathIR.YM.WilsonThermodynamicSubtraction

private theorem density_nonneg {L : ℕ} (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ cubePressureDensity L β := by
  unfold cubePressureDensity
  apply div_nonneg _ (by positivity)
  unfold partition
  rw [dif_pos (show ∀ i, 2 ≤ cube L i from fun _ => hL)]
  simp only [cube, boxWilsonZ]
  let Λ := periodicTorus4D L L L L hL hL hL hL
  let μ := prodHaarMeasure Λ.E canonicalHaarSU2
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_prodHaarMeasure _ _
  exact wilson_logZ_ge_zero_of_nonneg hβ Λ μ (by
    apply integral_totalPlaq_canonicalHaar_eq_zero
    intro p
    have hinj : Function.Injective (Λ.plaqEdges p) :=
      (torusEdgeEquiv L L L L).injective.comp (torusPlaqEdge_injective hL hL hL hL ((torusPlaqEquiv L L L L).symm p))
    exact ⟨Λ.plaqEdges p 0, Or.inl ⟨rfl,hinj.ne (by decide),hinj.ne (by decide),hinj.ne (by decide)⟩⟩)

/-- The interacting infinite-volume log partition per site. -/
def bulkPressure (β : ℝ) : ℝ :=
  ⨅ n : ℕ, cubePressureDensity (n+2) β

theorem pressure_tendsto {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun L : ℕ => cubePressureDensity L β) atTop (𝓝 (bulkPressure β)) := by
  apply (tendsto_add_atTop_iff_nat 2).mp
  exact tendsto_atTop_ciInf
    (fun m n hm => cubePressureDensity_antitone (by omega) (by omega) hβ)
    ⟨0, fun _ ⟨i, hi⟩ => hi ▸ density_nonneg (by omega) hβ⟩

private theorem pressure_le {L : ℕ} (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) :
    bulkPressure β ≤ cubePressureDensity L β := by
  apply le_of_tendsto (pressure_tendsto hβ)
  filter_upwards [eventually_ge_atTop L] with M hm
  exact cubePressureDensity_antitone hL hm hβ

/-- The extensive subtraction in the plaquette-defect convention. -/
def defectBulk (β : ℝ) : ℝ := bulkPressure β - 6*β

/-- Finite-volume excess with the full interacting bulk removed. -/
def excess (L : ℕ) (β : ℝ) : ℝ :=
  defectLogZ L β - (L : ℝ)^4 * defectBulk β

theorem excess_eq_pressure (L : ℕ) (hL : 2 ≤ L) (β : ℝ) :
    excess L β = (L : ℝ)^4 * (cubePressureDensity L β - bulkPressure β) := by
  unfold excess defectLogZ defectBulk cubePressureDensity
  have h : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  field_simp
  ring

theorem deficit_eq_excess (L : ℕ) (β : ℝ) :
    cubeDeficit L β = 16 * excess L β - excess (2*L) β := by
  change 16 * Real.log (partition (cube L) β) -
    Real.log (partition (cube (2*L)) β) = _
  unfold excess defectLogZ
  push_cast
  ring

private theorem pressure_step {L : ℕ} (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) :
    cubePressureDensity L β - cubePressureDensity (2*L) β ≤ 96*β/L := by
  have h : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hs := WilsonCubeMomentSurface.cubeDeficit_le_surface hL hβ
  change 16 * Real.log (partition (cube L) β) -
    Real.log (partition (cube (2*L)) β) ≤ _ at hs
  unfold cubePressureDensity
  push_cast
  rw [show (2*(L:ℝ))^4 = 16*(L:ℝ)^4 by ring]
  rw [show Real.log (partition (cube L) β) / (L:ℝ)^4 -
      Real.log (partition (cube (2*L)) β) / (16*(L:ℝ)^4) =
      (16*Real.log (partition (cube L) β) - Real.log (partition (cube (2*L)) β)) /
        (16*(L:ℝ)^4) by field_simp]
  refine (div_le_div_of_nonneg_right hs (by positivity)).trans_eq ?_
  field_simp
  ring

private theorem partial_bound {L : ℕ} (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    cubePressureDensity L β - cubePressureDensity (2^n*L) β +
      192*β/((2:ℝ)^n*L) ≤ 192*β/L := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh : 2 ≤ 2^n * L := hL.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have hs := pressure_step hh hβ
    have eq : 2 * (2^n * L) = 2^(n+1) * L := by rw [pow_succ]; ring
    rw [eq] at hs
    push_cast at hs
    have he : (192:ℝ)*β/(2^(n+1)*L) = 96*β/(2^n*L) := by
      rw [pow_succ, show (2:ℝ)^n*2*L = 2*(2^n*L) by ring, ← div_div]
      ring
    rw [he]
    rw [show 192*β/((2:ℝ)^n*L) = 2*(96*β/(2^n*L)) by ring] at ih
    linarith only [hs, ih]

private theorem dyadic_tendsto {L : ℕ} (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun n : ℕ => cubePressureDensity (2^n*L) β) atTop (𝓝 (bulkPressure β)) :=
  (pressure_tendsto hβ).comp
    (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right (2^n) (by omega))
      (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)))

/-- The full pressure subtraction leaves at most a surface-order excess. -/
theorem excess_bounds {L : ℕ} (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ excess L β ∧ excess L β ≤ 192 * β * (L:ℝ)^3 := by
  rw [excess_eq_pressure L hL]
  constructor
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr (pressure_le hL hβ))
  · have h : cubePressureDensity L β - bulkPressure β ≤ 192*β/L :=
      le_of_tendsto ((tendsto_const_nhds (x := cubePressureDensity L β)).sub (dyadic_tendsto hL hβ))
      (Filter.Eventually.of_forall fun n =>
        (le_add_of_nonneg_right (show 0 ≤ 192*β/((2:ℝ)^n*L) by positivity)).trans
          (partial_bound hL hβ n))
    have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (L:ℝ)^4)).trans_eq ?_
    field_simp

/-- Exact reconstruction from finitely many doubled contrasts and an explicit
remainder. Each term uses the same bare coupling. -/
theorem excess_eq_dyadic_sum (L n : ℕ) (β : ℝ) :
    excess L β = (∑ k ∈ Finset.range n, cubeDeficit (2^k*L) β / (16:ℝ)^(k+1)) +
      excess (2^n*L) β / (16:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h := deficit_eq_excess (2^n*L) β
    rw [show 2 * (2^n*L) = 2^(n+1)*L by rw [pow_succ]; ring] at h
    rw [h]
    simp only [pow_succ (16:ℝ) n]
    field_simp
    ring

theorem dyadic_tail_bounds {L : ℕ} (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    let t := excess L β - ∑ k ∈ Finset.range n, cubeDeficit (2^k*L) β / (16:ℝ)^(k+1)
    0 ≤ t ∧ t ≤ 192*β*(L:ℝ)^3/(2:ℝ)^n := by
  dsimp only
  rw [excess_eq_dyadic_sum L n β, add_sub_cancel_left]
  have h := excess_bounds (hL.trans (Nat.le_mul_of_pos_left L (by positivity : 0 < 2^n))) hβ
  refine ⟨div_nonneg h.1 (by positivity), (div_le_div_of_nonneg_right h.2 (by positivity)).trans_eq ?_⟩
  push_cast
  rw [mul_pow, ← pow_mul, Nat.mul_comm n 3, pow_mul, show (2:ℝ)^3 = 8 by norm_num,
    show (16:ℝ) = 8*2 by norm_num, mul_pow]
  have h8 : (8:ℝ)^n ≠ 0 := by positivity
  field_simp

open MathIR.YM.SU2WilsonCubeLocalCancellation
open MathIR.YM.SU2WeylCharacter (wilsonCharCoeff)

/-- The bulk pressure still present after stripping the one-plaquette scalar. -/
def interactingBulk (β : ℝ) : ℝ :=
  bulkPressure β - 6*Real.log (wilsonCharCoeff β 0)

theorem activityLog_eq_bulk_add_excess (L : ℕ) [NeZero L] (hL : 2 ≤ L) (β : ℝ) :
    activityLog L β = (L:ℝ)^4 * interactingBulk β + excess L β := by
  unfold excess defectBulk interactingBulk
  rw [defectLogZ_eq_vacuum_add_activity L hL, plaquetteVacuum]
  ring

theorem interactingBulk_lower {β : ℝ} (hβ : 1 ≤ β) :
    (9/2)*Real.log β - rootEntropyConstant ≤ interactingBulk β := by
  have ht := (pressure_tendsto (show 0 ≤ β by linarith)).sub_const
    (6*Real.log (wilsonCharCoeff β 0))
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop (2:ℕ)] with L hL
  letI : NeZero L := ⟨by omega⟩
  have hpos : 0 < (L:ℝ)^4 := pow_pos (by exact_mod_cast (show 0 < L by omega)) _
  have h := (div_le_div_of_nonneg_right (activityLog_density_lower L hL hβ).le hpos.le)
  rw [activityLog_eq_bulk_add_excess L hL, excess_eq_pressure L hL] at h
  change (9/2)*Real.log β - rootEntropyConstant ≤
    cubePressureDensity L β - 6*Real.log (wilsonCharCoeff β 0)
  unfold interactingBulk at h
  rw [mul_div_cancel_left₀ _ hpos.ne', ← mul_add, mul_div_cancel_left₀ _ hpos.ne'] at h
  linarith only [h]

open MathIR.YM.SU2WilsonBoxCouplingSensitivity
open MathIR.YM.SU2WilsonBoxCubeDeficitDivergence

def flatCost : ℝ := 12 + 3 * Real.log (64 * Real.pi * Real.sqrt 2)

private theorem defect_limit {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun L : ℕ => defectLogZ L β / (L:ℝ)^4) atTop (𝓝 (defectBulk β)) := by
  apply ((pressure_tendsto hβ).sub_const (6*β)).congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with L hL
  have h : (L:ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  change cubePressureDensity L β - 6*β = _
  unfold cubePressureDensity defectLogZ
  field_simp

/-- Matching infinite-volume logarithmic coefficients from flat holonomies
and Haar peeling. The three missing peeled links contribute zero density. -/
theorem defectBulk_window {β : ℝ} (hβ : 1 ≤ β) :
    -flatCost ≤ defectBulk β + 9/2 * Real.log β ∧
    defectBulk β + 9/2 * Real.log β ≤ 3 * Real.log (8/Real.pi) := by
  have hb : 0 < β := by linarith
  have ht := defect_limit hb.le
  constructor
  · rw [← sub_le_iff_le_add]
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop (2:ℕ)] with L hL
    have h := periodicTorus4D_neg_log_smallFieldZ_flatHolonomy_le L L L L hL hL hL hL hβ
    dsimp only at h
    rw [← defectLogZ_eq L hL β] at h
    push_cast at h
    rw [show (L:ℝ)*L*L*L = (L:ℝ)^4 by ring] at h
    rw [show -(1/(L:ℝ)^4) * defectLogZ L β = -(defectLogZ L β / (L:ℝ)^4) by ring] at h
    unfold flatCost
    linarith only [h]
  · let c := Real.log (8/Real.pi) - 3/2 * Real.log β
    have h0 : Tendsto (fun L : ℕ => 3*c / (L:ℝ)^4) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (show 4 ≠ 0 by decide)).comp tendsto_natCast_atTop_atTop)
    suffices hh : defectBulk β ≤ 3*c - 0 by unfold c at hh; linarith
    apply le_of_tendsto_of_tendsto ht (tendsto_const_nhds.sub h0)
    filter_upwards [eventually_ge_atTop (2:ℕ)] with L hL
    let Λ := periodicTorus4D L L L L hL hL hL hL
    let μ := prodHaarMeasure Λ.E canonicalHaarSU2
    haveI : IsProbabilityMeasure μ := isProbabilityMeasure_prodHaarMeasure _ _
    have h := Real.log_le_log (smallFieldZ_pos β Λ μ) (periodicTorus4D_smallFieldZ_le L hL hb)
    have hn : 3 ≤ 3 * (L * L * L * L) := by
      have : 0 < L * L * L * L := by positivity
      omega
    rw [Real.log_pow, Nat.cast_sub hn, ← div_div, Real.log_div (by positivity) (by positivity),
      Real.log_mul hb.ne' (Real.sqrt_pos.2 hb).ne', Real.log_sqrt hb.le] at h
    push_cast at h
    rw [defectLogZ_eq L hL β, div_le_iff₀ (show (0:ℝ) < (L:ℝ)^4 by positivity)]
    rw [sub_mul, div_mul_cancel₀ _ (by positivity)]
    unfold c
    linarith only [h]

private theorem bulk_secant {β γ : ℝ} (hb : 0 < β) (hg : β ≤ γ) :
    β * (defectBulk β - defectBulk γ) ≤
      2 * (γ - β) * (defectBulk (β/2) - defectBulk β) := by
  have t := defect_limit hb.le
  apply le_of_tendsto_of_tendsto ((t.sub (defect_limit (hb.le.trans hg))).const_mul β)
    (((defect_limit (half_pos hb).le).sub t).const_mul (2*(γ-β)))
  filter_upwards [eventually_ge_atTop (2:ℕ)] with L hL
  let Λ := periodicTorus4D L L L L hL hL hL hL
  let μ := prodHaarMeasure Λ.E canonicalHaarSU2
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_prodHaarMeasure _ _
  have hz (b : ℝ) : partition (cube L) b = wilsonZ b Λ μ := by
    unfold partition
    rw [dif_pos (show ∀ i, 2 ≤ cube L i from fun _ => hL)]
    rfl
  have hd : 0 < 2*γ-β := by linarith
  have hs := (wilson_logZ_convexOn Λ μ).2 (Set.mem_univ (β/2)) (Set.mem_univ γ)
    (div_nonneg (show 0 ≤ 2*(γ-β) by linarith) hd.le) (div_nonneg hb.le hd.le)
    (by field_simp; ring)
  simp only [smul_eq_mul] at hs
  rw [show 2*(γ-β)/(2*γ-β)*(β/2) + β/(2*γ-β)*γ = β by field_simp; ring] at hs
  field_simp at hs
  unfold defectLogZ
  simp only [hz]
  have hp : (0:ℝ) < L := by positivity
  field_simp
  linarith only [hs]

/-- Explicit weak-coupling response constant. -/
def responseCost : ℝ := 2 * (3 * Real.log (8/Real.pi) + flatCost + 9/2 * Real.log 2)

/-- Both sides scale with the relative coupling shift for comparable couplings. -/
theorem defectBulk_response {β γ : ℝ} (hb : 2 ≤ β) (hg : β ≤ γ) :
    6 / (4*γ+1) * (γ-β) ≤ defectBulk β - defectBulk γ ∧
    defectBulk β - defectBulk γ ≤ responseCost * (γ-β) / β := by
  have hp : 0 < β := by linarith
  constructor
  · apply ge_of_tendsto ((defect_limit hp.le).sub (defect_limit (hp.le.trans hg)))
    filter_upwards [eventually_ge_atTop (2:ℕ)] with L hL
    rw [← sub_div, le_div_iff₀ (show (0:ℝ) < (L:ℝ)^4 by positivity)]
    rw [show 6 / (4*γ+1) * (γ-β) * (L:ℝ)^4 =
      6 * (L:ℝ)^4 / (4*γ+1) * (γ-β) by ring]
    exact defectLogZ_coupling_decrease hL hp.le hg
  · have h := (defectBulk_window (show 1 ≤ β by linarith)).1
    have hh : defectBulk (β/2) + 9/2 * Real.log (β/2) ≤ 3 * Real.log (8/Real.pi) := by
      exact (defectBulk_window (show 1 ≤ β/2 by linarith)).2
    rw [Real.log_div hp.ne' (by norm_num)] at hh
    have hw : 2*(defectBulk (β/2) - defectBulk β) ≤ responseCost := by
      unfold responseCost
      linarith only [h, hh]
    rw [le_div_iff₀ hp]
    linarith only [bulk_secant hp hg, mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hg)]

/-- Remainder when removing only the finite-size excess contrast from the
two-period bare log partition. -/
def bulkRemainder (L : ℕ) (β γ : ℝ) : ℝ :=
  (16 * defectLogZ L β - defectLogZ (2*L) γ) -
    (16 * excess L β - excess (2*L) γ)

theorem bulkRemainder_eq (L : ℕ) (β γ : ℝ) :
    bulkRemainder L β γ = 16 * (L:ℝ)^4 * (defectBulk β - defectBulk γ) := by
  unfold bulkRemainder excess
  push_cast
  ring

/-- Per physical volume, the bulk mismatch charges the relative shift
at inverse fourth power of mesh. This does not bound the excess contrast. -/
theorem physical_response {L : ℕ} (hL : 2 ≤ L) {a β γ : ℝ}
    (ha : 0 < a) (hb : 2 ≤ β) (hg : β ≤ γ) :
    (16 / a^4) * (6 / (4*γ+1) * (γ-β)) ≤ bulkRemainder L β γ / (a*L)^4 ∧
    bulkRemainder L β γ / (a*L)^4 ≤ (16 / a^4) * (responseCost * (γ-β) / β) := by
  have hp : 0 < (L:ℝ) := by positivity
  rw [bulkRemainder_eq, show 16 * (L:ℝ)^4 * (defectBulk β - defectBulk γ) / (a*L)^4 =
    (16/a^4) * (defectBulk β - defectBulk γ) by field_simp]
  obtain ⟨hl, hu⟩ := defectBulk_response hb hg
  exact ⟨mul_le_mul_of_nonneg_left hl (by positivity), mul_le_mul_of_nonneg_left hu (by positivity)⟩

/-- Total expected plaquette defect in the probability-Haar Wilson cube. -/
def thermalDefect (L : ℕ) (b : ℝ) : ℝ :=
  if h : 2 ≤ L then
    let Λ := periodicTorus4D L L L L h h h h
    6*(L:ℝ)^4 - wilsonExpect b Λ (prodHaarMeasure Λ.E canonicalHaarSU2) (totalPlaq Λ)
  else 0

private theorem thermal_spec {L : ℕ} (h : 2 ≤ L) :
    Continuous (thermalDefect L) ∧ Antitone (thermalDefect L) ∧
    ∀ b, HasDerivAt (defectLogZ L) (-thermalDefect L b) b := by
  let Λ := periodicTorus4D L L L L h h h h
  let μ := prodHaarMeasure Λ.E canonicalHaarSU2
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_prodHaarMeasure _ _
  have he : thermalDefect L = fun b => 6*(L:ℝ)^4 - wilsonExpect b Λ μ (totalPlaq Λ) := by
    funext b
    rw [thermalDefect, dif_pos h]
  rw [he]
  refine ⟨continuous_const.sub (continuous_iff_continuousAt.mpr fun b =>
    (wilson_expect_totalPlaq_hasDerivAt b Λ μ).continuousAt),
    fun _ _ hab => sub_le_sub_left (wilson_avg_plaquette_monotone Λ μ hab) _, ?_⟩
  intro b
  have hz : defectLogZ L = fun s => Real.log (wilsonZ s Λ μ) - 6*(L:ℝ)^4*s := by
    funext s
    unfold defectLogZ partition
    rw [dif_pos (show ∀ i, 2 ≤ cube L i from fun _ => h)]
    rfl
  rw [hz, neg_sub]
  simpa only [id, mul_one] using! (wilson_logZ_hasDerivAt b Λ μ).sub
    ((hasDerivAt_id b).const_mul (6*(L:ℝ)^4))

/-- Integrated change due solely to tuning the doubled period separately. -/
def tuning (L : ℕ) (b c : ℝ) : ℝ :=
  ∫ s in b..c, thermalDefect (2*L) s

theorem tuning_eq {L : ℕ} (hL : 2 ≤ L) (b c : ℝ) :
    tuning L b c = defectLogZ (2*L) b - defectLogZ (2*L) c := by
  obtain ⟨hc, _, hd⟩ := thermal_spec (L := 2*L) (by omega)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := b) (b := c) (fun x _ => hd x) (hc.neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg] at hi
  unfold tuning
  linarith

private theorem tuning_forward {L : ℕ} (hL : 2 ≤ L) {b c : ℝ} (h : b ≤ c) :
    (c-b)*thermalDefect (2*L) c ≤ tuning L b c ∧
    tuning L b c ≤ (c-b)*thermalDefect (2*L) b := by
  obtain ⟨hc, hm, _⟩ := thermal_spec (L := 2*L) (by omega)
  have hi := hc.intervalIntegrable b c (μ := volume)
  constructor
  · simpa only [intervalIntegral.integral_const, smul_eq_mul, tuning] using
      intervalIntegral.integral_mono_on h intervalIntegrable_const hi (fun x hx => hm hx.2)
  · simpa only [intervalIntegral.integral_const, smul_eq_mul, tuning] using
      intervalIntegral.integral_mono_on h hi intervalIntegrable_const (fun x hx => hm hx.1)

/-- The same endpoint ordering bounds both signs of the coupling mismatch. -/
theorem tuning_bounds {L : ℕ} (hL : 2 ≤ L) (b c : ℝ) :
    (c-b)*thermalDefect (2*L) c ≤ tuning L b c ∧
    tuning L b c ≤ (c-b)*thermalDefect (2*L) b := by
  rcases le_total b c with h|h
  · exact tuning_forward hL h
  obtain ⟨hl, hu⟩ := tuning_forward hL h
  rw [tuning_eq hL] at hl hu ⊢
  constructor <;> linarith

/-- Signed derivative along the straight coupling path from zero to b.
The extensive plaquette constants cancel between the two periods. -/
def pairedScore (L : ℕ) (b t : ℝ) : ℝ :=
  (thermalDefect (2*L) (t*b) - 16*thermalDefect L (t*b)) * b

private theorem score_spec {L : ℕ} (hL : 2 ≤ L) (b : ℝ) :
    Continuous (pairedScore L b) ∧
    ∀ t, HasDerivAt (fun s => cubeDeficit L (s*b)) (pairedScore L b t) t := by
  obtain ⟨hc, _, hd⟩ := thermal_spec hL
  obtain ⟨hc', _, hd'⟩ := thermal_spec (L := 2*L) (by omega)
  have he : cubeDeficit L = fun x => 16*defectLogZ L x - defectLogZ (2*L) x := by
    funext x
    rw [deficit_eq_excess]
    unfold excess
    push_cast
    ring
  have ht : Continuous (fun t : ℝ => t*b) := continuous_id.mul continuous_const
  refine ⟨((hc'.comp ht).sub (continuous_const.mul (hc.comp ht))).mul continuous_const, ?_⟩
  intro t
  rw [he]
  have h := (((hd (t*b)).const_mul 16).sub (hd' (t*b))).comp t
    ((hasDerivAt_id' t).mul_const b)
  rw [pairedScore, show thermalDefect (2*L) (t*b) - 16*thermalDefect L (t*b) =
    16 * -thermalDefect L (t*b) - -thermalDefect (2*L) (t*b) by ring]
  simpa only [Function.comp_def, one_mul] using! h

/-- Common-coupling change between the two cutoffs, kept inside one integral. -/
def scoreStep (L M : ℕ) (b d : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, pairedScore M d t - pairedScore L b t

theorem scoreStep_eq {L M : ℕ} (hL : 2 ≤ L) (hM : 2 ≤ M) (b d : ℝ) :
    scoreStep L M b d = cubeDeficit M d - cubeDeficit L b := by
  obtain ⟨hc, hd⟩ := score_spec hL b
  obtain ⟨hc', hd'⟩ := score_spec hM d
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun x _ => (hd' x).sub (hd x))
      ((hc'.sub hc).intervalIntegrable _ _)
  simpa only [Pi.sub_apply, one_mul, zero_mul, SU2WilsonCubeDeficitSchedule.cubeDeficit_zero hL,
    SU2WilsonCubeDeficitSchedule.cubeDeficit_zero hM, sub_zero, scoreStep] using! hi

/-- Paired finite-size excess for the actual two couplings. -/
def pairedExcess (L : ℕ) (b c : ℝ) : ℝ :=
  16 * excess L b - excess (2*L) c

theorem pairedExcess_add_bulk {L : ℕ} (hL : 2 ≤ L) (b c : ℝ) :
    pairedExcess L b c + bulkRemainder L b c =
      cubeDeficit L b + tuning L b c := by
  rw [tuning_eq hL, deficit_eq_excess]
  unfold pairedExcess bulkRemainder excess
  push_cast
  ring

/-- Signed one-step identity. The sides may be any two admissible cutoffs,
including successive denominators times the same physical period. -/
theorem pairedExcess_step {L M : ℕ} (hL : 2 ≤ L) (hM : 2 ≤ M) (b c d e : ℝ) :
    pairedExcess M d e - pairedExcess L b c =
      scoreStep L M b d + (tuning M d e - tuning L b c) -
        (bulkRemainder M d e - bulkRemainder L b c) := by
  rw [scoreStep_eq hL hM]
  linarith only [pairedExcess_add_bulk hM d e, pairedExcess_add_bulk hL b c]

/-- Endpoint bounds on the bare contrast increment with both periods
tuned independently. No ordering assumption across periods or cutoffs. -/
theorem bare_step_bounds {L M : ℕ} (hL : 2 ≤ L) (hM : 2 ≤ M) (b c d e : ℝ) :
    let Δ := (16 * defectLogZ M d - defectLogZ (2*M) e) -
      (16 * defectLogZ L b - defectLogZ (2*L) c)
    scoreStep L M b d + (e-d)*thermalDefect (2*M) e - (c-b)*thermalDefect (2*L) b ≤ Δ ∧
    Δ ≤ scoreStep L M b d + (e-d)*thermalDefect (2*M) d - (c-b)*thermalDefect (2*L) c := by
  intro Δ
  have hs := pairedExcess_step hL hM b c d e
  unfold bulkRemainder pairedExcess at hs
  obtain ⟨hl, hu⟩ := tuning_bounds hL b c
  obtain ⟨hl', hu'⟩ := tuning_bounds hM d e
  unfold Δ
  constructor <;> linarith only [hs, hl, hu, hl', hu']

#check @tuning_eq
#check @tuning_bounds
#check @scoreStep_eq
#check @pairedExcess_add_bulk
#check @pairedExcess_step
#check @bare_step_bounds
#print axioms bare_step_bounds
#check @bulkRemainder_eq
#check @physical_response
#print axioms physical_response
#check @defectBulk_window
#check @defectBulk_response
#print axioms defectBulk_response
#check @pressure_tendsto
#check @excess_bounds
#check @dyadic_tail_bounds
#check @interactingBulk_lower
#print axioms interactingBulk_lower
#print axioms dyadic_tail_bounds
end MathIR.YM.WilsonThermodynamicSubtraction
