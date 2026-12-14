import MathIR.YM.WilsonThermodynamicSubtraction
import NovemberBridge.HistoryLevelZeroContrast
import NovemberBridge.WilsonCubeSeedCoupling
import NovemberBridge.HistoryCouplingSpread
import MathIR.YM.DoublingDefectComparison

/-! # (S2) The cutoff-uniform free-energy comparison, as a reduction

Sub-obligation (S2) of `YM-November-cube-seed-on-matched-run`: on one fixed physical box the
cube deficit `D(L, β) = 16 log Z(L, β) − log Z(2L, β)` seen at a fine cutoff `N` stays within a
uniformly small error of the deficit seen at a reference cutoff `K₀`. This module proves what
(S2) reduces to on the vendor's represented histories, and how (S1)+(S2) feed the sharp
cube-seed consumer. It proves neither (S1) nor (S2).

**Attribution.** The (S1)/(S2) reference-cutoff structure (a seed at a fixed reference cutoff,
plus a cutoff-uniform comparison on one fixed physical box) is that of OpenAI, *The canonical massive continuum limit of the two-dimensional O(3) model* (2026-10-04), Prop. 8.1. The extensive
vacuum-energy subtraction is standard in Bałaban's effective actions and in
Gawędzki–Kupiainen. The lemmas below are the 4D wiring of that structure, not a new method.

* `bare_contrast_eq_cubeDeficit`: the native bare partition contrast at one coupling is the
  MathIR cube deficit.
* `contrast_eq_cubeDeficit_of_sameCoupling`: when the doubled periods `p`, `q` have the same
  bare coupling at cutoff `N`, the level-zero contrast *is* the cube deficit, with no width
  term. Under the vendor's per-period shooting (`Selected.reaches`) the couplings need not
  agree, and the existing `coupling_width_le_of_bracketed_cube_seed` shows that a small contrast
  then forces the spread below `(4β+1)/(2880000 L⁴)`.
* `cubeDeficit_sub_eq_split`: the exact two-cutoff decomposition. With same couplings at both
  cutoffs, `D_N − D_K` is `16 |sites₀(p)|` times the change in the level-zero vacuum mismatch,
  plus the change in the residual contrast. Both cutoffs land on the *same* level-zero torus
  (`side 0 p = period p`), so the residual densities are directly comparable.
* `cubeDeficit_eq_split_level`, `vacuum_residual_step`: the same split at every RG level
  `m ≤ N`; one blocking step only moves free energy between the vacuum mismatch and the
  residual contrast.
* `abs_cubeDeficit_sub_le_of_local_vacuum`: (S2) from three named UV hypotheses: same bare
  coupling on the doubled pair, equal level-zero vacuum constants on the pair, and an endpoint
  comparison of the residual partition functions with error `C |sites₀| δ`.
* `abs_cubeDeficit_sub_le_of_vacuum_cauchy`: the same with the vacuum equality weakened to a
  bound on the change of the vacuum mismatch between the cutoffs.
* `residualComparison_of_geometric_steps`: the endpoint comparison from a geometric
  per-cutoff-step bound (steps in the cutoff `N`, not the RG level).
* `vacuum_mismatch_change_le`: conversely, (S2) together with the endpoint comparison forces
  the vacuum mismatch to be Cauchy at scale `1/|sites₀|`. The vacuum hypothesis cannot simply
  be dropped from the reduction.
* `cubeSeed_of_reference_and_comparison`: (S1) at a reference cutoff plus (S2) give the exact
  seed hypothesis of `matched_massGap_of_cubeSeed_sharp'`, for any physical side `m`.
* `matched_massGap_of_reference_and_comparison`: the resulting `HasMassGap (log 2 / m)`.
* `matched_massGap_of_history_comparison`: the same, with (S2) discharged by the three
  hypotheses on the family's own selected history. `Selected.reaches` is kept (it comes from
  `F.room.cutoff.wilson`); period independence `hPI` is an extra hypothesis on top of it. The
  hypotheses together already give a gap-strength deficit (`≤ 1/200` on one fixed box at every
  `N ≥ K₀`): `C`, `δ` are single numbers, and neither `δ_K → 0` nor uniformity in the box is
  used.

scope: "exploratory_research". verification_level: 2 (audited: false,
bridge_status: "unassessed"). classification: reduction (conditional).

what_it_does_not_establish:
- Does NOT prove (S1), the reference-cutoff seed. That is a quantitative confinement-type
  lattice estimate at one weak coupling and remains open.
- Does NOT prove any of the three UV hypotheses. The pinned premise supplies none of them: it
  shoots the bare coupling per period (`Selected.reaches`), leaves the vacuum constant free
  (`lawful_data_do_not_bound_contrast`), and contains no comparison between cutoffs.
- Does NOT instantiate the published run.
-/

set_option autoImplicit false
noncomputable section

namespace NovemberBridge.HistoryFreeEnergyComparison

open Filter MeasureTheory YangMills YM.RG YM.Lattice
open MathIR.YM.SU2WilsonBoxPurity
open NovemberBridge.HistoryLevelZeroContrast

/-! ### Same coupling: the contrast is the cube deficit -/

private theorem defectLogZ_eq_bare_partition'
    (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ) :
    MathIR.YM.SU2WilsonBoxCouplingSensitivity.defectLogZ l.val β =
      Real.log (YM.Wilson.partition NovSUtwo l β) := by
  letI : NeZero l.val := ⟨l.ne_zero⟩
  have h₂ : 2 ≤ l.val := by omega
  have hs (i : Fin 4) : 2 ≤ cube l.val i := h₂
  have hz : partition (cube l.val) β = MathIR.YM.CanonicalSU2Wilson.wilsonZ l.val hl β := by
    rw [partition, dif_pos hs]
    change MathIR.YM.SU2WilsonRectangularAllLinks.boxWilsonZ
      l.val l.val l.val l.val h₂ h₂ h₂ h₂ β = _
    unfold MathIR.YM.SU2WilsonRectangularAllLinks.boxWilsonZ
    rw [MathIR.YM.SU2WilsonRectangularAllLinks.box_partition_eq h₂ h₂ h₂ h₂,
      wilsonZ_eq_full4DPeriodicWilsonPartition l hl β]
    rfl
  have hp := (partition_pos hs β).ne'
  rw [MathIR.YM.SU2WilsonBoxCouplingSensitivity.defectLogZ,
    partition_eq_exp_mul_wilsonZ l hl β, ← hz,
    Real.log_mul (Real.exp_pos _).ne' hp, Real.log_exp]
  ring

/-- The native bare partition contrast at one coupling is the MathIR cube deficit. The vendor's
plaquette price `1 − Re tr/2` and MathIR's normalisation differ by an extensive factor, which
cancels in the doubling combination. -/
theorem bare_contrast_eq_cubeDeficit {G : YM.Gauge} (hG : G = NovSUtwo)
    (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ) :
    16 * Real.log (YM.Wilson.partition G l β) - Real.log (YM.Wilson.partition G (2*l) β) =
      cubeDeficit l.val β := by
  subst hG
  have hd : (2*l : ℕ+).val = 2*l.val := rfl
  rw [← defectLogZ_eq_bare_partition' l hl,
    ← defectLogZ_eq_bare_partition' (2*l) (by rw [hd]; omega), hd]
  unfold MathIR.YM.SU2WilsonBoxCouplingSensitivity.defectLogZ cubeDeficit
  push_cast
  ring_nf
  rfl

/-- When the doubled periods share the bare coupling, the level-zero contrast of a selected
history is exactly the cube deficit at that coupling. -/
theorem contrast_eq_cubeDeficit_of_sameCoupling {G : YM.Gauge} (hG : G = NovSUtwo)
    (A : History G) (h : A.Selected) (N p q : ℕ)
    (hL : 3 ≤ (A.S.side N p).val)
    (hSides : A.S.side N q = 2 * A.S.side N p)
    (hβ : A.β N q N = A.β N p N) :
    contrast A N p q = cubeDeficit (A.S.side N p).val (A.β N p N) := by
  rw [contrast_eq_bare A h, hSides, hβ]
  exact bare_contrast_eq_cubeDeficit hG _ hL _

/-! ### The exact two-cutoff decomposition -/

/-- Level-zero vacuum mismatch `v_p − v_q` of the doubled pair at cutoff `N`. -/
def vacuumMismatch {G : YM.Gauge} (A : History G) (N p q : ℕ) : ℝ :=
  (A.rep N p 0).v - (A.rep N q 0).v

/-- Residual (vacuum-stripped) level-zero contrast of the doubled pair at cutoff `N`. -/
def residualContrast {G : YM.Gauge} (A : History G) (N p q : ℕ) : ℝ :=
  16 * Real.log (∫ U, residual (A.rep N p 0) U ∂YM.Wilson.prior G _) -
    Real.log (∫ U, residual (A.rep N q 0) U ∂YM.Wilson.prior G _)

theorem side_zero (S : YM.Schedule) (p : ℕ) : S.side 0 p = S.period p := by
  simp [YM.Schedule.side]

/-- Doubling the period doubles the side at every cutoff. -/
theorem side_double {S : YM.Schedule} {p q : ℕ} (hq : (S.period q).val = 2 * (S.period p).val)
    (N : ℕ) : S.side N q = 2 * S.side N p :=
  PNat.eq (by
    rw [PNat.mul_coe]
    exact (NovemberBridge.HistoryCouplingSpread.side_double_iff S N p q).mpr hq)

theorem three_le_side (S : YM.Schedule) (N p : ℕ) : 3 ≤ (S.side N p).val := by
  have h4 : 4 ≤ (S.period p).val := Nat.le_of_dvd (S.period p).pos (S.period_four p)
  have hd : 1 ≤ (S.denominator N).val := (S.denominator N).pos
  simp only [YM.Schedule.side, PNat.mul_coe]
  nlinarith

/-- The cube deficit at cutoff `N` (same coupling on the doubled pair) is the vacuum mismatch
times `16 |sites₀(p)|` plus the residual contrast. -/
theorem cubeDeficit_eq_split {G : YM.Gauge} (hG : G = NovSUtwo)
    (A : History G) (h : A.Selected) {p q : ℕ}
    (hq : (A.S.period q).val = 2 * (A.S.period p).val) (N : ℕ)
    (hβ : A.β N q N = A.β N p N) :
    cubeDeficit (A.S.side N p).val (A.β N p N) =
      16 * (Fintype.card (YM.Lattice.Site (A.S.side 0 p)) : ℝ) * vacuumMismatch A N p q +
        residualContrast A N p q := by
  rw [← contrast_eq_cubeDeficit_of_sameCoupling hG A h N p q (three_le_side _ N p)
    (side_double hq N) hβ]
  have h0 : (A.S.side 0 q).val = 2 * (A.S.side 0 p).val := by
    rw [side_double hq 0, PNat.mul_coe]; rfl
  rw [contrast_split A h N p q h0]
  rfl

/-- The exact two-cutoff decomposition of the deficit on the fixed physical box `period p`. -/
theorem cubeDeficit_sub_eq_split {G : YM.Gauge} (hG : G = NovSUtwo)
    (A : History G) (h : A.Selected) {p q : ℕ}
    (hq : (A.S.period q).val = 2 * (A.S.period p).val) (N K : ℕ)
    (hβN : A.β N q N = A.β N p N) (hβK : A.β K q K = A.β K p K) :
    cubeDeficit (A.S.side N p).val (A.β N p N) - cubeDeficit (A.S.side K p).val (A.β K p K) =
      16 * (Fintype.card (YM.Lattice.Site (A.S.side 0 p)) : ℝ) *
          (vacuumMismatch A N p q - vacuumMismatch A K p q) +
        (residualContrast A N p q - residualContrast A K p q) := by
  rw [cubeDeficit_eq_split hG A h hq N hβN, cubeDeficit_eq_split hG A h hq K hβK]
  ring

/-! ### Signed cutoff step with independent period tuning -/

open MathIR.YM.WilsonThermodynamicSubtraction
open MathIR.YM.SU2WilsonBoxCouplingSensitivity (defectLogZ)

/-- Signed change of the level-zero vacuum and residual terms together.
The level-zero site count is unchanged by the cutoff step. -/
def selectedStep (A : History NovSUtwo) (p q N : ℕ) : ℝ :=
  16 * (Fintype.card (YM.Lattice.Site (A.S.side 0 p)) : ℝ) *
    (vacuumMismatch A (N+1) p q - vacuumMismatch A N p q) +
    (residualContrast A (N+1) p q - residualContrast A N p q)

private theorem selected_bare (A : History NovSUtwo) (h : A.Selected) {p q : ℕ}
    (hq : (A.S.period q).val = 2 * (A.S.period p).val) (N : ℕ) :
    16 * (Fintype.card (YM.Lattice.Site (A.S.side 0 p)) : ℝ) * vacuumMismatch A N p q +
      residualContrast A N p q =
    16 * defectLogZ (A.S.side N p).val (A.β N p N) -
      defectLogZ (2*(A.S.side N p).val) (A.β N q N) := by
  have h0 : (A.S.side 0 q).val = 2 * (A.S.side 0 p).val := by
    rw [side_double hq 0]; rfl
  have hd := (NovemberBridge.HistoryCouplingSpread.side_double_iff A.S N p q).mpr hq
  rw [← hd, defectLogZ_eq_bare_partition' _ (three_le_side _ N p),
    defectLogZ_eq_bare_partition' _ (three_le_side _ N q), ← contrast_eq_bare A h,
    contrast_split A h N p q h0]
  rfl

/-- The signed Wilson score integral isolates the common-coupling change.
Independent shooting contributes the difference of two oriented integrals. -/
theorem selectedStep_eq (A : History NovSUtwo) (h : A.Selected) {p q : ℕ}
    (hq : (A.S.period q).val = 2 * (A.S.period p).val) (N : ℕ) :
    let L := (A.S.side N p).val
    let M := (A.S.side (N+1) p).val
    let b := A.β N p N
    let c := A.β N q N
    let d := A.β (N+1) p (N+1)
    let e := A.β (N+1) q (N+1)
    selectedStep A p q N = scoreStep L M b d + (tuning M d e - tuning L b c) := by
  intro L M b c d e
  have hL : 2 ≤ L := le_trans (by decide : 2 ≤ 3) (three_le_side _ N p)
  have hM : 2 ≤ M := le_trans (by decide : 2 ≤ 3) (three_le_side _ (N+1) p)
  have hs := pairedExcess_step hL hM b c d e
  unfold bulkRemainder pairedExcess at hs
  unfold selectedStep
  dsimp only [L, M, b, c, d, e] at hs ⊢
  linarith only [hs, selected_bare A h hq N, selected_bare A h hq (N+1)]

/-- Endpoint bounds with the actual selected couplings, of either order. -/
theorem selectedStep_bounds (A : History NovSUtwo) (h : A.Selected) {p q : ℕ}
    (hq : (A.S.period q).val = 2 * (A.S.period p).val) (N : ℕ) :
    let L := (A.S.side N p).val
    let M := (A.S.side (N+1) p).val
    let b := A.β N p N
    let c := A.β N q N
    let d := A.β (N+1) p (N+1)
    let e := A.β (N+1) q (N+1)
    scoreStep L M b d + (e-d)*thermalDefect (2*M) e - (c-b)*thermalDefect (2*L) b ≤
      selectedStep A p q N ∧
    selectedStep A p q N ≤
      scoreStep L M b d + (e-d)*thermalDefect (2*M) d - (c-b)*thermalDefect (2*L) c := by
  intro L M b c d e
  have hL : 2 ≤ L := le_trans (by decide : 2 ≤ 3) (three_le_side _ N p)
  have hM : 2 ≤ M := le_trans (by decide : 2 ≤ 3) (three_le_side _ (N+1) p)
  have ht : selectedStep A p q N = scoreStep L M b d + (tuning M d e - tuning L b c) :=
    selectedStep_eq A h hq N
  obtain ⟨hl, hu⟩ := tuning_bounds hL b c
  obtain ⟨hl', hu'⟩ := tuning_bounds hM d e
  rw [ht]
  constructor <;> linarith only [hl, hu, hl', hu']

#check @selectedStep_eq
#check @selectedStep_bounds
#print axioms selectedStep_bounds

/-! ### (S2) from three UV hypotheses -/

/-- The endpoint comparison of residual partition functions between cutoffs `N` and `K` on the
level-zero torus of period `p`, with error `C |sites₀(p)| δ` (volume times a small number). -/
def ResidualComparison {G : YM.Gauge} (A : History G) (N K p : ℕ) (C δ : ℝ) : Prop :=
  |Real.log (∫ U, residual (A.rep N p 0) U ∂YM.Wilson.prior G _) -
    Real.log (∫ U, residual (A.rep K p 0) U ∂YM.Wilson.prior G _)| ≤
      C * (Fintype.card (YM.Lattice.Site (A.S.side 0 p)) : ℝ) * δ

theorem card_sites_double (S : YM.Schedule) {p q : ℕ}
    (hq : (S.period q).val = 2 * (S.period p).val) :
    (Fintype.card (YM.Lattice.Site (S.side 0 q)) : ℝ) = 16 * Fintype.card (YM.Lattice.Site (S.side 0 p)) := by
  rw [site_card, site_card, side_zero, side_zero, hq]
  push_cast
  ring

theorem abs_residualContrast_sub_le {G : YM.Gauge} (A : History G) {p q : ℕ}
    (hq : (A.S.period q).val = 2 * (A.S.period p).val) {N K : ℕ} {C δ : ℝ}
    (hp : ResidualComparison A N K p C δ) (hq' : ResidualComparison A N K q C δ) :
    |residualContrast A N p q - residualContrast A K p q| ≤
      32 * C * (Fintype.card (YM.Lattice.Site (A.S.side 0 p)) : ℝ) * δ := by
  unfold ResidualComparison at hp hq'
  rw [card_sites_double _ hq] at hq'
  unfold residualContrast
  set a := Real.log (∫ U, residual (A.rep N p 0) U ∂YM.Wilson.prior G _)
  set b := Real.log (∫ U, residual (A.rep K p 0) U ∂YM.Wilson.prior G _)
  set c := Real.log (∫ U, residual (A.rep N q 0) U ∂YM.Wilson.prior G _)
  set d := Real.log (∫ U, residual (A.rep K q 0) U ∂YM.Wilson.prior G _)
  have e : 16 * a - c - (16 * b - d) = 16 * (a - b) - (c - d) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 16)]
  linarith

/-- **(S2) from three UV hypotheses.** Same bare coupling on the doubled pair at both cutoffs,
equal level-zero vacuum constants on the pair, and an endpoint comparison of the residual
partition functions give the cutoff comparison of the cube deficit on the fixed physical box
`period p`. -/
theorem abs_cubeDeficit_sub_le_of_local_vacuum {G : YM.Gauge} (hG : G = NovSUtwo)
    (A : History G) (h : A.Selected) {p q : ℕ}
    (hq : (A.S.period q).val = 2 * (A.S.period p).val) {N K : ℕ} {C δ : ℝ}
    (hβN : A.β N q N = A.β N p N) (hβK : A.β K q K = A.β K p K)
    (hvN : (A.rep N p 0).v = (A.rep N q 0).v) (hvK : (A.rep K p 0).v = (A.rep K q 0).v)
    (hresp : ResidualComparison A N K p C δ) (hresq : ResidualComparison A N K q C δ) :
    |cubeDeficit (A.S.side N p).val (A.β N p N) - cubeDeficit (A.S.side K p).val (A.β K p K)| ≤
      32 * C * (Fintype.card (YM.Lattice.Site (A.S.side 0 p)) : ℝ) * δ := by
  rw [cubeDeficit_sub_eq_split hG A h hq N K hβN hβK]
  have hv : vacuumMismatch A N p q - vacuumMismatch A K p q = 0 := by
    unfold vacuumMismatch; rw [hvN, hvK]; ring
  rw [hv, mul_zero, zero_add]
  exact abs_residualContrast_sub_le A hq hresp hresq

/-- **(S2) with a Cauchy-type vacuum hypothesis.** Equality of the vacuum constants is not
needed: if the vacuum mismatch changes by at most `εv` between the cutoffs, the deficit changes
by at most `16 |sites₀(p)| εv + 32 C |sites₀(p)| δ`. -/
theorem abs_cubeDeficit_sub_le_of_vacuum_cauchy {G : YM.Gauge} (hG : G = NovSUtwo)
    (A : History G) (h : A.Selected) {p q : ℕ}
    (hq : (A.S.period q).val = 2 * (A.S.period p).val) {N K : ℕ} {C δ εv : ℝ}
    (hβN : A.β N q N = A.β N p N) (hβK : A.β K q K = A.β K p K)
    (hv : |vacuumMismatch A N p q - vacuumMismatch A K p q| ≤ εv)
    (hresp : ResidualComparison A N K p C δ) (hresq : ResidualComparison A N K q C δ) :
    |cubeDeficit (A.S.side N p).val (A.β N p N) - cubeDeficit (A.S.side K p).val (A.β K p K)| ≤
      16 * (Fintype.card (YM.Lattice.Site (A.S.side 0 p)) : ℝ) * εv +
        32 * C * (Fintype.card (YM.Lattice.Site (A.S.side 0 p)) : ℝ) * δ := by
  rw [cubeDeficit_sub_eq_split hG A h hq N K hβN hβK]
  have hr := abs_residualContrast_sub_le A hq hresp hresq
  have hc : 0 ≤ 16 * (Fintype.card (YM.Lattice.Site (A.S.side 0 p)) : ℝ) := by positivity
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hc]
  have := mul_le_mul_of_nonneg_left hv hc
  linarith

/-- **(M3) from a per-cutoff-step estimate.** If adding one finer cutoff `n → n+1` changes the
level-zero residual log-partition function of period `p` by at most `C |sites₀(p)| ρⁿ`, with
`0 ≤ ρ < 1`, then (M3) holds between any `K ≤ N` with `δ = ρᴷ/(1−ρ)`. The steps are in the
cutoff `N`, not in the RG level `m`. -/
theorem residualComparison_of_geometric_steps {G : YM.Gauge} (A : History G) (p : ℕ)
    {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hstep : ∀ n, ResidualComparison A (n+1) n p C (ρ^n)) {K N : ℕ} (hKN : K ≤ N) :
    ResidualComparison A N K p C (ρ^K / (1 - ρ)) := by
  unfold ResidualComparison at hstep ⊢
  have hc : 0 ≤ C * (Fintype.card (YM.Lattice.Site (A.S.side 0 p)) : ℝ) := by positivity
  have h := MathIR.YM.DoublingDefectComparison.abs_sub_le_geometric
    (fun n => Real.log (∫ U, residual (A.rep n p 0) U ∂YM.Wilson.prior G _)) hc hρ hρ1
    (fun n => by simpa only [mul_assoc] using hstep n) hKN
  calc _ ≤ C * (Fintype.card (YM.Lattice.Site (A.S.side 0 p)) : ℝ) * ρ^K / (1 - ρ) := h
    _ = _ := by ring

/-- Necessity of the vacuum hypothesis given the others: if (S2) holds with error `e` and the
residual comparison holds, the vacuum mismatch changes by at most
`(e + 32 C |sites₀| δ) / (16 |sites₀|)` between the cutoffs. -/
theorem vacuum_mismatch_change_le {G : YM.Gauge} (hG : G = NovSUtwo)
    (A : History G) (h : A.Selected) {p q : ℕ}
    (hq : (A.S.period q).val = 2 * (A.S.period p).val) {N K : ℕ} {C δ e : ℝ}
    (hβN : A.β N q N = A.β N p N) (hβK : A.β K q K = A.β K p K)
    (hS2 : |cubeDeficit (A.S.side N p).val (A.β N p N) -
      cubeDeficit (A.S.side K p).val (A.β K p K)| ≤ e)
    (hresp : ResidualComparison A N K p C δ) (hresq : ResidualComparison A N K q C δ) :
    16 * (Fintype.card (YM.Lattice.Site (A.S.side 0 p)) : ℝ) *
        |vacuumMismatch A N p q - vacuumMismatch A K p q| ≤
      e + 32 * C * (Fintype.card (YM.Lattice.Site (A.S.side 0 p)) : ℝ) * δ := by
  rw [cubeDeficit_sub_eq_split hG A h hq N K hβN hβK] at hS2
  have hr := abs_residualContrast_sub_le A hq hresp hresq
  have hc : 0 ≤ 16 * (Fintype.card (YM.Lattice.Site (A.S.side 0 p)) : ℝ) := by positivity
  rw [← abs_of_nonneg hc, ← abs_mul]
  set x := 16 * (Fintype.card (YM.Lattice.Site (A.S.side 0 p)) : ℝ) *
    (vacuumMismatch A N p q - vacuumMismatch A K p q)
  set y := residualContrast A N p q - residualContrast A K p q
  have : |x| ≤ |x + y| + |y| := by
    have := abs_sub (x + y) y
    simpa using this
  linarith

/-! ### The split at every RG level, and one blocking step

The doubling combination is the same at every level `m ≤ N` (exactness). At each level it splits
into `16 |sites_m(p)|` times the level-`m` vacuum mismatch plus the level-`m` residual contrast.
One blocking step therefore moves free energy between the two pieces and nothing else. -/

/-- Vacuum mismatch of the doubled pair at level `m` and cutoff `N`. -/
def vacuumMismatchAt {G : YM.Gauge} (A : History G) (N p q m : ℕ) : ℝ :=
  (A.rep N p m).v - (A.rep N q m).v

/-- Residual contrast of the doubled pair at level `m` and cutoff `N`. -/
def residualContrastAt {G : YM.Gauge} (A : History G) (N p q m : ℕ) : ℝ :=
  16 * Real.log (∫ U, residual (A.rep N p m) U ∂YM.Wilson.prior G _) -
    Real.log (∫ U, residual (A.rep N q m) U ∂YM.Wilson.prior G _)

theorem integral_level_pos {G : YM.Gauge} (A : History G) (h : A.Selected) (N p m : ℕ)
    (hm : m ≤ N) : 0 < ∫ U, (A.rep N p m).eval U ∂YM.Wilson.prior G _ := by
  rw [A.partition_eq h N p m hm]
  exact YM.Wilson.partition_pos _

/-- The split at level `m`: the cube deficit (same coupling on the pair) is
`16 |sites_m(p)| · (v_p − v_q)_m + (residual contrast)_m`, for every `m ≤ N`. -/
theorem cubeDeficit_eq_split_level {G : YM.Gauge} (hG : G = NovSUtwo)
    (A : History G) (h : A.Selected) {p q : ℕ}
    (hq : (A.S.period q).val = 2 * (A.S.period p).val) {N m : ℕ} (hm : m ≤ N)
    (hβ : A.β N q N = A.β N p N) :
    cubeDeficit (A.S.side N p).val (A.β N p N) =
      16 * (Fintype.card (YM.Lattice.Site (A.S.side m p)) : ℝ) * vacuumMismatchAt A N p q m +
        residualContrastAt A N p q m := by
  have hbare := bare_contrast_eq_cubeDeficit hG (A.S.side N p) (three_le_side _ N p) (A.β N p N)
  have hzp := A.partition_eq h N p m hm
  have hzq := A.partition_eq h N q m hm
  rw [side_double hq N, hβ] at hzq
  rw [← hbare, ← hzp, ← hzq]
  have hcard : (Fintype.card (YM.Lattice.Site (A.S.side m q)) : ℝ) =
      16 * Fintype.card (YM.Lattice.Site (A.S.side m p)) := by
    rw [site_card, site_card, side_double hq m, PNat.mul_coe]
    push_cast
    ring
  rw [log_integral_eval _ _ (integral_level_pos A h N p m hm),
    log_integral_eval _ _ (integral_level_pos A h N q m hm), hcard]
  unfold vacuumMismatchAt residualContrastAt
  ring

/-- One blocking step `m → m+1` exchanges free energy between the extensive vacuum mismatch
and the residual contrast, exactly:
`16|sites_m| Δv_m − 16|sites_{m+1}| Δv_{m+1} = R_{m+1} − R_m`. -/
theorem vacuum_residual_step {G : YM.Gauge} (hG : G = NovSUtwo)
    (A : History G) (h : A.Selected) {p q : ℕ}
    (hq : (A.S.period q).val = 2 * (A.S.period p).val) {N m : ℕ} (hm : m < N)
    (hβ : A.β N q N = A.β N p N) :
    16 * (Fintype.card (YM.Lattice.Site (A.S.side m p)) : ℝ) * vacuumMismatchAt A N p q m -
        16 * (Fintype.card (YM.Lattice.Site (A.S.side (m+1) p)) : ℝ) *
          vacuumMismatchAt A N p q (m+1) =
      residualContrastAt A N p q (m+1) - residualContrastAt A N p q m := by
  have h1 := cubeDeficit_eq_split_level hG A h hq hm.le hβ
  have h2 := cubeDeficit_eq_split_level hG A h hq (Nat.succ_le_of_lt hm) hβ
  linarith

/-! ### How (S1) and (S2) feed the sharp cube-seed consumer -/

/-- **Plug-in.** Fix a physical side `m` (in the premise's unit, the coarsest spacing) and a
reference cutoff `K₀`. Suppose, for every period at least `m`:
* (S1) the deficit on the side-`m` box at cutoff `K₀` is at most `s₀`;
* (S2) at every finer cutoff `N ≥ K₀` the deficit on the same physical box (lattice side
  `m · den N`) is within `e` of its value at `K₀`;
* `s₀ + e ≤ 1/200`.

Then the seed hypothesis of `matched_massGap_of_cubeSeed_sharp'` holds with `ℓ = m`. The
couplings are the run's own `W.beta N p`, so per-period couplings are allowed here. -/
theorem cubeSeed_of_reference_and_comparison {g : GaugeGroup} (W : WilsonFamily g)
    {J : ℕ → ℕ} (hJ : StrictMono J) {m : ℕ} (hm : 1 ≤ m) {K₀ : ℕ} {s₀ e : ℝ}
    (hS1 : ∀ p, m ≤ (W.period p).val →
      cubeDeficit (m * (W.denominator K₀).val) (W.beta K₀ p) ≤ s₀)
    (hS2 : ∀ p, m ≤ (W.period p).val → ∀ N, K₀ ≤ N →
      |cubeDeficit (m * (W.denominator N).val) (W.beta N p) -
        cubeDeficit (m * (W.denominator K₀).val) (W.beta K₀ p)| ≤ e)
    (hbudget : s₀ + e ≤ 1/200) :
    ∃ᶠ j in atTop, ∃ᶠ N in atTop,
      let p := J j
      let l := (W.period p * W.denominator N).val
      ∃ L : ℕ, 2 ≤ L ∧ L ≤ l ∧ W.mesh N * (L : ℝ) ≤ (m : ℝ) ∧
        cubeDeficit L (W.beta N p) ≤ 1/200 := by
  have hPer : Tendsto (fun j => (W.period (J j)).val) atTop atTop :=
    (W.periodStrict.comp hJ).tendsto_atTop
  have hDen : Tendsto (fun N => (W.denominator N).val) atTop atTop :=
    W.denominatorStrict.tendsto_atTop
  refine (hPer.eventually_ge_atTop m).frequently.mono fun j hj => ?_
  refine ((hDen.eventually_ge_atTop 2).and (eventually_ge_atTop K₀)).frequently.mono
    fun N hN => ?_
  refine ⟨m * (W.denominator N).val, ?_, ?_, ?_, ?_⟩
  · exact le_trans hN.1 (Nat.le_mul_of_pos_left _ hm)
  · rw [PNat.mul_coe]
    exact Nat.mul_le_mul_right _ hj
  · have hd : (0 : ℝ) < (W.denominator N).val := by exact_mod_cast (W.denominator N).pos
    unfold WilsonFamily.mesh
    push_cast
    rw [mul_comm (m : ℝ), ← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
  · have h1 := hS1 (J j) hj
    have h2 := (abs_le.mp (hS2 (J j) hj N hN.2)).2
    linarith

/-- (S1) + (S2) at physical side `m` give the matched run a mass gap `log 2 / m`. -/
theorem matched_massGap_of_reference_and_comparison
    {g : GaugeGroup} {D : YM.Family g.core}
    {o : YM.Extraction.Order} {S : YM.Table D.book} (F : YM.Spec.Final D o S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      Wilson.VolumeChoice (PerturbativeMatching.wilsonFamily D)}
    (matched : PerturbativeMatching.MatchedRun ⟨PerturbativeMatching.wilsonFamily D, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : o.per.choose = periods ∘ (refine periods hp).indices)
    {m : ℕ} (hm : 1 ≤ m) {K₀ : ℕ} {s₀ e : ℝ}
    (hS1 : ∀ p, m ≤ ((PerturbativeMatching.wilsonFamily D).period p).val →
      cubeDeficit (m * ((PerturbativeMatching.wilsonFamily D).denominator K₀).val)
        ((PerturbativeMatching.wilsonFamily D).beta K₀ p) ≤ s₀)
    (hS2 : ∀ p, m ≤ ((PerturbativeMatching.wilsonFamily D).period p).val → ∀ N, K₀ ≤ N →
      |cubeDeficit (m * ((PerturbativeMatching.wilsonFamily D).denominator N).val)
          ((PerturbativeMatching.wilsonFamily D).beta N p) -
        cubeDeficit (m * ((PerturbativeMatching.wilsonFamily D).denominator K₀).val)
          ((PerturbativeMatching.wilsonFamily D).beta K₀ p)| ≤ e)
    (hbudget : s₀ + e ≤ 1/200) :
    (YangMills.view F.action).HasMassGap (Real.log 2 / (m : ℝ)) := by
  have hJ : StrictMono (periods ∘ (refine periods hp).indices) :=
    hp.comp (refine periods hp).increasing
  have hℓ : (0 : ℝ) < m := by exact_mod_cast hm
  exact WilsonCubeSeedCoupling.matched_massGap_of_cubeSeed_sharp' F matched hg hp hChosen hℓ
    (cubeSeed_of_reference_and_comparison _ hJ hm hS1 hS2 hbudget)

/-- **(S1) + three UV hypotheses on the family's own history ⇒ mass gap.** The box is the
level-zero torus of a fixed period `p₀` (physical side `period p₀`), with a doubled partner
`q₀`. The hypotheses are:
* period independence of the bare coupling: every period uses the coupling of `p₀`;
* locality of the level-zero vacuum constant on the pair `p₀, q₀`, from `K₀` on;
* the endpoint comparison of residual partition functions between `N ≥ K₀` and `K₀`;
* (S1): the deficit at the reference cutoff is at most `s₀`, with
  `s₀ + 32 C |sites₀(p₀)| δ ≤ 1/200`. -/
theorem matched_massGap_of_history_comparison
    {g : GaugeGroup} {D : YM.Family g.core}
    {o : YM.Extraction.Order} {S : YM.Table D.book} (F : YM.Spec.Final D o S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      Wilson.VolumeChoice (PerturbativeMatching.wilsonFamily D)}
    (matched : PerturbativeMatching.MatchedRun ⟨PerturbativeMatching.wilsonFamily D, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : o.per.choose = periods ∘ (refine periods hp).indices)
    {p₀ q₀ : ℕ} (hq₀ : (D.S.period q₀).val = 2 * (D.S.period p₀).val)
    (hPI : ∀ N p, D.path.β N p N = D.path.β N p₀ N)
    {K₀ : ℕ} {C δ s₀ : ℝ}
    (hvac : ∀ N, K₀ ≤ N → (D.path.rep N p₀ 0).v = (D.path.rep N q₀ 0).v)
    (hres : ∀ N, K₀ ≤ N →
      ResidualComparison D.path N K₀ p₀ C δ ∧ ResidualComparison D.path N K₀ q₀ C δ)
    (hS1 : cubeDeficit (D.S.side K₀ p₀).val (D.path.β K₀ p₀ K₀) ≤ s₀)
    (hbudget : s₀ + 32 * C * (Fintype.card (YM.Lattice.Site (D.S.side 0 p₀)) : ℝ) * δ ≤ 1/200) :
    (YangMills.view F.action).HasMassGap (Real.log 2 / ((D.S.period p₀).val : ℝ)) := by
  have hsel : D.path.Selected := F.room.cutoff.wilson
  have hside (N : ℕ) : (D.S.side N p₀).val = (D.S.period p₀).val * (D.S.denominator N).val := by
    simp [YM.Schedule.side, PNat.mul_coe]
  refine matched_massGap_of_reference_and_comparison F matched hg hp hChosen
    (D.S.period p₀).pos (K₀ := K₀) (s₀ := s₀) ?_ ?_ hbudget
  · intro p _
    change cubeDeficit _ (D.path.β K₀ p K₀) ≤ s₀
    rw [hPI K₀ p]
    change cubeDeficit ((D.S.period p₀).val * (D.S.denominator K₀).val) _ ≤ s₀
    rw [← hside]
    exact hS1
  · intro p _ N hN
    change |cubeDeficit _ (D.path.β N p N) - cubeDeficit _ (D.path.β K₀ p K₀)| ≤ _
    rw [hPI N p, hPI K₀ p]
    change |cubeDeficit ((D.S.period p₀).val * (D.S.denominator N).val) _ -
      cubeDeficit ((D.S.period p₀).val * (D.S.denominator K₀).val) _| ≤ _
    rw [← hside, ← hside]
    exact abs_cubeDeficit_sub_le_of_local_vacuum hg D.path hsel hq₀
      (by rw [hPI N q₀]) (by rw [hPI K₀ q₀]) (hvac N hN) (hvac K₀ le_rfl)
      (hres N hN).1 (hres N hN).2

/-- **(S2) with a period spread instead of period independence.** `hPI` is replaced by two weaker
hypotheses:
* `hpair`: only the box pair `p₀, q₀` shares the bare coupling (the cube deficit is a contrast at
  one coupling, so the pair must still agree);
* `hspread`: every other period's bare coupling moves the cube deficit on the `p₀` box by at most
  `η` (a coupling spread from (L), `abs_bareCoupling_sub_le_of_tailLocality`, times the
  sensitivity of the deficit to the coupling).
The price is `3 η` in the budget. With `hPI`, `hspread` holds with `η = 0`. -/
theorem matched_massGap_of_history_comparison_of_spread
    {g : GaugeGroup} {D : YM.Family g.core}
    {o : YM.Extraction.Order} {S : YM.Table D.book} (F : YM.Spec.Final D o S)
    {refine : (q : ℕ → ℕ) → StrictMono q →
      Wilson.VolumeChoice (PerturbativeMatching.wilsonFamily D)}
    (matched : PerturbativeMatching.MatchedRun ⟨PerturbativeMatching.wilsonFamily D, refine⟩)
    (hg : g.core = NovSUtwo) {periods : ℕ → ℕ} (hp : StrictMono periods)
    (hChosen : o.per.choose = periods ∘ (refine periods hp).indices)
    {p₀ q₀ : ℕ} (hq₀ : (D.S.period q₀).val = 2 * (D.S.period p₀).val)
    (hpair : ∀ N, D.path.β N q₀ N = D.path.β N p₀ N)
    {K₀ : ℕ} {C δ s₀ η : ℝ}
    (hspread : ∀ p N, K₀ ≤ N →
      |cubeDeficit (D.S.side N p₀).val (D.path.β N p N) -
        cubeDeficit (D.S.side N p₀).val (D.path.β N p₀ N)| ≤ η)
    (hvac : ∀ N, K₀ ≤ N → (D.path.rep N p₀ 0).v = (D.path.rep N q₀ 0).v)
    (hres : ∀ N, K₀ ≤ N →
      ResidualComparison D.path N K₀ p₀ C δ ∧ ResidualComparison D.path N K₀ q₀ C δ)
    (hS1 : cubeDeficit (D.S.side K₀ p₀).val (D.path.β K₀ p₀ K₀) ≤ s₀)
    (hbudget :
      s₀ + 3 * η + 32 * C * (Fintype.card (YM.Lattice.Site (D.S.side 0 p₀)) : ℝ) * δ ≤ 1/200) :
    (YangMills.view F.action).HasMassGap (Real.log 2 / ((D.S.period p₀).val : ℝ)) := by
  have hsel : D.path.Selected := F.room.cutoff.wilson
  have hside (N : ℕ) : (D.S.side N p₀).val = (D.S.period p₀).val * (D.S.denominator N).val := by
    simp [YM.Schedule.side, PNat.mul_coe]
  refine matched_massGap_of_reference_and_comparison F matched hg hp hChosen
    (D.S.period p₀).pos (K₀ := K₀) (s₀ := s₀ + η)
    (e := 32 * C * (Fintype.card (YM.Lattice.Site (D.S.side 0 p₀)) : ℝ) * δ + 2 * η)
    ?_ ?_ (by linarith)
  · intro p _
    change cubeDeficit ((D.S.period p₀).val * (D.S.denominator K₀).val) (D.path.β K₀ p K₀) ≤ _
    rw [← hside]
    have h := (abs_le.mp (hspread p K₀ le_rfl)).2
    linarith
  · intro p _ N hN
    change |cubeDeficit ((D.S.period p₀).val * (D.S.denominator N).val) (D.path.β N p N) -
      cubeDeficit ((D.S.period p₀).val * (D.S.denominator K₀).val) (D.path.β K₀ p K₀)| ≤ _
    rw [← hside, ← hside]
    have h0 := abs_le.mp (abs_cubeDeficit_sub_le_of_local_vacuum hg D.path hsel hq₀
      (hpair N) (hpair K₀) (hvac N hN) (hvac K₀ le_rfl) (hres N hN).1 (hres N hN).2)
    have h1 := abs_le.mp (hspread p N hN)
    have h2 := abs_le.mp (hspread p K₀ le_rfl)
    rw [abs_le]
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

/-- `hPI` gives `hspread` with `η = 0`, so the spread form extends the exact one. -/
theorem spread_zero_of_periodIndependent {G : YM.Gauge} (A : History G) {p₀ : ℕ}
    (hPI : ∀ N p, A.β N p N = A.β N p₀ N) (p N : ℕ) :
    |cubeDeficit (A.S.side N p₀).val (A.β N p N) -
      cubeDeficit (A.S.side N p₀).val (A.β N p₀ N)| ≤ 0 := by
  rw [hPI N p, sub_self, abs_zero]

end NovemberBridge.HistoryFreeEnergyComparison

end

#print axioms NovemberBridge.HistoryFreeEnergyComparison.bare_contrast_eq_cubeDeficit
#print axioms NovemberBridge.HistoryFreeEnergyComparison.contrast_eq_cubeDeficit_of_sameCoupling
#print axioms NovemberBridge.HistoryFreeEnergyComparison.cubeDeficit_eq_split
#print axioms NovemberBridge.HistoryFreeEnergyComparison.cubeDeficit_sub_eq_split
#print axioms NovemberBridge.HistoryFreeEnergyComparison.abs_cubeDeficit_sub_le_of_local_vacuum
#print axioms NovemberBridge.HistoryFreeEnergyComparison.abs_cubeDeficit_sub_le_of_vacuum_cauchy
#print axioms NovemberBridge.HistoryFreeEnergyComparison.residualComparison_of_geometric_steps
#print axioms NovemberBridge.HistoryFreeEnergyComparison.vacuum_mismatch_change_le
#print axioms NovemberBridge.HistoryFreeEnergyComparison.cubeDeficit_eq_split_level
#print axioms NovemberBridge.HistoryFreeEnergyComparison.vacuum_residual_step
#print axioms NovemberBridge.HistoryFreeEnergyComparison.cubeSeed_of_reference_and_comparison
#print axioms NovemberBridge.HistoryFreeEnergyComparison.matched_massGap_of_reference_and_comparison
#print axioms NovemberBridge.HistoryFreeEnergyComparison.matched_massGap_of_history_comparison
#print axioms NovemberBridge.HistoryFreeEnergyComparison.matched_massGap_of_history_comparison_of_spread
#print axioms NovemberBridge.HistoryFreeEnergyComparison.spread_zero_of_periodIndependent
