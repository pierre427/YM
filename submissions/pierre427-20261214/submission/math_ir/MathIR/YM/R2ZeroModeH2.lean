/-
  MathIR/YM/R2ZeroModeH2.lean
  ---------------------------
  Bridge round 2, lane MIDDLE-Z, 2026-12-01.  `leanprover/lean4:v4.32.0`, Mathlib.

  H2 (zero-mode contraction in physical time) stated on the actual canonical objects, for any
  measurable, gauge-invariant, centre-even zero-mode coordinate `Z` (structure `ZeroModeCoord`;
  the smeared box-averaged coordinate `zeroModeFull n α` of `R2ZeroModeCoordinate.lean` supplies
  all four fields: `measurable_zeroModeFull`, `zeroModeFull_gaugeInvariant`,
  `zeroModeFull_centreEven`).

  Main results (Haar picture, `μ = sliceHaar (spatialTorus3D L)`, `T = transferOpNorm E`):
  * `psi0_gaugeInvariant`: `ψ₀` is gauge-invariant for EVERY `PrincipalEigenpair` (uniqueness).
  * `softObs E Z g = ψ₀·(g∘Z) − ⟨ψ₀, ψ₀·(g∘Z)⟩ ψ₀` (Doob picture: the centred function
    `g∘Z − E_π g∘Z`), and `softObs_mem_centreSector`: it lies in the canonical sector
    `W = centreSector E` (gauge-invariant, centre-even, `ψ₀`-orthogonal).
  * `ZeroModeH2 E Z τ a θ₀`: for every bounded measurable `g`,
    `‖T^{⌈τ/a⌉₊} softObs E Z g‖² ≤ θ₀ ‖softObs E Z g‖²`.  This is MIDDLE-H's `H2-res` on
    `Soft = {softObs E Z g}` (the hypothesis `hH2` of `canonical_ptc_of_split`).  With
    `θ₀ = 1 − γ₀` it is BRIDGE-1 §3.3's H2, `γ₀ Var_π g(Z) ≤ D_M(g∘Z)`, at `M = ⌈τ/a⌉₊`.
  * `zeroModeH2_of_target` (H2 is FORCED): the one-step target `1 − c a` on `W` implies
    `ZeroModeH2` with `θ₀ = e^{−2cτ}`, for every `Z`.
  * `oneStep_dirichlet_of_zeroModeH2` (H2 forces order-`a` one-step motion of `Z`):
    `ZeroModeH2` with `θ₀ ≤ 1` gives `‖φ‖² − ‖Tφ‖² ≥ c·a·‖φ‖²` for every soft `φ`, with
    `c = (1 − √θ₀)/(τ + a₀)` independent of `a`.
  * `not_zeroModeH2_of_slow`: contrapositive — one soft vector whose one-step Dirichlet ratio is
    below `c·a` refutes `ZeroModeH2` at that `(τ, a, θ₀)`.
  * `zeroModeH2_eventually_of_limit` (abstract): a GENERIC filter lemma (it never mentions
    `T`, `softObs` or `ZeroModeH2`): if `s_i(g) ≤ ρ(i) n_i(g)` uniformly in `g` and
    `ρ → ρ* < θ₀`, then eventually `s_i(g) ≤ θ₀ n_i(g)`.  Read with `s, n` the squared norms
    of `T^{⌈τ/a⌉₊} softObs` and `softObs` along `a → 0⁺`, it says a uniform autocorrelation
    bound with limit `ρ* < 1` gives eventually `ZeroModeH2` with any `θ₀ ∈ (ρ*, 1)`; that
    instantiation is a reading, not a separate declaration.  The physics input (a fixed-box
    continuum limit of smeared zero-mode correlators with a gap) is the hypothesis.

  classification: derived_lemma; Category A infrastructure on the actual canonical objects plus
  one abstract filter lemma.  Classical.  scope: "exploratory_research".  verification_level: 2
  (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - H2 itself at any coupling: it is stated, shown to be forced by the target, and shown to force
    order-`a` one-step motion, but NOT proved.
  - The convergence hypothesis of `zeroModeH2_eventually_of_limit` is a physics input
    (small-volume continuum limit; Lüscher / van Baal effective Hamiltonian gap on `T³/W`).
  - The soft space here is `{softObs E Z g : g bounded}`, not its `L²` closure; the density step
    and the identification of the soft part of a general `f ∈ W` as `softObs E Z g` (conditional
    expectation + Doob–Dynkin factorization) are written, not formalized.
-/
import MathIR.YM.BridgeOneCentreEvenInvariance

set_option maxHeartbeats 400000
set_option autoImplicit false

namespace MathIR.YM.R2ZeroModeH2

open MeasureTheory Filter Topology
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.BridgeOneSoftModes
open MathIR.YM.BridgeOneFixedBoxTransfer
open MathIR.YM.BridgeOneCentreEvenInvariance

noncomputable section

variable {L : ℕ} [NeZero L]

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "μL" => sliceHaar (spatialTorus3D L)

/-- A zero-mode coordinate: measurable, gauge-invariant, centre-even map to a measurable space. -/
structure ZeroModeCoord (L : ℕ) [NeZero L] (Ω : Type) [MeasurableSpace Ω] where
  toFun : SpatialConfig (spatialTorus3D L) → Ω
  measurable : Measurable toFun
  gauge_inv : ∀ (g : GaugeGroup (spatialTorus3D L)) (U : SpatialConfig (spatialTorus3D L)),
    toFun (gaugeAct (spatialTorus3D L) g U) = toFun U
  centre_even : ∀ (i : Fin 3) (c : Fin L) (U : SpatialConfig (spatialTorus3D L)),
    toFun (flipOn (centreSet i c) U) = toFun U

variable {Ω : Type} [MeasurableSpace Ω]

/-- `g ∘ Z` as a bounded measurable observable of the slice. -/
def compObs (Z : ZeroModeCoord L Ω) (g : BoundedMeasurableObs Ω) : BoundedMeasurableObs Cfg where
  toFun U := g (Z.toFun U)
  measurable' := g.measurable'.comp Z.measurable
  bounded' := by
    rcases g.bounded' with ⟨M, hM⟩
    exact ⟨M, fun U => hM _⟩

/-- `ψ₀` is gauge-invariant for every principal eigenpair (Perron–Frobenius uniqueness). -/
theorem psi0_gaugeInvariant {S : SpatialSlice} {β : ℝ} (E : PrincipalEigenpair S β) :
    IsGaugeInvariantObs S E.ψ0 := by
  rw [(canonicalPrincipalEigenpair_unique S β E).2]
  exact canonicalPrincipalEigenpair_gaugeInvariant S β

/-- **The soft (zero-mode) vector of `g`**: `ψ₀·(g∘Z) − ⟨ψ₀, ψ₀·(g∘Z)⟩ ψ₀`
(Haar picture of the centred function `g∘Z − E_π[g∘Z]`). -/
def softObs {β : ℝ} (E : PrincipalEigenpair (spatialTorus3D L) β) (Z : ZeroModeCoord L Ω)
    (g : BoundedMeasurableObs Ω) : BoundedMeasurableObs Cfg :=
  E.ψ0 * compObs Z g - (l2Inner μL E.ψ0 (E.ψ0 * compObs Z g)) • E.ψ0

/-- The soft vectors lie in the canonical sector `W`. -/
theorem softObs_mem_centreSector {β : ℝ} (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Z : ZeroModeCoord L Ω) (g : BoundedMeasurableObs Ω) :
    softObs E Z g ∈ centreSector E := by
  refine ⟨?_, ?_, ?_⟩
  · intro h U
    change E.ψ0 (gaugeAct _ h U) * g (Z.toFun (gaugeAct _ h U)) -
        _ * E.ψ0 (gaugeAct _ h U) = E.ψ0 U * g (Z.toFun U) - _ * E.ψ0 U
    rw [psi0_gaugeInvariant E h U, Z.gauge_inv]
  · intro i c U
    change E.ψ0 (flipOn _ U) * g (Z.toFun (flipOn _ U)) - _ * E.ψ0 (flipOn _ U) =
      E.ψ0 U * g (Z.toFun U) - _ * E.ψ0 U
    rw [psi0_centreEven E i c U, Z.centre_even]
  · unfold softObs
    rw [l2Inner_sub_right, l2Inner_smul_right, l2Inner_self_eq_l2NormSq, E.norm_sq_eq_one]
    ring

/-- **H2 on the actual objects** (MIDDLE-H's `H2-res` on the soft vectors of `Z`):
`‖T_norm^{⌈τ/a⌉₊} φ_g‖² ≤ θ₀ ‖φ_g‖²` for every bounded measurable `g`. -/
def ZeroModeH2 {β : ℝ} (E : PrincipalEigenpair (spatialTorus3D L) β) (Z : ZeroModeCoord L Ω)
    (τ a θ₀ : ℝ) : Prop :=
  ∀ g : BoundedMeasurableObs Ω,
    l2NormSq μL ((transferOpNorm E)^[⌈τ / a⌉₊] (softObs E Z g)) ≤
      θ₀ * l2NormSq μL (softObs E Z g)

/-- **H2 is forced by the target**: a one-step contraction `1 − c a` on `W` gives `ZeroModeH2`
with `θ₀ = e^{−2cτ}` (any `τ`, any zero-mode coordinate).  Same fact as
`R2HardModeAssembly.canonical_split_necessary` (the canonical version), specialised to
`Soft = {softObs E Z g}`; see also `R2BackwardFixedBox.H2_of_PTC` and
`R2BackwardFixedBox.canonical_coupling_free_forced`. -/
theorem zeroModeH2_of_target {β : ℝ} (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Z : ZeroModeCoord L Ω) {τ a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hca : c * a ≤ 1)
    (h1 : ∀ f ∈ centreSector E,
      l2NormSq μL (transferOpNorm E f) ≤ (1 - c * a) ^ 2 * l2NormSq μL f) :
    ZeroModeH2 E Z τ a (Real.exp (-(c * τ)) ^ 2) := fun g =>
  canonical_physicalTime_of_gap E (τ := τ) ha hc hca h1 _ (softObs_mem_centreSector E Z g)

/-- **H2 forces order-`a` one-step motion of the zero mode**: with `c = (1 − √θ₀)/(τ + a₀)`,
every soft vector has one-step Dirichlet form `‖φ‖² − ‖Tφ‖² ≥ c a ‖φ‖²`. -/
theorem oneStep_dirichlet_of_zeroModeH2 {β : ℝ} (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Z : ZeroModeCoord L Ω) {τ a a₀ θ₀ : ℝ} (hτ : 0 < τ) (ha : 0 < a) (haa : a ≤ a₀)
    (hθ₀ : 0 ≤ θ₀) (hθ₁ : θ₀ ≤ 1) (hH2 : ZeroModeH2 E Z τ a θ₀) (g : BoundedMeasurableObs Ω) :
    (1 - Real.sqrt θ₀) / (τ + a₀) * a * l2NormSq μL (softObs E Z g) ≤
      l2NormSq μL (softObs E Z g) - l2NormSq μL (transferOpNorm E (softObs E Z g)) := by
  set φ := softObs E Z g
  have hs0 : 0 ≤ Real.sqrt θ₀ := Real.sqrt_nonneg _
  have hs1 : Real.sqrt θ₀ ≤ 1 := by rw [Real.sqrt_le_one]; exact hθ₁
  have hsq : Real.sqrt θ₀ ^ 2 = θ₀ := Real.sq_sqrt hθ₀
  have h := fixedBox_gap_of_physicalTime (sliceForm (spatialTorus3D L)) sliceForm_symm
    sliceForm_psd (transferOpNorm E) (transferOpNorm_symm_form E) φ hτ ha haa hs0 hs1 (by
      simpa only [sliceForm_apply, l2Inner_self_eq_l2NormSq, hsq] using hH2 g)
  simp only [sliceForm_apply, l2Inner_self_eq_l2NormSq] at h
  set x := (1 - Real.sqrt θ₀) / (τ + a₀) * a
  have hx0 : 0 ≤ x := by
    have : 0 < τ + a₀ := by linarith
    positivity
  have hx1 : x ≤ 1 := by
    have h1 : (1 - Real.sqrt θ₀) / (τ + a₀) ≤ 1 / (τ + a₀) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    calc x ≤ 1 / (τ + a₀) * a := mul_le_mul_of_nonneg_right h1 ha.le
      _ = a / (τ + a₀) := by ring
      _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hn : 0 ≤ l2NormSq μL φ := l2NormSq_nonneg _ _
  have : (1 - x) ^ 2 ≤ 1 - x := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right this hn]

/-- **Contrapositive**: a single soft vector that moves by less than `c a` in one step refutes
`ZeroModeH2` at `(τ, a, θ₀)`. -/
theorem not_zeroModeH2_of_slow {β : ℝ} (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Z : ZeroModeCoord L Ω) {τ a a₀ θ₀ : ℝ} (hτ : 0 < τ) (ha : 0 < a) (haa : a ≤ a₀)
    (hθ₀ : 0 ≤ θ₀) (hθ₁ : θ₀ ≤ 1) (g : BoundedMeasurableObs Ω)
    (hslow : l2NormSq μL (softObs E Z g) - l2NormSq μL (transferOpNorm E (softObs E Z g)) <
      (1 - Real.sqrt θ₀) / (τ + a₀) * a * l2NormSq μL (softObs E Z g)) :
    ¬ ZeroModeH2 E Z τ a θ₀ := fun hH2 =>
  absurd (oneStep_dirichlet_of_zeroModeH2 E Z hτ ha haa hθ₀ hθ₁ hH2 g) (not_le.mpr hslow)

/-- **Continuum-limit sufficiency (abstract).**  A generic filter lemma: it never mentions the
transfer operator, `softObs` or `ZeroModeH2`.  Along any filter (e.g. `a → 0⁺`), if
`s_i(g) ≤ ρ(i) n_i(g)` uniformly in `g` and `ρ → ρ* < θ₀`, then eventually `s_i(g) ≤ θ₀ n_i(g)`
for all `g`.  It yields `ZeroModeH2` only once `s, n` are read as the squared norms of
`T^{⌈τ/a⌉₊} softObs E Z g` and `softObs E Z g`; that reading is not a separate declaration. -/
theorem zeroModeH2_eventually_of_limit {ι G : Type*} {l : Filter ι}
    (n : ι → G → ℝ) (s : ι → G → ℝ) (ρ : ι → ℝ) {ρs θ₀ : ℝ}
    (hn : ∀ i g, 0 ≤ n i g) (hbd : ∀ i g, s i g ≤ ρ i * n i g)
    (hρ : Tendsto ρ l (𝓝 ρs)) (hlt : ρs < θ₀) :
    ∀ᶠ i in l, ∀ g, s i g ≤ θ₀ * n i g := by
  filter_upwards [hρ.eventually (gt_mem_nhds hlt)] with i hi g
  exact le_trans (hbd i g) (mul_le_mul_of_nonneg_right hi.le (hn i g))

end

/-! ## Axiom audit -/

#print axioms psi0_gaugeInvariant
#print axioms softObs_mem_centreSector
#print axioms zeroModeH2_of_target
#print axioms oneStep_dirichlet_of_zeroModeH2
#print axioms not_zeroModeH2_of_slow
#print axioms zeroModeH2_eventually_of_limit

end MathIR.YM.R2ZeroModeH2
