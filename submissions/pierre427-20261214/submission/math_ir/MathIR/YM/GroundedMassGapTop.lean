/-
  GroundedMassGapTop.lean — the lattice mass-gap target stated about the actual SU(2) Wilson
  transfer matrix, and its first proved decomposition.

  Every object in the target is defined: the transfer operator, its vacuum and the physical
  sector come from `CanonicalTransferOperatorVacuum` and the hypothesis-free
  `canonicalPrincipalEigenpair`; the lattice spacing is the explicit two-loop
  asymptotic-scaling function. Nothing is a free number or a free sequence, so every
  hypothesis below the target is a claim about the Wilson measure that a theorem could prove.

  Layer 0 (open):   `PhysicalMassGap`
  Layer 1 (proved): `physicalMassGap_of_scaleTransfer`
      PhysicalMassGap  ⇐  IR gap at strong coupling  +  ScaleTransfer β_IR
    * IR gap: proved here from `strongCoupling_transfer_gap_physical` (axiom-clean; grounding not checked).
    * `ScaleTransfer β_IR`: open. It is the UV→IR comparison between two Wilson theories at
      different couplings. It is implied by `PhysicalMassGap` itself (choose k large), so
      this layer isolates the open content without making it smaller; the next layer must
      decompose `ScaleTransfer` into one-step statements.
-/
import MathIR.YM.StrongCouplingTransferGapClosure

set_option autoImplicit false

open MeasureTheory

namespace MathIR.YM.GroundedMassGapTop

open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap

/-! ## Definitions -/

/-- **Transfer gap `m` (lattice units) of SU(2) Wilson on the spatial torus `T³_L` at coupling
    `β`.** The normalized transfer matrix contracts every gauge-invariant observable orthogonal
    to the vacuum by `e^{-m}` in `L²(sliceHaar)`. The vacuum is `canonicalPrincipalEigenpair`,
    which is built for every slice and coupling without hypotheses. -/
def HasTransferGap (L : ℕ) [NeZero L] (β m : ℝ) : Prop :=
  ∀ φ : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)),
    IsGaugeInvariantObs (spatialTorus3D L) φ →
    l2Inner (sliceHaar (spatialTorus3D L)) φ
        (canonicalPrincipalEigenpair (spatialTorus3D L) β).ψ0 = 0 →
    l2Norm (sliceHaar (spatialTorus3D L))
        (transferOpNorm (canonicalPrincipalEigenpair (spatialTorus3D L) β) φ) ≤
      Real.exp (-m) * l2Norm (sliceHaar (spatialTorus3D L)) φ

/-- One-loop coefficient of the SU(2) β-function, `b₀ = 11 N / (48 π²)` at `N = 2`. -/
noncomputable def su2B0 : ℝ := 11 / (24 * Real.pi ^ 2)

/-- Two-loop coefficient of the SU(2) β-function, `b₁ = 34 N² / (3 (16 π²)²)` at `N = 2`. -/
noncomputable def su2B1 : ℝ := 17 / (96 * Real.pi ^ 4)

/-- **Two-loop asymptotic-scaling lattice spacing** `a(β) Λ_lat` at bare coupling
    `β = 4 / g²`: `a Λ = (b₀ g²)^{-b₁/(2 b₀²)} exp(-1/(2 b₀ g²))`. -/
noncomputable def asymptoticSpacing (β : ℝ) : ℝ :=
  (su2B0 * (4 / β)) ^ (-(su2B1 / (2 * su2B0 ^ 2))) * Real.exp (-(1 / (2 * su2B0 * (4 / β))))

/-- **Layer 0 — the target (open).** A positive mass gap in physical units along asymptotic
    scaling: for all large `β`, on every spatial torus `T³_L` whose physical size `L · a(β)` is
    at least `ℓ₀`, the Wilson transfer gap in lattice units is at least `M · a(β)`. Uniform in
    the volume above that floor.

    The floor keeps the statement on the side that is believed true without a small-volume
    analysis. In boxes small against the correlation length the electric-flux sectors are
    degenerate with the vacuum to all orders in perturbation theory and split only by
    tunnelling, by an amount `∼ e^{-S/g(La)}/L` with `S ≈ 12.5` (Lüscher; Koller–van Baal).
    At fixed `L` that decays more slowly than `a(β)`, so the floor may be unnecessary;
    whether to drop it is open. -/
def PhysicalMassGap : Prop :=
  ∃ M ℓ₀ : ℝ, 0 < M ∧ 0 < ℓ₀ ∧ ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β →
    ∀ (L : ℕ) [NeZero L], 3 ≤ L → ℓ₀ ≤ L * asymptoticSpacing β →
      HasTransferGap L β (M * asymptoticSpacing β)

/-- **Layer 1 child — scale transfer (open).** For every large `β` there is a number of
    halvings `k` and a strong coupling `β' ∈ (0, β_IR]` such that `2^{-k}` is at least a fixed
    multiple of `a(β)`, and a volume-uniform gap `m` for Wilson at `β'` gives a volume-uniform
    gap `c₂ 2^{-k} m` for Wilson at `β` on every torus of physical size at least `ℓ₀`. Both
    sides are the actual Wilson transfer matrix; no effective action appears in the
    statement. -/
def ScaleTransfer (β_IR : ℝ) : Prop :=
  ∃ c₁ c₂ ℓ₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < ℓ₀ ∧ ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β →
    ∃ k : ℕ, ∃ β' : ℝ, 0 < β' ∧ β' ≤ β_IR ∧ c₁ * asymptoticSpacing β ≤ (1 / 2 : ℝ) ^ k ∧
      ∀ m : ℝ, 0 < m →
        (∀ (L : ℕ) [NeZero L], 3 ≤ L → HasTransferGap L β' m) →
        ∀ (L : ℕ) [NeZero L], 3 ≤ L → ℓ₀ ≤ L * asymptoticSpacing β →
          HasTransferGap L β (c₂ * (1 / 2 : ℝ) ^ k * m)

/-! ## Basic facts -/

/-- A gap `m` gives every smaller gap. -/
theorem HasTransferGap.mono {L : ℕ} [NeZero L] {β m m' : ℝ} (h : HasTransferGap L β m)
    (hm : m' ≤ m) : HasTransferGap L β m' := by
  intro φ hφ hor
  refine (h φ hφ hor).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (l2Norm_nonneg _ _)

/-- **IR leaf (proved, no open hypotheses).** For `0 < β < 1/7` Wilson has transfer gap
    `-log(7β)` on every `T³_L`, `L ≥ 3`. From `strongCoupling_transfer_gap_physical`. -/
theorem ir_transferGap {β : ℝ} (hβ : 0 < β) (h7 : 7 * β < 1) (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    HasTransferGap L β (-Real.log (7 * β)) := by
  intro φ hφ hor
  rw [neg_neg, Real.exp_log (by positivity)]
  exact MathIR.YM.StrongCouplingTransferGapClosure.strongCoupling_transfer_gap_physical
    hL hβ h7 φ hφ hor

/-! ## Layer 1: the target from its children -/

/-- **Layer 1 decomposition (proved).** If the scale transfer reaches a strong-coupling window
    `β_IR < 1/7`, the physical mass gap holds with `M = c₁ c₂ (-log(7 β_IR))`. The IR input is
    `ir_transferGap`, so `ScaleTransfer β_IR` is the only open child. -/
theorem physicalMassGap_of_scaleTransfer {β_IR : ℝ} (h0 : 0 < β_IR) (h7 : 7 * β_IR < 1)
    (hT : ScaleTransfer β_IR) : PhysicalMassGap := by
  obtain ⟨c₁, c₂, ℓ₀, hc₁, hc₂, hℓ₀, β₀, hstep⟩ := hT
  set m₀ : ℝ := -Real.log (7 * β_IR) with hm₀
  have hm₀_pos : 0 < m₀ := neg_pos.mpr (Real.log_neg (by positivity) h7)
  refine ⟨c₁ * c₂ * m₀, ℓ₀, by positivity, hℓ₀, β₀, fun β hβ L _ hL hphys => ?_⟩
  obtain ⟨k, β', hβ'0, hβ'le, hspace, htrans⟩ := hstep β hβ
  -- the IR gap at `β'` is at least `m₀`, because `-log(7β)` decreases in `β`
  have hIR : ∀ (L' : ℕ) [NeZero L'], 3 ≤ L' → HasTransferGap L' β' m₀ := by
    intro L' _ hL'
    refine (ir_transferGap hβ'0 (by linarith) L' hL').mono ?_
    exact neg_le_neg (Real.log_le_log (by positivity) (by linarith))
  refine (htrans m₀ hm₀_pos hIR L hL hphys).mono ?_
  -- `c₁ c₂ m₀ a(β) ≤ c₂ 2^{-k} m₀`
  have := mul_le_mul_of_nonneg_left hspace (le_of_lt (mul_pos hc₂ hm₀_pos))
  nlinarith [this]

/-! ## Layer 2: scale transfer from one-step comparisons and running

`ScaleTransfer` asks for a `k`-halving comparison in one go. Layer 2 splits it into
* `OneStep R θ β_IR` (open): one halving of the lattice, from coupling `R β` to `β`, costs a
  factor `θ(β)/2` in the gap and doubles the box floor, for every `β > β_IR`;
* `Running R θ β_IR` (open): from every large `β`, iterating `R` reaches `(0, β_IR]` after `k`
  steps with `2^{-k}` at least a fixed multiple of `a(β)` and `∏ θ` bounded below.
Both are statements about the actual Wilson transfer matrix and two real functions `R`, `θ`,
which `ScaleTransfer` lets us choose. -/

/-- Volume-uniform gap `m` at coupling `β` on every torus `T³_L` with `L ≥ 3` and `L ≥ n`. -/
def GapOn (β m : ℝ) (n : ℕ) : Prop :=
  ∀ (L : ℕ) [NeZero L], 3 ≤ L → n ≤ L → HasTransferGap L β m

/-- **Layer 2 child — one step (open).** For every `β > β_IR` and every box floor `n ≥ 3`, a
    gap `m` at the coarser coupling `R β` on boxes of at least `n` sites gives a gap
    `θ(β) m / 2` at `β` on boxes of at least `2n` sites.

    `n ≥ 3` is required: `GapOn β m n` is the same condition for every `n ≤ 3`, so without it
    the floor would never grow and the children would imply a gap on every `L ≥ 3`.

    Both sides are the actual Wilson transfer matrix at two couplings. Blocking Wilson at `β`
    does not give Wilson at `R β`, so no blocking argument proves this directly, and on `L`
    not divisible by 2 there is no blocking map at all. A provable next layer has to pass
    through the exactly blocked measure, a defined object, rather than a second Wilson
    theory. -/
def OneStep (R θ : ℝ → ℝ) (β_IR : ℝ) : Prop :=
  ∀ β : ℝ, β_IR < β → ∀ (m : ℝ) (n : ℕ), 3 ≤ n → GapOn (R β) m n →
    GapOn β (θ β * m / 2) (2 * n)

/-- **Layer 2 child — running (open, a statement about `R` and `θ` only).** From every large
    `β`, `k` steps of `R` land in `(0, β_IR]`, every earlier step stays above `β_IR`, the step
    factors multiply to at least `c₂`, and `2^{-k} ≥ c₁ a(β)`. -/
def Running (R θ : ℝ → ℝ) (β_IR : ℝ) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∃ k : ℕ,
    0 < R^[k] β ∧ R^[k] β ≤ β_IR ∧ (∀ j < k, β_IR < R^[j] β) ∧
    (∀ j < k, 0 ≤ θ (R^[j] β)) ∧
    c₂ ≤ ∏ j ∈ Finset.range k, θ (R^[j] β) ∧ c₁ * asymptoticSpacing β ≤ (1 / 2 : ℝ) ^ k

theorem GapOn.mono {β m m' : ℝ} {n : ℕ} (h : GapOn β m n) (hm : m' ≤ m) : GapOn β m' n :=
  fun L _ hL hn => (h L hL hn).mono hm

theorem GapOn.floor {β m : ℝ} {n n' : ℕ} (h : GapOn β m n) (hn : n ≤ n') : GapOn β m n' :=
  fun L _ hL hn' => h L hL (hn.trans hn')

/-- `k` one-steps compose: a gap `m` at `R^[k] β` on boxes `≥ n` gives
    `(∏ θ) m / 2^k` at `β` on boxes `≥ 2^k n`. -/
theorem gapOn_iterate {R θ : ℝ → ℝ} {β_IR : ℝ} (hO : OneStep R θ β_IR) :
    ∀ (k : ℕ) (β m : ℝ) (n : ℕ), 3 ≤ n → (∀ j < k, β_IR < R^[j] β) → GapOn (R^[k] β) m n →
      GapOn β ((∏ j ∈ Finset.range k, θ (R^[j] β)) * m * (1 / 2 : ℝ) ^ k) (2 ^ k * n) := by
  intro k
  induction k with
  | zero =>
    intro β m n _ _ h
    simpa using h
  | succ k ih =>
    intro β m n hn hj h
    have hj' : ∀ j < k, β_IR < R^[j] (R β) := fun j hjk => by
      have := hj (j + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this
    have h' : GapOn (R^[k] (R β)) m n := by
      rwa [← Function.iterate_succ_apply]
    have hR := ih (R β) m n hn hj' h'
    have hn' : 3 ≤ 2 ^ k * n := le_trans hn (Nat.le_mul_of_pos_left n (by positivity))
    have hstep := hO β (hj 0 (by omega)) _ _ hn' hR
    have hprod : ∏ j ∈ Finset.range (k + 1), θ (R^[j] β) =
        θ β * ∏ j ∈ Finset.range k, θ (R^[j] (R β)) := by
      rw [Finset.prod_range_succ', mul_comm]
      simp [Function.iterate_succ_apply]
    rw [hprod]
    have e1 : θ β * ((∏ j ∈ Finset.range k, θ (R^[j] (R β))) * m * (1 / 2 : ℝ) ^ k) / 2 =
        θ β * (∏ j ∈ Finset.range k, θ (R^[j] (R β))) * m * (1 / 2 : ℝ) ^ (k + 1) := by
      rw [pow_succ]; ring
    have e2 : 2 * (2 ^ k * n) = 2 ^ (k + 1) * n := by rw [pow_succ]; ring
    rw [e1, e2] at hstep
    exact hstep

theorem asymptoticSpacing_pos {β : ℝ} (hβ : 0 < β) : 0 < asymptoticSpacing β := by
  unfold asymptoticSpacing su2B0
  have : 0 < 11 / (24 * Real.pi ^ 2) * (4 / β) := by positivity
  exact mul_pos (Real.rpow_pos_of_pos this _) (Real.exp_pos _)

/-- **Layer 2 decomposition (proved).** One-step comparisons plus running give the scale
    transfer, with box floor `ℓ₀ = 3 / c₁` in physical units. -/
theorem scaleTransfer_of_oneStep_running {R θ : ℝ → ℝ} {β_IR : ℝ}
    (hO : OneStep R θ β_IR) (hR : Running R θ β_IR) : ScaleTransfer β_IR := by
  obtain ⟨c₁, c₂, hc₁, hc₂, β₀, hrun⟩ := hR
  refine ⟨c₁, c₂, 3 / c₁, hc₁, hc₂, by positivity, max β₀ 1, fun β hβ => ?_⟩
  have hβ0 : β₀ ≤ β := le_trans (le_max_left _ _) hβ
  have hβpos : 0 < β := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hβ)
  obtain ⟨k, hpos, hle, habove, _, hprod, hspace⟩ := hrun β hβ0
  refine ⟨k, R^[k] β, hpos, hle, hspace, fun m hm hIR L _ hL hphys => ?_⟩
  have hbase : GapOn (R^[k] β) m 3 := fun L' _ hL' _ => hIR L' hL'
  have hchain := gapOn_iterate hO k β m 3 le_rfl habove hbase
  -- the box floor: `3 · 2^k ≤ L` because `c₁ a(β) ≤ 2^{-k}` and `3/c₁ ≤ L a(β)`
  have ha := asymptoticSpacing_pos hβpos
  have hfloor : (2 : ℝ) ^ k * 3 ≤ L := by
    have h1 : (2 : ℝ) ^ k * (c₁ * asymptoticSpacing β) ≤ 1 := by
      calc (2 : ℝ) ^ k * (c₁ * asymptoticSpacing β) ≤ 2 ^ k * (1 / 2) ^ k :=
            mul_le_mul_of_nonneg_left hspace (by positivity)
        _ = 1 := by rw [← mul_pow]; norm_num
    have h2 : 3 ≤ c₁ * (L * asymptoticSpacing β) := by
      have := mul_le_mul_of_nonneg_left hphys hc₁.le
      rwa [mul_div_cancel₀ _ hc₁.ne'] at this
    nlinarith [pow_pos (two_pos : (0:ℝ) < 2) k]
  have hfloorN : 2 ^ k * 3 ≤ L := by exact_mod_cast hfloor
  refine (hchain L hL hfloorN).mono ?_
  have : c₂ * m ≤ (∏ j ∈ Finset.range k, θ (R^[j] β)) * m :=
    mul_le_mul_of_nonneg_right hprod hm.le
  have h2k : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  nlinarith [mul_le_mul_of_nonneg_right this h2k]

/-- **Layers 1 and 2 together (proved).** The target follows from a one-step comparison and
    a running statement for some coupling map `R` and step factors `θ` reaching `β_IR < 1/7`. -/
theorem physicalMassGap_of_oneStep_running {R θ : ℝ → ℝ} {β_IR : ℝ}
    (h0 : 0 < β_IR) (h7 : 7 * β_IR < 1) (hO : OneStep R θ β_IR) (hR : Running R θ β_IR) :
    PhysicalMassGap :=
  physicalMassGap_of_scaleTransfer h0 h7 (scaleTransfer_of_oneStep_running hO hR)

end MathIR.YM.GroundedMassGapTop
