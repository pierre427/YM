/-
  MathIR/YM/R2HardModeAssembly.lean
  ---------------------------------
  Bridge round 2, lane MIDDLE-H (non-zero modes and soft/hard coupling), 2026-12-01.
  `leanprover/lean4:v4.32.0`, Mathlib.

  Picture: the Haar picture throughout (`L²(sliceHaar)`, `T_norm = transferOpNorm E`, sector
  `W = centreSector E`, vectors `f` with `ψ₀ f`-type densities; see MIDDLE_Z_REPORT §2.1).  The
  hard/soft split is any per-vector orthogonal decomposition `f = g + h` in this picture: `g`
  soft means `g = ψ₀·(φ∘(Z,Y)) − ⟨ψ₀, ψ₀·(φ∘(Z,Y))⟩ψ₀` (the range of `R2ZeroModeH2.softObs`);
  `h` hard means `E_π[h/ψ₀ | σ(Z,Y)] = 0`, i.e. `h` is `L²(sliceHaar)`-orthogonal to every
  `softObs` vector (`π = ψ₀²·sliceHaar`).  It is NOT `E[h | Z] = 0` under Haar.  No invariance
  of either piece under the transfer operator is assumed, because it is false in general for
  the Wilson law.

  Part A (abstract, symmetric PSD bilinear form `ip`, linear `S`, e.g. `S = Tᴺ`):
  * `two_mul_le_of_sq_le_mul`: `c² ≤ A B`, `A, B ≥ 0` ⇒ `2c ≤ A + B`.
  * `block_assembly`: restricted contractions `‖S g‖² ≤ θ₀‖g‖²`, `‖S h‖² ≤ θ₁‖h‖²`, `⟨g, h⟩ = 0`
    and the cross (coupling) bound `⟨S g, S h⟩² ≤ ε²‖g‖²‖h‖²` with `ε² ≤ (Λ−θ₀)(Λ−θ₁)`,
    `θ₀, θ₁ ≤ Λ` give `‖S(g+h)‖² ≤ Λ‖g+h‖²`.
  * `cross_le_of_restricted`: the cross bound holds automatically with `ε² = θ₀θ₁`
    (Cauchy–Schwarz), hence
  * `coupling_free_assembly`: `‖S(g+h)‖² ≤ (θ₀ + θ₁)‖g+h‖²` with no coupling hypothesis.
  * `mstep_form_parallelogram_bound`: for a contraction `S` and `D(x) = ‖x‖² − ‖S x‖²`,
    `D(f − h) ≤ 2 D(f) + 2‖h‖²`, i.e. the BRIDGE-1 coupling hypothesis H3 holds with `K = 1`.
  * `soft_hard_split_K_one`: BRIDGE-1's `soft_hard_split` with that `K = 1` discharged.
  Part B (actual canonical objects: `transferOpNorm E`, `sliceForm`, `centreSector E`):
  * `canonical_mstep_coupling_K_one`: H3 with `K = 1` for `T_normᴺ`, unconditionally
    (uses the existing `transferOpNorm_l2_contraction`).
  * `canonical_ptc_of_split`: if every `f ∈ W` splits as soft + hard (orthogonal) with restricted
    `N`-step contractions `θ₀`, `θ₁`, `θ₀ + θ₁ ≤ θ²`, then the one-step bound
    `‖T_norm f‖² ≤ (1 − ((1−θ)/(τ+a₀)) a)²‖f‖²` on `W`.
  * `canonical_split_necessary`: conversely the target forces both restricted contractions with
    `θ₀ = θ₁ = e^{−2cτ}` on any `Soft, Hard ⊆ W` (so the split asks nothing beyond PTC).  This
    is the canonical statement of "target/PTC forces the restricted bounds"; the same fact
    appears as `R2ZeroModeH2.zeroModeH2_of_target`, `R2BackwardFixedBox.H2_of_PTC` and
    `R2BackwardFixedBox.canonical_coupling_free_forced`.
  * `R2Assembly.canonical_ptc_of_zeroModeFull_split` (separate file): `canonical_ptc_of_split`
    with `Soft` = range of `softObs E (zeroModeFull n α)` and `Hard = W ∩ Soft⊥`.
  * `canonical_gap_of_soft_hard`: the same target from the BRIDGE-1 form (general-`f` H1 and
    same-form H2), with `K = 1` already supplied.
  Part C (finite-dimensional models; obstructions, labelled as models, not the Wilson law):
  * `rankOne_iterate`, `rankOne_hard_no_gain`: a rank-one projection onto a unit vector `(s,t)`:
    the hard vector `(0,1)` has one-step restricted contraction `t²` and the same `t²` after any
    number `M ≥ 1` of steps: a one-step hard-mode gap does not iterate without invariance or
    leakage control.
  * `rankOne_threshold_sharp`: at `s = t` (45°) both restricted contractions equal `1/2`, yet
    `‖S(g+h)‖² = ‖g+h‖²`: the threshold `θ₀ + θ₁ < 1` of `coupling_free_assembly` is sharp.

  classification: derived_lemma (Part A abstract; Part B instantiation on actual canonical
  objects; Part C finite-dimensional counterexample models).  Classical.
  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - H1 (hard-mode relaxation at physical time) and H2 (zero-mode contraction) are HYPOTHESES of
    the Part B theorems; neither is proved on the Wilson law here at any coupling.
  - No zero-mode coordinate is constructed here (it is `R2ZeroModeCoordinate.zeroModeFull`,
    wired in `R2Assembly`); the existence of the orthogonal split is a hypothesis (`hsplit`)
    everywhere, including in `R2Assembly`.
  - The automatic `K = 1` concerns the BRIDGE-1 interface in which the soft Dirichlet form is the
    same `N`-step form evaluated on functions of `Z`.  An effective quotient dynamics (e.g. a
    Born–Oppenheimer generator on T³/W) would reintroduce a genuine coupling term; that is not
    treated here.
  - Part C is a two-dimensional model, not a statement about `T_norm`.
  - Per-vector statements on bounded observables; the operator-norm (density) reading is written.
  - No continuum limit, no ℓ-uniformity, no mass gap.
-/
import MathIR.YM.BridgeOneCentreEvenInvariance

set_option maxHeartbeats 400000
set_option autoImplicit false

namespace MathIR.YM.R2HardModeAssembly

open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.BridgeOneFixedBoxTransfer
open MathIR.YM.BridgeOneSoftModes
open MathIR.YM.BridgeOneCentreEvenInvariance

noncomputable section

/-! ## Part A: abstract assembly -/

/-- `c² ≤ A B` with `A, B ≥ 0` gives `2 c ≤ A + B`. -/
theorem two_mul_le_of_sq_le_mul {A B c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : c ^ 2 ≤ A * B) :
    2 * c ≤ A + B := by
  by_contra hcon
  rw [not_le] at hcon
  nlinarith [sq_nonneg (A - B)]

section Abstract

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable (ip : LinearMap.BilinForm ℝ V) (hsymm : ∀ u v, ip u v = ip v u)
  (hpsd : ∀ u, 0 ≤ ip u u)

include hsymm hpsd

/-- **Block assembly with an explicit coupling constant.**  `g` soft, `h` hard, orthogonal;
restricted contractions `θ₀, θ₁` of `S` and cross term `⟨Sg, Sh⟩² ≤ ε² ‖g‖² ‖h‖²`.  If
`θ₀, θ₁ ≤ Λ` and `ε² ≤ (Λ − θ₀)(Λ − θ₁)` then `‖S(g + h)‖² ≤ Λ ‖g + h‖²`. -/
theorem block_assembly (S : V →ₗ[ℝ] V) (g h : V) {θ₀ θ₁ ε Λ : ℝ}
    (horth : ip g h = 0)
    (hg : ip (S g) (S g) ≤ θ₀ * ip g g) (hh : ip (S h) (S h) ≤ θ₁ * ip h h)
    (hcross : (ip (S g) (S h)) ^ 2 ≤ ε ^ 2 * ip g g * ip h h)
    (h0 : θ₀ ≤ Λ) (h1 : θ₁ ≤ Λ) (hε : ε ^ 2 ≤ (Λ - θ₀) * (Λ - θ₁)) :
    ip (S (g + h)) (S (g + h)) ≤ Λ * ip (g + h) (g + h) := by
  have hP := hpsd g
  have hR := hpsd h
  have hexpS : ip (S (g + h)) (S (g + h)) =
      ip (S g) (S g) + 2 * ip (S g) (S h) + ip (S h) (S h) := by
    simp only [map_add, LinearMap.add_apply]
    rw [hsymm (S h) (S g)]; ring
  have hexp : ip (g + h) (g + h) = ip g g + ip h h := by
    simp only [map_add, LinearMap.add_apply]
    rw [hsymm h g, horth]; ring
  have hA : 0 ≤ (Λ - θ₀) * ip g g := mul_nonneg (by linarith) hP
  have hB : 0 ≤ (Λ - θ₁) * ip h h := mul_nonneg (by linarith) hR
  have hc2 : (ip (S g) (S h)) ^ 2 ≤ ((Λ - θ₀) * ip g g) * ((Λ - θ₁) * ip h h) := by
    have : ε ^ 2 * ip g g * ip h h ≤ (Λ - θ₀) * (Λ - θ₁) * ip g g * ip h h := by
      have := mul_le_mul_of_nonneg_right hε (mul_nonneg hP hR)
      nlinarith [this]
    nlinarith [hcross, this]
  have h2c := two_mul_le_of_sq_le_mul hA hB hc2
  rw [hexpS, hexp]
  nlinarith [hg, hh, h2c]

/-- The cross term is automatically bounded by the restricted contractions:
`⟨Sg, Sh⟩² ≤ θ₀ θ₁ ‖g‖² ‖h‖²` (Cauchy–Schwarz). -/
theorem cross_le_of_restricted (S : V →ₗ[ℝ] V) (g h : V) {θ₀ θ₁ : ℝ}
    (hθ₀ : 0 ≤ θ₀)
    (hg : ip (S g) (S g) ≤ θ₀ * ip g g) (hh : ip (S h) (S h) ≤ θ₁ * ip h h) :
    (ip (S g) (S h)) ^ 2 ≤ θ₀ * θ₁ * ip g g * ip h h := by
  have hcs := cauchySchwarz_form ip hsymm hpsd (S g) (S h)
  have h1 : ip (S g) (S g) * ip (S h) (S h) ≤ (θ₀ * ip g g) * (θ₁ * ip h h) :=
    mul_le_mul hg hh (hpsd _) (mul_nonneg hθ₀ (hpsd _))
  nlinarith [hcs, h1]

/-- **Coupling-free assembly.**  Restricted contractions alone give
`‖S(g + h)‖² ≤ (θ₀ + θ₁) ‖g + h‖²` for orthogonal `g, h`.  Useful when `θ₀ + θ₁ < 1`. -/
theorem coupling_free_assembly (S : V →ₗ[ℝ] V) (g h : V) {θ₀ θ₁ : ℝ}
    (hθ₀ : 0 ≤ θ₀) (hθ₁ : 0 ≤ θ₁) (horth : ip g h = 0)
    (hg : ip (S g) (S g) ≤ θ₀ * ip g g) (hh : ip (S h) (S h) ≤ θ₁ * ip h h) :
    ip (S (g + h)) (S (g + h)) ≤ (θ₀ + θ₁) * ip (g + h) (g + h) := by
  have hcross := cross_le_of_restricted ip hsymm hpsd S g h hθ₀ hg hh
  refine block_assembly ip hsymm hpsd S g h (ε := Real.sqrt (θ₀ * θ₁)) horth hg hh ?_
    (by linarith) (by linarith) ?_
  · rw [Real.sq_sqrt (mul_nonneg hθ₀ hθ₁)]; exact hcross
  · rw [Real.sq_sqrt (mul_nonneg hθ₀ hθ₁)]; ring_nf; exact le_of_eq (by ring)

/-- **The BRIDGE-1 coupling hypothesis H3 holds with `K = 1` for every contraction.**  With
`D(x) = ‖x‖² − ‖Sx‖²` and `‖Sx‖² ≤ ‖x‖²` for all `x`: `D(f − h) ≤ 2 D(f) + 2 ‖h‖²`. -/
theorem mstep_form_parallelogram_bound (S : V →ₗ[ℝ] V)
    (hcontr : ∀ x, ip (S x) (S x) ≤ ip x x) (f h : V) :
    ip (f - h) (f - h) - ip (S (f - h)) (S (f - h)) ≤
      2 * (ip f f - ip (S f) (S f)) + 2 * ip h h := by
  have hplus := hcontr (f + h)
  have hSh := hpsd (S h)
  have e1 : ip (f - h) (f - h) = ip f f - 2 * ip f h + ip h h := by
    simp only [map_sub, LinearMap.sub_apply]; rw [hsymm h f]; ring
  have e2 : ip (f + h) (f + h) = ip f f + 2 * ip f h + ip h h := by
    simp only [map_add, LinearMap.add_apply]; rw [hsymm h f]; ring
  have e3 : ip (S (f - h)) (S (f - h)) = ip (S f) (S f) - 2 * ip (S f) (S h) + ip (S h) (S h) := by
    simp only [map_sub, LinearMap.sub_apply]; rw [hsymm (S h) (S f)]; ring
  have e4 : ip (S (f + h)) (S (f + h)) = ip (S f) (S f) + 2 * ip (S f) (S h) + ip (S h) (S h) := by
    simp only [map_add, LinearMap.add_apply]; rw [hsymm (S h) (S f)]; ring
  rw [e2, e4] at hplus
  rw [e1, e3]
  nlinarith [hplus, hSh]

/-- **BRIDGE-1 soft/hard split with `K = 1` discharged.**  `f = g + h` orthogonal (`g` soft,
`h` hard), contraction `S`, `D(x) = ‖x‖² − ‖Sx‖²`.  General-`f` hard bound `γ₁ ‖h‖² ≤ D(f)` and
same-form soft bound `γ₀ ‖g‖² ≤ D(g)` give `γ₀ γ₁ ‖f‖² ≤ (γ₀ + 2γ₁ + 2) D(f)`. -/
theorem soft_hard_split_K_one (S : V →ₗ[ℝ] V) (hcontr : ∀ x, ip (S x) (S x) ≤ ip x x)
    (g h : V) {γ₀ γ₁ : ℝ} (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁) (horth : ip g h = 0)
    (hhard : γ₁ * ip h h ≤ ip (g + h) (g + h) - ip (S (g + h)) (S (g + h)))
    (hsoft : γ₀ * ip g g ≤ ip g g - ip (S g) (S g)) :
    γ₀ * γ₁ * ip (g + h) (g + h) ≤
      (γ₀ + 2 * γ₁ + 2 * 1) * (ip (g + h) (g + h) - ip (S (g + h)) (S (g + h))) := by
  have hexp : ip (g + h) (g + h) = ip h h + ip g g := by
    simp only [map_add, LinearMap.add_apply]
    rw [hsymm h g, horth]; ring
  have hcpl := mstep_form_parallelogram_bound ip hsymm hpsd S hcontr (g + h) h
  rw [add_sub_cancel_right] at hcpl
  refine soft_hard_split hγ₀ hγ₁ zero_le_one hexp.symm hhard hsoft ?_
  linarith

end Abstract

/-! ## Part B: the canonical normalized Wilson transfer operator -/

section Canonical

variable {S : SpatialSlice} {β : ℝ}

lemma iterate_eq_pow (E : PrincipalEigenpair S β) (N : ℕ) :
    ((transferOpNorm E)^[N]) = ⇑(transferOpNorm E ^ N) := (Module.End.coe_pow _ N).symm

/-- `T_normᴺ` is an `L²(sliceHaar)` contraction (from `transferOpNorm_l2_contraction`). -/
theorem canonical_pow_contraction (E : PrincipalEigenpair S β) (N : ℕ)
    (x : BoundedMeasurableObs (SpatialConfig S)) :
    sliceForm S ((transferOpNorm E ^ N) x) ((transferOpNorm E ^ N) x) ≤ sliceForm S x x := by
  simp only [sliceForm_apply, l2Inner_self_eq_l2NormSq]
  rw [← iterate_eq_pow]
  induction N generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    refine le_trans (ih _) ?_
    have h := transferOpNorm_l2_contraction E x
    rw [← l2Norm_sq, ← l2Norm_sq]
    exact pow_le_pow_left₀ (l2Norm_nonneg _ _) h 2

/-- **H3 with `K = 1` on the actual operator, unconditionally.**  With
`D_N(x) = ‖x‖² − ‖T_normᴺ x‖²` in `L²(sliceHaar)`: `D_N(f − h) ≤ 2 D_N(f) + 2 ‖h‖²`. -/
theorem canonical_mstep_coupling_K_one (E : PrincipalEigenpair S β) (N : ℕ)
    (f h : BoundedMeasurableObs (SpatialConfig S)) :
    l2NormSq (sliceHaar S) (f - h) - l2NormSq (sliceHaar S) ((transferOpNorm E)^[N] (f - h)) ≤
      2 * (l2NormSq (sliceHaar S) f - l2NormSq (sliceHaar S) ((transferOpNorm E)^[N] f)) +
        2 * l2NormSq (sliceHaar S) h := by
  have := mstep_form_parallelogram_bound (sliceForm S) sliceForm_symm sliceForm_psd
    (transferOpNorm E ^ N) (canonical_pow_contraction E N) f h
  simpa only [sliceForm_apply, l2Inner_self_eq_l2NormSq, iterate_eq_pow] using this

/-- Coupling-free assembly on the actual operator, per vector. -/
theorem canonical_coupling_free (E : PrincipalEigenpair S β) (N : ℕ)
    (g h : BoundedMeasurableObs (SpatialConfig S)) {θ₀ θ₁ : ℝ} (hθ₀ : 0 ≤ θ₀) (hθ₁ : 0 ≤ θ₁)
    (horth : l2Inner (sliceHaar S) g h = 0)
    (hg : l2NormSq (sliceHaar S) ((transferOpNorm E)^[N] g) ≤ θ₀ * l2NormSq (sliceHaar S) g)
    (hh : l2NormSq (sliceHaar S) ((transferOpNorm E)^[N] h) ≤ θ₁ * l2NormSq (sliceHaar S) h) :
    l2NormSq (sliceHaar S) ((transferOpNorm E)^[N] (g + h)) ≤
      (θ₀ + θ₁) * l2NormSq (sliceHaar S) (g + h) := by
  have := coupling_free_assembly (sliceForm S) sliceForm_symm sliceForm_psd
    (transferOpNorm E ^ N) g h hθ₀ hθ₁ (by simpa only [sliceForm_apply] using horth)
    (by simpa only [sliceForm_apply, l2Inner_self_eq_l2NormSq, iterate_eq_pow] using hg)
    (by simpa only [sliceForm_apply, l2Inner_self_eq_l2NormSq, iterate_eq_pow] using hh)
  simpa only [sliceForm_apply, l2Inner_self_eq_l2NormSq, iterate_eq_pow] using this

end Canonical

section Torus

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "μL" => sliceHaar (spatialTorus3D L)

/-- **PTC and the target gap from restricted hard/soft contractions (coupling-free).**
Hypotheses on the canonical sector `W`: every `f ∈ W` splits as `g + h` with `g ∈ Soft`,
`h ∈ Hard`, `⟨g, h⟩ = 0`; restricted `N`-step contractions `θ₀` on `Soft` (H2-res) and `θ₁` on
`Hard` (H1-res), `N = ⌈τ/a⌉₊`; and `θ₀ + θ₁ ≤ θ²` with `θ ∈ [0,1]`.  Conclusion: the one-step
bound `‖T_norm f‖² ≤ (1 − ((1−θ)/(τ+a₀)) a)²‖f‖²` on `W`.

The split hypothesis is trivially satisfiable on its own (`Soft = W`, `Hard = {0}`, `g = f`,
`h = 0`); in that case `hH2` is PTC itself on `W` and the theorem is
`canonical_target_iff_physicalTime`.  The content lies in choosing `Soft` small (functions of a
zero-mode coordinate); see `R2Assembly.canonical_ptc_of_zeroModeFull_split` for
`Soft = range (softObs E (zeroModeFull n α))`, `Hard = W ∩ Soft⊥`. -/
theorem canonical_ptc_of_split (E : PrincipalEigenpair (spatialTorus3D L) β)
    {τ a a₀ θ θ₀ θ₁ : ℝ} (hτ : 0 < τ) (ha : 0 < a) (haa : a ≤ a₀)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθ₀ : 0 ≤ θ₀) (hθ₁ : 0 ≤ θ₁) (hsum : θ₀ + θ₁ ≤ θ ^ 2)
    (Soft Hard : Set (BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))))
    (hsplit : ∀ f ∈ centreSector E, ∃ g ∈ Soft, ∃ h ∈ Hard, f = g + h ∧ l2Inner μL g h = 0)
    (hH2 : ∀ g ∈ Soft,
      l2NormSq μL ((transferOpNorm E)^[⌈τ / a⌉₊] g) ≤ θ₀ * l2NormSq μL g)
    (hH1 : ∀ h ∈ Hard,
      l2NormSq μL ((transferOpNorm E)^[⌈τ / a⌉₊] h) ≤ θ₁ * l2NormSq μL h) :
    ∀ f ∈ centreSector E,
      l2NormSq μL (transferOpNorm E f) ≤ (1 - (1 - θ) / (τ + a₀) * a) ^ 2 * l2NormSq μL f := by
  refine (canonical_target_iff_physicalTime E hτ ha haa).1 θ hθ0 hθ1 ?_
  intro f hf
  obtain ⟨g, hgS, h, hhH, rfl, horth⟩ := hsplit f hf
  have := canonical_coupling_free E ⌈τ / a⌉₊ g h hθ₀ hθ₁ horth (hH2 g hgS) (hH1 h hhH)
  exact le_trans this (mul_le_mul_of_nonneg_right hsum (l2NormSq_nonneg _ _))

/-- **Necessity (canonical version).**  The target (one-step `1 − c a` on `W`) forces both
restricted contractions (H1-res and H2-res) with `θ₀ = θ₁ = e^{−2cτ}` on any `Soft, Hard ⊆ W`;
for `τ > log 2 /(2c)` they satisfy `θ₀ + θ₁ < 1`, so `canonical_ptc_of_split` asks nothing beyond
the target.  This is the canonical statement of "target/PTC forces the restricted bounds"; the
same fact is re-proved as `R2ZeroModeH2.zeroModeH2_of_target` (Soft = softObs range),
`R2BackwardFixedBox.H2_of_PTC` (abstract, Dirichlet form) and
`R2BackwardFixedBox.canonical_coupling_free_forced` (at `k⌈τ/a⌉₊` steps). -/
theorem canonical_split_necessary (E : PrincipalEigenpair (spatialTorus3D L) β)
    {τ a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hca : c * a ≤ 1)
    (Soft Hard : Set (BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))))
    (hS : Soft ⊆ centreSector E) (hH : Hard ⊆ centreSector E)
    (h1 : ∀ f ∈ centreSector E,
      l2NormSq μL (transferOpNorm E f) ≤ (1 - c * a) ^ 2 * l2NormSq μL f) :
    (∀ g ∈ Soft, l2NormSq μL ((transferOpNorm E)^[⌈τ / a⌉₊] g) ≤
        Real.exp (-(c * τ)) ^ 2 * l2NormSq μL g) ∧
    (∀ h ∈ Hard, l2NormSq μL ((transferOpNorm E)^[⌈τ / a⌉₊] h) ≤
        Real.exp (-(c * τ)) ^ 2 * l2NormSq μL h) := by
  have hP := canonical_physicalTime_of_gap E (τ := τ) ha hc hca h1
  exact ⟨fun g hg => hP g (hS hg), fun h hh => hP h (hH hh)⟩

/-- **The target gap from the BRIDGE-1 form, with `K = 1` supplied.**  On `W`, with
`D(x) = ‖x‖² − ‖T_normᴺ x‖²`, `N = ⌈τ/a⌉₊`: if every `f ∈ W` splits orthogonally as `g + h`
with the general-`f` hard bound `γ₁ ‖h‖² ≤ D(f)` and the same-form soft bound
`γ₀ ‖g‖² ≤ D(g)`, then `‖T_norm f‖² ≤ (1 − ((1 − θ)/(τ + a₀)) a)² ‖f‖²` for any
`θ ∈ [0,1]` with `1 − γ ≤ θ²`, `γ = γ₀γ₁/(γ₀ + 2γ₁ + 2)`. -/
theorem canonical_gap_of_soft_hard (E : PrincipalEigenpair (spatialTorus3D L) β)
    {τ a a₀ θ γ₀ γ₁ : ℝ} (hτ : 0 < τ) (ha : 0 < a) (haa : a ≤ a₀)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hθγ : 1 - γ₀ * γ₁ / (γ₀ + 2 * γ₁ + 2) ≤ θ ^ 2)
    (hsplit : ∀ f ∈ centreSector E, ∃ g h : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)),
      f = g + h ∧ l2Inner μL g h = 0 ∧
      γ₁ * l2NormSq μL h ≤ l2NormSq μL f - l2NormSq μL ((transferOpNorm E)^[⌈τ / a⌉₊] f) ∧
      γ₀ * l2NormSq μL g ≤ l2NormSq μL g - l2NormSq μL ((transferOpNorm E)^[⌈τ / a⌉₊] g)) :
    ∀ f ∈ centreSector E,
      l2NormSq μL (transferOpNorm E f) ≤ (1 - (1 - θ) / (τ + a₀) * a) ^ 2 * l2NormSq μL f := by
  refine (canonical_target_iff_physicalTime E hτ ha haa).1 θ hθ0 hθ1 ?_
  intro f hf
  obtain ⟨g, h, rfl, horth, hhard, hsoft⟩ := hsplit f hf
  set N := ⌈τ / a⌉₊
  have key := soft_hard_split_K_one (sliceForm (spatialTorus3D L)) sliceForm_symm sliceForm_psd
    (transferOpNorm E ^ N) (canonical_pow_contraction E N) g h hγ₀ hγ₁
    (by simpa only [sliceForm_apply] using horth)
    (by simpa only [sliceForm_apply, l2Inner_self_eq_l2NormSq, iterate_eq_pow] using hhard)
    (by simpa only [sliceForm_apply, l2Inner_self_eq_l2NormSq, iterate_eq_pow] using hsoft)
  simp only [sliceForm_apply, l2Inner_self_eq_l2NormSq, ← iterate_eq_pow] at key
  set F := l2NormSq μL (g + h)
  set G := l2NormSq μL ((transferOpNorm E)^[N] (g + h))
  have hden : 0 < γ₀ + 2 * γ₁ + 2 * 1 := by linarith
  have hF : 0 ≤ F := l2NormSq_nonneg _ _
  -- γ F ≤ F − G, γ = γ₀γ₁/(γ₀+2γ₁+2)
  have hγF : γ₀ * γ₁ / (γ₀ + 2 * γ₁ + 2) * F ≤ F - G := by
    have e : γ₀ * γ₁ / (γ₀ + 2 * γ₁ + 2) * F = (γ₀ * γ₁ * F) / (γ₀ + 2 * γ₁ + 2 * 1) := by
      ring
    rw [e, div_le_iff₀ hden]; linarith
  have : G ≤ (1 - γ₀ * γ₁ / (γ₀ + 2 * γ₁ + 2)) * F := by nlinarith
  exact le_trans this (mul_le_mul_of_nonneg_right hθγ hF)

end Torus

/-! ## Part C: two-dimensional model obstructions (not the Wilson law) -/

section Model

/-- Rank-one orthogonal projection of `ℝ²` onto the unit vector `(s, t)`. -/
def rankOne (s t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (s * (s * x.1 + t * x.2), t * (s * x.1 + t * x.2))

/-- Euclidean squared norm on `ℝ²`. -/
def nsq (x : ℝ × ℝ) : ℝ := x.1 ^ 2 + x.2 ^ 2

theorem rankOne_idem {s t : ℝ} (hu : s ^ 2 + t ^ 2 = 1) (x : ℝ × ℝ) :
    rankOne s t (rankOne s t x) = rankOne s t x := by
  unfold rankOne
  ext
  · simp only; linear_combination s * (s * x.1 + t * x.2) * hu
  · simp only; linear_combination t * (s * x.1 + t * x.2) * hu

theorem rankOne_iterate {s t : ℝ} (hu : s ^ 2 + t ^ 2 = 1) (x : ℝ × ℝ) :
    ∀ M : ℕ, 1 ≤ M → (rankOne s t)^[M] x = rankOne s t x := by
  intro M hM
  induction M with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; rfl
    · rw [Function.iterate_succ_apply', ih hn, rankOne_idem hu]

/-- **A one-step hard-mode gap does not iterate.**  The hard unit vector `(0,1)` is contracted
to squared norm `t²` by one step and by every `M ≥ 1` steps, while the soft-overlapping
direction `(s,t)` is exactly invariant.  With `t² = 1 − c a` the `M`-step restricted
contraction stays `1 − c a → 1`, however large `M ≈ τ/a` is. -/
theorem rankOne_hard_no_gain {s t : ℝ} (hu : s ^ 2 + t ^ 2 = 1) (M : ℕ) (hM : 1 ≤ M) :
    nsq ((rankOne s t)^[M] (0, 1)) = t ^ 2 * nsq (0, 1) ∧
    rankOne s t (s, t) = (s, t) := by
  refine ⟨?_, ?_⟩
  · rw [rankOne_iterate hu _ M hM]
    unfold nsq rankOne
    simp only
    linear_combination t ^ 2 * hu
  · unfold rankOne
    ext
    · simp only; linear_combination s * hu
    · simp only; linear_combination t * hu

/-- **The threshold `θ₀ + θ₁ < 1` is sharp.**  At 45° the soft vector `g = (1,0)` and the hard
vector `h = (0,1)` are orthogonal with restricted contractions `θ₀ = θ₁ = 1/2`, yet
`g + h` is not contracted at all. -/
theorem rankOne_threshold_sharp :
    let s := Real.sqrt 2 / 2
    nsq (rankOne s s (1, 0)) = (1 / 2) * nsq (1, 0) ∧
    nsq (rankOne s s (0, 1)) = (1 / 2) * nsq (0, 1) ∧
    (1 : ℝ) * 0 + 0 * 1 = 0 ∧
    nsq (rankOne s s (1, 1)) = 1 * nsq (1, 1) := by
  intro s
  have hs : s ^ 2 = 1 / 2 := by
    show (Real.sqrt 2 / 2) ^ 2 = 1 / 2
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  refine ⟨?_, ?_, by ring, ?_⟩ <;> unfold nsq rankOne <;> simp only <;>
    nlinarith [hs]

end Model

end

/-! ## Axiom audit -/

#print axioms two_mul_le_of_sq_le_mul
#print axioms block_assembly
#print axioms cross_le_of_restricted
#print axioms coupling_free_assembly
#print axioms mstep_form_parallelogram_bound
#print axioms soft_hard_split_K_one
#print axioms canonical_pow_contraction
#print axioms canonical_mstep_coupling_K_one
#print axioms canonical_coupling_free
#print axioms canonical_ptc_of_split
#print axioms canonical_gap_of_soft_hard
#print axioms canonical_split_necessary
#print axioms rankOne_idem
#print axioms rankOne_iterate
#print axioms rankOne_hard_no_gain
#print axioms rankOne_threshold_sharp

end MathIR.YM.R2HardModeAssembly
