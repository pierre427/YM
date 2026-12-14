/-
  MathIR/YM/BridgeOneFixedBoxTransfer.lean
  ----------------------------------------
  BRIDGE-1, option (d) of RS-4: the transfer operator `T` directly, in a periodic box of fixed
  physical side `ℓ` (`L = ⌈ℓ/a⌉`) along `β(a) → ∞`.  `leanprover/lean4:v4.32.0`, Mathlib.

  Main results.
  Part A (abstract; any real module with a symmetric positive-semidefinite bilinear form `ip`
  and any `ip`-symmetric linear `T`; no positivity of `T`, no projection, per vector):
  * `cauchySchwarz_form`, `iter_logConvex`: `s_k = ip(Tᵏx, Tᵏx)` satisfies
    `s_{k+1}² ≤ s_k s_{k+2}`.
  * `logConvex_pow_chain`: `s₁ⁿ⁺¹ ≤ s₀ⁿ s_{n+1}`.
  * `one_step_of_N_step`: if `s_N ≤ θ² s₀` (`0 ≤ θ ≤ 1`, `N ≥ 1`) then
    `s₁ ≤ (1 − (1 − θ)/N)² s₀`.  A contraction by `θ` after `N` steps forces a one-step
    contraction with gap at least `(1 − θ)/N`.
  * `one_step_of_dirichlet_N_step`: the Dirichlet-form version: `s₀ − s_M ≥ γ s₀`
    (= `⟨x, (1 − T^{2M}) x⟩ ≥ γ ‖x‖²`) gives `s₁ ≤ (1 − γ/(2M))² s₀`.
  * `N_step_of_one_step`: the converse on a `T`-invariant set.
  * `fixedBox_gap_of_physicalTime`: along a mesh `a ∈ (0, a₀]` with `N = ⌈τ/a⌉₊` (fixed
    physical time `τ`): `s_N ≤ θ² s₀` gives `s₁ ≤ (1 − c a)² s₀` with `c = (1 − θ)/(τ + a₀)`,
    independent of `a`.
  * `physicalTime_of_fixedBox_gap`: conversely, a one-step gap `c a` on an invariant set gives
    `s_N ≤ exp(−c τ)² s₀` (plain iteration, no log-convexity).
  Together (abstract): on a `T`-invariant set, the target `1 − ‖T − P₀‖ ≥ c(ℓ) a` is
  equivalent, up to the explicit constants above, to an `a`-independent contraction at fixed
  physical time `τ`.  Only the direction PTC ⇒ one-step bound is instantiated on the canonical
  `T_norm` (Part B, Haar picture); invariance of the sector and the converse on the canonical
  objects are written, not formalized.
  Part B (actual objects of `CanonicalTransferOperatorVacuum`):
  * `sliceForm`: the `L²(sliceHaar)` inner product as a bilinear form;
    `transferOpNorm_symm_form`: `T_norm = r₀⁻¹ T` is symmetric for it.
  * `canonical_one_step_of_physicalTime`: for every bounded observable `f`, every `N ≥ 1` and
    `θ ∈ [0,1]`, `‖T_normᴺ f‖² ≤ θ² ‖f‖²` implies `‖T_norm f‖² ≤ (1 − (1−θ)/N)² ‖f‖²`.
  Part C (abstract arithmetic / Gaussian reference):
  * `pinned_comparator_slack`: if `E_T ≥ c a V`, `EVar_pin ≤ K/(β L)`, `V ≥ v₀`, `L ≥ ℓ/a`, then
    `EVar_pin ≤ (K/(c ℓ v₀ β)) E_T`: the pinned-slice comparator has unbounded slack as `β → ∞`.
  * `maxwell_mode_physicalTime`: a Gaussian mode with `cosh E ≤ 3` and `sinh E ≥ 4/L` (the
    lowest non-zero Maxwell mode; higher modes have larger `E`), run for `N ≥ τ L/ℓ` lattice
    steps, decays by `exp(−E N) ≤ exp(−4τ/(3ℓ))`.  With `L = ⌈ℓ/a⌉` take `N = ⌈τL/ℓ⌉`;
    `N = ⌈τ/a⌉` need not satisfy `N ≥ τL/ℓ`.

  classification: derived_lemma (Part A abstract spectral arithmetic; Part B instantiation on
  the canonical normalized Wilson transfer operator; Part C abstract / Gaussian arithmetic).
  Classical.  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - No transfer gap at weak coupling, in any box.  The physical-time contraction hypothesis
    (`s_N ≤ θ² s₀` with `θ < 1` independent of `a`) is NOT proved for the Wilson law; the
    report names it PTC and reduces it to named hypotheses, which are open.
  - No sector statement on the actual operator: invariance of the centre-even, gauge-invariant,
    `ψ₀`-orthogonal sector under `T_norm` is used only in the abstract converse and is written,
    not formalized, for the canonical objects.
  - The hypotheses of `pinned_comparator_slack` are not verified on the Wilson law.
  - `maxwell_mode_physicalTime` is the Gaussian reference model; `cosh E ≤ 3`,
    `sinh E ≥ 4/L` are inputs (true for the Maxwell modes by the written identification in
    `BridgeOneMaxwellChain`), not derived here.
  - No continuum limit, no physical-units Hamiltonian, no mass gap.
-/
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import MathIR.YM.CanonicalTransferOperatorVacuum

set_option maxHeartbeats 400000
set_option autoImplicit false

namespace MathIR.YM.BridgeOneFixedBoxTransfer

open Filter Topology
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.OsterwalderSeiler

noncomputable section

/-! ## Part A: abstract one-step / N-step equivalence -/

section Abstract

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem cauchySchwarz_form (ip : LinearMap.BilinForm ℝ V) (hsymm : ∀ u v, ip u v = ip v u)
    (hpsd : ∀ u, 0 ≤ ip u u) (u v : V) : (ip u v) ^ 2 ≤ ip u u * ip v v := by
  have h : ∀ t : ℝ, 0 ≤ ip v v * (t * t) + (2 * ip u v) * t + ip u u := by
    intro t
    have h1 := hpsd (u + t • v)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h1
    rw [hsymm v u] at h1
    nlinarith [h1]
  have hd := discrim_le_zero h
  unfold discrim at hd
  nlinarith [hd]

/-- Log-convexity of the iterate norms of a symmetric operator. -/
theorem iter_logConvex (ip : LinearMap.BilinForm ℝ V) (hsymm : ∀ u v, ip u v = ip v u)
    (hpsd : ∀ u, 0 ≤ ip u u) (T : V →ₗ[ℝ] V) (hT : ∀ u v, ip (T u) v = ip u (T v))
    (x : V) (k : ℕ) :
    (ip (T^[k + 1] x) (T^[k + 1] x)) ^ 2 ≤
      ip (T^[k] x) (T^[k] x) * ip (T^[k + 2] x) (T^[k + 2] x) := by
  have h1 : ip (T^[k + 1] x) (T^[k + 1] x) = ip (T^[k] x) (T^[k + 2] x) := by
    rw [Function.iterate_succ_apply', hT, ← Function.iterate_succ_apply' T,
      ← Function.iterate_succ_apply' T]
  rw [h1]
  exact cauchySchwarz_form ip hsymm hpsd _ _

lemma logConvex_ratio (s : ℕ → ℝ) (hs : ∀ k, 0 ≤ s k)
    (h : ∀ k, s (k + 1) ^ 2 ≤ s k * s (k + 2)) : ∀ n, s 1 * s n ≤ s 0 * s (n + 1) := by
  intro n
  induction n with
  | zero => simp [mul_comm]
  | succ n ih =>
    rcases (hs (n + 1)).lt_or_eq with hpos | hzero
    · have e1 : s 1 * (s (n + 1) * s (n + 1)) ≤ s 1 * (s n * s (n + 2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [h n]) (hs 1)
      have e2 : s 1 * s n * s (n + 2) ≤ s 0 * s (n + 1) * s (n + 2) :=
        mul_le_mul_of_nonneg_right ih (hs (n + 2))
      have e3 : s (n + 1) * (s 1 * s (n + 1)) ≤ s (n + 1) * (s 0 * s (n + 2)) := by
        nlinarith [e1, e2]
      exact le_of_mul_le_mul_left e3 hpos
    · rw [← hzero, mul_zero]
      exact mul_nonneg (hs 0) (hs _)

theorem logConvex_pow_chain (s : ℕ → ℝ) (hs : ∀ k, 0 ≤ s k)
    (h : ∀ k, s (k + 1) ^ 2 ≤ s k * s (k + 2)) : ∀ n, s 1 ^ (n + 1) ≤ s 0 ^ n * s (n + 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hr := logConvex_ratio s hs h (n + 1)
    calc s 1 ^ (n + 1 + 1) = s 1 * s 1 ^ (n + 1) := by ring
      _ ≤ s 1 * (s 0 ^ n * s (n + 1)) := mul_le_mul_of_nonneg_left ih (hs 1)
      _ = s 0 ^ n * (s 1 * s (n + 1)) := by ring
      _ ≤ s 0 ^ n * (s 0 * s (n + 1 + 1)) :=
          mul_le_mul_of_nonneg_left hr (pow_nonneg (hs 0) n)
      _ = s 0 ^ (n + 1) * s (n + 1 + 1) := by ring

/-- Scalar root step: from `s₁ᴺ ≤ s₀ᴺ⁻¹ s_N` and `s_N ≤ θ² s₀` to a one-step bound. -/
lemma scalar_one_step {s0 s1 sN θ : ℝ} {N : ℕ} (hN : 1 ≤ N) (h0 : 0 ≤ s0) (h1 : 0 ≤ s1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hchain : s1 ^ N ≤ s0 ^ (N - 1) * sN) (hN' : sN ≤ θ ^ 2 * s0) :
    s1 ≤ (1 - (1 - θ) / N) ^ 2 * s0 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set r := 1 - (1 - θ) / N with hr
  have hfrac : (1 - θ) / N ≤ 1 := by
    rw [div_le_one hNpos]
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hr0 : 0 ≤ r := by rw [hr]; linarith
  -- Bernoulli: θ ≤ r^N
  have hbern : θ ≤ r ^ N := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -((1 - θ) / N) by
      have : 0 ≤ (1 - θ) / N := div_nonneg (by linarith) hNpos.le
      linarith) N
    have : 1 + (N : ℝ) * -((1 - θ) / N) = θ := by field_simp; ring
    rw [this] at hb
    have : 1 + -((1 - θ) / N) = r := by rw [hr]; ring
    rwa [this] at hb
  have hθN : θ ^ 2 ≤ (r ^ 2) ^ N := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ hθ0 hbern 2
  have hNsub : s0 ^ (N - 1) * s0 = s0 ^ N := by
    rw [← pow_succ]; congr 1; omega
  have key : s1 ^ N ≤ (r ^ 2 * s0) ^ N := by
    calc s1 ^ N ≤ s0 ^ (N - 1) * sN := hchain
      _ ≤ s0 ^ (N - 1) * (θ ^ 2 * s0) :=
          mul_le_mul_of_nonneg_left hN' (pow_nonneg h0 _)
      _ = θ ^ 2 * s0 ^ N := by rw [← hNsub]; ring
      _ ≤ (r ^ 2) ^ N * s0 ^ N := mul_le_mul_of_nonneg_right hθN (pow_nonneg h0 _)
      _ = (r ^ 2 * s0) ^ N := by rw [mul_pow]
  exact (pow_le_pow_iff_left₀ h1 (by positivity) (by omega)).mp key

variable (ip : LinearMap.BilinForm ℝ V) (hsymm : ∀ u v, ip u v = ip v u)
  (hpsd : ∀ u, 0 ≤ ip u u) (T : V →ₗ[ℝ] V) (hT : ∀ u v, ip (T u) v = ip u (T v))
include hsymm hpsd hT

/-- **N-step contraction forces one-step contraction** (symmetric `T`, per vector). -/
theorem one_step_of_N_step (x : V) {N : ℕ} (hN : 1 ≤ N) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (h : ip (T^[N] x) (T^[N] x) ≤ θ ^ 2 * ip x x) :
    ip (T x) (T x) ≤ (1 - (1 - θ) / N) ^ 2 * ip x x := by
  set s : ℕ → ℝ := fun k => ip (T^[k] x) (T^[k] x) with hs
  have hchain := logConvex_pow_chain s (fun k => hpsd _)
    (fun k => iter_logConvex ip hsymm hpsd T hT x k) (N - 1)
  have hN1 : N - 1 + 1 = N := by omega
  rw [hN1] at hchain
  exact scalar_one_step hN (hpsd x) (hpsd (T x)) hθ0 hθ1 hchain h

/-- **Dirichlet-form version.**  `s₀ − s_M ≥ γ s₀` (i.e. `⟨x,(1 − T^{2M})x⟩ ≥ γ ⟨x,x⟩` by
symmetry) gives `s₁ ≤ (1 − γ/(2M))² s₀`. -/
theorem one_step_of_dirichlet_N_step (x : V) {M : ℕ} (hM : 1 ≤ M) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (h : γ * ip x x ≤ ip x x - ip (T^[M] x) (T^[M] x)) :
    ip (T x) (T x) ≤ (1 - γ / (2 * M)) ^ 2 * ip x x := by
  have hθ : ip (T^[M] x) (T^[M] x) ≤ (1 - γ / 2) ^ 2 * ip x x := by
    have : (1 - γ) * ip x x ≤ (1 - γ / 2) ^ 2 * ip x x :=
      mul_le_mul_of_nonneg_right (by nlinarith) (hpsd x)
    linarith
  have h2 := one_step_of_N_step ip hsymm hpsd T hT x hM (by linarith) (by linarith) hθ
  have : (1 - (1 - (1 - γ / 2)) / (M : ℝ)) = 1 - γ / (2 * M) := by
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    field_simp; ring
  rwa [this] at h2

omit hsymm hpsd hT in
/-- **Converse**: a one-step contraction on a `T`-invariant set iterates. -/
theorem N_step_of_one_step (W : Set V) (hW : ∀ y ∈ W, T y ∈ W) {ρ : ℝ}
    (h1 : ∀ y ∈ W, ip (T y) (T y) ≤ ρ ^ 2 * ip y y) :
    ∀ x ∈ W, ∀ N : ℕ, ip (T^[N] x) (T^[N] x) ≤ (ρ ^ N) ^ 2 * ip x x := by
  intro x hx N
  have hmem : ∀ n, T^[n] x ∈ W := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact hW _ ih
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc ip (T (T^[n] x)) (T (T^[n] x)) ≤ ρ ^ 2 * ip (T^[n] x) (T^[n] x) := h1 _ (hmem n)
      _ ≤ ρ ^ 2 * ((ρ ^ n) ^ 2 * ip x x) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (ρ ^ (n + 1)) ^ 2 * ip x x := by ring

/-- **Fixed physical time ⇒ order-`a` gap.**  Mesh `a ∈ (0, a₀]`, physical time `τ > 0`,
`N = ⌈τ/a⌉₊` lattice steps.  If `s_N ≤ θ² s₀` with `θ ∈ [0,1]`, then
`s₁ ≤ (1 − c a)² s₀` with `c = (1 − θ)/(τ + a₀)` independent of `a`. -/
theorem fixedBox_gap_of_physicalTime (x : V) {τ a a₀ θ : ℝ} (hτ : 0 < τ) (ha : 0 < a)
    (haa : a ≤ a₀) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (h : ip (T^[⌈τ / a⌉₊] x) (T^[⌈τ / a⌉₊] x) ≤ θ ^ 2 * ip x x) :
    ip (T x) (T x) ≤ (1 - (1 - θ) / (τ + a₀) * a) ^ 2 * ip x x := by
  have hNpos : 1 ≤ ⌈τ / a⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
  have h1 := one_step_of_N_step ip hsymm hpsd T hT x hNpos hθ0 hθ1 h
  set N : ℝ := (⌈τ / a⌉₊ : ℝ) with hNdef
  have hN1 : (1 : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hNpos
  have hNle : N ≤ (τ + a₀) / a := by
    have := Nat.ceil_lt_add_one (show 0 ≤ τ / a by positivity)
    have h2 : τ / a + 1 ≤ (τ + a₀) / a := by
      have : 1 ≤ a₀ / a := by rw [le_div_iff₀ ha]; linarith
      rw [add_div]; linarith
    linarith
  have hfrac : (1 - θ) / (τ + a₀) * a ≤ (1 - θ) / N := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by linarith)]
    have : N * a ≤ τ + a₀ := by rwa [le_div_iff₀ ha] at hNle
    nlinarith
  have hfrac1 : (1 - θ) / N ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hca0 : 0 ≤ (1 - θ) / (τ + a₀) * a := by
    have : 0 < τ + a₀ := by linarith
    positivity
  have hsq : (1 - (1 - θ) / N) ^ 2 ≤ (1 - (1 - θ) / (τ + a₀) * a) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  exact le_trans h1 (mul_le_mul_of_nonneg_right hsq (hpsd x))

omit hsymm hT in
/-- **Order-`a` gap ⇒ fixed physical time contraction** (on a `T`-invariant set). -/
theorem physicalTime_of_fixedBox_gap (W : Set V) (hW : ∀ y ∈ W, T y ∈ W) {τ a c : ℝ}
    (ha : 0 < a) (hc : 0 ≤ c) (hca : c * a ≤ 1)
    (h1 : ∀ y ∈ W, ip (T y) (T y) ≤ (1 - c * a) ^ 2 * ip y y) :
    ∀ x ∈ W, ip (T^[⌈τ / a⌉₊] x) (T^[⌈τ / a⌉₊] x) ≤ Real.exp (-(c * τ)) ^ 2 * ip x x := by
  intro x hx
  have h := N_step_of_one_step ip T W hW h1 x hx ⌈τ / a⌉₊
  refine le_trans h (mul_le_mul_of_nonneg_right ?_ (hpsd x))
  apply pow_le_pow_left₀ (pow_nonneg (by linarith) _)
  have hb : 1 - c * a ≤ Real.exp (-(c * a)) := by
    have := Real.add_one_le_exp (-(c * a)); linarith
  calc (1 - c * a) ^ ⌈τ / a⌉₊ ≤ Real.exp (-(c * a)) ^ ⌈τ / a⌉₊ :=
        pow_le_pow_left₀ (by linarith) hb _
    _ = Real.exp (⌈τ / a⌉₊ * -(c * a)) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp (-(c * τ)) := by
        apply Real.exp_le_exp.mpr
        have hce : τ / a ≤ (⌈τ / a⌉₊ : ℝ) := Nat.le_ceil _
        have : τ ≤ (⌈τ / a⌉₊ : ℝ) * a := by rwa [div_le_iff₀ ha] at hce
        nlinarith

end Abstract

/-! ## Part B: the canonical normalized Wilson transfer operator -/

section Canonical

variable {S : SpatialSlice} {β : ℝ}

/-- The `L²(sliceHaar)` inner product as a bilinear form on bounded observables. -/
def sliceForm (S : SpatialSlice) :
    LinearMap.BilinForm ℝ (BoundedMeasurableObs (SpatialConfig S)) :=
  LinearMap.mk₂ ℝ (l2Inner (sliceHaar S))
    (fun f g h => l2Inner_add_left _ f g h) (fun r f g => l2Inner_smul_left _ r f g)
    (fun f g h => l2Inner_add_right _ f g h) (fun r f g => l2Inner_smul_right _ r f g)

@[simp] lemma sliceForm_apply (f g : BoundedMeasurableObs (SpatialConfig S)) :
    sliceForm S f g = l2Inner (sliceHaar S) f g := rfl

lemma sliceForm_symm (f g : BoundedMeasurableObs (SpatialConfig S)) :
    sliceForm S f g = sliceForm S g f := by
  simp only [sliceForm_apply]; exact l2Inner_comm _ f g

lemma sliceForm_psd (f : BoundedMeasurableObs (SpatialConfig S)) : 0 ≤ sliceForm S f f := by
  rw [sliceForm_apply, l2Inner_self_eq_l2NormSq]; exact l2NormSq_nonneg _ f

theorem transferOpNorm_symm_form (E : PrincipalEigenpair S β)
    (f g : BoundedMeasurableObs (SpatialConfig S)) :
    sliceForm S (transferOpNorm E f) g = sliceForm S f (transferOpNorm E g) := by
  simp only [sliceForm_apply]; exact (transferOpNorm_selfAdjoint E f g).symm

/-- **Physical-time contraction ⇒ one-step contraction, on the canonical operator.**  For every
bounded observable `f` (in particular every `f` in the centre-even, gauge-invariant,
`ψ₀`-orthogonal sector), every `N ≥ 1` and `θ ∈ [0,1]`. -/
theorem canonical_one_step_of_physicalTime (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) {N : ℕ} (hN : 1 ≤ N) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (h : l2NormSq (sliceHaar S) ((transferOpNorm E)^[N] f) ≤ θ ^ 2 * l2NormSq (sliceHaar S) f) :
    l2NormSq (sliceHaar S) (transferOpNorm E f) ≤
      (1 - (1 - θ) / N) ^ 2 * l2NormSq (sliceHaar S) f := by
  have := one_step_of_N_step (sliceForm S) sliceForm_symm sliceForm_psd (transferOpNorm E)
    (transferOpNorm_symm_form E) f hN hθ0 hθ1 (by
      simpa only [sliceForm_apply, l2Inner_self_eq_l2NormSq] using h)
  simpa only [sliceForm_apply, l2Inner_self_eq_l2NormSq] using this

end Canonical

/-! ## Part C: comparator slack and Gaussian reference -/

/-- **Pinned-slice comparator slack (abstract).**  If the target holds on an observable
(`E_T ≥ c a V`), its pinned conditional variance obeys the heat-bath bound `EVar ≤ K/(β L)`,
`V ≥ v₀ > 0`, and `L ≥ ℓ/a`, then `EVar ≤ (K/(c ℓ v₀ β)) · E_T`; the slack of the comparator
`E_T ≥ (2/3) EVar` grows like `β`. -/
theorem pinned_comparator_slack {ET EV V K c a ℓ v₀ β L : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hℓ : 0 < ℓ) (hv : 0 < v₀) (hβ : 0 < β) (hL : ℓ / a ≤ L)
    (hT : c * a * V ≤ ET) (hEV : EV ≤ K / (β * L)) (hV : v₀ ≤ V) (hK : 0 ≤ K) :
    EV ≤ K / (c * ℓ * v₀ * β) * ET := by
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hLa : ℓ ≤ L * a := by rwa [div_le_iff₀ ha] at hL
  have h1 : K / (β * L) ≤ K / (c * ℓ * v₀ * β) * (c * a * v₀) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : K * (c * ℓ * v₀ * β) ≤ K * (c * a * v₀) * (β * L) := by
      have e : K * (c * a * v₀) * (β * L) = K * (c * v₀ * β) * (L * a) := by ring
      rw [e]
      have e2 : K * (c * ℓ * v₀ * β) = K * (c * v₀ * β) * ℓ := by ring
      rw [e2]
      exact mul_le_mul_of_nonneg_left hLa (by positivity)
    linarith
  have h2 : c * a * v₀ ≤ ET := le_trans (mul_le_mul_of_nonneg_left hV (by positivity)) hT
  have h3 : 0 ≤ K / (c * ℓ * v₀ * β) := by positivity
  calc EV ≤ K / (β * L) := hEV
    _ ≤ K / (c * ℓ * v₀ * β) * (c * a * v₀) := h1
    _ ≤ K / (c * ℓ * v₀ * β) * ET := mul_le_mul_of_nonneg_left h2 h3

lemma sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  have hmono : MonotoneOn (fun y => y * Real.cosh y - Real.sinh y) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_id.mul Real.continuous_cosh |>.sub Real.continuous_sinh).continuousOn
    · intro y _
      exact ((differentiableAt_id.mul (Real.differentiable_cosh y)).sub
        (Real.differentiable_sinh y)).differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have : deriv (fun y => y * Real.cosh y - Real.sinh y) y = y * Real.sinh y := by
        have hd : HasDerivAt (fun y => y * Real.cosh y - Real.sinh y)
            (1 * Real.cosh y + y * Real.sinh y - Real.cosh y) y :=
          ((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
        rw [hd.deriv]; ring
      rw [this]
      exact mul_nonneg (le_of_lt hy) (Real.sinh_nonneg_iff.mpr (le_of_lt hy))
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp at this
  linarith

/-- **Gaussian reference: the lowest non-zero Maxwell mode contracts at fixed physical time.**
A mode with `cosh E ≤ 3` and `sinh E ≥ 4/L` (the lowest mode; the 3D dispersion reaches
`cosh E` up to `7`, and higher modes have larger `E`, which is written, not covered here), run
for `N ≥ τ L/ℓ` lattice steps, decays by `exp(−E N) ≤ exp(−4τ/(3ℓ))`, independent of the mesh.
With `L = ⌈ℓ/a⌉` use `N = ⌈τL/ℓ⌉` (`N = ⌈τ/a⌉` can violate `N ≥ τL/ℓ`).  The zero mode
`E = 0` is outside this lemma (it needs `E > 0`); trivially `exp(0) = 1`, no decay. -/
theorem maxwell_mode_physicalTime {E L N τ ℓ : ℝ} (hE : 0 < E) (hL : 0 < L) (hℓ : 0 < ℓ)
    (hτ : 0 ≤ τ) (hc : Real.cosh E ≤ 3) (hs : 4 / L ≤ Real.sinh E) (hN : τ * L / ℓ ≤ N) :
    Real.exp (-(E * N)) ≤ Real.exp (-(4 * τ / (3 * ℓ))) := by
  apply Real.exp_le_exp.mpr
  have hEL : 4 / (3 * L) ≤ E := by
    have h1 := sinh_le_mul_cosh hE.le
    have hcpos : 0 < Real.cosh E := Real.cosh_pos E
    have : 4 / L ≤ E * 3 := le_trans hs (le_trans h1 (mul_le_mul_of_nonneg_left hc hE.le))
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hL] at this
    linarith
  have hN0 : 0 ≤ N := le_trans (by positivity) hN
  have : 4 * τ / (3 * ℓ) ≤ E * N := by
    calc 4 * τ / (3 * ℓ) = 4 / (3 * L) * (τ * L / ℓ) := by field_simp
      _ ≤ E * N := mul_le_mul hEL hN (by positivity) hE.le
  linarith

end

/-! ## Axiom audit -/

#print axioms cauchySchwarz_form
#print axioms iter_logConvex
#print axioms logConvex_pow_chain
#print axioms scalar_one_step
#print axioms one_step_of_N_step
#print axioms one_step_of_dirichlet_N_step
#print axioms N_step_of_one_step
#print axioms fixedBox_gap_of_physicalTime
#print axioms physicalTime_of_fixedBox_gap
#print axioms transferOpNorm_symm_form
#print axioms canonical_one_step_of_physicalTime
#print axioms pinned_comparator_slack
#print axioms maxwell_mode_physicalTime

end MathIR.YM.BridgeOneFixedBoxTransfer
