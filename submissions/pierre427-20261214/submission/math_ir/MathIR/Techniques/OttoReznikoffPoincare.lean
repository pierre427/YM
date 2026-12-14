/-
  MathIR/Techniques/OttoReznikoffPoincare.lean
  --------------------------------------------
  Otto–Reznikoff criterion, Poincaré (spectral-gap) form, discrete Γ₂/angle version, on finite product spaces —
  proved, not assumed (`leanprover/lean4:v4.32.0`, no `sorry`/`admit`/`axiom`/`native_decide`).

  Reference: F. Otto, M. G. Reznikoff, "A new criterion for the logarithmic Sobolev
  inequality and two applications", J. Funct. Anal. 243 (2007) 121–157; the Poincaré
  argument used here is the Helffer / Bochner (`Γ₂`) quadratic-form argument underlying
  their Theorem 1, transcribed to finite state spaces. This is a known theorem; this file
  is a first formalization of the finite-state Poincaré version.

  Setting. `Ω = ∏_{i∈ι} X_i` (all finite), `μ : Ω → ℝ` strictly positive with `∑ μ = 1`.
  `condExp μ i f`, `condVar μ i f` are the single-site conditional expectation/variance
  given `x_{≠i}` (defined from `μ`, not assumed). For each site `i`, `T i` is any linear
  operator that is `μ`-symmetric and annihilates functions not depending on `x_i` (e.g. the
  generator of any reversible single-site dynamics; `I - E_i` for the heat bath). The local
  energy is `⟪T i f, f⟫_μ`.

  What is proved.
  * `otto_reznikoff_poincare`: if
      (a) `ρᵢ · μ(Varᵢ f) ≤ ⟪Tᵢ f, f⟫_μ` for all `f` (local Poincaré, integrated form —
          implied by the fibrewise inequality uniform in `x_{≠i}`),
      (b) `⟪Tᵢ f, Tⱼ f⟫_μ ≥ -κᵢⱼ √⟪Tᵢ f,f⟫ √⟪Tⱼ f,f⟫` for `i ≠ j`,
      (c) `∑ᵢⱼ vᵢ Aᵢⱼ vⱼ ≥ ρ ∑ vᵢ²` for all `v ≥ 0`, `A_ii = ρᵢ`, `A_ij = -κᵢⱼ`, `ρ > 0`,
    then `ρ · Var_μ f ≤ ∑ᵢ ⟪Tᵢ f, f⟫_μ`.
    Proof: local step (a ⇒ `ρᵢ⟪Tᵢf,f⟫ ≤ ‖Tᵢf‖²`, Cauchy–Schwarz), global `Γ₂` step
    (`‖∑Tᵢf‖² ≥ ∑ vᵢAᵢⱼvⱼ ≥ ρ ∑ vᵢ²` with `vᵢ = √⟪Tᵢf,f⟫`), spectral step
    (`poincare_of_gamma2`: rank–nullity + Cauchy–Schwarz for `⟪S·,·⟫`, kernel = constants
    by single-site connectivity of the product).
  * `otto_reznikoff_poincare_heatBath`: the heat-bath case, `ρᵢ = 1`, conclusion
    `ρ · Var_μ f ≤ ∑ᵢ μ(Varᵢ f)`, coupling (b) stated on conditional fluctuations
    `μ[(f - Eᵢf)(f - Eⱼf)]`.
  * `orMatrix_coercive_of_rowSum`: Dobrushin/Gershgorin special case — symmetric
    nonnegative `κ` with zero diagonal and `ρ ≤ ρᵢ - ∑ⱼ κᵢⱼ` gives (c) (for all `v`, not only
    `v ≥ 0`).
  * `hOR_shape_of_local_poincare_and_coupling`: produces an inequality of the same Lean
    shape as `hOR` of `MathIR.YM.SU24DBlockOttoReznikoffGapBridge.otto_reznikoff_interacting_poincare`
    under `lam = ρloc`, `v i = √⟪Tᵢf,f⟫`, `EnergyF = ‖∑ Tᵢ f‖²` (a Γ₂-level instance). This
    `EnergyF` is NOT the Dirichlet energy `E_μ|∇F|²` of that module; pairing it with that
    theorem's `hvar` at `VarF = Var_μ f` would require `Var_μ f ≤ ∑⟪Tᵢf,f⟫`, which is the
    conclusion. It discharges no hypothesis of the `su2_4d_*` theorems (continuous S³ links,
    `lam = su2Full3DGap`). `gamma2_via_existing_closing_step` composes it with that module's
    closing step under the row-sum condition, giving `γ ∑ᵢ⟪Tᵢf,f⟫ ≤ ‖∑ Tᵢ f‖²` (`Γ₂` level).
  * Non-vacuity: `twoSpin_poincare` — two Ising spins, `μ(x) = 3/8` if `x₀ = x₁` else `1/8`
    (not a product measure, `μ2_not_product`), `κ₀₁ = κ₁₀ = 1/2` proved (`twoSpin_coupling`),
    giving `½ Var_μ f ≤ μ(Var₀ f) + μ(Var₁ f)`.

  classification: known_formalization
  scope: "exploratory_research"
  verification_level: 2 (audited: false, bridge_status: "unassessed")

  what_it_does_not_establish:
  - Not the logarithmic-Sobolev version of Otto–Reznikoff (only Poincaré / spectral gap).
  - Not the continuous (ℝⁿ / manifold, `μ ∝ e^{-H}`) version: the bound
    `|∂ᵢ∂ⱼH| ≤ κᵢⱼ ⇒ (b)` (integration by parts) is not formalized; here (b) is the
    finite-state coupling hypothesis, the discrete analogue of that `Γ₂` cross term.
  - (b) is not derived from a Dobrushin TV-influence coefficient; for a general finite
    measure it must be checked (as done by explicit algebra for the two-spin example).
  - Nothing about the 4D SU(2) Wilson measure: it is not a finite product and the needed
    coupling constants are not verified here; no continuum / mass-gap statement.
-/

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
import MathIR.YM.SU24DBlockOttoReznikoffGapBridge

set_option autoImplicit false

open scoped BigOperators
open Finset

namespace MathIR.Techniques.OttoReznikoffPoincare

section General

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
  [∀ i, Fintype (X i)]

/-- `μ`-weighted bilinear form `⟪f, g⟫_μ = ∑ₓ μ(x) f(x) g(x)` on observables. -/
def wInner (μ : (∀ i, X i) → ℝ) (f g : (∀ i, X i) → ℝ) : ℝ :=
  ∑ x, μ x * f x * g x

/-- Mean `μ(f)`. -/
def mean (μ : (∀ i, X i) → ℝ) (f : (∀ i, X i) → ℝ) : ℝ :=
  ∑ x, μ x * f x

/-- Variance `Var_μ(f) = ∑ₓ μ(x) (f(x) - μ(f))²`. -/
def variance (μ : (∀ i, X i) → ℝ) (f : (∀ i, X i) → ℝ) : ℝ :=
  ∑ x, μ x * (f x - mean μ f) ^ 2

/-- Normalizer of the single-site conditional measure at site `i` given `x_{≠i}`. -/
def partZ (μ : (∀ i, X i) → ℝ) (i : ι) (x : ∀ i, X i) : ℝ :=
  ∑ y : X i, μ (Function.update x i y)

/-- Single-site conditional expectation `E_i f (x) = μ_i(f | x_{≠i})`. -/
def condExp (μ : (∀ i, X i) → ℝ) (i : ι) (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) : ℝ :=
  (∑ y : X i, μ (Function.update x i y) * f (Function.update x i y)) / partZ μ i x

/-- Single-site conditional variance `Var_i f (x) = μ_i((f - E_i f)² | x_{≠i})`. -/
def condVar (μ : (∀ i, X i) → ℝ) (i : ι) (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) : ℝ :=
  condExp μ i (fun z => (f z - condExp μ i f z) ^ 2) x

/-- The Otto–Reznikoff matrix `A_ii = ρ_i`, `A_ij = -κ_ij`. -/
def orMatrix (ρloc : ι → ℝ) (κ : ι → ι → ℝ) (i j : ι) : ℝ :=
  if i = j then ρloc i else -κ i j

/-! ### Basic facts on single-site conditional expectations -/

omit [Fintype ι] in
lemma partZ_pos {μ : (∀ i, X i) → ℝ} (hμ : ∀ x, 0 < μ x) (i : ι) (x : ∀ i, X i) :
    0 < partZ μ i x :=
  Finset.sum_pos (fun _ _ => hμ _) ⟨x i, Finset.mem_univ _⟩

omit [Fintype ι] in
lemma partZ_update (μ : (∀ i, X i) → ℝ) (i : ι) (x : ∀ i, X i) (y : X i) :
    partZ μ i (Function.update x i y) = partZ μ i x := by
  simp [partZ, Function.update_idem]

omit [Fintype ι] in
lemma condExp_update (μ : (∀ i, X i) → ℝ) (i : ι) (f : (∀ i, X i) → ℝ)
    (x : ∀ i, X i) (y : X i) :
    condExp μ i f (Function.update x i y) = condExp μ i f x := by
  simp [condExp, partZ, Function.update_idem]

/-- The involution `(x, y) ↦ (x[i ← y], x_i)` of `Ω × X_i`. -/
def swapEquiv (i : ι) : ((∀ i, X i) × X i) ≃ ((∀ i, X i) × X i) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv p := by
    rcases p with ⟨x, y⟩
    simp [Function.update_idem]
  right_inv p := by
    rcases p with ⟨x, y⟩
    simp [Function.update_idem]

/-- Tower property (DLR equation): `μ(E_i g) = μ(g)`. -/
theorem sum_mul_condExp {μ : (∀ i, X i) → ℝ} (hμ : ∀ x, 0 < μ x) (i : ι)
    (g : (∀ i, X i) → ℝ) :
    ∑ x, μ x * condExp μ i g x = ∑ x, μ x * g x := by
  set φ : ((∀ i, X i) × X i) → ℝ := fun p =>
    μ p.1 * (μ (Function.update p.1 i p.2) * g (Function.update p.1 i p.2)) / partZ μ i p.1
    with hφ
  have hL : ∑ x, μ x * condExp μ i g x = ∑ p, φ p := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hφ, condExp, Finset.mul_sum, Finset.sum_div, mul_div_assoc]
  have hswap : ∑ p, φ p = ∑ p, φ (swapEquiv i p) := (Equiv.sum_comp (swapEquiv i) φ).symm
  have hR : ∑ p, φ (swapEquiv i p) = ∑ x, μ x * g x := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hZ := partZ_pos hμ i x
    have hterm : ∀ y : X i, φ (swapEquiv i (x, y)) =
        (μ x * g x / partZ μ i x) * μ (Function.update x i y) := by
      intro y
      simp only [hφ, swapEquiv, Equiv.coe_fn_mk, Function.update_idem, Function.update_eq_self,
        partZ_update]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    change μ x * g x / partZ μ i x * partZ μ i x = μ x * g x
    field_simp
  rw [hL, hswap, hR]

omit [Fintype ι] in
/-- Pull-out property for functions constant along the `i`-fibre. -/
lemma condExp_mul_of_fiberConst (μ : (∀ i, X i) → ℝ) (i : ι) {h : (∀ i, X i) → ℝ}
    (hh : ∀ x y, h (Function.update x i y) = h x) (g : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    condExp μ i (fun z => h z * g z) x = h x * condExp μ i g x := by
  simp only [condExp, hh, mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun y _ => by ring

omit [Fintype ι] in
lemma condExp_of_fiberConst {μ : (∀ i, X i) → ℝ} (hμ : ∀ x, 0 < μ x) (i : ι)
    {h : (∀ i, X i) → ℝ} (hh : ∀ x (y : X i), h (Function.update x i y) = h x) (x : ∀ i, X i) :
    condExp μ i h x = h x := by
  have hZ := partZ_pos hμ i x
  simp only [condExp, hh]
  rw [← Finset.sum_mul]
  change partZ μ i x * h x / partZ μ i x = h x
  field_simp

omit [Fintype ι] in
lemma condExp_nonneg {μ : (∀ i, X i) → ℝ} (hμ : ∀ x, 0 < μ x) (i : ι)
    {g : (∀ i, X i) → ℝ} (hg : ∀ x, 0 ≤ g x) (x : ∀ i, X i) :
    0 ≤ condExp μ i g x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (hμ _).le (hg _)) (partZ_pos hμ i x).le

omit [Fintype ι] in
lemma condVar_nonneg {μ : (∀ i, X i) → ℝ} (hμ : ∀ x, 0 < μ x) (i : ι)
    (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) : 0 ≤ condVar μ i f x :=
  condExp_nonneg hμ i (fun _ => sq_nonneg _) x

/-- `μ(Var_i f) = ‖f - E_i f‖²_μ`. -/
theorem sum_condVar_eq {μ : (∀ i, X i) → ℝ} (hμ : ∀ x, 0 < μ x) (i : ι)
    (f : (∀ i, X i) → ℝ) :
    ∑ x, μ x * condVar μ i f x =
      wInner μ (fun x => f x - condExp μ i f x) (fun x => f x - condExp μ i f x) := by
  simp only [condVar]
  rw [sum_mul_condExp hμ i]
  unfold wInner
  refine Finset.sum_congr rfl fun x _ => by ring

/-- `E_i` is symmetric in `L²(μ)`. -/
theorem wInner_condExp_comm {μ : (∀ i, X i) → ℝ} (hμ : ∀ x, 0 < μ x) (i : ι)
    (f g : (∀ i, X i) → ℝ) :
    wInner μ (condExp μ i f) g = wInner μ f (condExp μ i g) := by
  have h1 : wInner μ (condExp μ i f) g =
      ∑ x, μ x * (condExp μ i f x * condExp μ i g x) := by
    have := sum_mul_condExp hμ i (fun z => condExp μ i f z * g z)
    rw [wInner]
    simp_rw [mul_assoc]
    rw [← this]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [condExp_mul_of_fiberConst μ i (fun x y => condExp_update μ i f x y)]
  have h2 : wInner μ f (condExp μ i g) =
      ∑ x, μ x * (condExp μ i g x * condExp μ i f x) := by
    have := sum_mul_condExp hμ i (fun z => condExp μ i g z * f z)
    rw [wInner]
    have hc : ∀ x, μ x * f x * condExp μ i g x = μ x * (condExp μ i g x * f x) := by
      intro x; ring
    simp_rw [hc]
    rw [← this]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [condExp_mul_of_fiberConst μ i (fun x y => condExp_update μ i g x y)]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun x _ => by ring

/-! ### Cauchy–Schwarz and bilinear expansions -/

lemma sq_le_of_quadratic_nonneg {a b c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 ≤ a - 2 * t * b + t ^ 2 * c) : b ^ 2 ≤ a * c := by
  rcases hc.lt_or_eq with hc | hc
  · have := h (b / c)
    have e : a - 2 * (b / c) * b + (b / c) ^ 2 * c = (a * c - b ^ 2) / c := by
      field_simp; ring
    rw [e] at this
    have := (div_nonneg_iff.mp this)
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith
  · subst hc
    by_contra hb
    have hb0 : b ≠ 0 := by
      intro hb0; apply hb; rw [hb0]; simp
    have := h ((a + 1) / (2 * b))
    have e : a - 2 * ((a + 1) / (2 * b)) * b + ((a + 1) / (2 * b)) ^ 2 * 0 = -1 := by
      field_simp; ring
    rw [e] at this
    linarith

lemma wInner_sub_smul (μ : (∀ i, X i) → ℝ) (p q u w : (∀ i, X i) → ℝ) (t : ℝ) :
    wInner μ (fun x => p x - t * q x) (fun x => u x - t * w x) =
      wInner μ p u - t * (wInner μ p w + wInner μ q u) + t ^ 2 * wInner μ q w := by
  unfold wInner
  have e : ∀ x, μ x * (p x - t * q x) * (u x - t * w x) =
      μ x * p x * u x - t * (μ x * p x * w x + μ x * q x * u x) + t ^ 2 * (μ x * q x * w x) := by
    intro x; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

lemma wInner_comm (μ : (∀ i, X i) → ℝ) (f g : (∀ i, X i) → ℝ) :
    wInner μ f g = wInner μ g f := by
  unfold wInner; refine Finset.sum_congr rfl fun x _ => by ring

lemma wInner_self_nonneg {μ : (∀ i, X i) → ℝ} (hμ : ∀ x, 0 < μ x) (f : (∀ i, X i) → ℝ) :
    0 ≤ wInner μ f f :=
  Finset.sum_nonneg fun x _ => by
    have := mul_nonneg (hμ x).le (mul_self_nonneg (f x)); nlinarith

/-- Cauchy–Schwarz for `⟪·,·⟫_μ`. -/
lemma wInner_sq_le {μ : (∀ i, X i) → ℝ} (hμ : ∀ x, 0 < μ x) (f g : (∀ i, X i) → ℝ) :
    wInner μ f g ^ 2 ≤ wInner μ f f * wInner μ g g := by
  refine sq_le_of_quadratic_nonneg (wInner_self_nonneg hμ g) fun t => ?_
  have := wInner_self_nonneg hμ (fun x => f x - t * g x)
  rw [wInner_sub_smul, wInner_comm μ g f] at this
  linarith

lemma wInner_eq_zero_imp {μ : (∀ i, X i) → ℝ} (hμ : ∀ x, 0 < μ x) {g : (∀ i, X i) → ℝ}
    (h : wInner μ g g = 0) : g = 0 := by
  have hnn : ∀ x ∈ (Finset.univ : Finset (∀ i, X i)), 0 ≤ μ x * g x * g x := fun x _ => by
    have := mul_nonneg (hμ x).le (mul_self_nonneg (g x)); nlinarith
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h
  funext x
  have hx := this x (Finset.mem_univ _)
  have hx' : μ x * (g x * g x) = 0 := by rw [← mul_assoc]; exact hx
  have : g x * g x = 0 := by
    rcases mul_eq_zero.mp hx' with h0 | h0
    · exact absurd h0 (hμ x).ne'
    · exact h0
  simpa using mul_self_eq_zero.mp this

lemma wInner_sum_left (μ : (∀ i, X i) → ℝ) (F : ι → (∀ i, X i) → ℝ) (g : (∀ i, X i) → ℝ) :
    wInner μ (∑ i, F i) g = ∑ i, wInner μ (F i) g := by
  unfold wInner
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]

lemma wInner_sum_right (μ : (∀ i, X i) → ℝ) (f : (∀ i, X i) → ℝ) (G : ι → (∀ i, X i) → ℝ) :
    wInner μ f (∑ i, G i) = ∑ i, wInner μ f (G i) := by
  rw [wInner_comm, wInner_sum_left]
  exact Finset.sum_congr rfl fun i _ => wInner_comm μ _ _

omit [∀ i, Fintype (X i)] in
/-- Functions invariant under every single-site update are constant. -/
lemma const_of_fiberConst_all {f : (∀ i, X i) → ℝ}
    (hf : ∀ i x (y : X i), f (Function.update x i y) = f x) (x z : ∀ i, X i) :
    f x = f z := by
  have key : ∀ s : Finset ι, ∀ x z : (∀ i, X i), (∀ i, i ∉ s → x i = z i) → f x = f z := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x z hxz
      congr 1; funext i; exact hxz i (Finset.notMem_empty i)
    | insert a s ha ih =>
      intro x z hxz
      rw [← hf a x (z a)]
      apply ih
      intro i hi
      by_cases hia : i = a
      · subst hia; simp
      · rw [Function.update_of_ne hia]
        exact hxz i (by simp [hia, hi])
  exact key Finset.univ x z (fun i hi => absurd (Finset.mem_univ i) hi)

/-- Variance is minimal among squared deviations from constants. -/
lemma variance_le_wInner_sub_const {μ : (∀ i, X i) → ℝ} (hμ1 : ∑ x, μ x = 1)
    (f : (∀ i, X i) → ℝ) (c : ℝ) :
    variance μ f ≤ wInner μ (fun x => f x - c) (fun x => f x - c) := by
  have key : wInner μ (fun x => f x - c) (fun x => f x - c) - variance μ f =
      (mean μ f - c) ^ 2 := by
    unfold wInner variance
    rw [← Finset.sum_sub_distrib]
    have : ∀ x, μ x * (f x - c) * (f x - c) - μ x * (f x - mean μ f) ^ 2 =
        (2 * (mean μ f - c)) * (μ x * f x) - (mean μ f ^ 2 - c ^ 2) * μ x := by
      intro x; ring
    simp only [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hμ1]
    change 2 * (mean μ f - c) * mean μ f - (mean μ f ^ 2 - c ^ 2) * 1 = (mean μ f - c) ^ 2
    ring
  nlinarith [sq_nonneg (mean μ f - c)]

/-! ### Spectral step: a `Γ₂`-type inequality implies Poincaré -/

/-- **Spectral step.** Let `S` be a `μ`-symmetric operator with nonnegative form whose
kernel consists of constants. If `ρ ⟪S u, u⟫ ≤ ‖S u‖²` for all `u`, then
`ρ Var_μ f ≤ ⟪S f, f⟫` for all `f`. Proof by rank–nullity and Cauchy–Schwarz for the
form `⟪S ·, ·⟫` (no spectral theorem needed). -/
theorem poincare_of_gamma2 {μ : (∀ i, X i) → ℝ} (hμ : ∀ x, 0 < μ x) (hμ1 : ∑ x, μ x = 1)
    (S : ((∀ i, X i) → ℝ) →ₗ[ℝ] ((∀ i, X i) → ℝ))
    (hsym : ∀ f g, wInner μ (S f) g = wInner μ f (S g))
    (hpsd : ∀ f, 0 ≤ wInner μ (S f) f)
    (hker : ∀ k, S k = 0 → ∀ x z, k x = k z)
    {ρ : ℝ} (hρ : 0 < ρ) (hΓ : ∀ u, ρ * wInner μ (S u) u ≤ wInner μ (S u) (S u))
    (f : (∀ i, X i) → ℝ) :
    ρ * variance μ f ≤ wInner μ (S f) f := by
  -- `ker S ⊔ range S = ⊤`
  have hdisj : Disjoint (LinearMap.ker S) (LinearMap.range S) := by
    rw [Submodule.disjoint_def]
    intro g hgk hgr
    obtain ⟨h, rfl⟩ := hgr
    have hk : S (S h) = 0 := hgk
    apply wInner_eq_zero_imp hμ
    rw [hsym, hk]
    simp [wInner]
  have htop : LinearMap.ker S ⊔ LinearMap.range S = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker S) (LinearMap.range S)
    have h2 := LinearMap.finrank_range_add_finrank_ker S
    rw [disjoint_iff.mp hdisj, finrank_bot] at h1
    omega
  have hf : f ∈ LinearMap.ker S ⊔ LinearMap.range S := by rw [htop]; trivial
  obtain ⟨k, hk, r, hr, rfl⟩ := Submodule.mem_sup.mp hf
  have hk0 : S k = 0 := hk
  obtain ⟨h, rfl⟩ := hr
  set r := S h with hr_def
  -- `ρ ‖r‖² ≤ ⟪S r, r⟫` for `r ∈ range S`
  have hrange : ρ * wInner μ r r ≤ wInner μ (S r) r := by
    set R := wInner μ r r
    have hB : wInner μ (S h) r = R := rfl
    have hhh : ρ * wInner μ (S h) h ≤ R := hΓ h
    have hcs : wInner μ (S h) r ^ 2 ≤ wInner μ (S h) h * wInner μ (S r) r := by
      refine sq_le_of_quadratic_nonneg (hpsd r) fun t => ?_
      have := hpsd (h - t • r)
      have e : S (h - t • r) = fun x => S h x - t * S r x := by
        funext x; simp
      have e2 : (h - t • r) = fun x => h x - t * r x := by funext x; simp
      rw [e, e2, wInner_sub_smul, hsym r h] at this
      linarith
    rw [hB] at hcs
    have hRnn : 0 ≤ R := wInner_self_nonneg hμ r
    have hSr : 0 ≤ wInner μ (S r) r := hpsd r
    rcases hRnn.lt_or_eq with hRpos | hR0
    · have : ρ * R ^ 2 ≤ R * wInner μ (S r) r := by
        calc ρ * R ^ 2 ≤ ρ * (wInner μ (S h) h * wInner μ (S r) r) :=
              mul_le_mul_of_nonneg_left hcs hρ.le
          _ = (ρ * wInner μ (S h) h) * wInner μ (S r) r := by ring
          _ ≤ R * wInner μ (S r) r := mul_le_mul_of_nonneg_right hhh hSr
      nlinarith
    · rw [← hR0]; simpa using hSr
  -- Assemble.
  obtain hconst := hker k hk0
  have hvar : variance μ (k + r) ≤ wInner μ r r := by
    obtain ⟨x0⟩ : Nonempty (∀ i, X i) := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      simp at hμ1
    have := variance_le_wInner_sub_const hμ1 (k + r) (k x0)
    have e : (fun x => (k + r) x - k x0) = r := by
      funext x; simp [hconst x x0]
    rwa [e] at this
  have henergy : wInner μ (S (k + r)) (k + r) = wInner μ (S r) r := by
    rw [map_add, hk0, zero_add]
    have : (k + r) = fun x => r x - (-1) * k x := by funext x; simp; ring
    rw [this]
    have e3 : S r = fun x => S r x - (-1) * (0 : (∀ i, X i) → ℝ) x := by funext x; simp
    conv_lhs => rw [e3]
    rw [wInner_sub_smul]
    have : wInner μ (S r) k = wInner μ r (S k) := hsym r k
    rw [this, hk0]
    simp [wInner]
  rw [henergy]
  calc ρ * variance μ (k + r) ≤ ρ * wInner μ r r := mul_le_mul_of_nonneg_left hvar hρ.le
    _ ≤ wInner μ (S r) r := hrange

lemma wInner_sub_right (μ : (∀ i, X i) → ℝ) (f g h : (∀ i, X i) → ℝ) :
    wInner μ f (fun x => g x - h x) = wInner μ f g - wInner μ f h := by
  unfold wInner
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- **Local step.** A local Poincaré inequality `ρᵢ μ(Varᵢ f) ≤ ⟪Tᵢ f, f⟫` for a
`μ`-symmetric single-site operator `Tᵢ` (which kills functions not depending on `xᵢ`)
implies the local `Γ₂`-type bound `ρᵢ ⟪Tᵢ f, f⟫ ≤ ‖Tᵢ f‖²_μ`. -/
theorem local_gamma2 {μ : (∀ i, X i) → ℝ} (hμ : ∀ x, 0 < μ x) (i : ι)
    (Ti : ((∀ i, X i) → ℝ) →ₗ[ℝ] ((∀ i, X i) → ℝ))
    (hsym : ∀ f g, wInner μ (Ti f) g = wInner μ f (Ti g))
    (hloc : ∀ h : (∀ i, X i) → ℝ, (∀ x (y : X i), h (Function.update x i y) = h x) → Ti h = 0)
    {ρi : ℝ} (hρi : 0 ≤ ρi)
    (hP : ∀ f, ρi * ∑ x, μ x * condVar μ i f x ≤ wInner μ (Ti f) f)
    (f : (∀ i, X i) → ℝ) :
    ρi * wInner μ (Ti f) f ≤ wInner μ (Ti f) (Ti f) := by
  set e := wInner μ (Ti f) f with he_def
  set N := wInner μ (Ti f) (Ti f) with hN_def
  set W := ∑ x, μ x * condVar μ i f x with hW_def
  have hEf : Ti (condExp μ i f) = 0 := hloc _ (fun x y => condExp_update μ i f x y)
  have he : e = wInner μ (Ti f) (fun x => f x - condExp μ i f x) := by
    rw [wInner_sub_right, hsym f (condExp μ i f), hEf]
    simp [wInner, he_def]
  have hW : W = wInner μ (fun x => f x - condExp μ i f x) (fun x => f x - condExp μ i f x) :=
    sum_condVar_eq hμ i f
  have hcs := wInner_sq_le hμ (Ti f) (fun x => f x - condExp μ i f x)
  rw [← he, ← hW] at hcs
  have hWnn : 0 ≤ W := Finset.sum_nonneg fun x _ =>
    mul_nonneg (hμ x).le (condVar_nonneg hμ i f x)
  have hNnn : 0 ≤ N := wInner_self_nonneg hμ (Ti f)
  have hPf : ρi * W ≤ e := hP f
  have hen : 0 ≤ e := le_trans (mul_nonneg hρi hWnn) hPf
  rcases hen.lt_or_eq with hepos | he0
  · have h1 : e * (ρi * e) ≤ e * N := by
      calc e * (ρi * e) = ρi * e ^ 2 := by ring
        _ ≤ ρi * (N * W) := mul_le_mul_of_nonneg_left hcs hρi
        _ = N * (ρi * W) := by ring
        _ ≤ N * e := mul_le_mul_of_nonneg_left hPf hNnn
        _ = e * N := by ring
    exact le_of_mul_le_mul_left h1 hepos
  · rw [← he0]; simpa using hNnn

/-- **Global `Γ₂` step (the Otto–Reznikoff/Helffer quadratic-form argument).** With
`vᵢ = √⟪Tᵢ f, f⟫`, local `Γ₂` bounds on the diagonal and the coupling bounds `κᵢⱼ` off the
diagonal give `‖∑ᵢ Tᵢ f‖² ≥ ∑ᵢⱼ vᵢ Aᵢⱼ vⱼ`. -/
theorem global_gamma2_quadForm {μ : (∀ i, X i) → ℝ}
    (T : ι → ((∀ i, X i) → ℝ) →ₗ[ℝ] ((∀ i, X i) → ℝ))
    (ρloc : ι → ℝ) (κ : ι → ι → ℝ) (f : (∀ i, X i) → ℝ)
    (he_nn : ∀ i, 0 ≤ wInner μ (T i f) f)
    (hdiag : ∀ i, ρloc i * wInner μ (T i f) f ≤ wInner μ (T i f) (T i f))
    (hκ : ∀ i j, i ≠ j → -(κ i j * √(wInner μ (T i f) f) * √(wInner μ (T j f) f)) ≤
      wInner μ (T i f) (T j f)) :
    ∑ i, ∑ j, √(wInner μ (T i f) f) * orMatrix ρloc κ i j * √(wInner μ (T j f) f) ≤
      wInner μ (∑ i, T i f) (∑ j, T j f) := by
  rw [wInner_sum_left]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [wInner_sum_right]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    have hsq : √(wInner μ (T i f) f) * √(wInner μ (T i f) f) = wInner μ (T i f) f :=
      Real.mul_self_sqrt (he_nn i)
    have : √(wInner μ (T i f) f) * orMatrix ρloc κ i i * √(wInner μ (T i f) f) =
        ρloc i * wInner μ (T i f) f := by
      rw [orMatrix, if_pos rfl]
      calc √(wInner μ (T i f) f) * ρloc i * √(wInner μ (T i f) f)
          = ρloc i * (√(wInner μ (T i f) f) * √(wInner μ (T i f) f)) := by ring
        _ = ρloc i * wInner μ (T i f) f := by rw [hsq]
    rw [this]; exact hdiag i
  · have : √(wInner μ (T i f) f) * orMatrix ρloc κ i j * √(wInner μ (T j f) f) =
        -(κ i j * √(wInner μ (T i f) f) * √(wInner μ (T j f) f)) := by
      rw [orMatrix, if_neg hij]; ring
    rw [this]; exact hκ i j hij

/-- **Otto–Reznikoff criterion, Poincaré form, finite product spaces.**

`μ` is a strictly positive probability on `Ω = ∏ᵢ Xᵢ` (finite). For each site `i`, `Tᵢ` is a
`μ`-symmetric operator acting only on the `i`-th coordinate (it annihilates functions not
depending on `xᵢ`); `⟪Tᵢ f, f⟫_μ` is the local energy (e.g. the Dirichlet form of any reversible
single-site dynamics, or `μ(Varᵢ f)` for the heat bath). Assume
* (a) local Poincaré: `ρᵢ μ(Varᵢ f) ≤ ⟪Tᵢ f, f⟫_μ` (implied by the uniform-in-`x_{≠i}`
  fibrewise inequality);
* (b) coupling: `⟪Tᵢ f, Tⱼ f⟫_μ ≥ -κᵢⱼ √⟪Tᵢ f, f⟫ √⟪Tⱼ f, f⟫` for `i ≠ j` (the finite-state
  counterpart of `∫ (∂ᵢⱼf)² + ∂ᵢf ∂ᵢⱼH ∂ⱼf ≥ -κᵢⱼ ‖∂ᵢf‖ ‖∂ⱼf‖`; heuristic counterpart of `|∂ᵢ∂ⱼH| ≤ κᵢⱼ`,
  not derived here — (b) is an operator-angle condition on all `f`, the discrete Γ₂/angle form);
* (c) `A ≥ ρ Id` on nonnegative vectors, `A_ii = ρᵢ`, `A_ij = -κᵢⱼ`, `ρ > 0`.
Then `ρ Var_μ f ≤ ∑ᵢ ⟪Tᵢ f, f⟫_μ`. -/
theorem otto_reznikoff_poincare {μ : (∀ i, X i) → ℝ} (hμ : ∀ x, 0 < μ x)
    (hμ1 : ∑ x, μ x = 1)
    (T : ι → ((∀ i, X i) → ℝ) →ₗ[ℝ] ((∀ i, X i) → ℝ))
    (hsym : ∀ i f g, wInner μ (T i f) g = wInner μ f (T i g))
    (hloc : ∀ i (h : (∀ i, X i) → ℝ),
      (∀ x (y : X i), h (Function.update x i y) = h x) → T i h = 0)
    (ρloc : ι → ℝ) (κ : ι → ι → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hlocP : ∀ i f, ρloc i * ∑ x, μ x * condVar μ i f x ≤ wInner μ (T i f) f)
    (hκ : ∀ i j, i ≠ j → ∀ f, -(κ i j * √(wInner μ (T i f) f) * √(wInner μ (T j f) f)) ≤
      wInner μ (T i f) (T j f))
    (hA : ∀ v : ι → ℝ, (∀ i, 0 ≤ v i) →
      ρ * ∑ i, v i ^ 2 ≤ ∑ i, ∑ j, v i * orMatrix ρloc κ i j * v j)
    (f : (∀ i, X i) → ℝ) :
    ρ * variance μ f ≤ ∑ i, wInner μ (T i f) f := by
  -- `ρ ≤ ρᵢ`
  have hρloc : ∀ i, ρ ≤ ρloc i := by
    intro i
    have := hA (Pi.single i 1) (fun j => by
      by_cases h : j = i
      · subst h; simp
      · simp [h])
    have h1 : ∑ j, (Pi.single i (1 : ℝ) : ι → ℝ) j ^ 2 = 1 := by
      rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
      simp
    have h2 : ∑ a, ∑ b, (Pi.single i (1 : ℝ) : ι → ℝ) a * orMatrix ρloc κ a b *
        (Pi.single i (1 : ℝ) : ι → ℝ) b = ρloc i := by
      rw [Finset.sum_eq_single i (fun a _ ha => by simp [Pi.single_apply, ha]) (by simp)]
      rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
      simp [orMatrix]
    rw [h1, h2] at this
    linarith
  have hρloc0 : ∀ i, 0 ≤ ρloc i := fun i => le_trans hρ.le (hρloc i)
  have hWnn : ∀ i (g : (∀ i, X i) → ℝ), 0 ≤ ∑ x, μ x * condVar μ i g x := fun i g =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hμ x).le (condVar_nonneg hμ i g x)
  have he_nn : ∀ i g, 0 ≤ wInner μ (T i g) g := fun i g =>
    le_trans (mul_nonneg (hρloc0 i) (hWnn i g)) (hlocP i g)
  set S : ((∀ i, X i) → ℝ) →ₗ[ℝ] ((∀ i, X i) → ℝ) := ∑ i, T i with hS
  have hSapp : ∀ g, S g = ∑ i, T i g := fun g => by rw [hS, LinearMap.sum_apply]
  have hSe : ∀ g, wInner μ (S g) g = ∑ i, wInner μ (T i g) g := fun g => by
    rw [hSapp, wInner_sum_left]
  have hsymS : ∀ g h, wInner μ (S g) h = wInner μ g (S h) := fun g h => by
    rw [hSapp, hSapp, wInner_sum_left, wInner_sum_right]
    exact Finset.sum_congr rfl fun i _ => hsym i g h
  have hpsd : ∀ g, 0 ≤ wInner μ (S g) g := fun g => by
    rw [hSe]; exact Finset.sum_nonneg fun i _ => he_nn i g
  have hker : ∀ k, S k = 0 → ∀ x z, k x = k z := by
    intro k hk
    have h0 : ∑ i, wInner μ (T i k) k = 0 := by rw [← hSe, hk]; simp [wInner]
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => he_nn i k).mp h0
    apply const_of_fiberConst_all
    intro i x y
    have hW0 : ∑ x, μ x * condVar μ i k x = 0 := by
      have h1 := hlocP i k
      rw [hi0 i (Finset.mem_univ _)] at h1
      have h2 := hWnn i k
      have hpos : 0 < ρloc i := lt_of_lt_of_le hρ (hρloc i)
      nlinarith
    rw [sum_condVar_eq hμ] at hW0
    have hzero := wInner_eq_zero_imp hμ hW0
    have hfix : ∀ x, k x = condExp μ i k x := fun x => by
      have := congrFun hzero x; simp at this; linarith
    rw [hfix (Function.update x i y), condExp_update, ← hfix x]
  have hΓ : ∀ u, ρ * wInner μ (S u) u ≤ wInner μ (S u) (S u) := by
    intro u
    have hdiag : ∀ i, ρloc i * wInner μ (T i u) u ≤ wInner μ (T i u) (T i u) := fun i =>
      local_gamma2 hμ i (T i) (hsym i) (hloc i) (hρloc0 i) (hlocP i) u
    have hq := global_gamma2_quadForm T ρloc κ u (fun i => he_nn i u) hdiag
      (fun i j hij => hκ i j hij u)
    have hAv := hA (fun i => √(wInner μ (T i u) u)) (fun i => Real.sqrt_nonneg _)
    have hsq : ∑ i, √(wInner μ (T i u) u) ^ 2 = wInner μ (S u) u := by
      rw [hSe]; exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (he_nn i u)
    rw [hsq] at hAv
    have hSS : wInner μ (S u) (S u) = wInner μ (∑ i, T i u) (∑ j, T j u) := by rw [hSapp]
    linarith
  rw [← hSe]
  exact poincare_of_gamma2 hμ hμ1 S hsymS hpsd hker hρ hΓ f

/-! ### Heat-bath (Glauber) instance: `Var_μ f ≤ ρ⁻¹ ∑ᵢ μ(Varᵢ f)` -/

omit [Fintype ι] in
lemma condExp_add (μ : (∀ i, X i) → ℝ) (i : ι) (f g : (∀ i, X i) → ℝ) :
    condExp μ i (f + g) = condExp μ i f + condExp μ i g := by
  funext x
  simp only [condExp, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]

omit [Fintype ι] in
lemma condExp_smul (μ : (∀ i, X i) → ℝ) (i : ι) (c : ℝ) (f : (∀ i, X i) → ℝ) :
    condExp μ i (c • f) = c • condExp μ i f := by
  funext x
  simp only [condExp, Pi.smul_apply, smul_eq_mul, mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun y _ => by ring

/-- `E_i` as a linear operator. -/
def condExpL (μ : (∀ i, X i) → ℝ) (i : ι) :
    ((∀ i, X i) → ℝ) →ₗ[ℝ] ((∀ i, X i) → ℝ) where
  toFun := condExp μ i
  map_add' := condExp_add μ i
  map_smul' := condExp_smul μ i

/-- Heat-bath local operator `Qᵢ = I - Eᵢ`; `⟪Qᵢ f, f⟫_μ = μ(Varᵢ f)`. -/
def heatBathL (μ : (∀ i, X i) → ℝ) (i : ι) :
    ((∀ i, X i) → ℝ) →ₗ[ℝ] ((∀ i, X i) → ℝ) :=
  LinearMap.id - condExpL μ i

omit [Fintype ι] in
lemma heatBathL_apply (μ : (∀ i, X i) → ℝ) (i : ι) (f : (∀ i, X i) → ℝ) :
    heatBathL μ i f = fun x => f x - condExp μ i f x := by
  funext x; simp [heatBathL, condExpL]

lemma heatBath_energy {μ : (∀ i, X i) → ℝ} (hμ : ∀ x, 0 < μ x) (i : ι)
    (f : (∀ i, X i) → ℝ) :
    wInner μ (heatBathL μ i f) f = ∑ x, μ x * condVar μ i f x := by
  rw [sum_condVar_eq hμ, heatBathL_apply, wInner_sub_right]
  have hEE : condExp μ i (condExp μ i f) = condExp μ i f := funext fun x =>
    condExp_of_fiberConst hμ i (fun x y => condExp_update μ i f x y) x
  have h0 : wInner μ (fun x => f x - condExp μ i f x) (condExp μ i f) = 0 := by
    have hc : wInner μ (fun x => f x - condExp μ i f x) (condExp μ i f) =
        wInner μ f (condExp μ i f) - wInner μ (condExp μ i f) (condExp μ i f) := by
      unfold wInner
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hc, wInner_condExp_comm hμ, hEE]
    ring
  have h0' : wInner μ (fun x => f x - condExp μ i f x) (fun x => condExp μ i f x) = 0 := h0
  linarith

lemma heatBath_symm {μ : (∀ i, X i) → ℝ} (hμ : ∀ x, 0 < μ x) (i : ι)
    (f g : (∀ i, X i) → ℝ) :
    wInner μ (heatBathL μ i f) g = wInner μ f (heatBathL μ i g) := by
  rw [heatBathL_apply, heatBathL_apply, wInner_sub_right, wInner_comm,
    wInner_sub_right, wInner_comm μ g f, wInner_comm μ g (condExp μ i f),
    wInner_condExp_comm hμ]

/-- **Otto–Reznikoff criterion for the heat-bath Dirichlet form.** If the conditional
fluctuations `f - Eᵢ f` satisfy the coupling bound
`μ[(f - Eᵢ f)(f - Eⱼ f)] ≥ -κᵢⱼ √μ(Varᵢ f) √μ(Varⱼ f)` (`i ≠ j`) and the matrix
`Aᵢᵢ = 1`, `Aᵢⱼ = -κᵢⱼ` satisfies `A ≥ ρ Id`, then
`ρ Var_μ f ≤ ∑ᵢ μ(Varᵢ f)`. (Local Poincaré constants are `ρᵢ = 1`, exactly.) -/
theorem otto_reznikoff_poincare_heatBath {μ : (∀ i, X i) → ℝ} (hμ : ∀ x, 0 < μ x)
    (hμ1 : ∑ x, μ x = 1) (κ : ι → ι → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hκ : ∀ i j, i ≠ j → ∀ f : (∀ i, X i) → ℝ,
      -(κ i j * √(∑ x, μ x * condVar μ i f x) * √(∑ x, μ x * condVar μ j f x)) ≤
        wInner μ (fun x => f x - condExp μ i f x) (fun x => f x - condExp μ j f x))
    (hA : ∀ v : ι → ℝ, (∀ i, 0 ≤ v i) →
      ρ * ∑ i, v i ^ 2 ≤ ∑ i, ∑ j, v i * orMatrix (fun _ => 1) κ i j * v j)
    (f : (∀ i, X i) → ℝ) :
    ρ * variance μ f ≤ ∑ i, ∑ x, μ x * condVar μ i f x := by
  have := otto_reznikoff_poincare hμ hμ1 (heatBathL μ) (heatBath_symm hμ)
    (fun i h hh => by
      rw [heatBathL_apply]; funext x
      simp [condExp_of_fiberConst hμ i hh x])
    (fun _ => 1) κ hρ
    (fun i f => by rw [heatBath_energy hμ]; simp)
    (fun i j hij f => by
      rw [heatBath_energy hμ, heatBath_energy hμ, heatBathL_apply, heatBathL_apply]
      exact hκ i j hij f)
    hA f
  simpa [heatBath_energy hμ] using this

/-! ### Dobrushin-type special case: diagonal dominance of `A` -/

/-- If `κ` is symmetric, nonnegative, with zero diagonal, and `ρ ≤ ρᵢ - ∑ⱼ κᵢⱼ` for every `i`
(Dobrushin/Gershgorin row-sum condition), then `A ≥ ρ Id` as a quadratic form. -/
theorem orMatrix_coercive_of_rowSum (ρloc : ι → ℝ) (κ : ι → ι → ℝ) {ρ : ℝ}
    (hκ_diag : ∀ i, κ i i = 0) (hκ_sym : ∀ i j, κ i j = κ j i) (hκ_nn : ∀ i j, 0 ≤ κ i j)
    (hdom : ∀ i, ρ ≤ ρloc i - ∑ j, κ i j) (v : ι → ℝ) :
    ρ * ∑ i, v i ^ 2 ≤ ∑ i, ∑ j, v i * orMatrix ρloc κ i j * v j := by
  have hsplit : ∀ i j, v i * orMatrix ρloc κ i j * v j =
      (if i = j then ρloc i * v i ^ 2 else 0) - κ i j * v i * v j := by
    intro i j
    by_cases h : i = j
    · subst h; rw [orMatrix, if_pos rfl, if_pos rfl, hκ_diag]; ring
    · rw [orMatrix, if_neg h, if_neg h]; ring
  have hQ : ∑ i, ∑ j, v i * orMatrix ρloc κ i j * v j =
      ∑ i, ρloc i * v i ^ 2 - ∑ i, ∑ j, κ i j * v i * v j := by
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h2 : 2 * ∑ i, ∑ j, κ i j * v i * v j ≤
      ∑ i, ∑ j, κ i j * v i ^ 2 + ∑ i, ∑ j, κ i j * v j ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := mul_nonneg (hκ_nn i j) (sq_nonneg (v i - v j))
    nlinarith
  have hsym : ∑ i, ∑ j, κ i j * v j ^ 2 = ∑ i, ∑ j, κ i j * v i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hκ_sym j i]
  have hrow : ∑ i, ∑ j, κ i j * v i ^ 2 = ∑ i, (∑ j, κ i j) * v i ^ 2 := by
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
  have hfin : ρ * ∑ i, v i ^ 2 ≤ ∑ i, ρloc i * v i ^ 2 - ∑ i, (∑ j, κ i j) * v i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_right (hdom i) (sq_nonneg (v i))
    nlinarith
  rw [hQ]
  linarith

end

end General

/-! ### An `hOR`-shaped inequality for `SU24DBlockOttoReznikoffGapBridge` (index set `Fin N`;
not a discharge of that module's `hOR`, see the module header) -/

section FinInstance

open MathIR.YM.SU24DBlockOttoReznikoffGapBridge

variable {N : ℕ} {X : Fin N → Type*} [∀ i, Fintype (X i)]

/-- **`hOR`-shaped inequality (Γ₂ level).** On a finite product over `Fin N`, the local
Poincaré and coupling hypotheses give an inequality of the same Lean shape as the hypothesis
`hOR` of `SU24DBlockOttoReznikoffGapBridge.otto_reznikoff_interacting_poincare`, with
`lam = ρloc`, `v i = √⟪Tᵢ f, f⟫_μ`, `EnergyF = ‖∑ᵢ Tᵢ f‖²_μ`. This `EnergyF` is not that
module's Dirichlet energy, so this does not discharge its `hOR` for the SU(2) theorems; see the
module header. -/
theorem hOR_shape_of_local_poincare_and_coupling {μ : (∀ i, X i) → ℝ} (hμ : ∀ x, 0 < μ x)
    (T : Fin N → ((∀ i, X i) → ℝ) →ₗ[ℝ] ((∀ i, X i) → ℝ))
    (hsym : ∀ i f g, wInner μ (T i f) g = wInner μ f (T i g))
    (hloc : ∀ i (h : (∀ i, X i) → ℝ),
      (∀ x (y : X i), h (Function.update x i y) = h x) → T i h = 0)
    (ρloc : Fin N → ℝ) (κ : Fin N → Fin N → ℝ) (hκ_diag : ∀ i, κ i i = 0)
    (hρloc0 : ∀ i, 0 ≤ ρloc i)
    (hlocP : ∀ i f, ρloc i * ∑ x, μ x * condVar μ i f x ≤ wInner μ (T i f) f)
    (hκ : ∀ i j, i ≠ j → ∀ f, -(κ i j * √(wInner μ (T i f) f) * √(wInner μ (T j f) f)) ≤
      wInner μ (T i f) (T j f))
    (f : (∀ i, X i) → ℝ) :
    ∑ i, ρloc i * (√(wInner μ (T i f) f)) ^ 2 ≤
      (∑ i, ∑ j, √(wInner μ (T i f) f) * κ i j * √(wInner μ (T j f) f)) +
        wInner μ (∑ i, T i f) (∑ j, T j f) := by
  have he_nn : ∀ i, 0 ≤ wInner μ (T i f) f := fun i =>
    le_trans (mul_nonneg (hρloc0 i) (Finset.sum_nonneg fun x _ =>
      mul_nonneg (hμ x).le (condVar_nonneg hμ i f x))) (hlocP i f)
  have hq := global_gamma2_quadForm T ρloc κ f he_nn
    (fun i => local_gamma2 hμ i (T i) (hsym i) (hloc i) (hρloc0 i) (hlocP i) f)
    (fun i j hij => hκ i j hij f)
  have heq := ottoReznikoff_quadForm_eq ρloc κ hκ_diag (fun i => √(wInner μ (T i f) f))
  have hsame : ∑ i, ∑ j, √(wInner μ (T i f) f) * orMatrix ρloc κ i j * √(wInner μ (T j f) f) =
      ∑ i, ∑ j, √(wInner μ (T i f) f) * ottoReznikoffMatrix ρloc κ i j *
        √(wInner μ (T j f) f) := rfl
  rw [hsame, heq] at hq
  linarith

/-- The `Γ₂` inequality obtained by feeding the `hOR`-shaped inequality
(`hOR_shape_of_local_poincare_and_coupling`, with `EnergyF = ‖∑ Tᵢ f‖²_μ`) into the existing
closing step `otto_reznikoff_interacting_poincare` under the Dobrushin/Gershgorin row-sum
condition. Conclusion: `γ ∑ᵢ ⟪Tᵢ f, f⟫ ≤ ‖∑ᵢ Tᵢ f‖²_μ`; this is a `Γ₂`-level statement, not a
Poincaré inequality, and discharges no hypothesis of the `su2_4d_*` theorems. -/
theorem gamma2_via_existing_closing_step {μ : (∀ i, X i) → ℝ} (hμ : ∀ x, 0 < μ x)
    (T : Fin N → ((∀ i, X i) → ℝ) →ₗ[ℝ] ((∀ i, X i) → ℝ))
    (hsym : ∀ i f g, wInner μ (T i f) g = wInner μ f (T i g))
    (hloc : ∀ i (h : (∀ i, X i) → ℝ),
      (∀ x (y : X i), h (Function.update x i y) = h x) → T i h = 0)
    (ρloc : Fin N → ℝ) (κ : Fin N → Fin N → ℝ) (hκ_diag : ∀ i, κ i i = 0)
    (hκ_sym : ∀ i j, κ i j = κ j i) (hκ_nn : ∀ i j, 0 ≤ κ i j) {γ : ℝ} (hγ : 0 ≤ γ)
    (hdom : ∀ i, γ ≤ ρloc i - ∑ j, κ i j)
    (hlocP : ∀ i f, ρloc i * ∑ x, μ x * condVar μ i f x ≤ wInner μ (T i f) f)
    (hκ : ∀ i j, i ≠ j → ∀ f, -(κ i j * √(wInner μ (T i f) f) * √(wInner μ (T j f) f)) ≤
      wInner μ (T i f) (T j f))
    (f : (∀ i, X i) → ℝ) :
    γ * ∑ i, wInner μ (T i f) f ≤ wInner μ (∑ i, T i f) (∑ j, T j f) := by
  have hρloc0 : ∀ i, 0 ≤ ρloc i := fun i => by
    have := hdom i
    have : 0 ≤ ∑ j, κ i j := Finset.sum_nonneg fun j _ => hκ_nn i j
    linarith
  have he_nn : ∀ i, 0 ≤ wInner μ (T i f) f := fun i =>
    le_trans (mul_nonneg (hρloc0 i) (Finset.sum_nonneg fun x _ =>
      mul_nonneg (hμ x).le (condVar_nonneg hμ i f x))) (hlocP i f)
  refine otto_reznikoff_interacting_poincare (v := fun i => √(wInner μ (T i f) f))
    hκ_diag hκ_sym hκ_nn hγ hdom ?_
    (hOR_shape_of_local_poincare_and_coupling hμ T hsym hloc ρloc κ hκ_diag hρloc0 hlocP hκ f)
  exact le_of_eq (Finset.sum_congr rfl fun i _ => (Real.sq_sqrt (he_nn i)).symm)

end FinInstance

/-! ### Non-vacuity: two coupled spins -/

section TwoSpin

/-- Two `±1` spins with ferromagnetic coupling: `μ(x) = 3/8` if `x₀ = x₁`, else `1/8`
(Ising pair with `tanh J = 1/2`). Not a product measure. -/
noncomputable def μ2 (x : Fin 2 → Bool) : ℝ := if x 0 = x 1 then 3 / 8 else 1 / 8

/-- Coupling matrix of the example: `κ₀₁ = κ₁₀ = 1/2`. -/
noncomputable def κ2 (i j : Fin 2) : ℝ := if i = j then 0 else 1 / 2

lemma μ2_pos (x : Fin 2 → Bool) : 0 < μ2 x := by
  unfold μ2; split_ifs <;> norm_num

lemma sum_fin2_bool (g : (Fin 2 → Bool) → ℝ) :
    ∑ x, g x = g ![false, false] + g ![false, true] + g ![true, false] + g ![true, true] := by
  rw [← (piFinTwoEquiv (fun _ => Bool)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [piFinTwoEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_bool]
  have e : ∀ a b : Bool, (Fin.cons a (Fin.cons b finZeroElim) : Fin 2 → Bool) = ![a, b] :=
    fun a b => rfl
  simp only [e]
  ring

lemma μ2_sum : ∑ x, μ2 x = 1 := by
  rw [sum_fin2_bool]; simp [μ2]; norm_num

/-- `μ2` is genuinely coupled: `μ(00) μ(11) ≠ μ(01) μ(10)`. -/
lemma μ2_not_product :
    μ2 ![false, false] * μ2 ![true, true] ≠ μ2 ![false, true] * μ2 ![true, false] := by
  simp [μ2]; norm_num

@[simp] lemma upd0 (a b y : Bool) :
    Function.update (![a, b] : Fin 2 → Bool) 0 y = ![y, b] := by
  funext j; fin_cases j <;> simp

@[simp] lemma upd1 (a b y : Bool) :
    Function.update (![a, b] : Fin 2 → Bool) 1 y = ![a, y] := by
  funext j; fin_cases j <;> simp

lemma twoSpin_key (f : (Fin 2 → Bool) → ℝ) :
    -(1 / 2 * √(wInner μ2 (fun x => f x - condExp μ2 0 f x) (fun x => f x - condExp μ2 0 f x)) *
        √(wInner μ2 (fun x => f x - condExp μ2 1 f x) (fun x => f x - condExp μ2 1 f x))) ≤
      wInner μ2 (fun x => f x - condExp μ2 0 f x) (fun x => f x - condExp μ2 1 f x) := by
  set a := f ![false, false] - f ![true, false] with ha
  set b := f ![true, true] - f ![false, true] with hb
  set c := f ![false, false] - f ![false, true] with hc
  set d := f ![true, true] - f ![true, false] with hd
  have h0 : wInner μ2 (fun x => f x - condExp μ2 0 f x) (fun x => f x - condExp μ2 0 f x) =
      3 / 32 * (a ^ 2 + b ^ 2) := by
    simp [wInner, sum_fin2_bool, condExp, partZ, μ2, ha, hb]
    ring
  have h1 : wInner μ2 (fun x => f x - condExp μ2 1 f x) (fun x => f x - condExp μ2 1 f x) =
      3 / 32 * (c ^ 2 + d ^ 2) := by
    simp [wInner, sum_fin2_bool, condExp, partZ, μ2, hc, hd]
    ring
  have h01 : wInner μ2 (fun x => f x - condExp μ2 0 f x) (fun x => f x - condExp μ2 1 f x) =
      3 / 32 * (1 / 2 * (a + b) ^ 2 - 1 / 4 * ((a - b) * (c - d))) := by
    simp [wInner, sum_fin2_bool, condExp, partZ, μ2, ha, hb, hc, hd]
    ring
  rw [h0, h1, h01]
  set P := (a - b) * (c - d) with hP
  have hab : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
  have hcd : (c - d) ^ 2 ≤ 2 * (c ^ 2 + d ^ 2) := by nlinarith [sq_nonneg (c + d)]
  have hP2 : P ^ 2 ≤ 4 * ((a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)) := by
    have := mul_le_mul hab hcd (sq_nonneg _) (by positivity)
    rw [hP, mul_pow]; linarith
  have hsqrt : 3 / 64 * |P| ≤ √(3 / 32 * (a ^ 2 + b ^ 2)) * √(3 / 32 * (c ^ 2 + d ^ 2)) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, sq_abs]
    nlinarith
  have hle : P ≤ |P| := le_abs_self P
  have hsq : 0 ≤ (a + b) ^ 2 := sq_nonneg _
  have e : 1 / 2 * √(3 / 32 * (a ^ 2 + b ^ 2)) * √(3 / 32 * (c ^ 2 + d ^ 2)) =
      1 / 2 * (√(3 / 32 * (a ^ 2 + b ^ 2)) * √(3 / 32 * (c ^ 2 + d ^ 2))) := by ring
  rw [e]
  linarith

lemma twoSpin_coupling (i j : Fin 2) (hij : i ≠ j) (f : (Fin 2 → Bool) → ℝ) :
    -(κ2 i j * √(∑ x, μ2 x * condVar μ2 i f x) * √(∑ x, μ2 x * condVar μ2 j f x)) ≤
      wInner μ2 (fun x => f x - condExp μ2 i f x) (fun x => f x - condExp μ2 j f x) := by
  rw [sum_condVar_eq μ2_pos, sum_condVar_eq μ2_pos]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simpa [κ2] using twoSpin_key f
  · have h := twoSpin_key f
    have e := wInner_comm μ2 (fun x => f x - condExp μ2 1 f x) (fun x => f x - condExp μ2 0 f x)
    simp only [κ2, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, if_false]
    rw [e]
    have e2 : ∀ p q : ℝ, 1 / 2 * p * q = 1 / 2 * q * p := fun p q => by ring
    rw [e2]
    exact h
  · exact absurd rfl hij

lemma twoSpin_coercive (v : Fin 2 → ℝ) :
    1 / 2 * ∑ i, v i ^ 2 ≤ ∑ i, ∑ j, v i * orMatrix (fun _ => (1 : ℝ)) κ2 i j * v j := by
  refine orMatrix_coercive_of_rowSum (fun _ => (1 : ℝ)) κ2 (fun i => by simp [κ2])
    (fun i j => by unfold κ2; by_cases h : i = j <;> simp [h, eq_comm])
    (fun i j => by unfold κ2; split_ifs <;> norm_num) (fun i => ?_) v
  fin_cases i <;> simp [κ2, Fin.sum_univ_two] <;> norm_num

/-- **Non-vacuity.** The Otto–Reznikoff heat-bath criterion applies to the coupled two-spin
measure `μ2` with `κ₀₁ = κ₁₀ = 1/2`, giving `½ Var_μ f ≤ μ(Var₀ f) + μ(Var₁ f)`. -/
theorem twoSpin_poincare (f : (Fin 2 → Bool) → ℝ) :
    1 / 2 * variance μ2 f ≤ ∑ i, ∑ x, μ2 x * condVar μ2 i f x :=
  otto_reznikoff_poincare_heatBath μ2_pos μ2_sum κ2 (by norm_num)
    (fun i j hij f => twoSpin_coupling i j hij f)
    (fun v _ => twoSpin_coercive v) f

end TwoSpin

end MathIR.Techniques.OttoReznikoffPoincare

#print axioms MathIR.Techniques.OttoReznikoffPoincare.poincare_of_gamma2
#print axioms MathIR.Techniques.OttoReznikoffPoincare.otto_reznikoff_poincare
#print axioms MathIR.Techniques.OttoReznikoffPoincare.otto_reznikoff_poincare_heatBath
#print axioms MathIR.Techniques.OttoReznikoffPoincare.orMatrix_coercive_of_rowSum
#print axioms MathIR.Techniques.OttoReznikoffPoincare.hOR_shape_of_local_poincare_and_coupling
#print axioms MathIR.Techniques.OttoReznikoffPoincare.gamma2_via_existing_closing_step
#print axioms MathIR.Techniques.OttoReznikoffPoincare.twoSpin_poincare
