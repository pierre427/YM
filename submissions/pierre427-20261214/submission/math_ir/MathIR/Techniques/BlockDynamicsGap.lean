import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Star.Real
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Analysis.Complex.Exponential

/-
  MathIR/Techniques/BlockDynamicsGap.lean
  ---------------------------------------
  Finite-state core of "spatial mixing ⇒ volume-uniform spectral gap": the block-dynamics
  comparison, the two-block (approximate tensorization) lemma, and the Martinelli
  overlap-averaging recursion, for heat-bath (Glauber) dynamics of a strictly positive
  probability measure on a finite product space.

  These are known theorems; this file is a first formalization of their finite-state,
  Poincaré (spectral-gap) form. Literature: F. Martinelli, "Lectures on Glauber dynamics for
  discrete spin models", Saint-Flour 1997 (LNM 1717, 1999), §§2–3 (block dynamics, two-block
  lemma, recursive bisection); F. Martinelli and E. Olivieri, Comm. Math. Phys. 161 (1994);
  S. L. Lu and H.-T. Yau, Comm. Math. Phys. 156 (1993). Classical analogue of the
  Kastoryano–Brandão quantum statement.

  Setting (all finite sums, no measure theory):
    * `Λ = ι` a `Fintype`, single-site spaces `S i` finite, `Ω = Cfg S = ∀ i, S i`;
    * `μ : PosProb Ω`: weight `μ.w > 0` everywhere, `Σ μ.w = 1`;
    * `fiber A x` = configurations equal to `x` off `A`; `condExp μ A f x = μ(f | x_{Λ∖A})`
      is the heat-bath operator `E_A`; `locVar μ A f x = Var_A f` (conditional variance);
    * `avg μ (fiber V x)`, `cvar`, `ccov` = mean / variance / covariance under `μ_V^x`
      (`V = univ` gives the global `μ`, `Var_μ`, `Cov_μ`; see `avg_univ`, `fiber_univ`);
    * `dirichlet μ f = Σ_i μ(Var_i f)`, `blockDirichlet μ 𝔅 f = Σ_{B∈𝔅} μ(Var_B f)`;
    * `UnifPoincare μ W c`: `Var_W^x f ≤ c Σ_{i∈W} μ_W^x(Var_i f)` for all `f` and all
      boundary conditions `x`.

  What is proved (all constants explicit):
    0. Infrastructure: `sum_mul_condExp` / `avg_mul_condExp` (tower property of `E_A` inside
       any `μ_V^x`, `A ⊆ V`, against `σ(x_{Λ∖A})`-measurable multipliers), `avg_locVar`
       (`μ_V^x(Var_A f) = Var_V^x f − Var_V^x(E_A f)`), Cauchy–Schwarz `ccov_sq_le`.
    1. `block_comparison`: block gap `γ` + boundary-uniform block Poincaré constant `C` +
       multiplicity `m` ⇒ `Var_μ f ≤ γ⁻¹ · C · m · D(f)`.
    2. `two_block` (conditional) / `two_block_global`: for `A, B ⊆ V` whose outside-σ-algebras
       are `ε`-decorrelated (`|Cov(u,v)| ≤ ε √Var u √Var v`) under `μ_V^x`, `0 ≤ ε < 1`,
       `Var_V^x f ≤ (1 − ε)⁻¹ (μ_V^x(Var_A f) + μ_V^x(Var_B f))`.
       `decorrelated_of_opNorm`: the operator form `‖E_A E_B g − μ_V^x g‖ ≤ ε ‖g − μ_V^x g‖`
       implies the covariance form.
    3. `split_average` (one level): `k ≥ 1` splits `(A_j, B_j)` of `V` with pairwise disjoint
       overlaps, each `ε`-decorrelated, and constant `c` on every `A_j, B_j` ⇒ constant
       `(1 − ε)⁻¹ (1 + 1/k) c` on `V`.
       `multiscale_poincare`: iterated over levels, constant
       `mlConst c₀ ε k n = c₀ ∏_{m<n} (1 − ε_m)⁻¹ (1 + 1/k_m)`;
       `mlConst_le_exp`: `≤ c₀ exp Σ_{m<n} (2ε_m + 1/k_m)` for `ε_m ≤ 1/2`;
       `multiscale_uniform_poincare`: under the explicit summability condition
       `Σ_{m<n} (2ε_m + 1/k_m) ≤ Σ` for all `n`, one constant `c₀ e^Σ` for every level;
       `global_poincare_of_unifPoincare_univ`: a boundary-uniform constant on `Λ` is the
       global heat-bath gap `Var_μ f ≤ c · D(f)`.
    Non-vacuity (all hypotheses discharged on concrete measures):
       `μ2_*`: uniform product measure on `{0,1}²` (`ε = 0`, `Var f ≤ D(f)` via
       `block_comparison`); `μI_*`: ferromagnetic pair `3/8` aligned, `1/8` anti-aligned (not a
       product), exact decorrelation `ε = 1/2`, `Var f ≤ 2(μVar₀ f + μVar₁ f)` and, via
       `split_average`, `Var f ≤ 4 D(f)`.

  classification: known_formalization
  scope: "exploratory_research"
  verification_level: 2 (audited: false, bridge_status: "unassessed")

  what_it_does_not_establish:
    - No strong spatial mixing estimate for any model: the decorrelation `ε` (or `ε_n`) is a
      hypothesis. Deriving it from a TV / boundary-influence bound (Martinelli–Olivieri SSM,
      Dobrushin–Shlosman) is not done here.
    - No lattice geometry: the recursive bisection of boxes of side `L_n ~ (3/2)^n` with
      `k_n ~ L_n^{1/3}` overlap strips and `ε_n ~ exp(-m L_n^{1/3})` is abstracted into the
      `Level` / `GoodSplit` hypotheses; it is not constructed.
    - Finite single-site spaces only. Nothing here applies directly to continuous spins such as
      SU(2) link variables; no Wilson measure is involved.
    - Poincaré / spectral gap only; no log-Sobolev or entropy version.
    - Nothing about Yang–Mills, its continuum limit, or a physical mass gap.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MathIR.Techniques.BlockDynamicsGap

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

/-- Configurations `Ω = ∏_{i ∈ Λ} S_i`. -/
abbrev Cfg (S : ι → Type*) := ∀ i, S i

/-- A strictly positive probability weight on a finite set. -/
structure PosProb (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  pos : ∀ x, 0 < w x
  sum_one : ∑ x, w x = 1

omit [DecidableEq ι] [∀ i, DecidableEq (S i)] in
theorem PosProb.nonempty {Ω : Type*} [Fintype Ω] (μ : PosProb Ω) : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := μ.sum_one
  simp at this

/-- The fiber of `A` through `x`: configurations agreeing with `x` off `A`. -/
def fiber (A : Finset ι) (x : Cfg S) : Finset (Cfg S) :=
  univ.filter (fun y => ∀ i, i ∉ A → y i = x i)

/-- `u` is `σ(x_{Λ∖A})`-measurable: it depends only on the coordinates outside `A`. -/
def OutMeas (A : Finset ι) (u : Cfg S → ℝ) : Prop :=
  ∀ x y : Cfg S, (∀ i, i ∉ A → y i = x i) → u y = u x

variable (μ : PosProb (Cfg S))

/-- Normalized `μ`-average over a finite set `s`. -/
noncomputable def avg (s : Finset (Cfg S)) (f : Cfg S → ℝ) : ℝ :=
  (∑ y ∈ s, μ.w y * f y) / ∑ y ∈ s, μ.w y

/-- Variance under the normalized restriction of `μ` to `s`. -/
noncomputable def cvar (s : Finset (Cfg S)) (f : Cfg S → ℝ) : ℝ :=
  avg μ s (fun y => (f y - avg μ s f) ^ 2)

/-- Covariance under the normalized restriction of `μ` to `s`. -/
noncomputable def ccov (s : Finset (Cfg S)) (f g : Cfg S → ℝ) : ℝ :=
  avg μ s (fun y => (f y - avg μ s f) * (g y - avg μ s g))

/-- Heat-bath operator `E_A f = μ(f | σ(x_{Λ∖A}))`. -/
noncomputable def condExp (A : Finset ι) (f : Cfg S → ℝ) (x : Cfg S) : ℝ :=
  avg μ (fiber A x) f

/-- Conditional variance `Var_A f`, as a function of the outside configuration. -/
noncomputable def locVar (A : Finset ι) (f : Cfg S → ℝ) (x : Cfg S) : ℝ :=
  cvar μ (fiber A x) f

/-! ### Fibers -/

theorem mem_fiber {A : Finset ι} {x y : Cfg S} :
    y ∈ fiber A x ↔ ∀ i, i ∉ A → y i = x i := by
  simp [fiber]

theorem self_mem_fiber (A : Finset ι) (x : Cfg S) : x ∈ fiber A x :=
  mem_fiber.2 fun _ _ => rfl

theorem mem_fiber_symm {A : Finset ι} {x y : Cfg S} (h : y ∈ fiber A x) : x ∈ fiber A y :=
  mem_fiber.2 fun i hi => (mem_fiber.1 h i hi).symm

theorem fiber_eq_of_mem {A : Finset ι} {x y : Cfg S} (h : y ∈ fiber A x) :
    fiber A y = fiber A x := by
  ext z
  simp only [mem_fiber]
  constructor
  · intro hz i hi; rw [hz i hi, mem_fiber.1 h i hi]
  · intro hz i hi; rw [hz i hi, mem_fiber.1 h i hi]

theorem fiber_subset {A V : Finset ι} (hAV : A ⊆ V) {x y : Cfg S} (hy : y ∈ fiber V x) :
    fiber A y ⊆ fiber V x := by
  intro z hz
  refine mem_fiber.2 fun i hi => ?_
  rw [mem_fiber.1 hz i (fun h => hi (hAV h)), mem_fiber.1 hy i hi]

theorem fiber_univ (x : Cfg S) : fiber (univ : Finset ι) x = univ := by
  ext y; simp [mem_fiber]

/-! ### Averages -/

theorem mass_pos {s : Finset (Cfg S)} (hs : s.Nonempty) : 0 < ∑ y ∈ s, μ.w y :=
  Finset.sum_pos (fun y _ => μ.pos y) hs

theorem avg_const {s : Finset (Cfg S)} (hs : s.Nonempty) (c : ℝ) :
    avg μ s (fun _ => c) = c := by
  have := mass_pos μ hs
  unfold avg; rw [← Finset.sum_mul]; field_simp

theorem avg_add (s : Finset (Cfg S)) (f g : Cfg S → ℝ) :
    avg μ s (fun y => f y + g y) = avg μ s f + avg μ s g := by
  unfold avg; rw [← add_div, ← Finset.sum_add_distrib]; simp [mul_add]

theorem avg_sub (s : Finset (Cfg S)) (f g : Cfg S → ℝ) :
    avg μ s (fun y => f y - g y) = avg μ s f - avg μ s g := by
  unfold avg; rw [← sub_div, ← Finset.sum_sub_distrib]; simp [mul_sub]

theorem avg_smul (s : Finset (Cfg S)) (c : ℝ) (f : Cfg S → ℝ) :
    avg μ s (fun y => c * f y) = c * avg μ s f := by
  unfold avg; rw [mul_div_assoc', Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun y _ => by ring

theorem avg_nonneg (s : Finset (Cfg S)) {f : Cfg S → ℝ} (hf : ∀ y, 0 ≤ f y) :
    0 ≤ avg μ s f := by
  unfold avg
  exact div_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (μ.pos y).le (hf y))
    (Finset.sum_nonneg fun y _ => (μ.pos y).le)

theorem avg_mono (s : Finset (Cfg S)) {f g : Cfg S → ℝ} (h : ∀ y ∈ s, f y ≤ g y) :
    avg μ s f ≤ avg μ s g := by
  unfold avg
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (h y hy) (μ.pos y).le)
    (Finset.sum_nonneg fun y _ => (μ.pos y).le)

theorem avg_congr (s : Finset (Cfg S)) {f g : Cfg S → ℝ} (h : ∀ y ∈ s, f y = g y) :
    avg μ s f = avg μ s g := by
  unfold avg; rw [Finset.sum_congr rfl fun y hy => by rw [h y hy]]

theorem avg_univ (f : Cfg S → ℝ) : avg μ univ f = ∑ x, μ.w x * f x := by
  unfold avg; rw [μ.sum_one, div_one]

/-! ### Variance and covariance -/

theorem cvar_eq (s : Finset (Cfg S)) (hs : s.Nonempty) (f : Cfg S → ℝ) :
    cvar μ s f = avg μ s (fun y => f y ^ 2) - avg μ s f ^ 2 := by
  unfold cvar
  have h1 : (fun y => (f y - avg μ s f) ^ 2) =
      fun y => (f y ^ 2 + (-2 * avg μ s f) * f y) + avg μ s f ^ 2 := by
    funext y; ring
  rw [h1, avg_add, avg_add, avg_smul, avg_const μ hs]; ring

theorem ccov_eq (s : Finset (Cfg S)) (hs : s.Nonempty) (f g : Cfg S → ℝ) :
    ccov μ s f g = avg μ s (fun y => f y * g y) - avg μ s f * avg μ s g := by
  unfold ccov
  have h1 : (fun y => (f y - avg μ s f) * (g y - avg μ s g)) =
      fun y => ((f y * g y + (-avg μ s g) * f y) + (-avg μ s f) * g y)
        + avg μ s f * avg μ s g := by
    funext y; ring
  rw [h1, avg_add, avg_add, avg_add, avg_smul, avg_smul, avg_const μ hs]; ring

theorem cvar_nonneg (s : Finset (Cfg S)) (f : Cfg S → ℝ) : 0 ≤ cvar μ s f :=
  avg_nonneg μ s fun _ => sq_nonneg _

/-- Cauchy–Schwarz for the conditional covariance. -/
theorem ccov_sq_le (s : Finset (Cfg S)) (f g : Cfg S → ℝ) :
    ccov μ s f g ^ 2 ≤ cvar μ s f * cvar μ s g := by
  unfold ccov cvar avg
  set Z := ∑ y ∈ s, μ.w y
  set a := fun y => f y - (∑ y ∈ s, μ.w y * f y) / Z
  set b := fun y => g y - (∑ y ∈ s, μ.w y * g y) / Z
  have hcs : (∑ y ∈ s, μ.w y * (a y * b y)) ^ 2 ≤
      (∑ y ∈ s, μ.w y * a y ^ 2) * ∑ y ∈ s, μ.w y * b y ^ 2 := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro y _; exact mul_nonneg (μ.pos y).le (sq_nonneg _)
    · intro y _; exact mul_nonneg (μ.pos y).le (sq_nonneg _)
    · intro y _; apply le_of_eq; ring
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right hcs (sq_nonneg _)

/-! ### Heat-bath operators: measurability and the tower property -/

theorem condExp_outMeas (A : Finset ι) (f : Cfg S → ℝ) : OutMeas A (condExp μ A f) := by
  intro x y hxy
  unfold condExp
  rw [fiber_eq_of_mem (mem_fiber.2 hxy)]

theorem condExp_of_outMeas {A : Finset ι} {u : Cfg S → ℝ} (hu : OutMeas A u) (x : Cfg S) :
    condExp μ A u x = u x := by
  unfold condExp
  rw [avg_congr μ _ (g := fun _ => u x) fun y hy => hu x y (mem_fiber.1 hy),
    avg_const μ ⟨x, self_mem_fiber A x⟩]

theorem locVar_outMeas (A : Finset ι) (f : Cfg S → ℝ) : OutMeas A (locVar μ A f) := by
  intro x y hxy
  unfold locVar
  rw [fiber_eq_of_mem (mem_fiber.2 hxy)]

/-- Fiber-swap identity: on a set `s` that is a union of `A`-fibers, multiplying by an
`A`-outside-measurable `h` commutes with the heat-bath operator `E_A` under `μ`. -/
theorem sum_mul_condExp {A : Finset ι} {s : Finset (Cfg S)}
    (hs : ∀ y ∈ s, fiber A y ⊆ s) {h : Cfg S → ℝ} (hh : OutMeas A h) (f : Cfg S → ℝ) :
    ∑ y ∈ s, μ.w y * (h y * condExp μ A f y) = ∑ y ∈ s, μ.w y * (h y * f y) := by
  set Z : Cfg S → ℝ := fun y => ∑ z ∈ fiber A y, μ.w z
  have hZ : ∀ y, 0 < Z y := fun y => mass_pos μ ⟨y, self_mem_fiber A y⟩
  have step1 : ∀ y ∈ s, μ.w y * (h y * condExp μ A f y) =
      ∑ z ∈ fiber A y, μ.w y * (h z * μ.w z * f z / Z z) := by
    intro y _
    unfold condExp avg
    rw [← Finset.mul_sum]
    congr 1
    have hr : ∑ z ∈ fiber A y, h z * μ.w z * f z / Z z =
        ∑ z ∈ fiber A y, h y / Z y * (μ.w z * f z) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      have hfz : fiber A z = fiber A y := fiber_eq_of_mem hz
      have hhz : h z = h y := hh y z (mem_fiber.1 hz)
      have hZz : Z z = Z y := by simp only [Z, hfz]
      rw [hhz, hZz]; ring
    rw [hr, ← Finset.mul_sum]
    simp only [Z]; ring
  rw [Finset.sum_congr rfl step1]
  rw [Finset.sum_comm' (t' := s) (s' := fun z => fiber A z)]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_mul]
    have := hZ z
    change Z z * (h z * μ.w z * f z / Z z) = _
    field_simp
  · intro y z
    constructor
    · rintro ⟨hy, hz⟩; exact ⟨mem_fiber_symm hz, hs y hy hz⟩
    · rintro ⟨hy, hz⟩; exact ⟨hs z hz hy, mem_fiber_symm hy⟩

/-- Tower property under the conditional measure of a larger volume `V ⊇ A`. -/
theorem avg_mul_condExp {A V : Finset ι} (hAV : A ⊆ V) (x : Cfg S) {h : Cfg S → ℝ}
    (hh : OutMeas A h) (f : Cfg S → ℝ) :
    avg μ (fiber V x) (fun y => h y * condExp μ A f y) = avg μ (fiber V x) (fun y => h y * f y) := by
  unfold avg
  rw [sum_mul_condExp μ (fun y hy => fiber_subset hAV hy) hh f]

theorem avg_condExp {A V : Finset ι} (hAV : A ⊆ V) (x : Cfg S) (f : Cfg S → ℝ) :
    avg μ (fiber V x) (condExp μ A f) = avg μ (fiber V x) f := by
  have h1 : OutMeas A (fun _ : Cfg S => (1 : ℝ)) := fun _ _ _ => rfl
  have := avg_mul_condExp μ hAV x h1 f
  simpa using this

/-- `μ_V^x(Var_A f) = Var_V^x(f) − Var_V^x(E_A f)` for `A ⊆ V`. -/
theorem avg_locVar {A V : Finset ι} (hAV : A ⊆ V) (x : Cfg S) (f : Cfg S → ℝ) :
    avg μ (fiber V x) (locVar μ A f) =
      cvar μ (fiber V x) f - cvar μ (fiber V x) (condExp μ A f) := by
  have hne : (fiber V x).Nonempty := ⟨x, self_mem_fiber V x⟩
  have hloc : ∀ y, locVar μ A f y = condExp μ A (fun z => f z ^ 2) y - condExp μ A f y ^ 2 :=
    fun y => cvar_eq μ _ ⟨y, self_mem_fiber A y⟩ f
  rw [avg_congr μ _ (fun y _ => hloc y), avg_sub, avg_condExp μ hAV,
    cvar_eq μ _ hne, cvar_eq μ _ hne, avg_condExp μ hAV]
  have hsq := avg_mul_condExp μ hAV x (condExp_outMeas μ A f) f
  have e1 : (fun y => condExp μ A f y ^ 2) = fun y => condExp μ A f y * condExp μ A f y := by
    funext y; ring
  rw [e1, hsq]
  have e2 : (fun y => condExp μ A f y * f y) = fun y => f y * condExp μ A f y := by
    funext y; ring
  rw [e2]
  ring

/-! ### (2) The two-block lemma -/

/-- The outside-σ-algebras `σ(x_{Λ∖A})` and `σ(x_{Λ∖B})` are `ε`-decorrelated under the
normalized restriction of `μ` to `s` (for `s = fiber V x` this is `μ(· | x_{Λ∖V})`):
`|Cov(u, v)| ≤ ε √Var u √Var v` for every `u` depending only on `x_{Λ∖A}` and every `v`
depending only on `x_{Λ∖B}`. -/
def Decorrelated (A B : Finset ι) (s : Finset (Cfg S)) (ε : ℝ) : Prop :=
  ∀ u v : Cfg S → ℝ, OutMeas A u → OutMeas B v →
    |ccov μ s u v| ≤ ε * Real.sqrt (cvar μ s u) * Real.sqrt (cvar μ s v)

/-- **Two-block lemma** (Martinelli–Olivieri / Lu–Yau step), conditional form: for
`A, B ⊆ V` and a boundary condition `x` outside `V`, if the outside-σ-algebras of `A` and `B`
are `ε`-decorrelated under `μ_V^x` with `ε < 1`, then
`Var_V^x f ≤ (1 − ε)⁻¹ (μ_V^x(Var_A f) + μ_V^x(Var_B f))`. -/
theorem two_block {A B V : Finset ι} (hA : A ⊆ V) (hB : B ⊆ V) (x : Cfg S) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hdec : Decorrelated μ A B (fiber V x) ε) (f : Cfg S → ℝ) :
    cvar μ (fiber V x) f ≤
      (1 - ε)⁻¹ * (avg μ (fiber V x) (locVar μ A f) + avg μ (fiber V x) (locVar μ B f)) := by
  set s := fiber V x with hs_def
  have hne : s.Nonempty := ⟨x, self_mem_fiber V x⟩
  set a := condExp μ A f
  set b := condExp μ B f
  have hlA := avg_locVar μ hA x f
  have hlB := avg_locVar μ hB x f
  rw [← hs_def] at hlA hlB
  set Vf := cvar μ s f
  set VA := cvar μ s a
  set VB := cvar μ s b
  have hVf : 0 ≤ Vf := cvar_nonneg μ s f
  have hVA : 0 ≤ VA := cvar_nonneg μ s a
  have hVB : 0 ≤ VB := cvar_nonneg μ s b
  -- `Cov(f, E_A f) = Var(E_A f)`
  have hfa : avg μ s (fun y => f y * a y) = avg μ s (fun y => a y * a y) := by
    rw [avg_mul_condExp μ hA x (condExp_outMeas μ A f) f]
    exact avg_congr μ _ fun y _ => by ring
  have hfb : avg μ s (fun y => f y * b y) = avg μ s (fun y => b y * b y) := by
    rw [avg_mul_condExp μ hB x (condExp_outMeas μ B f) f]
    exact avg_congr μ _ fun y _ => by ring
  have ha : avg μ s a = avg μ s f := avg_condExp μ hA x f
  have hb : avg μ s b = avg μ s f := avg_condExp μ hB x f
  have hVA' : VA = avg μ s (fun y => a y * a y) - avg μ s a ^ 2 := by
    show cvar μ s a = _
    rw [cvar_eq μ s hne]; congr 1; exact avg_congr μ _ fun y _ => by ring
  have hVB' : VB = avg μ s (fun y => b y * b y) - avg μ s b ^ 2 := by
    show cvar μ s b = _
    rw [cvar_eq μ s hne]; congr 1; exact avg_congr μ _ fun y _ => by ring
  have key1 : ccov μ s f (fun y => a y + b y) = VA + VB := by
    rw [ccov_eq μ s hne, avg_add,
      avg_congr μ s (g := fun y => f y * a y + f y * b y) (fun y _ => by ring), avg_add,
      hfa, hfb, hVA', hVB', ha, hb]
    ring
  have key2 : cvar μ s (fun y => a y + b y) = VA + VB + 2 * ccov μ s a b := by
    rw [cvar_eq μ s hne, ccov_eq μ s hne, avg_add,
      avg_congr μ s (g := fun y => a y * a y + 2 * (a y * b y) + b y * b y)
        (fun y _ => by ring), avg_add, avg_add, avg_smul, hVA', hVB']
    ring
  have hcs := ccov_sq_le μ s f (fun y => a y + b y)
  rw [key1, key2] at hcs
  have hd := hdec a b (condExp_outMeas μ A f) (condExp_outMeas μ B f)
  have hamgm : 2 * (Real.sqrt VA * Real.sqrt VB) ≤ VA + VB := by
    nlinarith [sq_nonneg (Real.sqrt VA - Real.sqrt VB), Real.sq_sqrt hVA, Real.sq_sqrt hVB]
  have hc : ccov μ s a b ≤ ε * (Real.sqrt VA * Real.sqrt VB) := by
    have := (abs_le.1 hd).2; linarith [mul_assoc ε (Real.sqrt VA) (Real.sqrt VB)]
  have hc2 : 2 * ccov μ s a b ≤ ε * (VA + VB) := by nlinarith
  rw [hlA, hlB]
  replace hcs : (VA + VB) ^ 2 ≤ Vf * (VA + VB + 2 * ccov μ s a b) := hcs
  generalize ccov μ s a b = c at hcs hc2
  clear_value Vf VA VB
  have hT : 0 ≤ VA + VB := by positivity
  have hTle : VA + VB ≤ (1 + ε) * Vf := by
    rcases hT.eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · have h1 : (VA + VB) * (VA + VB) ≤ ((1 + ε) * Vf) * (VA + VB) := by
        have : Vf * (VA + VB + 2 * c) ≤ Vf * ((VA + VB) + ε * (VA + VB)) :=
          mul_le_mul_of_nonneg_left (by linarith) hVf
        nlinarith
      exact le_of_mul_le_mul_right h1 hpos
  rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]
  nlinarith

/-- Global (unconditioned) two-block lemma: `V = Λ`, so `μ_V^x = μ` and
`Var_μ f ≤ (1 − ε)⁻¹ (μ(Var_A f) + μ(Var_B f))`. -/
theorem two_block_global {A B : Finset ι} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hdec : Decorrelated μ A B univ ε) (f : Cfg S → ℝ) :
    cvar μ univ f ≤ (1 - ε)⁻¹ * (avg μ univ (locVar μ A f) + avg μ univ (locVar μ B f)) := by
  obtain ⟨x⟩ := μ.nonempty
  have := two_block μ (subset_univ A) (subset_univ B) x hε0 hε1
    (by rw [fiber_univ]; exact hdec) f
  simpa [fiber_univ] using this

/-- The operator-norm mixing hypothesis `‖E_A E_B g − μ_V^x g‖ ≤ ε ‖g − μ_V^x g‖` in
`L²(μ_V^x)` (written with variances, since `E_A E_B` preserves `μ_V^x`-means) implies the
covariance-decay hypothesis `Decorrelated`. -/
theorem decorrelated_of_opNorm {A B V : Finset ι} (hA : A ⊆ V) (x : Cfg S)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hop : ∀ g : Cfg S → ℝ,
      cvar μ (fiber V x) (condExp μ A (condExp μ B g)) ≤ ε ^ 2 * cvar μ (fiber V x) g) :
    Decorrelated μ A B (fiber V x) ε := by
  intro u v hu hv
  set s := fiber V x
  have hne : s.Nonempty := ⟨x, self_mem_fiber V x⟩
  set w := condExp μ A (condExp μ B v)
  have hBv : condExp μ B v = v := funext (condExp_of_outMeas μ hv)
  have hw : w = condExp μ A v := by simp only [w, hBv]
  have h1 : avg μ s (fun y => u y * w y) = avg μ s (fun y => u y * v y) := by
    rw [hw]; exact avg_mul_condExp μ hA x hu v
  have h2 : avg μ s w = avg μ s v := by rw [hw]; exact avg_condExp μ hA x v
  have hcov : ccov μ s u v = ccov μ s u w := by
    rw [ccov_eq μ s hne, ccov_eq μ s hne, h1, h2]
  rw [hcov]
  have hcs := ccov_sq_le μ s u w
  have hu0 := cvar_nonneg μ s u
  have hw0 := cvar_nonneg μ s w
  have hv0 := cvar_nonneg μ s v
  have habs : |ccov μ s u w| ≤ Real.sqrt (cvar μ s u) * Real.sqrt (cvar μ s w) := by
    rw [← Real.sqrt_mul hu0, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hcs
  have hsw : Real.sqrt (cvar μ s w) ≤ ε * Real.sqrt (cvar μ s v) := by
    calc Real.sqrt (cvar μ s w) ≤ Real.sqrt (ε ^ 2 * cvar μ s v) := Real.sqrt_le_sqrt (hop v)
      _ = ε * Real.sqrt (cvar μ s v) := by
        rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε0]
  calc |ccov μ s u w| ≤ Real.sqrt (cvar μ s u) * Real.sqrt (cvar μ s w) := habs
    _ ≤ Real.sqrt (cvar μ s u) * (ε * Real.sqrt (cvar μ s v)) :=
        mul_le_mul_of_nonneg_left hsw (Real.sqrt_nonneg _)
    _ = ε * Real.sqrt (cvar μ s u) * Real.sqrt (cvar μ s v) := by ring

/-! ### Dirichlet forms and the block-dynamics comparison (1) -/

/-- Single-site heat-bath variance `Var_i f`. -/
noncomputable def siteVar (i : ι) (f : Cfg S → ℝ) : Cfg S → ℝ := locVar μ {i} f

/-- Heat-bath (Glauber) Dirichlet form `D(f) = Σ_i μ(Var_i f)`. -/
noncomputable def dirichlet (f : Cfg S → ℝ) : ℝ := ∑ i, avg μ univ (siteVar μ i f)

/-- Block Dirichlet form `D_𝔅(f) = Σ_{B ∈ 𝔅} μ(Var_B f)`. -/
noncomputable def blockDirichlet (𝔅 : Finset (Finset ι)) (f : Cfg S → ℝ) : ℝ :=
  ∑ B ∈ 𝔅, avg μ univ (locVar μ B f)

/-- Poincaré inequality for the conditional measures on `W`, **uniformly in the boundary
condition**: `Var_W^x f ≤ c Σ_{i ∈ W} μ_W^x(Var_i f)` for every `f` and every `x`. -/
def UnifPoincare (W : Finset ι) (c : ℝ) : Prop :=
  ∀ (f : Cfg S → ℝ) (x : Cfg S),
    locVar μ W f x ≤ c * ∑ i ∈ W, condExp μ W (siteVar μ i f) x

theorem siteVar_nonneg (i : ι) (f : Cfg S → ℝ) (x : Cfg S) : 0 ≤ siteVar μ i f x :=
  cvar_nonneg μ _ f

theorem avg_sum (s : Finset (Cfg S)) {κ : Type*} (t : Finset κ) (F : κ → Cfg S → ℝ) :
    avg μ s (fun y => ∑ i ∈ t, F i y) = ∑ i ∈ t, avg μ s (F i) := by
  unfold avg
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]

/-- Averaging a uniform conditional Poincaré inequality on `W ⊆ V` against `μ_V^x`. -/
theorem avg_locVar_le {W V : Finset ι} (hWV : W ⊆ V) (x : Cfg S) {c : ℝ}
    (hP : UnifPoincare μ W c) (f : Cfg S → ℝ) :
    avg μ (fiber V x) (locVar μ W f) ≤
      c * ∑ i ∈ W, avg μ (fiber V x) (siteVar μ i f) := by
  calc avg μ (fiber V x) (locVar μ W f)
      ≤ avg μ (fiber V x) (fun y => c * ∑ i ∈ W, condExp μ W (siteVar μ i f) y) :=
        avg_mono μ _ fun y _ => hP f y
    _ = c * ∑ i ∈ W, avg μ (fiber V x) (siteVar μ i f) := by
        rw [avg_smul, avg_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => avg_condExp μ hWV x _

theorem UnifPoincare.mono {W : Finset ι} {c c' : ℝ} (h : UnifPoincare μ W c) (hcc : c ≤ c') :
    UnifPoincare μ W c' := by
  intro f x
  have h0 : 0 ≤ ∑ i ∈ W, condExp μ W (siteVar μ i f) x :=
    Finset.sum_nonneg fun i _ => avg_nonneg μ _ (siteVar_nonneg μ i f)
  exact (h f x).trans (mul_le_mul_of_nonneg_right hcc h0)

/-- A boundary-uniform Poincaré inequality on the whole volume `Λ` is the global spectral-gap
(Poincaré) inequality `Var_μ f ≤ c · D(f)`. -/
theorem global_poincare_of_unifPoincare_univ {c : ℝ} (h : UnifPoincare μ univ c)
    (f : Cfg S → ℝ) : cvar μ univ f ≤ c * dirichlet μ f := by
  obtain ⟨x⟩ := μ.nonempty
  have := h f x
  simpa [locVar, condExp, fiber_univ, dirichlet] using this

/-- **Block-dynamics comparison** (Martinelli, Saint-Flour notes, block dynamics): if the block
dynamics has spectral gap `γ` (`Var_μ f ≤ γ⁻¹ D_𝔅(f)`), each block `B ∈ 𝔅` satisfies a
Poincaré inequality with constant `C` uniformly in the boundary condition, and every site lies
in at most `m` blocks, then `Var_μ f ≤ γ⁻¹ · C · m · D(f)`. -/
theorem block_comparison (𝔅 : Finset (Finset ι)) {γ C : ℝ} {m : ℕ} (hγ : 0 < γ)
    (hC : 0 ≤ C)
    (hblock : ∀ f : Cfg S → ℝ, cvar μ univ f ≤ γ⁻¹ * blockDirichlet μ 𝔅 f)
    (hloc : ∀ B ∈ 𝔅, UnifPoincare μ B C)
    (hmult : ∀ i, (𝔅.filter (fun B => i ∈ B)).card ≤ m) (f : Cfg S → ℝ) :
    cvar μ univ f ≤ γ⁻¹ * C * m * dirichlet μ f := by
  obtain ⟨x⟩ := μ.nonempty
  set a : ι → ℝ := fun i => avg μ univ (siteVar μ i f)
  have ha : ∀ i, 0 ≤ a i := fun i => avg_nonneg μ _ (siteVar_nonneg μ i f)
  have hB : ∀ B ∈ 𝔅, avg μ univ (locVar μ B f) ≤ C * ∑ i ∈ B, a i := by
    intro B hB
    have := avg_locVar_le μ (subset_univ B) x (hloc B hB) f
    simpa [fiber_univ] using this
  have hswap : ∑ B ∈ 𝔅, ∑ i ∈ B, a i =
      ∑ i, ∑ B ∈ 𝔅.filter (fun B => i ∈ B), a i := by
    apply Finset.sum_comm'
    intro B i
    simp [Finset.mem_filter]
  have hcount : ∑ B ∈ 𝔅, ∑ i ∈ B, a i ≤ m * ∑ i, a i := by
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmult i) (ha i)
  have hDB : blockDirichlet μ 𝔅 f ≤ C * (m * dirichlet μ f) := by
    calc blockDirichlet μ 𝔅 f ≤ ∑ B ∈ 𝔅, C * ∑ i ∈ B, a i := Finset.sum_le_sum hB
      _ = C * ∑ B ∈ 𝔅, ∑ i ∈ B, a i := by rw [Finset.mul_sum]
      _ ≤ C * (m * dirichlet μ f) := mul_le_mul_of_nonneg_left hcount hC
  calc cvar μ univ f ≤ γ⁻¹ * blockDirichlet μ 𝔅 f := hblock f
    _ ≤ γ⁻¹ * (C * (m * dirichlet μ f)) :=
        mul_le_mul_of_nonneg_left hDB (inv_nonneg.2 hγ.le)
    _ = γ⁻¹ * C * m * dirichlet μ f := by ring

/-! ### (3) One-level recursion with overlap averaging, and the multiscale iteration -/

/-- **One-level recursion** (Martinelli's overlap-averaging step). Let `V` be split in `k ≥ 1`
ways into `A_j, B_j ⊆ V` whose overlaps `A_j ∩ B_j` are pairwise disjoint, each pair being
`ε`-decorrelated under every conditional measure `μ_V^x`. If every `A_j, B_j` satisfies a
boundary-uniform Poincaré inequality with constant `c`, then so does `V`, with constant
`(1 − ε)⁻¹ (1 + 1/k) c`. -/
theorem split_average {V : Finset ι} {k : ℕ} (hk : 0 < k) (A B : Fin k → Finset ι)
    (hA : ∀ j, A j ⊆ V) (hB : ∀ j, B j ⊆ V)
    (hdisj : ∀ j j', j ≠ j' → Disjoint (A j ∩ B j) (A j' ∩ B j'))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hdec : ∀ j x, Decorrelated μ (A j) (B j) (fiber V x) ε)
    {c : ℝ} (hc : 0 ≤ c) (hPA : ∀ j, UnifPoincare μ (A j) c) (hPB : ∀ j, UnifPoincare μ (B j) c) :
    UnifPoincare μ V ((1 - ε)⁻¹ * (1 + 1 / (k : ℝ)) * c) := by
  intro f x
  set s := fiber V x
  set a : ι → ℝ := fun i => avg μ s (siteVar μ i f)
  have ha : ∀ i, 0 ≤ a i := fun i => avg_nonneg μ _ (siteVar_nonneg μ i f)
  set K := (1 - ε)⁻¹ * c
  have hK : 0 ≤ K := mul_nonneg (inv_nonneg.2 (by linarith)) hc
  have hX : ∀ j, locVar μ V f x ≤ K * (∑ i ∈ A j, a i + ∑ i ∈ B j, a i) := by
    intro j
    have h2 := two_block μ (hA j) (hB j) x hε0 hε1 (hdec j x) f
    have h3 := avg_locVar_le μ (hA j) x (hPA j) f
    have h4 := avg_locVar_le μ (hB j) x (hPB j) f
    calc locVar μ V f x = cvar μ s f := rfl
      _ ≤ (1 - ε)⁻¹ * (avg μ s (locVar μ (A j) f) + avg μ s (locVar μ (B j) f)) := h2
      _ ≤ (1 - ε)⁻¹ * (c * ∑ i ∈ A j, a i + c * ∑ i ∈ B j, a i) :=
          mul_le_mul_of_nonneg_left (add_le_add h3 h4) (inv_nonneg.2 (by linarith))
      _ = K * (∑ i ∈ A j, a i + ∑ i ∈ B j, a i) := by simp only [K]; ring
  -- overlap counting
  have hpair : ∀ j, ∑ i ∈ A j, a i + ∑ i ∈ B j, a i ≤
      ∑ i ∈ V, a i + ∑ i ∈ A j ∩ B j, a i := by
    intro j
    rw [← Finset.sum_union_inter]
    have : ∑ i ∈ A j ∪ B j, a i ≤ ∑ i ∈ V, a i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset (hA j) (hB j))
        fun i _ _ => ha i
    linarith
  have hover : ∑ j, ∑ i ∈ A j ∩ B j, a i ≤ ∑ i ∈ V, a i := by
    rw [← Finset.sum_biUnion (fun j _ j' _ hjj' => hdisj j j' hjj')]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => ha i
    intro i hi
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hi
    exact hA j (Finset.mem_inter.1 hj).1
  have hsum : (k : ℝ) * locVar μ V f x ≤ K * (((k : ℝ) + 1) * ∑ i ∈ V, a i) := by
    calc (k : ℝ) * locVar μ V f x = ∑ _j : Fin k, locVar μ V f x := by simp
      _ ≤ ∑ j : Fin k, K * (∑ i ∈ A j, a i + ∑ i ∈ B j, a i) := Finset.sum_le_sum fun j _ => hX j
      _ ≤ ∑ j : Fin k, K * (∑ i ∈ V, a i + ∑ i ∈ A j ∩ B j, a i) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpair j) hK
      _ = K * ((k : ℝ) * ∑ i ∈ V, a i + ∑ j, ∑ i ∈ A j ∩ B j, a i) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]; simp
      _ ≤ K * ((k : ℝ) * ∑ i ∈ V, a i + ∑ i ∈ V, a i) := by gcongr
      _ = K * (((k : ℝ) + 1) * ∑ i ∈ V, a i) := by ring
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hgoal : ∑ i ∈ V, condExp μ V (siteVar μ i f) x = ∑ i ∈ V, a i := rfl
  rw [hgoal]
  have e : (1 - ε)⁻¹ * (1 + 1 / (k : ℝ)) * c * ∑ i ∈ V, a i =
      K * (((k : ℝ) + 1) * ∑ i ∈ V, a i) / k := by
    simp only [K]; field_simp
  rw [e, le_div_iff₀ hkpos]
  linarith

/-- The multiscale constant `c_n = c_0 ∏_{m<n} (1 − ε_m)⁻¹ (1 + 1/k_m)`. -/
noncomputable def mlConst (c0 : ℝ) (ε : ℕ → ℝ) (k : ℕ → ℕ) (n : ℕ) : ℝ :=
  c0 * ∏ m ∈ Finset.range n, ((1 - ε m)⁻¹ * (1 + 1 / (k m : ℝ)))

/-- Explicit bound on the multiscale constant:
`c_n ≤ c_0 · exp(Σ_{m<n} (2 ε_m + 1/k_m))` when `0 ≤ ε_m ≤ 1/2`. -/
theorem mlConst_le_exp {c0 : ℝ} (hc0 : 0 ≤ c0) {ε : ℕ → ℝ} {k : ℕ → ℕ}
    (hε0 : ∀ m, 0 ≤ ε m) (hε : ∀ m, ε m ≤ 1 / 2) (n : ℕ) :
    mlConst c0 ε k n ≤ c0 * Real.exp (∑ m ∈ Finset.range n, (2 * ε m + 1 / (k m : ℝ))) := by
  unfold mlConst
  apply mul_le_mul_of_nonneg_left _ hc0
  rw [Real.exp_sum]
  apply Finset.prod_le_prod
  · intro m _
    have h1 : 0 < 1 - ε m := by linarith [hε m]
    have h2 : (0 : ℝ) ≤ 1 / (k m : ℝ) := by positivity
    positivity
  · intro m _
    have h1 : 0 < 1 - ε m := by linarith [hε m]
    have hinv : (1 - ε m)⁻¹ ≤ 1 + 2 * ε m := by
      rw [inv_le_iff_one_le_mul₀ h1]; nlinarith [hε0 m, hε m]
    have hk0 : (0 : ℝ) ≤ 1 / (k m : ℝ) := by positivity
    rw [Real.exp_add]
    apply mul_le_mul _ _ (by linarith) (Real.exp_pos _).le
    · calc (1 - ε m)⁻¹ ≤ 1 + 2 * ε m := hinv
        _ = 2 * ε m + 1 := by ring
        _ ≤ Real.exp (2 * ε m) := Real.add_one_le_exp _
    · calc 1 + 1 / (k m : ℝ) = 1 / (k m : ℝ) + 1 := by ring
        _ ≤ Real.exp (1 / (k m : ℝ)) := Real.add_one_le_exp _

/-- A split of `W` into `k` pairs of level-`n` volumes with pairwise disjoint overlaps, each pair
`ε`-decorrelated under every conditional measure `μ_W^x`. -/
def GoodSplit (Level : Finset ι → Prop) (W : Finset ι) (k : ℕ) (ε : ℝ) : Prop :=
  ∃ A B : Fin k → Finset ι, (∀ j, A j ⊆ W) ∧ (∀ j, B j ⊆ W) ∧
    (∀ j, Level (A j)) ∧ (∀ j, Level (B j)) ∧
    (∀ j j', j ≠ j' → Disjoint (A j ∩ B j) (A j' ∩ B j')) ∧
    ∀ j x, Decorrelated μ (A j) (B j) (fiber W x) ε

/-- **Multiscale iteration.** Volumes are organized in levels; level-`0` volumes satisfy a
boundary-uniform Poincaré inequality with constant `c_0`, and every level-`(n+1)` volume admits
a `GoodSplit` into level-`n` volumes with `k_n ≥ 1` splits and decorrelation `ε_n < 1`. Then
every level-`n` volume satisfies the boundary-uniform Poincaré inequality with constant
`mlConst c_0 ε k n`. -/
theorem multiscale_poincare (Level : ℕ → Finset ι → Prop) {c0 : ℝ} (hc0 : 0 ≤ c0)
    {ε : ℕ → ℝ} {k : ℕ → ℕ} (hε0 : ∀ n, 0 ≤ ε n) (hε1 : ∀ n, ε n < 1) (hk : ∀ n, 0 < k n)
    (hbase : ∀ W, Level 0 W → UnifPoincare μ W c0)
    (hstep : ∀ n W, Level (n + 1) W → GoodSplit μ (Level n) W (k n) (ε n)) :
    ∀ n W, Level n W → UnifPoincare μ W (mlConst c0 ε k n) := by
  intro n
  induction n with
  | zero => intro W hW; simpa [mlConst] using hbase W hW
  | succ n ih =>
    intro W hW
    obtain ⟨A, B, hA, hB, hLA, hLB, hdisj, hdec⟩ := hstep n W hW
    have hcn : 0 ≤ mlConst c0 ε k n := by
      unfold mlConst
      refine mul_nonneg hc0 (Finset.prod_nonneg fun m _ => ?_)
      have := hε1 m
      have : (0 : ℝ) ≤ 1 / (k m : ℝ) := by positivity
      exact mul_nonneg (inv_nonneg.2 (by linarith)) (by linarith)
    have := split_average μ (hk n) A B hA hB hdisj (hε0 n) (hε1 n) hdec hcn
      (fun j => ih _ (hLA j)) (fun j => ih _ (hLB j))
    convert this using 1
    unfold mlConst
    rw [Finset.prod_range_succ]; ring

/-- **Volume-uniform spectral gap from summable decorrelation.** Under the hypotheses of
`multiscale_poincare`, with `ε_n ≤ 1/2` and the explicit summability condition
`Σ_{m<n} (2 ε_m + 1/k_m) ≤ Σ` for all `n`, every volume of every level satisfies the
boundary-uniform Poincaré inequality with the single constant `c_0 · e^Σ`. -/
theorem multiscale_uniform_poincare (Level : ℕ → Finset ι → Prop) {c0 : ℝ} (hc0 : 0 ≤ c0)
    {ε : ℕ → ℝ} {k : ℕ → ℕ} (hε0 : ∀ n, 0 ≤ ε n) (hε : ∀ n, ε n ≤ 1 / 2) (hk : ∀ n, 0 < k n)
    {Ssum : ℝ} (hsum : ∀ n, ∑ m ∈ Finset.range n, (2 * ε m + 1 / (k m : ℝ)) ≤ Ssum)
    (hbase : ∀ W, Level 0 W → UnifPoincare μ W c0)
    (hstep : ∀ n W, Level (n + 1) W → GoodSplit μ (Level n) W (k n) (ε n)) :
    ∀ n W, Level n W → UnifPoincare μ W (c0 * Real.exp Ssum) := by
  intro n W hW
  have h := multiscale_poincare μ Level hc0 hε0 (fun n => by linarith [hε n]) hk hbase hstep n W hW
  refine h.mono μ ((mlConst_le_exp hc0 hε0 hε n).trans ?_)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hsum n)) hc0

/-- Singleton blocks always satisfy the boundary-uniform Poincaré inequality with `c = 1`. -/
theorem unifPoincare_singleton (i : ι) : UnifPoincare μ {i} 1 := by
  intro f x
  simp only [Finset.sum_singleton, one_mul]
  exact (condExp_of_outMeas μ (locVar_outMeas μ {i} f) x).symm.le

/-! ### Non-vacuity: a two-site example -/

/-- Two Ising-type sites. -/
abbrev S2 : Fin 2 → Type := fun _ => Bool

/-- Uniform (product) measure on `{0,1}²`. -/
noncomputable def μ2 : PosProb (Cfg S2) where
  w := fun _ => 1 / 4
  pos := fun _ => by norm_num
  sum_one := by simp [Finset.sum_const, Finset.card_univ]

theorem μ2_avg (F : Cfg S2 → ℝ) :
    avg μ2 univ F = (1 / 4) * ∑ p : Bool × Bool, F ((finTwoArrowEquiv Bool).symm p) := by
  rw [avg_univ]
  simp only [μ2]
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (finTwoArrowEquiv Bool) _ _
    (fun x => congrArg F ((finTwoArrowEquiv Bool).symm_apply_apply x).symm)

theorem μ2_decorrelated : Decorrelated μ2 {0} {1} univ 0 := by
  intro u v hu hv
  have hu' : ∀ x : Cfg S2, u x = u (fun _ => x 1) := by
    intro x; refine (hu x _ ?_).symm; intro i hi
    fin_cases i
    · simp at hi
    · rfl
  have hv' : ∀ x : Cfg S2, v x = v (fun _ => x 0) := by
    intro x; refine (hv x _ ?_).symm; intro i hi
    fin_cases i
    · rfl
    · simp at hi
  have hne : (univ : Finset (Cfg S2)).Nonempty := univ_nonempty_iff.2 μ2.nonempty
  have hzero : ccov μ2 univ u v = 0 := by
    rw [ccov_eq μ2 univ hne, μ2_avg, μ2_avg, μ2_avg]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    rw [hu' ((finTwoArrowEquiv Bool).symm (true, true)),
      hu' ((finTwoArrowEquiv Bool).symm (true, false)),
      hu' ((finTwoArrowEquiv Bool).symm (false, true)),
      hu' ((finTwoArrowEquiv Bool).symm (false, false)),
      hv' ((finTwoArrowEquiv Bool).symm (true, true)),
      hv' ((finTwoArrowEquiv Bool).symm (true, false)),
      hv' ((finTwoArrowEquiv Bool).symm (false, true)),
      hv' ((finTwoArrowEquiv Bool).symm (false, false))]
    simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hzero]; simp

/-- Two-block lemma on the concrete example (`ε = 0`): Efron–Stein for two sites. -/
theorem μ2_two_block (f : Cfg S2 → ℝ) :
    cvar μ2 univ f ≤ avg μ2 univ (locVar μ2 {0} f) + avg μ2 univ (locVar μ2 {1} f) := by
  have := two_block_global μ2 le_rfl zero_lt_one μ2_decorrelated f
  simpa using this

/-- Block comparison on the concrete example: cover `{{0},{1}}`, `γ = 1`, `C = 1`, `m = 1`,
giving the global heat-bath gap `Var f ≤ D(f)`. All hypotheses of `block_comparison` are
discharged. -/
theorem μ2_block_comparison (f : Cfg S2 → ℝ) : cvar μ2 univ f ≤ dirichlet μ2 f := by
  have hne : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  have h := block_comparison μ2 {{0}, {1}} (γ := 1) (C := 1) (m := 1) one_pos zero_le_one
    (fun g => by
      rw [blockDirichlet, Finset.sum_pair hne, inv_one, one_mul]
      exact μ2_two_block g)
    (fun B hB => by
      rcases Finset.mem_insert.1 hB with h | h
      · rw [h]; exact unifPoincare_singleton μ2 0
      · rw [Finset.mem_singleton.1 h]; exact unifPoincare_singleton μ2 1)
    (by decide) f
  simpa using h

/-! ### Non-vacuity with genuine correlation: a ferromagnetic two-site pair (`ε = 1/2`) -/

/-- Two-site ferromagnetic weight: `3/8` on aligned pairs, `1/8` on anti-aligned pairs
(an Ising pair with `tanh β = 1/2`). Not a product measure. -/
noncomputable def μI : PosProb (Cfg S2) where
  w := fun x => if x 0 = x 1 then 3 / 8 else 1 / 8
  pos := fun x => by split_ifs <;> norm_num
  sum_one := by
    rw [← Fintype.sum_equiv (finTwoArrowEquiv Bool).symm
      (fun p => if ((finTwoArrowEquiv Bool).symm p) 0 = ((finTwoArrowEquiv Bool).symm p) 1
        then (3 / 8 : ℝ) else 1 / 8) _ (fun _ => rfl)]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, finTwoArrowEquiv_symm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

theorem μI_avg (F : Cfg S2 → ℝ) :
    avg μI univ F = ∑ p : Bool × Bool, μI.w ((finTwoArrowEquiv Bool).symm p) *
      F ((finTwoArrowEquiv Bool).symm p) := by
  rw [avg_univ]
  exact Fintype.sum_equiv (finTwoArrowEquiv Bool) _ _
    (fun x => by rw [(finTwoArrowEquiv Bool).symm_apply_apply x])

/-- The outside-σ-algebras of `{0}` and `{1}` (i.e. `σ(x₁)` and `σ(x₀)`) are exactly
`1/2`-decorrelated under the ferromagnetic pair measure. -/
theorem μI_decorrelated : Decorrelated μI {0} {1} univ (1 / 2) := by
  intro u v hu hv
  have hu' : ∀ x : Cfg S2, u x = u (fun _ => x 1) := by
    intro x; refine (hu x _ ?_).symm; intro i hi
    fin_cases i
    · simp at hi
    · rfl
  have hv' : ∀ x : Cfg S2, v x = v (fun _ => x 0) := by
    intro x; refine (hv x _ ?_).symm; intro i hi
    fin_cases i
    · rfl
    · simp at hi
  have hne : (univ : Finset (Cfg S2)).Nonempty := univ_nonempty_iff.2 μI.nonempty
  set Ut := u (fun _ => true)
  set Uf := u (fun _ => false)
  set Vt := v (fun _ => true)
  set Vf := v (fun _ => false)
  have expand : ∀ (F : Cfg S2 → ℝ), avg μI univ F =
      3 / 8 * F ((finTwoArrowEquiv Bool).symm (true, true)) +
      1 / 8 * F ((finTwoArrowEquiv Bool).symm (true, false)) +
      (1 / 8 * F ((finTwoArrowEquiv Bool).symm (false, true)) +
      3 / 8 * F ((finTwoArrowEquiv Bool).symm (false, false))) := by
    intro F
    rw [μI_avg]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, μI, finTwoArrowEquiv_symm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have ev : ∀ a b : Bool, u ((finTwoArrowEquiv Bool).symm (a, b)) = u (fun _ => b) ∧
      v ((finTwoArrowEquiv Bool).symm (a, b)) = v (fun _ => a) := by
    intro a b
    refine ⟨(hu' _).trans ?_, (hv' _).trans ?_⟩ <;>
      simp [finTwoArrowEquiv_symm_apply]
  have hcov : ccov μI univ u v = (Ut - Uf) * (Vt - Vf) / 8 := by
    rw [ccov_eq μI univ hne, expand, expand, expand]
    simp only [(ev _ _).1, (ev _ _).2]
    ring
  have hvu : cvar μI univ u = (Ut - Uf) ^ 2 / 4 := by
    rw [cvar_eq μI univ hne, expand, expand]
    simp only [(ev _ _).1]
    ring
  have hvv : cvar μI univ v = (Vt - Vf) ^ 2 / 4 := by
    rw [cvar_eq μI univ hne, expand, expand]
    simp only [(ev _ _).2]
    ring
  have hs : ∀ d : ℝ, Real.sqrt (d ^ 2 / 4) = |d| / 2 := by
    intro d
    rw [Real.sqrt_div (sq_nonneg d), Real.sqrt_sq_eq_abs,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hcov, hvu, hvv, hs, hs, abs_div, abs_mul]
  apply le_of_eq
  norm_num
  ring

/-- Two-block lemma on the correlated pair: `Var f ≤ 2 (μ(Var₀ f) + μ(Var₁ f))`. -/
theorem μI_two_block (f : Cfg S2 → ℝ) :
    cvar μI univ f ≤ 2 * (avg μI univ (locVar μI {0} f) + avg μI univ (locVar μI {1} f)) := by
  have := two_block_global μI (by norm_num) (by norm_num) μI_decorrelated f
  norm_num at this
  exact this

/-- The one-level recursion (`split_average`, `k = 1`) on the correlated pair, from the
singleton Poincaré inequalities: the boundary-uniform constant of `Λ = {0,1}` is
`(1 − 1/2)⁻¹ (1 + 1/1) · 1 = 4`. -/
theorem μI_split_average : UnifPoincare μI univ 4 := by
  have h := split_average μI (V := univ) (k := 1) one_pos (fun _ => {0}) (fun _ => {1})
    (fun _ => subset_univ _) (fun _ => subset_univ _)
    (fun j j' hjj' => absurd (Subsingleton.elim j j') hjj')
    (ε := 1 / 2) (by norm_num) (by norm_num)
    (fun _ x => by rw [fiber_univ]; exact μI_decorrelated)
    zero_le_one (fun _ => unifPoincare_singleton μI 0) (fun _ => unifPoincare_singleton μI 1)
  convert h using 1
  norm_num

/-- Hence the heat-bath (Glauber) Poincaré inequality `Var f ≤ 4 D(f)` for the correlated
pair. -/
theorem μI_global_gap (f : Cfg S2 → ℝ) : cvar μI univ f ≤ 4 * dirichlet μI f :=
  global_poincare_of_unifPoincare_univ μI μI_split_average f

/-! ### Axiom audit -/

#print axioms two_block
#print axioms two_block_global
#print axioms decorrelated_of_opNorm
#print axioms block_comparison
#print axioms split_average
#print axioms mlConst_le_exp
#print axioms multiscale_poincare
#print axioms multiscale_uniform_poincare
#print axioms global_poincare_of_unifPoincare_univ
#print axioms μ2_block_comparison
#print axioms μI_decorrelated
#print axioms μI_two_block
#print axioms μI_global_gap

end MathIR.Techniques.BlockDynamicsGap
