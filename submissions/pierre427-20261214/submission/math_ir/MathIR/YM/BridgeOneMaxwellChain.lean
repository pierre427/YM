/-
  MathIR/YM/BridgeOneMaxwellChain.lean
  ------------------------------------
  BRIDGE-1 (YM bridge round, 2026-12-01).  Exact algebra behind the Maxwell diagnostic
  for the three-slice colour operator, and its two-sided `1/L` form
  (`leanprover/lean4:v4.32.0`, Mathlib).

  Reference-theory statement (quadratic Maxwell law, NOT the Wilson measure).  For one
  normalized transverse spatial Fourier mode of momentum `2π/L`, the Gaussian Maxwell law
  reduces to a scalar periodic temporal chain with precision operator
    `(A u)(t) = 2 cosh E · u(t) − u(t − 1) − u(t + 1)`  on `ZMod n`,
  `cosh E = 1 + ω²/2`, `ω = 2 sin(π/L)`  (`proofs/reports/ym-vacuum-color-coercivity-and-maxwell.md`).
  The mode variance is `β⁻¹ (A⁻¹)(0,0)` and its colour conditional variance is `1/(6qβ)`; that
  reduction is the written part of the Codex report and is not formalized here.

  Kernel-checked here.
  * `chainOp_periodicGreen` : `G(t) = cosh(E(n/2 − t̂)) / (2 sinh E sinh(nE/2))`, `t̂ = t.val`,
    solves `A G = δ₀` on `ZMod n` for every `n ≥ 1`, `E > 0`.
  * `chainOp_injective`, `periodicGreen_unique` : `A` is injective (`E > 0`), so `G` is the
    unique solution; `periodicGreen_zero` : `G(0) = coth(nE/2) / (2 sinh E)`.
  * `maxwell_sinh` : with `s = sin(π/L)`, `σ = 2 s √(1 + s²)` satisfies
    `(1 + 2s²)² − σ² = 1`.  That is all it proves.  Concluding `σ = sinh E` for
    `cosh E = 1 + 2 sin²(π/L)` also needs `σ ≥ 0` and `E ≥ 0` (true for `L ≥ 2`, where
    `s ≥ 0`, with the nonnegative branch of `E`); that step is written, not formalized.
  * `maxwell_quotient_sandwich` : for every integer `L ≥ 2` and `q > 0` the explicit expression
    `σ/(3q)` obeys
        `4/(3q) ≤ L · σ/(3q) ≤ 2√2 π/(3q)`.
    The identification of the infinite-time test quotient `Q(L)` with `σ/(3q)` (the `n → ∞`
    limit of `periodicGreen_zero`, `coth(nE/2) → 1`, combined with the colour conditional
    variance `1/(6qβ)` of the Codex report) is WRITTEN, not formalized; the Lean theorem is a
    statement about `σ/(3q)` only.  Read the following lines under that identification.
    Hence `Q/a = Θ(1/(aL))`: it tends to `0` exactly when the physical side `aL → ∞`, and it
    stays bounded below by `4/(3q·ℓ)` at fixed physical side `ℓ = aL`.  The Maxwell diagnostic
    therefore obstructs only statements uniform over growing PHYSICAL boxes; at fixed physical
    volume it is compatible with an order-`a` colour coercivity.

  classification: derived_lemma; reference-theory algebra (classical lattice Green function,
  Jordan's inequality).  It sharpens the stated obstruction to a two-sided bound.
  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - Nothing about the non-Abelian Wilson measure: the Maxwell law is a quadratic reference.
  - The Fourier reduction of the 4D Maxwell form to the scalar chain and the identification of
    the mode variance with `(A⁻¹)(0,0)/β` (Gaussian covariance) are not formalized.
  - No upper or lower bound on the Wilson colour coercivity or transfer gap.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin

set_option maxHeartbeats 400000
set_option autoImplicit false

namespace MathIR.YM.BridgeOneMaxwellChain

open Real

noncomputable section

/-- The periodic scalar chain precision operator on `ZMod n`. -/
def chainOp {n : ℕ} (E : ℝ) (u : ZMod n → ℝ) (t : ZMod n) : ℝ :=
  2 * cosh E * u t - u (t - 1) - u (t + 1)

/-- Unnormalized cosh profile `cosh(E(n/2 − k))`. -/
def coshProfile (n : ℕ) (E k : ℝ) : ℝ := cosh (E * ((n : ℝ) / 2 - k))

/-- Periodic Green function `G(t) = cosh(E(n/2 − t̂)) / (2 sinh E sinh(nE/2))`. -/
def periodicGreen (n : ℕ) [NeZero n] (E : ℝ) (t : ZMod n) : ℝ :=
  coshProfile n E (t.val : ℝ) / (2 * sinh E * sinh (n * E / 2))

lemma coshProfile_rec (n : ℕ) (E k : ℝ) :
    2 * cosh E * coshProfile n E k - coshProfile n E (k - 1) - coshProfile n E (k + 1) = 0 := by
  unfold coshProfile
  have h1 : E * ((n : ℝ) / 2 - (k - 1)) = E * ((n : ℝ) / 2 - k) + E := by ring
  have h2 : E * ((n : ℝ) / 2 - (k + 1)) = E * ((n : ℝ) / 2 - k) - E := by ring
  rw [h1, h2, cosh_add, cosh_sub]
  ring

lemma coshProfile_symm (n : ℕ) (E k : ℝ) : coshProfile n E ((n : ℝ) - k) = coshProfile n E k := by
  unfold coshProfile
  rw [show E * ((n : ℝ) / 2 - ((n : ℝ) - k)) = -(E * ((n : ℝ) / 2 - k)) by ring, cosh_neg]

/-- The jump identity at the origin. -/
lemma coshProfile_jump (n : ℕ) (E : ℝ) :
    2 * cosh E * coshProfile n E 0 - 2 * coshProfile n E 1 = 2 * sinh E * sinh (n * E / 2) := by
  unfold coshProfile
  rw [show E * ((n : ℝ) / 2 - 1) = n * E / 2 - E by ring, show E * ((n : ℝ) / 2 - 0) = n * E / 2 by
    ring, cosh_sub]
  ring

/-- `(t + 1).val` on `ZMod n`. -/
lemma val_succ_cases (n : ℕ) [NeZero n] (t : ZMod n) :
    ((t + 1 : ZMod n).val = t.val + 1) ∨ (t.val + 1 = n ∧ (t + 1 : ZMod n).val = 0) := by
  rcases Nat.lt_or_ge (t.val + 1) n with h | h
  · left
    have hc : (((t.val + 1 : ℕ)) : ZMod n) = t + 1 := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [← hc, ZMod.val_cast_of_lt h]
  · right
    have ht : t.val + 1 = n := le_antisymm (ZMod.val_lt t) h
    refine ⟨ht, ?_⟩
    have hc : (((t.val + 1 : ℕ)) : ZMod n) = t + 1 := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [← hc, ht, ZMod.natCast_self, ZMod.val_zero]

/-- `(t − 1).val = t.val − 1` for `t ≠ 0`. -/
lemma val_pred_of_ne (n : ℕ) [NeZero n] (t : ZMod n) (ht : t ≠ 0) :
    ((t - 1 : ZMod n).val : ℝ) = (t.val : ℝ) - 1 := by
  have hpos : 1 ≤ t.val := Nat.one_le_iff_ne_zero.mpr (fun h => ht ((ZMod.val_eq_zero t).mp h))
  have hc : (((t.val - 1 : ℕ)) : ZMod n) = t - 1 := by
    rw [Nat.cast_sub hpos]; push_cast; rw [ZMod.natCast_zmod_val]
  have hlt : t.val - 1 < n := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt t)
  rw [← hc, ZMod.val_cast_of_lt hlt, Nat.cast_sub hpos, Nat.cast_one]

/-- `(0 − 1).val = n − 1`. -/
lemma val_zero_sub_one (n : ℕ) [NeZero n] :
    (((0 : ZMod n) - 1).val : ℝ) = (n : ℝ) - 1 := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hc : (((n - 1 : ℕ)) : ZMod n) = 0 - 1 := by
    rw [Nat.cast_sub hn, ZMod.natCast_self]; push_cast; ring
  rw [← hc, ZMod.val_cast_of_lt (by omega), Nat.cast_sub hn, Nat.cast_one]

/-- Value of `coshProfile` at `(t + 1).val`, including the wrap at `t = n − 1`. -/
lemma coshProfile_val_succ (n : ℕ) [NeZero n] (E : ℝ) (t : ZMod n) :
    coshProfile n E (((t + 1 : ZMod n).val : ℕ) : ℝ) = coshProfile n E ((t.val : ℝ) + 1) := by
  rcases val_succ_cases n t with h | ⟨ht, h⟩
  · rw [h]; push_cast; rfl
  · rw [h]
    have hk : (t.val : ℝ) + 1 = (n : ℝ) - 0 := by rw [sub_zero]; exact_mod_cast ht
    rw [hk, coshProfile_symm]; simp

/-- **The periodic Green function solves the chain equation**, `A G = δ₀`. -/
theorem chainOp_periodicGreen (n : ℕ) [NeZero n] {E : ℝ} (hE : 0 < E) (t : ZMod n) :
    chainOp E (periodicGreen n E) t = if t = 0 then 1 else 0 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hs1 : 0 < sinh E := sinh_pos_iff.mpr hE
  have hs2 : 0 < sinh (n * E / 2) := sinh_pos_iff.mpr (by positivity)
  have hden : 2 * sinh E * sinh (n * E / 2) ≠ 0 := by positivity
  unfold chainOp periodicGreen
  rw [coshProfile_val_succ]
  split_ifs with ht
  · subst ht
    rw [val_zero_sub_one, ZMod.val_zero]
    have hsym : coshProfile n E ((n : ℝ) - 1) = coshProfile n E 1 := coshProfile_symm n E 1
    rw [hsym]
    push_cast
    rw [zero_add]
    field_simp
    linarith [coshProfile_jump n E]
  · rw [val_pred_of_ne n t ht]
    field_simp
    linarith [coshProfile_rec n E (t.val : ℝ)]

/-- Energy identity: `Σ u·Au = 2(cosh E − 1) Σ u² + Σ (u(t+1) − u(t))²`. -/
lemma chainOp_energy (n : ℕ) [NeZero n] (E : ℝ) (u : ZMod n → ℝ) :
    ∑ t, u t * chainOp E u t =
      2 * (cosh E - 1) * ∑ t, u t ^ 2 + ∑ t, (u (t + 1) - u t) ^ 2 := by
  have hshift1 : ∑ t, u t * u (t - 1) = ∑ t, u (t + 1) * u t := by
    have := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun t => u t * u (t - 1))
    simp only [Equiv.coe_addRight, add_sub_cancel_right] at this
    exact this.symm
  have hsq : ∑ t, u (t + 1) ^ 2 = ∑ t, u t ^ 2 := by
    have := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun t => u t ^ 2)
    simpa only [Equiv.coe_addRight] using this
  unfold chainOp
  have e1 : ∀ t, u t * (2 * cosh E * u t - u (t - 1) - u (t + 1)) =
      2 * cosh E * u t ^ 2 - u t * u (t - 1) - u (t + 1) * u t := by intro t; ring
  have e2 : ∀ t, (u (t + 1) - u t) ^ 2 = u (t + 1) ^ 2 + u t ^ 2 - 2 * (u (t + 1) * u t) := by
    intro t; ring
  simp_rw [e1, e2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hshift1, hsq]
  ring

/-- `A` is injective for `E > 0`. -/
theorem chainOp_injective (n : ℕ) [NeZero n] {E : ℝ} (hE : 0 < E) {u v : ZMod n → ℝ}
    (h : chainOp E u = chainOp E v) : u = v := by
  set w := fun t => u t - v t with hw
  have hlin : chainOp E w = fun t => chainOp E u t - chainOp E v t := by
    funext t; simp only [chainOp, hw]; ring
  have hzero : chainOp E w = 0 := by rw [hlin, h]; funext t; simp
  have henergy := chainOp_energy n E w
  rw [hzero] at henergy
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at henergy
  have hc : 0 < cosh E - 1 := by linarith [one_lt_cosh.mpr hE.ne']
  have hsq_nonneg : 0 ≤ ∑ t, (w (t + 1) - w t) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hw2 : ∑ t, w t ^ 2 = 0 := by
    have h0 : 0 ≤ ∑ t, w t ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    nlinarith
  funext t
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (w i))).mp hw2 t
    (Finset.mem_univ t)
  have : w t = 0 := pow_eq_zero_iff (by norm_num) |>.mp this
  simp only [hw] at this
  linarith

/-- Uniqueness: any solution of `A u = δ₀` is the periodic Green function. -/
theorem periodicGreen_unique (n : ℕ) [NeZero n] {E : ℝ} (hE : 0 < E) (u : ZMod n → ℝ)
    (hu : ∀ t, chainOp E u t = if t = 0 then 1 else 0) : u = periodicGreen n E :=
  chainOp_injective n hE (funext fun t => by rw [hu, chainOp_periodicGreen n hE])

/-- `G(0) = coth(nE/2) / (2 sinh E)`. -/
theorem periodicGreen_zero (n : ℕ) [NeZero n] (E : ℝ) :
    periodicGreen n E 0 = cosh (n * E / 2) / sinh (n * E / 2) / (2 * sinh E) := by
  unfold periodicGreen coshProfile
  rw [ZMod.val_zero, Nat.cast_zero, sub_zero, show E * ((n : ℝ) / 2) = n * E / 2 by ring,
    div_div]
  ring

/-! ### The Maxwell quotient is exactly of order `1/L` -/

/-- `σ = 2 s √(1 + s²)` satisfies `(1 + 2s²)² − σ² = 1`.  With `s = sin(π/L)` this makes `σ`
the `sinh` of `E` with `cosh E = 1 + 2 sin²(π/L)` only once `σ ≥ 0` and `E ≥ 0` are added
(written, not formalized here). -/
theorem maxwell_sinh (s : ℝ) :
    (1 + 2 * s ^ 2) ^ 2 - (2 * s * Real.sqrt (1 + s ^ 2)) ^ 2 = 1 := by
  have h : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  have : (2 * s * Real.sqrt (1 + s ^ 2)) ^ 2 = 4 * s ^ 2 * Real.sqrt (1 + s ^ 2) ^ 2 := by ring
  rw [this, h]; ring

/-- **Two-sided `1/L` bound for `σ/(3q)`**, `σ = 2 sin(π/L) √(1 + sin²(π/L))`.  The identification
of the Maxwell colour test quotient `Q(L)` with `σ/(3q)` (the `n → ∞` limit of
`periodicGreen_zero` plus the colour conditional variance) is written, not formalized. -/
theorem maxwell_quotient_sandwich (L : ℕ) (hL : 2 ≤ L) {q : ℝ} (hq : 0 < q) :
    4 / (3 * q) ≤ (L : ℝ) * (2 * Real.sin (π / L) * Real.sqrt (1 + Real.sin (π / L) ^ 2) / (3 * q)) ∧
      (L : ℝ) * (2 * Real.sin (π / L) * Real.sqrt (1 + Real.sin (π / L) ^ 2) / (3 * q)) ≤
        2 * Real.sqrt 2 * π / (3 * q) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  set x := π / L with hx
  have hx0 : 0 ≤ x := by positivity
  have hxle : x ≤ π / 2 := by
    rw [hx]; exact div_le_div_of_nonneg_left pi_pos.le (by norm_num) hL2
  have hsin_le : Real.sin x ≤ x := Real.sin_le hx0
  have hsin_ge : 2 / π * x ≤ Real.sin x := Real.mul_le_sin hx0 hxle
  have hsin_nonneg : 0 ≤ Real.sin x := le_trans (by positivity) hsin_ge
  have hsin_le1 : Real.sin x ≤ 1 := Real.sin_le_one x
  have hLx : (L : ℝ) * x = π := by rw [hx]; field_simp
  have hsq1 : 1 ≤ Real.sqrt (1 + Real.sin x ^ 2) := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + Real.sin x ^ 2 by nlinarith)
    rwa [Real.sqrt_one] at h
  have hsq2 : Real.sqrt (1 + Real.sin x ^ 2) ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt (by nlinarith)
  have h3q : 0 < 3 * q := by positivity
  constructor
  · rw [show (L : ℝ) * (2 * Real.sin x * Real.sqrt (1 + Real.sin x ^ 2) / (3 * q)) =
        (2 * ((L : ℝ) * Real.sin x) * Real.sqrt (1 + Real.sin x ^ 2)) / (3 * q) by ring]
    apply div_le_div_of_nonneg_right _ h3q.le
    have hLs : 2 ≤ (L : ℝ) * Real.sin x := by
      have h := mul_le_mul_of_nonneg_left hsin_ge hLpos.le
      have h2 : (L : ℝ) * (2 / π * x) = 2 := by
        rw [show (L : ℝ) * (2 / π * x) = 2 / π * ((L : ℝ) * x) by ring, hLx,
          div_mul_cancel₀ 2 pi_ne_zero]
      linarith
    nlinarith
  · rw [show (L : ℝ) * (2 * Real.sin x * Real.sqrt (1 + Real.sin x ^ 2) / (3 * q)) =
        (2 * ((L : ℝ) * Real.sin x) * Real.sqrt (1 + Real.sin x ^ 2)) / (3 * q) by ring]
    apply div_le_div_of_nonneg_right _ h3q.le
    have hLs : (L : ℝ) * Real.sin x ≤ π := by
      rw [← hLx]; exact mul_le_mul_of_nonneg_left hsin_le hLpos.le
    have hLs0 : 0 ≤ (L : ℝ) * Real.sin x := by positivity
    have := mul_le_mul hLs hsq2 (by positivity) pi_pos.le
    nlinarith

end

end MathIR.YM.BridgeOneMaxwellChain

#print axioms MathIR.YM.BridgeOneMaxwellChain.chainOp_periodicGreen
#print axioms MathIR.YM.BridgeOneMaxwellChain.chainOp_injective
#print axioms MathIR.YM.BridgeOneMaxwellChain.periodicGreen_unique
#print axioms MathIR.YM.BridgeOneMaxwellChain.periodicGreen_zero
#print axioms MathIR.YM.BridgeOneMaxwellChain.maxwell_sinh
#print axioms MathIR.YM.BridgeOneMaxwellChain.maxwell_quotient_sandwich
