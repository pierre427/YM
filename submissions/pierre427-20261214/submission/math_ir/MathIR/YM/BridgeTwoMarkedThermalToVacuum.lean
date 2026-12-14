/-
  MathIR/YM/BridgeTwoMarkedThermalToVacuum.lean
  ---------------------------------------------
  BRIDGE-2 H3 (periodic → vacuum) for one marked word (dispatch assignment, radio seq 3400)
  (`leanprover/lean4:v4.32.0`, Mathlib).

  Setting (BRIDGE2_REPORT §1, at one finite box `(N, p)`): the normalized transfer `T` has a
  summable energy eigenbasis `ψ_i` with energies `E i ≥ 0`, Perron vacuum `i₀` (`E i₀ = 0`); the
  marked operator `A` of a word in a `d`-slab has eigenbasis weights `w j i = |⟨ψ_j, A ψ_i⟩|² ≥ 0`.
  With `R = Θ − 2d` and shift `0 ≤ u`:
  * `perNum u = Σ_i Σ_j e^{−(R−u)E_i} e^{−u E_j} w j i` is `Tr(T^{(R−u)/a} A* T^{u/a} A)`,
  * `Zth Θ = Σ_i e^{−Θ E_i}` is `Tr(T^{Θ/a})`, and `D^per(u) = perNum u / Zth Θ`,
  * `vac u = Σ_j e^{−u E_j} w j i₀` is `D^vac(u) = ⟨Aψ₀, T^{u/a} A ψ₀⟩`.
  The identification of these eigenbasis sums with the actual periodic Wilson integrals is the
  BRIDGE-2 structural item H0 (kernel-checked for slice insertions, WRITTEN for October
  multi-slab marks); this module works at the eigenbasis level, like
  `WilsonPeriodicTransitionWeights`.

  Results (all KERNEL-CHECKED):
  * `perNum_eq_vac_add_exc` / `Zth_eq_one_add_exc`: exact split off the vacuum index, giving
    `Z·(D^per − D^vac) = X − (Z − 1)·D^vac` with both `X = excNum` and `Z − 1` nonnegative
    (`perGram_sub_vac_eq`).
  * `abs_perGram_sub_vac_le`: `|D^per(u) − D^vac(u)| ≤ X(u) + (Z − 1)·D^vac(u)`: the one-word
    target (E3) of the claim implies H3.
  * `abs_perGram_sub_vac_le_of_gap`: with a gap `E i ≥ M` (`i ≠ i₀`), a smaller period `θ` with
    `R − u ≥ R_θ`, an excited trace bound `Σ_{i≠i₀} e^{−θ E_i} ≤ K`, and the unnormalized
    periodic mark norm at period `θ`, `N_θ = Σ_i e^{−R_θ E_i} ‖Aψ_i‖²`,
      `|D^per(u) − D^vac(u)| ≤ (1 + K) · e^{−(R − u − R_θ) M} · N_θ`.
    (`R − u − R_θ = Θ − θ − u`.)  With `N_θ = Z_θ S_θ` and `Z_θ ≤ 1 + K`, (E3) and H3 follow in
    the source order when `M·Θ_p − 2 log(1 + K_p(θ)) → ∞` and the normalized period-`θ` Gram
    `S_θ` (same spatial slice) stays bounded.
  * Signed-transition refinement (H5-free on the backward part): `excNum_eq_split` splits
    `X = X_{exc→vac} + X_{exc→exc}` by the final state; `excVacNum_le` bounds the excited→vacuum
    (backward) part by `e^{−(R−u)M}·‖A*ψ₀‖²` (gap plus the reflected-mark vacuum norm only, no
    trace); `abs_perGram_sub_vac_le_split`:
      `|D^per − D^vac| ≤ e^{−(R−u)M}‖A*ψ₀‖² + X_{exc→exc}(u) + (Z − 1)·D^vac(u)`.
  * `gap_and_unmarked_trace_do_not_control_marked_limit` (OBSTRUCTION): for every gap `M > 0`,
    period and target `V ≥ 0` there are two-level data with that gap, excited thermal weight
    `Z − 1 = e^{−Θ M}`, and `|D^per(u) − D^vac(u)| · Z = V`.  So the vacuum gap plus an unmarked
    partition-function bound cannot control the marked difference; a marked (per-word) norm
    bound such as `N_θ` is necessary input.  `twoLevel_adjVacNorm_eq_zero`: in these data the
    reflected-mark vacuum norm is zero, so the uncontrolled part is purely excited→excited;
    detailed balance (an identity for any eigen-data) does not help there.

  * `periodic_grams_do_not_determine_vacuum`: two marks on the same spectrum (same gap and `Z`)
    with identical periodic Grams at every shift but vacuum Grams `a²` and `0`.  The source's
    periodic two-point data at one period cannot decide H3 (the `ω = 0` atom mixes the vacuum
    one-point square with degenerate excited→excited weight).

  * Normalized bounds (dispatch seq 3445): `abs_perGram_sub_vac_le_normalized` keeps `1/Z`;
    `adjVacNorm_div_le_perGram_adj`: `‖A*ψ₀‖²/Z ≤ D^per_{A*}(0)` (periodic reflected-mark norm on
    the same slab and period; adjoint weights `adjW w j i = w i j`);
    `abs_perGram_sub_vac_le_refined`:
      `|D^per − D^vac| ≤ e^{−(R−u)M}·D^per_{A*}(0) + X_{exc→exc}/Z + ((Z−1)/Z)·D^vac`;
    `excExcNum_eq_gap`: `X_{exc→exc}(u) = e^{−RM}·S_exc(u)` (gap-shifted excited mark weight).
    WRITTEN consequence: for fixed `u`, `M > 0`, `D^per_{A*}(0)` bounded uniformly in `R` and
    `((Z−1)/Z)·D^vac → 0`, a mismatch `≥ c` persisting as `R → ∞` forces
    `S_exc ≥ (c/2)·Z·e^{RM}` eventually.

  classification: derived_lemma.  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - H1 (the uniform gap `M`), H5 (the trace bound `K_p(θ)` and `M Θ_p − 2 log(1 + K_p(θ)) → ∞`), or the
    boundedness of the period-`θ` mark norm along the source order (the source supplies
    fixed-period convergence of the NORMALIZED norm `N_θ / Z_θ`; `Z_θ ≤ 1 + K` converts).
  - The eigenbasis/trace identification H0 for October multi-slab marks (written).
  - Anything about phase selection (see the companion report).
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false

open scoped BigOperators

namespace MathIR.YM.BridgeTwoMarkedThermalToVacuum

noncomputable section

variable {ι : Type*}

/-! ### Eigenbasis sums -/

/-- Column norm `‖A ψ_i‖² = Σ_j w j i`. -/
def col (w : ι → ι → ℝ) (i : ι) : ℝ := ∑' j, w j i

/-- `⟨A ψ_i, T^{u/a} A ψ_i⟩ = Σ_j e^{−u E_j} w j i`. -/
def inner (E : ι → ℝ) (w : ι → ι → ℝ) (u : ℝ) (i : ι) : ℝ := ∑' j, Real.exp (-(u * E j)) * w j i

/-- `Tr(T^{(R−u)/a} A* T^{u/a} A)`. -/
def perNum (E : ι → ℝ) (w : ι → ι → ℝ) (R u : ℝ) : ℝ :=
  ∑' i, Real.exp (-((R - u) * E i)) * inner E w u i

/-- `Tr(T^{Θ/a})`. -/
def Zth (E : ι → ℝ) (Θ : ℝ) : ℝ := ∑' i, Real.exp (-(Θ * E i))

/-- Excited-initial-state marked weight `X(u)`. -/
def excNum [DecidableEq ι] (E : ι → ℝ) (w : ι → ι → ℝ) (R u : ℝ) (i₀ : ι) : ℝ :=
  ∑' i, if i = i₀ then 0 else Real.exp (-((R - u) * E i)) * inner E w u i

/-- Excited thermal weight `Z − 1 = Tr_exc(T^{Θ/a})`. -/
def excZ [DecidableEq ι] (E : ι → ℝ) (Θ : ℝ) (i₀ : ι) : ℝ :=
  ∑' i, if i = i₀ then 0 else Real.exp (-(Θ * E i))

/-- Periodic reflected Gram `D^per(u)`. -/
def perGram (E : ι → ℝ) (w : ι → ι → ℝ) (R u Θ : ℝ) : ℝ := perNum E w R u / Zth E Θ

/-- Vacuum Gram `D^vac(u)`. -/
def vac (E : ι → ℝ) (w : ι → ι → ℝ) (u : ℝ) (i₀ : ι) : ℝ := inner E w u i₀

/-! ### Elementary facts -/

section Basic

variable {E : ι → ℝ} {w : ι → ι → ℝ}

lemma inner_nonneg (hw : ∀ j i, 0 ≤ w j i) (u : ℝ) (i : ι) : 0 ≤ inner E w u i :=
  tsum_nonneg fun j => mul_nonneg (Real.exp_pos _).le (hw j i)

lemma summable_inner_terms (hE : ∀ i, 0 ≤ E i) (hw : ∀ j i, 0 ≤ w j i)
    (hcol : ∀ i, Summable fun j => w j i) {u : ℝ} (hu : 0 ≤ u) (i : ι) :
    Summable fun j => Real.exp (-(u * E j)) * w j i := by
  refine (hcol i).of_nonneg_of_le (fun j => mul_nonneg (Real.exp_pos _).le (hw j i)) fun j => ?_
  have : Real.exp (-(u * E j)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hE j])
  nlinarith [hw j i]

lemma inner_le_col (hE : ∀ i, 0 ≤ E i) (hw : ∀ j i, 0 ≤ w j i)
    (hcol : ∀ i, Summable fun j => w j i) {u : ℝ} (hu : 0 ≤ u) (i : ι) :
    inner E w u i ≤ col w i := by
  refine (summable_inner_terms hE hw hcol hu i).tsum_le_tsum (fun j => ?_) (hcol i)
  have : Real.exp (-(u * E j)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hE j])
  nlinarith [hw j i]

lemma exp_le_exp_of_le (hE : ∀ i, 0 ≤ E i) {s s' : ℝ} (h : s ≤ s') (i : ι) :
    Real.exp (-(s' * E i)) ≤ Real.exp (-(s * E i)) :=
  Real.exp_le_exp.mpr (by nlinarith [hE i])

end Basic

/-! ### Exact split off the vacuum index -/

section Split

variable [DecidableEq ι] {E : ι → ℝ} {w : ι → ι → ℝ}

theorem perNum_eq_vac_add_exc {R u : ℝ} (i₀ : ι) (hEi₀ : E i₀ = 0)
    (hs : Summable fun i => Real.exp (-((R - u) * E i)) * inner E w u i) :
    perNum E w R u = vac E w u i₀ + excNum E w R u i₀ := by
  unfold perNum excNum vac
  rw [hs.tsum_eq_add_tsum_ite i₀, hEi₀]
  simp only [mul_zero, neg_zero, Real.exp_zero, one_mul]

theorem Zth_eq_one_add_exc {Θ : ℝ} (i₀ : ι) (hEi₀ : E i₀ = 0)
    (hs : Summable fun i => Real.exp (-(Θ * E i))) :
    Zth E Θ = 1 + excZ E Θ i₀ := by
  unfold Zth excZ
  rw [hs.tsum_eq_add_tsum_ite i₀, hEi₀]
  simp only [mul_zero, neg_zero, Real.exp_zero]

lemma excNum_nonneg (hw : ∀ j i, 0 ≤ w j i) (R u : ℝ) (i₀ : ι) : 0 ≤ excNum E w R u i₀ :=
  tsum_nonneg fun i => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (Real.exp_pos _).le (inner_nonneg hw u i)

lemma excZ_nonneg (Θ : ℝ) (i₀ : ι) : 0 ≤ excZ E Θ i₀ :=
  tsum_nonneg fun i => by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]

/-- `Z·(D^per − D^vac) = X − (Z − 1)·D^vac`. -/
theorem perGram_sub_vac_eq {R u Θ : ℝ} (i₀ : ι) (hEi₀ : E i₀ = 0)
    (hs : Summable fun i => Real.exp (-((R - u) * E i)) * inner E w u i)
    (hZ : Summable fun i => Real.exp (-(Θ * E i))) :
    Zth E Θ * (perGram E w R u Θ - vac E w u i₀) =
      excNum E w R u i₀ - excZ E Θ i₀ * vac E w u i₀ := by
  have hZpos : 0 < Zth E Θ := by
    rw [Zth_eq_one_add_exc i₀ hEi₀ hZ]; linarith [excZ_nonneg (E := E) Θ i₀]
  unfold perGram
  rw [mul_sub, mul_div_cancel₀ _ hZpos.ne', perNum_eq_vac_add_exc i₀ hEi₀ hs,
    Zth_eq_one_add_exc i₀ hEi₀ hZ]
  ring

/-- **(E3) ⇒ H3 at one box:** `|D^per(u) − D^vac(u)| ≤ X(u) + (Z − 1)·D^vac(u)`. -/
theorem abs_perGram_sub_vac_le (hw : ∀ j i, 0 ≤ w j i) {R u Θ : ℝ} (i₀ : ι) (hEi₀ : E i₀ = 0)
    (hs : Summable fun i => Real.exp (-((R - u) * E i)) * inner E w u i)
    (hZ : Summable fun i => Real.exp (-(Θ * E i))) :
    |perGram E w R u Θ - vac E w u i₀| ≤ excNum E w R u i₀ + excZ E Θ i₀ * vac E w u i₀ := by
  have hZ1 : 1 ≤ Zth E Θ := by
    rw [Zth_eq_one_add_exc i₀ hEi₀ hZ]; linarith [excZ_nonneg (E := E) Θ i₀]
  have hid := perGram_sub_vac_eq i₀ hEi₀ hs hZ
  have hX := excNum_nonneg (E := E) hw R u i₀
  have hz := excZ_nonneg (E := E) Θ i₀
  have hv := inner_nonneg (E := E) hw u i₀
  have hzv : 0 ≤ excZ E Θ i₀ * vac E w u i₀ := mul_nonneg hz hv
  have habs : |Zth E Θ * (perGram E w R u Θ - vac E w u i₀)| ≤
      excNum E w R u i₀ + excZ E Θ i₀ * vac E w u i₀ := by
    rw [hid, abs_le]; constructor <;> linarith
  rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < Zth E Θ)] at habs
  have h1 : |perGram E w R u Θ - vac E w u i₀| ≤
      Zth E Θ * |perGram E w R u Θ - vac E w u i₀| := by
    nlinarith [abs_nonneg (perGram E w R u Θ - vac E w u i₀)]
  linarith

/-- Restrict a marked matrix to transitions whose energy difference lies in
`band`. At the vacuum column this is the corresponding absolute energy band. -/
def transitionBandWeights (E : ι → ℝ) (w : ι → ι → ℝ) (band : Set ℝ) [DecidablePred (· ∈ band)] :
    ι → ι → ℝ :=
  fun j i => if E j - E i ∈ band then w j i else 0

/-- A periodic positive transition band transfers to the vacuum column as
soon as its normalized excited-incoming weight is smaller than the band
floor. Only the excited weight within that band enters the comparison. -/
theorem vacuum_band_ge_of_periodic_excited_band_le {R Θ b e : ℝ}
    (i₀ : ι) (hEi₀ : E i₀ = 0) (band : Set ℝ) [DecidablePred (· ∈ band)]
    (hZ : Summable fun i => Real.exp (-(Θ * E i)))
    (hs : Summable fun i => Real.exp (-(R * E i)) * col (transitionBandWeights E w band) i)
    (horder : e ≤ b)
    (hper : b ≤ perGram E (transitionBandWeights E w band) R 0 Θ)
    (hexc : excNum E (transitionBandWeights E w band) R 0 i₀ / Zth E Θ ≤ e) :
    b - e ≤ ∑' j, if E j ∈ band then w j i₀ else 0 := by
  let wBand := transitionBandWeights E w band
  have hZ1 : 1 ≤ Zth E Θ := by
    rw [Zth_eq_one_add_exc i₀ hEi₀ hZ]
    linarith only [excZ_nonneg (E := E) Θ i₀]
  have hZpos : 0 < Zth E Θ := by linarith only [hZ1]
  have hnum := perNum_eq_vac_add_exc (w := wBand) (R := R) (u := 0) i₀ hEi₀ (by
    simpa only [sub_zero, inner, col, zero_mul, neg_zero, Real.exp_zero, one_mul] using hs)
  change b ≤ perNum E wBand R 0 / Zth E Θ at hper
  change excNum E wBand R 0 i₀ / Zth E Θ ≤ e at hexc
  have hp := (le_div_iff₀ hZpos).mp hper
  have he := (div_le_iff₀ hZpos).mp hexc
  have hVacCol : vac E wBand 0 i₀ = ∑' j, if E j ∈ band then w j i₀ else 0 := by
    simp [vac, inner, wBand, transitionBandWeights, hEi₀]
  rw [← hVacCol]
  have hbot : b - e ≤ (b - e) * Zth E Θ := by
    exact le_mul_of_one_le_right (sub_nonneg.mpr horder) hZ1
  nlinarith only [hnum, hp, he, hbot]

#print axioms vacuum_band_ge_of_periodic_excited_band_le

end Split

/-! ### Sufficient route: gap + excited trace bound + period-θ mark norm -/

section Gap

variable [DecidableEq ι] {E : ι → ℝ} {w : ι → ι → ℝ}

/-- **Gap route to (E3).** -/
theorem abs_perGram_sub_vac_le_of_gap (hE : ∀ i, 0 ≤ E i) (hw : ∀ j i, 0 ≤ w j i)
    (hcol : ∀ i, Summable fun j => w j i) {R u Θ θ Rθ M K : ℝ} (i₀ : ι) (hEi₀ : E i₀ = 0)
    (hu : 0 ≤ u) (hM : 0 ≤ M) (hgap : ∀ i, i ≠ i₀ → M ≤ E i)
    (hRu : Rθ ≤ R - u) (hθΘ : θ ≤ Θ) (hRR : R - Rθ ≤ Θ - θ)
    (hNθ : Summable fun i => Real.exp (-(Rθ * E i)) * col w i)
    (hZθ : Summable fun i => Real.exp (-(θ * E i)))
    (hK : (∑' i, if i = i₀ then 0 else Real.exp (-(θ * E i))) ≤ K) :
    |perGram E w R u Θ - vac E w u i₀| ≤
      (1 + K) * Real.exp (-((R - u - Rθ) * M)) * ∑' i, Real.exp (-(Rθ * E i)) * col w i := by
  set Nθ := ∑' i, Real.exp (-(Rθ * E i)) * col w i with hNθdef
  have hcol_nn : ∀ i, 0 ≤ col w i := fun i => tsum_nonneg fun j => hw j i
  -- summabilities
  have hs : Summable fun i => Real.exp (-((R - u) * E i)) * inner E w u i := by
    refine hNθ.of_nonneg_of_le (fun i => mul_nonneg (Real.exp_pos _).le (inner_nonneg hw u i))
      fun i => ?_
    exact mul_le_mul (exp_le_exp_of_le hE hRu i) (inner_le_col hE hw hcol hu i)
      (inner_nonneg hw u i) (Real.exp_pos _).le
  have hZ : Summable fun i => Real.exp (-(Θ * E i)) :=
    hZθ.of_nonneg_of_le (fun i => (Real.exp_pos _).le) fun i => exp_le_exp_of_le hE hθΘ i
  have hbase := abs_perGram_sub_vac_le hw i₀ hEi₀ hs hZ
  -- bound X
  have hfac : ∀ i, i ≠ i₀ →
      Real.exp (-((R - u) * E i)) ≤ Real.exp (-((R - u - Rθ) * M)) * Real.exp (-(Rθ * E i)) := by
    intro i hi
    rw [← Real.exp_add, Real.exp_le_exp]
    have := hgap i hi
    nlinarith [hE i]
  have hX : excNum E w R u i₀ ≤ Real.exp (-((R - u - Rθ) * M)) * Nθ := by
    have hsumm : Summable fun i => Real.exp (-((R - u - Rθ) * M)) *
        (Real.exp (-(Rθ * E i)) * col w i) := hNθ.mul_left _
    unfold excNum
    rw [hNθdef, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun i => ?_) ?_ hsumm
    · split_ifs with hi
      · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (hcol_nn i))
      · calc Real.exp (-((R - u) * E i)) * inner E w u i
            ≤ Real.exp (-((R - u) * E i)) * col w i :=
              mul_le_mul_of_nonneg_left (inner_le_col hE hw hcol hu i) (Real.exp_pos _).le
          _ ≤ (Real.exp (-((R - u - Rθ) * M)) * Real.exp (-(Rθ * E i))) * col w i :=
              mul_le_mul_of_nonneg_right (hfac i hi) (hcol_nn i)
          _ = _ := by ring
    · refine hs.of_nonneg_of_le (fun i => ?_) (fun i => ?_) |>.congr (fun _ => rfl)
      · split_ifs
        · exact le_rfl
        · exact mul_nonneg (Real.exp_pos _).le (inner_nonneg hw u i)
      · split_ifs
        · exact mul_nonneg (Real.exp_pos _).le (inner_nonneg hw u i)
        · exact le_rfl
  -- bound Z - 1
  have hzK : excZ E Θ i₀ ≤ Real.exp (-((Θ - θ) * M)) * K := by
    have hK0 : 0 ≤ K := le_trans (tsum_nonneg fun i => by
      split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]) hK
    have hle : excZ E Θ i₀ ≤ Real.exp (-((Θ - θ) * M)) *
        ∑' i, if i = i₀ then 0 else Real.exp (-(θ * E i)) := by
      unfold excZ
      rw [← tsum_mul_left]
      have hsθ : Summable fun i => if i = i₀ then (0 : ℝ) else Real.exp (-(θ * E i)) :=
        hZθ.of_nonneg_of_le (fun i => by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
          fun i => by split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]
      refine Summable.tsum_le_tsum (fun i => ?_) ?_ (hsθ.mul_left _)
      · split_ifs with hi
        · simp
        · rw [mul_comm, ← Real.exp_add, Real.exp_le_exp]
          have := hgap i hi
          nlinarith [hE i]
      · exact hZ.of_nonneg_of_le (fun i => by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le])
          fun i => by split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]
    calc excZ E Θ i₀ ≤ _ := hle
      _ ≤ Real.exp (-((Θ - θ) * M)) * K :=
          mul_le_mul_of_nonneg_left hK (Real.exp_pos _).le
  -- vac ≤ Nθ
  have hvac : vac E w u i₀ ≤ Nθ := by
    have h1 : vac E w u i₀ ≤ col w i₀ := inner_le_col hE hw hcol hu i₀
    have h2 : col w i₀ = Real.exp (-(Rθ * E i₀)) * col w i₀ := by rw [hEi₀]; simp
    have h3 : Real.exp (-(Rθ * E i₀)) * col w i₀ ≤ Nθ :=
      hNθ.le_tsum i₀ fun i _ => mul_nonneg (Real.exp_pos _).le (hcol_nn i)
    linarith
  -- combine
  have hNθ0 : 0 ≤ Nθ := tsum_nonneg fun i => mul_nonneg (Real.exp_pos _).le (hcol_nn i)
  have hexp : Real.exp (-((Θ - θ) * M)) ≤ Real.exp (-((R - u - Rθ) * M)) := by
    rw [Real.exp_le_exp]
    nlinarith
  have hK0 : 0 ≤ K := le_trans (tsum_nonneg fun i => by
    split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]) hK
  have hzv : excZ E Θ i₀ * vac E w u i₀ ≤ Real.exp (-((R - u - Rθ) * M)) * K * Nθ := by
    calc excZ E Θ i₀ * vac E w u i₀
        ≤ (Real.exp (-((Θ - θ) * M)) * K) * Nθ :=
          mul_le_mul hzK hvac (inner_nonneg hw u i₀) (mul_nonneg (Real.exp_pos _).le hK0)
      _ ≤ (Real.exp (-((R - u - Rθ) * M)) * K) * Nθ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp hK0) hNθ0
  calc |perGram E w R u Θ - vac E w u i₀|
      ≤ excNum E w R u i₀ + excZ E Θ i₀ * vac E w u i₀ := hbase
    _ ≤ Real.exp (-((R - u - Rθ) * M)) * Nθ + Real.exp (-((R - u - Rθ) * M)) * K * Nθ :=
        add_le_add hX hzv
    _ = (1 + K) * Real.exp (-((R - u - Rθ) * M)) * Nθ := by ring

end Gap


/-! ### Signed-transition refinement: excited→vacuum vs excited→excited -/

section SignedTransition

variable [DecidableEq ι] {E : ι → ℝ} {w : ι → ι → ℝ}

/-- Excited→vacuum part of `X(u)`: final state `j = i₀`. -/
def excVacNum (E : ι → ℝ) (w : ι → ι → ℝ) (R u : ℝ) (i₀ : ι) : ℝ :=
  ∑' i, if i = i₀ then 0 else Real.exp (-((R - u) * E i)) * w i₀ i

/-- Excited→excited part of `X(u)`: both endpoints excited. -/
def excExcNum (E : ι → ℝ) (w : ι → ι → ℝ) (R u : ℝ) (i₀ : ι) : ℝ :=
  ∑' i, if i = i₀ then 0 else
    Real.exp (-((R - u) * E i)) * ∑' j, if j = i₀ then 0 else Real.exp (-(u * E j)) * w j i

/-- Vacuum norm of the reflected adjoint mark, `‖A* ψ₀‖² = Σ_i |⟨ψ_i, A* ψ₀⟩|² = Σ_i w i₀ i`. -/
def adjVacNorm (w : ι → ι → ℝ) (i₀ : ι) : ℝ := ∑' i, w i₀ i

lemma inner_split (hE : ∀ i, 0 ≤ E i) (hw : ∀ j i, 0 ≤ w j i)
    (hcol : ∀ i, Summable fun j => w j i) {u : ℝ} (hu : 0 ≤ u) (i₀ : ι) (hEi₀ : E i₀ = 0)
    (i : ι) :
    inner E w u i = w i₀ i + ∑' j, if j = i₀ then 0 else Real.exp (-(u * E j)) * w j i := by
  unfold inner
  rw [(summable_inner_terms hE hw hcol hu i).tsum_eq_add_tsum_ite i₀, hEi₀]
  simp only [mul_zero, neg_zero, Real.exp_zero, one_mul]

/-- `X(u) = X_{exc→vac}(u) + X_{exc→exc}(u)`. -/
theorem excNum_eq_split (hE : ∀ i, 0 ≤ E i) (hw : ∀ j i, 0 ≤ w j i)
    (hcol : ∀ i, Summable fun j => w j i) {R u : ℝ} (hu : 0 ≤ u) (i₀ : ι) (hEi₀ : E i₀ = 0)
    (hs : Summable fun i => Real.exp (-((R - u) * E i)) * inner E w u i) :
    excNum E w R u i₀ = excVacNum E w R u i₀ + excExcNum E w R u i₀ := by
  have hnn_ee : ∀ i, 0 ≤ ∑' j, (if j = i₀ then (0 : ℝ) else Real.exp (-(u * E j)) * w j i) :=
    fun i => tsum_nonneg fun j => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (Real.exp_pos _).le (hw j i)
  have hterm : ∀ i, (if i = i₀ then (0 : ℝ) else Real.exp (-((R - u) * E i)) * inner E w u i) =
      (if i = i₀ then 0 else Real.exp (-((R - u) * E i)) * w i₀ i) +
      (if i = i₀ then 0 else Real.exp (-((R - u) * E i)) *
        ∑' j, if j = i₀ then 0 else Real.exp (-(u * E j)) * w j i) := by
    intro i
    split_ifs
    · simp
    · rw [inner_split hE hw hcol hu i₀ hEi₀ i]; ring
  have hle_inner : ∀ i, w i₀ i ≤ inner E w u i ∧
      (∑' j, if j = i₀ then (0 : ℝ) else Real.exp (-(u * E j)) * w j i) ≤ inner E w u i := by
    intro i
    rw [inner_split hE hw hcol hu i₀ hEi₀ i]
    exact ⟨le_add_of_nonneg_right (hnn_ee i), le_add_of_nonneg_left (hw i₀ i)⟩
  have hs1 : Summable fun i => if i = i₀ then (0 : ℝ) else Real.exp (-((R - u) * E i)) * w i₀ i :=
    hs.of_nonneg_of_le (fun i => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (Real.exp_pos _).le (hw i₀ i))
      fun i => by
        split_ifs
        · exact mul_nonneg (Real.exp_pos _).le (inner_nonneg hw u i)
        · exact mul_le_mul_of_nonneg_left (hle_inner i).1 (Real.exp_pos _).le
  have hs2 : Summable fun i => if i = i₀ then (0 : ℝ) else Real.exp (-((R - u) * E i)) *
      ∑' j, if j = i₀ then 0 else Real.exp (-(u * E j)) * w j i :=
    hs.of_nonneg_of_le (fun i => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (Real.exp_pos _).le (hnn_ee i))
      fun i => by
        split_ifs
        · exact mul_nonneg (Real.exp_pos _).le (inner_nonneg hw u i)
        · exact mul_le_mul_of_nonneg_left (hle_inner i).2 (Real.exp_pos _).le
  unfold excNum excVacNum excExcNum
  rw [tsum_congr hterm, hs1.tsum_add hs2]

/-- The excited→vacuum part needs only the gap and the reflected-mark vacuum norm:
`X_{exc→vac}(u) ≤ e^{−(R−u)M}·‖A*ψ₀‖²`. -/
theorem excVacNum_le (hw : ∀ j i, 0 ≤ w j i) {R u M : ℝ} (hRu : 0 ≤ R - u) (i₀ : ι)
    (hgap : ∀ i, i ≠ i₀ → M ≤ E i) (hrow : Summable fun i => w i₀ i) :
    excVacNum E w R u i₀ ≤ Real.exp (-((R - u) * M)) * adjVacNorm w i₀ := by
  unfold excVacNum adjVacNorm
  rw [← tsum_mul_left]
  have hs : Summable fun i => if i = i₀ then (0 : ℝ) else Real.exp (-((R - u) * E i)) * w i₀ i := by
    refine (hrow.mul_left (Real.exp (-((R - u) * M)))).of_nonneg_of_le (fun i => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (Real.exp_pos _).le (hw i₀ i)) fun i => ?_
    split_ifs with hi
    · exact mul_nonneg (Real.exp_pos _).le (hw i₀ i)
    · exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [hgap i hi])) (hw i₀ i)
  refine Summable.tsum_le_tsum (fun i => ?_) hs (hrow.mul_left _)
  split_ifs with hi
  · exact mul_nonneg (Real.exp_pos _).le (hw i₀ i)
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hgap i hi])) (hw i₀ i)

/-- **Refined one-word bound (H5-free on the backward part).**
`|D^per(u) − D^vac(u)| ≤ e^{−(R−u)M}·‖A*ψ₀‖² + X_{exc→exc}(u) + (Z − 1)·D^vac(u)`.
The first term needs only the gap and the reflected-mark vacuum norm; the remaining two are the
remaining sufficient inputs (excited→excited marked weight and unmarked excited thermal weight);
the obstruction shows the excited→excited term cannot be dropped. -/
theorem abs_perGram_sub_vac_le_split (hE : ∀ i, 0 ≤ E i) (hw : ∀ j i, 0 ≤ w j i)
    (hcol : ∀ i, Summable fun j => w j i) {R u Θ M : ℝ} (hu : 0 ≤ u) (hRu : 0 ≤ R - u)
    (i₀ : ι) (hEi₀ : E i₀ = 0) (hgap : ∀ i, i ≠ i₀ → M ≤ E i)
    (hrow : Summable fun i => w i₀ i)
    (hs : Summable fun i => Real.exp (-((R - u) * E i)) * inner E w u i)
    (hZ : Summable fun i => Real.exp (-(Θ * E i))) :
    |perGram E w R u Θ - vac E w u i₀| ≤
      Real.exp (-((R - u) * M)) * adjVacNorm w i₀ + excExcNum E w R u i₀ +
        excZ E Θ i₀ * vac E w u i₀ := by
  have h := abs_perGram_sub_vac_le hw i₀ hEi₀ hs hZ
  rw [excNum_eq_split hE hw hcol hu i₀ hEi₀ hs] at h
  have := excVacNum_le (E := E) hw hRu i₀ hgap hrow
  linarith

end SignedTransition

/-! ### Normalized bounds and the periodic reflected-mark norm (dispatch seq 3445) -/

section Normalized

variable [DecidableEq ι] {E : ι → ℝ} {w : ι → ι → ℝ}

/-- Eigenbasis weights of the adjoint mark: `|⟨ψ_j, A* ψ_i⟩|² = |⟨ψ_i, A ψ_j⟩|² = w i j`. -/
def adjW (w : ι → ι → ℝ) : ι → ι → ℝ := fun j i => w i j

/-- **Normalized bound (keeps `1/Z`).**
`|D^per(u) − D^vac(u)| ≤ X(u)/Z + ((Z − 1)/Z)·D^vac(u)`. -/
theorem abs_perGram_sub_vac_le_normalized (hw : ∀ j i, 0 ≤ w j i) {R u Θ : ℝ} (i₀ : ι)
    (hEi₀ : E i₀ = 0)
    (hs : Summable fun i => Real.exp (-((R - u) * E i)) * inner E w u i)
    (hZ : Summable fun i => Real.exp (-(Θ * E i))) :
    |perGram E w R u Θ - vac E w u i₀| ≤
      excNum E w R u i₀ / Zth E Θ + excZ E Θ i₀ / Zth E Θ * vac E w u i₀ := by
  have hZ1 : 1 ≤ Zth E Θ := by
    rw [Zth_eq_one_add_exc i₀ hEi₀ hZ]; linarith [excZ_nonneg (E := E) Θ i₀]
  have hZpos : 0 < Zth E Θ := by linarith
  have hid := perGram_sub_vac_eq i₀ hEi₀ hs hZ
  have hX := excNum_nonneg (E := E) hw R u i₀
  have hz := excZ_nonneg (E := E) Θ i₀
  have hv : 0 ≤ vac E w u i₀ := inner_nonneg (E := E) hw u i₀
  have hdiff : perGram E w R u Θ - vac E w u i₀ =
      (excNum E w R u i₀ - excZ E Θ i₀ * vac E w u i₀) / Zth E Θ := by
    rw [eq_div_iff hZpos.ne', mul_comm]; exact hid
  have habs : |excNum E w R u i₀ - excZ E Θ i₀ * vac E w u i₀| ≤
      excNum E w R u i₀ + excZ E Θ i₀ * vac E w u i₀ := by
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg hz hv]
  rw [hdiff, abs_div, abs_of_pos hZpos]
  calc |excNum E w R u i₀ - excZ E Θ i₀ * vac E w u i₀| / Zth E Θ
      ≤ (excNum E w R u i₀ + excZ E Θ i₀ * vac E w u i₀) / Zth E Θ :=
        div_le_div_of_nonneg_right habs hZpos.le
    _ = _ := by rw [add_div, mul_div_right_comm]

/-- **Backward term absorbed by the periodic reflected-mark norm.**
`‖A* ψ₀‖² / Z ≤ D^per_{A*}(0)` on the same slab and period. -/
theorem adjVacNorm_div_le_perGram_adj (hw : ∀ j i, 0 ≤ w j i) {R Θ : ℝ} (i₀ : ι)
    (hEi₀ : E i₀ = 0)
    (hsA : Summable fun i => Real.exp (-((R - 0) * E i)) * inner E (adjW w) 0 i)
    (hZ : Summable fun i => Real.exp (-(Θ * E i))) :
    adjVacNorm w i₀ / Zth E Θ ≤ perGram E (adjW w) R 0 Θ := by
  have hZ1 : 1 ≤ Zth E Θ := by
    rw [Zth_eq_one_add_exc i₀ hEi₀ hZ]; linarith [excZ_nonneg (E := E) Θ i₀]
  have hZpos : 0 < Zth E Θ := by linarith
  unfold perGram
  apply div_le_div_of_nonneg_right _ hZpos.le
  have hterm : Real.exp (-((R - 0) * E i₀)) * inner E (adjW w) 0 i₀ = adjVacNorm w i₀ := by
    rw [hEi₀]
    simp [inner, adjVacNorm, adjW]
  rw [← hterm]
  exact hsA.le_tsum i₀ fun i _ => mul_nonneg (Real.exp_pos _).le (inner_nonneg (fun j i => hw i j) 0 i)

/-- **Exact gap factorization of the excited→excited weight.**
`X_{exc→exc}(u) = e^{−RM} · S_exc(u)` with the gap-shifted excited mark weight
`S_exc(u) = Σ_{i,j excited} e^{−(R−u)(E_i−M) − u(E_j−M)} w j i`. -/
def gapShiftedExc (E : ι → ℝ) (w : ι → ι → ℝ) (R u M : ℝ) (i₀ : ι) : ℝ :=
  ∑' i, if i = i₀ then 0 else Real.exp (-((R - u) * (E i - M))) *
    ∑' j, if j = i₀ then 0 else Real.exp (-(u * (E j - M))) * w j i

theorem excExcNum_eq_gap (R u M : ℝ) (i₀ : ι) :
    excExcNum E w R u i₀ = Real.exp (-(R * M)) * gapShiftedExc E w R u M i₀ := by
  unfold excExcNum gapShiftedExc
  rw [← tsum_mul_left]
  refine tsum_congr fun i => ?_
  split_ifs
  · simp
  · have hin : (∑' j, if j = i₀ then (0 : ℝ) else Real.exp (-(u * E j)) * w j i) =
        Real.exp (-(u * M)) * ∑' j, if j = i₀ then (0 : ℝ) else Real.exp (-(u * (E j - M))) * w j i := by
      rw [← tsum_mul_left]
      refine tsum_congr fun j => ?_
      split_ifs
      · simp
      · rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hin]
    have : Real.exp (-((R - u) * E i)) * Real.exp (-(u * M)) =
        Real.exp (-(R * M)) * Real.exp (-((R - u) * (E i - M))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc Real.exp (-((R - u) * E i)) *
          (Real.exp (-(u * M)) * ∑' j, if j = i₀ then (0 : ℝ) else Real.exp (-(u * (E j - M))) * w j i)
        = (Real.exp (-((R - u) * E i)) * Real.exp (-(u * M))) *
          ∑' j, if j = i₀ then (0 : ℝ) else Real.exp (-(u * (E j - M))) * w j i := by ring
      _ = _ := by rw [this]; ring

/-- **Refined normalized bound.**
`|D^per − D^vac| ≤ e^{−(R−u)M}·D^per_{A*}(0) + X_{exc→exc}/Z + ((Z − 1)/Z)·D^vac`. -/
theorem abs_perGram_sub_vac_le_refined (hE : ∀ i, 0 ≤ E i) (hw : ∀ j i, 0 ≤ w j i)
    (hcol : ∀ i, Summable fun j => w j i) {R u Θ M : ℝ} (hu : 0 ≤ u) (hRu : 0 ≤ R - u)
    (i₀ : ι) (hEi₀ : E i₀ = 0) (hgap : ∀ i, i ≠ i₀ → M ≤ E i)
    (hrow : Summable fun i => w i₀ i)
    (hs : Summable fun i => Real.exp (-((R - u) * E i)) * inner E w u i)
    (hsA : Summable fun i => Real.exp (-((R - 0) * E i)) * inner E (adjW w) 0 i)
    (hZ : Summable fun i => Real.exp (-(Θ * E i))) :
    |perGram E w R u Θ - vac E w u i₀| ≤
      Real.exp (-((R - u) * M)) * perGram E (adjW w) R 0 Θ +
        excExcNum E w R u i₀ / Zth E Θ + excZ E Θ i₀ / Zth E Θ * vac E w u i₀ := by
  have hZ1 : 1 ≤ Zth E Θ := by
    rw [Zth_eq_one_add_exc i₀ hEi₀ hZ]; linarith [excZ_nonneg (E := E) Θ i₀]
  have hZpos : 0 < Zth E Θ := by linarith
  have h := abs_perGram_sub_vac_le_normalized hw i₀ hEi₀ hs hZ
  rw [excNum_eq_split hE hw hcol hu i₀ hEi₀ hs, add_div] at h
  have hv := excVacNum_le (E := E) hw hRu i₀ hgap hrow
  have hadj := adjVacNorm_div_le_perGram_adj (E := E) hw (R := R) i₀ hEi₀ hsA hZ
  have hstep : excVacNum E w R u i₀ / Zth E Θ ≤
      Real.exp (-((R - u) * M)) * perGram E (adjW w) R 0 Θ := by
    calc excVacNum E w R u i₀ / Zth E Θ
        ≤ Real.exp (-((R - u) * M)) * adjVacNorm w i₀ / Zth E Θ :=
          div_le_div_of_nonneg_right hv hZpos.le
      _ = Real.exp (-((R - u) * M)) * (adjVacNorm w i₀ / Zth E Θ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hadj (Real.exp_pos _).le
  linarith

end Normalized

/-! ### Obstruction: the gap and an unmarked trace bound do not control the marked difference -/

section Obstruction

/-- Two-level data: vacuum `0`, one excited level at energy `M`, a mark acting only on the
excited level with weight `c`. -/
def twoLevelE (M : ℝ) : Fin 2 → ℝ := ![0, M]

def twoLevelW (c : ℝ) : Fin 2 → Fin 2 → ℝ := fun j i => if j = 1 ∧ i = 1 then c else 0

/-- **Obstruction.**  For every gap `M > 0`, period data and target `V ≥ 0` there are two-level
data with gap `M`, excited thermal weight `Z − 1 = e^{−ΘM}` (so the unmarked thermal state
converges to the vacuum as `Θ → ∞`), and `Z·|D^per(u) − D^vac(u)| = V`.  The marked difference
is controlled only by a marked, per-word quantity. -/
theorem gap_and_unmarked_trace_do_not_control_marked_limit (M R u Θ V : ℝ) (hV : 0 ≤ V) :
    ∃ w : Fin 2 → Fin 2 → ℝ,
      twoLevelE M 0 = 0 ∧ (∀ i, i ≠ 0 → M ≤ twoLevelE M i) ∧ (∀ j i, 0 ≤ w j i) ∧
      excZ (twoLevelE M) Θ 0 = Real.exp (-(Θ * M)) ∧
      Zth (twoLevelE M) Θ * |perGram (twoLevelE M) w R u Θ - vac (twoLevelE M) w u 0| = V := by
  refine ⟨twoLevelW (V * Real.exp (R * M)), rfl, ?_, ?_, ?_, ?_⟩
  · intro i hi
    fin_cases i
    · exact absurd rfl hi
    · simp [twoLevelE]
  · intro j i
    unfold twoLevelW
    split_ifs
    · exact mul_nonneg hV (Real.exp_pos _).le
    · exact le_rfl
  · simp [excZ, tsum_fintype, Fin.sum_univ_two, twoLevelE]
  · have hZpos : 0 < Zth (twoLevelE M) Θ := by
      simp only [Zth, tsum_fintype, Fin.sum_univ_two, twoLevelE]
      positivity
    have hvac : vac (twoLevelE M) (twoLevelW (V * Real.exp (R * M))) u 0 = 0 := by
      simp [vac, inner, tsum_fintype, twoLevelW]
    have h0 : inner (twoLevelE M) (twoLevelW (V * Real.exp (R * M))) u 0 = 0 := by
      simp [inner, tsum_fintype, twoLevelW]
    have h1 : inner (twoLevelE M) (twoLevelW (V * Real.exp (R * M))) u 1 =
        Real.exp (-(u * M)) * (V * Real.exp (R * M)) := by
      simp [inner, tsum_fintype, twoLevelW, twoLevelE]
    have hE1 : twoLevelE M 1 = M := rfl
    have hper : perNum (twoLevelE M) (twoLevelW (V * Real.exp (R * M))) R u = V := by
      simp only [perNum, tsum_fintype, Fin.sum_univ_two, h0, h1, hE1, mul_zero]
      rw [show Real.exp (-((R - u) * M)) * (Real.exp (-(u * M)) * (V * Real.exp (R * M))) =
          V * (Real.exp (-((R - u) * M)) * Real.exp (-(u * M)) * Real.exp (R * M)) by ring,
        ← Real.exp_add, ← Real.exp_add,
        show -((R - u) * M) + -(u * M) + R * M = 0 by ring, Real.exp_zero, mul_one, zero_add]
    rw [hvac, sub_zero, perGram, hper, abs_div, abs_of_nonneg hV, abs_of_pos hZpos,
      mul_div_cancel₀ _ hZpos.ne']

/-- In the obstruction data the reflected-mark vacuum norm vanishes, so the whole difference is
excited→excited weight: the gap, detailed balance (an identity for any eigen-data), the reflected
vacuum norm and the unmarked thermal weight together still leave it arbitrary. -/
theorem twoLevel_adjVacNorm_eq_zero (V R M : ℝ) :
    adjVacNorm (twoLevelW (V * Real.exp (R * M))) 0 = 0 := by
  simp [adjVacNorm, tsum_fintype, twoLevelW]

/-- Mark acting only on the vacuum, with weight `a²`. -/
def vacOnlyW (a2 : ℝ) : Fin 2 → Fin 2 → ℝ := fun j i => if j = 0 ∧ i = 0 then a2 else 0

/-- **Periodic two-point data at one period do not determine the vacuum Gram.**
Two marks on the same two-level spectrum (gap `M`, same `Z`): one acting only on the vacuum with
weight `a²`, one acting only on the excited level with weight `a² e^{RM}`.  Their periodic Grams
agree at EVERY shift `u`, yet the vacuum Grams are `a²` and `0`: H3 holds for the first up to the
thermal factor and fails for the second by `a²/Z`.  The ω = 0 atom of the signed-energy measure
mixes the vacuum one-point square with degenerate excited→excited weight. -/
theorem periodic_grams_do_not_determine_vacuum (M R Θ a2 : ℝ) :
    (∀ u : ℝ, perGram (twoLevelE M) (vacOnlyW a2) R u Θ =
      perGram (twoLevelE M) (twoLevelW (a2 * Real.exp (R * M))) R u Θ) ∧
    (∀ u : ℝ, vac (twoLevelE M) (vacOnlyW a2) u 0 = a2) ∧
    (∀ u : ℝ, vac (twoLevelE M) (twoLevelW (a2 * Real.exp (R * M))) u 0 = 0) := by
  have hE1 : twoLevelE M 1 = M := rfl
  have hE0 : twoLevelE M 0 = 0 := rfl
  refine ⟨fun u => ?_, fun u => ?_, fun u => ?_⟩
  · unfold perGram
    congr 1
    simp only [perNum, inner, tsum_fintype, Fin.sum_univ_two, vacOnlyW, twoLevelW, hE0, hE1]
    simp only [Fin.isValue, and_self, if_true, one_ne_zero,
      zero_ne_one, and_false, false_and, if_false, mul_zero, add_zero, zero_add, neg_zero,
      Real.exp_zero, one_mul]
    rw [show Real.exp (-((R - u) * M)) * (Real.exp (-(u * M)) * (a2 * Real.exp (R * M))) =
        a2 * (Real.exp (-((R - u) * M)) * Real.exp (-(u * M)) * Real.exp (R * M)) by ring,
      ← Real.exp_add, ← Real.exp_add,
      show -((R - u) * M) + -(u * M) + R * M = 0 by ring, Real.exp_zero, mul_one]
  · simp [vac, inner, tsum_fintype, vacOnlyW, hE0]
  · simp [vac, inner, tsum_fintype, twoLevelW]

end Obstruction

end

end MathIR.YM.BridgeTwoMarkedThermalToVacuum

#print axioms MathIR.YM.BridgeTwoMarkedThermalToVacuum.perGram_sub_vac_eq
#print axioms MathIR.YM.BridgeTwoMarkedThermalToVacuum.abs_perGram_sub_vac_le
#print axioms MathIR.YM.BridgeTwoMarkedThermalToVacuum.abs_perGram_sub_vac_le_of_gap
#print axioms MathIR.YM.BridgeTwoMarkedThermalToVacuum.gap_and_unmarked_trace_do_not_control_marked_limit
#print axioms MathIR.YM.BridgeTwoMarkedThermalToVacuum.excNum_eq_split
#print axioms MathIR.YM.BridgeTwoMarkedThermalToVacuum.excVacNum_le
#print axioms MathIR.YM.BridgeTwoMarkedThermalToVacuum.abs_perGram_sub_vac_le_split
#print axioms MathIR.YM.BridgeTwoMarkedThermalToVacuum.twoLevel_adjVacNorm_eq_zero
#print axioms MathIR.YM.BridgeTwoMarkedThermalToVacuum.periodic_grams_do_not_determine_vacuum
#print axioms MathIR.YM.BridgeTwoMarkedThermalToVacuum.abs_perGram_sub_vac_le_normalized
#print axioms MathIR.YM.BridgeTwoMarkedThermalToVacuum.adjVacNorm_div_le_perGram_adj
#print axioms MathIR.YM.BridgeTwoMarkedThermalToVacuum.excExcNum_eq_gap
#print axioms MathIR.YM.BridgeTwoMarkedThermalToVacuum.abs_perGram_sub_vac_le_refined
