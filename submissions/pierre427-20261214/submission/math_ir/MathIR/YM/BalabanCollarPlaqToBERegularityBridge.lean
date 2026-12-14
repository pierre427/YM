/-
  MathIR/YM/BalabanCollarPlaqToBERegularityBridge.lean
  ----------------------------------------------------
  Deterministic Local Regularity Interface: Collar Small-Plaquette Event (`BadColPlaqᶜ`)
  vs. Stage 12's Relative Good Exterior (`goodSetG` / `BE`) & Local Coarse Smallness (`LocSmall`),
  Including Simply-Connected `N ≥ 4` Local Gauge Construction and `N ≤ 3` Small-Torus
  Holonomy Obstructions
  (`leanprover/lean4:v4.32.0`, targeted imports via `BalabanStage12Bootstrap` and
  `BalabanTypicalCoarseFieldCollarMarkovBridge`, zero `sorry`, zero `admit`, zero `axiom`,
  zero `native_decide`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]`).

  Constructive Yang–Mills Progress (Category C — `seq 3736` / `seq 3742`):
  Proves deterministic regularity estimates and small-torus obstructions for the gauge-invariant collar
  small-plaquette event `(BadColPlaq d s N q θ)ᶜ` and Stage 12's relative link conditions
  `goodSetG ε q h` and `LocSmall κ q`:
  1. **Section 1 — General `N ≥ 1` Deterministic Regularity (Including Aliased Small Tori):**
     - `qd_link_le_local_with_coarse`: for any block-axial configuration `W` (`∀ ℓ, IsTree ℓ → W ℓ = 1`),
       if every plaquette based in `blk ℓ.1` or `blk ℓ.1 + e_{ℓ.2}` satisfies `qd ≤ t` AND
       `qd (coarseLink W (blk ℓ.1) ℓ.2) 1 ≤ κ`, then `qd (W ℓ) 1 ≤ κ + regConst d s * t`.
     - `qd_plaqT_le_of_not_mem_badColPlaq`: for all `N ≥ 1` (including `N = 1, 2, 3`),
       `W ∉ BadColPlaq d s N q θ` implies `qd (plaqT W y κ' ν') 1 ≤ √(2 θ)` for every plaquette
       based in any collar block `b ∈ InCollar q` or its forward neighbor `b + e_μ`.
     - `badColPlaq_compl_and_coarseSmall_imp_goodSetG`: for ALL `N ≥ 1`, `hT`, `W ∉ BadColPlaq`,
       and any `h : Block d N → SU2` making touching crossing coarse links of `cgauge (ginv h) (coarseV W)`
       at most `κ` from `1` imply `W ∈ goodSetG (κ + regConst d s * √(2 θ)) q h` uniformly in `N`.
  2. **Section 2 — General-`s` Non-Abelian Stokes Strip Lemma on Stage 4's `holLine`:**
     - `coarsePlaq`: exact coarse plaquette holonomy on `Block d N`.
     - `qd_rectHol_le` & `qd_coarsePlaq_le_sq_mul`: exact holonomy gluing and the chordal triangle
       and conjugation identities prove `qd (coarsePlaq (coarseV W) b μ ν) 1 ≤ s² · εp` whenever every fine
       plaquette in block `b` has `qd ≤ εp`.
  3. **Section 3 — Simply-Connected Collar (`N ≥ 4, s ≥ 2`): Explicit Local Coarse Gauge `collarGauge`:**
     - `touchLink_crossing_endpoints_inCollar`: for `s ≥ 2, N ≥ 4`, every crossing link `ℓ` with
       `TouchLink q ℓ` has BOTH endpoint blocks `blk ℓ.1` and `blk ℓ.1 + e_{ℓ.2}` inside `InCollar q`.
     - `collarGauge q v : Block d N → SU2`: explicit spanning-tree transport on the simply-connected
       `3^d` cube `InCollar q` rooted at `q`.
     - `badColPlaq_compl_imp_locSmall_and_goodSetG_of_four_le`: for `N ≥ 4, s ≥ 2`, `hT` and
       `W ∉ BadColPlaq d s N q θ` ALONE imply BOTH
       `LocSmall (d * s² * √(2 θ)) q (cgauge (ginv h) (coarseV W))` AND
       `W ∈ goodSetG ((d * s² + regConst d s) * √(2 θ)) q h` for `h = collarGauge q (coarseV W)`,
       uniformly in `N ≥ 4`.
  4. **Section 4 — Small-Torus Holonomy Obstruction (`N ≤ 3`) & General Cycle Bound:**
     - `polyC_negOne_coarse_lower_bound`: for any `N ≥ 1`, any coarse field `v` with coarse Polyakov
       loop `polyC v q μ N = -1` obeys `2 ≤ N · κ` for EVERY coarse gauge `h` making the `N` cycle
       links `≤ κ` from `1`.
     - `flatNegOneCfg`: explicit block-axial configuration with `wilsonDev = 0` (`W ∉ BadColPlaq`
       for all `θ > 0`) and `polyC (coarseV W) q μ0 N = -1`, proving:
       - for all `N ≤ 3`: `∀ h, ∀ κ < 2 / N, ¬ CollarCoarseSmall κ q (cgauge (ginv h) (coarseV W))`;
       - at `N = 1` (`d ≥ 2, s ≥ 2`): `LocSmall κ` fails for every coarse gauge when `0 ≤ κ < 2`.

  classification: derived_lemma. Classical.
  scope: "exploratory_research". verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - Strictly deterministic regularity interface; probability composition with
    `BalabanTypicalCoarseFieldCollarMarkov` and Stage 12's bootstrap is owned separately (Stage 13).
  - The local gauge `h = collarGauge q (coarseV W)` depends on `coarseV W` inside the `3^d` collar
    of `q` (it is a function of the coarse field `v`, NOT a single `v`-independent constant gauge).
  - Does NOT establish a multiscale RG step, UV stability, or a 4D continuum Yang–Mills mass gap,
    and does not verify `src/mlx2/` runtime code (`scope: "mlx2_runtime"` is separate).
-/

import MathIR.YM.BalabanStage12Bootstrap
import MathIR.YM.BalabanTypicalCoarseFieldCollarMarkovBridge

set_option maxHeartbeats 1500000
set_option autoImplicit false

open scoped BigOperators
open Finset

namespace MathIR.YM.BalabanCollarPlaqToBERegularity

open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage4Regularity
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage6
open MathIR.YM.BalabanStage7
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage9
open MathIR.YM.BalabanStage10
open MathIR.YM.BalabanStage11
open MathIR.YM.BalabanStage12
open MathIR.YM.BalabanTypicalCoarseFieldCollarMarkov
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar

variable {d s N : ℕ} [NeZero s] [NeZero N]

/-! ## Section 1. General `N ≥ 1` Deterministic Regularity (Including Aliased Small Tori) -/

/-- Block-constant gauge transformation preserves block-axial tree gauge (`IsTree ℓ → W ℓ = 1`). -/
theorem gaugeT_liftG_tree (h : Block d N → SU2) (W : Link d s N → SU2)
    (hT : ∀ ℓ, IsTree ℓ → W ℓ = 1) {ℓ : Link d s N} (hℓ : IsTree ℓ) :
    gaugeT (liftG h) W ℓ = 1 := by
  simp only [gaugeT, liftG, blk_tree hℓ, hT ℓ hℓ]
  simp only [← SU2Haar.mul_def, ← SU2Haar.inv_def]
  group

/-- Block-constant gauge transformation acts on `coarseV` by `cgauge h`. -/
theorem coarseV_gaugeT_liftG (h : Block d N → SU2) (W : Link d s N → SU2) :
    coarseV (gaugeT (liftG h) W) = cgauge h (coarseV W) := by
  funext ⟨b, μ⟩
  simp only [coarseV, cgauge, coarseLink_gaugeT, liftG, corner, blk_siteEquiv]

/-- **Block-local regularity with general coarse field `v`:**
For any block-axial configuration `W` (`∀ ℓ, IsTree ℓ → W ℓ = 1`), any `t ≥ 0`, `κ ≥ 0`,
and any link `ℓ = (x, μ)`, if every plaquette based in `blk ℓ.1` or `blk ℓ.1 + e_{ℓ.2}` has
`qd ≤ t` AND the coarse link `coarseLink W (blk ℓ.1) ℓ.2` has `qd ≤ κ`, then
`qd (W ℓ) 1 ≤ κ + regConst d s * t`. -/
theorem qd_link_le_local_with_coarse (W : Link d s N → SU2)
    (hT : ∀ ℓ, IsTree ℓ → W ℓ = 1) {t κ : ℝ} (ht : 0 ≤ t) (hκ : 0 ≤ κ) (ℓ : Link d s N)
    (hP : ∀ y : Site d s N, (blk y = blk ℓ.1 ∨ blk y = blk ℓ.1 + Pi.single ℓ.2 1) →
      ∀ κ' ν' : Fin d, qd (plaqT W y κ' ν') SU2.one ≤ t)
    (hC : qd (coarseLink W (blk ℓ.1) ℓ.2) SU2.one ≤ κ) :
    qd (W ℓ) SU2.one ≤ κ + regConst d s * t := by
  obtain ⟨x, μ⟩ := ℓ
  obtain ⟨⟨q, r⟩, rfl⟩ := (siteEquiv s N d).surjective x
  simp only [blk_siteEquiv] at hP hC
  have hg := gaugeFix_of_tree W hT
  have hr := (r μ).isLt
  rcases Nat.lt_or_ge ((r μ).val + 1) s with h | h
  · have h1 := reg_internal_le W q ht
      (fun r κ' μ' _ _ => hP _ (Or.inl (by rw [blk_siteEquiv])) κ' μ') r μ h
    rw [hg] at h1
    have h3 : (regLen d s : ℝ) * t ≤ regConst d s * t := by
      refine mul_le_mul_of_nonneg_right ?_ ht
      unfold regConst; push_cast; nlinarith [(regLen d s).cast_nonneg (α := ℝ)]
    linarith
  · have h1 := reg_cross_loc W ht q μ hP _ r (by omega) rfl
    rw [hg] at h1
    have h2 : ((∑ j ∈ Finset.univ.filter (· ≠ μ), (r j).val : ℕ) : ℝ) ≤ regLen d s := by
      exact_mod_cast sum_lt_le_regLen r μ
    have h4 : 0 ≤ (1 + 2 * (regLen d s : ℝ)) * t := by positivity
    have h5 : ((∑ j ∈ Finset.univ.filter (· ≠ μ), (r j).val : ℕ) : ℝ) *
        ((1 + 2 * regLen d s) * t) ≤ regConst d s * t :=
      calc _ ≤ (regLen d s : ℝ) * ((1 + 2 * regLen d s) * t) := mul_le_mul_of_nonneg_right h2 h4
        _ = _ := by unfold regConst; push_cast; ring
    linarith

/-- For ALL `N ≥ 1` (including aliased small tori `N = 1, 2, 3`), `W ∉ BadColPlaq d s N q θ`
bounds every plaquette based in any collar block `b ∈ InCollar q` or its forward neighbor
`b + e_μ` by `√(2 θ)`. -/
theorem qd_plaqT_le_of_not_mem_badColPlaq (W : Link d s N → SU2) (q : Block d N)
    {θ : ℝ} (_hθ : 0 ≤ θ) (hW : W ∉ BadColPlaq d s N q θ)
    {b : Block d N} (hb : InCollar q b) (μ : Fin d)
    {y : Site d s N} (hy : blk y = b ∨ blk y = b + Pi.single μ 1) (κ' ν' : Fin d) :
    qd (plaqT W y κ' ν') SU2.one ≤ Real.sqrt (2 * θ) := by
  obtain ⟨w, rfl⟩ := exists_off hb
  have hex : ∃ flag : Bool,
      y = siteEquiv s N d (q + off w + (if flag then Pi.single μ 1 else 0), cellOf y) := by
    rcases hy with hy1 | hy2
    · refine ⟨false, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [← hy1, siteEquiv_blk_cellOf]
    · refine ⟨true, ?_⟩
      simp only [↓reduceIte]
      rw [← hy2, siteEquiv_blk_cellOf]
  obtain ⟨flag, hy_eq⟩ := hex
  let idx : CIdx d s := (w, μ, flag, cellOf y, κ', ν')
  have hsite : siteI q idx = y := by
    simp only [siteI, idx]
    exact hy_eq.symm
  have hnot : ¬ (θ < pdev W y κ' ν') := by
    intro hlt
    apply hW
    simp only [BadColPlaq, Set.mem_iUnion, Set.mem_setOf_eq]
    exact ⟨idx, by rwa [hsite]⟩
  have hle : pdev W y κ' ν' ≤ θ := not_lt.mp hnot
  have hsq : qd (plaqT W y κ' ν') SU2.one ^ 2 ≤ 2 * θ := by
    rw [qd_one_sq]
    simp only [chord]
    simp only [pdev, SU2.halfTr] at hle
    linarith
  have hnn : 0 ≤ qd (plaqT W y κ' ν') SU2.one := qd_nonneg _ _
  calc qd (plaqT W y κ' ν') SU2.one
      = Real.sqrt (qd (plaqT W y κ' ν') SU2.one ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt (2 * θ) := Real.sqrt_le_sqrt hsq

/-- Collar-wide coarse-link smallness: every coarse link based in a collar block `b ∈ InCollar q`
is within `κ` of `1`. -/
def CollarCoarseSmall (κ : ℝ) (q : Block d N) (v : Block d N × Fin d → SU2) : Prop :=
  ∀ b μ, InCollar q b → qd (v (b, μ)) SU2.one ≤ κ

/-- Sufficient coarse-link smallness for crossing exterior links touching `q`. -/
def TouchCoarseSmall (κ : ℝ) (q : Block d N) (v : Block d N × Fin d → SU2) : Prop :=
  ∀ c : EL d s N q, TouchLink q c.1.1.1 →
    (cellOf c.1.1.1.1 c.1.1.1.2).val + 1 = s →
    qd (v (blk c.1.1.1.1, c.1.1.1.2)) SU2.one ≤ κ

theorem collarCoarseSmall_imp_touchCoarseSmall {κ : ℝ} {q : Block d N}
    {v : Block d N × Fin d → SU2} (h : CollarCoarseSmall κ q v) :
    TouchCoarseSmall (s := s) κ q v := fun _ hc _ => h _ _ hc.inCollar

/-- **MAIN THEOREM 1 (General `N ≥ 1`, Including Aliased Small Tori `N = 1, 2, 3`):**
For ANY `N ≥ 1`, block-axial `W`, `W ∉ BadColPlaq d s N q θ`, and any coarse gauge `h`
satisfying `TouchCoarseSmall κ q (cgauge (ginv h) (coarseV W))` (in particular
`CollarCoarseSmall`), `W` lies in Stage 12's relative good exterior `goodSetG (κ + regConst d s * √(2 θ)) q h`. -/
theorem badColPlaq_compl_and_coarseSmall_imp_goodSetG (W : Link d s N → SU2)
    (hT : ∀ ℓ, IsTree ℓ → W ℓ = 1) (q : Block d N) {θ κ : ℝ} (hθ : 0 ≤ θ) (hκ : 0 ≤ κ)
    (hW : W ∉ BadColPlaq d s N q θ) (h : Block d N → SU2)
    (hC : TouchCoarseSmall (s := s) κ q (cgauge (ginv h) (coarseV W))) :
    W ∈ goodSetG (κ + regConst d s * Real.sqrt (2 * θ)) q h := by
  set W' := gaugeT (liftG (ginv h)) W with hW'def
  have hT' : ∀ ℓ, IsTree ℓ → W' ℓ = 1 := fun ℓ hℓ => gaugeT_liftG_tree (ginv h) W hT hℓ
  have hW' : W' ∉ BadColPlaq d s N q θ := by
    rwa [hW'def, badColPlaq_gaugeT]
  intro c hc
  have hcol : InCollar q (blk c.1.1.1.1) := hc.inCollar
  have hP : ∀ y : Site d s N,
      (blk y = blk c.1.1.1.1 ∨ blk y = blk c.1.1.1.1 + Pi.single c.1.1.1.2 1) →
      ∀ κ' ν' : Fin d, qd (plaqT W' y κ' ν') SU2.one ≤ Real.sqrt (2 * θ) :=
    fun y hy κ' ν' => qd_plaqT_le_of_not_mem_badColPlaq W' q hθ hW' hcol c.1.1.1.2 hy κ' ν'
  change qd (W' c.1.1.1) SU2.one ≤ κ + regConst d s * Real.sqrt (2 * θ)
  rcases hℓ : c.1.1.1 with ⟨x, μ⟩
  obtain ⟨⟨b, r⟩, hx⟩ := (siteEquiv s N d).surjective x
  subst hx
  have hP' : ∀ y : Site d s N,
      (blk y = b ∨ blk y = b + Pi.single μ 1) →
      ∀ κ' ν' : Fin d, qd (plaqT W' y κ' ν') SU2.one ≤ Real.sqrt (2 * θ) := by
    intro y hy κ' ν'
    apply hP y _ κ' ν'
    rw [hℓ]; simpa only [blk_siteEquiv] using hy
  have hr := (r μ).isLt
  rcases Nat.lt_or_ge ((r μ).val + 1) s with hlt | hge
  · have hg := gaugeFix_of_tree W' hT'
    have h1 := reg_internal_le W' b (Real.sqrt_nonneg _)
      (fun r' κ' μ' _ _ => hP' _ (Or.inl (blk_siteEquiv b r')) κ' μ') r μ hlt
    rw [hg] at h1
    have h3 : (regLen d s : ℝ) * Real.sqrt (2 * θ) ≤ regConst d s * Real.sqrt (2 * θ) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      unfold regConst; push_cast; nlinarith [(regLen d s).cast_nonneg (α := ℝ)]
    linarith
  · have hcross : (cellOf c.1.1.1.1 c.1.1.1.2).val + 1 = s := by
      rw [hℓ]; simp only [cellOf_siteEquiv]; omega
    have hC' : qd (coarseLink W' (blk (siteEquiv s N d (b, r))) μ) SU2.one ≤ κ := by
      rw [blk_siteEquiv]
      have hcv : coarseLink W' b μ = cgauge (ginv h) (coarseV W) (b, μ) :=
        congrFun (coarseV_gaugeT_liftG (ginv h) W) (b, μ)
      rw [hcv]
      have hcb := hC c hc hcross
      rw [hℓ] at hcb
      simpa only [blk_siteEquiv] using hcb
    exact qd_link_le_local_with_coarse W' hT' (Real.sqrt_nonneg _) hκ
      (siteEquiv s N d (b, r), μ) (fun y hy => hP' y (by simpa only [blk_siteEquiv] using hy)) hC'

/-! ## Section 2. General-`s` Non-Abelian Stokes Strip Lemma on Stage 4's `holLine` -/

/-- Coarse plaquette holonomy on `Block d N`. -/
def coarsePlaq (v : Block d N × Fin d → SU2) (b : Block d N) (μ ν : Fin d) : SU2 :=
  SU2.mul (SU2.mul (v (b, μ)) (v (b + Pi.single μ 1, ν)))
    (SU2.mul (SU2.inv (v (b + Pi.single ν 1, μ))) (SU2.inv (v (b, ν))))

/-- Fine `m × n` rectangle holonomy starting at `x` in directions `(μ, ν)`. -/
def rectHol (U : Link d s N → SU2) (x : Site d s N) (μ ν : Fin d) (m n : ℕ) : SU2 :=
  SU2.mul (SU2.mul (holLine U x μ m) (holLine U (x + m • unitVec μ) ν n))
    (SU2.mul (SU2.inv (holLine U (x + n • unitVec ν) μ m)) (SU2.inv (holLine U x ν n)))

omit [NeZero s] [NeZero N] in
lemma holLine_succ_eq (U : Link d s N → SU2) (x : Site d s N) (μ : Fin d) (m : ℕ) :
    holLine U x μ (m + 1) = SU2.mul (holLine U x μ m) (U (x + m • unitVec μ, μ)) := rfl

omit [NeZero s] [NeZero N] in
lemma rectHol_zero_right (U : Link d s N → SU2) (x : Site d s N) (μ ν : Fin d) (m : ℕ) :
    rectHol U x μ ν m 0 = SU2.one := by
  simp only [rectHol, holLine, zero_smul, add_zero, ← SU2Haar.mul_def, ← SU2Haar.inv_def,
    ← SU2Haar.one_def]
  group

omit [NeZero s] [NeZero N] in
lemma rectHol_zero_left (U : Link d s N → SU2) (x : Site d s N) (μ ν : Fin d) (n : ℕ) :
    rectHol U x μ ν 0 n = SU2.one := by
  simp only [rectHol, holLine, zero_smul, add_zero, ← SU2Haar.mul_def, ← SU2Haar.inv_def,
    ← SU2Haar.one_def]
  group

omit [NeZero s] [NeZero N] in
lemma rectHol_one_one (U : Link d s N → SU2) (x : Site d s N) (μ ν : Fin d) :
    rectHol U x μ ν 1 1 = plaqT U x μ ν := by
  simp only [rectHol, holLine, plaqT, zero_smul, one_smul, add_zero,
    ← SU2Haar.mul_def, ← SU2Haar.inv_def, ← SU2Haar.one_def]
  group

omit [NeZero s] [NeZero N] in
/-- Horizontal strip bound (`m × 1` rectangle): peeling off `m` plaquettes one by one. -/
theorem qd_rectHol_strip_le (U : Link d s N → SU2) (x : Site d s N) (μ ν : Fin d)
    {εp : ℝ} (_hεp : 0 ≤ εp) (m : ℕ)
    (hP : ∀ a : ℕ, a < m → qd (plaqT U (x + a • unitVec μ) μ ν) SU2.one ≤ εp) :
    qd (rectHol U x μ ν m 1) SU2.one ≤ (m : ℝ) * εp := by
  induction m with
  | zero =>
    rw [rectHol_zero_left, qd_self]; simp
  | succ m ih =>
    have hIH := ih (fun a ha => hP a (Nat.lt_succ_of_lt ha))
    have hlast := hP m (Nat.lt_succ_self m)
    -- Express `rectHol (m+1) 1` as `(holLine x μ m * plaqT (x + m•e_μ) μ ν * (holLine x μ m)⁻¹) * rectHol m 1`
    -- Wait: let's check exact group identity!
    -- `rectHol (m+1) 1 = L_m * a_m * R_{m+1} * b_m⁻¹ * (L'_m)⁻¹ * L₀⁻¹`
    -- where `plaqT (x+m•e_μ) = a_m * R_{m+1} * b_m⁻¹ * R_m⁻¹`
    -- so `L_m * plaqT * L_m⁻¹ * rectHol m 1`
    --   = `L_m * (a_m * R_{m+1} * b_m⁻¹ * R_m⁻¹) * L_m⁻¹ * (L_m * R_m * L'_m⁻¹ * L₀⁻¹)`
    --   = `L_m * a_m * R_{m+1} * b_m⁻¹ * L'_m⁻¹ * L₀⁻¹` = `rectHol (m+1) 1`!
    have hdecomp : rectHol U x μ ν (m + 1) 1 =
        SU2.mul (SU2.mul (SU2.mul (holLine U x μ m) (plaqT U (x + m • unitVec μ) μ ν))
          (SU2.inv (holLine U x μ m))) (rectHol U x μ ν m 1) := by
      simp only [rectHol, holLine, plaqT, zero_smul, one_smul, add_zero, succ_nsmul]
      have hcomm : x + (m • unitVec μ + unitVec μ) = x + m • unitVec μ + unitVec μ := by abel
      have hcomm2 : x + unitVec ν + m • unitVec μ = x + m • unitVec μ + unitVec ν := by abel
      rw [hcomm, hcomm2]
      simp only [← SU2Haar.mul_def, ← SU2Haar.inv_def, ← SU2Haar.one_def]
      group
    rw [hdecomp]
    calc qd (SU2.mul (SU2.mul (SU2.mul (holLine U x μ m) (plaqT U (x + m • unitVec μ) μ ν))
            (SU2.inv (holLine U x μ m))) (rectHol U x μ ν m 1)) SU2.one
        ≤ qd (SU2.mul (SU2.mul (holLine U x μ m) (plaqT U (x + m • unitVec μ) μ ν))
            (SU2.inv (holLine U x μ m))) SU2.one + qd (rectHol U x μ ν m 1) SU2.one :=
          qd_mul_one_le _ _
      _ = qd (plaqT U (x + m • unitVec μ) μ ν) SU2.one + qd (rectHol U x μ ν m 1) SU2.one := by
          rw [qd_conj_one]
      _ ≤ εp + (m : ℝ) * εp := add_le_add hlast hIH
      _ = ((m + 1 : ℕ) : ℝ) * εp := by push_cast; ring

omit [NeZero s] [NeZero N] in
/-- Full `m × n` non-Abelian Stokes bound: peeling off `n` horizontal `m × 1` strips. -/
theorem qd_rectHol_le (U : Link d s N → SU2) (x : Site d s N) (μ ν : Fin d)
    {εp : ℝ} (hεp : 0 ≤ εp) (m n : ℕ)
    (hP : ∀ a b : ℕ, a < m → b < n →
      qd (plaqT U (x + a • unitVec μ + b • unitVec ν) μ ν) SU2.one ≤ εp) :
    qd (rectHol U x μ ν m n) SU2.one ≤ (m : ℝ) * (n : ℝ) * εp := by
  induction n with
  | zero =>
    rw [rectHol_zero_right, qd_self]; simp
  | succ n ih =>
    have hIH := ih (fun a b ha hb => hP a b ha (Nat.lt_succ_of_lt hb))
    have hstrip := qd_rectHol_strip_le U (x + n • unitVec ν) μ ν hεp m (fun a ha => by
      have hcomm : x + n • unitVec ν + a • unitVec μ = x + a • unitVec μ + n • unitVec ν := by abel
      rw [hcomm]
      exact hP a n ha (Nat.lt_succ_self n))
    -- Exact vertical gluing identity:
    -- `rectHol m (n+1) = rectHol m n * (H_n * rectHol(x + n e_ν, m, 1) * H_n⁻¹)`
    -- where `H_n = holLine U x ν n`:
    -- Wait: check the order!
    -- `rectHol m n = B_m * R_n * T_n⁻¹ * L_n⁻¹`
    -- `L_n * rectHol(x + n e_ν, m, 1) * L_n⁻¹ = L_n * (T_n * r_n * T_{n+1}⁻¹ * l_n⁻¹) * L_n⁻¹`
    -- Product: `(B_m * R_n * T_n⁻¹ * L_n⁻¹) * (L_n * T_n * r_n * T_{n+1}⁻¹ * l_n⁻¹ * L_n⁻¹)`
    --        = `B_m * (R_n * r_n) * T_{n+1}⁻¹ * (L_n * l_n)⁻¹` = `rectHol m (n+1)`!
    have hdecomp : rectHol U x μ ν m (n + 1) =
        SU2.mul (rectHol U x μ ν m n)
          (SU2.mul (SU2.mul (holLine U x ν n) (rectHol U (x + n • unitVec ν) μ ν m 1))
            (SU2.inv (holLine U x ν n))) := by
      simp only [rectHol, holLine, zero_smul, one_smul, add_zero, succ_nsmul]
      have hcomm1 : x + n • unitVec ν + m • unitVec μ = x + m • unitVec μ + n • unitVec ν := by abel
      have hcomm2 : x + (n • unitVec ν + unitVec ν) = x + n • unitVec ν + unitVec ν := by abel
      rw [hcomm1, hcomm2]
      simp only [← SU2Haar.mul_def, ← SU2Haar.inv_def, ← SU2Haar.one_def]
      group
    rw [hdecomp]
    calc qd (SU2.mul (rectHol U x μ ν m n)
            (SU2.mul (SU2.mul (holLine U x ν n) (rectHol U (x + n • unitVec ν) μ ν m 1))
              (SU2.inv (holLine U x ν n)))) SU2.one
        ≤ qd (rectHol U x μ ν m n) SU2.one +
            qd (SU2.mul (SU2.mul (holLine U x ν n) (rectHol U (x + n • unitVec ν) μ ν m 1))
              (SU2.inv (holLine U x ν n))) SU2.one := qd_mul_one_le _ _
      _ = qd (rectHol U x μ ν m n) SU2.one +
            qd (rectHol U (x + n • unitVec ν) μ ν m 1) SU2.one := by rw [qd_conj_one]
      _ ≤ (m : ℝ) * (n : ℝ) * εp + (m : ℝ) * εp := add_le_add hIH hstrip
      _ = (m : ℝ) * ((n + 1 : ℕ) : ℝ) * εp := by push_cast; ring

lemma corner_add_nsmul_unitVec_blk (b : Block d N) (μ ν : Fin d) {a c : ℕ}
    (ha : a < s) (hc : c < s) (hμν : μ ≠ ν) :
    blk (corner (s := s) b + a • unitVec μ + c • unitVec ν) = b := by
  have h1 : corner (s := s) b + a • unitVec μ + c • unitVec ν =
      siteEquiv s N d (b, Function.update (Function.update (0 : Cell d s) μ ⟨a, ha⟩) ν ⟨c, hc⟩) := by
    funext i
    simp only [corner, Pi.add_apply, Pi.smul_apply, unitVec, siteEquiv, Equiv.coe_fn_mk,
      coordEquiv_apply, Pi.zero_apply, Fin.val_zero, add_zero]
    by_cases hν : i = ν
    · subst hν
      simp [Pi.single_eq_of_ne hμν.symm, Function.update_self]
    · by_cases hμ : i = μ
      · subst hμ
        simp [Pi.single_eq_of_ne hν, Function.update_of_ne hν, Function.update_self]
      · simp [Pi.single_eq_of_ne hμ, Pi.single_eq_of_ne hν,
          Function.update_of_ne hμ, Function.update_of_ne hν]
  rw [h1, blk_siteEquiv]

/-- **MAIN THEOREM 2 (General-`s` Coarse-Curvature-From-Fine-Plaquettes Strip Lemma):**
For every block `b`, directions `μ, ν`, if every fine plaquette based in block `b` has
`qd ≤ εp`, then `qd (coarsePlaq (coarseV W) b μ ν) 1 ≤ s² · εp`. -/
theorem qd_coarsePlaq_le_sq_mul (W : Link d s N → SU2) (b : Block d N) (μ ν : Fin d)
    {εp : ℝ} (hεp : 0 ≤ εp)
    (hP : ∀ y : Site d s N, blk y = b → qd (plaqT W y μ ν) SU2.one ≤ εp) :
    qd (coarsePlaq (coarseV W) b μ ν) SU2.one ≤ (s : ℝ) ^ 2 * εp := by
  by_cases hμν : μ = ν
  · subst hμν
    have h1 : coarsePlaq (coarseV W) b μ μ = SU2.one := by
      simp only [coarsePlaq, ← SU2Haar.mul_def, ← SU2Haar.inv_def, ← SU2Haar.one_def]
      group
    rw [h1, qd_self]
    positivity
  · have hrect : coarsePlaq (coarseV W) b μ ν = rectHol W (corner b) μ ν s s := by
      simp only [coarsePlaq, rectHol, coarseV, coarseLink]
      rw [corner_add_s, corner_add_s]
    rw [hrect]
    have hle := qd_rectHol_le W (corner b) μ ν hεp s s (fun a c ha hc =>
      hP _ (corner_add_nsmul_unitVec_blk b μ ν ha hc hμν))
    linarith [show (s : ℝ) * (s : ℝ) * εp = (s : ℝ) ^ 2 * εp by ring]

/-! ## Section 3. Simply-Connected Collar (`N ≥ 4, s ≥ 2`): Explicit Local Coarse Gauge `collarGauge` -/

omit [NeZero N] in
/-- For `N ≥ 4`, the `3^d` offset map `off : (Fin d → Fin 3) → Block d N` is injective. -/
lemma off_injective_of_four_le (hN : 4 ≤ N) :
    Function.Injective (off (d := d) (N := N)) := by
  intro w₁ w₂ h
  funext i
  have hi : (((w₁ i).val : ℕ) : ZMod N) = (((w₂ i).val : ℕ) : ZMod N) := by
    have := congrFun h i
    simp only [off] at this
    exact sub_left_inj.mp this
  have hv := (ZMod.natCast_eq_natCast_iff' (w₁ i).val (w₂ i).val N).mp hi
  have h1 : (w₁ i).val < N := lt_of_lt_of_le (w₁ i).isLt (by omega)
  have h2 : (w₂ i).val < N := lt_of_lt_of_le (w₂ i).isLt (by omega)
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
  exact Fin.ext hv

lemma blk_sub_unitVec_of_last (_hN : 4 ≤ N) (hs : 2 ≤ s) {x : Site d s N} {μ : Fin d}
    (hlast : (cellOf x μ).val + 1 = s) :
    blk (x - unitVec μ) = blk x := by
  obtain ⟨⟨b, r⟩, rfl⟩ := (siteEquiv s N d).surjective x
  rw [cellOf_siteEquiv] at hlast
  have hsub : siteEquiv s N d (b, r) - unitVec μ =
      siteEquiv s N d (b, Function.update r μ ⟨(r μ).val - 1, by omega⟩) := by
    have hadd : siteEquiv s N d (b, Function.update r μ ⟨(r μ).val - 1, by omega⟩) + unitVec μ =
        siteEquiv s N d (b, r) := by
      have hlt : (Function.update r μ ⟨(r μ).val - 1, by omega⟩ μ).val + 1 < s := by
        simp; omega
      have hupd := siteEquiv_update b (Function.update r μ ⟨(r μ).val - 1, by omega⟩) μ
        ⟨(Function.update r μ ⟨(r μ).val - 1, by omega⟩ μ).val + 1, hlt⟩ rfl
      rw [← hupd]
      congr 2
      funext j
      by_cases hj : j = μ
      · subst hj; ext; simp; omega
      · simp [Function.update_of_ne hj]
    exact (eq_sub_of_add_eq hadd).symm
  rw [hsub, blk_siteEquiv, blk_siteEquiv]

omit [NeZero N] in
lemma zmod_ne_two_of_four_le (hN : 4 ≤ N) :
    ((2 : ℕ) : ZMod N) ≠ 0 ∧ ((2 : ℕ) : ZMod N) ≠ 1 ∧ ((2 : ℕ) : ZMod N) ≠ -1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := (ZMod.natCast_eq_zero_iff 2 N).mp h
    have := Nat.le_of_dvd (by norm_num) this
    omega
  · intro h
    have h1 : ((2 : ℕ) : ZMod N) = ((1 : ℕ) : ZMod N) := by simpa using h
    have := (ZMod.natCast_eq_natCast_iff' 2 1 N).mp h1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  · intro h
    have h3 : ((3 : ℕ) : ZMod N) = 0 := by
      rw [show ((3 : ℕ) : ZMod N) = ((2 : ℕ) : ZMod N) + 1 by norm_num, h]; ring
    have := (ZMod.natCast_eq_zero_iff 3 N).mp h3
    have := Nat.le_of_dvd (by norm_num) this
    omega

/-- **Crucial Collar Geometry (`s ≥ 2, N ≥ 4`):**
No crossing link `(x, μ)` with `blk x μ = q μ + 1` can ever touch block `q`.
Consequently, EVERY crossing link `ℓ` with `TouchLink q ℓ` has BOTH endpoint blocks
`blk ℓ.1` and `blk ℓ.1 + e_{ℓ.2}` inside `InCollar q`! -/
theorem touchLink_crossing_endpoints_inCollar (hs : 2 ≤ s) (hN : 4 ≤ N) (q : Block d N)
    {ℓ : Link d s N} (hℓ : TouchLink q ℓ) (hcross : (cellOf ℓ.1 ℓ.2).val + 1 = s) :
    InCollar q (blk ℓ.1) ∧ InCollar q (blk ℓ.1 + Pi.single ℓ.2 1) := by
  have hcol1 : InCollar q (blk ℓ.1) := hℓ.inCollar
  refine ⟨hcol1, ?_⟩
  -- Show `(blk ℓ.1) ℓ.2 - q ℓ.2 ≠ 1`, so adding `1` in coordinate `ℓ.2` stays in `{-1, 0, 1}`!
  have hne1 : (blk ℓ.1) ℓ.2 - q ℓ.2 ≠ 1 := by
    intro heq1
    obtain ⟨y, κ, ν, k, ⟨k0, hk0⟩, hpos⟩ := hℓ
    have hq0 : blk (linkPos y κ ν k0).1 = q := by
      simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hk0; exact hk0.2
    -- In coordinate `μ := ℓ.2`, `ℓ.1` has cell `s - 1` and block `q μ + 1`.
    -- Every vertex of the plaquette `(y, κ, ν)` has `μ`-coord equal to `ℓ.1 μ`, `ℓ.1 μ - 1`, or `ℓ.1 μ + 1`!
    -- Specifically, `linkPos y κ ν k` is `ℓ`, so `y = ℓ.1` or `y = ℓ.1 - e_κ` or `y = ℓ.1 - e_ν`.
    -- Wait: let's track `blk (linkPos y κ ν k0).1 ℓ.2` directly by case analysis on `k` and `k0`!
    have hsite_in : ∀ (z : Site d s N),
        z = ℓ.1 ∨ z = ℓ.1 - unitVec ℓ.2 ∨ z = ℓ.1 + unitVec ℓ.2 →
        blk z ℓ.2 = blk ℓ.1 ℓ.2 ∨ blk z ℓ.2 = blk ℓ.1 ℓ.2 + 1 := by
      intro z hz
      rcases hz with rfl | rfl | rfl
      · exact Or.inl rfl
      · left; rw [blk_sub_unitVec_of_last hN hs hcross]
      · right
        obtain ⟨⟨b, r⟩, hx⟩ := (siteEquiv s N d).surjective ℓ.1
        rw [← hx] at hcross ⊢
        rw [cellOf_siteEquiv] at hcross
        rw [siteEquiv_cross b r ℓ.2 hcross, blk_siteEquiv, blk_siteEquiv]
        simp
    -- Actually even simpler: for ANY site `z` of plaquette `(y, κ, ν)` (where `ℓ = linkPos y κ ν k`),
    -- `z (ℓ.2)` is one of `ℓ.1 (ℓ.2)`, `ℓ.1 (ℓ.2) - 1`, `ℓ.1 (ℓ.2) + 1`!
    have hcoord : ∀ j : Fin 4,
        (linkPos y κ ν j).1 ℓ.2 = ℓ.1 ℓ.2 ∨
        (linkPos y κ ν j).1 ℓ.2 = ℓ.1 ℓ.2 - 1 ∨
        (linkPos y κ ν j).1 ℓ.2 = ℓ.1 ℓ.2 + 1 := by
      intro j
      have hℓ_site : ℓ.1 = (linkPos y κ ν k).1 := congrArg Prod.fst hpos.symm
      have hℓ_dir : ℓ.2 = (linkPos y κ ν k).2 := congrArg Prod.snd hpos.symm
      let yκ : Site d s N := y + unitVec κ
      let yν : Site d s N := y + unitVec ν
      rw [hℓ_site]
      fin_cases k
      · change ℓ.2 = κ at hℓ_dir
        rw [hℓ_dir]
        fin_cases j
        · left; rfl
        · right; right; change yκ κ = y κ + 1; simp [yκ, unitVec]
        · change yν κ = y κ ∨ yν κ = y κ - 1 ∨ yν κ = y κ + 1
          by_cases h : κ = ν <;> simp [yν, unitVec, h]
        · left; rfl
      · change ℓ.2 = ν at hℓ_dir
        rw [hℓ_dir]
        fin_cases j
        · change y ν = yκ ν ∨ y ν = yκ ν - 1 ∨ y ν = yκ ν + 1
          by_cases h : ν = κ <;> simp [yκ, unitVec, h]
        · left; rfl
        · change yν ν = yκ ν ∨ yν ν = yκ ν - 1 ∨ yν ν = yκ ν + 1
          by_cases h : ν = κ <;> simp [yκ, yν, unitVec, h]
        · change y ν = yκ ν ∨ y ν = yκ ν - 1 ∨ y ν = yκ ν + 1
          by_cases h : ν = κ <;> simp [yκ, unitVec, h]
      · change ℓ.2 = κ at hℓ_dir
        rw [hℓ_dir]
        fin_cases j
        · change y κ = yν κ ∨ y κ = yν κ - 1 ∨ y κ = yν κ + 1
          by_cases h : κ = ν <;> simp [yν, unitVec, h]
        · change yκ κ = yν κ ∨ yκ κ = yν κ - 1 ∨ yκ κ = yν κ + 1
          by_cases h : κ = ν <;> simp [yκ, yν, unitVec, h]
        · left; rfl
        · change y κ = yν κ ∨ y κ = yν κ - 1 ∨ y κ = yν κ + 1
          by_cases h : κ = ν <;> simp [yν, unitVec, h]
      · change ℓ.2 = ν at hℓ_dir
        rw [hℓ_dir]
        fin_cases j
        · left; rfl
        · change yκ ν = y ν ∨ yκ ν = y ν - 1 ∨ yκ ν = y ν + 1
          by_cases h : ν = κ <;> simp [yκ, unitVec, h]
        · right; right; change yν ν = y ν + 1; simp [yν, unitVec]
        · left; rfl
    have hblk_eq : ∀ z₁ z₂ : Site d s N, z₁ ℓ.2 = z₂ ℓ.2 → blk z₁ ℓ.2 = blk z₂ ℓ.2 := by
      intro z₁ z₂ hz
      show ((coordEquiv s N).symm (z₁ ℓ.2)).1 = ((coordEquiv s N).symm (z₂ ℓ.2)).1
      rw [hz]
    have hcase := hcoord k0
    have hq_val : blk (linkPos y κ ν k0).1 ℓ.2 = q ℓ.2 := congrFun hq0 ℓ.2
    have hblk_k0 : blk (linkPos y κ ν k0).1 ℓ.2 = blk ℓ.1 ℓ.2 ∨
        blk (linkPos y κ ν k0).1 ℓ.2 = blk ℓ.1 ℓ.2 + 1 := by
      rcases hcase with h0 | h0 | h0
      · left; exact hblk_eq _ _ h0
      · left
        have hz : (linkPos y κ ν k0).1 ℓ.2 = (ℓ.1 - unitVec ℓ.2 : Site d s N) ℓ.2 := by
          simp [h0, unitVec]
        rw [hblk_eq _ _ hz, blk_sub_unitVec_of_last hN hs hcross]
      · right
        have hz : (linkPos y κ ν k0).1 ℓ.2 = (ℓ.1 + unitVec ℓ.2 : Site d s N) ℓ.2 := by
          simp [h0, unitVec]
        rw [hblk_eq _ _ hz]
        have := hsite_in (ℓ.1 + unitVec ℓ.2) (Or.inr (Or.inr rfl))
        rcases this with h | h
        · exfalso
          obtain ⟨⟨b, r⟩, hx⟩ := (siteEquiv s N d).surjective ℓ.1
          rw [← hx] at hcross h
          rw [cellOf_siteEquiv] at hcross
          rw [siteEquiv_cross b r ℓ.2 hcross, blk_siteEquiv, blk_siteEquiv] at h
          have h10 : ((1 : ℕ) : ZMod N) = 0 := by
            have h' : b ℓ.2 + 1 = b ℓ.2 := by simpa [Pi.add_apply] using h
            simpa using (add_left_cancel (a := b ℓ.2) (by simpa [add_zero] using h'))
          have := (ZMod.natCast_eq_zero_iff 1 N).mp h10
          have := Nat.le_of_dvd (by norm_num) this
          omega
        · exact h
    have h10 : ((1 : ℕ) : ZMod N) ≠ 0 := by
      intro h
      have := (ZMod.natCast_eq_zero_iff 1 N).mp h
      have := Nat.le_of_dvd (by norm_num) this
      omega
    have h2 := zmod_ne_two_of_four_le hN
    rcases hblk_k0 with h | h
    · rw [hq_val] at h; rw [← h, sub_self] at heq1; exact h10 (by simpa using heq1.symm)
    · rw [hq_val] at h
      have h20 : ((2 : ℕ) : ZMod N) = 0 := by
        have hsum : (blk ℓ.1 ℓ.2 - q ℓ.2) + 1 = 0 := by rw [h]; ring
        rw [heq1] at hsum
        rw [show ((2 : ℕ) : ZMod N) = 1 + 1 by norm_num]
        exact hsum
      exact h2.1 h20
  intro i
  by_cases hi : i = ℓ.2
  · subst hi
    simp only [Pi.add_apply, Pi.single_eq_same]
    rcases hcol1 ℓ.2 with h0 | h1 | hm1
    · right; left; rw [show blk ℓ.1 ℓ.2 + 1 - q ℓ.2 = (blk ℓ.1 ℓ.2 - q ℓ.2) + 1 by ring, h0]; ring
    · exact absurd h1 hne1
    · left; rw [show blk ℓ.1 ℓ.2 + 1 - q ℓ.2 = (blk ℓ.1 ℓ.2 - q ℓ.2) + 1 by ring, hm1]; ring
  · simp only [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
    exact hcol1 i

/-- Step along a single coordinate `j` from `1` to `w j ∈ {0, 1, 2}` starting at block `b`. -/
def stepCoord (v : Block d N × Fin d → SU2) (b : Block d N) (j : Fin d) (wj : Fin 3) :
    Block d N × SU2 :=
  if wj.val = 0 then (b - Pi.single j 1, SU2.inv (v (b - Pi.single j 1, j)))
  else if wj.val = 2 then (b + Pi.single j 1, v (b, j))
  else (b, SU2.one)

/-- Explicit spanning-tree transport on the `3^d` cube `{-1, 0, +1}^d` rooted at `q`,
applying coordinates `0, 1, ..., k - 1` in order. -/
def cubeTreePos (q : Block d N) (w : Fin d → Fin 3) : ℕ → Block d N
  | 0 => q
  | k + 1 =>
    if hk : k < d then
      let j : Fin d := ⟨k, hk⟩
      (stepCoord (fun _ => SU2.one) (cubeTreePos q w k) j (w j)).1
    else cubeTreePos q w k

def cubeTreeHol (v : Block d N × Fin d → SU2) (q : Block d N) (w : Fin d → Fin 3) : ℕ → SU2
  | 0 => SU2.one
  | k + 1 =>
    if hk : k < d then
      let j : Fin d := ⟨k, hk⟩
      SU2.mul (cubeTreeHol v q w k) (stepCoord v (cubeTreePos q w k) j (w j)).2
    else cubeTreeHol v q w k

omit [NeZero N] in
lemma cubeTreePos_apply (q : Block d N) (w : Fin d → Fin 3) (k : ℕ) (i : Fin d) :
    cubeTreePos q w k i = q i + if i.val < k then off w i else 0 := by
  induction k with
  | zero => simp [cubeTreePos]
  | succ k ih =>
    simp only [cubeTreePos]
    by_cases hk : k < d
    · rw [dif_pos hk]
      simp only [stepCoord]
      by_cases hi : i.val = k
      · have hieq : (⟨k, hk⟩ : Fin d) = i := Fin.ext hi.symm
        rw [hieq]
        have hlt : i.val < k + 1 := by omega
        have hnotlt : ¬ (i.val < k) := by omega
        rw [if_pos hlt]
        have hih := ih
        rw [if_neg hnotlt, add_zero] at hih
        by_cases h0 : (w i).val = 0
        · rw [if_pos h0]; simp [Pi.sub_apply, hih, off, h0]; ring
        · rw [if_neg h0]
          by_cases h2 : (w i).val = 2
          · rw [if_pos h2]
            simp [Pi.add_apply, hih, off, h2]; norm_num
          · rw [if_neg h2]
            have h1 : (w i).val = 1 := by have := (w i).isLt; omega
            simp [hih, off, h1]
      · have hne : i ≠ ⟨k, hk⟩ := fun h => hi (congrArg Fin.val h)
        have hiff : (i.val < k + 1) ↔ (i.val < k) := by omega
        rw [if_congr hiff rfl rfl]
        by_cases h0 : (w ⟨k, hk⟩).val = 0
        · rw [if_pos h0]; simp [Pi.sub_apply, Pi.single_eq_of_ne hne, ih]
        · rw [if_neg h0]
          by_cases h2 : (w ⟨k, hk⟩).val = 2
          · rw [if_pos h2]; simp [Pi.add_apply, Pi.single_eq_of_ne hne, ih]
          · rw [if_neg h2]; exact ih
    · rw [dif_neg hk]
      have h1 : i.val < k := lt_of_lt_of_le i.isLt (Nat.le_of_not_lt hk)
      have h2 : i.val < k + 1 := Nat.lt_succ_of_lt h1
      rw [ih, if_pos h1, if_pos h2]

omit [NeZero N] in
lemma cubeTreePos_eq_add_off (q : Block d N) (w : Fin d → Fin 3) :
    cubeTreePos q w d = q + off w := by
  funext i
  rw [cubeTreePos_apply, if_pos i.isLt]
  rfl

/-- Explicit local coarse gauge on the `3^d` collar `InCollar q`, rooted at `q` (and `1` outside).
Chosen so that `cgauge (ginv (collarGauge q v)) v` evaluates `h(b)⁻¹ * v(b, μ) * h(b + e_μ)`,
which equals `1` on the spanning tree of `InCollar q`! -/
noncomputable def collarGauge (q : Block d N) (v : Block d N × Fin d → SU2) : Block d N → SU2 :=
  fun b =>
    if h : ∃ w : Fin d → Fin 3, b = q + off w then
      SU2.inv (cubeTreeHol v q (Classical.choose h) d)
    else SU2.one

omit [NeZero N] in
lemma collarGauge_eq_of_four_le (hN : 4 ≤ N) (q : Block d N) (v : Block d N × Fin d → SU2)
    (w : Fin d → Fin 3) :
    collarGauge q v (q + off w) = SU2.inv (cubeTreeHol v q w d) := by
  have hex : ∃ w' : Fin d → Fin 3, q + off w = q + off w' := ⟨w, rfl⟩
  simp only [collarGauge, dif_pos hex]
  have hcho := Classical.choose_spec hex
  have heq : Classical.choose hex = w :=
    off_injective_of_four_le hN (add_left_cancel hcho.symm)
  rw [heq]

omit [NeZero N] in
/-- Helper: stepping one coordinate `μ` up by `+1` in `w` (when `(w μ).val < 2`) changes
`cubeTreeHol v q w k` by at most `(k - (μ.val + 1))` coarse plaquettes! -/
lemma qd_cubeTreeHol_step_le (v : Block d N × Fin d → SU2) (q : Block d N)
    {εc : ℝ} (hεc : 0 ≤ εc)
    (hC : ∀ b : Block d N, InCollar q b → ∀ μ ν : Fin d,
      qd (coarsePlaq v b μ ν) SU2.one ≤ εc)
    (w : Fin d → Fin 3) (μ : Fin d) (hμ : (w μ).val < 2) :
    let w' : Fin d → Fin 3 := Function.update w μ ⟨(w μ).val + 1, by omega⟩
    ∀ k : ℕ, μ.val + 1 ≤ k → k ≤ d →
      qd (SU2.mul (SU2.mul (cubeTreeHol v q w k) (v (cubeTreePos q w k, μ)))
          (SU2.inv (cubeTreeHol v q w' k))) SU2.one ≤
        ((k - (μ.val + 1) : ℕ) : ℝ) * εc := by
  intro w' k hk hkd
  have hw'_ne : ∀ j : Fin d, j ≠ μ → w' j = w j := fun j hj => Function.update_of_ne hj _ _
  have hpos_step : ∀ m : ℕ, μ.val + 1 ≤ m →
      cubeTreePos q w' m = cubeTreePos q w m + Pi.single μ 1 := by
    intro m hm
    funext i
    rw [Pi.add_apply, cubeTreePos_apply, cubeTreePos_apply]
    by_cases hi : i = μ
    · subst hi
      have hm' : i.val < m := by omega
      rw [if_pos hm', if_pos hm', Pi.single_eq_same]
      simp only [off, w', Function.update_self]
      push_cast; ring
    · rw [Pi.single_eq_of_ne hi, add_zero]
      by_cases hlt : i.val < m
      · rw [if_pos hlt, if_pos hlt]; simp only [off, hw'_ne i hi]
      · rw [if_neg hlt, if_neg hlt]
  have hpos_before : ∀ m : ℕ, m ≤ μ.val → cubeTreePos q w' m = cubeTreePos q w m := by
    intro m hm
    funext i
    rw [cubeTreePos_apply, cubeTreePos_apply]
    by_cases hlt : i.val < m
    · rw [if_pos hlt, if_pos hlt]
      have hne : i ≠ μ := fun h => by subst h; omega
      simp only [off, hw'_ne i hne]
    · rw [if_neg hlt, if_neg hlt]
  have hhol_before : ∀ m : ℕ, m ≤ μ.val → cubeTreeHol v q w' m = cubeTreeHol v q w m := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ihm =>
      have hm1 : m < d := lt_of_lt_of_le (by omega) μ.isLt
      simp only [cubeTreeHol, dif_pos hm1]
      have hne : (⟨m, hm1⟩ : Fin d) ≠ μ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      rw [ihm (by omega), hpos_before m (by omega), hw'_ne ⟨m, hm1⟩ hne]
  have hpos_inCollar : ∀ m : ℕ, InCollar q (cubeTreePos q w m) := by
    intro m i
    rw [cubeTreePos_apply]
    by_cases hlt : i.val < m
    · rw [if_pos hlt, add_sub_cancel_left]
      have := (w i).isLt
      have h012 : (w i).val = 0 ∨ (w i).val = 1 ∨ (w i).val = 2 := by omega
      rcases h012 with h | h | h
      · right; right; simp [off, h]
      · left; simp [off, h]
      · right; left; simp [off, h]; norm_num
    · rw [if_neg hlt, add_zero, sub_self]; left; rfl
  -- Induction on `t := k - (μ.val + 1)`
  obtain ⟨t, rfl⟩ : ∃ t, k = (μ.val + 1) + t := ⟨k - (μ.val + 1), by omega⟩
  rw [Nat.add_sub_cancel_left]
  induction t with
  | zero =>
    rw [Nat.add_zero]
    have hμd : μ.val < d := μ.isLt
    simp only [cubeTreeHol, dif_pos hμd]
    rw [hhol_before μ.val le_rfl, hpos_before μ.val le_rfl]
    have hpos_eq : cubeTreePos q w (μ.val + 1) =
        (stepCoord v (cubeTreePos q w μ.val) μ (w μ)).1 := by
      simp only [cubeTreePos, dif_pos hμd, stepCoord]
      by_cases h0 : (w μ).val = 0
      · rw [if_pos h0, if_pos h0]
      · rw [if_neg h0, if_neg h0]
        by_cases h2 : (w μ).val = 2
        · rw [if_pos h2, if_pos h2]
        · rw [if_neg h2, if_neg h2]
    -- Case split on `(w μ).val ∈ {0, 1}` (since `< 2`):
    have h01 : (w μ).val = 0 ∨ (w μ).val = 1 := by omega
    rcases h01 with h0 | h1
    · have hw'1 : (w' μ).val = 1 := by simp [w', h0]
      have hstep_w : stepCoord v (cubeTreePos q w μ.val) μ (w μ) =
          (cubeTreePos q w μ.val - Pi.single μ 1, SU2.inv (v (cubeTreePos q w μ.val - Pi.single μ 1, μ))) := by
        simp [stepCoord, h0]
      have hstep_w' : stepCoord v (cubeTreePos q w μ.val) μ (w' μ) =
          (cubeTreePos q w μ.val, SU2.one) := by
        simp [stepCoord, hw'1]
      rw [hpos_eq, hstep_w, hstep_w']
      simp only [← SU2Haar.mul_def, ← SU2Haar.inv_def, ← SU2Haar.one_def]
      have hid : (cubeTreeHol v q w μ.val * (v (cubeTreePos q w μ.val - Pi.single μ 1, μ))⁻¹ *
          v (cubeTreePos q w μ.val - Pi.single μ 1, μ)) * (cubeTreeHol v q w μ.val * 1)⁻¹ = 1 := by
        group
      rw [hid, SU2Haar.one_def, qd_self]; simp
    · have hw'2 : (w' μ).val = 2 := by simp [w', h1]
      have hstep_w : stepCoord v (cubeTreePos q w μ.val) μ (w μ) =
          (cubeTreePos q w μ.val, SU2.one) := by
        simp [stepCoord, h1]
      have hstep_w' : stepCoord v (cubeTreePos q w μ.val) μ (w' μ) =
          (cubeTreePos q w μ.val + Pi.single μ 1, v (cubeTreePos q w μ.val, μ)) := by
        simp [stepCoord, hw'2]
      rw [hpos_eq, hstep_w, hstep_w']
      simp only [← SU2Haar.mul_def, ← SU2Haar.inv_def, ← SU2Haar.one_def]
      have hid : (cubeTreeHol v q w μ.val * 1 * v (cubeTreePos q w μ.val, μ)) *
          (cubeTreeHol v q w μ.val * v (cubeTreePos q w μ.val, μ))⁻¹ = 1 := by
        group
      rw [hid, SU2Haar.one_def, qd_self]; simp
  | succ t iht =>
    set m := μ.val + 1 + t with hmdef
    have hmd : m < d := by omega
    have hIH := iht (by omega) (by omega)
    let j : Fin d := ⟨m, hmd⟩
    have hjne : j ≠ μ := fun h => by have := congrArg Fin.val h; dsimp [j] at this; omega
    have hwj : w' j = w j := hw'_ne j hjne
    have hpos_m : cubeTreePos q w' m = cubeTreePos q w m + Pi.single μ 1 :=
      hpos_step m (by omega)
    rw [show μ.val + 1 + (t + 1) = m + 1 by omega]
    simp only [cubeTreeHol, dif_pos hmd]
    rw [hpos_m, hwj]
    set B := cubeTreePos q w m with hBdef
    set H := cubeTreeHol v q w m
    set H' := cubeTreeHol v q w' m
    have hB_col : InCollar q B := hpos_inCollar m
    have hBm_eq : cubeTreePos q w (m + 1) = (stepCoord v B j (w j)).1 := by
      simp only [cubeTreePos, dif_pos hmd, stepCoord, hBdef]
      by_cases h0 : (w j).val = 0
      · rw [if_pos h0, if_pos h0]
      · rw [if_neg h0, if_neg h0]
        by_cases h2 : (w j).val = 2
        · rw [if_pos h2, if_pos h2]
        · rw [if_neg h2, if_neg h2]
    rw [hBm_eq]
    by_cases h0 : (w j).val = 0
    · -- Step `-e_j`: plaquette at `B - e_j` in `(μ, j)`
      have hBsub_col : InCollar q (B - Pi.single j 1) := by
        have h1 := hpos_inCollar (m + 1)
        rw [hBm_eq] at h1
        simpa [stepCoord, h0] using h1
      have hplaq := hC (B - Pi.single j 1) hBsub_col μ j
      have hstep1 : stepCoord v B j (w j) = (B - Pi.single j 1, SU2.inv (v (B - Pi.single j 1, j))) := by
        simp [stepCoord, h0]
      have hstep2 : stepCoord v (B + Pi.single μ 1) j (w j) =
          (B + Pi.single μ 1 - Pi.single j 1, SU2.inv (v (B + Pi.single μ 1 - Pi.single j 1, j))) := by
        simp [stepCoord, h0]
      rw [hstep1, hstep2]
      have hcomm : B + Pi.single μ 1 - Pi.single j 1 = B - Pi.single j 1 + Pi.single μ 1 := by abel
      have haddj : B - Pi.single j 1 + Pi.single j 1 = B := sub_add_cancel _ _
      rw [hcomm]
      -- Group identity: `(H * s₁⁻¹ * v(B-e_j, μ)) * (H' * s₂⁻¹)⁻¹`
      --   = `(H * (s₁⁻¹ * v(B-e_j, μ) * s₂ * v(B, μ)⁻¹) * H⁻¹) * (H * v(B, μ) * H'⁻¹)`
      -- where `s₁⁻¹ * v(B-e_j, μ) * s₂ * v(B, μ)⁻¹ = s₁⁻¹ * coarsePlaq v (B-e_j) μ j * s₁` (Wait: check!)
      -- `coarsePlaq (B-e_j) μ j = v(B-e_j, μ) * v(B-e_j+e_μ, j) * v(B, μ)⁻¹ * v(B-e_j, j)⁻¹`
      -- Conjugating by `s₁⁻¹ = v(B-e_j, j)⁻¹` gives:
      -- `v(B-e_j, j)⁻¹ * v(B-e_j, μ) * v(B-e_j+e_μ, j) * v(B, μ)⁻¹`! EXACT!!
      have hdecomp :
          SU2.mul (SU2.mul (SU2.mul H (SU2.inv (v (B - Pi.single j 1, j)))) (v (B - Pi.single j 1, μ)))
            (SU2.inv (SU2.mul H' (SU2.inv (v (B - Pi.single j 1 + Pi.single μ 1, j))))) =
          SU2.mul
            (SU2.mul (SU2.mul (SU2.mul H (SU2.inv (v (B - Pi.single j 1, j))))
              (coarsePlaq v (B - Pi.single j 1) μ j))
              (SU2.inv (SU2.mul H (SU2.inv (v (B - Pi.single j 1, j))))))
            (SU2.mul (SU2.mul H (v (B, μ))) (SU2.inv H')) := by
        simp only [coarsePlaq, haddj, ← SU2Haar.mul_def, ← SU2Haar.inv_def]
        group
      rw [hdecomp]
      calc qd _ SU2.one
          ≤ qd (SU2.mul (SU2.mul (SU2.mul H (SU2.inv (v (B - Pi.single j 1, j))))
              (coarsePlaq v (B - Pi.single j 1) μ j))
              (SU2.inv (SU2.mul H (SU2.inv (v (B - Pi.single j 1, j)))))) SU2.one +
            qd (SU2.mul (SU2.mul H (v (B, μ))) (SU2.inv H')) SU2.one := qd_mul_one_le _ _
        _ = qd (coarsePlaq v (B - Pi.single j 1) μ j) SU2.one +
            qd (SU2.mul (SU2.mul H (v (B, μ))) (SU2.inv H')) SU2.one := by rw [qd_conj_one]
        _ ≤ εc + (t : ℝ) * εc := add_le_add hplaq hIH
        _ = ((t + 1 : ℕ) : ℝ) * εc := by push_cast; ring
    · by_cases h2 : (w j).val = 2
      · -- Step `+e_j`: plaquette at `B` in `(j, μ)`
        have hplaq := hC B hB_col j μ
        have hstep1 : stepCoord v B j (w j) = (B + Pi.single j 1, v (B, j)) := by
          simp [stepCoord, h2]
        have hstep2 : stepCoord v (B + Pi.single μ 1) j (w j) =
            (B + Pi.single μ 1 + Pi.single j 1, v (B + Pi.single μ 1, j)) := by
          simp [stepCoord, h2]
        rw [hstep1, hstep2]
        -- `coarsePlaq v B j μ = v(B, j) * v(B+e_j, μ) * v(B+e_μ, j)⁻¹ * v(B, μ)⁻¹`
        -- `(H * v(B, j) * v(B+e_j, μ)) * (H' * v(B+e_μ, j))⁻¹`
        --   = `(H * coarsePlaq v B j μ * H⁻¹) * (H * v(B, μ) * H'⁻¹)`! EXACT!!
        have hdecomp :
            SU2.mul (SU2.mul (SU2.mul H (v (B, j))) (v (B + Pi.single j 1, μ)))
              (SU2.inv (SU2.mul H' (v (B + Pi.single μ 1, j)))) =
            SU2.mul
              (SU2.mul (SU2.mul H (coarsePlaq v B j μ)) (SU2.inv H))
              (SU2.mul (SU2.mul H (v (B, μ))) (SU2.inv H')) := by
          simp only [coarsePlaq, ← SU2Haar.mul_def, ← SU2Haar.inv_def]
          group
        rw [hdecomp]
        calc qd _ SU2.one
            ≤ qd (SU2.mul (SU2.mul H (coarsePlaq v B j μ)) (SU2.inv H)) SU2.one +
              qd (SU2.mul (SU2.mul H (v (B, μ))) (SU2.inv H')) SU2.one := qd_mul_one_le _ _
          _ = qd (coarsePlaq v B j μ) SU2.one +
              qd (SU2.mul (SU2.mul H (v (B, μ))) (SU2.inv H')) SU2.one := by rw [qd_conj_one]
          _ ≤ εc + (t : ℝ) * εc := add_le_add hplaq hIH
          _ = ((t + 1 : ℕ) : ℝ) * εc := by push_cast; ring
      · -- Step `0`: `stepCoord` is `(B, 1)` on both sides
        have hstep1 : stepCoord v B j (w j) = (B, SU2.one) := by simp [stepCoord, h0, h2]
        have hstep2 : stepCoord v (B + Pi.single μ 1) j (w j) = (B + Pi.single μ 1, SU2.one) := by
          simp [stepCoord, h0, h2]
        rw [hstep1, hstep2]
        have heq : SU2.mul (SU2.mul (SU2.mul H SU2.one) (v (B, μ))) (SU2.inv (SU2.mul H' SU2.one)) =
            SU2.mul (SU2.mul H (v (B, μ))) (SU2.inv H') := by
          simp only [← SU2Haar.mul_def, ← SU2Haar.inv_def, ← SU2Haar.one_def]; group
        rw [heq]
        have hle : (t : ℝ) * εc ≤ ((t + 1 : ℕ) : ℝ) * εc := by push_cast; nlinarith
        exact hIH.trans hle

omit [NeZero N] in
/-- On a simply-connected collar (`N ≥ 4`), for any coarse edge `(b, μ)` with BOTH endpoints
`b, b + e_μ ∈ InCollar q`, `collarGauge q v` gauges `v (b, μ)` within `d · εc` of `1`. -/
theorem qd_cgauge_collarGauge_le (hN : 4 ≤ N) (v : Block d N × Fin d → SU2) (q : Block d N)
    {εc : ℝ} (hεc : 0 ≤ εc)
    (hC : ∀ b : Block d N, InCollar q b → ∀ μ ν : Fin d,
      qd (coarsePlaq v b μ ν) SU2.one ≤ εc)
    {b : Block d N} {μ : Fin d} (hb : InCollar q b) (hb' : InCollar q (b + Pi.single μ 1)) :
    qd (cgauge (ginv (collarGauge q v)) v (b, μ)) SU2.one ≤ (d : ℝ) * εc := by
  obtain ⟨w, rfl⟩ := exists_off hb
  -- Because `N ≥ 4` and `q + off w + e_μ ∈ InCollar q`, we MUST have `(w μ).val < 2`!
  have hμlt : (w μ).val < 2 := by
    by_contra hge
    have hw2 : (w μ).val = 2 := by have := (w μ).isLt; omega
    have hcol := hb' μ
    simp only [Pi.add_apply, Pi.single_eq_same, off, hw2] at hcol
    have hval : (q μ + (((2 : ℕ) : ZMod N) - 1) + 1) - q μ = ((2 : ℕ) : ZMod N) := by ring
    rw [hval] at hcol
    have h2 := zmod_ne_two_of_four_le hN
    rcases hcol with h | h | h
    · exact h2.1 h
    · exact h2.2.1 h
    · exact h2.2.2 h
  let w' : Fin d → Fin 3 := Function.update w μ ⟨(w μ).val + 1, by omega⟩
  have hoff_step : q + off w + Pi.single μ 1 = q + off w' := by
    funext i
    by_cases hi : i = μ
    · subst hi; simp only [Pi.add_apply, Pi.single_eq_same, off, w', Function.update_self]; push_cast; ring
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero, off, w', Function.update_of_ne hi]
  simp only [cgauge, ginv]
  rw [hoff_step, collarGauge_eq_of_four_le hN q v w,
    collarGauge_eq_of_four_le hN q v w']
  have hinv_inv : ∀ x : SU2, SU2.inv (SU2.inv x) = x := fun x => by
    simp only [← SU2Haar.inv_def]; group
  rw [hinv_inv, hinv_inv, ← cubeTreePos_eq_add_off q w]
  have hstep := qd_cubeTreeHol_step_le v q hεc hC w μ hμlt d (Nat.succ_le_of_lt μ.isLt) le_rfl
  have hsub : ((d - (μ.val + 1) : ℕ) : ℝ) * εc ≤ (d : ℝ) * εc := by
    refine mul_le_mul_of_nonneg_right ?_ hεc
    exact_mod_cast Nat.sub_le d (μ.val + 1)
  exact hstep.trans hsub

/-- **MAIN THEOREM 3 (Simply-Connected Collar `N ≥ 4, s ≥ 2`):**
For `N ≥ 4` and `s ≥ 2`, block-axial `hT` and `W ∉ BadColPlaq d s N q θ` ALONE — with ZERO
extra hypothesis on `v` — imply BOTH Stage 12's `LocSmall` AND Stage 12's relative good
exterior `goodSetG` for `h := collarGauge q (coarseV W)`, uniformly in `N ≥ 4`! -/
theorem badColPlaq_compl_imp_locSmall_and_goodSetG_of_four_le
    (hs : 2 ≤ s) (hN : 4 ≤ N) (W : Link d s N → SU2)
    (hT : ∀ ℓ, IsTree ℓ → W ℓ = 1) (q : Block d N) {θ : ℝ} (hθ : 0 ≤ θ)
    (hW : W ∉ BadColPlaq d s N q θ) :
    let h := collarGauge q (coarseV W)
    LocSmall (s := s) ((d : ℝ) * (s : ℝ) ^ 2 * Real.sqrt (2 * θ)) q
      (cgauge (ginv h) (coarseV W)) ∧
    W ∈ goodSetG (((d : ℝ) * (s : ℝ) ^ 2 + regConst d s) * Real.sqrt (2 * θ)) q h := by
  intro h
  have hC : ∀ b : Block d N, InCollar q b → ∀ μ ν : Fin d,
      qd (coarsePlaq (coarseV W) b μ ν) SU2.one ≤ (s : ℝ) ^ 2 * Real.sqrt (2 * θ) :=
    fun b hb μ ν => qd_coarsePlaq_le_sq_mul W b μ ν (Real.sqrt_nonneg _)
      (fun y hy => qd_plaqT_le_of_not_mem_badColPlaq W q hθ hW hb μ (Or.inl hy) μ ν)
  have hεc : 0 ≤ (s : ℝ) ^ 2 * Real.sqrt (2 * θ) := by positivity
  refine ⟨?_, ?_⟩
  · -- (1) `LocSmall` on every touching axis link `axLink (b, μ)`
    intro ⟨b, μ⟩ htouch
    have hcross : (cellOf (axLink (s := s) (b, μ)).1 (axLink (s := s) (b, μ)).2).val + 1 = s := by
      simp only [axLink, cellOf_siteEquiv, lineCell, Function.update_self]
      have := NeZero.pos s; omega
    have hend := touchLink_crossing_endpoints_inCollar hs hN q htouch hcross
    have hend' : InCollar q b ∧ InCollar q (b + Pi.single μ 1) := by
      rw [blk_axLink] at hend
      exact hend
    have hbd := qd_cgauge_collarGauge_le hN (coarseV W) q hεc hC hend'.1 hend'.2
    linarith [show (d : ℝ) * ((s : ℝ) ^ 2 * Real.sqrt (2 * θ)) =
      (d : ℝ) * (s : ℝ) ^ 2 * Real.sqrt (2 * θ) by ring]
  · -- (2) `goodSetG` on every touching exterior free link
    have hTC : TouchCoarseSmall (s := s) ((d : ℝ) * (s : ℝ) ^ 2 * Real.sqrt (2 * θ)) q
        (cgauge (ginv h) (coarseV W)) := by
      intro c hc hcross
      have hend := touchLink_crossing_endpoints_inCollar hs hN q hc hcross
      have hbd := qd_cgauge_collarGauge_le hN (coarseV W) q hεc hC hend.1 hend.2
      linarith [show (d : ℝ) * ((s : ℝ) ^ 2 * Real.sqrt (2 * θ)) =
        (d : ℝ) * (s : ℝ) ^ 2 * Real.sqrt (2 * θ) by ring]
    have hmem := badColPlaq_compl_and_coarseSmall_imp_goodSetG W hT q hθ (by positivity) hW h hTC
    have heq : (d : ℝ) * (s : ℝ) ^ 2 * Real.sqrt (2 * θ) + regConst d s * Real.sqrt (2 * θ) =
        ((d : ℝ) * (s : ℝ) ^ 2 + regConst d s) * Real.sqrt (2 * θ) := by ring
    rwa [heq] at hmem

/-! ## Section 4. Small-Torus Holonomy Obstruction (`N ≤ 3`) & Cycle Lower Bound -/

omit [NeZero N] in
lemma qd_polyC_le (v : Block d N × Fin d → SU2) (q : Block d N) (μ : Fin d)
    {κ : ℝ} (_hκ : 0 ≤ κ) (k : ℕ)
    (hv : ∀ j : ℕ, j < k → qd (v (q + j • Pi.single μ 1, μ)) SU2.one ≤ κ) :
    qd (polyC v q μ k) SU2.one ≤ (k : ℝ) * κ := by
  induction k with
  | zero => rw [polyC, qd_self]; simp
  | succ k ih =>
    rw [polyC]
    calc qd (SU2.mul (polyC v q μ k) (v (q + k • Pi.single μ 1, μ))) SU2.one
        ≤ qd (polyC v q μ k) SU2.one + qd (v (q + k • Pi.single μ 1, μ)) SU2.one := qd_mul_one_le _ _
      _ ≤ (k : ℝ) * κ + κ := add_le_add (ih (fun j hj => hv j (Nat.lt_succ_of_lt hj)))
          (hv k (Nat.lt_succ_self k))
      _ = ((k + 1 : ℕ) : ℝ) * κ := by push_cast; ring

omit [NeZero N] in
/-- **General Cycle Holonomy Lower Bound (`N ≥ 1`):**
If `polyC v q μ N = -1`, then EVERY coarse gauge `h` making all `N` links of the cycle
within `κ` of `1` must satisfy `2 ≤ N · κ`. -/
theorem polyC_negOne_coarse_lower_bound (v : Block d N × Fin d → SU2) (q : Block d N) (μ : Fin d)
    (hpoly : polyC v q μ N = BalabanStage4Regularity.negOne)
    (h : Block d N → SU2) {κ : ℝ} (hκ : 0 ≤ κ)
    (hsmall : ∀ j : ℕ, j < N → qd (cgauge (ginv h) v (q + j • Pi.single μ 1, μ)) SU2.one ≤ κ) :
    2 ≤ (N : ℝ) * κ := by
  have hcg : polyC (cgauge (ginv h) v) q μ N = BalabanStage4Regularity.negOne := by
    rw [polyC_cgauge, nsmul_single_self, add_zero, hpoly, ← negOne_central]
    simp only [← SU2Haar.mul_def, ← SU2Haar.inv_def]
    group
  have hqd2 : qd BalabanStage4Regularity.negOne SU2.one = 2 := by
    rw [qd_one_eq]; simp [BalabanStage4Regularity.negOne, chord]; norm_num
  have hle := qd_polyC_le (cgauge (ginv h) v) q μ hκ N hsmall
  rwa [hcg, hqd2] at hle

/-- On small tori `N ≤ 3`, EVERY block lies in `InCollar q`. -/
lemma inCollar_of_le_three (hN : N ≤ 3) (q b : Block d N) : InCollar q b := by
  intro i
  have hlt : (b i - q i).val < N := ZMod.val_lt _
  have h012 : (b i - q i).val = 0 ∨ (b i - q i).val = 1 ∨ (b i - q i).val = 2 := by omega
  rcases h012 with h | h | h
  · left
    have := ZMod.natCast_zmod_val (b i - q i); rw [h] at this; simpa using this.symm
  · right; left
    have := ZMod.natCast_zmod_val (b i - q i); rw [h] at this; simpa using this.symm
  · right; right
    have hN3 : N = 3 := by omega
    subst hN3
    have := ZMod.natCast_zmod_val (b i - q i); rw [h] at this
    rw [← this]; decide

/-- Explicit flat-plaquette configuration with a `-1` slab on all crossing links of block `0`
in direction `μ0`: `wilsonDev = 0`, block-axial (`IsTree = 1`), and coarse field `vTwist negOne μ0`. -/
noncomputable def flatNegOneCfg (μ0 : Fin d) : Link d s N → SU2 :=
  fun ℓ =>
    if ℓ.2 = μ0 ∧ blk ℓ.1 μ0 = 0 ∧ (cellOf ℓ.1 μ0).val + 1 = s then
      BalabanStage4Regularity.negOne
    else SU2.one

theorem flatNegOneCfg_tree (μ0 : Fin d) {ℓ : Link d s N} (hℓ : IsTree ℓ) :
    flatNegOneCfg (s := s) (N := N) μ0 ℓ = 1 := by
  unfold flatNegOneCfg
  have hnot : ¬ (ℓ.2 = μ0 ∧ blk ℓ.1 μ0 = 0 ∧ (cellOf ℓ.1 μ0).val + 1 = s) := by
    rintro ⟨rfl, -, hlast⟩
    have := hℓ.2
    omega
  rw [if_neg hnot]; rfl

/-- Every fine plaquette of `flatNegOneCfg μ0` equals `SU2.one` identically (`wilsonDev = 0`). -/
theorem flatNegOneCfg_plaqT (μ0 : Fin d) (x : Site d s N) (μ ν : Fin d) :
    plaqT (flatNegOneCfg (s := s) (N := N) μ0) x μ ν = SU2.one := by
  have hmul_neg : SU2.mul BalabanStage4Regularity.negOne BalabanStage4Regularity.negOne = SU2.one := by
    simp [SU2.mul, BalabanStage4Regularity.negOne, SU2.one]
  have hinv_neg : SU2.inv BalabanStage4Regularity.negOne = BalabanStage4Regularity.negOne := by
    simp [SU2.inv, BalabanStage4Regularity.negOne]
  have hval_ne : ∀ (z : Site d s N) (κ : Fin d), κ ≠ μ0 →
      flatNegOneCfg (s := s) (N := N) μ0 (z, κ) = SU2.one := fun z κ hκ => by
    simp [flatNegOneCfg, hκ]
  have hval_same : ∀ (z : Site d s N) (κ : Fin d), κ ≠ μ0 →
      flatNegOneCfg (s := s) (N := N) μ0 (z + unitVec κ, μ0) =
        flatNegOneCfg (s := s) (N := N) μ0 (z, μ0) := by
    intro z κ hκ
    have hz : (z + unitVec κ : Site d s N) μ0 = z μ0 := by
      simp [unitVec, Pi.single_eq_of_ne hκ.symm]
    have hblk : blk (z + unitVec κ) μ0 = blk z μ0 := by
      show ((coordEquiv s N).symm ((z + unitVec κ : Site d s N) μ0)).1 = ((coordEquiv s N).symm (z μ0)).1
      rw [hz]
    have hcell : cellOf (z + unitVec κ) μ0 = cellOf z μ0 := by
      show ((coordEquiv s N).symm ((z + unitVec κ : Site d s N) μ0)).2 = ((coordEquiv s N).symm (z μ0)).2
      rw [hz]
    simp only [flatNegOneCfg, hblk, hcell]
  by_cases hμ : μ = μ0
  · subst hμ
    by_cases hν : ν = μ
    · subst hν
      simp only [plaqT, ← SU2Haar.mul_def, ← SU2Haar.inv_def, ← SU2Haar.one_def]; group
    · simp only [plaqT, hval_ne _ _ hν, hval_same x ν hν]
      by_cases hcond : blk x μ = 0 ∧ (cellOf x μ).val + 1 = s
      · simp only [flatNegOneCfg, true_and, hcond, ↓reduceIte, hinv_neg, hmul_neg,
          SU2.mul_one, SU2.one_mul]
        ext <;> simp [SU2.inv, SU2.one]
      · simp only [flatNegOneCfg, true_and, hcond, ↓reduceIte, SU2.mul_one, SU2.one_mul]
        ext <;> simp [SU2.mul, SU2.inv, SU2.one]
  · by_cases hν : ν = μ0
    · subst hν
      simp only [plaqT, hval_ne _ _ hμ, hval_same x μ hμ]
      by_cases hcond : blk x ν = 0 ∧ (cellOf x ν).val + 1 = s
      · simp only [flatNegOneCfg, true_and, hcond, ↓reduceIte, hinv_neg, SU2.one_mul]
        ext <;> simp [SU2.mul, SU2.inv, SU2.one, BalabanStage4Regularity.negOne]
      · simp only [flatNegOneCfg, true_and, hcond, ↓reduceIte, SU2.mul_one, SU2.one_mul]
        ext <;> simp [SU2.mul, SU2.inv, SU2.one]
    · simp only [plaqT, hval_ne _ _ hμ, hval_ne _ _ hν, SU2.mul_one, SU2.one_mul]
      ext <;> simp [SU2.mul, SU2.inv, SU2.one]

theorem flatNegOneCfg_not_mem_badColPlaq (μ0 : Fin d) (q : Block d N) {θ : ℝ} (hθ : 0 < θ) :
    flatNegOneCfg (s := s) (N := N) μ0 ∉ BadColPlaq d s N q θ := by
  simp only [BadColPlaq, Set.mem_iUnion, Set.mem_setOf_eq, pdev, flatNegOneCfg_plaqT,
    not_exists, not_lt]
  intro _
  simp [SU2.halfTr, SU2.one]; linarith

theorem flatNegOneCfg_coarseV (μ0 : Fin d) :
    coarseV (flatNegOneCfg (s := s) (N := N) μ0) = vTwist BalabanStage4Regularity.negOne μ0 := by
  funext ⟨b, μ⟩
  have hhol : ∀ t : ℕ, t ≤ s →
      holLine (flatNegOneCfg (s := s) (N := N) μ0) (corner b) μ t =
        if t = s ∧ μ = μ0 ∧ b μ0 = 0 then BalabanStage4Regularity.negOne else SU2.one := by
    intro t ht
    induction t with
    | zero =>
      have hs0 : (0 : ℕ) ≠ s := (NeZero.pos s).ne
      simp [holLine, hs0]
    | succ t ih =>
      have hts : t < s := by omega
      have hih := ih (by omega)
      have hne : t ≠ s := by omega
      rw [if_neg (by tauto)] at hih
      rw [holLine, hih, SU2.one_mul]
      have hsite : corner (s := s) b + t • unitVec μ =
          siteEquiv s N d (b, Function.update (0 : Cell d s) μ ⟨t, hts⟩) := by
        funext i
        by_cases hi : i = μ
        · subst hi
          simp [corner, unitVec, siteEquiv, coordEquiv_apply, Function.update_self]
        · simp [corner, unitVec, siteEquiv, coordEquiv_apply, Pi.single_eq_of_ne hi,
            Function.update_of_ne hi]
      rw [hsite]
      simp only [flatNegOneCfg, blk_siteEquiv, cellOf_siteEquiv]
      by_cases hμ : μ = μ0
      · subst hμ
        simp only [Function.update_self, true_and]
        by_cases hts1 : t + 1 = s <;> by_cases hb : b μ = 0 <;> simp [hts1, hb]
      · simp [hμ]
  simp only [coarseV, coarseLink, vTwist, hhol s le_rfl, true_and]

/-- **MAIN THEOREM 4A (Small-Torus Coarse-Link Obstruction for ALL `N ≤ 3`):**
On any small torus `N ≤ 3`, `flatNegOneCfg μ0` is block-axial with `wilsonDev = 0`
(`∉ BadColPlaq` for ALL `θ > 0`), yet NO coarse gauge `h : Block d N → SU2` can make
`CollarCoarseSmall κ q (cgauge (ginv h) (coarseV (flatNegOneCfg μ0)))` hold for any `κ < 2 / N`. -/
theorem flatNegOneCfg_smallTorus_obstruction (hN : N ≤ 3) (μ0 : Fin d) (q : Block d N)
    {θ : ℝ} (hθ : 0 < θ) :
    (∀ ℓ, IsTree ℓ → flatNegOneCfg (s := s) (N := N) μ0 ℓ = 1) ∧
    flatNegOneCfg (s := s) (N := N) μ0 ∉ BadColPlaq d s N q θ ∧
    ∀ (h : Block d N → SU2) {κ : ℝ}, 0 ≤ κ → κ < 2 / (N : ℝ) →
      ¬ CollarCoarseSmall κ q (cgauge (ginv h) (coarseV (flatNegOneCfg (s := s) (N := N) μ0))) := by
  refine ⟨fun ℓ hℓ => flatNegOneCfg_tree μ0 hℓ, flatNegOneCfg_not_mem_badColPlaq μ0 q hθ, ?_⟩
  intro h κ hκ hlt hcol
  have hpoly : polyC (coarseV (flatNegOneCfg (s := s) (N := N) μ0)) 0 μ0 N =
      BalabanStage4Regularity.negOne := by
    rw [flatNegOneCfg_coarseV]
    exact polyC_vTwist BalabanStage4Regularity.negOne μ0 N (NeZero.pos N) le_rfl
  have h2 := polyC_negOne_coarse_lower_bound (coarseV (flatNegOneCfg (s := s) (N := N) μ0))
    0 μ0 hpoly h hκ (fun j _ => hcol _ _ (inCollar_of_le_three hN q _))
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have : (N : ℝ) * κ < 2 := by
    have := (lt_div_iff₀ hNpos).mp hlt
    linarith
  linarith

/-- **One-block torus coarse-link obstruction.** At `N = 1`, `d ≥ 2`, and `s ≥ 2`,
the flat configuration satisfies the small-plaquette event at every positive threshold.
Every coarse gauge representative fails `LocSmall κ` when `0 ≤ κ < 2`. -/
theorem flatNegOneCfg_N1_locSmall_obstruction (hs : 2 ≤ s) (hd : 2 ≤ d) (μ0 : Fin d)
    (q : Block d 1) {θ : ℝ} (hθ : 0 < θ) :
    flatNegOneCfg (s := s) (N := 1) μ0 ∉ BadColPlaq d s 1 q θ ∧
    ∀ (h : Block d 1 → SU2) {κ : ℝ}, 0 ≤ κ → κ < 2 →
      ¬ LocSmall (s := s) κ q (cgauge (ginv h) (coarseV (flatNegOneCfg (s := s) (N := 1) μ0))) := by
  refine ⟨flatNegOneCfg_not_mem_badColPlaq μ0 q hθ, ?_⟩
  intro h κ hκ hlt hloc
  -- Pick a direction `ν ≠ μ0` (exists since `d ≥ 2`) to build a plaquette touching `q` containing `axLink (q, μ0)`!
  obtain ⟨ν, hν⟩ : ∃ ν : Fin d, ν ≠ μ0 := by
    by_cases h0 : (⟨0, by omega⟩ : Fin d) = μ0
    · exact ⟨⟨1, by omega⟩, fun heq => by rw [← h0] at heq; exact absurd (congrArg Fin.val heq) (by norm_num)⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  have htouch : TouchLink q (axLink (s := s) (q, μ0)) := by
    -- Plaquette at `x := (axLink (q, μ0)).1` in directions `(μ0, ν)`:
    -- link 0 is `axLink (q, μ0)`, and link 2 is `(x + unitVec ν, μ0)` which is a FREE link in `q`!
    let x := (axLink (s := s) (q, μ0)).1
    refine ⟨x, μ0, ν, 0, ?_, rfl⟩
    refine ⟨2, ?_⟩
    simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and, linkPos, plaqPos, IsFree]
    have hx_eq : x + unitVec ν = siteEquiv s 1 d
        (q, Function.update (lineCell μ0 ⟨s - 1, by omega⟩) ν ⟨1, by omega⟩) := by
      have h0 : (lineCell (d := d) (s := s) μ0 ⟨s - 1, by omega⟩ ν).val + 1 < s := by
        simp [lineCell, Function.update_of_ne hν]; omega
      exact (siteEquiv_update q (lineCell μ0 ⟨s - 1, by omega⟩) ν ⟨1, by omega⟩ (by
        simp [lineCell, Function.update_of_ne hν])).symm
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · -- Not a tree link (`cellOf _ μ0 = s - 1`)
      intro ht
      change IsTree (x + unitVec ν, μ0) at ht
      have := ht.2
      rw [hx_eq, cellOf_siteEquiv, Function.update_of_ne hν.symm] at this
      simp [lineCell] at this; omega
    · -- Not an axis link (`cellOf _ ν = 1 ≠ 0`)
      rintro ⟨⟨b', μ'⟩, hax⟩
      change axLink (b', μ') = (x + unitVec ν, μ0) at hax
      have hμ' : μ' = μ0 := congrArg Prod.snd hax
      subst hμ'
      have hx' := congrArg Prod.fst hax
      rw [hx_eq] at hx'
      have hcell := congrArg (fun z => (cellOf z ν).val) hx'
      simp [axLink, cellOf_siteEquiv, lineCell, Function.update_of_ne hν] at hcell
    · change blk (x + unitVec ν) = q
      rw [hx_eq, blk_siteEquiv]
  have hle := hloc (q, μ0) htouch
  have hcv : coarseV (flatNegOneCfg (s := s) (N := 1) μ0) (q, μ0) = BalabanStage4Regularity.negOne := by
    rw [flatNegOneCfg_coarseV]
    have hq0 : q μ0 = 0 := Subsingleton.elim _ _
    simp [vTwist, hq0]
  have hcg : cgauge (ginv h) (coarseV (flatNegOneCfg (s := s) (N := 1) μ0)) (q, μ0) =
      BalabanStage4Regularity.negOne := by
    have hqp : q + Pi.single μ0 1 = q := Subsingleton.elim _ _
    rw [cgauge, hqp, hcv, ← negOne_central]
    simp only [← SU2Haar.mul_def, ← SU2Haar.inv_def]
    group
  rw [hcg] at hle
  have hqd2 : qd BalabanStage4Regularity.negOne SU2.one = 2 := by
    rw [qd_one_eq]; simp [BalabanStage4Regularity.negOne, chord]; norm_num
  linarith

end MathIR.YM.BalabanCollarPlaqToBERegularity

#print axioms MathIR.YM.BalabanCollarPlaqToBERegularity.qd_link_le_local_with_coarse
#print axioms MathIR.YM.BalabanCollarPlaqToBERegularity.badColPlaq_compl_and_coarseSmall_imp_goodSetG
#print axioms MathIR.YM.BalabanCollarPlaqToBERegularity.qd_coarsePlaq_le_sq_mul
#print axioms MathIR.YM.BalabanCollarPlaqToBERegularity.touchLink_crossing_endpoints_inCollar
#print axioms MathIR.YM.BalabanCollarPlaqToBERegularity.badColPlaq_compl_imp_locSmall_and_goodSetG_of_four_le
#print axioms MathIR.YM.BalabanCollarPlaqToBERegularity.polyC_negOne_coarse_lower_bound
#print axioms MathIR.YM.BalabanCollarPlaqToBERegularity.flatNegOneCfg_smallTorus_obstruction
#print axioms MathIR.YM.BalabanCollarPlaqToBERegularity.flatNegOneCfg_N1_locSmall_obstruction
