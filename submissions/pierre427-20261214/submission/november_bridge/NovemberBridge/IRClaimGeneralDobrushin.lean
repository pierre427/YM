import NovemberBridge.TwoChainEndpoint
import MathIR.YM.CompactLaplaceMoments

/-! # Dobrushin machinery for a general translation-invariant local action on the torus

Generic ingredients for `IRClaim` (`TwoChainEndpointTarget`). Everything here is for an
arbitrary local density `g : LocalObs4D` and the torus action
`effAction g N ω = Σ_x g(τ_x ω)` on `TorusLink N` (`CanonicalStrongCouplingMixing`).

* `abs_sub_le_sum_linkOsc`: a local density changes by at most `Σ_{s ∈ S} linkOsc g s` when
  its argument changes on `S` only.
* `dobMat g N`: the Dobrushin matrix `C e e' = ½ Σ_{x : e ∈ supp τ_x g} Σ_{s : τ_x s = e'}
  linkOsc g s` (`e ≠ e'`).
* `heatBathTV_le_dobMat`: single-link influence bound `heatBathTV ≤ C e e'`, from
  `boltzmann_tv_le_tanh_quarter_osc` and `tanh x ≤ x`.
* `dobMat_row_sum_le`: row sums `≤ dobrushinNorm g / 2`, uniformly in the torus side `N`.
* `resolvent_potential_tail_le`: resolvent tail bound for a matrix whose support moves a
  potential `φ : E → ℕ` by at most one step (a range-`1` condition without a metric).
* `measurePreserving_comp_injective`, `fvGibbsExp_comp`: product Haar is preserved by restriction
  along an injection, and Gibbs expectations transport along it.
* `fvGibbsExp_term_eq`, `fvGibbsExp_effAction`: translation invariance,
  `E_g[effAction f N] = N^4 E_g[f(τ_c ·)]` for every base site `c`.
* `hasDerivAt_log_fvGibbsZ_smul`: `d/ds log ∫ exp(s A) = E_{sA}[A]`.

scope: "exploratory_research". classification: formalization of known high-temperature
(Dobrushin) mathematics, generic in the local density.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.IRClaimGeneral

open MeasureTheory Filter
open MathIR.YM.CanonicalStrongCouplingMixing
open MathIR.YM.SU2WilsonPhysicalMixingAndGap (Link4D)
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open MathIR.YM.SU2HaarWeylPushforward (su2Haar)
open NovemberBridge.TwoChainEndpoint

/-! ## Local densities: bounds and oscillations -/

theorem obs_eq_restrict (f : LocalObs4D) (ω : Link4D → SU2Mat) :
    f.toFun ω = f.toFun (extendBox f.supp (fun _ => 1) (fun e => ω e)) :=
  f.depends_only _ _ fun e he => by simp [extendBox, he]

theorem exists_abs_le (f : LocalObs4D) : ∃ K : ℝ, 0 ≤ K ∧ ∀ ω, |f.toFun ω| ≤ K := by
  obtain ⟨m, M, hM⟩ := continuous_exists_bounds (f.continuous_restrict (fun _ => 1))
  refine ⟨|m| + |M|, by positivity, fun ω => ?_⟩
  rw [obs_eq_restrict f ω]
  have := hM (fun e => ω e)
  rw [abs_le]
  constructor <;> linarith [neg_abs_le m, le_abs_self M, abs_nonneg m, abs_nonneg M,
    le_abs_self m, neg_abs_le M]

theorem linkOsc_nonneg (f : LocalObs4D) (e : Link4D) : 0 ≤ linkOsc f e :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _

theorem abs_update_sub_le_linkOsc (f : LocalObs4D) (ω : Link4D → SU2Mat) (e : Link4D)
    (u v : SU2Mat) :
    |f.toFun (Function.update ω e u) - f.toFun (Function.update ω e v)| ≤ linkOsc f e := by
  obtain ⟨K, -, hK⟩ := exists_abs_le f
  have hb : ∀ ω' u' v', |f.toFun (Function.update ω' e u') - f.toFun (Function.update ω' e v')|
      ≤ 2 * K := fun ω' u' v' => by
    have h1 := abs_le.mp (hK (Function.update ω' e u'))
    have h2 := abs_le.mp (hK (Function.update ω' e v'))
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  unfold linkOsc
  refine le_ciSup_of_le ?_ ω (le_ciSup_of_le ?_ u (le_ciSup_of_le ?_ v le_rfl))
  · refine ⟨2 * K, ?_⟩
    rintro _ ⟨ω', rfl⟩
    exact ciSup_le fun u' => ciSup_le fun v' => hb ω' u' v'
  · refine ⟨2 * K, ?_⟩
    rintro _ ⟨u', rfl⟩
    exact ciSup_le fun v' => hb ω u' v'
  · refine ⟨2 * K, ?_⟩
    rintro _ ⟨v', rfl⟩
    exact hb ω u v'

theorem abs_sub_update_le_linkOsc (f : LocalObs4D) (ω : Link4D → SU2Mat) (e : Link4D)
    (v : SU2Mat) : |f.toFun ω - f.toFun (Function.update ω e v)| ≤ linkOsc f e := by
  have := abs_update_sub_le_linkOsc f ω e (ω e) v
  rwa [Function.update_eq_self] at this

/-- A local density changes by at most `Σ_{s ∈ S} linkOsc f s` when its argument changes only on
`S` (inside the support). -/
theorem abs_sub_le_sum_linkOsc (f : LocalObs4D) (S : Finset Link4D) :
    ∀ ω ω' : Link4D → SU2Mat, (∀ e ∈ f.supp, e ∉ S → ω e = ω' e) →
      |f.toFun ω - f.toFun ω'| ≤ ∑ s ∈ S, linkOsc f s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro ω ω' h
      rw [f.depends_only ω ω' (fun e he => h e he (Finset.notMem_empty e))]
      simp
  | @insert a S ha ih =>
      intro ω ω' h
      have h1 := abs_sub_update_le_linkOsc f ω a (ω' a)
      have h2 := ih (Function.update ω a (ω' a)) ω' (fun e he heS => by
        by_cases hea : e = a
        · subst hea; simp
        · rw [Function.update_of_ne hea]
          exact h e he (by simp [hea, heS]))
      rw [Finset.sum_insert ha]
      calc _ ≤ |f.toFun ω - f.toFun (Function.update ω a (ω' a))| +
            |f.toFun (Function.update ω a (ω' a)) - f.toFun ω'| := abs_sub_le _ _ _
        _ ≤ _ := add_le_add h1 h2

/-! ## Torus terms -/

/-- The torus link read by the term at base site `x` through the support element `s`. -/
def tlink (N : ℕ) [NeZero N] (x : TorusSite N) (s : Link4D) : TorusLink N :=
  ⟨fun μ => x μ + intToFin N (s.site μ), s.dir⟩

/-- The translated term `f(τ_x ω)` on the torus of side `N`. -/
def term (f : LocalObs4D) (N : ℕ) [NeZero N] (x : TorusSite N) (ω : TorusLink N → SU2Mat) : ℝ :=
  f.toFun (torusLift N x ω)

theorem torusLift_eq (N : ℕ) [NeZero N] (x : TorusSite N) (ω : TorusLink N → SU2Mat) :
    torusLift N x ω = fun s => ω (tlink N x s) := rfl

theorem effAction_eq_sum (f : LocalObs4D) (N : ℕ) [NeZero N] (ω : TorusLink N → SU2Mat) :
    effAction f N ω = ∑ x, term f N x ω := rfl

theorem continuous_term (f : LocalObs4D) (N : ℕ) [NeZero N] (x : TorusSite N) :
    Continuous (term f N x) := by
  have : term f N x =
      fun ω => f.toFun (extendBox f.supp (fun _ => 1) (fun e => ω (tlink N x e.1))) := by
    funext ω
    exact obs_eq_restrict f _
  rw [this]
  exact (f.continuous_restrict _).comp (continuous_pi fun e => continuous_apply _)

theorem continuous_effAction (f : LocalObs4D) (N : ℕ) [NeZero N] :
    Continuous (effAction f N) :=
  continuous_finsetSum _ fun x _ => continuous_term f N x

/-- Terms that do not read the link `e` do not see an update at `e`. -/
theorem term_update_of_not_mem (f : LocalObs4D) (N : ℕ) [NeZero N] (x : TorusSite N)
    {e : TorusLink N} (he : ∀ s ∈ f.supp, tlink N x s ≠ e) (ω : TorusLink N → SU2Mat)
    (u : SU2Mat) : term f N x (Function.update ω e u) = term f N x ω :=
  f.depends_only _ _ fun s hs => by
    simp only [torusLift_eq]
    rw [Function.update_of_ne (he s hs)]

/-- The oscillation of the term at `x` in the torus link `e'`. -/
def oscAt (f : LocalObs4D) (N : ℕ) [NeZero N] (x : TorusSite N) (e' : TorusLink N) : ℝ :=
  ∑ s ∈ f.supp with tlink N x s = e', linkOsc f s

theorem oscAt_nonneg (f : LocalObs4D) (N : ℕ) [NeZero N] (x : TorusSite N) (e' : TorusLink N) :
    0 ≤ oscAt f N x e' :=
  Finset.sum_nonneg fun s _ => linkOsc_nonneg f s

theorem abs_term_sub_le_oscAt (f : LocalObs4D) (N : ℕ) [NeZero N] (x : TorusSite N)
    {e' : TorusLink N} {ω ω' : TorusLink N → SU2Mat} (h : ∀ z, z ≠ e' → ω z = ω' z) :
    |term f N x ω - term f N x ω'| ≤ oscAt f N x e' := by
  refine abs_sub_le_sum_linkOsc f _ _ _ fun s hs hsS => ?_
  simp only [torusLift_eq]
  refine h _ fun hse => hsS ?_
  simp [hs, hse]

/-- The sum over torus links of the term oscillations is the total link oscillation. -/
theorem sum_oscAt (f : LocalObs4D) (N : ℕ) [NeZero N] (x : TorusSite N) :
    ∑ e', oscAt f N x e' = ∑ s ∈ f.supp, linkOsc f s :=
  Finset.sum_fiberwise f.supp (tlink N x) (linkOsc f)

/-! ## The Dobrushin matrix of a general local action -/

/-- Torus links read by the term at `x`. -/
def tsupp (f : LocalObs4D) (N : ℕ) [NeZero N] (x : TorusSite N) : Finset (TorusLink N) :=
  f.supp.image (tlink N x)

/-- Dobrushin matrix of `effAction g N`. -/
def dobMat (g : LocalObs4D) (N : ℕ) [NeZero N] : Matrix (TorusLink N) (TorusLink N) ℝ :=
  fun e e' => if e = e' then 0 else
    (1 / 2) * ∑ x ∈ Finset.univ.filter (fun x => e ∈ tsupp g N x), oscAt g N x e'

theorem dobMat_nonneg (g : LocalObs4D) (N : ℕ) [NeZero N] (e e' : TorusLink N) :
    0 ≤ dobMat g N e e' := by
  unfold dobMat
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => oscAt_nonneg g N x e')

theorem dobMat_diag (g : LocalObs4D) (N : ℕ) [NeZero N] (e : TorusLink N) : dobMat g N e e = 0 := by
  simp [dobMat]

theorem tanh_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  · exact (tanh_lt_self_of_pos hx).le

/-- **Single-link influence bound** for a general local action. -/
theorem heatBathTV_le_dobMat (g : LocalObs4D) (N : ℕ) [NeZero N] (e e' : TorusLink N)
    (ω ω' : TorusLink N → SU2Mat) (hagree : ∀ z, z ≠ e' → ω z = ω' z) :
    heatBathTV (effAction g N) e ω ω' ≤ dobMat g N e e' := by
  classical
  have hH := continuous_effAction g N
  obtain ⟨m, M, hHM⟩ := continuous_exists_bounds hH
  have hU : AEStronglyMeasurable (fun u => effAction g N (Function.update ω e u)) su2Haar :=
    (hH.comp (continuous_update_right ω e)).aestronglyMeasurable
  have hV : AEStronglyMeasurable (fun u => effAction g N (Function.update ω' e u)) su2Haar :=
    (hH.comp (continuous_update_right ω' e)).aestronglyMeasurable
  by_cases heq : e = e'
  · subst heq
    have hupd : ∀ u : SU2Mat, Function.update ω e u = Function.update ω' e u := by
      intro u; funext z
      by_cases hz : z = e
      · subst hz; simp
      · rw [Function.update_of_ne hz, Function.update_of_ne hz, hagree z hz]
    have hosc : ∀ u : SU2Mat,
        (0 : ℝ) - 0 / 2 ≤ effAction g N (Function.update ω e u) -
            effAction g N (Function.update ω' e u) ∧
        effAction g N (Function.update ω e u) -
            effAction g N (Function.update ω' e u) ≤ (0 : ℝ) + 0 / 2 := by
      intro u; rw [hupd u, sub_self]; norm_num
    have htv := boltzmann_tv_le_tanh_quarter_osc su2Haar (Δ := 0) le_rfl
      hU (fun u => (hHM _).1) (fun u => (hHM _).2)
      hV (fun u => (hHM _).1) (fun u => (hHM _).2) hosc
    simpa [heatBathTV, dobMat] using htv
  set A := Finset.univ.filter (fun x : TorusSite N => e ∈ tsupp g N x)
  set B := Finset.univ.filter (fun x : TorusSite N => ¬ e ∈ tsupp g N x)
  set K := ∑ x ∈ A, oscAt g N x e'
  set c := ∑ x ∈ B, (term g N x ω - term g N x ω')
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun x _ => oscAt_nonneg g N x e'
  have hagree_u : ∀ u : SU2Mat, ∀ z, z ≠ e' →
      Function.update ω e u z = Function.update ω' e u z := by
    intro u z hz
    by_cases hze : z = e
    · subst hze; simp
    · rw [Function.update_of_ne hze, Function.update_of_ne hze, hagree z hz]
  have hosc : ∀ u : SU2Mat,
      c - (2 * K) / 2 ≤ effAction g N (Function.update ω e u) -
          effAction g N (Function.update ω' e u) ∧
      effAction g N (Function.update ω e u) -
          effAction g N (Function.update ω' e u) ≤ c + (2 * K) / 2 := by
    intro u
    have hsplit : effAction g N (Function.update ω e u) - effAction g N (Function.update ω' e u) =
        (∑ x ∈ A, (term g N x (Function.update ω e u) - term g N x (Function.update ω' e u))) +
          c := by
      rw [effAction_eq_sum, effAction_eq_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => e ∈ tsupp g N x)]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' : ∀ s ∈ g.supp, tlink N x s ≠ e := by
        intro s hs hse
        exact (Finset.mem_filter.mp hx).2 (Finset.mem_image.mpr ⟨s, hs, hse⟩)
      rw [term_update_of_not_mem g N x hx', term_update_of_not_mem g N x hx']
    have hA : |∑ x ∈ A, (term g N x (Function.update ω e u) -
        term g N x (Function.update ω' e u))| ≤ K :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun x _ => abs_term_sub_le_oscAt g N x (hagree_u u))
    rw [hsplit]
    have := abs_le.mp hA
    constructor <;> linarith [this.1, this.2]
  have htv := boltzmann_tv_le_tanh_quarter_osc su2Haar (by linarith : (0:ℝ) ≤ 2 * K)
    hU (fun u => (hHM _).1) (fun u => (hHM _).2)
    hV (fun u => (hHM _).1) (fun u => (hHM _).2) hosc
  have hD : dobMat g N e e' = (1 / 2) * K := by simp [dobMat, heq, K, A]
  rw [hD]
  calc heatBathTV (effAction g N) e ω ω' ≤ Real.tanh (2 * K / 4) := htv
    _ ≤ 2 * K / 4 := tanh_le_self_of_nonneg (by linarith)
    _ = 1 / 2 * K := by ring

/-- The number of terms reading a given link is at most `|supp g|`. -/
theorem card_terms_le (g : LocalObs4D) (N : ℕ) [NeZero N] (e : TorusLink N) :
    (Finset.univ.filter (fun x : TorusSite N => e ∈ tsupp g N x)).card ≤ g.supp.card := by
  classical
  refine (Finset.card_le_card (t := g.supp.image
    (fun s : Link4D => fun μ => e.site μ - intToFin N (s.site μ))) ?_).trans Finset.card_image_le
  intro x hx
  obtain ⟨s, hs, hse⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).2
  refine Finset.mem_image.mpr ⟨s, hs, ?_⟩
  funext μ
  rw [← hse]
  simp [tlink]

theorem sum_linkOsc_nonneg (g : LocalObs4D) : 0 ≤ ∑ s ∈ g.supp, linkOsc g s :=
  Finset.sum_nonneg fun s _ => linkOsc_nonneg g s

theorem dobrushinNorm_nonneg (g : LocalObs4D) : 0 ≤ dobrushinNorm g :=
  mul_nonneg (Nat.cast_nonneg _) (sum_linkOsc_nonneg g)

/-- The total link oscillation is bounded by the Dobrushin norm. -/
theorem sum_linkOsc_le_dobrushinNorm (g : LocalObs4D) :
    ∑ s ∈ g.supp, linkOsc g s ≤ dobrushinNorm g := by
  unfold dobrushinNorm
  rcases Nat.eq_zero_or_pos g.supp.card with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0]; simp
  · have : (1 : ℝ) ≤ g.supp.card := by exact_mod_cast hpos
    nlinarith [sum_linkOsc_nonneg g]

/-- **Row sums** of the Dobrushin matrix are at most `dobrushinNorm g / 2`, for every side `N`. -/
theorem dobMat_row_sum_le (g : LocalObs4D) (N : ℕ) [NeZero N] (e : TorusLink N) :
    ∑ e', dobMat g N e e' ≤ dobrushinNorm g / 2 := by
  classical
  set A := Finset.univ.filter (fun x : TorusSite N => e ∈ tsupp g N x)
  have h1 : ∀ e', dobMat g N e e' ≤ (1 / 2) * ∑ x ∈ A, oscAt g N x e' := by
    intro e'
    unfold dobMat
    split_ifs
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => oscAt_nonneg g N x e')
    · exact le_rfl
  calc ∑ e', dobMat g N e e' ≤ ∑ e', (1 / 2) * ∑ x ∈ A, oscAt g N x e' :=
        Finset.sum_le_sum fun e' _ => h1 e'
    _ = (1 / 2) * ∑ x ∈ A, ∑ e', oscAt g N x e' := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (1 / 2) * (A.card * ∑ s ∈ g.supp, linkOsc g s) := by
        simp_rw [sum_oscAt]
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 / 2) * (g.supp.card * ∑ s ∈ g.supp, linkOsc g s) := by
        gcongr
        · exact sum_linkOsc_nonneg g
        · exact_mod_cast card_terms_le g N e
    _ = dobrushinNorm g / 2 := by unfold dobrushinNorm; ring

/-! ## Resolvent tail along a potential -/

section Potential

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- If every nonzero entry `C i j` has `φ i ≤ φ j + 1`, then `(C^n) i j = 0` whenever
`φ j + n < φ i`. -/
theorem pow_eq_zero_of_potential (φ : E → ℕ) {C : Matrix E E ℝ}
    (hφ : ∀ i j, C i j ≠ 0 → φ i ≤ φ j + 1) :
    ∀ (n : ℕ) (i j : E), φ j + n < φ i → (C ^ n) i j = 0
  | 0, i, j, hlt => by
      have hne : i ≠ j := by rintro rfl; omega
      simp [hne]
  | n + 1, i, j, hlt => by
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : φ k + n < φ i
      · rw [pow_eq_zero_of_potential φ hφ n i k h1, zero_mul]
      · by_cases h2 : C k j = 0
        · rw [h2, mul_zero]
        · have := hφ k j h2
          omega

set_option maxHeartbeats 1000000 in
/-- **Resolvent tail along a potential.** -/
theorem resolvent_potential_tail_le (φ : E → ℕ) {C : Matrix E E ℝ} {ρ : ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hrow : ∀ i, ∑ j, C i j ≤ ρ)
    (hφ : ∀ i j, C i j ≠ 0 → φ i ≤ φ j + 1) (i : E) (d : ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j : E => φ j + d ≤ φ i),
      MathIR.YM.CanonicalStrongCouplingMixing.resolvent C i j ≤ ρ ^ d / (1 - ρ) := by
  set S : Finset E := Finset.univ.filter (fun j : E => φ j + d ≤ φ i)
  unfold MathIR.YM.CanonicalStrongCouplingMixing.resolvent
  rw [← Summable.tsum_finsetSum (fun j _ => summable_matPow_entry hC hρ0 hρ1 hrow i j)]
  have hzero : ∀ n < d, ∑ j ∈ S, (C ^ n) i j = 0 := by
    intro n hn
    refine Finset.sum_eq_zero fun j hj => ?_
    have hd : φ j + d ≤ φ i := (Finset.mem_filter.mp hj).2
    exact pow_eq_zero_of_potential φ hφ n i j (by omega)
  have hs_S : Summable (fun n : ℕ => ∑ j ∈ S, (C ^ n) i j) := by
    refine Summable.of_nonneg_of_le
      (fun n => Finset.sum_nonneg fun j _ => matPow_nonneg hC n i j)
      (fun n => le_trans (Finset.sum_le_univ_sum_of_nonneg (fun j => matPow_nonneg hC n i j))
        (matPow_row_sum_le hC hρ0 hrow n i))
      (summable_geometric_of_lt_one hρ0 hρ1)
  rw [← hs_S.sum_add_tsum_nat_add d]
  have hinit : ∑ n ∈ Finset.range d, ∑ j ∈ S, (C ^ n) i j = 0 :=
    Finset.sum_eq_zero fun n hn => hzero n (Finset.mem_range.mp hn)
  rw [hinit, zero_add]
  have hfun : (fun n : ℕ => ρ ^ (n + d)) = fun n => ρ ^ d * ρ ^ n := by
    funext n; rw [pow_add, mul_comm]
  have hs_shift : Summable (fun n : ℕ => ρ ^ (n + d)) := by
    rw [hfun]
    exact (summable_geometric_of_lt_one hρ0 hρ1).mul_left (ρ ^ d)
  calc
    ∑' n : ℕ, ∑ j ∈ S, (C ^ (n + d)) i j
        ≤ ∑' n : ℕ, ρ ^ (n + d) := by
          refine Summable.tsum_le_tsum ?_ ((summable_nat_add_iff d).mpr hs_S) hs_shift
          intro n
          exact le_trans (Finset.sum_le_univ_sum_of_nonneg (fun j => matPow_nonneg hC (n + d) i j))
            (matPow_row_sum_le hC hρ0 hrow (n + d) i)
    _ = ρ ^ d / (1 - ρ) := by
          rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]

end Potential

/-! ## Measure transport -/

/-- Restriction along an injection preserves product Haar measure. -/
theorem measurePreserving_comp_injective {A B : Type*} [Fintype A] [Fintype B]
    (π : A → B) (hπ : Function.Injective π) :
    MeasurePreserving (fun ω : B → SU2Mat => ω ∘ π) (productHaar B) (productHaar A) := by
  classical
  have hmeas : Measurable (fun ω : B → SU2Mat => ω ∘ π) :=
    measurable_pi_lambda _ fun a => measurable_pi_apply (π a)
  refine ⟨hmeas, ?_⟩
  unfold productHaar
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  set t : B → Set SU2Mat := fun b => {u | ∀ a, π a = b → u ∈ s a}
  have hpre : (fun ω : B → SU2Mat => ω ∘ π) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply, t, Set.mem_setOf_eq]
    constructor
    · rintro h b a rfl; exact h a
    · intro h a; exact h (π a) a rfl
  rw [hpre, Measure.pi_pi]
  symm
  refine Fintype.prod_of_injective π hπ _ _ ?_ ?_
  · intro b hb
    have : t b = Set.univ := by
      ext u
      simp only [t, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      intro a hab
      exact absurd ⟨a, hab⟩ hb
    rw [this, measure_univ]
  · intro a
    congr 1
    ext u
    simp only [t, Set.mem_setOf_eq]
    constructor
    · intro h a' ha'
      rw [hπ ha']; exact h
    · intro h; exact h a rfl

theorem integral_comp_of_measurePreserving {A B : Type*} [Fintype A] [Fintype B]
    {π : (B → SU2Mat) → (A → SU2Mat)} (hπ : MeasurePreserving π (productHaar B) (productHaar A))
    {G : (A → SU2Mat) → ℝ} (hG : Continuous G) :
    ∫ ω, G (π ω) ∂productHaar B = ∫ ω, G ω ∂productHaar A := by
  rw [← hπ.map_eq, integral_map hπ.measurable.aemeasurable hG.aestronglyMeasurable]

/-- Gibbs expectations transport along a measure-preserving map. -/
theorem fvGibbsExp_comp {A B : Type*} [Fintype A] [Fintype B]
    {π : (B → SU2Mat) → (A → SU2Mat)} (hπ : MeasurePreserving π (productHaar B) (productHaar A))
    {H F : (A → SU2Mat) → ℝ} (hH : Continuous H) (hF : Continuous F) :
    fvGibbsExp (H ∘ π) (F ∘ π) = fvGibbsExp H F := by
  have hZ : tiltZ (productHaar B) (H ∘ π) = tiltZ (productHaar A) H :=
    integral_comp_of_measurePreserving hπ (G := fun ω => Real.exp (H ω))
      (Real.continuous_exp.comp hH)
  unfold fvGibbsExp tiltExp tiltDensity
  rw [hZ]
  exact integral_comp_of_measurePreserving hπ
    (G := fun ω => F ω * (Real.exp (H ω) / tiltZ (productHaar A) H))
    (hF.mul ((Real.continuous_exp.comp hH).div_const _))

theorem fvGibbsZ_comp {A B : Type*} [Fintype A] [Fintype B]
    {π : (B → SU2Mat) → (A → SU2Mat)} (hπ : MeasurePreserving π (productHaar B) (productHaar A))
    {H : (A → SU2Mat) → ℝ} (hH : Continuous H) :
    fvGibbsZ (H ∘ π) = fvGibbsZ H :=
  integral_comp_of_measurePreserving hπ (G := fun ω => Real.exp (H ω))
    (Real.continuous_exp.comp hH)

/-- Linearity of a Gibbs expectation over a finite sum of continuous observables. -/
theorem fvGibbsExp_sum {E ι : Type*} [Fintype E] (s : Finset ι) {H : (E → SU2Mat) → ℝ}
    (hH : Continuous H) {F : ι → (E → SU2Mat) → ℝ} (hF : ∀ i, Continuous (F i)) :
    fvGibbsExp H (fun ω => ∑ i ∈ s, F i ω) = ∑ i ∈ s, fvGibbsExp H (F i) := by
  unfold fvGibbsExp tiltExp
  have hd : Continuous (tiltDensity (productHaar E) H) :=
    (Real.continuous_exp.comp hH).div_const _
  simp_rw [Finset.sum_mul]
  exact integral_finsetSum s fun i _ =>
    ((hF i).mul hd).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ## Translation invariance -/

/-- Translation of torus links by `y`. -/
def trl (N : ℕ) [NeZero N] (y : TorusSite N) (z : TorusLink N) : TorusLink N :=
  ⟨z.site + y, z.dir⟩

theorem trl_injective (N : ℕ) [NeZero N] (y : TorusSite N) : Function.Injective (trl N y) := by
  intro z z' h
  have h1 := congrArg TorusLink.site h
  have h2 := congrArg TorusLink.dir h
  simp only [trl] at h1 h2
  exact TorusLink.ext (add_right_cancel h1) h2

theorem term_trl (f : LocalObs4D) (N : ℕ) [NeZero N] (x y : TorusSite N)
    (ω : TorusLink N → SU2Mat) : term f N x (ω ∘ trl N y) = term f N (x + y) ω := by
  unfold term
  congr 1
  funext s
  simp only [torusLift_eq, Function.comp_apply, trl, tlink]
  congr 2
  funext μ
  simp only [Pi.add_apply]
  abel

theorem effAction_trl (f : LocalObs4D) (N : ℕ) [NeZero N] (y : TorusSite N)
    (ω : TorusLink N → SU2Mat) : effAction f N (ω ∘ trl N y) = effAction f N ω := by
  rw [effAction_eq_sum, effAction_eq_sum]
  simp_rw [term_trl]
  exact Fintype.sum_equiv (Equiv.addRight y) _ _ (fun x => rfl)

/-- **Translation invariance** of one-term means. -/
theorem fvGibbsExp_term_eq (g f : LocalObs4D) (N : ℕ) [NeZero N] (x c : TorusSite N) :
    fvGibbsExp (effAction g N) (term f N x) = fvGibbsExp (effAction g N) (term f N c) := by
  have hπ := measurePreserving_comp_injective (trl N (x - c)) (trl_injective N (x - c))
  have h := fvGibbsExp_comp hπ (continuous_effAction g N) (continuous_term f N c)
  have e1 : (effAction g N ∘ fun ω : TorusLink N → SU2Mat => ω ∘ trl N (x - c)) =
      effAction g N := by
    funext ω; exact effAction_trl g N _ ω
  have e2 : (term f N c ∘ fun ω : TorusLink N → SU2Mat => ω ∘ trl N (x - c)) = term f N x := by
    funext ω
    simp only [Function.comp_apply]
    rw [term_trl, add_sub_cancel]
  rw [e1, e2] at h
  exact h

theorem card_torusSite (N : ℕ) : Fintype.card (TorusSite N) = N ^ 4 := by
  simp [TorusSite]

/-- `E_g[effAction f N] = N^4 E_g[f(τ_c ·)]`. -/
theorem fvGibbsExp_effAction (g f : LocalObs4D) (N : ℕ) [NeZero N] (c : TorusSite N) :
    fvGibbsExp (effAction g N) (effAction f N) =
      (N : ℝ) ^ 4 * fvGibbsExp (effAction g N) (term f N c) := by
  have h := fvGibbsExp_sum Finset.univ (continuous_effAction g N)
    (F := fun x => term f N x) (fun x => continuous_term f N x)
  have hfun : (fun ω => ∑ x ∈ Finset.univ, term f N x ω) = effAction f N := rfl
  rw [hfun] at h
  rw [h]
  simp_rw [fvGibbsExp_term_eq g f N _ c]
  rw [Finset.sum_const, Finset.card_univ, card_torusSite, nsmul_eq_mul]
  push_cast; ring

/-! ## Scaling and the coupling derivative -/

/-- The scaled density `s·f`. -/
def smulObs (s : ℝ) (f : LocalObs4D) : LocalObs4D where
  supp := f.supp
  toFun ω := s * f.toFun ω
  depends_only ω ω' h := by rw [f.depends_only ω ω' h]
  continuous_restrict η := continuous_const.mul (f.continuous_restrict η)

theorem effAction_smulObs (s : ℝ) (f : LocalObs4D) (N : ℕ) [NeZero N]
    (ω : TorusLink N → SU2Mat) : effAction (smulObs s f) N ω = s * effAction f N ω := by
  simp only [effAction, smulObs, Finset.mul_sum]

theorem suppInBox_smulObs (s : ℝ) (f : LocalObs4D) (r : ℕ) (h : SuppInBox f r) :
    SuppInBox (smulObs s f) r := h

theorem linkOsc_smulObs_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (f : LocalObs4D) (e : Link4D) :
    linkOsc (smulObs s f) e ≤ linkOsc f e := by
  unfold linkOsc
  refine ciSup_le fun ω => ciSup_le fun u => ciSup_le fun v => ?_
  have h := abs_update_sub_le_linkOsc f ω e u v
  change |s * f.toFun _ - s * f.toFun _| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg hs0]
  unfold linkOsc at h
  nlinarith [abs_nonneg (f.toFun (Function.update ω e u) - f.toFun (Function.update ω e v))]

theorem dobrushinNorm_smulObs_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (f : LocalObs4D) :
    dobrushinNorm (smulObs s f) ≤ dobrushinNorm f := by
  unfold dobrushinNorm
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun e _ => linkOsc_smulObs_le hs0 hs1 f e) (Nat.cast_nonneg _)

/-- `d/ds log ∫ exp(s·A) = E_{s·A}[A]` for a continuous `A`. -/
theorem hasDerivAt_log_fvGibbsZ_smul {E : Type*} [Fintype E] {A : (E → SU2Mat) → ℝ}
    (hA : Continuous A) (s : ℝ) :
    HasDerivAt (fun t => Real.log (fvGibbsZ (fun ω => t * A ω)))
      (fvGibbsExp (fun ω => s * A ω) A) s := by
  have h := MathIR.YM.CompactLaplaceMoments.hasDerivAt_integral_weight_mul_exp
    (productHaar E) (fun _ => (1 : ℝ)) A continuous_const hA s
  have hZ : (fun b : ℝ => ∫ ω, (1 : ℝ) * Real.exp (b * A ω) ∂productHaar E) =
      fun b => fvGibbsZ (fun ω => b * A ω) := by
    funext b; simp [fvGibbsZ, tiltZ]
  rw [hZ] at h
  have hpos : 0 < fvGibbsZ (fun ω => s * A ω) := by
    obtain ⟨m, M, hM⟩ := continuous_exists_bounds (continuous_const.mul hA :
      Continuous fun ω => s * A ω)
    exact tiltZ_pos (productHaar E) (continuous_const.mul hA).aestronglyMeasurable
      (fun ω => (hM ω).1) (fun ω => (hM ω).2)
  have hl := h.log hpos.ne'
  convert hl using 1
  unfold fvGibbsExp tiltExp tiltDensity
  rw [← integral_div]
  congr 1
  funext ω
  simp only [fvGibbsZ]
  ring

theorem fvGibbsZ_zero_mul {E : Type*} [Fintype E] (A : (E → SU2Mat) → ℝ) :
    fvGibbsZ (fun ω => (0 : ℝ) * A ω) = 1 := by
  simp [fvGibbsZ, tiltZ]

end NovemberBridge.IRClaimGeneral

end

#print axioms NovemberBridge.IRClaimGeneral.abs_sub_le_sum_linkOsc
#print axioms NovemberBridge.IRClaimGeneral.heatBathTV_le_dobMat
#print axioms NovemberBridge.IRClaimGeneral.dobMat_row_sum_le
#print axioms NovemberBridge.IRClaimGeneral.resolvent_potential_tail_le
#print axioms NovemberBridge.IRClaimGeneral.measurePreserving_comp_injective
#print axioms NovemberBridge.IRClaimGeneral.fvGibbsExp_comp
#print axioms NovemberBridge.IRClaimGeneral.fvGibbsExp_effAction
#print axioms NovemberBridge.IRClaimGeneral.hasDerivAt_log_fvGibbsZ_smul
