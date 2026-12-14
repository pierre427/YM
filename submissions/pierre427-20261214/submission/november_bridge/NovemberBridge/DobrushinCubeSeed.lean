import NovemberBridge.WilsonMarkedTransfer
import MathIR.YM.SU2WilsonBoxPurity
import MathIR.YM.SU2CanonicalEvenTorusPlaquetteTail
import NovemberBridge.DobrushinCubeSeedNative
import MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap

/-! # The cube seed on the whole Dobrushin range

`physicalGap_of_cubeDeficit_sharp` (`SU2WilsonBoxPurity`) turns `cubeDeficit L β ≤ 1/200` into a
volume-uniform transfer-matrix gap `log 2/(aL)` on every spatial torus of side `l ≥ L`. Before
this file the seed was grounded only for `β ≤ 1/16000` (`dyadic_sharp_from_two`). Here it is
proved for every `0 ≤ β < artanh(1/18) = su2SharpDobrushinThreshold`.

Chain:
1. `partition_cube_eq_canonical`, `canonical_wilsonZ_eq`: for `m ≥ 2`,
   `partition (cube (2m)) β = exp(β · 6(2m)^4) · torusWilsonZ m β`. The cube partition uses the
   weight `exp(β Σ halfReTr)`, the native torus `exp(-β Σ (1 - halfTr))`; the measures are the same
   up to this constant (same links, plaquettes, orientation and product Haar).
2. `cubeDeficit_eq_native`: the constants cancel because `#P(4m) = 16 #P(2m)`, so
   `cubeDeficit (2m) β = 16 log Z_m - log Z_(2m)`.
3. `hasDerivAt_cubeDeficit`: `d/dβ cubeDeficit (2m) = 16 (2m)^4 Σ_o (P_m(o) - P_(2m)(o))`, with
   `P_N(o)` the native mean of one plaquette of orientation `o`.
4. `abs_deriv_cubeDeficit_le`: for `2n+2 < m`, `1 ≤ n`, the derivative is at most
   `1536 (2m)^4 ρ^(n-2)/(1-ρ)` (`DobrushinCubeSeedNative.abs_plaqMean_sub_le`).
5. `cubeDeficit_le_dobrushin`: integrating from `cubeDeficit (2m) 0 = 0`,
   `cubeDeficit (2m) β ≤ 1536 (2m)^4 ρ^(n-2)/(1-ρ) · β`.
6. `exists_cubeDeficit_lt`, `exists_cubeDeficit_le_seed`: with `n = k+2`, `m = 2k+7` the bound
   tends to zero, so some even `L ≥ 2` has `cubeDeficit L β ≤ 1/200`.
7. `physicalGap_of_dobrushin`: the composition with `physicalGap_of_cubeDeficit_sharp`.

scope: "exploratory_research". classification: formalization of known strong-coupling mathematics.
what_it_does_not_establish:
- Nothing for `β ≥ artanh(1/18)`; the side `L` grows as `β` approaches the threshold.
- No continuum statement: the gap `log 2/(aL)` is at fixed bare coupling with `L` fixed in lattice
  units, so it says nothing about an asymptotically free schedule (see `GroundedCubeSeedTarget`).
-/

set_option autoImplicit false
noncomputable section

namespace NovemberBridge.DobrushinCubeSeed

open MeasureTheory
open MathIR.YM.SU2WilsonBoxPurity
open MathIR.YM.SU24DTorusReflectionPositivityAndLargeField
  (Torus4D TorusLink TorusPlaq torusWilsonWeight torusWilsonZ torusWilsonExpect torusWilsonZ_pos)
open MathIR.YM.SU2CanonicalEvenTorusPlaquetteTail
open MathIR.YM.SU2PeriodicIntegerBoxGeometry (reducePlaq reduceSite)
open MathIR.YM.CanonicalStrongCouplingMixing (su2SharpDobrushinThreshold su2_sharp_dobrushin_contraction)
open NovemberBridge.DobrushinCubeSeedNative
open private measurePreserving_configEquiv weight_configEquiv from MathIR.YM.SU2CanonicalEvenTorusPlaquetteTail

/-- The cube partition is the canonical Wilson partition on the same torus. -/
theorem partition_cube_eq_canonical (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ) :
    partition (cube l.val) β = MathIR.YM.CanonicalSU2Wilson.wilsonZ l.val hl β := by
  letI : NeZero l.val := ⟨l.ne_zero⟩
  have h₂ : 2 ≤ l.val := by omega
  have hs (i : Fin 4) : 2 ≤ cube l.val i := h₂
  rw [partition, dif_pos hs]
  change MathIR.YM.SU2WilsonRectangularAllLinks.boxWilsonZ
    l.val l.val l.val l.val h₂ h₂ h₂ h₂ β = _
  unfold MathIR.YM.SU2WilsonRectangularAllLinks.boxWilsonZ
  rw [MathIR.YM.SU2WilsonRectangularAllLinks.box_partition_eq h₂ h₂ h₂ h₂,
    NovemberBridge.wilsonZ_eq_full4DPeriodicWilsonPartition l hl β]
  rfl

/-- Canonical and native even-torus partitions differ by the bare plaquette constant. -/
theorem canonical_wilsonZ_eq (m : ℕ) [NeZero (2*m)] (hL : 3 ≤ 2*m) (β : ℝ) :
    MathIR.YM.CanonicalSU2Wilson.wilsonZ (2*m) hL β =
      Real.exp (β * (Fintype.card (TorusPlaq m) : ℝ)) * torusWilsonZ m β := by
  have hmp := measurePreserving_configEquiv (m := m)
  have hZtorus : torusWilsonZ m β =
      Real.exp (-β * (Fintype.card (MathIR.YM.CanonicalSU2Wilson.Plaq (2*m)) : ℝ)) *
        MathIR.YM.CanonicalSU2Wilson.wilsonZ (2*m) hL β := by
    unfold torusWilsonZ
    rw [← hmp.integral_comp' (g := torusWilsonWeight m β)]
    simp_rw [weight_configEquiv hL β]
    rw [integral_const_mul]
    rfl
  have hc : Fintype.card (MathIR.YM.CanonicalSU2Wilson.Plaq (2*m)) = Fintype.card (TorusPlaq m) :=
    Fintype.card_congr (faceEquiv m)
  rw [hZtorus, hc, ← mul_assoc, ← Real.exp_add]
  simp

/-- `cubeDeficit` at even side `2m` in native coordinates: the bare plaquette constants cancel. -/
theorem cubeDeficit_eq_native (m : ℕ) [NeZero m] (hm : 2 ≤ m) (β : ℝ) :
    cubeDeficit (2*m) β = 16 * Real.log (torusWilsonZ m β) - Real.log (torusWilsonZ (2*m) β) := by
  have h3 : 3 ≤ 2*m := by omega
  have h3' : 3 ≤ 2*(2*m) := by omega
  have hp1 : partition (cube (2*m)) β =
      Real.exp (β * (Fintype.card (TorusPlaq m) : ℝ)) * torusWilsonZ m β := by
    have := partition_cube_eq_canonical ⟨2*m, by omega⟩ h3 β
    exact this.trans (canonical_wilsonZ_eq m h3 β)
  have hp2 : partition (cube (2*(2*m))) β =
      Real.exp (β * (Fintype.card (TorusPlaq (2*m)) : ℝ)) * torusWilsonZ (2*m) β := by
    have := partition_cube_eq_canonical ⟨2*(2*m), by omega⟩ h3' β
    exact this.trans (canonical_wilsonZ_eq (2*m) h3' β)
  change 16*Real.log (partition (cube (2*m)) β) - Real.log (partition (cube (2*(2*m))) β) = _
  rw [hp1, hp2, Real.log_mul (Real.exp_pos _).ne' (torusWilsonZ_pos _ _).ne',
    Real.log_mul (Real.exp_pos _).ne' (torusWilsonZ_pos _ _).ne', Real.log_exp, Real.log_exp,
    MathIR.YM.SU24DTorusReflectionPositivityAndLargeField.card_torusPlaq,
    MathIR.YM.SU24DTorusReflectionPositivityAndLargeField.card_torusPlaq]
  push_cast; ring

/-- Exact coupling derivative of the cube deficit: a sum over the six orientations of
finite-size differences of single-plaquette means. -/
theorem hasDerivAt_cubeDeficit (m n : ℕ) [NeZero m] (hm : 2 ≤ m) (β : ℝ) :
    HasDerivAt (cubeDeficit (2*m))
      (16 * ((2*m : ℕ) : ℝ)^4 * ∑ o : MathIR.YM.SU24DTorusReflectionPositivityAndLargeField.Orient4D,
        (plaqMean m β (reducePlaq m n (originPlaq o)) -
          plaqMean (2*m) β (reducePlaq (2*m) n (originPlaq o)))) β := by
  have hf : cubeDeficit (2*m) =
      fun b => 16 * Real.log (torusWilsonZ m b) - Real.log (torusWilsonZ (2*m) b) := by
    funext b; exact cubeDeficit_eq_native m hm b
  rw [hf]
  have h := ((hasDerivAt_log_torusWilsonZ m β).const_mul 16).sub (hasDerivAt_log_torusWilsonZ (2*m) β)
  refine h.congr_deriv ?_
  rw [expect_nativeAction_eq m β (reduceSite m n 0), expect_nativeAction_eq (2*m) β (reduceSite (2*m) n 0)]
  have e1 (o : _) : reducePlaq m n (originPlaq o) = (reduceSite m n 0, o) := rfl
  have e2 (o : _) : reducePlaq (2*m) n (originPlaq o) = (reduceSite (2*m) n 0, o) := rfl
  simp_rw [e1, e2, Finset.sum_sub_distrib]
  push_cast
  ring

/-- Uniform bound on the coupling derivative on `[0, β_*)`. -/
theorem abs_deriv_cubeDeficit_le {m n : ℕ} [NeZero m] (h : 2*n+2 < m) (hn : 1 ≤ n) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβlt : β < su2SharpDobrushinThreshold) :
    |16 * ((2*m : ℕ) : ℝ)^4 * ∑ o : MathIR.YM.SU24DTorusReflectionPositivityAndLargeField.Orient4D,
        (plaqMean m β (reducePlaq m n (originPlaq o)) -
          plaqMean (2*m) β (reducePlaq (2*m) n (originPlaq o)))| ≤
      1536 * ((2*m : ℕ) : ℝ)^4 * ((18 * Real.tanh β) ^ (n-1-1) / (1 - 18 * Real.tanh β)) := by
  have hb (o : MathIR.YM.SU24DTorusReflectionPositivityAndLargeField.Orient4D) :=
    abs_plaqMean_sub_le (N := m) (N' := 2*m) h (by omega) hn hβ0 hβlt o
  have hs := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum fun o _ => hb o)
  rw [Finset.sum_const, Finset.card_univ,
    MathIR.YM.SU24DTorusReflectionPositivityAndLargeField.card_orient4D, nsmul_eq_mul] at hs
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 16 * ((2*m : ℕ) : ℝ)^4)]
  have hp : (0:ℝ) ≤ 16 * ((2*m : ℕ) : ℝ)^4 := by positivity
  calc _ ≤ 16 * ((2*m : ℕ) : ℝ)^4 * ((6:ℕ) * (16 * ((18 * Real.tanh β) ^ (n-1-1) /
        (1 - 18 * Real.tanh β)))) := mul_le_mul_of_nonneg_left hs hp
    _ = _ := by push_cast; ring

theorem cubeDeficit_zero (m : ℕ) [NeZero m] (hm : 2 ≤ m) : cubeDeficit (2*m) 0 = 0 := by
  rw [cubeDeficit_eq_native m hm, torusWilsonZ_zero, torusWilsonZ_zero]; simp

/-- **Explicit strong-coupling cube seed.** For `0 ≤ β < artanh(1/18)`, `ρ = 18 tanh β`,
`1 ≤ n` and `2n+2 < m`,
`cubeDeficit (2m) β ≤ 1536 (2m)^4 ρ^(n-2)/(1-ρ) · β`. -/
theorem cubeDeficit_le_dobrushin {m n : ℕ} [NeZero m] (h : 2*n+2 < m) (hn : 1 ≤ n) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβlt : β < su2SharpDobrushinThreshold) :
    cubeDeficit (2*m) β ≤
      1536 * ((2*m : ℕ) : ℝ)^4 * ((18 * Real.tanh β) ^ (n-1-1) / (1 - 18 * Real.tanh β)) * β := by
  have hm : 2 ≤ m := by omega
  obtain ⟨hρ0, hρ1⟩ := su2_sharp_dobrushin_contraction hβ0 hβlt
  set C := 1536 * ((2*m : ℕ) : ℝ)^4 * ((18 * Real.tanh β) ^ (n-1-1) / (1 - 18 * Real.tanh β))
  have hderiv (t : ℝ) := hasDerivAt_cubeDeficit m n hm t
  have hbound : ∀ t ∈ Set.Ico 0 β, ‖16 * ((2*m : ℕ) : ℝ)^4 *
      ∑ o : MathIR.YM.SU24DTorusReflectionPositivityAndLargeField.Orient4D,
        (plaqMean m t (reducePlaq m n (originPlaq o)) -
          plaqMean (2*m) t (reducePlaq (2*m) n (originPlaq o)))‖ ≤ C := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have htlt : t < su2SharpDobrushinThreshold := ht.2.trans hβlt
    refine (abs_deriv_cubeDeficit_le h hn ht0 htlt).trans ?_
    obtain ⟨hσ0, hσ1⟩ := su2_sharp_dobrushin_contraction ht0 htlt
    have htanh : Real.tanh t ≤ Real.tanh β :=
      MathIR.YM.CanonicalStrongCouplingMixing.tanh_strictMono.monotone ht.2.le
    have hpow : (18 * Real.tanh t) ^ (n-1-1) ≤ (18 * Real.tanh β) ^ (n-1-1) :=
      pow_le_pow_left₀ hσ0 (by linarith) _
    have hden : (18 * Real.tanh t) ^ (n-1-1) / (1 - 18 * Real.tanh t) ≤
        (18 * Real.tanh β) ^ (n-1-1) / (1 - 18 * Real.tanh β) :=
      div_le_div₀ (pow_nonneg hρ0 _) hpow (by linarith) (by linarith)
    exact mul_le_mul_of_nonneg_left hden (by positivity)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ => (hderiv t).hasDerivWithinAt) hbound β ⟨hβ0, le_rfl⟩
  rw [cubeDeficit_zero m hm, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
  exact (le_abs_self _).trans hmvt

private theorem poly_le (k : ℕ) : ((2*(2*(k+2)+3) : ℕ) : ℝ)^4 ≤ 18^4 * ((k:ℝ)^4 + 1) := by
  push_cast
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num
  · have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have h1 : 2*(2*((k:ℝ)+2)+3) ≤ 18*k := by linarith
    calc (2*(2*((k:ℝ)+2)+3))^4 ≤ (18*k)^4 := pow_le_pow_left₀ (by positivity) h1 4
      _ ≤ _ := by nlinarith [pow_nonneg (by positivity : (0:ℝ) ≤ k) 4]

/-- **The cube deficit vanishes in the Dobrushin regime.** For every `0 ≤ β < artanh(1/18)` and
every `ε > 0` there is an even side `L ≥ 2` with `cubeDeficit L β < ε`. -/
theorem exists_cubeDeficit_lt {β : ℝ} (hβ0 : 0 ≤ β) (hβlt : β < su2SharpDobrushinThreshold)
    {ε : ℝ} (hε : 0 < ε) : ∃ L : ℕ, 2 ≤ L ∧ cubeDeficit L β < ε := by
  obtain ⟨hρ0, hρ1⟩ := su2_sharp_dobrushin_contraction hβ0 hβlt
  set ρ := 18 * Real.tanh β
  let K : ℝ := 1536 * 18^4 / (1 - ρ) * β
  have hK : 0 ≤ K := by
    have : 0 < 1 - ρ := by linarith
    positivity
  let B : ℕ → ℝ := fun k => 1536 * ((2*(2*(k+2)+3) : ℕ) : ℝ)^4 * (ρ ^ k / (1 - ρ)) * β
  have hB0 (k : ℕ) : 0 ≤ B k := by
    have : 0 < 1 - ρ := by linarith
    positivity
  have hBle (k : ℕ) : B k ≤ K * ((k:ℝ)^4 * ρ^k + ρ^k) := by
    have hq : 0 ≤ ρ ^ k / (1 - ρ) * β := by
      have : 0 < 1 - ρ := by linarith
      positivity
    calc B k = 1536 * ((2*(2*(k+2)+3) : ℕ) : ℝ)^4 * (ρ ^ k / (1 - ρ) * β) := by
            simp only [B]; ring
      _ ≤ 1536 * (18^4 * ((k:ℝ)^4 + 1)) * (ρ ^ k / (1 - ρ) * β) := by
            gcongr; exact poly_le k
      _ = _ := by simp only [K]; ring
  have hlim : Filter.Tendsto (fun k : ℕ => K * ((k:ℝ)^4 * ρ^k + ρ^k)) Filter.atTop (nhds 0) := by
    have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 (by rw [abs_of_nonneg hρ0]; exact hρ1)
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
    simpa using (h1.add h2).const_mul K
  have hBlim : Filter.Tendsto B Filter.atTop (nhds 0) := squeeze_zero hB0 hBle hlim
  obtain ⟨k, hk⟩ := (hBlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨2*(2*(k+2)+3), by omega, ?_⟩
  have hseed := cubeDeficit_le_dobrushin (m := 2*(k+2)+3) (n := k+2) (by omega) (by omega) hβ0 hβlt
  have hk2 : k + 2 - 1 - 1 = k := by omega
  rw [hk2] at hseed
  exact lt_of_le_of_lt hseed hk

/-- The sharp `1/200` seed of `physicalGap_of_cubeDeficit_sharp`, on the whole Dobrushin range. -/
theorem exists_cubeDeficit_le_seed {β : ℝ} (hβ0 : 0 ≤ β) (hβlt : β < su2SharpDobrushinThreshold) :
    ∃ L : ℕ, 2 ≤ L ∧ cubeDeficit L β ≤ 1/200 := by
  obtain ⟨L, hL, h⟩ := exists_cubeDeficit_lt hβ0 hβlt (by norm_num : (0:ℝ) < 1/200)
  exact ⟨L, hL, h.le⟩

open MathIR.YM.CanonicalTransferOperatorVacuum MathIR.YM.SU2PhysicalTransferEigenbasis
  MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward in
/-- **Volume-uniform transfer-matrix gap on the whole Dobrushin range.** For
`0 ≤ β < artanh(1/18)` there is a side `L ≥ 2` such that on every spatial torus of side `l ≥ L`,
for every lattice spacing `a > 0` and principal eigenpair, every excited physical energy is at
least `log 2 / (a L)` in physical units. `L` depends on `β` only. -/
theorem physicalGap_of_dobrushin {β : ℝ} (hβ0 : 0 ≤ β) (hβlt : β < su2SharpDobrushinThreshold) :
    ∃ L : ℕ, 2 ≤ L ∧ ∀ (l : ℕ) [NeZero l], L ≤ l → ∀ {a : ℝ}, 0 < a →
      ∀ V : PrincipalEigenpair (spatialTorus3D l) β,
        ∀ k : physPosIdx (spatialTorus3D l) hβ0, k ≠ physZeroIdx (spatialTorus3D l) hβ0 V →
          Real.log 2 / (a * L) ≤ physExcitationEnergy (spatialTorus3D l) hβ0 V k / a := by
  obtain ⟨L, hL, hseed⟩ := exists_cubeDeficit_le_seed hβ0 hβlt
  refine ⟨L, hL, fun l _ hl a ha V k hk => ?_⟩
  exact physicalGap_of_cubeDeficit_sharp hL hl hβ0 ha hseed V k hk


/-- The Dobrushin gap for the canonical Perron–Frobenius eigenpair, which exists for every
spatial torus and coupling. Same content as `physicalGap_of_dobrushin`, with the eigenpair
supplied explicitly rather than universally quantified. -/
theorem physicalGap_of_dobrushin_canonical {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : β < MathIR.YM.CanonicalStrongCouplingMixing.su2SharpDobrushinThreshold) :
    ∃ L : ℕ, 2 ≤ L ∧ ∀ (l : ℕ) [NeZero l], L ≤ l → ∀ {a : ℝ}, 0 < a →
      ∀ k : MathIR.YM.SU2PhysicalTransferEigenbasis.physPosIdx
          (MathIR.YM.CanonicalTransferOperatorVacuum.spatialTorus3D l) hβ0,
        k ≠ MathIR.YM.SU2PhysicalTransferEigenbasis.physZeroIdx
          (MathIR.YM.CanonicalTransferOperatorVacuum.spatialTorus3D l) hβ0
          (MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap.canonicalPrincipalEigenpair
            (MathIR.YM.CanonicalTransferOperatorVacuum.spatialTorus3D l) β) →
        Real.log 2 / (a * L) ≤
          MathIR.YM.SU2PhysicalTransferEigenbasis.physExcitationEnergy
            (MathIR.YM.CanonicalTransferOperatorVacuum.spatialTorus3D l) hβ0
            (MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap.canonicalPrincipalEigenpair
              (MathIR.YM.CanonicalTransferOperatorVacuum.spatialTorus3D l) β) k / a := by
  obtain ⟨L, hL, h⟩ := physicalGap_of_dobrushin hβ0 hβ
  exact ⟨L, hL, fun l _ hl a ha k hk => h l hl ha _ k hk⟩

end NovemberBridge.DobrushinCubeSeed

#print axioms NovemberBridge.DobrushinCubeSeed.partition_cube_eq_canonical
#print axioms NovemberBridge.DobrushinCubeSeed.canonical_wilsonZ_eq
#print axioms NovemberBridge.DobrushinCubeSeed.cubeDeficit_eq_native
#print axioms NovemberBridge.DobrushinCubeSeed.hasDerivAt_cubeDeficit
#print axioms NovemberBridge.DobrushinCubeSeed.cubeDeficit_le_dobrushin
#print axioms NovemberBridge.DobrushinCubeSeed.exists_cubeDeficit_lt
#print axioms NovemberBridge.DobrushinCubeSeed.exists_cubeDeficit_le_seed
#print axioms NovemberBridge.DobrushinCubeSeed.physicalGap_of_dobrushin
