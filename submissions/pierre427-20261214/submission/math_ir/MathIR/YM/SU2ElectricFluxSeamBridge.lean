/-
  MathIR/YM/SU2ElectricFluxSeamBridge.lean
  ----------------------------------------
  Electric-flux (temporal centre-twist) seam sectors: the time-direction holonomy treated as a
  background field (radio scope seq 3698).  (`leanprover/lean4:v4.32.0`, Mathlib.)

  Setting.  In temporal gauge the periodic Wilson torus keeps one seam gauge variable
  `g : S.Site → SU2` on the closing time step (`SU2PeriodicTemporalGaugeHaarPushforwardBridge`);
  integrating `g` projects onto gauge-invariant states.  Here the seam is closed with an extra
  CENTRE FLIP `flipOn F` (`BridgeOneSoftModes`) on a plaquette-even link set `F`:
    next slice at the seam = `gaugeAct g (flipOn F (U 0))`.
  For `spatialTorus3D L` and `F = centreSet i c` this is the 't Hooft twist in the time
  direction (the temporal plaquettes at the seam crossing the plane `x_i = c` change sign).

  Results (KERNEL-CHECKED, any `SpatialSlice S`, any `β`, any period `R ≥ 1`):
  * `interSliceKinetic_flipOn_right`: flipping one slice flips the sign of exactly the temporal
    plaquettes on `F`.
  * `fluxSeamKernelProduct_eq_exp_action`: for plaquette-even `F`, the cyclic kernel product
    with the flipped seam is `exp(β · fluxSeamAction)`, with the exact `1/2 + 1/2 = 1` spatial
    normalization (no `e^{cRL³}` offset).
  * `fluxSeam_seam_term_signed`: the seam temporal term of `fluxSeamAction` is the untwisted
    gauge-closed seam term with exactly the temporal plaquettes on `F` sign-flipped.
  * `fluxSeamTraceIntegral_eq_kernelIntegral`.
  * `fluxSeam_untwisted`, `fluxSeam_of_flip_trivial`: a trivial flip gives back the
    gauge-projected seam integral `seamGaugeProjectedCyclicTraceIntegral`.
  * On `spatialTorus3D L`, for a twist vector `k : Fin 3 → Bool`: `fluxSet k` (direction-`i` links
    leaving the plane `x_i = 0` for each `k i = true`) is plaquette-even (`fluxSet_plaqEven`);
    `twistedZ β R k := Z_{fluxSet k}(R)`; the electric-flux sector function
    `electricFluxZ β R e := 2⁻³ Σ_k χ_e(k) Z_k(R)` with `χ_e(k) = ∏_i (−1)^{e_i k_i}`; character sum
    `sum_fluxChar`; SECTOR DECOMPOSITION `sum_electricFluxZ`: `Σ_e Z_e(R) = Z(R)`, the untwisted
    gauge-projected periodic partition function (`twistedZ_zero`).

  classification: derived_lemma.  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - [Established downstream in `SU2ElectricFluxSectorBridge`, for `R ≥ 2`: the operator identity
    `Z_F(R) = Tr(P T Ω_F T^{R−1})`, `Z_e(R) = Tr(Π_e P T^R)` with `Π_e` an orthogonal projection
    (`electricFluxZ_eq_trace`), and `Z_e ≥ 0` (`electricFluxZ_nonneg`).]  Still not established:
    the trace form at `R = 1`, and positivity for odd `R` at `β < 0`.
  - [Discharged downstream.] That `Z_F` equals the all-links 4D Wilson integral with the
    twisted temporal plaquettes (the
    Haar pushforward bridge covers only the untwisted case; the twisted case should follow from
    the same pointwise pushforward but is not proved here).
    [Now proved downstream in `SU2ElectricFluxFull4DBridge`:
    `full4DTwistedWilsonPartition_eq_fluxSeamTraceIntegral` (`PlaqEven F`).]
  - Independence of `Z_k` from the choice of the twist plane (a centre-valued Haar-preserving
    change of variables): not proved here; discharged downstream for flat planes and any time
    step in `SU2ElectricFluxTwistStackBridge` (`twistedZ_eq_partitionAt`).
  - Note: the trivial electric sector `Z_{e=0} = 2⁻³ Σ_k Z_k` is a different object from the
    untwisted partition `Z = Z_{k=0}`; `sum_electricFluxZ` relates the sectors to `Z`.
  - Any bound on the twisted-to-untwisted ratio (electric flux free energy, confinement).
  - Anything in physical units or the continuum.
-/
import MathIR.YM.SU2PeriodicTemporalWindingClusterTraceBridge
import MathIR.YM.BridgeOneSoftModes

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PeriodicTemporalWindingClusterTrace
open MathIR.YM.BridgeOneSoftModes

namespace MathIR.YM.SU2ElectricFluxSeam

noncomputable section

local notation "zc" => su2NegOne

variable (S : SpatialSlice)

/-! ## The flipped seam -/

/-- Centre flips commute with spatial gauge transformations (the flip is central). -/
lemma gaugeAct_flipOn (F : S.Edge → Prop) [DecidablePred F] (g : GaugeGroup S)
    (U : SpatialConfig S) :
    gaugeAct S g (flipOn F U) = flipOn F (gaugeAct S g U) := by
  funext e
  unfold gaugeAct flipOn
  split_ifs
  · show g (S.src e) * (zc * U e) * (g (S.dst e))⁻¹ = zc * (g (S.src e) * U e * (g (S.dst e))⁻¹)
    rw [mul_negOne_mul, mul_assoc zc]
  · rfl

/-- Flipping only the second slice changes the sign of exactly the temporal plaquettes on `F`. -/
theorem interSliceKinetic_flipOn_right (F : S.Edge → Prop) [DecidablePred F]
    (U V : SpatialConfig S) :
    interSliceKinetic S U (flipOn F V) =
      ∑ e : S.Edge, (if F e then (-1 : ℝ) else 1) * halfReTr (U e * (V e)⁻¹) := by
  unfold interSliceKinetic
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold flipOn
  split_ifs
  · rw [inv_negOne_mul, mul_negOne_mul, halfReTr_su2NegOne_mul]; ring
  · ring

/-- Next slice on the periodic time circle with the seam closed by `g` AND the centre flip `F`. -/
def fluxNextSlice (F : S.Edge → Prop) [DecidablePred F] (R : ℕ) [NeZero R]
    (g : S.Site → SU2Mat) (U : Fin R → SpatialConfig S) (t : Fin R) : SpatialConfig S :=
  if t + 1 = 0 then gaugeAct S g (flipOn F (U 0)) else U (t + 1)

/-- Periodic action with the flipped seam. -/
def fluxSeamAction (F : S.Edge → Prop) [DecidablePred F] (R : ℕ) [NeZero R]
    (g : S.Site → SU2Mat) (U : Fin R → SpatialConfig S) : ℝ :=
  ∑ t : Fin R, (spatialWilsonAction S (U t) + interSliceKinetic S (U t) (fluxNextSlice S F R g U t))

/-- **Exact normalization of the flipped-seam cyclic kernel product** (plaquette-even `F`). -/
theorem fluxSeamKernelProduct_eq_exp_action (F : S.Edge → Prop) [DecidablePred F]
    (hF : PlaqEven S F) (β : ℝ) (R : ℕ) [NeZero R]
    (g : S.Site → SU2Mat) (U : Fin R → SpatialConfig S) :
    (∏ t : Fin R, wilsonTransferKernel S β (U t) (fluxNextSlice S F R g U t)) =
      Real.exp (β * fluxSeamAction S F R g U) := by
  have hfac : ∀ t : Fin R,
      wilsonTransferKernel S β (U t) (fluxNextSlice S F R g U t) =
        Real.exp ((β / 2) * spatialWilsonAction S (U t) +
          β * interSliceKinetic S (U t) (fluxNextSlice S F R g U t) +
          (β / 2) * spatialWilsonAction S (U (t + 1))) := by
    intro t
    unfold wilsonTransferKernel
    rw [← Real.exp_add, ← Real.exp_add]
    have hsp : spatialWilsonAction S (fluxNextSlice S F R g U t) =
        spatialWilsonAction S (U (t + 1)) := by
      unfold fluxNextSlice
      split_ifs with h
      · rw [h, spatialWilsonAction_gauge_invariant, spatialWilsonAction_flipOn F hF]
      · rfl
    rw [hsp]
  simp_rw [hfac]
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hshift : ∑ t : Fin R, (β / 2) * spatialWilsonAction S (U (t + 1)) =
      ∑ t : Fin R, (β / 2) * spatialWilsonAction S (U t) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin R))
      (fun t : Fin R => (β / 2) * spatialWilsonAction S (U t))
  rw [hshift]
  unfold fluxSeamAction
  rw [Finset.mul_sum]
  have hcombine :
      (∑ t : Fin R, (β / 2) * spatialWilsonAction S (U t)) +
        (∑ t : Fin R, (β / 2) * spatialWilsonAction S (U t)) =
      ∑ t : Fin R, β * spatialWilsonAction S (U t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  have hkin : ∑ t : Fin R, β * (spatialWilsonAction S (U t) +
        interSliceKinetic S (U t) (fluxNextSlice S F R g U t)) =
      (∑ t : Fin R, β * spatialWilsonAction S (U t)) +
        (∑ t : Fin R, β * interSliceKinetic S (U t) (fluxNextSlice S F R g U t)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  linarith

/-- The seam temporal term in signed form: the plaquettes on `F` carry sign `−1`. -/
theorem fluxSeam_seam_term_signed (F : S.Edge → Prop) [DecidablePred F]
    (g : S.Site → SU2Mat) (U V : SpatialConfig S) :
    interSliceKinetic S U (gaugeAct S g (flipOn F V)) =
      ∑ e : S.Edge, (if F e then (-1 : ℝ) else 1) * halfReTr (U e * ((gaugeAct S g V) e)⁻¹) := by
  rw [gaugeAct_flipOn, interSliceKinetic_flipOn_right]

/-- Flipped-seam cyclic kernel integral `Z_F(R)` (kernel form). -/
def fluxSeamTraceIntegral (F : S.Edge → Prop) [DecidablePred F] (β : ℝ) (R : ℕ) [NeZero R] : ℝ :=
  ∫ g : S.Site → SU2Mat,
    (∫ U : Fin R → SpatialConfig S,
      (∏ t : Fin R, wilsonTransferKernel S β (U t) (fluxNextSlice S F R g U t))
      ∂(periodicSliceHaar S R)) ∂(seamGaugeHaar S)

/-- Flipped-seam cyclic integral `Z_F(R)` (action form). -/
def fluxSeamKernelIntegral (F : S.Edge → Prop) [DecidablePred F] (β : ℝ) (R : ℕ) [NeZero R] :
    ℝ :=
  ∫ g : S.Site → SU2Mat,
    (∫ U : Fin R → SpatialConfig S, Real.exp (β * fluxSeamAction S F R g U)
      ∂(periodicSliceHaar S R)) ∂(seamGaugeHaar S)

theorem fluxSeamTraceIntegral_eq_kernelIntegral (F : S.Edge → Prop) [DecidablePred F]
    (hF : PlaqEven S F) (β : ℝ) (R : ℕ) [NeZero R] :
    fluxSeamTraceIntegral S F β R = fluxSeamKernelIntegral S F β R := by
  unfold fluxSeamTraceIntegral fluxSeamKernelIntegral
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  exact fluxSeamKernelProduct_eq_exp_action S F hF β R g U

/-- **Untwisted seam:** `F = ∅` gives back the gauge-projected seam integral. -/
theorem fluxSeam_untwisted (β : ℝ) (R : ℕ) [NeZero R] :
    fluxSeamTraceIntegral S (fun _ => False) β R = seamGaugeProjectedCyclicTraceIntegral S β R := by
  unfold fluxSeamTraceIntegral seamGaugeProjectedCyclicTraceIntegral
  have hflip : ∀ U : SpatialConfig S, flipOn (S := S) (fun _ => False) U = U := by
    intro U; funext e; simp [flipOn]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  refine Finset.prod_congr rfl fun t _ => ?_
  unfold fluxNextSlice seamNextSlice
  rw [hflip]

/-- Any flip that acts trivially gives back the gauge-projected seam integral. -/
theorem fluxSeam_of_flip_trivial (F : S.Edge → Prop) [DecidablePred F]
    (hF : ∀ U : SpatialConfig S, flipOn F U = U) (β : ℝ) (R : ℕ) [NeZero R] :
    fluxSeamTraceIntegral S F β R = seamGaugeProjectedCyclicTraceIntegral S β R := by
  unfold fluxSeamTraceIntegral seamGaugeProjectedCyclicTraceIntegral
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  refine Finset.prod_congr rfl fun t _ => ?_
  unfold fluxNextSlice seamNextSlice
  rw [hF]

/-! ## Electric-flux sectors on the periodic torus -/

section Torus

variable {L : ℕ} [NeZero L]

/-- Twist set for a twist vector `k`: the direction-`i` links leaving the plane `x_i = 0`, for
every direction `i` with `k i = true`. -/
def fluxSet (k : Fin 3 → Bool) (e : (spatialTorus3D L).Edge) : Prop :=
  k e.2 = true ∧ coord e.1 e.2 = 0

instance (k : Fin 3 → Bool) : DecidablePred (fluxSet (L := L) k) := fun e => by
  unfold fluxSet; infer_instance

theorem fluxSet_plaqEven (k : Fin 3 → Bool) : PlaqEven (spatialTorus3D L) (fluxSet k) := by
  intro p
  rcases p with ⟨⟨x, y, z⟩, d⟩
  fin_cases d <;> simp [fluxSet, coord, spatialTorus3D]

lemma flipOn_fluxSet_zero (U : SpatialConfig (spatialTorus3D L)) :
    flipOn (fluxSet (L := L) (fun _ => false)) U = U := by
  funext e; simp [flipOn, fluxSet]

/-- Electric-flux character `χ_e(k) = ∏_i (−1)^{e_i k_i}`. -/
def fluxChar (e k : Fin 3 → Bool) : ℝ := ∏ i, (if (e i && k i) = true then (-1 : ℝ) else 1)

/-- Twisted partition function `Z_k(R)` on `spatialTorus3D L` (kernel form). -/
def twistedZ (β : ℝ) (R : ℕ) [NeZero R] (k : Fin 3 → Bool) : ℝ :=
  fluxSeamTraceIntegral (spatialTorus3D L) (fluxSet k) β R

/-- Electric-flux sector partition function `Z_e(R) = 2⁻³ Σ_k χ_e(k) Z_k(R)`. -/
def electricFluxZ (β : ℝ) (R : ℕ) [NeZero R] (e : Fin 3 → Bool) : ℝ :=
  (1 / 8 : ℝ) * ∑ k : Fin 3 → Bool, fluxChar e k * twistedZ (L := L) β R k

lemma sum_fluxChar (k : Fin 3 → Bool) :
    ∑ e : Fin 3 → Bool, fluxChar e k = if k = (fun _ => false) then 8 else 0 := by
  unfold fluxChar
  rw [← Fintype.prod_sum (fun i (b : Bool) => if (b && k i) = true then (-1 : ℝ) else 1)]
  by_cases hk : k = fun _ => false
  · subst hk; simp; norm_num
  · rw [if_neg hk]
    obtain ⟨i, hi⟩ : ∃ i, k i = true := by
      by_contra h; push Not at h; exact hk (funext fun i => by simpa using h i)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

/-- **Sector decomposition:** the electric-flux sectors add up to the untwisted (gauge-projected)
periodic partition function, `Σ_e Z_e(R) = Z(R)`. -/
theorem sum_electricFluxZ (β : ℝ) (R : ℕ) [NeZero R] :
    ∑ e : Fin 3 → Bool, electricFluxZ (L := L) β R e =
      seamGaugeProjectedCyclicTraceIntegral (spatialTorus3D L) β R := by
  unfold electricFluxZ
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_fluxChar, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (fun _ : Fin 3 => false)]
  simp only [Finset.mem_univ, if_true]
  unfold twistedZ
  rw [fluxSeam_of_flip_trivial _ _ flipOn_fluxSet_zero]
  ring

/-- The twist-free sector function recovers the untwisted seam. -/
theorem twistedZ_zero (β : ℝ) (R : ℕ) [NeZero R] :
    twistedZ (L := L) β R (fun _ => false) =
      seamGaugeProjectedCyclicTraceIntegral (spatialTorus3D L) β R :=
  fluxSeam_of_flip_trivial _ _ flipOn_fluxSet_zero β R

end Torus

end

end MathIR.YM.SU2ElectricFluxSeam

#print axioms MathIR.YM.SU2ElectricFluxSeam.gaugeAct_flipOn
#print axioms MathIR.YM.SU2ElectricFluxSeam.fluxSeam_of_flip_trivial
#print axioms MathIR.YM.SU2ElectricFluxSeam.twistedZ_zero
#print axioms MathIR.YM.SU2ElectricFluxSeam.interSliceKinetic_flipOn_right
#print axioms MathIR.YM.SU2ElectricFluxSeam.fluxSeamKernelProduct_eq_exp_action
#print axioms MathIR.YM.SU2ElectricFluxSeam.fluxSeam_seam_term_signed
#print axioms MathIR.YM.SU2ElectricFluxSeam.fluxSeamTraceIntegral_eq_kernelIntegral
#print axioms MathIR.YM.SU2ElectricFluxSeam.fluxSeam_untwisted
#print axioms MathIR.YM.SU2ElectricFluxSeam.fluxSet_plaqEven
#print axioms MathIR.YM.SU2ElectricFluxSeam.sum_fluxChar
#print axioms MathIR.YM.SU2ElectricFluxSeam.sum_electricFluxZ
