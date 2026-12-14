import MathIR.YM.SU2HighIncomingPlaquetteEndpoint
import NovemberBridge.WilsonCylinderDefectPressure
import YangMills.VolumeLimit

/-!
# The local drop of the bare Wilson trace

An earlier two-cylinder pressure controls the fractional change of the
normalized trace under a small extension of the original time period. This
estimate uses the same spatial slice and bare coupling at all three periods.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonBareTemporalDecrement

open Filter
open scoped Topology
open ReflectedSlabTransferTrace WilsonMeshFirstThermalPressure
open WilsonTwoCylinderPressure WilsonCylinderDefectPressure
open MathIR.YM.SU2PeriodicPlaquetteConcentration
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2HighIncomingPlaquetteEndpoint (ratio_smoothing_le_periodDrop)

variable (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
local notation "Z" => normPartition l hβ

/-- The discrete fractional trace drop is bounded by the earlier logarithmic
trace chord times the length of the extension. -/
theorem normPartition_decrement_le_log_ratio {R T : ℕ} (hR : 2 ≤ R) (hRT : R < T)
    (d : ℕ) :
    1 - Z (T+d) / Z T ≤ ((d : ℝ) / ((T : ℝ)-R)) * Real.log (Z R / Z T) := by
  have hT : 2 ≤ T := hR.trans hRT.le
  have hRpos := zero_lt_one.trans_le (one_le_normPartition_at l hβ hR)
  have hTpos := zero_lt_one.trans_le (one_le_normPartition_at l hβ hT)
  have hUpos := zero_lt_one.trans_le
    (one_le_normPartition_at l hβ (R := T+d) (by omega))
  let a : ℝ := (T : ℝ)-R
  let b : ℝ := d
  have ha : 0 < a := sub_pos.mpr (by exact_mod_cast hRT)
  have hb : 0 ≤ b := Nat.cast_nonneg d
  have hab := add_pos_of_pos_of_nonneg ha hb
  have hw : b/(a+b) + a/(a+b) = 1 := by
    rw [← add_div, add_comm b a, div_self hab.ne']
  have hperiod : (R : ℝ)*(b/(a+b)) + ((T+d : ℕ) : ℝ)*(a/(a+b)) = T := by
    push_cast
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    apply (div_eq_iff hab.ne').mpr
    dsimp only [a, b]
    ring
  have hchord := normPartition_le_weighted_geometric l hβ hR hT (T := T+d)
    (by omega) (div_nonneg hb hab.le) (div_nonneg ha.le hab.le) hw hperiod
  have hlogs := Real.log_le_log hTpos hchord
  rw [Real.log_mul (Real.rpow_pos_of_pos hRpos _).ne'
      (Real.rpow_pos_of_pos hUpos _).ne', Real.log_rpow hRpos, Real.log_rpow hUpos,
    ← mul_div_right_comm, ← mul_div_right_comm, ← add_div,
    le_div_iff₀ hab] at hlogs
  have hslope : -(b/a * Real.log (Z R / Z T)) ≤ Real.log (Z (T+d) / Z T) := by
    rw [Real.log_div hRpos.ne' hTpos.ne', Real.log_div hUpos.ne' hTpos.ne']
    calc
      _ = -(b * (Real.log (Z R) - Real.log (Z T))) / a := by ring
      _ ≤ _ := (div_le_iff₀ ha).mpr (by linarith only [hlogs])
  have hexp := Real.exp_le_exp.mpr hslope
  rw [Real.exp_log (div_pos hUpos hTpos)] at hexp
  linarith [Real.add_one_le_exp (-(b/a * Real.log (Z R / Z T)))]

/-- The actual all-links pressure controls the local decrement. The
right-hand side contains a log pressure ratio and no ground eigenvalue. -/
theorem normPartition_decrement_le_log_cylinderRatio {R T : ℕ} [NeZero R] [NeZero T]
    (hR : 2 ≤ R) (hRT : R < T) (d : ℕ) :
    1 - Z (T+d) / Z T ≤
      ((d : ℝ) / ((T : ℝ)-R)) * Real.log (cylinderPartitionRatio l (β := β) R T) := by
  have hZr := zero_lt_one.trans_le (one_le_normPartition_at l hβ hR)
  have hZt := zero_lt_one.trans_le (one_le_normPartition_at l hβ (hR.trans hRT.le))
  have hcoef : 0 ≤ (d : ℝ) / ((T : ℝ)-R) :=
    div_nonneg (Nat.cast_nonneg d) (sub_nonneg.mpr (by exact_mod_cast hRT.le))
  exact (normPartition_decrement_le_log_ratio l hβ hR hRT d).trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hZr hZt)
      (normPartition_ratio_le_cylinderPartitionRatio l hβ hR hRT.le)) hcoef)

/-- The directly measured input is the signed integrated difference of
local plaquette defects on the two actual cylinders. -/
theorem normPartition_decrement_le_defectContrast {R T : ℕ} [NeZero R] [NeZero T]
    (hR : 2 ≤ R) (hRT : R < T) (d : ℕ) :
    letI : NeZero l.val := ⟨l.ne_zero⟩
    1 - Z (T+d) / Z T ≤ ((d : ℝ) / ((T : ℝ)-R)) *
      ((6 * ((R : ℝ) * (l.val : ℝ)^3)) *
        (∫ b in (0 : ℝ)..β, periodicMeanDefect l.val T b - periodicMeanDefect l.val R b)) := by
  have h := normPartition_decrement_le_log_cylinderRatio l hβ hR hRT d
  rw [cylinderPartitionRatio_eq_exp_defectContrast l R T, Real.log_exp] at h
  exact h

/-- A bound on log pressure per unit of removed physical time gives a
linear bound on the local trace drop in the extension's physical length. -/
theorem normPartition_decrement_le_of_pressureDensity
    {R T : ℕ} [NeZero R] [NeZero T] (hR : 2 ≤ R) (hRT : R < T)
    (d : ℕ) {a η : ℝ}
    (hpressure : Real.log (cylinderPartitionRatio l (β := β) R T) ≤
      η * (a * ((T : ℝ)-R))) :
    1 - Z (T+d) / Z T ≤ η * ((d : ℝ)*a) := by
  have hspan : 0 < (T : ℝ)-R := sub_pos.mpr (by exact_mod_cast hRT)
  refine (normPartition_decrement_le_log_cylinderRatio l hβ hR hRT d).trans ?_
  calc
    _ ≤ ((d : ℝ)/((T : ℝ)-R)) * (η * (a * ((T : ℝ)-R))) :=
      mul_le_mul_of_nonneg_left hpressure (div_nonneg (Nat.cast_nonneg d) hspan.le)
    _ = _ := by field_simp [hspan.ne']

/-- A bound on the earlier log pressure per unit physical time bounds
the trace drop over a prescribed physical lag, rounded up to a lattice step. -/
theorem normPartition_decrement_le_ceil_of_pressureDensity
    {R T : ℕ} [NeZero R] [NeZero T] (hR : 2 ≤ R) (hRT : R < T)
    {a u η : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (hη : 0 ≤ η)
    (hpressure : Real.log (cylinderPartitionRatio l (β := β) R T) ≤
      η * (a * ((T : ℝ)-R))) :
    1 - Z (T+⌈u/a⌉₊) / Z T ≤ η * (u+a) := by
  let d := ⌈u/a⌉₊
  have hround : (d : ℝ)*a ≤ u+a := by
    calc
      _ ≤ (u/a+1)*a := mul_le_mul_of_nonneg_right
        (Nat.ceil_lt_add_one (div_nonneg hu ha.le)).le ha.le
      _ = _ := by rw [add_mul, div_mul_cancel₀ _ ha.ne', one_mul]
  exact (normPartition_decrement_le_of_pressureDensity l hβ hR hRT d hpressure).trans
    (mul_le_mul_of_nonneg_left hround hη)

/-- The square of the one-direction trace decrement before averaging in
the normalized physical Gibbs trace. -/
def normPartitionQuadraticDrop (T d : ℕ) : ℝ :=
  (∑' i : physPosIdx (NovSpatialTorus l) hβ,
    normEig l hβ i ^ T * (1 - normEig l hβ i ^ d)^2) / Z T

theorem normPartitionQuadraticDrop_nonneg {T : ℕ} (hT : 2 ≤ T) (d : ℕ) :
    0 ≤ normPartitionQuadraticDrop l hβ T d := by
  apply div_nonneg
  · exact tsum_nonneg (fun i => mul_nonneg (pow_nonneg (normEig_pos l hβ i).le _) (sq_nonneg _))
  · exact zero_le_one.trans (one_le_normPartition_at l hβ hT)

/-- The square decrement is a normalized three-period trace contrast. -/
theorem normPartitionQuadraticDrop_eq_traceDifference {T : ℕ} (hT : 2 ≤ T) (d : ℕ) :
    normPartitionQuadraticDrop l hβ T d =
      1 - 2*(Z (T+d) / Z T) + Z (T+2*d) / Z T := by
  have hz := zero_lt_one.trans_le (one_le_normPartition_at l hβ hT)
  let x := normEig l hβ
  have h0 := summable_normEig_pow l hβ hT
  have h1 := summable_normEig_pow l hβ (R := T+d) (by omega)
  have h2 := summable_normEig_pow l hβ (R := T+2*d) (by omega)
  have hw (i : physPosIdx (NovSpatialTorus l) hβ) :
      x i ^ T * (1-x i^d)^2 = x i^T-2*x i^(T+d)+x i^(T+2*d) := by
    rw [pow_add (x i) T d, pow_add (x i) T (2*d),
      show 2*d = d+d by omega, pow_add (x i) d d]
    ring
  unfold normPartitionQuadraticDrop
  change (∑' i, x i ^ T * (1-x i^d)^2) / Z T = _
  simp_rw [hw]
  rw [(h0.sub (h1.mul_left 2)).tsum_add h2, h0.tsum_sub (h1.mul_left 2), tsum_mul_left]
  change (Z T - 2 * Z (T+d) + Z (T+2*d)) / Z T = _
  rw [add_div, sub_div, div_self hz.ne', mul_div_assoc]

private theorem squareDrop_smoothing {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    x ^ (2*k) * (1-x^d)^2 ≤ ((d : ℝ)/((k : ℝ)+1))^2 * (1-x^(2*k)) := by
  let c : ℝ := (d : ℝ)/((k : ℝ)+1)
  let v : ℝ := 1-x^(k+1)
  have hv₀ : 0 ≤ v := sub_nonneg.mpr (pow_le_one₀ hx hx₁)
  have hv₁ : v ≤ 1 := sub_le_self _ (pow_nonneg hx _)
  have hv₂ : v ≤ 1-x^(2*k) :=
    sub_le_sub_left (pow_le_pow_of_le_one hx hx₁ (by omega : k+1 ≤ 2*k)) _
  have hv_sq : v^2 ≤ v := by rw [pow_two]; exact mul_le_of_le_one_right hv₀ hv₁
  calc
    _ = (x^k*(1-x^d))^2 := by rw [Nat.mul_comm 2 k, pow_mul, mul_pow]
    _ ≤ (c*v)^2 := pow_le_pow_left₀
      (mul_nonneg (pow_nonneg hx _) (sub_nonneg.mpr (pow_le_one₀ hx hx₁)))
      (ratio_smoothing_le_periodDrop hx hx₁ k d) _
    _ = c^2*v^2 := by rw [mul_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hv_sq.trans hv₂) (sq_nonneg _)

/-- Shortening the trace by (2k) pays the squared decrement with a
quadratic stride factor and a relative trace excess. -/
theorem normPartitionQuadraticDrop_le_shorterTrace {T k : ℕ}
    (hk : 1 ≤ k) (hT : 2 ≤ T-2*k) (d : ℕ) :
    normPartitionQuadraticDrop l hβ T d ≤
      ((d : ℝ)/((k : ℝ)+1))^2 * (Z (T-2*k)/Z T - 1) := by
  have hz := zero_lt_one.trans_le (one_le_normPartition_at l hβ (by omega : 2 ≤ T))
  let x := normEig l hβ
  let c : ℝ := ((d : ℝ)/((k : ℝ)+1))^2
  let f (i : physPosIdx (NovSpatialTorus l) hβ) := x i ^ T*(1-x i^d)^2
  let g (i : physPosIdx (NovSpatialTorus l) hβ) := c*(x i^(T-2*k)-x i^T)
  have hfactor (i : physPosIdx (NovSpatialTorus l) hβ) :
      x i ^ T = x i ^ (T-2*k) * x i ^ (2*k) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : 2*k ≤ T)]
  have hfg (i) : f i ≤ g i := by
    have hx := (normEig_pos l hβ i).le
    have hle := squareDrop_smoothing hx (normEig_le_one l hβ i) hk d
    dsimp only [f, g]
    rw [hfactor]
    calc
      _ = x i ^ (T-2*k) * (x i ^ (2*k)*(1-x i^d)^2) := by ring
      _ ≤ x i ^ (T-2*k) * (c*(1-x i^(2*k))) :=
        mul_le_mul_of_nonneg_left hle (pow_nonneg hx _)
      _ = _ := by ring
  have hshort := summable_normEig_pow l hβ hT
  have hlong := summable_normEig_pow l hβ (R := T) (by omega)
  have hg : Summable g := (hshort.sub hlong).mul_left c
  have hf := hg.of_nonneg_of_le (fun i =>
    mul_nonneg (pow_nonneg (normEig_pos l hβ i).le _) (sq_nonneg _)) hfg
  have hsum := div_le_div_of_nonneg_right (hf.tsum_le_tsum hfg hg) hz.le
  change normPartitionQuadraticDrop l hβ T d ≤ (∑' i, c*(x i^(T-2*k)-x i^T))/Z T at hsum
  rw [tsum_mul_left, hshort.tsum_sub hlong] at hsum
  change _ ≤ c*(Z (T-2*k)-Z T)/Z T at hsum
  rw [mul_div_assoc, sub_div, div_self hz.ne'] at hsum
  exact hsum

/-- An upper pressure density on a fixed earlier cylinder controls the
square decrement by the square of the physical stride. The smoothing
buffer can have any size between the two given physical margins. -/
theorem normPartitionQuadraticDrop_le_of_pressureDensity {R T k : ℕ} [NeZero R] [NeZero T]
    (hR : 2 ≤ R) (hk : 1 ≤ k) (hfit : R+2*k ≤ T) (d : ℕ)
    {a η δ B : ℝ} (ha : 0 < a) (hη : 0 ≤ η) (hδ : 0 < δ)
    (hmin : δ ≤ a*((k : ℝ)+1)) (hmax : a*(2*(k : ℝ)) ≤ B)
    (hpressure : Real.log (cylinderPartitionRatio l (β := β) R T) ≤
      η * (a * ((T : ℝ)-R))) :
    normPartitionQuadraticDrop l hβ T d ≤
      ((a*(d : ℝ))/δ)^2 * (Real.exp (η*B)-1) := by
  have hRT : R < T := by omega
  have hshort : R ≤ T-2*k := by omega
  have hT : 2 ≤ T := by omega
  have hTpos := zero_lt_one.trans_le (one_le_normPartition_at l hβ hT)
  have hRpos := zero_lt_one.trans_le (one_le_normPartition_at l hβ hR)
  have hgap : 0 < (T : ℝ)-R := sub_pos.mpr (by exact_mod_cast hRT)
  have hlog := (Real.log_le_log (div_pos hRpos hTpos)
    (normPartition_ratio_le_cylinderPartitionRatio l hβ hR hRT.le)).trans hpressure
  have hr := (Real.log_le_iff_le_exp (div_pos hRpos hTpos)).mp hlog
  let u : ℝ := ((T : ℝ)-((T-2*k : ℕ) : ℝ))/((T : ℝ)-R)
  have hcast : (T : ℝ)-((T-2*k : ℕ) : ℝ) = 2*(k : ℝ) := by
    rw [Nat.cast_sub (by omega : 2*k ≤ T)]
    push_cast
    ring
  have hu : 0 ≤ u := by dsimp only [u]; rw [hcast]; positivity
  have hpow : (Real.exp (η*(a*((T : ℝ)-R))))^u = Real.exp (η*(a*(2*(k : ℝ)))) := by
    rw [← Real.exp_mul]
    congr 1
    dsimp only [u]
    rw [hcast]
    field_simp [hgap.ne']
  have hratio : Z (T-2*k)/Z T ≤ Real.exp (η*B) := calc
    _ ≤ (Z R/Z T)^u := normPartition_ratio_le_earlier_chord l hβ hR hshort (by omega) hRT
    _ ≤ (Real.exp (η*(a*((T : ℝ)-R))))^u :=
      Real.rpow_le_rpow (div_pos hRpos hTpos).le hr hu
    _ = Real.exp (η*(a*(2*(k : ℝ)))) := hpow
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmax hη)
  have hratio₀ : 0 ≤ Z (T-2*k)/Z T-1 :=
    sub_nonneg.mpr ((le_div_iff₀ hTpos).mpr (by
      simpa using normPartition_antitone l hβ (hR.trans hshort) (by omega : T-2*k ≤ T)))
  have hcoeff : (d : ℝ)/((k : ℝ)+1) ≤ a*(d : ℝ)/δ := by
    have h := mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg (α := ℝ) d)
    apply (div_le_div_iff₀ (by positivity) hδ).mpr
    nlinarith only [h]
  exact (normPartitionQuadraticDrop_le_shorterTrace l hβ hk (hR.trans hshort) d).trans
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hcoeff 2)
      (sub_le_sub_right hratio 1) hratio₀ (sq_nonneg _))

open YangMills

/-- The earlier measured bare log pressure is sublinear in the removed
physical time on one fixed selector of earlier periods. -/
def EarlierLogPressureSublinear {g : GaugeGroup} (run : Wilson.Construction g)
    {periods : ℕ → ℕ} (hp : StrictMono periods) (R : ℕ → ℕ → ℕ+) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ᶠ N in atTop,
    let p := periods ((run.refine periods hp).indices j)
    let L := run.family.period p * run.family.denominator N
    let r := R j N
    letI : NeZero r.val := ⟨r.ne_zero⟩
    letI : NeZero L.val := ⟨L.ne_zero⟩
    2 ≤ r.val ∧ r.val < L.val ∧
    Real.log (cylinderPartitionRatio L (β := run.family.beta N p) r.val L.val) ≤
      η * (run.family.mesh N * ((L.val : ℝ)-r.val))

/-- On the literal matched cutoffs, sublinear earlier log pressure in the
removed physical time suffices for every fixed-lag local bare trace drop.
The assumption is taken in the period-outer, mesh-inner order. -/
theorem eventually_matched_normPartition_decrement_lt
    {g : GaugeGroup} (run : Wilson.Construction g)
    {periods : ℕ → ℕ} (hp : StrictMono periods)
    (R : ℕ → ℕ → ℕ+) {u : ℝ} (hu : 0 ≤ u)
    (hpressure : EarlierLogPressureSublinear run hp R) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      let p := periods ((run.refine periods hp).indices j)
      let L := run.family.period p * run.family.denominator N
      let d := ⌈u/run.family.mesh N⌉₊
      ∀ hβ : 0 ≤ run.family.beta N p,
        1 - normPartition L hβ (L.val+d) / normPartition L hβ L.val < ε := by
  intro ε hε
  let η := ε/(2*(u+1))
  have hη : 0 < η := by dsimp only [η]; positivity
  filter_upwards [hpressure η hη] with j hj
  filter_upwards [hj] with N hN
  intro p L d hβ
  let r := R j N
  letI : NeZero r.val := ⟨r.ne_zero⟩
  letI : NeZero L.val := ⟨L.ne_zero⟩
  have hden : (1 : ℝ) ≤ (run.family.denominator N).val := by
    exact_mod_cast (run.family.denominator N).pos
  have ha : 0 < run.family.mesh N := by
    unfold WilsonFamily.mesh
    positivity
  have ha₁ : run.family.mesh N ≤ 1 :=
    inv_le_one_of_one_le₀ hden
  refine (normPartition_decrement_le_ceil_of_pressureDensity L hβ
    hN.1 hN.2.1 ha hu hη.le hN.2.2).trans_lt ?_
  calc
    _ ≤ η * (u+1) := mul_le_mul_of_nonneg_left (add_le_add_right ha₁ u) hη.le
    _ = ε/2 := by dsimp only [η]; field_simp
    _ < ε := by linarith

/-- If the reference cylinder removes a fixed positive physical time
and its log pressure density vanishes, the root-mean-square bare trace
drop has an arbitrarily small coefficient times every physical stride
on the matched cutoffs. -/
theorem eventually_matched_normPartition_sqrt_quadraticDrop_le
    {g : GaugeGroup} (run : Wilson.Construction g)
    {periods : ℕ → ℕ} (hp : StrictMono periods) (R : ℕ → ℕ → ℕ+)
    (hpressure : EarlierLogPressureSublinear run hp R)
    {B : ℝ} (hB : 0 < B)
    (hbuffer : ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      let p := periods ((run.refine periods hp).indices j)
      let L := run.family.period p * run.family.denominator N
      B ≤ run.family.mesh N * ((L.val : ℝ)-(R j N).val)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      let p := periods ((run.refine periods hp).indices j)
      let L := run.family.period p * run.family.denominator N
      ∀ (hβ : 0 ≤ run.family.beta N p) (d : ℕ),
        Real.sqrt (normPartitionQuadraticDrop L hβ L.val d) ≤
          ε * (run.family.mesh N*(d : ℝ)) := by
  intro ε hε
  let δ := B/4
  let η := Real.log (1+(ε*δ)^2)/B
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hεδ : 0 < ε*δ := mul_pos hε hδ
  have hη : 0 < η := div_pos (Real.log_pos (by nlinarith [sq_pos_of_pos hεδ])) hB
  have hexp : Real.exp (η*B)-1 = (ε*δ)^2 := by
    dsimp only [η]
    rw [div_mul_cancel₀ _ hB.ne', Real.exp_log (by positivity)]
    ring
  have hMesh : Tendsto run.family.mesh atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
      run.family.denominatorStrict.tendsto_atTop)
  filter_upwards [hpressure η hη, hbuffer] with j hj hjbuf
  filter_upwards [hj, hjbuf, hMesh.eventually_lt_const hδ] with N hN hNbuf hNmesh
  intro p L hβ d
  let r := R j N
  let a := run.family.mesh N
  let k := ⌈δ/a⌉₊
  letI : NeZero r.val := ⟨r.ne_zero⟩
  letI : NeZero L.val := ⟨L.ne_zero⟩
  have ha : 0 < a := by dsimp only [a, WilsonFamily.mesh]; positivity
  have hka : δ ≤ (k : ℝ)*a := (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have hk : 1 ≤ k := by
    by_contra! hz
    have hzero : k = 0 := by omega
    rw [hzero, Nat.cast_zero, zero_mul] at hka
    exact hδ.not_ge hka
  have hkaMax : (k : ℝ)*a ≤ δ+a := by
    have h := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (div_nonneg hδ.le ha.le)).le ha.le
    rw [add_mul, div_mul_cancel₀ _ ha.ne', one_mul] at h
    exact h
  have hmin : δ ≤ a*((k : ℝ)+1) := by
    linarith only [hka, ha]
  have hNmesh' : a ≤ δ := hNmesh.le
  have hmax : a*(2*(k : ℝ)) ≤ B := by
    dsimp only [δ] at hkaMax hNmesh'
    linarith only [hkaMax, hNmesh']
  have hfit : r.val+2*k ≤ L.val := by
    have hsum : a*(r.val+2*(k : ℝ)) ≤ a*(L.val : ℝ) := by
      change B ≤ a*((L.val : ℝ)-(r.val : ℝ)) at hNbuf
      linarith only [hmax, hNbuf]
    have hReal := le_of_mul_le_mul_left hsum ha
    exact_mod_cast hReal
  have hb := normPartitionQuadraticDrop_le_of_pressureDensity L hβ hN.1 hk hfit d
    ha hη.le hδ hmin hmax hN.2.2
  rw [hexp, ← mul_pow] at hb
  have hprod : 0 ≤ a*(d : ℝ)/δ*(ε*δ) := by positivity
  refine (Real.sqrt_le_sqrt hb).trans_eq ?_
  rw [Real.sqrt_sq hprod]
  field_simp [hδ.ne']
  dsimp only [a]
  ring

#print axioms normPartitionQuadraticDrop_eq_traceDifference
#print axioms normPartitionQuadraticDrop_le_of_pressureDensity
#print axioms eventually_matched_normPartition_sqrt_quadraticDrop_le
#print axioms normPartition_decrement_le_log_ratio
#print axioms normPartition_decrement_le_defectContrast
#print axioms eventually_matched_normPartition_decrement_lt

private theorem log_cylinderRatio_eq_log_norm (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {Q R : ℕ}
    [NeZero Q] [NeZero R] (hQ : 2 ≤ Q) (hR : 2 ≤ R) :
    Real.log (cylinderPartitionRatio l (β := β) Q R) =
      Real.log (normPartition l hβ Q) - (Q : ℝ) / R * Real.log (normPartition l hβ R) := by
  have hp := zero_lt_one.trans_le (one_le_normPartition_at l hβ hQ)
  have hr := zero_lt_one.trans_le (one_le_normPartition_at l hβ hR)
  rw [cylinderPartitionRatio_eq_normPartition_ratio l hβ hQ hR]
  change Real.log ((normPartition l hβ Q / normPartition l hβ R) *
    (normPartition l hβ R)^(1-((Q : ℝ)/R))) = _
  rw [Real.log_mul (div_pos hp hr).ne' (Real.rpow_pos_of_pos hr _).ne',
    Real.log_div hp.ne' hr.ne', Real.log_rpow hr]
  ring


/-- An earlier signed Wilson pressure chord pays for the later bare trace
loss. A replica at the intermediate period subtracts a proved part of
its normalized entropy before taking the physical secant. -/
theorem log_normPartition_ratio_le_replicaSubtracted_earlier_chord
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {Q U R : ℕ}
    [NeZero Q] [NeZero U] [NeZero (2*U)]
    (hQ : 2 ≤ Q) (hQU : Q < U) (hUR : U ≤ R) :
    Real.log (normPartition l hβ U / normPartition l hβ R) ≤
      (((R : ℝ)-U) / ((U : ℝ)-Q)) *
        (Real.log (cylinderPartitionRatio l (β := β) Q U) -
          (((U : ℝ)-Q) / U) *
            Real.log (cylinderPartitionRatio l (β := β) U (2*U))) := by
  let z := normPartition l hβ
  let a := (U : ℝ)-Q
  let b := (R : ℝ)-U
  have ha : 0 < a := sub_pos.mpr (by exact_mod_cast hQU)
  have hb : 0 ≤ b := sub_nonneg.mpr (by exact_mod_cast hUR)
  have hab : 0 < a+b := add_pos_of_pos_of_nonneg ha hb
  have hU : 2 ≤ U := hQ.trans hQU.le
  have hR : 2 ≤ R := hU.trans hUR
  have hQp := zero_lt_one.trans_le (one_le_normPartition_at l hβ hQ)
  have hUp := zero_lt_one.trans_le (one_le_normPartition_at l hβ hU)
  have hRp := zero_lt_one.trans_le (one_le_normPartition_at l hβ hR)
  have hun : 0 < (U : ℝ) := by positivity
  have hweights : b/(a+b)+a/(a+b)=1 := by
    rw [← add_div, add_comm, div_self hab.ne']
  have hperiod : (Q : ℝ)*(b/(a+b)) + (R : ℝ)*(a/(a+b)) = U := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hab.ne']
    dsimp [a,b]
    ring
  have hZ := normPartition_le_weighted_geometric l hβ hQ hU hR
    (div_nonneg hb hab.le) (div_nonneg ha.le hab.le) hweights hperiod
  have hs := Real.log_le_log hUp hZ
  rw [Real.log_mul (Real.rpow_pos_of_pos hQp _).ne' (Real.rpow_pos_of_pos hRp _).ne',
    Real.log_rpow hQp, Real.log_rpow hRp, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← add_div, le_div_iff₀ hab] at hs
  have hsec : Real.log (z U) - Real.log (z R) ≤
      (b/a) * (Real.log (z Q) - Real.log (z U)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith only [hs]
  have hrep := log_cylinderRatio_eq_log_norm l hβ (Q := U) (R := 2*U) hU (by omega)
  have hhalf : (U : ℝ) / ((2*U : ℕ) : ℝ) = 1/2 := by
    push_cast
    field_simp [hun.ne']
  rw [hhalf] at hrep
  have hrep_le : Real.log (cylinderPartitionRatio l (β := β) U (2*U)) ≤ Real.log (z U) :=
    hrep.trans_le (sub_le_self _ (mul_nonneg (by norm_num)
      (Real.log_nonneg (one_le_normPartition_at l hβ (R := 2*U) (by omega)))))
  have hsign : Real.log (z Q) - Real.log (z U) ≤
      Real.log (cylinderPartitionRatio l (β := β) Q U) -
        (a/(U : ℝ))*Real.log (cylinderPartitionRatio l (β := β) U (2*U)) := by
    rw [log_cylinderRatio_eq_log_norm l hβ hQ hU]
    have hcoef : (Q : ℝ)/(U : ℝ) + a/(U : ℝ) = 1 := by
      rw [← add_div, ← div_self hun.ne']
      congr 1
      dsimp [a]
      ring
    calc
      _ = Real.log (z Q) - (Q : ℝ)/U * Real.log (z U) -
          (a/(U : ℝ))*Real.log (z U) := by
        rw [sub_sub, ← add_mul, hcoef, one_mul]
      _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left hrep_le
        (div_nonneg ha.le hun.le)) _
  rw [Real.log_div hUp.ne' hRp.ne']
  exact hsec.trans (mul_le_mul_of_nonneg_left hsign (div_nonneg hb ha.le))

#print axioms log_normPartition_ratio_le_replicaSubtracted_earlier_chord

private theorem log_normPartition_slope_step (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {Q R : ℕ}
    (hQ : 2 ≤ Q) (hQR : Q < R) :
    ((R : ℝ) - Q) * (Real.log (normPartition l hβ R) -
      Real.log (normPartition l hβ (R+1))) ≤
      Real.log (normPartition l hβ Q) - Real.log (normPartition l hβ R) := by
  let a := (R : ℝ) - Q
  have ha : 0 < a := sub_pos.mpr (by exact_mod_cast hQR)
  have hab : 0 < a + 1 := by positivity
  have hw : 1 / (a+1) + a / (a+1) = 1 := by rw [← add_div, add_comm, div_self hab.ne']
  have hperiod : (Q : ℝ)*(1/(a+1)) + ((R+1 : ℕ) : ℝ)*(a/(a+1)) = R := by
    push_cast
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    apply (div_eq_iff hab.ne').mpr
    dsimp only [a]
    ring
  have hR : 2 ≤ R := hQ.trans hQR.le
  have hQpos := zero_lt_one.trans_le (one_le_normPartition_at l hβ hQ)
  have hRpos := zero_lt_one.trans_le (one_le_normPartition_at l hβ hR)
  have hUpos := zero_lt_one.trans_le (one_le_normPartition_at l hβ (R := R+1) (by omega))
  have h := normPartition_le_weighted_geometric l hβ hQ hR (T := R+1) (by omega)
    (div_nonneg zero_le_one hab.le) (div_nonneg ha.le hab.le) hw hperiod
  have hlogs := Real.log_le_log hRpos h
  rw [Real.log_mul (Real.rpow_pos_of_pos hQpos _).ne' (Real.rpow_pos_of_pos hUpos _).ne',
    Real.log_rpow hQpos, Real.log_rpow hUpos,
    ← mul_div_right_comm, ← mul_div_right_comm, ← add_div,
    le_div_iff₀ hab] at hlogs
  change a * (Real.log (normPartition l hβ R) - Real.log (normPartition l hβ (R+1))) ≤ _
  linarith only [hlogs]

/-- A signed pressure chord ending at the target period bounds its adjacent
signed pressure with the exact secant factor, keeping spatial side and coupling fixed. -/
theorem signedAdjacentPressure_le_earlier_chord (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    {Q R : ℕ} [NeZero Q] [NeZero R] [NeZero (R+1)] (hQ : 2 ≤ Q) (hQR : Q < R) :
    ((R+1 : ℕ) : ℝ) * Real.log (cylinderPartitionRatio l (β := β) R (R+1)) ≤
      ((R : ℝ) / ((R : ℝ)-Q)) * Real.log (cylinderPartitionRatio l (β := β) Q R) := by
  have hR : 2 ≤ R := hQ.trans hQR.le
  rw [log_cylinderRatio_eq_log_norm l hβ hR (by omega), log_cylinderRatio_eq_log_norm l hβ hQ hR]
  have h := log_normPartition_slope_step l hβ hQ hQR
  have hRQ : 0 < (R : ℝ)-Q := sub_pos.mpr (by exact_mod_cast hQR)
  have hR1 : (((R+1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hR0 : (R : ℝ) ≠ 0 := by positivity
  have hscalar := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg R : (0 : ℝ) ≤ R)
  let z := fun i : ℕ => Real.log (normPartition l hβ i)
  change ((R+1 : ℕ) : ℝ) * (z R - (R : ℝ) / (R+1 : ℕ) * z (R+1)) ≤
    ((R : ℝ) / ((R : ℝ)-Q)) * (z Q - (Q : ℝ) / R * z R)
  have hleft : ((R+1 : ℕ) : ℝ) * (z R - (R : ℝ) / (R+1 : ℕ) * z (R+1)) =
      ((R+1 : ℕ) : ℝ) * z R - (R : ℝ) * z (R+1) := by
    have hcoef : ((R+1 : ℕ) : ℝ) * ((R : ℝ) / (R+1 : ℕ)) = (R : ℝ) := by
      rw [mul_comm, div_mul_cancel₀ _ hR1]
    rw [mul_sub, ← mul_assoc, hcoef]
  have hright : (R : ℝ) * (z Q - (Q : ℝ) / R * z R) =
      (R : ℝ) * z Q - (Q : ℝ) * z R := by
    have hcoef : (R : ℝ) * ((Q : ℝ) / R) = (Q : ℝ) := by
      rw [mul_comm, div_mul_cancel₀ _ hR0]
    rw [mul_sub, ← mul_assoc, hcoef]
  rw [hleft, div_mul_eq_mul_div, hright, le_div_iff₀ hRQ]
  change (R : ℝ) * (((R : ℝ)-Q) * (z R - z (R+1))) ≤
    (R : ℝ) * (z Q - z R) at hscalar
  push_cast
  nlinarith only [hscalar]

/-- The signed adjacent pressure decreases with the period at fixed spatial side and coupling. -/
theorem signedAdjacentPressure_succ_le (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    {R : ℕ} [NeZero R] [NeZero (R+1)] [NeZero (R+2)] (hR : 2 ≤ R) :
    ((R+2 : ℕ) : ℝ) * Real.log (cylinderPartitionRatio l (β := β) (R+1) (R+2)) ≤
      ((R+1 : ℕ) : ℝ) * Real.log (cylinderPartitionRatio l (β := β) R (R+1)) := by
  have h := signedAdjacentPressure_le_earlier_chord l hβ (Q := R) (R := R+1) hR (by omega)
  have hscale : (((R+1 : ℕ) : ℝ) / (((R+1 : ℕ) : ℝ)-R)) = (R+1 : ℕ) := by
    push_cast
    ring_nf
  rw [hscale] at h
  exact h

/-- A replica doubling contrast at half-period controls the adjacent signed pressure.
This applies for either parity of the full period. -/
theorem signedAdjacentPressure_le_temporalDoubling (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    {Q R : ℕ} [NeZero Q] [NeZero R] [NeZero (R+1)] (hQ : 2 ≤ Q)
    (hR : R = 2 * Q ∨ R = 2 * Q + 1) :
    ((R+1 : ℕ) : ℝ) * Real.log (cylinderPartitionRatio l (β := β) R (R+1)) ≤
      letI : NeZero (2*Q) := ⟨by omega⟩
      2 * Real.log (cylinderPartitionRatio l (β := β) Q (2*Q)) := by
  letI : NeZero (2*Q) := ⟨by omega⟩
  letI : NeZero (2*Q+1) := ⟨by omega⟩
  have h := signedAdjacentPressure_le_earlier_chord l hβ (Q := Q) (R := 2*Q) hQ (by omega)
  have hQ₀ : (Q : ℝ) ≠ 0 := by positivity
  have ht : ((2*Q : ℕ) : ℝ) / (((2*Q : ℕ) : ℝ)-Q) = 2 := by
    push_cast
    field_simp [hQ₀]
    ring
  rw [ht] at h
  rcases hR with rfl | rfl
  · exact h
  · exact (signedAdjacentPressure_succ_le l hβ (R := 2*Q) (by omega)).trans h

#print axioms signedAdjacentPressure_le_earlier_chord
#print axioms signedAdjacentPressure_succ_le
#print axioms signedAdjacentPressure_le_temporalDoubling

/-- At the isotropic period, the half-period uses the same spatial side and bare coupling. -/
theorem signedAdjacentPressure_le_halfPeriod_doubling (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    (hl : 4 ≤ l.val) :
    let Q := l.val / 2
    letI : NeZero l.val := ⟨l.ne_zero⟩
    letI : NeZero (l.val+1) := ⟨by omega⟩
    letI : NeZero Q := ⟨by dsimp [Q]; omega⟩
    letI : NeZero (2*Q) := ⟨by dsimp [Q]; omega⟩
    ((l.val+1 : ℕ) : ℝ) * Real.log (cylinderPartitionRatio l (β := β) l.val (l.val+1)) ≤
      2 * Real.log (cylinderPartitionRatio l (β := β) Q (2*Q)) := by
  dsimp only
  letI : NeZero l.val := ⟨l.ne_zero⟩
  letI : NeZero (l.val + 1) := ⟨by omega⟩
  letI : NeZero (l.val / 2) := ⟨by omega⟩
  exact signedAdjacentPressure_le_temporalDoubling l hβ (Q := l.val / 2) (by omega) (by omega)

#print axioms signedAdjacentPressure_le_halfPeriod_doubling

end NovemberBridge.WilsonBareTemporalDecrement

namespace NovemberBridge.WilsonBareTemporalDecrement

open ReflectedSlabTransferTrace WilsonMeshFirstThermalPressure WilsonTwoCylinderPressure
open MathIR.YM.SU2PhysicalTransferEigenbasis

private theorem excitedPow_summable (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    {n : ℕ} (hn : 2 ≤ n) :
    Summable (fun i : physPosIdx (NovSpatialTorus l) hβ =>
      if i = topIdx l hβ then 0 else normEig l hβ i ^ n) :=
  (summable_normEig_pow l hβ hn).of_nonneg_of_le
    (fun i => by split <;> positivity [normEig_pos l hβ i])
    (fun i => by split <;> simp [pow_nonneg (normEig_pos l hβ i).le])

private theorem normPartition_eq_one_add_excited (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    {n : ℕ} (hn : 2 ≤ n) :
    normPartition l hβ n = 1 + excitedBoltzmann l hβ n := by
  classical
  let t := topIdx l hβ
  let v : physPosIdx (NovSpatialTorus l) hβ → ℝ := fun i => if i = t then 1 else 0
  let u : physPosIdx (NovSpatialTorus l) hβ → ℝ :=
    fun i => if i = t then 0 else normEig l hβ i ^ n
  have ht : normEig l hβ t = 1 := div_self (physEigenval_zero_pos l hβ).ne'
  have hu : Summable u := excitedPow_summable l hβ hn
  have hv : Summable v := by
    unfold v
    exact (hasSum_ite_eq t (1 : ℝ)).summable
  change (∑' i, normEig l hβ i ^ n) = 1 + ∑' i, u i
  calc
    _ = ∑' i, (v i + u i) := by
      apply tsum_congr
      intro i
      by_cases hi : i = t
      · simp [v,u,hi,ht]
      · simp [v,u,hi]
    _ = _ := by rw [hv.tsum_add hu]; simp [v]

private theorem scalar_replica_power {r ε : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (hε : 0 < ε) {Q : ℕ} :
    r^(2*Q) * (1 + ((2*Q : ℕ) : ℝ) * (1-r)) ≤
      (1+2/ε) * (r^Q)^(2-ε) := by
  let x := r^Q
  have hx : 0 < x := pow_pos hr _
  have hx₁ : x ≤ 1 := pow_le_one₀ hr.le hr₁
  have hlog : (Q : ℝ) * (1-r) ≤ -Real.log x := by
    rw [show Real.log x = (Q : ℝ) * Real.log r by simp [x, Real.log_pow]]
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr) (Nat.cast_nonneg Q)
    linarith only [h]
  let y := -(ε * Real.log x)
  have heq : x^ε = Real.exp (-y) := by
    rw [Real.rpow_def_of_pos hx]
    dsimp only [y]
    congr 1
    ring
  have hyexp : y * x^ε ≤ 1 := by
    rw [heq, Real.exp_neg]
    rw [← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos y)).mpr (by linarith only [Real.add_one_le_exp y])
  have hxε : x^ε ≤ 1 := Real.rpow_le_one hx.le hx₁ hε.le
  have hsplit : x^2 = x^(2-ε) * x^ε := by
    rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_two]
  have hexp : r^(2*Q) = x^2 := by rw [Nat.mul_comm, pow_mul]
  rw [hexp, hsplit]
  calc
    _ = x^(2-ε) * (x^ε * (1 + ((2*Q : ℕ) : ℝ) * (1-r))) := by ring
    _ ≤ x^(2-ε) * (1+2/ε) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx.le _)
      have ht : ((2*Q : ℕ) : ℝ) * (1-r) ≤ 2 * y / ε := by
        push_cast
        apply (le_div_iff₀ hε).mpr
        dsimp only [y]
        nlinarith only [mul_le_mul_of_nonneg_left hlog hε.le]
      calc
        _ ≤ x^ε * (1+2*y/ε) := mul_le_mul_of_nonneg_left (add_le_add le_rfl ht) (Real.rpow_nonneg hx.le _)
        _ = x^ε + (2/ε) * (y*x^ε) := by ring
        _ ≤ _ := add_le_add hxε (by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hyexp (by positivity : 0 ≤ 2/ε))
    _ = _ := mul_comm _ _

/-- At a doubled period a small earlier excited trace buys nearly its square
in the signed adjacent pressure. The coefficient is independent of the mesh. -/
theorem signedAdjacentPressure_le_excited_replica_power (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    {Q : ℕ} [NeZero (2*Q)] [NeZero (2*Q+1)] (hQ : 2 ≤ Q)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ((2*Q+1 : ℕ) : ℝ) *
        Real.log (cylinderPartitionRatio l (β := β) (2*Q) (2*Q+1)) ≤
      (1+2/ε) * (excitedBoltzmann l hβ Q)^(2-ε) := by
  classical
  let R := 2*Q
  let Z := normPartition l hβ
  let t := topIdx l hβ
  let f (n : ℕ) (i : physPosIdx (NovSpatialTorus l) hβ) :=
    if i = t then 0 else normEig l hβ i ^ n
  let U := excitedBoltzmann l hβ Q
  have hR : 2 ≤ R := by dsimp [R]; omega
  have hR' : 2 ≤ R+1 := by omega
  have hZ := one_le_normPartition_at l hβ hR
  have hZ' := one_le_normPartition_at l hβ hR'
  have hZpos : 0 < Z R := zero_lt_one.trans_le hZ
  have hZpos' : 0 < Z (R+1) := zero_lt_one.trans_le hZ'
  have hmono : Z (R+1) ≤ Z R := normPartition_antitone l hβ hR (by omega)
  have hlog1 : Real.log (Z R) ≤ Z R-1 := Real.log_le_sub_one_of_pos hZpos
  have hlog2 : Real.log (Z R) - Real.log (Z (R+1)) ≤ Z R - Z (R+1) := by
    rw [← Real.log_div hZpos.ne' hZpos'.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hZpos hZpos')).trans ?_
    rw [div_sub_one hZpos'.ne']
    exact div_le_self (sub_nonneg.mpr hmono) hZ'
  change ((R+1 : ℕ) : ℝ) * Real.log (cylinderPartitionRatio l (β := β) R (R+1)) ≤
    (1+2/ε) * U^(2-ε)
  rw [log_cylinderRatio_eq_log_norm l hβ hR hR']
  change ((R+1 : ℕ) : ℝ) * (Real.log (Z R) - (R : ℝ)/(R+1 : ℕ) * Real.log (Z (R+1))) ≤ _
  have hcoef : ((R+1 : ℕ) : ℝ) * ((R : ℝ)/(R+1 : ℕ)) = R := by
    rw [mul_comm, div_mul_cancel₀ _ (by positivity)]
  rw [mul_sub, ← mul_assoc, hcoef]
  have hp := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg R : (0 : ℝ) ≤ R)
  have hmain : ((R+1 : ℕ) : ℝ) * Real.log (Z R) - (R : ℝ) * Real.log (Z (R+1)) ≤
      Z R - 1 + (R : ℝ) * (Z R - Z (R+1)) := by push_cast; linarith only [hlog1, hp]
  refine hmain.trans ?_
  have hZR : Z R = 1 + ∑' i, f R i := normPartition_eq_one_add_excited l hβ hR
  have hZU : Z (R+1) = 1 + ∑' i, f (R+1) i := normPartition_eq_one_add_excited l hβ hR'
  have hSR : Summable (f R) := excitedPow_summable l hβ hR
  have hSU : Summable (f (R+1)) := excitedPow_summable l hβ hR'
  have hSQ : Summable (f Q) := excitedPow_summable l hβ hQ
  have hn (n : ℕ) (i : physPosIdx (NovSpatialTorus l) hβ) : 0 ≤ f n i := by
    by_cases hi : i = t <;> simp [f, hi, (normEig_pos l hβ i).le]
  have hU : 0 ≤ U := tsum_nonneg (hn Q)
  rw [hZR, hZU]
  have hsum : 1 + (∑' i, f R i) - 1 + (R : ℝ) *
      ((1 + ∑' i, f R i) - (1 + ∑' i, f (R+1) i)) =
      ∑' i, (f R i + (R : ℝ) * (f R i - f (R+1) i)) := by
    rw [hSR.tsum_add ((hSR.sub hSU).mul_left _), tsum_mul_left, hSR.tsum_sub hSU]
    ring
  rw [hsum]
  have hγ : 0 ≤ 1-ε := sub_nonneg.mpr hε₁
  let D := (1+2/ε) * U^(1-ε)
  have hterm (i : physPosIdx (NovSpatialTorus l) hβ) :
      f R i + (R : ℝ) * (f R i - f (R+1) i) ≤ D * f Q i := by
    by_cases hi : i = t
    · simp [f, hi]
    let r := normEig l hβ i
    let x := r^Q
    have hr : 0 < r := normEig_pos l hβ i
    have hr₁ : r ≤ 1 := normEig_le_one l hβ i
    have hx : 0 < x := pow_pos hr _
    have hxU : x ≤ U := by
      have h := hSQ.le_tsum i fun j _ => hn Q j
      simpa only [f, hi, if_false, U, excitedBoltzmann, x, r, t] using h
    simp only [f, hi, if_false]
    change r^(2*Q) + ((2*Q : ℕ) : ℝ) * (r^(2*Q)-r^(2*Q+1)) ≤ D*x
    rw [pow_succ, show r^(2*Q) + ((2*Q : ℕ) : ℝ) * (r^(2*Q)-r^(2*Q)*r) =
      r^(2*Q) * (1 + ((2*Q : ℕ) : ℝ) * (1-r)) by ring]
    refine (scalar_replica_power (Q := Q) hr hr₁ hε).trans ?_
    change (1+2/ε) * x^(2-ε) ≤ D * x
    rw [show (2-ε) = 1+(1-ε) by ring, Real.rpow_add hx, Real.rpow_one]
    dsimp only [D]
    calc
      _ ≤ (1+2/ε) * (x*U^(1-ε)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le hxU hγ) hx.le) (by positivity)
      _ = _ := by ring
  refine ((hSR.add ((hSR.sub hSU).mul_left _)).tsum_le_tsum hterm
    (hSQ.mul_left D)).trans_eq ?_
  rw [tsum_mul_left]
  change D*U = _
  dsimp only [D]
  by_cases hu0 : U = 0
  · simp [hu0, Real.zero_rpow (show (2-ε) ≠ 0 by linarith)]
  have hu : 0 < U := lt_of_le_of_ne hU (Ne.symm hu0)
  rw [mul_assoc]
  congr 1
  calc
    U^(1-ε) * U = U^(1-ε) * U^(1 : ℝ) := by rw [Real.rpow_one]
    _ = U^(2-ε) := by
      rw [← Real.rpow_add hu]
      ring_nf

#print axioms signedAdjacentPressure_le_excited_replica_power

/-- A doubled-period signed pressure budget gives a nonlinear adjacent bound.
The gain has no lattice-period prefactor and works at either parity. -/
theorem signedAdjacentPressure_le_replica_power (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    {Q R : ℕ} [NeZero Q] [NeZero R] [NeZero (R+1)] (hQ : 2 ≤ Q)
    (hR : R = 2*Q ∨ R = 2*Q+1) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    letI : NeZero (2*Q) := ⟨by omega⟩
    let E := 2 * Real.log (cylinderPartitionRatio l (β := β) Q (2*Q))
    ((R+1 : ℕ) : ℝ) * Real.log (cylinderPartitionRatio l (β := β) R (R+1)) ≤
      (1+2/ε) * (Real.exp E - 1)^(2-ε) := by
  letI : NeZero (2*Q) := ⟨by omega⟩
  letI : NeZero (2*Q+1) := ⟨by omega⟩
  let E := 2 * Real.log (cylinderPartitionRatio l (β := β) Q (2*Q))
  let Z := normPartition l hβ
  let U := excitedBoltzmann l hβ Q
  have hZQ : 0 < Z Q := zero_lt_one.trans_le (one_le_normPartition_at l hβ hQ)
  have hZ2 : 0 < Z (2*Q) := zero_lt_one.trans_le (one_le_normPartition_at l hβ (by omega))
  have hZmono : Z (2*Q) ≤ Z Q := normPartition_antitone l hβ hQ (by omega)
  have hE : Real.log (Z Q) ≤ E := by
    dsimp only [E]
    rw [log_cylinderRatio_eq_log_norm l hβ hQ (by omega)]
    have hhalf : (Q : ℝ) / ((2*Q : ℕ) : ℝ) = 1/2 := by
      have hq₀ : (Q : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hq₀]
    rw [hhalf]
    linarith only [Real.log_le_log hZ2 hZmono]
  have hU : U ≤ Real.exp E - 1 := by
    have he := Real.exp_le_exp.mpr hE
    rw [Real.exp_log hZQ] at he
    change normPartition l hβ Q ≤ Real.exp E at he
    rw [normPartition_eq_one_add_excited l hβ hQ] at he
    linarith only [he]
  have hU₀ : 0 ≤ U := tsum_nonneg fun i => by
    by_cases hi : i = topIdx l hβ
    · simp [hi]
    · simp only [if_neg hi]
      exact pow_nonneg (normEig_pos l hβ i).le _
  have heven := (signedAdjacentPressure_le_excited_replica_power l hβ hQ hε hε₁).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hU₀ hU (by linarith)) (by positivity))
  rcases hR with rfl | rfl
  · exact heven
  · exact (signedAdjacentPressure_succ_le l hβ (R := 2*Q) (by omega)).trans heven

theorem signedReplicaPressure_nonneg (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    {Q : ℕ} [NeZero Q] [NeZero (2*Q)] (hQ : 2 ≤ Q) :
    0 ≤ 2 * Real.log (cylinderPartitionRatio l (β := β) Q (2*Q)) := by
  let Z := normPartition l hβ
  have hZ := one_le_normPartition_at l hβ hQ
  have hZ2 := one_le_normPartition_at l hβ (R := 2*Q) (by omega)
  have hmono := normPartition_antitone l hβ hQ (T := 2*Q) (by omega)
  rw [log_cylinderRatio_eq_log_norm l hβ hQ (by omega)]
  have hhalf : (Q : ℝ) / ((2*Q : ℕ) : ℝ) = 1/2 := by
    have hq₀ : (Q : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hq₀]
  rw [hhalf]
  linarith only [Real.log_nonneg hZ, Real.log_le_log (zero_lt_one.trans_le hZ2) hmono]

/-- If the actual signed replica pressure is small, an exponential estimate on it
passes to the adjacent pressure at nearly twice its rate in the half-period. -/
theorem signedAdjacentPressure_le_replica_exp (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    {Q R : ℕ} [NeZero Q] [NeZero R] [NeZero (R+1)] (hQ : 2 ≤ Q)
    (hR : R = 2*Q ∨ R = 2*Q+1) {ε a μ D : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hD : 0 ≤ D)
    (hsmall : letI : NeZero (2*Q) := ⟨by omega⟩
      2 * Real.log (cylinderPartitionRatio l (β := β) Q (2*Q)) ≤ 1)
    (hdecay : letI : NeZero (2*Q) := ⟨by omega⟩
      2 * Real.log (cylinderPartitionRatio l (β := β) Q (2*Q)) ≤ D * Real.exp (-(μ*a*Q))) :
    ((R+1 : ℕ) : ℝ) * Real.log (cylinderPartitionRatio l (β := β) R (R+1)) ≤
      ((1+2/ε) * (Real.exp 1 * D)^(2-ε)) * Real.exp (-((2-ε)*μ*a*Q)) := by
  letI : NeZero (2*Q) := ⟨by omega⟩
  let E := 2 * Real.log (cylinderPartitionRatio l (β := β) Q (2*Q))
  have hsmall : E ≤ 1 := hsmall
  have hdecay : E ≤ D * Real.exp (-(μ*a*Q)) := hdecay
  have hE₀ : 0 ≤ E := signedReplicaPressure_nonneg l hβ hQ
  have hw := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-E)) (Real.exp_pos E).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hw
  have he : Real.exp E - 1 ≤ Real.exp 1 * D * Real.exp (-(μ*a*Q)) := by
    calc
      _ ≤ Real.exp E * E := by nlinarith only [hw]
      _ ≤ Real.exp 1 * (D * Real.exp (-(μ*a*Q))) :=
        mul_le_mul (Real.exp_le_exp.mpr hsmall) hdecay hE₀
          (Real.exp_pos 1).le
      _ = _ := by ring
  have hp : 0 ≤ 2-ε := by linarith
  have hrpow : (Real.exp E - 1)^(2-ε) ≤
      (Real.exp 1 * D * Real.exp (-(μ*a*Q)))^(2-ε) := by
    by_cases hE : 0 ≤ Real.exp E - 1
    · exact Real.rpow_le_rpow hE he hp
    · have h₁ := Real.exp_le_exp.mpr hE₀
      rw [Real.exp_zero] at h₁
      exact False.elim (hE (sub_nonneg.mpr h₁))
  refine (signedAdjacentPressure_le_replica_power l hβ hQ hR hε hε₁).trans
    ((mul_le_mul_of_nonneg_left hrpow (by positivity)).trans_eq ?_)
  rw [Real.mul_rpow (mul_nonneg (Real.exp_pos _).le hD) (Real.exp_pos _).le,
    ← Real.exp_mul, ← mul_assoc]
  congr 2
  ring

#print axioms signedAdjacentPressure_le_replica_power
#print axioms signedAdjacentPressure_le_replica_exp

end NovemberBridge.WilsonBareTemporalDecrement
