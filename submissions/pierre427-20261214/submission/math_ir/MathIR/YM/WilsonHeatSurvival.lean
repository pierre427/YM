import MathIR.YM.SU2WilsonCheckerboardPlaquetteDirichlet
import MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap

/-! Quantitative survival of the local Wilson coordinates through one time step. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace MathIR.YM.WilsonHeatSurvival
open MeasureTheory OsterwalderSeiler CanonicalTransferOperatorVacuum PhysicalWilsonTransferOperator
open ResamplingTransferComparator WilsonTimeMomentCertificate SU2HaarWeylPushforward
open private osKernelPairing_hasSum_mul_exp_rankOne from MathIR.YM.OsterwalderSeilerReflectionPositivityBridge

private theorem shift {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) {x y z : ℝ}
    (hx : HasSum (fun i => a i / (i.factorial : ℝ)) x)
    (hy : HasSum (fun i => a (i+1) / (i.factorial : ℝ)) y)
    (hz : HasSum (fun i => a (i+2) / (i.factorial : ℝ)) z)
    {t : ℝ} (ht : t ≤ 1) : t*y ≤ x + t^2*z := by
  have H := (hasSum_nat_add_iff' 2).mpr hx
  have G := (hasSum_nat_add_iff' 1).mpr hy
  have hh : t * (y - a 1) ≤ x - (a 0 + a 1) + t^2*z := by
    simp [Finset.sum_range_succ] at H G
    refine hasSum_le (fun i => ?_) (G.mul_left t) (H.add (hz.mul_left (t^2)))
    simp only [Nat.factorial_succ, Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have hi := Nat.cast_nonneg (α := ℝ) i
    have hp : (0:ℝ) < i.factorial := by positivity
    field_simp
    have hsq : t*((i:ℝ)+1+1) ≤ 1+t^2*((i:ℝ)+1)*((i:ℝ)+1+1) := by
      nlinarith [sq_nonneg (t*((i:ℝ)+2)-2),mul_nonneg (sq_nonneg t) hi, sq_nonneg (t * (i:ℝ))]
    linarith only [mul_le_mul_of_nonneg_left hsq (ha (i+1+1))]
  nlinarith [ha 0,ha 1]

variable {S : SpatialSlice} {β : ℝ}
abbrev V (S : SpatialSlice) := BoundedMeasurableObs (SpatialConfig S)
local notation "ip" => l2Inner (sliceHaar S)
variable (E : PrincipalEigenpair S β)
def q (f : V S) := ip f (transferOpNorm E f)

theorem channel (hb : 1 ≤ β) (f : V S) (p : S.Edge × Fin 4) {t : ℝ} (ht : t ≤ 1) :
    let B := linkCoordObs S p
    t*q E (f * B) ≤ q E f + t^2*q E (f * B * B) := by
  intro B
  let A := fun i => linkCoordObs S ((coordEquiv S).symm i)
  let c := fun i => β - (if i = coordEquiv S p then 1 else 0)
  let K := boltzmannKernelBM (negHalfSpatialObs S β) c A
  have pos : IsReflectionPositive (sliceHaar S) K :=
    osterwalder_seiler_boltzmann_reflection_positive _ _ c
      (fun i => by unfold c; split <;> linarith) A
  let a := fun i : ℕ => E.r0⁻¹ * osKernelPairing (sliceHaar S) K ⇑(f * B.pow i) ⇑(f * B.pow i)
  have he : (fun x y => K x y * Real.exp (1 * B x * B y)) = wilsonTransferKernelBM S β := by
    funext x y
    change boltzmannKernel _ c (fun i => A i) x y * _ = wilsonTransferKernel S β x y
    rw [wilsonTransferKernel_eq_boltzmann]
    unfold boltzmannKernel
    rw [← Real.exp_add]
    congr 1
    simp only [c,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,if_true,A,Equiv.symm_apply_apply,B]
    ring
  have sum (k : ℕ) (g : V S) (hg : ∀ x, g x = f x * B x ^ k) :
      HasSum (fun i => a (i+k) / (i.factorial : ℝ)) (q E g) := by
    have u := (osKernelPairing_hasSum_mul_exp_rankOne (sliceHaar S) K 1 B g).mul_left E.r0⁻¹
    rw [he] at u
    unfold q
    change HasSum _ (ip g (E.r0⁻¹ • transferOp S β g))
    rw [l2Inner_smul_right,transferOp,l2Inner_kernelOp_eq_osKernelPairing]
    refine u.congr_fun (fun i => ?_)
    have e : (fun x => g x * B x ^ i) = ⇑(f * B.pow (i+k)) := by
      funext x
      change g x * _ = f x * (B x) ^ (i+k)
      rw [hg,pow_add]; ring
    simp only [e,one_pow,a]
    ring
  exact shift (a := a) (fun i => mul_nonneg (inv_pos.mpr E.r0_pos).le (pos (f * B.pow i)))
    (sum 0 f (by simp)) (sum 1 (f*B) (fun x => by rw [pow_one];rfl))
    (sum 2 (f*B*B) (fun x => by rw [sq,← mul_assoc];rfl)) ht

private theorem drop (f : V S) (p : S.Edge × Fin 4) :
    ip (f * linkCoordObs S p) (f * linkCoordObs S p) ≤ ip f f := by
  rw [l2Inner_self_eq_l2NormSq,l2Inner_self_eq_l2NormSq]
  refine integral_mono (((f * linkCoordObs S p).pow 2).integrable _) ((f.pow 2).integrable _) ?_
  intro x
  change (f x * linkCoordObs S p x)^2 ≤ (f x)^2
  rw [mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr
    (abs_su2Coord_le_one _ _))

theorem q_le (f : V S) : q E f ≤ ip f f := by
  refine (le_abs_self _).trans ((abs_l2Inner_le _ _ _).trans ?_)
  rw [l2Inner_self_eq_l2NormSq,← l2Norm_sq,sq]
  exact mul_le_mul_of_nonneg_left (transferOpNorm_l2_contraction E f) (l2Norm_nonneg _ _)

def shrink (r : ℝ) := r^2/4

private theorem step (hb : 1 ≤ β) {r : ℝ} (hr : r ∈ Set.Ioc (0:ℝ) 1)
    (p : S.Edge × Fin 4) (f : V S) (hf : ip f f ≤ 1) (hq : q E f ≤ shrink r) :
    q E (f * linkCoordObs S p) ≤ r := by
  have h := channel E hb f p (show r/2 ≤ 1 by linarith [hr.2])
  have h' := (q_le E _).trans ((drop (f * linkCoordObs S p) p).trans ((drop f p).trans hf))
  apply le_of_mul_le_mul_left _ hr.1
  unfold shrink at hq
  dsimp only at h
  linarith only [h,hq,mul_le_mul_of_nonneg_left h' (sq_nonneg (r/2))]

private def Read (r b : ℝ) (w : SpatialConfig S → ℝ) : Prop :=
  ∃ W : V S, (∀ x, W x = w x) ∧ ∀ f : V S, ip f f ≤ 1 → q E f ≤ r →
    |ip (f * W) E.ψ0| ≤ b

private theorem plus {r b c : ℝ} {u v : SpatialConfig S → ℝ}
    (h : Read E r b u) (k : Read E r c v) :
    Read E r (b+c) (fun x => u x + v x) := by
  obtain ⟨U,hu,a⟩ := h
  obtain ⟨W,hw,d⟩ := k
  refine ⟨U+W,fun x => congrArg₂ (· + ·) (hu x) (hw x),fun f hf hq => ?_⟩
  rw [show f*(U+W) = f*U + f*W by ext x;exact mul_add (f x) (U x) (W x),l2Inner_add_left]
  exact (abs_add_le _ _).trans (add_le_add (a f hf hq) (d f hf hq))

private theorem minus {r b : ℝ} {u : SpatialConfig S → ℝ} (h : Read E r b u) :
    Read E r b (fun x => -u x) := by
  obtain ⟨U,hu,a⟩ := h
  refine ⟨(-1:ℝ) • U,fun x => by change -1*U x = _;rw [hu,neg_one_mul],fun f hf hq => ?_⟩
  rw [show f*((-1:ℝ) • U) = (-1:ℝ) • (f*U) by ext x;exact mul_left_comm (f x) (-1) (U x),
    l2Inner_smul_left,neg_one_mul,abs_neg]
  exact a f hf hq

private theorem extend (hb : 1 ≤ β) {r b : ℝ} (hr : r ∈ Set.Ioc (0:ℝ) 1)
    {u : SpatialConfig S → ℝ} (h : Read E r b u) (p : S.Edge × Fin 4) :
    Read E (shrink r) b (fun x => u x * linkCoordObs S p x) := by
  obtain ⟨U,hu,a⟩ := h
  refine ⟨U*linkCoordObs S p,fun x => congrArg (· * linkCoordObs S p x) (hu x),fun f hf hq => ?_⟩
  rw [show f*(U*linkCoordObs S p) = f*linkCoordObs S p * U by
    ext x; exact (mul_assoc (f x) (linkCoordObs S p x) (U x)).trans
      (congrArg (f x * ·) (mul_comm _ _)) |>.symm]
  exact a _ ((drop f p).trans hf) (step E hb hr p f hf hq)

private theorem initial (hb : 1 ≤ β) {s : ℝ} (hs : 0 < s) :
    Read E (s^2) s (fun _ => 1) := by
  refine ⟨1,fun _ => rfl,fun f hf hq => ?_⟩
  rw [show f * (1:V S) = f by ext x;exact mul_one (f x)]
  let a := ip f E.ψ0
  have h := transferOpNorm_inner_nonneg S (zero_le_one.trans hb) E (f - a • E.ψ0)
  rw [map_sub,map_smul,transferOpNorm_eigen,l2Inner_sub_left,l2Inner_sub_right,
    l2Inner_smul_right,l2Inner_smul_left,l2Inner_sub_right,l2Inner_smul_right,
    transferOpNorm_selfAdjoint E E.ψ0 f, transferOpNorm_eigen,
    l2Inner_comm _ E.ψ0 f,l2Inner_self_eq_l2NormSq,E.norm_sq_eq_one] at h
  apply le_of_sq_le_sq _ hs.le
  rw [sq_abs]
  unfold a at h
  unfold q at hq
  linarith

open MathIR.Bridge.CompactGroupOSInstantiation
open private quaternionCoordMul_su2 quaternionCoordMul from MathIR.YM.WilsonTimeMomentCertificate

private def word (r b : ℝ) (P : SpatialConfig S → SU2Mat) : Prop :=
  ∀ i, Read E r b (fun x => (su2ToS3 (P x)).1 i)

private theorem append {r b : ℝ} {P : SpatialConfig S → SU2Mat}
    (hb : 1 ≤ β) (hr : r ∈ Set.Ioc (0:ℝ) 1) (hw : word E r b P)
    (e : S.Edge) (Q : SpatialConfig S → SU2Mat)
    (hQ : Q = (fun x => x e) ∨ Q = (fun x => (x e)⁻¹)) :
    word E (shrink r) (4*b) (fun x => P x * Q x) := by
  have H (i j : Fin 4) : Read E (shrink r) b
      (fun x => (su2ToS3 (P x)).1 i * (su2ToS3 (Q x)).1 j) := by
    have h := extend E hb hr (hw i) (e,j)
    rcases hQ with rfl|rfl
    · exact h
    have u : (fun x : SpatialConfig S => (su2ToS3 ((x e)⁻¹)).1 j) =
        (fun x => if j = 0 then linkCoordObs S (e,j) x else -linkCoordObs S (e,j) x) := by
      funext x
      obtain ⟨a,c,d,l⟩ := SU2WilsonLocalPlaqJumpMoment.su2ToS3_inv_apply (x e)
      fin_cases j <;> simp [a,c,d,l,linkCoordObs] <;> rfl
    simp_rw [congrFun u]
    by_cases z : j = 0
    · simp only [if_pos z]; exact h
    simp only [if_neg z,mul_neg]
    exact minus E h
  intro i
  simp_rw [← quaternionCoordMul_su2]
  rw [show 4*b = b+b+b+b by ring]
  fin_cases i <;> simp [quaternionCoordMul, Matrix.mulVec, dotProduct,Fin.sum_univ_four,neg_mul] <;>
    apply plus E <;> try apply plus E
  all_goals first | exact H _ _ | exact minus E (H _ _) | apply plus E
  all_goals first | exact H _ _ | exact minus E (H _ _)

theorem small {r : ℝ} (hr : r ∈ Set.Ioc (0:ℝ) 1) : shrink r ∈ Set.Ioc (0:ℝ) 1 := by
  unfold shrink
  exact ⟨by have := hr.1; positivity,by nlinarith [hr.1,hr.2]⟩

def threshold (s : ℝ) := shrink (shrink (shrink (shrink (s^2))))

theorem readout (hb : 1 ≤ β) {s : ℝ} (hs : s ∈ Set.Ioc (0:ℝ) 1)
    (f : V S) (hf : ip f f ≤ 1) (hq : q E f ≤ threshold s) (p : S.Plaq)
    (hc : ip f E.ψ0 = 0) :
    |ip f (E.ψ0 * (β • centeredBarePlaquetteDefect E p))| ≤ β*(64*s) := by
  have hs' : s^2 ∈ Set.Ioc (0:ℝ) 1 := ⟨pow_pos hs.1 _,by nlinarith [hs.1,hs.2]⟩
  have a : word E (shrink (s^2)) s (fun x => x (S.p0 p)) := by
    intro i
    have h := extend E hb hs' (initial E hb hs.1) (S.p0 p,i)
    simp only [one_mul] at h
    exact h
  have c := append E hb (small hs') a (S.p1 p) _ (Or.inl rfl)
  have d := append E hb (small (small hs')) c (S.p2 p) _ (Or.inr rfl)
  have e := append E hb (small (small (small hs'))) d (S.p3 p) _ (Or.inr rfl)
  obtain ⟨W,hw,b⟩ := e 0
  let m := ∫ x, barePlaquetteDefect p x ∂groundStateMeasure E
  have id : E.ψ0 * (β • centeredBarePlaquetteDefect E p) =
      β • ((1-m) • E.ψ0 - W * E.ψ0) := by
    ext x
    change E.ψ0 x * (β * (1-halfReTr (plaqHolonomy S x p)-m*1)) =
      β * ((1-m)*E.ψ0 x - W x*E.ψ0 x)
    rw [show W x = halfReTr (plaqHolonomy S x p) by rw [hw,halfReTr_eq_coord0];rfl]
    ring
  have eq : ip f (W*E.ψ0) = ip (f*W) E.ψ0 :=
    integral_congr_ae (.of_forall fun x => (mul_assoc (f x) (W x) (E.ψ0 x)).symm)
  rw [id,l2Inner_smul_right,l2Inner_sub_right,l2Inner_smul_right,hc,eq,mul_zero,zero_sub,
    abs_mul,abs_neg,abs_of_nonneg (zero_le_one.trans hb)]
  exact mul_le_mul_of_nonneg_left (by linarith only [b f hf hq]) (zero_le_one.trans hb)
#check @channel
#check @readout
#print axioms readout
end MathIR.YM.WilsonHeatSurvival
