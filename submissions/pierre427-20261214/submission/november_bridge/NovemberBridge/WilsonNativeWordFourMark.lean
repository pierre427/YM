import NovemberBridge.WilsonFourMarkLiteralReadout
import NovemberBridge.WilsonNativePacketBackwardArrival

/-! Four separated copies of an arbitrary native packet on its original Wilson cylinder. -/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonNativeWordFourMark

open Filter MeasureTheory YangMills
open WilsonFourMarkPressure WilsonFourMarkLiteralReadout WilsonNativePacketBackwardArrival
open scoped BigOperators Topology

variable {g : GaugeGroup} {n : ℕ}

private def signedShift (L : ℕ+) (k : ℤ) : Site L :=
  fun μ => if μ = YM.timeAxis then (k : ZMod L.val) else 0

private theorem signedShift_sub_eq_wrap (L : ℕ+) {a b : ℕ} (ha : a < L.val)
    (hb : b < L.val) :
    let k := if a ≤ b then b-a else L.val+b-a
    signedShift L ((b : ℤ)-a) = nativeTimeShift L ⟨k, by dsimp [k]; split_ifs <;> omega⟩ := by
  intro k
  funext μ
  rw [nativeTimeShift_apply]
  by_cases hμ : μ = YM.timeAxis
  · simp only [signedShift, hμ]
    by_cases h : a ≤ b
    · simp [k, h, Nat.cast_sub h]
    · have hle : a ≤ L.val+b := by omega
      simp only [k, if_neg h, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, zero_add,
        Int.cast_sub, Int.cast_natCast]
  · simp [signedShift, hμ]

/-- Translate a literal packet readout to any non-wrapping start of its slab. -/
private theorem read_at_start (D : YM.Family g.core) {N p w a b : ℕ}
    (hg : g.core = NovSUtwo) (F : ComplexSlabMark (NovSpatialTorus (D.side N p)) w)
    (v : Fin n → D.book.Token) (x : Fin n → Site (D.side N p))
    (ha : a+w < (D.side N p).val) (hb : b+w < (D.side N p).val)
    (hF : ∀ U : YM.Wilson.Config g.core (D.side N p),
      novTime3ComplexSlabMark (D.side N p) a ha F (hg ▸ U) =
        ∏ i, D.O N p (v i).2 (x i) U)
    (U : YM.Wilson.Config g.core (D.side N p)) :
    let L := D.side N p
    let sh := signedShift L ((b : ℤ)-a)
    novTime3ComplexSlabMark L b hb F (hg ▸ U) =
      ∏ i, D.O N p (v i).2 (x i + sh) U := by
  intro L sh
  let k := if a ≤ b then b-a else L.val+b-a
  change a+w < L.val at ha
  change b+w < L.val at hb
  have hk : k < L.val := by dsimp [k]; split_ifs <;> omega
  have hmod : (a+k) % L.val = b := by
    dsimp [k]
    split_ifs with h
    · rw [show a+(b-a) = b by omega, Nat.mod_eq_of_lt (by omega)]
    · rw [show a+(L.val+b-a) = L.val+b by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [← novTime3ComplexSlabMark_translate L F ha hb hk hmod,
    ← cast_nativeTimeShift_translate hg, hF]
  apply Finset.prod_congr rfl
  intro i _
  rw [show sh = nativeTimeShift L ⟨k,hk⟩ from signedShift_sub_eq_wrap L (by omega) (by omega)]
  exact familyO_translation D N p (v i).1 (v i).2 (x i) _ U

private def componentWeight (imaginary conjugated : Bool) : ℂ :=
  if imaginary then (if conjugated then Complex.I/2 else -Complex.I/2) else 1/2

private theorem component_eq_sum (imaginary : Bool) (z : ℂ) :
    (if imaginary then (z.im : ℂ) else (z.re : ℂ)) =
      componentWeight imaginary false*z + componentWeight imaginary true*star z := by
  cases imaginary <;> apply Complex.ext <;>
    norm_num [componentWeight, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im] <;>
    ring

private theorem prod_components (imaginary : Bool) (z : Fin 4 → ℂ) :
    (∏ i, if imaginary then ((z i).im : ℂ) else ((z i).re : ℂ)) =
      ∑ A : Finset (Fin 4),
        (∏ i, componentWeight imaginary (decide (i ∉ A))) *
        ∏ i, if i ∈ A then z i else star (z i) := by
  classical
  simp_rw [component_eq_sum]
  rw [Fintype.prod_add]
  apply Finset.sum_congr rfl
  intro A _
  rw [← Finset.prod_mul_distrib]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ A)]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hc : Finset.univ.filter (fun i : Fin 4 => i ∉ A) = Aᶜ := by ext i; simp
  rw [hc]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    simp [hi]
  · apply Finset.prod_congr rfl
    intro i hi
    simp [Finset.mem_compl.mp hi]

private def slabStart (w d h : ℕ) (i : Fin 4) : ℕ :=
  ![0, w+d, w+d+w+h, w+d+w+h+w+d] i

private def reflectedCopy (i : Fin 4) : Prop := i.val = 0 ∨ i.val = 2

private instance (i : Fin 4) : Decidable (reflectedCopy i) := inferInstanceAs
  (Decidable (i.val = 0 ∨ i.val = 2))

private def packetToken (D : YM.Family g.core) (v : Fin n → D.book.Token)
    (A : Finset (Fin 4)) (i : Fin 4) (j : Fin n) : D.book.Token :=
  let u := if reflectedCopy i then D.book.reflectedToken YM.timeAxis (v j) else v j
  if i ∈ A then u else ⟨u.1, star u.2⟩

private def packetNode (L : ℕ+) (x : Fin n → Site L) (a w d h : ℕ)
    (i : Fin 4) (j : Fin n) : Site L :=
  let b := slabStart w d h i
  if reflectedCopy i then
    Wilson.timeMirror (x j) + signedShift L (b+a+w : ℕ)
  else x j + signedShift L ((b : ℤ)-a)

private theorem read_reflected_at_start
    (D : YM.Family g.core) (hD : D.Makes) {N p a b w : ℕ}
    (hg : g.core = NovSUtwo) (F : ComplexSlabMark (NovSpatialTorus (D.side N p)) w)
    (v : Fin n → D.book.Token) (x : Fin n → Site (D.side N p))
    (hw : SeamDisjointWindow (D.side N p) a w) (hb : b+w < (D.side N p).val)
    (hv : ∀ j, D.ref (v j).1 ≤ N)
    (hF : ∀ U : YM.Wilson.Config g.core (D.side N p),
      novTime3ComplexSlabMark (D.side N p) a hw.hi_lt F (hg ▸ U) =
        ∏ j, D.O N p (v j).2 (x j) U)
    (U : YM.Wilson.Config g.core (D.side N p)) :
    let L := D.side N p
    novTime3ComplexSlabMark L b hb (reflectComplexSlabMark _ F) (hg ▸ U) =
      ∏ j, D.O N p (D.book.reflectedToken YM.timeAxis (v j)).2
        (Wilson.timeMirror (x j) + signedShift L (b+a+w : ℕ)) U := by
  intro L
  let c := L.val-(a+w)
  have hc : c + w < L.val := hw.reflected.hi_lt
  have hFθ (W : YM.Wilson.Config g.core L) :
      novTime3ComplexSlabMark L c hc (reflectComplexSlabMark _ F) (hg ▸ W) =
        ∏ j, D.O N p (D.book.reflectedToken YM.timeAxis (v j)).2
          (Wilson.timeMirror (x j)) W := by
    have h := hF (novTime3MirrorLinks W)
    rw [cast_novTime3MirrorLinks hg, novTime3MirrorLinks_eq_timeMirrorLinks] at h
    rw [← novTime3ComplexSlabMark_reflect_window L hw, h, star_prod]
    apply Finset.prod_congr rfl
    intro j _
    exact (familyO_os_adjoint_reflection D hD (hv j) (v j).2 (x j) W).symm
  have hread := read_at_start D hg (reflectComplexSlabMark _ F)
    (oppositeTokens D v) (fun j => Wilson.timeMirror (x j)) hc hb hFθ U
  have he : signedShift L ((b : ℤ)-c) = signedShift L (b+a+w : ℕ) := by
    have ha : a+w < L.val := hw.hi_lt
    have hsum : c+(a+w)=L.val := by dsimp [c]; omega
    funext μ
    have hcast : (c : ZMod L.val) + ((a+w : ℕ) : ZMod L.val) = 0 := by
      rw [← Nat.cast_add, hsum, ZMod.natCast_self]
    simp only [signedShift, Int.cast_sub, Int.cast_natCast, Nat.cast_add]
    by_cases ht : μ = YM.timeAxis
    · rw [if_pos ht, if_pos ht]
      push_cast at hcast ⊢
      linear_combination -hcast
    · simp [ht]
  dsimp only at hread
  rwa [he] at hread

private def packetFourTokens (D : YM.Family g.core) (v : Fin n → D.book.Token)
    (A : Finset (Fin 4)) : Fin (4*n) → D.book.Token :=
  fun k => packetToken D v A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

private def packetFourNodes (L : ℕ+) (x : Fin n → Site L) (a w d h : ℕ) :
    Fin (4*n) → Site L :=
  fun k => packetNode L x a w d h (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

private theorem fourSlab_eval_eq_components
    (L : ℕ+) {w : ℕ} (F : ComplexSlabMark (NovSpatialTorus L) w)
    (imaginary : Bool) (d h : ℕ) (hfit : 4*w+2*d+h < L.val) (U : YM.Wilson.Config NovSUtwo L) :
    let M := componentSlab L imaginary F
    let hM := componentSlab_gaugeInvariant L imaginary F
    let z : Fin 4 → ℂ := fun i =>
      let b := slabStart w d h i
      novTime3ComplexSlabMark L b (by
        dsimp [b]; fin_cases i <;> simp [slabStart] <;> omega)
        (if reflectedCopy i then reflectComplexSlabMark _ F else F) U
    ((fourMarkChain L M hM d h).evalTime3 L 0
        (by rw [zero_add, fourMarkChain_span]; exact hfit) U : ℂ) =
      ∏ i, if imaginary then ((z i).im : ℂ) else ((z i).re : ℂ) := by
  intro M hM z
  rw [fourMarkChain_evalTime3_eq_product L M hM d h hfit, Fin.prod_univ_four]
  cases imaginary <;>
    simp [M, z, slabStart, reflectedCopy, componentSlab, novTime3ComplexSlabMark,
      reflectComplexSlabMark, Complex.ofReal_mul, novTime3SlabMark, novSlabMark, negSlabMark] <;> ring

/-- The four-mark envelope for a packet is a finite linear combination of
literal separated-point moments, all at the original cutoff and period. -/
theorem nativeFourMark_eq_packetMoments
    (D : YM.Family g.core) (hD : D.Makes) (v : Fin n → D.book.Token)
    {N p a w d h : ℕ}
    (x : Fin n → Site (D.side N p))
    (hg : g.core = NovSUtwo)
    (hw : SeamDisjointWindow (D.side N p) a w)
    (hv : ∀ j, D.ref (v j).1 ≤ N)
    (F : ComplexSlabMark (NovSpatialTorus (D.side N p)) w)
    (hF : ∀ U : YM.Wilson.Config g.core (D.side N p),
      novTime3ComplexSlabMark (D.side N p) a hw.hi_lt F (hg ▸ U) =
        ∏ j, D.O N p (v j).2 (x j) U)
    (hfit : 4*w+2*d+h < (D.side N p).val) (imaginary : Bool) :
    let L := D.side N p
    nativeFourMark L (β := D.beta N p) (componentSlab L imaginary F)
        (componentSlab_gaugeInvariant L imaginary F) d h hfit =
      (∑ A : Finset (Fin 4), (∏ i, componentWeight imaginary (decide (i ∉ A))) *
        (wilsonFamily D).finiteMoment N p (packetFourTokens D v A)
          (packetFourNodes L x a w d h)).re := by
  intro L
  change 4*w+2*d+h < L.val at hfit
  let Q := YM.Wilson.Config g.core L
  let μ := YM.Wilson.law g.core L (D.beta N p)
  let M := componentSlab L imaginary F
  let hM := componentSlab_gaugeInvariant L imaginary F
  let C (U : YM.Wilson.Config NovSUtwo L) :=
    (fourMarkChain L M hM d h).evalTime3 L 0 (by rw [zero_add, fourMarkChain_span]; exact hfit) U
  let z (U : Q) (i : Fin 4) : ℂ :=
    let b := slabStart w d h i
    novTime3ComplexSlabMark L b (by dsimp [b]; fin_cases i <;> simp [slabStart] <;> omega)
      (if reflectedCopy i then reflectComplexSlabMark _ F else F) (hg ▸ U)
  let k (A : Finset (Fin 4)) := ∏ i, componentWeight imaginary (decide (i ∉ A))
  let f (A : Finset (Fin 4)) (U : Q) := ∏ j,
    D.seen (packetFourTokens D v A j) (packetFourNodes L x a w d h j) U
  have hz (U : Q) (i : Fin 4) :
      z U i =
        ∏ j, D.O N p
          (if reflectedCopy i then (D.book.reflectedToken YM.timeAxis (v j)).2 else (v j).2)
          (packetNode L x a w d h i j) U := by
    let b := slabStart w d h i
    have hb : b+w < L.val := by dsimp [b]; fin_cases i <;> simp [slabStart] <;> omega
    by_cases hi : reflectedCopy i
    · simpa only [z, hi, if_pos, packetNode, b] using
        read_reflected_at_start D hD hg F v x hw hb hv hF U
    · have hread := read_at_start D hg F v x hw.hi_lt hb hF U
      dsimp only at hread
      simp only [z, if_neg hi, packetNode]
      exact hread
  have hprod (U : Q) (A : Finset (Fin 4)) :
      (∏ i, if i ∈ A then z U i else star (z U i)) = f A U := by
    unfold f
    rw [← (finProdFinEquiv (m := 4) (n := n)).prod_comp, Fintype.prod_prod_type]
    simp only [packetFourTokens, packetFourNodes, Equiv.symm_apply_apply]
    apply Finset.prod_congr rfl
    intro i _
    rw [hz]
    by_cases hi : i ∈ A
    · simp only [if_pos hi]
      apply Finset.prod_congr rfl
      intro j _
      unfold packetToken YM.Family.seen
      rw [if_pos hi]
      split
      · rename_i hr
        rw [if_pos hr]
      · rename_i hr
        rw [if_neg hr]
        rfl
    · simp only [if_neg hi, star_prod]
      apply Finset.prod_congr rfl
      intro j _
      unfold packetToken YM.Family.seen
      rw [if_neg hi]
      split
      · rename_i hr
        rw [if_pos hr]
        exact (D.reality hD (hv j) (D.book.reflectedToken YM.timeAxis (v j)).2 _ U).symm
      · rename_i hr
        rw [if_neg hr]
        exact (D.reality hD (hv j) (v j).2 _ U).symm
  have hpoint (U : Q) : (C (hg ▸ U) : ℂ) = ∑ A, k A * f A U := by
    calc
      _ = ∏ i, if imaginary then ((z U i).im : ℂ) else ((z U i).re : ℂ) :=
        fourSlab_eval_eq_components L F imaginary d h hfit (hg ▸ U)
      _ = _ := by
        rw [prod_components]
        simp only [hprod, k]
  have hInt (A : Finset (Fin 4)) : Integrable (f A) μ := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact continuous_finsetProd _ (fun j _ => D.continuousO N p
          (packetFourTokens D v A j).1 (packetFourTokens D v A j).2 _)
    · exact HasCompactSupport.of_compactSpace _
  have hMom (A : Finset (Fin 4)) :
      (wilsonFamily D).finiteMoment N p (packetFourTokens D v A) (packetFourNodes L x a w d h) =
        ∫ U, f A U ∂μ := by
    rw [YangMills.moment_eq, D.num]
  simp_rw [hMom, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun A _ => (hInt A).const_mul (k A))]
  simp_rw [← hpoint]
  exact (real_eval_integral_cast hg L (D.beta N p) C).symm


/-- The first pair is recentered at the upper packet boundary. The second
pair moves further by twice that boundary and one positive physical gap. -/
private def pairCenter {A : Type*} [AddMonoid A] (B h : A) (i : Fin 4) : A :=
  if i.val < 2 then B else B+B+B+h

private def quartetPoints (z : Points n) (hi u : ℝ) : Points (4*n) :=
  WithLp.toLp 2 fun k => WithLp.toLp 2 fun μ =>
    let (i,j) := finProdFinEquiv.symm k
    if μ = YM.timeAxis then
      pairCenter hi u i + (if reflectedCopy i then -z j μ else z j μ)
    else z j μ

private def quartetAddress (W : WilsonFamily g) (N R : ℕ)
    (z : Points n) (hi u : ℝ) (k : Fin (4*n)) : YM.Lattice.Cover :=
  fun μ =>
    let (i,j) := finProdFinEquiv.symm k
    let x := YM.Extraction.address (W.mesh N) z j μ
    let b : ℤ := ⌈hi/W.mesh N⌉ + R
    let h : ℤ := ⌈u/W.mesh N⌉
    if μ = YM.timeAxis then
      pairCenter b h i + (if reflectedCopy i then -x else x)
    else x

private def quartetNodes (W : WilsonFamily g) (N p R : ℕ)
    (z : Points n) (hi u : ℝ) : Fin (4*n) → Site (W.period p * W.denominator N) :=
  fun k => YM.Lattice.wrap _ (quartetAddress W N R z hi u k)

private theorem quartetPoints_separated (z : Points n) {lo hi u : ℝ}
    (hlo : 0 < lo) (hu : 0 < u)
    (hbox : ∀ j, lo ≤ z j YM.timeAxis ∧ z j YM.timeAxis ≤ hi)
    (hinj : Function.Injective fun j : Fin n => z j) :
    quartetPoints z hi u ∈ WilsonFamily.separated (4*n) := by
  change Function.Injective _
  intro k l he
  rcases hkj : finProdFinEquiv.symm k with ⟨i,j⟩
  rcases hls : finProdFinEquiv.symm l with ⟨r,s⟩
  have hkv : k = finProdFinEquiv (i,j) := by rw [← hkj, Equiv.apply_symm_apply]
  have hlv : l = finProdFinEquiv (r,s) := by rw [← hls, Equiv.apply_symm_apply]
  have htime := congrArg (fun X : Spacetime => X YM.timeAxis) he
  simp only [quartetPoints, WithLp.ofLp_toLp, hkj, hls] at htime
  have hiR : i = r := by
    have hj := hbox j
    have hs := hbox s
    fin_cases i <;> fin_cases r <;>
      norm_num [pairCenter, reflectedCopy] at htime ⊢ <;> linarith
  subst r
  have hjs : j = s := by
    apply hinj
    ext μ
    have hμ := congrArg (fun X : Spacetime => X μ) he
    simp only [quartetPoints, WithLp.ofLp_toLp, hkj, hls] at hμ
    by_cases hn : μ = YM.timeAxis
    · subst μ
      by_cases hr : reflectedCopy i <;> simp [hr] at htime <;> linarith
    · simpa [hn] using hμ
  rw [hkv, hlv, hjs]

private theorem quartetNodes_tendsto (W : WilsonFamily g) (R : ℕ)
    {p : ℕ} {z : Points n} {hi u : ℝ}
    (hpatch : quartetPoints z hi u ∈ Wilson.periodPatch W p (4*n)) :
    Tendsto (fun N => Wilson.nodePosition W N p (quartetNodes W N p R z hi u))
      atTop (𝓝 (quartetPoints z hi u)) := by
  apply wrappedGrid_tendsto hpatch
  refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr fun k => ?_)
  refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr fun μ => ?_)
  let i := (finProdFinEquiv.symm k).1
  let j := (finProdFinEquiv.symm k).2
  have hx : Tendsto (fun N => W.mesh N * (⌈z j μ / W.mesh N⌉ : ℝ))
      atTop (𝓝 (z j μ)) := by
    simpa only [mul_comm] using latticeTimeShift_ceiling_tendsto W (z j μ)
  have hm : Tendsto W.mesh atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp W.denominatorStrict.tendsto_atTop)
  have hR := hm.const_mul (R : ℝ)
  have hb := (latticeTimeShift_ceiling_tendsto W hi).add hR
  have hh := latticeTimeShift_ceiling_tendsto W u
  by_cases hμ : μ = YM.timeAxis
  · change Tendsto (fun N => W.mesh N * (quartetAddress W N R z hi u k μ : ℝ)) atTop
        (𝓝 (quartetPoints z hi u k μ))
    have hq (y : ℝ) (hy : Tendsto (fun N => y * (W.mesh N * (⌈z j μ / W.mesh N⌉ : ℝ)))
        atTop (𝓝 (y*z j μ))) :
        Tendsto (fun N => W.mesh N * ((pairCenter (⌈hi/W.mesh N⌉ + (R : ℤ))
          ⌈u/W.mesh N⌉ i : ℤ) : ℝ) + y * (W.mesh N * (⌈z j μ/W.mesh N⌉ : ℝ)))
          atTop (𝓝 (pairCenter hi u i + y*z j μ)) := by
      by_cases hPair : i.val < 2
      · convert hb.add hy using 1
        · funext N
          simp [pairCenter, hPair]
          ring
        · simp [pairCenter, hPair]
      · convert ((hb.add hb).add hb).add hh |>.add hy using 1
        · funext N
          simp [pairCenter, hPair]
          ring
        · simp [pairCenter, hPair]
    by_cases hi' : reflectedCopy (finProdFinEquiv.symm k).1
    · change reflectedCopy k.divNat at hi'
      convert hq (-1) (hx.const_mul (-1)) using 1
      · funext N
        simp [quartetAddress, hμ, hi', i, j, YM.Extraction.address]
        ring
      · simp [quartetPoints, hμ, hi', i, j]
    · change ¬reflectedCopy k.divNat at hi'
      convert hq 1 (hx.const_mul 1) using 1
      · funext N
        simp [quartetAddress, hμ, hi', i, j, YM.Extraction.address]
        ring
      · simp [quartetPoints, hμ, hi', i, j]
  · simpa [quartetAddress, quartetPoints, hμ, j, YM.Extraction.address, mul_comm] using hx

private theorem literal_packetFourNodes_eq_quartet (W : WilsonFamily g) {N p R : ℕ}
    (z : Points n) {hi u : ℝ} (hhi : 0 ≤ hi) (hu : 0 ≤ u)
    {a w d h : ℕ}
    (hAw : a+w = ⌈hi/W.mesh N⌉₊+R) (hd : d = 2*a)
    (hh : h = ⌈u/W.mesh N⌉₊) :
    packetFourNodes _ (roundedPointNodes W N p z) a w d h = quartetNodes W N p R z hi u := by
  funext k μ
  let i := (finProdFinEquiv.symm k).1
  let j := (finProdFinEquiv.symm k).2
  have hm : 0 < W.mesh N := by unfold WilsonFamily.mesh; positivity
  have hHi : (⌈hi/W.mesh N⌉₊ : ℤ) = ⌈hi/W.mesh N⌉ :=
    Int.natCast_ceil_eq_ceil (div_nonneg hhi hm.le)
  have hU : (⌈u/W.mesh N⌉₊ : ℤ) = ⌈u/W.mesh N⌉ :=
    Int.natCast_ceil_eq_ceil (div_nonneg hu hm.le)
  have hH : (a : ℤ)+w = ⌈hi/W.mesh N⌉+R := by
    exact_mod_cast (show ((a+w : ℕ) : ℤ) = _ by rw [hAw, Nat.cast_add, hHi])
  have hh' : (h : ℤ) = ⌈u/W.mesh N⌉ := by rwa [hh]
  change packetNode _ (roundedPointNodes W N p z) a w d h i j μ =
    (quartetAddress W N R z hi u k μ : ZMod (W.period p * W.denominator N).val)
  by_cases hμ : μ = YM.timeAxis
  · subst μ
    have hCenter (i : Fin 4) :
        (if reflectedCopy i then ((slabStart w d h i+a+w : ℕ) : ℤ)
          else (slabStart w d h i : ℤ)-a) =
          pairCenter (⌈hi/W.mesh N⌉+(R : ℤ)) ⌈u/W.mesh N⌉ i := by
      rw [← hH, ← hh', hd]
      fin_cases i <;> simp [slabStart, reflectedCopy, pairCenter] <;> ring
    have hs := congrArg (fun c : ℤ => (c : ZMod (W.period p * W.denominator N).val)) (hCenter i)
    let L := W.period p * W.denominator N
    let X := YM.Extraction.address (W.mesh N) z j YM.timeAxis
    let B := pairCenter (⌈hi/W.mesh N⌉+(R : ℤ)) ⌈u/W.mesh N⌉ i
    by_cases hr : reflectedCopy (finProdFinEquiv.symm k).1
    · simp only [packetNode, quartetAddress, ite_true, if_pos hr, signedShift,
        Wilson.timeMirror, roundedPointNodes, YM.Lattice.wrap, i, j, Pi.add_apply] at hs ⊢
      change -(X : ZMod L.val) + (((slabStart w d h i+a+w : ℕ) : ℤ) : ZMod L.val) =
        ((B + -X : ℤ) : ZMod L.val)
      rw [hs, Int.cast_add, Int.cast_neg, add_comm]
    · simp only [packetNode, quartetAddress, ite_true, if_neg hr, signedShift,
        roundedPointNodes, YM.Lattice.wrap, i, j, Pi.add_apply] at hs ⊢
      let Y : ℤ := (slabStart w d h i : ℤ)-a
      change (X : ZMod L.val) + (Y : ZMod L.val) = ((B + X : ℤ) : ZMod L.val)
      rw [hs, Int.cast_add, add_comm]
  · let L := W.period p * W.denominator N
    let X := YM.Extraction.address (W.mesh N) z j μ
    by_cases hr : reflectedCopy (finProdFinEquiv.symm k).1
    · simp only [packetNode, quartetAddress, if_neg hμ, if_pos hr, signedShift,
        Wilson.timeMirror, roundedPointNodes, YM.Lattice.wrap, i, j, Pi.add_apply]
      change (X : ZMod L.val)+0 = (X : ZMod L.val)
      exact add_zero _
    · simp only [packetNode, quartetAddress, if_neg hμ, if_neg hr, signedShift,
        roundedPointNodes, YM.Lattice.wrap, i, j, Pi.add_apply]
      change (X : ZMod L.val)+0 = (X : ZMod L.val)
      exact add_zero _


private theorem eventually_quartet_norm_le
    {run : Wilson.Construction g} (matched : PerturbativeMatching.MatchedRun run)
    {periods : ℕ → ℕ} (hp : StrictMono periods)
    (z : Points n) (hi u : ℝ) (R : ℕ)
    (hSep : quartetPoints z hi u ∈ WilsonFamily.separated (4*n))
    (tokens : Fin (4*n) → run.family.Token) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      let p := (periods ∘ (run.refine periods hp).indices) j
      ‖run.family.finiteMoment N p tokens (quartetNodes run.family N p R z hi u)‖ ≤ B := by
  let choice := run.refine periods hp
  let volumes := periods ∘ choice.indices
  let point := quartetPoints z hi u
  let b := ‖choice.hierarchy.correlation none (choice.hierarchy.project ∘ tokens) point‖
  have hInner := eventually_periodPatch (C := run.family) hSep (hp.comp choice.increasing)
  have hOuter := matchedVolume_point_tendsto (matched.refinement periods hp) tokens hSep
  refine ⟨b+1, by positivity, ?_⟩
  filter_upwards [hInner, hOuter.norm.eventually_lt_const (show b < b+1 by linarith)] with j hj hjB
  have hExact := finiteMoment_tendsto_at_fixed_point matched.fixedPeriodLimits tokens hj
    (fun N => quartetNodes run.family N (volumes j) R z hi u)
    (quartetNodes_tendsto run.family R hj)
  exact (hExact.norm.eventually_lt_const hjB).mono fun _ h => h.le

/-- The four-mark envelope is bounded for every separated packet on the
original matched Wilson cubes, first in mesh and then in period. -/
theorem eventually_nativeFourMark_packet_le
    (D : YM.Family g.core) (hD : D.Makes)
    {refine : (q : ℕ → ℕ) → StrictMono q → Wilson.VolumeChoice (wilsonFamily D)}
    (matched : PerturbativeMatching.MatchedRun ⟨wilsonFamily D, refine⟩)
    {periods : ℕ → ℕ} (hp : StrictMono periods)
    (v : Fin n → D.book.Token) (z : Points n)
    (hinj : Function.Injective fun j : Fin n => z j)
    {lo hi u : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) (hu : 0 < u)
    (hbox : ∀ j, lo ≤ z j YM.timeAxis ∧ z j YM.timeAxis ≤ hi)
    (imaginary : Bool) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      let p := (periods ∘ (refine periods hp).indices) j
      let L := D.side N p
      let h := ⌈u/(wilsonFamily D).mesh N⌉₊
      ∀ (w d : ℕ) (F : ComplexSlabMark (NovSpatialTorus L) w)
        (hfit : 4*w+2*d+h < L.val),
        NativePacketLiteralMark D v N p z lo hi w d F →
        nativeFourMark L (β := D.beta N p) (componentSlab L imaginary F)
          (componentSlab_gaugeInvariant L imaginary F) d h hfit ≤ B := by
  let R := nativePacketRadius D v
  let W := wilsonFamily D
  let J := periods ∘ (refine periods hp).indices
  let k (A : Finset (Fin 4)) := ∏ i, componentWeight imaginary (decide (i ∉ A))
  have hSep := quartetPoints_separated z hlo hu hbox hinj
  choose cap hcap hBound using fun A =>
    eventually_quartet_norm_le matched hp z hi u R hSep (packetFourTokens D v A)
  have hEach : ∀ᶠ j in atTop, ∀ A : Finset (Fin 4), ∀ᶠ N in atTop,
      ‖W.finiteMoment N (J j) (packetFourTokens D v A)
        (quartetNodes W N (J j) R z hi u)‖ ≤ cap A := by
    simpa only [Finset.eventually_all, Finset.mem_univ, true_implies] using
      (Finset.univ.eventually_all).2 (fun A _ => hBound A)
  let B := 1 + ∑ A : Finset (Fin 4), ‖k A‖ * cap A
  have hB : 0 < B := by
    have hSum : 0 ≤ ∑ A : Finset (Fin 4), ‖k A‖ * cap A :=
      Finset.sum_nonneg (fun A _ => mul_nonneg (norm_nonneg _) (hcap A).le)
    dsimp [B]
    linarith only [hSum]
  refine ⟨B, hB, ?_⟩
  filter_upwards [hEach] with j hj
  have hN : ∀ᶠ N in atTop, ∀ A : Finset (Fin 4),
      ‖W.finiteMoment N (J j) (packetFourTokens D v A)
        (quartetNodes W N (J j) R z hi u)‖ ≤ cap A := by
    simpa only [Finset.eventually_all, Finset.mem_univ, true_implies] using
      (Finset.univ.eventually_all).2 (fun A _ => hj A)
  filter_upwards [hN] with N hN'
  intro p L h w d F hfit hmark
  let a := ⌈lo/W.mesh N⌉₊-R
  let x := roundedPointNodes W N p z
  obtain ⟨hw, hd, hv, hg, hwin, hread⟩ := hmark
  change w = ⌈hi/W.mesh N⌉₊+R-a at hw
  change d = 2*a at hd
  have hab : a ≤ ⌈hi/W.mesh N⌉₊+R := by
    have hm : 0 < W.mesh N := by unfold W WilsonFamily.mesh; positivity
    have hceil : ⌈lo/W.mesh N⌉₊ ≤ ⌈hi/W.mesh N⌉₊ :=
      Nat.ceil_mono (div_le_div_of_nonneg_right hhi hm.le)
    dsimp [a]
    omega
  have hAw : a+w = ⌈hi/W.mesh N⌉₊+R := by omega
  have hNodes := literal_packetFourNodes_eq_quartet W (p := p) z (hlo.le.trans hhi) hu.le
    hAw hd (show h = ⌈u/W.mesh N⌉₊ from rfl)
  have hEq := nativeFourMark_eq_packetMoments D hD v x hg hwin hv F hread hfit imaginary
  change _ = (∑ A, k A * W.finiteMoment N p (packetFourTokens D v A)
    (packetFourNodes L x a w d h)).re at hEq
  rw [show packetFourNodes L x a w d h = quartetNodes W N p R z hi u from hNodes] at hEq
  rw [hEq]
  calc
    _ ≤ ‖∑ A, k A * W.finiteMoment N p (packetFourTokens D v A)
        (quartetNodes W N p R z hi u)‖ := Complex.re_le_norm _
    _ ≤ ∑ A, ‖k A * W.finiteMoment N p (packetFourTokens D v A)
        (quartetNodes W N p R z hi u)‖ := norm_sum_le _ _
    _ ≤ ∑ A, ‖k A‖ * cap A := by
      apply Finset.sum_le_sum
      intro A _
      exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hN' A) (norm_nonneg _))
    _ ≤ B := by dsimp [B]; linarith

#print axioms nativeFourMark_eq_packetMoments
#print axioms eventually_nativeFourMark_packet_le

end NovemberBridge.WilsonNativeWordFourMark
