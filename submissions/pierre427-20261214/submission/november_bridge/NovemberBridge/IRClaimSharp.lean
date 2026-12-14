import NovemberBridge.IRClaimSharpCore
import NovemberBridge.IRClaimSharpWilson

/-! # Sharp IR claim: entry point

Collects the sharp-influence version of the IR claim.

* `IRClaimSharpTarget`: `mixOsc`, `influenceRow`, `influenceNorm`, and the Props `IRClaimSharp`,
  `UVClaimSharp`.
* `IRClaimSharpDobrushin`: `heatBathTV_le_sharpMat` (torus side `N > 2r`),
  `sharpMat_row_sum_le` (`≤ influenceNorm`), `influenceNorm_le_half_dobrushinNorm`.
* `IRClaimSharpCore`: `irClaimSharp_eventually` (`influenceNorm h ≤ ρ < 1`,
  `Σ linkOsc h ≤ L`), `uvClaimSharp_of_uvClaim`, `uniformGap_of_uvClaim_sharp`.
* `IRClaimSharpWilson`: `influenceNorm (wilsonDensity β) ≤ 18 tanh β`, and
  `wilson_irClaim_eventually` for `0 ≤ β < artanh(1/18)`.

scope: "exploratory_research". classification: aggregation module.
-/

#print axioms NovemberBridge.IRSharp.heatBathTV_le_sharpMat
#print axioms NovemberBridge.IRSharp.sharpMat_row_sum_le
#print axioms NovemberBridge.IRSharp.influenceNorm_le_half_dobrushinNorm
#print axioms NovemberBridge.IRSharp.irClaimSharp_eventually
#print axioms NovemberBridge.IRSharp.uvClaimSharp_of_uvClaim
#print axioms NovemberBridge.IRSharp.uniformGap_of_uvClaim_sharp
#print axioms NovemberBridge.IRSharp.influenceNorm_wilsonDensity_le
#print axioms NovemberBridge.IRSharp.wilson_irClaim_eventually
