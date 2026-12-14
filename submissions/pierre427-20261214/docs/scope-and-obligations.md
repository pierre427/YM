# Scope, discoveries, and open obligations

This note separates what is formalized in Lean (`v4.32.0`, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`) from what remains open.

## 1. Formalized bridges and reductions

- **October Wightman gap equivalence (`OctoberBridge.WightmanGapCriterion`, `SelectedPhaseGram`, `WilsonPhaseTransport`):**
  - `massGap_iff_fieldWord_firstDiff` equates a Wightman spectral gap $M > 0$ with an eventual common-rate bound on first differences of energy Laplace data for smeared field words.
  - Zero-momentum and zero-energy vacuum projection alignment (`projection_zeroEnergy_eq_zeroMomentum`, `energyMeasure_zero`).
  - Selected-chamber Gram attachment (`laplace_eq_selected_heat_pairing`, `final_massGap_of_selected_word_firstDiff`).
- **November four-offset finite-moment reduction (`NovemberBridge.MatchedFiniteMomentGapReduction`, `ReflectionCompatiblePointReturns`):**
  - Reduces a spectral gap on the native selected actor to `HasRoundedFourOffsetBound` on literal rounded finite-volume Wilson moments in mesh-then-period limit order.
  - `PublishedReceipts/PublishedNativeReadout.lean` (out-of-gate) binds the generic criterion to the exact published November actor (`readout`, `matchesActor`).
- **4D SU(2) cube-seed doubling criterion (`NovemberBridge.CubeDeficitCore`, `HistoryFreeEnergyComparison`):**
  - **Attribution:** The finite-volume cube-seed doubling criterion and `(S1)/(S2)` reference-cutoff split are the 4D SU(2) gauge transcription of OpenAI's 2D $O(4)$ (*Sharp mass bounds for the two-dimensional O(4) model*, 2026-09-23) and 2D $O(3)$ (*The canonical massive continuum limit of the two-dimensional O(3) model*, 2026-10-04) papers. Our contributions are the 4D gauge forms, explicit constants, and Lean proofs (`cubeDeficit_doubling_sharp`, `physicalGap_of_cubeDeficit_sharp`, `matched_massGap_of_cubeSeed_sharp`, `matched_massGap_of_reference_and_comparison`).
- **4D SU(2) finite-volume and multiscale analytic core (`MathIR.YM`):**
  - Curated 586-module closure covering Balaban multiscale / block-spin small-field and exterior-screening bridges (`BalabanWallBreakerMasterBridge`, `BlockSpinWilsonFullSmallFieldMasterBridge`), all-$\beta$ smeared/strong-coupling bridges (`SU2AllBetaSmearedAndStrongCouplingMasterBridge`), local ground-state ratio removal of the volume factor (`SU2GroundStateLocalRatioBridge`), Casimir scaling and $\mathbb{Z}_2$ $N$-ality parity (`SU2CasimirScalingAndNalityParityBridge`), and Cornell potential / Bachas concavity / Sommer scale bridges (`SU2CornellPotentialBachasConcavityAndSommerScaleBridge`).

## 2. Proved obstructions and retired routes

- **Constant & vanishing-oscillation obstructions (`NovemberBridge.ConstantInsertionObstruction`):** Excludes constructions whose insertions eventually ignore the link configuration or whose configuration oscillation vanishes uniformly at fine meshes.
- **Level-zero contrast obstruction (`NovemberBridge.HistoryLevelZeroContrast`):** `contrast_eq_bare`, `contrast_split`, and `lawful_data_do_not_bound_contrast` prove that the November `Lawful`/`Conv` bounds cannot control the doubling contrast when period-tuned couplings $\beta(N,p)$ leave an uncancelled extensive vacuum-energy difference $16|\mathrm{sites}_p|(v_p - v_q)$.
- **Retired routes (screened against massless Maxwell):**
  - *Fibre-variance coercivity*: straight-link blocking pushes the IR into the fibre via perimeter self-energy, while smoothed blocking is purely UV and satisfied by massless Maxwell.
  - *Route B multiscale curvature*: round-$S^3$ chart curvature produces a spurious $O(1)$ inverse-rate budget even on massless Maxwell's flat modes.

## 3. Open IR-to-UV wall on the November matched run

The single remaining critical-path target is `YM-November-cube-seed-on-matched-run = (S2) + (S1)`:

1. **(S2) — UV cutoff-uniform free-energy comparison (open, UV):** Along a period-independent coupling schedule $\bar\beta_N$, establish bulk vacuum-constant cancellation (exact or $o(1/\mathrm{vol})$) and
   $$|\mathrm{cubeDeficit}(L\,d_N/d_K,\bar\beta_N) - \mathrm{cubeDeficit}(L,\bar\beta_K)| \le C\,(a_K L)^4\,a_K^c$$
   uniformly in $N \ge K \ge K_0$.
2. **(S1) — IR fixed-coupling weak-coupling lattice seed (open, IR):** Establish
   $$\mathrm{cubeDeficit}(L_{K_0},\bar\beta_{K_0}) + C\,(a_{K_0}L_{K_0})^4\,a_{K_0}^c \le 1/200.$$
   Because every coupling on the matched run satisfies $\beta > e^{13.5}/2$ (`run_beta_gt`), strong-coupling or $e^{c\beta}$ bounds cannot reach it. Balancing the S2 error against one-loop scaling ($a^{-1}\sim e^{\beta/s}$, $s=11/(3\pi^2)$) requires an a priori mixing length $X(\beta)\sim e^{\gamma\beta}$ with $\gamma < (1+c/4)/s \approx 2.69(1+c/4)$ ($\approx 4.04$ at $c=2$). Since `cubeDeficit <= 1/200` forces every excited transfer energy on the box to be $\ge \log 2 / L$, **(S1) is a quantitative weak-coupling 4D SU(2) box-gap theorem** and remains open.
