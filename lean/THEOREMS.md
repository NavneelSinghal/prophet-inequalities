# Theorem index

[Free order](#free-order) · [Prophet secretary](#prophet-secretary) · [Companion](#companion) · [Supporting results](#supporting-results)

The results appear in manuscript order. The proof links open the solution files. The reference links open the matching declarations in the separate challenge modules. The numbers after filenames are source lines.

To print a statement by key, run the following command from `lean/`.

```sh
python3 -B tools/audit_statements.py --show ps/thm:main
```

## Free order

| Result | LaTeX | Lean proof | Reference | Key |
|---|---|---|---|---|
| Theorem 1 | [free-order.tex:121](../latex/free-order/free-order.tex#L121) | [Sharp.FO.sharp_free_order](ProphetSecretary/Proofs/FreeOrder.lean#L85) (FreeOrder:85) | [FreeOrder:17](ProphetSecretary/Challenge/FreeOrder.lean#L17) | fo/main |
| Lemma 2 | [free-order.tex:446](../latex/free-order/free-order.tex#L446) | [Sharp.FO.arrival](ProphetSecretary/Proofs/FreeOrder.lean#L33) (FreeOrder:33) | [FreeOrder:25](ProphetSecretary/Challenge/FreeOrder.lean#L25) | fo/arrival |
| Lemma 3 | [free-order.tex:590](../latex/free-order/free-order.tex#L590) | [Sharp.FO.speeds](ProphetSecretary/Proofs/FreeOrder.lean#L39) (FreeOrder:39) | [FreeOrder:30](ProphetSecretary/Challenge/FreeOrder.lean#L30) | fo/fp |
| Proposition 4 | [free-order.tex:766](../latex/free-order/free-order.tex#L766) | [Sharp.FO.dispersed](ProphetSecretary/Proofs/FreeOrder.lean#L72) (FreeOrder:72) | [FreeOrder:40](ProphetSecretary/Challenge/FreeOrder.lean#L40) | fo/smallclockprop |
| Lemma 5 | [free-order.tex:1052](../latex/free-order/free-order.tex#L1052) | [Sharp.FO.prefix_loss](ProphetSecretary/Proofs/FreeOrder.lean#L50) (FreeOrder:50) | [FreeOrder:51](ProphetSecretary/Challenge/FreeOrder.lean#L51) | fo/loss |
| Proposition 6 | [free-order.tex:1147](../latex/free-order/free-order.tex#L1147) | [Sharp.FO.distinguished](ProphetSecretary/Proofs/FreeOrder.lean#L78) (FreeOrder:78) | [FreeOrder:45](ProphetSecretary/Challenge/FreeOrder.lean#L45) | fo/bigclockprop |
| Lemma 7 | [free-order.tex:1909](../latex/free-order/free-order.tex#L1909) | [Sharp.FO.partition_bound](ProphetSecretary/Proofs/FreeOrder.lean#L62) (FreeOrder:62) | [FreeOrder:60](ProphetSecretary/Challenge/FreeOrder.lean#L60) | fo/partitionbound |

## Prophet secretary

| Result | LaTeX | Lean proof | Reference | Key |
|---|---|---|---|---|
| Theorem 1.1 | [intro.tex:83](../latex/secretary/intro.tex#L83) | [Sharp.PS.sharp_secretary](ProphetSecretary/Proofs/Assembly.lean#L33) (Assembly:33) | [Extremal:13](ProphetSecretary/Challenge/Extremal.lean#L13) | ps/thm:main |
| Lemma 2.2 | [intro.tex:510](../latex/secretary/intro.tex#L510) | [Sharp.PS.slots](ProphetSecretary/Proofs/Extremal.lean#L44) (Extremal:44) | [Extremal:28](ProphetSecretary/Challenge/Extremal.lean#L28) | ps/lem:slots |
| Proposition 2.3 | [intro.tex:697](../latex/secretary/intro.tex#L697) | [Sharp.PS.universal](ProphetSecretary/Proofs/Extremal.lean#L90) (Extremal:90) | [Extremal:43](ProphetSecretary/Challenge/Extremal.lean#L43) | ps/at:universal |
| Proposition 2.4 | [intro.tex:735](../latex/secretary/intro.tex#L735) | [Sharp.PS.restricted_stream](ProphetSecretary/Proofs/Extremal.lean#L77) (Extremal:77) | [Extremal:20](ProphetSecretary/Challenge/Extremal.lean#L20) | ps/thm:restricted |
| Lemma 2.5 | [intro.tex:771](../latex/secretary/intro.tex#L771) | [Sharp.PS.first_bound](ProphetSecretary/Proofs/Extremal.lean#L86) (Extremal:86) | [Extremal:25](ProphetSecretary/Challenge/Extremal.lean#L25) | ps/lem:half |
| Lemma 3.1 | [at.tex:59](../latex/secretary/at.tex#L59) | [Sharp.PS.clip](ProphetSecretary/Proofs/Extremal.lean#L113) (Extremal:113) | [Extremal:46](ProphetSecretary/Challenge/Extremal.lean#L46) | ps/at:clip |
| Lemma 3.2 | [at.tex:147](../latex/secretary/at.tex#L147) | [Sharp.PS.counts](ProphetSecretary/Proofs/Extremal.lean#L123) (Extremal:123) | [Extremal:51](ProphetSecretary/Challenge/Extremal.lean#L51) | ps/at:counts |
| Proposition 3.3 | [at.tex:244](../latex/secretary/at.tex#L244) | [Sharp.PS.compactness](ProphetSecretary/Proofs/Extremal.lean#L138) (Extremal:138) | [Extremal:60](ProphetSecretary/Challenge/Extremal.lean#L60) | ps/at:compactprop |
| Lemma 4.1 | [at.tex:504](../latex/secretary/at.tex#L504) | [Sharp.PS.time_and_stopping](ProphetSecretary/Proofs/Extremal.lean#L100) (Extremal:100) | [Extremal:64](ProphetSecretary/Challenge/Extremal.lean#L64) | ps/lem:slope |
| Lemma 4.2 | [at.tex:684](../latex/secretary/at.tex#L684) | [Sharp.PS.first_variations](ProphetSecretary/Proofs/Extremal.lean#L163) (Extremal:163) | [Extremal:73](ProphetSecretary/Challenge/Extremal.lean#L73) | ps/at:variation |
| Lemma 4.3 | [at.tex:871](../latex/secretary/at.tex#L871) | [Sharp.PS.calibration](ProphetSecretary/Proofs/Extremal.lean#L168) (Extremal:168) | [Extremal:77](ProphetSecretary/Challenge/Extremal.lean#L77) | ps/lem:cal |
| Lemma 5.1 | [at.tex:1033](../latex/secretary/at.tex#L1033) | [Sharp.PS.selection](ProphetSecretary/Proofs/Extremal.lean#L173) (Extremal:173) | [Extremal:80](ProphetSecretary/Challenge/Extremal.lean#L80) | ps/at:delete |
| Lemma 5.2 | [at.tex:1173](../latex/secretary/at.tex#L1173) | [Sharp.PS.small_amounts](ProphetSecretary/Proofs/Extremal.lean#L193) (Extremal:193) | [Extremal:87](ProphetSecretary/Challenge/Extremal.lean#L87) | ps/at:small |
| Proposition 5.3 | [at.tex:1333](../latex/secretary/at.tex#L1333) | [Sharp.PS.positive_floor](ProphetSecretary/Proofs/Extremal.lean#L202) (Extremal:202) | [Extremal:94](ProphetSecretary/Challenge/Extremal.lean#L94) | ps/at:floor |
| Theorem 5.4 | [at.tex:1575](../latex/secretary/at.tex#L1575) | [Sharp.PS.normalized](ProphetSecretary/Proofs/Extremal.lean#L212) (Extremal:212) | [Extremal:98](ProphetSecretary/Challenge/Extremal.lean#L98) | ps/thm:attain |
| Lemma 6.1 | [lift.tex:19](../latex/secretary/lift.tex#L19) | [Sharp.PS.percentile](ProphetSecretary/Proofs/Trials.lean#L59) (Trials:59) | [Trials:13](ProphetSecretary/Challenge/Trials.lean#L13) | ps/lem:rank |
| Lemma 6.2 | [lift.tex:76](../latex/secretary/lift.tex#L76) | [Sharp.PS.conditional_survival](ProphetSecretary/Proofs/Trials.lean#L31) (Trials:31) | [Trials:19](ProphetSecretary/Challenge/Trials.lean#L19) | ps/lem:survival |
| Lemma 6.3 | [lift.tex:197](../latex/secretary/lift.tex#L197) | [Sharp.PS.restore](ProphetSecretary/Proofs/Trials.lean#L41) (Trials:41) | [Trials:28](ProphetSecretary/Challenge/Trials.lean#L28) | ps/lift:restore |
| Lemma 6.4 | [lift.tex:433](../latex/secretary/lift.tex#L433) | [Sharp.PS.raise_bounds](ProphetSecretary/Proofs/Trials.lean#L46) (Trials:46) | [Trials:32](ProphetSecretary/Challenge/Trials.lean#L32) | ps/lift:two |
| Theorem 7.1 | [win.tex:29](../latex/secretary/win.tex#L29) | [Sharp.PS.window_guarantees](ProphetSecretary/Proofs/Trials.lean#L70) (Trials:70) | [Trials:82](ProphetSecretary/Challenge/Trials.lean#L82) | ps/thm:windows |
| Lemma 7.3 | [win.tex:120](../latex/secretary/win.tex#L120) | [Sharp.Windows.window_lengths](ProphetSecretary/Proofs/Windows.lean#L23) (Windows:23) | [Windows:15](ProphetSecretary/Challenge/Windows.lean#L15) | ps/win:exist |
| Lemma 7.4 | [win.tex:483](../latex/secretary/win.tex#L483) | [Sharp.Windows.order_masses](ProphetSecretary/Proofs/Windows.lean#L29) (Windows:29) | [Windows:20](ProphetSecretary/Challenge/Windows.lean#L20) | ps/win:order |
| Lemma 7.5 | [win.tex:760](../latex/secretary/win.tex#L760) | [Sharp.Windows.winning_key](ProphetSecretary/Proofs/Windows.lean#L42) (Windows:42) | [Windows:30](ProphetSecretary/Challenge/Windows.lean#L30) | ps/win:rank |
| Lemma 7.6 | [win.tex:879](../latex/secretary/win.tex#L879) | [Sharp.Windows.variation](ProphetSecretary/Proofs/Windows.lean#L50) (Windows:50) | [Windows:37](ProphetSecretary/Challenge/Windows.lean#L37) | ps/win:variation |
| Lemma 7.7 | [win.tex:1060](../latex/secretary/win.tex#L1060) | [Sharp.Windows.constant_tail](ProphetSecretary/Proofs/Windows.lean#L73) (Windows:73) | [Windows:52](ProphetSecretary/Challenge/Windows.lean#L52) | ps/win:single |
| Lemma 7.8 | [win.tex:1357](../latex/secretary/win.tex#L1357) | [Sharp.Windows.decreasing_tail](ProphetSecretary/Proofs/Windows.lean#L82) (Windows:82) | [Windows:60](ProphetSecretary/Challenge/Windows.lean#L60) | ps/win:grid |
| Lemma 7.9 | [win.tex:1481](../latex/secretary/win.tex#L1481) | [Sharp.Windows.finite_windows](ProphetSecretary/Proofs/Windows.lean#L89) (Windows:89) | [Windows:66](ProphetSecretary/Challenge/Windows.lean#L66) | ps/win:finite |
| Lemma 8.1 | [contact.tex:9](../latex/secretary/contact.tex#L9) | [Sharp.PS.contact](ProphetSecretary/Proofs/Trials.lean#L76) (Trials:76) | [Trials:41](ProphetSecretary/Challenge/Trials.lean#L41) | ps/lem:contact |
| Lemma 8.3 | [cap.tex:102](../latex/secretary/cap.tex#L102) | [Sharp.PS.first_offer](ProphetSecretary/Proofs/Trials.lean#L88) (Trials:88) | [Trials:52](ProphetSecretary/Challenge/Trials.lean#L52) | ps/lem:first |
| Lemma 8.4 | [cap.tex:215](../latex/secretary/cap.tex#L215) | [Sharp.PS.cutoff](ProphetSecretary/Proofs/Trials.lean#L104) (Trials:104) | [Trials:61](ProphetSecretary/Challenge/Trials.lean#L61) | ps/lem:cutoff |
| Lemma 8.5 | [cap.tex:346](../latex/secretary/cap.tex#L346) | [Sharp.PS.minimum_mass](ProphetSecretary/Proofs/Trials.lean#L110) (Trials:110) | [Trials:66](ProphetSecretary/Challenge/Trials.lean#L66) | ps/lem:mass |
| Corollary 8.6 | [cap.tex:536](../latex/secretary/cap.tex#L536) | [Sharp.PS.remaining_rates](ProphetSecretary/Proofs/Trials.lean#L130) (Trials:130) | [Trials:70](ProphetSecretary/Challenge/Trials.lean#L70) | ps/cap:remaining |
| Lemma 8.7 | [cap.tex:567](../latex/secretary/cap.tex#L567) | [Sharp.PS.truncated_moment](ProphetSecretary/Proofs/Trials.lean#L146) (Trials:146) | [Trials:74](ProphetSecretary/Challenge/Trials.lean#L74) | ps/lem:moment |
| Lemma 9.1 | [ran.tex:3](../latex/secretary/ran.tex#L3) | [Sharp.PS.constant_distinguished](ProphetSecretary/Proofs/Assembly.lean#L19) (Assembly:19) | [Trials:87](ProphetSecretary/Challenge/Trials.lean#L87) | ps/lem:ranbase |
| Lemma 9.2 | [ran.tex:270](../latex/secretary/ran.tex#L270) | [Sharp.Prices.conditional_ratio](ProphetSecretary/Proofs/Prices.lean#L76) (Prices:76) | [Prices:58](ProphetSecretary/Challenge/Prices.lean#L58) | ps/ran:ratio |
| Lemma 9.3 | [ran.tex:565](../latex/secretary/ran.tex#L565) | [Sharp.Prices.area](ProphetSecretary/Proofs/Prices.lean#L26) (Prices:26) | [Prices:13](ProphetSecretary/Challenge/Prices.lean#L13) | ps/ran:area |
| Lemma 9.4 | [ran.tex:773](../latex/secretary/ran.tex#L773) | [Sharp.Prices.price_approximation](ProphetSecretary/Proofs/Prices.lean#L37) (Prices:37) | [Prices:23](ProphetSecretary/Challenge/Prices.lean#L23) | ps/ran:slots |
| Lemma 9.5 | [ran.tex:897](../latex/secretary/ran.tex#L897) | [Sharp.Prices.crossings](ProphetSecretary/Proofs/Prices.lean#L47) (Prices:47) | [Prices:32](ProphetSecretary/Challenge/Prices.lean#L32) | ps/ran:density |
| Lemma 9.6 | [ran.tex:1027](../latex/secretary/ran.tex#L1027) | [Sharp.Prices.movement](ProphetSecretary/Proofs/Prices.lean#L57) (Prices:57) | [Prices:41](ProphetSecretary/Challenge/Prices.lean#L41) | ps/ran:movement |
| Lemma 9.7 | [ran.tex:1188](../latex/secretary/ran.tex#L1188) | [Sharp.Prices.ordinary_density](ProphetSecretary/Proofs/Prices.lean#L70) (Prices:70) | [Prices:53](ProphetSecretary/Challenge/Prices.lean#L53) | ps/ran:combined |
| Lemma 9.8 | [ran.tex:1434](../latex/secretary/ran.tex#L1434) | [Sharp.Prices.early_selection](ProphetSecretary/Proofs/Prices.lean#L83) (Prices:83) | [Prices:64](ProphetSecretary/Challenge/Prices.lean#L64) | ps/ran:compare |
| Lemma 9.9 | [ran.tex:1697](../latex/secretary/ran.tex#L1697) | [Sharp.Prices.incompatible](ProphetSecretary/Proofs/Prices.lean#L88) (Prices:88) | [Prices:68](ProphetSecretary/Challenge/Prices.lean#L68) | ps/ran:finite |
| Theorem 10.1 | [fix.tex:21](../latex/secretary/fix.tex#L21) | [Sharp.PS.ordinary_excess](ProphetSecretary/Proofs/Assembly.lean#L23) (Assembly:23) | [Trials:90](ProphetSecretary/Challenge/Trials.lean#L90) | ps/thm:fixed |
| Lemma 10.2 | [fix.tex:254](../latex/secretary/fix.tex#L254) | [Sharp.Fixed.endpoints](ProphetSecretary/Proofs/FixedOffer.lean#L68) (FixedOffer:68) | [FixedOffer:37](ProphetSecretary/Challenge/FixedOffer.lean#L37) | ps/fix:cutnum |
| Lemma 10.3 | [fix.tex:594](../latex/secretary/fix.tex#L594) | [Sharp.Fixed.copy_value](ProphetSecretary/Proofs/FixedOffer.lean#L28) (FixedOffer:28) | [FixedOffer:13](ProphetSecretary/Challenge/FixedOffer.lean#L13) | ps/fix:tel |
| Lemma 10.4 | [fix.tex:761](../latex/secretary/fix.tex#L761) | [Sharp.Fixed.pair_loss](ProphetSecretary/Proofs/FixedOffer.lean#L47) (FixedOffer:47) | [FixedOffer:27](ProphetSecretary/Challenge/FixedOffer.lean#L27) | ps/fix:minloss |
| Lemma 10.5 | [fix.tex:831](../latex/secretary/fix.tex#L831) | [Sharp.Fixed.log_loss](ProphetSecretary/Proofs/FixedOffer.lean#L54) (FixedOffer:54) | [FixedOffer:31](ProphetSecretary/Challenge/FixedOffer.lean#L31) | ps/fix:logloss |
| Lemma 10.6 | [fix.tex:1111](../latex/secretary/fix.tex#L1111) | [Sharp.Fixed.variation_gain](ProphetSecretary/Proofs/FixedOffer.lean#L36) (FixedOffer:36) | [FixedOffer:20](ProphetSecretary/Challenge/FixedOffer.lean#L20) | ps/fix:variance |
| Proposition 11.1 | [fix.tex:1431](../latex/secretary/fix.tex#L1431) | [Sharp.Fixed.by_rank](ProphetSecretary/Proofs/FixedOffer.lean#L90) (FixedOffer:90) | [FixedOffer:56](ProphetSecretary/Challenge/FixedOffer.lean#L56) | ps/prop:direct |
| Lemma 11.2 | [fix.tex:1507](../latex/secretary/fix.tex#L1507) | [Sharp.Fixed.direct_integral](ProphetSecretary/Proofs/FixedOffer.lean#L99) (FixedOffer:99) | [FixedOffer:64](ProphetSecretary/Challenge/FixedOffer.lean#L64) | ps/fix:directcheck |
| Lemma 12.1 | [fix.tex:1691](../latex/secretary/fix.tex#L1691) | [Sharp.Fixed.parameters](ProphetSecretary/Proofs/FixedOffer.lean#L76) (FixedOffer:76) | [FixedOffer:44](ProphetSecretary/Challenge/FixedOffer.lean#L44) | ps/fix:params |
| Lemma 12.2 | [fix.tex:1854](../latex/secretary/fix.tex#L1854) | [Sharp.Fixed.central_comparison](ProphetSecretary/Proofs/FixedOffer.lean#L81) (FixedOffer:81) | [FixedOffer:48](ProphetSecretary/Challenge/FixedOffer.lean#L48) | ps/fix:centralcheck |
| Corollary 13.1 | [conclusion.tex:47](../latex/secretary/conclusion.tex#L47) | [Sharp.PS.finite_approximations](ProphetSecretary/Proofs/Assembly.lean#L41) (Assembly:41) | [Trials:96](ProphetSecretary/Challenge/Trials.lean#L96) | ps/cor:finiteapprox |

## Companion

| Result | LaTeX | Lean proof | Reference | Key |
|---|---|---|---|---|
| Theorem 1.1 | [prophet-secretary-with-one-deterministic-offer-and-iid-random-offers.tex:158](../latex/companion/prophet-secretary-with-one-deterministic-offer-and-iid-random-offers.tex#L158) | [Sharp.IID.sharp_ratio](ProphetSecretary/Proofs/Companion.lean#L179) (Companion:179) | [Companion:13](ProphetSecretary/Challenge/Companion.lean#L13) | iid/thm:main |
| Theorem 1.2 | [prophet-secretary-with-one-deterministic-offer-and-iid-random-offers.tex:173](../latex/companion/prophet-secretary-with-one-deterministic-offer-and-iid-random-offers.tex#L173) | [Sharp.IID.finite_horizons](ProphetSecretary/Proofs/Companion.lean#L197) (Companion:197) | [Companion:18](ProphetSecretary/Challenge/Companion.lean#L18) | iid/thm:finite |
| Proposition 2.1 | [preliminaries.tex:27](../latex/companion/preliminaries.tex#L27) | [Sharp.IID.one](ProphetSecretary/Proofs/Companion.lean#L33) (Companion:33) | [Companion:24](ProphetSecretary/Challenge/Companion.lean#L24) | iid/prop:one |
| Lemma 2.2 | [preliminaries.tex:151](../latex/companion/preliminaries.tex#L151) | [Sharp.IID.reduction](ProphetSecretary/Proofs/Companion.lean#L36) (Companion:36) | [Companion:27](ProphetSecretary/Challenge/Companion.lean#L27) | iid/lem:reduce |
| Lemma 2.3 | [preliminaries.tex:214](../latex/companion/preliminaries.tex#L214) | [Sharp.IID.insertion](ProphetSecretary/Proofs/Companion.lean#L50) (Companion:50) | [Companion:39](ProphetSecretary/Challenge/Companion.lean#L39) | iid/lem:insert |
| Lemma 2.4 | [preliminaries.tex:293](../latex/companion/preliminaries.tex#L293) | [Sharp.IID.poisson_bellman](ProphetSecretary/Proofs/Companion.lean#L60) (Companion:60) | [Companion:48](ProphetSecretary/Challenge/Companion.lean#L48) | iid/lem:poissonbellman |
| Proposition 3.1 | [finite-poisson-comparison.tex:19](../latex/companion/finite-poisson-comparison.tex#L19) | [Sharp.IID.finite_to_poisson](ProphetSecretary/Proofs/Companion.lean#L72) (Companion:72) | [Companion:59](ProphetSecretary/Challenge/Companion.lean#L59) | iid/prop:finite |
| Proposition 3.2 | [finite-poisson-comparison.tex:338](../latex/companion/finite-poisson-comparison.tex#L338) | [Sharp.IID.poisson_to_finite](ProphetSecretary/Proofs/Companion.lean#L76) (Companion:76) | [Companion:62](ProphetSecretary/Challenge/Companion.lean#L62) | iid/prop:reverse |
| Corollary 3.3 | [finite-poisson-comparison.tex:400](../latex/companion/finite-poisson-comparison.tex#L400) | [Sharp.IID.equivalent](ProphetSecretary/Proofs/Companion.lean#L81) (Companion:81) | [Companion:66](ProphetSecretary/Challenge/Companion.lean#L66) | iid/cor:equal |
| Proposition 4.1 | [upper-bound.tex:2](../latex/companion/upper-bound.tex#L2) | [Sharp.IID.upper_bound](ProphetSecretary/Proofs/Companion.lean#L85) (Companion:85) | [Companion:69](ProphetSecretary/Challenge/Companion.lean#L69) | iid/prop:upper |
| Lemma 5.1 | [lower-bound.tex:23](../latex/companion/lower-bound.tex#L23) | [Sharp.IID.rank_criterion](ProphetSecretary/Proofs/Companion.lean#L93) (Companion:93) | [Companion:72](ProphetSecretary/Challenge/Companion.lean#L72) | iid/lem:rank |
| Lemma 5.2 | [lower-bound.tex:95](../latex/companion/lower-bound.tex#L95) | [Sharp.IID.mass](ProphetSecretary/Proofs/Companion.lean#L102) (Companion:102) | [Companion:78](ProphetSecretary/Challenge/Companion.lean#L78) | iid/lem:mass |
| Proposition 5.3 | [lower-bound.tex:139](../latex/companion/lower-bound.tex#L139) | [Sharp.IID.all_rates](ProphetSecretary/Proofs/Companion.lean#L116) (Companion:116) | [Companion:86](ProphetSecretary/Challenge/Companion.lean#L86) | iid/prop:all-rates |
| Proposition 5.4 | [lower-bound.tex:673](../latex/companion/lower-bound.tex#L673) | [Sharp.IID.localize](ProphetSecretary/Proofs/Companion.lean#L122) (Companion:122) | [Companion:90](ProphetSecretary/Challenge/Companion.lean#L90) | iid/prop:localize |
| Corollary 6.1 | [finite-horizons.tex:18](../latex/companion/finite-horizons.tex#L18) | [Sharp.IID.horizon](ProphetSecretary/Proofs/Companion.lean#L140) (Companion:140) | [Companion:94](ProphetSecretary/Challenge/Companion.lean#L94) | iid/cor:horizon |
| Proposition 6.2 | [finite-horizons.tex:154](../latex/companion/finite-horizons.tex#L154) | [Sharp.IID.finite_dimensional](ProphetSecretary/Proofs/Companion.lean#L167) (Companion:167) | [Companion:98](ProphetSecretary/Challenge/Companion.lean#L98) | iid/prop:lp |
| Proposition 6.3 | [finite-horizons.tex:359](../latex/companion/finite-horizons.tex#L359) | [Sharp.IID.two](ProphetSecretary/Proofs/Companion.lean#L172) (Companion:172) | [Companion:102](ProphetSecretary/Challenge/Companion.lean#L102) | iid/prop:two |
| Proposition 6.4 | [finite-horizons.tex:514](../latex/companion/finite-horizons.tex#L514) | [Sharp.IID.three](ProphetSecretary/Proofs/Companion.lean#L175) (Companion:175) | [Companion:105](ProphetSecretary/Challenge/Companion.lean#L105) | iid/prop:three |

## Supporting results

| Result | LaTeX | Lean proof | Reference | Key |
|---|---|---|---|---|
| Root bracket | — | [Sharp.FO.root_spec](ProphetSecretary/Proofs/FreeOrder.lean#L26) (FreeOrder:26) | [FreeOrder:13](ProphetSecretary/Challenge/FreeOrder.lean#L13) | extra/root |
| Finite Bellman recursion | — | [Sharp.PS.bellman_value](ProphetSecretary/Proofs/Finite.lean#L13) (Finite:13) | [Extremal:16](ProphetSecretary/Challenge/Extremal.lean#L16) | extra/finiteBellman |

