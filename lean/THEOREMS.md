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
| Theorem 1 | [free-order.tex:100](../latex/free-order/free-order.tex#L100) | [Sharp.FO.sharp_free_order](ProphetSecretary/Proofs/FreeOrder.lean#L85) (FreeOrder:85) | [FreeOrder:17](ProphetSecretary/Challenge/FreeOrder.lean#L17) | fo/main |
| Lemma 2 | [free-order.tex:410](../latex/free-order/free-order.tex#L410) | [Sharp.FO.arrival](ProphetSecretary/Proofs/FreeOrder.lean#L33) (FreeOrder:33) | [FreeOrder:25](ProphetSecretary/Challenge/FreeOrder.lean#L25) | fo/arrival |
| Lemma 3 | [free-order.tex:531](../latex/free-order/free-order.tex#L531) | [Sharp.FO.speeds](ProphetSecretary/Proofs/FreeOrder.lean#L39) (FreeOrder:39) | [FreeOrder:30](ProphetSecretary/Challenge/FreeOrder.lean#L30) | fo/fp |
| Proposition 4 | [free-order.tex:658](../latex/free-order/free-order.tex#L658) | [Sharp.FO.dispersed](ProphetSecretary/Proofs/FreeOrder.lean#L72) (FreeOrder:72) | [FreeOrder:40](ProphetSecretary/Challenge/FreeOrder.lean#L40) | fo/smallclockprop |
| Proposition 5 | [free-order.tex:670](../latex/free-order/free-order.tex#L670) | [Sharp.FO.distinguished](ProphetSecretary/Proofs/FreeOrder.lean#L78) (FreeOrder:78) | [FreeOrder:45](ProphetSecretary/Challenge/FreeOrder.lean#L45) | fo/bigclockprop |
| Lemma 6 | [free-order.tex:995](../latex/free-order/free-order.tex#L995) | [Sharp.FO.prefix_loss](ProphetSecretary/Proofs/FreeOrder.lean#L50) (FreeOrder:50) | [FreeOrder:51](ProphetSecretary/Challenge/FreeOrder.lean#L51) | fo/loss |
| Lemma 7 | [free-order.tex:1721](../latex/free-order/free-order.tex#L1721) | [Sharp.FO.partition_bound](ProphetSecretary/Proofs/FreeOrder.lean#L62) (FreeOrder:62) | [FreeOrder:60](ProphetSecretary/Challenge/FreeOrder.lean#L60) | fo/partitionbound |

## Prophet secretary

| Result | LaTeX | Lean proof | Reference | Key |
|---|---|---|---|---|
| Theorem 1.1 | [intro.tex:39](../latex/secretary/intro.tex#L39) | [Sharp.PS.sharp_secretary](ProphetSecretary/Proofs/Assembly.lean#L33) (Assembly:33) | [Extremal:13](ProphetSecretary/Challenge/Extremal.lean#L13) | ps/thm:main |
| Proposition 2.1 | [intro.tex:216](../latex/secretary/intro.tex#L216) | [Sharp.PS.restricted_stream](ProphetSecretary/Proofs/Extremal.lean#L77) (Extremal:77) | [Extremal:20](ProphetSecretary/Challenge/Extremal.lean#L20) | ps/thm:restricted |
| Lemma 2.2 | [intro.tex:271](../latex/secretary/intro.tex#L271) | [Sharp.PS.first_bound](ProphetSecretary/Proofs/Extremal.lean#L86) (Extremal:86) | [Extremal:25](ProphetSecretary/Challenge/Extremal.lean#L25) | ps/lem:half |
| Lemma 4.1 | [at.tex:148](../latex/secretary/at.tex#L148) | [Sharp.PS.slots](ProphetSecretary/Proofs/Extremal.lean#L44) (Extremal:44) | [Extremal:28](ProphetSecretary/Challenge/Extremal.lean#L28) | ps/lem:slots |
| Proposition 4.2 | [at.tex:315](../latex/secretary/at.tex#L315) | [Sharp.PS.universal](ProphetSecretary/Proofs/Extremal.lean#L90) (Extremal:90) | [Extremal:43](ProphetSecretary/Challenge/Extremal.lean#L43) | ps/at:universal |
| Lemma 4.3 | [at.tex:359](../latex/secretary/at.tex#L359) | [Sharp.PS.clip](ProphetSecretary/Proofs/Extremal.lean#L113) (Extremal:113) | [Extremal:46](ProphetSecretary/Challenge/Extremal.lean#L46) | ps/at:clip |
| Lemma 4.4 | [at.tex:434](../latex/secretary/at.tex#L434) | [Sharp.PS.counts](ProphetSecretary/Proofs/Extremal.lean#L123) (Extremal:123) | [Extremal:51](ProphetSecretary/Challenge/Extremal.lean#L51) | ps/at:counts |
| Proposition 4.5 | [at.tex:516](../latex/secretary/at.tex#L516) | [Sharp.PS.compactness](ProphetSecretary/Proofs/Extremal.lean#L138) (Extremal:138) | [Extremal:60](ProphetSecretary/Challenge/Extremal.lean#L60) | ps/at:compactprop |
| Lemma 5.1 | [at.tex:750](../latex/secretary/at.tex#L750) | [Sharp.PS.time_and_stopping](ProphetSecretary/Proofs/Extremal.lean#L100) (Extremal:100) | [Extremal:64](ProphetSecretary/Challenge/Extremal.lean#L64) | ps/lem:slope |
| Lemma 5.2 | [at.tex:910](../latex/secretary/at.tex#L910) | [Sharp.PS.first_variations](ProphetSecretary/Proofs/Extremal.lean#L163) (Extremal:163) | [Extremal:73](ProphetSecretary/Challenge/Extremal.lean#L73) | ps/at:variation |
| Lemma 5.3 | [at.tex:1097](../latex/secretary/at.tex#L1097) | [Sharp.PS.calibration](ProphetSecretary/Proofs/Extremal.lean#L168) (Extremal:168) | [Extremal:77](ProphetSecretary/Challenge/Extremal.lean#L77) | ps/lem:cal |
| Lemma 5.5 | [at.tex:1191](../latex/secretary/at.tex#L1191) | [Sharp.PS.selection](ProphetSecretary/Proofs/Extremal.lean#L173) (Extremal:173) | [Extremal:80](ProphetSecretary/Challenge/Extremal.lean#L80) | ps/at:delete |
| Lemma 5.6 | [at.tex:1308](../latex/secretary/at.tex#L1308) | [Sharp.PS.small_amounts](ProphetSecretary/Proofs/Extremal.lean#L193) (Extremal:193) | [Extremal:87](ProphetSecretary/Challenge/Extremal.lean#L87) | ps/at:small |
| Proposition 5.7 | [at.tex:1452](../latex/secretary/at.tex#L1452) | [Sharp.PS.positive_floor](ProphetSecretary/Proofs/Extremal.lean#L202) (Extremal:202) | [Extremal:94](ProphetSecretary/Challenge/Extremal.lean#L94) | ps/at:floor |
| Theorem 5.8 | [at.tex:1649](../latex/secretary/at.tex#L1649) | [Sharp.PS.normalized](ProphetSecretary/Proofs/Extremal.lean#L212) (Extremal:212) | [Extremal:98](ProphetSecretary/Challenge/Extremal.lean#L98) | ps/thm:attain |
| Lemma 6.1 | [lift.tex:18](../latex/secretary/lift.tex#L18) | [Sharp.PS.percentile](ProphetSecretary/Proofs/Trials.lean#L59) (Trials:59) | [Trials:13](ProphetSecretary/Challenge/Trials.lean#L13) | ps/lem:rank |
| Lemma 6.2 | [lift.tex:59](../latex/secretary/lift.tex#L59) | [Sharp.PS.conditional_survival](ProphetSecretary/Proofs/Trials.lean#L31) (Trials:31) | [Trials:19](ProphetSecretary/Challenge/Trials.lean#L19) | ps/lem:survival |
| Lemma 6.3 | [lift.tex:174](../latex/secretary/lift.tex#L174) | [Sharp.PS.restore](ProphetSecretary/Proofs/Trials.lean#L41) (Trials:41) | [Trials:28](ProphetSecretary/Challenge/Trials.lean#L28) | ps/lift:restore |
| Lemma 6.4 | [lift.tex:357](../latex/secretary/lift.tex#L357) | [Sharp.PS.raise_bounds](ProphetSecretary/Proofs/Trials.lean#L46) (Trials:46) | [Trials:32](ProphetSecretary/Challenge/Trials.lean#L32) | ps/lift:two |
| Theorem 7.1 | [win.tex:14](../latex/secretary/win.tex#L14) | [Sharp.PS.window_guarantees](ProphetSecretary/Proofs/Trials.lean#L70) (Trials:70) | [Trials:82](ProphetSecretary/Challenge/Trials.lean#L82) | ps/thm:windows |
| Lemma 7.3 | [win.tex:142](../latex/secretary/win.tex#L142) | [Sharp.Windows.window_lengths](ProphetSecretary/Proofs/Windows.lean#L23) (Windows:23) | [Windows:15](ProphetSecretary/Challenge/Windows.lean#L15) | ps/win:exist |
| Lemma 7.4 | [win.tex:437](../latex/secretary/win.tex#L437) | [Sharp.Windows.order_masses](ProphetSecretary/Proofs/Windows.lean#L29) (Windows:29) | [Windows:20](ProphetSecretary/Challenge/Windows.lean#L20) | ps/win:order |
| Lemma 7.5 | [win.tex:617](../latex/secretary/win.tex#L617) | [Sharp.Windows.winning_key](ProphetSecretary/Proofs/Windows.lean#L42) (Windows:42) | [Windows:30](ProphetSecretary/Challenge/Windows.lean#L30) | ps/win:rank |
| Lemma 7.6 | [win.tex:730](../latex/secretary/win.tex#L730) | [Sharp.Windows.variation](ProphetSecretary/Proofs/Windows.lean#L50) (Windows:50) | [Windows:37](ProphetSecretary/Challenge/Windows.lean#L37) | ps/win:variation |
| Lemma 7.7 | [win.tex:867](../latex/secretary/win.tex#L867) | [Sharp.Windows.constant_tail](ProphetSecretary/Proofs/Windows.lean#L73) (Windows:73) | [Windows:52](ProphetSecretary/Challenge/Windows.lean#L52) | ps/win:single |
| Lemma 7.8 | [win.tex:1128](../latex/secretary/win.tex#L1128) | [Sharp.Windows.decreasing_tail](ProphetSecretary/Proofs/Windows.lean#L82) (Windows:82) | [Windows:60](ProphetSecretary/Challenge/Windows.lean#L60) | ps/win:grid |
| Lemma 7.9 | [win.tex:1239](../latex/secretary/win.tex#L1239) | [Sharp.Windows.finite_windows](ProphetSecretary/Proofs/Windows.lean#L89) (Windows:89) | [Windows:66](ProphetSecretary/Challenge/Windows.lean#L66) | ps/win:finite |
| Lemma 8.1 | [cap.tex:57](../latex/secretary/cap.tex#L57) | [Sharp.PS.first_offer](ProphetSecretary/Proofs/Trials.lean#L88) (Trials:88) | [Trials:52](ProphetSecretary/Challenge/Trials.lean#L52) | ps/lem:first |
| Lemma 8.2 | [cap.tex:166](../latex/secretary/cap.tex#L166) | [Sharp.PS.cutoff](ProphetSecretary/Proofs/Trials.lean#L104) (Trials:104) | [Trials:61](ProphetSecretary/Challenge/Trials.lean#L61) | ps/lem:cutoff |
| Lemma 8.3 | [contact.tex:10](../latex/secretary/contact.tex#L10) | [Sharp.PS.contact](ProphetSecretary/Proofs/Trials.lean#L76) (Trials:76) | [Trials:41](ProphetSecretary/Challenge/Trials.lean#L41) | ps/lem:contact |
| Lemma 8.4 | [cap.tex:277](../latex/secretary/cap.tex#L277) | [Sharp.PS.minimum_mass](ProphetSecretary/Proofs/Trials.lean#L110) (Trials:110) | [Trials:66](ProphetSecretary/Challenge/Trials.lean#L66) | ps/lem:mass |
| Corollary 8.5 | [cap.tex:453](../latex/secretary/cap.tex#L453) | [Sharp.PS.remaining_rates](ProphetSecretary/Proofs/Trials.lean#L130) (Trials:130) | [Trials:70](ProphetSecretary/Challenge/Trials.lean#L70) | ps/cap:remaining |
| Lemma 8.6 | [cap.tex:479](../latex/secretary/cap.tex#L479) | [Sharp.PS.truncated_moment](ProphetSecretary/Proofs/Trials.lean#L146) (Trials:146) | [Trials:74](ProphetSecretary/Challenge/Trials.lean#L74) | ps/lem:moment |
| Lemma 9.1 | [ran.tex:8](../latex/secretary/ran.tex#L8) | [Sharp.PS.constant_distinguished](ProphetSecretary/Proofs/Assembly.lean#L19) (Assembly:19) | [Trials:87](ProphetSecretary/Challenge/Trials.lean#L87) | ps/lem:ranbase |
| Lemma 9.2 | [ran.tex:116](../latex/secretary/ran.tex#L116) | [Sharp.Prices.area](ProphetSecretary/Proofs/Prices.lean#L26) (Prices:26) | [Prices:13](ProphetSecretary/Challenge/Prices.lean#L13) | ps/ran:area |
| Lemma 9.3 | [ran.tex:341](../latex/secretary/ran.tex#L341) | [Sharp.Prices.price_approximation](ProphetSecretary/Proofs/Prices.lean#L37) (Prices:37) | [Prices:23](ProphetSecretary/Challenge/Prices.lean#L23) | ps/ran:slots |
| Lemma 9.4 | [ran.tex:449](../latex/secretary/ran.tex#L449) | [Sharp.Prices.crossings](ProphetSecretary/Proofs/Prices.lean#L47) (Prices:47) | [Prices:32](ProphetSecretary/Challenge/Prices.lean#L32) | ps/ran:density |
| Lemma 9.5 | [ran.tex:554](../latex/secretary/ran.tex#L554) | [Sharp.Prices.movement](ProphetSecretary/Proofs/Prices.lean#L57) (Prices:57) | [Prices:41](ProphetSecretary/Challenge/Prices.lean#L41) | ps/ran:movement |
| Lemma 9.6 | [ran.tex:662](../latex/secretary/ran.tex#L662) | [Sharp.Prices.ordinary_density](ProphetSecretary/Proofs/Prices.lean#L70) (Prices:70) | [Prices:53](ProphetSecretary/Challenge/Prices.lean#L53) | ps/ran:combined |
| Lemma 9.7 | [ran.tex:894](../latex/secretary/ran.tex#L894) | [Sharp.Prices.conditional_ratio](ProphetSecretary/Proofs/Prices.lean#L76) (Prices:76) | [Prices:58](ProphetSecretary/Challenge/Prices.lean#L58) | ps/ran:ratio |
| Lemma 9.8 | [ran.tex:1123](../latex/secretary/ran.tex#L1123) | [Sharp.Prices.early_selection](ProphetSecretary/Proofs/Prices.lean#L83) (Prices:83) | [Prices:64](ProphetSecretary/Challenge/Prices.lean#L64) | ps/ran:compare |
| Lemma 9.9 | [ran.tex:1375](../latex/secretary/ran.tex#L1375) | [Sharp.Prices.incompatible](ProphetSecretary/Proofs/Prices.lean#L88) (Prices:88) | [Prices:68](ProphetSecretary/Challenge/Prices.lean#L68) | ps/ran:finite |
| Theorem 10.1 | [fix.tex:8](../latex/secretary/fix.tex#L8) | [Sharp.PS.ordinary_excess](ProphetSecretary/Proofs/Assembly.lean#L23) (Assembly:23) | [Trials:90](ProphetSecretary/Challenge/Trials.lean#L90) | ps/thm:fixed |
| Lemma 10.2 | [fix.tex:402](../latex/secretary/fix.tex#L402) | [Sharp.Fixed.copy_value](ProphetSecretary/Proofs/FixedOffer.lean#L28) (FixedOffer:28) | [FixedOffer:13](ProphetSecretary/Challenge/FixedOffer.lean#L13) | ps/fix:tel |
| Lemma 10.3 | [fix.tex:577](../latex/secretary/fix.tex#L577) | [Sharp.Fixed.variation_gain](ProphetSecretary/Proofs/FixedOffer.lean#L36) (FixedOffer:36) | [FixedOffer:20](ProphetSecretary/Challenge/FixedOffer.lean#L20) | ps/fix:variance |
| Lemma 10.4 | [fix.tex:856](../latex/secretary/fix.tex#L856) | [Sharp.Fixed.pair_loss](ProphetSecretary/Proofs/FixedOffer.lean#L47) (FixedOffer:47) | [FixedOffer:27](ProphetSecretary/Challenge/FixedOffer.lean#L27) | ps/fix:minloss |
| Lemma 10.5 | [fix.tex:904](../latex/secretary/fix.tex#L904) | [Sharp.Fixed.log_loss](ProphetSecretary/Proofs/FixedOffer.lean#L54) (FixedOffer:54) | [FixedOffer:31](ProphetSecretary/Challenge/FixedOffer.lean#L31) | ps/fix:logloss |
| Lemma 10.6 | [fix.tex:1039](../latex/secretary/fix.tex#L1039) | [Sharp.Fixed.endpoints](ProphetSecretary/Proofs/FixedOffer.lean#L68) (FixedOffer:68) | [FixedOffer:37](ProphetSecretary/Challenge/FixedOffer.lean#L37) | ps/fix:cutnum |
| Lemma 11.1 | [fix.tex:1221](../latex/secretary/fix.tex#L1221) | [Sharp.Fixed.parameters](ProphetSecretary/Proofs/FixedOffer.lean#L76) (FixedOffer:76) | [FixedOffer:44](ProphetSecretary/Challenge/FixedOffer.lean#L44) | ps/fix:params |
| Lemma 11.2 | [fix.tex:1397](../latex/secretary/fix.tex#L1397) | [Sharp.Fixed.central_comparison](ProphetSecretary/Proofs/FixedOffer.lean#L81) (FixedOffer:81) | [FixedOffer:48](ProphetSecretary/Challenge/FixedOffer.lean#L48) | ps/fix:centralcheck |
| Proposition 12.1 | [fix.tex:1500](../latex/secretary/fix.tex#L1500) | [Sharp.Fixed.by_rank](ProphetSecretary/Proofs/FixedOffer.lean#L90) (FixedOffer:90) | [FixedOffer:56](ProphetSecretary/Challenge/FixedOffer.lean#L56) | ps/prop:direct |
| Lemma 12.2 | [fix.tex:1569](../latex/secretary/fix.tex#L1569) | [Sharp.Fixed.direct_integral](ProphetSecretary/Proofs/FixedOffer.lean#L99) (FixedOffer:99) | [FixedOffer:64](ProphetSecretary/Challenge/FixedOffer.lean#L64) | ps/fix:directcheck |
| Corollary 13.1 | [conclusion.tex:12](../latex/secretary/conclusion.tex#L12) | [Sharp.PS.finite_approximations](ProphetSecretary/Proofs/Assembly.lean#L41) (Assembly:41) | [Trials:96](ProphetSecretary/Challenge/Trials.lean#L96) | ps/cor:finiteapprox |

## Companion

| Result | LaTeX | Lean proof | Reference | Key |
|---|---|---|---|---|
| Theorem 1.1 | [prophet-secretary-with-one-deterministic-offer-and-iid-random-offers.tex:110](../latex/companion/prophet-secretary-with-one-deterministic-offer-and-iid-random-offers.tex#L110) | [Sharp.IID.sharp_ratio](ProphetSecretary/Proofs/Companion.lean#L179) (Companion:179) | [Companion:13](ProphetSecretary/Challenge/Companion.lean#L13) | iid/thm:main |
| Theorem 1.2 | [prophet-secretary-with-one-deterministic-offer-and-iid-random-offers.tex:132](../latex/companion/prophet-secretary-with-one-deterministic-offer-and-iid-random-offers.tex#L132) | [Sharp.IID.finite_horizons](ProphetSecretary/Proofs/Companion.lean#L197) (Companion:197) | [Companion:18](ProphetSecretary/Challenge/Companion.lean#L18) | iid/thm:finite |
| Proposition 2.1 | [preliminaries.tex:14](../latex/companion/preliminaries.tex#L14) | [Sharp.IID.one](ProphetSecretary/Proofs/Companion.lean#L33) (Companion:33) | [Companion:24](ProphetSecretary/Challenge/Companion.lean#L24) | iid/prop:one |
| Lemma 2.2 | [preliminaries.tex:62](../latex/companion/preliminaries.tex#L62) | [Sharp.IID.reduction](ProphetSecretary/Proofs/Companion.lean#L36) (Companion:36) | [Companion:27](ProphetSecretary/Challenge/Companion.lean#L27) | iid/lem:reduce |
| Lemma 2.3 | [preliminaries.tex:115](../latex/companion/preliminaries.tex#L115) | [Sharp.IID.insertion](ProphetSecretary/Proofs/Companion.lean#L50) (Companion:50) | [Companion:39](ProphetSecretary/Challenge/Companion.lean#L39) | iid/lem:insert |
| Lemma 2.4 | [preliminaries.tex:159](../latex/companion/preliminaries.tex#L159) | [Sharp.IID.poisson_bellman](ProphetSecretary/Proofs/Companion.lean#L60) (Companion:60) | [Companion:48](ProphetSecretary/Challenge/Companion.lean#L48) | iid/lem:poissonbellman |
| Proposition 3.1 | [finite-poisson-comparison.tex:7](../latex/companion/finite-poisson-comparison.tex#L7) | [Sharp.IID.finite_to_poisson](ProphetSecretary/Proofs/Companion.lean#L72) (Companion:72) | [Companion:59](ProphetSecretary/Challenge/Companion.lean#L59) | iid/prop:finite |
| Proposition 3.2 | [finite-poisson-comparison.tex:113](../latex/companion/finite-poisson-comparison.tex#L113) | [Sharp.IID.poisson_to_finite](ProphetSecretary/Proofs/Companion.lean#L76) (Companion:76) | [Companion:62](ProphetSecretary/Challenge/Companion.lean#L62) | iid/prop:reverse |
| Corollary 3.3 | [finite-poisson-comparison.tex:167](../latex/companion/finite-poisson-comparison.tex#L167) | [Sharp.IID.equivalent](ProphetSecretary/Proofs/Companion.lean#L81) (Companion:81) | [Companion:66](ProphetSecretary/Challenge/Companion.lean#L66) | iid/cor:equal |
| Proposition 4.1 | [upper-bound.tex:2](../latex/companion/upper-bound.tex#L2) | [Sharp.IID.upper_bound](ProphetSecretary/Proofs/Companion.lean#L85) (Companion:85) | [Companion:69](ProphetSecretary/Challenge/Companion.lean#L69) | iid/prop:upper |
| Lemma 5.1 | [lower-bound.tex:8](../latex/companion/lower-bound.tex#L8) | [Sharp.IID.rank_criterion](ProphetSecretary/Proofs/Companion.lean#L93) (Companion:93) | [Companion:72](ProphetSecretary/Challenge/Companion.lean#L72) | iid/lem:rank |
| Lemma 5.2 | [lower-bound.tex:34](../latex/companion/lower-bound.tex#L34) | [Sharp.IID.mass](ProphetSecretary/Proofs/Companion.lean#L102) (Companion:102) | [Companion:78](ProphetSecretary/Challenge/Companion.lean#L78) | iid/lem:mass |
| Proposition 5.3 | [lower-bound.tex:80](../latex/companion/lower-bound.tex#L80) | [Sharp.IID.all_rates](ProphetSecretary/Proofs/Companion.lean#L116) (Companion:116) | [Companion:86](ProphetSecretary/Challenge/Companion.lean#L86) | iid/prop:all-rates |
| Proposition 5.4 | [lower-bound.tex:337](../latex/companion/lower-bound.tex#L337) | [Sharp.IID.localize](ProphetSecretary/Proofs/Companion.lean#L122) (Companion:122) | [Companion:90](ProphetSecretary/Challenge/Companion.lean#L90) | iid/prop:localize |
| Corollary 6.1 | [finite-horizons.tex:7](../latex/companion/finite-horizons.tex#L7) | [Sharp.IID.horizon](ProphetSecretary/Proofs/Companion.lean#L140) (Companion:140) | [Companion:94](ProphetSecretary/Challenge/Companion.lean#L94) | iid/cor:horizon |
| Proposition 6.2 | [finite-horizons.tex:61](../latex/companion/finite-horizons.tex#L61) | [Sharp.IID.finite_dimensional](ProphetSecretary/Proofs/Companion.lean#L167) (Companion:167) | [Companion:98](ProphetSecretary/Challenge/Companion.lean#L98) | iid/prop:lp |
| Proposition 6.3 | [finite-horizons.tex:130](../latex/companion/finite-horizons.tex#L130) | [Sharp.IID.two](ProphetSecretary/Proofs/Companion.lean#L172) (Companion:172) | [Companion:102](ProphetSecretary/Challenge/Companion.lean#L102) | iid/prop:two |
| Proposition 6.4 | [finite-horizons.tex:179](../latex/companion/finite-horizons.tex#L179) | [Sharp.IID.three](ProphetSecretary/Proofs/Companion.lean#L175) (Companion:175) | [Companion:105](ProphetSecretary/Challenge/Companion.lean#L105) | iid/prop:three |

## Supporting results

| Result | LaTeX | Lean proof | Reference | Key |
|---|---|---|---|---|
| Root bracket | — | [Sharp.FO.root_spec](ProphetSecretary/Proofs/FreeOrder.lean#L26) (FreeOrder:26) | [FreeOrder:13](ProphetSecretary/Challenge/FreeOrder.lean#L13) | extra/root |
| Finite Bellman recursion | — | [Sharp.PS.bellman_value](ProphetSecretary/Proofs/Finite.lean#L13) (Finite:13) | [Extremal:16](ProphetSecretary/Challenge/Extremal.lean#L16) | extra/finiteBellman |

