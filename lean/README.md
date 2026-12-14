# Lean formalization

[Manuscripts and build commands](../README.md) · [Theorem index](THEOREMS.md)

## Reading the Lean proofs

Start with [Model.lean](ProphetSecretary/Model.lean#L23). A `Family` lists the offer laws. The product measure in `payoff` makes the offers independent. A `Rule` sees the labelled observations so far and an independent random seed. In `secretary`, one rule must work across all permutations. In `freeOrder`, the player chooses the permutation and can tailor the rule to it. [Finite.lean](ProphetSecretary/Proofs/Finite.lean#L13) identifies the random-order value with the Bellman recursion.

- **Free order.** [`Sharp.FO.sharp_free_order`](ProphetSecretary/Proofs/FreeOrder.lean#L85) combines the root enclosure and two load estimates. Follow [FO/Finish.lean](ProphetSecretary/Proofs/FO/Finish.lean#L17) for the passage to general laws and the matching i.i.d. examples.
- **Prophet secretary.** [`Sharp.PS.sharp_secretary`](ProphetSecretary/Proofs/Assembly.lean#L33) proves `c = C` and strict inequality at each finite horizon. It uses [normalized extremal games](ProphetSecretary/Proofs/Extremal.lean#L212) and the two preceding results in `Assembly.lean` on the distinguished and ordinary offers.
- **Companion.** [`Sharp.IID.sharp_ratio`](ProphetSecretary/Proofs/Companion.lean#L179) bounds the same `C`. The ratio `cn n` is the infimum for **n i.i.d. offers plus one deterministic offer**. The [comparisons in both directions](ProphetSecretary/Proofs/Companion.lean#L72) identify the limit with the Poisson constant `CP`. The supporting proofs are in [Proofs/IID/](ProphetSecretary/Proofs/IID/).

[ProphetSecretary.lean](ProphetSecretary.lean) imports the solutions. [Challenge.lean](ProphetSecretary/Challenge.lean) separately imports matching statements with `sorry` placeholders. Use the [theorem index](THEOREMS.md) to locate other results.

## Requirements

Run the commands below from `lean/` on 64-bit Linux. Use Python 3.10 or later with assertions enabled. The scripts use the standard library. Regeneration also requires GNU C++ with C++17 and the undefined behavior sanitizer. All numerical data are included. Generation runs offline.

Verification requires Git and Lake with [Lean 4.36.0](lean-toolchain). The [Lake manifest](lake-manifest.json) pins Mathlib and its dependencies. Lake needs network access if they are unavailable locally. Allow several GB for generation and tens of GB for the compiled project and dependencies. A clean Lean build can take hours.

## Verification

Run the [three build commands](../README.md#verify-the-submission) in order.

- `inputs` checks the supplied files, the 78 LaTeX statements and the list of 80 Lean targets. The two additional targets are the free-order root bracket and the finite Bellman recursion. For current source lines use the theorem index. Comments in Lean record the source lines at the time of formalization.
- `generate` writes 4,344 modules alongside the 1,269 supplied project modules. It checks the [5,613 imported modules](repro/lean.sha256) and [298 auxiliary modules](repro/auxiliary.sha256) against separate SHA-256 manifests. To repeat these checks without regenerating the files, run `python3 -B repro/build.py check`.
- `verify` repeats the checks, builds the solution and challenge modules and loads them in separate environments. [CheckStatements.lean](tools/CheckStatements.lean) checks that the 80 elaborated solution types agree with the reference types, including a kernel check of definitional equality. The permitted axioms for reference statements and solution proofs are `propext`, `Classical.choice` and `Quot.sound`.

The worker count controls parallel window calculations during generation and sets `LEAN_NUM_THREADS` during verification. The [Comparator configuration](comparator.json) is provided for a separate replay. The verification command checks the formal statements. To compare their meaning with the papers, follow the definitions linked above.

## Numerical proofs

The generators propose witnesses. The Lean proofs check the inequalities, rounding bounds and coverage of the parameter ranges. The sources of the numerical proofs are in [ProphetSecretary/Proofs/](ProphetSecretary/Proofs/). The table gives paths from this directory.

| Calculation | Inputs | Generator or certificate | Lean proofs |
| --- | --- | --- | --- |
| Free order, Appendix A | [Rectangle records](inputs/free-order/boxes.txt) | [fo_prices.py](repro/fo_prices.py) | [FO](ProphetSecretary/Proofs/FO/) |
| Secretary, Appendix A | [Window profiles and bounds](inputs/secretary/windows/) | [windows.py](repro/windows.py) | [Windows](ProphetSecretary/Proofs/Windows/) |
| Secretary, Appendix B | Bounds defined directly in Lean | [MassCheck.lean](ProphetSecretary/Proofs/Games/MassCheck.lean) | [Games](ProphetSecretary/Proofs/Games/) |
| Secretary, Appendix C | [Price exclusion](inputs/secretary/prices/exclude.cpp) | [fo_prices.py](repro/fo_prices.py) | [Prices](ProphetSecretary/Proofs/Prices/) |
| Secretary, Appendix D | [Subdivisions](repro/fixed-plan.json), [expressions](repro/fixed-graph.txt), [direct trees](tools/direct_cert.py) | [fixed.py](repro/fixed.py) | [Fixed](ProphetSecretary/Proofs/Fixed/) |
| Secretary, Appendix E | Instance defined directly in Lean | [Certificate.lean](ProphetSecretary/Proofs/Witness/Certificate.lean) | [Witness](ProphetSecretary/Proofs/Witness/) |
| Companion, Appendices A–C | [Policy](inputs/companion/critical_policy.json), [quantile coefficients](inputs/companion/upper/quantile.json) | [iid.py](repro/iid.py) | [IID](ProphetSecretary/Proofs/IID/) |

## Individual calculations

These commands check specific estimates without building Lean.

**Free order.** The [supplement](inputs/free-order/README.md) explains the two implementations of the bounds in Table 1, their respective outputs and the calculation for record 182.

**Prophet secretary.** The first command checks the 196 window tests on 150 profiles against a recorded digest. The second reproduces the subdivision used in Appendix C.

```sh
python3 -B tools/window_dp_preflight.py -j 3
python3 -B tools/price_tree.py
```

The thresholds in Appendix A are upper bounds. The integer recurrence can give smaller values than the reference calculation in [receipt.txt](inputs/secretary/windows/receipt.txt). For Appendix C, [random_grid.py](tools/random_grid.py) adapts the split weights and integration bounds in `exclude.cpp` and passes updated bounds to both children. The resulting tree has 470,400 splits and 470,401 leaves. The unmodified C++ program uses a different subdivision with 602,166 leaves.

**Companion.** The standalone verifier encloses the online and prophet values of the upper-bound example by interval integration. The Lean proof uses polynomial barriers for the same example.

```sh
python3 -B inputs/companion/upper/verify.py
```
