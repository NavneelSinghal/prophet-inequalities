# Prophet inequalities

| Paper | Manuscript | LaTeX source | Lean proofs |
| --- | --- | --- | --- |
| The sharp free-order prophet inequality | [PDF](Free-order.pdf) | [Source](latex/free-order/free-order.tex) | [7 results](lean/THEOREMS.md#free-order) |
| The sharp prophet secretary inequality | [PDF](Prophet-secretary.pdf) | [Source](latex/secretary/main.tex) | [53 results](lean/THEOREMS.md#prophet-secretary) |
| The prophet secretary ratio with one deterministic offer and IID random offers | [PDF](Companion.pdf) | [Source](latex/companion/prophet-secretary-with-one-deterministic-offer-and-iid-random-offers.tex) | [18 results](lean/THEOREMS.md#companion) |

The [theorem index](lean/THEOREMS.md) follows the order of the papers. Each entry links to the current LaTeX source line and Lean proof. Source locations in Lean comments refer to the version used for formalization. The [Lean guide](lean/README.md) explains the model, the numerical certificates and the verification commands.

[ProphetSecretary.lean](lean/ProphetSecretary.lean) imports the proofs. The separate [challenge modules](lean/ProphetSecretary/Challenge/) use `sorry` in place of proofs to record the reference statements.

## Verify the submission

Run the following from the directory containing this file. Keep `latex/` and `lean/` together. The input check reads the theorem statements directly from the manuscripts.

```sh
sha256sum -c SHA256SUMS
cd lean
python3 -B repro/build.py inputs
```

These checks require Python 3.10 or later and `sha256sum`. To regenerate the numerical proofs and verify the full development, continue from `lean/` with the [software requirements](lean/README.md#requirements) in place.

```sh
python3 -B repro/build.py generate --workers 2
python3 -B repro/build.py verify --workers 2
```

For shorter calculations, see the [free-order supplement](lean/inputs/free-order/README.md) and the [numerical checks for the other two papers](lean/README.md#individual-calculations).

## Typeset the papers

With a full TeX Live installation, run the following from the top-level directory. Each command writes the PDF in its own source directory.

```sh
(cd latex/free-order && for i in 1 2 3; do pdflatex -no-shell-escape -halt-on-error free-order.tex || exit 1; done)
(cd latex/secretary && for i in 1 2 3; do pdflatex -no-shell-escape -halt-on-error main.tex || exit 1; done)
(cd latex/companion && for i in 1 2 3; do pdflatex -no-shell-escape -halt-on-error prophet-secretary-with-one-deterministic-offer-and-iid-random-offers.tex || exit 1; done)
```
