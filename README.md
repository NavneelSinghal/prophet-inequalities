# Prophet inequalities

A player observes independent nonnegative offers one at a time. The player knows their distributions and must decide on arrival whether to accept each offer. Acceptance ends the game. A prophet sees all the offers and takes the largest.

Let $M$ be the expected maximum, with $0 < M < \infty$. The **sharp ratio** is the largest $c$ for which the player can guarantee an expected reward of at least $cM$ in every instance.

| Paper (PDF) | Order of observation | Sharp ratio | Sources |
| --- | --- | --- | --- |
| [The sharp free-order prophet inequality](Free-order.pdf) | The player chooses the order in advance. | ≈ 0.74544033 | [arXiv](https://arxiv.org/abs/2612.26700) · [LaTeX](latex/free-order/free-order.tex) · [Lean](lean/THEOREMS.md#free-order) |
| [The sharp prophet secretary inequality](Prophet-secretary.pdf) | The order is uniformly random. | ≈ 0.72263538 | [arXiv](https://arxiv.org/abs/2612.26657) · [LaTeX](latex/secretary/main.tex) · [Lean](lean/THEOREMS.md#prophet-secretary) |

In free order, independent and identically distributed (IID) offers suffice to approach the sharp ratio ([Theorem 1](latex/free-order/free-order.tex#L123)). In random order, one constant offer and IID draws suffice ([Theorem 1.1](latex/secretary/intro.tex#L87)), and [Section 13.3](latex/secretary/conclusion.tex#L107) gives the ratio to 28 decimal places. In both problems the guarantee is strictly larger for every fixed number of offers.

## Revisions and releases

| Revision | Published (UTC) | Main change |
| --- | --- | --- |
| [Initial release][initial] · [`7266890`][first] | 2026-12-14 15:23:12 | Published proofs of both sharp inequalities together with Lean 4 formalizations and numerical certificates. |
| [v1][v1] · [`9672160`][second] | 2026-12-16 00:35:45 | Improved the exposition and added a “How the proof works” summary to each manuscript. |
| [v2][v2] · [`76afe45`][third] | 2026-12-16 21:41:01 | Integrated the companion paper into the prophet secretary paper as Part II (Appendices F–M). |

The **latest revision** links both papers to their arXiv records and each manuscript to this repository.

[initial]: ../../releases/tag/initial-release
[first]: ../../commit/72668900ffe7e4810dde47dc82efd2df1e1aa674 "Created main on 2026-12-14 at 15:12:03 UTC"
[v1]: ../../releases/tag/v1
[second]: ../../commit/9672160e9d59da4eb36fb8717f40949e48035e1a "Pushed to main on 2026-12-16 at 00:35:00 UTC"
[v2]: ../../releases/tag/v2
[third]: ../../commit/76afe454baa36f9bebc77323d209a87d2699dc64

## Verify the submission

The [theorem index](lean/THEOREMS.md) links each of the 78 numbered results to its LaTeX statement, Lean proof and reference declaration. Two further Lean results establish the free-order root bound and the finite Bellman recursion. The [Lean guide](lean/README.md) describes the model and the numerical certificates.

### Files and statements

From the repository root, use `sha256sum` and Python 3.10 or later to check the file hashes, the text of the 78 statements and their mappings to Lean declarations.

```sh
sha256sum -c SHA256SUMS
cd lean
python3 -B repro/build.py inputs
```

### Lean proofs

With the [build requirements](lean/README.md#requirements) installed, continue from `lean/`. The first command regenerates the numerical certificates. The second builds the proofs, checks that all 80 theorem types agree with their reference declarations and verifies that the proofs use only the permitted axioms.

```sh
python3 -B repro/build.py generate --workers 2
python3 -B repro/build.py verify --workers 2
```

For individual numerical checks, see the [free-order calculations](lean/inputs/free-order/README.md) and [prophet secretary calculations](lean/README.md#individual-calculations).

## Typeset the papers

With TeX Live installed, run these commands from the repository root. Each writes the PDF in the corresponding source directory.

```sh
(cd latex/free-order && for i in 1 2 3; do pdflatex -no-shell-escape -halt-on-error free-order.tex || exit 1; done)
(cd latex/secretary && for i in 1 2 3; do pdflatex -no-shell-escape -halt-on-error main.tex || exit 1; done)
```

## Citing the papers

```bibtex
@misc{singhal2026freeorder,
  author        = {Singhal, Navneel},
  title         = {The sharp free-order prophet inequality},
  year          = {2026},
  eprint        = {2612.26700},
  archivePrefix = {arXiv},
  primaryClass  = {cs.DS},
  url           = {https://arxiv.org/abs/2612.26700}
}

@misc{singhal2026secretary,
  author        = {Singhal, Navneel},
  title         = {The sharp prophet secretary inequality},
  year          = {2026},
  eprint        = {2612.26657},
  archivePrefix = {arXiv},
  primaryClass  = {cs.DS},
  url           = {https://arxiv.org/abs/2612.26657}
}
```

## Citing the repository

```bibtex
@misc{singhal2026prophet,
  author       = {Singhal, Navneel},
  title        = {Prophet inequalities},
  year         = {2026},
  howpublished = {{GitHub} repository},
  url          = {https://github.com/NavneelSinghal/prophet-inequalities}
}
```
