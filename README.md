# A bounded counterexample to Le Cam's conjecture on strong Gaussian approximation

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25306765-1864AB)](https://doi.org/10.5281/zenodo.25306765)

[Kaizhe Zhang](https://orcid.org/0009-0007-5676-122X) and [Mingkang Zhao](https://orcid.org/0009-0003-4485-8092)

[Preprint PDF](le-cam-conjecture-1985.pdf) · [LaTeX](LaTeX/main.tex) · [中文研究提要](Reading.zh.md) · [Lean proof guide](Lean/Coverage.md) · [Verification](Verification/README.md)

Every individual direction can be bounded while the full experiment stays a positive distance from every Gaussian candidate. The proof uses one joint coupling of posterior probabilities and the nonnegativity of inverse Walsh counts.

## Reproduction

The preprint is self-contained in `LaTeX/main.tex`. Run the following commands from the repository root with Tectonic and its standard TeX bundle. Alternatively, run `pdflatex main.tex` twice in that directory with a full TeX Live installation. The published version uses Tectonic. Engine and font versions may affect line breaks.

```sh
cd LaTeX
tectonic main.tex
cd ..
```

Use a clean extraction for checksum verification before generating local files. From the root, run `sha256sum -c SHA256SUMS.txt` or `python -I -B check.py` with Python 3.10 or newer. The [Lean instructions](Lean/README.md) give the exact library revisions and a clean build command for all 29 local modules. The source distribution includes the required shared definitions and a [declaration index](Lean/Declarations.tsv).

The formal proof establishes the bounded counterexample with a uniform positive separation along the dyadic subsequence. The sharper constant in the preprint, the illustration concerning cross terms and the bounded-action convergence result have written proofs.

## Citation and version history

Zhang, K. and Zhao, M. (2026). *A bounded counterexample to Le Cam's conjecture on strong Gaussian approximation*. Preprint, version 1.0. Zenodo. [10.5281/zenodo.25306765](https://doi.org/10.5281/zenodo.25306765). [BibTeX](CITATION.bib) · [CFF](CITATION.cff)

First published on 16 December 2026 as note 01 in [Which Information Is Worth Retaining? 45 Research Notes in Mathematics and Astrophysics](https://doi.org/10.5281/zenodo.25304877) ([collection repository](https://github.com/xarryzero/information-retention)). This independent edition, dated 2026-12-17, refines the exposition and provides an individually reproducible proof package. The mathematical statements and proofs are unchanged in substance.

[Zenodo preprint](https://doi.org/10.5281/zenodo.25306765) · [GitHub release v1.0.0](https://github.com/xarryzero/le-cam-conjecture-1985/releases/tag/v1.0.0) · [CC BY 4.0](LICENSE)
