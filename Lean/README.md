# Lean verification

Entry module `Project04.Formal.LeCamStrong`  
Theorem `Project04.Formal.leCamStrong`

The formal proof establishes the bounded counterexample with a uniform positive separation along the dyadic subsequence. The sharper constant in the preprint, the illustration concerning cross terms and the bounded-action convergence result have written proofs. [Coverage and formal hypotheses](Coverage.md) compares the arguments section by section.

## Rebuild

The package contains every local module reachable by imports from the entry. The source and recorded axiom lines come from the [historical proof distribution](https://doi.org/10.5281/zenodo.25304877), based on snapshot `94a160060ec67cce81f505c5cea813aa833e7408`. The manifest binds the edited manuscript and the individual source files. The six definitions in `Project04.Basics` are included here. The project uses no sibling proof archive.

Use Python 3.10 or newer, Git, Lean 4.19.0 (commit prefix `6caaee842e94`) and a clean, built Mathlib checkout at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Use its pinned dependency repositories and objects. With the toolchain preinstalled, a new Mathlib checkout can be prepared outside the release with the following commands. The initial checkout and cache download require internet access.

```sh
git clone https://github.com/leanprover-community/mathlib4.git mathlib4
cd mathlib4
git checkout --detach c44e0c8ee63ca166450922a373c7409c5d26b00b
lake exe cache get
```

From this Lean directory, with the checkout two levels above, run

```sh
python -I -B verify.py
python -I -B verify.py --build ../../mathlib4 ../../replay-warp
```

For a specific compiler append `--lean /absolute/path/to/lean`. Use a new output directory outside both trees. Static verification checks the source inventory, the entry's dependency closure, the manuscript checksum, all recorded axiom lists and the declarations index. Kernel replay checks the compiler and dependency pins, creates fresh project objects in order with `-j1 -DwarningAsError=true`, and compares each full name and list of axioms with the reference. The compiler and prebuilt external libraries are trusted inputs.

## Reading the evidence

[Declarations.tsv](Declarations.tsv) locates every explicit declaration. [audit](audit/) contains the ordered axiom outputs. Each explicit theorem has a corresponding named output. Import closure counts include auxiliary results in imported modules. The run also writes a new replay.json and one log per module to the output directory. The [release receipt](../Verification/README.md) summarizes the independent replay for this version.
