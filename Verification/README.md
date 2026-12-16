# Independent Lean build and axiom audit

**PASS** · 29 modules · 290 explicit theorems · 340 named outputs

On 17 December 2026 the local dependency closure of `Project04.Formal.leCamStrong` was compiled on Windows with Lean 4.19.0 (6caaee842e94) and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. This run used its own initially absent project output directory and prebuilt external libraries. Each module compiled with one worker and warnings treated as errors. Each recorded name and axiom list matched the new output in order. No precompiled Project04 object was on the initial search path.

[Module results](modules.tsv) include SHA-256 values of the compiler logs after newline normalization. The [machine-readable receipt](replay.json) identifies the input manifest. The [index](../Lean/Declarations.tsv) pairs each theorem with its [axiom report](../Lean/audit/). The named outputs include 50 additional definitions or abbreviations.

| Axioms reported | Declarations |
|---|---:|
| `propext, Classical.choice, Quot.sound` | 339 |
| `propext` | 1 |

All named outputs use a subset of Lean's standard foundations. The source verifier also checks for proof placeholders and local axiom declarations. [Rebuild instructions](../Lean/README.md) and [coverage guide](../Lean/Coverage.md).

The formal proof establishes the bounded counterexample with a uniform positive separation along the dyadic subsequence. The sharper constant in the preprint, the illustration concerning cross terms and the bounded-action convergence result have written proofs.
