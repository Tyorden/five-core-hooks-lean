# An inequality on hook lengths of 5-core partitions fails at n = 93, checked in Lean 4

**Author:** Tyler Satchel Orden, independent researcher, Los Angeles; ORCID 0009-0004-9205-7422.

Lean 4 proof that an inequality in Conjecture 1.5 of N. D. Baruah, H. Das, P. J. Mahanta and M. P. Saikia, "Hook Length Biases in t-Core Partitions", arXiv:2603.10140v2 (12 March 2026), fails at n = 93. A t-core partition is a partition in which no hook length is divisible by t. Write a_{t,k}(n) for the number of hooks of length k, counted over all t-core partitions of n. Conjecture 1.5 of that paper says that a_{5,1}(n) ≥ a_{5,3}(n) ≥ a_{5,6}(n) for all n ≥ 0. It fails at n = 93. This repository proves that the 5-core partitions of 93 have 382 hooks of length 1 and 384 hooks of length 3, so a_{5,1}(93) = 382 < 384 = a_{5,3}(93), and the left inequality a_{5,1}(n) ≥ a_{5,3}(n) does not hold for all n. No `native_decide` is used, and no proof uses `sorry` (only `Challenge.lean`, the registry's statement file, has `sorry` placeholders, by design). The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. No person has refereed the proof or the statements.

## What is proved

In namespace `HookBias` (file `HookBias/Proof.lean`):

- `HookBias.five_core_hooks_93`: there is a finite set `S` of lists of naturals such that a list is in `S` exactly when it is a partition of 93 (positive parts, weakly decreasing, sum 93) and a 5-core (no box has a hook length divisible by 5); and, summed over `S`, the number of boxes with hook length 1 is 382 and the number of boxes with hook length 3 is 384. The set `S` is therefore the set of all 5-core partitions of 93, and the two sums are a_{5,1}(93) and a_{5,3}(93).
- `HookBias.conjecture_1_5_first_inequality_fails`: it is not true that for every n and every finite set `S` of all 5-core partitions of n, the number of hooks of length 3 is at most the number of hooks of length 1. (In the name, "first inequality" means the left-hand one of the two in the conjecture.) It follows from the first theorem at n = 93.

The definitions are written out from first principles in the file, so that nothing is hidden in a library: `IsPartitionOf`, `boxes` (the boxes of the Young diagram, rows and columns numbered from 0), `hookLength` (the boxes to the right in the row, plus the boxes below in the column, plus 1), `IsCore` and `hookCount`. The proof is in two parts. First, a generator `gen` that builds partitions from the smallest row upward, discarding a partial partition as soon as the added row has a hook length divisible by 5, is proved sound and complete in Lean for every t and n (`gen_sound`, `gen_complete`, `mem_gen_iff`). Second, the two sums over the output of `gen 5 93 93 []` are computed by Lean's kernel (`decide +kernel`). `HookBias/Anchors.lean` checks the definitions on small cases: a_{4,1}(4) = 1 < a_{4,2}(4) = 2 and a_{4,2}(3) = 2 < a_{4,3}(3) = 3 (both stated in the paper), that (6,3,2,1) is a 4-core partition of 12, the hook lengths of (3,1), that (2,1) is not a 3-core, one explicit 5-core of 93, and that the generator returns 46 partitions at n = 93.

## What is NOT proved in Lean

- Nothing about any n other than 93.
- Nothing about the right inequality a_{5,3}(n) ≥ a_{5,6}(n); it fails at n = 793 (9732 < 9746), which is not proved in this repository (the note below checks it with programs and with Lean's `native_decide`).
- Nothing about t other than 5, and nothing about hooks of other lengths.
- That the source paper states Conjecture 1.5 as written: that is a reading of the arXiv text (version 2), recorded in `formalization.yaml`, not a Lean fact.

## Build

Lean 4.35.0 (`leanprover/lean4:v4.35.0`) and Mathlib v4.35.0 (commit 56a00585 in lake-manifest.json). The kernel computation in `HookBias/Proof.lean` takes a few minutes.

```
lake exe cache get
lake build
lake env lean Axioms.lean
lake env lean --run tools/CompareStatements.lean $(cat tools/compare_names.txt)
```

`lake build` builds the libraries `HookBias`, `Challenge` and `Solution`; the two `sorry` warnings come from `Challenge.lean` and are intended (it holds the statements only). On the author's machine the build reused an already built Mathlib v4.35.0 (`.lake/packages` is a local link to it, not committed) with network access denied (BUILD_LOG.txt).

## Files

- `HookBias/Proof.lean` (definitions, generator, proofs), `HookBias/Anchors.lean` (checks of the definitions on small cases; not imported by `Solution.lean`), `HookBias.lean` (imports the proof).
- Registry files: `Challenge.lean` (the five definitions and the two statements with `sorry`; imports only Mathlib), `Solution.lean` (imports `HookBias`; adds no declaration), `comparator.json` (the two compared theorems and the three permitted axioms), `formalization.yaml` (registry metadata, v0.4), `LICENSE` (MIT).
- `Axioms.lean` (prints the axioms of the two theorems), `tools/CompareStatements.lean` (a local stand-in for Comparator: checks that each compared theorem has the same type in Challenge and Solution, that every constant behind it is identical in both, and that its proof uses only the three permitted axioms; it does not replay proofs through a kernel), `tools/compare_names.txt`, `BUILD_LOG.txt`.

## Checks run on the author's machine

See BUILD_LOG.txt for the commands and their output: `lake build`, the axioms of both theorems, the statement comparison, a search for forbidden commands, and a diff of the two statements against the source statement file. `lake comparator` (the registry's checker) needs Linux and was not run locally.

## Source of the question

N. D. Baruah, H. Das, P. J. Mahanta and M. P. Saikia, "Hook Length Biases in t-Core Partitions", arXiv:2603.10140 (version 1, 10 March 2026; version 2, 12 March 2026), Conjecture 1.5.

## Note, programs and further cases

A short note with the programs, the lists of 5-cores and the table of all failures for n <= 1000: https://doi.org/10.5281/zenodo.25140731 . It is not refereed.

## How to cite

If you use these results or files, please cite both:

- T. S. Orden, "A counterexample to a conjecture on hook lengths in 5-core partitions", Zenodo, 2026. https://doi.org/10.5281/zenodo.25140731 (this link always opens the newest version: the note; it is not refereed).
- T. S. Orden, five-core-hooks-lean (Lean 4 proofs), https://github.com/Tyorden/five-core-hooks-lean .

A machine-readable form is in `CITATION.cff`.

## Use of AI

Claude (Anthropic), a large language model, assisted this work under my direction: Claude agents on a second machine found the candidate, and Claude on my machine wrote and ran the check; I take full responsibility for the result.

## License

MIT for everything in this repository.
