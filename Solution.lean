module

public import HookBias

/-!
# Solution: Conjecture 1.5 of arXiv:2603.10140v2 fails at n = 93

This module imports the proofs. It adds no declaration of its own: every declaration of
`Challenge.lean` is already in the imported modules under the same name.

* The definitions `HookBias.IsPartitionOf`, `HookBias.boxes`, `HookBias.hookLength`,
  `HookBias.IsCore` and `HookBias.hookCount` are in `HookBias/Proof.lean`, word for word as in
  `Challenge.lean`.
* `HookBias.five_core_hooks_93` and `HookBias.conjecture_1_5_first_inequality_fails` are
  proved in `HookBias/Proof.lean`: the set of 5-cores of 93 is produced by a generator that is
  proved sound and complete, and the two sums are computed by the kernel (`decide +kernel`).

Comparator checks that each compared theorem here has the same statement as in
`Challenge.lean`, built on the same definitions, and that its proof uses only `propext`,
`Quot.sound` and `Classical.choice`.
-/
