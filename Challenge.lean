module

public import Mathlib

@[expose] public section

/-!
Dec 12 2026. Statement only (proof is `sorry`).
Source: N. D. Baruah, H. Das, P. J. Mahanta, M. P. Saikia, "Hook Length Biases in t-Core
Partitions", arXiv:2603.10140 (v2, 12 Mar 2026), Conjecture 1.5:
"For all n ≥ 0, we have a_{5,1}(n) ≥ a_{5,3}(n) ≥ a_{5,6}(n)",
where a_{t,k}(n) counts the hooks of length k in all the t-core partitions of n, and a t-core
partition is one in which no hook length is divisible by t.
-/

namespace HookBias

/-- `l` is a partition of `n`: positive parts, listed in weakly decreasing order, summing to `n`. -/
def IsPartitionOf (n : ℕ) (l : List ℕ) : Prop :=
  l.Pairwise (fun a b => b ≤ a) ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = n

/-- The boxes of the Young diagram of `l`, rows and columns numbered from 0:
the pairs `(i, j)` with `i < length l` and `j < l[i]`. (Every such `j` is below `l.sum`.) -/
def boxes (l : List ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range l.length ×ˢ Finset.range l.sum).filter (fun p => p.2 < l.getD p.1 0)

/-- Hook length of box `(i, j)`: the boxes to its right in row `i` (there are `l[i] - j - 1`),
plus the boxes below it in column `j` (the rows `k > i` with `l[k] > j`), plus 1. -/
def hookLength (l : List ℕ) (i j : ℕ) : ℕ :=
  (l.getD i 0 - j - 1) + ((l.drop (i + 1)).countP (fun x => j < x)) + 1

/-- `l` is a `t`-core: no hook length is divisible by `t`. -/
def IsCore (t : ℕ) (l : List ℕ) : Prop :=
  ∀ p ∈ boxes l, ¬ (t ∣ hookLength l p.1 p.2)

/-- The number of hooks of length `k` in the partition `l`. -/
def hookCount (k : ℕ) (l : List ℕ) : ℕ :=
  ((boxes l).filter (fun p => hookLength l p.1 p.2 = k)).card

/-- The set `S` of all 5-core partitions of 93 exists as a finite set, and summing over it,
a_{5,1}(93) = 382 and a_{5,3}(93) = 384. -/
theorem five_core_hooks_93 :
    ∃ S : Finset (List ℕ),
      (∀ l, l ∈ S ↔ IsPartitionOf 93 l ∧ IsCore 5 l) ∧
      (∑ l ∈ S, hookCount 1 l) = 382 ∧ (∑ l ∈ S, hookCount 3 l) = 384 := sorry

/-- The first inequality of Conjecture 1.5 is false. -/
theorem conjecture_1_5_first_inequality_fails :
    ¬ ∀ n : ℕ, ∀ S : Finset (List ℕ), (∀ l, l ∈ S ↔ IsPartitionOf n l ∧ IsCore 5 l) →
      (∑ l ∈ S, hookCount 3 l) ≤ (∑ l ∈ S, hookCount 1 l) := sorry

end HookBias
