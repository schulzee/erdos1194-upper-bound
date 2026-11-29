# Lean file

`Erdos1194Greedy.lean` is a Lean 4 proof of the **classical cubic bound** only:

```lean
theorem Erdos1194Greedy.greedy_upper_bound :
    ∃ A : Set ℕ, Erdos1194.IsPerfectDifferenceSetInt A ∧ ∃ C : ℝ, ∀ n : ℕ, 0 < n →
      ∀ a, Erdos1194.IsLargerElement A n a → (a : ℝ) ≤ C * (n : ℝ) ^ 3
```

with `C = 16`, and `Erdos1194Greedy.exists_perfect_difference_set`. These are the variants
`erdos_1194.variants.greedy_upper_bound` and `erdos_1194.variants.exists_perfect_difference_set` of
google-deepmind/formal-conjectures.

**It does not prove Theorem 1 of the paper** (`a_n ≤ C·n³/log n`). There is no Lean proof of that bound in this
repository. A formalization is in progress: Layer 1 of the proof (the reduction of Theorem 1 to the Stage Lemma)
and the deterministic counting lemmas are formalized in Lean in a working tree that is not yet in this
repository. Nothing more is formalized; in particular there is no formal proof of the Star Transversal Theorem
(paper, Appendix A).

The mathematics of the file is the greedy construction of Lev (2004). It is not a new result, and we do not claim
that it is the first formal proof: the formal-conjectures file cites an Isabelle proof, and our literature search
found a report of another Lean proof of a cubic bound (not checked by us).

The file is here because it fixes the definitions (`IsPerfectDifferenceSetInt`, `IsLargerElement`) that the
paper uses in §0.

## How to check it

The file imports Mathlib and the statement file `FormalConjectures/ErdosProblems/1194.lean`. It was checked on
2026-11-29 with Lean 4.33.1 (`leanprover/lean4:v4.33.1`) in a checkout of
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) at commit `9097e2f9` (2026-11-24),
with the Mathlib revision of its `lake-manifest.json`:

```
git clone https://github.com/google-deepmind/formal-conjectures
cd formal-conjectures
git checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get
lake build FormalConjectures.ErdosProblems.«1194»
lake env lean /path/to/Erdos1194Greedy.lean
```

Result of our check: no error, no warning, no `sorry`. `#print axioms` for both theorems gives
`propext, Classical.choice, Quot.sound`.

We ran the last command only, in an existing checkout that had local files outside the two imports. We did not
run the first five commands in a new clone.
