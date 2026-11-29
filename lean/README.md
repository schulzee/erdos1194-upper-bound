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
repository. A formalization is in progress.
Machine-checked in Lean in a working tree that is not yet in this repository: all twelve statements of the round, the schedule and the counting finish of the Star Transversal Theorem; all ten items of the thinning lemma; the application lemma; and seven of the ten cases of the invariant lemma (Lemma 5). Open: three cases of the invariant lemma and the final assembly.

The mathematics of the file is the greedy construction: the greedy step is in Hall (1947), a greedy sequence
with cubic growth is due to Erdős (reported by Pollington and Vanden Eynden 1981), and Lev (2004) wrote it out
with the bound. It is not a new result, and it is not the first formal proof of a cubic bound. Two earlier formal
proofs are known to us (found by the literature search of the project; we did not check them):

* an Isabelle proof with the bound `70·n³` (GitHub user `karlesmarin`), which the formal-conjectures file links
  for its variant `greedy_upper_bound`;
* a Lean proof with the bound `2·(2d+1)³` for the larger element of the pair with difference `d`, for the greedy
  completion of any finite Sidon set (GitHub user `green3sf`, in a pull request to a prize catalogue of
  September 2026 that was withdrawn).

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
