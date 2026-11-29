# A perfect difference set with a_n ≤ C·n³/log n (upper side of Erdős Problem 1194)

**Status in one paragraph.** This repository contains a written proof, produced by AI agents, that there is a
perfect difference set `A` of positive integers with `a_n ≤ C·n³/log n` for all `n ≥ 2`.
**The proof depends on one published theorem that we use as a black box and did not verify in full:**
Theorem 1.16 of M. Delcourt and L. Postle, *Finding an almost perfect matching in a hypergraph avoiding forbidden
submatchings*, J. London Math. Soc. 114(2) (2026), e70660 (arXiv:2204.08981v4).
**No human mathematician has reviewed the proof. There is no Lean proof of the bound.**
It is **not** a solution of Erdős Problem 1194. We found no prior work with this bound (search of 2026-11-29);
we do not state novelty as a fact.

## The statement

Definitions. `ℕ = {1, 2, 3, …}`. `log` is the natural logarithm.
A set `A ⊂ ℕ` is a **perfect difference set** if for every integer `n ≥ 1` there is exactly one pair
`(a, b) ∈ A × A` with `a − b = n`. For such a set and `n ≥ 1`, **`a_n`** is the larger element `a` of that pair.
(`a_n` is not the n-th element of `A`.)

**Theorem 1** (proved modulo [DP, Theorem 1.16]). There are a perfect difference set `A ⊂ ℕ` and a constant `C`
such that

```
a_n ≤ C · n³ / log n      for every n ≥ 2.
```

In particular `a_n = o(n³)`. This answers Problem 1 of Cilleruelo and Nathanson (2008): "Does there exist a perfect
difference set such that `t_n = o(n³)`?", where `t_n = a_n − n`.

The proof is in [`paper/erdos1194_upper_bound.md`](paper/erdos1194_upper_bound.md) (reference text) and
[`paper/erdos1194_upper_bound.tex`](paper/erdos1194_upper_bound.tex) (LaTeX version of the same text, with a compiled [PDF](paper/erdos1194_upper_bound.pdf)).

## What is not claimed

* **Not a solution of Erdős Problem 1194.** The problem asks how fast `a_n/n` must grow. For every perfect
  difference set, `a_n ≫ n²/log n` for infinitely many `n` (reported on the forum page of the problem in
  April–May 2026; not checked by us and not used). The gap between `n²/log n` and `n³/log n` remains. It is a full
  power of `n`.
* **Only a logarithmic improvement.** The greedy construction gives `a_n ≪ n³` (Lev 2004; cubic growth of a
  perfect difference set is already in Pollington and Vanden Eynden 1981, for the k-th element). Theorem 1
  improves this by one factor `log n`. The exponent 3 is not improved.
* **Not unconditional in our hands.** The logarithm comes from the cited theorem [DP, Theorem 1.16]. We did not
  verify its proof in full (see the table).
* **Not a density record.** The set has `O((x·log x)^{1/3})` elements below `x`. Pollington (1986) has the same
  order for the counting function, and Cilleruelo–Nathanson (2008) have more.
* **Not explicit.** The proof is an existence proof. The constant `C` is not computed and is very large.
* **Not stated as new.** A literature search found no prior work. A search cannot exclude unpublished or
  unindexed work.

## Verification status

| Part | Status |
|---|---|
| Derivation of Theorem 1 from [DP, Theorem 1.16] (paper §2–§7) | Two independent AI referee passes (Claude agents). The first pass checked the argument in its first write-up; the second pass checked the present text as a whole. Both verdicts: "correct after the listed fixes"; all fixes are applied. The edits made after the last pass are not refereed. **Not peer reviewed by a human.** |
| The cited theorem [DP, Theorem 1.16] | Published in a refereed journal. An AI referee read arXiv v4 and checked it **in part**: the reduction of Theorem 1.16 to the main theorems of that paper and the expectation computations. **The concentration steps of that paper are not verified by us.** The journal PDF was not compared with arXiv v4. See paper §8, item 1. |
| Fit of our application to the cited theorem | Each hypothesis is checked in paper §5, with a list of implicit assumptions. Our use has size-2 and size-4 conflicts at the largest density that the theorem permits. We know no earlier application in this regime (paper §8, item 3). |
| Novelty | Literature search on 2026-11-29 by an AI agent: **we found no prior work**. Four papers were then read in full text (Chen–Fang 2027, Fang 2021, Chen–Fang 2022 part II, Ruzsa 2026); none has a statement on `a_n`. Limits of the search: paper §8, item 5. |
| Human peer review | **None.** |
| Lean proof of Theorem 1 | **None yet.** A formalization is in progress. `lean/Erdos1194Greedy.lean` proves the classical bound `a_n ≤ 16·n³` only. |
| Numerical tests | The construction was run end to end with a SAT solver in place of the cited theorem (up to `N = 512`, `\|A\| = 1698`); the counting lemmas were tested by brute force. The tests are not a proof and do not test the cited theorem. See `tests/`. |

[`STATUS.md`](STATUS.md) has the list of open risks.

## Idea of the proof

The set is built in stages at dyadic scales `N = N₀, 2N₀, 4N₀, …`. The stage of scale `N` adds a block of pairs
`{z, z + d}`, one pair for each difference `d ≤ 2N` that is still missing, inside an interval of length
`P ≈ C₁·N³/log N`, far from the earlier blocks. The pairs must not make a difference twice. This is a matching
problem with conflicts: one "candidate" pair for each missing difference, where some sets of two, three or four
candidates are forbidden. After a random thinning of the candidates, Theorem 1.16 of Delcourt and Postle gives a
conflict-free choice. An interval of length `c·N³` is sufficient for a greedy choice; the cited theorem permits
the length `C₁·N³/log N`. A codegree condition on the differences of the set is carried from stage to stage; this
follows the method of Ajtai, Komlós and Szemerédi.

## Credit to prior work

* **A. D. Pollington**, *On the density of B₂-bases*, Discrete Math. 58 (1986), 209–211. **The closest earlier
  idea.** Pollington adapted the random construction of Ajtai, Komlós and Szemerédi to perfect difference sets
  and got the counting function `A(n) > (n·log n)^{1/3}/10³`. His construction controls the counting function;
  it gives no bound for `a_n`.
* **M. Ajtai, J. Komlós, E. Szemerédi**, *A dense infinite Sidon sequence*, European J. Combin. 2 (1981), 1–11.
  **The model of the proof**: random blocks at dyadic scales, a logarithmic gain over the greedy construction,
  and an invariant that is proved for a random superset of the block.
* **M. Delcourt, L. Postle**, J. London Math. Soc. 114(2) (2026), e70660; arXiv:2204.08981. The theorem that
  gives the logarithm. Related: S. Glock, F. Joos, J. Kim, M. Kühn, L. Lichev, *Conflict-free hypergraph
  matchings*, J. London Math. Soc. 109(5) (2024), e12899.
* **V. F. Lev**, *Reconstructing integer sets from their representation functions*, Electron. J. Combin. 11(1)
  (2004), #R78: the greedy bound `O(n³)`. **A. Pollington, C. Vanden Eynden**, *The integers as differences of a
  sequence*, Canad. Math. Bull. 24(4) (1981), 497–499: a perfect difference set with cubic growth.
* **J. Cilleruelo, M. B. Nathanson**, *Perfect difference sets constructed from Sidon sets*, Combinatorica 28(4)
  (2008), 401–414: Problem 1.
* The lower bounds on the forum page of Erdős Problem 1194 (https://www.erdosproblems.com/1194) are the work of
  the contributors named there.
* The Lean statement of the problem: google-deepmind/formal-conjectures (Apache-2.0), file
  `FormalConjectures/ErdosProblems/1194.lean`.

The full reference list is at the end of the paper.

## Contents

| Path | Content |
|---|---|
| `paper/erdos1194_upper_bound.md` | The proof (reference text). |
| `paper/erdos1194_upper_bound.tex` | LaTeX version (amsart). |
| `paper/erdos1194_upper_bound.pdf` | PDF of the LaTeX version (compiled with tectonic). |
| `lean/Erdos1194Greedy.lean` | Lean 4 proof of the **classical** bound `a_n ≤ 16·n³`. It does not prove Theorem 1. |
| `tests/` | Test programs of the AI referees, recorded outputs, and four of the sets that they constructed. |
| `STATUS.md` | Open risks. |

## How to run the tests

Requirements: Python 3 with `numpy`, a C compiler, and the SAT solver `cadical` on the `PATH` (for `e2e.py` only).

```
cd tests
cc -O2 -o h0_brute h0_brute.c
cc -O2 -o h0_fixed h0_fixed.c
python3 check_paper.py                               # counting lemmas and constants, some seconds
python3 run_h0.py quick                              # conflict system from the definition, about 1 minute
python3 run_h0b.py quick                             # the same in the sparse regime, about 2 to 4 minutes
python3 e2e.py 8 5 60 12 1 quick_c60_D12             # five stages of the construction, about 1 to 2 minutes
python3 verify_set.py reference/A_c60_D12_6.txt      # checks a saved set from the file only
```

[`tests/README.md`](tests/README.md) explains each program, the recorded outputs and the full-size runs.

## How this work was produced

The proof, the texts and the programs were produced by Claude (Anthropic) AI agents under the direction of the
owner of this repository (GitHub user `schulzee`): an author agent, an editor agent, four referee agents, an
agent for the literature search and an agent that prepared this repository. The owner selected the problem and
directed the work. No human checked the mathematics line by line. Each referee agent worked from the texts and
wrote its own test programs.

## License

Apache-2.0, see `LICENSE`.
