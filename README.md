# A perfect difference set with a_n ≤ C·n³/log n (upper side of Erdős Problem 1194)

> **Update (version 2, 2026-11-29).**
>
> **What changed.** Version 1 proved Theorem 1 modulo one cited theorem (Delcourt–Postle, Theorem 1.16), which
> we used as a black box. Version 2 contains a direct proof of the special case of that theorem that we use
> (the "Star Transversal Theorem", paper §1 and Appendix A) and of its application (paper §5). **Theorem 1 is
> now proved in the paper without the cited theorem.** The cited theorem remains an independent second route;
> version 1 is kept in [`paper/v1/`](paper/v1/).
>
> **What did not change.** The statement of Theorem 1 is the same. It is **not** a solution of Erdős Problem
> 1194. The improvement over the known bound is one logarithm only.
>
> **Verification status of version 2.**
> * Derivation of Theorem 1 from the transversal theorem (paper §2–§4, §6, §7): two AI referee passes, as in
>   version 1.
> * Proof of the Star Transversal Theorem (Appendix A) and its application (§5): **one** AI referee pass.
>   Verdict of that referee: "correct after the listed fixes; all fixes are minor". Its estimates: 93 % that the
>   proof is correct up to local repairs of constants, 93 % for the application. Simulations of the rounds exist;
>   they cannot reach the sizes at which the proof operates.
> * The assembled text of version 2 as a whole: **not refereed after the assembly.**
> * Human review: **none.**
> * Lean proof of Theorem 1: **none yet.** A formalization is in progress: Layer 1 of the proof (the reduction
>   of Theorem 1 to the Stage Lemma) and the deterministic counting lemmas are formalized in Lean in a working
>   tree that is not yet in this repository. Nothing more is formalized.

**Status in one paragraph.** This repository contains a written proof, produced by AI agents, that there is a
perfect difference set `A` of positive integers with `a_n ≤ C·n³/log n` for all `n ≥ 2`.
The proof uses no cited result as a black box. Its one tool is a theorem on transversals of "star systems"
without conflicts. This tool is **not a new matching theorem**: it is a special case of a published theorem of
M. Delcourt and L. Postle on conflict-free matchings, for which we give a direct elementary proof.
**All proofs were checked by AI referees only. No human mathematician has reviewed them. There is no Lean proof
of the bound.** It is **not** a solution of Erdős Problem 1194. We found no prior work with this bound (search of
2026-11-29); we do not state novelty as a fact.

## The statement

Definitions. `ℕ = {1, 2, 3, …}`. `log` is the natural logarithm.
A set `A ⊂ ℕ` is a **perfect difference set** if for every integer `n ≥ 1` there is exactly one pair
`(a, b) ∈ A × A` with `a − b = n`. For such a set and `n ≥ 1`, **`a_n`** is the larger element `a` of that pair.
(`a_n` is not the n-th element of `A`.)

**Theorem 1.** There are a perfect difference set `A ⊂ ℕ` and a constant `C` such that

```
a_n ≤ C · n³ / log n      for every n ≥ 2.
```

In particular `a_n = o(n³)`. This answers Problem 1 of Cilleruelo and Nathanson (2008): "Does there exist a perfect
difference set such that `t_n = o(n³)`?", where `t_n = a_n − n`.

The proof is in [`paper/erdos1194_upper_bound.md`](paper/erdos1194_upper_bound.md) (reference text) and
[`paper/erdos1194_upper_bound.tex`](paper/erdos1194_upper_bound.tex) (LaTeX version of the same text, with a
compiled [PDF](paper/erdos1194_upper_bound.pdf)).

## What is not claimed

* **Not a solution of Erdős Problem 1194.** The problem asks how fast `a_n/n` must grow. For every perfect
  difference set, `a_n > n²/(2·log 2·(log n − log log n + B))` for infinitely many `n`. This lower bound has a Lean
  proof in the public repository [lechmazur/erdos_1194](https://github.com/lechmazur/erdos_1194) (April–May 2026);
  it is Lean-verified by its author and was not re-checked by us. The gap between `n²/log n` and `n³/log n`
  remains. It is a full power of `n`.
* **Only a logarithmic improvement.** The greedy construction gives `a_n ≪ n³` (Lev 2004; cubic growth of a
  perfect difference set is already in Pollington and Vanden Eynden 1981, for the k-th element). Theorem 1
  improves this by one factor `log n`. The exponent 3 is not improved.
* **Not a new matching theorem.** The Star Transversal Theorem is a special case of Theorem 1.16 of Delcourt and
  Postle. The method (conflict-free matchings by a semi-random "nibble") is that of Delcourt–Postle and of Glock,
  Joos, Kim, Kühn and Lichev. We give a direct proof of the special case with elementary tools (tail bounds of
  Bernstein type, union bounds, counting). We claim no novelty for it.
* **Not a density record.** The set has `O((x·log x)^{1/3})` elements below `x`. Pollington (1986) has the same
  order for the counting function, and Cilleruelo–Nathanson (2008) have more.
* **Not explicit.** The proof is an existence proof. The constant `C` is not computed and is very large.
* **Not stated as new.** A literature search found no prior work for Theorem 1. A search cannot exclude
  unpublished or unindexed work.

## Verification status

| Part | Status |
|---|---|
| Derivation of Theorem 1 from the transversal theorem (paper §2–§4, §6, §7) | Two independent AI referee passes (Claude agents), made for version 1. Both verdicts: "correct after the listed fixes"; all fixes are applied. For version 2 the constants `α`, `C₁` have new values; the referee of the new part checked the places that these values touch. **Not peer reviewed by a human.** |
| Star Transversal Theorem (paper §1, proof in Appendix A) | **One** AI referee pass. Verdict: "correct"; the referee derived each step again and found "no gap and no false step". Its estimate that the proof is correct up to local repairs of constants: 93 %. The tail bounds were checked by hand only. |
| Application of the transversal theorem (paper §5: Lemma C, Lemma 4⁺, Lemma APP) | The same referee pass. Verdict: "correct after two minor fixes"; both are applied. Its estimate: 93 %, conditional on the lemmas of §3 and §4. |
| The assembled text of version 2 | **Not refereed after the assembly.** An editing agent joined the two refereed texts. The change log at the end of the paper lists every change. |
| Second route: the cited theorem [Delcourt–Postle, Theorem 1.16] | Published in a refereed journal. Not used by the proof of version 2. Version 1 (`paper/v1/`) derives the result from it; an AI referee checked the cited paper in part only, and the concentration steps of that paper are not verified by us. |
| Novelty | Literature search on 2026-11-29 by an AI agent: **we found no prior work** for Theorem 1. Four papers were then read in full text (Chen–Fang 2027, Fang 2021, Chen–Fang 2022 part II, Ruzsa 2026); none has a statement on `a_n`. Limits of the search: paper §8, item 5. No novelty is claimed for the transversal theorem. |
| Human peer review | **None.** |
| Lean proof of Theorem 1 | **None yet.** A formalization is in progress: Layer 1 of the proof (the reduction of Theorem 1 to the Stage Lemma) and the deterministic counting lemmas are formalized in a working tree that is not yet in this repository. Nothing more. `lean/Erdos1194Greedy.lean` proves the classical bound `a_n ≤ 16·n³` only. |
| Numerical tests | The construction was run end to end with a SAT solver in place of the transversal theorem (up to `N = 512`, `\|A\| = 1698`). The counting lemmas were tested by brute force. The rounds of Appendix A were simulated by two independent programs. The tests are not a proof; no computation reaches the sizes at which the constants of the proof operate. See `tests/`. |

[`STATUS.md`](STATUS.md) has the list of open risks.

## Idea of the proof

The set is built in stages at dyadic scales `N = N₀, 2N₀, 4N₀, …`. The stage of scale `N` adds a block of pairs
`{z, z + d}`, one pair for each difference `d ≤ 2N` that is still missing, inside an interval of length
`P ≈ C₁·N³/log N`, far from the earlier blocks. The pairs must not make a difference twice. This is a transversal
problem with conflicts: one "candidate" pair for each missing difference, where some sets of two, three or four
candidates are forbidden. After a random thinning of the candidates, the Star Transversal Theorem gives a
conflict-free choice. An interval of length `c·N³` is sufficient for a greedy choice; the transversal theorem
permits the length `C₁·N³/log N`. A codegree condition on the differences of the set is carried from stage to
stage; this follows the method of Ajtai, Komlós and Szemerédi.

The Star Transversal Theorem is proved by rounds. In each round every candidate is selected with a small
probability; a class with exactly one selected, unblocked candidate is served; candidates in conflict with the
selection are removed; additional coin flips make the loss equal for all candidates. A weight of each candidate
(its normalized numbers of conflicts) decreases by a fixed factor in each round. When the weights are small, a
counting argument completes the choice. In our application the number of classes is polynomial in the list size
and all codegrees are bounded, so that tail bounds for sums of independent indicators and union bounds are
sufficient.

## Credit to prior work

* **M. Delcourt, L. Postle**, *Finding an almost perfect matching in a hypergraph avoiding forbidden
  submatchings*, J. London Math. Soc. 114(2) (2026), e70660; arXiv:2204.08981. **S. Glock, F. Joos, J. Kim,
  M. Kühn, L. Lichev**, *Conflict-free hypergraph matchings*, J. London Math. Soc. 109(5) (2024), e12899.
  **The source of the method.** The theorem that we prove directly is a special case of Theorem 1.16 of
  Delcourt and Postle. Version 1 used that theorem as a cited theorem.
* **A. D. Pollington**, *On the density of B₂-bases*, Discrete Math. 58 (1986), 209–211. **The closest earlier
  idea** for the main theorem. Pollington adapted the random construction of Ajtai, Komlós and Szemerédi to
  perfect difference sets and got the counting function `A(n) > (n·log n)^{1/3}/10³`. His construction controls
  the counting function; it gives no bound for `a_n`.
* **M. Ajtai, J. Komlós, E. Szemerédi**, *A dense infinite Sidon sequence*, European J. Combin. 2 (1981), 1–11.
  **The model of the proof**: random blocks at dyadic scales, a logarithmic gain over the greedy construction,
  and an invariant that is proved for a random superset of the block.
* **V. F. Lev**, *Reconstructing integer sets from their representation functions*, Electron. J. Combin. 11(1)
  (2004), #R78: the greedy bound `O(n³)`. **A. Pollington, C. Vanden Eynden**, *The integers as differences of a
  sequence*, Canad. Math. Bull. 24(4) (1981), 497–499: a perfect difference set with cubic growth.
* **J. Cilleruelo, M. B. Nathanson**, *Perfect difference sets constructed from Sidon sets*, Combinatorica 28(4)
  (2008), 401–414: Problem 1.
* The lower bound: repository [lechmazur/erdos_1194](https://github.com/lechmazur/erdos_1194) (Lean proof), and
  the contributors named on the forum page of Erdős Problem 1194 (https://www.erdosproblems.com/1194).
* The Lean statement of the problem: google-deepmind/formal-conjectures (Apache-2.0), file
  `FormalConjectures/ErdosProblems/1194.lean`.

The full reference list is at the end of the paper.

## Contents

| Path | Content |
|---|---|
| `paper/erdos1194_upper_bound.md` | The proof, version 2 (reference text). |
| `paper/erdos1194_upper_bound.tex` | LaTeX version (amsart). |
| `paper/erdos1194_upper_bound.pdf` | PDF of the LaTeX version (compiled with tectonic). |
| `paper/v1/` | Version 1 (markdown, LaTeX, PDF): the proof modulo the cited theorem of Delcourt and Postle. |
| `lean/Erdos1194Greedy.lean` | Lean 4 proof of the **classical** bound `a_n ≤ 16·n³`. It does not prove Theorem 1. |
| `tests/` | Test and simulation programs of the AI agents, recorded outputs, and four of the sets that the referee constructed. |
| `STATUS.md` | Open risks. |

## How to run the tests

Requirements: Python 3 with `numpy`, a C compiler, and the SAT solver `cadical` on the `PATH` (for `e2e.py` only).

```
cd tests
cc -O2 -o h0_brute h0_brute.c
cc -O2 -o h0_fixed h0_fixed.c
cc -O2 -o stt_sim stt_sim.c -lm
cc -O2 -o lemc lemc.c
python3 check_paper.py                               # counting lemmas and constants, some seconds
python3 run_h0.py quick                              # conflict system from the definition, about 1 minute
python3 run_h0b.py quick                             # the same in the sparse regime, about 2 to 4 minutes
python3 e2e.py 8 5 60 12 1 quick_c60_D12             # five stages of the construction, about 1 to 2 minutes
python3 verify_set.py reference/A_c60_D12_6.txt      # checks a saved set from the file only
./stt_sim 400 48 0 0.25 0.2 0.5 0 11 2               # rounds of Appendix A, some seconds
python3 ref_sim.py 2 80 40 48 10 240 1380 0.08 6     # identities of the round, about 30 seconds
./lemc 6 120 4 3 7 11 12 0 2 1                       # Lemma C by brute force, 1 second
```

[`tests/README.md`](tests/README.md) explains each program, the recorded outputs and the full-size runs.

## How this work was produced

The proofs, the texts and the programs were produced by Claude (Anthropic) AI agents under the direction of the
owner of this repository (GitHub user `schulzee`): author agents, an editor agent, referee agents, an agent for
the literature search and an agent that prepared this repository. The owner selected the problem and directed
the work. No human checked the mathematics line by line. Each referee agent worked from the texts and wrote its
own test programs.

## License

Apache-2.0, see `LICENSE`.
