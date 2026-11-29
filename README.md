# A perfect difference set with a_n ≤ C·n³/log n (upper side of Erdős Problem 1194)

> **Update (version 3.0, 2026-11-29): Theorem 1 is machine-checked in Lean 4.**
>
> The complete formal proof is in [`lean/erdos1194/`](lean/erdos1194/) (59 files, 21,587 lines, Lean 4.33.1 with
> Mathlib). The final audit passed on 2026-11-29: a build from an empty directory, no `sorry`, only the three
> standard axioms, and a replay of all declarations of the project in the kernel checker. The statement is
> written in the definitions of google-deepmind/formal-conjectures; it is quoted below with its three
> definitions.
>
> **What this changes.** The correctness of Theorem 1 no longer rests on the written text and its AI referees.
> It rests on the Lean kernel, on Mathlib, and on the faithfulness of the formal statement, which a reader can
> check in two minutes below.
>
> **What this does not change.** The result is a one-logarithm improvement of the upper bound. It answers
> Problem 1 of Cilleruelo and Nathanson (2008; "Problem 4.1" in the version on the web page of the first
> author). It is **not** a solution of Erdős Problem 1194. The constant is not explicit. Novelty is checked by
> search only. No human mathematician has reviewed the paper text or the Lean statement.
>
> **Earlier versions.** Version 1: proof modulo one cited theorem (Delcourt–Postle, Theorem 1.16); kept in
> [`paper/v1/`](paper/v1/). Version 2: a direct proof of the special case that is necessary (the "Star
> Transversal Theorem"). Version 2.1: fixes from three AI reports; exact attribution and history. Version 2.2:
> corrections of intermediate formulas that a referee from a different model family (GPT-6.2 Astra) and the
> Lean formalization found; 14 places. The statement of Theorem 1 is the same in all versions. In version 3.0
> the paper changes only in its sentences on the status of the formal proof.

**Status in one paragraph.** This repository contains a written proof, produced by AI agents, that there is a
perfect difference set `A` of positive integers with `a_n ≤ C·n³/log n` for all `n ≥ 2`.
The proof uses no cited result as a black box. Its one tool is a theorem on transversals of "star systems"
without conflicts. This tool is **not a new matching theorem**: up to the value of one constant it is a special case
of Theorem 1.16 of M. Delcourt and L. Postle on conflict-free matchings (their theorem gives it with
a smaller, unspecified constant and needs one hypothesis less), and we give a direct elementary
proof of this case.
**Theorem 1 is machine-checked in Lean 4** (directory `lean/erdos1194/`). The text of the paper was checked by
AI referees only; no human mathematician has reviewed it. Where the text and the formal proof differ in
details, the formal proof is the authority. It is **not** a solution of Erdős Problem 1194. We found no prior
work with this bound (search of 2026-11-29); we do not state novelty as a fact.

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

## The formal statement (check it in two minutes)

File [`lean/erdos1194/Erdos1194/Main.lean`](lean/erdos1194/Erdos1194/Main.lean):

```lean
theorem Erdos1194Final.erdos_1194_upper_log :
    ∃ A : Set ℕ, Erdos1194.IsPerfectDifferenceSetInt A ∧ ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      ∀ a, Erdos1194.IsLargerElement A n a → (a : ℝ) ≤ C * (n : ℝ) ^ 3 / Real.log n
```

The three definitions are those of google-deepmind/formal-conjectures (commit `9097e2f9`; imported, not copied):

```lean
def IsPerfectDifferenceSet (D : Set ℕ) (n : ℕ) : Prop :=
  D.offDiag.BijOn (fun (a, b) => (a - b : ZMod n)) {x : ZMod n | x ≠ 0}
def IsPerfectDifferenceSetInt (A : Set ℕ) : Prop := 0 ∉ A ∧ IsPerfectDifferenceSet A 0
def IsLargerElement (A : Set ℕ) (n a : ℕ) : Prop := a ∈ A ∧ ∃ b ∈ A, a = b + n
```

Reading: `A` is a set of positive integers (`0 ∉ A`). `ZMod 0` is `ℤ`; the map `(a, b) ↦ a − b` from the pairs of
distinct elements of `A` to the non-zero integers is a bijection, so every non-zero integer is a difference in
exactly one way. `IsLargerElement A n a` says that `a` is the larger element of a pair with difference `n`; this
is `a_n`. One real constant `C` is chosen before `n`. The bound is `C·n³/log n` with real division and the
natural logarithm; `2 ≤ n` is necessary because `log 1 = 0`. The same file proves the statement with all
definitions unfolded (`erdos_1194_upper_log_elementary`). The theorem depends on the axioms `propext`,
`Classical.choice`, `Quot.sound` only. Build instructions, the trusted base, the list of what is not covered
and the differences from the paper text: [`lean/erdos1194/README.md`](lean/erdos1194/README.md).

## What is not claimed

* **Not a solution of Erdős Problem 1194.** The problem (Erdős 1980) asks how fast `a_n/n` must grow. For every
  perfect difference set and for each fixed constant `B > 1/2 + γ − log log 2` (`γ` is Euler's constant; the
  bound is about 1.44), `a_n > n²/(2·log 2·(log n − log log n + B))` for infinitely many `n`. This lower bound
  has a Lean proof in the public repository [lechmazur/erdos_1194](https://github.com/lechmazur/erdos_1194) of
  the GitHub user `lechmazur` (29–30 April 2026); it is Lean-verified by its author and was not re-checked by us.
  The gap between `n²/log n` and `n³/log n` remains. It is a full power of `n`.
* **Only a logarithmic improvement.** A greedy construction gives `a_n ≪ n³`. The greedy step is in Hall (1947),
  without a growth bound; a greedy sequence with cubic growth is due to Erdős (reported by Pollington and Vanden
  Eynden 1981), and Lev (2004) wrote the greedy construction out and states the bound `O(n³)` for the n-th element of the set; the bound for `a_n` is a short deduction from his count. Theorem 1 improves the cubic
  bound by one factor `log n`. The exponent 3 is not improved.
* This tool is **not a new matching theorem**: up to the value of one constant it is a special case
  of Theorem 1.16 of M. Delcourt and L. Postle on conflict-free matchings (their theorem gives it with
  a smaller, unspecified constant and needs one hypothesis less), and we give a direct elementary
  proof of this case.
  The proof of the paper is the semi-random nibble of Delcourt and Postle, specialised to a disjoint union of
  stars, with three technical changes that the special case permits (paper §1). We claim no novelty for it.
* **Not a density record.** The set of this construction has at most `O((x·log x)^{1/3})` elements below `x`
  (an upper bound). Pollington (1986) proves a lower bound of the same order for his set, and
  Cilleruelo–Nathanson (2008) have denser sets.
* **Not explicit.** The proof is an existence proof. The constant `C` is not computed and is very large.
* **Not stated as new.** A literature search found no prior work for Theorem 1. A search cannot exclude
  unpublished or unindexed work.

## Verification status

| Part | Status |
|---|---|
| Derivation of Theorem 1 from the transversal theorem (paper §2–§4, §6, §7) | Two independent AI referee passes (Claude agents): one on an earlier internal write-up of the argument with other parameters (θ = 1/20), one on version 1 as a whole. Both verdicts: "correct after the listed fixes"; all fixes are applied. For version 2 the constants `α`, `C₁` have new values; the referee of the new part checked the places that these values touch. **Not peer reviewed by a human.** |
| Star Transversal Theorem (paper §1, proof in Appendix A) | **One** AI referee pass. Verdict: "correct"; the referee derived each step again and found "no gap and no false step". Its estimate that the proof is correct up to local repairs of constants: 93 %. The tail bounds were checked by hand only. |
| Application of the transversal theorem (paper §5: Lemma C, Lemma 4⁺, Lemma APP) | The same referee pass. Verdict: "correct after two minor fixes"; the fix that concerns the paper is applied, the other concerns a draft Lean statement. Its estimate: 93 %, conditional on the lemmas of §3 and §4. The referee of version 2 derived §5 again completely (its estimate: 96 %). |
| The assembled text | **Version 2 was refereed once as a whole** (one AI referee; program comparison with the two source texts; all 28 PDF pages read). Verdict: "Correct after the listed fixes. No fix changes a statement, a constant or a proof step." Its estimate that Theorem 1 is proved by the text, up to local repairs of constants: 85 %; remaining risk in §A.6, Lemma 3 and Lemma 5. **Version 2.1 (the fixes of that report: renamed letters, Appendix B, wording) was not refereed.** |
| Relation to Delcourt–Postle (paper §1, Appendix B) | Written out and checked by one AI referee: the transversal theorem follows from their Theorem 1.16 with a smaller, unspecified constant and without one hypothesis; the constant 1/200 of the paper does not follow. The proof of their theorem was not checked. |
| Second route: the cited theorem [Delcourt–Postle, Theorem 1.16] | Published in a refereed journal. Not used by the proof of version 2. Version 1 (`paper/v1/`) derives the result from it; an AI referee checked the cited paper in part only, and the concentration steps of that paper are not verified by us. |
| Novelty | Literature search on 2026-11-29 by an AI agent: **we found no prior work** for Theorem 1. Six papers were then read in full text (Chen–Fang 2027, Fang 2021, Chen–Fang 2022 part II, Ruzsa 2026, Chen–Fang 2011, Fang 2020); none has a statement on `a_n`. Two items were read in part only (Fang 2024; a 2008 survey of Cilleruelo, from a poor copy); they also have no statement on `a_n` in the parts that were read. A second reading of the sources of the search by a further AI agent did not change the result. Limits of the search: paper §8, item 5. No novelty is claimed for the transversal theorem. |
| **Formal proof** | **Complete; see [`lean/erdos1194/`](lean/erdos1194/).** Lean 4.33.1 with Mathlib; 21,587 lines; final audit passed (fresh build, no `sorry`, three standard axioms, second build with the plain compiler, kernel replay with `leanchecker`). It covers Theorem 1 with its whole proof, with a formal proof of the Star Transversal Theorem. It does not cover Appendix B, the value of a constant, or the statements on other work. |
| Human peer review | **None**, of the paper text and of the Lean statement. |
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
stage; this follows the method of Ajtai, Komlós and Szemerédi (whose blocks are at geometric scales `10^i`).

The Star Transversal Theorem is proved by rounds; this is the nibble of Delcourt and Postle in the special case of stars. In each round every candidate is selected with a small
probability; a class with exactly one selected, unblocked candidate is served; candidates in conflict with the
selection are removed; additional coin flips make the first-order deletion mass equal for all candidates (they do not make the actual loss probabilities equal). A weight of each candidate
(its normalized numbers of conflicts) decreases by a fixed factor in each round. When the weights are small, a
counting argument completes the choice. In our application the number of classes is polynomial in the list size
and all codegrees are bounded, so that tail bounds for sums of independent indicators and union bounds are
sufficient.

## Credit to prior work

* **M. Delcourt, L. Postle**, *Finding an almost perfect matching in a hypergraph avoiding forbidden
  submatchings*, J. London Math. Soc. 114(2) (2026), e70660; arXiv:2204.08981. **The source of the method.**
  This tool is **not a new matching theorem**: up to the value of one constant it is a special case
  of Theorem 1.16 of M. Delcourt and L. Postle on conflict-free matchings (their theorem gives it with
  a smaller, unspecified constant and needs one hypothesis less), and we give a direct elementary
  proof of this case.
  The proof of the paper is their semi-random nibble specialised to a disjoint union of stars: the random step,
  the wasteful deletion, the equalising coin flip, the weighted degree and its recursion, and the scheme
  "rounds, then a finishing lemma" are theirs. Version 1 used their theorem as a cited theorem.
* **S. Glock, F. Joos, J. Kim, M. Kühn, L. Lichev**, *Conflict-free hypergraph matchings*, J. London Math. Soc.
  109(5) (2024), e12899: the independent origin of conflict-free matchings, with a random greedy process; their
  theorem gives almost perfect matchings only. **P. Bennett, M. Delcourt, L. Li, L. Postle**, Electron. J.
  Combin. 33(2) (2026), #P2.18: an earlier application of Theorem 1.16 of Delcourt–Postle to a disjoint union
  of stars.
* **P. Erdős**, *A survey of problems in combinatorial number theory*, Ann. Discrete Math. 6 (1980), 89–115,
  p. 100: the source of the problem.
* **M. Hall, Jr.**, *Cyclic projective planes*, Duke Math. J. 14 (1947), 1079–1090, Theorem 3.1 and Lemma 3.1:
  the existence of an infinite perfect difference set and the greedy step (the least missing difference, a new
  pair of integers), without a growth bound.
* **A. D. Pollington**, *On the density of B₂-bases*, Discrete Math. 58 (1986), 209–211. **The closest earlier
  idea** for the main theorem. Pollington adapted the random construction of Ajtai, Komlós and Szemerédi to
  perfect difference sets and got the counting function `A(n) > (n·log n)^{1/3}/10³`. His construction controls
  the counting function; it gives no bound for `a_n`.
* **M. Ajtai, J. Komlós, E. Szemerédi**, *A dense infinite Sidon sequence*, European J. Combin. 2 (1981), 1–11.
  **The model of the proof**: random blocks at geometric scales, a logarithmic gain over the greedy construction,
  and an invariant that is proved for a random superset of the block.
* **A. Pollington, C. Vanden Eynden**, *The integers as differences of a sequence*, Canad. Math. Bull. 24(4)
  (1981), 497–499: a perfect difference set with cubic growth; they report that Erdős constructed such a
  sequence with the greedy algorithm. **V. F. Lev**, *Reconstructing integer sets from their representation
  functions*, Electron. J. Combin. 11(1) (2004), #R78: the greedy construction written out; Lev bounds the number of excluded choices at step `n` and states the bound `O(n³)` for the n-th element.
* **J. Cilleruelo, M. B. Nathanson**, *Perfect difference sets constructed from Sidon sets*, Combinatorica 28(4)
  (2008), 401–414: Problem 1 (this is its label in the arXiv version; "Problem 4.1" in the version on the web page of the first author).
* The lower bound: repository [lechmazur/erdos_1194](https://github.com/lechmazur/erdos_1194) of the GitHub user
  `lechmazur` (Lean proof, April 2026), and the contributors named on the forum page of Erdős Problem 1194
  (https://www.erdosproblems.com/1194).
* The closest earlier remark on the direction of the proof that we found: a note of the GitHub user `memoatwit`
  (repository `memoatwit/erdos_1194`, 10 June 2026), which says about Problem 1 of Cilleruelo–Nathanson that
  "probabilistic and algebraic (projective-plane) constructions remain untested". It has no construction and
  no bound.
* The Lean statement of the problem: google-deepmind/formal-conjectures (Apache-2.0), file
  `FormalConjectures/ErdosProblems/1194.lean`.

The full reference list is at the end of the paper.

## Contents

| Path | Content |
|---|---|
| `paper/erdos1194_upper_bound.md` | The written proof, version 3.0 (reference text of the paper). |
| `paper/erdos1194_upper_bound.tex` | LaTeX version (amsart). |
| `paper/erdos1194_upper_bound.pdf` | PDF of the LaTeX version (compiled with tectonic). |
| `paper/v1/` | Version 1 (markdown, LaTeX, PDF): the proof modulo the cited theorem of Delcourt and Postle. |
| `lean/erdos1194/` | **The complete Lean 4 proof of Theorem 1**, with build files, audit script and audit report. |
| `lean/Erdos1194Greedy.lean` | An earlier, separate Lean 4 proof of the **classical** bound `a_n ≤ 16·n³`. It does not prove Theorem 1. |
| `tests/` | Test and simulation programs of the AI agents, recorded outputs, and four of the sets that the referee constructed. |
| `notes/` | Notes on the exponent gap: partial results and dead ends. **Not part of the machine-checked theorem**; AI-refereed only. See the next section. |
| `STATUS.md` | Open risks. |

## Notes on the exponent gap: partial results and dead ends

The directory [`notes/`](notes/) has a separate document, `notes/exponent-gap.pdf` (version 2.2, 89 pages; reference text
`notes/exponent-gap.md`). It is a record of the work on the gap between the exponents 2 and 3 after the proof
of Theorem 1.

**What it is.** Side results with proofs, counterexamples, conditional statements and documented dead ends.
Examples: one perfect difference set with `R(N_j) = O(N_j²)` along a sequence of checkpoints (`R(N)` is the
largest `a_n` with `n ≤ N`), and exponent exactly 4 between the checkpoints; the lower bound
`R(N) ≥ (0.5479 − o(1))·N^{6/5}` for every perfect difference set and every `N`; one set with checkpoint
exponent 2.9 and exponent 3.48 for all `n`; for each `c > 8` a set with `a_n ≤ C·n^c` that is sparse at
some heights; barriers for several kinds of designed construction. Each item
has a status mark and says which model family proposed it and which family checked it
([status table](notes/README.md)).

**What it is not.** It is **not part of the machine-checked theorem**: no result of the notes is formalized,
and Theorem 1 does not use the notes. It is **AI-refereed only**. A referee of another model family found
several false statements in the first draft and three more in the first revision; they are repaired.
Version 2 adds a one-page summary ("Where the problem stands"), Sections 9 to 16 and a list of dead ends;
a referee of another model family read version 2 and found more errors, which are repaired; the
repairs of that last round have no referee pass, and the reported computations have no outside check. Version 2.1
corrects three attributions (the bound for the largest gap of a Singer set is from 2017; a 2026 preprint has a
better constant; the mark bound `N ≤ 2k^{5/3}` is the theorem of an earlier note of another project, with a
better constant here) and adds Section 15, whose results give no new bound for `a_n`. Version 2.2
adds a partition of all perfect difference sets into settled and residual classes (Section 16) and corrects
earlier wording: bounds for constructions in stages are bounds for a count, not theorems about classes of sets. The notes do **not** change the bounds for the problem: the exponent for all `n` is between
2 and 3 before and after them. Erdős Problem 1194 is open.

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
the work. The Lean proof was written by Claude agents in about 30 work packages; the Lean kernel checks it. No human checked the mathematics line by line. Each referee agent worked from the texts and wrote its
own test programs.

## License

Apache-2.0, see `LICENSE`.
