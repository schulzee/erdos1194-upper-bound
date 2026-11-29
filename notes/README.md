# Notes on the exponent gap in Erdős problem 1194: partial results and dead ends

**Status: AI-generated. No human has reviewed any part of these notes.** They do not change the known bounds
for the problem: the exponent for all `n` is between 2 (the Lean-verified lower bound of the GitHub user
`lechmazur`) and 3 (the main theorem of this repository, `a_n <= C n^3 / log n`, which is machine-checked in
Lean 4; sources in `../lean/erdos1194/`). The problem is open.

**What the notes are.** A record of side results, counterexamples and dead ends from the work on the exponent
gap. Each item has a status mark and a line that says which model family proposed it and which family checked
it.

**What the notes are not.** They are not part of the machine-checked theorem. No result of the notes is
formalized. All checks are checks by AI referees and by small programs. The first draft had several false
statements, and the first revision had three more false assertions; a referee of another model family found
them (see "The referee reports" below). Read every result with that in mind.

## Version 2 (2026-11-29)

Version 1 is the text of the commit `906c8d1` (41 and then 45 pages; two referee reports). Version 2 adds a
front section "Where the problem stands", Sections 9 to 16 and an appendix with tables:

- Section 9: a set in which every positive integer is a difference and every pair with the difference `n` is
  below `o(n^2)`; so covering and separation alone cannot give the lower bound `n^2`. We did not find this
  in the literature; the problem is MacMahon's (1923), three related papers were not consulted, and we make
  no priority claim. A remark on MacMahon's observation at 29 (no perfect difference set has increasing
  gaps). A conditional lower bound of the order `n^2`.
- Section 10: lifts of Singer sets, a fixed host, gap words, automatic sets; for every `c > 6` a perfect
  difference set with `a_n << n^c` that is sparse at some heights.
- Sections 11 and 12: tests of five routes of an outside report (all negative).
- Section 13: separated blocks with few marks; the curve of exponents; the cost of patches.
- Section 14: Question 4 in exact form, with a proof of its implication.
- Sections 16 and 17 (15 and 16 in version 2): open questions; the list of the dead ends.

**Referee of version 2.** GPT-6.2 Astra refereed the commit `258c156` on 2026-11-29 ("the third notes
report"; verdict: ready after the listed fixes). It derived the proofs of Sections 8.1, 8.4 and 9 to 14 again.
It found two false statements (the last claim of Proposition 14.8; a part of Proposition 13.3), one statement
that was false for small `N` (Proposition 14.5), and several statements that were too wide (Section 0,
Remark 10.8, Sections 11, 12.1, 13.4). All are repaired. **The repairs have no referee pass**; see "What needs
the next referee" below. The computations that are marked "reported" have no check outside their source.

## Version 2.2 (2026-11-29)

Version 2.1 is the text of the commit `fa02bbe`. Version 2.2 changes two things.

**A correction of the earlier text.** "Online", "frozen history" and "stage construction" are properties of
a presentation of a set, not of a set: every perfect difference set is the increasing union of its initial
segments. So the bounds "exponent at least 3" that the notes gave for such constructions are bounds for a
stated count or a stated budget of positions. They are not theorems about classes of sets. The corrected
places: Section 0; Section 5.2 (the word "architecture" for sets with many late labels; Corollary 5.4(i) and
(iii)); the paragraph after Proposition 6.3 (a bound for the construction of Theorem 6.1); Remark 10.8;
Sections 8.4, 10 and 13 (wording); Question 6; the introduction of the list of dead ends. The exact form of
the density statement of Section 5 is now in Section 16.2: it holds for sets with `A(R(N)) = N^(1+o(1))`,
and one direction fails with a linear lower bound only.

**New text.** Section 16, "Classes of sets and what is left": thin sets (for `0 < gamma <= 1/3` the least
exponent of a perfect difference set with `A(x) = O(x^gamma)` is exactly `1/gamma`); monotone tops,
non-crossing pairs, short spans; classes without a perfect difference set; the formula
`limsup a_n / n^2 = 1 / (4 (liminf (sqrt(x_(i+1)) - sqrt(x_i)))^2)`; a partition of all perfect difference
sets into settled classes and residual classes; necessary conditions in the residual classes; two targets;
the greedy sets (a question about `R(N)`, not a conjecture for all `n`). Section 14.3: sorting exponents of
algebraic families (reported). Section 15.4: window moments of higher order (one proposition proved; one
construction reported). The text of these sections has no referee pass. No result changes the bounds
`2 <= alpha <= 3`.

## Version 2.1 (2026-11-29)

Version 2 is the text of the commit `0942798`. Version 2.1 changes two things.

**Attribution corrections.**

- The bound `O(q^(3/2))` for the largest gap of a Singer set (Proposition 5.7) and the question of that gap
  (Question 10) are in two MathOverflow questions of February and March 2017 (262063 and 265085) and their
  answers. Proposition 5.7 is that argument with an explicit constant. It is not ours.
- A preprint of 26 October 2026 (arXiv:2610.36207) has the better constant 1.88607. Its Conjecture 7.4 points
  the other way from the gap law of our data; the notes say so next to Question 10.
- The incidence barrier at `q^(3/2)` is cited from arXiv:1109.1573 (only the abstract was read).
- Theorem 3.1 (`N <= 2 k^(5/3)`): the same theorem is in a note of another project of October 2026 (page
  time 2026-10-15, public commit 2026-10-19), with the constant 5.83. Ours has the better constant 1.651.
  Remark 3.3(3) now says exactly this.

**A new Section 15** with results of two more rounds, each proved by one model family and derived again by
the other: several turns of a modular Sidon set are not better than one cut by more than the factor 25
(for Singer sets `L >= T^(4/3) / 21.6`; the exponent 2 only under the gap law of the data; the constructions
with Singer sets are **not** closed by this); a fourth-moment reduction for the gap question; results on the
number of gaps between the two elements of a pair. **The results on spans give the known bound `n^2 / log n`
again and no new unconditional statement about `a_n`.** The text of Section 15 has no referee pass.

## Files

| File | Content |
|---|---|
| `exponent-gap.pdf` | the notes (89 pages) |
| `exponent-gap.md` | the reference text in Markdown (mathematics in TeX notation) |
| `exponent-gap.tex` | LaTeX source, made from the Markdown file by `tools/md2tex.py`; compile with `tectonic exponent-gap.tex` |
| `tools/compare_md_tex.py` | compares the Markdown file and the LaTeX file (mathematics, and words outside mathematics) |
| `programs/` | the verification programs that the notes cite |
| `programs/outputs/` | their recorded outputs |

## Status table

"GPT" is a model of OpenAI (GPT-6.2 Astra, if no other name is given). "Claude" is an agent of Anthropic.
"Notes report" is the referee report of GPT-6.2 Astra on the first draft (2026-11-29); "second notes report" is
its report on the revision with the commit `7c27452` (2026-11-29). "Writer" is the Claude agent that wrote the
notes. PROVED = a complete proof is in the notes. REPORTED = the proof is in an internal
report and is not included. CONDITIONAL = proved from a hypothesis that is not proved.

| Item | Result | Status | Proposed by | Checked by |
|---|---|---|---|---|
| Thm. 2.3 | one perfect difference set with `R(N_j) <= 26 N_j^2 + O(N_j)` along a sequence | PROVED | Claude (compact form); GPT and Claude (far form) | GPT (notes report); program |
| Thm. 2.4 | the same set has `a_n <= 2^17 n^4` for all `n` and `a_n >= 9 n^4` infinitely often | PROVED | Claude | GPT (notes report; one false step at the first stage, repaired); program |
| Prop. 2.5 | quadratic checkpoints with bounded ratios are impossible for linearly many marks | PROVED | Claude | GPT (notes report) |
| Thm. 3.1 | `k` marks that measure each `d <= N` exactly once: `N <= 2 k^(5/3)` | PROVED | GPT; the exponent is in an earlier public AI note (Remark 3.3) | Claude; program |
| Cor. 3.2 | `R(N) >= L_N + 1 >= (0.5479 - o(1)) N^(6/5)` for every perfect difference set and every `N` | PROVED | GPT | Claude; constants corrected after the notes report |
| Prop. 3.4 | a real relaxation with two-point constraints stops at the exponent 3/5 | PROVED | GPT | Claude (writer); the explicit constants: a numerical test only, no proof check |
| Rem. 3.5 | a linear program that cannot prove more than `d^2 log^3 d` | REPORTED | GPT | Claude |
| Sec. 4.1 | exact capacities `T(3..6) = 12, 18, 23, 28` | COMPUTED | Claude | two programs of Claude agents; GPT enumerated the four witnesses |
| Thm. 4.3 | Fejér-kernel inequality; bounded `T/s` for at most `(2 - eps) s` marks | PROVED | Claude | GPT (notes report) |
| Thm. 4.5 | `T <= (4.87 + o(1)) s^(7/5)` at `2s` marks | PROVED | GPT (exponent); Claude (constant) | Claude; GPT (notes report) |
| Sec. 5 | architecture barrier, density dictionary, Singer lifts | PROVED, REPORTED, HEURISTIC, as marked | Claude; GPT | GPT (outside report, Astra, notes report); Claude |
| Thm. 6.1 | for each `eps > 0` a fully designed set with `a_n <= C n^(2 + sqrt 3 + eps)` | PROVED | Claude | GPT |
| Prop. 6.3 | a decoupled low digit costs a cube (form with `W >= N`) | PROVED | Claude; two corrections by GPT | writer; program for the counterexample |
| Sec. 6.2 | cubic barriers for window and low-digit certificates | PROVED | GPT (6.4); Claude and GPT (6.5) | Claude (6.4); GPT (6.5) |
| Sec. 6.3 | row-shift scheme: conditional exponents 11/4 and 23/8; under a measured hypothesis the degree certificate gives the cubic bound again; the certificate failed in the recorded run of the original scheme, and its failure in the modified scheme is an extrapolation | PROVED (implications), CONDITIONAL, COMPUTED, HEURISTIC | GPT (scheme); Claude (6.7, 6.9) | Claude (scheme); GPT (6.7, 6.9, both notes reports) |
| Sec. 7.1 | three lemmas on the Heilbronn mechanism | PROVED | Claude | GPT (notes report) |
| Sec. 7.2, 7.3 | Pilatte's basis and Cilleruelo's sequence have few close pairs | REPORTED | GPT (7.2); Claude (7.3) | Claude (7.2); GPT (7.3) |
| Sec. 7.4 | self-similar sets and automatic sets have too few elements | PROVED | GPT | Claude |
| Thm. 8.4 | one perfect difference set with `R(s_j) << s_j^2.9` at checkpoints and `a_n << n^3.48` for all `n` | PROVED | GPT; text by Claude | Claude (argument); GPT (text, second notes report); two repairs in the lemmas: writer only |
| Rem. 8.5 | the parameter range of the count (infimum `2 lambda + 1`, above 3); exponent 2.88 under a hypothesis on row covers; a finite experiment (cover exponent about 1.02) against the hypothesis | PROVED; CONDITIONAL; COMPUTED (reported; no program here) | GPT; Claude (experiment) | GPT (second notes report); the corrected parameter statement: writer only |
| Prop. 8.6, 8.7 | one interval: clusters with at most `m` marks and `O(N / sqrt m)` marks in total; at least `N / (4 m^(2/3))` marks | PROVED | GPT; text by Claude | Claude (argument); GPT (text, second notes report) |
| Prop. 8.8 | shell inequality; groups without a common difference cannot all be sublinear | PROVED | GPT; text by Claude | Claude (argument); GPT (text, second notes report) |
| Prop. 8.9 | for an exponent below 3, `A(x) = O(x^(1/3))` is impossible | PROVED | GPT | Claude; GPT (second notes report) |
| Prop. 8.10, 8.11 | palette threshold `K ~ D / (2 log D)` in a random model, in the iterated limit (first `n`, then `K`) | PROVED | GPT; text by Claude | writer (Claude); GPT (text, second notes report) |
| Lem. 8.12 | a sufficient colouring lemma | PROVED from one cited theorem | GPT | writer (Claude); GPT (both notes reports) |
| Rem. 8.13 | a second proof of `n^3 / log n` under three hypotheses; four measured stages | CONDITIONAL; COMPUTED (reported; no program here) | GPT | GPT (second notes report) |
| Thm. 8.15 | for each `eps > 0` a perfect difference set with `a_n << n^(8 + eps)`, `A(x) << x^(2 / (3 (8 + eps)))` infinitely often, and `O(T^(2/3))` marks at checkpoints; so a polynomial bound `n^c`, `c > 8`, does not force the density `x^(1/c)` at all heights | PROVED | Claude (exponent 24); GPT (improvement to `8 + eps`) | GPT checked the exponent 24; the text of the `8 + eps` proof: writer only |
| Sec. 8.5 | four further statements of internal reports | REPORTED | GPT | as stated there |
| Thm. 9.1 | a set with covering and separation and tops `o(n^2)` | PROVED | Claude; shorter proof and part (d) by GPT | GPT (first proof; third notes report for the text) |
| Rem. 9.3 | no perfect difference set has increasing gaps: the repeated sum `29 = 2+4+5+8+10 = 14+15` is an observation of MacMahon (1923, p. 653); our addition is one line (uniqueness forces the greedy choice) | CITED; one line PROVED | MacMahon; Claude (the line) | the writer read the source; GPT (the line) |
| Prop. 9.4 | positive density `rho` of labels with at most `K` gaps gives `limsup a_n / n^2 >= rho / (2 H_K)` | PROVED | GPT | Claude (writer); GPT (third notes report) |
| Lem. 9.6, 9.7, Prop. 9.8 | three lemmas from designs that gave no power | PROVED | Claude | GPT |
| Prop. 10.1 to 10.4 | lifts of Singer sets: winding criterion, rotation without wrap, the shell lifts only below the largest gap, no exact interval | PROVED | Claude; GPT (10.3(ii)) | Claude (10.3(ii)); GPT (third notes report) |
| Sec. 10.2, 10.3 | a fixed host (Lemma 10.5 PROVED; feasibility tables COMPUTED, reported); bounded overtaking: finite trees for `B <= 6` (COMPUTED, reported) | as stated | GPT | Claude; GPT (Lemma 10.5, third notes report) |
| Prop. 10.6 | no automatic Sidon set is a difference basis | PROVED | GPT | Claude; GPT (third notes report) |
| Thm. 10.7 | for every `c > 6` a perfect difference set with `a_n << n^c` and `A(x) << x^(theta/c)`, `theta < 1`, infinitely often | PROVED | GPT | Claude (argument); GPT (text, third notes report) |
| Sec. 11.1 | largest gap of Singer sets over all multipliers, all prime powers `q <= 2999`; the logarithmic law is a heuristic model | COMPUTED (reported); HEURISTIC | outside report (route); Claude | none |
| Prop. 11.2 | a Sidon subset of the parabola block over `Z/p^k` has `O(P^(2/3))` marks, for a fixed `p` | PROVED | Claude | GPT (third notes report) |
| Prop. 12.1 | the matrix relaxation (1) to (5) is feasible at `N ~ k^(5/3)` | PROVED | Claude | GPT (third notes report) |
| Sec. 12.2 | a joint program of the known counting inequalities has the same threshold as its first group alone | COMPUTED (reported) | outside report (program); Claude | none |
| Prop. 13.1, Thm. 13.2, Prop. 13.5, Cor. 13.7 | Question Q: the finite test, a capacity inequality for every number of marks, sparse checkpoints, forced reuse of pairs | PROVED; computations COMPUTED (reported) | Claude | GPT (third notes report) |
| Prop. 13.3, 13.4 | the curve of exponents (with `O(.)` mark budgets); the density of patches | PROVED | Claude; corrections by GPT | the corrected texts: writer only |
| Thm. 14.3, Prop. 14.4, 14.6, Thm. 14.7 | sorted blocks give `a_n <= C n^3` with quadratic checkpoints; sorting exponent `a` gives `3 + 2a`; `a = 1/2` holds; `(c_1 + 1) c_2 >= 4`; clusters in the designed set | PROVED | Claude | GPT (third notes report) |
| Prop. 14.5 | the level maps of the parabola do not sort better (for `N >= 10`) | PROVED | Claude; correction by GPT | the corrected text: writer only |
| Prop. 14.8 | exponent of a tower with clusters; the exponent `2 + sqrt 3` goes down for `c <= 2 sqrt 3 - 1` | CONDITIONAL | Claude; correction by GPT | the corrected text: writer only |
| Thm. 15.1, Cor. 15.2 | several turns of a modular Sidon set: reduction to one cut (factor 25); `L >= T^(4/3) / 21.6` for Singer sets with `T < v <= L` | PROVED | GPT; the Singer bound: Claude | Claude (two families); the Singer bound: one check; the text: writer only |
| Sec. 15.2 | largest gap of a Singer set: sources of 2017, the constant 1.88607 of a 2026 preprint, a fourth-moment reduction, incidence and polarity stop at `q^(3/2)` | CITED; PROVED (Prop. 15.3 and the example) | others (the sources); GPT | Claude (two families) |
| Prop. 15.4 to 15.8, Thm. 15.9 | spans of the pairs: growing spans; the uniform span lemma; adjacent gaps `>= X / (log 2 log X)`; polylogarithmic spans with `B / log 2`; power spans with upper density `>= alpha / (1 + alpha)`; bands; a cover with long spans; a perfect difference set with long spans at checkpoints | PROVED; no bound for `a_n` beyond `n^2 / log n` | GPT | Claude (two families); the texts: writer only |
| Sec. 14.3 | sorting exponents of planar functions of Dembowski–Ostrom type and of three families with discrete logarithms: 1/2 and no less (in the stated scope); counting forces no positive exponent | REPORTED | Claude | GPT |
| Prop. 15.10 | window moments: the triple and the quadruple identity | PROVED | GPT | Claude; writer |
| Sec. 15.4 | a perfect difference set with the leading higher moments of the sorted profile at selected scales (it says nothing about sets with `a_n = O(n^2)`) | REPORTED | GPT | Claude |
| Thm. 16.1, 16.2 | thin sets: `c * (upper density exponent) >= 1`; for `0 < gamma <= 1/3` a set with `A(x) <= 2 (x/K)^gamma` and `a_n <= (2K+1) n^(1/gamma)` | PROVED | Claude | GPT; the text: writer only |
| Prop. 16.3, 16.4 | monotone tops, non-crossing pairs, short spans; classes without a perfect difference set | PROVED | Claude | GPT; the text: writer only |
| Prop. 16.5, 16.6 | `limsup a_n / n^2` by the adjacent pairs; tops, density and marks at the checkpoints | PROVED | Claude | GPT; the text: writer only |
| Sec. 16.3, 16.4 | the partition (U1, U2, R1, R2; L1 to L4); necessary conditions in the residual classes; two targets | PROVED (the implications); two memberships REPORTED | Claude; final form by GPT | GPT; the text: writer only |
| Sec. 16.5 | greedy sets: `R(N) <= 16 N^3 + N` (PROVED); data up to `N = 8192` (COMPUTED, reported) | as stated | Claude | GPT |
| Sec. 17, 18 | open questions; dead ends | OPEN; as marked | | |

## The referee reports

The first draft was refereed by GPT-6.2 Astra on 2026-11-29 (another model family than the writer). The
verdict was "revise before publication". The main points, and what was done:

1. Proposition 6.3 was false for its stated range of moduli (counterexample with 67 marks). Repaired with the
   condition `W >= N`; the counterexample is in Note 3 and in `programs/notes_report_checks.py`.
2. Remark 3.5 combined two different random sets. The two statements are now separate.
3. Corollary 6.9 needed a count of short hits; Question 11 claimed an implication that does not hold. Both are
   corrected.
4. The constant of Corollary 3.2 was rounded in the wrong direction (0.548; correct: 0.5479). Note 1 was
   wrong; the constant 0.66 is correct, with the proof of the referee.
5. Theorem 2.4 had a false intermediate inequality at the first stage. Repaired; the statement is the same.
6. The conclusion from the shell inequality was too strong. Section 8.2 has the correct conclusion.
7. Several status descriptions were too strong. They are corrected in the text, in this file and in the table.

The report also said which results of the former section "Reported, not yet refereed" were ready for the
proved part. Their proofs are now written out in Section 8.

The second report (GPT-6.2 Astra, 2026-11-29, on the commit `7c27452`) checked the repairs and the text of
Sections 8.1 to 8.3. Verdict: "ready after the listed fixes". Its points, and what was done:

1. Remark 8.5(1) had a false statement on the range of the parameters. Corrected.
2. The proofs of Lemmas 8.2 and 8.3 each had one false intermediate assertion. Repaired; the statements and
   the constants are the same.
3. Questions 7 and 11 needed exact sufficient hypotheses. Rewritten.
4. The record of the checks, the tables and the attribution are updated.
5. The history of the lower bound in the forum thread is given with its dates and its qualification.
6. The descriptions of the finite checks are more exact; `sec8_checks.py` counts the holes directly.
7. The reported sparse example is now a theorem with a proof (Theorem 8.15), in the stronger form with the
   exponent `8 + eps` that the referee recommended.

**The fixes after the second report, and Section 8.4 with Lemma 8.14 and Theorem 8.15, have no referee pass.**

## What needs the next referee

Only the edits after the third notes report have no referee pass:

1. Section 0: the paragraph on the estimate that returns, and the paragraph on the finite question.
2. Remark 10.8 (new wording); the changed readings in Sections 10.1, 11.1, 11.2, 11.3, 12.1, 13.1, 13.4.
3. Proposition 13.3 with the `O(.)` definitions, with the new proofs of (i) and of `c_P(1) <= 3`.
4. Proposition 13.4(ii) with the anchored cells.
5. Proposition 14.5 (statement for `N >= 10`), Proposition 14.6 (choice of the windows).
6. The paragraph "Two more forms" in Section 14.1 (now with proofs).
7. Proposition 14.8: hypotheses, the supply of primes, and the criterion `c <= 2 sqrt 3 - 1`.
8. The revised questions 4, 5, 6, 8, 10, 12, 13, 15 and the revised list of dead ends.
9. The literature paragraph of Theorem 9.1 and the new form of Remark 9.3 (attribution to MacMahon 1923).
10. All of Section 15 in its printed form (version 2.1), and the changed attributions in Remark 3.3(3),
    Proposition 5.7 and Question 10.
11. Version 2.2: Section 16 in its printed form; Proposition 15.10; the rewritten Section 0; the corrected
    wordings in Sections 5.2, 6.1, 8.4, 10, 13 and in the list of dead ends.

All statements with the marks REPORTED and COMPUTED (reported) rest on internal reports. Their programs and
data are not in this repository. This includes: the host tables and the gap-word search (Section 10), the
Singer lift table (10.1), the scan of the multipliers and the ring-block data (Section 11), the relaxation
and joint-program tables (Section 12), the minima, the patch experiment and the hit counts (Section 13), the
sorted-block search (Section 14), the row-cover experiment (Remark 8.5) and the measurements of Remark 8.13.

## Programs

Python 3 without packages; C programs with `cc -O3` (`shift.c` also needs `-lpthread -lm`). Examples:

```
python3 stages.py compact 3 compact      # writes compact_stage1..3.txt
cc -O2 -o verify verify.c && ./verify compact_stage3.txt 17948
python3 between_checkpoints.py
python3 mark_bound.py
python3 relaxation_profile.py
cc -O3 -o capfree capfree.c && ./capfree 5 24        # s T [marks]
python3 design_check_small.py
cc -O2 -o shift shift.c -lpthread -lm && ./shift mod 1 2 3 8 4096 4096
python3 notes_report_checks.py           # the corrections after the referee report
python3 sec8_checks.py                   # Section 8, small sizes (about 30 seconds)
python3 v2_checks.py                     # Sections 9 to 14, small sizes (about 1 minute)
python3 v21_checks.py                    # Section 15, small sizes
python3 v22_checks.py                    # Section 16 and Proposition 15.10, small sizes
```

`shift_results_modified.tsv` and `shift_results_original.tsv` are the recorded runs of the row-shift scheme up to
`N = 2^20` and `N = 65536`. `outputs/shift_modified_to_4096.txt` is a short run made again for these notes; it
agrees with the recorded file. `./capfree 6 29` (the certificate for `T(6) = 28`) needs about `3.5 * 10^9` search
nodes; its recorded result is in `outputs/capfree.txt` and was not run again. The programs of the experiments
that the notes mark as "reported" are not in this repository (list in the section above).

To make the LaTeX file and the PDF again, in this directory:

```
python3 tools/md2tex.py && python3 tools/compare_md_tex.py && tectonic exponent-gap.tex
```
