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
  below `o(n^2)`; so covering and separation alone cannot give the lower bound `n^2`. No perfect difference
  set has increasing gaps. A conditional lower bound of the order `n^2`.
- Section 10: lifts of Singer sets, a fixed host, gap words, automatic sets; for every `c > 6` a perfect
  difference set with `a_n << n^c` that is sparse at some heights.
- Sections 11 and 12: tests of five routes of an outside report (all negative).
- Section 13: separated blocks with few marks; the curve of exponents; the cost of patches.
- Section 14: Question 4 in exact form, with a proof of its implication.
- Sections 15 and 16: open questions; the list of the dead ends.

**Most of version 2 has no referee.** Sections 11 to 14 come from reports of single agents; the writer of the
notes derived their proofs again, and that is the only check. See "What needs the next referee" below.

## Files

| File | Content |
|---|---|
| `exponent-gap.pdf` | the notes (69 pages) |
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
| Thm. 9.1 | a set with covering and separation and tops `o(n^2)` | PROVED | Claude; shorter proof by GPT | GPT (first proof); the text of the notes: writer only |
| Prop. 9.3 | no perfect difference set has increasing gaps (a repeated sum at 29) | PROVED | Claude | GPT |
| Prop. 9.4 | positive density of labels with at most `K` gaps gives `limsup a_n / n^2 >= rho / (2 H_K)` | PROVED | GPT | writer only |
| Lem. 9.6, 9.7, Prop. 9.8 | three lemmas from designs that gave no power | PROVED | Claude | GPT |
| Prop. 10.1 to 10.4 | lifts of Singer sets: winding criterion, rotation without wrap, the shell lifts only below the largest gap, no exact interval | PROVED | Claude; GPT (10.3(ii)) | Claude (10.3(ii)); the rest: writer only |
| Sec. 10.2, 10.3 | a fixed host (Lemma 10.5 PROVED; feasibility tables COMPUTED, reported); bounded overtaking dead for `B <= 6` (COMPUTED, reported) | as stated | GPT | Claude |
| Prop. 10.6 | no automatic Sidon set is a difference basis | PROVED | GPT | Claude |
| Thm. 10.7 | for every `c > 6` a perfect difference set with `a_n << n^c` and `A(x) << x^(theta/c)`, `theta < 1`, infinitely often | PROVED | GPT | Claude (argument); the text of the notes: writer only |
| Sec. 11.1 | largest gap of Singer sets over all multipliers, all prime powers `q <= 2999` | COMPUTED (reported) | outside report (route); Claude | none |
| Prop. 11.2 | a Sidon subset of the parabola block over `Z/p^k` has `O(P^(2/3))` marks | PROVED | Claude | writer only |
| Prop. 12.1 | the block form of the two-point relaxation is feasible at `N ~ k^(5/3)` | PROVED | Claude | writer only |
| Sec. 12.2 | a joint program of the known counting inequalities gives no gain | COMPUTED (reported) | outside report (program); Claude | none |
| Prop. 13.1, Thm. 13.2, Prop. 13.3 to 13.5 | Question Q: the finite test, a capacity inequality for every number of marks, the curve of exponents, the density of patches, sparse checkpoints | PROVED; computations COMPUTED (reported) | Claude | writer only |
| Cor. 13.7 | forced reuse of witness pairs | PROVED | Claude (referee of round six) | writer only |
| Thm. 14.3 | sorted blocks give `a_n <= C n^3` with quadratic checkpoints; sorting exponent `a` gives `3 + 2a` | PROVED | Claude | writer only |
| Prop. 14.4 to 14.6 | the exponent `a = 1/2` holds; the parabola does not sort better; `(c_1 + 1) c_2 >= 4` | PROVED | Claude | writer only |
| Thm. 14.7, Prop. 14.8 | clusters in the designed set; threshold `2 sqrt 3 - 1` | PROVED; CONDITIONAL | Claude | writer only |
| Sec. 15, 16 | open questions; dead ends | OPEN; as marked | | |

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

Statements of version 2 with a proof in the notes and no referee of the present text:

1. Theorem 9.1 (the text; the referee accepted an earlier proof) and Corollary 9.2.
2. Proposition 9.4.
3. Propositions 10.1, 10.2, 10.4; Lemma 10.5; Proposition 10.6 (the texts).
4. Theorem 10.7 and Remark 10.8, with Lemma 8.14 and Theorem 8.15 on which they depend.
5. Lemma 11.1 and Proposition 11.2.
6. Proposition 12.1.
7. Proposition 13.1, Theorem 13.2, Propositions 13.3, 13.4, 13.5, Corollary 13.7.
8. Lemmas 14.1, 14.2, Theorem 14.3, Propositions 14.4, 14.5, 14.6, Theorem 14.7, Proposition 14.8.
9. The fixes of version 1 after the second report (Remark 8.5, Lemmas 8.2 and 8.3).

All statements with the marks REPORTED and COMPUTED (reported) rest on internal reports; their programs are
not in this repository.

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
```

`shift_results_modified.tsv` and `shift_results_original.tsv` are the recorded runs of the row-shift scheme up to
`N = 2^20` and `N = 65536`. `outputs/shift_modified_to_4096.txt` is a short run made again for these notes; it
agrees with the recorded file. `./capfree 6 29` (the certificate for `T(6) = 28`) needs about `3.5 * 10^9` search
nodes; its recorded result is in `outputs/capfree.txt` and was not run again. The programs of two experiments
that the notes describe (the row-cover experiment of Remark 8.5 and the measurement of Remark 8.13) are not in
this repository.

To make the LaTeX file and the PDF again, in this directory:

```
python3 tools/md2tex.py && python3 tools/compare_md_tex.py && tectonic exponent-gap.tex
```
