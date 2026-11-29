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
statements; a referee of another model family found them (see "The referee report" below). Read every result
with that in mind.

## Files

| File | Content |
|---|---|
| `exponent-gap.pdf` | the notes (41 pages) |
| `exponent-gap.md` | the reference text in Markdown (mathematics in TeX notation) |
| `exponent-gap.tex` | LaTeX source, made from the Markdown file by `tools/md2tex.py`; compile with `tectonic exponent-gap.tex` |
| `tools/compare_md_tex.py` | compares the Markdown file and the LaTeX file (mathematics, and words outside mathematics) |
| `programs/` | the verification programs that the notes cite |
| `programs/outputs/` | their recorded outputs |

## Status table

"GPT" is a model of OpenAI (GPT-6.2 Astra, if no other name is given). "Claude" is an agent of Anthropic.
"Notes report" is the referee report of GPT-6.2 Astra on the first draft (2026-11-29). "Writer" is the Claude
agent that wrote the notes. PROVED = a complete proof is in the notes. REPORTED = the proof is in an internal
report and is not included. CONDITIONAL = proved from a hypothesis that is not proved.

| Item | Result | Status | Proposed by | Checked by |
|---|---|---|---|---|
| Thm. 2.3 | one perfect difference set with `R(N_j) <= 26 N_j^2 + O(N_j)` along a sequence | PROVED | Claude (compact form); GPT and Claude (far form) | GPT (notes report); program |
| Thm. 2.4 | the same set has `a_n <= 2^17 n^4` for all `n` and `a_n >= 9 n^4` infinitely often | PROVED | Claude | GPT (notes report; one false step at the first stage, repaired); program |
| Prop. 2.5 | quadratic checkpoints with bounded ratios are impossible for linearly many marks | PROVED | Claude | GPT (notes report) |
| Thm. 3.1 | `k` marks that measure each `d <= N` exactly once: `N <= 2 k^(5/3)` | PROVED | GPT; the exponent is in an earlier public AI note (Remark 3.3) | Claude; program |
| Cor. 3.2 | `R(N) >= L_N + 1 >= (0.5479 - o(1)) N^(6/5)` for every set and every `N` | PROVED | GPT | Claude; constants corrected after the notes report |
| Prop. 3.4 | a real relaxation with two-point constraints stops at the exponent 3/5 | PROVED | GPT | Claude (writer; the explicit constants have no other check); program |
| Rem. 3.5 | a linear program that cannot prove more than `d^2 log^3 d` | REPORTED | GPT | Claude |
| Sec. 4.1 | exact capacities `T(3..6) = 12, 18, 23, 28` | COMPUTED | Claude | two programs of Claude agents; GPT enumerated the four witnesses |
| Thm. 4.3 | Fejér-kernel inequality; bounded `T/s` for at most `(2 - eps) s` marks | PROVED | Claude | GPT (notes report) |
| Thm. 4.5 | `T <= (4.87 + o(1)) s^(7/5)` at `2s` marks | PROVED | GPT (exponent); Claude (constant) | Claude; GPT (notes report) |
| Sec. 5 | architecture barrier, density dictionary, Singer lifts | PROVED, REPORTED, HEURISTIC, as marked | Claude; GPT | GPT (outside report, Astra, notes report); Claude |
| Thm. 6.1 | for each `eps > 0` a fully designed set with `a_n <= C n^(2 + sqrt 3 + eps)` | PROVED | Claude | GPT |
| Prop. 6.3 | a decoupled low digit costs a cube (form with `W >= N`) | PROVED | Claude; two corrections by GPT | writer; program for the counterexample |
| Sec. 6.2 | cubic barriers for window and low-digit certificates | PROVED | GPT (6.4); Claude and GPT (6.5) | Claude (6.4); GPT (6.5) |
| Sec. 6.3 | row-shift scheme: conditional exponents 11/4 and 23/8; under a measured hypothesis the degree certificate gives the cubic bound again | PROVED, CONDITIONAL, COMPUTED; a dead end | GPT (scheme); Claude (6.7, 6.9) | Claude (scheme); GPT (6.7, 6.9, notes report) |
| Sec. 7.1 | three lemmas on the Heilbronn mechanism | PROVED | Claude | GPT (notes report) |
| Sec. 7.2, 7.3 | Pilatte's basis and Cilleruelo's sequence have few close pairs | REPORTED | GPT (7.2); Claude (7.3) | Claude (7.2); GPT (7.3) |
| Sec. 7.4 | self-similar sets and automatic sets have too few elements | PROVED | GPT | Claude |
| Thm. 8.4 | one set with `R(s_j) << s_j^2.9` at checkpoints and `a_n << n^3.48` for all `n` | PROVED | GPT | Claude (two agents); the text of the notes: writer only |
| Rem. 8.5 | exponent 2.88 under a hypothesis on row covers; a finite experiment (cover exponent about 1.02) is against the hypothesis | CONDITIONAL; COMPUTED | GPT | Claude (experiment) |
| Prop. 8.6, 8.7 | one interval: clusters with at most `m` marks and `O(N / sqrt m)` marks in total; at least `N / (4 m^(2/3))` marks | PROVED | GPT | Claude; the text of the notes: writer only |
| Prop. 8.8 | shell inequality; groups without a common difference cannot all be sublinear | PROVED | GPT | Claude; conclusion corrected after the notes report |
| Prop. 8.9 | for an exponent below 3, `A(x) = O(x^(1/3))` is impossible | PROVED | GPT | Claude |
| Prop. 8.10, 8.11 | palette threshold `K ~ D / (2 log D)` in a random model | PROVED | GPT | writer (Claude); notes report (same family) |
| Lem. 8.12, Rem. 8.13 | a sufficient colouring lemma; a second proof of `n^3 / log n` | PROVED from one cited theorem; the second proof is CONDITIONAL | GPT | writer (Claude); notes report (same family) |
| Sec. 8.4 | further statements of internal reports | REPORTED | GPT; Claude | as stated there |
| Sec. 9 | open questions | OPEN | | |

## The referee report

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
proved part. Their proofs are now written out in Section 8. **The text after the revision, including all of
Section 8, has not been refereed again.**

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
