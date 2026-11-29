# Notes on the exponent gap in Erdős problem 1194

**Status: AI-generated. No human has reviewed any part of these notes.** They do not change the known bounds
for the problem: the exponent for all `n` is between 2 (the Lean-verified lower bound of the GitHub user
`lechmazur`) and 3 (the main theorem of this repository, `a_n <= C n^3 / log n`; for its verification status, which
includes a reported Lean proof, see the status file of the repository).

The notes collect side results from the work on the exponent gap: results that have a proof and an independent
check, with a status mark and a "Check" line for each item. Items without an independent check are in the last
mathematical section, "Reported, not yet refereed", without proofs.

## Files

| File | Content |
|---|---|
| `exponent-gap.pdf` | the notes (25 pages) |
| `exponent-gap.tex` | LaTeX source; compile with `tectonic exponent-gap.tex` |
| `exponent-gap.md` | the same content in Markdown (mathematics in TeX notation) |
| `programs/` | the verification programs that the notes cite |
| `programs/outputs/` | their recorded outputs |

## Contents

1. Status, attribution, results
2. Quadratic checkpoints in one perfect difference set: `R(N_j) <= 26 N_j^2 + O(N_j)` along a sequence; the same
   set has exponent exactly 4 for all `n`
3. A lower bound for every `N`: `R(N) >= L_N + 1 >= (0.548 - o(1)) N^(6/5)`; a relaxation that shows where the
   method stops
4. Capacity of separated rulers: exact values `T(3..6) = 12, 18, 23, 28`; bounded ratio below `2s` marks;
   `T <= (4.87 + o(1)) s^(7/5)` at `2s` marks
5. The architecture barrier and the density dictionary: which statements are theorems and which are heuristics
6. Designed constructions and their limits: a fully designed set with exponent `2 + sqrt(3)`; cubic barriers;
   the row-shift scheme as a documented dead end, with its data
7. What does not transfer
8. Reported, not yet refereed
9. Open questions
10. Programs

## Who did what

The mathematics was done by AI models in work directed by the repository owner: GPT-6.2 Astra (OpenAI), Claude
agents (Anthropic), and earlier documents by other OpenAI models. Section 1.3 of the notes gives the attribution
item by item, with the classical sources. One exponent (the mark bound of Section 3) is in an earlier note of
another project; Remark 3.3 cites it.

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
```

`shift_results_modified.tsv` and `shift_results_original.tsv` are the recorded runs of the row-shift scheme up to
`N = 2^20` and `N = 65536`. `outputs/shift_modified_to_4096.txt` is a short run made again for these notes; it
agrees with the recorded file. `./capfree 6 29` (the certificate for `T(6) = 28`) needs about `3.5 * 10^9` search
nodes; its recorded result is in `outputs/capfree.txt` and was not run again.
