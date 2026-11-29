# Tests

Nothing in this directory is a proof. The programs test the model, the reduction and the counting lemmas of
`paper/erdos1194_upper_bound.md` at small sizes, and they simulate the rounds of the proof of the Star
Transversal Theorem (paper, Appendix A). They do **not** test the Star Transversal Theorem at the sizes of the
proof: in the end-to-end test a SAT solver takes its place, at parameters where a solution is easy to find, and
the simulations of the rounds run at sizes where the constants of the proof do not operate.

All programs except `verify_set.py` and `stt_sim.c` were written by AI referee agents, independently of the author
agents. `stt_sim.c` was written by the agent that wrote the proof of Appendix A. The
only changes made for this repository: header comments, the path of the helper binaries, and the `quick` option
of `run_h0.py` and `run_h0b.py`. The logic is not changed.

**Numbering.** `e2e.py`, `h0_brute.c` and `h0_fixed.c` were written against an earlier write-up of the argument.
Their printed labels use its numbers: "Lemma 2" there is Lemma 3 of the paper, "Lemma 3(b)" there is Lemma 4(b)
of the paper. The values `N^1.5` and `N^1.4` printed by `e2e.py` are the budgets of that write-up
(`θ = 1/20`); the paper uses `N^1.2` and `N^1.15` (`θ = 1/60`). At the tested sizes the measured invariant is
above these budgets (`N^0.2 > 40` is necessary; see the remark after Lemma 5 in the paper). `check_paper.py`
uses the numbers of the paper.

## Requirements

* Python 3 (tested with 3.12). `e2e.py` needs `numpy` (tested with 2.5.5). The other programs use the standard
  library only.
* A C compiler for `h0_brute.c` and `h0_fixed.c`.
* The SAT solver `cadical` on the `PATH` for `e2e.py` (tested with 3.1.0).

## Programs and commands

Run the commands in this directory.

```
cc -O2 -o h0_brute h0_brute.c
cc -O2 -o h0_fixed h0_fixed.c
```

| Program | What it does | Command (small size) |
|---|---|---|
| `check_paper.py` | Lemma 3(b) on random pairs; the count of Lemma 3(d); the count "48N" of Lemma 5, case i = 1, o = 3; the numerical constants of §5 and §7. Fixed seed. | `python3 check_paper.py` |
| `h0_brute.c` + `run_h0.py` | Builds the conflict system `H₀` of §3 from the definition (goodness of a set by (g1) and (g2) on its points) for random instances. Compares the measured degrees with the bounds of Lemma 3. Searches for minimal bad sets of size 5 (the paper says: none). | `python3 run_h0.py quick` |
| `h0_fixed.c` + `run_h0b.py` | The same in the sparse regime: exact degrees of sampled candidates in the full `H₀`; minimal bad 5-sets in random induced subsystems. | `python3 run_h0b.py quick` |
| `e2e.py` | The construction of §7, stage by stage: thinning (§4), explicit `H′`, `cadical` in place of the transversal theorem, then exact checks that do not use `H′`: (S1)–(S3), Sidon property, coverage of `[1, 2N_j]`, `max A_j ≤ 3P_j`, (R5). It also measures the invariant `max r_A(u)` and the quantity `Y(u)` of Lemma 5. Arguments: `N0 STAGES c D0 SEED [TAG]`, with `P_j = ⌈c·N_j³/ln N_j⌉`. It writes `e2e_TAG.txt` and `A_TAG_<stage>.txt` into the current directory. | `python3 e2e.py 8 5 60 12 1 quick_c60_D12` |
| `verify_set.py` | Reads a saved set and checks from the file only: all differences are distinct; `[1, TOP]` is covered; prints the maximum of `a_n·ln n/n³`. Pure Python. Written for this repository. | `python3 verify_set.py reference/A_c60_D12_6.txt` |

Without `quick`, `run_h0.py` runs 12 instances (about 1.5 minutes of CPU time) and `run_h0b.py` runs 9 instances
(about 3 minutes of CPU time; the referee recorded 7.5 minutes of wall time).

## Recorded outputs of this repository (`output/`)

Each program was run once on 2026-11-29 with the commands of the table, at low priority (`nice -n 19`).

| File | Command | Result | Time |
|---|---|---|---|
| `output/check_paper.txt` | `check_paper.py` | 7086 pairs with (g1), 0 not Sidon; Lemma 3(d): at most 32 (bound 1296); Lemma 5: ratio 0.156 of the bound 48N; constants as in the paper | 4 s |
| `output/run_h0_quick.txt` | `run_h0.py quick` | 5 instances; "ALL BOUNDS HOLD" 5 times; 0 minimal bad 5-sets | 1 min 17 s |
| `output/run_h0b_quick.txt` | `run_h0b.py quick` | 3 sampled candidates: all degrees below the bounds (largest ratio 0.163 for `deg₄`); 1 subsystem with 5 059 960 good 4-sets: 0 minimal bad 5-sets, "ALL BOUNDS HOLD" | 3 min 47 s wall time, 1 min 55 s CPU time |
| `output/e2e_quick_c60_D12.txt`, `output/A_quick_c60_D12_4.txt` | `e2e.py 8 5 60 12 1 quick_c60_D12` | 5 stages (N = 8 … 128); all exact checks `True` in each stage; final set: 430 elements, Sidon, `[1, 256]` covered. The output is equal to the first five stages of the referee's run `reference/e2e_c60_D12.txt` (same seed), except the solver times. | 2 min 18 s |
| `output/verify_set.txt` | `verify_set.py` on the five saved sets | all Sidon; coverage `[1, 512]`, `[1, 1024]` or `[1, 256]` as stated by the logs | some seconds |

`e2e.py` saves the set of each stage; only the set of the last stage is kept in `output/`.

## Outputs of the referees (`reference/`)

These files were produced by the AI referee on 2026-11-29 and are copied without change.

| File | Content |
|---|---|
| `reference/e2e_c60_D12.txt`, `e2e_c30_D16.txt`, `e2e_c20_D24.txt`, `e2e_c10_D16.txt` | Logs of the four complete end-to-end runs of paper §9 (`N0 = 8`; 7, 7, 6, 6 stages; seeds in the first line of each log). Commands: `python3 e2e.py 8 7 60 12 1 c60_D12`, and the same form for the others. A run with 7 stages took about 25 to 30 minutes for the referee; it uses large arrays (memory use was not measured). |
| `reference/A_c60_D12_6.txt`, `A_c30_D16_6.txt`, `A_c20_D24_5.txt`, `A_c10_D16_5.txt` | The final sets of these runs (before the shift by +1): 1698, 1654, 750, 650 elements. |
| `reference/run_h0.txt`, `reference/run_h0b.txt` | Full outputs of `run_h0.py` and `run_h0b.py`. |

Two further runs of the referee, with `c = 8, D0 = 20` and `c = 5, D0 = 24`, gave no result: the SAT solver made
no decision at stage 0 in 17 minutes and the referee stopped them. These parameters make a very dense first stage.
Their logs are not included.

Summary of the four complete runs (from the logs; `verify_set.py` reproduces the last column from the sets):

| `c`, `D0` | Stages (largest N) | Final \|A\| | max A | max of `a_n·ln n/n³` in the last stage |
|---|---|---|---|---|
| 60, 12 | 7 (512) | 1698 | 3 872 073 062 | 174.65 |
| 30, 16 | 7 (512) | 1654 | 1 936 289 655 | 88.99 |
| 20, 24 | 6 (256) | 750 | 181 520 752 | 57.64 |
| 10, 16 | 6 (256) | 650 | 90 740 656 | 28.58 |

The maximum over all `2 ≤ n` is larger (up to 1248.62 at `n = 2`), because the first stage is not efficient for
small `n`. This agrees with the theorem, which has a constant `C` and no claim on its size.

## Programs for the Star Transversal Theorem (version 2)

```
cc -O2 -o stt_sim stt_sim.c -lm
cc -O2 -o lemc lemc.c
cc -O2 -o thin thin.c -lm
```

| Program | Author | What it does | Command (small size) |
|---|---|---|---|
| `stt_sim.c` | author of the proof | Random star system (`n` classes, `ell` candidates each, conflicts of size 2 and 4), then the round of §A.5 exactly (selection, coins, blocked, killed, clean classes, trimming). `mode 0`: the weight cap follows the schedule of the proof; `mode 1`: the cap is the current maximal weight. At the end a greedy completion and a check of the transversal against all original conflicts. Arguments: `n ell w2 w4 eps gamma mode seed [every] [maxrounds]`, with `w2 = d₂/ell`, `w4 = 3·d₄/ell³`. | `./stt_sim 400 48 0 0.25 0.2 0.5 0 11 2` |
| `ref_sim.py` | referee | Independent simulation of the same round (needs `numpy`). It checks in each sample the deterministic statements (Lemma R0(a), (c); the inequality behind (A6.2); the invariants (J1), (J2)) and compares the expectation identities of §A.6.1, §A.6.3–§A.6.4, §A.6.8 with Monte Carlo totals, at the initial state and at a state after some rounds. The printed label "(6.2)" is (A6.2) of the paper. | `python3 ref_sim.py 2 80 40 48 10 240 1380 0.08 6` |
| `lemc.c` | referee | Brute force for Lemma C and for the count behind item (h): `H₀` from the definition, then for random `c₁` and all `c₂` the number of common triples. Arguments: `N W nI i_1..i_nI nA a_1..a_nA nc1 seed`. | `./lemc 6 120 4 3 7 11 12 0 2 1` |
| `thin.c` | referee | The thinned system `H′` from the definition on a small instance; prints the maximal degrees, codegrees, `classDeg` and `commonDeg`. These sizes are outside the regime of items (h), (i); the output says nothing about their constants. | `./thin 16 20000 8 1` |

Recorded outputs of this repository (`output/`, runs of 2026-11-29 at `nice -n 19`):

| File | Result | Time |
|---|---|---|
| `output/stt_sim_quick.txt` | two runs. `400 48 0 0.25 0.2 0.5 0 11 2` (conflicts of size 4): 7 rounds, final list size 13, a list failure in all 7 rounds, transversal found, 0 original conflicts inside. `800 250 0.25 0 0.159 0.3 0 7 3` (pairs): 9 rounds, final list size 122, 2 rounds with a list failure, transversal found, 0 original conflicts inside. | 7 s and 1 s |
| `output/ref_sim_quick.txt` | `2 80 40 48 10 240 1380 0.08 6`: 0 violations of the row inequality and of Lemma R0(c) in both phases; all `z(total)` of the expectation identities are between −0.9 and +0.8 | 35 s |
| `output/lemc_quick.txt` | 2 candidates `c₁`: all bounds hold (largest count of Lemma C: `0.0324·(n³W + n²W²)`; the bound is `9216·(n³W + n²W²)`) | below 1 s |
| `output/thin_quick.txt` | one instance; `max classDeg = 701`, `max commonDeg = 244` of 247 kept candidates (outside the regime) | 2 s |

"List failure" in `stt_sim`: some class had fewer survivors than the schedule wants; the program then continues
with the smaller list size. This happens in most rounds at these sizes; the proof needs much larger lists.

Outputs of the agents (`reference/`, copied without change except where noted):

| File | Content |
|---|---|
| `reference/stt_sim_runs_C.txt`, `reference/stt_sim_runs_B_partial.txt` | Raw outputs of five complete runs of `stt_sim` by the author of the proof, and of one run that was cut (the line `== …` gives the arguments). The author reports 24 runs in total; the other outputs, among them the three runs in which the completion got stuck, were not saved. Summary in paper §9. |
| `reference/ref_sim_seed2.txt` | Run 2 of the referee (40 classes, lists of 48, 300 samples; initial state and state after 6 rounds). |
| `reference/ref_sim_seed1.txt` | Run 1 of the referee (50 classes, lists of 24, 800 samples). Its second phase did not run: the lists had fallen to size 3 and the program stopped with an error. The error message of the interpreter is removed from the copy. |
| `reference/lemc_runs.txt`, `reference/thin_runs.txt` | Outputs of the referee's runs of `lemc` and `thin`. |

## Limits

* The constants of the proof (`D₀ = N^{1/60}`, `C₁ ≈ 10¹²/α`) are far outside any computation.
* The runs use `D0 = 12 … 24` kept candidates for each class, where a conflict-free choice is easy to find. They do
  not test the transversal theorem at its threshold.
* The simulations of the rounds use `ε` between 0.05 and 0.2 and lists of 24 to 500 candidates. The proof uses
  `γ = 10⁻²`, `δ = 10⁻³` and a list size above a threshold near `10¹⁰⁹` (referee's estimate). The simulations do
  not test the tail bounds.
* The tests confirm that the reduction is sound at small sizes (a conflict-free choice gives a correct block)
  and that the measured counts are below the bounds of Lemma 3.
