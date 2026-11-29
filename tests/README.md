# Tests

Nothing in this directory is a proof. The programs test the model, the reduction and the counting lemmas of
`paper/erdos1194_upper_bound.md` at small sizes. They do **not** test the cited theorem [DP, Theorem 1.16]: a
SAT solver takes its place, at parameters where a solution is easy to find.

All programs except `verify_set.py` were written by AI referee agents, independently of the author agent. The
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
| `e2e.py` | The construction of §7, stage by stage: thinning (§4), explicit `H′`, `cadical` in place of the cited theorem, then exact checks that do not use `H′`: (S1)–(S3), Sidon property, coverage of `[1, 2N_j]`, `max A_j ≤ 3P_j`, (R5). It also measures the invariant `max r_A(u)` and the quantity `Y(u)` of Lemma 5. Arguments: `N0 STAGES c D0 SEED [TAG]`, with `P_j = ⌈c·N_j³/ln N_j⌉`. It writes `e2e_TAG.txt` and `A_TAG_<stage>.txt` into the current directory. | `python3 e2e.py 8 5 60 12 1 quick_c60_D12` |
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

## Limits

* The constants of the proof (`D₀ = N^{1/60}`, `C₁ ≈ 10¹²/α`) are far outside any computation.
* The runs use `D0 = 12 … 24` kept candidates for each class, where a conflict-free choice is easy to find. They do
  not test the cited theorem at its threshold.
* The tests confirm that the reduction is sound at small sizes (a conflict-free choice gives a correct block)
  and that the measured counts are below the bounds of Lemma 3.
