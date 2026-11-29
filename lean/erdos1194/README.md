# Erdős Problem 1194, upper side: a Lean 4 proof of `a_n ≤ C · n³ / log n`

A complete formal proof (Lean 4 with Mathlib; no `sorry`, no additional axiom) of Theorem 1 of the paper
in this repository (`paper/erdos1194_upper_bound.md`):

> There is a perfect difference set `A` of positive integers and a constant `C` such that
> `a_n ≤ C · n³ / log n` for every `n ≥ 2`, where `a_n` is the larger element of the unique pair of `A`
> with difference `n`.

This is a one-logarithm improvement of the known upper bound `a_n ≪ n³`. It answers Problem 1 of Cilleruelo
and Nathanson (2008; "Problem 4.1" in the version on the web page of the first author). It is **not** a
solution of Erdős Problem 1194, and the formal proof makes no novelty claim.

## What is proved (exact text)

File `Erdos1194/Main.lean` (85 lines; read this file first):

```lean
theorem Erdos1194Final.erdos_1194_upper_log :
    ∃ A : Set ℕ, Erdos1194.IsPerfectDifferenceSetInt A ∧ ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      ∀ a, Erdos1194.IsLargerElement A n a → (a : ℝ) ≤ C * (n : ℝ) ^ 3 / Real.log n
```

The statement uses three definitions of
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (commit `9097e2f9`),
which are imported, not copied:

```lean
-- FormalConjecturesForMathlib/Data/ZMod/PerfectDifferenceSet.lean
def IsPerfectDifferenceSet (D : Set ℕ) (n : ℕ) : Prop :=
  D.offDiag.BijOn (fun (a, b) => (a - b : ZMod n)) {x : ZMod n | x ≠ 0}
-- FormalConjectures/ErdosProblems/1194.lean, namespace Erdos1194
def IsPerfectDifferenceSetInt (A : Set ℕ) : Prop := 0 ∉ A ∧ IsPerfectDifferenceSet A 0
def IsLargerElement (A : Set ℕ) (n a : ℕ) : Prop := a ∈ A ∧ ∃ b ∈ A, a = b + n
```

`Main.lean` also proves the same theorem with every definition unfolded:

```lean
theorem Erdos1194Final.erdos_1194_upper_log_elementary :
    ∃ A : Set ℕ, 0 ∉ A ∧
      (∀ m : ℤ, m ≠ 0 → ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℤ) - (p.2 : ℤ) = m) ∧
      ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ a b : ℕ, a ∈ A → b ∈ A → a = b + n →
        (a : ℝ) ≤ C * (n : ℝ) ^ 3 / Real.log n
```

How to read it: `A` is a set of natural numbers without 0. `ZMod 0` is `ℤ`, and `Set.BijOn` on the pairs of
distinct elements says that every non-zero integer is `a − b` for exactly one pair. `IsLargerElement A n a` says
that `a` is the larger element of a pair with difference `n`. The constant `C` is chosen before `n`. `Real.log`
is the natural logarithm; for `n ≥ 2` it is positive (for `n = 1` it is 0, and division by 0 is 0 in Lean; so
the condition `2 ≤ n` is necessary). `FINAL_AUDIT.md`, section 4, has this check in eight points.

## Size and versions

59 Lean files, 21,587 lines in `Erdos1194/`; 2 third-party files, 850 lines, in `vendor/`; 61 modules.

| component | version |
|---|---|
| Lean | `leanprover/lean4:v4.33.1` (file `lean-toolchain`) |
| Mathlib | tag `v4.33.1`, commit `0df444a360eaa60ab8c11dca51a86af692955474` |
| formal-conjectures | commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (Apache-2.0); its file `1194.lean` is used unchanged |
| other packages | as in `lake-manifest.json` (batteries, aesop, Qq, proofwidgets, plausible, importGraph, LeanSearchClient, Cli) |

## Build and check

### With lake

Requirement: [elan](https://github.com/leanprover/elan) (it installs the toolchain of `lean-toolchain`), git,
and a network connection for the first build.

```
cd lean/erdos1194
lake exe cache get        # downloads the compiled Mathlib (several GB on disk)
lake build                # builds the support library of formal-conjectures from source, then the 61 modules
```

Then check the axioms. Make a file `Check.lean` with the two lines

```lean
import Erdos1194.Main
#print axioms Erdos1194Final.erdos_1194_upper_log
```

and run `lake env lean Check.lean`. Expected output:

```
'Erdos1194Final.erdos_1194_upper_log' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**What was verified for the lake build (2026-11-29, one machine, macOS on Apple silicon).** A copy of exactly
the files of this directory (no `.lake` directory) was put in an empty place, and these commands were run:

| command | result | time |
|---|---|---|
| `lake exe cache get` | lake cloned Mathlib, formal-conjectures and the other packages from GitHub at the revisions of `lake-manifest.json`; the cache tool unpacked 8,689 Mathlib files; exit code 0 | 97 s |
| `lake build` | `Build completed successfully (9051 jobs).`; exit code 0; 61 compiled modules of this project; no error; the manifest was not changed | 4 min 20 s (about 28 minutes of CPU time, in parallel) |
| `lake env lean Check.lean` | the expected line above; exit code 0 | some seconds |

Before that, the same was done once in a first copy with `lake update` (it wrote `lake-manifest.json`) and
`lake build`, with the same result.

**What was not verified.** The download of the Mathlib archives: on the test machine all archives were in the
local cache of the user, so the cache tool downloaded nothing. An outside user downloads them (several hundred
MB). formal-conjectures has no binary cache: lake compiles its support library (about 270 files) from source;
this is the larger part of the build time. No other operating system and no other machine was tested. The
audit script `final_audit.sh` was not run against the lake build; the kernel replay with `leanchecker` belongs
to the script build below. `lake build` prints linter warnings (unused variables and similar) and the axiom
reports of `Erdos1194/Audit.lean`; these are not errors.

### With the scripts of the project (the audit)

The project was developed and audited with a script build that needs no lake project here. It needs a built
checkout of formal-conjectures at the commit above:

```
git clone https://github.com/google-deepmind/formal-conjectures && cd formal-conjectures
git checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get && lake build FormalConjectures.ErdosProblems.«1194»
cd /path/to/lean/erdos1194
export FC_DIR=/path/to/formal-conjectures
./build.sh            # compiles the 61 modules of modules.txt in order; prints BUILD OK
./final_audit.sh      # the complete audit; prints FINAL AUDIT: PASSED
```

Environment variables: `FC_DIR` (required), `LEAN` (default `lean`), `LEANCHECKER` (default `leanchecker`, the
kernel replay tool of the toolchain), `NICE` (default 10). `modules.txt` has one line for each module: module
name, source file, imported modules of the list.

The audit (`FINAL_AUDIT.md`) passed twice from an empty build directory before the sources were put here: a
fresh build of the 61 modules; a text scan (no `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`,
`opaque`, `extern` and others); all 2,843 declarations of the project in the namespaces `Erdos1194Log` and
`Erdos1194Final`; `#print axioms` for the final theorem and 90 others; a second build with the plain compiler;
a replay of all declarations of the 61 modules in the kernel by `leanchecker`; 66 acceptance commands. The
audit script was not run again in this directory after the copy; the Lean sources here are byte-identical to
the audited ones.

## The trusted base

A reader who accepts the following accepts the theorem:

1. The Lean 4 kernel, version 4.33.1, and the three standard axioms `propext`, `Classical.choice`, `Quot.sound`.
2. Mathlib at the commit above, as compiled. For the statement: `Set`, `Set.offDiag`, `Set.BijOn`, `ZMod`, the
   casts `ℕ → ℤ` and `ℕ → ℝ`, the real numbers with `*`, `/`, `^`, `≤`, and `Real.log`.
3. The three definitions of formal-conjectures quoted above. (The unfolded theorem removes this item.)
4. No definition of this project. The 21,587 lines here and the 850 vendored lines are proof. An error in a
   definition or in an intermediate statement of the project cannot make the final statement false; it could
   only make the proof fail.

Mathlib and formal-conjectures were not re-checked from source by the audit (the kernel replay covers the
modules of this project and the vendored modules).

## What is NOT covered

1. **No value of the constant `C`.** The theorem is an existence statement. The thresholds of the proof are
   existential; no numeral for `C`, `C₁` or `N*` is proved.
2. **Only the upper bound, for one set.** Nothing is proved about all perfect difference sets: no lower bound,
   no answer to the question of Erdős Problem 1194. The corollary `a_n = o(n³)` is not stated in Lean.
3. **No novelty or priority claim** is part of the formal proof.
4. **Appendix B of the paper** (the transversal theorem with a smaller constant from the theorem of Delcourt and
   Postle) is not formalized. The Lean proof does not use that theorem.
5. **The numerical tests** of the paper and its statements on other work are not part of the formal proof.
6. **The paper text is not formalized sentence by sentence.** The Lean proof follows the route of the paper (far
   blocks, conflict system, random thinning, Star Transversal Theorem by a nibble, counting finish). The
   differences between the Lean proof and the text of the paper (version 2.2):
   - *Transversal on all classes.* In Lean a transversal is a function on the whole class type, and the Star
     Transversal Theorem and the counting finish have the instance `[Nonempty V]`. The paper defines a
     transversal on the classes only (since version 2.1). The versions without the instance are false; they
     and their refutations are kept in `CountingFinish.lean`.
   - *Lemma 5.* One common bound `N^(1 + 15θ/2)` for each case (paper: `Λ₉·N·D₀⁷·(log N)⁶`); failure probability
     `1/100` for each case (paper: `N^(−70)`); in the cancelling case with one candidate `64·N·D₀` (paper: `8N·D₀`);
     several `µ_j ≤ 1` of the paper are cruder bounds with a factor `log N` or `N·D₀`; other pattern constants in
     place of `Λ₈ = 8⁴`. There is no step `η_N ≤ log N`; the threshold depends on `C₁`. The two corrected counts
     of the cases with two candidates (`8np`; independent signs) are in the paper since version 2.2.
   - *Lemma 4.* Item (f) is split in two halves with failure probability 1/80 each; the items (e), (g), (h), (i)
     are stated on the events that their proofs use; the quantities with `H′` are stated for kept candidates;
     means are bounded by `N^(−1/2)` (paper: `N^(−0.8)`, `N^(−1.9)`). In Lemma 4⁺(i) the total is 63,521,686
     (paper: 63,521,189; see the paper, §8 item 8).
   - *Lemma C* is proved without the step "the signs of a relation sum to 0", with the constant 8192 (paper:
     9216). The pattern counts of Lemma 3(e) give 256 (paper: 4096). Lemma 3(c), (d) need fewer hypotheses.
   - *Star Transversal Theorem.* Each probabilistic statement of the round has its own threshold `ℓ₀`; the union
     bound gives `180·e^(−7)` (paper: `729·e^(−7)`); Lemma R3 is proved without "effective causes"; `G(f) ≤ k` is
     stated for unserved classes only; Claim A does not use (K2); Lemma R6 does not use Claim A; the finish uses
     `4·w ≤ 1/2` (paper: `(8/3)·w ≤ 1/3`); the trimmed system is a star system of its own. The letter for the
     exponent of (Q0) is `a` in Lean (paper: `ν`), and a candidate is `s` in some places (paper: `y`).
   - *Application.* No trimming of the lists; `C₁ = 10¹²/α` for every `α > 0`.
   - *Proof of Theorem 1 from the Stage Lemma.* `N₀` is not a power of two; explicit thresholds; the bound
     `M₀ < P₀` of the paper is replaced by `a ≤ 3P` for every stage, so the constant is `max(3c + 1, 3P₀ + 1)`;
     Lemma 1 is proved for an upper bound `M` in place of `max A`.

   Where the text and the formal proof differ, the formal proof is the authority for Theorem 1.

## What the formalization found

- Four statements of the Lean plan were false and were repaired before their proofs were written:
  1. the counting finish for list size `ℓ = 0` (the weight `(2/0)^(|R|−1)` is 0 in Lean and the lists can be
     empty); repaired by the hypothesis `1 ≤ ℓ`;
  2. the counting finish for an empty candidate type (the conclusion asks for a function from the classes to the
     candidates); repaired by `[Nonempty V]`;
  3. the Star Transversal Theorem for an empty candidate type; the same repair;
  4. one part of the statement of Lemma R3 (`G(f) ≤ k` for all classes `f`; the lists have a meaning for
     unserved classes only); repaired by the restriction to unserved classes.
  The false versions 2 and 3 are kept with kernel-checked refutations (`not_countingFinishV1`,
  `not_starTransversalTheoremV1` in `CountingFinish.lean`).
- In the paper it found: the two wrong counts in Lemma 5 (the outside referee of version 2.1 found the same
  two), the off-by-one in three tail events of Lemma 4, the condition `C₁ ≥ 1.02` in §6, the missing sentence on the
  structure of the new state in Appendix A, and the empty case of the transversal theorem. All are corrected
  in the paper (versions 2.1 and 2.2).

## Module map

| Paper | Lean files in `Erdos1194/` |
|---|---|
| Theorem 1 (final statement) | `Main.lean` |
| Definitions; statements of the modules | `Defs.lean`, `Statements.lean`, `ProbStatements.lean`, `ToolStatements.lean`, `STT/Statements.lean`, `T5/Statements.lean` |
| The chain from the module theorems to Theorem 1 | `Skeleton.lean` |
| §2 Lemma 1 (far block) | `FarBlock.lean` |
| §7 (schedule, one step, limit) | `Schedule.lean`, `StageStep.lean`, `Limit.lean` |
| §3 Lemma 2 (transversals) | `Transversal.lean`, `Basics.lean` |
| §3 Lemma 3(a), (b), (c) | `H0Structure.lean`, `H0Pairs.lean`, `H0Relation.lean` |
| §3 Lemma 3(d), (e), (f) | `H0Triples.lean`, `H0Quads.lean`, `CommonPartners.lean`; collected in `ConflictSystem.lean` |
| §5 Lemma C | `CommonTriples.lean` |
| §4 (T1), (T2), Lemma T; §A.2 (P1)–(P4) | `Tails.lean`, `Bernstein.lean`, `LemmaT.lean`, `ProbBasics.lean`, `Cover.lean` |
| Inequalities "for N ≥ N\*" | `Asymptotics.lean` |
| §4 Lemma 4(a)–(g); §5 Lemma 4⁺(h), (i) | `Thin4ab.lean`, `Thin4cde.lean`, `Thin4fg.lean`, `Thin4hi.lean` |
| §5 Lemma APP | `Application.lean` |
| §6 Lemma 5 (ten cases) | `Lemma5Case13.lean`, `T5/Basics.lean`, `T5/CaseOne.lean`, `T5/CaseTwo*.lean`, `T5/CaseThree*.lean`, `T5/CaseFour*.lean`, `T5/Assembly.lean` |
| §A.3 (trimmed system, states, Lemma D3), §A.5 Lemma R0 | `STT/Deterministic.lean`, `STT/Common.lean`, `STT/Assembly.lean` |
| §A.4 Lemma S, §A.6.10 numerical conditions | `STT/Schedule.lean` |
| §A.6.1 Claim A | `STT/ClaimA.lean` |
| §A.6.2–§A.6.3 Lemma R3 | `STT/Destroy.lean` |
| §A.6.4, §A.6.6 (expectation of Y; Dist₂) | `STT/ExpectY.lean` |
| §A.6.5, §A.6.8 (Dist₁; shrinking) | `STT/Shrink.lean` |
| §A.6.7 (Deg, Over) | `STT/DegOver.lean`, `STT/DegOverTools.lean` |
| §A.7 Lemma R6, Round Lemma, §A.6.9 | `STT/Weight.lean`, `STT/Round.lean` |
| §A.8 Lemma F, Theorem STT | `CountingFinish.lean`, `STT/Assembly.lean` |
| Axiom reports, kernel-checked examples, non-vacuity tests | `Audit.lean`, `Sanity.lean`, `Sanity2.lean` |

Comments in the Lean files name internal working notes of the project. They are not included, and the
comments are not needed to check the proof. Dictionary: `PAPER_G` is the paper of this repository in its
version 1 (the section numbers §2–§7 are the same in the later versions); `STT_PROOF` is the text that is now
§1, §5 and Appendix A of the paper (its §2–§8 are §A.2–§A.8; its §10 is §5); `FREEZE.md`, `SORRY_LIST.md`,
`WORKPLAN.md`, `BUILD.md`, `BLUEPRINT.md` and package reports are internal working notes, not included.

## Provenance

The Lean proof was written by Claude (Anthropic) AI agents in about 30 work packages, under the direction of
the owner of this repository (GitHub user `schulzee`). The statements of the modules were written first,
frozen, and read against the paper by a second agent before the proofs were written; the proofs were then
written in separate packages and accepted only with the exact frozen statement, no `sorry` and the three
standard axioms. No human wrote or reviewed the Lean code. The Lean kernel checks the proof; it does not
check that the final statement is the intended one. That check is the short reading of `Main.lean` above.

## Credit and licences

- `vendor/` has two unchanged files of [plby/lean-proofs](https://github.com/plby/lean-proofs) (commit
  `8822f7ddef30fadbd92e1c6ab4ed897af356af5e`, Apache License 2.0): a finite probability framework (finite laws,
  independent bits, expectation, union bound, Markov inequality). They keep their copyright and author lines.
  See `vendor/README.md` and the licence texts in `vendor/`.
- The statement uses definitions of google-deepmind/formal-conjectures (Apache-2.0). The project uses Mathlib
  (Apache-2.0).
- The files in `Erdos1194/` and the scripts here are under the Apache License 2.0 of this repository (file
  `LICENSE` at the root of the repository). The Lean files have no licence header: they were not edited after
  the audit, so that they stay byte-identical to the audited sources.
