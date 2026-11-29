# FINAL_AUDIT — Erdős Problem 1194, upper side (2026-11-29)

*Note for this repository.* This is the audit report of the Lean project, written by the lead agent of the
formalization before the sources were put here. Edits for publication are marked **[ed.]**: names of internal
working notes are removed, and section 6 is brought up to date with version 2.2 of the paper and with the
lake build. "Export tree" below means the clean copy of the sources that is now this directory; the Lean
sources here are byte-identical to it. "The paper" in section 6 is the text as it was before version 2.2
unless an [ed.] note says otherwise.

**Result: FINAL AUDIT: PASSED.** Every step passed, in the working tree and in the export tree (same sources).
The tree has no `sorry`. The final theorem depends on the axioms `propext`, `Classical.choice`, `Quot.sound` only.

Script: `./final_audit.sh` (exit code 0 and the line `FINAL AUDIT: PASSED` only if every step passed).
Outputs: `audit_out/`, `build/` (first build), `build_check/` (second, independent build).

## 1. The final theorem (exact Lean text, `Erdos1194/Main.lean`, namespace `Erdos1194Final`)

```lean
theorem erdos_1194_upper_log :
    ∃ A : Set ℕ, Erdos1194.IsPerfectDifferenceSetInt A ∧ ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      ∀ a, Erdos1194.IsLargerElement A n a → (a : ℝ) ≤ C * (n : ℝ) ^ 3 / Real.log n :=
  Erdos1194Log.erdos_1194_upper_log
```

This statement is written only in definitions of the formal-conjectures project
(`FormalConjectures/ErdosProblems/1194.lean`, commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`), which are imported,
not copied: `Erdos1194.IsPerfectDifferenceSetInt`, `Erdos1194.IsLargerElement`. It has the shape of the variant
`erdos_1194.variants.greedy_upper_bound` of that file,

```lean
theorem erdos_1194.variants.greedy_upper_bound :
    ∃ A : Set ℕ, IsPerfectDifferenceSetInt A ∧ ∃ C : ℝ, ∀ n : ℕ, 0 < n →
      ∀ a, IsLargerElement A n a → (a : ℝ) ≤ C * (n : ℝ) ^ 3
```

with `2 ≤ n` in place of `0 < n` and with the bound divided by `Real.log n`. So the final theorem is itself the
statement "in formal-conjectures definitions only"; the project's own name for it, `Erdos1194Log.MainStatement`,
is equal to this proposition by `rfl` (step d of the audit).

The corollary with every definition unfolded (no project definition, no formal-conjectures definition):

```lean
theorem erdos_1194_upper_log_elementary :
    ∃ A : Set ℕ, 0 ∉ A ∧
      (∀ m : ℤ, m ≠ 0 → ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℤ) - (p.2 : ℤ) = m) ∧
      ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ a b : ℕ, a ∈ A → b ∈ A → a = b + n →
        (a : ℝ) ≤ C * (n : ℝ) ^ 3 / Real.log n
```

It is proved from the final theorem in `Main.lean` (20 lines).

## 2. Result per item

| item | content | result |
|---|---|---|
| a1 | hashes of the two vendored files against `vendor/README.md` | PASS |
| a2 | fresh build of all 61 modules from an empty build directory; 61 `.olean` files; every Lean file is in `modules.txt` | PASS |
| b1 | text scan of the 59 project files: no `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `opaque`, `extern`, `#eval`, `#exit`, `macro`, `notation`, `local instance`, `run_cmd`, `elab`, `syntax`, no `set_option` other than `maxHeartbeats`, no `#print` outside `Audit.lean`; vendored files: no `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `opaque`, `extern` | PASS |
| b2 | no `sorry` in any source file; no warning "declaration uses sorry" in any build log | PASS |
| b3 | namespaces: all 2 843 constants of the project modules are under `Erdos1194Log` or `Erdos1194Final`; all 111 constants of the vendored modules are under `Erdos207`; none in the root namespace or in a Mathlib namespace | PASS |
| c | `#print axioms` for 90 theorems (every statement that was an open leaf during the project, every glue theorem, every theorem of `Skeleton.lean`): each list is a subset of `propext, Classical.choice, Quot.sound`; the three forms of the final theorem: exactly these three | PASS |
| d | the statement: final theorem against its type in formal-conjectures vocabulary; `MainStatement =` that type (`rfl`); the copied definitions `=` the imported ones (`rfl`); real division, real logarithm, natural exponent (`rfl`); `Real.log 1 = 0`, `0 < Real.log 2`; `Main.lean` has 85 lines and one import | PASS |
| e | the trap paragraph (section 4 below; a check by a reader) | written |
| f1 | independent re-check: plain `lean -R <root> -o <olean> <file>` for all 61 modules into a second build directory, no project script; the axiom report of the second build is identical | PASS |
| f2 | external kernel replay: `leanchecker` (the checker that the toolchain 4.33.1 ships; successor of `lean4checker`) on all 61 modules | PASS |
| — | `./accept_all.sh`: 66 acceptance commands of the work packages (theorem has exactly the frozen statement, no `sorry`, standard axioms) | ALL ACCEPT OK |

One event during the audit: the first complete run reported FAIL for b3. The cause was an error in the audit
program itself (two counters without a type annotation; the program did not compile). No statement and no
proof file was changed; the two counters got the annotation `: Nat`, and the complete audit was run again.

Scope of f2: `leanchecker` replays the declarations of the project modules and of the vendored modules in
the kernel. It was not run with `--fresh` (that replays all of Mathlib from the axioms; hours). Mathlib and
the formal-conjectures files are used as compiled. `lean --trust=0` was not used (same scope, slower).

## 3. Complete output of the final run

```
== (a1) vendored files against the hashes of vendor/README.md
PASS  vendor FiniteProbability.lean sha256 f5cc0356f65bb7b5
PASS  vendor FiniteRealExpectation.lean sha256 0483bfc16c26a5a8

== (a2) fresh build of every module from an empty build directory (project script)
PASS  build.sh: 61 modules built, BUILD OK
PASS  every module of modules.txt has an .olean (61)

== (b1) text scan: forbidden words in every Lean file of the project
PASS  no admit/axiom/native_decide/unsafe/implemented_by/opaque/extern/#eval/macro/notation/elab/syntax/set_option in 59 files
PASS  vendor files: no sorry/axiom/native_decide/unsafe/implemented_by/opaque/extern

== (b2) sorry
PASS  no sorry in the sources, no 'declaration uses sorry' warning in the build logs

== (b3) declarations: namespaces (no declaration of the project in the root namespace or in a Mathlib namespace)
PASS  ROOTCHECK ours=2843 vendor=111 outside=0: all project declarations are in Erdos1194Log / Erdos1194Final, all vendor declarations in Erdos207

== (c) #print axioms
PASS  90 theorems: axioms ⊆ {propext, Classical.choice, Quot.sound}
PASS  Erdos1194Final.erdos_1194_upper_log: exactly [propext, Classical.choice, Quot.sound]
PASS  Erdos1194Final.erdos_1194_upper_log_elementary: exactly [propext, Classical.choice, Quot.sound]
PASS  Erdos1194Log.erdos_1194_upper_log: exactly [propext, Classical.choice, Quot.sound]

== (d) Main.lean: the final statement against the formal-conjectures definitions
PASS  statement file compiles: final theorem type, MainStatement = that type (rfl), copies = imported definitions (rfl)
PASS  Main.lean has 85 lines (at most two screens)
PASS  Main.lean has one import (Erdos1194.Skeleton)

== (f1) independent re-check: plain toolchain invocation, second build directory, no project script
PASS  plain 'lean -R <root> -o <olean> <file>' for 61 modules, exit code 0 each
PASS  axiom report of the second build is identical to the first

== (f2) external kernel replay: leanchecker (the checker of the toolchain) on every module
PASS  leanchecker replayed all declarations of 61 modules in the kernel (exit code 0)

FINAL AUDIT: PASSED
EXPORT_AUDIT_RC=0
```

(The run in the working tree has the same output, line for line.)

## 4. The statement, checked by hand (five minutes)

The three definitions (formal-conjectures; verbatim copies are in `Main.lean`, equal to the imported ones by `rfl`):

```lean
def IsPerfectDifferenceSet (D : Set ℕ) (n : ℕ) : Prop :=
  D.offDiag.BijOn (fun (a, b) => (a - b : ZMod n)) {x : ZMod n | x ≠ 0}
def IsPerfectDifferenceSetInt (A : Set ℕ) : Prop := 0 ∉ A ∧ IsPerfectDifferenceSet A 0
def IsLargerElement (A : Set ℕ) (n a : ℕ) : Prop := a ∈ A ∧ ∃ b ∈ A, a = b + n
```

1. **The set is a set of positive integers.** `A : Set ℕ` and `0 ∉ A`.
2. **"Exactly one pair".** `Set.BijOn f s t`: `f` maps `s` into `t`, is injective on `s`, and maps `s` onto `t`.
   Here `s = A.offDiag` (pairs of distinct elements), `t` = the non-zero elements of `ZMod 0`, and `ZMod 0` is `ℤ`
   by definition. The subtraction is in `ℤ` (the casts are applied first), so nothing is truncated. The
   unfolded corollary states this with `∃!` and is proved.
3. **`a_n`.** `IsLargerElement A n a`: `a ∈ A` and `a = b + n` for some `b ∈ A` (addition in ℕ). The bound is
   stated for every such `a`; there is exactly one for `n ≥ 1` (formal-conjectures lemma `IsLargerElement.unique`).
4. **The constant is outside:** `∃ C : ℝ, ∀ n : ℕ, …`.
5. **`2 ≤ n` is present and necessary:** `Real.log 1 = 0`, and `x / 0 = 0` in Lean. For `n ≥ 2`, `Real.log n > 0`.
6. **The bound** `(a : ℝ) ≤ C * (n : ℝ) ^ 3 / Real.log n` is `(C·n³)/log n` with real multiplication and division,
   the natural exponent 3 on the real number `n`, and the natural logarithm of the real number `n`. There is no
   natural-number division, no natural-number subtraction and no `Nat.log`.
7. **`C` is any real number;** a non-positive `C` cannot satisfy the bound (`a ≥ n ≥ 2`).
8. **Not vacuous:** the statement has no hypothesis. A perfect difference set represents every `n ≥ 1`, so for
   every `n ≥ 2` some `a` satisfies `IsLargerElement A n a` (lemma `IsPerfectDifferenceSetInt.exists_isLargerElement`).

## 5. The trusted base of the statement

A reader who accepts the following accepts the theorem:

1. **The Lean 4 kernel**, version 4.33.1, and the three standard axioms `propext`, `Classical.choice`, `Quot.sound`.
2. **Mathlib** (tag `v4.33.1`, commit `0df444a360eaa60ab8c11dca51a86af692955474`), as compiled: for the statement only the
   definitions `Set`, `Set.offDiag`, `Set.BijOn`, `ZMod` (with `ZMod 0 = ℤ`), the casts `ℕ → ℤ`, `ℕ → ℝ`, the real
   numbers with `*`, `/`, `^`, `≤`, and `Real.log`.
3. **Three definitions of formal-conjectures** (commit `9097e2f9…`): `IsPerfectDifferenceSet`
   (`FormalConjecturesForMathlib/Data/ZMod/PerfectDifferenceSet.lean`), `Erdos1194.IsPerfectDifferenceSetInt`,
   `Erdos1194.IsLargerElement` (`FormalConjectures/ErdosProblems/1194.lean`). They are quoted in section 4.
4. Nothing else. No definition of this project is in the statement of `Erdos1194Final.erdos_1194_upper_log`.
   The 21 587 lines of the project and the 850 vendored lines are proof; an error in a project definition or
   in an intermediate statement cannot make the final statement false, it could only make the proof fail.
   The unfolded corollary removes item 3 from the base.

## 6. What the formal proof does NOT cover

1. **No value of the constant `C`.** The theorem is an existence statement. The proof takes thresholds from
   existence statements (`N*`, `ℓ₀`; **[ed.]** the paper, version 2.2, gives `10¹²¹` as a sufficient value of `ℓ₀`); no numeral for `C`, `C₁`, `N*` is proved.
   The paper's values (`C₁ = 2.4·10¹⁴`, `α = 1/200`, `k = 7·10⁷`, `θ = 1/60`) appear partly as parameters
   (`α = 1/200`, `θ = 1/60`, `k = 7·10⁷`, `a = 61`, exponents `6/5`, `23/20`), but `C₁` and `N*` are existential.
2. **Only the upper bound for one set.** Nothing is proved about all perfect difference sets (no lower bound,
   no answer to the question of the Erdős problem itself). `a_n = o(n³)` follows on paper from the theorem; it
   is not stated in Lean.
3. **No novelty or priority claim** is part of the formal proof.
4. **The paper text is not formalized sentence by sentence.** The Lean proof follows the paper's route
   (far blocks, conflict system, random thinning, Star Transversal Theorem by a nibble, counting finish), but:
   - **`[Nonempty V]` repair.** The Star Transversal Theorem and the counting finish are false as formal
     statements for an empty candidate type (a transversal is a function on all classes). The Lean statements
     have the instance `[Nonempty V]`; the paper statement needs "non-empty set of candidates" (**[ed.]** since version 2.1 the paper defines a transversal on the classes only). The false
     versions and their refutations are kept in `CountingFinish.lean` (`not_countingFinishV1`,
     `not_starTransversalTheoremV1`).
   - **Lemma 5, corrected counts (cases with two candidates).** In case "i = 2 (ii)" the mass of one candidate
     is `8np` (the paper has `4np`): a candidate can be the first or the second member of the ordered pair. In
     case "i = 2 (iv)", split "both not active", the relation is `α·d + β·d′ = u` with independent signs
     `α, β ∈ {−1, 0, 1}`, not both zero (the paper has the two signs coupled). Both corrections change constants
     only; the Lean statements were not affected. (**[ed.]** Both are corrected in the paper in version 2.2.)
   - **Lemma 5, other constants.** One common bound `N^(1 + 15θ/2)` per case (paper: `Λ₉·N·D₀⁷·(log N)⁶`);
     failure probability `1/100` per case (paper: `N^(−70)`); the cancelling case with one candidate has
     `64·N·D₀` (paper: `8N·D₀`); several `μ_j ≤ 1` of the paper are replaced by cruder bounds with a factor
     `log N` or `N·D₀`; the pattern factor `Λ₈ = 8⁴` is replaced by other constants.
   - **Lemma 5, "η_N ≤ log N"** (last paragraph of §6) holds only for `C₁ ≥ 1.02`; the Lean proof has no such
     step (the threshold depends on `C₁`). (**[ed.]** The paper states the condition since version 2.2.)
   - **Lemma 4.** The tail events are "at least 101" for the bound "at most 100" (paper: "P(≥ 100)"; **[ed.]** corrected in version 2.2); item (f) is
     split in two halves with failure probability 1/80 each; the items (e), (g), (h), (i) are stated on the
     events that their proofs use; the quantities with `H′` are stated for kept candidates; means are bounded
     by `N^(−1/2)` (paper: `N^(−0.8)`, `N^(−1.9)`). Lemma 4⁺ (i): the total is 63 521 686 (paper: 6.41·10⁷; **[ed.]** version 2.2 of the paper gives 63,521,189 for its own count and explains the difference of 497 in §8, item 8).
   - **Lemma C** is proved without "the signs of a relation sum to 0", with the constant 8192 (paper: 9216).
     The pattern counts of Lemma 3(e) give 256 (paper: 4096). Lemma 3(c), (d) need fewer hypotheses.
   - **Star Transversal Theorem.** Each probabilistic statement of the round has its own threshold `ℓ₀`
     (the paper needs only the round conditions); the union bound of §6.9 gives `180·e^(−7)` (paper: `729·e^(−7)`);
     Lemma R3 is proved without "effective causes"; `G(f) ≤ k` is stated for unserved classes only; Claim A
     does not use (K2); Lemma R6 does not use Claim A; the finish uses `≤ 4·w ≤ 1/2` (paper: `(8/3)·w ≤ 1/3`);
     the trimmed system is a star system of its own; counts are counts of live conflicts.
   - **Application.** No trimming to `h` candidates per class (`Ω″ = Ω′`); `C₁ = 10¹²/α` for every `α > 0`.
   - **Theorem R.** `N₀` is not a power of two; explicit thresholds; the bound `M₀ < P₀` of the paper is replaced
     by `a ≤ 3P` for every stage, so the constant is `max(3c + 1, 3P₀ + 1)`; Lemma 1 for an upper bound `M`.
   - **[ed.]** The complete list of remarks for the paper is in internal working notes of the project (not included); the paper, §8 item 8, summarizes them.
5. **Appendix B of the paper** (the theorem with a smaller constant from the theorem of Delcourt and Postle) and
   every statement that cites that theorem are not formalized; the Lean proof does not use that theorem.
6. **The numerical tests and simulations** of the paper are not part of the formal proof.
7. **Mathlib and formal-conjectures are not re-checked from source** by the audit (see the scope of f2).
8. **[ed.]** The lake build was not verified when this audit was written (the audit used the script build). It was verified afterwards for this directory; see `README.md`, section "Build and check".

## 7. Counts and versions

| | lines | files |
|---|---|---|
| `Erdos1194/` (own code) | 21 587 | 59 |
| `vendor/` (third-party, unchanged, Apache 2.0) | 850 | 2 |
| modules compiled | — | 61 |
| constants (declarations) of the project modules | 2 843 | — |

Lean `leanprover/lean4:v4.33.1`. Mathlib tag `v4.33.1`, commit `0df444a360eaa60ab8c11dca51a86af692955474`.
formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (its file `1194.lean` is used unchanged).
Vendored library: `plby/lean-proofs`, commit `8822f7ddef30fadbd92e1c6ab4ed897af356af5e`, two files.
