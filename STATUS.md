# Status and open risks (version 3.0)

Date: 2026-11-29. This file lists what is established and what can still be wrong.

## Summary

| Question | Answer |
|---|---|
| Is Theorem 1 machine-checked? | **Yes.** The complete Lean 4 proof is in `lean/erdos1194/` (59 files, 21,587 lines; Lean 4.33.1 with Mathlib). The final audit passed on 2026-11-29. |
| What does the correctness of Theorem 1 rest on now? | On the Lean kernel, on Mathlib (as compiled), and on the faithfulness of the formal statement: one theorem and three definitions of google-deepmind/formal-conjectures, quoted in the README. It does not rest on the paper text or on the AI referees any more. |
| Does the proof use a cited theorem as a black box? | No. The Lean proof contains a formal proof of the Star Transversal Theorem. The theorem of Delcourt and Postle is not used. |
| Is the transversal theorem new? | No. Up to the value of one constant it is a special case of Theorem 1.16 of Delcourt and Postle (paper, Appendix B; not formalized), and its proof is their nibble specialised to stars. |
| Did a human mathematician check the paper text or the Lean statement? | No. |
| Is the result known to be new? | No. A search on 2026-11-29 and a second reading of its sources found no prior work for Theorem 1. An expert was asked; there is no reply yet. |
| Does it solve Erdős Problem 1194? | No. It improves the upper bound by one logarithm and answers Problem 1 (Problem 4.1 in the author-hosted version) of Cilleruelo–Nathanson. |

## Verification table

| Part | Checked by | Result |
|---|---|---|
| **Formal proof of Theorem 1** | the Lean 4 kernel; audit of the Lean project (fresh build of 61 modules from an empty directory; text scan; all 2,843 declarations in the project namespaces; `#print axioms`; second build with the plain compiler; kernel replay with `leanchecker`; 66 acceptance commands) | **complete; see `lean/erdos1194/`**; axioms: `propext`, `Classical.choice`, `Quot.sound` |
| The `lake` build of `lean/erdos1194/` | the agent that prepared version 3.0, in a fresh copy with dependencies cloned from GitHub | see `lean/erdos1194/README.md`, section "Build and check", for what exactly was run |
| Faithfulness of the formal statement | the audit report (eight points, `lean/erdos1194/FINAL_AUDIT.md` §4); the outside referee compared the formal-conjectures definitions with §0 of the paper (source reading, no build) | the statement is the statement of Theorem 1; **no human has confirmed this** |
| §2–§4, §6, §7 of the paper text | two AI referee passes (Claude agents): one on an earlier internal write-up with other parameters, one on version 1 as a whole | "correct after the listed fixes" |
| Appendix A and §5 of the paper text | one AI referee pass before the assembly; the referee of version 2 | "correct"; "correct after two minor fixes" |
| Assembled version 2 (md, tex, PDF) | one AI referee | "Correct after the listed fixes."; 85 % |
| Version 2.1, reference markdown text | one AI referee from a different model family (GPT-6.2 Astra) | "correct after listed fixes"; 95 %; 8 issues, corrected in version 2.2 |
| Versions 2.2 and 3.0 of the paper text | no referee; program comparisons of markdown and LaTeX | sequences of numbers, symbols and Latin letters are equal |
| Relation to Delcourt–Postle (Appendix B, §1) | one AI referee | true up to the value of the constant; not formalized |
| Literature | search by one AI agent; second reading by another; later full-text reading of Hall 1947 and six further papers | no prior work found for Theorem 1 |
| Human review | — | none |

## What the formalization found

Before the proofs were written, four statements of the Lean plan were found to be false and were repaired: the
counting finish for list size 0; the counting finish and the Star Transversal Theorem for an empty candidate
type; one part of the statement of Lemma R3 (a bound for all classes in place of the unserved classes). In
the paper the formalization found: the two wrong counts in two cases of Lemma 5 (also found by the outside
referee), "at least 101" in three tail events of Lemma 4, a condition on `C₁` in §6 that was not stated, a
missing sentence on the structure of the new state in Appendix A, and the empty case of the transversal
theorem. All of these are corrected in the paper (versions 2.1 and 2.2). For three corrections of version 2.2
the Lean statements already had the corrected form (root excluded in the shrinking sums; `c₁, c₂ ∉ T` in
Lemma C; `x ≠ c₂` in type (2,4)).

The earlier AI referees of one model family did not report formulas that were false as written;
a referee of another model family and the formalization found them. The estimates of those referees (93 %,
95 %, 85 %) were about the text. For Theorem 1 they are now replaced by the formal proof.

## Open risks

1. **Faithfulness of the formal statement.** The kernel checks that the Lean statement follows from the axioms.
   It does not check that the Lean statement says what Theorem 1 says. The statement is short (one theorem,
   three definitions, all from an external project; a second form with all definitions unfolded is also
   proved), and the README explains it. No human has confirmed this reading.
2. **The trusted software.** The Lean 4 kernel (4.33.1), the compiled Mathlib and the compiled files of
   formal-conjectures are trusted. The kernel replay of the audit covers the 61 modules of the project, not
   Mathlib from source. The audit scripts were written by the same project.
3. **Novelty is checked by search only.** Limits: Google Scholar and MathSciNet were not available; arXiv full
   text cannot be searched; two items were read in part only; private, unpublished or very recent work cannot
   be found by a search. An earlier project of the same owner (Erdős 875) was a rediscovery that a first search
   did not find. An expert was asked about prior work; there is no reply yet.
4. **No human review of the paper text.** The text and the formal proof differ in the places that
   `lean/erdos1194/README.md` lists (other constants in Lemma 4, Lemma 5, Lemma C and the round; the form of
   the transversal; no trimming; other thresholds). The formal proof is the authority for Theorem 1. A
   sentence of the text can still be wrong, in particular in the parts that are not formalized: Appendix B,
   the remarks on constants and thresholds (for example the value `10¹²¹`), the history and the statements on
   other work, the description of the numerical tests. Versions 2.2 and 3.0 of the text were not refereed.
5. **The constant is not explicit.** Theorem 1 is an existence statement. The formal proof gives no numeral for
   `C`, `C₁` or `N*`. The thresholds of the written proof are very large (the sufficient conditions for the
   transversal theorem hold from `ℓ = 10¹²¹`; floating-point evaluation).
6. **Prior ideas and expected result.** Pollington (1986) combined the method of Ajtai–Komlós–Szemerédi with
   perfect difference sets, for the counting function. A public note of June 2026 names "probabilistic"
   constructions as untested for this problem. The transversal theorem is, up to a constant, a special case of
   a published theorem, proved by the method of that paper. The gain is one logarithm; the exponent 3 is not
   improved, and the gap to the lower bound `n²/log n` is a full power of `n`.
7. **The Lean code had no outside reader.** It was written by AI agents. This does not affect the truth of the
   final statement (the kernel checks it), but the code is not reviewed for style or for reuse.
8. **The tests and simulations** in `tests/` are small computations. They are not part of the formal proof and
   do not reach the sizes of the proof.

## What would reduce the risks

* A human reads `lean/erdos1194/Erdos1194/Main.lean` (85 lines) and confirms that the statement is Theorem 1.
* An independent build of `lean/erdos1194/` by an outside user, and a replay with `leanchecker --fresh`.
* A reply from an expert on the question of prior work; a second literature search with Google Scholar and
  MathSciNet.
* A human reader of the paper text, or a rewriting of the text along the formal proof.
