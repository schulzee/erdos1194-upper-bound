# Status and open risks (version 2)

Date: 2026-11-29. This file lists what can be wrong. Read it together with §8 of the paper.

## Summary

| Question | Answer |
|---|---|
| Does the proof use a cited theorem as a black box? | No, not in version 2. Version 1 (`paper/v1/`) used Theorem 1.16 of Delcourt and Postle. Version 2 proves the special case that is necessary (the Star Transversal Theorem, paper §1 and Appendix A). |
| Is the new part reviewed as well as the old part? | No. The Star Transversal Theorem and its application had one AI referee pass. The assembled text was not refereed. |
| Did a human mathematician check the proof? | No. |
| Is there a formal (Lean) proof of the bound `n³/log n`? | No. Only the classical bound `16·n³` is formalized in this repository. A formalization is in progress: Layer 1 (the reduction of Theorem 1 to the Stage Lemma) and the deterministic counting lemmas are formalized in a working tree that is not yet in this repository. Nothing more. |
| Is the result known to be new? | No. A search on 2026-11-29 found no prior work for Theorem 1. No novelty is claimed for the transversal theorem. |
| Does it solve Erdős Problem 1194? | No. |

## Open risks

1. **The proof of the Star Transversal Theorem (Appendix A) is the main risk.** It is about 10 pages of new
   text: a semi-random process in rounds, with many counts of families of sets, 13 numerical conditions and a
   weight recursion. It was written once by an AI agent and refereed once by another AI agent. The referee
   derived each step again and found no error; its verdict is "correct after the listed fixes; all fixes are
   minor". Its estimates: 97 % that the theorem is true as stated, **93 %** that the proof is correct up to local
   repairs of constants. The author's own estimate was 85 %. These are opinions of AI agents. The places that
   the author named as the most probable places of an error: the families and multiplicities for the bounds of
   `Dist₂` and `Over` (§A.6.6, §A.6.7), and the expectation identities of §A.6.3–§A.6.4.
2. **The counts of the application (paper §5) are a second risk.** Lemma C (a new count in the conflict system),
   the items (h), (i) of Lemma 4⁺ (with the type list for item (i)) and Lemma APP had the same single referee
   pass. The referee's estimate: **93 %** that §5 is correct up to constants, conditional on Lemma 3 and Lemma
   4(a)–(g), which that referee read and did not derive again in full. The type decomposition of item (i) was
   checked by hand only.
3. **The assembly was not refereed.** An editing agent joined version 1 and the proof text of the transversal
   theorem. Forced changes: new values of `α` and `C₁`; no trimming of the lists; one outcome for Lemma 4,
   Lemma 4⁺ and Lemma 5 together; the degree computations of version 1, §5, moved into the proof of Lemma APP;
   letters renamed in §5 to avoid collisions; new section numbers. The change log of the paper lists each
   change. An error of the assembly (a wrong cross-reference, a constant that is not carried over, a condition
   on `N*` that is not stated) is possible.
4. **The constants cannot be tested numerically.** The proof uses `γ = 10⁻²`, `δ = 10⁻³`, `k = 7·10⁷`,
   `C₁ = 2.4·10¹⁴`, and a threshold `ℓ₀` that the referee estimates near `10¹⁰⁹`; `N*` is far larger. The
   simulations run with `ε` between 0.05 and 0.2 and lists of some hundred candidates. At these sizes the
   maximal weight does not follow the schedule of the proof. The simulations confirm the first-order
   mechanism and the deterministic inequalities. They do not test the tail bounds, the constants of items (h),
   (i), or the theorem at its threshold.
5. **The notation of Appendix A is not unified with the main text.** Many letters have a second meaning in
   the appendix (§A.1 says so). This was done to keep the appendix equal to the refereed text. It makes the
   paper harder to read and is a possible source of misunderstanding at the interface (§1, §5).
6. **The derivation §2–§4, §6, §7 can have an error.** Two AI referee passes (for version 1) found no error after
   their fixes; their estimates were 93 % and 95 %. AI referees can make the same error as AI authors. The
   places with the most case work: Lemma 3 (counts for the conflict system) and Lemma 5 (the case list for the
   invariant). The edits after the last pass of version 1 were not refereed.
7. **The LaTeX file is a conversion of the markdown text by hand.** It compiles (tectonic) and the PDF is
   included. Automatic checks: the sequences of all 3183 numbers, 2058 relation and set symbols and 1700 Greek
   or special symbols are equal in the two files (§0 to Appendix A). Conversion errors of Latin letters in
   formulas are possible. No referee read the PDF. The markdown text is the reference.
8. **Novelty is checked by search only.** Limits: Google Scholar and MathSciNet were not available; arXiv full
   text cannot be searched; two items were not read in full text (Fang 2024: abstract, introduction and main
   theorem only; a 2008 survey of Cilleruelo in Spanish: not obtained); private, unpublished or very recent
   work cannot be found by a search. An earlier project of the same owner (Erdős 875) was a rediscovery that a
   first search did not find. No search was made for a direct proof of the transversal theorem; we claim no
   novelty for it.
9. **Prior idea and expected result.** Pollington (1986) combined the method of Ajtai–Komlós–Szemerédi with
   perfect difference sets, for the counting function. A reader can judge that a logarithmic gain for `a_n` is
   an expected result of known methods. We agree that the type of the gain is classical, and that the
   transversal theorem is a special case of a published theorem.
10. **Statements about other work were checked by AI agents only**: the context statements on Lev,
    Cilleruelo–Nathanson, Pollington, Pollington–Vanden Eynden, Ajtai–Komlós–Szemerédi; the statement that the
    transversal theorem follows from Theorem 1.16 of Delcourt and Postle (a sketch, not written out); the
    lower bound of the repository lechmazur/erdos_1194 (Lean-verified by its author, not re-checked by us).
11. **The second route is not verified by us.** The proof of the cited theorem of Delcourt and Postle was checked
    in part only (version 1, §8). If the direct proof of Appendix A has an error that cannot be repaired,
    Theorem 1 is again proved only modulo that theorem, as in version 1.
12. **The result is an existence statement.** `N*`, `ℓ₀` and `C` are not computed.

## What would reduce the risks

* A human expert in the nibble method reads Appendix A (first §A.5–§A.7) and §5 of the paper.
* A second, independent referee pass on the assembled text of version 2.
* A human reads Lemma 3, Lemma 5 and Lemma C.
* A Lean formalization (in progress; see the summary).
* A second literature search on the day of publication, with Google Scholar and MathSciNet.
