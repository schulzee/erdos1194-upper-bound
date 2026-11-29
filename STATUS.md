# Status and open risks (version 2.1)

Date: 2026-11-29. This file lists what can be wrong. Read it together with §8 of the paper.

## Summary

| Question | Answer |
|---|---|
| Does the proof use a cited theorem as a black box? | No (versions 2 and 2.1). Version 1 (`paper/v1/`) used Theorem 1.16 of Delcourt and Postle. The paper now proves the special case that is necessary (the Star Transversal Theorem, §1 and Appendix A). |
| Is the transversal theorem new? | No. Up to the value of one constant it is a special case of Theorem 1.16 of Delcourt and Postle (paper, Appendix B), and its proof is their nibble specialised to stars. |
| Did a human mathematician check the proof? | No. |
| Is there a formal (Lean) proof of the bound `n³/log n`? | No. Only the classical bound `16·n³` is formalized in this repository. A formalization is in progress: the reduction to the Stage Lemma, the deterministic counting lemmas, the probability tools (Bernstein tails, the disjoint-family lemma) and the skeleton of the Star Transversal Theorem are formalized in Lean in a working tree that is not yet in this repository; the theorem itself is not. |
| Is the result known to be new? | No. A search on 2026-11-29 and a second reading of its sources found no prior work for Theorem 1. |
| Does it solve Erdős Problem 1194? | No. |

## Verification table

| Part | Checked by | Result |
|---|---|---|
| §2–§4, §6, §7 (derivation from the transversal theorem) | two AI referee passes (version 1) | "correct after the listed fixes"; estimates 93 % and 95 % |
| Appendix A (proof of the Star Transversal Theorem) | one AI referee pass before the assembly; the referee of version 2 derived a part again | "correct"; estimate 93 % up to local repairs of constants |
| §5 (Lemma C, Lemma 4⁺, Lemma APP) | the same referee; the referee of version 2 derived it again completely | "correct after two minor fixes" (one concerns the paper; applied); estimates 93 % and 96 %, given Lemma 3 and Lemma 4(a)–(g) |
| Assembled version 2 (md, tex, PDF) | one AI referee: program comparison with the sources; all 28 PDF pages read | "Correct after the listed fixes. No fix changes a statement, a constant or a proof step."; no error of the assembly; **85 %** that Theorem 1 is proved by the text, up to local repairs of constants |
| Relation to Delcourt–Postle (Appendix B, §1) | one AI referee (it wrote the derivation) | true up to the value of the constant; the constant 1/200 does not follow from their theorem |
| Version 2.1 (renames, Appendix B as copied, new wording, new citations) | **no referee**; program comparisons of markdown and LaTeX by the editing agent | number, symbol and Latin-letter sequences are equal in the two files |
| The cited theorem of Delcourt–Postle (second route only) | one AI referee, in part (version 1) | not verified by us in full |
| Literature | search by one AI agent; second reading by another; later full-text reading of Hall 1947 and of six further papers | no prior work found for Theorem 1 |
| Formal proof, human review | — | none |

## Open risks

1. **Appendix A is the main risk.** It is about 10 pages: a semi-random process in rounds, with many counts of
   families of sets, 13 numerical conditions and a weight recursion. It had one complete AI referee pass
   (estimate 93 %; the author's own estimate was 85 %). The referee of version 2 derived a part of it again and
   did not derive again: `Dist₁`, `Over` (the one-variable mass and the multiplicity), and 9 of the 13 rows of
   the table of numerical conditions. That referee puts the remaining risk here: "§A.6: one earlier referee
   pass; I re-derived a part only".
2. **Lemma 3 and Lemma 5** (the counts for the conflict system; the case list for the invariant). The referee
   of version 2 "read and did not derive again in full" these lemmas, and the referee of the transversal
   theorem also read them only. They had the two referee passes of version 1. The overall estimate of the
   referee of version 2 is **85 %** that Theorem 1 is proved by the text, up to local repairs of constants.
3. **Version 2.1 was not refereed.** It renames letters at more than 100 places of Appendix A, §1 and §5 (rename
   table in the change log of the paper), changes two definitions (a transversal is a map on the classes;
   `𝒦 := I` in Lemma APP), adds Appendix B (copied from a referee report, with changed letters) and new sentences
   on other work. Checks made: the sequences of all numbers, relation symbols, Greek and special symbols, and of
   all Latin letters and words are equal in the markdown and LaTeX files. This shows that the two files agree;
   it does not show that each rename is right. A wrong rename (a number `s` changed to `y`, or the reverse) is
   possible.
4. **The constants cannot be tested numerically.** The proof uses `γ = 10⁻²`, `δ = 10⁻³`, `k = 7·10⁷`,
   `C₁ = 2.4·10¹⁴`, and a threshold `ℓ₀` that a referee estimates near `10¹⁰⁹`; `N*` is far larger. The
   simulations run with `ε` between 0.05 and 0.2 and lists of some hundred candidates. They confirm the
   first-order mechanism and the deterministic inequalities. They do not test the tail bounds, the constants of
   items (h), (i), or the theorem at its threshold. Of the 24 runs that the author of the proof reports, raw
   outputs exist for 5 complete runs only.
5. **The notation of Appendix A is still local.** After the renames no letter has two meanings inside one
   line, and the letters with a second meaning are listed in §A.1. The appendix and the main text still use
   many letters differently (`A`, `L`, `N`, `P`, `p`, `θ`, …).
6. **The LaTeX file is a conversion of the markdown text by hand.** It compiles (tectonic; 34 pages) and the PDF
   is included. A referee read all 28 pages of the PDF of version 2 and found no wrong letter and no broken
   formula. For version 2.1 the editing agent read 3 of the 34 pages as images; the program comparisons of
   risk 3 cover the rest. The markdown text is the reference.
7. **Novelty is checked by search only.** Limits: Google Scholar and MathSciNet were not available; arXiv full
   text cannot be searched; two items were read in part only (Fang 2024: abstract, introduction and main
   theorem; the 2008 survey of Cilleruelo in Spanish: the relevant section and the problem list, from a poor
   copy); private, unpublished or very recent work cannot be found by a search. An earlier project of the same
   owner (Erdős 875) was a rediscovery that a first search did not find. No search was made for a direct proof
   of the transversal theorem; we claim no novelty for it.
8. **Prior ideas and expected result.** Pollington (1986) combined the method of Ajtai–Komlós–Szemerédi with
   perfect difference sets, for the counting function. A public note of June 2026 names "probabilistic"
   constructions as untested for this problem. The transversal theorem is, up to a constant, a special case of
   a published theorem, proved by the method of that paper. A reader can judge that a logarithmic gain for
   `a_n` is an expected result of known methods. We agree that the type of the gain is classical.
9. **Statements about other work were checked by AI agents only**: the history (Hall 1947, Erdős 1980, the
   greedy sequence of Erdős reported by Pollington–Vanden Eynden, Lev 2004, Cilleruelo–Nathanson 2008); the
   comparison of our proof with the proof of Delcourt–Postle; the statements about Glock et al. and
   Bennett–Delcourt–Li–Postle; the lower bound of the repository `lechmazur/erdos_1194` (Lean-verified by its
   author; its description was read; the Lean proof was not re-checked by us).
10. **The second route is not verified by us.** The proof of the cited theorem of Delcourt and Postle was checked
    in part only (version 1, §8). If the direct proof of Appendix A has an error that cannot be repaired,
    Theorem 1 is again proved only modulo that theorem, as in version 1.
11. **The result is an existence statement.** `N*`, `ℓ₀` and `C` are not computed.

## What would reduce the risks

* A human expert in the nibble method reads Appendix A (first §A.5–§A.7) and §5 of the paper.
* A referee pass on version 2.1 (the renamed text), and a second complete derivation of §A.6.
* A human reads Lemma 3, Lemma 5 and Lemma C.
* A Lean formalization (in progress; see the summary).
* A second literature search on the day of publication, with Google Scholar and MathSciNet.
