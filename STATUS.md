# Status and open risks (version 2.2)

Date: 2026-11-29. This file lists what can be wrong. Read it together with §8 of the paper.

## Summary

| Question | Answer |
|---|---|
| Does the proof use a cited theorem as a black box? | No (versions 2 to 2.2). Version 1 (`paper/v1/`) used Theorem 1.16 of Delcourt and Postle. The paper now proves the special case that is necessary (the Star Transversal Theorem, §1 and Appendix A). |
| Is the transversal theorem new? | No. Up to the value of one constant it is a special case of Theorem 1.16 of Delcourt and Postle (paper, Appendix B), and its proof is their nibble specialised to stars. |
| Did a human mathematician check the proof? | No. |
| Did a referee outside the model family of the authors check it? | Yes, once: a GPT-6.2 Astra agent read the reference text of version 2.1 in full. Verdict "correct after listed fixes", 95 %. It found formulas that were false as written; they are corrected in version 2.2. |
| Is there a formal (Lean) proof of the bound `n³/log n`? | No. Only the classical bound `16·n³` is formalized in this repository. A formalization is in progress. Machine-checked in a working tree that is not yet in this repository: all twelve statements of the round, the schedule and the counting finish of the Star Transversal Theorem; all ten items of the thinning lemma; the application lemma; and seven of the ten cases of the invariant lemma (Lemma 5). Open: three cases of the invariant lemma and the final assembly. |
| Is the result known to be new? | No. A search on 2026-11-29 and a second reading of its sources found no prior work for Theorem 1. |
| Does it solve Erdős Problem 1194? | No. |

## Verification table

| Part | Checked by | Result |
|---|---|---|
| §2–§4, §6, §7 (derivation from the transversal theorem) | two AI referee passes (Claude agents): one on an earlier internal write-up with other parameters (θ = 1/20), one on version 1 as a whole | "correct after the listed fixes"; estimates 93 % and 95 % |
| Appendix A (proof of the Star Transversal Theorem) | one AI referee pass before the assembly; the referee of version 2 derived a part again | "correct"; estimate 93 % up to local repairs of constants |
| §5 (Lemma C, Lemma 4⁺, Lemma APP) | the same referee; the referee of version 2 derived it again completely | "correct after two minor fixes" (one concerns the paper; applied); estimates 93 % and 96 %, given Lemma 3 and Lemma 4(a)–(g) |
| Assembled version 2 (md, tex, PDF) | one AI referee: program comparison with the sources; all 28 PDF pages read | "Correct after the listed fixes. No fix changes a statement, a constant or a proof step."; 85 % that Theorem 1 is proved by the text, up to local repairs of constants |
| Relation to Delcourt–Postle (Appendix B, §1) | one AI referee (it wrote the derivation) | true up to the value of the constant; the constant 1/200 does not follow from their theorem |
| **Version 2.1, reference markdown text, complete** | **one AI referee from a different model family (GPT-6.2 Astra)** | "correct after listed fixes"; 95 % that the text proves Theorem 1 with the local repairs; 8 issues; "Several intermediate formulas are false literally"; no defect "that requires a stronger theorem, a different construction, or a change to the final constants" |
| The 8 issues of that report | the editing agent derived each one again (counterexamples and numbers reproduced) | all 8 confirmed; all corrected in version 2.2 |
| Version 2.2 (the corrections, two guide tables) | **no referee**; program comparisons of markdown and LaTeX | number, symbol and Latin-letter sequences are equal in the two files |
| The cited theorem of Delcourt–Postle (second route only) | one AI referee, in part (version 1) | not verified by us in full |
| Literature | search by one AI agent; second reading by another; later full-text reading of Hall 1947 and of six further papers | no prior work found for Theorem 1 |
| Formal proof (complete), human review | — | none |

## Evidence from the Lean work for three corrections of version 2.2

The Lean project is not in this repository and its final assembly is not finished, so this is partial
evidence only. The editing agent read the Lean files (it did not build them) and compared the statements
with the corrections:

| Issue of the referee | Paper before version 2.2 | Lean statement (working tree) |
|---|---|---|
| 1. Shrinking estimates (§A.6.8) and list estimate (§A.6.1) | coefficients defined with `c′ ∈ R`, which includes the root `c` | the set of other members is defined as `res(R) ∖ {c}`; the coefficient `g`, the counts `S¹`, `S²` and the families of the list estimate use this set. The Lean form is the corrected form. |
| 3. Lemma C | no condition `c₁, c₂ ∉ T` | the statement has `c₁ ∉ T ∧ c₂ ∉ T`. The Lean form is the corrected form. |
| 3. Lemma 4⁺(i), type (2,4) | pair partner `x` of `c₁`, with no condition `x ≠ c₂` | the family uses the pair partners of `c₁` with `c₂` removed. The Lean form is the corrected form. |
| 6. `Deg` (§A.6.7) | first sum written with two indices | `Deg` counts unordered pairs of true causes (2-subsets) of a conflict; live conflicts are indexed by the original conflict. Consistent with the correction. |

So for these points the machine-checked statements were already in the corrected form, and the errors were
errors of the written text. The Lean project also sent remarks for the paper (paper §8, item 8): three are
corrections of the text (a condition on `C₁` in §6, "at least 101" in three tail events of Lemma 4, the
structure of the new state in Appendix A); in one place the text has a sharper constant than the Lean proof
(`8N·D₀` against `64·N·D₀`), and the editing agent derived the constant of the text again. The zero-variance case of (P1) and the issues 2, 4, 5, 7, 8 were not compared with
the Lean files.

## Open risks

1. **All AI referees of the same model family missed formulas that were false as written.** The earlier referee
   passes (Claude agents) read these passages and did not report them; a referee from another model family found
   them in one reading. The errors were local (a root that was not excluded from a sum, a factor 4 in place of
   8, signs written as dependent, a missing hypothesis). This shows that the earlier estimates (93 %, 95 %,
   85 %) were too confident about the exact text. More errors of this kind can exist.
2. **Lemma 5 is the largest remaining risk** in the words of the last referee: "the bookkeeping of decorated
   quadruples in Lemma 5". Two of its ten cases were corrected in version 2.2. Seven of its ten cases are
   machine-checked in the Lean working tree; three are open.
3. **Appendix A.** About 10 pages: a semi-random process in rounds, with many counts of families of sets, 13
   numerical conditions and a weight recursion. Three referees read it; the last one checked §A.6 "for a
   fixed incoming state" and found the errors of issue 1 and issue 6. Its parts are machine-checked in the
   Lean working tree, but that tree is not public and its assembly with the rest is open.
4. **Version 2.2 was not refereed.** It changes about 20 passages (list in the change log of the paper, items
   28–30) and adds two tables and a second proof of one step of Lemma 3(b). The checks made: each issue was
   derived again by the editing agent; markdown and LaTeX agree in the sequences of numbers, symbols and
   Latin letters. The last referee read the markdown text only; nobody compared the PDF of version 2.2 with
   the markdown text line by line.
5. **The constants cannot be tested numerically.** The proof uses `γ = 10⁻²`, `δ = 10⁻³`, `k = 7·10⁷`,
   `C₁ = 2.4·10¹⁴`. For the threshold of the transversal theorem, the sufficient conditions (L1)–(L3) of §A.4.2
   hold for `ℓ ≥ 10¹²¹` and fail at `ℓ = 10¹²⁰` (the left side of (L1) is about 3405 at `10¹⁰⁹`, 1.26 at
   `10¹²⁰`, 0.615 at `10¹²¹`; floating-point evaluation, not a referee's check). An earlier estimate "near
   `10¹⁰⁹`" was too small. `N*` is far larger. The simulations run with `ε` between 0.05 and 0.2 and lists of
   some hundred candidates. They confirm the first-order mechanism and the deterministic inequalities. They do
   not test the tail bounds, the constants of items (h), (i), or the theorem at its threshold. Of the 24 runs
   that the author of the proof reports, raw outputs exist for 5 complete runs only.
6. **The notation of Appendix A is local.** The letters with a second meaning are listed in §A.1.
7. **The LaTeX file is a conversion of the markdown text by hand.** It compiles (tectonic; 37 pages) and the PDF
   is included. A referee read all 28 pages of the PDF of version 2. For versions 2.1 and 2.2 the editing agent
   read 5 pages as images; the program comparisons cover the rest. The markdown text is the reference.
8. **Novelty is checked by search only.** Limits: Google Scholar and MathSciNet were not available; arXiv full
   text cannot be searched; two items were read in part only (Fang 2024: abstract, introduction and main
   theorem; the 2008 survey of Cilleruelo in Spanish: the relevant section and the problem list, from a poor
   copy); private, unpublished or very recent work cannot be found by a search. An earlier project of the same
   owner (Erdős 875) was a rediscovery that a first search did not find. The last referee judges the result
   "likely new" and says that its source check "cannot certify priority". No search was made for a direct
   proof of the transversal theorem; we claim no novelty for it.
9. **Prior ideas and expected result.** Pollington (1986) combined the method of Ajtai–Komlós–Szemerédi with
   perfect difference sets, for the counting function. A public note of June 2026 names "probabilistic"
   constructions as untested for this problem. The transversal theorem is, up to a constant, a special case of
   a published theorem, proved by the method of that paper. We agree that the type of the gain is classical.
10. **Statements about other work were checked by AI agents only**: the history (Hall 1947, Erdős 1980, the
    greedy sequence of Erdős reported by Pollington–Vanden Eynden, Lev 2004, Cilleruelo–Nathanson 2008); the
    comparison of our proof with the proof of Delcourt–Postle; the lower bound of the repository
    `lechmazur/erdos_1194` (Lean-verified by its author; not re-checked by us).
11. **The two routes are not independent tests.** The direct proof and the route through the cited theorem use
    the same construction, the same thinning and the same invariant (Lemma 5). Their agreement gives no second
    test of these parts. The proof of the cited theorem was checked in part only (version 1, §8).
12. **The result is an existence statement.** `N*` and `C` are not computed.

## What would reduce the risks

* A human expert in the nibble method reads Appendix A (first §A.5–§A.7) and §5 of the paper.
* The end of the Lean formalization (six cases of Lemma 5 and the assembly), and its publication.
* A referee pass on version 2.2 by a model of the second family, with the PDF.
* A human reads Lemma 3, Lemma 5 and Lemma C.
* A second literature search on the day of publication, with Google Scholar and MathSciNet.
