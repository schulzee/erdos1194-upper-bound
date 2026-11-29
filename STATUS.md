# Status and open risks

Date: 2026-11-29. This file lists what can be wrong. Read it together with §8 of the paper.

## Summary

| Question | Answer |
|---|---|
| Is the theorem proved without conditions? | No. It is proved modulo [DP, Theorem 1.16] (Delcourt–Postle, J. London Math. Soc. 114(2) (2026), e70660; arXiv:2204.08981v4). |
| Did a human mathematician check the proof? | No. |
| Is there a formal (Lean) proof of the bound `n³/log n`? | No. Only the classical bound `16·n³` is formalized. |
| Is the result known to be new? | No. A search on 2026-11-29 found no prior work. |
| Does it solve Erdős Problem 1194? | No. |

## Open risks

1. **The cited theorem can be wrong, or wrong in our regime.** It is published in a refereed journal. An AI
   referee read arXiv v4 and checked a part: the reduction of Theorem 1.16 to the main theorems and the
   expectation computations. The concentration steps of the nibble (also their bipartite versions, which the
   cited paper leaves to the reader), the Local Lemma step of the nibble, parts of the sparsification section
   and the appendix on a Talagrand-type inequality were read for plausibility only. The referee found five small
   slips in the written proof; the referee considers all of them repairable. The referee's estimate that the
   statement we use is correct: about 90 %. This is an estimate of an AI agent, not a measurement.
2. **We quote the arXiv version, not the journal version.** Theorem number and text are those of arXiv v4. The
   journal PDF was not seen. arXiv v1 has a different Theorem 1.16 that forbids conflicts of size two; it does
   not cover our use.
3. **Our application is in a regime with no earlier application that we know.** The size-2 and the size-4
   conflicts both have the largest density that the theorem permits (`α·D^{i−1}·log D`). The one published
   application of the same shape that we found (Bennett–Delcourt–Li–Postle 2026) has sparse size-2 conflicts.
   If the cited proof has an error that matters only at this density, our theorem is affected.
4. **Our derivation can have an error.** Two AI referee passes found no error after their fixes. Their
   estimates: 93 % (first write-up) and 95 % (present text) that the derivation from the cited theorem is
   correct. AI referees can make the same error as AI authors. The places with the most case work: Lemma 3
   (counts for the conflict system), Lemma 5 (the case list `i = 1 … 4` for the invariant), and the constants of
   §5.
5. **Edits after the last referee pass are not refereed.** The 12 fixes of the last referee were applied by the
   editor agent. Then, for this repository, names of internal files were removed and context paragraphs were
   added in §0 and §8 (what the theorem is not, earlier work, novelty, no formal proof). No statement, constant
   or proof step was changed on purpose. A comparison of §2–§7 with the refereed text shows only the removal of
   file names and of two internal labels.
6. **The LaTeX file is a conversion of the markdown text.** It compiles (tectonic 0.17.0) and the PDF is
   included. The file passed automatic checks (the sequences of all numbers, relation symbols and Greek or
   special symbols are equal to those of the markdown text in §0–§9). It can still have conversion errors
   of Latin letters in formulas; no referee read the PDF. The markdown text is the reference.
7. **Novelty is checked by search only.** Limits: Google Scholar and MathSciNet were not available; arXiv full
   text cannot be searched; Chen–Fang 2022, part II, was read in full text (a different problem); two items were
   not read in full text (Fang 2024: abstract, introduction and main theorem only; a 2008 survey of
   Cilleruelo in Spanish: not obtained); private, unpublished or very recent work cannot be found by a search. An earlier project of the same
   owner (Erdős 875) was a rediscovery that a first search did not find.
8. **Prior idea.** Pollington (1986) combined the method of Ajtai–Komlós–Szemerédi with perfect difference sets,
   for the counting function. A reader can judge that a logarithmic gain for `a_n` is an expected result of
   known methods. We agree that the type of the gain is classical.
9. **Statements about other papers were checked by AI agents only**: the context statements on Lev,
   Cilleruelo–Nathanson, Pollington, Pollington–Vanden Eynden, Ajtai–Komlós–Szemerédi, and the statement that
   Glock et al. and Joos–Mubayi–Smith do not give the result. The lower bound `n²/log n` (forum page of the
   problem) is not checked by us.
10. **The tests are weak evidence.** They run the construction with a SAT solver in place of the cited theorem,
    at sizes where a solution is easy to find, and they use the parameters of an earlier write-up
    (`θ = 1/20` labels). They cannot reach the sizes at which the proof operates.
11. **The constants are not computed.** `N*` and `C` exist by the proof; `C₁ ≈ 10¹²/α` with `α` from the cited
    theorem. The result is an existence statement.

## What would reduce the risks

* A human expert in the nibble method reads §5 of the paper against the cited theorem (hypotheses (H1)–(H8)).
* A human reads Lemma 3 and Lemma 5.
* A Lean formalization of the derivation with the cited theorem as an explicit hypothesis (in progress).
* A comparison of the journal version of the cited paper with arXiv v4.
* A second literature search on the day of publication, with Google Scholar and MathSciNet.
