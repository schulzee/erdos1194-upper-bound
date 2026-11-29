# Review notes for the owner (read before publication)

This file is for the owner of the repository. Delete it, or keep it, before publication; it contains no private
data. Nothing was published: there is no remote, no push, and no post. The repository has local commits only.

## 1. Read these first

1. `README.md`, first paragraph and the sections "What is not claimed" and "Verification status". These are the
   sentences that a reader will quote. Check that each one says what you want to say.
2. `STATUS.md`, the 11 open risks.
3. `paper/erdos1194_upper_bound.md`: the header (lines 1–8), §0 (the two paragraphs "What Theorem 1 is not" and
   "Earlier work" are **new text**, see 3.1), §8 (items 5, 6, 7 are new or rewritten), the reference list, and
   "Provenance and change log".
4. `lean/README.md` and the header comment of `lean/Erdos1194Greedy.lean`.
5. `tests/README.md`.

## 2. Facts that I checked, and how

| Item | Result |
|---|---|
| Lean file | Compiled with Lean 4.33.1 in a formal-conjectures checkout at commit `9097e2f9`: exit code 0, no output. The copy in `lean/` (with the added scope note) was compiled again: exit code 0. `#print axioms` for both theorems: `propext, Classical.choice, Quot.sound`. |
| TeX installation | **None found** (`pdflatex`, `tectonic`, `latexmk`, `xelatex` are not on the machine). **No PDF was made. The `.tex` file was never compiled.** |
| Conversion markdown → LaTeX | Made by hand. Automatic comparison of §0–§9: the sequence of all 1340 numbers, of all 836 relation and set symbols, and of all 452 Greek and special symbols is the same in both files. Braces and environments are balanced. Latin letters in formulas were not compared by a program. |
| §2–§7 of the paper against the refereed source | A `diff` shows only: three sentences where a file name was replaced, the labels "(fix F1)" and "(fix F2)" removed, one sentence on the case table reworded. No formula changed. |
| Tests | Each program ran once at a small size; see `tests/README.md` and `tests/output/`. All checks passed. One run was longer than the limit of 3 minutes: `run_h0b.py quick` took 3 min 47 s of wall time (1 min 55 s of CPU time) at `nice -n 19`. |
| Privacy `grep` | See the final report of the agent; the command returned nothing. |

### The four reference items

| Item | Result | Source |
|---|---|---|
| Lev | Title confirmed: *Reconstructing integer sets from their representation functions*, Electron. J. Combin. 11(1) (2004), #R78, DOI 10.37236/1831, published 3 November 2004. | First page of the paper; Crossref. |
| Cilleruelo–Nathanson | Combinatorica 28(4) (2008), 401–414, DOI 10.1007/s00493-008-2339-4. | Crossref. |
| Joos–Mubayi–Smith | Combin. Probab. Comput. **35(2) (2026), 230–254**, published online 4 December 2025, DOI 10.1017/S0963548325100291. The earlier note "35 (2025)" was not exact: the volume is 35, the print issue is of March 2026. | Crossref. |
| Bennett–Delcourt–Li–Postle | Electron. J. Combin. 33(2) (2026), #P2.18, DOI 10.37236/14326, published 24 April 2026. | Crossref. |

All four are resolved. I did not open the journal pages; Crossref is the registry of the publishers' data.
Also completed: Glock et al. (issue 109(5), article e12899; Crossref) and Ruzsa (J. London Math. Soc. 114(3)
(2026), e70702; from the publisher's PDF). Not compared with Crossref: the DOI of Chen–Fang 2027
(`10.1016/j.jcta.2026.106239`, from the local index of papers; volume, year and article number are from the
PDF), Pollington 1986, Pollington–Vanden Eynden 1981 and Ajtai–Komlós–Szemerédi 1981 (data from the PDFs).

## 3. Judgement calls

Each item is a decision that you can reverse.

### 3.1 Text added to the paper (not refereed)

* **§0, paragraph "Earlier work".** The source text did not cite Pollington 1986 or Pollington–Vanden Eynden
  1981. The novelty report says that Pollington 1986 "must be cited prominently". I added a paragraph that
  names Pollington 1986 as the closest earlier idea and Ajtai–Komlós–Szemerédi as the model. I compared its
  statements with the PDFs (Theorem 2 and the constant `10³` of Pollington; the interval `[C(k−1)³, Ck³)` of
  Pollington–Vanden Eynden; the quotation "very poor upper bound" of Cilleruelo–Nathanson).
* **§0, paragraph "What Theorem 1 is not".** New. One sentence needs your attention: "it has
  `O((x·log x)^{1/3})` elements below `x`". The novelty report wrote `≍`. I could prove only the upper bound
  from (R1) and (R4), so I wrote `O(…)`. The README uses the same form.
* **§8, item 5 (novelty)** rewritten from the novelty report, with the later full-text reading of Chen–Fang
  2027, Fang 2021 and Ruzsa 2026 as given in the task. I did not read these three papers again in full; I
  opened them only for their bibliographic data.
* **§8, item 7 (no formal proof)** new.
* **Header** rewritten. The old sentence "an independent novelty check has not reported" was out of date.
* **References**: [CF], [Fang], [Pol], [PVE], [Ruz] added.
* **Change log** shortened to two items plus one line on the LaTeX file. The 12 single fixes are summarized in
  one item. The provenance paragraph names the roles of the agents and no file names.

### 3.2 Other decisions

1. **Author of the LaTeX file**: `\author{schulzee}`, as in the citation file of the earlier repository. Change
   it if you want a different name on a PDF.
2. **Abstract in the LaTeX file.** The markdown text has no abstract. amsart needs one for a normal layout, so I
   wrote six sentences. They repeat statements of §0 and §8.
3. **Section numbers.** The LaTeX file starts at section 0 (`\setcounter{section}{-1}`) so that all numbers are
   those of the markdown text. Lemma and theorem numbers are written by hand for the same reason.
4. **Test programs.** I changed only header comments, the path of the helper binaries (now relative to the
   script), and I added the option `quick` to `run_h0.py` and `run_h0b.py`. The printed labels of `e2e.py`,
   `h0_brute.c`, `h0_fixed.c` keep the lemma numbers of the earlier write-up ("Lemma 2" = Lemma 3 of the
   paper); `tests/README.md` explains the mapping. I did not change the labels, so that new outputs are equal
   to the referee's logs.
5. **`check_rp.py` is renamed** `check_paper.py`.
6. **`tests/verify_set.py` is new** (written by me, 35 lines, pure Python). It checks a saved set without
   numpy. It is not a referee program; the file says so.
7. **`tests/reference/`** contains the referee's four complete logs, the four final sets, and the full outputs
   of the two brute-force drivers, without change. I did not include the logs of the two runs that the referee
   stopped (no result), the sets of the intermediate stages, the compiled binaries, or the downloaded arXiv
   versions of the cited paper.
8. **Programs of the author agent are not included** (the first conflict-system check, the stage simulation,
   the random test of Lemma 1). The task named the referee programs only. The paper says "not in this
   repository" at each place where it mentions them. You can add them later.
9. **The referee reports and the novelty report are not included.** They contain internal file names in almost
   each paragraph. The paper §8, `STATUS.md` and the README summarize them. If you want them public, they need
   their own clean copy.
10. **`numpy` for the end-to-end test** was not installed on the machine. I ran the test with a temporary
    environment (`uv run --with numpy`, numpy 2.5.5 from the package index). Nothing was installed globally.
11. **`CITATION.cff`** added, after the model of the earlier repository. It has three references (Delcourt–Postle,
    Pollington, Ajtai–Komlós–Szemerédi).
12. **Statement in `lean/README.md`**: "our literature search found a report of another Lean proof of a cubic
    bound (not checked by us)". This comes from the novelty report (a closed pull request in a prize
    repository). Delete the sentence if you do not want it.
13. **README, "A formalization is in progress"**: taken from the task text. Delete it if it is not true on the
    day of publication.
14. **README, "How this work was produced"** names "Claude (Anthropic) AI agents" and no model version, as the
    task said. The earlier repository names the model identifier.
15. **Probabilities.** The paper and `STATUS.md` quote the referees' estimates (90 %, 93 %, 95 %, 85 %). They are
    opinions of AI agents. The README does not quote them. You can remove them from the paper if you think that
    they suggest a precision that does not exist.
16. **Copyright line of `LICENSE`**: "Copyright 2026 schulzee and contributors", copied from the earlier
    repository with the licence text.

## 4. Before publication

1. Compile `paper/erdos1194_upper_bound.tex` on a machine with TeX (`pdflatex` two times) and read the PDF
   against the markdown text. Correct LaTeX errors if there are any.
2. Repeat the GitHub and hexagonmath.org searches on the day of publication (the novelty report recommends
   this), and run the "cited by" list of Cilleruelo–Nathanson 2008 on Google Scholar.
3. Decide if you want a human reader before publication. `STATUS.md` lists the three places where a human
   reader helps most.
4. Run the privacy check of the task again from the root of the repository, with `.git` included. This file
   does not print the command, because the command contains the strings that it searches for.
