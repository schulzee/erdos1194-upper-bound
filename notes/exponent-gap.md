# Notes on the exponent gap in Erdős problem 1194

AI-generated; see the status statement in Section 1. 2026-11-29.

Version 2.2 (2026-11-29). Version 1 is the text of the commit `906c8d1` of this repository, version 2 the text of the commit `0942798`, version 2.1 the text of the commit `fa02bbe`.

This file is the reference text. The file `exponent-gap.tex` is made from it by the program `tools/md2tex.py`, and `exponent-gap.pdf` is the compiled result. Mathematics is in TeX notation.

## 0. Where the problem stands

**This document is AI-generated. No human has reviewed any part of it.** Section 1 gives the status of each result and says who checked it. This section is a summary, not a result.

*The bounds.* For every perfect difference set, $a_n\gg n^2/\log n$ for infinitely many $n$. One perfect difference set has $a_n\ll n^3/\log n$ for all $n$ (the theorem of this repository, machine-checked). So the exponent $\alpha$ of the problem satisfies $2\le\alpha\le3$. Nothing in these notes changes that. The problem is open.

*A partition of all perfect difference sets (Section 16).* The question can be asked for classes of sets that are defined by invariants of the set: the exponents $\bar\gamma,\underline\gamma$ of the counting function $A(x)$, and the number $M(N)=A(R(N))$ of the marks at the checkpoint $N$.

- *Settled on the upper side.* Thin sets: if $A(x)\le x^{1/3+o(1)}$ at all heights, the exponent is at least $3$; and for every $0<\gamma\le\tfrac13$ the least exponent of a PDS with $A(x)=O(x^\gamma)$ is exactly $1/\gamma$ (Theorems 16.1, 16.2). Sets that are sparse at some heights against their marks at the checkpoints ($\underline\gamma\le\underline\tau/3$) also have an exponent of at least $3$.
- *Settled on the lower side.* If $M(N)\ge\delta N$ for all large $N$, then $\limsup a_n/n^2=\infty$. If the labels whose pairs have at most $K$ gaps have a positive upper density, then $\limsup a_n/n^2>0$ for that set.
- *Classes without a PDS:* bounded numbers of gaps of the pairs; pairwise non-crossing pairs; eventually monotone tops; polynomial sequences; increasing gaps; automatic sets.
- *Two residual classes on the upper side.* R1: sets with $A(x)\ge x^{1/3+\eta}$ at every large height and at least $N^{1-o(1)}$ marks at the checkpoints. R2: sets with at most $N^{1-\eta}$ marks at arbitrarily large checkpoints (and none of the settled properties). No member of R1 or R2 is known, and none is excluded.
- *The residual on the lower side.* A PDS with $a_n=o(n^2)$ has $o(N)$ marks at the checkpoints, $o(\sqrt L)$ marks in every interval of the length $L$, and no positive upper density of labels with a bounded number of gaps (Section 16.4).
- *Two targets.* Upper side: exclude R2 below the exponent $3$; then an exponent below $3$ needs a Sidon set with $A(x)\ge x^{1/3+\eta}$ at every height that is also a difference basis with small tops. Lower side: a positive upper density, uniform for all PDS, of labels whose pairs have at most $K$ gaps; equivalently for the conclusion, a bound for $\liminf(\sqrt{x_{i+1}}-\sqrt{x_i})$ for all PDS (Proposition 16.5).

*A warning on words.* “Stage”, “online” and “frozen history” describe a presentation of a set, and every PDS has such a presentation. So the bounds of these notes for constructions in stages are bounds for a stated count or a stated budget of positions. They are not theorems about classes of sets. The theorems about classes are those of the list above.

*The upper side: an estimate that returns.* The constructions of these notes, and the construction of the main theorem, use sufficient counts of one kind. A stage that serves the labels up to $N$ adds $M$ marks next to a history with about $M^2$ differences. A new mark makes about $M$ cross differences, and each of them must miss the old differences. A count of the excluded positions permits this in a room of the height $X$ if $M\cdot M^2\lesssim X$: **marks times old differences**. With $M$ of the order $N$ this is $X\gtrsim N^3$. This is a bound for what such a count can guarantee. It is not a lower bound for the problem: the number of excluded positions in a count is an upper estimate, and the numbers of old and of new marks can have different orders. The forms in which the estimate returns, each with its status:

- the shifts of rows (Section 6.3): a row has about $N^2/M$ forbidden shifts for a multiplier $M$, so the certificate gives the height $N\cdot M\cdot N^2/M$ (conditional on a measured hypothesis);
- deletion and repair (Section 8.1): the proved count of the holes gives exponents above $2\lambda+1>3$ (a limit of that count);
- a fixed host with an automatic deadline (Section 10.2): in a random model the expected number of hits for one pair is $N^{2-1/\theta}$, which is bounded for $\theta\le1/2$, that is for exponents of at least $3$ (heuristic, with computed data);
- blocks with few marks and a power ratio between the stages (Sections 8.4, 10.5): the guarantee that is proved here needs a ratio larger than $2$ and has an exponent above $6$ (a limit of that proof);
- sets that are Sidon by design (Sections 6.1, 14.2): exponent $2+\sqrt3$, by another mechanism (products of primes and digits without carries); clusters with random positions would make it worse (heuristic);
- sorted blocks (Section 14.1): the only algebraic family that is known has the sorting exponent $\tfrac12$, which is the exponent $4$ of Theorem 2.4 (proved for that family).

A logarithm can be saved (the main theorem). In the language of the partition, a power needs a set in R1 or in R2. The computations of Sections 6.3, 11.2 and 13.5 measured generic places of the old differences in the cases that they tested.

*One finite question.* The constructions with few marks depend on rulers for one interval. The best that is proved: a Sidon set that measures $[1,T]$ needs at least $(T/2)^{3/5}$ marks and a span of at least $0.5479\thinspace T^{6/5}$; there is one with $O(T^{2/3})$ marks and span $O(T^2)$ (Lemma 8.14), and Singer lifts give about $T^2/(c\ln T)^2$, with $c$ near $3$, in the sample of Section 11.1. The open question:

> **Is there an $\eta>0$ such that for all large $T$ a Sidon set of span at most $T^{2-\eta}$ measures $[1,T]$?**

Such a set has at most $2T^{1-\eta/2}$ marks, by the count of its pairs. A positive answer could lower the upper curves of Section 13.3. It would not give $\alpha<3$ alone: a ruler for one interval need not avoid a history, need not leave out the short labels, and need not have a compact position; the problem of the history is then still open. The negation of the question says: for every $\eta>0$ there are arbitrarily large $T$ with $L_T>T^{2-\eta}$. It does not exclude a saving along a sequence of $T$, it does not give the cost of the patches of every lift, and it does not close the constructions with few marks. No proved inequality decides the question (Question 12). For one family it is reduced to an exact target: a ruler that is several turns of a Singer set, with $T<v\le L$, is not better than one cut by more than the factor $25$ (Corollary 15.2), and one cut is as good as the largest gap of the Singer set permits. Proved for this family: $L\ge T^{4/3}/21.6$. A bound $q^{3/2-\delta}$ for the largest gap would raise the exponent $4/3$ (Question 10). The bound $O(q^{3/2})$ itself is known since 2017 (Section 15.2).

*The lower side: uniqueness must be used.* A set can have the first two properties of a perfect difference set, every positive integer is a difference and every pair with the difference $n$ is below $\Phi(n)$, with $\Phi(n)=o(n^2)$ (Theorem 9.1). So no count that uses only covering and separation gives $a_n\gg n^2$. The relaxations that were tested also stop early: the two-point relaxations at the exponent $6/5$ for one interval (Propositions 3.4 and 12.1), a linear program of window populations at $d^2\log^3d$ (Remark 3.5), a joint program of the known counting inequalities at the known constant (Section 12.2). A target that uses uniqueness: if a positive proportion $\rho$ of the labels have pairs with at most $K$ gaps between their elements, then $\limsup a_n/n^2\ge\rho/(2H_K)$ (Proposition 9.4). No proof of such a proportion from uniqueness is known, and the constant depends on $\rho$ and $K$, so a constant for all sets needs a uniform proportion. Section 15.3 has what is proved about the numbers of gaps of the pairs: lower bounds for the numbers of labels with short spans that hold for every PDS, which give the known bound $n^2/\log n$ again and nothing more, and one PDS in which almost all labels up to some checkpoints have long spans. The exact target is a positive upper density of labels with spans $(\log d)^B$ (Question 5). The quadratic constant is decided by the adjacent pairs: $\limsup a_n/n^2=1/(4(\liminf(\sqrt{x_{i+1}}-\sqrt{x_i}))^2)$ (Proposition 16.5). A small statement about the order of the gaps that uses uniqueness: no perfect difference set has increasing gaps (Remark 9.3; the repeated sum that proves it is an observation of MacMahon of 1923).

*What to read.* Sections 2 to 8 are the first version (two referee reports, see Section 1.2). Sections 9 to 14 and this section are from version 2; they had one referee report, and the repairs after that report have no referee pass (Section 1.2). The computations that are marked “reported” have no check outside their source. Section 15 is from version 2.1. Section 16 (the partition) and Sections 14.3 and 15.4 are from version 2.2. Section 18 is the list of the dead ends.

## 1. Status, attribution, results

### 1.1 Status

- **This document is AI-generated. No human has reviewed any part of it.** Every proof was written by an AI model. Each item has a status mark, and the text says who checked it. A check by an AI referee is not a human review.
- **Nothing in this document changes the exponent for all $n$.** With $\alpha:=\inf_A\limsup_n\log a_n/\log n$ (infimum over all perfect difference sets $A$), the state is $2\le\alpha\le3$ before and after these notes. The problem is open.
- **These notes are not part of the machine-checked theorem of this repository.** They are a record of partial results and of dead ends.
- The lower bound is not ours. For every perfect difference set and every fixed $B>\tfrac12+\gamma-\log\log2$ ($\gamma$ is Euler's constant), $a_n>n^2/\bigl(2\log 2\thinspace (\log n-\log\log n+B)\bigr)$ for infinitely many $n$. A Lean formalization of this bound is in the public repository [LB]. We did not check the Lean files. At the endpoint $B=\tfrac12+\gamma-\log\log2$ only the limsup form is stated there. The history, from the public forum thread of the problem [Forum], which the writer read on 2026-11-29: (1) The first comment (23 April 2026, 17:09) linked a note and said that GPT-5.4 Pro claims a partial solution. By the reply of the maintainer of the site, its result is $a_n\gg n^{3/2}$ for infinitely many $n$. The second notes report read the note: four pages, author line “GPT-5.4 Pro”, with $\limsup_na_n/n^{3/2}\ge\sqrt2/3$, by a comparison of a count of gaps with a count of pairs. The writer did not open the note. (2) Later on 23 April the maintainer posted a GPT-assisted argument for $a_n\gg n^{2-o(1)}$ for infinitely many $n$. An edit of that comment proposed $a_n\gg n^2/f(n)$ for infinitely many $n$, for a “reasonable” function $f$ such that $\sum1/(nf(n))$ converges; a reply of 24 April corrected the direction of the convergence. The thread has no exact hypotheses on $f$ and no proof of this version; we name it as a proposed extension. (3) On 2 May 2026 (22:55) a comment announced the sharper bound above, with a link to the repository [LB] of its formalization; the comment credits GPT-5.5 Pro, Codex and a verification harness. A reply of 3 May comments on that work. The commits of the repository [LB] have the dates 29 and 30 April 2026 (the coordinator of this project confirmed these dates; the writer did not look at them again); so the formalization is of 29 and 30 April, and its announcement in the thread is of 2 May. The repository is the place of the formalization; its account name alone does not say who the authors are.
- The upper bound is the main theorem of this repository: there is a perfect difference set with $a_n\le C\thinspace n^3/\log n$ for all $n\ge2$ (Theorem 1 of the file `paper/erdos1194_upper_bound.pdf`). **Theorem 1 is machine-checked in Lean 4.** The Lean sources are in the directory `lean/erdos1194/` of this repository (version 3.0 of 2026-11-29); the status file of the repository gives the exact formal statement and the result of the audit. The text of the paper is AI-generated and was checked by AI referees only. The writer of these notes did not build the Lean files. The earlier bound $a_n\ll n^3$ is from the greedy construction. Its history, as Section 0 of the paper gives it: Hall [Hall] proved the extension step without a growth bound; a greedy sequence with cubic growth is due to Erdős, as Pollington and Vanden Eynden report [PVE]; Lev [Lev] wrote the greedy construction out and states that the $n$-th element of the set is $O(n^3)$. The bound for the $n$-th element and the bound for the top $a_n$ of the pair of $n$ are different statements; the second is a deduction from the construction.
- This is version 2.2. It adds Section 16 (classes of sets, a partition, residual classes) and Sections 14.3 and 15.4, and it corrects one kind of statement in the earlier text: bounds for “architectures” and for constructions in stages are bounds for a stated count, not theorems about classes of sets (Sections 0, 5.2, 6.1, 10.5, 13 and the list of the dead ends were changed for this). The next sentences describe version 2.1. Sections 1 to 8 are version 1 with small changes (references to the new sections; one correction of a constant in Section 5.4, see Section 11.1). Section 0 and Sections 9 to 14, 16 and 17 are from version 2. Version 2.1 adds Section 15 and corrects three attributions: the bound of Proposition 5.7 for the largest gap of a Singer set is in two MathOverflow answers of 2017; a preprint of October 2026 has a better constant; the theorem of the other project in Remark 3.3(3) is the same theorem as Theorem 3.1 and is earlier.
- We found no earlier statement of the results below, except where a source is named. A search cannot exclude earlier work. We make no claim of priority.

### 1.2 Status marks

**[PROVED]**: a complete proof is in this note. The line “Check” after a statement says who checked the proof. **[REPORTED]**: a statement of an internal report of this project; the report has a proof, the proof is not included in this note, and a reader cannot check it from public text. **[CONDITIONAL]**: proved from a hypothesis that is stated and not proved. **[COMPUTED]**: output of a program, with the range. **[HEURISTIC]**: a count or a model, not a proof. **[OPEN]**: not decided. **[CITED]**: taken from the named public source.

The words in the “Check” lines have these meanings. *Other family*: checked by an independent AI referee of another model family than the author of the proof. *Same family*: checked by an independent AI referee of the same model family. *Writer*: the Claude agent that wrote this note derived the proof again while it wrote it out. *Program*: verified by a program of `notes/programs/`, up to the stated size. *Notes report*: the referee report on the first draft of these notes, written by GPT-6.2 Astra (OpenAI) on 2026-11-29. For an item that a Claude agent proposed, the notes report is a check by another family. For an item that Astra proposed, it is a check by the same family.

Three limits of these checks. (1) When the writer derives an argument of another family again, that is a check of the argument by another family. It is not an independent check of the changes that the writer made (explicit constants, a different discretization). (2) There were two referee passes on these notes, both by GPT-6.2 Astra on 2026-11-29. The first (“the notes report”) was on the first draft. The second (“the second notes report”) was on the revision with the commit `7c27452`: it checked the repairs and the text of Sections 8.1 to 8.3, with the verdict “ready after the listed fixes”. For the arguments of Sections 8.1 to 8.3, which are due to Astra, the second report is a check by the same family as the source and by another family than the writer of the text. The fixes after the second report, and Section 8.4 with Lemma 8.14 and Theorem 8.15, were written by the writer and have no referee pass. (3) Version 2 adds Section 0 and Sections 9 to 16 and Appendix A. Its sources are internal reports of 2026-11-29. Section 9 and most of Section 10 come from reports that a referee of another model family read. Sections 11 to 14 come from reports of Claude agents that had no referee; the writer derived their proofs again with care, and that is the only check. What the writer did not derive again has the mark REPORTED or COMPUTED. A third report of Astra (“the third notes report”, 2026-11-29, on the commit `258c156`) refereed the text of version 2, with the verdict “ready after the listed fixes”. It derived the proofs of Sections 8.1, 8.4 and 9 to 14 again and found two false statements (the last claim of Proposition 14.8 and a part of Proposition 13.3), several statements that were too wide (in Sections 0, 10.5, 11, 12.1, 13.4, 14.1), and one that was false for small $N$ (Proposition 14.5). These are repaired. The repairs were written by the writer after that report and have no referee pass. The computations that are marked “reported” have no check outside their source. (4) Section 15 (version 2.1): each of its proved statements was proved by one model family and derived again by the other, in internal reports; items with one check say so. The text of the section, and the changes of attribution of version 2.1, are by the writer and have no referee pass. (5) Section 16 and Sections 14.3 and 15.4 (version 2.2): their sources are internal reports of one model family, each with a referee report of the other family; where the two differ the text follows the referee. The text is by the writer and has no referee pass. (6) No single number of referee passes applies to the whole document. The table in Section 1.5 says, for each result, which model family proposed it and which family checked it.

### 1.3 Attribution

The work was directed by the owner of this repository. The models did the mathematics.

- **GPT-6.2 Astra (OpenAI)**, in an exchange of six rounds directed by the repository owner. Due to Astra: the proof of the mark bound (with the constants suppressed) and its application to $R(N)$ (Theorem 3.1, Corollary 3.2); a Claude referee wrote out the constant $1.651$; the relaxation profile (Proposition 3.4); the capacity inequality at $2s$ marks with the exponent $7/5$ (Theorem 4.5); the component criterion (Lemma 4.2), found also by a Claude agent; the proof that Proposition 5.5 needs no regularity hypothesis; the Singer gap bound without a logarithm (Proposition 5.7); the whole-window barrier (Proposition 6.4); the row-shift scheme and its two conditional exponents (Section 6.3); the statements on self-similar sets and on Pilatte's basis (Section 7); the results of Sections 8.1 to 8.3 and the statements of Section 8.5 that carry its name (the proofs of Sections 8.1 to 8.3 were written out again, with explicit constants, by the writer); the improvement of the sparse example of Section 8.4 from the exponent $24$ to $8+\varepsilon$. Astra also found the checkpoint observation of Section 2 (take the checkpoint after the whole old set), with the constant $163$ for the far placement; a Claude referee improved that constant to $144$; a Claude agent found the observation independently and gave the compact placement, with the constant $26$. Astra was the referee of Theorem 6.1, of the main paper of this repository, and of these notes (two reports).
- **Version 2.** Section 9: Theorem 9.1 and the three lemmas of Section 9.3 are due to a Claude agent; the content of Remark 9.3 is due to MacMahon (1923), with one line added by a Claude agent; the shorter proof of the density step, part (d), Proposition 9.4 and Remark 9.5 are due to Astra as referee. Section 10: Proposition 10.3(ii), the host design with Lemma 10.5, the rule of Section 10.3, Proposition 10.6 and the parameter form of Theorem 10.7 are due to Astra (its seventh round); Propositions 10.1, 10.2, 10.4, the weaker form of 10.3 and the computations are due to Claude agents. Sections 11 and 12: an outside deep-research report (an OpenAI product) proposed the routes; Claude agents tested them and proved Propositions 11.2 and 12.1. Sections 13 and 14: Claude agents; Question Q and Corollary 13.7 are from the Claude referee of Astra's sixth round.
- **Version 2.1.** Section 15: the window theorem, the fourth-moment reduction, the polarity example and all results on spans are due to Astra (its eighth and ninth rounds); a Claude referee derived them again and added the bound $T^{4/3}/21.6$, the conversion in the paragraph after Corollary 15.6 and the repair in Theorem 15.9. The bound for the largest gap of a Singer set and the question itself are older (MathOverflow 2017; a preprint of 2026).
- **Version 2.2.** Section 16: the theorems on thin sets, on the order of the pairs, on the classes without a PDS, the adjacent-pair formula and the partition are due to a Claude agent; Astra, as the referee, corrected the scope of several statements (the density statement for sets with a linear lower bound only; the leaves L2 and R2; the greedy conjecture) and gave the final form of the two residual lists. Section 14.3 is due to a Claude agent, Section 15.4 to Astra (its tenth round), each with a referee of the other family.
- **Two earlier documents written by another OpenAI model in a deep-research product.** The quadratic selective-difference lemma (the core of Lemma 2.1) is from the first document. The Shell lemma (Lemma 5.2) is from the second document.
- **An outside referee report written by an OpenAI model (ChatGPT)** on an internal assessment. Due to it: the corrections in Section 5 (Corollary 5.4(ii), the reading of the threshold $1+\sqrt2$, the request to repair Proposition 5.5), the forced-core remark, and the Singer gap bound with a logarithm.
- **An earlier note of another project.** Theorem 3.1 (the mark bound with the exponent $5/3$) is in a note of October 2026 for Erdős problem 156, with a larger constant; see Remark 3.3 for the exact citation.
- **Claude (Anthropic) agents.** The strong form of Lemma 2.1, the compact placement and the constant $26$ (Lemma 2.2, Theorems 2.3, 2.4); the lower bound $a_n\ge9n^4$ for the compact form (Theorem 2.4) is by the writer of these notes; the Fejér-kernel theorem and its corollaries (Theorem 4.3); the exact capacity values; the barrier propositions of Section 5 (Propositions 5.1, 5.3, 5.6 and the first form of Proposition 5.5); the explicit designed set (Theorem 6.1, Corollary 6.2); Propositions 6.5 and 6.7; the three lemmas of Section 7.1; the first PDS with sparse shells (exponent $24$; Section 8.4), by a Claude referee agent; the large computations; the referee passes on the work of Astra; this note.
- **Classical sources.** The problem is due to Erdős [Er80]. Hall [Hall] proved that every finite Sidon set extends to a perfect difference set of integers. (For finite perfect difference sets the corresponding statement is false; see [AlM].) The greedy sequence with cubic growth is due to Erdős (reported in [PVE]); Lev [Lev] wrote the greedy construction out. Cilleruelo and Nathanson [CN] built perfect difference sets from Sidon sets. The dense infinite Sidon sequences are due to Ajtai, Komlós and Szemerédi [AKS], Ruzsa [Ruz98] and Cilleruelo [Cil]. The finite models are the sets of Singer [Sin]. The liminf theorem for infinite Sidon sets is due to Erdős (see [HR]). The separation form (Proposition 5.1) is in the forum thread of the problem [Forum].

### 1.4 Notation

A set $A\subset\mathbb{N}=\lbrace 1,2,\dots\rbrace $ is a *perfect difference set* (PDS) if every integer $n\ge1$ has exactly one representation $n=a-b$ with $a,b\in A$. Then $a_n$ is the larger element $a$ of that pair. $R(N):=\max_{n\le N}a_n$. $A(x):=\lvert A\cap[1,x]\rvert$. For a set $X\subset\mathbb{Z}$, $\mathcal{D}(X)$ is the set of positive differences of $X$, and $r_X(d):=\#\lbrace (x,x')\in X^2:x'-x=d\rbrace $ for $d\in\mathbb{Z}$. A set is *Sidon* if all its positive differences are distinct; a finite Sidon set is a Golomb ruler; its elements are *marks*. “$X$ measures $d$” means $d\in\mathcal{D}(X)$. A set is *$s$-separated* if two distinct elements differ by at least $s$. $L_N$ is the least diameter of a Sidon set whose differences contain $[1,N]$; $m_N$ is the least number of marks of such a set. $\log$ is the natural logarithm. Intervals are intervals of integers.

Two invariants:

```math
\alpha:=\inf_A\limsup_{n\to\infty}\frac{\log a_n}{\log n},\qquad
\beta:=\inf_A\liminf_{N\to\infty}\frac{\log R(N)}{\log N}.
```

Because $\limsup_n\log a_n/\log n=\limsup_N\log R(N)/\log N$, the number $\alpha$ is the exponent of the problem. The number $\beta$ is the exponent along the best sequence of checkpoints.

### 1.5 Results and status

“GPT” is a model of OpenAI (GPT-6.2 Astra, if no other name is given). “Claude” is an agent of Anthropic. “Notes report” is the referee report of Astra on the first draft; “second notes report” is its report on the revision (commit `7c27452`). A check “writer” is a check by the Claude agent that wrote these notes.

<!-- tex-cols: |p{0.085\textwidth}|p{0.33\textwidth}|p{0.13\textwidth}|p{0.14\textwidth}|p{0.19\textwidth}| -->
| Item | Statement | Status | Proposed by | Checked by |
|---|---|---|---|---|
| Thm. 2.3 | One PDS has $R(N_j)\le26N_j^2+O(N_j)$ for an infinite sequence $N_j$ | PROVED | Claude (compact form); GPT and Claude (far form) | GPT (notes report); program |
| Thm. 2.4 | The same set has $a_n\le2^{17}n^4$ for all $n$ and $a_n\ge9n^4$ infinitely often | PROVED | Claude | GPT (notes report); program |
| Prop. 2.5 | Quadratic checkpoints with bounded ratios $N_{j+1}/N_j$ are impossible for linearly many marks | PROVED | Claude | GPT (notes report) |
| Thm. 3.1 | $k$ marks that measure each $d\le N$ exactly once: $N\le2k^{5/3}$ | PROVED | GPT; the exponent is in an earlier public AI note | Claude; program |
| Cor. 3.2 | $R(N)\ge L_N+1\ge(0.5479-o(1))N^{6/5}$ for every PDS and every $N$; so $6/5\le\beta\le2$ | PROVED | GPT | Claude; constants corrected after the notes report |
| Prop. 3.4 | A real relaxation with two-point constraints stops at the exponent $3/5$ | PROVED | GPT | Claude (writer); the explicit constants: a numerical test only |
| Sec. 4.1 | $T(3),T(4),T(5),T(6)=12,18,23,28$; candidate law $5s-2$ | COMPUTED; the law is data | Claude | two programs of Claude agents; GPT enumerated the four witnesses |
| Thm. 4.3 | Fejér-kernel inequality; bounded $T/s$ for at most $(2-\varepsilon)s$ marks | PROVED | Claude | GPT (notes report) |
| Thm. 4.5 | $T\le(4.87+o(1))s^{7/5}$ at $2s$ marks; $s^{5/3}$ at $Ks$ marks | PROVED | GPT (exponent); Claude (constant) | Claude; GPT (notes report) |
| Sec. 5 | Architecture barrier, density dictionary, Singer lifts | PROVED, REPORTED, HEURISTIC, as marked | Claude; GPT | GPT (outside report, Astra, notes report); Claude |
| Thm. 6.1 | For each $\varepsilon>0$ a fully designed PDS with $a_n\le C_\varepsilon n^{2+\sqrt3+\varepsilon}$ | PROVED | Claude | GPT |
| Prop. 6.3 | A decoupled low digit costs a cube (form with $W\ge N$) | PROVED | Claude; two corrections by GPT | writer; program for the counterexample |
| Sec. 6.2 | Cubic barriers for window and low-digit certificates | PROVED | GPT (6.4); Claude and GPT (6.5) | Claude (6.4); GPT (6.5) |
| Sec. 6.3 | Row-shift scheme: conditional exponents $11/4$, $23/8$ (PROVED as implications); under a measured hypothesis the degree certificate gives the cubic bound again (CONDITIONAL); the certificate failed in the recorded run of the original scheme, and its failure in the modified scheme is an extrapolation (COMPUTED, HEURISTIC) | as in the statement | GPT (scheme); Claude (6.7, 6.9) | Claude (scheme); GPT (6.7, 6.9, both notes reports) |
| Sec. 7 | What does not transfer | PROVED and REPORTED, as marked | Claude (7.1, 7.3); GPT (7.2, 7.4) | GPT (7.1, 7.3); Claude (7.2, 7.4) |
| Thm. 8.4 | One PDS with $R(s_j)\ll s_j^{2.9}$ at checkpoints and $a_n\ll n^{3.48}$ for all $n$ | PROVED | GPT; text by Claude | Claude (argument); GPT (text, second notes report); two repairs in the lemmas: writer only |
| Rem. 8.5 | The parameter range of the count (infimum $2\lambda+1$); exponent $2.88$ under a hypothesis on row covers; a finite experiment against the hypothesis | PROVED; CONDITIONAL; COMPUTED (reported, no program here) | GPT; Claude (experiment) | GPT (second notes report); the corrected parameter statement: writer only |
| Sec. 8.2 | One interval: clusters with at most $m$ marks, $O(N/\sqrt m)$ marks in total; at least $N/(4m^{2/3})$ marks; shared-witness obstruction; density test | PROVED | GPT; text by Claude | Claude (argument); GPT (text, second notes report) |
| Sec. 8.3 | Palette threshold in a random model, in the iterated limit $n\to\infty$, then $K\to\infty$; a sufficient colouring lemma; a second proof of $n^3/\log n$ | PROVED; the second proof is CONDITIONAL; its measurements are COMPUTED (reported) | GPT; text by Claude | Claude (writer); GPT (text, second notes report) |
| Thm. 8.15 | For each $\varepsilon>0$ a PDS with $a_n\ll n^{8+\varepsilon}$, $A(x)\ll x^{2/(3(8+\varepsilon))}$ infinitely often, and $O(T^{2/3})$ marks at checkpoints | PROVED | Claude (exponent $24$); GPT (improvement to $8+\varepsilon$) | GPT checked the exponent $24$; the text of the $8+\varepsilon$ proof: writer only |
| Sec. 8.5 | Four further statements of internal reports | REPORTED | GPT | as stated there |
| Thm. 9.1 | A set in which every $n$ is a difference and every pair with the difference $n$ is below $\Phi(n)=o(n^2)$ | PROVED | Claude; shorter proof and part (d) by GPT | GPT (referee of the first proof; third notes report for the text) |
| Rem. 9.3 | No PDS has increasing gaps: the repeated sum $29=2+4+5+8+10=14+15$ of MacMahon (1923), and one line | CITED; one line PROVED | MacMahon; Claude (the line) | the writer read the source; GPT (the line) |
| Prop. 9.4 | A conditional bound $\limsup a_n/n^2\ge\rho/(2H_K)$ | PROVED | GPT | Claude (writer); GPT (third notes report) |
| Sec. 10.1 | Which labels lift from a Singer set; the whole shell lifts only below the largest gap | PROVED; COMPUTED (reported) | Claude; GPT (10.3(ii)) | Claude (10.3(ii)); GPT (third notes report) for the rest |
| Sec. 10.2, 10.3 | A fixed host with an automatic deadline; gap words with bounded overtaking | PROVED (Lemma 10.5); COMPUTED (reported) | GPT | Claude |
| Prop. 10.6 | No automatic Sidon set is a difference basis | PROVED | GPT | Claude |
| Thm. 10.7 | For every $c>6$ a PDS with $a_n\ll n^c$ that is sparse at some heights | PROVED | GPT | Claude (argument); GPT (text, third notes report) |
| Sec. 11 | Largest gaps of Singer sets over all multipliers; the parabola over $\mathbb{Z}/p^k$; random polynomial parameters | COMPUTED (reported); PROVED (Prop. 11.2) | an outside report proposed the routes; Claude tested them | GPT (third notes report) for Prop. 11.2; the computations: none |
| Sec. 12 | The block form of the two-point relaxation stays at $6/5$; a joint counting program gives no gain | PROVED (Prop. 12.1); COMPUTED (reported) | an outside report proposed the programs; Claude | GPT (third notes report) for Prop. 12.1; the computations: none |
| Sec. 13 | Question Q; a capacity inequality for every number of marks; the curve of exponents; patches of a Singer lift | PROVED; COMPUTED (reported) | Claude | GPT (third notes report); the corrected Prop. 13.3 and 13.4: writer only |
| Sec. 14 | Question 4 in exact form; the implication; sorting exponent $\tfrac12$; clusters in the designed set | PROVED; CONDITIONAL (Prop. 14.8) | Claude | GPT (third notes report); the corrected Prop. 14.5 and 14.8: writer only |
| Thm. 15.1, Cor. 15.2 | Several turns of a modular Sidon set: a window with few elements; reduction to one cut with the factor $25$; $L\ge T^{4/3}/21.6$ for Singer sets with $T<v\le L$ | PROVED | GPT; the Singer bound: Claude | Claude (two families); the Singer bound: one check |
| Sec. 15.2 | The largest gap of a Singer set: sources of 2017; the constant $1.88607$; a fourth-moment reduction; incidence and polarity stop at $q^{3/2}$ | CITED; PROVED (Prop. 15.3, the polarity example) | others (the sources); GPT | Claude (two families) |
| Sec. 15.3 | Spans of the pairs: growing spans, the uniform span lemma, adjacent gaps, polylogarithmic and power spans, bands, a cover with long spans, a PDS with long spans at checkpoints. No bound for $a_n$ beyond $n^2/\log n$ | PROVED | GPT | Claude (two families); the texts here: writer only |
| Sec. 14.3, 15.4 | Sorting exponents of algebraic families; window moments of higher order and a PDS that has them at selected scales | REPORTED; PROVED (Prop. 15.10) | Claude (14.3); GPT (15.4) | GPT (14.3); Claude (15.4) |
| Thm. 16.1, 16.2 | Thin sets: for $0<\gamma\le\tfrac13$ the least exponent of a PDS with $A(x)=O(x^\gamma)$ is exactly $1/\gamma$ | PROVED | Claude | GPT; the text here: writer only |
| Prop. 16.3 to 16.6 | Monotone tops, non-crossing pairs, short spans; classes without a PDS; $\limsup a_n/n^2$ by the adjacent pairs; tops, density and marks at the checkpoints | PROVED | Claude | GPT; the text here: writer only |
| Sec. 16.3, 16.4 | A partition of all PDS into settled and residual classes; necessary conditions in the residual classes; two targets | PROVED (the implications) | Claude; the final form by GPT | GPT; the text here: writer only |
| Sec. 17, 18 | Open questions; dead ends | OPEN; as marked | | |

## 2. Quadratic checkpoints in one perfect difference set

The lower bound $n^2/\log n$ holds for infinitely many $n$. This section shows that it cannot be made a bound for $R(N)$ at all large $N$ with an exponent above $2$: one PDS has $R(N)=O(N^2)$ along a sequence. The construction uses the selective-difference lemma with one observation: *put the checkpoint after the whole old set*. Then every old difference is at most $N$, and the lemma controls exactly the differences of the new block that are at most $N$.

**Lemma 2.1 (selective block).** 
**[PROVED]** Let $q$ be an odd prime, $M\ge1$ an integer with $q\ge2M+1$, $I\subseteq[1,M]$, and $Q\ge4q-1$ an integer. For $x\in\lbrace 0,\dots,q-1\rbrace $ let $y(x):=x^2\bmod q\in[0,q)$. Define $\ell(x)\in\lbrace 0,1\rbrace $ by: $\ell(x)=1$ if $x=(q-d)/2$ for an odd $d\le M$ with $d\notin I$, or $x=d/2$ for an even $d\le M$ with $d\in I$; $\ell(x)=0$ otherwise. Put $\xi(x):=x+q\thinspace \ell(x)\in[0,2q-1]$, $c(x):=\xi(x)+Q\thinspace y(x)$ and $C:=\lbrace c(x):0\le x<q\rbrace $. Then:
1. $\lvert C\rvert=q$ and $C\subset[0,\thinspace 2q-1+Q(q-1)]$;
2. $C$ is a Sidon set;
3. a positive difference of $C$ is an element of $I$ or it is at least $M+1$, and $\mathcal{D}(C)\cap[1,M]=I$. More exactly: two elements $c(x)\ne c(x')$ with $y(x)\ne y(x')$ differ by at least $2q$; for each $x\in[1,(q-1)/2]$ the elements $c(x)$ and $c(q-x)$ have the same level $y$ and differ by an element of $I$ or by an element of $[M+1,q-1]$.

*Proof.* 
The definition of $\ell$ is consistent. The residues $(q-d)/2$ ($d$ odd) and $d/2$ ($d$ even), $d\le M$, are distinct elements of $[1,(q-1)/2]$, because $d/2=(q-d')/2$ gives $d+d'=q>2M$.

(2) Let $c(a)-c(b)=c(a')-c(b')\ne0$. Then $Q\thinspace [(y(a)-y(b))-(y(a')-y(b'))]=(\xi(a')-\xi(b'))-(\xi(a)-\xi(b))$. The right side has absolute value at most $2(2q-1)<Q$. So both sides are $0$. Modulo $q$ we have $\xi(x)\equiv x$ and $y(x)\equiv x^2$. Hence $a-b\equiv a'-b'=:h$ and $a^2-b^2\equiv a'^2-b'^2$. If $h\equiv0$, then $a=b$ and the difference is $0$, which is excluded. So $h\not\equiv0$, and division gives $a+b\equiv a'+b'$. Hence $(a,b)=(a',b')$. The same computation with $c(a)=c(b)$ gives $y(a)=y(b)$, $\xi(a)=\xi(b)$ and $a=b$. This proves (1) and (2); the range in (1) is clear.

(3) Let $x\ne x'$. If $y(x)\ne y(x')$, then $\lvert c(x)-c(x')\rvert\ge Q-(2q-1)\ge2q>M$. If $y(x)=y(x')$, then $x'=q-x$, and we can take $x\in[1,(q-1)/2]$. Put $e:=2x$ (even) and $o:=q-2x$ (odd). Then $e+o=q>2M$, so at most one of $e,o$ is $\le M$. Without lifts the distance is $x'-x=o$. The residue $x'>q/2$ is never lifted. The residue $x$ is lifted exactly when ($e\le M$ and $e\in I$) or ($o\le M$ and $o\notin I$). There are five cases.
- $e\le M$, $e\in I$: $\ell(x)=1$, the distance is $x+q-x'=e\in I$.
- $e\le M$, $e\notin I$: no lift, the distance is $o=q-e\ge M+1$.
- $o\le M$, $o\in I$: no lift, the distance is $o\in I$.
- $o\le M$, $o\notin I$: $\ell(x)=1$, the distance is $e=q-o\ge M+1$.
- $e,o>M$: no lift, the distance is $o>M$.

All distances are at most $q-1$. Every $d\in I$ occurs: for even $d$ at $x=d/2$, for odd $d$ at $x=(q-d)/2$.
 ∎

*Source and check.* The lemma with $q>4N$, $Q=4q+1$ and the range $[0,5q^2]$ is the quadratic selective-difference lemma of the first deep-research document. A Claude agent wrote the form above (exact condition $q\ge2M+1$, statement (3)). Check: writer; program (`lemma_test.py`: 924 instances, all primes $q<400$, random $I$, $M$ and $Q$; all three statements hold). The original lemma was also checked by the outside referee and by Astra (other family). The notes report derived the form above again (other family).

**Lemma 2.2 (compact stage).** 
**[PROVED]** Let $B\subset[1,X]$ be a non-empty finite Sidon set with $\max B=X$. Let $q$ be a prime with $q\ge2X+1$, and $M:=(q-1)/2\ge X$. Take the set $C$ of Lemma 2.1 with $I:=[1,M]\setminus\mathcal{D}(B)$ and $Q:=6q+X-2$, and put $P:=2q+X$. Then $B':=B\cup(P+C)$ is a Sidon set, $[1,M]\subset\mathcal{D}(B')$, all elements of $B'\setminus B$ are larger than $X$, and

```math
\max B'\le 6q^2+(X-4)q+1\le6.5\,q^2 .
```

*Proof.* 
$Q\ge4q-1$, so Lemma 2.1 applies. Every element of $\mathcal{D}(B)$ is below $X\le M$ (if $B$ has one element, $\mathcal{D}(B)$ is empty). By Lemma 2.1(3) a difference of $C$ is in $I$, so it is not in $\mathcal{D}(B)$, or it is $\ge M+1>X$, so it is not in $\mathcal{D}(B)$. Hence $\mathcal{D}(B)\cap\mathcal{D}(C)=\emptyset$.

A cross difference is $P+c(x)-b$ with $b\in B$. (i) It is at least $P-X=2q>X>\max\mathcal{D}(B)$, so it is not in $\mathcal{D}(B)$. (ii) Modulo $Q$ it is congruent to $(2q+X-b)+\xi(x)$, a number in $[2q,\thinspace 4q+X-2]=[2q,\thinspace Q-2q]$. A difference of $C$ is $Q\thinspace \Delta y+\Delta\xi$ with $\lvert\Delta\xi\rvert\le2q-1$; its residue modulo $Q$ is in $[0,2q-1]\cup[Q-2q+1,Q-1]$. So no cross difference is in $\mathcal{D}(C)$. (iii) Two equal cross differences $P+c-b=P+c'-b'$ give $c-c'=b-b'$. If this number is not $0$, its absolute value is in $\mathcal{D}(C)\cap\mathcal{D}(B)$, which is empty. So the two pairs are equal.

So the three families of differences of $B'$ (inside $B$, inside $P+C$, cross) have no repetition and no common element: $B'$ is Sidon. $\mathcal{D}(B')\supseteq\mathcal{D}(B)\cup I\supseteq[1,M]$. Finally $\max B'\le P+2q-1+Q(q-1)=6q^2+(X-4)q+1$, and $X\le(q-1)/2$ gives $(X-4)q+1\le q^2/2$.
 ∎

*Check.* Writer (same family as the author, a Claude agent); the notes report derived the proof again (other family). Program: three stages verified exactly, see the table below. The gain of the compact placement is the place of the block: it starts at $2q+X$, not after the span of $C$.

**Theorem 2.3 (checkpoints with exponent $2$).** 
**[PROVED]** Let $B_0$ be a non-empty finite Sidon set of positive integers. For $j\ge1$ let $q_j$ be a prime with $q_j\ge2\max B_{j-1}+1$, let $B_j$ be the set $B'$ of Lemma 2.2 for $B=B_{j-1}$ and $q=q_j$, and put $N_j:=(q_j-1)/2$ and $A:=\bigcup_jB_j$. Then $A$ is a perfect difference set, and for every $j\ge1$

```math
R(N_j)\le\max B_j\le6.5\,(2N_j+1)^2=26N_j^2+O(N_j).
```

The number $N_j$ can be $(q-1)/2$ for any prime $q\ge2\max B_{j-1}+1$. With the least admissible prime, $\max B_{j-1}\le N_j\le2\max B_{j-1}$.

*Proof.* 
The $B_j$ are nested Sidon sets, so $A$ is Sidon: two pairs of $A$ lie in one $B_j$. $[1,N_j]\subset\mathcal{D}(B_j)$, and $N_j\ge\max B_{j-1}\to\infty$, so every $n\ge1$ is a difference. For $n\le N_j$ the unique pair of $n$ in $A$ is the pair in $B_j$, so $a_n\le\max B_j$. The last sentence is Bertrand's postulate: there is a prime in $[2X+1,4X+1]$.
 ∎

*Check.* Writer; the notes report (other family); program (table below). The far form of the theorem (the block is placed after its own span; constant $144$ in place of $26$, for every integer checkpoint $N\ge\max B$) was proved by Astra and derived again by a Claude referee (other family). The compact form has the two checks named here.

**Theorem 2.4 (between the checkpoints the exponent is exactly $4$).** 
**[PROVED]** Let $A$ be the set of Theorem 2.3 with $B_0=\lbrace 1\rbrace $ and the least admissible primes. Then $a_n\le70304\thinspace n^4<2^{17}n^4$ for all $n\ge1$. For every $j\ge2$ there is an $n\in(N_{j-1},2N_{j-1}]$ with $a_n\ge9n^4$. Hence $\limsup_n\log a_n/\log n=4$ for this set.

*Proof.* 
Write $X_j:=\max B_j$, $Q_j:=6q_j+X_{j-1}-2$ and $C_j$, $I_j$ for the block and the label set of stage $j$.

*Upper bound.* $a_1=26$ (stage 1 is $\lbrace 1,7,25,26\rbrace $). Let $j\ge2$ and $N_{j-1}<n\le N_j$. Then $a_n\le X_j\le6.5\thinspace q_j^2$, $q_j\le4X_{j-1}+1\le26q_{j-1}^2+1$ and $q_{j-1}=2N_{j-1}+1\le2n-1$. So $q_j\le26(2n-1)^2+1\le104n^2$ and $a_n\le6.5\cdot104^2n^4$.

*Lower bound.* Let $j\ge2$, and write $N:=N_{j-1}$, $q:=q_{j-1}=2N+1$.

(a) *Exactly $\lvert I_{j-1}\rvert\ge1$ integers of $(N,2N]$ are not in $\mathcal{D}(B_{j-1})$.* The differences of $B_{j-1}$ are: the elements of $\mathcal{D}(B_{j-2})$, all $<X_{j-2}\le N$; the cross differences, all $\ge2q$; the differences of $C_{j-1}$ between different levels, all $\ge2q$; and, for each $x\in[1,N]$, one difference of $C_{j-1}$ on one level, which is an element of $I_{j-1}$ or of $[N+1,q-1]=(N,2N]$ (Lemma 2.1(3)). These $N$ numbers are distinct, and $\lvert I_{j-1}\rvert$ of them are $\le N$. So $N-\lvert I_{j-1}\rvert$ integers of $(N,2N]$ are in $\mathcal{D}(B_{j-1})$. Also $N\in I_{j-1}$, because $\max\mathcal{D}(B_{j-2})<N$.

(b) *A lower bound for $X_{j-1}$.* The block $C_{j-1}$ has an element on every level $x^2\bmod q$. The $(q-1)/2$ non-zero squares are distinct integers in $[1,q-1]$, so the largest level is at least $(q-1)/2$. Hence $X_{j-1}\ge Q_{j-1}(q-1)/2$. For $j\ge3$ we have $Q_{j-1}=6q+X_{j-2}-2\ge6q$, so $X_{j-1}\ge3q(q-1)$. For $j=2$ this step is false ($Q_1=17<18=6q_1$); there the exact value $X_1=26\ge18=3q(q-1)$ gives the same inequality. So $X_{j-1}\ge3q(q-1)$ for every $j\ge2$.

(c) Let $n\in(N,2N]$ with $n\notin\mathcal{D}(B_{j-1})$. Then $n\le q-1<N_j$, so $n\in I_j$, and the pair of $n$ is on one level $y$ of $C_j$, with $4y\equiv n^2\pmod{q_j}$. By (b), $q_j>2X_{j-1}\ge6q(q-1)>n^2$. If $n$ is even, then $y=n^2/4$ and

```math
a_n\ge Q_j\,y\ge6q_j\cdot\frac{n^2}4\ge3X_{j-1}n^2\ge9q(q-1)n^2\ge9n^4 .
```

If $n$ is odd, then $y=(n^2+\kappa q_j)/4$ with $\kappa\in\lbrace 1,3\rbrace $, so $y>q_j/4$ and $a_n\ge Q_jy\ge1.5\thinspace q_j^2\ge6X_{j-1}^2\ge54n^4$.
 ∎

*Check.* The upper bound and the statement “$a_n\ge n^4$ infinitely often” were proved by a Claude agent for the far form; a Claude referee proved the same for the far form of Astra ($a_n>8000(n-1)^4$ at $n=N_j+1$). The proof above, for the compact form, was written for this note. Check: the notes report derived it again and found the false step at the first stage, which is repaired in (b) (other family); program (`between_checkpoints.py`, stages 2 and 3: the count in (a) is exact, the least value of $a_n/n^4$ over the labels of (c) is $33.0$ and $23.4$, and $\max_{n\le17948}a_n/n^4$ is about $11900.5$, at $n=27$).

**Proposition 2.5 (no bounded ratios at quadratic cost).** 
**[PROVED]** Let $A$ be an infinite Sidon set, $c,C,K>0$, and $N_1<N_2<\cdots$ integers with $N_{j+1}\le KN_j$. Let $x_1\le x_2\le\cdots$ be reals with $x_j\le CN_j^2$ and $A(x_j)\ge cN_j$ for all $j$. Then $A(x)\ge(c/(K\sqrt C))\sqrt x$ for all $x\ge x_1$. This contradicts the theorem of Erdős that $\liminf_{x\to\infty}A(x)\sqrt{\log x}/\sqrt x<\infty$ for every infinite Sidon set [HR]. So no such sequence exists.

*Proof.* 
$x_j\to\infty$, because $A(x_j)\to\infty$. For $x\ge x_1$ let $j$ be the largest index with $x_j\le x$. Then $x<x_{j+1}\le CK^2N_j^2$ and $A(x)\ge A(x_j)\ge cN_j>c\sqrt{x/(CK^2)}$.
 ∎

Use, with $x_j=R(N_j)$: a PDS in which linearly many marks lie below each checkpoint height, $A(R(N_j))\ge cN_j$, cannot have $R(N_j)\le CN_j^2$ along a sequence with bounded ratios $N_{j+1}/N_j$. The set of Theorem 2.4 has $A(R(N_j))\ge N_j$ for $j\ge2$. Proof of this count: with $q:=q_{j-1}$, the set $B_{j-1}$ has at most $q+(q-1)/2$ elements (the block has $q$ elements, and $\lvert B_{j-2}\rvert\le X_{j-2}\le(q-1)/2$). So it has at most $(3q-1)(3q-3)/8\le3q(q-1)/2\le X_{j-1}/2\le N_j/2$ differences, by step (b) of the proof of Theorem 2.4. Hence $\lvert I_j\rvert\ge N_j/2$. The pairs of the labels of $I_j$ are on different levels of the block $C_j$, so they have $2\lvert I_j\rvert\ge N_j$ distinct endpoints, all at most $R(N_j)$. The ratios of this set are not bounded: $N_{j+1}\ge X_j$, and $X_j$ has the order $N_j^2$. So Theorem 2.3 is a statement on $\beta$, not on $\alpha$. Check of the proposition: the statement is from the Claude referee of Astra's first round; writer; the notes report (other family), which also gave the count above.

**Remark 2.6 (constants, and what the theorem is worth).** 
(1) **[PROVED]** For every integer $N\ge\max B_{j-1}$ a stage with a prime $q\in[2N+1,4N+1]$ measures $[1,N]$ with maximum $\le6.5(4N+1)^2$. So a checkpoint can be put at every integer $N\ge\max B_{j-1}$, at the cost of the constant $104$. In the far form the same holds with $144$ (Astra stated $163$).

(2) **[COMPUTED]** Three stages, start $B_0=\lbrace 1\rbrace $, least admissible primes. Programs `stages.py` (construction) and `verify.c` (independent exact test: one bit per difference for all pairs, coverage of $[1,N]$, exact $R(N)$).

<!-- tex-cols: |r|r|r|r|r|r|r| -->
| stage | $q$ | $N$ | marks | pairs tested | exact $R(N)$ | $R(N)/N^2$ |
|---|---|---|---|---|---|---|
| 1 | 3 | 1 | 4 | 6 | 26 | 26 |
| 2 | 53 | 26 | 57 | 1596 | 17946 | 26.55 |
| 3 | 35897 | 17948 | 35954 | 646327081 | 8375604063 | 26.0006 |

In all three stages there is no repeated difference and no missing difference in $[1,N]$. Profile of stage 3: $R(27)/27^2=8.7\cdot10^6$, $R(1000)/1000^2=8366$, $R(5000)/5000^2=335$.

(3) For one $N$ alone, $\min_AR(N)=L_N+1\le(1+o(1))N^2$ was known (Singer lifts). Theorem 2.3 gives the same order for infinitely many $N$ in one set. It is an immediate corollary of the selective-difference lemma and one remark. We found no earlier statement of it. It shows that a bound “$R(N)\ge N^{2+\varepsilon}$ for all large $N$” is false, and that “$R(N)/N^2\to\infty$” is false, for perfect difference sets in general.

(4) **[OPEN]** Exponent $3$ for all $n$ together with quadratic checkpoints would follow from a “sorted” selective block, in which the pair of the $i$-th smallest new difference is on level $O(i)$. See Question 4 in Section 17 and Section 14, where the question is made exact and the implication is proved.

## 3. A lower bound for every $N$

**Theorem 3.1 (mark bound).** 
**[PROVED]** Let $B\subset\mathbb{Z}$ have $k\ge2$ elements, and suppose that $r_B(d)=1$ for every $1\le d\le N$. Nothing is assumed about the differences above $N$. Put $h:=\lfloor(N+1)/2\rfloor$. Then

```math
k^2\ge\sum_{j\in\mathbb{Z}}\max\bigl(0,\;h+(k-1)(1-j^2)\bigr), \tag{3.1}
```

```math
k^2\ge\tfrac43\,(h+k-1)^{3/2}(k-1)^{-1/2}-(h+k-1), \tag{3.2}
```

```math
N\le2k^{5/3}. \tag{3.3}
```

For $k\to\infty$: $N\le\bigl(2(3/4)^{2/3}+o(1)\bigr)k^{5/3}=(1.651+o(1))k^{5/3}$, that is $k\ge(0.740-o(1))N^{3/5}$.

*Proof.* 
Let $J:=[0,h-1]$ and $F:=1_B*1_J$, so $F(x)=\lvert B\cap[x-h+1,x]\rvert$. For $t\in\mathbb{Z}$ put $C(t):=\sum_xF(x)F(x+t)$.

(a) *Correlation identity.* $C(t)=\#\lbrace (b,u,b',u'):b,b'\in B,\ u,u'\in J,\ b'+u'=b+u+t\rbrace =\sum_{d\in\mathbb{Z}}r_B(d)K(d-t)$ with $K(e):=\#\lbrace (u,u')\in J^2:u-u'=e\rbrace =(h-\lvert e\rvert)_+$.

(b) *$C(0)$.* Only $\lvert d\rvert\le h-1\le N$ enters, $r_B(0)=k$ and $r_B(d)=1$ for the other $d$. So $C(0)=kh+2\sum_{d=1}^{h-1}(h-d)=h^2+(k-1)h$.

(c) *$C(h)$.* Only $1\le d\le2h-1\le N$ enters, with $r_B(d)=1$. So $C(h)=\sum_eK(e)=h^2$.

(d) *Total mass.* For every $d$: $\sum_{j\in\mathbb{Z}}K(d-jh)=h$ (if $d\equiv\rho\bmod h$ with $0\le\rho<h$, the non-zero terms are $h-\rho$ and $\rho$). So $\sum_jC(jh)=h\sum_dr_B(d)=hk^2$.

(e) *Telescoping.* With the translation $\tau_tF(x):=F(x+t)$: $C(0)-C(t)=\tfrac12\lVert F-\tau_tF\rVert_2^2$, and $\lVert F-\tau_{jh}F\rVert_2\le\lvert j\rvert\thinspace \lVert F-\tau_hF\rVert_2$. So $C(0)-C(jh)\le j^2(C(0)-C(h))=j^2(k-1)h$.

(f) $C(jh)\ge0$ and $C(jh)\ge h^2+(k-1)h(1-j^2)$. Sum over $j$, use (d), and divide by $h$. This is (3.1).

(g) Let $g(x):=(a-bx^2)_+$ with $a:=h+k-1$, $b:=k-1$. It is even and non-increasing on $[0,\infty)$. So $g(j)\ge\int_j^{j+1}g$ for $j\ge1$, and $\sum_{j\in\mathbb{Z}}g(j)\ge g(0)+2\int_1^\infty g\ge\int_{\mathbb R}g-g(0)$. Because $\int_{\mathbb R}g=\tfrac43a^{3/2}b^{-1/2}$ and $g(0)=a$, (3.1) gives (3.2).

(h) Let $a=\lambda k^{5/3}$. With $b<k$, (3.2) gives $\lambda^{3/2}<\tfrac34+\tfrac34\lambda k^{-1/3}$. So $\lambda\le(3/4)^{2/3}+o(1)$, and $N\le2h\le2a$ gives the asymptotic statement. If $k\ge27$ and $\lambda\ge1$, then $\lambda\le\lambda^{3/2}$ and $\lambda(1-\tfrac34k^{-1/3})<\tfrac34$, so $\lambda<1$: a contradiction. So $N\le2h<2k^{5/3}$ for $k\ge27$. For $2\le k\le26$ the trivial count is sufficient: $N\le\binom k2\le2k^{5/3}$, because $k^{1/3}\le4$.
 ∎

*Check.* The proof is due to Astra (with the constants suppressed). A Claude referee derived it again with the constants above (other family). Writer. The constants are by Claude agents; the notes report read them and made no objection (other family). Program: the identities (b), (c), (d), (e) hold exactly on Singer lifts for $q\le23$ and on the published optimal rulers for $N\le21$ (`claim2.py`); the largest $N$ allowed by (3.1) for $2\le k\le3000$ has $N/k^{5/3}\le1.6426$ (`mark_bound.py`).

**Corollary 3.2.** 
**[PROVED]**
- (i) A Sidon set whose differences contain $[1,N]$ has $k\ge(N/2)^{3/5}$ marks. So $m_N\ge(N/2)^{3/5}$ and $L_N\ge(c_L-o(1))N^{6/5}$ with $c_L:=\bigl(2(3/4)^{2/3}\bigr)^{-6/5}=0.54791\ldots>0.5479$.
- (ii) For every perfect difference set and every $N\ge1$: $R(N)\ge L_N+1$. So $R(N)\ge(0.5479-o(1))N^{6/5}$, with an $o(1)$ that does not depend on the set, and $6/5\le\beta\le2$.
- (iii) If $a_n\le Cn^c$ for all $n$, then $A(x)\ge0.66\thinspace (x/C)^{3/(5c)}$ for all real $x\ge C$.

*Proof.* 
(i) The first part is (3.3). A Sidon set with $k$ elements in an interval of $D+1$ integers has $k\le D^{1/2}+D^{1/4}+1$ (Lindström [Lin]), so its diameter is $D\ge k^2-O(k^{3/2})$; and by Theorem 3.1, $k\ge\bigl((2(3/4)^{2/3}+o(1))^{-1}N\bigr)^{3/5}$, so $k^2\ge(c_L-o(1))N^{6/5}$. (ii) $B:=A\cap[1,R(N)]$ contains both elements of the pair of each $n\le N$, it is Sidon, and its diameter is at most $R(N)-1$. The upper bound for $\beta$ is Theorem 2.3. (iii) Let $z:=(x/C)^{1/c}\ge1$, $N:=\lfloor z\rfloor\ge1$ and $k:=A(x)$. Then $R(N)\le CN^c\le x$, so $A\cap[1,x]$ measures each $d\le N$ exactly once, and $k\ge2$. We show $N+1\le1.97\thinspace k^{5/3}$. Then $z<N+1\le1.97k^{5/3}$ and $k>(z/1.97)^{3/5}>0.66\thinspace z^{3/5}$, because $1.97^{-3/5}=0.6657\ldots$. For $2\le k\le64$ the trivial count gives $N+1\le\binom k2+1$, and the largest value of $(\binom k2+1)k^{-5/3}$ for these $63$ integers is $2017/1024<1.97$, at $k=64$. For $k>64$ let $a=h+k-1=\lambda k^{5/3}$ as in step (h) of Theorem 3.1. There $\lambda^{3/2}<\tfrac34+\tfrac34\lambda k^{-1/3}$ and $k^{-1/3}<\tfrac14$, so $\lambda^{3/2}-\tfrac3{16}\lambda<\tfrac34$. The left side is increasing for $\lambda\ge1/64$, and at $\lambda=0.97$ it is $0.7734>\tfrac34$. So $\lambda<0.97$, and $N+1\le2h+1\le2a<1.94\thinspace k^{5/3}$.
 ∎

*Check.* (i), (ii): other family (the Claude referee of Astra); writer. The decimal constant in (i), (ii) and the proof of (iii) are from the notes report; the writer verified both (program `notes_report_checks.py` for the numbers).

> **Note 1.** The first draft of these notes had the constant $0.548$ in (i) and (ii). That value is rounded up, and a lower bound must be rounded down: the constant of the proof is $0.54791\ldots$. The first draft also replaced the constant $0.66$ of the source report in (iii) by $0.43$, with the reason that $0.66$ needs $(x/C)^{1/c}$ to be an integer. That reason was wrong: with the simple estimate $A(x)\ge(N/2)^{3/5}$ even an integer argument gives only $2^{-3/5}=0.6597\ldots<0.66$, and with the sharper estimate above $0.66$ holds for every real $x\ge C$. Both corrections are from the notes report. The exponents are not affected.

**Remark 3.3 (scope and the earlier source).** 
(1) The bound is asymptotic. (3.1) is better than the trivial $k\ge\sqrt{2N}$ only for $N$ of a few hundred and more, and $\binom k2$ is better than the linear bound $L_N\ge(2-o(1))N$ only for $N$ above about $2\cdot10^4$. It gives nothing for the published exact values ($N\le60$).

(2) The mark count cannot give more than $N^{4/3}$ for $L_N$: there are rulers with $O(N^{2/3})$ marks that measure $[1,N]$. Proposition 8.6 with $m=N^{2/3}$ gives such a ruler with at most $73N^{2/3}$ marks for $N\ge3$ (**[PROVED]** there). So $(N/2)^{3/5}\le m_N\le73N^{2/3}$.

(3) **[CITED]** *Theorem 3.1 is not ours: the same theorem, with a larger constant, is earlier.* It is in a note of another project: the page “Consecutive uniquely represented differences” of the wiki `erdosproblems.ai` (`research/small_maximal_sidon_attack/consecutive_differences`, proof page `L239_consecutive_unique_differences`), written in the context of Erdős problem 156. Its statement: if $B\subset\mathbb{Z}$ has $m\ge2$ elements and every $1\le d\le L$ has exactly one representation, then $L\le(3+2\sqrt2)\thinspace m^{5/3}-2m+2$. The page says that uniqueness above $L$ is not needed. Its attribution line is “author-recorded by Plasma AI”, with “no independent review or novelty determination”. Its date is 2026: the page has the time 2026-10-15, and the proof is in a public commit of 2026-10-19 of the repository of that project (a Claude referee of this project opened the pages and the commit; the writer did not open them again). These notes are of 2026-11-29. The hypothesis and the exponent are the same as in Theorem 3.1, and the proof there uses the same two identities (b), (c) and an average over translates. So Theorem 3.1 is that theorem; what we add is the constant: the summation (f) gives $1.651$ in the place of $3+2\sqrt2=5.83$. The application to $R(N)$ and $L_N$ (Corollary 3.2(ii)) is not on those pages; we found no earlier statement of it. A classical source for the mark bound may exist; four searches did not find one.

**Proposition 3.4 (the two-point relaxation stops at $3/5$).** 
**[PROVED]** For every large integer $k$ and every integer $1\le N\le0.08\thinspace k^{5/3}$ there is an even function $r:\mathbb{Z}\to\mathbb R$ with support in $[-21k^2,21k^2]$ and

```math
\begin{gathered}
r(0)=k,\qquad r(d)=1\ (1\le\lvert d\rvert\le N),\qquad0\le r(d)\le1\ (d\ne0),\\
\sum_dr(d)=k^2,\qquad\widehat r(\theta)\ge0\ \text{for all }\theta .
\end{gathered}
```

<!-- end -->
The function $r_B$ of a Sidon set $B$ with $k$ marks that measures $[1,N]$ has these properties, and the proof of Theorem 3.1 uses no other property of $r_B$. So an argument that uses only the constraints of this list cannot prove $k\gg N^{3/5+\delta}$. The relaxed profile has its support in an interval of width $O(k^2)$; so the list also does not give a larger exponent for the diameter than the one of Corollary 3.2. This is a statement about this real relaxation. The function $r_B$ of a set satisfies more: its values are integers, it is equal to $1_B*1_{-B}$, and there are further inequalities between its values. These are not in the relaxation.

*Proof.* 
For an integer $L\ge1$ let $w_L(x):=(1-\lvert x\rvert/L)_+$ on $\mathbb{Z}$ and $a_L(d):=\langle w_L,\tau_dw_L\rangle/\lVert w_L\rVert_2^2$. Then $a_L$ is even, $0\le a_L\le1=a_L(0)$, its support is in $[-2L,2L]$, and $\widehat{a_L}=\lvert\widehat{w_L}\rvert^2/\lVert w_L\rVert_2^2\ge0$. We have $\sum_xw_L(x)=L$ and $\sum_xw_L(x)^2=(2L^2+1)/(3L)$, so $\sum_da_L(d)=3L^3/(2L^2+1)$. The function $w_L-\tau_1w_L$ has the values $\pm1/L$ at $2L$ points, so $\lVert w_L-\tau_1w_L\rVert_2^2=2/L$ and, by telescoping,

```math
1-a_L(d)=\frac{\lVert w_L-\tau_dw_L\rVert_2^2}{2\lVert w_L\rVert_2^2}\le\frac{d^2\cdot2/L}{2(2L^2+1)/(3L)}\le\frac{3d^2}{2L^2}.
```

Define $r_L(0):=k$, $r_L(d):=1$ for $1\le\lvert d\rvert\le N$, $r_L(d):=a_L(d)$ otherwise. Then $r_L=a_L+(k-1)\delta_0+e$ with $e(d)=1-a_L(d)$ for $1\le\lvert d\rvert\le N$ and $e=0$ elsewhere, and $\lVert e\rVert_1\le2\cdot\tfrac{3}{2L^2}\sum_{d\le N}d^2\le3N^3/L^2$. So $\widehat{r_L}(\theta)\ge0+(k-1)-\lVert e\rVert_1\ge0$ if $3N^3\le(k-1)L^2$. For $L\ge k^2/11$ and $N\le0.08k^{5/3}$ this holds with room: $3N^3/L^2\le0.19\thinspace k\le(k-1)/2$ for $k\ge2$.

Take $L_1:=\lfloor k^2/10\rfloor$ and $L_2:=10k^2$. The mass of $r_L$ is $3L^3/(2L^2+1)+(k-1)+\lVert e\rVert_1$. For $L_1$ it is at most $0.15k^2+1.5k<k^2$; for $L_2$ it is at least $14k^2>k^2$ ($k$ large). A convex combination $r:=tr_{L_1}+(1-t)r_{L_2}$ has mass exactly $k^2$ and keeps all the other properties.
 ∎

*Check.* The statement and the proof are due to Astra. Check: writer (other family for the argument). The explicit constants ($0.08$, $21$, the two widths) were written out by the writer and have no proof check by a referee. A numerical test of the constants at three sizes is not a proof check; program (`relaxation_profile.py`: for $k=30,100,300$ and $N=\lfloor0.08k^{5/3}\rfloor$ the numbers $\lVert e\rVert_1$ and the two masses are computed with exact rational numbers; all conditions hold).

**Remark 3.5 (a relaxation for $\alpha$; two different random sets).** 
**[REPORTED]** Astra gave a negative result of the same kind for the exponent $\alpha$. The proofs are in an internal report and are not included here. A Claude referee derived them again (other family). There are two statements, about two different random sets.

(1) *The linear program.* Let $g$ be a non-decreasing envelope and $H\ge g(N)$. The variables are: an occupancy $v_z\in[0,1]$ for each height $z\le H$; a mass $e_{z,d}\ge0$ for a pair with top $z$ and difference $d\le N$, with $e_{z,d}\le\min(v_z,v_{z-d})$, and $e_{z,d}=0$ if $z>g(d)$; for each window $W$ of at most $N+1$ consecutive integers a probability distribution $(p_{W,m})_{m\ge0}$ for its number of marks. The constraints are: the mean of $p_{W,\cdot}$ is $\sum_{z\in W}v_z$; the mean of $\binom m2$ under $p_{W,\cdot}$ is the sum of the $e_{z,d}$ with $z$ and $z-d$ in $W$; $p_{W,m}=0$ if $\binom m2$ is larger than the number of positive differences in $W$; and one unit of budget for every distance, $\sum_ze_{z,d}\le1$. The objective is $\sum_{d\le N}\sum_ze_{z,d}$; it is at most $N$. Reported: for $g(d)=Cd^2(1+\log2d)^3$ the optimum is $N$, for every $N$. The witness is the vector of the expectations of one random set, for all $N$ together. That set is built from rows of the kind of Lemma 6.6 in dyadic stages, and the row of $d$ is kept with the probability $p_d=1-\mu_d\in(\tfrac12,1]$, where $\mu_d$ is the expected number of earlier pairs with difference $d$. So the expected number of pairs with difference $d$ is exactly one, for every $d$. In a realization a difference can be absent, and a difference can occur twice.

(2) *A near miss.* Keep all rows ($p_d=1$). Reported: then every $d$ is a difference in every realization, every pair with difference $d$ has its top below $Cd^2\log^3(2d)$, and almost surely the set of the $d$ with exactly one pair has density one. This second set does not satisfy the budgets of the linear program, because the expected number of pairs is larger than one where incidental pairs occur. It is not a Sidon set.

The two sets must be kept apart. The first draft of these notes described one set with both properties. That is not possible: an integer number of pairs that is at least one almost surely and has expectation one is equal to one almost surely, and then the set is a PDS. (This error was found by the notes report.)

So this linear program cannot prove a lower bound for $a_d$ above $d^2\log^3d$. This is a statement on a method. It is no evidence for $\alpha=2$.

## 4. Capacity of separated rulers

By Proposition 5.1 below, the part of a PDS above $R(N)$ is $N$-separated. So a block of a late stage is a separated ruler. The question of this section: how long an interval of differences $[s,T)$ can an $s$-separated Sidon set with a given number of marks measure?

**Definition 4.1.** 
$T_M(s)$ is the largest $T$ such that some $s$-separated Sidon set with at most $M$ marks has $[s,T)\subset\mathcal{D}(B)$. There is no condition on the span. $T(s):=T_{2s}(s)$.

**Lemma 4.2 (components).** 
**[PROVED]** There is an $s$-separated Sidon set with at most $M$ marks that measures $[s,T)$ if and only if there are finite $s$-separated Sidon sets $G_1,\dots,G_c$ with all adjacent gaps in $[s,T-1]$, with pairwise disjoint sets $\mathcal{D}(G_i)$, with $\sum_i\lvert G_i\rvert\le M$ and $[s,T)\subset\bigcup_i\mathcal{D}(G_i)$.

*Proof.* 
($\Rightarrow$) Cut the set at every adjacent gap $\ge T$. A difference across a cut is $\ge T$, so every target is inside one component. Disjointness is the Sidon property. ($\Leftarrow$) Translate every $G_i$ so that its minimum is $0$. Keep $G_1$, and place $G_2,G_3,\dots$ in turn: the minimum of the new component is larger than the maximum of the set so far plus the largest of the three numbers $T$, the span of the set so far, and the largest diameter of any component. Then the smallest cross difference of the new component is larger than $T$, larger than every earlier difference and larger than every component diameter. Two equal new cross differences $g-u=g'-u'$ give $g-g'=u-u'$. If this is not $0$, then $\lvert u-u'\rvert$ is a difference inside an older component, which is excluded by disjointness, or an older cross difference, which is larger than the diameter of the new component.
 ∎

So the search space is finite: a component with $r$ marks has diameter at most $(r-1)(T-1)$. Check of the lemma: found independently by Astra and by a Claude agent; a Claude referee derived it again; writer. The notes report found that the translation rule of the first draft did not give the stated property; the rule above is the repair.

### 4.1 Exact values

**[COMPUTED]** Exhaustive search over gap sequences (gaps in $[s,T-1]$, or a cut), with no span cap. “Infeasible” means that the search ended without a witness.

<!-- tex-cols: |r|r|r|r|l|r| -->
| $s$ | $T(s)$ | $(T-s)/s$ | $5s-2$ | witness (marks) | nodes for “$T+1$ infeasible” |
|---|---|---|---|---|---|
| 3 | 12 | 3.00 | 13 | 0 5 8 14 18 25 | 3513 |
| 4 | 18 | 3.50 | 18 | 0 6 14 23 27 34 39 49 | 334264 |
| 5 | 23 | 3.60 | 23 | 0 10 16 21 28 36 45 58 77 91 | 31441140 |
| 6 | 28 | 3.67 | 28 | 0 12 20 30 39 46 52 63 77 100 121 136 | 3530269239 |

Two independent programs gave these values (the program `capfree.c` of a Claude referee, in `notes/programs/`, and the search program of a Claude agent, not included); for $s=3,4$ a third brute-force program without pruning agrees. Both programs are by agents of one model family. Further data of the agent (its program and its witnesses are not included): $T(7)\ge32$ (the search for $33$ was stopped), $T(8)\ge38=5s-2$ (annealing), $T(s)\ge4.4s$ for $9\le s\le11$. Other budgets, exact: $T_{\lceil1.5s\rceil}(s)=9,11,16,18$ ($s=3,4,5,6$), $T_{2s-1}(s)=14,20,24$ ($s=4,5,6$) and $T_{2s+1}(s)=23,28$ ($s=4,5$). The notes report (other family) enumerated the four witnesses of the table again: all positive differences are distinct, and the first missing difference from $s$ is $12,18,23,28$. It did not run the large search again.

**The candidate law $T(s)=5s-2$ is data, not a theorem**: it holds for $s=4,5,6$, fails at $s=3$, and has a matching lower bound at $s=8$. Four exact values cannot distinguish a bounded ratio $T/s$ from $s^{0.1}$ or from $\log\log s$. They exclude, at these sizes, a growth like $s\log s$ or $s^{4/3}$ with a constant fitted at $s=4$ ($T(6)/T(4)=1.556$; predicted $1.94$ and $1.72$).

### 4.2 For at most $(2-\varepsilon)s$ marks the ratio $T/s$ is bounded

**Theorem 4.3 (Fejér-kernel inequality).** 
**[PROVED]** Let $B$ be an $s$-separated Sidon set with $M$ marks, let $U>s$ be an integer, and let all integers of $[s,U)$ except $h$ of them be in $\mathcal{D}(B)$. Then

```math
M+2h\ \ge\ 1+2\sum_{d=1}^{s-1}\Bigl(1-\frac dU\Bigr)\cos\frac{2\pi d}{U}\ \ge\ 2s-1-\frac{s(s-1)}{U}-\frac{2\pi^2}{3}\,\frac{s(s-1)(2s-1)}{U^2}.
```

*Proof.* 
Let $\varphi(d):=(1-\lvert d\rvert/U)_+\cos(2\pi d/U)$ for $d\in\mathbb{Z}$. The function $(1-\lvert d\rvert/U)_+$ has the Fourier transform $F_U(\theta)=\frac1U\bigl(\frac{\sin\pi U\theta}{\sin\pi\theta}\bigr)^2\ge0$ (Fejér kernel). So $\widehat\varphi(\theta)=\tfrac12\bigl(F_U(\theta-1/U)+F_U(\theta+1/U)\bigr)\ge0$, and $\varphi$ is positive definite:

```math
0\le\sum_{x,y\in B}\varphi(x-y)=M+2\sum_{d\ge1}r(d)\varphi(d),
```

where $r(d)\in\lbrace 0,1\rbrace $ is the number of pairs of $B$ with difference $d$. Here $r(d)=0$ for $d<s$, $\varphi(d)=0$ for $d\ge U$, and $r(d)=1$ on $[s,U)$ except at the $h$ holes; each hole changes the sum by at most $\lvert\varphi\rvert\le1$. So $0\le M+2h+2\sum_{d=s}^{U-1}\varphi(d)$. Because $F_U(\pm1/U)=0$, we have $1+2\sum_{d=1}^{U-1}\varphi(d)=\widehat\varphi(0)=0$. So $2\sum_{d=s}^{U-1}\varphi(d)=-1-2\sum_{d=1}^{s-1}\varphi(d)$. This is the first inequality. For the second use $\cos x\ge1-x^2/2$ and $(1-u)(1-v)\ge1-u-v$ for $u,v\ge0$.
 ∎

**Corollary 4.4.** 
**[PROVED]** (i) Let $c<2$ and $M\le cs$. If $[s,Ks)\subset\mathcal{D}(B)$, then $2-c\le\frac1K+\frac{4\pi^2}{3K^2}+\frac1s$. So $T_{cs}(s)\le K(c)\thinspace s$ for all large $s$, where $K(c)$ can be any number larger than the positive root $\bigl(1+\sqrt{1+16\pi^2(2-c)/3}\bigr)/(2(2-c))$ of $2-c=\frac1K+\frac{4\pi^2}{3K^2}$: $K(1.5)=6.3$, $K(1.75)=9.6$, $K(1.9)=17.6$ are admissible. This sufficient bound is of the order $1/(2-c)$ for $c\to2$. The statement is for a fixed $c<2$; it is not a uniform bound for $2s-1$ marks.

(ii) A block that measures $K$ full shells, $[s,Ks)\subset\mathcal{D}(B)$, has at least $\bigl(2-\frac1K-\frac{13.2}{K^2}\bigr)s-1$ marks; with $h$ holes, $2h$ fewer.

*Proof.* 
Theorem 4.3 with $U=Ks$ and $h=0$, divided by $s$; $4\pi^2/3<13.2$.
 ∎

The constant $2$ in “at most $2s$ marks” is the threshold of this kernel method: every positive definite $\varphi$ with $\varphi(0)=1$ has $\sum_d\varphi(d)\ge0$ and $\lvert\varphi\rvert\le1$, so a test of this kind cannot give more than $M\ge2s-1$. This is a statement about the method. No change of the true growth of the capacity at the constant $2$ is proved.

*Check.* Theorem and corollary are by a Claude agent. Check: writer (same family); the notes report derived the theorem and the corollary again, with the three roots $6.23$, $9.53$, $17.51$ (other family). The Claude referee of Astra obtained the conclusion (i) independently with another kernel (from (4.1) below: $T\le(4+o(1))s/\sqrt{\varepsilon}$ for $(2-\varepsilon)s$ marks). Program: `lpbound.py` evaluates the bound; it is above the exact values in all cases ($1.5s$ marks: exact $T=11,16,18$ for $s=4,5,6$; bound $28,44,38$).

### 4.3 At $2s$ marks: the exponent $7/5$

**Theorem 4.5.** 
**[PROVED]** Let $B\subset\mathbb{Z}$ have $k$ elements, with $r_B(d)=0$ for $1\le d<s$ and $r_B(d)=1$ for $s\le d<T$. Nothing is assumed about the span or the differences $\ge T$. Let $w\ge0$ be a function on $\mathbb{Z}$ with finite support, $W:=\sum_xw(x)$, $K(t):=\sum_xw(x)w(x+t)$ with support in $[-\rho,\rho]$, and let $d$ be an integer with $d-\rho\ge s$ and $d+\rho\le T-1$. Put

```math
\Delta:=(k-2s+1)K(0)+2\sum_{t=1}^{s-1}\bigl(K(0)-K(t)\bigr),\qquad M^*:=\max_{\delta\in\mathbb{Z}}\sum_{j\in\mathbb{Z}}K(\delta-jd).
```

Then

```math
\Delta\ge0, \tag{4.1}
```

```math
k^2M^*\ \ge\ \sum_{j\in\mathbb{Z}}\max\bigl(0,\,W^2+\Delta(1-j^2)\bigr)\ \ge\ \tfrac43W^3\Delta^{-1/2}-W^2\quad(\Delta>0). \tag{4.2}
```

*Proof.* 
Let $F:=1_B*w$ and $C_j:=\sum_xF(x)F(x+jd)=\sum_er_B(e)K(e-jd)$.

(a) $C_1=W^2$: $K(e-d)\ne0$ needs $e\in[d-\rho,d+\rho]\subset[s,T)$, where $r_B=1$; and $\sum_tK(t)=W^2$.

(b) $C_0=kK(0)+2\sum_{e=s}^{\rho}K(e)$, because $r_B=0$ on $[1,s)$ and $r_B=1$ on $[s,\rho]$. With $W^2=K(0)+2\sum_{t\ge1}K(t)$ this is $C_0=kK(0)+W^2-K(0)-2\sum_{t=1}^{s-1}K(t)$. So $C_0-C_1=(k-1)K(0)-2\sum_{t=1}^{s-1}K(t)=\Delta$. (4.1) is $C_0\ge C_1$ (Cauchy–Schwarz).

(c) As in Theorem 3.1(e): $C_j\ge C_0-j^2\Delta=W^2+\Delta(1-j^2)$. Also $C_j\ge0$.

(d) $\sum_jC_j=\sum_er_B(e)\sum_jK(e-jd)\le M^*k^2$. With (c) this is the first part of (4.2). For the second part use the estimate of Theorem 3.1(g) with $a=W^2+\Delta$, $b=\Delta$: the sum is at least $\tfrac43a^{3/2}b^{-1/2}-a$. This expression is non-decreasing in $a$ for $a\ge b/4$. So it is at least its value at $a=W^2$ if $W^2\ge\Delta/4$; and if $W^2<\Delta/4$ the right side of (4.2) is negative.
 ∎

**Corollary 4.6.** 
**[PROVED]** Let $B$ be an $s$-separated Sidon set with $k$ marks and $[s,T)\subset\mathcal{D}(B)$.
- (i) If $k\le2s+o(s^{1/5})$, then $T\le(c_0+o(1))\thinspace s^{7/5}$ with $c_0=2(256/3)^{1/5}\approx4.867$ (more exactly $4.86691\ldots$). In particular $T(s)\le(4.87+o(1))s^{7/5}$.
- (ii) If $k\le2s+e$ with $0\le e\le s$, then $T\ll s^{7/5}+s^{4/3}(e+1)^{1/3}$. So $T\ll s^{7/5}$ for $k\le2s+O(s^{1/5})$.
- (iii) If $k\le Ks$ with a fixed $K>2$, then $T\ll_Ks^{5/3}$.

*Proof.* 
*The tent.* Let $m\ge1$, and $u(x):=\min(x,2m-x)$ for $0\le x\le2m$, $u(x):=0$ otherwise. Then $W=m^2$, $K(0)=\sum u^2=m(2m^2+1)/3$ and $\rho=2m-2$. The function $u-\tau_1u$ has the values $\pm1$ at exactly $2m$ points, so $K(0)-K(t)=\tfrac12\lVert u-\tau_tu\rVert_2^2\le t^2m$. Hence, for $k\le2s+e$,

```math
\Delta\le(e+1)K(0)+2m\sum_{t=1}^{s-1}t^2\le\frac m3\bigl((e+1)(2m^2+1)+2s^3\bigr). \tag{4.3}
```

This is the place where the budget $2s$ enters: the term $(k-2s+1)K(0)$ is at most $(e+1)K(0)$.

*The parameters.* Let $s\ge2$, $m:=\lfloor(T-s+3)/4\rfloor$ and $d:=s+2m-2$. Then $d-\rho=s$ and $d+\rho=s+4m-4\le T-1$. Because $d>\rho$, at most two translates of $K$ meet a point, so $M^*\le2K(0)\le2m^3$. More exactly $M^*\le\tfrac23m^3+8m^2$: for an integer $t$ the sum $K(t)$ and the integral $m^3\beta(t/m)$ of the continuous tent differ by at most the total variation $4m^2$ of the integrand, where $\beta(y)=\tfrac23-y^2+\tfrac12y^3$ on $[0,1]$, $\beta(y)=\tfrac16(2-y)^3$ on $[1,2]$, $\beta=0$ on $[2,\infty)$ and $\beta$ is even. $\beta$ is non-increasing on $[0,\infty)$, and $\beta(y)+\beta(2-y)=\tfrac23-y^2+\tfrac23y^3\le\tfrac23$ on $[0,1]$. Because $d\ge2m$, this gives $K(\delta)+K(d-\delta)\le\tfrac23m^3+8m^2$.

(i) If $[s,T)$ is measured, so is $[s,T')$ for $T'\le T$. So it is sufficient to get a contradiction from $T=\lceil cs^{7/5}\rceil$ with a fixed $c>c_0$ and large $s$. Then $m\sim(c/4)s^{7/5}$, $m^2=o(s^3)$ and $(e+1)m^2=o(s^3)$. By (4.3), $\Delta\le(\tfrac23+o(1))ms^3$. In (4.2), $W^2=m^4$ is of lower order than $W^3\Delta^{-1/2}$. So

```math
4s^2\cdot\tfrac23m^3\,(1+o(1))\ \ge\ \tfrac43\,m^6\,\bigl(\tfrac23ms^3\bigr)^{-1/2}(1-o(1)),
```

that is $m^{5/2}\le(2\sqrt{2/3}+o(1))\thinspace s^{7/2}$ and $c/4\le(2\sqrt{2/3})^{2/5}=c_0/4$: a contradiction.

(ii) We can assume $T\ge8s$, so $m\ge T/8$. With $k\le3s$, $M^*\le2m^3$ and $\Delta\le(e+1)m^3+ms^3$, (4.2) gives $18s^2m^3+m^4\ge\tfrac43m^6\Delta^{-1/2}$. If $m\le18s^2$, then $\Delta\ge m^6/(729s^4)$, so $m^3\le1458(e+1)s^4$ or $m^5\le1458s^7$. If $m>18s^2$, then $\Delta\ge\tfrac49m^4$, so $m\le4.5(e+1)$ or $m^3\le4.5s^3$; both are false for $e\le s$.

(iii) The same computation with $k^2\le K^2s^2$ and $\Delta\le Ksm^3+ms^3$ gives $m^3\ll_Ks^5$.
 ∎

*Check.* The inequality and the exponent $7/5$ are due to Astra (with the tent on $[0,\lfloor T/4\rfloor]$ and $d=2h$; constant $9.74$). A Claude referee derived the proof again, wrote the form (4.1), (4.2), the wider tent (constant $4.87$) and the statements (ii), (iii) (other family). Writer. The discretization of the wide tent (the bound $M^*\le\tfrac23m^3+8m^2$) was written out by the writer; the notes report derived $M^*\le\tfrac23m^3+O(m^2)$ and the constant $4.8669\ldots$ again (other family). Program: `claim3.py` checks the identities (a), (b) and the inequalities (c), (d) on the witnesses of $T(3),T(4),T(5)$ and evaluates (4.1), (4.2) with exact integers; the largest $T$ that is not excluded is $23,38,53,68,106,144$ for $s=3,4,5,6,8,10$ (true values $12,18,23,28$ for $s\le6$). The bound is far from the data.

> **Note 2.** The task description of this note gave the statement “$T\le(4.87+o(1))s^{7/5}$ for at most $2s+O(s^{1/5})$ marks”. The proof gives the constant $4.87$ for $2s+o(s^{1/5})$ marks, and $O(s^{7/5})$ with a larger constant for $2s+O(s^{1/5})$ marks. Corollary 4.6 states the two cases separately. The notes report confirms this reading: in (4.3) the two terms $(e+1)m^3$ and $ms^3$ have a ratio of the order $(e+1)s^{-1/5}$, so $e=o(s^{1/5})$ makes the first term negligible and $e=O(s^{1/5})$ does not. No counterexample at the larger budget is claimed.

**Remark 4.7 (what the capacity results mean).** 
(1) **[PROVED]** The proved upper bounds for $T_M(s)/s$ depend on the constant in the mark budget: bounded for $M\le(2-\varepsilon)s$ with a fixed $\varepsilon>0$; at most $O(s^{2/5})$ for $M=2s$; at most $O(s^{2/3})$ for $M=Ks$. The constant $2$ is critical for the kernel method of Theorem 4.3. It is not proved that the true growth of the capacity changes at $2$.

(2) **[HEURISTIC]** At $2s$ marks the data show no growth of $T(s)/s$. A proof of boundedness exists only for at most $(2-\varepsilon)s$ marks.

(3) **[COMPUTED]** A Claude agent built, for $M=\mu s$ marks with $\mu\le32$ and $s=10,20,40$, separated Sidon sets with reach $T\ge0.07\mu^2s$ (a Bose–Chowla set, deletion of one endpoint of each short pair, far pairs for the holes; every set was tested). These sets have a very large span and ignore old differences, so they give no bound for $a_n$. The program is not included.

(4) The theorems use no information about old differences. They are upper bounds for the best case. A small capacity closes an architecture; a large capacity does not open it, because a block of a PDS must also avoid all differences of the earlier blocks.

## 5. The architecture barrier and the density dictionary

This section separates theorems from heuristics in the statement “an exponent below $3$ needs a new dense Sidon sequence”. Section 16.2 has the exact form of that statement: it holds for the PDS with $A(R(N))=N^{1+o(1)}$, and one direction fails with a linear lower bound only. The propositions are from an internal assessment by Claude agents. The corrections are from the outside referee report (an OpenAI model), from Astra and from the Claude referee of Astra.

### 5.1 Separation and the Shell lemma

**Proposition 5.1 (separation form).** 
**[PROVED]** Let $g$ be non-decreasing. For a PDS $A$: $a_n\le g(n)$ for all $n$ if and only if every pair $y<z$ of $A$ has $z\le g(z-y)$. In particular the elements of $A$ above $R(N)$ have distance greater than $N$ from each other and from all smaller elements.

*Proof.* 
$(z,y)$ is the unique pair of $n=z-y$, so $z=a_n$. If $z>R(N)$ and $z-y\le N$, then $z=a_{z-y}\le R(N)$, a contradiction.
 ∎

The idea is in the forum thread of the problem [Forum]. Check: the outside referee (“correct and fundamental”); Astra used it without objection.

**Lemma 5.2 (Shell lemma).** 
**[PROVED]** Let $[1,N]\subset\mathcal{D}(A)$, let $B$ be a non-empty Sidon set with $\mathcal{D}(B)\cap\mathcal{D}(A)=\emptyset$, and let $B$ measure $m$ integers of $(N,2N]$. Then $\lvert B\rvert\ge m+1$.

*Proof.* 
All gaps of $B$ are larger than $N$. A difference over two or more gaps is larger than $2N$. So the $m$ targets are $m$ distinct adjacent gaps.
 ∎

From the second deep-research document. Check: the outside referee; a Claude agent; writer.

### 5.2 Many late labels give a dense Sidon sequence

For a PDS $A$ let $\mathrm{late}(N):=\#\lbrace n\in(N,2N]:a_n>R(N)\rbrace $. These are the differences of the shell that are not by-products of the elements below $R(N)$.

**Proposition 5.3.** 
**[PROVED]** (a) $\lvert A\cap(R(N),R(2N)]\rvert\ge\mathrm{late}(N)-4\sqrt N$ for $N\ge16$.

(b) If $a_n\le Cn^c$ for all $n$ and $\mathrm{late}(N)\ge\delta N$ for all large powers of two $N$, then $A(x)\ge(\delta/8)(x/C)^{1/c}$ for all large $x$.

*Proof.* 
(a) By Proposition 5.1 the elements above $R(N)$ have distance $>N$ from all other elements. The top $z$ of a late pair has $R(N)<z\le R(2N)$. If $z>R(N)+2N$, the partners of $z$ for differences in $(N,2N]$ lie in $[z-2N,z-N)$, above $R(N)$, in an interval of $N$ integers; so there is at most one. At most $2$ elements lie in $(R(N),R(N)+2N]$, and each has at most $\sqrt N+N^{1/4}+1\le2\sqrt N$ partners in an interval of $N$ integers [Lin].

(b) For a large power of two $N$: $A(C(2N)^c)\ge A(R(2N))\ge\delta N-4\sqrt N\ge\delta N/2$. For a large $x$ take the power of two $N$ with $C(2N)^c\le x<C(4N)^c$. Then $N>\tfrac14(x/C)^{1/c}$ and $A(x)\ge\delta N/2>(\delta/8)(x/C)^{1/c}$.
 ∎

The hypothesis of (b), $\mathrm{late}(N)\ge\delta N$, is a property of the set $A$. The first version of these notes called it an “architecture” and spoke of stages and blocks. Those words describe a presentation of a set, and every PDS has a presentation in stages (Section 16); so they define no class of sets. What is proved is the statement about $\mathrm{late}(N)$. Constructions that put a new pair, or a new row, for each missing label of a shell far above the earlier elements (the greedy construction, the construction of this repository, the block of Lemma 2.1) are made in this way; the lower bound $\mathrm{late}(N)\ge\delta N$ in every shell is not proved here for any of them.

**Corollary 5.4 (three regimes).** 
Let $A$ be a PDS. We use the theorem of Erdős [HR]: there is a constant $K_0$ such that $A(x)\le K_0\sqrt{x/\log x}$ for infinitely many $x$. (By its abstract, [OB] has this with an explicit constant.)
- (i) **[PROVED]** If $A(R(N))\ge\delta N$ for all large $N$, then $R(N+1)\ge(\delta/K_0)^2N^2\log N$ for infinitely many $N$. So a uniform bound $a_n\le Cn^2$ is impossible for a PDS with $A(R(N))\ge\delta N$ for all large $N$.
- (ii) **[PROVED]** If only $A(R(N))\ge N^{1-o(1)}$, and $\limsup\log a_n/\log n=c$, then $A(x)\ge x^{1/c-o(1)}$ for all large $x$. For $c=2$ this is $A(x)\ge x^{1/2-o(1)}$. The theorem of Erdős does not exclude this. It would be much more than the present record $A(x)=x^{\sqrt2-1+o(1)}$ of Ruzsa [Ruz98] and Cilleruelo [Cil].
- (iii) **[PROVED]** A PDS with $\mathrm{late}(N)\ge\delta N$ for all large powers of two $N$, with $a_n\le Cn^c$ and $c<1+\sqrt2$ gives an infinite Sidon set with $A(x)\gg x^{1/c}$ and $1/c>\sqrt2-1$. This is a research barrier. It is not a theorem that such a set does not exist.

*Proof.* 
(i) Take $x$ with $A(x)\le K_0\sqrt{x/\log x}$ and $N$ with $R(N)\le x<R(N+1)$. Then $\delta N\le A(R(N))\le A(x)\le K_0\sqrt{R(N+1)/\log N}$, because $x/\log x$ is increasing and $R(N+1)\ge N$. (ii) Let $\varepsilon>0$. Then $R(N)\le N^{c+\varepsilon}$ for large $N$. Put $N:=\lfloor x^{1/(c+\varepsilon)}\rfloor$. Then $R(N)\le x$ and $A(x)\ge A(R(N))\ge N^{1-o(1)}=x^{1/(c+\varepsilon)-o(1)}$. (iii) Proposition 5.3(b).
 ∎

*Check.* (i) and (iii): the outside referee and Astra (other family). (ii) is a correction of the outside referee; writer.

**What is not a theorem.** None of these statements says $\alpha>2$, and none says $\alpha=3$. The internal assessment said that “$c=2$ is impossible” for these sets; the outside referee corrected this: impossible is the uniform bound $O(n^2)$, not the exponent $2$. A PDS with $A(R(N))\le N^{1-\delta}$ for infinitely many $N$ (the *by-product regime*: one block measures many later shells by its sums of several gaps) is not covered by Proposition 5.3. No object of that kind is known. The capacity results of Section 4 limit it: a block with at most $2s$ marks measures at most $[s,O(s^{7/5}))$.

### 5.3 The dictionary

<!-- tex-cols: |p{0.36\textwidth}|p{0.34\textwidth}|p{0.20\textwidth}| -->
| Hypothesis on the PDS $A$ | Conclusion on $A(x)$ | Status |
|---|---|---|
| $a_n\le Cn^c$ for all $n$ | $A(x)\ge0.66(x/C)^{3/(5c)}$ for $x\ge C$ | PROVED (Cor. 3.2) |
| $a_n\le Cn^c$ for all $n$, $c\ge2$, $C\ge1$ | for every $N\ge2$ there is a power of two $x$ with $N/(9J)\le x\le2C(2N)^c$ and $A(x)\ge(x/4C)^{1/c}/(3J)$, where $J=c\log_2(2N)+\log_2C+2$ | REPORTED (internal assessment; checked by the outside referee) |
| $a_n\le Cn^c$ for all $n$, $c<3$ | $A(x)=O(x^{1/3})$ for all $x$ is impossible | PROVED (Prop. 8.9) |
| $a_n\le Cn^c$, and $\mathrm{late}(N)\ge\delta N$ for the large powers of two | $A(x)\ge(\delta/8)(x/C)^{1/c}$, all large $x$ | PROVED (Prop. 5.3) |
| exponent $c$, and $A(R(N))\ge N^{1-o(1)}$ | $A(x)\ge x^{1/c-o(1)}$, all large $x$ | PROVED (Cor. 5.4) |
| $a_n\le Cn^c$ for all $n$, nothing else | $A(x)\ge x^{1/c-o(1)}$ for all $x$? | false for every $c>6$ (Thm. 10.7); OPEN for $c\le6$ |
| $N_j=2^j$; the points added up to stage $j$ number $\ge\delta N_j$ and lie below $E_j\le CN_j^3/\Lambda(N_j)$ | $A(x)\ge c_1(x\Lambda(x^{1/3}))^{1/3}$ | PROVED (Prop. 5.5) |
| a dense block-built Sidon sequence | a PDS with a better envelope | not a theorem; see Question 7 |
| $a_n\le Cn^c$; $A(x)=x^{\gamma+o(1)}$ (“regular”); $\lvert A\cap[z-D,z)\rvert\le\kappa DA(z)/z$ for all $z\in A$, $D\ge1$ (“no clusters”) | $\gamma=1/2$ | REPORTED (internal assessment; checked by the outside referee) |
| dense Sidon core of exponent $\gamma$ plus inserted pairs (for representation functions that are at least $2$ on long intervals, see [MW]; abstract read only) | exponent $\max(3,1/(1-2\gamma))$ or $\max(3,2/(1-\gamma))$ for $a_n$ | HEURISTIC; both are budgets of one strategy |

**Proposition 5.5 (the public bound sits at the density of Ajtai, Komlós and Szemerédi).** 
**[PROVED]** Let $N_j=2^j$. Suppose that the points added up to stage $j$ number at least $\delta N_j$ and lie below $E_j$, and that $E_j\le CN_j^3/\Lambda(N_j)$ with a positive non-decreasing function $\Lambda$ on $[1,\infty)$. Then there is $c_1>0$ with $A(x)\ge c_1\bigl(x\thinspace \Lambda(x^{1/3})\bigr)^{1/3}$ for all large $x$. No regularity of $\Lambda$ and no monotonicity of $E_j$ is necessary.

*Proof.* 
$A(E_j)\ge\delta2^j$, so $E_j\to\infty$. For large $x$ let $j$ be the largest index with $E_j\le x$, and $n:=2^{j+1}$. Then $A(x)\ge\delta n/2$ and $x<E_{j+1}\le Cn^3/\Lambda(n)$. If $\Lambda$ is unbounded, then $\Lambda(n)\ge C$ for large $n$, so $x<n^3$, $\Lambda(x^{1/3})\le\Lambda(n)$ and $x\Lambda(x^{1/3})<Cn^3$; hence $A(x)\ge(\delta/2)(x\Lambda(x^{1/3})/C)^{1/3}$. If $\Lambda\le\Lambda_{\max}$, then $x<Cn^3/\Lambda(1)$ and $x\Lambda(x^{1/3})<C\Lambda_{\max}n^3/\Lambda(1)$.
 ∎

*History and check.* The first form (internal assessment) used stage-local endpoints and had two gaps. The outside referee asked for a repair with cumulative endpoints and a bounded-dilation condition on $\Lambda$. Astra showed that cumulative endpoints are sufficient and that no condition on $\Lambda$ is necessary. Check: the Claude referee of Astra (other family); writer. Consequences: under the hypotheses of the proposition, $a_n\ll n^3/(\log n)^{1+\varepsilon}$ gives a block-built Sidon sequence with $A(x)\gg(x(\log x)^{1+\varepsilon})^{1/3}$, more than the density $(x\log x)^{1/3}$ of [AKS]; and $a_n\ll n^{3-\delta_0}$ gives $A(x)\gg x^{1/(3-\delta_0)}$. The converse direction is **[OPEN]** and, as the outside referee says, cannot hold for the counting function alone.

### 5.4 Lifts of Singer sets

Let $S\subset\mathbb{Z}_v$ be a perfect difference set modulo $v=q^2+q+1$ with $q+1$ elements [Sin]. A *lift* of $S$ moves each element to an integer in its residue class.

**Proposition 5.6 (lift criterion).** 
**[PROVED]** Every lift of $S$ is a Sidon set. Let $g_{\max}$ be the largest cyclic gap of $S$. There is a lift $\tilde S$ with $[1,R]\subset\mathcal{D}(\tilde S)$ if and only if $R<g_{\max}$.

*Proof.* 
An equality of two differences holds modulo $v$, so the pairs are equal. ($\Leftarrow$) Take the representatives in an interval of $v$ integers that starts at the end of the largest gap. They lie in an interval of diameter $v-g_{\max}$. For $r<g_{\max}$ let $s-s'\equiv r$ be the pair of $r$. If the lifts had $\tilde s<\tilde s'$, then $\tilde s'-\tilde s=v-r>v-g_{\max}$, more than the diameter. So $\tilde s-\tilde s'=r$. ($\Rightarrow$) Let $R\ge g_{\max}$, and let $s_0,\dots,s_q$ be $S$ in cyclic order with gaps $g_i\le R$. The only pair of $S$ with difference $\equiv g_i$ is $(s_{i+1},s_i)$, so its lifts differ by exactly $g_i$. The sum around the circle gives $0=\sum_ig_i=v$, a contradiction.
 ∎

**Proposition 5.7 (gap bound; a known argument).** 
**[PROVED]** Every cyclic gap $g$ of $S$, and of every unit multiple $tS$, satisfies

```math
g<\frac{2v\sqrt q}{q+1}+1\approx2q^{3/2}.
```

*Proof.* 
For $r\not\equiv0$ the Fourier coefficient $\widehat{1_S}(r)=\sum_{x\in S}e(rx/v)$ has $\lvert\widehat{1_S}(r)\rvert^2=(q+1)+\sum_{e\ne0}e(re/v)=q$. A gap $g$ is a set of $g-1$ consecutive empty residues. For $g\le1$ there is nothing to prove. Let $g\ge2$, $h:=\lfloor g/2\rfloor\ge1$, and let $J$ be an interval of $h$ residues. The function $\tau:=1_J*1_{-J}$ has its support in $2h-1\le g-1$ consecutive residues; translate it into the empty arc. Then $0=\sum_x\tau(x)1_S(x)=v^{-1}\sum_r\widehat\tau(r)\overline{\widehat{1_S}(r)}$, and $\lvert\widehat\tau(r)\rvert=\lvert\widehat{1_J}(r)\rvert^2$. The term $r=0$ is $h^2(q+1)/v$. By Parseval the other terms are at most $v^{-1}\sqrt q\thinspace (vh-h^2)$ in absolute value. So $h(q+1)\le\sqrt q\thinspace (v-h)<\sqrt q\thinspace v$ and $g\le2h+1$.
 ∎

*Check.* Proposition 5.6: a Claude agent; checked by the outside referee, by Astra and by the notes report (other family). Proposition 5.7 is a known argument with an explicit constant: two MathOverflow answers of February and March 2017 [MO1], [MO2] have the bound $O(n^{3/4}\log n)=O(q^{3/2}\log q)$ by the flat Fourier coefficients and say that the logarithm can be removed; the constant $2$ is also the one of the classical bound for the diameter of a Sidon set, by a cut in the largest gap; a preprint of 2026 [CDS] has the better constant $1.88607$ (Section 15.2). In this project: the outside referee proved $g=O(q^{3/2}\log q)$; Astra removed the logarithm; the Claude referee of Astra derived the proof again, with $+1$ in place of $+2$ (other family); writer. Program (`verify_misc.py`): for $q\le23$ the spectrum is flat up to $2\cdot10^{-11}$ and the largest gap over all multipliers is $4,7,14,22,48,56,91,98,128$ for $q=2,3,5,7,11,13,17,19,23$, against the bounds $7.6,\dots,222.0$. The notes report derived both propositions again (other family for 5.6).

**[COMPUTED]** For the primes $q\le47$, with the Singer set from the field with $q^3$ elements, the largest cyclic gap of $tS$, maximized over all multipliers $t$ coprime to $v$, is between $1.62\thinspace q\ln q$ and $2.14\thinspace q\ln q$ (internal assessment; the program for $q>23$ is not included). This is a measurement for these orders and these multipliers; it is not an asymptotic formula. At these sizes a Singer block with $q+1$ marks measures $[1,\approx2q\ln q]$: about $N/(2\ln N)$ marks for $[1,N]$, linear up to a logarithm. **[OPEN]**: is this maximum $q^{1+o(1)}$? (Version 2: in a scan of all prime powers $q\le2999$ the quotient by $q\ln q$ is larger, with a mean near $2.8$ at the upper end. See Section 11.1.)

## 6. Designed constructions and their limits

The public proof finds each stage by a probabilistic matching argument. This section asks what a construction can do in which all stages are disjoint from the history *by design*.

### 6.1 A fully designed perfect difference set with exponent $2+\sqrt3$

*Data.* Distinct primes $q_1,q_2,\dots$ with primitive roots $g_j$; $b_j:=16q_j$; $B_1:=1$, $B_{j+1}:=b_jB_j$; $Q(a,b]:=\prod_{a<j\le b}q_j$. A set $\mathcal K$ of positive integers (*levels*) and a non-decreasing map $r:\mathcal K\to\mathbb{N}$ with $1\le r(k)<k$. $D_k:=\lfloor B_{r(k)+1}/8\rfloor$. Pairwise disjoint finite sets $P_k$ of primes, none of them equal to a $q_j$ with $j\le k$, and numbers $Y_k\ge\max P_k$. The set $P_k$ has at least as many elements as the interval $(D_{k^-},D_k]$ has integers, where $k^-$ is the level before $k$ and $D_{k_0^-}:=1$ for the least level $k_0$. For a prime $p\ne q_j$ let $x_j(p)$ be the integer in $[q_j+1,2q_j-1]$ with $g_j^{x_j(p)}\equiv p\pmod{q_j}$, and

```math
\tau_k(p):=\sum_{r(k)<j\le k}x_j(p)\,B_j .
```

*Construction.* $A_{<k_0}:=\lbrace 1,2\rbrace $. For $k\in\mathcal K$ in increasing order:

```math
I_k:=\{d\in(D_{k^-},D_k]:d\notin\mathcal{D}(A_{<k})\},\qquad A_{\le k}:=A_{<k}\cup\{\tau_k(p_d),\ \tau_k(p_d)+d:\ d\in I_k\},
```

where $d\mapsto p_d$ is an injection $I_k\to P_k$ (it exists by the assumption on $\lvert P_k\rvert$). $A:=\bigcup_kA_{\le k}$.

So the high digits of a mark are discrete logarithms of a prime, and the low part is $0$ or the designated difference $d$. There is no search and no random choice. The only test against the history is “skip a difference that is already measured”.

**Theorem 6.1.** 
**[PROVED]** Assume for every level $k$:
- (C1) $Y_k^2<Q(r(k),k]$;
- (C2) for every level $k'$ with $r(k)<k'<k$: $Y_k\le Q(k',k]$ or $Y_kY_{k'}\le Q(r(k),k']$.

Then $A$ is a Sidon set, $[1,D_k]\subset\mathcal{D}(A_{\le k})$, and every element of level $k$ is less than $B_{k+1}/4$. If $D_k\to\infty$, then $A$ is a perfect difference set and $a_d<B_{k+1}/4$ for every $d\le D_k$.

*Proof.* 
An *element* is a label: a seed element ($1$ or $2$; level $0$, $r=0$) or a triple $(k,p,\varepsilon)$ with value $\tau_k(p)+\varepsilon d$, $p=p_d$, $\varepsilon\in\lbrace 0,1\rbrace $. For an element $s$ of level $k$ write $\xi_j(s):=x_j(p)$ if $r(k)<j\le k$ and $\xi_j(s):=0$ for all other $j$ (for seeds: all $j$).

*Fact 1.* For an element $s$ of level $k$ and $R\ge\max(r(k),1)$: $s=\ell+\sum_{j>R}\xi_j(s)B_j$ with $0\le\ell<0.3\thinspace B_{R+1}$. Indeed $\ell=\varepsilon d+\sum_{r(k)<j\le\min(R,k)}x_j(p)B_j$, with $\varepsilon d\le D_k\le B_{R+1}/8$ and $(2q_j-1)B_j<B_{j+1}/8$, $B_{j+1}\ge32B_j$; so the sum is less than $\tfrac18B_{R+1}(1+\tfrac1{32}+\cdots)<0.13\thinspace B_{R+1}$. For seeds, $\ell\le2<0.3\thinspace B_2\le0.3\thinspace B_{R+1}$, because $R\ge1$. In the same way an element of level $k$ is less than $0.13\thinspace B_{k+1}+B_k/8<B_{k+1}/4$.

*Fact 2.* Let $s_1+s_2=s_3+s_4$, $R\ge1$ and $R\ge r(\mathrm{level}(s_i))$ for all four. Then $\xi_j(s_1)+\xi_j(s_2)=\xi_j(s_3)+\xi_j(s_4)$ for every $j>R$. Indeed each side is $\ell+\sum_{j>R}c_jB_j$ with $0\le\ell<0.6\thinspace B_{R+1}$ and $0\le c_j\le4q_j-2<b_j$, and such a mixed-radix representation is unique.

*Fact 3.* For $j>R$ the value $\xi_j(s_1)+\xi_j(s_2)$ is in $\lbrace 0\rbrace $, in $[q_j+1,2q_j-1]$ or in $[2q_j+2,4q_j-2]$ if $0$, $1$ or $2$ of the two elements have $\xi_j\ne0$. These sets are disjoint.

We prove by induction on $K$: *if $s_1+s_2=s_3+s_4$ and all four elements have level $\le K$, then $\lbrace s_1,s_2\rbrace =\lbrace s_3,s_4\rbrace $ as multisets of labels.* With $s_2=s_4$ this includes that different labels have different values. For $K=0$ the seed $\lbrace 1,2\rbrace $ is Sidon. Let the largest level be $K\ge k_0$, attained by $s_1$, and $R:=r(K)\ge1$. Because $r$ is non-decreasing, Facts 2 and 3 apply with this $R$. By Fact 3 at $j=K$ an element of the right side, say $s_3$, has level $K$. By Fact 3 for $R<j\le K$, the elements $s_2$ and $s_4$ are active at the same positions $j\in(R,K]$. So either both have level $\le R$ (Case A), or both have the same level $k'\in(R,K]$ (Case B).

*Case A.* Fact 2 gives $x_j(p_1)=x_j(p_3)$ for $R<j\le K$, so $p_1\equiv p_3\pmod{Q(R,K]}$. By (C1), $\lvert p_1-p_3\rvert<Y_K<Q(R,K]$, so $p_1=p_3$ and $s_1-s_3=(\varepsilon_1-\varepsilon_3)d$ with $d\in I_K$. If $\varepsilon_1=\varepsilon_3$, then $s_1=s_3$ as labels and $s_2=s_4$ as integers of level $<K$; by induction they are the same label. If $\varepsilon_1\ne\varepsilon_3$, then $\lvert s_4-s_2\rvert=d$ with $s_2,s_4\in A_{<K}$, so $d\in\mathcal{D}(A_{<K})$, against $d\in I_K$.

*Case B1, $k'=K$.* Fact 2 gives $x_j(p_1)+x_j(p_2)=x_j(p_3)+x_j(p_4)$ for $R<j\le K$, so $p_1p_2\equiv p_3p_4\pmod{Q(R,K]}$. By (C1), $\lvert p_1p_2-p_3p_4\rvert<Y_K^2<Q(R,K]$. So $p_1p_2=p_3p_4$ and, say, $p_1=p_3$, $p_2=p_4$. Then $(\varepsilon_1-\varepsilon_3)d_{p_1}+(\varepsilon_2-\varepsilon_4)d_{p_2}=0$. If $p_1\ne p_2$, the numbers $d_{p_1}\ne d_{p_2}$ are positive and the coefficients are in $\lbrace -1,0,1\rbrace $, so both coefficients are $0$. If $p_1=p_2$, all four labels have the values $t$ or $t+d$, and the sums $2t$, $2t+d$, $2t+2d$ are distinct.

*Case B2, $R<k'<K$.* For $k'<j\le K$ we get $p_1\equiv p_3\pmod{Q(k',K]}$. For $R<j\le k'$ all four digits are logarithms (note $r(k')\le R$), so $p_1p_2\equiv p_3p_4\pmod{Q(R,k']}$. If $p_1=p_3$, we finish as in Case A. If $p_1\ne p_3$: $0<\lvert p_1-p_3\rvert<Y_K$ is a multiple of $Q(k',K]$, so $Q(k',K]<Y_K$. Also $p_1p_2\ne p_3p_4$, because otherwise $p_1=p_4$, but $P_K\cap P_{k'}=\emptyset$. So $0<\lvert p_1p_2-p_3p_4\rvert<Y_KY_{k'}$ is a multiple of $Q(R,k']$, hence $Q(R,k']<Y_KY_{k'}$. The two inequalities contradict (C2).

So $A$ is Sidon. Coverage: every $d\in(D_{k^-},D_k]$ is in $\mathcal{D}(A_{<k})$ or in $I_k$, and $\mathcal{D}(\lbrace 1,2\rbrace )=\lbrace 1\rbrace $.
 ∎

**Corollary 6.2.** 
**[PROVED]** For every fixed $c\in(0,2-\sqrt3)$ there is a perfect difference set, built by the construction above, with $a_n\le n^{1/c}\exp\bigl(O_c(\sqrt{\log n})\bigr)$. So for every $\varepsilon>0$ there is such a set with $a_n\le C_\varepsilon n^{2+\sqrt3+\varepsilon}$.

*Proof.* 
Take primes $q_j\in(2^{2j-1},2^{2j+1}]$. Then $Q(a,b]>2^{b^2-a^2}$ and $2^{r^2+4r}<B_{r+1}\le2^{r^2+6r}$. Levels: all $k\ge k_0$; $r(k):=\lfloor\sqrt c\thinspace k\rfloor$; $Y_k:=2^{ck^2+7k}$; $P_k$ := the primes in $(Y_{k-1},Y_k]$. For large $k$ these primes are larger than every $q_j$, $j\le k$, and by the prime number theorem their number is at least $2^{ck^2+6k}\ge D_k\ge\lvert I_k\rvert$.

(C1): $2(ck^2+7k)<(1-c)k^2\le k^2-r(k)^2$ for $k>14/(1-3c)$. (C2): suppose that both alternatives fail for some $r(k)<k'<k$. $Q(k',k]<Y_k$ gives $k^2-k'^2<ck^2+7k$. $Q(r(k),k']<Y_kY_{k'}$ gives $k'^2-ck^2<ck^2+ck'^2+14k$. Together: $(1-c)\bigl((1-c)k^2-7k\bigr)<(1-c)k'^2<2ck^2+14k$, so $\bigl((1-c)^2-2c\bigr)k<21$. Because $(1-c)^2-2c=c^2-4c+1>0$ exactly for $c<2-\sqrt3$, (C2) holds for $k\ge k_0(c)$.

Height: let $d\in(D_{k-1},D_k]$. Then $a_d<2^{k^2+6k}$ and $d>D_{k-1}\ge2^{r(k-1)^2}\ge2^{ck^2-2k}$. So $\log_2a_d<\tfrac1c\log_2d+(\tfrac2c+6)k$, and $k=O_c(\sqrt{\log d})$.
 ∎

*Check.* Theorem and corollary are by a Claude agent. Referee: Astra (other family); verdict: “Theorem 9 and Corollary 10 stand” (the numbers of the source); that verdict is about the proposal. The corollary is a family of sets, one for each fixed $c$ below the critical value; no single set at the exponent $2+\sqrt3$ is given. The notes report asked for the two precisions that are now in the text (the number of elements of $P_k$ in the data; $R\ge1$ in Facts 1 and 2). Program: the referee enumerated the instance $q=(3,5,1000003,31)$, levels $(3,1)$ and $(4,2)$; `design_check_small.py` repeats it: $12$ and $960$ marks, $66$ and $460\thinspace 320$ distinct positive differences, checkpoints $6$ and $480$ measured, (C1) true, (C2) true by its second alternative. The asymptotic range of the corollary is far outside computation.

The exponent $2+\sqrt3=3.73$ is worse than the known $3$. The value of the theorem is the mechanism and the place where it stops:

**Proposition 6.3 (a decoupled low digit costs a cube).** 
**[PROVED]** Let a Sidon set contain the pairs $\lbrace t_d,t_d+d\rbrace $ for $m$ labels $d\in I$, where $I$ is a subset of an interval of $N+1$ integers, and suppose that all $t_d$ are congruent modulo an integer $W\ge1$. Let $h$ be the number of distinct values $t_d$. Then, for every $W$,

```math
\max_dt_d-\min_dt_d\ \ge\ W\binom h2 .
```

If $W\ge N$, then $h\ge m^2/(2N+m)$. So for $m\ge\delta N$, $W\ge N$ and $N\ge N_0(\delta)$ the left side is $\ge c(\delta)N^3$. If the $t_d$ are distinct, then $h=m$. Without the condition $W\ge N$ the bound for $h$ is false (Note 3).

*Proof.* 
The $h$ distinct values are congruent modulo $W$ and are elements of a Sidon set. Subtract the least value and divide by $W$: the results are $h$ distinct integers with $\binom h2$ distinct positive differences. So the largest is at least $\binom h2$. This holds for every $W$.

Let $W\ge N$, and let $J$ be the interval of $N+1$ integers that contains $I$. The *upper endpoints* of a value $t$ are the numbers $t+d$ with $t_d=t$. They lie in $t+J$. Two distinct values differ by at least $W\ge N$, so their intervals $t+J$ and $t'+J$ have at most one common integer. Hence no pair of upper endpoints belongs to two values. If $k_i$ labels have the $i$-th value, the $\binom{k_i}2$ pairs of its upper endpoints have their differences in $[1,N]$. All these pairs, for all $i$ together, are different pairs of elements of the Sidon set, so their differences are distinct. So $\sum_i\binom{k_i}2\le N$ with $\sum_ik_i=m$, and the Cauchy–Schwarz inequality gives $m^2\le h\sum_ik_i^2\le h(m+2N)$.
 ∎

In Theorem 6.1 the lower endpoints of level $k$ are distinct (two primes of $P_k$ with the same value $\tau_k$ are congruent modulo $Q(r(k),k]>Y_k$, so they are equal), and they are multiples of $B_{r(k)+1}\ge8D_k$. So the maximum of level $k$ is at least $8D_k\binom{\lvert I_k\rvert}2$: so the construction of Theorem 6.1, with one pair $\lbrace 0,d\rbrace $ in the low digit of each prime, has an exponent of at least $3$ if $\lvert I_k\rvert\ge\delta D_k$ on its levels. This is a bound for that construction; it is not a theorem about a class of sets.

*Check.* The form above (with $W\ge N$) and its proof are from the notes report. Check: writer (other family); the program `notes_report_checks.py` verifies the counterexample of Note 3. The application to Theorem 6.1 uses distinct lower endpoints only and was correct in every form.

> **Note 3.** This proposition was false in two earlier forms. (a) The source proposal (a Claude agent) stated it with the bound $W((\lvert I\rvert-\sqrt{\lvert I\rvert}-1)^2-1)$ and the stage maximum $\ge(1-o(1))\delta^2N^3$, for all Sidon sets. Its proof uses that the lower endpoints $t_d$ are distinct, which was not a hypothesis. The referee (Astra) gave counterexamples: the offsets $1,3,9,27,81$ at one lower endpoint (lower span $0$), and a family with $2s$ labels in a shell and maximum $(3+o(1))Ns^2$ where the statement claims $(4-o(1))Ns^2$. (b) The referee then gave a weak form, and the first draft of these notes printed it: $h\ge m^2/(2N+m)$ for every $W\ge1$. This is false also. Its proof counts the pairs of upper endpoints of each value $t$; for $W<N$ two values can have the same pair of upper endpoints, and the Sidon property does not exclude that. Counterexample (notes report; $W=1$): the $67$ numbers $1+x+134\thinspace (x^2\bmod67)$, $0\le x<67$, are a Sidon set (all $2211$ positive differences are distinct). Take the $33$ smallest as lower endpoints and the $34$ largest as upper endpoints. The $1122$ differences are distinct labels in $[384,8757]$, so $m=1122$ and $N=8373$. The false bound gives $h\ge70.4$; the true value is $h=33$. With distinct lower endpoints the constant of the source proposal is correct. No false form is used in this note.

### 6.2 Cubic barriers for two kinds of certificate

A stage block of “two-digit” form is a set $\lbrace u_x+My_x\rbrace $ with a low digit $u_x\in[0,2q)$, a row number $y_x\in[0,q)$ and a multiplier $M>4q$. The blocks of Lemma 2.1 have this form. The next two propositions say that two simple certificates for “the differences of two blocks are disjoint” cost cubic span. They say nothing about a certificate that uses low digits and row numbers together.

**Proposition 6.4 (whole windows).** 
**[PROVED]** For $i=1,2$ let $q_i\ge6$ and $M_i>4q_i$ be integers, and let the *window system* $\mathcal W_i$ be the set of all integers within $2q_i$ of a multiple $mM_i$, $1\le m<q_i$. Let $q:=\min(q_1,q_2)$. If $\max(M_1,M_2)\le2q\lfloor q/3\rfloor$, then $\mathcal W_1\cap\mathcal W_2\ne\emptyset$. So a certificate that needs $\mathcal W_1\cap\mathcal W_2=\emptyset$ at two stages with $q_i\asymp N$ needs a multiplier $\gg N^2$, and a block with $\gg N$ occupied rows then has span $\gg N^3$.

*Proof.* 
Let $U\le V$ be the two multipliers, $H:=\lfloor q/3\rfloor\ge2$. By the pigeonhole principle there are integers $1\le a\le H$ and $b$ with $\lvert aU-bV\rvert\le V/(H+1)<V/H\le2q$. If $b\le0$, then $U\le aU\le V/H\le2q$, against $U>4q$. Also $b\le(aU+V/H)/V\le H+1/H$, so $b\le H$. So $aU$ is a center of the system of $U$ with $a<q$, and it is within $2q$ of the center $bV$ of the system of $V$ with $1\le b<q$.
 ∎

**Proposition 6.5 (low digits).** 
**[PROVED]** Let $C_i=\lbrace u_x+M_iy_x\rbrace $ and $C_j=\lbrace v_z+M_jw_z\rbrace $ be sets of two-digit form and $W$ a common divisor of $M_i$ and $M_j$. Let $R_i:=\lbrace (u_x-u_{x'})\bmod W:y_x\ne y_{x'}\rbrace $ and $R_j:=\lbrace (v_z-v_{z'})\bmod W:w_z\ne w_{z'}\rbrace $. Choose one point in every row; let $\rho_i,\rho_j$ be the numbers of rows, and suppose that the chosen low digits of each block are distinct integers in an interval with $U$ integers. If $R_i\cap R_j=\emptyset$, then $\rho_i\rho_j\le W\lceil U/W\rceil<W+U$.

*Proof.* 
If two chosen low digits of $C_i$ are congruent modulo $W$, then $0\in R_i$; the same for $C_j$. Both cannot occur. Say the chosen low digits of $C_i$ are pairwise incongruent. Take one chosen low digit of $C_j$ in each of its $\nu_j$ residue classes. If $u+v\equiv u'+v'$ for two such pairs with $v\not\equiv v'$, then $u-u'\equiv v'-v\not\equiv0$ is in $R_i\cap R_j$. If $v\equiv v'$, then $v=v'$ and $u\equiv u'$, so $u=u'$. So the $\rho_i\nu_j$ sums are distinct modulo $W$, and $\rho_i\nu_j\le W$. At most $\lceil U/W\rceil$ integers of the interval share a residue, so $\nu_j\ge\rho_j/\lceil U/W\rceil$.
 ∎

For the blocks of Lemma 2.1 with $t_i,t_j\ge\delta N$ rows and $U\le2q$, the certificate needs $M_j\ge W>t_it_j-2q\gg N^2$: cubic span again.

*Check.* Proposition 6.4 is by Astra; check: writer (other family); the notes report derived it again (same family). Proposition 6.5 was found independently by Astra (with an injectivity hypothesis) and by a Claude agent (this form); Astra was the referee of the Claude form (verdict: correct, with the interval convention used above).

### 6.3 The row-shift scheme and its degree certificate

*The scheme* (Astra). $N$ is a power of two. The history $B$ is a finite Sidon set with $[1,N/2]\subset\mathcal{D}(B)$ and $X:=\max B$. $I:=[1,N]\setminus\mathcal{D}(B)$, $t:=\lvert I\rvert$. $q$ := the least prime $>2N$. $M:=(4q+1)\lceil N^{a}\rceil$, $Q:=qM$, $K:=\lceil N^{\kappa}\rceil$. For $d\in I$ let $u\in[0,q)$ be the representative of $-d/2$ modulo $q$. The *row* of $d$ has two base points with the low digits $x=u$ and $x=u+d$ (both in $[0,2q)$) and the common level $y=u^2\bmod q$; base value $x+My$. Row $d$ gets a shift $t_d\in[0,K)$, and its two points become $x+M(y+q\thinspace t_d)$. The block is translated by $P:=X+\max(X,L)+1$, where $L$ is its largest coordinate.

**Lemma 6.6.** 
**[PROVED]** (i) For every choice of the shifts the block is a Sidon set; the two points of row $d$ differ by $d$; two points of different rows differ by more than $N$.

(ii) For each $h\in\mathcal{D}(B)$ there is at most one ordered pair of distinct base points with difference $\equiv h\pmod Q$. If its points are in different rows $i,j$, exactly one value $v$ of $t_j-t_i$ makes the difference of the shifted points equal to $h$. Let $G$ be the graph on the rows in which the weight of an edge $\lbrace i,j\rbrace $ is the number of distinct forbidden values $v$ with $\lvert v\rvert<K$. If the shifts avoid all forbidden values, then $B\cup(P+\mathrm{block})$ is a Sidon set that measures $[1,N]$.

(iii) If every non-empty induced subgraph of $G$ has a vertex of weighted degree $<K$ (“weighted degeneracy $<K$”), such shifts exist.

(iv) If (iii) holds at every dyadic stage of one history, the union is a PDS with $a_n\le C\thinspace n^{2+a+\kappa}$. For $(a,\kappa)=(0,\tfrac34)$ the exponent is $11/4$; for $(a,\kappa)=(\tfrac12,\tfrac38)$ it is $23/8$.

*Proof.* 
(i) A difference of two block points is $e+M(\Delta y+q\thinspace \Delta t)$ with $\lvert e\rvert<2q$. Modulo $M$ it gives $e$, because $4q<M$. Then the quotient gives $\Delta y$ modulo $q$. In $\mathbb{F}_q$ the vector $(e,\Delta y)=(e,2\bar ae+e^2)$ with $e\not\equiv0$ gives the abscissa $\bar a$, so the ordered pair of base points; $e\equiv0$ with $e\ne0$ does not occur, because the $2t$ residues $\pm d/2$ are distinct. So the base set is Sidon modulo $Q$ in the ordered sense, and every lift is Sidon. Two points have the same level only if they are in the same row; for different rows $\Delta y+q\Delta t\ne0$ and the difference is at least $M-2q>N$.

(ii) Uniqueness is (i). The value is $v=(h-(b_r-b_p))/Q$ for the base points $b_p,b_r$. If the shifts avoid all forbidden values, no difference between two rows is in $\mathcal{D}(B)$; a difference inside a row is a $d\notin\mathcal{D}(B)$. So $\mathcal{D}(\mathrm{block})\cap\mathcal{D}(B)=\emptyset$. Cross differences are larger than $X$ and $L$, and two equal cross differences give a common difference of $B$ and the block.

(iii) Remove a vertex of least weighted degree, again and again; give the shifts in the opposite order. The neighbours that have a shift already exclude fewer than $K$ values.

(iv) $L<QK+2q=O(N^{2+a+\kappa})$, and $X_j\le2X_{j-1}+2L_j+1$ keeps the exponent, because the exponent is larger than $1$.
 ∎

*Check.* The implication (iv) is by Astra. A Claude referee derived every step again and looked for gaps; it found none (other family).

**The degree certificate: a measured failure in the original scheme, a predicted failure in the modified scheme.** **[COMPUTED]** The Claude referee wrote an independent program (`shift.c`). It reproduces every number that Astra published (degeneracies $4,8,18,34,72,159$ and $1,1,2,2,3,3$ for $N=64,\dots,2048$; final sets with $3747$ marks, maximum $7\thinspace 062\thinspace 656\thinspace 286$, and $3929$ marks, maximum $28\thinspace 394\thinspace 425\thinspace 984$). After each stage up to $N=2^{19}$ in the modified scheme (up to $N=16384$ in the original scheme) all $\binom n2$ differences were enumerated and tested for repetitions ($5.4\cdot10^{11}$ differences at $N=2^{19}$). Start $\lbrace 1\rbrace $.

*Original scheme* ($a=0$, $K=\lceil N^{3/4}\rceil$):

<!-- tex-cols: |r|r|r|r|r|r|r| -->
| $N$ | $K$ | rows $t$ | marks | degeneracy | shifts used | $W/t$ |
|---|---|---|---|---|---|---|
| 1024 | 182 | 462 | 1833 | 72 | 27 | 44.4 |
| 2048 | 305 | 957 | 3747 | 159 | 45 | 94.5 |
| 4096 | 512 | 1855 | 7457 | 338 | 74 | 192.0 |
| 8192 | 862 | 3863 | 15183 | 726 | 132 | 397.4 |
| 16384 | 1449 | 7737 | 30657 | **1548** | 239 | 828.6 |
| 32768 | 2436 | 15518 | 61693 | 3227 | 426 | 1696.0 |
| 65536 | 4096 | 31502 | 124697 | 6725 | 803 | 3486.8 |

At $N=16384$ the degeneracy $1548$ is larger than $K=1449$: in this run (start $\lbrace 1\rbrace $, greedy assignments at the earlier stages) the certificate for $11/4$ fails. (A legal assignment exists there; the greedy rule uses $239$ shifts. The scheme is alive at that $N$; the certificate is not.)

*Modified scheme* ($a=\tfrac12$, $K=\lceil N^{3/8}\rceil$); $W$ is the total edge weight, and $W/t$ is a rigorous lower bound for the degeneracy:

<!-- tex-cols: |r|r|r|r|r|r|r|r|r| -->
| $N$ | $K$ | rows $t$ | marks | degen. | degen./$K$ | shifts used | $W/t$ | hits/model |
|---|---|---|---|---|---|---|---|---|
| $2^{10}$ | 14 | 492 | 1977 | 3 | 0.21 | 3 | 1.62 | 0.915 |
| $2^{11}$ | 18 | 976 | 3929 | 3 | 0.17 | 4 | 2.46 | 1.005 |
| $2^{12}$ | 23 | 2001 | 7931 | 5 | 0.22 | 5 | 3.54 | 0.998 |
| $2^{13}$ | 30 | 3939 | 15809 | 7 | 0.23 | 7 | 4.98 | 0.991 |
| $2^{14}$ | 39 | 8012 | 31833 | 10 | 0.26 | 9 | 7.18 | 0.991 |
| $2^{15}$ | 50 | 16132 | 64097 | 14 | 0.28 | 11 | 10.38 | 0.996 |
| $2^{16}$ | 64 | 32092 | 128281 | 21 | 0.33 | 15 | 14.91 | 0.998 |
| $2^{17}$ | 83 | 64748 | 257777 | 32 | 0.39 | 17 | 21.28 | 0.999 |
| $2^{18}$ | 108 | 129248 | 516273 | 47 | 0.44 | 23 | 30.42 | 0.999 |
| $2^{19}$ | 140 | 259467 | 1035207 | 69 | 0.49 | 29 | 43.30 | 1.000 |
| $2^{20}$ | 182 | 520797 | 2076801 | 101 | 0.555 | 36 | 61.87 | 1.000 |

“hits/model” is the number of old differences that match two points of different rows, divided by the value $\binom{n_{\mathrm{old}}}2\thinspace n(n-1)/Q$ of the uniform model ($n=2t$). The recorded normalization $n(n-1)$ includes the ordered pairs inside one row; the value for pairs in different rows is $n(n-2)$. The two differ by a factor below $1.002$ at these sizes. The stage $N=2^{20}$ has graph statistics only (no enumeration of all differences).

Reading. The degeneracy follows $0.09\sqrt N$, not a logarithm and not $N^{3/8}$ (sum of squared log-residuals $0.42$ for $c\sqrt N$, $2.03$ for $cN^{3/8}$, $18.7$ for $c\log N$, over $15$ stages). The ratio degeneracy$/K$ grows by a factor $1.09$ to $1.13$ per stage. By extrapolation the certificate for $23/8$ fails near $N\approx2^{26}$ to $2^{27}$; the rigorous bound $W/t$ alone gives the failure for $N\ge2^{32.4}$ if $W/t\approx0.0604\sqrt N$ persists. **[HEURISTIC]** These are extrapolations. The certificate was not observed to fail in the modified scheme; for that scheme there are only the fits, the conditional bound of Corollary 6.9 and the extrapolation. The residues of the old differences modulo $M$ are uniform at the resolution of $64$ bins: the histogram is within $0.9994$ to $1.0008$ of uniform at $N=2^{17}$ (all $8.2\cdot10^9$ differences). A histogram of bins is not a statement about single residues.

**Why: the cubic balance.** Let $\nu(e)$ be the number of ordered pairs of base points in different rows with low-digit difference $e$; $\sum_e\nu(e)=n(n-2)$. Write $h=e(h)+M\thinspace m(h)$ with $-M/2<e(h)\le M/2$. For $\lambda\in\mathbb{F}_q^*$ let $C_\lambda$ be the block with the levels $y=\lambda x^2\bmod q$ (Lemma 6.6 holds for every $\lambda$).

**Proposition 6.7.** 
**[PROVED]** (i) For every $h$ with $q\nmid m(h)$, the number of $\lambda\in\mathbb{F}_q^*$ for which $h$ is congruent modulo $Q$ to a difference of two base points of $C_\lambda$ in different rows is $\nu(e(h))$. For $q\mid m(h)$ it is $0$. So, for every set $S\subseteq\mathcal{D}(B)$, the mean over $\lambda$ of the number of such “hits” $h\in S$ is $(q-1)^{-1}\sum_{h\in S,\thinspace q\nmid m(h)}\nu(e(h))$.

(ii) For every $\lambda$: $W\ge(\text{number of hits with }\lvert v\rvert<K)/8$, and the weighted degeneracy is at least $W/t$.

(iii) Every hit with $h\le Q(K-1)$ has $0\le v<K$.

*Proof.* 
(i) Let $(p,r)$ be an ordered pair in different rows with low-digit difference $e(h)$. Then $x_r^2\not\equiv x_p^2$, so exactly one $\lambda\ne0$ solves $\lambda(x_r^2-x_p^2)\equiv m(h)$ if $q\nmid m(h)$, and none if $q\mid m(h)$. For a fixed $\lambda$ at most one pair matches $h$. (ii) Two rows have at most $8$ ordered pairs of points, so one value $v$ on an edge comes from at most $8$ hits. A graph in which every induced subgraph has a vertex of weighted degree $\le k$ has total weight $\le kt$. (iii) $v=(h-(b_r-b_p))/Q$ for the base points $b_p,b_r$ of the hit, and $v$ is an integer. A base value is at most $2q-1+M(q-1)<Q$, so $\lvert b_r-b_p\rvert<Q$ and $-1<v<K$.
 ∎

**Hypothesis 6.8 (uniform residues; measured, not proved).** 
There is a constant $c_1>0$ with

```math
\sum_{h\in\mathcal{D}(B),\ h\le QK/2,\ q\nmid m(h)}\nu(e(h))\ \ge\ c_1\lvert\mathcal{D}(B)\rvert\thinspace n^2/M .
```

**Corollary 6.9.** 
**[CONDITIONAL]** Assume Hypothesis 6.8, $K\ge2$, $\lvert B\rvert\ge c_2N$ and $t\ge\delta N$. Let $\lambda$ be a dilation for which the number of hits with $h\le QK/2$ is at least the mean of that number over all $\lambda$. Then the weighted degeneracy for $\lambda$ is at least $c_3N^2/M$. So for such a $\lambda$ the certificate “degeneracy $<K$” needs $KM\ge c_3N^2$, and the height $qMK$ that the certificate guarantees is at least $2c_3N^3$, for every $a\in[0,1]$.

*Proof.* 
By Proposition 6.7(i) for the set $S$ of the $h\le QK/2$ and by Hypothesis 6.8, $\lambda$ has at least $c_1\lvert\mathcal{D}(B)\rvert n^2/((q-1)M)$ hits with $h\le QK/2$. Because $K\ge2$, $QK/2\le Q(K-1)$, so by (iii) all these hits have $\lvert v\rvert<K$. By (ii), $W/t\ge c_1\lvert\mathcal{D}(B)\rvert n^2/(8(q-1)Mt)$, with $\lvert\mathcal{D}(B)\rvert\ge c_2^2N^2/3$, $n=2t$, $q<4N$.
 ∎

The corollary is a statement about the degree certificate at a dilation with at least the mean number of short hits. It does not say that the best dilation has that many short hits. It is not a lower bound for the span of a legal assignment, and it is not a lower bound for assignments that are found in another way.

*Check.* Proposition 6.7 and the first form of the corollary are by the Claude referee of Astra. Astra, in its next round, proved an exact decoder and the implication from the hits with $\lvert v\rvert<K$ to the weight, with its own count, and found agreement of the uniform model with its own data to $1\thinspace \%$ (other family); it did not referee the step from all hits to short hits. The notes report (other family) derived Proposition 6.7 again and found the gap in the first form of the corollary: a dilation with at least the mean number of all hits need not have the mean number of hits in the range where part (iii) applies. The form above, with the restricted count and with the stronger part (iii), is the repair; it was written out by the writer. Measured: $W/t\approx0.055\thinspace N^{1-a}$ for $a=0,\tfrac14,\tfrac12,\tfrac34$, so $qM\cdot W/t\approx0.9N^3$ for all four $a$.

**Verdict.** Under the measured Hypothesis 6.8, and at a dilation with at least the mean number of short hits, the degree certificate gives the cubic bound again. In the original scheme the certificate failed in the recorded run. In the modified scheme no failure was measured. The scheme itself could gain by an assignment with fewer shifts than the degree; the greedy rule uses about $\Delta/\ln\Delta$ shifts ($\Delta=2W/t$), which is a logarithm, and the known theorem $n^3/\log n$ has that logarithm already **[HEURISTIC]**. The scans of the referee ($2000$ random multipliers, $2000$ dilations $\lambda$, multipliers related to earlier stages, at five sizes) found no multiplier below $0.93$ of the uniform count for $N\ge4096$, and found counts up to $76$ times the model for multiples of an earlier multiplier **[COMPUTED]**.

Hypothesis 6.8 is not a theorem for all histories. **[PROVED]** Example (notes report): let $B$ consist of the pairs $\lbrace x_d,x_d+d\rbrace $, $1\le d\le N/2$, placed so far apart that every difference between two different pairs is larger than $QK+N$ and all differences are distinct. Then the only elements $h\le QK/2$ of $\mathcal{D}(B)$ are the $d\le N/2$. They have $m(h)=0$, so the left side of Hypothesis 6.8 is $0$. Such a history has a very large maximum and does not satisfy the height bound of the scheme. Astra also observed that two consecutive stages on one common modular parabola have no hit at one multiplier. One example at one multiplier does not decide an inequality that is a mean over all dilations. No construction is known that keeps such coherence over many stages.

## 7. What does not transfer

### 7.1 The mechanism of the power improvement in the Heilbronn triangle problem

A recent manuscript of OpenAI (“A power improvement in the Heilbronn triangle lower bound”, in the public collection `openai/math`) gets a power by an algebraic certificate for generic triples: labels in a field extension make a determinant visibly non-zero, and the rare triples with repeated labels are deleted. A Claude agent read it and asked if the mechanism gives a certificate for “no repeated difference”. Its answer is no, for three reasons. The writer of this note checked the three short proofs, and the notes report derived them again and asked for the precisions that are now in the statements (other family). The manuscript itself was not verified by us. The three lemmas do not prove that every algebraic adaptation of the Heilbronn argument fails.

**Lemma 7.1 (N1: label certificates are tight for linear equations).** 
**[PROVED]** Let $\varphi$ map $\ell$ labels to $\mathbb{Z}/h$ such that $\varphi(\xi_1)-\varphi(\xi_2)\ne\varphi(\xi_3)-\varphi(\xi_4)$ whenever the labels do not pair up, that is, whenever the multisets $\lbrace \xi_1,\xi_4\rbrace $ and $\lbrace \xi_2,\xi_3\rbrace $ are different. Then $\varphi$ is injective with a Sidon image, so $\ell(\ell-1)\le h-1$. (A condition for four distinct labels only would not be sufficient.)

So the labels cannot be many more than $\sqrt h$. In the Heilbronn argument the number of labels can be much larger than the cost of the certificate; here that is impossible. (With $\xi_3=\xi_4$ the condition gives injectivity. Two different ordered pairs of distinct labels do not pair up, so the $\ell(\ell-1)$ non-zero differences of the image are distinct residues.)

**Lemma 7.2 (N2: addition does not mix digits).** 
**[PROVED]** If non-negative integers are written in a base $b$ with all digits below $b/4$, then $x_1+x_2=x_3+x_4$ holds if and only if it holds digit by digit. (Both sums of digits at each position are less than $b$, and an expansion with digits below $b$ is unique.)

So a digit code certifies the Sidon property only if the digit vectors are a Sidon set in the digit group. A determinant has degree $3$, and its digits are convolutions of the digits of its entries; a sum has no such structure.

**Lemma 7.3 (N3: energy positivity).** 
**[PROVED]** Let $U,V\subset\mathbb{Z}/m$. The number of $(u,u',v,v')\in U^2\times V^2$ with $u-u'=v-v'$ is $\frac1m\sum_\chi\lvert\widehat{1_U}(\chi)\rvert^2\lvert\widehat{1_V}(\chi)\rvert^2\ge\lvert U\rvert^2\lvert V\rvert^2/m$. The solutions with $u=u'$, $v=v'$ number $\lvert U\rvert\lvert V\rvert$. So for $m\le\lvert U\rvert\lvert V\rvert/2$ there are at least $\lvert U\rvert^2\lvert V\rvert^2/(2m)$ non-trivial coincidences. (The formula is the square sum of the numbers of representations $u-v$; the bound is the Cauchy–Schwarz inequality, or the term of the trivial character. It is a lower bound at the random scale, not an estimate from both sides, and it is about congruences only. If a projection modulo $m$ identifies two marks, count with multiplicity.)

With $\lvert U\rvert,\lvert V\rvert\asymp N$ (new block and old set modulo $m$): a congruence condition modulo $m\le cN^2$ leaves the number of coincidences at the random level or above. This agrees with Propositions 6.4 and 6.5, at the level of counts and without their hypotheses.

A further difference: in the Heilbronn problem the bad event is a small determinant (a thick condition) and a deleted point costs nothing. Here the bad event is an exact equality, the designated differences must be exact, and a deleted row must still be served.

### 7.2 Pilatte's Sidon basis of order three

Pilatte [Pil] built a Sidon set that is an asymptotic basis of order $3$. Its elements $n_f$ are indexed by irreducible polynomials $f$ over a finite field; the digits are discrete logarithms of $f$ modulo fixed irreducibles, with separator digits between them.

**Proposition 7.4.** 
**[REPORTED]** (i) The set misses a whole residue class of differences: no difference is $\equiv(q-1)(p-1)/2\pmod{(q-1)p}$, for the radices $q-1$ and $p$ of the first two digits. (ii) The number of ordered pairs with $0<n_f-n_g\le N$, at all heights together, is at most $N^{0.70+o(1)}$.

<!-- end -->
So the set has few close pairs: at most $N^{0.70+o(1)}$ of the distances up to $N$ occur at all, and the set supplies a vanishing proportion of the small differences. A PDS that contains it would need other pairs for almost all small differences; this does not exclude such a PDS. Statement and proof are by Astra, in an internal report; the proof is not included here. Check: a Claude referee compared the description with the paper [Pil] and derived both proofs again (other family).

### 7.3 Cilleruelo's sequence

**Proposition 7.5.** 
**[REPORTED]** Let $0<c<1/2$ and let $\mathcal A_{q,c}$ be the sequence of Cilleruelo [Cil] (Sidon for $c=(3-\sqrt5)/2$; a subset of half of each level is Sidon for $c=\sqrt2-1$), after the removal of the finitely many primes that are equal to an active $q_j$. (i) Its levels are far blocks: each level is beyond the span of all earlier levels. (ii) Two elements $a>a'$ with $a$ in level $k$ differ by more than $2^{(1-c)k^2}$, which is more than $a^{1/2}$ for large $a$. (iii) The number of pairs with difference $\le N$ is at most $C_cN^{2c}=o(N)$.

<!-- end -->
So a block-built Sidon sequence with density exponent above $1/3$ exists by design, but it has a vanishing proportion of the small differences and cannot be cut into blocks that cover their shells. By a Claude agent, in an internal proposal; the proof is not included here. Referee: Astra (other family); verdict: correct, with two qualifications that are now in the statement (the removal of finitely many primes; the gap bound is in terms of the larger element of the pair).

### 7.4 Self-similar sets

**Proposition 7.6.** 
**[PROVED]** Let $b\ge2$ and $t$ be integers ($t$ can be negative) and $A$ a PDS with $bA+t\subset A$. Then $A\setminus(bA+t)$ has at most $b-1$ elements, and $A(x)=O(\log x)$. So $a_n$ has no polynomial bound.

*Proof.* 
Every positive multiple $bn$ of $b$ is a difference of two elements of $bA+t$ (the image of the pair of $n$). By uniqueness, two elements of $A$ in the same residue class modulo $b$ are both in $bA+t$. So every residue class other than that of $t$ has at most one element of $A$, and the class of $t$ has no element outside the image. An element of $A\cap[1,x]$ is one of the at most $b-1$ elements outside $bA+t$, or it is $ba+t$ with $a\in A$ and $a\le(x-t)/b$. So $A(x)\le b-1+A((x-t)/b)$. With $x^*:=-t/(b-1)$ we have $(x-t)/b-x^*=(x-x^*)/b$. So after $i$ steps the argument is $x^*+(x-x^*)/b^i$, which is at most $x^*+1$ for $i\ge\log_b\max(x-x^*,1)$; and $A(y)\le\max(y,0)$. Hence $A(x)=O(\log x)$. A polynomial bound $a_n\le Cn^c$ needs $\binom{A(CN^c)}2\ge N$.
 ∎

**[PROVED]** More generally: let the base-$b$ representations (without leading zeros) of the elements of a Sidon set be words of a language that a deterministic automaton with $w$ states accepts, and let every accepted word be the representation of an element. Then the set has at most $1+(b-1)wL$ elements with exactly $L$ digits, so $O(\log^2x)$ elements up to $x$.

*Proof.* 
Fix $L$ and consider the accepted words of length $L$. Let $u\ne u'$ be two prefixes of the same length $i$ that lead to the same state. Then they have the same set of accepted continuations of length $L-i$. If this set has two elements $v\ne v'$, the four numbers $uv$, $uv'$, $u'v$, $u'v'$ are in the set and $uv-uv'=u'v-u'v'\ne0$, against the Sidon property. So a prefix with two or more accepted continuations is the only prefix of its length in its state. In the tree of the prefixes of the accepted words of length $L$, a node with more than one child is such a prefix. So each of the $L$ depths has at most $w$ such nodes, each with at most $b$ children. The number of leaves of a tree is $1$ plus the sum of (number of children minus one) over the inner nodes. This is at most $1+(b-1)wL$.
 ∎

By Corollary 3.2(iii) a polynomial envelope needs $A(x)\ge0.66(x/C)^{3/(5c)}$, so a fixed automaton cannot give a polynomial envelope. Both statements are by Astra. Check: a Claude referee (other family); the two proofs above were written out by the writer after the notes report, which gave the exact recurrence and the tree count. The scope is a fixed base and a bounded number of states; a construction whose alphabet grows with the stage is not excluded.

## 8. A tower with two exponents, clusters, and the palette threshold

The results of this section were reported by Astra in the last two rounds of the exchange. The first draft of these notes listed them without proofs, as not refereed. Two things changed. Claude agents checked the count of Section 8.1 and the statements of Section 8.2 (other family). The notes report (Astra, the same family as the author) derived all three groups again and said which statements are ready for the proved part. The proofs below were written out by the writer of these notes, with explicit constants and with some steps made simpler. A second report of Astra (2026-11-29, on the commit `7c27452` of this repository) refereed the text of Sections 8.1 to 8.3: it derived every statement again and found one false remark on the parameters and two false intermediate assertions (in Lemmas 8.2 and 8.3); the statements and the constants stood. These are repaired. **The repairs, and all of Section 8.4, were written after the second report and have no referee pass.** No statement of this section changes the bounds $2\le\alpha\le3$.

### 8.1 Checkpoint exponent $2.9$ and all-distance exponent $3.48$ in one set

The set of Theorem 2.4 has the checkpoint exponent $2$ and pays for it with the exponent $4$ for all distances. The main theorem of this repository has $3$ for both. This section gives a construction between the two: the stage block is allowed to collide with the history, the rows that collide are deleted, and the holes are repaired by pairs at random centers. The exponent for all distances is worse than the known $3$. The content is the two bounds together, in one set, and the count that shows where this method stops (Remark 8.5).

**Lemma 8.1 (far union).** 
**[PROVED]** Let $B\subset[1,X]$ and $C\subset[0,L]$ be finite Sidon sets with $\mathcal{D}(B)\cap\mathcal{D}(C)=\emptyset$, and let $P\ge X+\max(X,L)+1$ be an integer. Then $B\cup(P+C)$ is a Sidon set with $\lvert B\rvert+\lvert C\rvert$ elements and with maximum at most $P+L$. Every difference between an element of $P+C$ and an element of $B$ is larger than $\max(X,L)$.

*Proof.* 
A cross difference is $P+c-b\ge P-X>\max(X,L)$. Every element of $\mathcal{D}(B)$ is less than $X$, and every element of $\mathcal{D}(C)$ is at most $L$. So a cross difference is not in $\mathcal{D}(B)\cup\mathcal{D}(C)$. If two cross differences are equal, $P+c-b=P+c'-b'$, then $c-c'=b-b'$. If this number is not $0$, its absolute value is in $\mathcal{D}(C)\cap\mathcal{D}(B)$, which is empty. So the two pairs are equal.
 ∎

**Lemma 8.2 (rows on a parabola, with a random multiplier).** 
**[PROVED]** Let $p$ be an odd prime, $I\subseteq[1,(p-1)/2]$, and $M>4p$ an integer. For $d\in I$ let $u_d\in[0,p)$ be the integer with $2u_d\equiv-d\pmod p$, let $y_d:=u_d^2\bmod p\in[0,p)$, and let the *row* of $d$ be the pair $\lbrace u_d+My_d,\ u_d+d+My_d\rbrace $. For $J\subseteq I$ let $C_J(M)$ be the union of the rows of the $d\in J$.
- (i) $C_I(M)$ is a Sidon set with $2\lvert I\rvert$ elements in $[0,Mp)$. The two points of the row of $d$ differ by $d$. A positive difference of two points of different rows has the form $mM+e$ with integers $1\le m\le p-1$ and $\lvert e\rvert<2p$.
- (ii) Let $H>8p$ and $h\ge1$ be integers. The number of integers $M\in[H,2H]$ for which $h$ is a difference of two points of different rows of $C_I(M)$ is less than $25p$.
- (iii) Let $H>8p$ be an integer and $\Phi$ a finite set of positive integers with $\Phi\cap I=\emptyset$. Then there are an integer $M\in[H,2H]$ and a set $J\subseteq I$ with $\lvert I\setminus J\rvert\le25p\lvert\Phi\rvert/H$ and $\mathcal{D}(C_J(M))\cap\Phi=\emptyset$.

*Proof.* 
(i) The low digits of the two points of the row of $d$ are $u_d$ and $u_d+d$, integers in $[0,3p/2)$, with the residues $-d/2$ and $d/2$ modulo $p$. For $d,d'\in I$, a congruence $\pm d/2\equiv\pm d'/2$ gives $d\equiv\pm d'$; because $0<d+d'<p$, it gives $d=d'$ and equal signs. For a point $x+My$ of the block let $\rho:=x\bmod p$ be the residue of its low digit $x$ (this is not the residue of the point). So the $2\lvert I\rvert$ points have distinct non-zero numbers $\rho$, and the level of a point is $y=\rho^2\bmod p$. Two points have the same level only if $\rho'=\pm\rho$, that is, only if they are in the same row.

A difference of two points is $\Delta x+M\Delta y$ with $\lvert\Delta x\rvert<3p/2$ and $\lvert\Delta y\rvert\le p-1$. Let two such differences be equal and not $0$. Because $M>4p$, the two numbers $\Delta x$ are equal and the two numbers $\Delta y$ are equal. Let the points have the low-digit residues $\rho_1,\rho_2$ and $\rho_1',\rho_2'$. Then $\rho_1-\rho_2\equiv\rho_1'-\rho_2'=:e$ and $\rho_1^2-\rho_2^2\equiv\rho_1'^2-\rho_2'^2$. If $e\equiv0$, then $\rho_1=\rho_2$ and the difference is $0$. So $e\not\equiv0$, division gives $\rho_1+\rho_2\equiv\rho_1'+\rho_2'$, and $(\rho_1,\rho_2)=(\rho_1',\rho_2')$. So $C_I(M)$ is a Sidon set, and its largest element is less than $3p/2+M(p-1)<Mp$. For points of different rows $\Delta y\ne0$; a positive difference has $\Delta y\ge1$, because $-M+3p/2<0$.

(ii) By (i) we need $\lvert h-mM\rvert<2p$ for some integer $1\le m\le p-1$. For a fixed $m$ the integers $M$ with this property lie in an open interval of length $4p/m$, so there are at most $1+4p/m$ of them. If $h<4p$, then $mM\le h+2p<6p<H$, and no $M\ge H$ is possible. Let $h\ge4p$. From $H\le M\le2H$ we get $(h-2p)/(2H)<m<(h+2p)/H$, and $h-2p\ge h/2$, $h+2p\le3h/2$. So $y<m<6y$ with $y:=h/(4H)$. If $y\ge1$, this interval has at most $6y$ integers, each larger than $y$, so the sum of their reciprocals is less than $6$. If $y<1$, then $m\le5$ and the sum is less than $3$. So the number of integers $M$ is at most $\sum_m(1+4p/m)<(p-1)+24p$.

(iii) Let $M$ be uniform on the $H+1$ integers of $[H,2H]$. By (ii) the expected number of $h\in\Phi$ that are differences of two points of different rows of $C_I(M)$ is at most $25p\lvert\Phi\rvert/H$ (it is $0$ if $\Phi$ is empty). Take an $M$ with at most that many. For this $M$ each such $h$ is the difference of exactly one pair of points, by (i). Delete one of the two rows of that pair, for each such $h$, and let $J$ be the set of the labels that remain. A difference of $C_J(M)$ inside a row is an element of $J$, so it is not in $\Phi$. A difference between two rows of $C_J(M)$ is not in $\Phi$, by the deletion.
 ∎

**Lemma 8.3 (one round of repair).** 
**[PROVED]** Let $\Phi$ be a finite set of positive integers, $U$ a set of $u$ positive integers with $U\cap\Phi=\emptyset$, and $L\ge1$ an integer. Then there are a set $U'\subseteq U$ with

```math
\lvert U\setminus U'\rvert\ \le\ \frac{4u^2\lvert\Phi\rvert+16u^4}{L}
```

and integers $x_d\in[1,L]$, $d\in U'$, such that $C:=\bigcup_{d\in U'}\lbrace x_d,\ x_d+d\rbrace $ is a Sidon set with $2\lvert U'\rvert$ elements and $\mathcal{D}(C)\cap\Phi=\emptyset$. (Then $U'\subseteq\mathcal{D}(C)$.)

*Proof.* 
Choose the centers $x_d$, $d\in U$, independently and uniformly in $[1,L]$. A *label* is a pair $\pi=(d,\varepsilon)$ with $d\in U$, $\varepsilon\in\lbrace 0,1\rbrace $; its value is $z(\pi):=x_d+\varepsilon d$, and its row is $d$. There are two kinds of bad events.

(A) For two labels $\pi,\pi'$ of different rows and an $h\in\Phi$: $z(\pi)-z(\pi')=h$. There are at most $4u^2\lvert\Phi\rvert$ such events. For fixed centers of the other rows, at most one value of the center of $\pi$ gives the equation. So each event has probability at most $1/L$.

(B) For four labels such that the multisets $\lbrace \pi_1,\pi_4\rbrace $ and $\lbrace \pi_2,\pi_3\rbrace $ are different: $z(\pi_1)+z(\pi_4)=z(\pi_2)+z(\pi_3)$. There are at most $(2u)^4$ such events. The equation is $\sum_dc_dx_d=\mathrm{const}$ with integer coefficients $c_d$. If some $c_d$ is not $0$, the event has probability at most $1/L$, as in (A). If all $c_d$ are $0$, the equation does not contain the centers, and we show that it is false; so the event is empty. (Example: $\pi_1=\pi_4=(d,0)$ and $\pi_2=\pi_3=(d,1)$ give $2x_d=2x_d+2d$.) Suppose that all $c_d$ are $0$ and that the equation is true. Then the rows of $\pi_1,\pi_4$ are the rows of $\pi_2,\pi_3$, as multisets. *Case 1:* $\pi_1,\pi_2$ are in one row $d$ and $\pi_3,\pi_4$ are in one row $d'$. The equation is $(\varepsilon_1-\varepsilon_2)d=(\varepsilon_3-\varepsilon_4)d'$. If $d\ne d'$, both sides are $0$, because the coefficients are in $\lbrace -1,0,1\rbrace $ and $d,d'$ are distinct positive integers; then $\pi_1=\pi_2$ and $\pi_3=\pi_4$, and the multisets are equal. If $d=d'$, then $\varepsilon_1+\varepsilon_4=\varepsilon_2+\varepsilon_3$, and a sum of two numbers of $\lbrace 0,1\rbrace $ determines the multiset; so the multisets are equal. *Case 2:* $\pi_1,\pi_3$ are in one row $d$ and $\pi_2,\pi_4$ are in another row $d'$. The equation is $(\varepsilon_1-\varepsilon_3)d=(\varepsilon_2-\varepsilon_4)d'$, so $\pi_1=\pi_3$ and $\pi_2=\pi_4$, and the multisets are equal. In all cases the multisets of the labels are equal, against the definition of an event of kind (B). So an equation of kind (B) with all coefficients $0$ is false.

The expected number of bad events that occur is at most $(4u^2\lvert\Phi\rvert+16u^4)/L$. Take centers with at most that many. For each bad event that occurs delete one row of one of its labels, and let $U'$ be the set of the rows that remain. No bad event occurs for the labels of the rows of $U'$. Then: two different labels have different values (use (B) with $\pi_3=\pi_4$); the values are a Sidon set (an equation $z(\pi_1)-z(\pi_2)=z(\pi_3)-z(\pi_4)$ with $\pi_1\ne\pi_2$, $\pi_3\ne\pi_4$ and two different ordered pairs is an event of kind (B)); a difference between two rows is not in $\Phi$ (kind (A)); and a difference inside a row is a $d\in U$, which is not in $\Phi$.
 ∎

**Theorem 8.4 (two exponents in one set).** 
**[PROVED]** There are a perfect difference set $A$, integers $s_1<s_2<\cdots$ with $s_{j+1}=\lceil s_j^{6/5}\rceil$, and a constant $C$ such that

```math
R(s_j)\le300\,s_j^{2.9}\quad(j\ge1),\qquad a_n\le C\,n^{3.48}\quad(n\ge1).
```

*Proof.* 
Let $s_1$ be a large integer; the proof uses finitely many inequalities that hold for all large $s$, and $s_1$ is chosen so that they hold for $s\ge s_1$. Let $B_0:=\lbrace 1\rbrace $, $X_0:=1$. We build finite Sidon sets $B_0\subset B_1\subset\cdots$ of positive integers with $X_j:=\max B_j$, such that for $j\ge1$: the elements of $B_j\setminus B_{j-1}$ are larger than $X_{j-1}$; $[1,s_j]\subseteq\mathcal{D}(B_j)$; $\lvert B_j\rvert\le4s_j$; $X_j\le300s_j^{2.9}$.

*Stage $j$.* Write $B:=B_{j-1}$, $X:=X_{j-1}$, $k:=\lvert B\rvert$, $s:=s_j$. For $j=1$, $k=1$. For $j\ge2$, $k\le4s_{j-1}\le4s^{5/6}$. In both cases $\lvert\mathcal{D}(B)\rvert\le k^2/2\le8s^{5/3}$.

*Step 1 (the block).* Let $p$ be a prime with $2s<p<4s$ (Bertrand's postulate), $H:=\lceil s^{1.9}\rceil>8p$, $\Phi:=\mathcal{D}(B)$ and $I:=[1,s]\setminus\Phi\subseteq[1,(p-1)/2]$. Lemma 8.2(iii) gives $M\in[H,2H]$ and $J\subseteq I$ with $\mathcal{D}(C_J(M))\cap\Phi=\emptyset$ and

```math
\lvert I\setminus J\rvert\le\frac{25p\lvert\Phi\rvert}{H}\le\frac{25\cdot4s\cdot8s^{5/3}}{s^{1.9}}=800\,s^{23/30}.
```

The block $C_J(M)$ is in $[0,Mp)$, and $Mp\le2H\cdot4s\le9s^{2.9}$. Lemma 8.1 with $L:=Mp$ gives the Sidon set $B^{(1)}:=B\cup(P+C_J(M))$ with maximum $X^{(1)}\le2X+2Mp+1\le2X+19s^{2.9}$. The set $U_1:=[1,s]\setminus\mathcal{D}(B^{(1)})$ of the holes is a subset of $I\setminus J$, so $u_1:=\lvert U_1\rvert\le800s^{23/30}$.

*Step 2 (three rounds of repair).* For $r=1,2,3$ let $\Phi_r:=\mathcal{D}(B^{(r)})$, $U_r:=[1,s]\setminus\Phi_r$, $u_r:=\lvert U_r\rvert$ and $L:=\lceil s^{2.9}\rceil$. Lemma 8.3 gives $U_r'\subseteq U_r$ and a Sidon set $C_r\subset[1,L+s]$ that measures $U_r'$, with $\mathcal{D}(C_r)\cap\Phi_r=\emptyset$. Lemma 8.1 gives the Sidon set $B^{(r+1)}:=B^{(r)}\cup(P_r+C_r)$ with maximum $X^{(r+1)}\le2X^{(r)}+2(L+s)+1\le2X^{(r)}+3s^{2.9}$. Then $U_{r+1}\subseteq U_r\setminus U_r'$.

*The number of marks.* Each row that Step 1 or Step 2 adds measures a label of $[1,s]$ that was not measured before, and different rows measure different labels. So the stage adds at most $s$ rows, and all sets of the stage have at most $k+2s\le6s$ elements. Hence $\lvert\Phi_r\rvert\le18s^2$.

*The holes.* With $u_r\le s$, Lemma 8.3 gives $u_{r+1}\le(72u_r^2s^2+16u_r^4)/L\le88\thinspace u_r^2s^{-9/10}$. So

```math
u_2\le88\cdot800^2\,s^{19/30},\qquad u_3\le88^3\cdot800^4\,s^{11/30},\qquad u_4\le88^7\cdot800^8\,s^{-1/6}<1 .
```

So $U_4=\emptyset$, and $B_j:=B^{(4)}$ measures $[1,s]$.

*The induction.* $\lvert B_j\rvert\le k+2s\le4s$: for $j=1$ because $k=1$, for $j\ge2$ because $s\ge2s_{j-1}$. And $X_j=X^{(4)}\le8X^{(1)}+21s^{2.9}\le16X+173s^{2.9}$. For $j=1$ this is at most $300s^{2.9}$. For $j\ge2$, $16X\le4800\thinspace s_{j-1}^{2.9}\le4800\thinspace s^{2.9\cdot5/6}\le127s^{2.9}$. So $X_j\le300s_j^{2.9}$.

*The set.* Let $A:=\bigcup_jB_j$. Two pairs of $A$ lie in one $B_j$, so $A$ is a Sidon set. Every $n\ge1$ is at most some $s_j$, so it is a difference. For $n\le s_j$ the pair of $n$ is in $B_j$, so $R(s_j)\le X_j\le300s_j^{2.9}$. For $s_{j-1}<n\le s_j$, $j\ge2$: $a_n\le300s_j^{2.9}\le300\thinspace (2s_{j-1}^{6/5})^{2.9}<2400\thinspace n^{3.48}$. For $n\le s_1$: $a_n\le X_1$.
 ∎

*Check.* The construction, the count of the holes and the exponents are due to Astra. A Claude agent derived the hole count of Step 1, the contraction of Step 2 and the arithmetic of the exponents again, for an experiment (other family). The notes report derived the dependencies again (same family as the author). The text above is by the writer: the constants are explicit, and Lemma 8.3 treats all collisions inside the new batch by one count of equations. The second notes report refereed this text (see the start of Section 8); the two repairs in the proofs of Lemmas 8.2 and 8.3 are later. Program: `sec8_checks.py` tests Lemma 8.1, the three parts of Lemma 8.2 and Lemma 8.3 on small random instances. It also builds a small tower as an illustration: it samples multipliers, keeps the repair rows greedily and uses as many rounds as are necessary at small sizes; every set is tested for repeated differences and for coverage, and the holes after Step 1 are counted directly and compared with the deleted rows.

**Remark 8.5 (parameters; what the count gives and what it does not give).** 
(1) **[PROVED]** *Other parameters.* The same proof works for checkpoints $s_{j+1}=\lceil s_j^\lambda\rceil$, a multiplier of the size $s^{1+\beta}$ and repair centers below $s^{2+\delta}$, with $\lambda>1$ and $\delta\ge\beta>0$: Step 1 leaves $u_1\ll s^{2/\lambda-\beta}$ holes, and a round of repair gives $u_{r+1}\ll u_r^2s^{-\delta}$. If $2/\lambda-\beta<\delta$, a fixed number of rounds gives no hole for large $s$, and the result is a PDS with $R(s_j)\ll s_j^{2+\delta}$ and $a_n\ll n^{\lambda(2+\delta)}$. The conditions $\delta\ge\beta$ and $\beta+\delta>2/\lambda$ give $\delta>1/\lambda$; they give no upper bound for $\delta$ (for $\lambda=6/5$ and $\beta=\delta=2$ they hold, and the exponent is $4.8$). So the exponent for all distances that this count gives is always larger than $\lambda(2+1/\lambda)=2\lambda+1>3$, and $2\lambda+1$ is its infimum at a fixed $\lambda$: take $\beta=\delta$ just above $1/\lambda$. For each $1<\lambda<3/2$ this choice gives an exponent below $4$. With these choices both exponents approach $3$ for $\lambda\to1$. The count does not reach the exponent $3$ for all distances, and it does not give quadratic checkpoints.

(2) Theorem 8.4 gives upper bounds. We do not prove that the exponent $\limsup\log a_n/\log n$ of this set is equal to $3.48$. (An internal report had an argument for equality; the notes report found that the argument is not valid.)

(3) **[CONDITIONAL]** *The exponent $2.88$.* For $\lambda=6/5$ and $\beta=\delta=2/5$ the two exponents would be $2.4$ and $2.88<3$. Here $2/\lambda-\beta=19/15>\delta$, so the count of Step 1 gives no contraction. The repair of Step 2 contracts if Step 1 leaves at most $s^{2/5-\varepsilon}$ holes. The holes of Step 1 are exactly the labels of the deleted rows: a difference between two rows of the block is at least $M-2p>s$, the old differences are not in $I$, and the cross differences are larger than $s$. The least number of rows whose deletion removes all collisions is the least vertex cover of the *conflict graph* (the rows are the vertices; each $h\in\Phi$ that is a difference between two rows is an edge). So: if in one history, at every stage, some admissible multiplier has a conflict graph with a vertex cover of at most $s^{2/5-\varepsilon}$ rows, then there is a PDS with $a_n\ll n^{2.88}$. This hypothesis is not proved.

(4) **[COMPUTED]** *A finite experiment against the hypothesis of (3).* A Claude agent measured the conflict graph at $(\lambda,\beta)=(6/5,2/5)$ for histories that consist of one earlier block, at $19$ sizes from $s=2^6$ to $s=2^{24}$, with $4$ to $8$ trials at each size (different primes, multipliers and level maps). At $s=2^{24}$ there are $15\thinspace 728\thinspace 640$ rows and about $1.6\cdot10^8$ conflicts, and one trial has a matching of $7\thinspace 770\thinspace 655$ disjoint conflicts. A matching is a rigorous lower bound for the vertex cover of that one sampled graph. The target $s^{2/5}$ is about $776$ at this size. A fit of the lower bound over the seven sizes $2^{18},\dots,2^{24}$ gives the exponent $1.02$; an exponent above $1$ is not possible in the limit, because the cover is at most the number of rows. This is a finite experiment with one family of histories and a sample of multipliers. It does not exclude every multiplier and every history. The numbers are taken from the report of that agent; the program and the data are not in this repository, and a reader cannot run the experiment again from here.

### 8.2 One interval: clusters with few marks, and what a shell demands

By the Shell lemma (Lemma 5.2) a block has more marks than the labels of the shell $(N,2N]$ that it measures, if its differences avoid the differences of a history that measures all of $[1,N]$. Without such a history this is not so. Question 6 asks for groups of marks that measure more labels than they have marks. For one interval $[1,N]$ such groups exist, with any cap $m$ on the size of a group (Proposition 8.6), and the total number of marks has a lower bound (Proposition 8.7). For a sequence of shells there is an obstruction if the groups of different shells have no common difference (Proposition 8.8).

**Proposition 8.6 (clusters with at most $m$ marks).** 
**[PROVED]** Let $N\ge3$ be an integer, $m$ a real number with $2\le m\le N^{2/3}$, and $q$ a prime power with $4N/\sqrt m\le q<8N/\sqrt m$ (for example the power of two in this range). There are finite Sidon sets $G_1,\dots,G_c\subset\mathbb{Z}$ (*shapes*) such that:
- (i) each $G_i$ has at least $2$ and at most $m$ elements;
- (ii) the sets $\mathcal{D}(G_i)$ are pairwise disjoint and $[1,N]\subseteq\bigcup_i\mathcal{D}(G_i)$;
- (iii) the total number of elements is between $q/3$ and $9q+1$, so it has the order $N/\sqrt m$;
- (iv) at least $q/6$ of the shapes have exactly two elements;
- (v) there are integers $t_1,\dots,t_c$ such that $\bigcup_i(t_i+G_i)$ is a Sidon set with $\sum_i\lvert G_i\rvert$ elements in which every difference between two different shapes is larger than $N$. This set measures $[1,N]$ with at most $72N/\sqrt m+1$ marks.

*Proof.* 
*The Singer set.* Let $v:=q^2+q+1$ and let $S\subset\mathbb{Z}_v$ be a set with $q+1$ elements such that every non-zero residue is $\sigma-\sigma'$ for exactly one ordered pair of elements of $S$ [Sin]. From $m\le N^{2/3}$ we get $q\ge4N^{2/3}\ge4m$ and $q\ge9$. From the choice of $q$: $q\sqrt m/8<N\le q\sqrt m/4$, so $q/6<N\le q^{3/2}/8<v$. Let $W:=\lceil N^2/q\rceil$. Then $N^2/q\le qm/16\le q^2/64$, so $2W<v/2$.

*The bins.* Cut the circle $\mathbb{Z}_v$ into $b:=\lfloor v/W\rfloor$ arcs of consecutive residues (*bins*), with lengths in $[W,2W)$, and let the first bin start at a uniform random residue $\theta$. For $d\in[1,N]$ let $(\sigma_d',\sigma_d)$ be the pair of $S$ with $\sigma_d-\sigma_d'\equiv d$. Say that $d$ is *cut* if a bin starts at one of the $d$ residues $\sigma_d'+1,\dots,\sigma_d$. If $d$ is not cut, the two elements are in one bin, and $\sigma_d$ is $d$ steps after $\sigma_d'$ in that bin. Each bin starts at a uniform residue, so the probability that $d$ is cut is at most $bd/v\le d/W$. The expected number of cut labels is at most $N(N+1)/(2W)\le(N+1)q/(2N)\le q$.

*The number of marks in a bin.* Let a bin have the length $w$, and let $Y$ be its number of elements of $S$. Then $\mu:=\mathbb{E}Y=(q+1)w/v$. An ordered pair of $S$ with $\sigma'-\sigma\equiv\delta\in[1,v-1]$ is in the bin for $w-\delta$ values of $\theta$ if $\delta<w$, for $w-(v-\delta)$ values if $v-\delta<w$, and for no value otherwise; and each $\delta$ belongs to exactly one ordered pair. So $\mathbb{E}\thinspace Y(Y-1)=2\sum_{\delta=1}^{w-1}(w-\delta)/v=w(w-1)/v$. Because $(q+1)^2=v+q\ge v$, we have $\mu^2\ge w^2/v$, and the variance of $Y$ is $w(w-1)/v+\mu-\mu^2\le\mu$.

*Bins with too many marks.* Discard a bin if $Y>2\mu$. On this event $Y<2(Y-\mu)$, so $\mathbb{E}\thinspace Y^2\thinspace 1_{Y>2\mu}\le4\thinspace \mathrm{Var}\thinspace Y\le4\mu$. A discarded bin contains the pairs of at most $Y^2/2$ labels. The sum of the numbers $\mu$ over the bins is $q+1$. So the expected number of labels with a pair in a discarded bin is at most $2(q+1)$.

*The shapes.* Take a $\theta$ for which the number of labels $d\le N$ that are cut or have their pair in a discarded bin is at most $q+2(q+1)\le4q$. For each bin that is kept let $G_i$ be the set of the positions (from $0$ to $w-1$) of the elements of $S$ in the bin. A positive difference of $G_i$ is an integer of $[1,2W)\subset[1,v)$ that is congruent to $\sigma-\sigma'$ for an ordered pair of $S$. Different ordered pairs give different residues. So all positive differences of all shapes together are distinct: each shape is a Sidon set, and the sets $\mathcal{D}(G_i)$ are pairwise disjoint. A label $d\le N$ is in $\bigcup_i\mathcal{D}(G_i)$ if and only if it is not cut and its bin is kept. A kept bin has $Y\le2\mu<4(q+1)W/v<4W/q\le4N^2/q^2+4/q\le m/4+1/2$ marks, which is at most $m$.

*The holes.* Let $U:=[1,N]\setminus\bigcup_i\mathcal{D}(G_i)$; so far $\lvert U\rvert\le4q$. If $\lvert U\rvert<q/6$, delete elements of the shapes, one at a time. One deletion makes at most $m-1$ new holes, and when all elements are deleted there are $N>q/6$ holes. Stop at the first moment with $\lvert U\rvert\ge q/6$; then $\lvert U\rvert<q/6+m\le q/6+q/4$. In all cases $q/6\le\lvert U\rvert\le4q$. For each $d\in U$ add the shape $\lbrace 0,d\rbrace $, and discard the shapes with fewer than two elements. The new shapes have the difference sets $\lbrace d\rbrace $, which are disjoint from the other difference sets and from one another. This gives (i), (ii) and (iv), and the total number of elements is at least $2\lvert U\rvert\ge q/3$ and at most $(q+1)+8q$.

(v) Use the placement of the proof of Lemma 4.2 (direction $\Leftarrow$) with $N$ in the place of $T$: the minimum of each new shape is larger than the maximum so far plus the largest of $N$, the span so far and the largest diameter of a shape. That proof uses only that the sets $\mathcal{D}(G_i)$ are pairwise disjoint.
 ∎

Three limits of the proposition. (a) The positions $t_i$ of the shapes are free variables of the equations “the pair of $d$ has the difference $d$”, and at least $q/6$ of them belong to shapes with two marks. The proof shows that compatible positions exist, each one far beyond the earlier ones. It does not show that all positions in a box are compatible, and it gives no bound for the span. (b) For $m$ below an absolute constant the statement is trivial, because then $N=O(q)$ and $N$ separate pairs have the same properties. With the constants of this proof the bound $9q+1$ for the number of marks is below the trivial number $2N$ only for $m>324$; the proposition is an asymptotic statement. (c) The statement is for one interval without a history. A block of a PDS must avoid the earlier differences and must respect the deadlines $a_d\le Cd^c$ of the small labels. The proposition says nothing about that.

**Proposition 8.7 (a lower bound for the total number of marks).** 
**[PROVED]** Let $G_1,\dots,G_c$ be finite sets of integers with $m_i$ elements, $M:=\sum_im_i\ge2$ and $S_2:=\sum_im_i^2$, and suppose that $\sum_ir_{G_i}(d)=1$ for every $1\le d\le N$ (every $d\le N$ is a difference inside exactly one shape, exactly once). Put $h:=\lfloor(N+1)/2\rfloor$. Then

```math
S_2\ \ge\ \sum_{j\in\mathbb{Z}}\max\bigl(0,\;h+(M-1)(1-j^2)\bigr)\ \ge\ \tfrac43\,(h+M-1)^{3/2}(M-1)^{-1/2}-(h+M-1).
```

If every $m_i$ is at most $m$, with a real $m\ge2$, then $M\ge N/(4m^{2/3})$.

*Proof.* 
This is the proof of Theorem 3.1 with the shapes kept apart. Let $J:=[0,h-1]$, $F_i:=1_{G_i}*1_J$ and $C(t):=\sum_i\sum_xF_i(x)F_i(x+t)$. Then $C(t)=\sum_dr(d)K(d-t)$ with $r:=\sum_ir_{G_i}$ and $K(e)=(h-\lvert e\rvert)_+$. We have $r(0)=M$ and $r(d)=1$ for $1\le\lvert d\rvert\le N$. As in steps (b), (c), (d) of Theorem 3.1: $C(0)=h^2+(M-1)h$, $C(h)=h^2$ and $\sum_jC(jh)=h\sum_dr(d)=hS_2$. Step (e) holds for each $F_i$, so $C(0)-C(jh)\le j^2(C(0)-C(h))$ after summation over $i$. With $C(jh)\ge0$ this gives the first inequality, and step (g) gives the second.

Let every $m_i\le m$. Then $S_2\le mM$. Put $a:=h+M-1$ and $\rho:=a/M$. The second inequality gives $m+\rho\ge\tfrac43\rho^{3/2}$. If $\rho>2m^{2/3}$, then $\rho>3.17$ and $\tfrac43\rho^{3/2}-\rho>0.77\rho^{3/2}>0.77\cdot2^{3/2}m>m$, a contradiction. So $N/2\le h\le a\le2m^{2/3}M$.
 ∎

So the least total number of marks of shapes with at most $m$ marks that measure $[1,N]$ is between $N/(4m^{2/3})$ and $72N/\sqrt m+1$. The correct power of $m$ is **[OPEN]**. The hypothesis of Proposition 8.7 is an exact cover of $[1,N]$: for shapes that only have distinct differences (a packing) the inequality is false, as a Claude referee observed. A related question, for rulers with a fixed number of marks and all differences inside an interval, is treated in [MY]; we read its abstract only.

*Check.* Propositions 8.6 and 8.7 are due to Astra. A Claude referee derived both again, with the constant $3.85$ in the place of $4$ in Proposition 8.7, and stated the limits (a) and (b) (other family). The two notes reports derived both again (same family as the author); the second one refereed the text above. Program: `sec8_checks.py` builds the shapes of Proposition 8.6 from Singer sets of prime order for five pairs $(N,m)$ and tests (i) to (v), and it evaluates the first inequality of Proposition 8.7 on these shapes. Four of the pairs are small, and there the shapes are almost all separate pairs. For $N=1000$, $m=100$, $q=401$ the bins leave $164$ holes, and the result has $730$ marks in $228$ shapes.

**Proposition 8.8 (what a shell demands; groups without a common difference).** 
**[PROVED]** (i) Let $G$ be a finite Sidon set with $M$ elements, let $1\le r\le N$ be integers, let $E$ be the number of pairs of $G$ with difference in $(N,2N]$, and let $h(r):=\lvert\mathcal{D}(G)\cap[1,r]\rvert$. Then

```math
E\ \le\ \lceil2N/r\rceil\,\bigl(M+2h(r)\bigr).
```

The same holds for a family of Sidon sets with pairwise disjoint sets of differences, if only the pairs inside one set of the family are counted and $M$, $E$, $h(r)$ are the sums over the family.

(ii) Let $\kappa>0$, let $J>8/\kappa$ and $r\ge1$ be integers, and for $0\le i<J$ let $G^{(i)}$ be a group as in (i) with at least $\kappa2^ir$ pairs with difference in $(2^ir,2^{i+1}r]$. Suppose that no positive integer is an internal difference of two of these groups. Then at least one of the groups has more than $\kappa r/4$ elements.

*Proof.* 
(i) Cut $\mathbb{Z}$ into the intervals $[ir,(i+1)r)$, and let $n_i$ be the number of elements of $G$ in the $i$-th interval. Let $x<y$ be a pair with $N<y-x\le2N$, with $x$ in the interval $i$ and $y$ in the interval $i+j$. Then $(j-1)r<y-x<(j+1)r$, so $j\ge1$ and $j<2N/r+1$, that is $1\le j\le\lceil2N/r\rceil$. For a fixed $j$ the number of pairs is at most $\sum_in_in_{i+j}\le\sum_in_i^2$. And $\sum_in_i^2=M+2\sum_i\binom{n_i}2\le M+2h(r)$, because two elements of one interval differ by less than $r$, and different pairs have different differences. For a family, sum over its sets; the pairs inside one interval and inside one set of the family have different differences, because the sets of differences are disjoint.

(ii) Suppose that every group has at most $\kappa r/4$ elements. Apply (i) to $G^{(i)}$ with $N=2^ir$ and the same $r$: $\kappa2^ir\le2^{i+1}(M_i+2h_i(r))$, so $h_i(r)\ge\kappa r/4-M_i/2\ge\kappa r/8$. The $J$ sets of internal differences are pairwise disjoint, so $J\kappa r/8\le r$, against $J>8/\kappa$.
 ∎

Reading. In a Sidon set a difference is one pair of marks. So, if each dyadic shell has its own group of marks that measures a proportion $\kappa$ of the shell by internal pairs, and the groups of different shells have no common internal difference, then the groups cannot all be small: among $J$ consecutive shells, one group has more than $\kappa r/4$ marks, where $r$ is the size of the smallest of these shells. That is a fixed positive proportion (at least $\kappa2^{-J-1}$) of the size of its own shell. So disjoint groups with $o(N)$ marks at all large dyadic $N$ are impossible. This holds without any order of construction and without a bound for the heights.

What is not proved. (a) Part (i) gives $h(r)\ge\kappa r/6-M/2$ for a group with $E\ge\kappa N$. This says nothing for $r\le3M/\kappa$. The first draft of these notes said that a group with $o(N)$ marks must use about $r$ of the differences up to $r$ at every $r\le N$. That is false. Example (notes report): double all elements of a ruler with $o(N)$ marks that measures $[1,N]$ (Proposition 8.6). The result measures all even numbers of $(N,2N]$ and has no difference $1$. (b) One group that serves many shells is outside the hypotheses of (ii): its internal differences are shared between the scales. So Question 6 of Section 17 is open, and Question 8 is open for exponents $c\le6$.

*Check.* The inequality (i) and the obstruction (ii) are due to Astra, with the factor $\lceil2N/r\rceil+1$ and the constants $16/\kappa$ and $\kappa r/8$. A Claude referee derived them again and called (ii) a robust form of the Shell lemma (other family). The notes report corrected the conclusion that the first draft drew from (i) (same family as the author). The text above, with the factor $\lceil2N/r\rceil$, is by the writer; the second notes report refereed it. Program: `sec8_checks.py` tests (i) on random Sidon sets.

**Proposition 8.9 (a density test).** 
**[PROVED]** Let $A$ be a PDS with $a_n\le Cn^p$ for all $n$, where $p<3$. Then $A(x)=O(x^{1/3})$ does not hold: $\limsup_{x\to\infty}A(x)x^{-1/3}=\infty$.

*Proof.* 
Suppose that $A(x)\le c_0x^{1/3}$ for all $x\ge1$. Let $N$ be large. Exactly $N$ pairs $y<z$ of $A$ have $z-y\in(N,2N]$, and their tops are at most $C(2N)^p$. At most $\binom{A(4N)}2\le c_0^2(4N)^{2/3}$ of these pairs have $z\le4N$. Let $z>4N$. A partner $y$ of $z$ is in $[z-2N,z-N)\subset(z/2,z)$. By Proposition 5.1 two elements $y<y'$ of $A$ have $y'\le C(y'-y)^p$, so two elements of $(z/2,z)$ differ by more than $(z/(2C))^{1/p}$. So $z$ has at most $1+N(2C/z)^{1/p}$ partners. The number of tops is at most $A(C(2N)^p)\le c_0C^{1/3}(2N)^{p/3}=o(N)$. For $Z=2^i\cdot4N$, $i\ge0$, at most $c_0(2Z)^{1/3}$ tops are in $(Z,2Z]$, and each has at most $N(2C/Z)^{1/p}$ partners of the second kind. Because $1/3-1/p<0$, the sum over $i$ is $O(N\cdot N^{1/3-1/p})=o(N)$. So there are fewer than $N$ pairs for large $N$, a contradiction.
 ∎

This is a statement on the upper growth of $A(x)$. It is not a lower bound for $A(x)$ at every $x$ (Question 8). Due to Astra; a Claude referee derived it again (other family); writer.

### 8.3 The palette threshold in a random model, and a conditional second proof of $n^3/\log n$

In the row-shift scheme of Section 6.3 each row $i$ gets a shift $x_i$ from a palette of $K$ values, and each constraint forbids one value of $x_j-x_i$ for one pair of rows. Lemma 6.6(iii) gives an assignment if the weighted degeneracy is less than $K$. How many shifts are necessary if a row has $D$ constraints on average? In a random model the answer is about $D/(2\log D)$: a logarithm less than the degree, and not a power. The model is not the arithmetic graph of the scheme; nothing here shows that the forbidden values of the scheme are independent.

*The model.* There are $n$ rows and $m$ constraints $(i_e,j_e,g_e)$, $1\le e\le m$, with rows $i_e\ne j_e$ and a *gain* $g_e\in\mathbb{Z}/K$. An assignment $x\in(\mathbb{Z}/K)^n$ is *legal* if $x_{j_e}-x_{i_e}\ne g_e$ for every $e$. $Z$ is the number of legal assignments.

**Proposition 8.10 (first moment).** 
**[PROVED]** Fix the pairs $(i_e,j_e)$ in any way, and let the gains be independent and uniform on $\mathbb{Z}/K$. Then $\mathbb{E}Z=K^n(1-1/K)^m$. So, if $m\ge nD/2$, the probability that a legal assignment exists is at most $\exp\bigl(n(\log K-D/(2K))\bigr)$. For $D\ge2(1+\varepsilon)K\log K$ this is at most $K^{-\varepsilon n}$.

*Proof.* 
For a fixed assignment each constraint is violated with probability $1/K$, independently. So the assignment is legal with probability $(1-1/K)^m\le e^{-m/K}$. There are $K^n$ assignments, and the probability of $Z>0$ is at most $\mathbb{E}Z$.
 ∎

**Proposition 8.11 (second moment).** 
**[PROVED]** For every $\varepsilon>0$ there is a $K_0$ such that the following holds for all $K\ge K_0$ and all $D\le2(1-\varepsilon)K\log K$. Let $m=\lfloor nD/2\rfloor$, and let the constraints be independent, each with a uniform ordered pair $(i_e,j_e)$ of distinct rows and a uniform gain. Then

```math
\liminf_{n\to\infty}\ \Pr(Z>0)\ \ge\ \exp\bigl(-8(\log K)^2/K\bigr).
```

So in this model the threshold is $D=(2+o(1))K\log K$, that is $K=(1+o(1))D/(2\log D)$, in the iterated limit: first $n\to\infty$, then $K\to\infty$.

*Proof.* 
*Step 1 (two assignments).* Let $x,y$ be assignments and $z:=x-y$. Let $n_a$ be the number of rows with $z_i=a$, $p_a:=n_a/n$, and $S:=\sum_a(p_a-1/K)^2=\sum_ap_a^2-1/K\ge0$. For a uniform ordered pair of distinct rows, the probability of $z_i=z_j$ is $r:=\sum_an_a(n_a-1)/(n(n-1))=(n\sum_ap_a^2-1)/(n-1)$. A random constraint is violated by $x$ with probability $1/K$, by $y$ with probability $1/K$, and by both if and only if $x_j-x_i=y_j-y_i=g$, with probability $r/K$. So both assignments pass one constraint with probability $1-2/K+r/K$.

*Step 2 (the ratio).* $\mathbb{E}Z^2=\sum_{x,y}(1-2/K+r/K)^m$ and $(\mathbb{E}Z)^2=K^{2n}(1-1/K)^{2m}$. If $x,y$ are uniform, then $z$ is uniform on $(\mathbb{Z}/K)^n$. Because $(1-2/K+r/K)/(1-1/K)^2=1+K(r-1/K)/(K-1)^2$ and $r-1/K=(nS-(1-1/K))/(n-1)$, we get with $c_n:=mK/((n-1)(K-1)^2)$:

```math
\frac{\mathbb{E}Z^2}{(\mathbb{E}Z)^2}=\mathbb{E}_z\Bigl(1+\frac{K(r-1/K)}{(K-1)^2}\Bigr)^m\le e^{-c_n(1-1/K)}\ \mathbb{E}_z\exp(c_nnS).
```

For $n\to\infty$, $c_n\to c:=DK/(2(K-1)^2)$. We show: if $c<A$ and $2c<K$, with the number $A$ of Step 3, then $\limsup_n\mathbb{E}_z\exp(c_nnS)\le(1-2c/K)^{-(K-1)/2}$.

*Step 3 (an entropy inequality).* Let $I(p):=\sum_ap_a\log(Kp_a)$ and $A:=(\log K-1+1/K)/(1-1/K)^2$. Then $I(p)\ge A\thinspace S$. Proof: let $f(x):=x\log(Kx)-x+1/K$ on $[0,1]$. Then $f(1/K)=f'(1/K)=0$ and $f''(x)=1/x$, so $f(x)=(x-1/K)^2\int_0^1(1-t)\thinspace (1/K+t(x-1/K))^{-1}dt$. The integral decreases in $x$, so it is at least its value at $x=1$, which is $f(1)/(1-1/K)^2=A$. Sum $f(p_a)\ge A(p_a-1/K)^2$ over $a$; and $\sum_af(p_a)=I(p)$.

The vector $(n_a)$ is the *type* of $z$. The probability of a type is $\frac{n!}{\prod_an_a!}K^{-n}\le\exp(-nI(p))$, because $\frac{n!}{\prod n_a!}\prod_ap_a^{n_a}\le1$.

*Step 4 (types far from uniform).* Let $\eta>0$. There are at most $(n+1)^K$ types. A type with $S\ge\eta$ gives to $\mathbb{E}_z\exp(c_nnS)$ at most $\exp(-nI(p)+c_nnS)\le\exp(-n(A-c_n)\eta)$. Because $c<A$, the sum over these types tends to $0$.

*Step 5 (types near uniform).* Let $\eta$ be so small that $\tau:=K\sqrt\eta\le1/2$ and $c/K<(1-\tau/3)/2$. Let $S<\eta$, and write $p_a=(1+\delta_a)/K$; then $\lvert\delta_a\rvert\le\tau$. For $\delta>-1$ we have $(1+\delta)\log(1+\delta)\ge\delta+\delta^2/2-\delta^3/6$ (the difference is $0$ at $\delta=0$, and its derivative $\log(1+\delta)-\delta+\delta^2/2$ has the sign of $\delta$). With $\sum_a\delta_a=0$ this gives $I(p)\ge\frac1{2K}\sum_a\delta_a^2(1-\delta_a/3)\ge(1-\tau/3)\frac K2S$. Let $\chi^2:=nKS=\sum_a(n_a-n/K)^2/(n/K)$. Then $nI(p)\ge(1-\tau/3)\chi^2/2$ and $c_nnS=(c_n/K)\chi^2$.

For these types every $n_a$ is at least $n/(2K)$. Stirling's bounds $\sqrt{2\pi}\thinspace k^{k+1/2}e^{-k}\le k!\le e\thinspace k^{k+1/2}e^{-k}$ give for the probability of such a type the bound $C_Kn^{-(K-1)/2}\exp(-nI(p))$ with $C_K:=e(K/\pi)^{K/2}$. The types with $j\le\chi^2<j+1$ have $\lvert n_a-n/K\rvert<\sqrt{(j+1)n}$ for every $a$, and a type is fixed by $n_1,\dots,n_{K-1}$; so there are at most $(3\sqrt{(j+1)n})^{K-1}$ of them. Hence the types with $S<\eta$ and $j\le\chi^2<j+1$ give together at most

```math
C_K\,3^{K-1}(j+1)^{(K-1)/2}\exp\Bigl(\frac{c_n}K(j+1)-\frac{1-\tau/3}2\,j\Bigr).
```

For large $n$, $c_n/K$ is less than a fixed number below $(1-\tau/3)/2$. So the sum of these bounds over $j\ge T$ is at most a number $\epsilon_T$ that does not depend on $n$, with $\epsilon_T\to0$ for $T\to\infty$.

By the central limit theorem for the multinomial distribution (the theorem of Pearson), $\chi^2$ converges in distribution to a chi-square variable $\chi^2_{K-1}$ with $K-1$ degrees of freedom. So for a fixed $T$ the part of $\mathbb{E}_z\exp(c_nnS)$ with $\chi^2<T$ converges to $\mathbb{E}\exp((c/K)\chi^2_{K-1})1_{\chi^2_{K-1}<T}\le(1-2c/K)^{-(K-1)/2}$. With Step 4 and the bound $\epsilon_T$ this proves the claim of Step 2.

*Step 6 (the end).* Let $\rho:=e^{-c(1-1/K)}(1-2c/K)^{-(K-1)/2}$. Because $-\log(1-y)\le y+y^2/(2(1-y))$ for $0\le y<1$, we get $\log\rho\le c^2/(K-2c)$. Let $D\le2(1-\varepsilon)K\log K$. Then $c\le(1-\varepsilon)\log K\cdot K^2/(K-1)^2$. For $K\ge K_0(\varepsilon)$ this is less than $A=(\log K-1+1/K)K^2/(K-1)^2$, and $c\le2\log K\le K/4$. So $\log\rho\le8(\log K)^2/K$. By the Cauchy–Schwarz inequality, $\Pr(Z>0)\ge(\mathbb{E}Z)^2/\mathbb{E}Z^2$, and the limit inferior of the right side is at least $1/\rho$.
 ∎

*Check.* Both propositions are due to Astra. The notes report derived the overlap formula, the entropy inequality and the limit again (same family as the author). The writer derived the proof again and wrote out Steps 4 to 6 with the explicit counts (other family for the argument); the second notes report refereed that text. The result is a statement in the iterated limit; it gives no probability one at a fixed $K$. Program: `sec8_checks.py` compares $\mathbb{E}Z$ and the formula of Step 1 with exact enumeration for small $n$ and $K$. The source report says that Dani, Moore and Olson have a sharper threshold for a model with independent uniform permutations of the colours [DMO]; we did not read that paper.

**Lemma 8.12 (a sufficient colouring lemma).** 
**[PROVED]** (from one cited theorem) Let the rows be $1,\dots,n$ and the palette $[0,K)$. For each pair of rows $i<j$ let a finite set of integers be given, the forbidden values of $x_j-x_i$ (*gains*). The *candidate graph* $\mathcal H$ has the vertices $(i,x)$, $0\le x<K$, and an edge between $(i,x)$ and $(j,x')$ if $x'-x$ is a gain of the pair. The *exceptional graph* has the rows as vertices and the pairs with two or more gains as edges, with the number of gains as weight. Let $b,C\ge1$ be integers and $\varepsilon>0$. There is a $d_0$ such that for every $d\ge d_0$: if $\mathcal H$ has maximum degree at most $d$, two distinct vertices of $\mathcal H$ have at most $C$ common neighbours, every non-empty induced subgraph of the exceptional graph has a vertex of weighted degree at most $b$, and

```math
\lfloor K/(b+1)\rfloor\ \ge\ (1+\varepsilon)\,d/\log d,
```

then there is an assignment $x\in[0,K)^n$ with no forbidden value.

*Proof.* 
Remove a row of least weighted degree from the exceptional graph, again and again, and treat the rows in the opposite order. Give row $i$ a residue $c_i$ modulo $b+1$ such that $c_i-c_j$ is not congruent to a gain of the pair, with its sign, for every exceptional neighbour $j$ that has a residue already. These neighbours forbid at most $b$ residues, so a residue is free. Restrict the palette of row $i$ to the values $x\equiv c_i\pmod{b+1}$; at least $\lfloor K/(b+1)\rfloor$ values remain. Let $\mathcal H'$ be the candidate graph on the restricted palettes. Between two rows of an exceptional pair $\mathcal H'$ has no edge. Between two other rows there is at most one gain, so the edges are a matching. The palette of a row is an independent set. So $\mathcal H'$ is a DP-cover, in the sense of [ABD], of the graph on the rows in which two rows are adjacent if $\mathcal H'$ has an edge between their palettes. Its maximum degree is at most $d$, and it contains no complete bipartite graph $K_{2,C+1}$. Corollary 1.7 of [ABD] says: for every bipartite graph $F$ and every $\varepsilon>0$ there is a $d_0$ such that, for $d\ge d_0$, a DP-cover whose cover graph is $F$-free and has maximum degree at most $d$, with lists of at least $(1+\varepsilon)d/\log d$ colours, has a proper colouring. A proper colouring is one value for each row with no edge of $\mathcal H'$ between the chosen values: an assignment with no forbidden value.
 ∎

*Check.* The lemma is due to Astra. The notes report compared the hypotheses with the published statement (same family as the author). The writer read the statement of Corollary 1.7 and the definition of a DP-cover in [ABD] and derived the reduction again (other family). The proof of [ABD] was not checked.

**Remark 8.13 (a conditional second proof of $n^3/\log n$).** 
**[CONDITIONAL]** Take the row-shift scheme with $M$ of the order $N^{3/2}$, $q$ of the order $N$ and the palette $K=\lceil A_0\sqrt N/\log N\rceil$. Suppose that for one infinite history, at every dyadic stage, the candidate graph has maximum degree at most $L_0\sqrt N$, at most $C$ common neighbours for two vertices, and an exceptional graph of weighted degeneracy at most $b$, with fixed $L_0,C,b$. Then Lemma 8.12 gives the shifts, if $A_0$ is large, and the proof of Lemma 6.6(iv) gives a stage maximum $O(qMK)=O(N^3/\log N)$ and a PDS with $a_n\ll n^3/\log n$. This would be a second proof of the known bound, from a published colouring theorem. It is conditional. **[COMPUTED]** (reported by the source; no program here) The three quantities were measured by Astra at four stages, $N=1024,\dots,8192$, with the palette $\lceil N^{3/8}\rceil$ of the experiment of Section 6.3, which is not the palette of this remark: the maximum degree of $\mathcal H$ was $11,15,16,22$; the largest number of common neighbours was $2,3,3,3$; the exceptional degeneracy was $2$ at all four stages. No proof exists that the three bounds hold in one infinite history, and a rule that makes them hold again at the next stage is missing. At best this route gives the known logarithm. The program of this measurement is not in this repository.

### 8.4 A perfect difference set with sparse shells; a negative answer to Question 8 for exponents above $8$

Question 8 asks if a polynomial envelope $a_n\le Cn^c$ forces $A(x)\ge x^{1/c-o(1)}$ at every $x$. For every $c>8$ the answer is no (Theorem 8.15); Theorem 10.7 has the general form, with every $c>6$. The set of the theorem also has checkpoints $T$ with only $O(T^{2/3})$ marks below $R(T)$; so a number of marks $A(R(N))\ge\delta N$ at all checkpoints is not forced by a polynomial envelope alone. For $c\le3$, the range that matters for $\alpha$, the theorem says nothing.

**Lemma 8.14 (a ruler for one interval that avoids a given set of differences).** 
**[PROVED]** Let $T\ge100$ be an integer, $q$ a prime power with $T^{2/3}\le q\le2T^{2/3}$, and $\Phi$ a set of $f$ positive integers. Put

```math
J:=20q+12fT/q,\qquad K_0:=q+1+2J,\qquad H:=2K_0^3+4K_0^2+4K_0f+6K_0+T .
```

Then there is a Sidon set $C\subset[0,H]$ with at most $K_0$ elements, $\mathcal{D}(C)\cap\Phi=\emptyset$ and $[1,T]\setminus\Phi\subseteq\mathcal{D}(C)$.

*Proof.* 
*Step A (a Singer lift without heavy bins).* Let $v:=q^2+q+1$ and let $S\subset\mathbb{Z}_v$ be a Singer set as in the proof of Proposition 8.6. We have $q\ge18$ and $v>q^2\ge T^{4/3}>4T$. Cut $\mathbb{Z}_v$ into $\lfloor v/T\rfloor$ bins of consecutive residues with lengths in $[T,2T)$; the first bin starts at a uniform random residue $\theta$. The *position* of a residue $x$ is the integer of $[0,v)$ congruent to $x-\theta$; the bins are intervals of positions. For a bin of length $w$ let $Y$ be its number of elements of $S$ and $\mu:=(q+1)w/v$. As in the proof of Proposition 8.6 (which needs $w<v/2$), $\mathbb{E}\thinspace Y^2\thinspace 1_{Y>2\mu}\le4\mu$. Call a bin *heavy* if $Y>2\mu$, and *light* otherwise. Any two of the numbers $\mu$ differ by a factor of at most $2$.

For $d\le T$ let $(\sigma_d',\sigma_d)$ be the pair of $S$ with $\sigma_d-\sigma_d'\equiv d$. Say that $d$ is *cut* if $\theta$ is one of the $d$ residues $\sigma_d'+1,\dots,\sigma_d$; the probability is $d/v$. If $d$ is not cut, the positions of the pair differ by $d$, so the two elements are in one bin or in two consecutive bins. Let $S_1$ be the set of the positions of the elements of $S$ in light bins. It is a Sidon set in $[0,v)$, because different ordered pairs of $S$ have different residues of their differences. A label $d\le T$ is in $\mathcal{D}(S_1)$ if it is not cut and no element of its pair is in a heavy bin. The number of pairs of $S$ in one heavy bin is at most $Y^2/2$. For two consecutive bins with $Y$ and $Y'$ elements, of which at least one is heavy, the number of pairs with one element in each is at most $YY'$. If both are heavy, $YY'\le(Y^2+Y'^2)/2$. If only the first is heavy, $Y'\le2\mu'\le4\mu<2Y$, so $YY'\le2Y^2$. So each heavy bin is charged at most $\tfrac12Y^2+2\cdot2Y^2$ in all, and the expected number of labels that are lost in this way is at most $4.5\cdot4\sum\mu=18(q+1)$. The expected number of cut labels is $T(T+1)/(2v)\le q$, because $v>q^2\ge T^{4/3}$. Take a $\theta$ for which at most $19q+18\le20q$ labels $d\le T$ are not in $\mathcal{D}(S_1)$.

An element of $S_1$ has all elements of $S_1$ within the distance $T$ in its own bin and the two bins next to it. These are light or empty, and a light bin has at most $2\mu<4T(q+1)/v<4T/q$ elements. So an element of $S_1$ has fewer than $12T/q$ elements of $S_1$ within the distance $T$.

*Step B (the history).* For each $h\in\Phi\cap\mathcal{D}(S_1)$ delete one element of the pair of $h$. Let $S_2$ be the result. Then $\mathcal{D}(S_2)\cap\Phi=\emptyset$. There are at most $f$ deletions, and one deletion removes fewer than $12T/q$ differences up to $T$. So the set $U$ of the labels $d\le T$ that are not in $\Phi\cup\mathcal{D}(S_2)$ has at most $J$ elements.

*Step C (pairs for the holes, in one interval).* Treat the $d\in U$ in turn. Let $S\subset[0,H]$ be the current Sidon set, with $k$ elements and $\mathcal{D}(S)\cap\Phi=\emptyset$. If $d\in\mathcal{D}(S)$, do nothing. If not, we add $\lbrace t,t+d\rbrace $ for an integer $t\in[0,H-T]$. The new differences are $d$ and the $2k$ numbers $\lvert t+e-a\rvert$ with $e\in\lbrace 0,d\rbrace $, $a\in S$. The value $t$ is excluded in three cases. (1) $t$ or $t+d$ is in $S$: at most $2k$ values. (2) Some $\lvert t+e-a\rvert$ is in $\Phi\cup\mathcal{D}(S)\cup\lbrace d\rbrace $: at most $2\cdot2k\cdot(f+k^2/2+1)$ values. (3) Two of the $2k$ numbers are equal. If $t+e-a=t+e'-a'$ with $(e,a)\ne(e',a')$, then $e\ne e'$ and $a-a'=\pm d$, which is impossible because $d\notin\mathcal{D}(S)$. If $t+e-a=-(t+e'-a')$, then $2t=a+a'-e-e'$: at most $(2k)^2$ values. So at most $2k^3+4k^2+4kf+6k$ values are excluded. Because $k\le K_0$, this is less than $H-T+1$, and a value $t$ exists. The new set is a Sidon set in $[0,H]$ whose differences avoid $\Phi$. The start is $S=S_2\subset[0,v)\subset[0,H]$, and at most $J$ pairs are added. So the number of elements is never more than $q+1+2J=K_0$.
 ∎

**Theorem 8.15 (sparse shells).** 
**[PROVED]** Let $\varepsilon>0$. There are a perfect difference set $A$ and a constant $C$ such that:
- (i) $a_n\le C\thinspace n^{8+\varepsilon}$ for all $n\ge1$;
- (ii) $A(x)\le100\thinspace x^{2/(3(8+\varepsilon))}$ for infinitely many $x$;
- (iii) $A(R(T))\le100\thinspace T^{2/3}$ for infinitely many $T$.

With $c:=8+\varepsilon$, statement (ii) is $A(x)\le100\thinspace x^{2/(3c)}$, and $2/(3c)<1/c$. So $a_n\le Cn^c$ for all $n$ does not imply $A(x)\ge x^{1/c-o(1)}$ for all $x$, for any $c>8$.

*Proof.* 
Let $\lambda:=4+\varepsilon/2$. Let $s_0:=1$, let $s_1$ be a large integer, and $s_{j+1}:=\lceil s_j^\lambda\rceil$ for $j\ge1$. Let $B_0:=\lbrace 1,2\rbrace $. We build finite Sidon sets $B_0\subset B_1\subset\cdots$ of positive integers such that for $j\ge0$: $[1,s_j]\subseteq\mathcal{D}(B_j)$; $\lvert B_j\rvert\le100s_j^{2/3}$; $X_j:=\max B_j\le3\cdot10^6s_j^2$; the elements of $B_j\setminus B_{j-1}$ are larger than $X_{j-1}$. This holds for $j=0$.

*Stage $j\ge1$.* Write $B:=B_{j-1}$, $X:=X_{j-1}$, $s:=s_{j-1}$, $T:=s_j$. Then $T\ge s^\lambda$, and $T\ge s_1$ is as large as the following inequalities need. Let $\Phi:=\mathcal{D}(B)$, so $f:=\lvert\Phi\rvert\le5000s^{4/3}$, and let $q$ be the power of two with $T^{2/3}\le q<2T^{2/3}$. Because $\lambda>4$, we have $60000\thinspace s^{4/3}\le T^{1/3}$. Then $12fT\le T^{4/3}\le q^2$, so in Lemma 8.14 $J\le21q$ and $K_0\le44q\le88T^{2/3}$. Also $2K_0^3\le1362944\thinspace T^2$ and $4K_0f\le30T$, so $H\le1.4\cdot10^6T^2$. Let $C$ be the set of Lemma 8.14, and $B_j:=B\cup(P+C)$ with $P:=X+\max(X,H)+1$. By Lemma 8.1, $B_j$ is a Sidon set. It measures $[1,T]$, because a label $d\le T$ is in $\Phi$ or in $\mathcal{D}(C)$. Its number of elements is at most $100s^{2/3}+88T^{2/3}\le100T^{2/3}$, and $X_j\le2X+2H+1\le6\cdot10^6s^2+2.8\cdot10^6T^2+1\le3\cdot10^6T^2$.

*The set.* $A:=\bigcup_jB_j$ is a perfect difference set, as in Theorem 8.4. (i) For $s_{j-1}<n\le s_j$ with $j\ge2$: $a_n\le X_j\le3\cdot10^6s_j^2\le3\cdot10^6(2s_{j-1}^\lambda)^2<1.2\cdot10^7n^{2\lambda}$, and $2\lambda=8+\varepsilon$. For $n\le s_1$, $a_n\le X_1$. (iii) $R(s_j)\le X_j$, and the elements of $A$ up to $X_j$ are the elements of $B_j$; so $A(R(s_j))\le100s_j^{2/3}$. (ii) Let $j\ge2$, and let $P$ be the translation of stage $j$. All elements of $A\setminus B_{j-1}$ are at least $P$, so $A(P-1)=\lvert B_{j-1}\rvert\le100s^{2/3}$ with $s=s_{j-1}$. And $P-1\ge H\ge2K_0^3\ge2(q+1)^3>T^2\ge s^{2\lambda}$. So $s\le(P-1)^{1/(2\lambda)}$, and $A(x)\le100x^{1/(3\lambda)}$ for $x=P-1$.
 ∎

The height just before a new block is the place where the set is sparse. The construction does not reach exponents $c\le8$: Step B of the lemma needs $\lambda>4$, and the block has the span $T^2$.

*Check and credit.* The first example of this kind is due to a Claude referee agent (the referee of Astra's sixth round): a set with $a_n\le300n^{24}$ for all large $n$ and $A(x)\le5x^{1/36}$ for infinitely many $x$. It uses a stage ratio $9$, the bound $6\sqrt T$ for the labels that one deleted mark removes, and pairs at successive remote positions (span $T^{8/3}$). The second notes report (GPT-6.2 Astra, other family) checked that proof and gave the improvement to $8+\varepsilon$: the bound $O(1+T/q)$ for the labels that one deleted mark removes, from bins without heavy load, and the repair pairs inside one interval of length $O(q^3)$. The writer derived the improved result again and wrote Lemma 8.14 and the proof above, with a count of the lost labels that differs from the referee's in details (the cut is the start of the first bin; explicit constants). This text has no referee pass. Program: `sec8_checks.py` runs the three steps of Lemma 8.14 for $T=300$, $q=47$ and two sets $\Phi$, and tests the result and the bounds $J$, $K_0$, $H$.

### 8.5 Reported, proof not included

**[REPORTED]** The statements of this list are in internal reports of this project, with proofs. The proofs are not included here, and a reader cannot check them from this text. No statement of the list is used in these notes, and none of them gives a bound for all distances.

- A lower bound for two close checkpoints: for a PDS and $N<M$ with $X:=R(N)<M$, $A(R(M))\ge(M-X)/(1+(M-X)/N)$ (Astra).
- In the model of Proposition 8.10, for a fixed graph of maximum degree $\Delta\to\infty$ with a number of rows that is polynomial in $\Delta$, with independent uniform cyclic gains and a prescribed order of the rows, a greedy rule finds a legal assignment with high probability for $K\ge(1+\varepsilon)\Delta/\log\Delta$ (Astra).
- A certificate that forbids every difference between two rows of the new block from every residue class modulo the old multiplier $M$ that an old difference occupies needs $M\gg q^2$, where $q$ is the old checkpoint, if a linear number of new rows is necessary (Astra; a Claude agent derived the proof again).
- A count of the translations of a shape that are excluded by a set of reserved differences, and the span $O(N^3/\sqrt m)$ for the ruler of Proposition 8.6 (Astra; a Claude referee derived the count again).

## 9. The lower side: covering and separation do not give $n^2$

The known lower bound is $a_n\gg n^2/\log n$ for infinitely many $n$ (Section 1.1). Question 5 asks for $n^2$ without the logarithm. This section shows that two of the three properties of a PDS are not sufficient for that. Let $B\subset\mathbb{N}$ and let $\Phi$ be a function.

- (H1) *Covering*: every $n\ge1$ is a difference of two elements of $B$, at least once.
- (H2) *Separation*: every pair $y<z$ of $B$ has $z\le\Phi(z-y)$.

A PDS with $a_n\le\Phi(n)$ for all $n$ has both properties (Proposition 5.1). The third property of a PDS is uniqueness.

### 9.1 A set with covering and separation and tops $o(n^2)$

**Theorem 9.1 (covering and separation with small tops).** 
**[PROVED]** (a) For every $\varepsilon>0$ there are a set $B\subset\mathbb{N}$ with (H1) and a constant $C_\varepsilon$ such that every pair $y<z$ of $B$ has $z\le\max(\varepsilon(z-y)^2,\thinspace C_\varepsilon)$.

(b) There are one set $B\subset\mathbb{N}$ with (H1) and a function $\Phi$ with $\Phi(n)=o(n^2)$ such that every pair $y<z$ of $B$ has $z\le\Phi(z-y)$.

(c) In (a) and (b) the sequence of the gaps of $B$ is strictly increasing. In (b) the set of the gaps has density $0$.

(d) In (a), for every fixed $m$, the set of the $n$ with fewer than $m$ representations $n=z-y$ has density $0$.

*Proof.* 
*The construction.* Let $\delta:\mathbb{N}\to(0,\tfrac12]$ be non-increasing. For $i\ge1$ let the *run* $\mathrm{Run}_i$ be the set of the $\lfloor\delta(i)2^i\rfloor$ integers from $2^i$ on. The runs are pairwise disjoint. Call $n$ *covered* if $n$ is a sum of one or more consecutive integers that are all in one run. Let $U$ be the set of the positive integers that are not covered, let $G$ be the union of $U$ and of all runs, with the elements $g_1<g_2<\cdots$, and let $B:=\lbrace b_k:k\ge0\rbrace $ with $b_k:=1+g_1+\cdots+g_k$. An element of a run is covered, so $U$ is disjoint from the runs. The elements of one run are consecutive integers, all in $G$; so they are consecutive terms of the sequence $(g_k)$.

*(H1).* If $n\in U$, then $n=g_k=b_k-b_{k-1}$ for some $k$. If not, $n$ is a sum of consecutive integers of one run. These are consecutive terms $g_{l+1},\dots,g_k$, and $n=b_k-b_l$.

*The tops.* Let $b_l<b_k$ and $n:=b_k-b_l$. Then $g_k\le n$, and because $(g_k)$ is increasing, $b_k\le1+S(n)$ with $S(n):=\sum_{g\in G,\thinspace g\le n}g$. The run $i$ has at most $\delta(i)2^i$ elements, all less than $(1+\delta(i))2^i$. With $U(n):=\lvert U\cap[1,n]\rvert$:

```math
S(n)\ \le\ \sum_{2^i\le n}\delta(i)(1+\delta(i))\,4^i\ +\ n\,U(n). \tag{9.1}
```

*A sufficient test for “covered”, for a constant $\delta$.* Let $p$ be an odd prime that divides $n$, and $c:=n/p$. The $p$ consecutive integers with the middle $c$ have the sum $n$. Let $h$ be the power of two with $h\le c<2h$, and $c=(1+\theta)h$. These integers are in the run of $h$ if $(p-1)/2\le\theta h$ and $\theta h+(p-1)/2\le\lfloor\delta h\rfloor-1$. Both hold if $\delta/4\le\theta\le\delta/2$ and $h\ge\max(2p,8)/\delta$. Let $I:=[\log_2(1+\delta/4),\log_2(1+\delta/2)]\subset(0,1)$ and let $w$ be its length. The condition on $\theta$ is: the fractional part of $\log_2n-\log_2p$ is in $I$. So $n$ is covered if

```math
p\mid n,\qquad\lbrace \log_2p\rbrace \in\lbrace \log_2n\rbrace -I\pmod1,\qquad n\ge4p\max(2p,8)/\delta. \tag{9.2}
```

*The set $U$ has density $0$, for a constant $\delta$.* Cut the circle $\mathbb R/\mathbb{Z}$ into $\ell:=\lceil2/w\rceil$ cells of the length $1/\ell\le w/2$. Every arc of the length $w$ contains a whole cell. By the prime number theorem the number of primes $p$ with $2^{k+a}\le p<2^{k+b}$ is asymptotic to $(2^b-2^a)2^k/(k\ln2)$ for fixed $0\le a<b\le1$. So the sum of $1/p$ over the odd primes with $\lbrace \log_2p\rbrace $ in a fixed cell diverges. Let $e>0$ and $m\ge1$. For each cell choose $m$ pairwise disjoint finite sets of odd primes of the cell such that for each set $\prod_p(1-1/p)\le e/(m\ell)$. The integers that are divisible by no prime of a given set have the density $\prod_p(1-1/p)$. So the set $F$ of the integers that have, for every cell, a divisor in each of its $m$ sets, has a density of at least $1-e$. Let $n\in F$ be larger than the bound of (9.2) for all the chosen primes. The arc $\lbrace \log_2n\rbrace -I$ contains a cell, and $n$ has $m$ different prime divisors $p$ with $\lbrace \log_2p\rbrace $ in that cell. By (9.2) each of them gives a representation of $n$ as a sum of $p$ consecutive integers of one run. So the upper density of $U$ is at most $e$, for every $e>0$; and the $n$ with fewer than $m$ representations have an upper density of at most $e$, because different lengths $p$ give different pairs. This proves (d) when (a) is proved.

(a) Let $\delta$ be the constant $\min(\tfrac12,\varepsilon/3)$. By (9.1), $S(n)\le\tfrac43\delta(1+\delta)n^2+nU(n)\le2\delta n^2+o(n^2)$. Let $n_0$ be such that $1+S(n)\le3\delta n^2$ for $n\ge n_0$. For a pair with $n<n_0$, $b_k\le1+S(n)\le1+S(n_0)=:C_\varepsilon$.

(b) For $s\ge1$ let $d_s:=2^{-s}$. By the argument above with the constant $d_s$, $m=1$ and $e=d_s$, there are a periodic set $F_s$ of density at least $1-d_s$ and a number $n_s$ such that every $n\in F_s$ with $n\ge n_s$ is covered by a run of the width $\lfloor d_sh\rfloor$ at a power of two $h\le n$. Choose integers $K_1<K_2<\cdots$ such that $2^{K_s}\ge n_s$ and such that for every $k\ge K_s$ at most the proportion $2d_s$ of the integers of $[2^k,2^{k+1})$ is outside $F_s$. Let $\delta(i):=\tfrac12$ for $i<K_1$ and $\delta(i):=d_s$ for $K_s\le i<K_{s+1}$. Let $n\in[2^k,2^{k+1})$ with $K_s\le k<K_{s+1}$ and $n\in F_s$. Its run is at a power of two $2^i\le n$, so $i\le k$ and $\delta(i)\ge d_s$: the run of the construction contains the run of the width $\lfloor d_s2^i\rfloor$. So $n$ is covered. Hence the proportion of $U$ in $[2^k,2^{k+1})$ is at most $2d_s$, and $U(n)=o(n)$. Because $\delta(i)\to0$, the first sum of (9.1) is $o(n^2)$. So $\Phi(n):=1+S(n)=o(n^2)$.

(c) The gaps are the $g_k$. In (b) the runs have density $0$, because $\delta(i)\to0$, and $U$ has density $0$.
 ∎

**Corollary 9.2 (the scope of counting arguments).** 
**[PROVED]** No argument that uses only (H1) and (H2) proves $\limsup_na_n/n^2>0$ for every PDS. A proof of that statement must use the uniqueness of the representation, or a consequence of it that the sets of Theorem 9.1 do not have.

By (d) the sets of Theorem 9.1(a) are far from unique representation. The corollary does not say that every count of pairs by their height fails: a count can use a consequence of uniqueness.

*What the known lower bound uses.* **[REPORTED]** The referee of this section inspected the public proof of the bound $n^2/\log n$ (the sketch in the forum thread and one file of the Lean sources of [LB]) and reports: the published theorem and its counting identity use uniqueness, but only in the direction of an injection of the labels into the counted pairs; with that change the proof gives the same bound for every set with (H1) and (H2). The referee did not compile a changed Lean file, and the writer did not check this report. If it is correct, the least order of $\Phi$ for (H1) and (H2) is between $n^2/(2\ln2\thinspace \ln n)$ and $o(n^2)$.

*Relation to Erdős problem 359 [EP].* The relaxed problem is not Erdős problem 359. Problem 359 is about one greedy sequence for each first term (for the first term $1$: each term is the least integer that is not a sum of consecutive earlier terms; this is the sequence $1,2,4,5,8,10,14,15,\dots$ of MacMahon [MacM]). Theorem 9.1 allows every increasing sequence of gaps, and (H1) with (H2) does not need sorted gaps at all. There is an implication in one direction only: if the greedy sequence has density $0$, it is another example for Theorem 9.1(b), by the estimate $S(n)\le nG(n)$. **[COMPUTED]** (reported; no program here) For the greedy sequence up to $4\cdot10^8$ the tops are about $0.55\thinspace n^2\ln\ln n/\ln n$, and $52\thinspace \%$ of the integers have two or more representations.

*Literature.* We did not find Theorem 9.1 in the literature. The problem is MacMahon's (1923) [MacM]: to measure every integer by two marks of a rod, with segments of increasing lengths. Porubský (1977) [Por] studied the general class of increasing sequences whose consecutive sums give every positive integer; we could not consult that paper, nor Meijer (1974) [Mei] and Andrews (1975) [And], in full. Our construction is close in method to the block-and-repair strategy in the public discussion of Erdős Problem 358 (February 2026) [EP], [T358]: blocks of consecutive integers at dyadic scales, a representation of a typical integer through a divisor, and a separate repair of the exceptions. We make no priority claim. Three facts limit what the theorem says.

- *A trivial baseline.* The set with the gaps $1,2,3,\dots$ (the triangular numbers plus one) has (H1), and every pair with the difference $n$ has its top at most $1+n(n+1)/2$. So part (a) with a fixed constant $\varepsilon\ge\tfrac12$ is trivial. The content of the theorem is $\varepsilon\to0$ in (a) and $o(n^2)$ in (b).
- *The gap form.* Part (b) with (c) says: there is an increasing sequence of positive integers of density $0$ whose sums of consecutive terms give every positive integer. Every such sequence gives (b), by the estimate $S(n)\le nG(n)$. Compare the question of Erdős and Graham [EG, p. 59]: is there a sequence $1\le a_1<a_2<\cdots$ such that the number of representations of $n$ as a sum of consecutive terms is always positive, and can it tend to infinity? No condition on the density is in that question, and for the first part the sequence of all integers is an answer.
- *The relation to Problem 358.* The note [T358] has a set $A$ in which every large $n$ is a sum of consecutive elements in $\gg\log n$ ways. Its first page has the bound $\sum_{n\le x}r_A(n)\le x\log x+O(x)$ for every set, because the sums that start at $a$ are at least $a$ apart. The same count gives $o(x\log x)$ for a set of density $0$. So a set with $\gg\log n$ representations of every large $n$ does not have density $0$, and a set of density $0$ does not have that many representations: neither result contains the other.

As far as we know, the reading “covering and separation cannot give a lower bound of the order $n^2$” (Corollary 9.2) is not in the literature; it is a statement on a method of proof.

*Check.* The proof of Theorem 9.1 with parts (a), (b), (c) is by a Claude agent, with a longer proof of the density statement (a theorem of Turán–Kubilius type and a walk on the circle). The referee (GPT-6.2 Astra, other family) accepted it, gave the shorter proof with cells of primes that is used above, and added (d). The writer derived the proof above again; it differs from the referee's in one detail (disjoint finite sets of primes and exact densities in the place of a variance bound). The third notes report derived the printed proof again. Program: `v2_checks.py` builds the set for $\delta=\tfrac12,\tfrac14$ up to $2^{15}$ and tests (H1), the test (9.2) and the bound $b_k\le1+S(n)$.

### 9.2 What uniqueness gives: a remark on MacMahon, and a conditional bound

**Remark 9.3 (MacMahon's observation; no PDS has increasing gaps).** 
**[CITED]** MacMahon [MacM, p. 653] gives the segments $1,2,4,5,8,10,14,\dots$ and writes that every integer is a sum of consecutive segments, “but the formation is not in every case unique. The earliest example occurs in regard to the number 29 which appears as $2+4+5+8+10$ and as $14+15$.” So the repeated sum at $29$, and the fact that no smaller integer has two representations in his sequence, are his.

**[PROVED]** Our only addition is one line: uniqueness forces the greedy choice. Let $g_1<g_2<\cdots$ be positive integers such that every positive integer is a sum of consecutive terms, and suppose that every $n\le29$ has exactly one representation. Let $h\le29$ be the least positive integer that is not a block sum of $g_1,\dots,g_k$ (for $k=0$, $h=1$). A block with a later term has a sum of at least $g_{k+1}$, so $g_{k+1}\le h$. If $g_{k+1}<h$, then $g_{k+1}$ is also a block sum of earlier terms: two representations. So $g_{k+1}=h$. This forces the first terms $1,2,4,5,8,10,14,15$ of MacMahon's sequence, and $29$ has two representations. Hence: every increasing sequence whose consecutive sums give all positive integers has an integer $n\le29$ with two representations, and no PDS has a strictly increasing sequence of gaps. (A PDS with two equal gaps does not exist.)

The program `v2_checks.py` computes the first terms and the first repeated sum again. So a PDS whose gaps follow the sorted profile must have local disorder.

**Proposition 9.4 (a conditional quadratic lower bound).** 
**[PROVED]** Let $x_0<x_1<\cdots$ be positive integers such that every $n\ge1$ is a difference $x_k-x_l$ for at least one and at most finitely many pairs. Let $T(n)$ be the largest top $x_k$ of a pair with difference $n$, and $C:=\limsup_nT(n)/n^2$. For $K\ge1$ let $E_K$ be the set of the $n$ that have a representation $n=x_k-x_{k-j}$ with $1\le j\le K$. Then the upper density of $E_K$ is at most $2CH_K$, with $H_K:=\sum_{j\le K}1/j$.

So: if in a PDS the labels whose pair has at most $K$ gaps between its two elements have a positive upper density $\rho$, then $\limsup_na_n/n^2\ge\rho/(2H_K)$.

*Proof.* 
Let $C<\infty$ and $c>C$. There is an $n_1$ with $T(n)\le cn^2$ for $n\ge n_1$; let $Z_1$ be the largest $T(n)$ with $n<n_1$. Two adjacent elements $y<z$ with $z>Z_1$ have $z\le c(z-y)^2$, so $\sqrt z-\sqrt y=(z-y)/(\sqrt z+\sqrt y)\ge1/(2\sqrt c)$. Hence at most $2\sqrt c\thinspace t+O(1)$ elements have a square root of at most $t$.

Fix $j\le K$ and let $X$ be large. A top has one bottom at the distance of $j$ gaps. The tops $z$ with $\sqrt z\le X^{3/4}$ number $O(X^{3/4})$. Let $z=x_k$ be a top with $\sqrt z>X^{3/4}$ and $n=z-y\le X$, $y=x_{k-j}$. Then $y\ge z(1-X^{-1/2})$, all elements from $y$ to $z$ are above $Z_1$, and $\sqrt z-\sqrt y\ge j/(2\sqrt c)$. So $X\ge n=(\sqrt z-\sqrt y)(\sqrt z+\sqrt y)\ge(1-o(1))\thinspace j\sqrt{z/c}$. So $\sqrt z\le(1+o(1))\sqrt cX/j$, and there are at most $(2c/j+o(1))X$ such tops. The sum over $j\le K$ gives $\lvert E_K\cap[1,X]\rvert\le(2cH_K+o(1))X$. Let $c\to C$.
 ∎

The proposition gives a target for the lower side: prove from uniqueness that a positive proportion of the labels have pairs with a bounded number of gaps. No such statement is proved. In the sets of Theorem 9.1(b) the least number of gaps of a representation tends to infinity on a set of density one, by the proposition.

*Check.* The content of Remark 9.3 is MacMahon's; the writer read page 653 of [MacM]. A Claude agent of this project found the statement again without that source, and a literature check by another Claude agent found the source. The one-line addition was accepted by the referee (other family). Proposition 9.4 is due to the referee (GPT-6.2 Astra); the writer derived it again (other family), and the third notes report derived the printed proof again.

**Remark 9.5 (the constant $1/(2\ln2)$; a conditional computation).** 
**[REPORTED]** The referee gives this explanation of the constant of the known lower bound. Let the gaps be sorted with the counting function $G(t)\sim\kappa t/\ln t$. Then the number of blocks with a sum of at most $X$ is $(\kappa\ln2+o(1))X$. Coverage needs $\kappa\ge1/\ln2$, and at $\kappa=1/\ln2$ a gap $n$ has its top at about $n^2/(2\ln2\thinspace \ln n)$, which is the constant of the forum bound; the counting function of the marks is then about $2\sqrt{x/(\ln2\thinspace \ln x)}$, which is the constant of [OB] for Sidon sets. By Remark 9.3 no PDS has exactly sorted gaps. The computation is conditional on the regular counting function; it is not a proof of sharpness of any bound.

### 9.3 Three lemmas from designs that gave no power

A Claude agent tested six designs outside the stage scheme. None gave an exponent below $3$ (Section 18). Three lemmas of that work have proofs and can be useful.

**Lemma 9.6 (a lattice of rows).** 
**[PROVED]** Let $Y$ be a Sidon set of integers, $X\ge0$ and $Q\ge2X+1$ integers, and for each $y\in Y$ let $R_y\subset[0,X]$ be a Sidon set, such that the sets $\mathcal{D}(R_y)$ are pairwise disjoint. Then $\lbrace Qy+x:y\in Y,\ x\in R_y\rbrace $ is a Sidon set. Its differences are the differences inside the rows and differences larger than $X$.

*Proof.* 
Let $a-b=c-d>0$ with $a=Qy_a+x_a$ and so on. Then $Q(y_a-y_b-y_c+y_d)=(x_c-x_d)-(x_a-x_b)$ has an absolute value of at most $2X<Q$, so both sides are $0$. If $y_a=y_b$, then $y_c=y_d$ and $x_a-x_b=x_c-x_d>0$ is a difference of two rows; so the rows are equal, and the pairs are equal. If $y_a\ne y_b$, then $(y_a,y_b)=(y_c,y_d)$ because $Y$ is a Sidon set, and $x_a-x_c=x_b-x_d$. If this is not $0$, its absolute value is a difference of the row of $y_a$ and of the row of $y_b$, which are different rows. A difference between two rows is at least $Q-X>X$.
 ∎

**Lemma 9.7 (pieces of the triangular numbers).** 
**[PROVED]** Let $t_k:=k(k+1)/2$. For integers $a>m(m-1)$, $m\ge1$, the set $\lbrace t_{a-1},t_a,\dots,t_{a+m-1}\rbrace $, with the gaps $a,a+1,\dots,a+m-1$, is a Sidon set.

*Proof.* 
A difference is a sum of $j$ consecutive integers of $[a,a+m)$, $1\le j\le m$, with the first term $u$: it is $jw/2$ with $w:=2u+j-1\in[2a,2a+2m-2]$. For a fixed $j$ the sum determines $u$. Let $jw=j'w'$ with $j<j'$. Then $w-w'=w'(j'-j)/j\ge2a/m>2m-2$, which is impossible.
 ∎

**Proposition 9.8 (Singer sets in intervals; towers).** 
**[PROVED]** Let $S\subset\mathbb{Z}_v$, $v=q^2+q+1$, be a perfect difference set with $q+1$ elements, and $J$ a set of $L$ consecutive residues, $0\le L\le v$. Then $\bigl\lvert\lvert S\cap J\rvert-L(q+1)/v\bigr\rvert\le\sqrt q\thinspace (1+\ln v)$. Consequence: let $S'$ be a lift to $[0,v')$ of a perfect difference set modulo $v'=q'^2+q'+1$, and $S$ a lift to $[0,v)$ of one modulo $v$, with $S'\cap[0,v)=S$ and $q'\ge2q$. Then $q'\ge q^2/(4(1+\ln v')^2)$.

*Proof.* 
As in the proof of Proposition 5.7, $\lvert\widehat{1_S}(r)\rvert=\sqrt q$ for $r\not\equiv0$. And $\lvert\widehat{1_J}(r)\rvert=\lvert\sin(\pi rL/v)/\sin(\pi r/v)\rvert\le v/(2\min(r,v-r))$. So the terms $r\ne0$ of $\lvert S\cap J\rvert=v^{-1}\sum_r\widehat{1_S}(r)\overline{\widehat{1_J}(r)}$ have a sum of at most $\sqrt q\sum_{r=1}^{v-1}1/(2\min(r,v-r))=\sqrt q\thinspace H_{(v-1)/2}\le\sqrt q(1+\ln v)$. For the consequence take $J=[0,v)$ in $\mathbb{Z}_{v'}$: $q+1\le v(q'+1)/v'+\sqrt{q'}(1+\ln v')$, and $v(q'+1)/v'\le(q^2+q+1)/q'\le q/2+1$. So $q/2\le\sqrt{q'}(1+\ln v')$.
 ∎

So in a tower of nested Singer lifts whose orders at least double, the orders at least square, up to logarithms. *Check.* The three statements are due to a Claude agent; the referee (other family) accepted them, with the condition $q'\ge2q$ in the consequence. Writer.

## 10. Global selections: lifts of Singer sets, a fixed host, gap words, digit diagrams

Sections 2, 6 and 8 build a PDS in stages. This section records four attempts to choose all pairs together, and the general form of Theorem 8.15. Three of the attempts are dead ends with an exact reason. One (the fixed host) is not decided; all its solutions that were found have about $N$ marks for the labels up to $N$.

### 10.1 Which sets of labels lift from a Singer set

Let $S\subset\mathbb{Z}_v$ be a set in which every non-zero residue is a difference $\sigma-\sigma'$ at most once (for example a Singer set, $v=q^2+q+1$). A *lift* gives each $\sigma\in S$ an integer $x_\sigma\equiv\sigma\pmod v$. Every lift is a Sidon set (Proposition 5.6). Let $D$ be a set of integers of $[1,v/2)$. For $d\in D$ let $(\sigma_d',\sigma_d)$ be the pair of $S$ with $\sigma_d-\sigma_d'\equiv d$, if it exists; this is the *edge* of $d$, with the direction from $\sigma_d'$ to $\sigma_d$. A lift *realizes* $D$ if $x_{\sigma_d}-x_{\sigma_d'}=d$ for all $d\in D$.

**Proposition 10.1 (winding criterion).** 
**[PROVED]** Let every $d\in D$ have an edge. A lift that realizes $D$ exists if and only if for every cycle of the graph of the edges the sum $\sum\pm d$ over its edges is $0$ in $\mathbb{Z}$ (sign $+$ for an edge in its direction, $-$ against it). This sum is always a multiple of $v$. The condition does not depend on a rotation of $S$. A cycle of $\ell$ edges with all labels at most $2N$ and $2N\ell<v$ satisfies it.

*Proof.* 
Along a closed walk the residues return to the start, so $\sum\pm d\equiv0\pmod v$. If a lift realizes $D$, the integers $x$ return to the start, so the sum is $0$. Conversely, give one element of each component a value in its class and give the other elements their values along a spanning tree, with the steps $\pm d$. The values are in the correct classes. An edge outside the tree is realized because its cycle has the sum $0$. The last statement: the sum is a multiple of $v$ with an absolute value below $v$.
 ∎

**Proposition 10.2 (a rotation without wrap).** 
**[PROVED]** Let every $d\in D$ have an edge, and $\sum_{d\in D}d<v$. Then some rotation $\theta$ has this property: the representatives of the residues $\sigma-\theta$ in $[0,v)$, each with $\theta$ added, are a lift of $S$ that realizes $D$, with span less than $v$. In general some rotation leaves at most $\lfloor\sum_Dd/v\rfloor$ labels of $D$ that are not realized by these representatives.

*Proof.* 
With these representatives the edge of $d$ has the difference $d$, except if $\theta$ is one of the $d$ residues $\sigma_d'+1,\dots,\sigma_d$; then it has the difference $d-v$. The sum over all $\theta$ of the number of such labels is $\sum_Dd$.
 ∎

For the shell $D=(N,2N]$ the sum is $N(3N+1)/2$. So every Singer set with $v>N(3N+1)/2$ has a rotation whose cut lift measures the whole shell. An outside deep-research report proposed this statement as a conjecture, with graph potentials of positive oscillation; tested here, it is true, by two lines, and it gives nothing: the lift has span about $1.5N^2$ and up to $2N$ marks, and Lemma 2.1 gives more.

**Proposition 10.3 (the whole shell lifts only below the largest gap).** 
**[PROVED]** Let $S$ be a perfect difference set modulo $v$ with the largest cyclic gap $g$, and $4N<v$. (i) If $g>2N$, a lift realizes all of $(N,2N]$ (and all of $[1,2N]$). (ii) If $g\le N$, no lift realizes all of $(N,2N]$. (iii) So a Singer lift that measures a whole shell $(N,2N]$ has $N<g<2v\sqrt q/(q+1)+1$, and at least $q+1\ge(1-o(1))(N/2)^{2/3}$ marks.

*Proof.* 
(i) Proposition 5.6. (ii) Every $N$ consecutive residues contain an element of $S$, because $g\le N$. So for every $\sigma\in S$ there is a $\sigma'\in S$ with $\sigma'-\sigma\equiv d$ for some $d\in(N,2N]$. Because $4N<v$, this pair is the edge of the label $d$. If a lift realizes the shell, then $x_{\sigma'}=x_\sigma+d>x_\sigma$. Go from each element to such an element $\sigma'$; the set is finite, so the walk closes, and the integers $x$ increase strictly along it. This is impossible. (iii) Proposition 5.7.
 ∎

**[COMPUTED]** (reported; no program here) For Singer sets of six prime orders $q$ from $53$ to $1601$, with all multipliers for $q=53,101$ and samples of $2000$ to $12960$ multipliers for the others, the largest $N$ for which the shell lifts was between $0.5\thinspace g$ and $0.93\thinspace g$, and it was at most $1.27\thinspace q\ln q$ (table in Appendix A.1). So in these data a Singer lift measures a whole shell with about $N/(1.2\ln N)$ marks: a logarithm less than $N$. That the saving is not a power for all $q$ is the open statement $g^*(q)=q^{1+o(1)}$ (Question 10). Beyond that range, in about $80\thinspace 000$ instances that include the order $3203$, the least number of labels that must be removed was equal to the number that the best plain cut loses, with a gain of at most $3$ labels. In these instances potentials with oscillation did not help.

**Proposition 10.4 (no difference set is exactly an interval).** 
**[PROVED]** Let $U$ be a Sidon set with $M\ge6$ elements. Then $\mathcal{D}(U)$ is not an interval $[s,T)$ with $T\ge1.5s$.

*Proof.* 
Suppose $\mathcal{D}(U)=[s,T)$, so $T=s+\binom M2$. For real $\theta$,

```math
0\le\Bigl\lvert\sum_{a\in U}e^{2\pi ia\theta}\Bigr\rvert^2=M+2\sum_{d=s}^{T-1}\cos2\pi d\theta=M+\frac{\sin((2T-1)\pi\theta)-\sin((2s-1)\pi\theta)}{\sin\pi\theta}.
```

Let $\theta:=3/(2(2T-1))$. The first sine is $-1$. Because $T\ge1.5s$, $(2s-1)\pi\theta\in(0,\pi]$, and the second sine is $\ge0$. So $0\le M-1/\sin\pi\theta\le M-2(2T-1)/(3\pi)$. With $T\ge1+\binom M2$ this is false for $M\ge6$.
 ∎

Use: a scheme that asks for blocks $U_j$ with pairwise disjoint sets of differences such that each interval $[s_j,s_{j+1})$ is inside $\mathcal{D}(U_j)$, with $s_0=1$, asks for $\mathcal{D}(U_j)=[s_j,s_{j+1})$ exactly, and that is impossible for large blocks. (The outside report had a lemma with these hypotheses.) A block scheme must allow that the other differences of a block are designated differences of the same block or of a later one.

*Check.* Propositions 10.1, 10.2 and 10.4 are due to a Claude agent that tested the outside report; the third notes report derived them again (other family). Proposition 10.1 is the criterion of Proposition 5.6 for a general set of labels. Proposition 10.3(ii) is due to Astra; a Claude referee derived it again (other family); the Claude agent had the weaker form with $N\ge4g$. The writer derived all four again. Program: `v2_checks.py` tests Propositions 10.2 and 10.3 on Singer sets with $q\le31$, and Proposition 10.4 by exhaustive search for small sets.

### 10.2 A fixed host with an automatic deadline

Let $0<\theta\le1$, $0<c\le1$, $g_i:=\max(1,\lfloor ci^\theta\rfloor)$, $b_0:=1$, $b_i:=b_{i-1}+g_i$, and let the *host* be $H_{\theta,c}:=\lbrace b_i:i\ge0\rbrace $. The design, due to Astra: find a PDS inside a host.

**Lemma 10.5 (the host gives the deadline; a finite form).** 
**[PROVED]** (i) If $b_j-b_i=d$ with $i<j$, then $j<((d+1)/c)^{1/\theta}$ and $b_j\le1+j+cj^{1+\theta}$. So every subset of $H_{\theta,c}$ in which every $d\ge1$ is a difference has pairs with tops $O(d^{1+1/\theta})$; a PDS inside the host has $a_d=O(d^{1+1/\theta})$. The exponent is below $3$ for $\theta>1/2$; for $\theta=2/3$ it is $5/2$.

(ii) The host contains a PDS if and only if for every $N$ the finite problem $P(N)$ has a solution: a Sidon subset of the prefix $\lbrace b_0\rbrace \cup\lbrace b_i:i\ge1,\ g_i\le N\rbrace $ whose differences contain $[1,N]$. If $P(N)$ has no solution, $P(N')$ has none for $N'>N$.

(iii) (supply, for $\theta=2/3$, $c=1$) For every $d$ and every integer $1\le h\le(d/8)^{1/3}$ the host has a pair with difference $d$ and exactly $h$ gaps between its elements.

*Proof.* 
(i) $d\ge g_j\ge cj^\theta-1$. (ii) A PDS in the host, cut to the prefix, solves $P(N)$, because by (i) the pairs of the labels up to $N$ are in the prefix; and a solution of $P(N')$ cut to the prefix of $N$ solves $P(N)$. Conversely let $S_N$ solve $P(N)$. A subsequence of the sets $S_N$ converges on every finite prefix; let $S$ be the limit. $S$ is a Sidon set. For a label $d$ all pairs of the host with difference $d$ are in a finite prefix, each $S_N$ with $N\ge d$ has one of them, and so $S$ has one. (iii) The gap $u$ occurs at the indices $i$ with $u^{3/2}\le i<(u+1)^{3/2}$, at least $\tfrac32\sqrt u-1$ times. Write $d=hu+r$ with $0\le r<h$. Then $u\ge8h^2$, so the gaps $u$ and the gaps $u+1$ each occur at least $h$ times. The last $h-r$ gaps $u$ and the first $r$ gaps $u+1$ are consecutive and have the sum $d$.
 ∎

**[COMPUTED]** (reported; no program here; tables in Appendix A.2) A Claude referee solved $P(N)$ exactly with two solvers and two encodings. No proof certificate of an infeasible instance was checked.

- The host $\theta=2/3$, $c=1$ has solutions for all $N\le88$; there was no answer for $92\le N\le128$ within the time limit. It is not decided.
- Thirteen other hosts have no solution at a small $N$: for example $(\theta,c)=(1,1)$ at $N=4$, $(3/4,1)$ at $12$, $(5/7,1)$ at $21$, $(7/10,1)$ at $57$, $(11/16,1)$ at $63$, $(17/25,1)$ at $44$. The first infeasible $N$ is not monotone in $\theta$, and it grows fast when $c$ decreases. So computation cannot close the family.
- The least number of marks of a solution for $\theta=2/3$, $c=1$ is $14,20,25,30,35$ at $N=16,24,32,40,48$: the law $5+\tfrac58N$ at these five sizes. The solutions at $N=64$ to $88$ that the solver gave have $0.91N$ to $0.95N$ marks.
- A greedy selection (for $d=1,2,\dots$ the lowest pair of the host that keeps all differences distinct) stops at the labels $17$, $96$, $726$, $5315$ for $\theta=2/3$ and $c=1,\tfrac12,\tfrac14,\tfrac18$. The ratios are near the factor $8$ of a law $c^{-3}$. In the host with $\theta=1/2$ (exponent $3$) the greedy selection was alive at the label $3000$.

**[HEURISTIC]** Reading. The host gives the deadline and nothing else. With about $N$ marks below the height $N^{1+1/\theta}$ a new pair has about $N$ cross differences, and each is an old difference with a probability of the order $N^2/N^{1+1/\theta}$. So the expected number of hits for one candidate pair has the order $N^{2-1/\theta}$, which is the count “marks times old differences” in a room of the size $N^{1+1/\theta}$ in the place of $N^3$. It is bounded only at $\theta=1/2$. The data agree with this model. A solution in the linear regime would be an infinite Sidon set with $A(x)\gg x^{2/5}$ inside a prescribed set; no theorem forbids it and no method gives it. The design is a restriction of the problem, not a route.

*Check.* The design, Lemma 10.5 and the first search are due to Astra. A Claude referee derived the lemma again and made the computations (other family); the writer derived the lemma again.

### 10.3 Gap words with bounded overtaking

A ruler is a word of positive gaps, and its differences are the sums of consecutive gaps. Astra proposed this rule with a width $B$: the next gap is one of the $B$ smallest positive integers that are not yet sums; the smallest missing integer must become a sum within $B$ steps after it became the smallest; all sums must stay distinct. An infinite legal word with gaps $g_j\le Cj^{7/4}$ would give $\alpha\le11/4$.

**[COMPUTED]** (reported; no program here) The tree of legal words is finite for $B\le6$: the longest legal words have $7,13,16,19,23,27$ gaps for $B=1,\dots,6$, with $8$, $71$, $1328$, $15195$, $213\thinspace 563$, $2\thinspace 203\thinspace 799$ visited prefixes. No bound on the size of the gaps was used. ($B\le4$: Astra and a Claude referee, two programs; $B=5,6$: the referee's program only.) So bounded disorder of the gaps is dead for $B\le6$. Extinction for every fixed $B$ is not proved. For $B=1$ this is Remark 9.3. Unbounded overtaking is not excluded.

### 10.4 Digit diagrams and automatic sets

Section 7.4 has the bound $1+(b-1)wL$ for a Sidon set whose base-$b$ representations of length $L$ are accepted by an automaton with $w$ states. The same proof gives the bound $1+(b-1)\sum_{i<L}W_i$ for a layered diagram with $W_i$ states at the depth $i$, with transitions that depend on the depth. The next statement needs no polynomial envelope.

**Proposition 10.6 (no automatic Sidon set is a difference basis).** 
**[PROVED]** Let $A\subset\mathbb{N}$ be a Sidon set such that the base-$b$ representations of its elements are a regular language. Then some positive integer is not a difference of two elements of $A$. So no PDS has this property.

*Proof.* 
Let $\mathcal L$ be the language of the words over the alphabet $\lbrace 0,\dots,b-1\rbrace ^3$ that are, column by column and with the most significant digit first, the digits of three integers $(z,y,d)$ with $z,y\in A$ and $y+d=z$, written with leading zeros to a common length. It is regular: the language of the representations with leading zeros is regular, addition is tested by an automaton with one carry on the reversed word, and regular languages are closed under reversal and intersection. Let an automaton with $Q$ states accept $\mathcal L$. Fix $d\ge1$ that is a difference of $A$, and take a shortest word of $\mathcal L$ with this $d$. Suppose that the track of $d$ starts with $Q$ or more zeros. Then a state occurs twice in the part of these columns, and the columns between the two occurrences can be deleted. The new word is accepted. Its third track is $d$ again, so it is $(z',y',d)$ with $z',y'\in A$ and $y'+d=z'$, and it is shorter. So the track of $d$ starts with fewer than $Q$ zeros, and $z<b^Qbd$. Hence: if every $d\le X$ is a difference, then $A$ has at least $X$ pairs below $b^{Q+1}X$. But $A$ has $O(\log^2x)$ elements up to $x$ (Section 7.4). This is a contradiction for large $X$.
 ∎

*Check.* Due to Astra; a Claude referee derived it again (other family); writer.

### 10.5 The general form of Theorem 8.15, and the limit of that method

**Theorem 10.7 (sparse shells, with a parameter).** 
**[PROVED]** Let $\tfrac23\le\vartheta<1$ and $\lambda>2\vartheta/(2\vartheta-1)$. There are a perfect difference set $A$ and a constant $C$ with $a_n\le Cn^{3\vartheta\lambda}$ for all $n$, $A(R(T))\le100T^{\vartheta}$ for infinitely many $T$, and $A(x)\le100x^{1/(3\lambda)}$ for infinitely many $x$. The infimum of $3\vartheta\lambda$ over the admissible parameters is $6$. So for every $c>6$ there is a PDS with $a_n\le Cn^c$ and $A(x)\le100x^{\vartheta/c}$ for infinitely many $x$, with some $\vartheta<1$: the answer to Question 8 is no for every $c>6$.

*Proof.* 
The proof of Lemma 8.14 does not use the bound $q\le2T^{2/3}$; the lemma holds for every prime power $q\ge T^{2/3}$. Repeat the proof of Theorem 8.15 with $s_{j+1}:=\lceil s_j^\lambda\rceil$, the power of two $q\in[T^\vartheta,2T^\vartheta)$ and the induction hypotheses $\lvert B_j\rvert\le100s_j^\vartheta$, $X_j\le3\cdot10^6s_j^{3\vartheta}$. Then $f\le5000s^{2\vartheta}$, and $12fT\le q^2$ holds if $60000\thinspace s^{2\vartheta}\le T^{2\vartheta-1}$; this is true for large $T\ge s^\lambda$ because $\lambda(2\vartheta-1)>2\vartheta$. As before $J\le21q$, $K_0\le88T^\vartheta$, $H\le1.4\cdot10^6T^{3\vartheta}$, $X_j\le3\cdot10^6T^{3\vartheta}$, and the translation $P$ of the stage has $P-1\ge2(q+1)^3>T^{3\vartheta}\ge s^{3\vartheta\lambda}$, while $A(P-1)\le100s^\vartheta$. For $s<n\le T$: $a_n\le3\cdot10^6(2n^\lambda)^{3\vartheta}$. The function $6\vartheta^2/(2\vartheta-1)$ decreases from $8$ at $\vartheta=2/3$ to $6$ at $\vartheta=1$. For $c>6$ take $\vartheta<1$ with $6\vartheta^2/(2\vartheta-1)<c$ and $\lambda:=c/(3\vartheta)$; then $1/(3\lambda)=\vartheta/c$.
 ∎

**Remark 10.8 (what this proof can guarantee).** 
“Stages with a power ratio” is a property of this construction, not of a set (Section 16). The proof needs $\lambda>2\vartheta/(2\vartheta-1)>2$, because its bound for the labels that the deletions of Step B of Lemma 8.14 remove must be smaller than the number of marks of the block; and its block has the span $K_0^3$, from the count of Step C. So the exponents that this proof guarantees are above $6$. These are limits of sufficient estimates: $f$ counts all old differences, also those that are not differences of the lift; the loss for one deletion is an upper bound; the interval of Step C is sufficient, not necessary. They are not lower bounds for towers of Singer lifts. If Step C is replaced by a patch with the span $O(q^2)$ (no such patch is known) and the other estimates stay, the arithmetic gives $2\vartheta\lambda>4\vartheta^2/(2\vartheta-1)\ge4$. The theorem is about the density question, not about $\alpha$.

*Check.* The parameter form and the limit are due to Astra; a Claude referee derived them again, without explicit constants (other family). The third notes report derived Lemma 8.14 in the form for every prime power $q\ge T^{2/3}$, Theorem 8.15 and the proof above again.

## 11. Two algebraic families that give no power

An outside deep-research report proposed three routes on the upper side: a scan of all multipliers of Singer sets, a parabola block over the ring $\mathbb{Z}/p^k$, and stage parameters that are values of random polynomials. A Claude agent tested them. This section has the results. The third notes report derived Lemma 11.1 and Proposition 11.2 again (other family) and corrected the readings of the data. The computations have no check outside their source.

### 11.1 The largest gap of a Singer set over all multipliers

Let $D\subset\mathbb{Z}_v$ be a Singer set, $q=p^h$, and $g(tD)$ the largest cyclic gap of $tD$ for a unit $t$. By Proposition 5.6 a lift of $tD$ measures $[1,g(tD)-1]$ in a span of $v-g(tD)$, and no lift measures more. So with $g^*(q):=\max_tg(tD)$:

```math
L_{g^*(q)-1}\ \le\ v-g^*(q). \tag{11.1}
```

A gap $g^*(q)\ge q^{1+\delta}$ for all large $q$ would give $L_N\le N^{2/(1+\delta)+o(1)}$. Proposition 5.7 allows $\delta$ up to $\tfrac12$.

**[COMPUTED]** (reported; no program here; table in Appendix A.3) The gap $g^*(q)$ was computed for all $466$ prime powers $q\le2999$ and for twelve larger $q$ up to $32768$, over all classes of multipliers; each set was tested to be a perfect difference set. The translations, the reflection $t\mapsto-t$ and the multiplication by $p$ do not change the gap (the last by the multiplier theorem for Singer sets, which was also tested for each $q$), so there are $T=\varphi(v)/(6h)$ classes.

- **[HEURISTIC]** A model: the $(q+1)T$ gaps behave like independent exponential variables of the mean $m=v/(q+1)$; then $g^*(q)\approx m(\ln(q+1)+\ln T)$, and because $\ln T=(2+o(1))\ln q$ this is about $3q\ln q$. The data agree with the model: for the primes in $[2048,3000)$ the mean of the quotient of $g^*(q)$ by the model is $1.011$; the measured $g^*(q)/(q\ln q)$ has the mean $2.77$ in that window and is at most $3.83$ for $q\le3000$.
- A fit of $\ln g^*$ against $\ln q$ for the primes from $67$ to $8191$ has the slope $1.204$, and the slope decreases when small $q$ are left out ($1.16$ for $q\ge1024$). This is the behaviour of $3q\ln q-5q$; a power law has a constant slope.
- Characteristic $2$ is an exception with a larger constant: $g^*(q)/(q\ln q)$ is $3.5$ to $3.6$ for $q=2^{13},2^{14},2^{15}$. In each of the cases $q=2^{11},\dots,2^{14}$ the six largest gaps contain the fixed point of the multiplication by $2$. **[HEURISTIC]** A model of orbits near that point gives the constant $4$ in the place of $3$ for $p=2$ and no change of the constant for $p\ge5$. The measured values near $3.5$ do not confirm an exact limit.

So the measured growth in this sample is like $q\ln q$ with a factor near $3$. If $g^*(q)\sim3q\ln q$ holds for the primes, (11.1) gives $L_N\le(1+o(1))N^2/(3\ln N)^2$ for all $N$; the powers of two alone are too rare to give a bound of this form for all $N$. At $N=60000$ the best upper bound in this sample is $L_N\le6\thinspace 408\thinspace 912$ ($q=2543$), which is $N^2/562$; the proved lower bound is $0.5479N^{6/5}\approx3\cdot10^5$. No power saving is visible. Nothing is proved: the proved lower bound for $g^*(q)$ is the mean gap, and $g^*(q)=q^{1+o(1)}$ is open (Question 10).

*Change of Section 5.4.* The first version of these notes gave $g^*(q)$ between $1.62\thinspace q\ln q$ and $2.14\thinspace q\ln q$ for $q\le47$ and asked if $g^*(q)=(2+o(1))q\ln q$. In the larger sample the quotient is larger. No asymptotic constant is proved.

### 11.2 The parabola over $\mathbb{Z}/p^k$

Let $p$ be an odd prime, $k\ge2$, $P:=p^k$, and $Q\ge4P+1$. The *ring block* is the set of the $2(P-1)$ integers $X+QY$ with $X\in[0,2P)$, $X\not\equiv0\pmod P$ and $Y=X^2\bmod P\in[0,P)$. It contains the $P-1$ points of the rows of the labels $1,\dots,(P-1)/2$, built as in Lemma 6.6 with $P$ in the place of the prime. The proposal was a tower of such blocks for $k=1,2,\dots$, with nested residues.

**Lemma 11.1 (multiplicities).** 
**[PROVED]** Let $a,b\in\mathbb{Z}/P$, $a\ne0$, and let $p^v$ be the exact power of $p$ in $a$. The number of pairs $(x_1,x_2)\in(\mathbb{Z}/P)^2$ with $x_1-x_2=a$ and $x_1^2-x_2^2=b$ is $p^v$ if $p^v$ divides $b$, and $0$ if not.

*Proof.* 
With $s:=x_1+x_2$ the conditions are $as=b$. This has solutions if and only if $p^v\mid b$, and then $s$ is one class modulo $p^{k-v}$: $p^v$ values. Each $s$ gives one pair, because $2$ is a unit.
 ∎

**Proposition 11.2 (a Sidon subset of the ring block is small).** 
**[PROVED]** Let $S$ be a subset of the ring block that is a Sidon set, with $M$ elements. Then for every $1\le v\le k-1$

```math
M\ \le\ p^v+2\sqrt2\,P\,p^{-v/2}.
```

For $k\ge3$ and $v=\lceil2k/3\rceil$: $M\le(p^{2/3}+2\sqrt2)P^{2/3}$.

*Proof.* 
An element $m$ of the block gives $X=m\bmod Q$ and $Y=\lfloor m/Q\rfloor$. A difference of two elements is $\Delta X+Q\Delta Y$ with $\lvert\Delta X\rvert<2P$, and it determines $\Delta X$ and $\Delta Y$, because $Q>4P$. So the map from the ordered pairs of distinct elements of $S$ to $(\Delta X,\Delta Y)$ is injective. Count the ordered pairs of distinct elements with $X_1\equiv X_2\pmod{p^v}$: by the Cauchy–Schwarz inequality over the $p^v$ classes there are at least $M^2/p^v-M$. For such a pair $p^v\mid\Delta X$ and $\lvert\Delta X\rvert<2P$: fewer than $4P/p^v$ values. And $\Delta Y\equiv(X_1-X_2)(X_1+X_2)\pmod P$, so $p^v\mid\Delta Y$, and $\lvert\Delta Y\rvert<P$: fewer than $2P/p^v$ values. So $M^2/p^v-M<8P^2/p^{2v}$, and $M<\tfrac12\bigl(p^v+\sqrt{p^{2v}+32P^2/p^v}\bigr)\le p^v+2\sqrt2Pp^{-v/2}$. For the last statement, $p^v\le p^{2/3}P^{2/3}$ and $Pp^{-v/2}\le P^{2/3}$.
 ∎

So for a fixed $p$ a stage with the rows of the ring block must delete all but $O(N^{2/3})$ of its $N=(P-1)/2$ rows. The route of Remark 8.5(3) needs at most $s^{2/5-\varepsilon}$ deleted rows. **[COMPUTED]** (reported; no program here) For nine pairs $(p,k)$ with up to $185\thinspace 646$ rows every row was in a repeated difference, and a greedy Sidon subset kept $1.45$ to $1.64$ times $N^{2/3}$ rows in these nine examples. The blocks of the levels $k$ and $k+1$ are not nested as sets of integers, and a transition between two levels had conflicts in half of all rows, as for blocks of two primes.

### 11.3 Parameters from random polynomials

The proposal: take the parameters of the stage $i$ of the tower of Section 8.1 (level map, multiplier) as the values at $i$ of random polynomials of a degree $D$ over a finite field, with the hope that the conflicts between stages are then points of a variety of dimension $0$. **[PROVED]** (an observation) The values of a uniform random polynomial of degree at most $D$ over one field at $D+1$ distinct points are independent and uniform. So, if the number of conflicts is a sum of terms each of which depends on the parameters of at most three stages, and the parameters of a stage are values of independent polynomials of a degree $D\ge2$, its expectation is the one of independent uniform parameters. This holds for a history whose blocks are fixed functions of their own parameters. It does not hold for a history that was thinned or repaired with choices that depend on many stages. **[COMPUTED]** (reported; no program here) At $s=10^4$, with the parameters $(\lambda,\beta)=(6/5,2/5)$ of Remark 8.5(3), the lower bound for the row cover was at least $2860$ in each of $168$ trials with histories of one block, for $D=0,2,3,4,5,6$, with no visible effect of $D$; the target is $s^{2/5}=40$. For a common prime and a common multiplier the conflict relation is algebraic; it is a surface, and a generic level map had conflicts for about $0.14$ of all old differences.

## 12. Relaxations of the lower side

The same outside report proposed two programs for the lower side. A Claude agent tested them. The third notes report derived Proposition 12.1 again (other family) and removed a conclusion that went beyond it. The computations have no check outside their source.

### 12.1 The block form of the two-point relaxation stays at $6/5$

Proposition 3.4 says that the scalar two-point relaxation stops at $k\asymp N^{3/5}$. The proposal was a matrix form. Cut $[0,L]$ into consecutive intervals $I_1,\dots,I_m$. For a Sidon set $B\subset[0,L]$ with $k$ elements that measures $[1,N]$ let $r_{ij}(d)$ be the number of pairs $(a,b)\in(B\cap I_i)\times(B\cap I_j)$ with $a-b=d$. These numbers satisfy: (1) $r_{ij}(d)\ge0$, and $r_{ij}(d)=0$ if $d\notin I_i-I_j$; (2) the matrix $\bigl(\sum_dr_{ij}(d)e^{-\mathrm{i}\theta d}\bigr)_{ij}$ is positive semidefinite for every $\theta$; (3) $\sum_{ij}r_{ij}(d)=1$ for $1\le d\le N$ and $\le1$ for $d>N$; (4) $\sum_ir_{ii}(0)=k$; (5) $\sum_{ij}\sum_dr_{ij}(d)=k^2$. The *block relaxation* asks for real numbers $r_{ij}(d)$ and a real $k$ with (1) to (5).

**Proposition 12.1 (the block relaxation is feasible at $N\asymp k^{5/3}$).** 
**[PROVED]** For every large integer $k$, every integer $1\le N\le0.08k^{5/3}$ and every cut of $[0,20k^2]$ into intervals, the block relaxation with $L=20k^2$ has a solution. So no form of this relaxation proves $k\gg N^{3/5+\delta}$ or $L_N\gg N^{6/5+\delta}$.

*Proof.* 
Let $X$ be a real symmetric positive semidefinite matrix with rows and columns $0,\dots,L$ and non-negative entries, and $r_{ij}(d):=\sum\lbrace X[x,y]:x\in I_i,\ y\in I_j,\ x-y=d\rbrace $. Then (1) holds, and (2) holds: for a complex vector $z$ put $\zeta_x:=z_{i(x)}e^{\mathrm{i}\theta x}$, where $i(x)$ is the interval of $x$; then the quadratic form of the matrix of (2) at $z$ is $\sum_{x,y}\overline{\zeta_x}X[x,y]\zeta_y\ge0$. With $D_d(X):=\sum_xX[x+d,x]$, the conditions (3), (4), (5) are $D_d(X)=1$ for $1\le d\le N$, $D_d(X)\le1$ for $d>N$, the trace of $X$ is $k$, and the sum of all entries is $k^2$.

Take the tent $w_{L'}$ of the proof of Proposition 3.4, translated to $[0,2L']$, the numbers $a(d)=a_{L'}(d)$, and $e(d):=1-a(d)\ge0$ for $1\le d\le N$; there $2\sum_{d\le N}e(d)\le3N^3/L'^2\le(k-1)/2$ for $L'\ge k^2/11$. Let $u_x$ be the unit vector of the position $x$, and

```math
X_{L'}:=\frac{w\,w^{\mathsf T}}{\lVert w\rVert_2^2}+\sum_{d=1}^Ne(d)\,(u_0+u_d)(u_0+u_d)^{\mathsf T}+\Bigl(k-1-2\sum_{d\le N}e(d)\Bigr)u_0u_0^{\mathsf T}.
```

Each term is a non-negative multiple of $gg^{\mathsf T}$ with a vector $g\ge0$. So $X_{L'}$ is positive semidefinite with non-negative entries. Its trace is $1+2\sum e+(k-1-2\sum e)=k$. For $1\le d\le N$: $D_d=a(d)+e(d)=1$; for $d>N$: $D_d=a(d)\le1$. The sum of its entries is $3L'^3/(2L'^2+1)+(k-1)+2\sum e(d)$, the mass of the proof of Proposition 3.4: it is less than $k^2$ for $L'=\lfloor k^2/10\rfloor$ and more than $k^2$ for $L'=10k^2$. A convex combination of the two matrices has the sum $k^2$ and keeps the other properties.
 ∎

The witness is a mixture of matrices $gg^{\mathsf T}$ with $g\ge0$: a smooth fractional ruler, fractional close pairs, and an atom. The proposition is about the relaxation (1) to (5) only. Other linear inequalities for the pair counts of sets are not satisfied by this witness: for example an entry of the matrix of a set is at most $1$, and the witness has the entry $X[0,0]\ge(k-1)/2$.

**[COMPUTED]** (reported; no program here; table in Appendix A.4) The least $L$ for which the scalar relaxation is feasible was computed for $N$ from $10$ to $226$: it is between $0.70$ and $0.82$ times $N^{6/5}$, about $0.72N^{6/5}$ at the larger sizes; the proved lower constant is $0.5479$. In twelve instances with $N\le80$ the optimum of the block program was equal to the optimum of the scalar program to four digits or more, for $2$, $4$, $8$ intervals and for the finest cut.

**[REPORTED]** A stronger relaxation, which also has the first-moment form of “each position has $0$ or $1$ marks” and which contains the pair statistics of every random set with $k$ elements, was found feasible by a program at $N=\lfloor0.45k^{5/3}\rfloor$ for $k=100,300,1000$. A proof for general $k$ is not written.

### 12.2 A joint program of all known counting inequalities

The proposal: one program with the inequalities of the proof of the bound $n^2/\log n$ (covering, separation, the integer floor) together with the inequalities of the multi-scale count that gives the liminf theorem for Sidon sets, in the hope of a better constant than $1/(2\log2)$ or of a power of the logarithm.

**[COMPUTED]** (reported; no program here) On a grid of heights with the ratio $\sqrt2$, for the heights $2^{10}$ to $2^L$, the least constant $c$ for which the program does not refute the envelope $cx^2/(\log x-\log\log x+B)$ was $0.7053$, $0.7141$, $0.7170$, $0.7182$, $0.7193$ for $L=20,30,40,50,60$, both for the program with the first group of inequalities alone and for the joint program. The constant of the known bound is $1/(2\log2)=0.7213$. So the joint program gave no gain, to four digits, and the values approach the known constant from below.

**[REPORTED]** The reason that the agent gives: a sequence in which every gap has exactly the largest length that the separation permits satisfies every inequality of both groups; the inequalities of the second group hold for it with a slack of about $10\thinspace \%$. Such a sequence is not a PDS, because its gaps repeat. The variables of the program (numbers of marks and of pairs by height and by size) do not contain the uniqueness of each single difference. This agrees with Theorem 9.1.

## 13. Separated blocks with few marks: the curve of exponents and the cost of patches

A PDS with fewer than $N^{1-\delta}$ marks at some checkpoints $N$ has initial segments that measure more labels than they have marks (Proposition 13.5; Question 6). A Claude referee put this as one finite question:

> **Question Q (separated ruler for many shells).** Are there $c<3$, $\delta>0$ and $\lambda>1$ such that for all large $s$ there is a Sidon set in $[0,s^c]$ with no difference in $[1,s)$ and at most $s^{(1-\delta)\lambda}$ marks whose differences contain $[s,s^\lambda)$?

(The deadline for each label is automatic here: a label $d\ge s$ has its top below $s^c\le d^c$.) A Claude agent studied the question. The third notes report derived Proposition 13.1, Theorem 13.2, Proposition 13.5 and Corollary 13.7 again (other family) and corrected Propositions 13.3 and 13.4; their present forms are by the writer and have no referee pass. The computations have no check outside their source.

### 13.1 A finite test that cannot decide

The referee proposed to compute the least span $L(s,\mu)$ of a Sidon set with no difference in $[1,s)$ and at most $\mu s$ marks that measures $[s,U)$, $U:=\lceil\mu^2s/20\rceil$, for $s\le40$ and $\mu\le8$, and to read the exponent in $s$.

**Proposition 13.1.** 
**[PROVED]** Let $5\le\mu\le11$ and $s\ge3$. Then $\tfrac14s^2\le L(s,\mu)\le64U^2+4U$, and the bound $\mu s$ for the marks does not change the minimum. So the exponent of $L(s,\mu)$ in $s$ is $2$ for each fixed $\mu$ with $5\le\mu\le11$.

*Proof.* 
All differences are at least $s$, so a difference over two gaps is at least $2s$. Hence each label below $\min(U,2s)$ is one gap, and the span is at least the sum of these labels; there are at least $s/4$ of them. For the upper bound take a prime $p$ with $2U<p<4U$ and the block $C_I(4p+1)$ of Lemma 8.2 for $I=[s,U)$: it is a Sidon set in $[0,(4p+1)p)$ with $2(U-s)$ marks, the rows measure $I$, and every other difference is larger than $2p>U$. And $2(U-s)\le(\mu^2/10-2)s+2\le\mu s$ for $\mu\le11$, $s\ge3$. The same count shows that the bound for the marks does not change the minimum: a ruler without that bound can be cut down to the endpoints of one pair for each label, which are at most $2(U-s)$ marks, and its span does not increase.
 ∎

**[COMPUTED]** (reported; no program here) Certified minima for $\mu=5$ ($s\le40$), $\mu=6$ ($s\le28$), $\mu=7$ ($s\le11$) and $\mu=8$ ($s\le8$) have fitted exponents from $1.94$ to $1.99$; for $\mu=5,6$ the minimum is the sum of the labels in every finished case. For $\mu\ge12$ this count does not work, and the bound for the marks can be active (it is not shown that it is). There the exponent is between $2$ and $3$, the least instance has $62$ labels, and exact search ended at $18$ labels. Upper bounds from one construction (a Singer cut with deletions and patch pairs) for $\mu=12,16,20$ and $s\le40$ grow like $s^{2.8}$ to $s^{3.0}$; they measure that construction, not the minimum. So the proposed test is not informative in its range, and the informative range is out of reach.

### 13.2 A capacity inequality for every number of marks

**Theorem 13.2.** 
**[PROVED]** Let $G$ be a set of $k$ integers with $r_G(d)=0$ for $1\le d<s$ and $r_G(d)=1$ for $s\le d<T$. Then for every integer $h$ with $2s\le h\le T/2$

```math
h^4\ \le\ 512\,k^4\Bigl(h\,(k-2s+1)_++\tfrac32s^2\Bigr).
```

So $T\le2\max\bigl(2s,\ (1024k^4m)^{1/3},\ 6.3\thinspace k\sqrt s\bigr)+1$ with $m:=(k-2s+1)_+$.

*Proof.* 
Let $F:=1_G*1_{[0,h-1]}$, $K(t):=(h-\lvert t\rvert)_+$ and $C_j:=\sum_xF(x)F(x+jh)=\sum_dr_G(d)K(jh-d)$. Then $C_0=kh+2\sum_{d=s}^{h-1}(h-d)=kh+(h-s)(h-s+1)$. Because $2h-1<T$ and $s\le h$: $C_1=\sum_{d=s}^{2h-1}(h-\lvert h-d\rvert)=h^2-s(s-1)/2$. So $\Delta:=C_0-C_1=h(k-2s+1)+\tfrac32s(s-1)$. As in Theorem 3.1: $\sum_jC_j=hk^2$, $C_j\ge0$ and $C_0-C_j\le j^2\Delta$; and $\Delta>0$. Let $J_0:=\lfloor\sqrt{C_0/(2\Delta)}\rfloor$. The $2J_0+1\ge\sqrt{C_0/(2\Delta)}$ terms with $\lvert j\rvert\le J_0$ are at least $C_0/2$. So $hk^2\ge C_0^{3/2}/(2\sqrt{2\Delta})$, that is $C_0^3\le8h^2k^4\Delta$; and $C_0\ge(h-s)^2\ge h^2/4$. For the second statement take $h=\lfloor T/2\rfloor$, if this is at least $2s$: then $h^3\le1024k^4m$ or $h^4\le1536k^4s^2$.
 ∎

For $k\ge4s$ this is $T\le21k^{5/3}$, the order of the mark bound (Theorem 3.1): a block with $4s$ marks or more gets nothing from its separation, in this method. For $k\le2s$ Theorem 4.5 is better.

### 13.3 The curve of exponents

Let $\tau\in(0,1]$. All bounds for the numbers of marks in this section are bounds with a constant: $O(T^\tau)$ marks. Let $c_Q(\tau)$ be the infimum of the $c$ for which there are $\lambda>1$ and $C_0$ such that for all large $s$ a Sidon set with no difference below $s$, at most $C_0T^\tau$ marks ($T=s^\lambda$) and span at most $s^c$ measures $[s,T)$. Let $c_P(\tau)$ be the infimum of the $c$ for which a perfect difference set exists with $a_n=O(n^c)$ and $A(R(N))=O(N^\tau)$ for infinitely many $N$. An infimum of $2$ does not say that the exponent $2$ itself is possible.

**Proposition 13.3.** 
**[PROVED]** (i) For $\tau<3/5$ no such object exists. (ii) $c_Q(\tau)\ge2$ and $c_P(\tau)\ge2$. (iii) $c_Q(\tau)\le3\tau/(2\tau-1)$ for $\tfrac23\le\tau<1$, and $c_Q(1)=2$. (iv) $c_P(\tau)\le6\tau^2/(2\tau-1)$ for $\tfrac23\le\tau<1$, and $c_P(1)\le3$.

*Proof.* 
(i) For a PDS, $A(R(N))\ge(N/2)^{3/5}$ by Corollary 3.2. For a separated set with $k$ marks that measures $[s,T)$, $T\ge2s$: the labels of $[s,2s)$ are gaps, so $k>s$; then Theorem 13.2 gives $T\le2\max(2k,(1024k^5)^{1/3},6.3k^{3/2})+1=O(k^{5/3})$. (ii) The labels of $[s,2s)$ are gaps, so the span is at least $s^2$; and $\alpha\ge2$. (iii) Lemma 8.14 (for a prime power $q\ge T^{2/3}$, see Theorem 10.7) with $q$ of the order $T^\tau$ and $\Phi=[1,s)$, where $T=s^{1/(2\tau-1)}$: then $f<s$ and $fT/q\le sT^{1-\tau}=T^\tau$, so the set has $O(T^\tau)$ marks and span $O(T^{3\tau})=O(s^{3\tau/(2\tau-1)})$, it has no difference below $s$, and it measures $[s,T]$. For $\tau=1$ take the block of Lemma 8.2 as in Proposition 13.1: it has $2(T-s)$ marks and span $O(T^2)=O(s^{2\lambda})$, for every $\lambda>1$. (iv) For $\tau<1$: Theorem 10.7. For $\tau=1$ a greedy construction is sufficient. Start with $\lbrace 1\rbrace $. For $n=1,2,\dots$: if $n$ is not yet a difference, add a pair $\lbrace t,t+n\rbrace $ with $44n^3\le t\le88n^3$ such that the set stays a Sidon set. The set has $k\le2n$ marks at that moment, and by the count of Step C of Lemma 8.14 with $f=0$ at most $2k^3+4k^2+6k\le44n^3$ values of $t$ are excluded; so $t$ exists. The union is a PDS. The pair of $n$ is the new pair, or it is a pair of earlier marks; so $a_n\le88n^3+n$ and $R(N)\le89N^3$. A pair that was added for a label $n$ has $t\ge44n^3$; so the marks up to $R(N)$ come from labels $n\le1.3N$, and $A(R(N))\le1+2.6N$.
 ∎

<!-- tex-cols: |r|r|r|r| -->
| $\tau$ | proved lower bound | $3\tau/(2\tau-1)$ | $6\tau^2/(2\tau-1)$ |
|---|---|---|---|
| $2/3$ | 2 | 6 | 8 |
| $0.75$ | 2 | 4.5 | 6.75 |
| $0.9$ | 2 | 3.375 | 6.075 |
| $\to1$ | 2 | $\to3$ | $\to6$ |
| $1$ | 2 | 2 | 3 |

So Question Q is consistent with every proved inequality for every $c\ge2$: the proved inequalities bound marks and reach, and the span enters only through the count of pairs. The constructions miss Question Q at the margin: the upper estimate for $c_Q$ tends to $3$ from above for $\tau\to1$. The two upper estimates have another value at $\tau=1$; it is not proved that the functions $c_Q$ and $c_P$ themselves jump there. For $\tfrac35\le\tau<\tfrac23$ no object is known; that is the question of the exponent of $m_N$ (Question 3).

### 13.4 Patches of a Singer lift cost the span $Hv$, for pairs of new marks

The span $q^3$ of Lemma 8.14 comes from Step C: about $q$ holes get one pair each. A span $q^{2+\eta}$ with $\eta<1$ for these pairs would lower all upper curves.

**Proposition 13.4 (the density of patches).** 
**[PROVED]** Let $X\subset[0,v)$ be a Sidon set, $N<v$, and $P$ a finite set of integers, disjoint from $X$, such that $X\cup P$ is a Sidon set. (i) For every interval $J$ of $v$ integers, no difference of $P\cap J$ is a difference of $X$. (ii) Let $h^*$ be the largest number of labels $d\le N$ outside $\mathcal{D}(X)$ that are differences of one set $E\subset[0,v)$ with $\mathcal{D}(E)\cap\mathcal{D}(X)=\emptyset$. If $H$ labels $d\le N$ are differences of pairs inside $P$, then

```math
H\ \le\ h^*\Bigl(\Bigl\lfloor\frac{\operatorname{diam}P}{v-N}\Bigr\rfloor+1\Bigr).
```

So for $h^*>0$ the diameter of $P$ is at least $(H/h^*-1)(v-N)$.

*Proof.* 
(i) is the Sidon property of $X\cup P$. (ii) Let $p_0:=\min P$, and cut the integers from $p_0$ on into the cells $[p_0+i(v-N),\thinspace p_0+(i+1)(v-N))$, $i\ge0$. Give each counted pair to the cell of its smaller element. The interval of $v$ integers that starts at the start of that cell contains the pair, because the difference is at most $N$. By (i), after a translation of that interval to $[0,v)$, the pairs of one cell supply at most $h^*$ labels. Only the cells with $i\le\operatorname{diam}P/(v-N)$ contain an element of $P$.
 ∎

Only pairs of two new marks are counted in (ii).

**[COMPUTED]** (reported; no program here) For cut lifts of Singer sets, with $N=\lfloor1.5q^{3/2}\rfloor$: $h^*$ was $4,3,5,6,6$ for $q=17,23,31,41,53$ (exact); the largest set $E$ of (ii) has at most $10$ elements for all $q\le127$ (exact). A first-fit choice of the pairs gave a span of about $2.5Hv/\ln q$ for $q\le199$, between $0.25q^3$ and $0.57q^3$, with no trend. For $q=47$ no position near the lift was compatible with the lift except the positions of the next turn of the same Singer set; so the holes need pairs of two new marks, and the proposition applies. A second Singer lift as a supplier of the pairs had conflicts for almost all pairs when its modulus was $q^2$, and in $1620$ samples with a modulus up to $q^3$ a system without conflicts for all holes occurred $4$ times (all for $7$ holes at $q=23$).

Reading. **[HEURISTIC]** If $h^*$ grows at most like a power of $\log q$, as these data and a random model suggest, and if the holes are patched by pairs of new marks, the patches of a cut of a Singer lift for $[1,T]$ with $H$ holes cost the span $Hv$ up to logarithms. A typical cut has $H\approx T^2/(2v)$ holes, so $Hv\approx T^2/2$; the expected number of holes is not a lower bound for the best cut. The statement needs information on both $H$ and $h^*$. A Sidon set that measures $[1,T]$ in a span $T^{2-\eta}$ would be cheaper than these patches. That is a question of its own (Question 12), and nothing proved excludes it.

### 13.5 What a sparse checkpoint forces

**Proposition 13.5.** 
**[PROVED]** Let $A$ be a PDS, $N\ge600$, $M:=A(R(N))$ with $8\sqrt N\le M\le N/16$, and $r:=4M$. Then the set $B:=A\cap[1,R(r)]$ has at most $r/4$ elements, measures all of $[1,r]$, and measures at least $3N/8$ of the labels of $(r,N]$.

*Proof.* 
An element of $A$ above $R(r)$ has a distance larger than $r$ from every other element. Let $G':=A\cap(R(r),R(N)]$; it has at most $M$ elements. The pair of a label of $(r,N]$ is in $B$, in $G'$, or it has its top in $G'$ and its bottom in $B$. Pairs in $G'$ with a difference of at most $N$: at most $\lvert G'\rvert N/r\le N/4$. Pairs of the third kind have their top in $(R(r),R(r)+N]$; there are at most $N/r+1$ such tops, each with at most $\sqrt{2N}+1$ partners in an interval of $N$ integers. This is at most $N/8$. So at least $N-r-N/4-N/8\ge3N/8$ labels have their pair in $B$.
 ∎

So a sparse checkpoint gives one block for many shells: $r/4$ marks that measure $[1,r]$ and a proportion of $[1,N]$, with $N\ge(r/4)^{1/(1-\delta)}$ if $M\le N^{1-\delta}$. With $a_n\le Cn^c$ this gives $Cr^c\ge3N/8$, so $c\ge1/(1-\delta)$, which is less than the known $c\ge2$ in the possible range $\delta\le2/5$. The question whether $A(R(N))=O(N^{1-\delta})$ for infinitely many $N$ forces an exponent $g(\delta)\ge3$ is **[OPEN]**; the proved bounds for the infimum $g(\delta)$ of the possible exponents are $2\le g(\delta)\le6(1-\delta)^2/(1-2\delta)$ for $0<\delta\le1/3$ (Proposition 13.3 with $\tau=1-\delta$).

**Remark 13.6 (two floors; a test of the history).** 
(arithmetic; the floors are proved, the values of the family are those of the proof of Theorem 10.7) In the family of Theorem 10.7 a block has $O(T^\tau)$ marks, span $T^\sigma$ and stage ratio $\lambda$, and the exponent is $\lambda\sigma$. The count of pairs gives $\sigma\ge2\tau$ and the marks give $\lambda\ge1/\tau$; the product of the two floors is $2$. The family has $\sigma=3\tau$ and $\lambda>2\tau/(2\tau-1)$. At $\tau=2/3$: both floors give $\tfrac32\cdot\tfrac43=2$; the ratio at its floor and the present span give $\tfrac32\cdot2=3$; the span at its floor and the present ratio give $4\cdot\tfrac43=\tfrac{16}3$. No floor is proved unreachable in general. With at most $2s$ marks the ratio $\tfrac32$ is unreachable, by Corollary 4.6.

**[COMPUTED]** (reported; no program here) Do the old differences hit the new lift at generic places, as the estimate of Theorem 10.7 assumes in the worst case? For an old cut lift of a Singer set of order $q_1\le23$ and a new Singer set of order $q_2\le401$, over all pairs of multipliers ($2.05\cdot10^6$ pairs), the number of marks of the new set that an old difference hits agreed with the count for random edges to $0.3\thinspace \%$ (one row: $1\thinspace \%$), and the least number of deletions over all multipliers was $0.45$ to $0.67$ times the number of old differences, that is $1.75$ to $5.5$ times $q_1+1$. No pair of multipliers concentrates the hits on few marks.

**Corollary 13.7 (forced reuse of witness pairs).** 
**[PROVED]** Let $A$ be a PDS, $N\ge1$, and $V_N$ the set of the endpoints of the pairs of the labels in $(N,2N]$. For every integer $1\le r\le N$: $\lvert V_N\rvert>r/8$, or $V_N$ contains both endpoints of the pairs of at least $r/16$ labels of $[1,r]$.

*Proof.* 
Proposition 8.8(i) for $G=V_N$ with $E\ge N$ gives $\lvert V_N\rvert+2h(r)\ge r/3$. If $\lvert V_N\rvert\le r/8$, then $h(r)\ge5r/48$, and $h(r)$ is the number of labels up to $r$ whose pair is in $V_N$.
 ∎

So a shell with few marks must use the pairs of many smaller labels: the reuse of marks between scales is forced, without any order of construction. Due to a Claude referee of Astra's sixth round; the notes reports did not see it; writer.

## 14. Question 4 in exact form: sorted blocks and a coupled certificate

Question 4 of the first version asked for a “sorted” selective block and said, as a sketch, that it gives the exponent $3$ for all $n$ together with quadratic checkpoints. A Claude agent made the question exact and proved the implication. The third notes report derived Lemmas 14.1, 14.2, Theorem 14.3, Propositions 14.4, 14.6 and Theorem 14.7 again (other family), and corrected Propositions 14.5 and 14.8; the present forms of these two, and the paragraph “Two more forms”, are by the writer and have no referee pass.

### 14.1 The finite problem and the implication

**Definition.** Let $N\ge1$, $I\subseteq[1,N]$ and $c_1,c_2>0$. A *block* for $(N,I)$ with a *level bound* $\ell:I\to[0,\infty)$ is a family of integers $x_d\in[0,c_1N)$, $y_d\in[0,\ell(d)]$, $d\in I$, such that: (S1) the $2\lvert I\rvert$ points $(x_d,y_d)$, $(x_d+d,y_d)$ of $\mathbb{Z}^2$ are distinct; (S2) the difference vectors of the ordered pairs of distinct points are distinct; (S3) no difference vector is $(t,0)$ with $0<t\le N$, $t\notin I$. The block is *sorted* if $\ell(d)=c_2d$. Question 4: are there constants $c_1,c_2$ such that a sorted block exists for every $N$ and every $I$?

**Lemma 14.1.** 
**[PROVED]** (i) The restriction of a block for $(N,[1,N])$ to the rows of $I$ is a block for $(N,I)$. (ii) Let $W:=\lceil c_1N\rceil+N-1$ and $M\ge2W+1$ an integer. For a block for $(N,I)$ the set $C:=\lbrace x+My\rbrace $ over its points is a Sidon set with $2\lvert I\rvert$ elements; $\mathcal{D}(C)\cap[1,N]=I$; a difference of two points on one level is in $[1,W]$; a positive difference of two points on different levels is at least $M-W$ and has a residue modulo $M$ in $[0,W]\cup[M-W,M-1]$.

*Proof.* 
(i) (S1) and (S2) pass to a subset of the rows. If two points of rows of $I$ have the difference $(t,0)$ with $0<t\le N$, the two points of the row $t$ of the full block have the same difference vector; by (S2) the pairs are equal, so $t\in I$. (ii) A difference is $\Delta x+M\Delta y$ with $\lvert\Delta x\rvert\le W$, and it determines $\Delta x$ and $\Delta y$ because $M>2W$. So (S1) and (S2) give the Sidon property. A difference of at most $N\le W$ has $\Delta y=0$, so it is a vector $(t,0)$ and $t\in I$ by (S3).
 ∎

**Lemma 14.2 (compact stage).** 
**[PROVED]** Let $B\subset[1,X]$ be a non-empty finite Sidon set with $\max B=X$, $N\ge X$, $I:=[1,N]\setminus\mathcal{D}(B)$, and a block for $(N,I)$. Let $W$ be as above, $P:=X+W+1$, $M:=X+3W+1$, $C$ the set of Lemma 14.1 and $B':=B\cup(P+C)$. Then $B'$ is a Sidon set, $[1,N]\subseteq\mathcal{D}(B')$, the new elements are larger than $X$, and the pair of $d\in I$ has its top at most $X+2W+1+(X+3W+1)\thinspace y_d$.

*Proof.* 
Every element of $\mathcal{D}(B)$ is less than $X\le N$, and a difference of $C$ is in $I$ or larger than $N$; so $\mathcal{D}(B)\cap\mathcal{D}(C)=\emptyset$. A cross difference is $(P-b+x)+My$ with $P-b+x\in[W+1,X+2W]=[W+1,M-W-1]$. It is larger than $N$, so it is not in $\mathcal{D}(B)$, and by its residue modulo $M$ it is not in $\mathcal{D}(C)$. Two equal cross differences give a common element of $\mathcal{D}(C)$ and $\mathcal{D}(B)$, or equal pairs. The top of the pair of $d$ is $P+x_d+d+My_d$.
 ∎

The stage is compact: the block starts at the distance $O(N)$, as in Lemma 2.2. With the far placement of Lemma 8.1 every new pair has a top of the order $N^2$ and the bound of the next theorem is lost.

**Theorem 14.3 (sorting exponent).** 
**[PROVED]** Let $0\le a\le1$ and $c_1,c_2>0$. Suppose that for every $N\ge1$ there is a block for $(N,[1,N])$ with the level bound $\ell(d)=c_2\min(N,N^ad)$. Then there are a perfect difference set $A$ and integers $N_1<N_2<\cdots$ with

```math
R(N_j)\le K\,N_j^2\quad(j\ge1),\qquad a_n\le K^{2+a}\,n^{3+2a}\quad(n\ge1),\qquad K:=(3c_1+5)c_2+2c_1+4 .
```

For $a=0$ this is the implication of Question 4: sorted blocks with bounded constants give $a_n\le K^2n^3$ for all $n$ together with quadratic checkpoints.

*Proof.* 
Let $B_0:=\lbrace 1\rbrace $, $X_0:=1$, and for $j\ge1$: $N_j:=X_{j-1}$, $B_j$ the set $B'$ of Lemma 14.2 for the restriction of the block of $N_j$ to $I_j:=[1,N_j]\setminus\mathcal{D}(B_{j-1})$, and $X_j:=\max B_j$. The label $N_j$ is in $I_j$, so $X_j>N_j$ and $N_j\to\infty$; the union $A$ is a PDS. With $X_{j-1}=N_j$, $W\le(c_1+1)N_j$ and $y_d\le c_2N_j$, Lemma 14.2 gives $X_j\le(2c_1+3)N_j+1+((3c_1+4)N_j+1)c_2N_j\le KN_j^2$. Let $n\in I_j$ with $j\ge2$. Then $n>N_{j-1}$, so $N_j=X_{j-1}\le KN_{j-1}^2<Kn^2$, and $a_n\le(2c_1+3)N_j+1+((3c_1+4)N_j+1)c_2N_j^an\le KN_j^{1+a}n<K^{2+a}n^{3+2a}$. A label $n\le N_j$ outside $I_j$, with $n>N_{j-1}$, has $a_n\le X_{j-1}<Kn^2$. And $a_1\le X_1\le K$.
 ∎

**Proposition 14.4 (the exponent $a=\tfrac12$ is true).** 
**[PROVED]** Let $q$ be a prime with $q\ge2N+1$, $y_d:=d^2\bmod q$, and $x_d:=q-d/2$ for even $d$, $x_d:=(q-d)/2$ for odd $d$. This is a block for $(N,[1,N])$ with $x_d<q$ and $y_d\le\min(q,\sqrt q\thinspace d)$. With the least such prime, $c_1<4$ and $y_d<4\min(N,\sqrt N\thinspace d)$.

*Proof.* 
The abscissas of the $2N$ points are congruent to $\mp d/2$ modulo $q$: $2N$ distinct non-zero residues $u$, and the level of a point is $4u^2\bmod q$. Equal difference vectors of two ordered pairs give equal differences of the residues and of their squares, so equal pairs, as in Lemma 8.2. For $d\le\sqrt q$, $y_d=d^2\le\sqrt qd$; for $d>\sqrt q$, $y_d<q<\sqrt qd$.
 ∎

With Theorem 14.3 this gives the exponents $(2,4)$: the content of Theorems 2.3 and 2.4. Every admissible value $a<\tfrac12$ would be a result between these theorems and Question 4. Let $a^*$ be the infimum of the admissible $a$; so $0\le a^*\le\tfrac12$. An infimum need not be admissible itself.

**Proposition 14.5 (the level maps of the parabola do not sort better).** 
**[PROVED]** Let $q\ge2N+1$ be an odd prime, $e$ and $b\not\equiv0\pmod q$ integers, $y_d:=(bd^2+e)\bmod q\in[0,q)$, and $c\ge1$. If $y_d\le cd$ for all $1\le d\le N$, then $N<c(4c+6)$. So for $N\ge10$ every such level map has $\max_dy_d/d>(\sqrt{4N+9}-3)/4$. (For small $N$ this is false: $N=1$, $q=3$, $b=1$, $e=2$ gives $y_1=0$.)

*Proof.* 
Suppose $N\ge c(4c+6)$, and let $j_0:=\lceil4c+4\rceil$; then $3\le j_0\le N$ and $q>2N\ge2c(j_0+1)$. Let $\Delta_d:=y_{d+2}-2y_{d+1}+y_d$ for $d\le j_0-2$. Then $\Delta_d\equiv2b\pmod q$, and $\lvert\Delta_d\rvert\le2c(d+1)$ because $0\le y_j\le cj$. Let $t:=\Delta_1$; then $t\ne0$ and $\lvert t\rvert\le4c$. For $d\le j_0-2$ we have $\lvert\Delta_d-t\rvert\le2c(d+3)<q$, so $\Delta_d=t$, and $y_j=y_1+(j-1)(y_2-y_1)+t(j-1)(j-2)/2$ for $j\le j_0$. For $j\ge4c+4$ we have $(j-1)(j-2)/2>c(2j-1)$. If $t\ge1$, then $y_{j_0}\ge-(j_0-1)c+(j_0-1)(j_0-2)/2>cj_0$. If $t\le-1$, then $y_{j_0}\le c+2c(j_0-1)-(j_0-1)(j_0-2)/2<0$. Both are impossible. For the second statement let $N\ge10$ and $c_m:=\max_dy_d/d$. If $c_m<1$, the first statement with $c=1$ gives $N<10$. So $c_m\ge1$, and the first statement with $c=c_m$ gives $N<c_m(4c_m+6)$.
 ∎

The maps $y\mapsto(by+e)\bmod q$ of the levels keep the block of Proposition 14.4 a Sidon set. So this algebraic family has the sorting exponent $\tfrac12$ exactly and does not answer Question 4.

**Proposition 14.6 (the only bound found for the constants).** 
**[PROVED]** A Sidon set of $n$ points in a box of $\mathbb{Z}^2$ with the sides $\mathcal A,\mathcal B$ has $n^2\le(\mathcal A+a-1)(\mathcal B+b-1)(1+(n-1)/(ab))$ for all integers $a,b\ge1$. So sorted blocks for all large $N$ need $(c_1+1)c_2\ge4$.

*Proof.* 
Let $k_t$ be the number of points in the window $t+[0,a)\times[0,b)$. At most $(\mathcal A+a-1)(\mathcal B+b-1)$ windows meet the box, and $\sum_tk_t=nab$. An ordered pair of distinct points with the difference $v$ is in $(a-\lvert v_1\rvert)_+(b-\lvert v_2\rvert)_+$ windows, and different pairs have different $v$; so $\sum_tk_t(k_t-1)\le a^2b^2-ab$. The Cauchy–Schwarz inequality gives the bound. For a sorted block, $n=2N$ and the box has the sides $(c_1+1)N+1$ and $c_2N+1$; take $a=b=\lceil N^{3/4}\rceil$ and let $N\to\infty$.
 ∎

This bound does not use the sorting. No bound that uses it was found, and Question 4 is open in both directions. **[COMPUTED]** (reported; no program here) Exact search gave the least possible $c_1$ for $N\le10$ and $c_2=1,2,4$; a random search found sorted blocks for $N\le96$ only with $c_1c_2$ of about $N/5$. The same search has the same limits on the problem without sorting, where blocks with bounded constants exist (Lemma 8.2). So its failure is no evidence against Question 4.

*Two more forms.* **[PROVED]** (a) Question 4 holds if and only if there is a constant $L_0$ such that for every $N$ a Sidon set of non-negative integers exists in which every $d\le N$ has a pair $\lbrace t_d,t_d+d\rbrace $ with $t_d\le L_0Nd$, with $2N$ distinct endpoints. Proof: from such a set take $x_d:=t_d\bmod N$ and $y_d:=\lfloor t_d/N\rfloor\le L_0d$. The map $(x,y)\mapsto x+Ny$ sends the points $(x_d,y_d)$ and $(x_d+d,y_d)$ to $t_d$ and $t_d+d$. So the points are distinct, and equal difference vectors give equal differences in the Sidon set, hence equal pairs. This is a sorted block with $c_1=1$, $c_2=L_0$. Conversely Lemma 14.1 with $M=2W+1$ gives from a sorted block a Sidon set with the tops $W+M(c_2d)=O(Nd)$. (b) A weaker hypothesis gives the same exponents $(2,3)$. Let $K$ be the number of Theorem 14.3 and $c_0:=K^{-1/2}$. Suppose that for every $N$ and every $I\subseteq(c_0\sqrt N,N]$ a block for $(N,I)$ exists with the level bound $\ell(d)=c_2\min(N,d^3/N)$. Proof: in the construction of Theorem 14.3 a label $d\in I_j$ has $N_j<Kd^2$, that is $d>c_0\sqrt{N_j}$; so these blocks are sufficient. The levels are at most $c_2N_j$, so $X_j\le KN_j^2$; and the top of the pair of $d$ is at most $(2c_1+4)N_j+(3c_1+5)c_2d^3\le(2c_1+4)Kd^2+(3c_1+5)c_2d^3$. Nothing is claimed for another constant $c_0$.

### 14.2 Clusters in the designed set of Section 6.1

In Theorem 6.1 each prime of a level carries one pair $\lbrace 0,d\rbrace $ in its low digit, and Proposition 6.3 shows that this costs a cube. The next theorem lets a prime carry a cluster.

**Theorem 14.7 (clusters in the low digit).** 
**[PROVED]** Take the data of Section 6.1 without the condition on the number of elements of $P_k$, and $U_k:=\lfloor B_{r(k)+1}/8\rfloor$. For every level $k$ and every $p\in P_k$ let $G_{k,p}\subset[0,U_k]$ be a finite non-empty set, and let $A_{\le k}:=A_{<k}\cup\lbrace \tau_k(p)+x:p\in P_k,\ x\in G_{k,p}\rbrace $, $A:=\bigcup_kA_{\le k}$, with $A_{<k_0}=\lbrace 1,2\rbrace $. Assume (C1) and (C2) of Theorem 6.1 and: (K1) every $G_{k,p}$ is a Sidon set; (K2) $\mathcal{D}(G_{k,p})\cap\mathcal{D}(G_{k,p'})=\emptyset$ for $p\ne p'$ in $P_k$; (K3) $\mathcal{D}(G_{k,p})\cap\mathcal{D}(A_{<k})=\emptyset$. Then $A$ is a Sidon set, and every element of level $k$ is less than $B_{k+1}/4$. If also (K4) $[1,D_k]\subseteq\mathcal{D}(A_{<k})\cup\bigcup_p\mathcal{D}(G_{k,p})$ with $D_k\to\infty$, then $A$ is a PDS with $a_d<B_{k+1}/4$ for $d\le D_k$.

*Proof.* 
Follow the proof of Theorem 6.1. An element is a seed or a triple $(k,p,x)$ with $x\in G_{k,p}$ and the value $\tau_k(p)+x$. Facts 1, 2, 3 use only that the low part is at most $B_{R+1}/8$; they hold. Let $s_1+s_2=s_3+s_4$, with the largest level $K$ at $s_1=(K,p_1,x_1)$ and at $s_3=(K,p_3,x_3)$. *Case A* ($s_2,s_4$ of level $\le r(K)$): as there, $p_1=p_3$, so $x_1-x_3=s_4-s_2$. If this is $0$, the labels are equal by induction. If not, its absolute value is in $\mathcal{D}(G_{K,p_1})\cap\mathcal{D}(A_{<K})$, against (K3). *Case B1* ($s_2,s_4$ of level $K$): as there, $p_1=p_3$ and $p_2=p_4$ after an exchange, and $x_1+x_2=x_3+x_4$. If $p_1\ne p_2$, then $x_1-x_3=x_4-x_2$ is $0$ or its absolute value is a common difference of two clusters, against (K2). If $p_1=p_2$, the four numbers are in one Sidon set (K1). *Case B2* ($s_2,s_4$ of a level between): if $p_1\ne p_3$, the contradiction with (C2) is the same; if $p_1=p_3$, finish as in Case A.
 ∎

**Proposition 14.8 (the exponent of a tower with clusters).** 
**[CONDITIONAL]** Let $0\le\mu<1$, $\eta\ge0$, $C_0\ge2$, $\kappa:=(1-\mu)/(1+\eta)$, $\rho^*(\kappa):=\bigl(1+3\kappa-\sqrt{(1+3\kappa)^2-4\kappa^2}\bigr)/(2\kappa^2)$ and $0<\rho<\rho^*(\kappa)$. Take $q_j\in(2^{2j-1},2^{2j+1}]$, all levels $k\ge k_0$, $r(k)=\lfloor\sqrt\rho\thinspace k\rfloor$, $D_k:=\lfloor U_k^{1/(1+\eta)}\rfloor$, $y:=\kappa\rho$, and let $P_k$ be a set of primes in $(2^{y(k-1)^2+(k-1)^{3/2}},2^{yk^2+k^{3/2}}]$. Hypothesis: the construction of Theorem 14.7 can be made level by level, so that for every $k$, with the set $A_{<k}$ that the earlier levels and their primes gave, there are at most $D_k^{1-\mu+o(1)}$ primes in $P_k$ and clusters with at most $C_0D_k^\mu$ marks that satisfy (K1) to (K4). Then the set is a PDS with $a_n\le n^{(1+\eta)/\rho+o(1)}$. For $\mu=\eta=0$ and clusters $\lbrace 0,d\rbrace $ this is Corollary 6.2 ($\rho^*=2-\sqrt3$). Let $\eta=c\mu$. The number $z:=(1+\eta)/\rho^*$ is less than $2+\sqrt3$ for all sufficiently small $\mu>0$ if and only if $c\le2\sqrt3-1=2.464\ldots$

*Proof.* 
$U_k=2^{\rho k^2+O(k)}$. The interval of $P_k$ has more than $2^{yk^2}\ge D_k^{1-\mu}$ primes for large $k$, by the prime number theorem (for $y>0$); these intervals are pairwise disjoint and, for large $k$, above all $q_j$ with $j\le k$. So $Y_k=2^{yk^2+o(k^2)}$. (C1) is $2y<1-\rho$ in the exponents. If both alternatives of (C2) fail for a $k'$, then $k^2-k'^2<yk^2+o(k^2)$ and $k'^2-\rho k^2<y(k^2+k'^2)+o(k^2)$, so $(1-y)^2\le\rho+y$. So (C1) and (C2) hold for large $k$ if $(1-y)^2>\rho+y$, that is $\kappa^2\rho^2-(1+3\kappa)\rho+1>0$, that is $\rho<\rho^*(\kappa)$; then also $2y<1-\rho$. A label $d\in(D_{k-1},D_k]$ has $a_d<2^{k^2+O(k)}$ and $d>2^{\rho k^2/(1+\eta)-O(k)}$.

The last statement. With $\rho=(1+\eta)/z$ the equation of $\rho^*$ is $z^2-(4+(c-3)\mu)z+(1-\mu)^2=0$, and $z$ is its larger root. Let $E:=2+\sqrt3$, so $E^2-4E+1=0$. The value of the polynomial at $E$ is $\mu((3-c)E-2)+\mu^2$. For small $\mu$, $E$ is above the smaller root; so $z<E$ if and only if this value is positive, that is $c<3-2/E+\mu/E=2\sqrt3-1+\mu/E$. For $c\le2\sqrt3-1$ this holds for every small $\mu>0$; for $c>2\sqrt3-1$ it fails for small $\mu$. At $c=2\sqrt3-1$ the gain is of the second order in $\mu$. The program `v2_checks.py` evaluates $z$ below, at and above the threshold.
 ∎

So clusters lower the exponent $2+\sqrt3$ of the designed set if, for a small fixed $\mu>0$, about $D^{1-\mu}$ clusters with $O(D^\mu)$ marks fit in boxes of the length $D^{1+c\mu}$ with $c\le2\sqrt3-1$, at every level, with the conditions (K1) to (K4) for the history that the tower itself made. The existence of such clusters is **[OPEN]**. **[HEURISTIC]** Clusters with random positions need $c\ge3$, by the count of their differences against the box: they are on the wrong side of the threshold. The bins of a Singer set (Proposition 8.6) have $c=\tfrac12$ and disjoint differences by algebra, but they measure every short difference, also the old ones. So the missing object is the same as in Question 4: a dense algebraic family in which the place of the pair of a small label is under control.

### 14.3 The sorting exponent of the algebraic families

**[REPORTED]** A Claude agent studied which sorting exponents the known algebraic Sidon sets in two coordinates can give, and the referee of the other family (Astra) accepted the following statements, with the scope that is given here. The proofs are not included; the writer did not derive them.

- *Planar functions of Dembowski–Ostrom type.* For an odd prime $p>3$ and a planar function of this type over a field of the characteristic $p$, every block of labels $1,\dots,N<p$ on its graph, in every admissible frame, has a level function that is the quadratic function of the parabola (Proposition 14.4) up to a unit factor and a shift. So by the argument of Proposition 14.5 these blocks do not have a sorting exponent below $\tfrac12$, also in the weak form of Section 14.1. No classification of all planar functions is used or claimed.
- *Three families with discrete logarithms* (the Sidon sets of Golomb type, of Bose type, and of Singer type with $q=r^2$), in three specified directions that come from an involution: if the levels are at most $c_2N^ad$ for the labels $d\le N$, and the order $q$ of the field is $O(N)$, then $c_2\gg N^{1/2-a}/\log^2N$. So these blocks have no sorting exponent below $\tfrac12$ in that regime. The proof uses bounds for character sums (Jacobi sums; a bound of Katz for sums over a line). It is not proved for $q/N$ unbounded, and the finite searches for other directions do not classify all directions.
- *Counting permits the exponent $0$.* The count of Proposition 14.6 in boxes of all sizes forces $\max_{d'\le d}y_{d'}\ge(4-o(1))d^2/((c_1+1)N)-1$ and no more; the profile $y_d=d$ satisfies all these counts. So no count of this kind forces a positive sorting exponent.

So Question 4 is open: the algebraic families that were tested give $\tfrac12$, and counting gives no bound.

## 15. A window theorem, the gap question, and the spans of the pairs

This section is from version 2.1. Its sources are two more rounds of Astra (GPT-6.2) and the two reports of a Claude referee on them; so each statement that is marked “two families” had a proof by one family and a new derivation by the other. The writer derived all proofs of this section again. Statements with one check only say so. **No statement of this section gives a new unconditional bound for $a_n$**: the results on spans give the known bound $n^2/\log n$ again, with the known constant, and the results on rulers do not decide the finite question of Section 0.

### 15.1 Several turns of a modular Sidon set do not beat one cut by a power

A natural way to a short ruler for $[1,T]$: take a set $S$ modulo $v$ whose differences are distinct (a *modular Sidon set*, for example a Singer set), and take elements in several turns, $s+bv$ with $0\le b\le k$, so that pairs in different turns measure the labels that one cut loses.

**Theorem 15.1 (window theorem).** 
**[PROVED]** (two families) Let $v\ge2$, and let $S\subset\mathbb{Z}_v$ be a modular Sidon set. Let $A\subset\mathbb{Z}$ be a finite Sidon set whose residues modulo $v$ are in $S$, with the diameter $L$, $k:=\lfloor L/v\rfloor$, and let $[1,T]\subseteq\mathcal{D}(A)$ with $1\le T<v$. Let $r_s$ be the number of elements of $A$ in the class $s$, and $g$ the largest cyclic gap of $S$. Then:
- (i) $\sum_s\binom{r_s}2\le k$;
- (ii) every $s\in S$ that has another element of $S$ at a cyclic distance of at most $T$ is a residue of an element of $A$;
- (iii) some set of $T+1$ consecutive residues contains at most $\mu(k):=\max(2,4\sqrt k)$ elements of $S$;
- (iv) $T+1<g\thinspace (1+\mu(k))$.

*Proof.* 
(i) Two elements of one class differ by one of $v,2v,\dots,kv$, and all differences of $A$ are distinct. (ii), (iii) Call an integer $x$ a *site* if its residue is in $S$, and let $B_x:=\lbrace b\in\mathbb{Z}:x+bv\in A\rbrace $; so $B_{x+v}=B_x-1$. Let $x<y$ be sites with $y-x\le T$. The label $y-x$ is $a-a'$ with $a,a'\in A$. The residues of $a,a'$ are in $S$ and have the difference $y-x$ modulo $v$; because $S$ is a modular Sidon set, they are the residues of $y$ and of $x$. So $a=y+bv$, $a'=x+b'v$, and $b=b'$. Hence $B_x\cap B_y\ne\emptyset$, which gives (ii). Two common elements $b\ne c$ would give two pairs of $A$ with the difference $y-x$. So $\lvert B_x\cap B_y\rvert=1$.

*A lemma on sets.* Let $m\ge3$ finite sets have pairwise intersections with exactly one element and no common element. Then $\sum_i\binom{\lvert B_i\rvert}2\ge m^2/16$. Proof: let $t<m$ be the largest number of the sets that contain one point $P$. If $t\le\sqrt m$: each set meets the $m-1$ others, and each of its points is in at most $t-1$ others, so it has at least $(m-1)/(t-1)\ge\sqrt m+1$ points; the sum is at least $m^2/2$. If $\sqrt m<t\le m/2$: at least $m/2$ sets do not contain $P$, and each of them meets the $t$ sets through $P$ in $t$ different points; the sum is at least $\tfrac m2\binom t2\ge m(m-\sqrt m)/4\ge m^2/16$. If $t>m/2$: one set does not contain $P$ and has at least $t\ge(m+1)/2$ points; $\binom t2\ge(m^2-1)/8\ge m^2/16$.

Now suppose that every set of $T+1$ consecutive integers has more than $\mu(k)$ sites. The sites of one such window have different residues, because $T+1\le v$; so by (i) their sets have $\sum\binom{\lvert B_x\rvert}2\le k<m^2/16$, where $m\ge3$ is their number. By the lemma they have a common element, and it is unique. Two windows that differ by a shift of one have $m-1\ge2$ common sites, so they have the same common element; hence all windows have the same common element $b_0$. But for two sites $x<y$ of one window, $B_{x+v}\cap B_{y+v}=(B_x\cap B_y)-1=\lbrace b_0-1\rbrace $. This is a contradiction, and (iii) is proved. (iv) Every $g$ consecutive residues contain an element of $S$, so every window of $T+1$ residues has at least $\lfloor(T+1)/g\rfloor$ elements of $S$.
 ∎

**Corollary 15.2 (reduction to one cut; Singer sets).** 
**[PROVED]** In Theorem 15.1 let $k\ge1$, that is $T<v\le L$. Then

```math
\frac v{g^2}\ <\ \frac{25\,L}{(T+1)^2}.
```

The cut of $S$ in its largest gap is a Sidon set of integers with the span $v-g$ that measures every $d<g$ that is a difference of $S$. So for one set $S$, several turns change the quotient of the span by the square of the measured length by at most the factor $25$. For a Singer set of the order $q$ and each of its multiples, with $T<v\le L$:

```math
L\ \ge\ (1-o(1))\,T^{4/3}/21.6 .
```

*Proof.* 
$1+\mu(k)\le5\sqrt k\le5\sqrt{L/v}$, and (iv). For a Singer set $g<2q^{3/2}+1$ (Proposition 5.7), so $L\ge kv$ with $k>(T+1)^2/(25g^2)$ gives $L\ge(1-o(1))q^2\max(1,T^2/(100q^3))$, and the minimum over $q$ is at $q^3=T^2/100$.
 ∎

*Scope.* The theorem is about rulers whose residues modulo some $v$ with $T<v\le L$ are a modular Sidon set. It says nothing for $v<T$ (a small set with many turns), for marks outside the residues of $S$, for projections that are not modular Sidon sets, and for rulers without such a structure. For Singer sets the bound $T^{4/3}/21.6$ is all that is proved; it is better than $0.5479T^{6/5}$ and far from $T^2$. **[CONDITIONAL]** If $g^*(q)\le cq\ln q$ for all multiples (the behaviour of the data of Section 11.1, which cover all prime powers $q\le2999$), then $L\ge(1-o(1))T^2/(25c^2\ln^2q)$, and such a ruler has no span $T^{2-\eta}$. So the question for these rulers is the question of the largest gap (Question 10). The constructions with Singer sets are not closed by this theorem.

**[COMPUTED]** (reported; no program here) The Claude referee enumerated all Sidon subsets of up to $7$ turns of eight small sets (for example $2.0\cdot10^8$ subsets for a Singer set modulo $31$) and found no violation of (i) to (iii).

*Check.* Theorem 15.1 and the first part of the corollary are due to Astra; the Claude referee derived them again (two families). The bound $T^{4/3}/21.6$ is from the referee (one check, and the writer).

**[COMPUTED]** (reported; no program here) *A random alteration has the exponent $3$.* For one new pair for each label $d\le T$ at random positions in $[0,n)$, the least $n$ for which the pairs were a Sidon set in $300$ trials was about $1.0\thinspace T^3$ for $T=8,\dots,128$; a first-fit rule that uses old marks again had $L/T^3$ between $0.013$ and $0.024$ for $T=32,\dots,512$. A set of $T$ separate pairs has $L>T(T-1)$, because two pairs must have a distance larger than $T$. So independent choices give no information on a span $T^{2-\eta}$.

### 15.2 The largest gap of a Singer set: sources, a better constant, and two barriers

*Sources.* The question of the largest gap of a cyclic difference set (Question 10) was asked on MathOverflow in 2017 [MO1], [MO2]. Question 262063 (February 2017) asks for the largest gap of a difference set in a cyclic group and whether a gap of a positive proportion of the circle is possible. Its accepted answer says no: all non-trivial Fourier coefficients of a perfect difference set have the modulus $\sqrt{\lvert A\rvert-1}$, so an arc $I$ has $\lvert I\rvert\lvert A\rvert/n+O(\sqrt{\lvert A\rvert}\log n)$ elements. Question 265085 (March 2017) asks for the largest gap of an $n$-cyclic difference set and whether the gap can be larger than $C\sqrt n$ for every $C$. Its accepted answer says that the first answer gives $O(n^{3/4}\log n)$, that the logarithm can be removed, that this is expected to be the best bound that is known, and that the second question is open, because a gap $C\sqrt n$ gives a Sidon set in $[1,N]$ with more than $\sqrt N+C/2$ elements. So Proposition 5.7 is the argument of these answers with an explicit constant; the bound $O(q^{3/2})$ is not ours.

**[CITED]** *A better constant.* A preprint of 26 October 2026 [CDS] proves: a Sidon set with $k\ge2$ elements has a diameter of at least $k^2\bigl(\frac1{1+0.945/\sqrt k}-\frac{0.945}{\sqrt k}\bigr)-1$ (its Corollary 1.1), and of at least $k^2-1.88607\thinspace k^{3/2}$ for $k\ge483$ (its Corollary 1.2). The cut of a Singer set in its largest gap is a Sidon set with $k=q+1$ elements and the diameter $v-g$. So $g\le1.88607\thinspace (q+1)^{3/2}-q$ for $q\ge482$, in the place of the constant $2$ of Proposition 5.7; for $q<10^5$ the form of Corollary 1.1 is better. The exponent $3/2$ does not change; the bound of Corollary 15.2 becomes better by the factor $(2/1.88607)^{4/3}\approx1.08$. The same preprint has a conjecture (its Conjecture 7.4): a Sidon set with $k$ elements and a diameter of at most $k^2-bk^{3/2}$ has a gap of at least $c(b)k^{3/2}-o(k^{3/2})$. A cut of a Singer set has a diameter below $k^2$. If the conjecture is meant for $b=0$, it says that the largest gap of a Singer cut has the order $q^{3/2}$; that is the opposite of the growth $q\ln q$ of the data of Section 11.1. Both expectations exist.

**Proposition 15.3 (a fourth moment would lower the exponent).** 
**[PROVED]** (two families) Let $S$ be a perfect difference set modulo $v=q^2+q+1$ with $q+1$ elements, $1\le h<v/2$, $N$ the number of elements of $S$ in a uniform random set of $h$ consecutive residues, and $\mu:=(q+1)h/v$. If $S$ has a cyclic gap $g\ge2h+1$, then $\mathbb{E}(\mu-N)_+^4\ge(h/v)\mu^4$. So a bound $\mathbb{E}(\mu-N)_+^4\le Cq^\sigma\mu^2$ at this $h$ gives $h^3\le Cq^\sigma v^3/(q+1)^2$, that is $h\ll q^{(4+\sigma)/3}$. The bound $\mathbb{E}(\mu-N)_+^4\le\mu^2\thinspace \mathrm{Var}\thinspace N\le\mu^3$, which always holds, gives $h\ll q^{3/2}$ again. So a bound with any $\sigma<\tfrac12$, for all windows of all multiples of a Singer set, would give a largest gap $O(q^{(4+\sigma)/3})$, below the exponent $3/2$.

*Proof.* 
A gap $g$ has $g-1$ consecutive residues without an element, so at least $g-h\ge h+1$ of the $v$ windows are empty, and there $(\mu-N)_+=\mu$. And $(\mu-N)_+^4\le\mu^2(N-\mu)^2$, with $\mathrm{Var}\thinspace N\le\mu$ as in the proof of Proposition 8.6.
 ∎

**[COMPUTED]** (reported; no program here) For the $92$ primes $7\le q\le499$ and $32$ multipliers each, the quotient $\mathbb{E}(\mu-N)_+^4/\mu^2$ at four lengths $h$ from $q^{4/3}$ to $q^{3/2}$ had means from $0.9$ to $1.2$, near the value for a Poisson variable, and a largest value of $3.75$. This is compatible with $\sigma=0$. The sample has no large gap, and $32$ multipliers do not control the maximum over all multipliers.

*Two barriers at the exponent $3/2$.* **[CITED]** A gap $g$ of a Singer set gives about $g/2$ points and $g/2$ lines of the projective plane with no incidence. By the abstract of [Sti], $s$ points and $s$ lines of a projective plane of the order $q$ with no incidence have $s\le1+(q+1)(\sqrt q-1)$, with equality for even powers of two. Only the abstract was read. So incidence alone gives the bound $2q^{3/2}$ and cannot give less. **[PROVED]** (two families) *Polarity alone does not give less either.* A run of $2h-1$ consecutive exponents without an element of the Singer set $\lbrace i:\mathrm{Tr}(c\beta^i)=0\rbrace $ gives $h$ points $\beta^a$, $0\le a<h$, such that $\mathrm{Tr}(c'uw)\ne0$ for all $u,w$ among them: no point is on the polar line of a point of the set, for the symmetric form $\mathrm{Tr}(c'uw)$. For an odd prime $p$ and the symmetric form $\mathcal B(u,w):=u_1w_1+u_2w_0+u_0w_2$ on $\mathbb{F}_p^3$, the set of the points $(1,x,y)$ with $1\le x\le\lfloor\sqrt p/4\rfloor$ and $\lceil p/8\rceil\le y\le\lfloor p/4\rfloor$ has more than $cp^{3/2}$ elements, and $\mathcal B(u,w)=xx'+y+y'$ is an integer of $[1+p/4,\thinspace p/16+p/2]$, so it is not $0$ modulo $p$, also for $u=w$. Up to a scalar factor and a change of coordinates there is one non-degenerate symmetric bilinear form on $\mathbb{F}_p^3$ (a classical fact; used here without proof). So a set of $\gg p^{3/2}$ points with that polarity property exists also for the trace form; a proof of a smaller gap must use that the points are consecutive powers of $\beta$.

*Check.* Proposition 15.3 and the example are due to Astra; the Claude referee derived them again and ran the example for four primes (two families). The writer verified the inequalities of the example.

### 15.3 The spans of the pairs

For a PDS $A$ and a label $d$ let $j(d)$ be the number of gaps of $A$ between the two elements of the pair of $d$ (the *span* of $d$); $j(d)=1$ for an adjacent pair. A pair with $j(d)+1$ marks in an interval of the length $d$ gives $j(d)\le\sqrt{2d}$. Proposition 9.4 says: a positive upper density of labels with bounded span gives $\limsup a_n/n^2>0$. This section has what is proved about the spans.

**Proposition 15.4 (growing spans).** 
**[PROVED]** (two families) Let $B>0$. If the labels with $j(d)\le(\log d)^B$ have the upper density $\rho>0$, then $\limsup_na_n\log\log n/n^2\ge\rho/(2B)$.

*Proof.* 
Let $a_d\le cd^2/\log\log d$ for $d\ge d_0$, and write $\ell:=\log\log X$, $K:=(\log X)^B$, $Z:=X^2/(\log X)^{6B+6}$ for a large $X$. An adjacent pair $y<z$ with a large top has $z\le c(z-y)^2/\log\log(z-y)$, so $\sqrt z-\sqrt y\ge1/(2\sqrt c)$, and $A(x)=O(\sqrt x)$. So at most $K\cdot A(2Z)=o(X)$ pairs with a span of at most $K$ have a top below $2Z$. Let $z\ge2Z$ be the top of a label $d\le X$ with the span $j\le K$, and $y=z-d$ its bottom; then $y\ge z(1-o(1))$. A gap between two marks above $Z$ is at least $\sqrt{Z/c}=X^{1-o(1)}$, so its $\log\log$ is $(1-o(1))\ell$, and two adjacent marks $u<u'$ there have $\sqrt{u'}-\sqrt u\ge(1-o(1))\sqrt{\ell/c}/2$. So $X\ge d=(\sqrt z-\sqrt y)(\sqrt z+\sqrt y)\ge(1-o(1))\thinspace j\sqrt{\ell z/c}$, that is $\sqrt z\le(1+o(1))X\sqrt{c/\ell}/j$. The number of marks above $Z$ with such a square root is at most $1+(2c+o(1))X/(j\ell)$, and a top and a span give one pair. The sum over $j\le K$ is $K+(2c+o(1))XH_K/\ell=(2cB+o(1))X$. Every label $d\le X$ with $j(d)\le(\log d)^B$ is counted. So $\rho\le2cB$.
 ∎

**Lemma 15.5 (uniform span lemma).** 
**[PROVED]** (two families) Let $A$ be a PDS, $X\ge3$ an integer, $s:=\sqrt X/\log X$ and $j\ge1$. Let

```math
P_X(j):=\frac{2\sum_{d<X,\,j(d)<j}(X-d)+\sum_{d<X,\,j(d)=j}(X-d)}{X(X-1)},\qquad S_j(X):=\sum_{s<d<X,\ j(d)=j}\frac1d .
```

Then $j\thinspace S_j(X)\ge1-P_X(j)-4/\log X$.

*Proof.* 
For real $t$ let $m(t):=\lvert A\cap(t,t+X]\rvert$. A pair with the difference $d<X$ is in the window for a set of $t$ of the length $X-d$, and each $d$ has one pair; so $\int m(m-1)\thinspace dt=2\sum_{d<X}(X-d)=X(X-1)$. For integers $m\ge0$ and $j\ge1$: $m(m-1)=(m-j)_+^2+2\sum_{1\le i<j}(m-i)_++(m-j)_+$. The number $(m-i)_+$ is the number of the pairs of the span $i$ in the window, so $\int(m-i)_+dt=\sum_{d<X,\thinspace j(d)=i}(X-d)$. Hence $\int(m-j)_+^2dt=X(X-1)(1-P_X(j))$. Write $(m-j)_+=a+b$, where $a$ counts the pairs of the span $j$ in the window with a difference of at most $s$. Then $a\le s$ and $\int a\thinspace dt\le Xs$, so $\int a^2\le Xs^2$. A point is in the interior of at most $j$ intervals between the elements of pairs of the span $j$; so the differences of the pairs that $b$ counts have a sum of at most $jX$, and by the Cauchy–Schwarz inequality $b^2\le jX\sum1/d$ over these pairs. So $\int b^2\le jX\sum_{s<d<X,\thinspace j(d)=j}(X-d)/d\le jX^2S_j(X)$. With $(a+b)^2\le(1+\log X)a^2+(1+1/\log X)b^2$: $X(X-1)(1-P_X(j))\le2X^2/\log X+(1+1/\log X)\thinspace jX^2S_j(X)$.
 ∎

**Corollary 15.6 (what the lemma gives).** 
**[PROVED]** (two families) Let $A$ be a PDS and $G(X)$ the number of the labels $d\le X$ with $j(d)=1$.
- (i) (adjacent gaps) $\limsup_XG(X)\log X/X\ge1/\log2$; and if $G(X)=o(X)$, the sum of $1/d$ over the adjacent gaps $d$ of $(\sqrt X/\log X,X)$ is at least $1-o(1)$. For a fixed $j$ the same holds with $1/j$ for the labels of the span $j$, if the labels with a span of at most $j$ have density $0$.
- (ii) (polylogarithmic spans) Let $F_B(D)$ be the number of the $d\le D$ with $j(d)\le(\log d)^B$. Then $\limsup_DF_B(D)\log D/(D\log\log D)\ge B/\log2$.
- (iii) (power spans) For $0<\alpha<\tfrac12$ the labels with $j(d)\le d^\alpha$ have an upper density of at least $\alpha/(1+\alpha)$. (For $\alpha>\tfrac12$ all large labels have this property.)

*Proof.* 
(i) $P_X(1)\le G(X)/(X-1)$. If $G(X)\ne o(X)$ the first statement is clear. If $G(X)=o(X)$, the lemma gives $S_1(X)\ge1-o(1)$. If $G(u)\le cu/\log u$ for large $u$, partial summation gives $S_1(X)\le o(1)+c\int_s^Xdu/(u\log u)=c\log(\log X/\log s)+o(1)\to c\log2$. So $c\ge1/\log2$. (ii) Let $J:=\lfloor(\log s)^B\rfloor$. A label $d>s$ with $j(d)\le J$ is counted by $F_B$. If $F_B(D)\ne o(D)$, the statement is clear. If not, $P_X(J)\le2(s+F_B(X))/(X-1)=o(1)$, and the sum of the lemma over $j\le J$ with the weights $1/j$ gives $\sum_{s<d<X,\thinspace j(d)\le J}1/d\ge(1-o(1))H_J=(B-o(1))\log\log X$. If $F_B(u)\le cu\log\log u/\log u$ for large $u$, partial summation bounds the left side by $o(1)+\tfrac c2((\log\log X)^2-(\log\log s)^2)=(c\log2+o(1))\log\log X$. (iii) Let $\rho$ be the upper density, $E$ the set of these labels and $J:=\lfloor s^\alpha\rfloor$. A label $d\ge s$ with $j(d)\le J$ is in $E$. So $P_X(J)\le\rho+o(1)$, by partial summation of $\sum_{d\in E,\thinspace d<X}(X-d)$, and the lemma gives $\sum_{s<d<X,\thinspace d\in E}1/d\ge(1-\rho-o(1))H_J=(1-\rho-o(1))\alpha\log s$. The left side is at most $(\rho+o(1))\log(X/s)+O(1)$, and $\log s\sim\log(X/s)\sim\tfrac12\log X$. So $(1-\rho)\alpha\le\rho$.
 ∎

**What follows for $a_n$: nothing that was not known.** With the count of Proposition 15.4, part (ii) gives $\limsup a_n\log n/n^2\ge1/(2\log2)$ for every $B$, and part (i) gives the same: this is the bound of Section 1.1 with its constant, by a third proof. Part (iii) gives a weaker constant. **[REPORTED]** (one check: the Claude referee) The exact conversion is $\limsup a_n\log n/n^2\ge\rho^*_\alpha/(2\log\frac1{1-\alpha})$, where $\rho^*_\alpha$ is the upper density of the proportion of the $d\le X$ with $j(d)\le X^\alpha$; and a sorted sequence of gaps with the regular counting function of Remark 9.5 (which is not a PDS) has the proportion $\log_2\frac1{1-\alpha}$, so that it has equality. So the constant $1/(2\log2)$ is improved if some $\alpha<\tfrac12$ has $\rho^*_\alpha>\log_2\frac1{1-\alpha}$ for all PDS; the lemma gives $\alpha/(1+\alpha)$, which is less. A better order than $n^2/\log n$ needs spans $d^{o(1)}$ on a positive upper density of the labels.

**Proposition 15.7 (bands of window populations; many marks in an interval).** 
**[PROVED]** (two families) Let $A$ be a PDS. (i) Let $\kappa>0$, $B>0$. Suppose that for arbitrarily large $X$ there is an $M\ge4$ such that the windows $(t,t+X]$ with $M\le m(t)\le(\log X)^BM$ have at least the proportion $\kappa$ of $\int m(m-1)\thinspace dt$. Then the labels with $j(d)\le(\log d)^{B+1}$ have an upper density of at least $\kappa/16$, and so $\limsup a_n\log\log n/n^2\ge\kappa/(32(B+1))$. (ii) If for arbitrarily large $L$ some interval of the length $L$ has at least $c\sqrt L$ elements of $A$, then the labels with $j(d)=1$ have an upper density of at least $c^2/4$, and $\limsup a_n/n^2\ge c^2/8$.

*Proof.* 
(i) Let $(t,t+X]$ be such a window with $m$ marks, and $1\le i\le\lfloor m/M\rfloor$. The window has $m-i\ge3m/4$ pairs of the span $i$, and their differences have a sum of at most $iX$; so fewer than $iM/4\le m/4$ of them have a difference above $D:=4X/M$. So at least $m/2$ pairs of the span $i$ have a difference of at most $D$, and with $\lfloor m/M\rfloor\ge m/(2M)$ spans the window has at least $m^2/(4M)$ pairs with a span of at most $(\log X)^B$ and a difference of at most $D$. The integral over these windows is at least $\kappa X(X-1)/(4M)$, and a pair is in the window for a set of $t$ of a length of at most $X$. So at least $\kappa(X-1)/(4M)$ labels $d\le D$ have a span of at most $(\log X)^B$: the proportion $\kappa(1-1/X)/16$ of the labels up to $D$. A window has $\binom m2<X$, so $M\le\sqrt{2X}+1$ and $D\ge2\sqrt X$; for $d>\sqrt D$, $(\log X)^B\le(\log d)^{B+1}$ if $X$ is large. Then use Proposition 15.4. (ii) An interval with $k\ge c\sqrt L$ elements has $k-1$ adjacent gaps with a sum of at most $L$; at least $(k-1)/2$ of them are at most $2L/(k-1)$, and they are different labels. Their proportion among the labels up to $2L/(k-1)$ is at least $(k-1)^2/(4L)$. Then use Proposition 9.4 with $K=1$.
 ∎

So a PDS with $a_n=o(n^2)$, if one exists, has $o(\sqrt L)$ marks in every interval of the length $L$, uniformly, and its windows have no band of populations of a polylogarithmic width with a positive proportion of the pairs. **[HEURISTIC]** The sorted regular profile of Remark 9.5 has these properties: its pair mass is nearly uniform in the logarithm of the population. So the estimates of this section do not separate a PDS from that profile. **[HEURISTIC]** (one check) *An obstruction for cascades.* To make short spans rare at every scale with Singer cores as in Theorem 15.9, the labels below the mean gap $q$ of a core must be measured by the earlier core, so $q$ is small against the earlier checkpoint; but the deletions for the old differences must be few against the $q$ marks, so the earlier checkpoint is small against $q$. The two conditions exclude one another. This is not a proof for all sets.

**Proposition 15.8 (covering with unique pairs on a positive density does not give short spans).** 
**[PROVED]** (two families) There is a set $C\subset\mathbb{N}$, not a Sidon set, in which every positive integer is a difference, every $d\equiv\pm1\pmod5$ is a difference of exactly one pair, with a top $O(d)$, and every pair with the difference $d$ has at least $d/5-1$ elements of $C$ between its elements.

*Proof.* 
Let $\mathcal E$ be the set of the non-negative integers with the digits $0,1$ in the base $4$. Every integer $t$ is $b-2b'$ with $b,b'\in\mathcal E$ in exactly one way: the digits of $b-2b'$ in the base $4$ are in $\lbrace -2,-1,0,1\rbrace $, a complete system of residues modulo $4$, and the division $t\mapsto(t-\delta)/4$ ends for every $t$. If $4^i$ is the highest place with a non-zero digit, then $\lvert t\rvert\ge4^i/3$ and $b,2b'<\tfrac834^i$; so $b,2b'\le8\lvert t\rvert$. Let $C_0:=5\mathcal E\cup(10\mathcal E+1)\cup(5\mathbb{N}_0+3)$ and $C:=C_0+1$. The residues modulo $5$ of the three parts are $0,1,3$. A difference $\equiv\pm1\pmod5$ is a difference between the first two parts, $\pm(1-5(b-2b'))$; so each such $d$ has exactly one pair, with elements $O(d)$. The multiples of $5$ are differences inside the third part; the $d\equiv3$ are $5n+3-0$, and the $d\equiv2$ are $5n+3-1$. Every interval of the length $d$ has at least $d/5-1$ elements of the third part.
 ∎

**Theorem 15.9 (a PDS with long spans at checkpoints).** 
**[PROVED]** (two families) There are a PDS $A$ with $a_n\le n^{8+o(1)}$ and arbitrarily large $T$ such that all labels $d\le T$ except $o(T)$ of them have

```math
a_d\le d\,(\log d)^4\qquad\text{and}\qquad j(d)\ge\sqrt d/(\log d)^3 .
```

So the labels with $j(d)\le K$ do not have a positive lower density in every PDS, for any fixed $K$; Proposition 9.4 needs the upper density. In the same set the labels below about $\sqrt T\log T$ are almost all adjacent gaps, so the upper density of the labels with $j(d)=1$ is not small.

*Proof.* 
Let $\Gamma:=1.4\cdot10^6$. A stage starts with a Sidon set $B\subset[1,X]$ with $[1,s]\subseteq\mathcal{D}(B)$, $\lvert B\rvert\le s$ and $X\le\Gamma s^2\log^2s$, for a large $s$ (a first set: Lemma 8.14 with $\Phi=\emptyset$). Let $T:=\lceil s^4\log^2s\rceil$, $q$ the power of two with $\sqrt T\log T\le q<2\sqrt T\log T$, $v=q^2+q+1$, and $S$ a Singer set modulo $v$.

*The core.* As in Step A of Lemma 8.14 (without bins), for a uniform rotation the expected number of labels $d\le T$ that the cut lift does not measure is $T(T+1)/(2v)\le T/\log^2T$. Take a rotation with at most that many, and let $S_1\subset[0,v)$ be the lift. For each difference of $B$ that is a difference of $S_1$ delete one element of its pair; this gives $S_2$ with $\mathcal{D}(S_2)\cap\mathcal{D}(B)=\emptyset$. There are at most $s^2/2$ deletions. A Sidon set has at most $3\sqrt T$ elements in an interval of $T$ integers, so one deletion removes at most $6\sqrt T$ labels up to $T$. So the labels $d\le T$ that $S_2$ does not measure number at most $T/\log^2T+3s^2\sqrt T=o(T)$, because $s^2\sqrt T\le2T/\log s$. By Lemma 8.1, $B_1:=B\cup(P+S_2)$ is a Sidon set with the maximum $X_1\le2X+2v+1\le11T\log^2T$.

*The patch.* Let $I:=[1,T]\setminus\mathcal{D}(B_1)$, $p$ a prime with $2T<p<4T$, $M:=X_1+4p+1$, and $C_I(M)$ the block of Lemma 8.2. Its rows measure $I$, and its other differences are at least $M-2p>X_1$; so $\mathcal{D}(C_I(M))\cap\mathcal{D}(B_1)=\emptyset$. By Lemma 8.1, $B_2:=B_1\cup(P'+C_I(M))$ is a Sidon set that measures $[1,T]$, with the maximum at most $2X_1+2Mp+1\le100T^2\log^2T\le\Gamma T^2\log^2T$ and with at most $s+q+1+2\lvert I\rvert\le T$ elements. So the next stage can start with $B_2$ and $T$. The union $A$ is a PDS. For $s<n\le T$: $a_n\le100T^2\log^2T=n^{8+o(1)}$.

*The checkpoint $T$.* All labels $d\le T$ except $o(T)$ are measured by $P+S_2$. Their tops are at most $X_1\le11T\log^2T$; for $d\ge T/\log T$ this is at most $d(\log d)^4$. No element of $A$ is between two elements of $P+S_2$. This set has at most $q+1\le3\sqrt T\log T$ elements, so at most $3\sqrt T\log T\cdot J$ of its pairs have a span of at most $J$; with $J:=\sqrt T/\log^2T$ this is $o(T)$. The other labels have $j(d)>\sqrt T/\log^2T\ge\sqrt d/(\log d)^3$. For the last statement of the theorem: the mean gap of $S_2$ is about $q$, and a label below it is measured, if at all, by few marks.
 ∎

The last statement of the theorem is supported by a computation of the referee for one stage ($T=31676$: the proportion of the labels $d\le Y$ with $j(d)\le2$ was above $0.9$ for $Y\le q$); it is **[COMPUTED]** (reported), not proved here.

*Check.* Propositions 15.4, 15.7, 15.8, Lemma 15.5, Corollary 15.6 and Theorem 15.9 are due to Astra. The Claude referee derived them again; in the proof of Theorem 15.9 it found one missing case (a difference between the core and the history that is equal to a difference inside the core or inside the history), which the far union of Lemma 8.1 excludes. The proofs above are the writer's forms, with the lemmas of Section 8; they have no referee pass. The referee tested the finite inequality of Lemma 15.5 on eight sets ($12\thinspace 800$ tests) and built one stage of Theorem 15.9 exactly. These programs are not here; `v21_checks.py` tests the identities of Lemma 15.5, the lemma on sets of Theorem 15.1, Theorem 15.1 on small sets, the example of Section 15.2 and the set of Proposition 15.8.

### 15.4 Window moments of higher order, and a set that has them at selected scales

For a locally finite set $A$, an integer $X$ and $r\ge2$ let $M_r(X):=\int\binom{m(t)}r\thinspace dt$, with the number $m(t)$ of the elements in $(t,t+X]$. For a pair $u<v$ of $A$ let $s(u,v)$ be the number of the elements strictly between them; for a PDS write $s_d=j(d)-1$ for the pair of $d$.

**Proposition 15.10 (the triple and the quadruple identity).** 
**[PROVED]** (two families) $M_r(X)=\sum_{u<v}(X-(v-u))_+\binom{s(u,v)}{r-2}$. So for a PDS: $M_2(X)=X(X-1)/2$,

```math
M_3(X)=\sum_{d<X}(X-d)\,s_d,\qquad M_4(X)=\sum_{d<X}(X-d)\binom{s_d}2 .
```

*Proof.* 
A set of $r$ elements with the least element $u$ and the largest element $v$ is in the window exactly for $t\in[v-X,u)$, an interval of the length $(X-(v-u))_+$; and $\binom{s(u,v)}{r-2}$ sets have these two extreme elements.
 ∎

The values of $M_3,M_4$ do not follow from the differences alone: the sets $\lbrace 0,1,4,10,12,17\rbrace $ and $\lbrace 0,1,8,11,13,17\rbrace $ are Sidon sets with the same differences, and at $X=10$ they have $(M_2,M_3,M_4)=(45,12,0)$ and $(45,13,1)$ (**[COMPUTED]**, program `v22_checks.py`; the pair of sets is cited in the source as an example of 1977, which we did not open). The second difference in $X$ of $M_2$ at $X=d$ is the number of the pairs with the difference $d$; so “$M_2(X)=X(X-1)/2$ for all $X$” is the PDS property itself, and the identities add no test of it.

**[REPORTED]** (two families in internal reports; the proof is not included, and the writer did not derive it) *A PDS with the leading higher moments of the sorted profile at selected scales.* With $k_X:=2\sqrt{X/(\ln2\thinspace \ln X)}$ and $J_r:=2(r-1)/((r-2)(r+2))$: there are a PDS $A$ and integers $X_l\to\infty$ such that $r!\thinspace M_r(hX_l)/(X_lk_{X_l}^r)\to J_rh^{1+r/2}$ for every fixed $r\ge3$ and every fixed $h>0$; these are the limits of the sorted regular profile of Remark 9.5. The elements that carry these moments have pairs with $v\log(v-u)/(v-u)^2\le1/(2\log2)+o(1)$. The proof needs one condition that the referee added: at each stage the new core is chosen so far out, and so sparse, that it puts no set of three or more elements into the windows of the earlier scales.

What this excludes: a proof of a new lower bound for $a_n$ that uses only the PDS property, the leading constants of the moments $M_r$, $r\ge3$, at a sequence of scales that the proof does not control, and the critical deadline for the pairs that carry these moments. What it does not exclude: every argument that uses a deadline for all labels. In the set of the statement almost all labels up to $X_l$ are pairs far out, with $a_d/d^2\to\infty$; so the statement says nothing about sets with $a_n=O(n^2)$. It holds on one sparse sequence of scales, for fixed $r$ and $h$ only, and without a rate. It is not a barrier for the open question. No result of this subsection gives a bound for $a_n$.

*Check.* Due to Astra (its tenth round); the Claude referee derived the identities and the construction again and computed the examples (two families). The writer derived Proposition 15.10 only.

## 16. Classes of sets and what is left

This section is from version 2.2. It asks the question of the problem for classes of perfect difference sets that are defined by properties of the set. Its sources are a report of a Claude agent and the report of a referee of the other family (GPT-6.2 Astra) on it; where the two differ, the text follows the referee. The writer derived the proofs of this section again; the text has no referee pass.

*A warning on words.* “Online”, “frozen history”, “stage construction” and “far placement” are properties of a presentation of a set, not of the set. Every PDS is the increasing union of its initial segments $A\cap[1,X]$; each segment is a finite Sidon set that does not change later, and every new element is above all earlier elements. So every PDS has a presentation in stages with a frozen history. A lower bound for “constructions in stages” is therefore a bound for a stated count or for a stated budget of positions; it is not a theorem about a class of sets. The classes of this section are defined by these invariants of a PDS $A=\lbrace x_0<x_1<\cdots\rbrace $:

- $c(A):=\limsup\log a_n/\log n\in[2,\infty]$ (the exponent), and $\ell(A):=\limsup a_n/n^2\in[0,\infty]$;
- $\bar\gamma:=\limsup_x\log A(x)/\log x$ and $\underline\gamma:=\liminf_x\log A(x)/\log x$, both in $[0,\tfrac12]$;
- $M(N):=A(R(N))$, the number of marks at the checkpoint $N$; $\underline\tau:=\liminf\log M(N)/\log N$ and $\bar\tau:=\limsup\log M(N)/\log N$; $\underline\tau\ge\tfrac35$ by Corollary 3.2; $\underline\lambda:=\liminf M(N)/N$;
- $\rho_K$: the upper density of the labels with $j(n)\le K$ (the span $j$ of Section 15.3).

### 16.1 Thin sets: the exponent is exactly $1/\gamma$

**Theorem 16.1 (thin sets have large tops).** 
**[PROVED]** Let $A$ be a PDS and $0<\gamma<\tfrac12$. (a) If $p\gamma<1$, then $A(x)\le c_0x^\gamma$ for all $x\ge1$ and $a_n\le Cn^p$ for all $n$ are not both true. So $c(A)\thinspace \bar\gamma(A)\ge1$ for every PDS (with $c=\infty$ if $\bar\gamma=0$). (b) If $A(x)\le c_0x^\gamma$ for all $x\ge1$, then

```math
\limsup_{n\to\infty}\ a_n\Bigl(\frac{\log n}{n}\Bigr)^{1/\gamma}\ \ge\ \min\Bigl(1,\ \tfrac14\Bigl(\frac{\gamma^2\ln2}{c_0}\Bigr)^{1/\gamma}\Bigr).
```

*Proof.* 
(a) Exactly $N$ pairs have a difference in $(N,2N]$; their tops are at most $C(2N)^p$. At most $\binom{A(4N)}2=o(N)$ of them have a top below $4N$, because $\gamma<\tfrac12$. A top $z>4N$ has its partners in $[z-2N,z-N)\subset(z/2,z)$, and two elements there differ by more than $(z/(2C))^{1/p}$ (Proposition 5.1). So it has at most $1+N(2C/z)^{1/p}$ partners. The number of tops is at most $A(C(2N)^p)=O(N^{p\gamma})=o(N)$. For $Z=2^i\cdot4N$ at most $c_0(2Z)^\gamma$ tops are in $(Z,2Z]$, and the second terms of these tops have a sum $O(NZ^{\gamma-1/p})$; the sum over $i$ is $O(N^{1+\gamma-1/p})=o(N)$. This is a contradiction. If $c\bar\gamma<1$ with $\bar\gamma<\tfrac12$, there are $\gamma>\bar\gamma$ and $p>c$ with $p\gamma<1$, which is excluded; for $\bar\gamma=\tfrac12$ use $c\ge2$.

(b) Let $0<e\le1$ and suppose $a_d\le e(d/\log d)^{1/\gamma}$ for $d\ge d_0$. Two elements $y<y'$ of $(z/2,z)$ with a large $z$ and $d:=y'-y$ have $d/\log d\ge(y'/e)^\gamma\ge w:=(z/(2e))^\gamma$; so $d\ge w$ and then $d\ge w\log w$. So a top $z>4N$ has at most $1+N/(w\log w)$ partners. The tops number $O(N/\log N)$. For a band $(Z,2Z]$ with $Z\ge4N$: at most $c_0(2Z)^\gamma$ tops, each with a second term of at most $N/((Z/(2e))^\gamma\gamma\log(2N))$; this is at most $c_0(4e)^\gamma N/(\gamma\log(2N))$ for the band. All tops are below $(2N)^{1/\gamma}$, so there are at most $\log(2N)/(\gamma\ln2)$ bands. So $N\le c_0(4e)^\gamma N/(\gamma^2\ln2)+o(N)$. This is false if $e<\tfrac14(\gamma^2\ln2/c_0)^{1/\gamma}$.
 ∎

**Theorem 16.2 (thin sets with the least exponent).** 
**[PROVED]** Let $0<\gamma\le\tfrac13$, $\theta:=1/\gamma$ and $K\ge16$. There is a PDS with $A(x)\le2(x/K)^\gamma$ for all $x$ and $a_n\le(2K+1)n^\theta$ for all $n$. So the least exponent $c(A)$ over the PDS with $A(x)=O(x^\gamma)$ is exactly $1/\gamma$, for every $0<\gamma\le\tfrac13$; at $\gamma=\tfrac13$ it is $3$, and by Theorem 16.1(b) such a set has $a_n\ge\varepsilon_0(n/\log n)^3$ for infinitely many $n$.

*Proof.* 
Start with the empty set. For $n=1,2,\dots$: if $n$ is not yet a difference, add $\lbrace x,x+n\rbrace $ for the least integer $x\in[Kn^\theta,2Kn^\theta)$ that keeps the set a Sidon set with two new elements. The set has $k\le2(n-1)$ elements at that moment. By the count of Step C of Lemma 8.14 with no forbidden set, at most $2k^3+4k^2+6k<16n^3$ integers $x$ are excluded, and the interval has at least $\lfloor Kn^\theta\rfloor\ge16n^3$ integers. The union is a PDS. All elements that exist after the step $n$ are below $2Kn^\theta+n$, and the pair of $n$ is among them. An element up to $x$ belongs to a step $m$ with $Km^\theta\le x$, and a step adds two elements.
 ∎

For $\tfrac13<\gamma<\tfrac12$ the bound $c\ge1/\gamma$ holds, and no set with $A(x)=O(x^\gamma)$ and $c=1/\gamma$ is known; that is the open problem. For $\bar\gamma=0$ there are PDS, with $c=\infty$: put a new pair for the least missing difference so far above the earlier elements that the lower elements and the upper elements of the pairs are two lacunary sequences. *Check.* Both theorems are due to the Claude agent; Theorem 16.1(a) is Proposition 8.9 for general exponents. The referee accepted them, with the rounding of the interval that is in the proof above. Program: `v22_checks.py` builds the set of Theorem 16.2 for $\gamma=\tfrac13$ and $\gamma=\tfrac14$.

### 16.2 Properties of the order of the pairs

**Proposition 16.3 (monotone tops, non-crossing pairs, short spans).** 
**[PROVED]** Let $A$ be a PDS and $S$ a set of $s$ labels in $[1,N]$.
- (i) If the tops are non-decreasing on $S$ ($n<m$ in $S$ gives $a_n\le a_m$), then the labels of $S$ have at least $s^2/(2N+s)\ge s^2/(3N)$ different tops. So $M(N)\ge s^2/(3N)$.
- (ii) If the intervals $[a_n-n,a_n]$, $n\in S$, are pairwise non-crossing (nested, or with disjoint interiors), and their endpoints are among $m\ge2$ elements, then $s\le2m-3$. So $s\le2M(N)-3$.
- (iii) At most $K\thinspace M(N)$ labels $n\le N$ have $j(n)\le K$.

*Proof.* 
(i) Let $z_1<\dots<z_t$ be the tops, $S_i$ the set of the labels of $S$ with the top $z_i$, and $s_i$ its number of elements. Because the tops are non-decreasing on $S$, every label of $S_i$ is smaller than every label of $S_{i+1}$; so the sets $S_i$ are in pairwise disjoint intervals of labels, with lengths $L_i$ and $\sum_i(L_i+1)\le N$. The numbers $z_i-n$, $n\in S_i$, are $s_i$ elements of $A$ in an interval of the length $L_i$; their $\binom{s_i}2$ differences are different and at most $L_i$. So $\sum_i\binom{s_i}2\le N$, that is $\sum s_i^2\le2N+s$, and $s^2\le t\sum s_i^2$. (ii) An interval is a non-empty set of consecutive gaps between the $m$ elements, and different labels have different intervals. A family of non-empty subsets of a set of $m-1$ elements in which two members are nested or disjoint has at most $2(m-1)-1$ members. (iii) A top and a span give one pair.
 ∎

**Proposition 16.4 (classes without a PDS).** 
**[PROVED]** No PDS has one of these properties: (i) the spans $j(n)$ are bounded; (ii) all intervals of the pairs are pairwise non-crossing; (iii) the tops are eventually monotone, or only $a_n\le Ka_m$ for all large $n<m$ with a constant $K$; (iv) the set is $\lbrace P(i):i\ge i_0\rbrace $ for a polynomial $P$ with rational coefficients; (v) the gaps are increasing (Remark 9.3).

*Proof.* 
Every pair $y<z$ of a PDS is the pair of its difference. (i) So the pair $(x_k,x_{k+i})$ has the span $i$, for every $i$. (ii) The intervals $[x_0,x_2]$ and $[x_1,x_3]$ cross. (iii) For $d_i:=x_i-x_0$ we have $a_{d_i}=d_i+x_0$. So $R(d_i)\le K(d_i+x_0)+O(1)$, against $R(N)\ge0.5479N^{6/5}(1-o(1))$. (iv) A degree of at most $1$ gives a finite set or equal gaps. For the degree $2$, $P(t)=(at^2+bt+e)/r$ and $P(i)-P(i')=h(au+b)/r$ with $h=i-i'$, $u=i+i'$. For a large odd $w$ the pairs $(h,u)=(1,(2a+1)w+2b)$ and $(2a+1,w)$ have the same parity conditions and give the same difference. For a degree $D\ge3$ the number of pairs with a difference of at most $X$ is $o(X)$: the pairs with the larger index $k\le C_1X^{1/D}$ number $O(X^{2/D})$; for a larger $k$ the smaller index is above $k/2$, and there are $O(X/k^{D-1})$ possible partners, with a sum $O(X^{2/D})$.
 ∎

Part (iii) also shows that a statement “$a_n\asymp f(n)$ for all $n$” with $f(n)/n\to\infty$ is false for every PDS: $a_n=n+x_0$ for the labels $n=x_i-x_0$. Statements on the growth must be about $R(N)$ or about a limsup.

**Proposition 16.5 (the adjacent pairs decide the quadratic constant).** 
**[PROVED]** For every PDS,

```math
\limsup_{n\to\infty}\frac{a_n}{n^2}\ =\ \limsup_{i\to\infty}\frac{x_i}{(x_i-x_{i-1})^2}\ =\ \frac1{4\bigl(\liminf_i(\sqrt{x_{i+1}}-\sqrt{x_i})\bigr)^2},
```

with the value $\infty$ for a liminf $0$ and the value $0$ for a liminf $\infty$. And $a_n\le\varepsilon n^2$ for all large $n$ if and only if $x_i\le\varepsilon(x_i-x_{i-1})^2$ for all large $i$.

*Proof.* 
Among the pairs with the top $z=x_i$ the adjacent pair has the least difference $h=z-x_{i-1}$, so the largest quotient of the top by the square of the difference at this top is $z/h^2$. The adjacent gaps are different integers, so they tend to infinity; and a large label has a large top. This gives the first equality and the last statement. With $y=x_{i-1}$ and $s:=\sqrt z-\sqrt y$: $z/h^2=1/(s^2(1+\sqrt{y/z})^2)$. Along indices with bounded $s$ we have $y/z\to1$; along indices with $s\to\infty$ the quotient tends to $0$.
 ∎

**Proposition 16.6 (tops, density and the marks at the checkpoints).** 
**[PROVED]** For every PDS with $c<\infty$: (i) $c\thinspace \underline\gamma\ge\underline\tau$; (ii) if $\underline\gamma>0$ and $\bar\tau<\infty$, then $c\le\bar\tau/\underline\gamma$. So $c=1/\underline\gamma$ if $M(N)=N^{1+o(1)}$. (iii) If $M(N)\ge\delta N$ for all large $N$, then $R(N+1)\ge(\delta/K_0)^2N^2\log N$ for infinitely many $N$ (Corollary 5.4(i)), so $\ell=\infty$.

*Proof.* 
(i) Take heights $x$ along which $A(x)=x^{\underline\gamma+o(1)}$, and $N$ with $R(N)\le x<R(N+1)$. Then $A(x)\ge M(N)\ge N^{\underline\tau-o(1)}$ and $x<(N+1)^{c+o(1)}$. (ii) $M(N)=A(R(N))\ge R(N)^{\underline\gamma-o(1)}$ and $M(N)\le N^{\bar\tau+o(1)}$.
 ∎

*The exact form of the density statement of Section 5.* For a PDS with $M(N)=N^{1+o(1)}$, an exponent $c<3$ is the same as $A(x)\ge x^{1/3+\eta}$ at all large heights, for some $\eta>0$. With only a lower bound $M(N)\ge\delta N$ one direction fails: then $c\ge1/\underline\gamma$ only. **[REPORTED]** (the referee read the source; the writer did not verify the structure of that construction) The dense perfect difference sets of Cilleruelo and Nathanson [CN] have $A(x)\ge x^{1/3+\eta}$ at all large heights and $M(N)/N\to\infty$, and their exponent is infinite: all elements up to $x$ except $O(\log x)$ are in one residue class modulo $3$, each label that is not divisible by $3$ needs one of the exceptional elements as an endpoint, and an interval of the length $2N$ has $O(\sqrt N)$ elements of a Sidon set; so $N\ll\sqrt N\log R(N)$. So a dense Sidon set that is a difference basis does not have small tops for that reason alone.

### 16.3 A partition of all perfect difference sets

Each PDS has a value of each invariant, so it is in exactly one leaf of each of the two lists.

*The upper side (is $c<3$ possible).*

- **U1**: $\bar\gamma\le\tfrac13$. Then $c\ge1/\bar\gamma\ge3$ (Theorem 16.1). Settled. For every value of $\bar\gamma>0$ the exponent $1/\bar\gamma$ occurs (Theorem 16.2).
- **U2**: $\bar\gamma>\tfrac13$ and $\underline\gamma\le\underline\tau/3$. Then $c\ge\underline\tau/\underline\gamma\ge3$ (Proposition 16.6). Settled. It contains every PDS with $\bar\gamma>\tfrac13$ and $\underline\gamma\le\tfrac15$.
- **R1**: $\bar\gamma>\tfrac13$, $\underline\gamma>\underline\tau/3$ and $\underline\tau\ge1$. Not settled. Here $A(x)\ge x^{1/3+\eta}$ at all large heights.
- **R2**: $\bar\gamma>\tfrac13$, $\underline\gamma>\underline\tau/3$ and $\underline\tau<1$: for some $\eta>0$, $M(N)\le N^{1-\eta}$ for arbitrarily large $N$. Not settled.

*The lower side (is $\ell=0$, or a small $\ell$, possible).*

- **L1**: $\underline\lambda>0$. Then $\ell=\infty$ (Proposition 16.6(iii)). Settled. It contains every PDS with a set of labels of positive lower density on which the tops are monotone, or the pairs non-crossing, or the spans at most $K$ (Proposition 16.3 gives $\underline\lambda\ge\rho^2/3$, $\rho/2$, $\rho/K$), and every PDS with $\mathrm{late}(N)\ge\delta N$ for all large $N$.
- **L2**: $\underline\lambda=0$ and $\rho_K>0$ for some $K$. Then $\ell\ge\rho_K/(2H_K)>0$ (Proposition 9.4). This excludes $\ell=0$ for the set. It gives no positive constant for the whole leaf.
- **L3**: $\underline\lambda=0$, $\rho_K=0$ for all $K$, and for some $B$ the labels with $j(d)\le(\log d)^B$ have a positive upper density $\rho$. Then $a_n\ge(\rho/(2B)-o(1))n^2/\log\log n$ for infinitely many $n$ (Proposition 15.4). Whether $\ell>0$ is not settled.
- **L4**: the rest. Only the bound for all PDS is known.

*Where the sets of these notes are.* The sets of Theorem 16.2 and of Theorem 10.7 are in U1 (for Theorem 10.7: between two starts of blocks the proof gives $A(x)=O(x^{1/3})$; so these sets have sparse checkpoints, and they are not in R2). **[REPORTED]** The set of Theorem 2.4 is in U2 (argument of the referee, with a count of the squares in an interval; not derived by the writer). The set of Theorem 15.9 is in L2: its core has $q+1-O(s^2)$ elements in an interval of the length $O(q^2)$, and Proposition 15.7(ii) applies. No member of R1 or of R2 is known, and no member of L1 with $c<3$.

### 16.4 What a set in a residual class must be

These are necessary conditions. A set with all of them need not have small tops.

*The upper residual.* Let $A$ be a PDS with $a_n\le n^p$ for all large $n$, with $p=3-\delta<3$; so $a_n\le Cn^p$ for all $n$, and $2\le c\le p$. **[PROVED]** (each item from the statement that it names)

1. $\bar\gamma\ge1/p>\tfrac13$: for every $\gamma<1/p$ the quotient $A(x)/x^\gamma$ is unbounded (Theorem 16.1).
2. $A(x)\ge0.66(x/C)^{3/(5p)}$ for all $x\ge C$, so at every large height $A(x)\gg x^{3/(5p)}$, and $M(N)\ge(N/2)^{3/5}$ (Corollary 3.2). Also $\underline\gamma\ge\underline\tau/p$ and $\bar\gamma\le\tfrac12$.
3. $A$ is in R1 or in R2, and it has none of the properties of Proposition 16.4, of Proposition 7.6 and of Proposition 10.6.
4. In R1: $A(x)\ge x^{1/p-o(1)}$ at all large heights, more than the densest infinite Sidon sets that are known if $p<1+\sqrt2$.
5. In R2: for arbitrarily large $N$, with $M=M(N)\le N^{1-\eta}$, the initial segment up to $R(4M)$ has at most $M$ elements, a height of at most $C(4M)^p$, and it measures all of $[1,4M]$ and at least $3N/8$ of the labels of $(4M,N]$ (Proposition 13.5). At these $N$ a set of labels with monotone tops has at most $\sqrt{3NM}$ elements, one with non-crossing pairs at most $2M-3$, and at most $KM$ labels have a span of at most $K$ (Proposition 16.3). For every $r\le N$ the endpoints of the pairs of $(N,2N]$ number more than $r/8$ or contain the pairs of $r/16$ labels up to $r$ (Corollary 13.7).
6. For every $N$: $\sum_Z\lvert A\cap(Z,2Z]\rvert\cdot\min\bigl(\sqrt{2N}+1,\ 1+N(2C/Z)^{1/p}\bigr)\ge N$, the sum over $Z=2^iN\le C(2N)^p$ (a top has at most so many partners at a distance in $(N,2N]$).

*The lower residual.* Let $0<\varepsilon<1/32$ and let $A$ be a PDS with $a_n\le\varepsilon n^2$ for all large $n$. Then all items above hold with $p=2$, and **[PROVED]**:

1. $\sqrt{x_{i+1}}-\sqrt{x_i}\ge1/(2\sqrt\varepsilon)$ for all large $i$ (Proposition 16.5), so $A(x)\le2\sqrt{\varepsilon x}+O(1)$, and every interval of the length $L$ has at most $2\sqrt{\varepsilon L}+O(1)$ elements.
2. $M(N)\le2\varepsilon N+O(1)$ for all large $N$, and $\liminf M(N)/N=0$ (Proposition 16.6(iii)). So $A$ is not in L1.
3. $\mathrm{late}(N)\le M(2N)-M(N)+4\sqrt N\le4\varepsilon N+O(\sqrt N)$ (Proposition 5.3).
4. With $M=M(N)$: the initial segment up to $R(4M)$ has at most $2\varepsilon N+O(1)$ elements and a height of at most $(64+o(1))\varepsilon^3N^2$, and it measures at least $3N/8$ of the labels up to $N$ (Proposition 13.5). At most $K$ times its number of elements of these labels have a span of at most $K$; so most of them have long spans.
5. $\rho_K\le2\varepsilon H_K$ for every $K$ (Proposition 9.4).
6. A set of labels up to $N$ with monotone tops has at most $(\varepsilon+\sqrt{\varepsilon^2+4\varepsilon}+o(1))N$ elements, and one with non-crossing pairs at most $4\varepsilon N$ (Proposition 16.3).
7. The statements for all PDS hold: $\limsup a_n\log n/n^2\ge1/(2\log2)$; the counts of Corollary 15.6; no increasing gaps.

So for a fixed small $\varepsilon$ the leaf L2 is not excluded (it needs $\rho_K\le2\varepsilon H_K$), and L3 and L4 are not excluded. For $a_n=o(n^2)$, that is $\ell=0$, only L3 and L4 are possible, and then $\rho_K=0$ for all $K$, $M(N)=o(N)$, and every interval of the length $L$ has $o(\sqrt L)$ elements. A family of sets with $\ell\to0$ is sufficient to refute a positive constant for all PDS; one set with $\ell=0$ is more.

**Two targets.** *Upper side:* exclude R2 for exponents below $3$, that is, show that $M(N)\le N^{1-\eta}$ for arbitrarily large $N$ gives $c\ge3$ (Question 6). Then a PDS with $c<3$ is in R1 and has $A(x)\ge x^{1/3+\eta}$ at every large height: a very dense infinite Sidon set that is a difference basis with small tops. A count of the pairs at one scale does not exclude R2, because the small initial segment of item 5 has enough pairs. *Lower side:* show that there are $K$ and $\rho>0$ such that in every PDS the labels with $j(n)\le K$ have an upper density of at least $\rho$. By item 5 of the lower list this gives $\ell\ge\rho/(2H_K)$ for every PDS. Equivalent for the conclusion: a bound for $\liminf(\sqrt{x_{i+1}}-\sqrt{x_i})$ that holds for all PDS. Neither target is proved, and no proof idea is known to us.

### 16.5 The greedy sets

Let the *greedy* PDS be built in this way: for $d=1,2,\dots$, if $d$ is not yet a difference, add the pair $\lbrace x,x+d\rbrace $ with the least $x\ge1$ that keeps the set a Sidon set. (The variants: $x$ above all earlier elements; or one new element where that is possible.)

**[PROVED]** $R(N)\le16N^3+N$ for the greedy set: by the count in the proof of Theorem 16.2 fewer than $16d^3$ values of $x$ are excluded at the label $d$. For the variant with $x$ above all earlier elements the referee has $R(N)\le2k\binom k2+N^2+2N$ with $k\le2N$ elements, by a count of all rejected positions together (**[REPORTED]**).

**[COMPUTED]** (reported; no program here) For three variants up to $N=8192$, $4096$, $4096$ the value $R(N)$ was $2.33\cdot10^{10}$, $1.96\cdot10^9$, $2.17\cdot10^9$, between $0.90$ and $1.03$ times a heuristic model of the form $\mathrm{const}\cdot k^3/\log k$ in the number $k$ of the elements. These ratios do not distinguish between powers of the logarithm. The referee tested the three final sets again (all differences distinct, the tops correct).

*A question, not a conjecture about all $n$.* Is $R(N)\asymp N^3/\log N$ for the greedy set? A statement $a_n\asymp n^3/\log n$ for all $n$ is false for every PDS (Proposition 16.4). No source that we found proves an order for the greedy set.

## 17. Open questions

The list of the internal assessment had nine questions. This is the list after the work above. No conclusion about the exponent $\alpha$ follows from the exact capacity values of Section 4.1 or from the fitted slopes of the experiments.

1. **The exponent.** $2\le\alpha\le3$. Not changed by anything here.
2. **Capacity at $2s$ marks.** Is $T(s)/s$ bounded? Is $T(s)=5s-2$ for all $s\ge4$? (The pattern holds for $s=4,5,6$ and is a lower bound at $s=8$; that is all.) Known: $T(3..6)=12,18,23,28$ without a span cap; $T(s)\le(4.87+o(1))s^{7/5}$; a bounded ratio for at most $(2-\varepsilon)s$ marks, for each fixed $\varepsilon>0$; for $k$ marks the bound of Theorem 13.2. For $Ks$ marks, $K>2$: does $T_{Ks}(s)/s$ grow with $s$? (Known: $\ll s^{2/3}$.)
3. **$L_N$ and $m_N$.** Settled: $L_N\ge(0.5479-o(1))N^{6/5}$. Open: the exponent of $m_N$ in $[3/5,2/3]$; $\beta\in[6/5,2]$; is $\liminf R(N)/N^2=0$ for some PDS? By Propositions 3.4 and 12.1 a proof of more than $3/5$ must use more than the constraints of those relaxations. For $L_N$ see Question 12.
4. **Sorted blocks (Section 14).** Are there constants $c_1,c_2$ such that a sorted block exists for every $N$? By Theorem 14.3 this gives $a_n\le Cn^3$ for all $n$ together with quadratic checkpoints. The algebraic families that were tested give $\tfrac12$ and no less, and counting forces no positive exponent (Section 14.3). More generally: what is the sorting exponent $a^*\in[0,\tfrac12]$? Each admissible value $a<\tfrac12$ gives one set with quadratic checkpoints and an exponent $3+2a<4$ for all $n$. Known: $a=\tfrac12$ holds; the level maps of the parabola do not give less; bounded constants need $(c_1+1)c_2\ge4$; no inequality that uses the sorting is known.
5. **The lower side without the logarithm.** Is there $c_0>0$ with $a_n\ge c_0n^2$ for infinitely many $n$, for every PDS? By Theorem 9.1 a proof must use uniqueness. A sufficient statement for one set is in Proposition 9.4: a positive upper density $\rho$ of labels whose pairs have at most $K$ gaps. A constant $c_0$ for all sets needs a lower bound for $\rho/H_K$ that is uniform. **An exact target: short spans on a positive upper density.** If in every PDS the labels with $j(d)\le(\log d)^B$ have a positive upper density, then $a_n\gg n^2/\log\log n$ for infinitely many $n$ (Proposition 15.4), which would improve the known bound. Proved without a hypothesis: the adjacent gaps number at least $(1/\log2-o(1))X/\log X$ for arbitrarily large $X$; the labels with $j(d)\le(\log d)^B$ number at least $(B/\log2-o(1))D\log\log D/\log D$ for arbitrarily large $D$; the labels with $j(d)\le d^\alpha$ have an upper density of at least $\alpha/(1+\alpha)$ (Corollary 15.6). These give the bound $n^2/\log n$ again and no more. The lower density is the wrong target (Theorem 15.9). A PDS without the property has $o(\sqrt L)$ marks in every interval of the length $L$ and no band of window populations with a positive proportion of the pairs (Proposition 15.7). For a constant: a uniform positive upper density of labels with at most $K$ gaps, for all PDS, is the second target of Section 16.4; by Proposition 16.5 the question is the question of $\liminf(\sqrt{x_{i+1}}-\sqrt{x_i})$.
6. **Sparse checkpoints (the class R2 of Section 16).** Is there a PDS with $a_n\le Cn^c$, $c<3$, and $A(R(N))=O(N^{1-\delta})$ for infinitely many $N$? Known: with an exponent $c>6$ in the place of $c<3$ such a set exists (Theorem 10.7); a block with at most $2s$ marks cannot measure more than $[s,O(s^{7/5}))$ (Section 4); groups of marks without a common internal difference, one for each dyadic shell, cannot all be sublinear (Proposition 8.8); a sparse checkpoint forces one small block for many shells (Proposition 13.5) and the reuse of pairs (Corollary 13.7). Open: does $A(R(N))=O(N^{1-\delta})$ for infinitely many $N$ force an exponent of at least $3$? The proved bound is $2$. This is the first target of Section 16.4: to exclude the class R2 below the exponent $3$. The sets of Theorem 10.7 have sparse checkpoints, but they are thin (class U1), not in R2.
7. **Converse of Proposition 5.5.** Not a theorem for the counting function alone. A form that can be asked: let $\Lambda$ be a positive non-decreasing function such that $x^3/\Lambda(x)$ is also non-decreasing, and let $\Lambda$ grow faster than the logarithm. Are there Sidon blocks $B_j$ with at least $\delta2^j$ points and a rule for their positions such that the union is a Sidon set, block $j$ measures every difference of $(2^{j-1},2^j]$ that the earlier blocks do not measure, and the maximum of block $j$ at its position is at most $C2^{3j}/\Lambda(2^j)$? Such blocks give a PDS with $a_n\le8Cn^3/\Lambda(n)$ for all $n$: for $N=2^j$ and $N/2<n\le N$ the pair of $n$ is in a block $i\le j$, the bounds of the earlier blocks are at most the bound of block $j$ because $x^3/\Lambda(x)$ is non-decreasing, and $N^3/\Lambda(N)\le(2n)^3/\Lambda(2n)\le8n^3/\Lambda(n)$. Without the two monotonicity conditions the values of $\Lambda$ at the powers of two say nothing about the other integers.
8. **Is the liminf density forced?** Does $a_n\le Cn^c$ for all $n$ imply $A(x)\ge x^{1/c-o(1)}$ for all $x$? The answer is no for every $c>6$ (Theorem 10.7). Known for all $c$: the exponent $3/(5c)$ for all $x$ (Corollary 3.2); for $c<3$ the upper growth $A(x)=O(x^{1/3})$ is impossible (Proposition 8.9). For $c<2$ no such PDS exists. The question is open for $2\le c\le6$, and so for the range $c\le3$ that matters for $\alpha$.
9. **Perfect chains.** Is there, for every $s$, a permutation of $\lbrace s,\dots,2s-1\rbrace $ with all sums of consecutive terms distinct? (Computed for $s\le16$ and $s=18,20,21,22$ in the internal assessment; the program is not included.) Not changed.
10. **Largest gap of Singer sets.** Let $g^*(q)$ be the largest cyclic gap of $tS$, maximized over all multipliers $t$ coprime to $v$. This is a question of MathOverflow of 2017 [MO1], [MO2]; there the bound $O(q^{3/2})$ is called the best that is known, and the question whether $g^*(q)/q$ is unbounded is called open, with older sources (1956, 1972) that we did not open. Known: $g^*(q)<2v\sqrt q/(q+1)+1$ (Proposition 5.7), and $g^*(q)\le1.88607\thinspace (q+1)^{3/2}-q$ for $q\ge482$ by [CDS]. **An exact target: $g^*(q)\ll q^{3/2-\delta}$ for one $\delta>0$.** By Corollary 15.2 it gives $L\ge T^{4/(3-2\delta)-o(1)}$ for the rulers of that corollary; by Proposition 15.3 a fourth-moment bound with $\sigma<\tfrac12$ is sufficient; incidence and polarity alone are not (Section 15.2). Open also: $g^*(q)=q^{1+o(1)}$. In the data of Section 11.1 for all prime powers $q\le2999$ the quotient $g^*(q)/(q\ln q)$ is near $2.8$ at the upper end, and it is larger for powers of two. Conjecture 7.4 of [CDS], if it is read for $b=0$, expects a gap of the order $q^{3/2}$ for a Singer cut: the other direction. No asymptotic statement is proved.
11. **Non-uniform histories.** Is there one infinite history, with a rule for the multipliers and for the assignments, such that at every dyadic stage there is an integer $K\le N^{\kappa}$ with $2+a+\kappa<3$ for which a legal assignment with all shifts in the interval $[0,K)$ exists (for example because the graph of the forbidden values $\lvert v\rvert<K$, for this same $K$, has weighted degeneracy less than $K$), and such that the rule gives the same property at the next stage, in the same history? The width $K$ of the interval of shifts is the quantity that enters the height $qMK$; the number of distinct shifts that an assignment uses gives no bound for the height. A smaller weighted count in Hypothesis 6.8 alone is not sufficient. The data and the barriers of Section 6.2 give no support for a positive answer.
12. **A ruler for one interval with a span below $T^2$ by a power (the finite question of Section 0).** Is there an $\eta>0$ such that for all large $T$ a Sidon set of span at most $T^{2-\eta}$ measures $[1,T]$, that is $L_T\le T^{2-\eta}$? Known: $L_T\ge(0.5479-o(1))T^{6/5}$; $L_T=O(T^2)$; Singer lifts give about $T^2/(c\ln T)^2$ in the sample of Section 11.1, with $c$ near $3$. The negation of the question is: for every $\eta>0$ there are arbitrarily large $T$ with $L_T>T^{2-\eta}$; it does not exclude a saving along a sequence of $T$. For rulers that are several turns of a modular Sidon set modulo $v$ with $T<v\le L$, the question is the question for one cut (Corollary 15.2); for Singer sets that is Question 10. Open ranges: a small set with many turns ($v<T$), marks outside the set, and rulers without such a structure.
13. **The least tops for covering and separation.** What is the least order of $\Phi$ for which a set with (H1) and (H2) exists? It is $o(n^2)$ (Theorem 9.1). By a report that the writer did not check, the bound of Section 1.1 holds for such sets: the tops are larger than about $n^2/(2\ln2\thinspace \ln n)$ for infinitely many $n$. That is a statement for infinitely many $n$; it is not a lower envelope at every $n$.
14. **A PDS in a fixed host.** Does the host $H_{2/3,1}$ of Section 10.2 contain a perfect difference set? It has solutions of the finite problem up to $N=88$. A positive answer gives $\alpha\le5/2$. The solutions that were found have about $N$ marks, and thirteen other hosts have no solution.
15. **Clusters for the designed set.** Is the hypothesis of Proposition 14.8 true for some small fixed $\mu>0$ and some $c\le2\sqrt3-1$: at every level of one tower, with the history that the tower itself made, at most $D^{1-\mu+o(1)}$ clusters with $O(D^\mu)$ marks in boxes of the length $D^{1+c\mu}$, with the conditions (K1) to (K4)? Then the exponent $2+\sqrt3$ of the designed set goes down.

16. **The dense residual class R1.** Is there a PDS with $A(R(N))=N^{1+o(1)}$ and $A(x)\ge x^{1/3+\eta}$ at every large height? For these sets the exponent is $1/\underline\gamma$ (Proposition 16.6), so this is the question of an exponent below $3$ in that class. Dense Sidon sets that are difference bases exist, with an infinite exponent (Section 16.2).
17. **The greedy set.** Is $R(N)\asymp N^3/\log N$ for the greedy PDS of Section 16.5? Proved: $R(N)\le16N^3+N$. A statement for all $n$ of the form $a_n\asymp f(n)$ is false for every PDS.

## 18. Dead ends

This is the list of the routes that these notes close or leave without support. The second column says what is established: an impossibility, a limit of a sufficient estimate, the result of a restricted search, or a forecast. “Closed” is a statement about the route as it was stated; it is not a statement about the problem, and it is not a theorem about a class of sets: every PDS has a presentation in stages, so a bound for a construction in stages is a bound for its count or for its budget of positions. The classes of sets that are settled are in Section 16.3. A search that ended without a result does not exclude a later computation.

<!-- tex-cols: |p{0.28\textwidth}|p{0.44\textwidth}|p{0.18\textwidth}| -->
| Route | What is established | Evidence |
|---|---|---|
| Certificates by whole windows or by low digits (6.2) | impossibility below a multiplier $\gg N^2$: cubic span | PROVED |
| A low digit that carries only the label (6.1, 6.3) | impossibility: span $W\binom h2$, a cube | PROVED |
| Degree certificate of the row-shift scheme (6.3) | under a measured hypothesis, at a dilation with the mean number of short hits, the certificate gives the cubic bound; it failed in one recorded run of the original scheme | CONDITIONAL; COMPUTED |
| The algebraic mechanism of the Heilbronn improvement (7.1) | three obstructions; other adaptations are not excluded | PROVED (three lemmas) |
| Known dense Sidon sequences as a backbone (7.2, 7.3) | they have few close pairs | REPORTED |
| Self-similar sets (7.4) | $O(\log x)$ elements: no polynomial envelope | PROVED |
| Automatic sets (7.4, 10.4) | $O(\log^2x)$ elements; never a difference basis | PROVED |
| Deletion and repair with a count (8.1) | limit of the sufficient count: exponent above $2\lambda+1>3$ | PROVED as a limit of that count |
| Exponent $2.88$ by small row covers (8.5) | covers linear in the rows in one finite experiment; the hypothesis is not refuted | COMPUTED (reported) |
| Random polynomial parameters for the stages (11.3) | the first moment does not change in the model of fixed blocks; covers in one experiment | PROVED observation; COMPUTED (reported) |
| Lifts of a Singer shell with potentials (10.1) | impossibility for $N$ at or above the largest gap; a saving of a logarithm in the data; a power is open (Question 10) | PROVED; COMPUTED (reported) |
| Blocks whose difference set is exactly an interval (10.1) | impossibility for $6$ marks or more | PROVED |
| A fixed host with an automatic deadline (10.2) | not decided; finite solutions up to $N=88$, which say nothing about an infinite solution; thirteen other hosts infeasible; greedy stops | COMPUTED (reported) |
| Gap words with bounded overtaking (10.3) | finite trees for $B\le6$; open for larger $B$ | COMPUTED (reported) |
| A scan of all multipliers of Singer sets (11.1) | no power for $L_N$ in the sample $q\le2999$; the asymptotic growth of the largest gap is open | COMPUTED (reported) |
| A parabola over $\mathbb{Z}/p^k$ (11.2) | impossibility: a Sidon subset has $O(P^{2/3})$ marks, for a fixed $p$ | PROVED |
| Sparse blocks from Singer lifts with a power ratio (8.4, 10.5) | limit of the estimates of this proof: exponent above $6$ | PROVED as a limit of that proof |
| A finite test of Question Q (13.1) | exponent $2$ by proof for $5\le\mu\le11$; the other range was out of reach of the search | PROVED; COMPUTED (reported) |
| Cheap patches of a Singer lift (13.4) | a bound in terms of $H$ and $h^*$; $h^*\le6$ in five cases; optimal patches are open | PROVED bound; COMPUTED (reported) |
| Sorted blocks from the parabola (14.1) | impossibility for the level maps of that family: sorting exponent $\tfrac12$ | PROVED |
| Clusters with random positions in the designed set (14.2) | a forecast: on the wrong side of the threshold $2\sqrt3-1$ | HEURISTIC |
| Counting with covering and separation for the bound $n^2$ (9.1) | impossibility: a set with tops $o(n^2)$ | PROVED |
| A PDS with sorted gaps (9.2) | impossibility: the repeated sum at $29$ of MacMahon (1923) | CITED; one line PROVED |
| The matrix relaxation (1) to (5) of Section 12.1 | feasible at $N\asymp k^{5/3}$ | PROVED |
| A joint program of the known counting inequalities (12.2) | the same threshold as the first group of inequalities alone, to four digits, on one grid | COMPUTED (reported) |
| Several turns of a modular Sidon set, with $T<v\le L$ (15.1) | not better than one cut by more than the factor $25$; for Singer sets $L\ge T^{4/3}/21.6$; the exponent $2$ only under the gap law of the data; the constructions with Singer sets are not closed | PROVED; CONDITIONAL |
| One new pair for each label at random positions, or by first fit (15.1) | span of the order $T^3$ in the experiments | COMPUTED (reported) |
| Incidence or polarity alone for the largest gap of a Singer set (15.2) | they stop at $q^{3/2}$: a cited bound that is sharp, and an example | CITED (abstract); PROVED (example) |
| Second-moment counts of window populations for the lower side (15.3) | they give $n^2/\log n$ with the known constant again; the sorted regular profile satisfies them | PROVED; HEURISTIC (the profile) |
| A positive lower density of labels with short spans (15.3) | false for one PDS at its checkpoints | PROVED |
| Sorted blocks from planar functions of Dembowski–Ostrom type and from three families with discrete logarithms (14.3) | sorting exponent $\tfrac12$ and no less, for the specified directions and for $q=O(N)$; counting forces no positive exponent | REPORTED |
| Higher window moments at selected scales for the lower side (15.4) | one PDS has the leading moments of the sorted profile at selected scales; this says nothing about sets with $a_n=O(n^2)$ | REPORTED |
| Six designs outside the stage scheme: a nearly sorted chain, a lattice of rows, pieces of the triangular numbers, nested Singer sets, two more (9.3) | no exponent below $3$ was found; counts and heuristic cost laws; not excluded beyond these tests | REPORTED, with three proved lemmas |
| Two designs of Astra: marks at signed radii around a centre; weighted exchanges between Sidon sets | an obstacle for the first, a refuted null model for the second | REPORTED |

## 19. Programs

Directory `notes/programs/`; recorded outputs in `notes/programs/outputs/`. Python 3 without packages; C with `cc -O3`. The programs of the experiments that are marked “reported; no program here” are not in this repository.

<!-- tex-cols: |p{0.34\textwidth}|p{0.58\textwidth}| -->
| File | Purpose |
|---|---|
| `stages.py`, `verify.c`, `alln.py` | Theorem 2.3: construction of the stages; exact test of all differences; profile of $a_n$ |
| `lemma_test.py` | Lemma 2.1 on 924 random instances |
| `between_checkpoints.py` | Theorem 2.4 on stages 2 and 3 |
| `claim2.py`, `mark_bound.py` | Theorem 3.1: identities on rulers; (3.1) for $k\le3000$ |
| `relaxation_profile.py` | Proposition 3.4, exact rational check |
| `capfree.c` | exact capacity without a span cap (Section 4.1) |
| `lpbound.py` | numbers for Theorem 4.3 |
| `claim3.py` | Theorem 4.5: identities; finite bounds |
| `verify_misc.py` | witness for $s=6$; Singer spectrum and gaps (Proposition 5.7) |
| `design_check_small.py` | finite instance of Theorem 6.1 |
| `shift.c`, `shift_results_*.tsv` | the row-shift scheme (Section 6.3); the two result files are the recorded runs of the referee |
| `notes_report_checks.py` | the corrections after the notes report: the counterexample of Note 3; the constants of Corollary 3.2 and Note 1; the first stage of Theorem 2.4; the roots of Corollary 4.4 |
| `sec8_checks.py` | Section 8: Lemmas 8.1 to 8.3 and a small tower; the shapes of Proposition 8.6 and the inequality of Proposition 8.7; Proposition 8.8(i); the moments of Propositions 8.10 and 8.11 for small sizes; Lemma 8.14 at one small size |
| `v2_checks.py` | Sections 9 to 14: the set of Theorem 9.1 up to $2^{15}$; Remark 9.3; Lemmas 9.6, 9.7, Proposition 9.8; Propositions 10.2, 10.3, 10.4, Lemma 10.5(iii); Lemma 11.1, Proposition 11.2; Theorem 13.2; Propositions 14.4, 14.5, three stages of Theorem 14.3; the threshold of Proposition 14.8 |
| `v21_checks.py` | Section 15: the lemma on sets and Theorem 15.1 on small sets; the identities and the inequality of Lemma 15.5 on cuts of Singer sets; the example of Section 15.2; the set of Proposition 15.8 |
| `v22_checks.py` | Section 16 and Proposition 15.10: the thin sets of Theorem 16.2; the greedy set; Propositions 16.3 and 16.5 on it; the window moments of two sets with the same differences |
| `../tools/md2tex.py`, `../tools/compare_md_tex.py` | make the LaTeX file from the Markdown file; compare the two files |

## Appendix A. Tables

All tables of this appendix are **[COMPUTED]** results that were taken from internal reports. The programs are not in this repository, if nothing else is said.

### A.1 Lifts of Singer shells (Section 10.1)

$g$ is the largest cyclic gap of the set $tS$; $N_{\mathrm{cons}}$ is the largest $N$ on a grid of ratio $1.02$ for which a lift realizes $(N,2N]$; the maxima and the minimum are over the multipliers $t$.

<!-- tex-cols: |r|r|r|r|r|r| -->
| $q$ | multipliers | $\max g/(q\ln q)$ | $\max N_{\mathrm{cons}}/(q\ln q)$ | $\max N_{\mathrm{cons}}/g$ | $\min$ of (first $N$ that fails)$/g$ |
|---|---|---|---|---|---|
| 53 | 1224 (all) | 2.33 | 1.16 | 0.851 | 0.505 |
| 101 | 5151 (all) | 2.33 | 1.16 | 0.873 | 0.507 |
| 211 | 12960 | 2.50 | 1.25 | 0.923 | 0.509 |
| 401 | 2000 | 2.31 | 1.15 | 0.810 | 0.509 |
| 809 | 2000 | 2.55 | 1.27 | 0.839 | 0.510 |
| 1601 | 2000 | 2.21 | 1.10 | 0.806 | 0.510 |

### A.2 The fixed host (Section 10.2)

The first $N$ for which $P(N)$ has no solution (“$>$”: feasible up to the number, no answer or end of the scan after it).

<!-- tex-cols: |r|r|r|r| -->
| $\theta$ | exponent $1+1/\theta$ | $c$ | first infeasible $N$ |
|---|---|---|---|
| 1 | 2 | 1 | 4 |
| 1 | 2 | 1/2 | 16 |
| 1 | 2 | 1/3 | 46 |
| 1 | 2 | 1/4 | 63 |
| 1 | 2 | 1/6 | $>89$ |
| 9/10 | 2.111 | 1 | 4 |
| 5/6 | 2.2 | 1 | 5 |
| 4/5 | 2.25 | 1 | 6 |
| 3/4 | 2.333 | 1 | 12 |
| 3/4 | 2.333 | 3/4 | 72 |
| 3/4 | 2.333 | 2/3 | $>97$ |
| 5/7 | 2.4 | 1 | 21 |
| 7/10 | 2.429 | 1 | 57 |
| 11/16 | 2.455 | 1 | 63 |
| 17/25 | 2.471 | 1 | 44 |
| 27/40 | 2.481 | 1 | $>85$ |
| 67/100 | 2.4925 | 1 | $>110$ |
| 2/3 | 2.5 | 1 | $>88$ |
| 2/3 | 2.5 | 1/2, 1/4 | $>72$ |
| 1/2 | 3 | 1 | $>72$ |

Greedy selection inside a host:

<!-- tex-cols: |l|r|r|r| -->
| host | exponent | greedy stops at the label | marks at the stop |
|---|---|---|---|
| $\theta=2/3$, $c=1$ | 5/2 | 17 | 16 |
| $\theta=2/3$, $c=1/2$ | 5/2 | 96 | 104 |
| $\theta=2/3$, $c=1/4$ | 5/2 | 726 | 984 |
| $\theta=2/3$, $c=1/8$ | 5/2 | 5315 | 8177 |
| $\theta=3/5$, $c=1/2$ | 8/3 | 785 | 1145 |
| $\theta=1/2$, $c=1$ | 3 | alive at 3000 | 4643 |

### A.3 The largest gap of Singer sets over all multipliers (Section 11.1)

$g^*$ is the largest gap over all multipliers; “model” is $m(\ln(q+1)+\ln T)$ with the mean gap $m$ and the number $T$ of classes of multipliers; the ceiling is the bound of Proposition 5.7. All prime powers of the window.

<!-- tex-cols: |l|r|r|r|r|r| -->
| window of $q$ | number of $q$ | $g^*/(q\ln q)$: mean | max | $g^*/$model: mean | max of $g^*/$ceiling |
|---|---|---|---|---|---|
| $[16,32)$ | 8 | 1.858 | 1.976 | 0.841 | 0.642 |
| $[64,128)$ | 17 | 2.210 | 2.613 | 0.895 | 0.621 |
| $[256,512)$ | 47 | 2.592 | 3.166 | 0.986 | 0.491 |
| $[512,1024)$ | 81 | 2.675 | 3.165 | 1.002 | 0.433 |
| $[1024,1536)$ | 73 | 2.732 | 3.422 | 1.012 | 0.367 |
| $[1536,2048)$ | 69 | 2.740 | 3.467 | 1.008 | 0.310 |
| $[2048,2560)$ | 71 | 2.770 | 3.825 | 1.021 | 0.322 |
| $[2560,3072)$ | 56 | 2.777 | 3.208 | 1.013 | 0.244 |

Powers of two: $g^*/(q\ln q)=3.121$, $3.118$, $3.825$, $3.307$, $3.534$, $3.592$, $3.523$ for $q=2^9,\dots,2^{15}$.

The bound (11.1) for $L_N$ from these data:

<!-- tex-cols: |r|r|r|r| -->
| $N$ | $q$ | bound for $L_N$ | $N^2/$bound |
|---|---|---|---|
| 100 | 23 | 425 | 23.5 |
| 1000 | 89 | 6967 | 143.5 |
| 10000 | 523 | 263693 | 379 |
| 60000 | 2543 | 6408912 | 562 |
| 260833 | 8192 | 66856223 | 1018 |
| 1200221 | 32768 | 1072574371 | 1343 |

### A.4 The least feasible length of the scalar two-point relaxation (Section 12.1)

<!-- tex-cols: |l|r|r|r|r|r|r|r|r|r|r| -->
| $N$ | 10 | 14 | 20 | 28 | 40 | 57 | 80 | 113 | 160 | 226 |
|---|---|---|---|---|---|---|---|---|---|---|
| least $L$ | 13 | 18 | 27 | 40 | 61 | 90 | 135 | 216 | 329 | 484 |
| $L/N^{6/5}$ | 0.82 | 0.76 | 0.74 | 0.73 | 0.73 | 0.70 | 0.70 | 0.74 | 0.75 | 0.72 |

### A.5 Sorted blocks (Section 14.1)

The least $\max_dy_d/d$ over the level maps $y_d=(bd^2+e)\bmod q$ of the block of Proposition 14.4, with $x_d<c_1N$; and $\sqrt q$, which is sufficient by that proposition.

<!-- tex-cols: |r|r|r|r| -->
| $N$ | $c_1$ | least $\max_dy_d/d$ | $\sqrt q$ |
|---|---|---|---|
| 8 | 2.12 | 2.50 | 4.12 |
| 16 | 2.31 | 5.00 | 6.08 |
| 32 | 2.09 | 7.43 | 8.19 |
| 64 | 2.05 | 10.91 | 11.45 |
| 128 | 2.01 | 15.07 | 16.03 |
| 256 | 2.04 | 21.95 | 22.83 |
| 512 | 2.01 | 31.23 | 32.11 |

## References

- **[EP]** Pages of Erdős problems 358 and 359 and their forum threads, <https://www.erdosproblems.com/358>, <https://www.erdosproblems.com/359>. (Read by agents of this project and by the referee of Section 9; not opened by the writer.)
- **[And]** G. E. Andrews, MacMahon's prime numbers of measurement, *Amer. Math. Monthly* 82 (1975), 922–923. (Not consulted.)
- **[ABD]** J. Anderson, A. Bernshteyn, A. Dhawan, Coloring graphs with forbidden bipartite subgraphs, arXiv:2107.05595. (Used in Lemma 8.12 only. The statement of Corollary 1.7 and Definition 1.3 were read; the proof was not checked.)
- **[AlM]** B. Alexeev, D. G. Mixon, Forbidden Sidon subsets of perfect difference sets, featuring a human-assisted proof, arXiv:2510.19804. (Abstract read. It is about finite perfect difference sets: $\lbrace 1,2,4,8,13\rbrace $ has no extension to a finite perfect difference set, and Hall had published another counterexample. The sets of these notes are infinite sets of integers, where every finite Sidon set has an extension [Hall].)
- **[AKS]** M. Ajtai, J. Komlós, E. Szemerédi, A dense infinite Sidon sequence, *European J. Combin.* 2 (1981), 1–11.
- **[Cil]** J. Cilleruelo, Infinite Sidon sequences, *Adv. Math.* 255 (2014), 474–486; arXiv:1209.0326.
- **[CDS]** D. Carter, K. O'Bryant, T. Tao, On the diameter and distribution of Sidon sets, arXiv:2610.36207 (26 October 2026; a preprint). (A stored copy was read: Corollaries 1.1 and 1.2 and Conjecture 7.4. The proofs were not checked.)
- **[CN]** J. Cilleruelo, M. B. Nathanson, Perfect difference sets constructed from Sidon sets, *Combinatorica* 28(4) (2008), 401–414; arXiv:math/0609244.
- **[DMO]** V. Dani, C. Moore, A. Olson, Tight bounds on the threshold for permuted k-colorability, arXiv:1111.2947. (Named by a source report; not read by us.)
- **[EG]** P. Erdős, R. L. Graham, *Old and new problems and results in combinatorial number theory*, Monogr. Enseign. Math. 28, 1980. (The writer read page 59; an agent of this project read pages 48, 50, 58, 59, 94, 95; the rest was not read.)
- **[Er80]** P. Erdős, A survey of problems in combinatorial number theory, *Ann. Discrete Math.* 6 (1980), 89–115.
- **[Forum]** Forum page of Erdős problem 1194, <https://www.erdosproblems.com/1194>.
- **[Hall]** M. Hall, Jr., Cyclic projective planes, *Duke Math. J.* 14 (1947), 1079–1090.
- **[HR]** H. Halberstam, K. F. Roth, *Sequences*, Springer, 1983, Chapter II (the theorem of Erdős on $\liminf A(x)\sqrt{\log x}/\sqrt x$ for infinite Sidon sets; quoted, not opened again).
- **[LB]** GitHub user `lechmazur`, repository `lechmazur/erdos_1194`, <https://github.com/lechmazur/erdos_1194>: a Lean 4 proof of the lower bound.
- **[Lev]** V. F. Lev, Reconstructing integer sets from their representation functions, *Electron. J. Combin.* 11(1) (2004), #R78.
- **[Lin]** B. Lindström, An inequality for $B_2$-sequences, *J. Combin. Theory* 6 (1969), 211–212.
- **[MacM]** P. A. MacMahon, The prime numbers of measurement on a scale, *Proc. Cambridge Philos. Soc.* 21 (1923), 651–654. (The writer read page 653; an agent of this project read the paper in full.)
- **[Mei]** H. G. Meijer, On the sum of consecutive elements from a sequence, *Nieuw Arch. Wisk.* (3) 22 (1974), 128–132. (Not consulted.)
- **[MO1]** MathOverflow, question 262063, “Large gaps in Singer planar difference sets?” (12 February 2017), with its accepted answer of 13 February 2017. (Stored copies of the question and of the answer were read.)
- **[MO2]** MathOverflow, question 265085, “Large gaps in Singer's difference sets” (20 March 2017), with its accepted answer of 21 March 2017. (Stored copies were read. The question names sources of 1956 and 1972, which we did not open.)
- **[MW]** W.-X. Ma, B.-L. Wu, Dense sets with prescribed difference representation functions, arXiv:2610.27786. (Abstract read. For a function $f$ with $\liminf f\ge2$ and a Sidon set $B$ it gives a set with exactly $f(n)$ representations of each difference $n$ and a counting function near $B(x/2)$; two extensions allow $f(n)=1$ for infinitely many $n$. The abstract states no result for $f=1$ at all $n$, which is the case of a perfect difference set, and no bound for $a_n$. It is related to the rows of Section 5.3 on a dense Sidon core with inserted pairs.)
- **[MY]** C. Ma, X. Yi, An almost-covering threshold for Golomb-ruler difference packings, arXiv:2608.13739. (Abstract read. For families of Golomb rulers with a fixed number $t$ of marks and pairwise disjoint difference sets inside $[1,U]$, almost all of $[1,U]$ can be covered if and only if $3\le t\le5$. This is a question of the kind of Section 8.2, with another constraint: there the differences of the shapes are not confined to an interval.)
- **[OB]** K. O'Bryant, On the thickness of infinite generalized Sidon sets, I, arXiv:2606.28651. (Abstract read. For a Sidon set, the case $g=1$, it gives $\liminf_n\lvert A\cap[0,n)\rvert/\sqrt{n/\log n}\le2/\sqrt{\log2}$: an explicit constant for the theorem of Erdős that Proposition 2.5 and Corollary 5.4 use.)
- **[Pil]** C. Pilatte, A solution to the Erdős–Sárközy–Sós problem on asymptotic Sidon bases of order 3, arXiv:2303.09659.
- **[Por]** Š. Porubský, On MacMahon's segmented numbers and related sequences, *Nieuw Arch. Wisk.* (3) 25 (1977), 403–408. (Not consulted. Its results are known to us only from the page of Erdős problem 359 and from reviews.)
- **[PVE]** A. Pollington, C. Vanden Eynden, The integers as differences of a sequence, *Canad. Math. Bull.* 24(4) (1981), 497–499. (Quoted from Section 0 of the paper of this repository; not opened again for these notes.)
- **[Ruz98]** I. Z. Ruzsa, An infinite Sidon sequence, *J. Number Theory* 68 (1998), 63–71.
- **[Sin]** J. Singer, A theorem in finite projective geometry and some applications to number theory, *Trans. Amer. Math. Soc.* 43 (1938), 377–385.
- **[Sti]** D. R. Stinson, A problem concerning nonincident points and lines in projective planes, arXiv:1109.1573 (2011). (Only the abstract was read.)
- **[T358]** T. Tao, A set that represents all large integers multiple times by consecutive elements, note of 24 February 2026, linked in the forum thread of Erdős problem 358. (The writer read the first page, with Theorem 1.1 and the bound (1.1); an agent of this project read Sections 1 and 2; the proofs were not checked.)
