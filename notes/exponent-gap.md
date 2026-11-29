# Notes on the exponent gap in Erdős problem 1194

AI-generated; see the status statement in Section 1. 2026-11-29.

This file is the reference text. The file `exponent-gap.tex` is made from it by the program `tools/md2tex.py`, and `exponent-gap.pdf` is the compiled result. Mathematics is in TeX notation.

## 1. Status, attribution, results

### 1.1 Status

- **This document is AI-generated. No human has reviewed any part of it.** Every proof was written by an AI model. Each item has a status mark, and the text says who checked it. A check by an AI referee is not a human review.
- **Nothing in this document changes the exponent for all $n$.** With $\alpha:=\inf_A\limsup_n\log a_n/\log n$ (infimum over all perfect difference sets $A$), the state is $2\le\alpha\le3$ before and after these notes. The problem is open.
- **These notes are not part of the machine-checked theorem of this repository.** They are a record of partial results and of dead ends.
- The lower bound is not ours. For every perfect difference set and every fixed $B>\tfrac12+\gamma-\log\log2$ ($\gamma$ is Euler's constant), $a_n>n^2/\bigl(2\log 2\thinspace (\log n-\log\log n+B)\bigr)$ for infinitely many $n$. A Lean formalization of this bound is in the public repository [LB]. We did not check the Lean files. At the endpoint $B=\tfrac12+\gamma-\log\log2$ only the limsup form is stated there. The history, from the public forum thread of the problem [Forum], which the writer read on 2026-11-29: (1) The first comment (23 April 2026, 17:09) linked a note and said that GPT-5.4 Pro claims a partial solution. By the reply of the maintainer of the site, its result is $a_n\gg n^{3/2}$ for infinitely many $n$. The second notes report read the note: four pages, author line “GPT-5.4 Pro”, with $\limsup_na_n/n^{3/2}\ge\sqrt2/3$, by a comparison of a count of gaps with a count of pairs. The writer did not open the note. (2) Later on 23 April the maintainer posted a GPT-assisted argument for $a_n\gg n^{2-o(1)}$ for infinitely many $n$. An edit of that comment proposed $a_n\gg n^2/f(n)$ for infinitely many $n$, for a “reasonable” function $f$ such that $\sum1/(nf(n))$ converges; a reply of 24 April corrected the direction of the convergence. The thread has no exact hypotheses on $f$ and no proof of this version; we name it as a proposed extension. (3) On 2 May 2026 (22:55) a comment announced the sharper bound above, with a link to the repository [LB] of its formalization; the comment credits GPT-5.5 Pro, Codex and a verification harness. A reply of 3 May comments on that work. The repository is the place of the formalization; its account name alone does not say who the authors are.
- The upper bound is the main theorem of this repository: there is a perfect difference set with $a_n\le C\thinspace n^3/\log n$ for all $n\ge2$ (Theorem 1 of the file `paper/erdos1194_upper_bound.pdf`). **Theorem 1 is machine-checked in Lean 4.** The Lean sources are in the directory `lean/erdos1194/` of this repository (version 3.0 of 2026-11-29); the status file of the repository gives the exact formal statement and the result of the audit. The text of the paper is AI-generated and was checked by AI referees only. The writer of these notes did not build the Lean files. The earlier bound $a_n\ll n^3$ is from the greedy construction. Its history, as Section 0 of the paper gives it: Hall [Hall] proved the extension step without a growth bound; a greedy sequence with cubic growth is due to Erdős, as Pollington and Vanden Eynden report [PVE]; Lev [Lev] wrote the greedy construction out and states that the $n$-th element of the set is $O(n^3)$. The bound for the $n$-th element and the bound for the top $a_n$ of the pair of $n$ are different statements; the second is a deduction from the construction.
- We found no earlier statement of the results below, except where a source is named. A search cannot exclude earlier work. We make no claim of priority.

### 1.2 Status marks

**[PROVED]**: a complete proof is in this note. The line “Check” after a statement says who checked the proof. **[REPORTED]**: a statement of an internal report of this project; the report has a proof, the proof is not included in this note, and a reader cannot check it from public text. **[CONDITIONAL]**: proved from a hypothesis that is stated and not proved. **[COMPUTED]**: output of a program, with the range. **[HEURISTIC]**: a count or a model, not a proof. **[OPEN]**: not decided. **[CITED]**: taken from the named public source.

The words in the “Check” lines have these meanings. *Other family*: checked by an independent AI referee of another model family than the author of the proof. *Same family*: checked by an independent AI referee of the same model family. *Writer*: the Claude agent that wrote this note derived the proof again while it wrote it out. *Program*: verified by a program of `notes/programs/`, up to the stated size. *Notes report*: the referee report on the first draft of these notes, written by GPT-6.2 Astra (OpenAI) on 2026-11-29. For an item that a Claude agent proposed, the notes report is a check by another family. For an item that Astra proposed, it is a check by the same family.

Three limits of these checks. (1) When the writer derives an argument of another family again, that is a check of the argument by another family. It is not an independent check of the changes that the writer made (explicit constants, a different discretization). (2) There were two referee passes on these notes, both by GPT-6.2 Astra on 2026-11-29. The first (“the notes report”) was on the first draft. The second (“the second notes report”) was on the revision with the commit `7c27452`: it checked the repairs and the text of Sections 8.1 to 8.3, with the verdict “ready after the listed fixes”. For the arguments of Sections 8.1 to 8.3, which are due to Astra, the second report is a check by the same family as the source and by another family than the writer of the text. The fixes after the second report, and Section 8.4 with Lemma 8.14 and Theorem 8.15, were written by the writer and have no referee pass. (3) No single number of referee passes applies to the whole document. The table in Section 1.5 says, for each result, which model family proposed it and which family checked it.

### 1.3 Attribution

The work was directed by the owner of this repository. The models did the mathematics.

- **GPT-6.2 Astra (OpenAI)**, in an exchange of six rounds directed by the repository owner. Due to Astra: the proof of the mark bound (with the constants suppressed) and its application to $R(N)$ (Theorem 3.1, Corollary 3.2); a Claude referee wrote out the constant $1.651$; the relaxation profile (Proposition 3.4); the capacity inequality at $2s$ marks with the exponent $7/5$ (Theorem 4.5); the component criterion (Lemma 4.2), found also by a Claude agent; the proof that Proposition 5.5 needs no regularity hypothesis; the Singer gap bound without a logarithm (Proposition 5.7); the whole-window barrier (Proposition 6.4); the row-shift scheme and its two conditional exponents (Section 6.3); the statements on self-similar sets and on Pilatte's basis (Section 7); the results of Sections 8.1 to 8.3 and the statements of Section 8.5 that carry its name (the proofs of Sections 8.1 to 8.3 were written out again, with explicit constants, by the writer); the improvement of the sparse example of Section 8.4 from the exponent $24$ to $8+\varepsilon$. Astra also found the checkpoint observation of Section 2 (take the checkpoint after the whole old set), with the constant $163$ for the far placement; a Claude referee improved that constant to $144$; a Claude agent found the observation independently and gave the compact placement, with the constant $26$. Astra was the referee of Theorem 6.1, of the main paper of this repository, and of these notes (two reports).
- **Two earlier documents written by another OpenAI model in a deep-research product.** The quadratic selective-difference lemma (the core of Lemma 2.1) is from the first document. The Shell lemma (Lemma 5.2) is from the second document.
- **An outside referee report written by an OpenAI model (ChatGPT)** on an internal assessment. Due to it: the corrections in Section 5 (Corollary 5.4(ii), the reading of the threshold $1+\sqrt2$, the request to repair Proposition 5.5), the forced-core remark, and the Singer gap bound with a logarithm.
- **An earlier note of another project.** The exponent $5/3$ of the mark bound (Theorem 3.1) is in a note for Erdős problem 156, with a worse constant; see Remark 3.3 for the exact citation.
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
| Sec. 9 | Open questions | OPEN | | |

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

(4) **[OPEN]** Exponent $3$ for all $n$ together with quadratic checkpoints would follow from a “sorted” selective block, in which the pair of the $i$-th smallest new difference is on level $O(i)$. See Question 4 in Section 9.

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

(3) **[CITED]** *The exponent is not ours.* The mark bound with the same exponent is in an earlier note of another project: the page “Consecutive uniquely represented differences” of the wiki `erdosproblems.ai` (`research/small_maximal_sidon_attack/consecutive_differences`, proof page `L239_consecutive_unique_differences`), written in the context of Erdős problem 156. Its statement: if $B\subset\mathbb{Z}$ has $m\ge2$ elements and every $1\le d\le L$ has exactly one representation, then $L\le(3+2\sqrt2)\thinspace m^{5/3}-2m+2$. The page says that uniqueness above $L$ is not needed. Its attribution line is “author-recorded by Plasma AI”, with “no independent review or novelty determination”; its date is “Oct 15” without a year. We compared a stored copy of the page; we did not see an archived copy with an independent date. The proof there uses the same two identities (b), (c) and an average over translates. The summation (f) gives the constant $1.651$ in place of $3+2\sqrt2=5.83$. The application to $R(N)$ and $L_N$ (Corollary 3.2(ii)) is not on that page; we found no earlier statement of it. A classical source for the mark bound may exist; four searches did not find one.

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

This section separates theorems from heuristics in the statement “an exponent below $3$ needs a new dense Sidon sequence”. The propositions are from an internal assessment by Claude agents. The corrections are from the outside referee report (an OpenAI model), from Astra and from the Claude referee of Astra.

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

### 5.2 Linear architectures give dense Sidon sequences

For a PDS $A$ let $\mathrm{late}(N):=\#\lbrace n\in(N,2N]:a_n>R(N)\rbrace $. These are the differences of the shell that are not by-products of the elements below $R(N)$.

**Proposition 5.3.** 
**[PROVED]** (a) $\lvert A\cap(R(N),R(2N)]\rvert\ge\mathrm{late}(N)-4\sqrt N$ for $N\ge16$.

(b) If $a_n\le Cn^c$ for all $n$ and $\mathrm{late}(N)\ge\delta N$ for all large powers of two $N$, then $A(x)\ge(\delta/8)(x/C)^{1/c}$ for all large $x$.

*Proof.* 
(a) By Proposition 5.1 the elements above $R(N)$ have distance $>N$ from all other elements. The top $z$ of a late pair has $R(N)<z\le R(2N)$. If $z>R(N)+2N$, the partners of $z$ for differences in $(N,2N]$ lie in $[z-2N,z-N)$, above $R(N)$, in an interval of $N$ integers; so there is at most one. At most $2$ elements lie in $(R(N),R(N)+2N]$, and each has at most $\sqrt N+N^{1/4}+1\le2\sqrt N$ partners in an interval of $N$ integers [Lin].

(b) For a large power of two $N$: $A(C(2N)^c)\ge A(R(2N))\ge\delta N-4\sqrt N\ge\delta N/2$. For a large $x$ take the power of two $N$ with $C(2N)^c\le x<C(4N)^c$. Then $N>\tfrac14(x/C)^{1/c}$ and $A(x)\ge\delta N/2>(\delta/8)(x/C)^{1/c}$.
 ∎

The hypothesis of (b) is the definition of the *own-shell far-block architecture*: at every dyadic stage a positive proportion of the shell $(N,2N]$ is not measured by the elements below $R(N)$, and the stage measures it with its own block. By the Shell lemma such a block has more marks than labels. These constructions place their pairs by a rule of this kind: the greedy construction, the construction of this repository (one far pair for each missing difference), the block of Lemma 2.1 (two marks for each difference), and, up to a logarithm, Singer blocks. The rule alone does not give the lower bound $\mathrm{late}(N)\ge\delta N$ in every shell; that needs an argument for the construction in question, and none is given here.

**Corollary 5.4 (three regimes).** 
Let $A$ be a PDS. We use the theorem of Erdős [HR]: there is a constant $K_0$ such that $A(x)\le K_0\sqrt{x/\log x}$ for infinitely many $x$. (By its abstract, [OB] has this with an explicit constant.)
- (i) **[PROVED]** If $A(R(N))\ge\delta N$ for all large $N$, then $R(N+1)\ge(\delta/K_0)^2N^2\log N$ for infinitely many $N$. So a uniform bound $a_n\le Cn^2$ is impossible in a linear architecture.
- (ii) **[PROVED]** If only $A(R(N))\ge N^{1-o(1)}$, and $\limsup\log a_n/\log n=c$, then $A(x)\ge x^{1/c-o(1)}$ for all large $x$. For $c=2$ this is $A(x)\ge x^{1/2-o(1)}$. The theorem of Erdős does not exclude this. It would be much more than the present record $A(x)=x^{\sqrt2-1+o(1)}$ of Ruzsa [Ruz98] and Cilleruelo [Cil].
- (iii) **[PROVED]** A linear architecture ($\mathrm{late}(N)\ge\delta N$) with $a_n\le Cn^c$ and $c<1+\sqrt2$ gives an infinite Sidon set with $A(x)\gg x^{1/c}$ and $1/c>\sqrt2-1$. This is a research barrier. It is not a theorem that such a set does not exist.

*Proof.* 
(i) Take $x$ with $A(x)\le K_0\sqrt{x/\log x}$ and $N$ with $R(N)\le x<R(N+1)$. Then $\delta N\le A(R(N))\le A(x)\le K_0\sqrt{R(N+1)/\log N}$, because $x/\log x$ is increasing and $R(N+1)\ge N$. (ii) Let $\varepsilon>0$. Then $R(N)\le N^{c+\varepsilon}$ for large $N$. Put $N:=\lfloor x^{1/(c+\varepsilon)}\rfloor$. Then $R(N)\le x$ and $A(x)\ge A(R(N))\ge N^{1-o(1)}=x^{1/(c+\varepsilon)-o(1)}$. (iii) Proposition 5.3(b).
 ∎

*Check.* (i) and (iii): the outside referee and Astra (other family). (ii) is a correction of the outside referee; writer.

**What is not a theorem.** None of these statements says $\alpha>2$, and none says $\alpha=3$. The internal assessment said that “$c=2$ is impossible” in the linear architecture; the outside referee corrected this: impossible is the uniform bound $O(n^2)$, not the exponent $2$. A PDS with $A(R(N))\le N^{1-\delta}$ for infinitely many $N$ (the *by-product regime*: one block measures many later shells by its sums of several gaps) is not covered by Proposition 5.3. No object of that kind is known. The capacity results of Section 4 limit it: a block with at most $2s$ marks measures at most $[s,O(s^{7/5}))$.

### 5.3 The dictionary

<!-- tex-cols: |p{0.36\textwidth}|p{0.34\textwidth}|p{0.20\textwidth}| -->
| Hypothesis on the PDS $A$ | Conclusion on $A(x)$ | Status |
|---|---|---|
| $a_n\le Cn^c$ for all $n$ | $A(x)\ge0.66(x/C)^{3/(5c)}$ for $x\ge C$ | PROVED (Cor. 3.2) |
| $a_n\le Cn^c$ for all $n$, $c\ge2$, $C\ge1$ | for every $N\ge2$ there is a power of two $x$ with $N/(9J)\le x\le2C(2N)^c$ and $A(x)\ge(x/4C)^{1/c}/(3J)$, where $J=c\log_2(2N)+\log_2C+2$ | REPORTED (internal assessment; checked by the outside referee) |
| $a_n\le Cn^c$ for all $n$, $c<3$ | $A(x)=O(x^{1/3})$ for all $x$ is impossible | PROVED (Prop. 8.9) |
| $a_n\le Cn^c$, and $\mathrm{late}(N)\ge\delta N$ for the large powers of two | $A(x)\ge(\delta/8)(x/C)^{1/c}$, all large $x$ | PROVED (Prop. 5.3) |
| exponent $c$, and $A(R(N))\ge N^{1-o(1)}$ | $A(x)\ge x^{1/c-o(1)}$, all large $x$ | PROVED (Cor. 5.4) |
| $a_n\le Cn^c$ for all $n$, nothing else | $A(x)\ge x^{1/c-o(1)}$ for all $x$? | false for every $c>8$ (Thm. 8.15); OPEN for $c\le8$ |
| $N_j=2^j$; the points added up to stage $j$ number $\ge\delta N_j$ and lie below $E_j\le CN_j^3/\Lambda(N_j)$ | $A(x)\ge c_1(x\Lambda(x^{1/3}))^{1/3}$ | PROVED (Prop. 5.5) |
| a dense block-built Sidon sequence | a PDS with a better envelope | not a theorem; see Question 7 |
| $a_n\le Cn^c$; $A(x)=x^{\gamma+o(1)}$ (“regular”); $\lvert A\cap[z-D,z)\rvert\le\kappa DA(z)/z$ for all $z\in A$, $D\ge1$ (“no clusters”) | $\gamma=1/2$ | REPORTED (internal assessment; checked by the outside referee) |
| dense Sidon core of exponent $\gamma$ plus inserted pairs (for representation functions that are at least $2$ on long intervals, see [MW]; abstract read only) | exponent $\max(3,1/(1-2\gamma))$ or $\max(3,2/(1-\gamma))$ for $a_n$ | HEURISTIC; both are budgets of one strategy |

**Proposition 5.5 (the public bound sits at the density of Ajtai, Komlós and Szemerédi).** 
**[PROVED]** Let $N_j=2^j$. Suppose that the points added up to stage $j$ number at least $\delta N_j$ and lie below $E_j$, and that $E_j\le CN_j^3/\Lambda(N_j)$ with a positive non-decreasing function $\Lambda$ on $[1,\infty)$. Then there is $c_1>0$ with $A(x)\ge c_1\bigl(x\thinspace \Lambda(x^{1/3})\bigr)^{1/3}$ for all large $x$. No regularity of $\Lambda$ and no monotonicity of $E_j$ is necessary.

*Proof.* 
$A(E_j)\ge\delta2^j$, so $E_j\to\infty$. For large $x$ let $j$ be the largest index with $E_j\le x$, and $n:=2^{j+1}$. Then $A(x)\ge\delta n/2$ and $x<E_{j+1}\le Cn^3/\Lambda(n)$. If $\Lambda$ is unbounded, then $\Lambda(n)\ge C$ for large $n$, so $x<n^3$, $\Lambda(x^{1/3})\le\Lambda(n)$ and $x\Lambda(x^{1/3})<Cn^3$; hence $A(x)\ge(\delta/2)(x\Lambda(x^{1/3})/C)^{1/3}$. If $\Lambda\le\Lambda_{\max}$, then $x<Cn^3/\Lambda(1)$ and $x\Lambda(x^{1/3})<C\Lambda_{\max}n^3/\Lambda(1)$.
 ∎

*History and check.* The first form (internal assessment) used stage-local endpoints and had two gaps. The outside referee asked for a repair with cumulative endpoints and a bounded-dilation condition on $\Lambda$. Astra showed that cumulative endpoints are sufficient and that no condition on $\Lambda$ is necessary. Check: the Claude referee of Astra (other family); writer. Consequences: in this architecture, $a_n\ll n^3/(\log n)^{1+\varepsilon}$ gives a block-built Sidon sequence with $A(x)\gg(x(\log x)^{1+\varepsilon})^{1/3}$, more than the density $(x\log x)^{1/3}$ of [AKS]; and $a_n\ll n^{3-\delta_0}$ gives $A(x)\gg x^{1/(3-\delta_0)}$. The converse direction is **[OPEN]** and, as the outside referee says, cannot hold for the counting function alone.

### 5.4 Lifts of Singer sets

Let $S\subset\mathbb{Z}_v$ be a perfect difference set modulo $v=q^2+q+1$ with $q+1$ elements [Sin]. A *lift* of $S$ moves each element to an integer in its residue class.

**Proposition 5.6 (lift criterion).** 
**[PROVED]** Every lift of $S$ is a Sidon set. Let $g_{\max}$ be the largest cyclic gap of $S$. There is a lift $\tilde S$ with $[1,R]\subset\mathcal{D}(\tilde S)$ if and only if $R<g_{\max}$.

*Proof.* 
An equality of two differences holds modulo $v$, so the pairs are equal. ($\Leftarrow$) Take the representatives in an interval of $v$ integers that starts at the end of the largest gap. They lie in an interval of diameter $v-g_{\max}$. For $r<g_{\max}$ let $s-s'\equiv r$ be the pair of $r$. If the lifts had $\tilde s<\tilde s'$, then $\tilde s'-\tilde s=v-r>v-g_{\max}$, more than the diameter. So $\tilde s-\tilde s'=r$. ($\Rightarrow$) Let $R\ge g_{\max}$, and let $s_0,\dots,s_q$ be $S$ in cyclic order with gaps $g_i\le R$. The only pair of $S$ with difference $\equiv g_i$ is $(s_{i+1},s_i)$, so its lifts differ by exactly $g_i$. The sum around the circle gives $0=\sum_ig_i=v$, a contradiction.
 ∎

**Proposition 5.7 (gap bound).** 
**[PROVED]** Every cyclic gap $g$ of $S$, and of every unit multiple $tS$, satisfies

```math
g<\frac{2v\sqrt q}{q+1}+1\approx2q^{3/2}.
```

*Proof.* 
For $r\not\equiv0$ the Fourier coefficient $\widehat{1_S}(r)=\sum_{x\in S}e(rx/v)$ has $\lvert\widehat{1_S}(r)\rvert^2=(q+1)+\sum_{e\ne0}e(re/v)=q$. A gap $g$ is a set of $g-1$ consecutive empty residues. For $g\le1$ there is nothing to prove. Let $g\ge2$, $h:=\lfloor g/2\rfloor\ge1$, and let $J$ be an interval of $h$ residues. The function $\tau:=1_J*1_{-J}$ has its support in $2h-1\le g-1$ consecutive residues; translate it into the empty arc. Then $0=\sum_x\tau(x)1_S(x)=v^{-1}\sum_r\widehat\tau(r)\overline{\widehat{1_S}(r)}$, and $\lvert\widehat\tau(r)\rvert=\lvert\widehat{1_J}(r)\rvert^2$. The term $r=0$ is $h^2(q+1)/v$. By Parseval the other terms are at most $v^{-1}\sqrt q\thinspace (vh-h^2)$ in absolute value. So $h(q+1)\le\sqrt q\thinspace (v-h)<\sqrt q\thinspace v$ and $g\le2h+1$.
 ∎

*Check.* Proposition 5.6: a Claude agent; checked by the outside referee, by Astra and by the notes report (other family). Proposition 5.7: the outside referee proved $g=O(q^{3/2}\log q)$; Astra removed the logarithm; the Claude referee of Astra derived the proof again, with $+1$ in place of $+2$ (other family); writer. Program (`verify_misc.py`): for $q\le23$ the spectrum is flat up to $2\cdot10^{-11}$ and the largest gap over all multipliers is $4,7,14,22,48,56,91,98,128$ for $q=2,3,5,7,11,13,17,19,23$, against the bounds $7.6,\dots,222.0$. The notes report derived both propositions again (other family for 5.6).

**[COMPUTED]** For the primes $q\le47$, with the Singer set from the field with $q^3$ elements, the largest cyclic gap of $tS$, maximized over all multipliers $t$ coprime to $v$, is between $1.62\thinspace q\ln q$ and $2.14\thinspace q\ln q$ (internal assessment; the program for $q>23$ is not included). This is a measurement for these orders and these multipliers; it is not an asymptotic formula. At these sizes a Singer block with $q+1$ marks measures $[1,\approx2q\ln q]$: about $N/(2\ln N)$ marks for $[1,N]$, a linear architecture up to a logarithm. **[OPEN]**: is this maximum $q^{1+o(1)}$, and is it $(2+o(1))q\ln q$?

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

In Theorem 6.1 the lower endpoints of level $k$ are distinct (two primes of $P_k$ with the same value $\tau_k$ are congruent modulo $Q(r(k),k]>Y_k$, so they are equal), and they are multiples of $B_{r(k)+1}\ge8D_k$. So the maximum of level $k$ is at least $8D_k\binom{\lvert I_k\rvert}2$: the class cannot go below the exponent $3$ on the levels with $\lvert I_k\rvert\ge\delta D_k$.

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

What is not proved. (a) Part (i) gives $h(r)\ge\kappa r/6-M/2$ for a group with $E\ge\kappa N$. This says nothing for $r\le3M/\kappa$. The first draft of these notes said that a group with $o(N)$ marks must use about $r$ of the differences up to $r$ at every $r\le N$. That is false. Example (notes report): double all elements of a ruler with $o(N)$ marks that measures $[1,N]$ (Proposition 8.6). The result measures all even numbers of $(N,2N]$ and has no difference $1$. (b) One group that serves many shells is outside the hypotheses of (ii): its internal differences are shared between the scales. So Questions 6 and 8 of Section 9 are open.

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

Question 8 asks if a polynomial envelope $a_n\le Cn^c$ forces $A(x)\ge x^{1/c-o(1)}$ at every $x$. For every $c>8$ the answer is no (Theorem 8.15). The set of the theorem also has checkpoints $T$ with only $O(T^{2/3})$ marks below $R(T)$; so the linear architecture of Section 5.2 is not forced by a polynomial envelope alone. For $c\le3$, the range that matters for $\alpha$, the theorem says nothing.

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

## 9. Open questions

The list of the internal assessment had nine questions. This is the list after the work above and after the notes report. No conclusion about the exponent $\alpha$ follows from the four exact capacity values of Section 4.1 or from the fitted slopes of the experiments.

1. **The exponent.** $2\le\alpha\le3$. Not changed by anything here.
2. **Capacity at $2s$ marks.** Is $T(s)/s$ bounded? Is $T(s)=5s-2$ for all $s\ge4$? (The pattern holds for $s=4,5,6$ and is a lower bound at $s=8$; that is all.) Known now: $T(3..6)=12,18,23,28$ without a span cap; $T(s)\le(4.87+o(1))s^{7/5}$; a bounded ratio for at most $(2-\varepsilon)s$ marks, for each fixed $\varepsilon>0$. For $Ks$ marks, $K>2$: does $T_{Ks}(s)/s$ grow with $s$? (Known: $\ll s^{2/3}$.) The first question of the old list (“power or logarithm”) is still open at exactly $2s$ marks.
3. **$L_N$ and $m_N$.** Settled: $L_N\ge(0.5479-o(1))N^{6/5}$. Open: is $L_N=N^{2-o(1)}$? What is the exponent of $m_N$ in $[3/5,2/3]$? By Proposition 3.4 a proof of more than $3/5$ must use more than the constraints of that real relaxation; this does not say which further property of a set is sufficient. Open: $\beta\in[6/5,2]$; is $\liminf R(N)/N^2=0$ for some PDS?
4. **Exponent $3$ with quadratic checkpoints (sorted selective block).** Are there constants $c_1,c_2$ such that for every $N$ and $I\subseteq[1,N]$ there are integers $x_d\in[0,c_1N)$ and levels $y_d\in[0,c_2d]$, $d\in I$, such that the $2\lvert I\rvert$ points $(x_d,y_d)$, $(x_d+d,y_d)$ are distinct, have distinct difference vectors and have no difference vector $(t,0)$ with $0<t\le N$, $t\notin I$? With $N$ equal to the maximum of the old set and a multiplier larger than the old span plus the width of the low digits, the pair of $d$ would get a top $O(Nd)$; the old maximum is quadratic in the old checkpoint, so this would give $a_n\le Cn^3$ for all $n$ together with $R(N_j)\le CN_j^2$. This implication is a sketch; it is not proved in these notes. The checkpoint question of the old list is settled (Theorem 2.3).
5. **The lower side without the logarithm.** Is there $c_0>0$ with $a_n\ge c_0n^2$ for infinitely many $n$, for every PDS? The internal assessment called the logarithm “final for the spacing method”; the outside referee showed that this is not a theorem (no set with the two hypotheses of the method is known).
6. **An architecture that is not own-shell.** Is there a PDS with $a_n\le Cn^c$, $c<3$, and $A(R(N))\le N^{1-\delta}$ for infinitely many $N$? Known: with an exponent $c>8$ in the place of $c<3$ such a set exists, with $A(R(N))\ll N^{2/3}$ (Theorem 8.15); by Section 4 a block with at most $2s$ marks cannot measure more than $[s,O(s^{7/5}))$; by Proposition 8.8 groups of marks without a common internal difference, one for each dyadic shell, cannot all be sublinear. Open: groups that share their witness pairs between several scales. Proposition 8.6 shows that sublinear groups exist for one interval.
7. **Converse of Proposition 5.5.** Not a theorem for the counting function alone. A form that can be asked: let $\Lambda$ be a positive non-decreasing function such that $x^3/\Lambda(x)$ is also non-decreasing, and let $\Lambda$ grow faster than the logarithm. Are there Sidon blocks $B_j$ with at least $\delta2^j$ points and a rule for their positions such that the union is a Sidon set, block $j$ measures every difference of $(2^{j-1},2^j]$ that the earlier blocks do not measure, and the maximum of block $j$ at its position is at most $C2^{3j}/\Lambda(2^j)$? Such blocks give a PDS with $a_n\le8Cn^3/\Lambda(n)$ for all $n$: for $N=2^j$ and $N/2<n\le N$ the pair of $n$ is in a block $i\le j$, the bounds of the earlier blocks are at most the bound of block $j$ because $x^3/\Lambda(x)$ is non-decreasing, and $N^3/\Lambda(N)\le(2n)^3/\Lambda(2n)\le8n^3/\Lambda(n)$. Without the two monotonicity conditions the values of $\Lambda$ at the powers of two say nothing about the other integers. A hypothesis of the kind “the block measures the missing differences and avoids the old ones”, without the bound for the height and without the rule for the positions, is not a converse.
8. **Is the liminf density forced?** Does $a_n\le Cn^c$ for all $n$ imply $A(x)\ge x^{1/c-o(1)}$ for all $x$? Known now: exponent $3/(5c)$ for all $x$ (Corollary 3.2; before: $1/(2c)$); for $c<3$ the upper growth $A(x)=O(x^{1/3})$ is impossible (Proposition 8.9), which is not a bound at every $x$. The answer is no for every $c>8$ (Theorem 8.15). The question is open for $c\le8$, and so for the range $c\le3$ that matters for $\alpha$.
9. **Perfect chains.** Is there, for every $s$, a permutation of $\lbrace s,\dots,2s-1\rbrace $ with all sums of consecutive terms distinct? (Computed for $s\le16$ and $s=18,20,21,22$ in the internal assessment; the program is not included.) Not changed.
10. **Largest gap of Singer sets.** Let $g^*(q)$ be the largest cyclic gap of $tS$, maximized over all multipliers $t$ coprime to $v$ (this is the quantity that Proposition 5.6 needs for the best lift). Settled: $g^*(q)<2v\sqrt q/(q+1)+1$. Open: $g^*(q)=q^{1+o(1)}$; the constant in $g^*(q)\approx2q\ln q$.
11. **Non-uniform histories.** The first draft asked for histories and multipliers for which the weighted count of Hypothesis 6.8 is smaller than the uniform value by a factor $N^{-\delta}$ at every stage, and said that a positive answer gives $\alpha<3$. That implication is not correct (notes report): the count of Hypothesis 6.8 does not control the long differences, the largest average weighted degree of an induced subgraph, or the continuation of a chosen assignment to the next stage. The question in a form that would be sufficient: is there one infinite history, with a rule for the multipliers and for the assignments, such that at every dyadic stage there is an integer $K\le N^{\kappa}$ with $2+a+\kappa<3$ for which a legal assignment with all shifts in the interval $[0,K)$ exists (for example because the graph of the forbidden values $\lvert v\rvert<K$, for this same $K$, has weighted degeneracy less than $K$), and such that the rule gives the same property at the next stage, in the same history? The width $K$ of the interval of shifts is the quantity that enters the height $qMK$; the number of distinct shifts that an assignment uses gives no bound for the height. The data and the barriers of Section 6.2 give no support for it.

## 10. Programs

Directory `notes/programs/`; recorded outputs in `notes/programs/outputs/`. Python 3 without packages; C with `cc -O3`. The programs of the experiments of Remark 8.5(4) and Remark 8.13 are not in this repository.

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
| `../tools/md2tex.py`, `../tools/compare_md_tex.py` | make the LaTeX file from the Markdown file; compare the two files |

## References

- **[ABD]** J. Anderson, A. Bernshteyn, A. Dhawan, Coloring graphs with forbidden bipartite subgraphs, arXiv:2107.05595. (Used in Lemma 8.12 only. The statement of Corollary 1.7 and Definition 1.3 were read; the proof was not checked.)
- **[AlM]** B. Alexeev, D. G. Mixon, Forbidden Sidon subsets of perfect difference sets, featuring a human-assisted proof, arXiv:2510.19804. (Abstract read. It is about finite perfect difference sets: $\lbrace 1,2,4,8,13\rbrace $ has no extension to a finite perfect difference set, and Hall had published another counterexample. The sets of these notes are infinite sets of integers, where every finite Sidon set has an extension [Hall].)
- **[AKS]** M. Ajtai, J. Komlós, E. Szemerédi, A dense infinite Sidon sequence, *European J. Combin.* 2 (1981), 1–11.
- **[Cil]** J. Cilleruelo, Infinite Sidon sequences, *Adv. Math.* 255 (2014), 474–486; arXiv:1209.0326.
- **[CN]** J. Cilleruelo, M. B. Nathanson, Perfect difference sets constructed from Sidon sets, *Combinatorica* 28(4) (2008), 401–414; arXiv:math/0609244.
- **[DMO]** V. Dani, C. Moore, A. Olson, Tight bounds on the threshold for permuted k-colorability, arXiv:1111.2947. (Named by a source report; not read by us.)
- **[Er80]** P. Erdős, A survey of problems in combinatorial number theory, *Ann. Discrete Math.* 6 (1980), 89–115.
- **[Forum]** Forum page of Erdős problem 1194, <https://www.erdosproblems.com/1194>.
- **[Hall]** M. Hall, Jr., Cyclic projective planes, *Duke Math. J.* 14 (1947), 1079–1090.
- **[HR]** H. Halberstam, K. F. Roth, *Sequences*, Springer, 1983, Chapter II (the theorem of Erdős on $\liminf A(x)\sqrt{\log x}/\sqrt x$ for infinite Sidon sets; quoted, not opened again).
- **[LB]** GitHub user `lechmazur`, repository `lechmazur/erdos_1194`, <https://github.com/lechmazur/erdos_1194>: a Lean 4 proof of the lower bound.
- **[Lev]** V. F. Lev, Reconstructing integer sets from their representation functions, *Electron. J. Combin.* 11(1) (2004), #R78.
- **[Lin]** B. Lindström, An inequality for $B_2$-sequences, *J. Combin. Theory* 6 (1969), 211–212.
- **[MW]** W.-X. Ma, B.-L. Wu, Dense sets with prescribed difference representation functions, arXiv:2610.27786. (Abstract read. For a function $f$ with $\liminf f\ge2$ and a Sidon set $B$ it gives a set with exactly $f(n)$ representations of each difference $n$ and a counting function near $B(x/2)$; two extensions allow $f(n)=1$ for infinitely many $n$. The abstract states no result for $f=1$ at all $n$, which is the case of a perfect difference set, and no bound for $a_n$. It is related to the rows of Section 5.3 on a dense Sidon core with inserted pairs.)
- **[MY]** C. Ma, X. Yi, An almost-covering threshold for Golomb-ruler difference packings, arXiv:2608.13739. (Abstract read. For families of Golomb rulers with a fixed number $t$ of marks and pairwise disjoint difference sets inside $[1,U]$, almost all of $[1,U]$ can be covered if and only if $3\le t\le5$. This is a question of the kind of Section 8.2, with another constraint: there the differences of the shapes are not confined to an interval.)
- **[OB]** K. O'Bryant, On the thickness of infinite generalized Sidon sets, I, arXiv:2606.28651. (Abstract read. For a Sidon set, the case $g=1$, it gives $\liminf_n\lvert A\cap[0,n)\rvert/\sqrt{n/\log n}\le2/\sqrt{\log2}$: an explicit constant for the theorem of Erdős that Proposition 2.5 and Corollary 5.4 use.)
- **[Pil]** C. Pilatte, A solution to the Erdős–Sárközy–Sós problem on asymptotic Sidon bases of order 3, arXiv:2303.09659.
- **[PVE]** A. Pollington, C. Vanden Eynden, The integers as differences of a sequence, *Canad. Math. Bull.* 24(4) (1981), 497–499. (Quoted from Section 0 of the paper of this repository; not opened again for these notes.)
- **[Ruz98]** I. Z. Ruzsa, An infinite Sidon sequence, *J. Number Theory* 68 (1998), 63–71.
- **[Sin]** J. Singer, A theorem in finite projective geometry and some applications to number theory, *Trans. Amer. Math. Soc.* 43 (1938), 377–385.
