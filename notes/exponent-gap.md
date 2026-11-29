# Notes on the exponent gap in Erdős problem 1194

AI-generated; see the status statement in Section 1. 2026-11-29.

This file has the same content as `exponent-gap.pdf` (source: `exponent-gap.tex`). Mathematics is in TeX notation.

## 1. Status, attribution, results

### 1.1 Status

- **This document is AI-generated. No human has reviewed any part of it.** Every proof was written by an AI model. Each item has a status mark, and the text says who checked it. A check by an AI referee is not a human review.
- **Nothing in this document changes the exponent for all $n$.** With $\alpha:=\inf_A\limsup_n\log a_n/\log n$ (infimum over all perfect difference sets $A$), the state is $2\le\alpha\le3$ before and after these notes.
- The lower bound is not ours. For every perfect difference set and every fixed $B>\tfrac12+\gamma-\log\log2$ ($\gamma$ is Euler's constant), $a_n>n^2/\bigl(2\log 2\thinspace (\log n-\log\log n+B)\bigr)$ for infinitely many $n$. This has a Lean-verified proof in the public repository of the GitHub user `lechmazur` [LB]. We did not check the Lean files.
- The upper bound is the main theorem of this repository: there is a perfect difference set with $a_n\le C\thinspace n^3/\log n$ for all $n\ge2$ (file `paper/erdos1194_upper_bound.pdf`; AI-generated; refereed by AI referees only). The Lean agents of this project report that a Lean 4 proof of this theorem is complete and that its final audit passed on 2026-11-29. The Lean files are not in this branch of the repository, and the writer of this note did not check them; the status file of the repository is the place for the exact statement. The earlier bound $a_n\ll n^3$ is the greedy construction [Lev].
- We found no earlier statement of the results below, except where a source is named. A search cannot exclude earlier work. We make no claim of priority.

### 1.2 Status marks

**[PROVED]**: a complete proof is in this note, or the note says where the proof is not reproduced. The line “Check” after a statement says who checked the proof. **[COMPUTED]**: output of a program, with the range. **[HEURISTIC]**: a count or a model, not a proof. **[OPEN]**: not decided. **[CITED]**: taken from the named source.

The words in the “Check” lines have these meanings. *Other family*: checked by an independent AI referee of another model family than the author of the proof. *Same family*: checked by an independent AI referee of the same model family. *Writer*: the Claude agent that wrote this note derived the proof again while it wrote it out. *Program*: verified by a program of `notes/programs/`, up to the stated size.

### 1.3 Attribution

The work was directed by the owner of this repository. The models did the mathematics.

- **GPT-6.2 Astra (OpenAI)**, in an exchange of six rounds directed by the repository owner. Due to Astra: the proof of the mark bound with the constant $1.651$ and its application to $R(N)$ (Theorem 3.1, Corollary 3.2); the relaxation profile (Proposition 3.4); the capacity inequality at $2s$ marks with the exponent $7/5$ (Theorem 4.5); the component criterion (Lemma 4.2), found also by a Claude agent; the proof that Proposition 5.5 needs no regularity hypothesis; the Singer gap bound without a logarithm (Proposition 5.7); the whole-window barrier (Proposition 6.4); the row-shift scheme and its two conditional exponents (Section 6.3); the statements on self-similar sets and on Pilatte's basis (Section 7); all items of Section 8. Astra also found the checkpoint observation of Section 2 (take the checkpoint after the whole old set), with the constant $163$; a Claude agent found it independently, with the constant $26$. Astra was the referee of Theorem 6.1 and of the main paper of this repository.
- **Two earlier documents written by another OpenAI model in a deep-research product.** The quadratic selective-difference lemma (the core of Lemma 2.1) is from the first document. The Shell lemma (Lemma 5.2) is from the second document.
- **An outside referee report written by an OpenAI model (ChatGPT)** on an internal assessment. Due to it: the corrections in Section 5 (Corollary 5.4(ii), the reading of the threshold $1+\sqrt2$, the request to repair Proposition 5.5), the forced-core remark, and the Singer gap bound with a logarithm.
- **An earlier note of another project.** The exponent $5/3$ of the mark bound (Theorem 3.1) is in a note for Erdős problem 156, with a worse constant; see Remark 3.3 for the exact citation.
- **Claude (Anthropic) agents.** The strong form of Lemma 2.1, the compact placement and the constant $26$ (Lemma 2.2, Theorems 2.3, 2.4); the Fejér-kernel theorem and its corollaries (Theorem 4.3); the exact capacity values; the barrier propositions of Section 5 (Propositions 5.1, 5.3, 5.6 and the first form of Proposition 5.5); the explicit designed set (Theorem 6.1, Corollary 6.2); Propositions 6.5 and 6.7; the three lemmas of Section 7.1; the large computations; the referee passes on the work of Astra; this note.
- **Classical sources.** The problem is due to Erdős [Er80]. Hall [Hall] proved that every finite Sidon set extends to a perfect difference set of integers. Lev [Lev] gave $a_n\ll n^3$. Cilleruelo and Nathanson [CN] built perfect difference sets from Sidon sets. The dense infinite Sidon sequences are due to Ajtai, Komlós and Szemerédi [AKS], Ruzsa [Ruz98] and Cilleruelo [Cil]. The finite models are the sets of Singer [Sin]. The liminf theorem for infinite Sidon sets is due to Erdős (see [HR]). The separation form (Proposition 5.1) is in the forum thread of the problem [Forum].

### 1.4 Notation

A set $A\subset\mathbb{N}=\lbrace 1,2,\dots\rbrace $ is a *perfect difference set* (PDS) if every integer $n\ge1$ has exactly one representation $n=a-b$ with $a,b\in A$. Then $a_n$ is the larger element $a$ of that pair. $R(N):=\max_{n\le N}a_n$. $A(x):=\lvert A\cap[1,x]\rvert$. For a set $X\subset\mathbb{Z}$, $\mathcal{D}(X)$ is the set of positive differences of $X$, and $r_X(d):=\#\lbrace (x,x')\in X^2:x'-x=d\rbrace $ for $d\in\mathbb{Z}$. A set is *Sidon* if all its positive differences are distinct; a finite Sidon set is a Golomb ruler; its elements are *marks*. “$X$ measures $d$” means $d\in\mathcal{D}(X)$. A set is *$s$-separated* if two distinct elements differ by at least $s$. $L_N$ is the least diameter of a Sidon set whose differences contain $[1,N]$; $m_N$ is the least number of marks of such a set. $\log$ is the natural logarithm. Intervals are intervals of integers.

Two invariants:

```math
\alpha:=\inf_A\limsup_{n\to\infty}\frac{\log a_n}{\log n},\qquad
\beta:=\inf_A\liminf_{N\to\infty}\frac{\log R(N)}{\log N}.
```

Because $\limsup_n\log a_n/\log n=\limsup_N\log R(N)/\log N$, the number $\alpha$ is the exponent of the problem. The number $\beta$ is the exponent along the best sequence of checkpoints.

### 1.5 Results and status

| Item | Statement | Status |
|---|---|---|
| Thm. 2.3 | One PDS has $R(N_j)\le26N_j^2+O(N_j)$ for an infinite sequence $N_j$ | PROVED |
| Thm. 2.4 | The same set has $a_n\le2^{17}n^4$ for all $n$ and $a_n\ge9n^4$ infinitely often | PROVED |
| Prop. 2.5 | Quadratic checkpoints with bounded ratios $N_{j+1}/N_j$ are impossible for linearly many marks | PROVED |
| Thm. 3.1 | $k$ marks that measure each $d\le N$ exactly once: $N\le2k^{5/3}$ | PROVED |
| Cor. 3.2 | $R(N)\ge L_N+1\ge(0.548-o(1))N^{6/5}$ for every PDS and every $N$; so $6/5\le\beta\le2$ | PROVED |
| Prop. 3.4 | Two-point correlation constraints cannot improve the exponent $3/5$ | PROVED |
| Sec. 4.1 | $T(3),T(4),T(5),T(6)=12,18,23,28$; candidate law $5s-2$ | COMPUTED; the law is data |
| Thm. 4.3 | Fejér-kernel inequality; bounded $T/s$ below $2s$ marks | PROVED |
| Thm. 4.5 | $T\le(4.87+o(1))s^{7/5}$ at $2s$ marks; $s^{5/3}$ at $Ks$ marks | PROVED |
| Sec. 5 | Architecture barrier, density dictionary, Singer lifts | PROVED and HEURISTIC, as marked |
| Thm. 6.1 | A fully designed PDS with exponent $2+\sqrt3$ | PROVED |
| Sec. 6.2 | Cubic barriers for window and low-digit certificates | PROVED |
| Sec. 6.3 | Row-shift scheme: conditional exponents $11/4$, $23/8$; the certificate fails | PROVED, COMPUTED; a dead end |
| Sec. 7 | What does not transfer | as marked |
| Sec. 8 | Reported, not yet refereed | not refereed |
| Sec. 9 | Open questions | OPEN |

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

*Source and check.* The lemma with $q>4N$, $Q=4q+1$ and the range $[0,5q^2]$ is the quadratic selective-difference lemma of the first deep-research document. A Claude agent wrote the form above (exact condition $q\ge2M+1$, statement (3)). Check: writer; program (`lemma_test.py`: 924 instances, all primes $q<400$, random $I$, $M$ and $Q$; all three statements hold). The original lemma was also checked by the outside referee and by Astra (other family).

**Lemma 2.2 (compact stage).** 
**[PROVED]** Let $B\subset[1,X]$ be a finite Sidon set with $\max B=X$. Let $q$ be a prime with $q\ge2X+1$, and $M:=(q-1)/2\ge X$. Take the set $C$ of Lemma 2.1 with $I:=[1,M]\setminus\mathcal{D}(B)$ and $Q:=6q+X-2$, and put $P:=2q+X$. Then $B':=B\cup(P+C)$ is a Sidon set, $[1,M]\subset\mathcal{D}(B')$, all elements of $B'\setminus B$ are larger than $X$, and

```math
\max B'\le 6q^2+(X-4)q+1\le6.5\,q^2 .
```

*Proof.* 
$Q\ge4q-1$, so Lemma 2.1 applies. All elements of $\mathcal{D}(B)$ are $\le X-1<M$. By Lemma 2.1(3) a difference of $C$ is in $I$, so it is not in $\mathcal{D}(B)$, or it is $\ge M+1>X$, so it is not in $\mathcal{D}(B)$. Hence $\mathcal{D}(B)\cap\mathcal{D}(C)=\emptyset$.

A cross difference is $P+c(x)-b$ with $b\in B$. (i) It is at least $P-X=2q>X>\max\mathcal{D}(B)$, so it is not in $\mathcal{D}(B)$. (ii) Modulo $Q$ it is congruent to $(2q+X-b)+\xi(x)$, a number in $[2q,\thinspace 4q+X-2]=[2q,\thinspace Q-2q]$. A difference of $C$ is $Q\thinspace \Delta y+\Delta\xi$ with $\lvert\Delta\xi\rvert\le2q-1$; its residue modulo $Q$ is in $[0,2q-1]\cup[Q-2q+1,Q-1]$. So no cross difference is in $\mathcal{D}(C)$. (iii) Two equal cross differences $P+c-b=P+c'-b'$ give $c-c'=b-b'$. If this number is not $0$, its absolute value is in $\mathcal{D}(C)\cap\mathcal{D}(B)$, which is empty. So the two pairs are equal.

So the three families of differences of $B'$ (inside $B$, inside $P+C$, cross) have no repetition and no common element: $B'$ is Sidon. $\mathcal{D}(B')\supseteq\mathcal{D}(B)\cup I\supseteq[1,M]$. Finally $\max B'\le P+2q-1+Q(q-1)=6q^2+(X-4)q+1$, and $X\le(q-1)/2$ gives $(X-4)q+1\le q^2/2$.
 ∎

*Check.* Writer (same family as the author, a Claude agent). Program: three stages verified exactly, see the table below. The gain of the compact placement is the place of the block: it starts at $2q+X$, not after the span of $C$.

**Theorem 2.3 (checkpoints with exponent $2$).** 
**[PROVED]** Let $B_0$ be a finite Sidon set of positive integers. For $j\ge1$ let $q_j$ be a prime with $q_j\ge2\max B_{j-1}+1$, let $B_j$ be the set $B'$ of Lemma 2.2 for $B=B_{j-1}$ and $q=q_j$, and put $N_j:=(q_j-1)/2$ and $A:=\bigcup_jB_j$. Then $A$ is a perfect difference set, and for every $j\ge1$

```math
R(N_j)\le\max B_j\le6.5\,(2N_j+1)^2=26N_j^2+O(N_j).
```

The number $N_j$ can be $(q-1)/2$ for any prime $q\ge2\max B_{j-1}+1$. With the least admissible prime, $\max B_{j-1}\le N_j\le2\max B_{j-1}$.

*Proof.* 
The $B_j$ are nested Sidon sets, so $A$ is Sidon: two pairs of $A$ lie in one $B_j$. $[1,N_j]\subset\mathcal{D}(B_j)$, and $N_j\ge\max B_{j-1}\to\infty$, so every $n\ge1$ is a difference. For $n\le N_j$ the unique pair of $n$ in $A$ is the pair in $B_j$, so $a_n\le\max B_j$. The last sentence is Bertrand's postulate: there is a prime in $[2X+1,4X+1]$.
 ∎

*Check.* Writer; program (table below). The far form of the theorem (the block is placed after its own span; constant $144$ in place of $26$, for every integer checkpoint $N\ge\max B$) was proved by Astra and derived again by a Claude referee (other family). The compact form has the two checks named here.

**Theorem 2.4 (between the checkpoints the exponent is exactly $4$).** 
**[PROVED]** Let $A$ be the set of Theorem 2.3 with $B_0=\lbrace 1\rbrace $ and the least admissible primes. Then $a_n\le70304\thinspace n^4<2^{17}n^4$ for all $n\ge1$. For every $j\ge2$ there is an $n\in(N_{j-1},2N_{j-1}]$ with $a_n\ge9n^4$. Hence $\limsup_n\log a_n/\log n=4$ for this set.

*Proof.* 
Write $X_j:=\max B_j$, $Q_j:=6q_j+X_{j-1}-2$ and $C_j$, $I_j$ for the block and the label set of stage $j$.

*Upper bound.* $a_1=26$ (stage 1 is $\lbrace 1,7,25,26\rbrace $). Let $j\ge2$ and $N_{j-1}<n\le N_j$. Then $a_n\le X_j\le6.5\thinspace q_j^2$, $q_j\le4X_{j-1}+1\le26q_{j-1}^2+1$ and $q_{j-1}=2N_{j-1}+1\le2n-1$. So $q_j\le26(2n-1)^2+1\le104n^2$ and $a_n\le6.5\cdot104^2n^4$.

*Lower bound.* Let $j\ge2$, and write $N:=N_{j-1}$, $q:=q_{j-1}=2N+1$.

(a) *Exactly $\lvert I_{j-1}\rvert\ge1$ integers of $(N,2N]$ are not in $\mathcal{D}(B_{j-1})$.* The differences of $B_{j-1}$ are: the elements of $\mathcal{D}(B_{j-2})$, all $<X_{j-2}\le N$; the cross differences, all $\ge2q$; the differences of $C_{j-1}$ between different levels, all $\ge2q$; and, for each $x\in[1,N]$, one difference of $C_{j-1}$ on one level, which is an element of $I_{j-1}$ or of $[N+1,q-1]=(N,2N]$ (Lemma 2.1(3)). These $N$ numbers are distinct, and $\lvert I_{j-1}\rvert$ of them are $\le N$. So $N-\lvert I_{j-1}\rvert$ integers of $(N,2N]$ are in $\mathcal{D}(B_{j-1})$. Also $N\in I_{j-1}$, because $\max\mathcal{D}(B_{j-2})<N$.

(b) *A lower bound for $X_{j-1}$.* The block $C_{j-1}$ has an element on every level $x^2\bmod q$. The $(q-1)/2$ non-zero squares are distinct integers in $[1,q-1]$, so the largest level is at least $(q-1)/2$. Hence $X_{j-1}\ge Q_{j-1}(q-1)/2\ge3q(q-1)$.

(c) Let $n\in(N,2N]$ with $n\notin\mathcal{D}(B_{j-1})$. Then $n\le q-1<N_j$, so $n\in I_j$, and the pair of $n$ is on one level $y$ of $C_j$, with $4y\equiv n^2\pmod{q_j}$. By (b), $q_j>2X_{j-1}\ge6q(q-1)>n^2$. If $n$ is even, then $y=n^2/4$ and

```math
a_n\ge Q_j\,y\ge6q_j\cdot\frac{n^2}4\ge3X_{j-1}n^2\ge9q(q-1)n^2\ge9n^4 .
```

If $n$ is odd, then $y=(n^2+\kappa q_j)/4$ with $\kappa\in\lbrace 1,3\rbrace $, so $y>q_j/4$ and $a_n\ge Q_jy\ge1.5\thinspace q_j^2\ge6X_{j-1}^2\ge54n^4$.
 ∎

*Check.* The upper bound and the statement “$a_n\ge n^4$ infinitely often” were proved by a Claude agent for the far form; a Claude referee proved the same for the far form of Astra ($a_n>8000(n-1)^4$ at $n=N_j+1$). The proof above, for the compact form, was written for this note. Check: writer only; program (`between_checkpoints.py`, stages 2 and 3: the count in (a) is exact, the least value of $a_n/n^4$ over the labels of (c) is $33.0$ and $23.4$, and $\max_{n\le17948}a_n/n^4=11900$ at $n=27$).

**Proposition 2.5 (no bounded ratios at quadratic cost).** 
**[PROVED]** Let $A$ be an infinite Sidon set, $c,C,K>0$, and $N_1<N_2<\cdots$ integers with $N_{j+1}\le KN_j$. Let $x_1\le x_2\le\cdots$ be reals with $x_j\le CN_j^2$ and $A(x_j)\ge cN_j$ for all $j$. Then $A(x)\ge(c/(K\sqrt C))\sqrt x$ for all $x\ge x_1$. This contradicts the theorem of Erdős that $\liminf_{x\to\infty}A(x)\sqrt{\log x}/\sqrt x<\infty$ for every infinite Sidon set [HR]. So no such sequence exists.

*Proof.* 
$x_j\to\infty$, because $A(x_j)\to\infty$. For $x\ge x_1$ let $j$ be the largest index with $x_j\le x$. Then $x<x_{j+1}\le CK^2N_j^2$ and $A(x)\ge A(x_j)\ge cN_j>c\sqrt{x/(CK^2)}$.
 ∎

Use, with $x_j=R(N_j)$: a PDS in which linearly many marks lie below each checkpoint height, $A(R(N_j))\ge cN_j$, cannot have $R(N_j)\le CN_j^2$ along a sequence with bounded ratios $N_{j+1}/N_j$. The set of Theorem 2.4 has $A(R(N_j))\ge N_j$ for $j\ge2$ (the $2\lvert I_j\rvert$ endpoints of the pairs of stage $j$, and $\lvert I_j\rvert\ge N_j/2$ by a direct count), and its ratios are $N_{j+1}/N_j\approx26N_j$. So Theorem 2.3 is a statement on $\beta$, not on $\alpha$. Check of the proposition: the statement is from the Claude referee of Astra's first round; writer.

**Remark 2.6 (constants, and what the theorem is worth).** 
(1) **[PROVED]** For every integer $N\ge\max B_{j-1}$ a stage with a prime $q\in[2N+1,4N+1]$ measures $[1,N]$ with maximum $\le6.5(4N+1)^2$. So a checkpoint can be put at every integer $N\ge\max B_{j-1}$, at the cost of the constant $104$. In the far form the same holds with $144$ (Astra stated $163$).

(2) **[COMPUTED]** Three stages, start $B_0=\lbrace 1\rbrace $, least admissible primes. Programs `stages.py` (construction) and `verify.c` (independent exact test: one bit per difference for all pairs, coverage of $[1,N]$, exact $R(N)$).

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

*Check.* The proof is due to Astra (with the constants suppressed). A Claude referee derived it again with the constants above (other family). Writer. Program: the identities (b), (c), (d), (e) hold exactly on Singer lifts for $q\le23$ and on the published optimal rulers for $N\le21$ (`claim2.py`); the largest $N$ allowed by (3.1) for $2\le k\le3000$ has $N/k^{5/3}\le1.6426$ (`mark_bound.py`).

**Corollary 3.2.** 
**[PROVED]**
- (i) A Sidon set whose differences contain $[1,N]$ has $k\ge(N/2)^{3/5}$ marks. So $m_N\ge(N/2)^{3/5}$ and $L_N\ge(0.548-o(1))N^{6/5}$.
- (ii) For every perfect difference set and every $N\ge1$: $R(N)\ge L_N+1$. So $R(N)\ge(0.548-o(1))N^{6/5}$, with an $o(1)$ that does not depend on the set, and $6/5\le\beta\le2$.
- (iii) If $a_n\le Cn^c$ for all $n$, then $A(x)\ge0.43\thinspace (x/C)^{3/(5c)}$ for all $x\ge C$.

*Proof.* 
(i) The first part is (3.3). A Sidon set with $k$ elements in an interval of $D+1$ integers has $k\le D^{1/2}+D^{1/4}+1$ (Lindström [Lin]), so its diameter is $D\ge k^2-O(k^{3/2})$; and $0.740^2=0.548$. (ii) $B:=A\cap[1,R(N)]$ contains both elements of the pair of each $n\le N$, it is Sidon, and its diameter is at most $R(N)-1$. The upper bound for $\beta$ is Theorem 2.3. (iii) Let $N:=\lfloor(x/C)^{1/c}\rfloor\ge1$. Then $R(N)\le CN^c\le x$, so $A\cap[1,x]$ measures each $d\le N$ exactly once, and $A(x)\ge(N/2)^{3/5}\ge\bigl(\tfrac14(x/C)^{1/c}\bigr)^{3/5}$.
 ∎

*Check.* Other family (the Claude referee of Astra); writer.

> **Note 1.** The source report states (iii) with the constant $0.66$. That value needs $(x/C)^{1/c}$ to be an integer. With the integer part the proof gives $(1/4)^{3/5}>0.43$. The exponent $3/(5c)$ is not affected.

**Remark 3.3 (scope and the earlier source).** 
(1) The bound is asymptotic. (3.1) is better than the trivial $k\ge\sqrt{2N}$ only for $N$ of a few hundred and more, and $\binom k2$ is better than the linear bound $L_N\ge(2-o(1))N$ only for $N$ above about $2\cdot10^4$. It gives nothing for the published exact values ($N\le60$).

(2) The mark count cannot give more than $N^{4/3}$ for $L_N$: there are rulers with at most $3N^{2/3}$ marks that measure $[1,N]$ (a Singer lift of order $q\approx N^{2/3}$ and one far pair for each of the $O(N^2/q^2)$ holes; proof in the internal assessment, checked by the outside referee, not reproduced here). So $(N/2)^{3/5}\le m_N\le3N^{2/3}$.

(3) **[CITED]** *The exponent is not ours.* The mark bound with the same exponent is in an earlier note of another project: the page “Consecutive uniquely represented differences” of the wiki `erdosproblems.ai` (`research/small_maximal_sidon_attack/consecutive_differences`, proof page `L239_consecutive_unique_differences`), written in the context of Erdős problem 156. Its statement: if $B\subset\mathbb{Z}$ has $m\ge2$ elements and every $1\le d\le L$ has exactly one representation, then $L\le(3+2\sqrt2)\thinspace m^{5/3}-2m+2$. The page says that uniqueness above $L$ is not needed. Its attribution line is “author-recorded by Plasma AI”, with “no independent review or novelty determination”; its date is “Oct 15” without a year. The proof there uses the same two identities (b), (c) and an average over translates. The summation (f) gives the constant $1.651$ in place of $3+2\sqrt2=5.83$. The application to $R(N)$ and $L_N$ (Corollary 3.2(ii)) is not on that page; we found no earlier statement of it. A classical source for the mark bound may exist; four searches did not find one.

**Proposition 3.4 (the two-point relaxation stops at $3/5$).** 
**[PROVED]** For every large integer $k$ and every integer $1\le N\le0.08\thinspace k^{5/3}$ there is an even function $r:\mathbb{Z}\to\mathbb R$ with support in $[-21k^2,21k^2]$ and

```math
\begin{gathered}
r(0)=k,\qquad r(d)=1\ (1\le\lvert d\rvert\le N),\qquad0\le r(d)\le1\ (d\ne0),\\
\sum_dr(d)=k^2,\qquad\widehat r(\theta)\ge0\ \text{for all }\theta .
\end{gathered}
```

These are all the properties of the function $r_B$ of a Sidon set with $k$ marks that measures $[1,N]$ which a test of the form $\sum_dr_B(d)K(d-t)$ can see, together with the diameter scale $k^2$. So no argument that uses only such two-point (autocorrelation) data can prove $k\gg N^{3/5+\delta}$ or $L_N\gg N^{6/5+\delta}$. Integrality, and the fact that $r_B=1_B*1_{-B}$ for a set $B$, are not in the relaxation.

*Proof.* 
For an integer $L\ge1$ let $w_L(x):=(1-\lvert x\rvert/L)_+$ on $\mathbb{Z}$ and $a_L(d):=\langle w_L,\tau_dw_L\rangle/\lVert w_L\rVert_2^2$. Then $a_L$ is even, $0\le a_L\le1=a_L(0)$, its support is in $[-2L,2L]$, and $\widehat{a_L}=\lvert\widehat{w_L}\rvert^2/\lVert w_L\rVert_2^2\ge0$. We have $\sum_xw_L(x)=L$ and $\sum_xw_L(x)^2=(2L^2+1)/(3L)$, so $\sum_da_L(d)=3L^3/(2L^2+1)$. The function $w_L-\tau_1w_L$ has the values $\pm1/L$ at $2L$ points, so $\lVert w_L-\tau_1w_L\rVert_2^2=2/L$ and, by telescoping,

```math
1-a_L(d)=\frac{\lVert w_L-\tau_dw_L\rVert_2^2}{2\lVert w_L\rVert_2^2}\le\frac{d^2\cdot2/L}{2(2L^2+1)/(3L)}\le\frac{3d^2}{2L^2}.
```

Define $r_L(0):=k$, $r_L(d):=1$ for $1\le\lvert d\rvert\le N$, $r_L(d):=a_L(d)$ otherwise. Then $r_L=a_L+(k-1)\delta_0+e$ with $e(d)=1-a_L(d)$ for $1\le\lvert d\rvert\le N$ and $e=0$ elsewhere, and $\lVert e\rVert_1\le2\cdot\tfrac{3}{2L^2}\sum_{d\le N}d^2\le3N^3/L^2$. So $\widehat{r_L}(\theta)\ge0+(k-1)-\lVert e\rVert_1\ge0$ if $3N^3\le(k-1)L^2$. For $L\ge k^2/11$ and $N\le0.08k^{5/3}$ this holds with room: $3N^3/L^2\le0.19\thinspace k\le(k-1)/2$ for $k\ge2$.

Take $L_1:=\lfloor k^2/10\rfloor$ and $L_2:=10k^2$. The mass of $r_L$ is $3L^3/(2L^2+1)+(k-1)+\lVert e\rVert_1$. For $L_1$ it is at most $0.15k^2+1.5k<k^2$; for $L_2$ it is at least $14k^2>k^2$ ($k$ large). A convex combination $r:=tr_{L_1}+(1-t)r_{L_2}$ has mass exactly $k^2$ and keeps all the other properties.
 ∎

*Check.* The statement and the proof are due to Astra. Check: writer (other family); program (`relaxation_profile.py`: for $k=30,100,300$ and $N=\lfloor0.08k^{5/3}\rfloor$ the numbers $\lVert e\rVert_1$ and the two masses are computed with exact rational numbers; all conditions hold).

**Remark 3.5 (a relaxation for $\alpha$).** 
**[PROVED]** (not reproduced) Astra gave a similar negative result for the exponent $\alpha$. A linear program that keeps the first and second moments of the number of marks in every window and one unit of budget for every distance has, for the envelope $g(d)=Cd^2(1+\log2d)^3$, the optimum $N$ at every $N$: the expectations of one random set satisfy it. The random set covers every $d$, all its pairs with difference $d$ have top $O(d^2\log^3(2d))$, and almost surely a set of distances of density one has a unique representation. It is not a Sidon set: every pair that is not a designated pair repeats a difference. So this relaxation cannot prove a lower bound above $d^2\log^3d$; this is a statement on a method, and it is no evidence for $\alpha=2$. Check: a Claude referee derived the proof again (other family).

## 4. Capacity of separated rulers

By Proposition 5.1 below, the part of a PDS above $R(N)$ is $N$-separated. So a block of a late stage is a separated ruler. The question of this section: how long an interval of differences $[s,T)$ can an $s$-separated Sidon set with a given number of marks measure?

**Definition 4.1.** 
$T_M(s)$ is the largest $T$ such that some $s$-separated Sidon set with at most $M$ marks has $[s,T)\subset\mathcal{D}(B)$. There is no condition on the span. $T(s):=T_{2s}(s)$.

**Lemma 4.2 (components).** 
**[PROVED]** There is an $s$-separated Sidon set with at most $M$ marks that measures $[s,T)$ if and only if there are finite $s$-separated Sidon sets $G_1,\dots,G_c$ with all adjacent gaps in $[s,T-1]$, with pairwise disjoint sets $\mathcal{D}(G_i)$, with $\sum_i\lvert G_i\rvert\le M$ and $[s,T)\subset\bigcup_i\mathcal{D}(G_i)$.

*Proof.* 
($\Rightarrow$) Cut the set at every adjacent gap $\ge T$. A difference across a cut is $\ge T$, so every target is inside one component. Disjointness is the Sidon property. ($\Leftarrow$) Translate $G_2,G_3,\dots$ in turn by amounts larger than the span so far plus the largest diameter of any component plus $T$. A cross difference of the new component is larger than every earlier difference and every component diameter. Two equal new cross differences $g-u=g'-u'$ give $g-g'=u-u'$. If this is not $0$, then $\lvert u-u'\rvert$ is a difference inside an older component, which is excluded by disjointness, or an older cross difference, which is larger than the diameter of the new component.
 ∎

So the search space is finite: a component with $r$ marks has diameter at most $(r-1)(T-1)$. Check of the lemma: found independently by Astra and by a Claude agent; a Claude referee derived it again; writer.

### 4.1 Exact values

**[COMPUTED]** Exhaustive search over gap sequences (gaps in $[s,T-1]$, or a cut), with no span cap. “Infeasible” means that the search ended without a witness.

| $s$ | $T(s)$ | $(T-s)/s$ | $5s-2$ | witness (marks) | nodes for “$T+1$ infeasible” |
|---|---|---|---|---|---|
| 3 | 12 | 3.00 | 13 | 0 5 8 14 18 25 | 3513 |
| 4 | 18 | 3.50 | 18 | 0 6 14 23 27 34 39 49 | 334264 |
| 5 | 23 | 3.60 | 23 | 0 10 16 21 28 36 45 58 77 91 | 31441140 |
| 6 | 28 | 3.67 | 28 | 0 12 20 30 39 46 52 63 77 100 121 136 | 3530269239 |

Two independent programs gave these values (the program `capfree.c` of a Claude referee, in `notes/programs/`, and the search program of a Claude agent, not included); for $s=3,4$ a third brute-force program without pruning agrees. Both programs are by agents of one model family. Further data of the agent: $T(7)\ge32$ (the search for $33$ was stopped), $T(8)\ge38=5s-2$ (annealing), $T(s)\ge4.4s$ for $9\le s\le11$. Other budgets, exact: $T_{\lceil1.5s\rceil}(s)=9,11,16,18$ and $T_{2s-1}(s)=14,20,24$ ($s=4,5,6$), $T_{2s+1}(s)=23,28$ ($s=4,5$).

**The candidate law $T(s)=5s-2$ is data, not a theorem**: it holds for $s=4,5,6$, fails at $s=3$, and has a matching lower bound at $s=8$. Four exact values cannot distinguish a bounded ratio $T/s$ from $s^{0.1}$ or from $\log\log s$. They exclude, at these sizes, a growth like $s\log s$ or $s^{4/3}$ with a constant fitted at $s=4$ ($T(6)/T(4)=1.556$; predicted $1.94$ and $1.72$).

### 4.2 Below $2s$ marks the ratio $T/s$ is bounded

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
**[PROVED]** (i) Let $c<2$ and $M\le cs$. If $[s,Ks)\subset\mathcal{D}(B)$, then $2-c\le\frac1K+\frac{4\pi^2}{3K^2}+\frac1s$. So $T_{cs}(s)\le K(c)\thinspace s$ for all large $s$, with $K(1.5)\le6.3$, $K(1.75)\le9.6$, $K(1.9)\le17.6$ and $K(c)\sim1/(2-c)$ for $c\to2$.

(ii) A block that measures $K$ full shells, $[s,Ks)\subset\mathcal{D}(B)$, has at least $\bigl(2-\frac1K-\frac{13.2}{K^2}\bigr)s-1$ marks; with $h$ holes, $2h$ fewer.

*Proof.* 
Theorem 4.3 with $U=Ks$ and $h=0$, divided by $s$; $4\pi^2/3<13.2$.
 ∎

The constant $2$ in “at most $2s$ marks” is the threshold of the method: every positive definite $\varphi$ with $\varphi(0)=1$ has $\sum_d\varphi(d)\ge0$ and $\lvert\varphi\rvert\le1$, so a test of this kind cannot give more than $M\ge2s-1$.

*Check.* Theorem and corollary are by a Claude agent. Check: writer (same family). The Claude referee of Astra obtained the conclusion (i) independently with another kernel (from (4.1) below: $T\le(4+o(1))s/\sqrt{\varepsilon}$ for $(2-\varepsilon)s$ marks). Program: `lpbound.py` evaluates the bound; it is above the exact values in all cases ($1.5s$ marks: exact $T=11,16,18$ for $s=4,5,6$; bound $28,44,38$).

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
- (i) If $k\le2s+o(s^{1/5})$, then $T\le(c_0+o(1))\thinspace s^{7/5}$ with $c_0=2(256/3)^{1/5}=4.867\ldots$. In particular $T(s)\le(4.87+o(1))s^{7/5}$.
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

*Check.* The inequality and the exponent $7/5$ are due to Astra (with the tent on $[0,\lfloor T/4\rfloor]$ and $d=2h$; constant $9.74$). A Claude referee derived the proof again, wrote the form (4.1), (4.2), the wider tent (constant $4.87$) and the statements (ii), (iii) (other family). Writer. Program: `claim3.py` checks the identities (a), (b) and the inequalities (c), (d) on the witnesses of $T(3),T(4),T(5)$ and evaluates (4.1), (4.2) with exact integers; the largest $T$ that is not excluded is $23,38,53,68,106,144$ for $s=3,4,5,6,8,10$ (true values $12,18,23,28$ for $s\le6$). The bound is far from the data.

> **Note 2.** The task description of this note gave the statement “$T\le(4.87+o(1))s^{7/5}$ for at most $2s+O(s^{1/5})$ marks”. The proof gives the constant $4.87$ for $2s+o(s^{1/5})$ marks, and $O(s^{7/5})$ with a larger constant for $2s+O(s^{1/5})$ marks. Corollary 4.6 states the two cases separately.

**Remark 4.7 (what the capacity results mean).** 
(1) **[PROVED]** The growth of $T_M(s)/s$ depends on the constant in the mark budget, and $2$ is the critical constant: bounded for $M\le(2-\varepsilon)s$; at most $O(s^{2/5})$ for $M=2s$; at most $O(s^{2/3})$ for $M=Ks$.

(2) **[HEURISTIC]** At $2s$ marks the data show no growth of $T(s)/s$. A proof of boundedness exists only below $2s$ marks.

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
**[PROVED]** Let $[1,N]\subset\mathcal{D}(A)$, let $B$ be a Sidon set with $\mathcal{D}(B)\cap\mathcal{D}(A)=\emptyset$, and let $B$ measure $m$ integers of $(N,2N]$. Then $\lvert B\rvert\ge m+1$.

*Proof.* 
All gaps of $B$ are larger than $N$. A difference over two or more gaps is larger than $2N$. So the $m$ targets are $m$ distinct adjacent gaps.
 ∎

From the second deep-research document. Check: the outside referee; a Claude agent; writer.

### 5.2 Linear architectures give dense Sidon sequences

For a PDS $A$ let $\mathrm{late}(N):=\#\lbrace n\in(N,2N]:a_n>R(N)\rbrace $. These are the differences of the shell that are not by-products of the elements below $R(N)$.

**Proposition 5.3.** 
**[PROVED]** (a) $\lvert A\cap(R(N),R(2N)]\rvert\ge\mathrm{late}(N)-4\sqrt N$ for $N\ge16$.

(b) If $a_n\le Cn^c$ for all $n$ and $\mathrm{late}(N)\ge\delta N$ for all $N\ge N_0$, then $A(x)\ge(\delta/5)(x/C)^{1/c}$ for all large $x$.

*Proof.* 
(a) By Proposition 5.1 the elements above $R(N)$ have distance $>N$ from all other elements. The top $z$ of a late pair has $R(N)<z\le R(2N)$. If $z>R(N)+2N$, the partners of $z$ for differences in $(N,2N]$ lie in $[z-2N,z-N)$, above $R(N)$, in an interval of $N$ integers; so there is at most one. At most $2$ elements lie in $(R(N),R(N)+2N]$, and each has at most $\sqrt N+N^{1/4}+1\le2\sqrt N$ partners in an interval of $N$ integers [Lin].

(b) $A(C(2N)^c)\ge A(R(2N))\ge\delta N-4\sqrt N\ge\delta N/2$ for large $N$. For $C(2N)^c\le x<C(2N+2)^c$ and $N\ge4$ this is $\ge(\delta/5)(x/C)^{1/c}$.
 ∎

By the Shell lemma the hypothesis of (b) holds in the *own-shell far-block architecture*: every dyadic stage covers a positive proportion of its own shell with its own block. This class contains the greedy construction of Lev, the construction of this repository (one far pair for each missing difference), the block of Lemma 2.1 (two marks for each difference), and, up to a logarithm, Singer blocks.

**Corollary 5.4 (three regimes).** 
Let $A$ be a PDS. We use the theorem of Erdős [HR]: there is a constant $K_0$ such that $A(x)\le K_0\sqrt{x/\log x}$ for infinitely many $x$.
- (i) **[PROVED]** If $A(R(N))\ge\delta N$ for all large $N$, then $R(N+1)\ge(\delta/K_0)^2N^2\log N$ for infinitely many $N$. So a uniform bound $a_n\le Cn^2$ is impossible in a linear architecture.
- (ii) **[PROVED]** If only $A(R(N))\ge N^{1-o(1)}$, and $\limsup\log a_n/\log n=c$, then $A(x)\ge x^{1/c-o(1)}$ for all large $x$. For $c=2$ this is $A(x)\ge x^{1/2-o(1)}$. The theorem of Erdős does not exclude this. It would be much more than the present record $A(x)=x^{\sqrt2-1+o(1)}$ of Ruzsa [Ruz98] and Cilleruelo [Cil].
- (iii) **[PROVED]** A linear architecture ($\mathrm{late}(N)\ge\delta N$) with $a_n\le Cn^c$ and $c<1+\sqrt2$ gives an infinite Sidon set with $A(x)\gg x^{1/c}$ and $1/c>\sqrt2-1$. This is a research barrier. It is not a theorem that such a set does not exist.

*Proof.* 
(i) Take $x$ with $A(x)\le K_0\sqrt{x/\log x}$ and $N$ with $R(N)\le x<R(N+1)$. Then $\delta N\le A(R(N))\le A(x)\le K_0\sqrt{R(N+1)/\log N}$, because $x/\log x$ is increasing and $R(N+1)\ge N$. (ii) Let $\varepsilon>0$. Then $R(N)\le N^{c+\varepsilon}$ for large $N$. Put $N:=\lfloor x^{1/(c+\varepsilon)}\rfloor$. Then $R(N)\le x$ and $A(x)\ge A(R(N))\ge N^{1-o(1)}=x^{1/(c+\varepsilon)-o(1)}$. (iii) Proposition 5.3(b).
 ∎

*Check.* (i) and (iii): the outside referee and Astra (other family). (ii) is a correction of the outside referee; writer.

**What is not a theorem.** None of these statements says $\alpha>2$, and none says $\alpha=3$. The internal assessment said that “$c=2$ is impossible” in the linear architecture; the outside referee corrected this: impossible is the uniform bound $O(n^2)$, not the exponent $2$. A PDS with $A(R(N))\le N^{1-\delta}$ for infinitely many $N$ (the *by-product regime*: one block measures many later shells by its sums of several gaps) is not covered by Proposition 5.3. No object of that kind is known. The capacity results of Section 4 limit it: a block with at most $2s$ marks measures at most $[s,O(s^{7/5}))$.

### 5.3 The dictionary

| Hypothesis on the PDS $A$ | Conclusion on $A(x)$ | Status |
|---|---|---|
| $a_n\le Cn^c$ for all $n$ | $A(x)\ge0.43(x/C)^{3/(5c)}$ for $x\ge C$ | PROVED (Cor. 3.2) |
| $a_n\le Cn^c$ for all $n$ | exponent $1/c$, up to a logarithm, at one $x$ in every window $[N^{1-o(1)},O(N^c)]$ | PROVED, not reproduced; checked by the outside referee |
| the same, and $\mathrm{late}(N)\ge\delta N$ | $A(x)\ge(\delta/5)(x/C)^{1/c}$, all large $x$ | PROVED (Prop. 5.3) |
| exponent $c$, and $A(R(N))\ge N^{1-o(1)}$ | $A(x)\ge x^{1/c-o(1)}$, all large $x$ | PROVED (Cor. 5.4) |
| $a_n\le Cn^c$ for all $n$, nothing else | $A(x)\ge x^{1/c-o(1)}$ for all $x$? | OPEN |
| stage blocks with $\ge\delta N_j$ points below $E_j\le CN_j^3/\Lambda(N_j)$ | $A(x)\ge c_1(x\Lambda(x^{1/3}))^{1/3}$ | PROVED (Prop. 5.5) |
| a dense block-built Sidon sequence | a PDS with a better envelope | not a theorem; see Question 7 |
| polynomial $a_n$, regular counting function, no clusters | $A(x)=x^{1/2-o(1)}$ | PROVED, not reproduced; checked by the outside referee |
| dense Sidon core of exponent $\gamma$ plus inserted pairs | exponent $\max(3,1/(1-2\gamma))$ or $\max(3,2/(1-\gamma))$ for $a_n$ | HEURISTIC; both are budgets of one strategy |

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
For $r\not\equiv0$ the Fourier coefficient $\widehat{1_S}(r)=\sum_{x\in S}e(rx/v)$ has $\lvert\widehat{1_S}(r)\rvert^2=(q+1)+\sum_{e\ne0}e(re/v)=q$. A gap $g$ is a set of $g-1$ consecutive empty residues. Let $h:=\lfloor g/2\rfloor$ and let $J$ be an interval of $h$ residues. The function $\tau:=1_J*1_{-J}$ has its support in $2h-1\le g-1$ consecutive residues; translate it into the empty arc. Then $0=\sum_x\tau(x)1_S(x)=v^{-1}\sum_r\widehat\tau(r)\overline{\widehat{1_S}(r)}$, and $\lvert\widehat\tau(r)\rvert=\lvert\widehat{1_J}(r)\rvert^2$. The term $r=0$ is $h^2(q+1)/v$. By Parseval the other terms are at most $v^{-1}\sqrt q\thinspace (vh-h^2)$ in absolute value. So $h(q+1)\le\sqrt q\thinspace (v-h)<\sqrt q\thinspace v$ and $g\le2h+1$.
 ∎

*Check.* Proposition 5.6: a Claude agent; checked by the outside referee and by Astra (other family). Proposition 5.7: the outside referee proved $g=O(q^{3/2}\log q)$; Astra removed the logarithm; the Claude referee of Astra derived the proof again, with $+1$ in place of $+2$ (other family); writer. Program (`verify_misc.py`): for $q\le23$ the spectrum is flat up to $2\cdot10^{-11}$ and the largest gap over all multipliers is $4,7,14,22,48,56,91,98,128$ for $q=2,3,5,7,11,13,17,19,23$, against the bounds $7.6,\dots,222.0$.

**[COMPUTED]** For $q\le47$ the largest gap over all multipliers is between $1.62\thinspace q\ln q$ and $2.14\thinspace q\ln q$ (internal assessment). So a Singer block with $q+1$ marks measures $[1,\approx2q\ln q]$: about $N/(2\ln N)$ marks for $[1,N]$, a linear architecture up to a logarithm. **[OPEN]**: $g_{\max}=q^{1+o(1)}$, and the asymptotic $(2+o(1))q\ln q$.

## 6. Designed constructions and their limits

The public proof finds each stage by a probabilistic matching argument. This section asks what a construction can do in which all stages are disjoint from the history *by design*.

### 6.1 A fully designed perfect difference set with exponent $2+\sqrt3$

*Data.* Distinct primes $q_1,q_2,\dots$ with primitive roots $g_j$; $b_j:=16q_j$; $B_1:=1$, $B_{j+1}:=b_jB_j$; $Q(a,b]:=\prod_{a<j\le b}q_j$. A set $\mathcal K$ of positive integers (*levels*) and a non-decreasing map $r:\mathcal K\to\mathbb{N}$ with $1\le r(k)<k$. $D_k:=\lfloor B_{r(k)+1}/8\rfloor$. Pairwise disjoint finite sets $P_k$ of primes, none of them equal to a $q_j$ with $j\le k$, and numbers $Y_k\ge\max P_k$. For a prime $p\ne q_j$ let $x_j(p)$ be the integer in $[q_j+1,2q_j-1]$ with $g_j^{x_j(p)}\equiv p\pmod{q_j}$, and

```math
\tau_k(p):=\sum_{r(k)<j\le k}x_j(p)\,B_j .
```

*Construction.* $A_{<k_0}:=\lbrace 1,2\rbrace $ for the least level $k_0$. For $k\in\mathcal K$ in increasing order, with $k^-$ the level before $k$ and $D_{k_0^-}:=1$:

```math
I_k:=\{d\in(D_{k^-},D_k]:d\notin\mathcal{D}(A_{<k})\},\qquad A_{\le k}:=A_{<k}\cup\{\tau_k(p_d),\ \tau_k(p_d)+d:\ d\in I_k\},
```

where $d\mapsto p_d$ is an injection $I_k\to P_k$ (this needs $\lvert P_k\rvert\ge\lvert I_k\rvert$). $A:=\bigcup_kA_{\le k}$.

So the high digits of a mark are discrete logarithms of a prime, and the low part is $0$ or the designated difference $d$. There is no search and no random choice. The only test against the history is “skip a difference that is already measured”.

**Theorem 6.1.** 
**[PROVED]** Assume for every level $k$:
- (C1) $Y_k^2<Q(r(k),k]$;
- (C2) for every level $k'$ with $r(k)<k'<k$: $Y_k\le Q(k',k]$ or $Y_kY_{k'}\le Q(r(k),k']$.

Then $A$ is a Sidon set, $[1,D_k]\subset\mathcal{D}(A_{\le k})$, and every element of level $k$ is less than $B_{k+1}/4$. If $D_k\to\infty$, then $A$ is a perfect difference set and $a_d<B_{k+1}/4$ for every $d\le D_k$.

*Proof.* 
An *element* is a label: a seed element ($1$ or $2$; level $0$, $r=0$) or a triple $(k,p,\varepsilon)$ with value $\tau_k(p)+\varepsilon d$, $p=p_d$, $\varepsilon\in\lbrace 0,1\rbrace $. For an element $s$ of level $k$ write $\xi_j(s):=x_j(p)$ if $r(k)<j\le k$ and $\xi_j(s):=0$ for all other $j$ (for seeds: all $j$).

*Fact 1.* For an element $s$ of level $k$ and $R\ge r(k)$: $s=\ell+\sum_{j>R}\xi_j(s)B_j$ with $0\le\ell<0.3\thinspace B_{R+1}$. Indeed $\ell=\varepsilon d+\sum_{r(k)<j\le\min(R,k)}x_j(p)B_j$, with $\varepsilon d\le D_k\le B_{R+1}/8$ and $(2q_j-1)B_j<B_{j+1}/8$, $B_{j+1}\ge32B_j$; so the sum is less than $\tfrac18B_{R+1}(1+\tfrac1{32}+\cdots)<0.13\thinspace B_{R+1}$. For seeds $\ell\le2<0.3\thinspace B_2$. In the same way an element of level $k$ is less than $0.13\thinspace B_{k+1}+B_k/8<B_{k+1}/4$.

*Fact 2.* Let $s_1+s_2=s_3+s_4$ and $R\ge r(\mathrm{level}(s_i))$ for all four. Then $\xi_j(s_1)+\xi_j(s_2)=\xi_j(s_3)+\xi_j(s_4)$ for every $j>R$. Indeed each side is $\ell+\sum_{j>R}c_jB_j$ with $0\le\ell<0.6\thinspace B_{R+1}$ and $0\le c_j\le4q_j-2<b_j$, and such a mixed-radix representation is unique.

*Fact 3.* For $j>R$ the value $\xi_j(s_1)+\xi_j(s_2)$ is in $\lbrace 0\rbrace $, in $[q_j+1,2q_j-1]$ or in $[2q_j+2,4q_j-2]$ if $0$, $1$ or $2$ of the two elements have $\xi_j\ne0$. These sets are disjoint.

We prove by induction on $K$: *if $s_1+s_2=s_3+s_4$ and all four elements have level $\le K$, then $\lbrace s_1,s_2\rbrace =\lbrace s_3,s_4\rbrace $ as multisets of labels.* With $s_2=s_4$ this includes that different labels have different values. For $K=0$ the seed $\lbrace 1,2\rbrace $ is Sidon. Let the largest level be $K\ge k_0$, attained by $s_1$, and $R:=r(K)$. Because $r$ is non-decreasing, Facts 2 and 3 apply with this $R$. By Fact 3 at $j=K$ an element of the right side, say $s_3$, has level $K$. By Fact 3 for $R<j\le K$, the elements $s_2$ and $s_4$ are active at the same positions $j\in(R,K]$. So either both have level $\le R$ (Case A), or both have the same level $k'\in(R,K]$ (Case B).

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

*Check.* Theorem and corollary are by a Claude agent. Referee: Astra (other family); verdict: “Theorem 9 and Corollary 10 stand” (the numbers of the source). The referee notes that the construction is for each fixed $c$ below the critical value; no single set at the critical value is given. Program: the referee enumerated the instance $q=(3,5,1000003,31)$, levels $(3,1)$ and $(4,2)$; `design_check_small.py` repeats it: $12$ and $960$ marks, $66$ and $460\thinspace 320$ distinct positive differences, checkpoints $6$ and $480$ measured, (C1) true, (C2) true by its second alternative. The asymptotic range of the corollary is far outside computation.

The exponent $2+\sqrt3=3.73$ is worse than the known $3$. The value of the theorem is the mechanism and the place where it stops:

**Proposition 6.3 (a decoupled low digit costs a cube).** 
**[PROVED]** Let a Sidon set contain the pairs $\lbrace t_d,t_d+d\rbrace $ for $m$ labels $d\in I$, where $I$ is a subset of an interval of $N+1$ integers, and suppose that all $t_d$ are congruent modulo some $W\ge1$. Let $h$ be the number of distinct values $t_d$. Then $h\ge m^2/(2N+m)$ and

```math
\max_dt_d-\min_dt_d\ \ge\ W\binom h2 .
```

For $m\ge\delta N$ and $W\ge N$ this is $\ge c(\delta)N^3$. If the $t_d$ are distinct, then $h=m$.

*Proof.* 
If $k_i$ labels have the same lower endpoint, the $\binom{k_i}2$ differences of their upper endpoints are in $[1,N]$, and all these differences are distinct for different lower endpoints (Sidon). So $\sum_i\binom{k_i}2\le N$ with $\sum_ik_i=m$, and convexity gives $h\ge m^2/(2N+m)$. The $h$ distinct values are congruent modulo $W$ and form a Sidon set. Divided by $W$ they are $h$ integers with $\binom h2$ distinct positive differences.
 ∎

In Theorem 6.1 the lower endpoints of level $k$ are distinct and are multiples of $B_{r(k)+1}\ge8D_k$. So the maximum of level $k$ is at least $8D_k\binom{\lvert I_k\rvert}2$: the class cannot go below the exponent $3$ on the levels with $\lvert I_k\rvert\ge\delta D_k$.

> **Note 3.** The source proposal stated this proposition with the bound $W((\lvert I\rvert-\sqrt{\lvert I\rvert}-1)^2-1)$ and the stage maximum $\ge(1-o(1))\delta^2N^3$, for all Sidon sets. **That statement is false.** Its proof uses that the lower endpoints $t_d$ are distinct, which is not a hypothesis. The referee (Astra) gave counterexamples: the offsets $1,3,9,27,81$ at one lower endpoint (lower span $0$), and a family with $2s$ labels in a shell and maximum $(3+o(1))Ns^2$ where the statement claims $(4-o(1))Ns^2$. Proposition 6.3 is the corrected weak form from the referee report; its proof is complete there in outline and is written out above. With distinct lower endpoints the original constant is correct. The false form is not used in this note.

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

*Check.* Proposition 6.4 is by Astra; check: writer (other family). Proposition 6.5 was found independently by Astra (with an injectivity hypothesis) and by a Claude agent (this form); Astra was the referee of the Claude form (verdict: correct, with the interval convention used above).

### 6.3 The row-shift scheme: a documented dead end

*The scheme* (Astra). $N$ is a power of two. The history $B$ is a finite Sidon set with $[1,N/2]\subset\mathcal{D}(B)$ and $X:=\max B$. $I:=[1,N]\setminus\mathcal{D}(B)$, $t:=\lvert I\rvert$. $q$ := the least prime $>2N$. $M:=(4q+1)\lceil N^{a}\rceil$, $Q:=qM$, $K:=\lceil N^{\kappa}\rceil$. For $d\in I$ let $u\in[0,q)$ be the representative of $-d/2$ modulo $q$. The *row* of $d$ has two base points with the low digits $x=u$ and $x=u+d$ (both in $[0,2q)$) and the common level $y=u^2\bmod q$; base value $x+My$. Row $d$ gets a shift $t_d\in[0,K)$, and its two points become $x+M(y+q\thinspace t_d)$. The block is translated by $P:=X+\max(X,L)+1$, where $L$ is its largest coordinate.

**Lemma 6.6.** 
**[PROVED]** (i) For every choice of the shifts the block is a Sidon set; the two points of row $d$ differ by $d$; two points of different rows differ by more than $N$.

(ii) For each $h\in\mathcal{D}(B)$ there is at most one ordered pair of base points with difference $\equiv h\pmod Q$. If its points are in different rows $i,j$, exactly one value $v$ of $t_j-t_i$ makes the difference of the shifted points equal to $h$. Let $G$ be the graph on the rows in which the weight of an edge $\lbrace i,j\rbrace $ is the number of distinct forbidden values $v$ with $\lvert v\rvert<K$. If the shifts avoid all forbidden values, then $B\cup(P+\mathrm{block})$ is a Sidon set that measures $[1,N]$.

(iii) If every non-empty induced subgraph of $G$ has a vertex of weighted degree $<K$ (“weighted degeneracy $<K$”), such shifts exist.

(iv) If (iii) holds at every dyadic stage of one history, the union is a PDS with $a_n\le C\thinspace n^{2+a+\kappa}$. For $(a,\kappa)=(0,\tfrac34)$ the exponent is $11/4$; for $(a,\kappa)=(\tfrac12,\tfrac38)$ it is $23/8$.

*Proof.* 
(i) A difference of two block points is $e+M(\Delta y+q\thinspace \Delta t)$ with $\lvert e\rvert<2q$. Modulo $M$ it gives $e$, because $4q<M$. Then the quotient gives $\Delta y$ modulo $q$. In $\mathbb{F}_q$ the vector $(e,\Delta y)=(e,2\bar ae+e^2)$ with $e\not\equiv0$ gives the abscissa $\bar a$, so the ordered pair of base points; $e\equiv0$ with $e\ne0$ does not occur, because the $2t$ residues $\pm d/2$ are distinct. So the base set is Sidon modulo $Q$ in the ordered sense, and every lift is Sidon. Two points have the same level only if they are in the same row; for different rows $\Delta y+q\Delta t\ne0$ and the difference is at least $M-2q>N$.

(ii) Uniqueness is (i). The value is $v=(h-(b_r-b_p))/Q$ for the base points $b_p,b_r$. If the shifts avoid all forbidden values, no difference between two rows is in $\mathcal{D}(B)$; a difference inside a row is a $d\notin\mathcal{D}(B)$. So $\mathcal{D}(\mathrm{block})\cap\mathcal{D}(B)=\emptyset$. Cross differences are larger than $X$ and $L$, and two equal cross differences give a common difference of $B$ and the block.

(iii) Remove a vertex of least weighted degree, again and again; give the shifts in the opposite order. The neighbours that have a shift already exclude fewer than $K$ values.

(iv) $L<QK+2q=O(N^{2+a+\kappa})$, and $X_j\le2X_{j-1}+2L_j+1$ keeps the exponent, because the exponent is larger than $1$.
 ∎

*Check.* The implication (iv) is by Astra. A Claude referee derived every step again and looked for gaps; it found none (other family).

**The hypothesis is false or predicted false.** **[COMPUTED]** The Claude referee wrote an independent program (`shift.c`). It reproduces every number that Astra published (degeneracies $4,8,18,34,72,159$ and $1,1,2,2,3,3$ for $N=64,\dots,2048$; final sets with $3747$ marks, maximum $7\thinspace 062\thinspace 656\thinspace 286$, and $3929$ marks, maximum $28\thinspace 394\thinspace 425\thinspace 984$). After each stage up to $N=2^{19}$ in the modified scheme (up to $N=16384$ in the original scheme) all $\binom n2$ differences were enumerated and tested for repetitions ($5.4\cdot10^{11}$ differences at $N=2^{19}$). Start $\lbrace 1\rbrace $.

*Original scheme* ($a=0$, $K=\lceil N^{3/4}\rceil$):

| $N$ | $K$ | rows $t$ | marks | degeneracy | shifts used | $W/t$ |
|---|---|---|---|---|---|---|
| 1024 | 182 | 462 | 1833 | 72 | 27 | 44.4 |
| 2048 | 305 | 957 | 3747 | 159 | 45 | 94.5 |
| 4096 | 512 | 1855 | 7457 | 338 | 74 | 192.0 |
| 8192 | 862 | 3863 | 15183 | 726 | 132 | 397.4 |
| 16384 | 1449 | 7737 | 30657 | **1548** | 239 | 828.6 |
| 32768 | 2436 | 15518 | 61693 | 3227 | 426 | 1696.0 |
| 65536 | 4096 | 31502 | 124697 | 6725 | 803 | 3486.8 |

At $N=16384$ the degeneracy $1548$ is larger than $K=1449$: the certificate for $11/4$ fails. (A legal assignment exists there; the greedy rule uses $239$ shifts. The scheme is alive at that $N$; the certificate is not.)

*Modified scheme* ($a=\tfrac12$, $K=\lceil N^{3/8}\rceil$); $W$ is the total edge weight, and $W/t$ is a rigorous lower bound for the degeneracy:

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

“hits/model” is the number of old differences that match two points of different rows, divided by the value $\binom{n_{\mathrm{old}}}2\thinspace n(n-1)/Q$ of the uniform model ($n=2t$). The stage $N=2^{20}$ has graph statistics only (no enumeration of all differences).

Reading. The degeneracy follows $0.09\sqrt N$, not a logarithm and not $N^{3/8}$ (sum of squared log-residuals $0.42$ for $c\sqrt N$, $2.03$ for $cN^{3/8}$, $18.7$ for $c\log N$, over $15$ stages). The ratio degeneracy$/K$ grows by a factor $1.09$ to $1.13$ per stage. By extrapolation the certificate for $23/8$ fails near $N\approx2^{26}$ to $2^{27}$; the rigorous bound $W/t$ alone gives the failure for $N\ge2^{32.4}$ if $W/t\approx0.0604\sqrt N$ persists. **[HEURISTIC]** These are extrapolations. The certificate was not observed to fail in the modified scheme. The residues of the old differences modulo $M$ are uniform: a histogram with $64$ bins is within $0.9994$ to $1.0008$ of uniform at $N=2^{17}$ (all $8.2\cdot10^9$ differences).

**Why: the cubic balance.** Let $\nu(e)$ be the number of ordered pairs of base points in different rows with low-digit difference $e$; $\sum_e\nu(e)=n(n-2)$. Write $h=e(h)+M\thinspace m(h)$ with $-M/2<e(h)\le M/2$. For $\lambda\in\mathbb{F}_q^*$ let $C_\lambda$ be the block with the levels $y=\lambda x^2\bmod q$ (Lemma 6.6 holds for every $\lambda$).

**Proposition 6.7.** 
**[PROVED]** (i) For every $h$ with $q\nmid m(h)$, the number of $\lambda\in\mathbb{F}_q^*$ for which $h$ is congruent modulo $Q$ to a difference of two base points of $C_\lambda$ in different rows is $\nu(e(h))$. For $q\mid m(h)$ it is $0$. So the mean over $\lambda$ of the number of such “hits” is $(q-1)^{-1}\sum_{h\in\mathcal{D}(B),\thinspace q\nmid m(h)}\nu(e(h))$.

(ii) For every $\lambda$: $W\ge(\text{number of hits with }\lvert v\rvert<K)/8$, and the weighted degeneracy is at least $W/t$.

(iii) Every hit with $h\le Q(K-1)-Mq$ has $\lvert v\rvert<K$.

*Proof.* 
(i) Let $(p,r)$ be an ordered pair in different rows with low-digit difference $e(h)$. Then $x_r^2\not\equiv x_p^2$, so exactly one $\lambda\ne0$ solves $\lambda(x_r^2-x_p^2)\equiv m(h)$ if $q\nmid m(h)$, and none if $q\mid m(h)$. For a fixed $\lambda$ at most one pair matches $h$. (ii) Two rows have at most $8$ ordered pairs of points, so one value $v$ on an edge comes from at most $8$ hits. A graph in which every induced subgraph has a vertex of weighted degree $\le k$ has total weight $\le kt$. (iii) $v=(m-\Delta y)/q$ with $\lvert\Delta y\rvert<q$.
 ∎

**Hypothesis 6.8 (uniform residues; measured, not proved).** 
$\sum_{h\in\mathcal{D}(B),\ h\le QK/2,\ q\nmid m(h)}\nu(e(h))\ \ge\ c_1\lvert\mathcal{D}(B)\rvert\thinspace n^2/M$.

**Corollary 6.9.** 
**[PROVED]** (conditional) Assume Hypothesis 6.8, $\lvert B\rvert\ge c_2N$ and $t\ge\delta N$, and let $\lambda$ have at least the mean number of hits. Then the weighted degeneracy is at least $c_3N^2/M$. So “degeneracy $<K$” needs $KM\ge c_3N^2$, and the height $qMK$ that the certificate guarantees is at least $2c_3N^3$, for every $a\in[0,1]$.

*Proof.* 
$W/t\ge c_1\lvert\mathcal{D}(B)\rvert n^2/(8(q-1)Mt)$ with $\lvert\mathcal{D}(B)\rvert\ge c_2^2N^2/3$, $n=2t$, $q<4N$.
 ∎

*Check.* Proposition 6.7 and the corollary are by the Claude referee. Check: writer (same family). Astra, in its next round, proved a statement of the same content with its own count (a lower bound for the palette under a lower bound for the decoded hits) and found agreement of the uniform model with its own data to $1\thinspace \%$ (other family, independent derivation). Measured: $W/t\approx0.055\thinspace N^{1-a}$ for $a=0,\tfrac14,\tfrac12,\tfrac34$, so $qM\cdot W/t\approx0.9N^3$ for all four $a$.

**Verdict.** The certificate can only give the cubic bound again. The scheme itself could gain by an assignment with fewer shifts than the degree; the greedy rule uses about $\Delta/\ln\Delta$ shifts ($\Delta=2W/t$), which is a logarithm, and the known theorem $n^3/\log n$ has that logarithm already **[HEURISTIC]**. A real gain needs a history whose differences are rarer than uniform, by a power, in the windows modulo $M$. The scans of the referee ($2000$ random multipliers, $2000$ dilations $\lambda$, multipliers related to earlier stages, at five sizes) found no multiplier below $0.93$ of the uniform count for $N\ge4096$, and found counts up to $76$ times the model for multiples of an earlier multiplier **[COMPUTED]**. Astra also showed that Hypothesis 6.8 is not a theorem for all histories: two consecutive stages on one common modular parabola have no hit at all. No construction keeps such coherence over many stages.

## 7. What does not transfer

### 7.1 The mechanism of the power improvement in the Heilbronn triangle problem

A recent manuscript of OpenAI (“A power improvement in the Heilbronn triangle lower bound”, in the public collection `openai/math`) gets a power by an algebraic certificate for generic triples: labels in a field extension make a determinant visibly non-zero, and the rare triples with repeated labels are deleted. A Claude agent read it and asked if the mechanism gives a certificate for “no repeated difference”. Its answer is no, for three reasons. **These three lemmas are not refereed.** The writer of this note checked the three short proofs; no independent pass was made, and the manuscript itself was not verified by us.

**Lemma 7.1 (N1: label certificates are tight for linear equations).** 
**[PROVED]** (not refereed) Let $\varphi$ map $\ell$ labels to $\mathbb{Z}/h$ such that $\varphi(\xi_1)-\varphi(\xi_2)\ne\varphi(\xi_3)-\varphi(\xi_4)$ whenever the labels do not pair up. Then $\varphi$ is injective with a Sidon image, so $\ell(\ell-1)\le h-1$.

So the labels cannot be many more than $\sqrt h$. In the Heilbronn argument the number of labels can be much larger than the cost of the certificate; here that is impossible. (The $\ell(\ell-1)$ non-zero differences of the image are distinct residues.)

**Lemma 7.2 (N2: addition does not mix digits).** 
**[PROVED]** (not refereed) If integers are written in a base $b$ with all digits below $b/4$, then $x_1+x_2=x_3+x_4$ holds if and only if it holds digit by digit.

So a digit code certifies the Sidon property only if the digit vectors are a Sidon set in the digit group. A determinant has degree $3$, and its digits are convolutions of the digits of its entries; a sum has no such structure.

**Lemma 7.3 (N3: energy positivity).** 
**[PROVED]** (not refereed) Let $U,V\subset\mathbb{Z}/m$. The number of $(u,u',v,v')\in U^2\times V^2$ with $u-u'=v-v'$ is $\frac1m\sum_\chi\lvert\widehat{1_U}(\chi)\rvert^2\lvert\widehat{1_V}(\chi)\rvert^2\ge\lvert U\rvert^2\lvert V\rvert^2/m$. The solutions with $u=u'$, $v=v'$ number $\lvert U\rvert\lvert V\rvert$. So for $m\le\lvert U\rvert\lvert V\rvert/2$ at least half of the random number $\lvert U\rvert^2\lvert V\rvert^2/m$ of coincidences are non-trivial.

With $\lvert U\rvert,\lvert V\rvert\asymp N$ (new block and old set modulo $m$): a congruence condition modulo $m\le cN^2$ leaves the number of coincidences at the random level. This agrees with Propositions 6.4 and 6.5, at the level of counts and without their hypotheses.

A further difference: in the Heilbronn problem the bad event is a small determinant (a thick condition) and a deleted point costs nothing. Here the bad event is an exact equality, the designated differences must be exact, and a deleted row must still be served.

### 7.2 Pilatte's Sidon basis of order three

Pilatte [Pil] built a Sidon set that is an asymptotic basis of order $3$. Its elements $n_f$ are indexed by irreducible polynomials $f$ over a finite field; the digits are discrete logarithms of $f$ modulo fixed irreducibles, with separator digits between them.

**Proposition 7.4.** 
**[PROVED]** (not reproduced) (i) The set misses a whole residue class of differences: no difference is $\equiv(q-1)(p-1)/2\pmod{(q-1)p}$, for the radices $q-1$ and $p$ of the first two digits. (ii) The number of ordered pairs with $0<n_f-n_g\le N$, at all heights together, is at most $N^{0.70+o(1)}$.

So the set has too few close pairs: at most $N^{0.70+o(1)}$ of the distances up to $N$ occur at all. It cannot be the backbone of a PDS. Statement and proof are by Astra. Check: a Claude referee compared the description with the paper and derived both proofs again (other family).

### 7.3 Cilleruelo's sequence

**Proposition 7.5.** 
**[PROVED]** (not reproduced) Let $0<c<1/2$ and let $\mathcal A_{q,c}$ be the sequence of Cilleruelo [Cil] (Sidon for $c=(3-\sqrt5)/2$; a subset of half of each level is Sidon for $c=\sqrt2-1$). (i) Its levels are far blocks: each level is beyond the span of all earlier levels. (ii) Two elements $a>a'$ with $a$ in level $k$ differ by more than $2^{(1-c)k^2}$, which is more than $a^{1/2}$ for large $a$. (iii) The number of pairs with difference $\le N$ is at most $C_cN^{2c}=o(N)$.

So a block-built Sidon sequence with density exponent above $1/3$ exists by design, but it has a vanishing proportion of the small differences and cannot be cut into blocks that cover their shells. By a Claude agent. Referee: Astra (other family); verdict: correct, with two qualifications (finitely many primes equal to an active $q_j$ must be removed; the gap bound is in terms of the larger element of the pair).

### 7.4 Self-similar sets

**Proposition 7.6.** 
**[PROVED]** Let $b\ge2$ and $t$ be integers and $A$ a PDS with $bA+t\subset A$. Then $A\setminus(bA+t)$ has at most $b-1$ elements, and $A(x)=O(\log x)$. So $a_n$ has no polynomial bound.

*Proof.* 
Every positive multiple $bn$ of $b$ is a difference of two elements of $bA+t$ (the image of the pair of $n$). By uniqueness, two elements of $A$ in the same residue class modulo $b$ are both in $bA+t$. So every residue class other than that of $t$ has at most one element of $A$, and the class of $t$ has no element outside the image. The recurrence $A(x)\le A(x/b)+b-1$ gives $A(x)=O(\log x)$. A polynomial bound $a_n\le Cn^c$ needs $\binom{A(CN^c)}2\ge N$.
 ∎

**[PROVED]** (not reproduced) More generally, if the base-$b$ representations of a Sidon set form a language of a deterministic automaton with $w$ states, the set has at most $1+(b-1)wL$ elements with $L$ digits: two prefixes of the same length in the same state cannot have two common accepted suffixes. By Theorem 3.1 a checkpoint needs $\gg N^{3/5}$ marks, so a fixed automaton cannot give a polynomial envelope. Both statements are by Astra. Check: a Claude referee (other family). The scope is a fixed base and a bounded number of states; a construction whose alphabet grows with the stage is not excluded.

## 8. Reported, not yet refereed

**The items of this section have no independent check.** They are reports of Astra from the last two rounds of the exchange. No proof is given here, and no statement of this section is used in the other sections.

**A template tower with repair.** Reported: let the checkpoints be $s_{j+1}=\lceil s_j^{\lambda}\rceil$. At each checkpoint take a selective block with a random multiplier of size $s^{1+\beta}$, delete one row for each collision with the history, and repair the at most $O(q^2s^{-\beta})$ holes ($q$ is the previous checkpoint) by pairs at independent random centers below $s^{2+\delta}$; each round of repair replaces the number $u$ of holes by $O(u^2s^{-\delta})$. For $\lambda=6/5$ and $\beta=\delta=9/10$ this is said to give, without any hypothesis, one PDS with checkpoint exponent $2.9$ (that is $R(s_j)\ll s_j^{2.9}$) and exponent $3.48$ for all distances. The exponent for all distances is worse than the known $3$; the new part would be the two bounds together. The count is said to approach $3$ from above and not to reach quadratic checkpoints.

**Flexible clusters and shared witness pairs.** Reported: for every $2\le m\le N^{2/3}$ the interval $[1,N]$ is measured by disjoint Sidon shapes with $O(m)$ marks each and $\Theta(N/\sqrt m)$ marks in total, which can be translated independently; a lower bound $M\gg N/m^{2/3}$ for the total number $M$ of marks, from a version of Theorem 3.1 for components. And an obstruction: a group of $M$ marks that supplies $E$ pairs with difference in $(N,2N]$ has $E\le(\lceil2N/r\rceil+1)(M+2h(r))$, where $h(r)$ is its number of internal differences up to $r$. So groups with $o(N)$ marks that cover a positive proportion of their shells must each use about $r$ of the differences up to $r$, at every $r\le N$; in a Sidon set a difference is one pair of marks, so disjoint groups cannot all do this (“shared witness pairs”). The report concludes that sublinear disjoint groups cannot serve every dyadic shell; one group that serves many shells is outside the hypotheses.

**The palette threshold and a conditional second proof of $n^3/\log n$.** Reported: in the row-shift scheme with $m=nD/2$ constraints and independent uniform cyclic forbidden values, the expected number of legal assignments with $K$ shifts is $K^n(1-1/K)^m$, so no assignment exists with high probability for $K\le(1-\varepsilon)D/(2\log D)$; for random endpoints the threshold is said to be exact in an iterated limit. And a deterministic lemma: if the candidate graph of the actual constraints has maximum degree $\le d$, bounded common neighbourhoods and an exceptional part of bounded degeneracy, a theorem of Anderson, Bernshteyn and Dhawan [ABD] gives an assignment with $O(d/\log d)$ shifts. With $K\approx\sqrt N/\log N$ and $M\approx N^{3/2}$ this would be a second proof of $a_n\ll n^3/\log n$ that uses a published colouring theorem. The three hypotheses were measured on four stages and are not proved for an infinite history.

*Also left out of the refereed part:* a one-stage lemma without the condition $N\ge\max B$ (cost about $8NX+32N^2$), a two-scale lower bound for close checkpoints, counts for the random set of Remark 3.5, and a sparse repair lemma. They have proofs in the source reports and no independent check.

## 9. Open questions

The list of the internal assessment had nine questions. This is the list after the work above.

1. **The exponent.** $2\le\alpha\le3$. Not changed by anything here.
2. **Capacity at $2s$ marks.** Is $T(s)/s$ bounded? Is $T(s)=5s-2$ for all $s\ge4$? Known now: $T(3..6)=12,18,23,28$ without a span cap; $T(s)\le(4.87+o(1))s^{7/5}$; bounded ratio below $2s$ marks. For $Ks$ marks, $K>2$: does $T_{Ks}(s)/s$ grow with $s$? (Known: $\ll s^{2/3}$.) The first question of the old list (“power or logarithm”) is still open at exactly $2s$ marks.
3. **$L_N$ and $m_N$.** Settled: $L_N\ge N^{1+\delta}$ with $\delta=1/5$. Open: is $L_N=N^{2-o(1)}$? What is the exponent of $m_N$ in $[3/5,2/3]$? By Proposition 3.4 a proof of more than $3/5$ must use more than two-point correlations. Open: $\beta\in[6/5,2]$; is $\liminf R(N)/N^2=0$ for some PDS?
4. **Exponent $3$ with quadratic checkpoints (sorted selective block).** Are there constants $c_1,c_2$ such that for every $N$ and $I\subseteq[1,N]$ there are integers $x_d\in[0,c_1N)$ and levels $y_d\in[0,c_2d]$, $d\in I$, such that the points $(x_d,y_d)$, $(x_d+d,y_d)$ have distinct difference vectors and no difference vector $(t,0)$ with $0<t\le N$, $t\notin I$? This would give $a_n\le Cn^3$ for all $n$ together with $R(N_j)\le CN_j^2$. The checkpoint question of the old list is settled (Theorem 2.3).
5. **The lower side without the logarithm.** Is there $c_0>0$ with $a_n\ge c_0n^2$ for infinitely many $n$, for every PDS? The internal assessment called the logarithm “final for the spacing method”; the outside referee showed that this is not a theorem (no set with the two hypotheses of the method is known).
6. **An architecture that is not own-shell.** Is there a PDS with $a_n\le Cn^c$, $c<3$, and $A(R(N))\le N^{1-\delta}$ for infinitely many $N$? By Section 4 a block with at most $2s$ marks cannot measure more than $[s,O(s^{7/5}))$.
7. **Converse of Proposition 5.5.** Not a theorem for the counting function alone. A correct form needs a hypothesis on the differences of each block (the block contains the missing part of its shell, and its differences avoid the history).
8. **Is the liminf density forced?** Does $a_n\le Cn^c$ for all $n$ imply $A(x)\ge x^{1/c-o(1)}$ for all $x$? Known now: exponent $3/(5c)$ for all $x$ (before: $1/(2c)$).
9. **Perfect chains.** Is there, for every $s$, a permutation of $\lbrace s,\dots,2s-1\rbrace $ with all sums of consecutive terms distinct? (Computed for $s\le16$ and $s=18,20,21,22$ in the internal assessment.) Not changed.
10. **Largest gap of Singer sets.** Settled: $g_{\max}<2v\sqrt q/(q+1)+1$. Open: $g_{\max}=q^{1+o(1)}$; the constant in $g_{\max}\approx2q\ln q$.
11. **Non-uniform histories.** Is there a family of histories and multipliers for which the weighted count of Hypothesis 6.8 is smaller than the uniform value by a factor $N^{-\delta}$ at every stage? A positive answer would give $\alpha<3$ by the row-shift scheme. The data and the barriers of Section 6.2 give no support for it.

## 10. Programs

Directory `notes/programs/`; recorded outputs in `notes/programs/outputs/`. Python 3 without packages; C with `cc -O3`.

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

## References

- **[ABD]** J. Anderson, A. Bernshteyn, A. Dhawan, Coloring graphs with forbidden bipartite subgraphs, arXiv:2107.05595. (Cited in Section 8 only; not read by us for this note.)
- **[AKS]** M. Ajtai, J. Komlós, E. Szemerédi, A dense infinite Sidon sequence, *European J. Combin.* 2 (1981), 1–11.
- **[Cil]** J. Cilleruelo, Infinite Sidon sequences, *Adv. Math.* 255 (2014), 474–486; arXiv:1209.0326.
- **[CN]** J. Cilleruelo, M. B. Nathanson, Perfect difference sets constructed from Sidon sets, *Combinatorica* 28(4) (2008), 401–414; arXiv:math/0609244.
- **[Er80]** P. Erdős, A survey of problems in combinatorial number theory, *Ann. Discrete Math.* 6 (1980), 89–115.
- **[Forum]** Forum page of Erdős problem 1194, <https://www.erdosproblems.com/1194>.
- **[Hall]** M. Hall, Jr., Cyclic projective planes, *Duke Math. J.* 14 (1947), 1079–1090.
- **[HR]** H. Halberstam, K. F. Roth, *Sequences*, Springer, 1983, Chapter II (the theorem of Erdős on $\liminf A(x)\sqrt{\log x}/\sqrt x$ for infinite Sidon sets; quoted, not opened again).
- **[LB]** GitHub user `lechmazur`, repository `lechmazur/erdos_1194`, <https://github.com/lechmazur/erdos_1194>: a Lean 4 proof of the lower bound.
- **[Lev]** V. F. Lev, Reconstructing integer sets from their representation functions, *Electron. J. Combin.* 11(1) (2004), #R78.
- **[Lin]** B. Lindström, An inequality for $B_2$-sequences, *J. Combin. Theory* 6 (1969), 211–212.
- **[Pil]** C. Pilatte, A solution to the Erdős–Sárközy–Sós problem on asymptotic Sidon bases of order 3, arXiv:2303.09659.
- **[Ruz98]** I. Z. Ruzsa, An infinite Sidon sequence, *J. Number Theory* 68 (1998), 63–71.
- **[Sin]** J. Singer, A theorem in finite projective geometry and some applications to number theory, *Trans. Amer. Math. Soc.* 43 (1938), 377–385.
