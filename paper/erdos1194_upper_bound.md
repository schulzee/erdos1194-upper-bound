# A perfect difference set with a_n ≤ C·n³/log n

Draft of 2026-11-29. Credit: GitHub user `schulzee`; written by AI agents (Claude, Anthropic), see the
README. **Not peer reviewed by a human.** Provenance and the list of edits: end of the file.
Status words. **proved** = complete proof in this file (checked by AI referees only, §8). **cited** = taken
from the literature. **tested** = computation (§9). Novelty is not stated as a fact: a literature search
of 2026-11-29 found no prior work (§8, item 5).

## 0. Statement

Conventions. ℕ = {1, 2, 3, …}. log = natural logarithm. For a set X ⊂ ℤ: 𝒟(X) := {x − x′ : x, x′ ∈ X, x ≠ x′}
(a symmetric set, 0 ∉ 𝒟(X)).
Notation used throughout (to avoid collisions): 𝒟(X) is the difference set; D, D₀, D\* are numbers (the
degree parameter of Theorem DP, N^θ, and the threshold of Theorem DP). A, B are always the sets of the
construction, except inside the quotation of Theorem DP in §1, where A, B are the parts of the bipartite
hypergraph in the notation of the cited paper; in §5 these parts are called X and Y. n = |I| in §3–§6;
the index of a_n is called m in §7. K = N^{1.2} is the bound in (Cod_K); K₀ is the codegree of Φ₀
(Lemma 3(f)); Λ₈, Λ₉ are absolute constants (§6).
A set A ⊂ ℕ (so 0 ∉ A) is a **perfect difference set** if for every integer n ≥ 1 there is exactly one
pair (a, b) ∈ A × A with a − b = n. For such A and n ≥ 1, **a_n** denotes the larger element a of that
pair. (a_n is not the n-th element of A. Equivalently: every non-zero integer is a − b for exactly one
ordered pair; this is the predicate `IsPerfectDifferenceSetInt` of the file
`FormalConjectures/ErdosProblems/1194.lean` of google-deepmind/formal-conjectures.)

**Theorem 1 (proved, using the cited Theorem DP).** There are a perfect difference set A ⊂ ℕ and a
constant C such that a_n ≤ C·n³/log n for every n ≥ 2. In particular a_n = o(n³).

The only external result is Theorem DP (§1), which is Theorem 1.16 of Delcourt and Postle. Everything
else is proved here. Context: the greedy construction gives a_n ≪ n³ ([Lev] states that the elements
added at step n are O(n³)); [CN, §4.1, Problem 1] asks whether t_n := a_n − n can be o(n³). A lower bound
a_n ≫ n²/log n for infinitely many n, for every perfect difference set, is reported on the forum page of
Erdős problem 1194 (erdosproblems.com/1194, comments of April–May 2026); **reported there, not checked by
us**, and not used. The constant C of Theorem 1 is not computed and is astronomically large.

What Theorem 1 is not. It is not a solution of Erdős problem 1194: the gap between n²/log n (infinitely
often, every perfect difference set) and n³/log n (all n, one set) remains. The gain over the greedy bound
is one logarithm; the exponent 3 is not improved. The set is not a density record: by (R1) and (R4) of §7
it has O((x·log x)^{1/3}) elements below x, which is not more than the set of [Pol] and less than the
x^{√2−1+o(1)} of [CN].

Earlier work (see also §8, item 5). Perfect difference sets with cubic growth: [PVE] (the k-th element
lies in [C(k−1)³, Ck³)) and [Lev]. The model of the proof is [AKS]: an infinite Sidon sequence with
counting function > (n·log n)^{1/3}/1000, built from random blocks at dyadic scales, with a logarithmic
gain over the greedy construction. **The closest earlier idea is [Pol]**: Pollington (1986, Theorem 2)
adapted the construction of [AKS] to perfect difference sets ("B₂-bases") and obtained the counting
function A(n) > (n·log n)^{1/3}/10³. In [Pol] the missing differences are inserted one at a time, at rare
steps; the counting function is controlled, and no bound for a_n is stated. The present text covers all
n ≤ 2N in the stage of scale N, and takes the logarithmic gain from Theorem DP in place of the
independent-set lemma of [AKS]. [CN], [Fang], [CF] construct perfect difference sets with a large counting
function from Sidon sets; they contain no bound for a_n better than n³ ([CN] say that their method
"gives a very poor upper bound" for t_n).

Structure. §1: the cited theorem, its exact statement, its implicit assumptions, what we checked.
§2: far blocks (Lemma 1) and the Stage Lemma (statement). §3: the conflict system of one stage.
§4: random thinning. §5: application of Theorem DP: (S1)–(S3). §6: the invariant: (S4).
§7: proof of Theorem 1 from the Stage Lemma. §8: what is not verified by us. §9: numerical tests.

## 1. The cited theorem

**Reference.** M. Delcourt, L. Postle, *Finding an almost perfect matching in a hypergraph avoiding
forbidden submatchings*, J. London Math. Soc. 114(2) (2026), e70660, DOI 10.1112/jlms.70660;
arXiv:2204.08981v4 (24 Aug 2026). We quote **Theorem 1.16 of arXiv version v4** (p. 7), which is the
revised version "edited according to referee suggestions"; we did not see the journal PDF, so the
theorem number in the journal is not confirmed. **Version warning:** arXiv v1 (2022) forbids conflicts
of size two and does not cover our use; the statement below is that of v2–v4 (v2, v3 give a different
number of disjoint matchings in the last clause, which we do not use).

**Definitions of the paper** (Definitions 1.6, 1.10, 1.14, 1.15 and p. 3 there). A hypergraph is
*r-bounded* if every edge has at most r vertices; multi-hypergraph: repeated edges allowed. The *degree*
of a vertex is the number of edges containing it; the *codegree* of two distinct vertices is the number
of edges containing both. G = (A, B) is *bipartite with parts A and B* if V(G) = A ∪ B and every edge of G
contains exactly one vertex of A. A matching of G (a set of pairwise disjoint edges) is *A-perfect* if
every vertex of A lies in an edge of the matching. A *configuration hypergraph* H of G is a hypergraph
with V(H) = E(G) whose edge set is a set of matchings of G of size at least two; a matching of G is
*H-avoiding* if it contains no edge of H as a subset. Δ_i(H) := the maximum over v ∈ V(H) of the number
of edges of H of size i that contain v. Δ_{k,ℓ}(H) := the maximum over ℓ-subsets S of V(H) of the number
of edges of H of size k that contain S. The *common 2-degree* of distinct u, v ∈ V(H) is
#{w ∈ V(H) : {u, w}, {v, w} ∈ E(H)}; the maximum common 2-degree is the maximum over all pairs of distinct
vertices of H. For v ∈ V(G) and e ∈ E(G) with v ∉ e, the *2-codegree* of v and e is the number of edges
of H of size 2 that contain e and an edge of G incident with v; the maximum 2-codegree of G with H is
the maximum over all such (v, e).

**Theorem DP (cited; Delcourt–Postle, Theorem 1.16 of arXiv v4; full statement).** *For all integers
r, g ≥ 2 and real β ∈ (0, 1), there exist an integer D_β ≥ 0 and real α > 0 such that the following holds
for all D ≥ D_β: Let G = (A, B) be a bipartite r-bounded (multi)-hypergraph with codegrees at most D^{1−β}
such that every vertex in A has degree at least (1 + D^{−α})D and every vertex in B has degree at most
D. Let H be a g-bounded configuration hypergraph of G with Δ_i(H) ≤ α·D^{i−1}·log D for all 2 ≤ i ≤ g and
Δ_{k,ℓ}(H) ≤ D^{k−ℓ−β} for all 2 ≤ ℓ < k ≤ g. If the maximum 2-codegree of G with H and the maximum common
2-degree of H are both at most D^{1−β}, then there exists an H-avoiding A-perfect matching of G and
indeed even a set of D disjoint H-avoiding A-perfect matchings of G.*

We use only the first conclusion (one matching), with r = 2, g = 4, β = 1/2. For these values α and
D_{1/2} are absolute constants; we write **α** and **D\*** := D_{1/2}, and assume α ≤ 1 (a smaller α is
allowed in the hypotheses we must verify, so this is no restriction: all our verifications are for the
α of the theorem).

**Implicit assumptions of the theorem** (listed by the AI referee who read the cited paper); §5 verifies each one:
(H1) G is finite; (H2) D is taken as an integer; (H3) H is a set system (no repeated edges), every edge
is a matching of G of size ≥ 2, H is g-bounded; (H4) no edge of H contains another (assumed in the
proof without loss of generality); (H5) the common 2-degree bound is for ALL pairs of distinct
vertices of H, including two edges of G that intersect; (H6) the 2-codegree bound is for all v ∈ V(G),
also v ∈ B; (H7) no regularity is assumed: A-degrees only from below, B-degrees only from above;
(H8) the same α in the degree gap and in the bound for Δ_i(H).

**What we checked in the cited paper, and what not:** §8.

## 2. Far blocks and the Stage Lemma

**Definitions.** A finite set X ⊂ ℤ is *Sidon* if x₁ + x₄ = x₂ + x₃ with x_i ∈ X implies {x₁, x₄} = {x₂, x₃}
as multisets; equivalently x₁ − x₂ = x₃ − x₄ with x₁ ≠ x₂ implies (x₁, x₂) = (x₃, x₄). For u ∈ ℤ:

  r_X(u) := #{(x₁, x₂, x₃, x₄) ∈ X⁴ : x₁ ≠ x₂, x₃ ≠ x₄, (x₁ − x₂) − (x₃ − x₄) = u}.

r_X(u) is non-decreasing in X (for any finite sets X ⊂ X′, Sidon or not). If X is Sidon,
r_X(u) = |𝒟(X) ∩ (𝒟(X) + u)|. **(Cod_K)**: r_X(u) ≤ K for all integers u ≠ 0. The empty set has r ≡ 0.

**Lemma 1 (far block; proved).** Let A ⊂ ℤ_{≥0} be a finite non-empty Sidon set, M := max A, let P ≥ 1 and
B ⊂ [0, P) be a Sidon set of integers with 𝒟(B) ∩ 𝒟(A) = ∅, and let L ≥ M + max(P, M) + 1. Put
A′ := A ∪ (L + B). Then (a) A′ is Sidon and A ∩ (L + B) = ∅; (b) 𝒟(A′) ∩ ℕ is the disjoint union of
𝒟(A) ∩ ℕ, 𝒟(B) ∩ ℕ and X := {b − a : b ∈ L + B, a ∈ A}, and every element of X is > max(P − 1, M);
(c) max A′ ≤ L + P − 1.
*Proof.* Elements of L + B are ≥ L > M: so A ∩ (L + B) = ∅ and (c). For b ∈ L + B, a ∈ A:
b − a ≥ L − M ≥ max(P, M) + 1. Elements of 𝒟(A) have absolute value ≤ M, elements of 𝒟(L + B) = 𝒟(B) have
absolute value ≤ P − 1. Let x₁ − x₂ = x₃ − x₄ with x_i ∈ A′, x₁ ≠ x₂; taking negatives if necessary,
x₁ > x₂ and x₃ > x₄. A pair (x, x′), x > x′, is *old* (both in A), *new* (both in L + B) or *cross*
(x ∈ L + B, x′ ∈ A). Both old or both new: equal pairs, by the Sidon property of A, resp. B. One old, one
new: the common value is in 𝒟(A) ∩ 𝒟(B) = ∅. One cross, one not: the cross difference is
> max(P − 1, M), the other is ≤ max(P − 1, M). Both cross: x₁ − x₃ = x₂ − x₄ with x₁, x₃ ∈ L + B and
x₂, x₄ ∈ A; if x₁ ≠ x₃ this value is in 𝒟(B) ∩ 𝒟(A) = ∅; so x₁ = x₃, x₂ = x₄. This gives (a) and (b). ∎
(Checked by an AI referee and on 13 560 random instances; that program is not in this repository.)

**Constants.** θ := 1/60. α, D\* as in §1. C₁ := 2·10¹⁰/(α·θ). N\* is a sufficiently large absolute
constant: every inequality in §3–§6 between explicit functions of N (for example |Φ₀| ≤ 4.1·N²,
W ≥ 0.99·P, the bounds "≤ N^{−1/2}", "≤ 40·N^{2.2}", "≤ N^{−0.7}", "≤ N^{−1.9}", "≤ N^{−0.8}" of Lemma 4, every
"µ_j ≤ 1" of Lemma 5, D ≥ D₀/5 in §5) is asserted for N ≥ N\* only, also where "for N ≥ N\*" is not
repeated; each holds for all large N, and there are finitely many of them.

**Stage Lemma (proved in §3–§6, using Theorem DP).** For every integer N ≥ N\* the following holds. Let
- P be an integer with C₁·N³/log N ≤ P ≤ N⁴;
- A ⊂ [0, P) be a finite Sidon set of integers (A = ∅ allowed) with |A| ≤ 2N and (Cod_K) for K := N^{1.2};
- I ⊂ [1, 2N] ∖ 𝒟(A) be a set of integers;
- L be an integer: L = 0 if A = ∅, and max A + max(P, max A) + 1 ≤ L ≤ 3P otherwise.

Then there is a set B ⊂ [0, P) of integers with
(S1) B is Sidon and |B| = 2|I|;
(S2) 𝒟(B) ∩ [1, 2N] = I;
(S3) 𝒟(B) ∩ 𝒟(A) = ∅;
(S4) r_{A ∪ (L+B)}(u) ≤ r_A(u) + N^{1.15} for all integers u ≠ 0.

(An earlier internal write-up stated this lemma with θ = 1/20, K = N^{3/2} and the increment N^{7/5};
the proof below is the same with θ = 1/60. P need not be odd here.)

## 3. The conflict system of one stage (deterministic; proved)

Fix N ≥ N\*, P, A, I, L as in the Stage Lemma. If I = ∅ take B = ∅; (S1)–(S4) are trivial. Assume
n := |I| ≥ 1 from now on; n ≤ 2N. J := [−2N, 2N] ∩ ℤ. Φ₀ := 𝒟(A) ∪ J
(symmetric, 0 ∈ Φ₀); |Φ₀| ≤ 2N(2N − 1) + 4N + 1 ≤ 4.1·N² (for N ≥ N\*). W := P − 2N ≥ 0.99·P (for N ≥ N\*).
*Candidates:* Ω := I × ([0, W) ∩ ℤ). The candidate c = (d, z) has *class* d(c) := d and *points*
pt(c) := {z, z + d} ⊂ [0, P) (integers; no reduction modulo anything occurs in this paper).
|Ω| = nW ≤ 2N⁵. For S ⊂ Ω put pt(S) := ⋃_{c∈S} pt(c).
A set S ⊂ Ω of candidates with pairwise distinct classes is **good** if
(g1) x − x′ ∉ Φ₀ for all x ∈ pt(c), x′ ∈ pt(c′), c ≠ c′ ∈ S (so the 2|S| points are distinct), and
(g2) pt(S) is a Sidon set.
Otherwise S is **bad**. Singletons and ∅ are good. Subsets of good sets are good. H₀ := the set of all
minimal bad sets (bad sets all of whose proper subsets are good).

**Lemma 2 (transversals).** If S ⊂ Ω contains exactly one candidate of each class d ∈ I and no element
of H₀ as a subset, then B := pt(S) satisfies (S1), (S2), (S3).
*Proof.* A bad set contains a minimal bad set; so S is good. (S1): (g1) gives 2n distinct points, (g2)
the Sidon property. (S2): for x ≠ x′ in B, x − x′ = ±d(c) if x, x′ are the two points of one c ∈ S, and
x − x′ ∉ Φ₀ ⊇ J otherwise. So 𝒟(B) ∩ [1, 2N] = I. (S3): 𝒟(B) ∩ 𝒟(A) ⊂ 𝒟(B) ∩ Φ₀ ⊂ ±I, and
I ∩ 𝒟(A) = ∅ with 𝒟(A) = −𝒟(A). ∎

**Lemma 3 (structure and counts of H₀).**
(a) Every S ∈ H₀ has 2, 3 or 4 elements, of pairwise distinct classes; no element of H₀ contains another.
(b) A pair {c, c′} of distinct classes is in H₀ iff (g1) fails for it. Hence every c lies in at most
    4n|Φ₀| pairs of H₀, and has at most 4|Φ₀| partners in any one class.
(c) An S ∈ H₀ with |S| ∈ {3, 4} has all pairs good, and there is a relation x₁ + x₄ = x₂ + x₃,
    {x₁, x₄} ≠ {x₂, x₃}, between points of pt(S) that uses a point of every member of S.
(d) Every c lies in at most 1296·n²W triples of H₀; for c ≠ c′ there are at most 1296·n candidates c″
    with {c, c′, c″} ∈ H₀.
(e) Every c lies in at most 8n³W² quadruples of H₀; two given candidates lie together in at most
    4096·n²W quadruples of H₀; three given candidates in at most 4096·n.
(f) Let c₁ ≠ c₂ ∈ Ω (any classes, possibly equal) with pt(c₁) ∩ pt(c₂) = ∅. The number of c₃ with
    {c₁, c₃}, {c₂, c₃} ∈ H₀ is at most 16n·K₀ + 4|Φ₀|, where K₀ := max_{u≠0} |Φ₀ ∩ (Φ₀ + u)| ≤
    max_{u≠0} r_A(u) + 8N + 2 ≤ N^{1.2} + 8N + 2.

*Proof.* (a), (c). Let S be minimal bad. Bad sets have pairwise distinct classes by definition. If (g1)
fails for a pair in S, that pair is bad, so S is this pair. Otherwise (g1) holds and (g2) fails: there
is a relation x₁ + x₄ = x₂ + x₃ with {x₁, x₄} ≠ {x₂, x₃} in pt(S); the candidates owning its at most four
points form a bad subset (it violates (g2)), so they are all of S, and |S| ≤ 4. By (b) below a pair with
(g1) is good, so |S| ≥ 3 in this case. Minimality gives the last claim of (a).
(b) Let c = (d, z), c′ = (e, y), d ≠ e, and assume (g1). We show (g2). The four points z, z + d, y, y + e are
distinct. Put u := y − z. The six positive differences of the four points are d, e and the absolute
values of the four cross differences u, u + e, u − d, u + e − d. A failure of the Sidon property for four
distinct points is a coincidence of two of these six numbers (belonging to two different pairs of
points). d ≠ e. A cross difference of absolute value d or e lies in J ∖ {0} ⊂ Φ₀ (as d, e ≤ 2N): excluded
by (g1). Two cross differences are never equal (their differences are ±e, ±d, ±(e − d), ±(e + d), all
non-zero); they have equal absolute value only if their sum is 0, i.e. one of 2u + e, 2u − d, 2u + e − d,
2u + 2e − d, 2u + e − 2d is 0. Then respectively u = −e/2, u = d/2, u = (d − e)/2 (first with second or third
with fourth pair: u + e − d = −u), u + e = d/2, u − d = −e/2: in each case one of the cross differences has
absolute value ≤ N, so it lies in J ⊂ Φ₀: excluded. Hence (g2). Count: for a class e ≠ d, y is a partner
of c iff y + j′ − z − j ∈ Φ₀ for some j ∈ {0, d}, j′ ∈ {0, e}: at most 4|Φ₀| values of y.
(d) Let {c, c′, c″} ∈ H₀ and fix a relation as in (c). It is described by a *pattern*: which of the six
points stands in each of the four places (at most 6⁴ = 1296). Given c, c′, the class f of c″ and the
pattern, the relation is a linear equation κ·z″ = const for the base point z″ of c″, where κ = (number
of places of c″ on the left) − (number on the right). Suppose κ = 0. c″ has at least one place, so it has
one place on each side. If these hold the same point, the remaining two points are equal as numbers,
hence (points being distinct) the same point, and the two multisets coincide: not a relation. If they
hold the two different points of c″, then ±f equals the difference of the two remaining points, which
belong to c ∪ c′ and are different (else the relation would read z″ = z″ + f); they are not the two points
of one candidate (f ≠ d(c), d(c′)); so a cross difference between c and c′ equals ±f ∈ J ⊂ Φ₀, and {c, c′}
is bad: contradiction with (c). So κ ≠ 0 and z″ is determined. This gives at most 1296·n candidates c″
for given c, c′, and at most nW·1296·n triples through c.
(e) In a quadruple of H₀ each member has exactly one place. Count the quadruples through c: its
point (2 ways) stands in the place x₁ (this is no restriction: the relation x₁ + x₄ = x₂ + x₃ is invariant
under the exchange of its two sides and under the exchange of the two places of one side, so each place
can be made the first); x₄: a candidate (≤ nW) and one of its points (2); the pair
{x₂, x₃}: one candidate with a point (≤ 2nW), then the class and the point index of the last candidate
(≤ 2n), whose base point is then determined; the two orders of (x₂, x₃) give the same quadruple:
2·2nW·(2nW·2n)/2 = 8n³W². Two given candidates: the third is free (≤ nW), the class of the fourth (≤ n),
the pattern (≤ 8⁴ = 4096), then the fourth base point is determined. Three given: class and pattern.
(f) By (b), c₃ = (f, w) is a common partner iff for i = 1, 2 there are x_i ∈ pt(c_i), j_i ∈ {0, f} with
w + j_i − x_i ∈ Φ₀. For fixed (f, x₁, j₁, x₂, j₂) the number of such w is |Φ₀ ∩ (Φ₀ + u)| with
u := (x₂ − x₁) − (j₂ − j₁). There are ≤ 16n tuples; if u ≠ 0 the number is ≤ K₀. u = 0 needs
x₂ − x₁ = j₂ − j₁ ∈ {0, ±f}; x₁ ≠ x₂, so f = |x₂ − x₁| and (j₁, j₂) is determined: at most 4 tuples
(x₁, x₂), each with ≤ |Φ₀| values of w. Finally Φ₀ ∩ (Φ₀ + u) ⊂ (𝒟(A) ∩ (𝒟(A) + u)) ∪ J ∪ (J + u), and
|𝒟(A) ∩ (𝒟(A) + u)| = r_A(u) ≤ N^{1.2}. ∎

(Tested: a program of the author agent (not in this repository) and the referee's independent programs
`tests/h0_brute.c`, `tests/h0_fixed.c`: H₀ built from the definition for 17 instances; all bounds hold; no
minimal bad set of size 5; no pair with (g1) that is not Sidon.)

*Why H₀ cannot be given to Theorem DP directly.* Two candidates with a common point have about
2n|Φ₀| common partners, half of the maximal 2-degree; Theorem DP allows D^{1−β}. The thinning of §4
removes all such pairs.

## 4. Random thinning (proved)

D₀ := N^θ = N^{1/60}, p := D₀/W. Let Ω′ ⊂ Ω be random: each candidate is kept independently with
probability p. Q := pt(Ω′). H′ := {S ∈ H₀ : S ⊂ Ω′}. Put η_N := N³/W ≤ 1.02·log N/C₁. Then
np ≤ 2D₀η_N/N², n²Wp² = n²D₀²/W ≤ 4D₀²η_N/N, N²p = D₀η_N/N.

**(T1) Chernoff.** Let X = Σ_i w_iξ_i with independent indicators ξ_i, weights 0 ≤ w_i ≤ b, and E X ≤ µ.
Then P(X ≥ t) ≤ (eµ/t)^{t/b} for t > 0; hence P(X ≥ e²µ + b·s) ≤ e^{−s} for s ≥ 0. For a binomial X with
mean µ: P(X ≤ µ − λ) ≤ exp(−λ²/(2µ)) and P(X ≥ 2µ) ≤ (e/4)^µ.
**(T2) Disjoint families.** Let ℱ be a finite family of subsets of Ω and µ := Σ_{S∈ℱ} p^{|S|}. Then
P(there are t pairwise disjoint S ∈ ℱ with S ⊂ Ω′) ≤ µ^t/t! ≤ (eµ/t)^t.
(Proof of (T2): the expected number of t-sets of pairwise disjoint members that are all kept is
≤ µ^t/t!, by independence on disjoint sets. (T1) is the usual Chernoff bound for weighted sums.)
**Lemma T.** Let ℱ be a finite multiset of i-subsets of Ω (i ≥ 1) in which no set occurs more than m
times. For T ⊂ Ω, |T| = j < i, put µ_j(T) := p^{i−j}·#{S ∈ ℱ : S ⊇ T} (with multiplicity) and
µ_j := max_T µ_j(T). Let s ≥ 1 and τ_j := max(e²µ_j, s). Then with probability ≥ 1 − i·|Ω|^{i−1}·e^{−s}: for
every j ≤ i and every j-set T, #{S ∈ ℱ : S ⊇ T, S ∖ T ⊂ Ω′} ≤ m·∏_{j≤l<i} (i − l)·τ_l. In particular
#{S ∈ ℱ : S ⊂ Ω′} ≤ m·i!·τ₀τ₁⋯τ_{i−1}.
*Proof.* Downward induction on j; j = i is the multiplicity bound. For a j-set T apply (T2) to the
family {S ∖ T}: with probability ≥ 1 − e^{−s} there are no ⌈τ_j⌉ pairwise disjoint kept members (since
(eµ_j(T)/τ_j)^{τ_j} ≤ e^{−τ_j} ≤ e^{−s}). Then a maximal pairwise disjoint kept subfamily covers fewer than
(i − j)τ_j elements, every kept S ∖ T contains one of them, say c, and the number of kept S ⊇ T ∪ {c} is
bounded by the case j + 1. Union over the at most |Ω|^{i−1} sets T of each size j < i. ∎

**Lemma 4 (the thinned system).** For N ≥ N\*, with probability ≥ 3/4 all of the following hold.
(a) Every class d ∈ I has between D₀/2 and 2D₀ kept candidates; |Ω′| ≤ 4N·D₀.
(b) No two distinct kept candidates (of equal or different classes) have a common point.
(c) Every c ∈ Ω has at most e²·4n|Φ₀|·p + 40·log N kept partners (pairs of H₀).
(d) For every c ∈ Ω and every class f, c has at most 100 kept partners in the class f.
(e) Any two distinct kept candidates have at most 100 common kept partners.
(f) Any two candidates lie in at most 100 triples of H′; any three in at most 100 quadruples of H′;
    any two in at most 2·10⁴ quadruples of H′; every candidate lies in at most 2·10⁴ triples of H′.
(g) Every candidate lies in at most 6·10⁴·(e²·8n³D₀³/W + 40·log N) quadruples of H′.

*Proof.* Each item fails with probability ≤ 1/40 for N ≥ N\*. The kept status of a candidate is
independent of the kept status of all others; all statements "for every c ∈ Ω" are about the kept
status of candidates other than c.
(a) The number of kept candidates of a class is binomial(W, p) with mean D₀; (T1): it is ≥ 2D₀ with
probability ≤ (e/4)^{D₀} and ≤ D₀/2 with probability ≤ e^{−D₀/8}; union over n ≤ 2N classes
(2N·(e^{−0.38·D₀} + e^{−D₀/8}) ≤ 1/40 for N ≥ N\*, as D₀ = N^{1/60}).
(b) A candidate shares a point with at most 4n others (2 points, n classes, 2 positions). The expected
number of kept such pairs is ≤ nW·4n·p² = 4n²D₀²/W ≤ 16·D₀²η_N/N → 0.
(c) By Lemma 3(b) the number of kept partners of c is a sum of ≤ 4n|Φ₀| independent indicators with
mean ≤ 4n|Φ₀|p; (T1) with b = 1, s = 40·log N; union over |Ω| ≤ 2N⁵.
(d) ≤ 4|Φ₀| ≤ 16.4·N² partners in one class; mean of the kept ones ≤ 16.4·D₀η_N/N ≤ N^{−1/2};
(T2) for singletons: P(≥ 100) ≤ N^{−50}; union over ≤ 4N⁶ pairs (c, f).
(e) On the event (b), two distinct kept candidates have disjoint point sets, so Lemma 3(f) applies:
at most 16n·K₀ + 4|Φ₀| ≤ 32N·(N^{1.2} + 8N + 2) + 16.4·N² ≤ 40·N^{2.2} common partners. For every pair
c₁ ≠ c₂ ∈ Ω with disjoint point sets the number of kept common partners has mean
≤ 40·N^{2.2}·p = 40·D₀η_N/N^{0.8} ≤ N^{−0.7}, so P(≥ 100) ≤ N^{−70} by (T2); union over ≤ 4N¹⁰ pairs.
**This is the only place where the hypothesis (Cod_K) on A is used.**
(f) Two (three) given candidates are completed to a triple (quadruple) of H₀ by ≤ 1296n (≤ 4096n)
candidates, Lemma 3(d), (e); mean of the kept ones ≤ 4096·np ≤ N^{−1.9}; P(≥ 100) ≤ N^{−190}; union over
≤ 8N¹⁵ triples. Quadruples through two given c, c′: the pairs {c₃, c₄} completing them form a family
with µ ≤ 4096·n²W·p² ≤ N^{−0.8}; by (T2) there are no 100 pairwise disjoint kept pairs (probability
≤ N^{−80}; union over ≤ 4N¹⁰); so all kept pairs meet a set of < 200 candidates, each of which lies in
≤ 100 quadruples of H′ with c, c′: < 2·10⁴. Triples through one c: the same with the family of pairs
completing a triple with c (µ ≤ 1296·n²Wp²) and the bound 100 for triples through two candidates.
(g) The triples completing a quadruple with c: ≤ 8n³W² (Lemma 3(e)), µ ≤ µ₄ := 8n³W²p³ = 8n³D₀³/W.
(T2) with t₄ := e²µ₄ + 40·log N: no ⌈t₄⌉ pairwise disjoint kept triples, with probability ≥ 1 − N^{−40};
union over 2N⁵ candidates. So the kept triples meet a set of < 3t₄ candidates, each in ≤ 2·10⁴ quadruples
of H′ with c. ∎

## 5. Application of Theorem DP: proof of (S1)–(S3)

Fix an outcome Ω′ for which Lemma 4 and Lemma 5 hold; both hold with probability ≥ 3/4, so such
an outcome exists. (Lemma 5 is stated and proved in §6; its statement and proof concern the random set
Ω′ only and use nothing of the present section, so there is no circularity.) Put **D := ⌊D₀/4⌋** (an integer; D ≥ D\* and D ≥ N^{θ/2} for N ≥ N\*) and
**h := ⌈(1 + D^{−α})·D⌉**. For N ≥ N\*: D^{−α} ≤ 1/2 and D₀ ≥ 8, so h ≤ 1.5·D + 1 ≤ 3D₀/8 + 1 ≤ D₀/2.
**Trimming.** By Lemma 4(a) every class has at least D₀/2 ≥ h kept candidates. Choose
Ω″ ⊂ Ω′ with exactly h candidates of every class (delete the others, arbitrarily). H″ := {S ∈ H₀ : S ⊂ Ω″}.
All bounds of Lemma 4(b)–(g) are upper bounds for counts of kept candidates or kept sets, so they hold
for Ω″, H″ in place of Ω′, H′. Also pt(Ω″) ⊂ Q.

**The bipartite graph G = (X, Y)** (X, Y are the parts called A, B in Theorem DP; "X-perfect" is
"A-perfect" there). X-side: the set I (the classes). Y-side: {π_c : c ∈ Ω″}, one private vertex
for each candidate of Ω″. Edges: e_c := {d(c), π_c} for c ∈ Ω″. We identify c with e_c.
**The configuration hypergraph H.** V(H) := E(G) = Ω″, E(H) := H″.

Verification of the hypotheses of Theorem DP with r = 2, g = 4, β = 1/2 (so D^{1−β} = D^{1/2},
D^{k−ℓ−β} ∈ {D^{1/2}, D^{3/2}}), for N ≥ N\*:
1. *G is a finite bipartite 2-bounded hypergraph* (H1): Ω″ is finite; every edge has 2 vertices, exactly
   one of them (the class) in the X-side. G has no repeated edges.
2. *Codegrees of G ≤ D^{1/2}:* two distinct vertices lie in at most one common edge (a private vertex
   lies in one edge; two classes lie in no common edge).
3. *Every X-vertex has degree ≥ (1 + D^{−α})D:* the degree of a class is exactly h. (H7: no upper bound
   is required; by the trimming the degree is also ≤ 2D, so the application does not depend on how
   the cited proof treats large X-degrees.)
4. *Every Y-vertex has degree ≤ D:* the degree is 1.
5. *H is a 4-bounded configuration hypergraph of G* (H3, H4): H″ is a set of subsets of Ω″ (no repeated
   edges); each has 2, 3 or 4 elements of pairwise distinct classes (Lemma 3(a)); the edges e_c, e_{c′}
   of G are disjoint iff d(c) ≠ d(c′) (the private vertices are distinct), so each element of H″ is a
   matching of G of size ≥ 2; no element of H₀ contains another (Lemma 3(a)).
6. *Δ₂(H) ≤ α·D·log D.* By Lemma 4(c), n ≤ 2N, |Φ₀| ≤ 4.1N²: Δ₂(H) ≤ e²·32.8·N³·D₀/W + 40·log N ≤
   e²·34·D₀·log N/C₁ + 40·log N. As D ≥ D₀/5 and log D ≥ (θ/2)·log N: α·D·log D ≥ αθ·D₀·log N/10. The first
   term is ≤ αθ·D₀·log N/20 because C₁ ≥ 680·e²/(αθ); the second because D₀ ≥ 800/(αθ) for N ≥ N\*.
7. *Δ₃(H) ≤ α·D²·log D:* Δ₃(H) ≤ 2·10⁴ (Lemma 4(f)), and D → ∞.
8. *Δ₄(H) ≤ α·D³·log D.* By Lemma 4(g): Δ₄(H) ≤ 6·10⁴·(e²·64·N³·D₀³/W + 40·log N) ≤
   6·10⁴·(e²·66·D₀³·log N/C₁ + 40·log N). α·D³·log D ≥ αθ·D₀³·log N/250. The first term is ≤ half of this
   because C₁ ≥ 500·6·10⁴·66·e²/(αθ) (≈ 1.47·10¹⁰/(αθ)); the second for N ≥ N\*.
9. *Δ_{3,2}(H), Δ_{4,3}(H) ≤ D^{1/2} and Δ_{4,2}(H) ≤ D^{3/2}:* they are ≤ 100, 100, 2·10⁴ (Lemma 4(f)).
10. *2-codegree of G with H ≤ D^{1/2}* (H6: all v ∈ V(G)). Let e = e_c and v ∉ e_c. If v is a class
    f ≠ d(c): the pairs of H″ that contain c and a candidate of the class f number ≤ 100 (Lemma 4(d)).
    If v = π_{c′} is a private vertex, c′ ≠ c: the only edge at v is e_{c′}: at most 1 pair.
11. *Common 2-degree of H ≤ D^{1/2}* (H5: all pairs of distinct vertices of H, also two candidates of one
    class): ≤ 100 by Lemma 4(e), which is for any two distinct kept candidates.
12. (H2) D is an integer ≥ D\*. (H8) α is the constant of the theorem in items 3, 6, 7, 8.

Theorem DP gives an H-avoiding X-perfect matching M of G. S := {c ∈ Ω″ : e_c ∈ M}. Two edges of one class
intersect, so S has at most one candidate per class; M is X-perfect, so exactly one. S contains no
element of H″, hence no element of H₀ (an element of H₀ inside S ⊂ Ω″ is in H″). By Lemma 2,
**B := pt(S)** satisfies (S1), (S2), (S3). Moreover B ⊂ pt(Ω″) ⊂ Q. ∎

## 6. The invariant: proof of (S4) (proved)

r is monotone and B ⊂ Q, so for every integer u ≠ 0
r_{A∪(L+B)}(u) − r_A(u) ≤ Y(u) := r_{A∪(L+Q)}(u) − r_A(u),
whatever matching Theorem DP returns. (This is the device of [AKS]: their
property (iv) is proved for the random set that contains the block.)

**Lemma 5.** For N ≥ N\*, with probability ≥ 3/4: Lemma 4(a) holds and Y(u) ≤ N^{1.15} for all u ≠ 0.

*Proof.* Y(u) counts the quadruples (x₁, x₂, x₃, x₄) over A ∪ (L + Q), x₁ ≠ x₂, x₃ ≠ x₄,
x₁ − x₂ − x₃ + x₄ = u, with at least one *new* coordinate x_i = L + q_i, q_i ∈ Q; the other coordinates are
*old* (in A). (If A ∩ (L + Q) ≠ ∅ — impossible for A ≠ ∅ since L > max A, and A = ∅ has no old
coordinates — nothing changes.) Y(u) = 0 unless |u| ≤ 2(L + P) ≤ 8P ≤ 8N⁴. A *decorated solution* is
such a quadruple over A ∪ (L + pt(Ω)) together with, for every new coordinate, a candidate c_i ∈ Ω with
q_i ∈ pt(c_i) and the index of the point; it is *kept* if all its candidates are in Ω′. Y(u) ≤ the number
of kept decorated solutions. Let 𝒮 be the set of candidates of a decorated solution, i := |𝒮| ∈ {1, …, 4},
o := the number of old coordinates. The equation is linear in the base points; the coefficient of the
base point z_c of c ∈ 𝒮 is the sum of the signs (+, −, −, +) of the coordinates held by c; c is *active* if
this is ≠ 0. A *pattern* records which candidate (as an abstract label), which point index and old/new
stands in each place; there are at most Λ₈ := 8⁴ patterns for each (i, o). Facts:
(E1) if c is active, the other candidates, the old points, the class of c and the pattern determine z_c;
(E2) for fixed candidates and pattern the old coordinates satisfy an equation a − a′ = const (≤ 1
solution if const ≠ 0, A Sidon), a + a′ = const (≤ 2 solutions), or there is one old point (≤ 1); the
exception is two equal old coordinates in the places (1, 3) or (2, 4), which cancel.
All applications of (T1), (T2), Lemma T below use s := 100·log N, so each fails with probability
≤ 4·|Ω|³·N^{−100} ≤ N^{−80}; there are at most 17N⁴ values of u and a bounded number of cases and
patterns, so all bounds hold together with probability ≥ 1 − N^{−70}, and together with Lemma 4(a)
with probability ≥ 3/4. We use D₀ ≥ 100·log N for N ≥ N\* freely. (No lower bound on η_N is used: P may
be as large as N⁴.)

*i = 1.* o = 3: for a class and a place of the new coordinate, the old triple determines z (E1):
≤ 8·(2N)³·n decorated solutions; the kept ones have mean ≤ 64N³·n·p ≤ 128·N·D₀η_N; one candidate carries
≤ 48N of them (choose the place of the new coordinate and one old point such that the two other old
places have equal signs — possible, because among the three signs of the old places two are equal;
then the two other old points satisfy a + a′ = const, ≤ 2 solutions by (E2): 4·2·2N·2 = 32N ≤ 48N). (T1) with b = 48N:
≤ e²·128·N·D₀η_N + 4800·N·log N.
o ≤ 2: a kept candidate with a pattern carries ≤ 2 solutions by (E2), except in the cancelling case:
x₂ = x₄ = a ∈ A arbitrary and x₁ − x₃ = u with x₁, x₃ the two points of c, i.e. d(c) = |u| (or the same with
(1, 3) and (2, 4) exchanged): ≤ 2·|A|·(number of kept candidates of one class) ≤ 8N·D₀. Total
≤ 2Λ₈·|Ω′| + 8N·D₀ ≤ 9Λ₈·N·D₀ by Lemma 4(a).
*i = 2.* (i) o = 2 without cancellation: each candidate holds one coordinate (both active). Decorated
solutions with given classes: ≤ Λ₈·nW·(2N)²·n; µ₀ ≤ 4Λ₈N²n²D₀²/W ≤ 16Λ₈·N·D₀²η_N; µ₁ ≤ Λ₈·4N²·n·p ≤
8Λ₈·D₀η_N; multiplicity ≤ 2Λ₈. Lemma T: ≤ 4Λ₈·τ₀τ₁.
(ii) o = 2 with cancellation: the two new points differ by ±u. Pairs of candidates with a prescribed
difference of two of their points: µ₀ ≤ nW·8n·p² ≤ 1, µ₁ ≤ 4np ≤ 1: ≤ 2·(100 log N)² kept pairs, each with
≤ |A| ≤ 2N choices of the two equal old points and at most 16 ways to place them (the cancelled places
are (1, 3) or (2, 4), and two candidates can have several pairs of points with difference ±u):
≤ 16·4N·(100 log N)².
(iii) o = 1: c holds two coordinates, c′ one (active), one old point a. Eliminating z_{c′} (E1):
≤ Λ₈·nW·2N·n decorated solutions, µ₀ ≤ 2Λ₈·N·n²D₀²/W ≤ 8Λ₈·D₀²η_N. µ₁ ≤ max(Λ₈·2N·n·p, Λ₈·n·W·p) ≤ 2Λ₈·N·D₀
(the second case: c′ fixed and c not active, its base point is free). Multiplicity ≤ Λ₈.
Lemma T: ≤ 2Λ₈·τ₀τ₁.
(iv) o = 0. Coordinates split 3 + 1: both active; µ₀ ≤ Λ₈·n²Wp² ≤ 1, µ₁ ≤ Λ₈·np ≤ 1: ≤ 2Λ₈(100 log N)².
Split 2 + 2, both active: the same. Split 2 + 2, both not active (a mixed case is impossible: the
places (1, 4) and (2, 3) are complementary): the equation reads ±d(c) ∓ d(c′) = u, or ±d(c′) = u with
x₁ = x₃ or x₂ = x₄ the same point of c: ≤ 4n pairs of classes, or one class and an arbitrary second kept
candidate: ≤ Λ₈·(4n·(2D₀)² + 2D₀·|Ω′|) ≤ 40Λ₈·N·D₀² by Lemma 4(a).
*i = 3.* (i) o = 1, one coordinate each (all active): ≤ Λ₈·(nW)²·2N·n decorated solutions;
µ₀ ≤ 2Λ₈·N·n³D₀³/W ≤ 16Λ₈·N·D₀³η_N; µ₁ ≤ 2Λ₈·N·n²D₀²/W ≤ 8Λ₈·D₀²η_N; µ₂ ≤ Λ₈·2N·n·p ≤ 1; multiplicity ≤ Λ₈.
Lemma T: ≤ 6Λ₈·τ₀τ₁τ₂.
(ii) o = 0: c holds two coordinates, c′, c″ one each: ≤ Λ₈·(nW)²·n (eliminate z_{c″});
µ₀ ≤ Λ₈·n³D₀³/W ≤ 8Λ₈·D₀³η_N; µ₁ ≤ Λ₈·(n²Wp² + 4n²·p·Wp) = 5Λ₈·n²D₀²/W ≤ 20Λ₈·D₀²η_N/N ≤ 1 (the second
term: if c′ is fixed and c is not active, choose the class of c and the pattern; then the point of c″ is
determined, ≤ 2n candidates, and the base point of c is free); µ₂ ≤ max(Λ₈·np, Λ₈·n·W·p) ≤ 2Λ₈·N·D₀
(c′, c″ fixed and c not active: class of c, pattern, free base point). Lemma T: ≤ 6Λ₈·τ₀τ₁τ₂.
*i = 4.* One coordinate each, o = 0: ≤ Λ₈·(nW)³·n; µ₀ ≤ Λ₈·n⁴D₀⁴/W ≤ 16Λ₈·N·D₀⁴η_N; µ₁ ≤ Λ₈·n³D₀³/W ≤
8Λ₈·D₀³η_N; µ₂ ≤ Λ₈·n²D₀²/W ≤ 1; µ₃ ≤ Λ₈·np ≤ 1. Lemma T: ≤ 24Λ₈·τ₀τ₁τ₂τ₃.
Every pattern is in exactly one case (the first referee enumerated the cases (i, o, split)
independently). Inserting
τ_j ≤ e²·µ_j + 100·log N and η_N ≤ log N: every case is ≤ Λ₉·N·D₀⁷·(log N)⁶ with an absolute constant Λ₉
(the largest is i = 4: τ₀ ≤ e²·16Λ₈·N·D₀⁴·log N + 100·log N, τ₁ ≤ e²·8Λ₈·D₀³·log N + 100·log N,
τ₂, τ₃ ≤ 100·log N, product ≤ Λ₉·N·D₀⁷·(log N)⁴; in i = 3 (ii) and i = 2 (iii) the factor N comes from
τ₂ ≤ e²·2N·D₀, resp. τ₁ ≤ e²·2Λ₈·N·D₀; here τ₂ ≤ e²·2Λ₈·N·D₀ as well). The absolute factors of the single cases (pattern
factors, the 16 of case i = 2 (ii)) are absorbed by Λ₉. There are at most 20·Λ₈ pairs (case, pattern). So
Y(u) ≤ 20Λ₈Λ₉·N^{1+7θ}·(log N)⁶ ≤ N^{1+8θ} = N^{1+2/15} ≤ N^{1.15} for N ≥ N\*. ∎

Lemma 5 gives (S4) for the set B of §5. This completes the proof of the Stage Lemma. ∎

Remark (forced part). Every valid construction has r_A(u) ≥ 2(|A| − 2) for u ∈ 𝒟(A) and
r_A(u) ≥ 2(R − |u|) when [1, R] ⊂ 𝒟(A): the invariant cannot be smaller than a multiple of N. Measured:
max_{u≠0} r_A(u) ≈ 20N … 40N (§9). The budget N^{1.2} is above this only for large N (N^{0.2} > 40).

## 7. Proof of Theorem 1 from the Stage Lemma (proved)

Let C₁, N\* be as in §2. Choose a power of two N₀ ≥ max(N\*, 8) such that for all real x ≥ N₀:
(i) log(2x)/log x ≤ 4/3; (ii) ⌈C₁x³/log x⌉ ≤ min(x⁴, 1.01·C₁x³/log x). For j ≥ 0: N_j := 2^j·N₀,
P_j := ⌈C₁N_j³/log N_j⌉, κ_j := Σ_{0≤i≤j} N_i^{1.15}, κ_{−1} := 0. Then C₁N_j³/log N_j ≤ P_j ≤ N_j⁴;
(iii) P_{j−1} ≤ 1.01·C₁N_{j−1}³/log N_{j−1} = (1.01/8)·(log N_j/log N_{j−1})·C₁N_j³/log N_j ≤ (1.01/8)(4/3)·P_j < P_j/5;
(iv) κ_j ≤ N_j^{1.15}/(1 − 2^{−1.15}) < 1.83·N_j^{1.15} ≤ (2N_j)^{1.2} = N_{j+1}^{1.2}.
Put A_{−1} := ∅. We construct finite sets A₀ ⊂ A₁ ⊂ … ⊂ ℤ_{≥0} with, for all j ≥ 0 and M_j := max A_j:
(R1) A_j is Sidon and |A_j| ≤ 2N_{j+1}; (R2) [1, N_{j+1}] ⊂ 𝒟(A_j); (R3) r_{A_j}(u) ≤ κ_j for all u ≠ 0;
(R4) M₀ < P₀ and M_j ≤ 3P_j, hence M_j < P_{j+1} by (iii); (R5) if j ≥ 1, every m ∈ (𝒟(A_j) ∖ 𝒟(A_{j−1})) ∩ ℕ
is > N_j.
Step j ≥ 0. I_j := [1, 2N_j] ∖ 𝒟(A_{j−1}); L₀ := 0 and L_j := 2P_j + 1 for j ≥ 1. Hypotheses of the Stage
Lemma for N = N_j, P = P_j, A = A_{j−1}, I = I_j, L = L_j: N_j ≥ N\*; P_j is in the range; A_{j−1} ⊂ [0, P_j) by (R4)
for j − 1; |A_{j−1}| ≤ 2N_j by (R1); (Cod_K) with K = N_j^{1.2} by (R3) and (iv) for j − 1; for j ≥ 1,
M_{j−1} < P_j gives M_{j−1} + max(P_j, M_{j−1}) + 1 ≤ 2P_j + 1 = L_j ≤ 3P_j. Let B_j be the set it gives and
A_j := A_{j−1} ∪ (L_j + B_j).
(R1): A₀ = B₀ is Sidon by (S1); for j ≥ 1 (then A_{j−1} ≠ ∅, as I₀ ≠ ∅) Lemma 1(a) with (S1), (S3).
|A₀| = 2|I₀| ≤ 4N₀ = 2N₁; for j ≥ 1, I_j ⊂ (N_j, 2N_j] by (R2) for j − 1, so |A_j| ≤ 2N_j + 2N_j.
(R2): each m ∈ [1, 2N_j] is in 𝒟(A_{j−1}) or in I_j ⊂ 𝒟(B_j) ⊂ 𝒟(A_j) by (S2).
(R3): (S4) gives r_{A_j}(u) ≤ r_{A_{j−1}}(u) + N_j^{1.15} ≤ κ_j.
(R4): M₀ ≤ P₀ − 1; for j ≥ 1, M_j ≤ L_j + P_j − 1 = 3P_j (Lemma 1(c)).
(R5): by Lemma 1(b) a new positive difference m is in 𝒟(B_j) or is a cross difference; cross
differences are > P_j − 1 ≥ 2N_j; an m ∈ 𝒟(B_j) with m ≤ 2N_j is in I_j ⊂ (N_j, 2N_j] by (S2).
Let A_∞ := ⋃_j A_j. It is Sidon (a relation lies in some A_j) and 𝒟(A_∞) ⊃ [1, N_{j+1}] for all j: every
m ≥ 1 is a − b for exactly one pair (a, b) ∈ A_∞². For m ≥ 2 let j be least with m ∈ 𝒟(A_j); the pair of m
lies in A_j, so its larger element is ≤ M_j ≤ 3P_j ≤ 3.03·C₁N_j³/log N_j. If j ≥ 1, m > N_j ≥ 8 by (R5) and
x³/log x is increasing for x ≥ e^{1/3}: the larger element is ≤ 3.03·C₁·m³/log m. If j = 0 it is < P₀ ≤
P₀·m³/log m (m³/log m > 1 for m ≥ 2).
**Positivity.** A_∞ ⊂ ℤ_{≥0} may contain 0. Put **A := A_∞ + 1** ⊂ ℕ. Differences are unchanged, so A
is a perfect difference set in the sense of §0, and a_m = (larger element in A_∞) + 1 ≤ C·m³/log m with
C := max(3.03·C₁, P₀) + 1 for all m ≥ 2. ∎

## 8. What is not verified by us

1. **The proof of Theorem DP.** An AI referee of this project read the cited paper. Checked line by line by
   that referee were exactly the following parts: the
   derivation of Theorem 1.16 from the main theorems of the paper (sparsification lemma + Theorem
   1.11/1.12), the parameter recursion, the finishing step by the Local Lemma, the regularisation
   lemma, and all expectation computations of the nibble step (including the bipartite version, which
   the paper leaves to the reader). **Not verified, read for plausibility only:** the concentration
   steps of the nibble (in particular their bipartite versions), the Local Lemma step of the nibble
   (§5.5 of the cited paper; the checked "finishing step" is its Lemma 3.4 only), parts of the sparsification section
   (iterated Talagrand-type claims and the final Local Lemma there), and the appendix deriving the
   "linear Talagrand inequality with exceptional outcomes". Five slips were found in the written proof
   (a lost factor e^{2γε} in an identity; a too weak count in one case of Lemma 7.3; a missing
   hypothesis and an unquantified α in Lemma 3.5; the last clause "D disjoint matchings" does not
   follow from the one-line proof; A-degrees must first be cut to ≤ 2D); all are repairable and none
   concerns the statement used here (we use one matching, and A-degrees ≤ 2D by trimming).
   The referee's confidence that the statement used is correct: about 90 %.
2. **The journal text.** Publication data are from Crossref and the arXiv comment; the journal PDF was
   not compared with arXiv v4.
3. **First use in this regime.** Theorem DP has a published application of the same shape (G a union
   of stars, r = 2: [BDLP]), but there the size-2
   conflicts are sparse (Δ₂ ≤ D^{1−β}). Here Δ₂ and Δ₄ are both of order D^{i−1}·log D. This case is covered by
   the statement and by the part of the proof that was checked, but we know no earlier application.
   No other refereed theorem gives the conclusion: [GJKKL] gives almost perfect matchings only (it would give n³·log log n/log n with more work);
   [JMS] has no logarithmic gain.
4. **This file.** §3–§6 follow an earlier internal write-up of the argument (with θ = 1/20, D = ⌊D₀/3⌋),
   which was refereed once: each count, each probability bound and the case list of Lemma 5 were
   derived again; verdict "correct after the listed fixes", and the fixes are applied here. The present
   rewriting (θ = 1/60, general θ in Lemma 5, D = ⌊D₀/4⌋ with its constants, the trimming, the shift)
   **was then refereed once as a whole**: verdict "correct after the listed fixes; all fixes are minor;
   none changes a statement, a constant or the structure of the proof" (12 fixes; all applied, see the
   change log). That referee's probability that the derivation of Theorem 1 from Theorem DP as stated is
   correct: 95 %. The edits of the change log themselves have not been refereed. The absolute constants
   (100, 2·10⁴, Λ₈, Λ₉, C₁) were not optimised and N\* is not computed; only their existence is used.
5. **Novelty.** Checked by search only. An independent AI agent searched on 2026-11-29 (erdosproblems.com
   and its forum, GitHub repository and code search, arXiv metadata, hexagonmath.org, zbMATH Open,
   citation lists from OpenAlex and Semantic Scholar, MathOverflow, web search) and **found no prior
   work** that contains or implies Theorem 1; every source that states the status of the upper side
   gives the cubic bound as the record and Problem 1 of [CN] as open. Its confidence was about 85 %.
   After that report, [CF], [Fang] and [Ruz] were read in full text: [CF] and [Fang] are theorems on
   the counting function, [Ruz] is a survey of Sidon sets; none has a statement on a_n or t_n. Limits of
   the search: Google Scholar and MathSciNet were not available; arXiv full text is not searchable;
   Chen–Fang, "On a problem of Cilleruelo and Nathanson, II" (2022) was also read in full text: it
   concerns Problem 4.3 of [CN] (prescribed difference and sum functions) and has no statement on a_n.
   Two further items were not read in full text (J.-H. Fang, J. Number Theory 260 (2024), 223–231:
   abstract, introduction and main theorem only, on representation functions for sums; a survey of
   Cilleruelo in Spanish, 2008: not obtained); unpublished or unindexed work cannot be excluded.
6. **Context statements of §0** (the statements quoted from [Lev], [CN] and the forum lower bound) and
   the equivalence with the Lean predicate were not re-checked by the referee of this file. The
   paragraphs "What Theorem 1 is not" and "Earlier work" of §0 were added after the referee passes;
   their statements on [Pol], [PVE], [AKS], [CN] were compared with the papers by the editing agent only.
7. **No formal proof.** There is no Lean proof of Theorem 1. The Lean file of this repository proves
   the classical bound a_n ≤ 16·n³ only. No human mathematician has read this text.

## 9. Numerical tests (programs of AI agents; nothing here is a proof)

- End-to-end (`tests/e2e.py`): thinning, explicit H′, a SAT solver in place of Theorem DP, then
  exact verification that does not use H′ ((S1)–(S3), Sidon, coverage of [1, 2N_j], max A_j ≤ 3P_j, (R5)):
  4 runs, 6 or 7 stages, up to N = 512 and |A| = 1698: all checks passed.
- Existence of transversals beyond counting (a program of the author agent, not in this repository): six nested stages N = 16 … 512 at
  conflict ratio (4n|Φ| + 8n³)/P = 12; first-stage threshold of a random sequential choice at
  conflict ratio ≈ 1.6·log P, i.e. P ≈ 12.6·N³/log N, for N = 16 … 256.
- The invariant: max_{u≠0} r_A(u)/N between 18 and 40 in all runs, not growing with N.
- The constants of the proof (D₀ = N^{1/60}, C₁ ≈ 10¹²/α) are far outside any computation; the tests
  confirm the model, the reduction and the invariant, not the cited theorem at its threshold.

## References

All bibliographic data below were compared with Crossref or with the paper itself on 2026-11-29
([AKS], [CF], [Fang], [Pol], [PVE], [Ruz]: with the paper only).
- [AKS] M. Ajtai, J. Komlós, E. Szemerédi, A dense infinite Sidon sequence, European J. Combin. 2 (1981), 1–11.
- [BDLP] P. Bennett, M. Delcourt, L. Li, L. Postle, On generalized Ramsey numbers in the non-integral regime,
  Electron. J. Combin. 33(2) (2026), #P2.18, DOI 10.37236/14326; arXiv:2212.10542v3.
- [CF] Y.-G. Chen, J.-H. Fang, Dense perfect difference sets constructed from Sidon sets, J. Combin. Theory
  Ser. A 225 (2027), 106239, DOI 10.1016/j.jcta.2026.106239.
- [CN] J. Cilleruelo, M. B. Nathanson, Perfect difference sets constructed from Sidon sets, Combinatorica
  28(4) (2008), 401–414, DOI 10.1007/s00493-008-2339-4; arXiv:math/0609244. (§4.1, Problem 1, read in the
  arXiv version.)
- [DP] M. Delcourt, L. Postle, Finding an almost perfect matching in a hypergraph avoiding forbidden
  submatchings, J. London Math. Soc. 114(2) (2026), e70660, DOI 10.1112/jlms.70660; arXiv:2204.08981v4
  (24 Aug 2026). Theorem 1.16 is quoted from arXiv v4, p. 7. (Journal data from Crossref; journal PDF not seen.)
- [Fang] J.-H. Fang, On generalized perfect difference sets constructed from Sidon sets, Discrete Math.
  344(12) (2021), 112589, DOI 10.1016/j.disc.2021.112589.
- [GJKKL] S. Glock, F. Joos, J. Kim, M. Kühn, L. Lichev, Conflict-free hypergraph matchings, J. London Math.
  Soc. 109(5) (2024), e12899, DOI 10.1112/jlms.12899; arXiv:2205.05564.
- [JMS] F. Joos, D. Mubayi, Z. Smith, Conflict-free hypergraph matchings and coverings, Combin. Probab.
  Comput. 35(2) (2026), 230–254 (published online 4 December 2025), DOI 10.1017/S0963548325100291;
  arXiv:2407.18144.
- [Lev] V. F. Lev, Reconstructing integer sets from their representation functions, Electron. J. Combin.
  11(1) (2004), #R78, DOI 10.37236/1831. (§3 was read.)
- [Pol] A. D. Pollington, On the density of B₂-bases, Discrete Math. 58 (1986), 209–211.
- [PVE] A. Pollington, C. Vanden Eynden, The integers as differences of a sequence, Canad. Math. Bull.
  24(4) (1981), 497–499.
- [Ruz] I. Z. Ruzsa, Sidon sets from Erdős and Turán to yesterday, J. London Math. Soc. 114(3) (2026),
  e70702, DOI 10.1112/jlms.70702. (Data from the publisher's PDF.)
- Forum page of Erdős problem 1194: https://www.erdosproblems.com/1194 (read 2026-11-29; comments dated
  23 April – 3 May 2026). Its lower bound is not checked by us and not used.

## Provenance and change log

Provenance. The text was produced by AI agents (Claude, Anthropic) under the direction of the GitHub user
`schulzee`: an author agent wrote the argument of §3–§6 and the architecture of §2 and §7; an editor agent
wrote this account. Four AI referee passes exist: on Lemma 1 and §7 (an earlier version); on the argument
of §3–§6 in its first write-up, with the test programs of `tests/` (6 fixes, all applied); on the cited
paper [DP]; on this account as a whole (12 fixes, all applied). A fifth agent made the novelty search.
The internal working files of these agents are not part of this repository.

Edits after the last referee pass (2026-11-29). No statement of a theorem or lemma, no constant and no
step of a proof was changed by them. **These edits have not been refereed.**
1. The 12 fixes of the last referee were applied: one false and unused sentence part deleted in §6
   ("D₀η_N ≥ 1 and"); absolute factors made explicit in three cases of §6 (the 16 of i = 2 (ii), the
   pattern factor in µ₂ of i = 3 (ii), the equal-signs condition in i = 1, o = 3); the case I = ∅ treated
   in §3; the symmetry reason added in Lemma 3(e); the scope of "N ≥ N\*" stated in §2; the forward
   reference to Lemma 5 explained in §5; §8 item 1 limited to the parts that were checked; notation
   made uniform (𝒟(X), X, Y, π_c, h, 𝒮, Λ₈, Λ₉, m); reference list added.
2. For this repository: names of internal working files removed; the header, §8 items 5–7 and the two
   context paragraphs of §0 ("What Theorem 1 is not", "Earlier work") added or rewritten after the
   novelty search; the references [CF], [Fang], [Pol], [PVE], [Ruz] added; the bibliographic data of
   [BDLP], [CN], [JMS], [Lev] completed from Crossref and from the papers.
3. The LaTeX version (`erdos1194_upper_bound.tex`) was made by hand from this file. This file is the
   reference text.
