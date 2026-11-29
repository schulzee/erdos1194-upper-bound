# A perfect difference set with a_n ≤ C·n³/log n

Version 2, 2026-11-29. Credit: GitHub user `schulzee`; written by AI agents (Claude, Anthropic), see the
README. **Not peer reviewed by a human.** Version 1 (same date) proved the same theorem modulo a cited
theorem of Delcourt and Postle; it is in `paper/v1/`. In version 2 the cited theorem is replaced by a
special case with a direct proof (Theorem STT, §1 and Appendix A); **no cited result is used as a black
box**. Provenance and the list of all changes: end of the file.
Status words. **proved** = complete proof in this file (checked by AI referees only; what each referee
checked: §8). **tested** = computation (§9). Novelty is not stated as a fact: a literature search of
2026-11-29 found no prior work for Theorem 1 (§8, item 5); no novelty is claimed for Theorem STT.

## 0. Statement

Conventions. ℕ = {1, 2, 3, …}. log = natural logarithm. For a set X ⊂ ℤ: 𝒟(X) := {x − x′ : x, x′ ∈ X, x ≠ x′}
(a symmetric set, 0 ∉ 𝒟(X)).
Notation used throughout (to avoid collisions): 𝒟(X) is the difference set; D, D₀ are numbers (the
list size ℓ = D that is given to Theorem STT, and N^θ). A, B are always the sets of the
construction in §0–§9. §1 and Appendix A have their own notation (see §1 and §A.1). n = |I| in §3–§6;
the index of a_n is called m in §7. K = N^{1.2} is the bound in (Cod_K); K₀ is the codegree of Φ₀
(Lemma 3(f)); Λ₈, Λ₉ are absolute constants (§6).
A set A ⊂ ℕ (so 0 ∉ A) is a **perfect difference set** if for every integer n ≥ 1 there is exactly one
pair (a, b) ∈ A × A with a − b = n. For such A and n ≥ 1, **a_n** denotes the larger element a of that
pair. (a_n is not the n-th element of A. Equivalently: every non-zero integer is a − b for exactly one
ordered pair; this is the predicate `IsPerfectDifferenceSetInt` of the file
`FormalConjectures/ErdosProblems/1194.lean` of google-deepmind/formal-conjectures.)

**Theorem 1 (proved).** There are a perfect difference set A ⊂ ℕ and a
constant C such that a_n ≤ C·n³/log n for every n ≥ 2. In particular a_n = o(n³).

No cited result is used as a black box. The proof uses the Star Transversal Theorem (Theorem STT, §1),
which is proved in Appendix A with elementary tools. Theorem STT is a special case of Theorem 1.16 of
Delcourt and Postle [DP]; version 1 of this text used that theorem as a cited black box, and this remains
an independent second route (§1). Context: the greedy construction gives a_n ≪ n³ ([Lev] states that the elements
added at step n are O(n³)); [CN, §4.1, Problem 1] asks whether t_n := a_n − n can be o(n³). A lower bound
a_n > n²/(2·log 2·(log n − log log n + B)) for infinitely many n (B a constant), for every perfect difference
set, has a Lean proof in the public repository [Maz] (April–May 2026; see also the forum page of Erdős
problem 1194); it is **Lean-verified by its author, not re-checked by us**, and not used. The constant C of Theorem 1 is not computed and is astronomically large.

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
n ≤ 2N in the stage of scale N, and takes the logarithmic gain from Theorem STT (a special case of the conflict-free
matching theorem of [DP]; method of [DP], [GJKKL]) in place of the independent-set lemma of [AKS]. [CN], [Fang], [CF] construct perfect difference sets with a large counting
function from Sidon sets; they contain no bound for a_n better than n³ ([CN] say that their method
"gives a very poor upper bound" for t_n).

Structure. §1: the Star Transversal Theorem (statement; source of the method; the second route).
§2: far blocks (Lemma 1) and the Stage Lemma (statement). §3: the conflict system of one stage.
§4: random thinning. §5: application of Theorem STT: Lemma C, Lemma 4⁺, Lemma APP, (S1)–(S3).
§6: the invariant: (S4). §7: proof of Theorem 1 from the Stage Lemma. §8: what is not verified by us.
§9: numerical tests. Appendix A: proof of Theorem STT.

## 1. The Star Transversal Theorem

This section states the one tool of the proof. Its proof is in Appendix A. The notation of this section
(S, V, K, k, a, ℓ, s) is used in this section, in Lemma APP (§5) and in Appendix A only.

All sets are finite. A **star system** S = (V, K, cl, cand, classes, conf): `cl : V → K`; `cand ⊂ V` (candidates);
`classes ⊂ K`; `conf` a set of subsets of `cand`, each of size 2, 3 or 4, and cl is injective on each
member of conf ("conflicts are transversal"). For d ∈ K: list(d) := {c ∈ cand : cl(c) = d}. For c ∈ V:
- deg_j(c) := #{R ∈ conf : c ∈ R, |R| = j};
- codeg(T) := #{R ∈ conf : T ⊂ R} for T ⊂ V;
- classDeg(c, f) := #{R ∈ conf : c ∈ R and R contains some c′ ≠ c with cl(c′) = f};
- commonDeg(c₁, c₂) := #{x ∈ cand : x ≠ c₁, x ≠ c₂, some R ∈ conf contains c₁ and x, some R′ ∈ conf contains c₂ and x}.

A map s : K → V is a **good transversal** if s(d) ∈ list(d) for all d ∈ classes and no R ∈ conf is a
subset of s(classes).

**Theorem STT (Star Transversal Theorem; proved in Appendix A).** *For all integers k, a ≥ 0 there are α > 0
and an integer ℓ₀ ≥ 0 such that for every star system S and every integer ℓ ≥ ℓ₀ the following holds. If*
- *(Q0) |classes| ≤ ℓ^a;*
- *(Q1) |list(d)| ≥ ℓ for every d ∈ classes; deg_j(c) ≤ α·ℓ^{j−1}·log ℓ for every c ∈ cand and j ∈ {2, 3, 4};*
- *(Q2) codeg(T) ≤ k for every T ⊂ cand with |T| ≥ 2;*
- *(Q3) classDeg(c, f) ≤ k for every c ∈ cand and f ∈ K;*
- *(Q4) commonDeg(c₁, c₂) ≤ k for all distinct c₁, c₂ ∈ cand,*

*then S has a good transversal. One can take α = 1/200 for all k, a.*

Remarks on the statement.
- (R1) k = 0 or a = 0 are allowed. The hypotheses are monotone in k and a (for ℓ ≥ 1), so the
  proof may assume k ≥ 1, a ≥ 1 and use α(k, a) := 1/200, ℓ₀(k, a) := ℓ₀(max(k,1), max(a,1)).
- (R2) Candidates whose class is not in `classes`, and conflicts that contain such a candidate, play no
  role (§A.3.1).
- (R3) (Q2) is used for |T| ∈ {2, 3} only. (Q3) and (Q4) are used for conflicts of **all** sizes. This is
  necessary for the present proof: a conflict of size 4 becomes a conflict of size 2 when two of its
  members are chosen, and the proof needs the bounded "local" numbers for these residual pairs.
- (R4) The hypothesis (Q0) is used (union bounds, §A.6.9). The published theorem [DP] does not need it.

**What Theorem STT is, and the source of the method.** Theorem STT is **not a new matching theorem**. It
is a special case of the theorem of Delcourt and Postle on conflict-free matchings ([DP], Theorem 1.16;
see also Glock, Joos, Kim, Kühn and Lichev [GJKKL]): take the bipartite graph with one vertex for each
class, one private vertex for each candidate c and the edge {cl(c), π_c}; then a good transversal is a
conflict-avoiding matching that covers all classes. With that theorem one gets the statement of Theorem
STT with some constant α > 0 and without the hypothesis (Q0); the value α = 1/200 comes from the proof of
Appendix A. The method of the proof (conflict-free matchings by a semi-random "nibble") is that of [DP]
and [GJKKL], and the "wasteful" nibble with equalising coins is the standard method for colourings and
independent transversals in locally sparse graphs. What we add is a direct, elementary proof of this
special case: tail bounds of Bernstein type for sums of independent indicators, union bounds and
counting. Two properties of the special case make this possible: the number of classes is polynomial
in the list size, so union bounds replace the Local Lemma; and all codegree-type numbers are bounded by
a constant, so tail bounds for sums of independent indicators replace Talagrand's inequality.

**Second route (version 1 of this text).** The conclusion of the Stage Lemma (§2) also follows from
[DP, Theorem 1.16] used as a cited theorem. Version 1 of this text did this; it is in the directory
`paper/v1/` of the repository. There, §1 quotes the theorem (from arXiv:2204.08981v4, p. 7) and §5
verifies its hypotheses for the thinned system of §4 (with a trimming of the lists, and with constants
α, C₁ that depend on the cited theorem). The two routes are independent of each other: the route of
version 1 uses nothing of Appendix A, Lemma C or the items (h), (i) of §5; the present route does not
use [DP]. The status of the route of version 1 is described in §8 of version 1; we did not verify the
proof of the cited theorem in full.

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

**Constants.** θ := 1/60. α := 1/200 (the constant of Theorem STT, §1). C₁ := 2·10¹⁰/(α·θ) = 2.4·10¹⁴.
k := 7·10⁷, a := 61, and ℓ₀ := ℓ₀(k, a) is the threshold of Theorem STT for these k, a. N\* is a sufficiently large absolute
constant: every inequality in §3–§6 between explicit functions of N (for example |Φ₀| ≤ 4.1·N²,
W ≥ 0.99·P, the bounds "≤ N^{−1/2}", "≤ 40·N^{2.2}", "≤ N^{−0.7}", "≤ N^{−1.9}", "≤ N^{−0.8}" of Lemma 4, every
"µ_j ≤ 1" of Lemma 5, the bounds "≤ N^{−0.8}", "≤ N^{−0.9}" of Lemma 4⁺, D ≥ D₀/5, D ≥ ℓ₀ and
N^{1/60} ≥ 2·5⁶¹ in §5) is asserted for N ≥ N\* only, also where "for N ≥ N\*" is not
repeated; each holds for all large N, and there are finitely many of them.

**Stage Lemma (proved in §3–§6, using Theorem STT).** For every integer N ≥ N\* the following holds. Let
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

*Why H₀ cannot be given to Theorem STT directly.* Two candidates with a common point have about
2n|Φ₀| common partners, half of the maximal 2-degree; Theorem STT allows a constant k (hypothesis (Q4)). The
thinning of §4 removes all such pairs.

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

## 5. Application of Theorem STT: proof of (S1)–(S3)

In this section α = 1/200, k = 7·10⁷, a = 61 and ℓ₀ = ℓ₀(k, a) are as in §2, and
**D := ⌊D₀/4⌋** (an integer; D ≥ D₀/5, D ≥ ℓ₀ and D ≥ N^{θ/2} for N ≥ N\*). For j ∈ {2, 3, 4},
Δ_j(H′) := the maximum over c ∈ Ω′ of the number of elements of H′ of size j that contain c.
Theorem STT needs the hypotheses (Q3) and (Q4) for conflicts of all sizes. Lemma 4 gives: (d) pair
partners in a class ≤ 100; (e) common pair partners ≤ 100; (f) codegrees of triples and quadruples; every
candidate in ≤ 2·10⁴ triples. Two more facts are necessary: (h) a bound for the number of quadruples of H′
through c that meet a given class; (i) a bound for the number of candidates that share a pair with c₁
and a quadruple with c₂, or a quadruple with each. Both follow from Lemma 3, Lemma 4(b), (f) and one new
count (Lemma C).

**Lemma C (a count in H₀; proved).** *Let c₁ ≠ c₂ ∈ Ω with pt(c₁) ∩ pt(c₂) = ∅. The number of 3-subsets T of Ω
with T ∪ {c₁} ∈ H₀ and T ∪ {c₂} ∈ H₀ is at most 9216·(n³W + n²W²).*

*Proof.* By Lemma 3(c) and the first sentence of the proof of Lemma 3(e), a quadruple R ∈ H₀ has a
relation x₁ + x₄ = x₂ + x₃ in which every member of R holds exactly one place. So there are signs σ_c ∈ {±1}
(c ∈ R), two of them +1 and two −1, and point indices δ_c ∈ {0, 1} with Σ_{c∈R} σ_c·(z_c + δ_c·d(c)) = 0, where
z_c is the base point and d(c) the class of c. Count ordered triples (t₁, t₂, t₃) with classes (e₁, e₂, e₃)
and base points (z₁, z₂, z₃). A *pattern* is (σ, δ) for T ∪ {c₁} and (σ′, δ′) for T ∪ {c₂}: at most
(6·16)² = 9216 patterns. Write q₁ := z_{c₁} + δ_{c₁}d(c₁) ∈ pt(c₁), q₂ ∈ pt(c₂) likewise, and σ_i, δ_i, σ′_i, δ′_i for
the entries at t_i. The two relations are

  σ_{c₁}·q₁ + Σ_i σ_i(z_i + δ_i e_i) = 0,  σ′_{c₂}·q₂ + Σ_i σ′_i(z_i + δ′_i e_i) = 0.

*Case I: (σ′_i)_i ≠ ±(σ_i)_i.* Two vectors of {±1}³ that are not parallel are linearly independent; so for
some pair of indices the 2×2 minor is non-zero; given the pattern, the classes (≤ n³) and the third base
point (≤ W), the other two base points are determined. ≤ n³W triples per pattern.
*Case II: (σ′_i)_i = η·(σ_i)_i, η ∈ {±1}.* The signs of a relation sum to 0, so σ′_{c₂} = η·σ_{c₁}. η·(second relation)
− (first relation): σ_{c₁}·(q₂ − q₁) + Σ_i σ_i(δ′_i − δ_i)·e_i = 0. If δ′_i = δ_i for all i, then q₁ = q₂, against
pt(c₁) ∩ pt(c₂) = ∅. Otherwise some e_i has a non-zero coefficient and is determined by the pattern and
the other two classes: ≤ n² class triples; the first relation determines z₃ from z₁, z₂: ≤ W². ≤ n²W² per
pattern. ∎

**Lemma 4⁺ (two new items of the thinned system; proved).** *For N ≥ N\*, each of the following fails with
probability ≤ 1/40. So the items (a)–(i) of Lemma 4 and Lemma 4⁺ hold together with probability
≥ 1 − 9/40, and Lemma 5 is not affected.*
*(h) For every c ∈ Ω and every class f: c lies in at most 6·10⁶ quadruples of H′ that have a member ≠ c in
the class f.*
*(i) On the events (b), (e) and (f) of Lemma 4: for any two distinct kept candidates c₁, c₂ the number of kept
x ∉ {c₁, c₂} such that x shares an element of H′ with c₁ and an element of H′ with c₂ is at most 7·10⁷.*
("Quadruple of H′ through c": a quadruple of H₀ through c whose other members are kept, as in §4.)

*Proof.* We use (T2) of §4, η_N = N³/W ≤ 1.02·log N/C₁, n ≤ 2N, |Φ₀| ≤ 4.1N², D₀ = N^{1/60}.
(h) Fix c and f ≠ d(c). Family: the triples R ∖ {c}, R ∈ H₀ a quadruple through c with a member in the class f.
Their number is ≤ W·4096n²W (choose the member c′ of class f; Lemma 3(e) for two given candidates).
µ ≤ 4096·n²W²p³ = 4096·n²D₀³/W ≤ 16384·D₀³η_N/N ≤ N^{−0.8}. By (T2), P(100 pairwise disjoint kept triples)
≤ N^{−80}; union over ≤ |Ω|·n ≤ 4N⁶ pairs (c, f). Otherwise a maximal disjoint kept subfamily covers a set Z
of ≤ 297 kept candidates, every kept triple of the family contains some y ∈ Z, and c, y lie together in
≤ 2·10⁴ quadruples of H′ (Lemma 4(f)): ≤ 297·2·10⁴ ≤ 6·10⁶.
(i) By (b), c₁, c₂ have disjoint point sets. Types of x by the sizes of the two shared conflicts.
*A triple is involved.* x lies in a triple of H′ with c₁ or with c₂: ≤ 2·2·(2·10⁴) = 8·10⁴ candidates x
(Lemma 4(f): every candidate lies in ≤ 2·10⁴ triples of H′).
*Type (2,2).* ≤ 100 by Lemma 4(e).
*Type (2,4): {c₁, x} ∈ H₀ and a quadruple R ∈ H′ contains c₂, x.* For every ordered pair c₁ ≠ c₂ ∈ Ω consider
the family of triples R ∖ {c₂}, R ∈ H₀ a quadruple through c₂ that contains a pair partner x of c₁. Number:
≤ 4n|Φ₀|·4096n²W (Lemma 3(b), 3(e)). µ ≤ 16384·n³|Φ₀|·W·p³ = 16384·n³|Φ₀|D₀³/W² ≤ 5.4·10⁵·D₀³η_N²/N ≤ N^{−0.8}.
(T2): no 100 pairwise disjoint kept triples, except with probability N^{−80}; union over ≤ 4N¹⁰ pairs. Then
all kept triples of the family meet a set Z of ≤ 297 kept candidates. For x of this type, R ∖ {c₂} is a kept
member; it contains y ∈ Z; either y = x (≤ 297 values of x) or y ≠ x and x is one of the two further members
of a quadruple of H′ through c₂ and y (≤ 297·2·10⁴·2). Total ≤ 1.2·10⁷. Type (4,2): the same with c₁, c₂
exchanged.
*Type (4,4): quadruples R₁, R₂ ∈ H′, c₁, x ∈ R₁, c₂, x ∈ R₂.* If c₂ ∈ R₁: x is one of the two further members of
a quadruple of H′ through c₁, c₂: ≤ 4·10⁴ values. The same if c₁ ∈ R₂. Otherwise put
U := (R₁ ∪ R₂) ∖ {c₁, c₂} = (R₁ ∖ {c₁}) ∪ (R₂ ∖ {c₂}), |U| = 6 − r with r := |R₁ ∩ R₂| ∈ {1, 2, 3}. For every pair
c₁ ≠ c₂ ∈ Ω with disjoint point sets consider the family of all such U over pairs (R₁, R₂) of quadruples of H₀
with c₁ ∈ R₁ ∌ c₂, c₂ ∈ R₂ ∌ c₁, R₁ ∩ R₂ ≠ ∅. Number of pairs (R₁, R₂):
r = 1: ≤ 8n³W² (R₁) · 3 (x) · 4096n²W (R₂ ∋ c₂, x) = 98304·n⁵W³; r = 2: ≤ 8n³W²·3·4096n = 98304·n⁴W² (R₂ contains c₂
and two given members of R₁); r = 3: ≤ 9216(n³W + n²W²) by Lemma C. So
µ ≤ 98304·(n⁵D₀⁵ + n⁴D₀⁴)/W² + 9216·(n³D₀³/W² + n²D₀³/W) ≤ N^{−0.8} (each term is ≤ N^{−0.9} for N ≥ N\*: W ≥ 0.99·C₁N³/log N).
(T2): no 100 pairwise disjoint kept members, except with probability N^{−80}; union over ≤ 4N¹⁰ pairs. Then
the kept members meet a set Z of ≤ 495 kept candidates. For x of this type, U is a kept member; it contains
y ∈ Z; y = x (≤ 495), or y ∈ R₁ ∖ {c₁, x} (x is a further member of a quadruple of H′ through c₁, y:
≤ 495·2·10⁴·2), or y ∈ R₂ ∖ {c₂, x} (the same). Total ≤ 8·10⁴ + 495 + 495·8·10⁴ ≤ 4·10⁷.
Sum over the types: 8·10⁴ + 100 + 2·1.2·10⁷ + 4·10⁷ ≤ 7·10⁷. ∎

Remark. In type (2,4) the candidate c₁ is not a member of R (H₀ is an antichain, Lemma 3(a)); this
is not needed for the argument.

**The outcome.** Lemma 4(a)–(g) and Lemma 4⁺(h), (i) fail together with probability ≤ 9/40; Lemma 5 (§6)
fails with probability ≤ 1/4; 9/40 + 1/4 < 1. Fix one outcome Ω′ for which Lemma 4(a)–(g), Lemma 4⁺(h), (i)
and Lemma 5 hold together. (Lemma 5 is stated and proved in §6; its statement and proof concern the random
set Ω′ only and use nothing of the present section, so there is no circularity.) No trimming of Ω′ is made:
Theorem STT is applied to Ω′ and H′ (its proof makes the lists equal, §A.3.1).

**Lemma APP (the hypotheses of Theorem STT; proved).** *Let N ≥ N\* and let Ω′ satisfy Lemma 4(a)–(g) and
Lemma 4⁺(h), (i). Then the star system V := Ω, K := ℤ, cl := d(·), cand := Ω′, classes := I, conf := H′
satisfies the hypotheses of Theorem STT with k := 7·10⁷, a := 61, ℓ := D and α = 1/200. Hence there is
S ⊂ Ω′ with exactly one candidate of each class of I and no element of H′ (so none of H₀) as a subset.*

*Proof.* Star system: H′ is a set of subsets of Ω′ of size 2, 3 or 4 with pairwise distinct classes
(Lemma 3(a)). ℓ ≥ ℓ₀: D ≥ ℓ₀ for N ≥ N\* (D ≥ D₀/5 → ∞).
(Q0): n ≤ 2N ≤ (D₀/5)^{61} ≤ D^{61} for N ≥ N\* (N^{61/60} ≥ 2·5⁶¹·N).
(Q1), lists: every class d ∈ I has at least D₀/2 ≥ D kept candidates (Lemma 4(a)).
(Q1), degrees, for N ≥ N\*:
*Δ₂(H′) ≤ α·D·log D.* By Lemma 4(c), n ≤ 2N, |Φ₀| ≤ 4.1N²: Δ₂(H′) ≤ e²·32.8·N³·D₀/W + 40·log N ≤
e²·34·D₀·log N/C₁ + 40·log N. As D ≥ D₀/5 and log D ≥ (θ/2)·log N: α·D·log D ≥ αθ·D₀·log N/10. The first
term is ≤ αθ·D₀·log N/20 because C₁ ≥ 680·e²/(αθ); the second because D₀ ≥ 800/(αθ) for N ≥ N\*.
*Δ₃(H′) ≤ α·D²·log D:* Δ₃(H′) ≤ 2·10⁴ (Lemma 4(f)), and D → ∞.
*Δ₄(H′) ≤ α·D³·log D.* By Lemma 4(g): Δ₄(H′) ≤ 6·10⁴·(e²·64·N³·D₀³/W + 40·log N) ≤
6·10⁴·(e²·66·D₀³·log N/C₁ + 40·log N). α·D³·log D ≥ αθ·D₀³·log N/250. The first term is ≤ half of this
because C₁ ≥ 500·6·10⁴·66·e²/(αθ) (≈ 1.47·10¹⁰/(αθ)); the second for N ≥ N\*.
(Q2): for |T| = 2: at most 1 pair, 100 triples, 2·10⁴ quadruples of H′ contain T (Lemma 4(f)); |T| = 3:
≤ 1 + 100; |T| = 4: ≤ 1; |T| ≥ 5: 0. All ≤ 20101 ≤ k.
(Q3): conflicts through c with another member in the class f: ≤ 100 pairs (Lemma 4(d)), ≤ 2·10⁴ triples
(Lemma 4(f)), ≤ 6·10⁶ quadruples (h). f = d(c): none.
(Q4): Lemma 4⁺(i) (c₁, c₂ ∈ Ω′ are kept and distinct).
Theorem STT gives a good transversal s. Put S := s(I). Then S ⊂ Ω′, S has exactly one candidate of each
class of I (s(d) ∈ list(d)), and S contains no element of H′, hence no element of H₀ (an element of H₀
inside S ⊂ Ω′ is in H′). ∎

By Lemma APP and Lemma 2, **B := pt(S)** satisfies (S1), (S2), (S3). Moreover B ⊂ pt(Ω′) = Q. ∎

(Second route: version 1 of this text obtains the same set S from [DP, Theorem 1.16]; see §1.)

## 6. The invariant: proof of (S4) (proved)

r is monotone and B ⊂ Q, so for every integer u ≠ 0
r_{A∪(L+B)}(u) − r_A(u) ≤ Y(u) := r_{A∪(L+Q)}(u) − r_A(u),
whatever transversal Theorem STT returns. (This is the device of [AKS]: their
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

1. **The proof of Theorem STT (Appendix A) and the application (§5).** One AI referee pass (an agent that
   did not write the proof). Its verdict: "STT (§1–§8): correct. I re-derived every step of §2–§8,
   including every family count for Lemma T, every expectation, every numerical condition (n1)–(n13) and
   the count of §6.9. I found no gap and no false step." (these numbers are §A.2–§A.8 and §A.6.9 here) and,
   for Lemma C, the items (h), (i) and Lemma APP: "correct after two minor fixes"; overall "correct after
   the listed fixes; all fixes are minor". The fixes that concern the text are applied (change log). The
   referee's probabilities: Theorem STT is true as stated: 97 %; the proof of Appendix A is correct up to
   local repairs of constants: 93 %; §5 (Lemma C, Lemma 4⁺, Lemma APP) is correct up to constants: 93 %,
   conditional on Lemma 3 and Lemma 4(a)–(g), which that referee read and did not derive again in full.
   These are estimates of an AI agent. The tail bounds were checked by hand only; no computation can reach
   the sizes at which the constants of the proof (γ = 10⁻², δ = 10⁻³, k = 7·10⁷) operate (§9). §A.9 was read
   by that referee and not derived again. There was one referee pass only, and no human reader.
2. **The assembly of this version.** Version 2 was assembled by an editing agent from two texts that were
   refereed separately: version 1 (§0–§9 there) and the proof text of Theorem STT with its application.
   **The assembled text as a whole was not refereed after the assembly.** The change log lists every
   change against the two texts. The LaTeX version is a conversion by hand of this file.
3. **The second route.** The proof of [DP, Theorem 1.16] was not verified by us in full; see version 1,
   §8, items 1–3. The present proof of Theorem 1 does not use that theorem.
4. **§2–§4, §6, §7.** These sections are those of version 1, with the changes of the change log
   (constants α, C₁; the references to the theorem that is applied). Their history: they follow an
   earlier internal write-up of the argument (with θ = 1/20, D = ⌊D₀/3⌋), which was refereed once: each
   count, each probability bound and the case list of Lemma 5 were derived again; verdict "correct after
   the listed fixes", and the fixes were applied. The rewriting for version 1 (θ = 1/60, general θ in
   Lemma 5, D = ⌊D₀/4⌋ with its constants, the shift) was then refereed once as a whole: verdict "correct
   after the listed fixes; all fixes are minor; none changes a statement, a constant or the structure of
   the proof" (12 fixes; all applied). That referee's probability that the derivation of Theorem 1 from
   the cited theorem as stated is correct: 95 %. The edits made after that pass were not refereed. The
   referee of Theorem STT checked the places of these sections that the new values of C₁ and α touch
   (the constants of §2, the uses of η_N in §4 and §6, the condition (ii) of §7 and the constant C) and
   found that none breaks. The absolute constants (100, 2·10⁴, 6·10⁶, 7·10⁷, Λ₈, Λ₉, C₁) were not optimised
   and N\*, ℓ₀ are not computed; only their existence is used. ℓ₀(7·10⁷, 61) is very large (the referee's
   estimate: near 10¹⁰⁹), and D = ⌊N^{1/60}/4⌋ ≥ ℓ₀ makes N\* far larger.
5. **Novelty.** For Theorem 1: checked by search only. An independent AI agent searched on 2026-11-29
   (erdosproblems.com and its forum, GitHub repository and code search, arXiv metadata, hexagonmath.org,
   zbMATH Open, citation lists from OpenAlex and Semantic Scholar, MathOverflow, web search) and **found
   no prior work** that contains or implies Theorem 1; every source that states the status of the upper
   side gives the cubic bound as the record and Problem 1 of [CN] as open. Its confidence was about 85 %.
   After that report, [CF], [Fang] and [Ruz] were read in full text: [CF] and [Fang] are theorems on
   the counting function, [Ruz] is a survey of Sidon sets; none has a statement on a_n or t_n. Limits of
   the search: Google Scholar and MathSciNet were not available; arXiv full text is not searchable;
   Chen–Fang, "On a problem of Cilleruelo and Nathanson, II" (2022) was also read in full text: it
   concerns Problem 4.3 of [CN] (prescribed difference and sum functions) and has no statement on a_n.
   Two further items were not read in full text (J.-H. Fang, J. Number Theory 260 (2024), 223–231:
   abstract, introduction and main theorem only, on representation functions for sums; a survey of
   Cilleruelo in Spanish, 2008: not obtained); unpublished or unindexed work cannot be excluded.
   For Theorem STT **no novelty is claimed**: it is a special case of a published theorem (§1), and no
   literature search was made for its direct proof.
6. **Context statements of §0 and §1** (the statements quoted from [Lev], [CN], [Pol], [PVE], [AKS]; the
   lower bound of [Maz], which is Lean-verified by its author and was not re-checked by us; the
   equivalence with the Lean predicate; the statement of §1 that Theorem STT, with some α, follows from
   [DP, Theorem 1.16]) were not checked by a referee of this file. The derivation of Theorem STT from the
   cited theorem is a sketch of the project (one bipartite graph of stars, D := ⌊ℓ/2⌋); it is not written
   out here and is not used.
7. **No formal proof.** There is no Lean proof of Theorem 1 and none of Theorem STT. A formalization is in
   progress. The Lean file of the repository proves the classical bound a_n ≤ 16·n³ only. No human
   mathematician has read this text.

## 9. Numerical tests (programs of AI agents; nothing here is a proof)

- End-to-end (`tests/e2e.py`): thinning, explicit H′, a SAT solver in place of the transversal theorem,
  then exact verification that does not use H′ ((S1)–(S3), Sidon, coverage of [1, 2N_j], max A_j ≤ 3P_j, (R5)):
  4 runs, 6 or 7 stages, up to N = 512 and |A| = 1698: all checks passed.
- Existence of transversals beyond counting (a program of the author agent, not in this repository): six nested stages N = 16 … 512 at
  conflict ratio (4n|Φ| + 8n³)/P = 12; first-stage threshold of a random sequential choice at
  conflict ratio ≈ 1.6·log P, i.e. P ≈ 12.6·N³/log N, for N = 16 … 256.
- The invariant: max_{u≠0} r_A(u)/N between 18 and 40 in all runs, not growing with N.
- The round of Appendix A, program of the author of the proof (`tests/stt_sim.c`): random star systems,
  the round of §A.5 exactly, then a greedy completion. In the 21 of 24 runs in which the completion did
  not get stuck, the final choice had one candidate for each class and contained 0 of the original
  conflicts; the completion got stuck in 3 runs with initial weight ω₀ = 2. The mean list size and the
  mean weight follow the first-order formulas of §A.9; the fluctuations have the size that the tail
  bounds give. At these sizes (ε between 0.1 and 0.2) the maximal weight does not follow the schedule,
  and in most rounds some class has fewer survivors than the schedule wants.
- The round of Appendix A, independent program of the referee (`tests/ref_sim.py`): the expectation
  identities of §A.6.1, §A.6.3–§A.6.4, §A.6.8 agree with Monte Carlo totals within sampling error; the
  deterministic inequalities (the inequality behind (A6.2), Lemma R0(c), the invariants (J1), (J2)) had
  0 violations in about 2·10⁹ rows and 70 new states.
- Lemma C and the count behind item (h), referee's brute force (`tests/lemc.c`): H₀ from the definition
  for 4 parameter sets; all bounds hold. For n < 1152 the bound of Lemma C is weaker than the trivial
  bound 8n³W², so these instances test the order of the count, not the constant. A program for the
  thinned system (`tests/thin.c`) runs only at sizes outside the regime of (h), (i) and says nothing about
  their constants.
- The constants of the proof (D₀ = N^{1/60}, C₁ = 2.4·10¹⁴, ℓ₀, γ = 10⁻², δ = 10⁻³) are far outside any
  computation; the tests confirm the model, the reduction, the invariant and the first-order mechanism of
  the rounds. They do not test Theorem STT at its threshold, and they do not test the tail bounds.

## Appendix A. Proof of the Star Transversal Theorem

### A.1 Conventions and notation of this appendix

This appendix proves Theorem STT of §1. log = natural logarithm. All sets are finite.
**The notation of this appendix is local.** The letters A, B, D, E, G, I, K, L, M, N, P, Q, S, T, U, X, Y, Z
and λ, ω, κ, θ, ε, γ, δ, µ, τ, p, s, m, h, t are used with the meanings that are defined here. These are not
the meanings of §0–§9 (examples: here L(d) is a list of candidates, P(c) is a set of pair partners, p = ε/λ,
ε = ℓ^{−1/3}, θ = κ + γε, T is a number of rounds or a set, s is a number or a candidate, and Claim A, Claim B
are statements). The two parts of the text were written and refereed separately; the notation was not
unified, so that this appendix stays equal to the refereed text. The tools (P1)–(P4) below are for
coordinates with unequal probabilities; (T1), (T2) and Lemma T of §4 are the forms with equal
probabilities that §4–§6 use. The equation numbers (A3.1), (A6.1)–(A6.4) are those of this appendix.

### A.2 Tools

Sample space: {0,1}^E, E finite, product of Bernoulli(p_e) measures, 0 ≤ p_e ≤ 1 (the p_e may differ).
ξ_e is the e-th coordinate. For S ⊂ E write "S is selected" if ξ_e = 1 for all e ∈ S; P(S selected) =
Π_{e∈S} p_e =: p_S. No other probability space occurs in this appendix.

**(P1) Upper tail.** Let X = Σ_e a_e·ξ_e with 0 ≤ a_e ≤ b (b > 0) and E X ≤ µ⁺. For t > 0:
P(X ≥ E X + t) ≤ exp(−t² / (2b(µ⁺ + t/3))). Consequence **(P1′)**: if t ≥ µ⁺ then
P(X ≥ µ⁺ + t) ≤ exp(−3t/(8b)).

*Proof.* v := Σ a_e²p_e ≤ b·E X ≤ bµ⁺. For 0 < λ < 3/b: E e^{λ a ξ} = 1 + p(e^{λa} − 1) ≤ exp(p(e^{λa} − 1)), and
e^x − 1 − x ≤ x²/(2(1 − x/3)) for 0 ≤ x < 3 (compare the power series: x^m/m! ≤ x²·(x/3)^{m−2}/2 for m ≥ 2).
Hence E e^{λ(X − EX)} ≤ exp(λ²v/(2(1 − λb/3))). Markov with λ := t/(v + bt/3): 1 − λb/3 = v/(v + bt/3), so the
exponent is −λt + λt/2 = −t²/(2(v + bt/3)). (P1′): for t ≥ µ⁺ the denominator is ≤ 2b·(4t/3). ∎

**(P2) Lower tail.** Same X, E X ≤ µ⁺, t > 0: P(X ≤ E X − t) ≤ exp(−t² / (2bµ⁺)).

*Proof.* For λ > 0: E e^{−λaξ} = 1 − p(1 − e^{−λa}) ≤ 1 − p(λa − λ²a²/2) ≤ exp(−λap + λ²a²p/2), so
E e^{−λ(X − EX)} ≤ exp(λ²v/2) and P(X ≤ EX − t) ≤ exp(−λt + λ²v/2) = exp(−t²/(2v)) for λ := t/v (if v = 0 then
X = EX almost surely). ∎

**(P3) Disjoint families.** Let (S_ι)_{ι∈I} be a finite family of non-empty subsets of E and
µ := Σ_ι p_{S_ι}. For every integer t ≥ 1: P(there are t indices with pairwise disjoint, selected sets)
≤ µ^t/t! ≤ (eµ/t)^t.

*Proof.* The number N of t-sets of indices with pairwise disjoint selected sets has E N ≤ (1/t!)·Σ over
ordered t-tuples of indices with pairwise disjoint sets of Π p_{S_ι} (independence on disjoint sets)
≤ µ^t/t!. Markov. t! ≥ (t/e)^t. ∎

**(P4) Selected members of a family of i-sets** (the form of Lemma T of §4 for unequal probabilities and an indexed family)**.** Let 1 ≤ i ≤ 4 and let (S_ι)_{ι∈I} be a finite
family of i-subsets of E in which every set occurs for at most m indices. For T ⊂ E with |T| < i put
µ(T) := Σ_{ι : S_ι ⊃ T} p_{S_ι ∖ T}. Let µ₀ ≥ µ(∅) and µ_j ≥ max_{|T| = j} µ(T) for 1 ≤ j < i. Let s ≥ 1 and
τ_j := max(e²µ_j, s). Then with probability at least 1 − (1 + |E|)^{i−1}·e^{−s}:

  #{ι : S_ι selected} ≤ m·i!·τ₀·τ₁⋯τ_{i−1}.

*Proof.* For T with |T| = j < i let B_T be the event "there are ⌈τ_j⌉ indices ι with S_ι ⊃ T whose sets
S_ι ∖ T are pairwise disjoint and selected". By (P3) for the family (S_ι ∖ T)_{ι : S_ι ⊃ T}, whose µ is
µ(T) ≤ µ_j, and t := ⌈τ_j⌉ ≥ e²µ_j: P(B_T) ≤ (eµ_j/t)^t ≤ e^{−t} ≤ e^{−s}. The number of sets T with |T| ≤ i − 1 is
≤ Σ_{j<i} C(|E|, j) ≤ (1 + |E|)^{i−1}. Assume no B_T occurs. Put N(T) := #{ι : S_ι ⊃ T, S_ι ∖ T selected}. Claim:
N(T) ≤ m·Π_{j ≤ l < i} (i − l)τ_l for |T| = j. Downward induction on j. j = i: N(T) = #{ι : S_ι = T} ≤ m.
j < i: choose a maximal set of indices counted by N(T) with pairwise disjoint sets S_ι ∖ T; it has fewer
than τ_j elements; the union C of these sets has < (i − j)τ_j elements, all selected; by maximality every
index counted by N(T) has S_ι ∖ T ∩ C ≠ ∅ (the sets S_ι ∖ T are non-empty). So N(T) ≤ Σ_{c∈C} N(T ∪ {c})
(c ∉ T, and S_ι ∖ (T ∪ {c}) is selected). The case T = ∅ is the assertion. ∎

**(P5) Existence.** If finitely many events have total probability < 1, some outcome avoids all of them.

Nothing else is used: no conditional expectation, no martingale, no Talagrand inequality, no Local
Lemma, no correlation inequality.


### A.3 Reduction, states, live conflicts

Fix k ≥ 1, a ≥ 1, a star system S and ℓ with (Q0)–(Q4), α := 1/200, and ℓ ≥ ℓ₀ (ℓ₀ is fixed in §A.4.2).

#### A.3.1 The trimmed system
For every d ∈ classes choose L₀(d) ⊂ list(d) with |L₀(d)| = ℓ exactly. 𝓛₀ := ⋃_{d∈classes} L₀(d).
conf₀ := {R ∈ conf : R ⊂ 𝓛₀}.

**Lemma D1.** If s(d) ∈ L₀(d) for all d ∈ classes and no R ∈ conf₀ is a subset of s(classes), then s is a
good transversal of S. *Proof.* A conflict R ⊂ s(classes) ⊂ 𝓛₀ is in conf₀. ∎

All quantities deg, codeg, classDeg, commonDeg of S are upper bounds for the same quantities computed
with conf₀ in place of conf. From now on "conflict" means an element of conf₀.

#### A.3.2 States
A **state** is (U, m, L, λ, ω):
- U ⊂ classes (the *unserved* classes); m : classes ∖ U → 𝓛₀ with m(d) ∈ L₀(d); M := the image of m;
- for d ∈ U a list L(d) ⊂ L₀(d) with |L(d)| = λ exactly (λ ≥ 1 an integer); 𝓛 := ⋃_{d∈U} L(d) (the
  *listed* candidates);
- ω > 0 a real number (the weight cap);

with the invariants
- (J1) no conflict R satisfies R ⊂ M;
- (J2) no conflict R and no c ∈ 𝓛 satisfy c ∈ R and R ∖ {c} ⊂ M;
- (J3) w(c) ≤ ω for every c ∈ 𝓛 (w is defined below).

A conflict R is **live** if R ∖ M ⊂ 𝓛. 𝓡 := the set of live conflicts. res(R) := R ∖ M, the **residue**.

**Lemma D2.** For R ∈ 𝓡: 2 ≤ |res(R)| ≤ 4, and the members of res(R) lie in pairwise different classes of U.
*Proof.* res(R) ≠ ∅ by (J1). If res(R) = {c}, then c ∈ 𝓛 and R ∖ {c} ⊂ M, against (J2). cl is injective on R. ∎

For c ∈ 𝓛 and j ∈ {2, 3, 4}: 𝓡_j(c) := {R ∈ 𝓡 : c ∈ res(R), |res(R)| = j}, d_j(c) := |𝓡_j(c)|, and the **weight**

  w(c) := d₂(c)/λ + 2·d₃(c)/λ² + 3·d₄(c)/λ³.

P(c) := {s ∈ 𝓛 : res(R) = {c, s} for some R ∈ 𝓡} (the *pair partners* of c). |P(c)| ≤ d₂(c).
Note: two live conflicts can have the same residue; d_j counts live conflicts (with this multiplicity),
P(c) is a set.

Consequences of (J3), used all the time: for every c ∈ 𝓛

  d₂(c) ≤ ωλ, d₃(c) ≤ ωλ²/2, d₄(c) ≤ ωλ³/3, in short (j − 1)·d_j(c) ≤ ωλ^{j−1}.   (A3.1)

#### A.3.3 The local bounds
**Lemma D3.** In every state, for listed candidates:
- (K2) for distinct c, c′: #{R ∈ 𝓡 : c, c′ ∈ R} ≤ k; the same for three distinct candidates;
- (K3) for s ∈ 𝓛 and a class f: #{R ∈ 𝓡 : s ∈ R, R has a member ≠ s in L₀(f)} ≤ k; in particular
  #{c ∈ L(f) : s ∈ P(c)} ≤ k;
- (K4) for distinct c₁, c₂: #{x ∈ 𝓛 ∖ {c₁, c₂} : some R ∈ 𝓡 contains c₁, x and some R′ ∈ 𝓡 contains c₂, x} ≤ k.

*Proof.* 𝓡 ⊂ conf₀ ⊂ conf, so these are (Q2), (Q3), (Q4). For the last claim of (K3): each c ∈ L(f) with
s ∈ P(c) gives a live conflict R_c ∋ s, c; a conflict has at most one member in L₀(f), so c ↦ R_c is injective. ∎

#### A.3.4 The initial state
U := classes, m empty, L := L₀, λ := ℓ, ω₀ := 6α·log ℓ. (J1), (J2): conflicts have ≥ 2 elements and M = ∅.
(J3): 𝓡 = conf₀, residues are the conflicts, d_j(c) ≤ deg_j(c) ≤ αℓ^{j−1} log ℓ, so
w(c) ≤ (1 + 2 + 3)·α·log ℓ = ω₀.


### A.4 Parameters and schedule

#### A.4.1 Constants
α := 1/200. γ := 1/100. δ := 1/1000. Given ℓ:

  ε := ℓ^{−1/3},  ω₀ := 6α·log ℓ = 0.03·log ℓ,  s := (4a + 4)·log ℓ + 7.

Schedule: λ₀ := ℓ; for i ≥ 0: ω_{i+1} := ω_i·(1 − ε/2), κ_i := ε·ω_i, θ_i := κ_i + γε, λ_{i+1} := ⌈λ_i·(1 − θ_i)⌉.
T := the least i ≥ 0 with ω_i ≤ 1/8.

#### A.4.2 The conditions on ℓ
ℓ₀ = ℓ₀(k, a) is any integer such that for all ℓ ≥ ℓ₀ (each holds for all large ℓ, because ε = ℓ^{−1/3} and
ω₀, s = O_a(log ℓ)):
- (E1) 10⁷·k²·(1 + ω₀)³·s³·ε ≤ 1;
- (E2) ε·ℓ^{3/4} ≥ 10¹⁰·k²·(1 + ω₀)·s⁴;
- (E3) ℓ^{0.13} ≥ 2·(1 + 8ω₀)^{0.04}.

#### A.4.3 Lemma S (schedule)
*For ℓ ≥ ℓ₀: (a) ω_i ≤ ω₀ for all i, and ω_i > 1/8 for i < T, ω_T ≤ 1/8; (b) θ_i ≤ 10⁻⁷ for all i;
(c) ℓ^{3/4} ≤ λ_i ≤ ℓ for all i ≤ T; (d) ελ_i ≥ 10¹⁰·k²·(1 + ω₀)·s⁴ for all i ≤ T; in particular λ_i ≥ 10¹⁰k².*

*Proof.* (a) is the definition (T is finite because ω_i → 0). (b) θ_i ≤ ε(ω₀ + 1) ≤ 10⁻⁷ by (E1) (k, s ≥ 1).
(c) λ_{i+1} ≤ λ_i as θ_i ≥ 0 and λ_i is an integer. Lower bound: λ_{i+1} ≥ λ_i(1 − θ_i) ≥ λ_i·e^{−2θ_i} (1 − x ≥ e^{−2x}
for 0 ≤ x ≤ 1/2). So λ_i ≥ ℓ·exp(−2Σ_{r<i} θ_r) and for i ≤ T
  2·Σ_{r<i} θ_r ≤ 2ε·Σ_{r≥0} ω_r + 2γε·T = 4ω₀ + 2γεT   (Σ_r ω_r = ω₀·Σ_r (1 − ε/2)^r = 2ω₀/ε).
If T ≥ 1: ω_{T−1} > 1/8 gives 1/(8ω₀) < (1 − ε/2)^{T−1} ≤ e^{−ε(T−1)/2}, so εT < 2·log(8ω₀) + ε. Hence
  λ_i ≥ ℓ·e^{−4ω₀}·(8ω₀)^{−4γ}·e^{−2γε} ≥ ℓ^{1 − 24α}·(1 + 8ω₀)^{−0.04}/2 = ℓ^{0.88}·(1 + 8ω₀)^{−0.04}/2 ≥ ℓ^{3/4}
by (E3). If T = 0 there is nothing to show. (d) from (c) and (E2); ε ≤ 1. ∎


### A.5 The round: construction and deterministic part

Fix a state (U, m, L, λ, ω) with U ≠ ∅, and ε as in §A.4.1. Put

  p := ε/λ,  κ := ε·ω,  θ := κ + γε,  λ′ := ⌈λ(1 − θ)⌉,  ω′ := ω·(1 − ε/2).

We assume throughout §A.5–§A.7 the **round conditions**

  (RC) 1/8 < ω ≤ ω₀, ℓ ≥ ℓ₀, ℓ^{3/4} ≤ λ ≤ ℓ, and hence (Lemma S(b),(d)) θ ≤ 10⁻⁷, ελ ≥ 10¹⁰k²(1 + ω₀)s⁴.

#### A.5.1 Random experiment
E := 𝓛 × {sel, coin}. For c ∈ 𝓛: Sel(c) := ξ_{(c,sel)} with probability p; Z_c := ξ_{(c,coin)} with probability

  ρ_c := κ − p·|P(c)|.

0 ≤ ρ_c ≤ κ ≤ 1: p·|P(c)| ≤ p·d₂(c) ≤ (ε/λ)·ωλ = κ by (A3.1). |E| = 2|𝓛| ≤ 2·ℓ^a·ℓ.
"Selected" for a set of candidates refers to the Sel-coordinates. Sel := {c : Sel(c) = 1}.

#### A.5.2 Definitions (functions of the outcome)
- c ∈ 𝓛 is **blocked** if there is R ∈ 𝓡 with c ∈ res(R) and res(R) ∖ {c} ⊂ Sel.
- c ∈ 𝓛 is **killed** if c is blocked or Z_c = 1.
- A class f ∈ U is **clean** if exactly one candidate of L(f) is selected and this candidate is not blocked.
- M′ := the set of the selected candidates of the clean classes. U′ := U ∖ {clean classes}.
  m′ := m extended by f ↦ (the selected candidate of f) for clean f.
- For d ∈ U′: Surv(d) := {c ∈ L(d) : c not killed}.

If |Surv(d)| ≥ λ′ for all d ∈ U′ (this is event (A) of §A.6), choose L′(d) ⊂ Surv(d) with |L′(d)| = λ′, arbitrarily.
The **new state** is (U′, m′, L′, λ′, ω′). Its listed set is 𝓛′ ⊂ 𝓛 ∖ M′; its live set and residues are 𝓡′, res′.

#### A.5.3 Lemma R0 (deterministic)
*For every outcome with |Surv(d)| ≥ λ′ for all d ∈ U′:*
*(a) (J1) and (J2) hold for the new state.*
*(b) 𝓡′ ⊂ 𝓡 and res′(R) = res(R) ∖ M′ for R ∈ 𝓡′.*
*(c) For c ∈ 𝓛′ and j ∈ {2, 3, 4}, with d₅ := d₆ := 0 and the notation 𝓞(R) := res(R) ∖ {c}:*

  d′_j(c) ≤ d_j(c) − X_j(c) + S¹_{j+1}(c) + S²_{j+2}(c),

*where*
- *X_j(c) := #{R ∈ 𝓡_j(c) : some c′ ∈ 𝓞(R) is killed or lies in a clean class},*
- *S¹_i(c) := Σ_{R ∈ 𝓡_i(c)} |𝓞(R) ∩ Sel| for i ∈ {3, 4}, S¹₅ := 0,*
- *S²₄(c) := #{(R, Q) : R ∈ 𝓡₄(c), Q ⊂ 𝓞(R), |Q| = 2, Q ⊂ Sel}, S²₅ := S²₆ := 0.*

*Proof.* (a) Let R be a conflict with R ⊂ M ∪ M′. By (J1) R ⊄ M. R ∖ M ⊂ M′ ⊂ 𝓛, so R ∈ 𝓡 and res(R) ⊂ M′ ⊂ Sel,
|res(R)| ≥ 2 (Lemma D2). Take c ∈ res(R): res(R) ∖ {c} ⊂ Sel, so c is blocked, so its class is not clean,
so c ∉ M′: contradiction. This is (J1). Let c ∈ 𝓛′ and R ∋ c a conflict with R ∖ {c} ⊂ M ∪ M′. Then
R ∖ M ⊂ {c} ∪ M′ ⊂ 𝓛, so R ∈ 𝓡, c ∈ res(R) (c ∉ M), and res(R) ∖ {c} ⊂ M′ ⊂ Sel: c is blocked, hence killed,
hence c ∉ Surv ⊃ L′: contradiction. This is (J2).
(b) If R ∖ (M ∪ M′) ⊂ 𝓛′ then R ∖ M ⊂ 𝓛′ ∪ M′ ⊂ 𝓛.
(c) Let R ∈ 𝓡′ with c ∈ res′(R), |res′(R)| = j. Then R ∈ 𝓡, c ∈ res(R), and i := |res(R)| = j + |res(R) ∩ M′|.
If i = j: no member of 𝓞(R) is in M′, all are in 𝓛′; a member of 𝓛′ is not killed (𝓛′ ⊂ Surv) and its class is not
clean (it is in U′); so R is counted in d_j(c) and not in X_j(c). If i = j + 1: exactly one member of 𝓞(R)
is in M′ ⊂ Sel; R contributes ≥ 1 to S¹_{j+1}(c). If i = j + 2 (only j = 2, i = 4): two members of 𝓞(R) are in
M′ ⊂ Sel; R contributes ≥ 1 to S²₄(c). i ≥ j + 3 is impossible (i ≤ 4, j ≥ 2). ∎

(Trimming Surv(d) to L′(d) can only remove live conflicts; this is contained in (c).)
(A candidate of M′ may have Z = 1: it is then "killed" and chosen. A conflict R ∈ 𝓡_j(c) with such a member
is counted in X_j(c) and in S¹; this is harmless.)

#### A.5.4 Remarks on the design
(i) The coin probability ρ_c = κ − p·|P(c)| does not make the survival probability of a candidate exactly
1 − κ. The proof never uses the exact survival probability. It uses only the *first-order kill mass*
ρ_c + p|P(c)|, and this is exactly κ. (ii) The residual system is not formed as a new star system:
residual conflicts are indexed by the original conflicts, so the local bounds are inherited with the
same constant k. (iii) Killing is "wasteful": blocked refers to Sel, not to M′.

### A.6 The round: probabilistic part

Setting of §A.5 and (RC). All failure probabilities are ≤ (number of elementary events)·e^{−s}; the
elementary events are counted in §A.6.9. Numerical conditions are marked (n1)–(n13) and are verified in
§A.6.10 from (RC). K := k² + k ≤ 2k².

#### A.6.1 (A) Lists
**Claim A.** For every class d ∈ U, except on elementary events: #{c ∈ L(d) : c killed} ≤ λ(κ + γε); hence
|Surv(d)| ≥ λ(1 − θ) and so |Surv(d)| ≥ λ′.

A killed c ∈ L(d) has Z_c = 1, or a selected pair partner, or is blocked by some R with |res(R)| ≥ 3. So
#killed ≤ Y₁ + Y₂ with

  Y₁ := Σ_{c∈L(d)} Z_c + Σ_{s∈𝓛} a_s·Sel(s),  a_s := #{c ∈ L(d) : s ∈ P(c)},
  Y₂ := #{(c, R) : c ∈ L(d), R ∈ 𝓡₃(c) ∪ 𝓡₄(c), res(R) ∖ {c} ⊂ Sel}.

*Y₁.* Weights: 0 ≤ a_s ≤ k by (K3); b := k. E Y₁ = Σ_{c∈L(d)} (ρ_c + p|P(c)|) = κλ **exactly**
(Σ_s a_s = Σ_{c∈L(d)} |P(c)|). (P1) with µ⁺ := κλ and t := γελ/2:
exponent t²/(2k(κλ + t/3)) = γ²ελ/(8k(ω + γ/6)) ≥ γ²ελ/(8k(ω₀ + 1)) ≥ s by (n4). So Y₁ ≤ κλ + γελ/2 except on one elementary event.

*Y₂, residues of size 3.* Family: index (c, R) with c ∈ L(d), R ∈ 𝓡₃(c); set res(R) ∖ {c} (a 2-set of
Sel-coordinates). Multiplicity: a 2-set {s, s′} occurs for ≤ k indices (R ⊃ {s, s′}, (K2); R determines c).
µ(∅) = p²·Σ_{c∈L(d)} d₃(c) ≤ p²·λ·ωλ²/2 = ε²ωλ/2 =: µ₀. µ({s}) = p·#{(c, R) : s ∈ R} ≤ p·k =: µ₁ by (K3) (R is a
live conflict through s with another member in L(d); R determines c). By (n5) e²µ₁ ≤ s, so τ₁ = s. (P4), i = 2:
count ≤ 2k·max(e²ε²ωλ/2, s)·s ≤ γελ/4 by (n5).

*Y₂, residues of size 4.* Family: (c, R), c ∈ L(d), R ∈ 𝓡₄(c); set res(R) ∖ {c} (a 3-set). Multiplicity ≤ k.
µ₀ := ε³ωλ/3 ≥ p³·λ·ωλ³/3. µ₁ := p²k, µ₂ := pk ((K3), (K2)). τ₁ = τ₂ = s by (n6). (P4), i = 3:
count ≤ 6k·max(e²ε³ωλ/3, s)·s² ≤ γελ/4 by (n6).

Together: #killed ≤ κλ + γελ/2 + γελ/4 + γελ/4. ∎

#### A.6.2 (B) Degrees: the claim
**Claim B.** For every c ∈ 𝓛 and j ∈ {2, 3, 4}, except on elementary events:
- (B-i)  X_j(c) ≥ (j − 1)(κ + ε)·d_j(c) − 6δ·εωλ^{j−1};
- (B-ii) S¹_{j+1}(c) ≤ j·d_{j+1}(c)·ε/λ + δ·εωλ^{j−1} (j ∈ {2, 3});
- (B-iii) S²₄(c) ≤ δ·εωλ (this term occurs for j = 2 only).

Claim B is proved for all c ∈ 𝓛; it is used (Lemma R6) only for c ∈ 𝓛′.

Fix c ∈ 𝓛 and j. A := 𝓡_j(c), d := d_j(c) = |A|. For R ∈ A: 𝓞(R) = res(R) ∖ {c}, |𝓞(R)| = j − 1.
N := ⋃_{R∈A} 𝓞(R). For c′ ∈ N: g(c′) := #{R ∈ A : c′ ∈ R} ∈ [1, k] by (K2). For a class f:
G(f) := #{R ∈ A : 𝓞(R) ∩ L(f) ≠ ∅} ∈ [0, k] by (K3); G(cl(c)) = 0. Two identities (Lemma D2):

  Σ_{c′∈N} g(c′) = (j − 1)·d,  Σ_{f∈U} G(f) = (j − 1)·d.   (A6.1)

By (A3.1): (j − 1)·d ≤ ωλ^{j−1}.

#### A.6.3 (B-i): causes and the deterministic inequality
A **cause** for R ∈ A is one of
- (z, c′) with c′ ∈ 𝓞(R); variable Z_{c′}; *true* if Z_{c′} = 1;
- (b, c′, s) with c′ ∈ 𝓞(R), s ∈ P(c′), s ≠ c; variable Sel(s); *true* if Sel(s) = 1;
- (u, c′, s) with c′ ∈ 𝓞(R), s ∈ L(cl(c′)) (s = c′ allowed); variable Sel(s); *true* if Sel(s) = 1;
  *effective* if moreover the class cl(c′) is clean.

(The condition s ≠ c in the causes of type b is necessary: for j = 2 the coefficient of Sel(c) would be
d₂(c), which is not bounded by k².)

A true cause (z, c′) or (b, c′, s) implies that c′ is killed (in the second case c′ is blocked by the live
conflict with residue {c′, s}). An effective cause (u, c′, s) implies that cl(c′) is clean. Let m_R be the
number of true causes of the types z, b plus the number of effective causes of type u, and m°_R ≥ m_R
the number of all true causes for R. Then, since 1[m ≥ 1] ≥ m − C(m, 2) for integers m ≥ 0:

  X_j(c) ≥ Σ_{R∈A} 1[m_R ≥ 1] ≥ Σ_{R∈A} m_R − Σ_{R∈A} C(m°_R, 2).   (A6.2)

*The first sum.* Σ_R m_R = Y^z + Y^b + Y^u_eff with
  Y^z := Σ_{c′∈N} g(c′)·Z_{c′},
  Y^b := Σ_{s∈𝓛, s≠c} h(s)·Sel(s),  h(s) := Σ_{c′∈N : s∈P(c′)} g(c′),
  Y^u_eff := Σ_{f∈U} G(f)·1[f clean]
(for clean f exactly one s ∈ L(f) is selected, so each R with a member c′ in L(f) has exactly one
effective cause (u, c′, s)). For a class f let n_f := |L(f) ∩ Sel| and β_f := #{s ∈ L(f) ∩ Sel : s blocked}.
Then 1[f clean] ≥ n_f − n_f(n_f − 1) − β_f (n_f = 0: 0 ≥ 0; n_f = 1: equality; n_f ≥ 2: the right side is ≤ 0).
So Y^u_eff ≥ Y^u − Dist₁ − Dist₂ with
  Y^u := Σ_{s∈𝓛} G(cl(s))·Sel(s),  Dist₁ := Σ_f G(f)·n_f(n_f − 1),  Dist₂ := Σ_f G(f)·β_f.

*The second sum.* C(m°_R, 2) is the number of unordered pairs of distinct true causes for R. Two distinct
causes for the same R have the same variable only in the cases {(b, c′, s), (b, c″, s)} with c′ ≠ c″, and
{(b, c′, s), (u, c″, s)} (then c″ ≠ c′, because s ∈ P(c′) is in another class than c′). Call these pairs
*degenerate*, the others *proper*. Deg := the number of (R, degenerate pair of true causes);
Over := the number of (R, proper pair of true causes).

**Lemma R3 (deterministic).** For every outcome: X_j(c) ≥ Y − Dist₁ − Dist₂ − Deg − Over, where
Y := Y^z + Y^b + Y^u is a linear form in the independent coordinates with coefficients in [0, K]:
the coefficient of Z_{c′} is g(c′) ≤ k, the coefficient of Sel(s) is h(s)·1[s ≠ c] + G(cl(s)) ≤ k² + k.

(h(s) ≤ k·#{c′ ∈ N : s ∈ P(c′)} ≤ k·k: such a c′ shares a live conflict with c and one with s, c ≠ s: (K4).)

#### A.6.4 (B-i): the expectation of Y
E Y^z + E Y^b = Σ_{c′∈N} g(c′)·(ρ_{c′} + p·|P(c′) ∖ {c}|) ∈ [(κ − p)·(j − 1)d, κ·(j − 1)d], because
ρ_{c′} + p|P(c′)| = κ and by (A6.1). E Y^u = p·Σ_f λ·G(f) = ε·(j − 1)·d, by |L(f)| = λ for all f ∈ U and (A6.1). So

  (j − 1)·d·(κ + ε − p) ≤ E Y ≤ (j − 1)·d·(κ + ε) ≤ ε(ω + 1)·ωλ^{j−1} =: µ⁺.   (A6.3)

(P2) with b := K, t := δεωλ^{j−1}: exponent t²/(2Kµ⁺) = δ²·εωλ^{j−1}/(2K(ω + 1)) ≥ δ²ελ/(18K) ≥ s by ω > 1/8
(ω/(ω + 1) ≥ 1/9) and (n7). So Y ≥ E Y − δεωλ^{j−1} except on one elementary event. And
(j − 1)·d·p ≤ ωλ^{j−1}·ε/λ ≤ δεωλ^{j−1} by (n3). Hence

  Y ≥ (j − 1)(κ + ε)·d − 2δ·εωλ^{j−1}.   (A6.4)

#### A.6.5 (B-i): Dist₁ (two selected candidates in one class)
Dist₁ = Σ_f 2G(f)·#{2-subsets of L(f) ∩ Sel}. Family: index (f, Q, r) with Q ⊂ L(f), |Q| = 2, 1 ≤ r ≤ 2G(f); set Q.
Multiplicity m := 2k. µ(∅) = Σ_f 2G(f)·C(λ, 2)·p² ≤ ε²·Σ_f G(f) ≤ ε²ωλ^{j−1} =: µ₀. µ({s}) = 2G(cl s)(λ − 1)p ≤ 2kε =: µ₁;
τ₁ = s by (n10). (P4), i = 2: Dist₁ ≤ 2k·2·max(e²ε²ωλ^{j−1}, s)·s ≤ δ·εωλ^{j−1} by (n10).

#### A.6.6 (B-i): Dist₂ (a selected candidate that is blocked)
A selected blocked s has a live R′ with s ∈ res(R′) ⊂ Sel. So Dist₂ ≤ Σ_{i=2}^{4} D^{(i)},
D^{(i)} := Σ_{s∈𝓛} G(cl s)·#{R′ ∈ 𝓡_i(s) : res(R′) ⊂ Sel}. Family for fixed i: index (s, R′, r) with s ∈ 𝓛,
R′ ∈ 𝓡_i(s), 1 ≤ r ≤ G(cl s); set res(R′) (an i-set of Sel-coordinates).
- Multiplicity: for an i-set Q, #{(s, R′, r)} ≤ Σ_{s∈Q} k·#{R′ : res(R′) = Q} ≤ i·k·k (K2). m := i·k².
- µ(∅) = p^i·Σ_s G(cl s)·d_i(s) ≤ p^i·(ωλ^{i−1}/(i − 1))·λ·Σ_f G(f) ≤ ε^i·ω·(j − 1)d ≤ ε²ω²λ^{j−1} =: µ₀
  (by (A3.1) for s, by Σ_{s∈𝓛} G(cl s) = λ·Σ_f G(f), and (A6.1)).
- µ({x}) = p^{i−1}·Σ_{R′∈𝓡_i(x)} Σ_{s∈res(R′)} G(cl s) ≤ p^{i−1}·d_i(x)·i·k ≤ ε^{i−1}·ω·k·i/(i − 1) ≤ 2kεω =: µ₁.
- |T| = 2 (i ≥ 3): µ(T) ≤ p^{i−2}·k·i·k ≤ 4k²p =: µ₂ (K2). |T| = 3 (i = 4): µ(T) ≤ p·k·4k = 4k²p =: µ₃.
- τ₁ = τ₂ = τ₃ = s by (n11).
(P4): D^{(i)} ≤ i·k²·i!·max(e²ε²ω²λ^{j−1}, s)·s^{i−1}, so
Dist₂ ≤ (4 + 18 + 96)·k²·max(e²ε²ω²λ^{j−1}, s)·s³ ≤ δ·εωλ^{j−1} by (n11).

#### A.6.7 (B-i): Deg and Over (two causes for one conflict)
*Deg.* Deg = Σ_{s≠c} q(s)·Sel(s), q(s) := #{(R, degenerate pair with variable Sel(s))}. For one R there are
at most C(3, 2) + 3·2 = 9 degenerate pairs with a given s, and R must have a member in P(s): q(s) ≤ 9k² =: b
((K4), (K2), as for h(s)). Σ_s q(s) ≤ Σ_R (Σ_{c′≠c″} |P(c′) ∩ P(c″)| + Σ_{(c′,c″), c′≠c″} |P(c′) ∩ L(cl c″)|) ≤ d·(3k + 6k)
by (K4) and (K3). So E Deg ≤ 9k·d·ε/λ ≤ 9kεωλ^{j−2} =: µ⁺. (P1′) with t := max(µ⁺, 8bs/3):
Deg ≤ 2µ⁺ + 24k²s ≤ δ·εωλ^{j−1} by (n12), except on one elementary event. (For j = 2: Deg = 0.)

*Over.* Family: index (R, {e, e′}) with R ∈ A and {e, e′} a proper pair of causes for R; set: the two
variables (a 2-subset of E). For R ∈ A let σ_R := Σ over the causes e of R of P(e true). Then
σ_R ≤ (j − 1)·κ [type z: ρ ≤ κ] + (j − 1)·κ [type b: p|P(c′)| ≤ κ] + (j − 1)·ε [type u: λp] ≤ 6κ + 3ε ≤ 6ε(1 + ω).
- µ(∅) ≤ Σ_R σ_R²/2 ≤ 18ε²(1 + ω)²·d ≤ 18ε²(1 + ω)²·ωλ^{j−1} =: µ₀.
- µ({v}) for one variable v: the number of (R, e) with e a cause for R with variable v is ≤ k if v = Z_{c′}
  (g(c′) ≤ k), and ≤ k² + k if v = Sel(s) (type b: c′ ∈ N ∩ P(s), ≤ k choices by (K4), then ≤ k conflicts R by (K2);
  type u: the R ∈ A with a member in L(cl s), ≤ k by (K3), and c′ is determined). For each (R, e) the other
  cause contributes ≤ σ_R. So µ({v}) ≤ (k² + k)·6ε(1 + ω) ≤ 12k²ε(1 + ω) =: µ₁; τ₁ = s by (n13).
- Multiplicity: for variables v ≠ v′: ≤ (k² + k) pairs (R, e) for v; in R at most 4 causes have the variable
  v′ (one of type z; or ≤ 3 of type b and ≤ 1 of type u). m := 8k².
(P4), i = 2: Over ≤ 8k²·2·max(e²·18ε²(1 + ω)²ωλ^{j−1}, s)·s ≤ δ·εωλ^{j−1} by (n13).

*Conclusion of (B-i).* Lemma R3, (A6.4) and §A.6.5–§A.6.7: X_j(c) ≥ (j − 1)(κ + ε)d − (2 + 1 + 1 + 1 + 1)δ·εωλ^{j−1}. ∎

#### A.6.8 (B-ii), (B-iii): shrinking conflicts
*(B-ii).* S¹_{j+1}(c) = Σ_{c′} g_{j+1}(c′)·Sel(c′) with g_{j+1}(c′) := #{R ∈ 𝓡_{j+1}(c) : c′ ∈ R} ≤ k (K2).
E S¹_{j+1} = p·j·d_{j+1}(c) ≤ εωλ^{j−1} =: µ⁺ by (A3.1). (P1) with b := k, t := δεωλ^{j−1}:
exponent ≥ δ²·εωλ^{j−1}/(2k(1 + δ/3)) ≥ δ²ελ/(24k) ≥ s by ω > 1/8 and (n8).
*(B-iii).* Family: index (R, Q), R ∈ 𝓡₄(c), Q ⊂ 𝓞(R), |Q| = 2; set Q. Multiplicity ≤ k ((K2) for the 3-set
{c} ∪ Q). µ(∅) = 3d₄(c)p² ≤ ε²ωλ =: µ₀. µ({c′}) = p·2·#{R ∈ 𝓡₄(c) : c′ ∈ R} ≤ 2kp =: µ₁; τ₁ = s by (n9). (P4), i = 2:
S²₄ ≤ 2k·max(e²ε²ωλ, s)·s ≤ δ·εωλ by (n9). ∎

#### A.6.9 Count of the elementary events
|E| = 2|𝓛| ≤ 2ℓ^{a+1}; 1 + |E| ≤ 3ℓ^{a+1}. Number of classes ≤ ℓ^a; number of pairs (c, j) ≤ 3ℓ^{a+1}.
- Claim A, per class: 1 (P1) + (1 + |E|) (P4, i = 2) + (1 + |E|)² (P4, i = 3) ≤ 3(1 + |E|)².
- Claim B, per (c, j): 1 (A6.4) + (1 + |E|) (Dist₁) + [(1 + |E|) + (1 + |E|)² + (1 + |E|)³] (Dist₂) + 1 (Deg)
  + (1 + |E|) (Over) + 1 (B-ii) + (1 + |E|) (B-iii) ≤ 8(1 + |E|)³.
Total ≤ ℓ^a·3(1 + |E|)² + 3ℓ^{a+1}·8(1 + |E|)³ ≤ 27·ℓ^{a+1}·(3ℓ^{a+1})³ = 729·ℓ^{4a+4}. Each has probability ≤ e^{−s} =
e^{−7}·ℓ^{−(4a+4)}. **Total failure probability ≤ 729·e^{−7} < 0.67 < 1.** By (P5) there is an outcome for which
Claim A (all classes) and Claim B (all c, j) hold.

#### A.6.10 The numerical conditions
All follow from (RC): ε·10⁷k²(1 + ω₀)³s³ ≤ 1 [E1], ελ ≥ 10¹⁰k²(1 + ω₀)s⁴ [E2′], 1/8 < ω ≤ ω₀, s ≥ 7, k ≥ 1,
γ = 10⁻², δ = 10⁻³, p = ε/λ ≤ 1/λ ≤ 10⁻¹⁰/k².

| id | needed inequality | follows from |
|---|---|---|
| n1 | θ ≤ 1/10 and 3κ + ε ≤ 1 | E1: ε(1 + ω₀) ≤ 10⁻⁷ |
| n2 | 11θ² ≤ γε | θ ≤ ε(1 + ω₀); E1: 11ε(1 + ω₀)² ≤ 10⁻² |
| n3 | 1/λ ≤ δ | E2′: λ ≥ 10¹⁰ |
| n4 | ελ ≥ 8k(ω₀ + 1)s/γ² = 8·10⁴·k(ω₀ + 1)s | E2′ |
| n5 | e²kεωs ≤ γ/4; 2ks² ≤ γελ/4; e²pk ≤ s | E1 (εkω₀s ≤ 10⁻⁷); E2′ (ελ ≥ 800ks²); p ≤ 10⁻¹⁰ |
| n6 | 2e²kε²ωs² ≤ γ/4; 6ks³ ≤ γελ/4; e²p²k ≤ s, e²pk ≤ s | E1; E2′ (ελ ≥ 2400ks³); p ≤ 10⁻¹⁰ |
| n7 | ελ ≥ 18Ks/δ² (K ≤ 2k²: 3.6·10⁷k²s) | E2′ |
| n8 | ελ ≥ 24ks/δ² = 2.4·10⁷ks | E2′ |
| n9 | 2e²kεs ≤ δ; 2ks² ≤ δεωλ (ω > 1/8: ελ ≥ 1.6·10⁴ks²); 2e²kp ≤ s | E1; E2′; p |
| n10 | 4e²kεs ≤ δ; 4ks² ≤ δεωλ (ελ ≥ 3.2·10⁴ks²); 2e²kε ≤ s | E1; E2′; E1 |
| n11 | 118e²k²εωs³ ≤ δ (i.e. εk²ω₀s³ ≤ 1.14·10⁻⁶); 118k²s⁴ ≤ δεωλ (ελ ≥ 9.44·10⁵k²s⁴); 2e²kεω ≤ s; 4e²k²p ≤ s | E1; E2′; E1; p ≤ 10⁻¹⁰/k² |
| n12 | 18kεωλ^{j−2} ≤ δεωλ^{j−1}/2 (λ ≥ 3.6·10⁴k); 24k²s ≤ δεωλ/2 (ελ ≥ 3.84·10⁵k²s) | E2′; E2′ |
| n13 | 288e²k²ε(1 + ω)²s ≤ δ (i.e. εk²(1 + ω₀)²s ≤ 4.6·10⁻⁷); 16k²s² ≤ δεωλ (ελ ≥ 1.28·10⁵k²s²); 12e²k²ε(1 + ω) ≤ s | E1; E2′; E1 |

How the two-part conditions are used: a bound of the form C·max(e²µ₀, s)·s^r ≤ B is implied by
C·e²µ₀·s^r ≤ B and C·s^{r+1} ≤ B. Example (n5): 2k·(e²ε²ωλ/2)·s = e²kε²ωλs ≤ γελ/4 ⇔ e²kεωs ≤ γ/4.
In (n11): 118k²·e²ε²ω²λ^{j−1}·s³ ≤ δεωλ^{j−1} ⇔ 118e²k²εωs³ ≤ δ. In (n13): 16k²·18e²ε²(1 + ω)²ωλ^{j−1}·s ≤ δεωλ^{j−1}
⇔ 288e²k²ε(1 + ω)²s ≤ δ. Whenever λ^{j−1} occurs on the right side of a condition "C·s^{r+1} ≤ δεωλ^{j−1}", it was
replaced by λ (λ^{j−1} ≥ λ).


### A.7 The weight recursion and the Round Lemma

**Lemma R6 (arithmetic).** Assume (RC), an outcome with Claim A and Claim B, and the new state of §A.5.2.
Then w′(c) ≤ ω′ = ω(1 − ε/2) for every c ∈ 𝓛′ (w′ computed in the new state with λ′).

*Proof.* Fix c ∈ 𝓛′; x_j := d_j(c)/λ^{j−1}, so Σ_{j=2}^{4} (j − 1)x_j = w(c) ≤ ω. By Lemma R0(c) and Claim B, for
j ∈ {2, 3, 4} (with d₅ := 0):

  d′_j(c) ≤ d_j(c)·(1 − (j − 1)(κ + ε)) + j·d_{j+1}(c)·ε/λ + 8δ·εωλ^{j−1}

(errors: 6δ from (B-i), δ from (B-ii), δ from (B-iii)). λ′ ≥ λ(1 − θ), so 1/λ′^{j−1} ≤ (1 − θ)^{−(j−1)}/λ^{j−1}:

  w′(c) = Σ_j (j − 1)·d′_j(c)/λ′^{j−1} ≤ Σ_j (j − 1)(1 − θ)^{−(j−1)}·[x_j(1 − (j − 1)(κ + ε)) + j·ε·x_{j+1} + 8δεω].

The shrink terms: Σ_{j=2}^{3} (j − 1)·j·ε·x_{j+1}·(1 − θ)^{−(j−1)} = Σ_{i=3}^{4} (i − 2)(i − 1)·ε·x_i·(1 − θ)^{−(i−2)}
≤ Σ_{i=3}^{4} (i − 1)x_i·(1 − θ)^{−(i−1)}·(i − 2)ε. Hence

  w′(c) ≤ Σ_{i=2}^{4} (i − 1)·x_i·(1 − θ)^{−(i−1)}·[1 − (i − 1)κ − ε] + 8δεω·Σ_{j=2}^{4} (j − 1)(1 − θ)^{−(j−1)}.

For m ∈ {1, 2, 3} and 0 ≤ θ ≤ 1/10 (n1): (1 − θ)^{−m} ≤ 1 + mθ + 11θ² (Taylor: the second derivative of
(1 − θ)^{−m} is ≤ 12·0.9^{−5} < 21). 0 ≤ 1 − mκ − ε ≤ 1 by (n1). So
(1 − θ)^{−m}(1 − mκ − ε) ≤ 1 − mκ − ε + mθ + 11θ² = 1 − ε + mγε + 11θ² ≤ 1 − ε + 4γε by (n2). The last sum is
≤ 6·0.9^{−3} < 8.3. Therefore

  w′(c) ≤ w(c)·(1 − ε + 4γε) + 67δ·εω ≤ ω·(1 − ε·(1 − 4γ − 67δ)) = ω·(1 − 0.893·ε) ≤ ω(1 − ε/2). ∎

**Round Lemma (R7).** *Let ℓ ≥ ℓ₀ and let (U, m, L, λ, ω) be a state with U ≠ ∅, 1/8 < ω ≤ ω₀, ℓ^{3/4} ≤ λ ≤ ℓ,
and ελ ≥ 10¹⁰k²(1 + ω₀)s⁴. Then there is a state (U′, m′, L′, λ′, ω′) with U′ ⊂ U, m′ an extension of m,
λ′ = ⌈λ(1 − εω − γε)⌉, ω′ = ω(1 − ε/2).*

*Proof.* §A.6.9 gives an outcome with Claims A and B. Claim A gives the lists L′(d) of size exactly λ′
(λ′ ≥ 1 because λ(1 − θ) > 0). Lemma R0(a): (J1), (J2). Lemma R6: (J3). ∎

(If U′ = ∅ the new state has no lists; then all later statements are vacuous and m′ is defined on all
classes.)


### A.8 The finish and the proof of STT

**Lemma F (counting finish; no probability).** Let U be a finite set of classes, L(d) (d ∈ U) pairwise
disjoint lists with |L(d)| ≥ λ ≥ 1, and (Q_ι)_{ι∈I} a finite family of sets, each a subset of ⋃_d L(d) with
at most one element in each list and with 2 ≤ |Q_ι|. If for every candidate c

  Σ_{ι : c ∈ Q_ι} (2/λ)^{|Q_ι| − 1} ≤ 1/2,

then there is a choice t(d) ∈ L(d) (d ∈ U) such that no Q_ι is a subset of t(U).

*Proof.* For J ⊂ U let 𝒯(J) be the set of maps t on J with t(d) ∈ L(d) such that no Q_ι is a subset of
t(J). Claim: |𝒯(J ∪ {d})| ≥ (λ/2)·|𝒯(J)| for all J ⊂ U and d ∈ U ∖ J. Strong induction on |J|. Every element of
𝒯(J ∪ {d}) restricts to an element of 𝒯(J). For t ∈ 𝒯(J) and c ∈ L(d) the extension t ∪ {d ↦ c} is not in
𝒯(J ∪ {d}) only if some Q_ι ∋ c has Q_ι ∖ {c} ⊂ t(J). So

  |𝒯(J ∪ {d})| ≥ Σ_{c∈L(d)} (|𝒯(J)| − Σ_{ι : c∈Q_ι} #{t ∈ 𝒯(J) : Q_ι ∖ {c} ⊂ t(J)}).

Fix ι with c ∈ Q_ι and let F be the set of classes of Q_ι ∖ {c}; |F| = |Q_ι| − 1 ≥ 1. If F ⊄ J the count is 0.
If F ⊂ J: t ↦ t|_{J∖F} is injective on {t ∈ 𝒯(J) : Q_ι ∖ {c} ⊂ t(J)} (the values on F are prescribed) and maps into
𝒯(J ∖ F); and |𝒯(J)| ≥ (λ/2)^{|F|}·|𝒯(J ∖ F)| by the induction hypothesis applied |F| times (to sets of size
< |J|). So the count is ≤ (2/λ)^{|Q_ι|−1}·|𝒯(J)|, the inner sum is ≤ |𝒯(J)|/2, and
|𝒯(J ∪ {d})| ≥ |L(d)|·|𝒯(J)|/2. With |𝒯(∅)| = 1: |𝒯(U)| ≥ (λ/2)^{|U|} > 0. ∎

**Proof of Theorem STT.** Let k, a ≥ 1 (Remark (R1) of §1), α = 1/200, ℓ₀ as in §A.4.2, ℓ ≥ ℓ₀, S with (Q0)–(Q4).
Initial state Σ₀ (§A.3.4) with λ₀ = ℓ, ω₀. By induction on i ≤ T there are states Σ_i = (U_i, m_i, L_i, λ_i, ω_i)
with the scheduled λ_i, ω_i, with m_{i+1} extending m_i, or U_i = ∅ for some i ≤ T: for i < T and U_i ≠ ∅ the
hypotheses of the Round Lemma hold by Lemma S(a), (c), (d).
*Case U_i = ∅ for some i ≤ T.* Then m_i is defined on all classes, m_i(d) ∈ L₀(d), and by (J1) no conflict
is inside its image. Lemma D1.
*Case U_T ≠ ∅.* In Σ_T: ω_T ≤ 1/8, so for every listed c, with λ := λ_T:
Σ_{R∈𝓡 : c∈res(R)} (2/λ)^{|res(R)|−1} = 2d₂(c)/λ + 4d₃(c)/λ² + 8d₄(c)/λ³ ≤ (8/3)·w(c) ≤ 1/3 ≤ 1/2.
Lemma F for the lists L_T(d), d ∈ U_T, and the family (res(R))_{R∈𝓡} (Lemma D2) gives t with no residue
inside t(U_T). Define s := m_T on classes ∖ U_T and s := t on U_T. If a conflict R were a subset of
s(classes) = M ∪ t(U_T), then R ∖ M ⊂ t(U_T) ⊂ 𝓛, so R is live and res(R) ⊂ t(U_T): contradiction. Lemma D1. ∎


### A.9 Where the factor log ℓ is consumed, and why the process does not die

One round with cap ω: every listed candidate has first-order kill mass exactly κ = εω, so a list keeps
the fraction 1 − κ − γε. A conflict of residue size j through c is destroyed with first-order mass
(j − 1)(κ + ε): κ per other member for the kills, ε per other member because the member's class is served.
The kills exactly pay for the smaller normalisation λ′^{j−1}; the serving gives the decay; the shrinking
of larger conflicts gives back (j − 2)/(j − 1) of it, and the weights (j − 1) in w are chosen so that the
net factor is 1 − ε for every size. So

  w ↦ w·(1 − ε + O(γε + δε)),  λ ↦ λ·(1 − εω − γε).

The total relative loss of the lists is exp(−Σ_i εω_i·(1 + o(1))). With the true decay rate ε this sum is
≈ ω₀; with the scheduled rate ε/2 it is ≤ 2ω₀, and the proof uses 1 − x ≥ e^{−2x}, which gives e^{−4ω₀}. **This is
the only place where the size of ω₀ = 6α·log ℓ matters:** e^{−4ω₀} = ℓ^{−24α}. The lists shrink by a *power*
of ℓ, not by a constant factor, and the theorem survives because ℓ^{1−24α} is still a positive power of ℓ:
λ_T ≥ ℓ^{3/4}. All concentration steps need ελ_T ≥ polylog(ℓ) (E2) and ε·polylog(ℓ) ≤ 1 (E1); with
ε = ℓ^{−1/3} both hold. If the degrees were α·ℓ·(log ℓ)^{1+η}, the lists would shrink faster than every power
of ℓ and the argument would fail. The present schedule needs ε·ℓ^{1−24α} → ∞ faster than polylog(ℓ), i.e.
1 − 24α > 1/3, i.e. α < 1/36 (a schedule with decay rate close to ε and a sharper estimate of 1 − x would
allow a larger α; the published theorem [DP] also has an unspecified small α).
The number of rounds is T ≤ 1 + (2/ε)·log(8ω₀) = O(ℓ^{1/3}·log log ℓ). Errors do not accumulate beyond the
schedule: each round is an existence statement from the invariants (J1)–(J3) and |L(d)| = λ_i alone, and
the local bounds (K2)–(K4) are inherited deterministically with the same k.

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
  (24 Aug 2026). (Journal data from Crossref; journal PDF not seen. Not used in the present proof; source
  of the method and of the second route, §1.)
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
- [Maz] L. Mazur, repository `lechmazur/erdos_1194`, https://github.com/lechmazur/erdos_1194 (April–May 2026):
  a Lean proof of the lower bound a_n > n²/(2·log 2·(log n − log log n + B)) for infinitely many n. (Read by an
  agent of the project for the literature search; the Lean proof was not re-checked by us.)
- [PVE] A. Pollington, C. Vanden Eynden, The integers as differences of a sequence, Canad. Math. Bull.
  24(4) (1981), 497–499.
- [Ruz] I. Z. Ruzsa, Sidon sets from Erdős and Turán to yesterday, J. London Math. Soc. 114(3) (2026),
  e70702, DOI 10.1112/jlms.70702. (Data from the publisher's PDF.)
- Forum page of Erdős problem 1194: https://www.erdosproblems.com/1194 (read 2026-11-29; comments dated
  23 April – 3 May 2026). Its lower bounds are not checked by us and not used.

## Provenance and change log

Provenance. The text was produced by AI agents (Claude, Anthropic) under the direction of the GitHub user
`schulzee`. Version 1: an author agent wrote the argument of §3–§6 and the architecture of §2 and §7; an
editor agent wrote the account; four AI referee passes (on Lemma 1 and §7 in an earlier version; on the
argument of §3–§6 in its first write-up; on the cited paper [DP]; on version 1 as a whole); a fifth agent
made the novelty search. Version 2: a further author agent wrote the direct proof of Theorem STT and its
application (Lemma C, Lemma 4⁺, Lemma APP) with a simulation program; a further referee agent checked that
text and wrote its own programs; an editing agent assembled this file. The internal working files of
these agents are not part of the repository.

**Changes of version 2.** Sources: (V1) version 1 of this file, `paper/v1/`; (S) the proof text of Theorem
STT (13 sections, not in the repository), refereed once. **The assembled text was not refereed.** No
argument was changed on purpose. Every change against (V1) and (S):

Against (V1):
1. Header, status words: rewritten for version 2.
2. §0: the notation paragraph (D\* removed; §1 and Appendix A have their own notation); "Theorem 1
   (proved)" in place of "(proved, using the cited Theorem DP)"; the paragraph on the external result;
   the sentence on the lower bound (now cites the Lean proof of [Maz]; the bound is stated in its exact
   form); in "Earlier work" the source of the logarithmic gain; the structure paragraph.
3. §1 (the cited theorem, its definitions, its implicit assumptions (H1)–(H8)) is replaced by the
   statement of Theorem STT, remarks, the source of the method and the second route.
4. §2, constants: α := 1/200 (was: the constant of the cited theorem); D\* removed; k, a, ℓ₀ introduced;
   C₁ has the same formula 2·10¹⁰/(αθ) and now the value 2.4·10¹⁴; the list of examples for N\* is extended
   by the inequalities of §5. Stage Lemma: "using Theorem STT" in the title. Statement not changed.
5. §3: the last paragraph (why H₀ cannot be given to the theorem directly) now refers to hypothesis (Q4)
   of Theorem STT. §4: no change.
6. §5 (application of the cited theorem: trimmed set Ω″, bipartite graph, 12 verification items) is
   replaced by the application of Theorem STT. From (V1) §5 it keeps: D := ⌊D₀/4⌋; the three degree
   computations (items 6, 7, 8 there), word for word with H′ for H, now inside the proof of Lemma APP;
   the sentence on the forward reference to Lemma 5; the last step (Lemma 2, B ⊂ Q). Not kept: the
   trimming to exactly h candidates (referee of (S), issue 2: not necessary, Ω″ := Ω′) and the items
   1–5, 9–12.
7. §6: "whatever matching Theorem DP returns" is now "whatever transversal Theorem STT returns". No other
   change. §7: no change (C₁ and N\* have their new values; the condition (ii) and the constant C are as
   written).
8. §8, §9: rewritten for version 2. References: [Maz] added; the note at [DP] changed.

Against (S):
9. (S) §1 → §1: "for all integers k, a ≥ 0" and "an integer ℓ₀ ≥ 0" in place of "k, a ∈ ℕ", "ℓ₀ ∈ ℕ" (in (S), ℕ
   contains 0; here ℕ = {1, 2, …}). The comparison with the draft Lean statement and Remark (R5) (values
   of k, a, ℓ for the application; they are in §2 and §5 here) are not included. Remarks (R1)–(R4) are
   kept; in (R1) the words on Lean are removed. The paragraph on the source of the method is rewritten
   from the introduction of (S).
10. (S) §2–§9 → §A.2–§A.9, word for word, with these changes: section numbers §x → §A.x and equation
    numbers (3.1), (6.1)–(6.4) → (A3.1), (A6.1)–(A6.4); the sample space has no letter (was Ω, which is the
    set of candidates in §3); the title of (P4) (was "Lemma T", the name of the lemma of §4); "in this
    appendix" for "in this file"; one wrong cross-reference corrected (ℓ₀ is fixed in §A.4.2, not §A.4.3);
    "(Remark (R1) of §1)"; the citation [DP] in the last paragraph of §A.9.
11. (S) §5.4 (a comparison with an internal plan of the project) is replaced by
    §A.5.4, which keeps its three mathematical remarks.
12. Referee of (S), issue 5: two sentences added (after Claim B in §A.6.2: for which c the claim is
    used; in §A.6.3: why s ≠ c is necessary in the causes of type b). Issue 6: in the proof of Lemma
    R0(c) the words "(𝓛′ ⊂ Surv)" and, after the proof, the note on a chosen candidate with Z = 1.
13. §A.1 is new (conventions; warning that the notation of the appendix is local).
14. (S) §10 → §5, with these changes. Names: the text refers to the lemmas of this file directly
    (was: by the name of an internal file). Letters, to avoid collisions with §4–§6: a quadruple is R, R₁, R₂ (was Q,
    Q₁, Q₂; Q is pt(Ω′) here); the covering set is Z (was Y; Y(u) is the quantity of §6); the union in
    type (4,4) is U (was S; S is the transversal here). "(T2)" for "(P3)" (the same statement with equal
    probabilities). No trimming (issue 2): Ω′, H′ in place of Ω″, H″; "(Q1), lists" now reads "at least
    D₀/2 ≥ D kept candidates (Lemma 4(a))" (was: "exactly h ≥ D candidates in Ω″"); Remark (2) of (S)
    §10.3 (on Ω″) removed. Issue 4: the paragraph "The outcome" (one outcome for Lemma 4(a)–(g), Lemma
    4⁺(h), (i) and Lemma 5 together; 9/40 + 1/4 < 1); the statement of Lemma 4⁺ says "≥ 1 − 9/40" (was:
    "≥ 1 − 9/40 ≥ 3/4"). (Q1), degrees: (S) refers to the items 6, 7, 8 of (V1) §5; here they are written
    out (change 6). The end of the proof of Lemma APP (S := s(I), and why S contains no element of H₀) is
    written out; in (S) it is one sentence after the lemma. The introduction of §5 is rewritten from (S)
    §10.1.
15. Not included from (S): §11 (simulation; its summary is in §9 and the program is in `tests/`), §12
    (work plan for a formalization), §13 (self-assessment of the author: 85 % for the proof of Theorem
    STT, 85 % for the application). Not applied from the referee of (S): issues 1, 3, 9 (they concern the
    draft Lean statements), issue 7 (a remark on the cases i = 0 and T = 0 of Lemma S(c)) and issue 8
    (the total of §A.6.9 is ≤ 675·ℓ^{4a+4}; 729 is a valid upper bound).
16. The LaTeX version (`erdos1194_upper_bound.tex`) was made by hand from this file. This file is the
    reference text.

**Changes of version 1** (before the publication of version 1; details in `paper/v1/`): the 12 fixes of
the last referee of version 1 were applied; names of internal working files were removed; context
paragraphs and references were added. None of these edits was refereed.
