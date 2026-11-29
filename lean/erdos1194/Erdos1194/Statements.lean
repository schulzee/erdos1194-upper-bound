import Erdos1194.Defs

/-!
# Erdős 1194, upper side: the frozen statements (version 3)

This file contains statements only (`def … : Prop`).  It has no proof and no `sorry`.
For every statement: `FREEZE.md` gives the place in the paper, the faithfulness argument and the
freeze level.  Only the lead changes this file; every change gets a line in
the change log of `FREEZE.md`.
-/

namespace Erdos1194Log

open Finset

/- ## 0. The final statement -/

/-- The target: a perfect difference set of positive integers with `a_n ≤ C n^3 / log n`, `n ≥ 2`.
Same vocabulary and same shape as `Erdos1194.erdos_1194.variants.greedy_upper_bound`. -/
def MainStatement : Prop :=
  ∃ A : Set ℕ, Erdos1194.IsPerfectDifferenceSetInt A ∧ ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    ∀ a, Erdos1194.IsLargerElement A n a → (a : ℝ) ≤ C * (n : ℝ) ^ 3 / Real.log n

/- ## 1. The Stage Lemma and Theorem R (milestone M1) -/

/-- The Stage Lemma with all numerical parameters as arguments:
`C₁` (size of the block), `Nstar` (threshold), `σ` (exponent of the invariant, paper: 6/5),
`τ` (exponent of the increment, paper: 23/20). -/
def StageLemma (C₁ : ℝ) (Nstar : ℕ) (σ τ : ℝ) : Prop :=
  ∀ N : ℕ, Nstar ≤ N → ∀ P : ℕ, C₁ * (N : ℝ) ^ 3 / Real.log N ≤ P → P ≤ N ^ 4 →
  ∀ A : Finset ℤ, (∀ a ∈ A, 0 ≤ a ∧ a < P) → IsSidon A → A.card ≤ 2 * N →
    (∀ u : ℤ, u ≠ 0 → (rep A u : ℝ) ≤ (N : ℝ) ^ σ) →
  ∀ I : Finset ℤ, (∀ d ∈ I, 1 ≤ d ∧ d ≤ 2 * N ∧ d ∉ diffs A) →
  ∀ L : ℤ, (A = ∅ → L = 0) → (∀ a ∈ A, a + P + 1 ≤ L) → L ≤ 3 * P →
  ∃ B : Finset ℤ, (∀ b ∈ B, 0 ≤ b ∧ b < P) ∧
    IsSidon B ∧ B.card = 2 * I.card ∧                                    -- (S1)
    (∀ d : ℤ, 1 ≤ d → d ≤ 2 * N → (d ∈ diffs B ↔ d ∈ I)) ∧              -- (S2)
    Disjoint (diffs B) (diffs A) ∧                                       -- (S3)
    ∀ u : ℤ, u ≠ 0 →                                                     -- (S4)
      (rep (A ∪ B.image (fun b => b + L)) u : ℝ) ≤ rep A u + (N : ℝ) ^ τ

/-- The conditions on the exponents that Theorem R needs.  The last one is inequality (iv) of the
paper: `1/(1-2^{-τ}) ≤ 2^σ`. -/
def StageParams (σ τ : ℝ) : Prop :=
  0 < τ ∧ τ ≤ σ ∧ 1 / (1 - (2 : ℝ) ^ (-τ)) ≤ (2 : ℝ) ^ σ

/-- Theorem R of the paper: the Stage Lemma gives the main statement. -/
def TheoremR : Prop :=
  ∀ (C₁ : ℝ) (Nstar : ℕ) (σ τ : ℝ), 0 < C₁ → StageParams σ τ →
    StageLemma C₁ Nstar σ τ → MainStatement

/-- L1.  Lemma 1 (far block), parts (a) and (b).  `M` is an upper bound for `A`. -/
def FarBlock : Prop :=
  ∀ (A B : Finset ℤ) (P L M : ℤ), IsSidon A → (∀ a ∈ A, 0 ≤ a ∧ a ≤ M) →
    IsSidon B → (∀ b ∈ B, 0 ≤ b ∧ b < P) → Disjoint (diffs A) (diffs B) →
    M + max P M + 1 ≤ L →
    IsSidon (A ∪ B.image (fun b => b + L)) ∧ Disjoint A (B.image (fun b => b + L)) ∧
    ∀ x ∈ diffs (A ∪ B.image (fun b => b + L)), 0 < x →
      x ∈ diffs A ∨ x ∈ diffs B ∨ max (P - 1) M < x

/-- L2.  Basic facts on `rep` and `diffs` (`rep_mono`, `diffs_mono` are proved in `Defs.lean`). -/
def RepBasics : Prop :=
  (∀ (X : Finset ℤ) (t u : ℤ), rep (X.image (fun x => x + t)) u = rep X u) ∧
  (∀ (X : Finset ℤ) (t : ℤ), diffs (X.image (fun x => x + t)) = diffs X) ∧
  (∀ (X : Finset ℤ) (t : ℤ), IsSidon X → IsSidon (X.image (fun x => x + t))) ∧
  (∀ (X : Finset ℤ), ∀ x ∈ diffs X, -x ∈ diffs X) ∧
  (∀ (X : Finset ℤ) (u : ℤ), (diffs X ∩ (diffs X).image (fun x => x + u)).card ≤ rep X u) ∧
  (∀ (X : Finset ℤ), IsSidon X → (diffs X).card = X.card * (X.card - 1))

/-- L3.  The schedule: `N_j = 2^j N₀`, the block sizes `P_j`, and the inequalities (i)–(iv) of §7
of the paper.  The constant `1.01` is the one of the paper; `Limit` accepts any constant. -/
def Schedule : Prop :=
  ∀ (C₁ : ℝ) (Nstar : ℕ) (σ τ : ℝ), 0 < C₁ → StageParams σ τ →
    ∃ N₀ : ℕ, Nstar ≤ N₀ ∧ 8 ≤ N₀ ∧ ∃ P : ℕ → ℕ, ∀ j : ℕ,
      C₁ * (Nseq N₀ j : ℝ) ^ 3 / Real.log (Nseq N₀ j) ≤ P j ∧
      P j ≤ Nseq N₀ j ^ 4 ∧
      (P j : ℝ) ≤ 1.01 * C₁ * (Nseq N₀ j : ℝ) ^ 3 / Real.log (Nseq N₀ j) ∧
      5 * P j < P (j + 1) ∧
      2 * Nseq N₀ j + 1 ≤ P j ∧
      ∑ i ∈ range (j + 1), (Nseq N₀ i : ℝ) ^ τ ≤ (Nseq N₀ (j + 1) : ℝ) ^ σ

/-- L4a.  One step `j - 1 → j` of the construction (`N = N_{j-1}`, `N' = N_j`). -/
def StageStep : Prop :=
  ∀ (C₁ : ℝ) (Nstar : ℕ) (σ τ : ℝ), StageLemma C₁ Nstar σ τ →
  ∀ (N N' P P' : ℕ) (K : ℝ) (A : Finset ℤ), N' = 2 * N → 1 ≤ N → Nstar ≤ N' →
    C₁ * (N' : ℝ) ^ 3 / Real.log N' ≤ P' → P' ≤ N' ^ 4 → 3 * P < P' → 2 * N' + 1 ≤ P' →
    K ≤ (N' : ℝ) ^ σ → StageInv N P K A →
    ∃ A' : Finset ℤ, A ⊆ A' ∧ StageInv N' P' (K + (N' : ℝ) ^ τ) A' ∧
      ∀ m ∈ diffs A', 0 < m → m ∉ diffs A → (N' : ℤ) < m

/-- L4b.  The limit: a sequence of stages with the invariant gives the main statement.
The last hypothesis is (R5). -/
def Limit : Prop :=
  ∀ (c : ℝ) (N₀ : ℕ) (P : ℕ → ℕ) (K : ℕ → ℝ) (A : ℕ → Finset ℤ), 8 ≤ N₀ →
    (∀ j, (P j : ℝ) ≤ c * (Nseq N₀ j : ℝ) ^ 3 / Real.log (Nseq N₀ j)) →
    (∀ j, A j ⊆ A (j + 1)) →
    (∀ j, StageInv (Nseq N₀ j) (P j) (K j) (A j)) →
    (∀ j, ∀ m ∈ diffs (A (j + 1)), 0 < m → m ∉ diffs (A j) → (Nseq N₀ (j + 1) : ℤ) < m) →
    MainStatement

/- ## 2. The conflict system (milestone M2; deterministic) -/

/-- The constant of Lemma 3(d): the number of patterns of a relation in a triple, `6^4`. -/
def K_tri : ℕ := 1296

/-- The constant of Lemma 3(e): the number of patterns of a relation in a quadruple, `8^4`. -/
def K_quad : ℕ := 4096

/-- The classes are in `[1, 2N]`. -/
def StageData.ClassRange (D : StageData) : Prop := ∀ d ∈ D.I, 1 ≤ d ∧ d ≤ 2 * (D.N : ℤ)

/-- C0.  Lemma 2 (transversals). -/
def TransversalLemma : Prop :=
  ∀ D : StageData, (∀ d ∈ D.I, 1 ≤ d ∧ d ≤ 2 * D.N ∧ d ∉ diffs D.A) →
  ∀ S : Finset (ℤ × ℤ), S ⊆ D.Cand → (∀ d ∈ D.I, ∃! c, c ∈ S ∧ c.1 = d) →
    (∀ R ∈ D.H0, ¬ R ⊆ S) →
    (∀ b ∈ pts S, 0 ≤ b ∧ b < D.P) ∧
    IsSidon (pts S) ∧ (pts S).card = 2 * D.I.card ∧
    (∀ d : ℤ, 1 ≤ d → d ≤ 2 * D.N → (d ∈ diffs (pts S) ↔ d ∈ D.I)) ∧
    Disjoint (diffs (pts S)) (diffs D.A)

/-- C1.  Lemma 3(a): sizes and classes of the members of `H₀`. -/
def H0Structure : Prop :=
  ∀ D : StageData, ∀ R ∈ D.H0, 2 ≤ R.card ∧ R.card ≤ 4 ∧ DistinctClasses R

/-- C1.  Lemma 3(b): the pairs of `H₀`, and the number of partners. -/
def H0Pairs : Prop :=
  ∀ D : StageData, D.ClassRange →
    (∀ c ∈ D.Cand, ∀ c' ∈ D.Cand, c.1 ≠ c'.1 → (({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0 ↔
      ¬ G1 D.Phi0 {c, c'})) ∧
    (∀ c ∈ D.Cand, ∀ f : ℤ, (D.Cand.filter (fun c' => c'.1 = f ∧
      ({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0)).card ≤ 4 * D.Phi0.card) ∧
    (∀ c ∈ D.Cand, (D.H0.filter (fun R => c ∈ R ∧ R.card = 2)).card ≤ 4 * D.n * D.Phi0.card)

/-- C1.  Lemma 3(c): a member of `H₀` of size 3 or 4 satisfies (g1) and carries a non-trivial
relation `x₁ + x₄ = x₂ + x₃` that uses a point of every member. -/
def H0Relation : Prop :=
  ∀ D : StageData, D.ClassRange → ∀ R ∈ D.H0, 3 ≤ R.card →
    G1 D.Phi0 R ∧
    ∃ x₁ ∈ pts R, ∃ x₂ ∈ pts R, ∃ x₃ ∈ pts R, ∃ x₄ ∈ pts R, x₁ + x₄ = x₂ + x₃ ∧
      ¬ ((x₁ = x₂ ∧ x₃ = x₄) ∨ (x₁ = x₃ ∧ x₂ = x₄)) ∧
      ∀ c ∈ R, ∃ x ∈ pt c, x = x₁ ∨ x = x₂ ∨ x = x₃ ∨ x = x₄

/-- C2.  The generic pattern count: tuples of candidates that are determined by a pattern, the
classes and the base points of the free members. -/
def PatternCount : Prop :=
  ∀ (m : ℕ) (Pat : Type) [Fintype Pat] [DecidableEq Pat] (I : Finset ℤ) (W : ℕ)
    (free : Finset (Fin m)) (F : Finset (Fin m → ℤ × ℤ)) (pat : (Fin m → ℤ × ℤ) → Pat),
    (∀ t ∈ F, ∀ i, (t i).1 ∈ I) →
    (∀ t ∈ F, ∀ i ∈ free, 0 ≤ (t i).2 ∧ (t i).2 < W) →
    (∀ t ∈ F, ∀ t' ∈ F, pat t = pat t' → (∀ i, (t i).1 = (t' i).1) →
      (∀ i ∈ free, (t i).2 = (t' i).2) → t = t') →
    F.card ≤ Fintype.card Pat * I.card ^ m * W ^ free.card

/-- C3.  Lemma 3(d): triples of `H₀`. -/
def H0Triples : Prop :=
  ∀ D : StageData, D.ClassRange →
    (∀ c ∈ D.Cand, (D.H0.filter (fun R => c ∈ R ∧ R.card = 3)).card ≤ K_tri * D.n ^ 2 * D.Wn) ∧
    (∀ c ∈ D.Cand, ∀ c' ∈ D.Cand, c ≠ c' →
      (D.H0.filter (fun R => c ∈ R ∧ c' ∈ R ∧ R.card = 3)).card ≤ K_tri * D.n)

/-- C3.  Lemma 3(e): quadruples of `H₀`. -/
def H0Quads : Prop :=
  ∀ D : StageData, D.ClassRange →
    (∀ c ∈ D.Cand, (D.H0.filter (fun R => c ∈ R ∧ R.card = 4)).card ≤ 8 * D.n ^ 3 * D.Wn ^ 2) ∧
    (∀ c ∈ D.Cand, ∀ c' ∈ D.Cand, c ≠ c' →
      (D.H0.filter (fun R => c ∈ R ∧ c' ∈ R ∧ R.card = 4)).card ≤ K_quad * D.n ^ 2 * D.Wn) ∧
    (∀ c ∈ D.Cand, ∀ c' ∈ D.Cand, ∀ c'' ∈ D.Cand, c ≠ c' → c ≠ c'' → c' ≠ c'' →
      (D.H0.filter (fun R => c ∈ R ∧ c' ∈ R ∧ c'' ∈ R ∧ R.card = 4)).card ≤ K_quad * D.n)

/-- C4.  Lemma 3(f), first part: common partners of two candidates with disjoint point sets. -/
def H0CommonPartners : Prop :=
  ∀ D : StageData, D.ClassRange → ∀ K₀ : ℕ,
    (∀ u : ℤ, u ≠ 0 → (D.Phi0 ∩ D.Phi0.image (fun x => x + u)).card ≤ K₀) →
    ∀ c₁ ∈ D.Cand, ∀ c₂ ∈ D.Cand, Disjoint (pt c₁) (pt c₂) →
      (D.Cand.filter (fun c₃ => ({c₁, c₃} : Finset (ℤ × ℤ)) ∈ D.H0 ∧
        ({c₂, c₃} : Finset (ℤ × ℤ)) ∈ D.H0)).card ≤ 16 * D.n * K₀ + 4 * D.Phi0.card

/-- C4.  Lemma 3(f), second part: the codegree of `Φ₀`. -/
def Phi0Codegree : Prop :=
  ∀ D : StageData, ∀ u : ℤ, u ≠ 0 →
    (D.Phi0 ∩ D.Phi0.image (fun x => x + u)).card ≤ rep D.A u + 8 * D.N + 2

/-- C5 (first item; a corollary of Lemma 3(e)).  Quadruples through `c` that meet the class `f`
in another candidate. -/
def H0QuadsClass : Prop :=
  ∀ D : StageData, D.ClassRange → ∀ c ∈ D.Cand, ∀ f : ℤ,
    (D.H0.filter (fun R => c ∈ R ∧ R.card = 4 ∧ ∃ c' ∈ R, c' ≠ c ∧ c'.1 = f)).card
      ≤ K_quad * D.n ^ 2 * D.Wn ^ 2

/-- The constant of Lemma C: `(6·16)^2` patterns. -/
def K_ct : ℕ := 9216

/-- C5, Lemma C of STT_PROOF §10.2 (refereed: correct).  For two candidates with disjoint
point sets: the number of 3-sets `T` of candidates that form a quadruple of `H₀` with each of
them. -/
def H0CommonTriples : Prop :=
  ∀ D : StageData, D.ClassRange → ∀ c₁ ∈ D.Cand, ∀ c₂ ∈ D.Cand, Disjoint (pt c₁) (pt c₂) →
    ((D.Cand.powersetCard 3).filter (fun T => c₁ ∉ T ∧ c₂ ∉ T ∧
      insert c₁ T ∈ D.H0 ∧ insert c₂ T ∈ D.H0)).card
      ≤ K_ct * (D.n ^ 3 * D.Wn + D.n ^ 2 * D.Wn ^ 2)

/- ## 3. Thinning and application (milestones M3, M5) -/

/-- The parameters of the thinning: `θ` (`D₀ = N^θ`), the constants of Lemma 4(d),(e),(f)
(`k₁`, paper: 100; `k₂`, paper: 2·10⁴), of the new items (h) (`kh`, STT_PROOF §10.3: 6·10⁶) and
(i) (`ki`, STT_PROOF §10.3: 7·10⁷), and of Lemma 4(g) (`cg`). -/
structure ThinParams where
  θ : ℝ
  k₁ : ℕ
  k₂ : ℕ
  kh : ℕ
  ki : ℕ
  cg : ℝ

/-- The values of PAPER_G (θ, k₁, k₂, cg) and of STT_PROOF §10.3 (kh, ki). -/
noncomputable def paperThin : ThinParams := ⟨1 / 60, 100, 20000, 6000000, 70000000, 60000⟩

/-- The constant `k` for the Star Transversal Theorem in the application (STT_PROOF §10.4). -/
def paperK : ℕ := 70000000

/-- The exponent `a` for the Star Transversal Theorem in the application (STT_PROOF §10.4). -/
def paperA : ℕ := 61

namespace StageData

variable (D : StageData) (T : ThinParams) (Ω' : Finset (ℤ × ℤ))

/-- Lemma 4(a): every class has between `D₀/2` and `2D₀` kept candidates. -/
def ThinSizes : Prop :=
  ∀ d ∈ D.I, D.D0 T.θ / 2 ≤ ((Ω'.filter (fun c => c.1 = d)).card : ℝ) ∧
    ((Ω'.filter (fun c => c.1 = d)).card : ℝ) ≤ 2 * D.D0 T.θ

/-- Lemma 4(b): no two distinct kept candidates have a common point. -/
def ThinNoCommonPoint : Prop := ∀ c ∈ Ω', ∀ c' ∈ Ω', c ≠ c' → Disjoint (pt c) (pt c')

/-- Lemma 4(c): kept partners of a candidate. -/
def ThinPartners : Prop :=
  ∀ c ∈ D.Cand, ((Ω'.filter (fun c' => ({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0)).card : ℝ) ≤
    Real.exp 2 * (4 * D.n * D.Phi0.card) * (D.D0 T.θ / D.W) + 40 * Real.log D.N

/-- Lemma 4(d): kept partners in one class. -/
def ThinPartnersInClass : Prop :=
  ∀ c ∈ D.Cand, ∀ f : ℤ,
    (Ω'.filter (fun c' => c'.1 = f ∧ ({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0)).card ≤ T.k₁

/-- Lemma 4(e): common kept partners of two kept candidates. -/
def ThinCommonPartners : Prop :=
  ∀ c₁ ∈ Ω', ∀ c₂ ∈ Ω', c₁ ≠ c₂ →
    (Ω'.filter (fun c₃ => ({c₁, c₃} : Finset (ℤ × ℤ)) ∈ D.H0 ∧
      ({c₂, c₃} : Finset (ℤ × ℤ)) ∈ D.H0)).card ≤ T.k₁

/-- Lemma 4(f): triples of `H′` through two candidates. -/
def ThinTriples2 : Prop :=
  ∀ c ∈ D.Cand, ∀ c' ∈ D.Cand, c ≠ c' →
    ((D.H' Ω').filter (fun R => c ∈ R ∧ c' ∈ R ∧ R.card = 3)).card ≤ T.k₁

/-- Lemma 4(f): quadruples of `H′` through three candidates. -/
def ThinQuads3 : Prop :=
  ∀ c ∈ D.Cand, ∀ c' ∈ D.Cand, ∀ c'' ∈ D.Cand, c ≠ c' → c ≠ c'' → c' ≠ c'' →
    ((D.H' Ω').filter (fun R => c ∈ R ∧ c' ∈ R ∧ c'' ∈ R ∧ R.card = 4)).card ≤ T.k₁

/-- Lemma 4(f): quadruples of `H′` through two candidates. -/
def ThinQuads2 : Prop :=
  ∀ c ∈ D.Cand, ∀ c' ∈ D.Cand, c ≠ c' →
    ((D.H' Ω').filter (fun R => c ∈ R ∧ c' ∈ R ∧ R.card = 4)).card ≤ T.k₂

/-- Lemma 4(f): triples of `H′` through one candidate. -/
def ThinTriples1 : Prop :=
  ∀ c ∈ D.Cand, ((D.H' Ω').filter (fun R => c ∈ R ∧ R.card = 3)).card ≤ T.k₂

/-- Lemma 4(g): quadruples of `H′` through one candidate. -/
def ThinQuads1 : Prop :=
  ∀ c ∈ D.Cand, (((D.H' Ω').filter (fun R => c ∈ R ∧ R.card = 4)).card : ℝ) ≤
    T.cg * (Real.exp 2 * 8 * (D.n : ℝ) ^ 3 * D.D0 T.θ ^ 3 / D.W + 40 * Real.log D.N)

/-- New item (h) (STT_PROOF §10.3): quadruples of `H′` through a kept candidate that meet a class
in another candidate. -/
def ThinQuadsClass : Prop :=
  ∀ c ∈ Ω', ∀ f : ℤ,
    ((D.H' Ω').filter (fun R => c ∈ R ∧ R.card = 4 ∧ ∃ c' ∈ R, c' ≠ c ∧ c'.1 = f)).card ≤ T.kh

/-- New item (i) (STT_PROOF §10.3): the generalised common degree of two kept candidates. -/
def ThinCommonDeg : Prop :=
  ∀ c₁ ∈ Ω', ∀ c₂ ∈ Ω', c₁ ≠ c₂ →
    (Ω'.filter (fun x => x ≠ c₁ ∧ x ≠ c₂ ∧ (∃ R ∈ D.H' Ω', c₁ ∈ R ∧ x ∈ R) ∧
      ∃ R ∈ D.H' Ω', c₂ ∈ R ∧ x ∈ R)).card ≤ T.ki

/-- The conclusion of Lemma 4 for a set `Ω'` of kept candidates, with the new items (h), (i). -/
structure ThinnedGood : Prop where
  sizes : D.ThinSizes T Ω'
  noCommonPoint : ThinNoCommonPoint Ω'
  partners : D.ThinPartners T Ω'
  partnersInClass : D.ThinPartnersInClass T Ω'
  commonPartners : D.ThinCommonPartners T Ω'
  triples2 : D.ThinTriples2 T Ω'
  quads3 : D.ThinQuads3 T Ω'
  quads2 : D.ThinQuads2 T Ω'
  triples1 : D.ThinTriples1 T Ω'
  quads1 : D.ThinQuads1 T Ω'
  quadsClass : D.ThinQuadsClass T Ω'
  commonDeg : D.ThinCommonDeg T Ω'

end StageData

/-- M3 output (Lemma 4 and Lemma 5 together, after the choice of an outcome): a thinned set of
candidates with all properties of Lemma 4 and with the invariant bound of Lemma 5. -/
def ThinnedExists (T : ThinParams) (σ τ : ℝ) : Prop :=
  ∀ C₁ : ℝ, 0 < C₁ → ∃ Nstar : ℕ, ∀ D : StageData, D.Hyp C₁ Nstar σ → D.I.Nonempty →
    ∃ Ω' : Finset (ℤ × ℤ), Ω' ⊆ D.Cand ∧ D.ThinnedGood T Ω' ∧
      ∀ u : ℤ, u ≠ 0 →
        (rep (D.A ∪ (pts Ω').image (fun b => b + D.L)) u : ℝ) ≤ rep D.A u + (D.N : ℝ) ^ τ

/-- A1.  The thinned system gives a star system that satisfies the hypotheses of the Star
Transversal Theorem.  `α`, `ℓ₀` are the constants that the Star Transversal Theorem returns for
`k`, `a`; the constants `C₁`, `Nstar` are chosen after them. -/
def Application (T : ThinParams) (σ : ℝ) (k a : ℕ) : Prop :=
  ∀ (α : ℝ) (ℓ₀ : ℕ), 0 < α → ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ Nstar : ℕ,
    ∀ D : StageData, D.Hyp C₁ Nstar σ → D.I.Nonempty →
    ∀ Ω' : Finset (ℤ × ℤ), Ω' ⊆ D.Cand → D.ThinnedGood T Ω' →
      ∃ (S : StarSystem (ℤ × ℤ) ℤ) (ℓ : ℕ), S.cl = Prod.fst ∧ S.cand ⊆ Ω' ∧ S.classes = D.I ∧
        (∀ R ∈ D.H0, R ⊆ S.cand → R ∈ S.conf) ∧ S.Admissible k a α ℓ₀ ℓ

/- ## 4. The Star Transversal Theorem (milestone M4) -/

/-- The Star Transversal Theorem (version 3: with `[Nonempty V]`; the version without it is false
for `V = Empty`, `K = Unit`, see `not_starTransversalTheoremV1`).  `k` bounds all codegree-type numbers, `a` bounds the number of
classes by `ℓ^a`.  The constants `α`, `ℓ₀` depend on `k`, `a` only. -/
def StarTransversalTheorem : Prop :=
  ∀ k a : ℕ, ∃ α : ℝ, 0 < α ∧ ∃ ℓ₀ : ℕ,
    ∀ (V K : Type) [DecidableEq V] [DecidableEq K] [Nonempty V] (S : StarSystem V K) (ℓ : ℕ),
      S.Admissible k a α ℓ₀ ℓ → ∃ s : K → V, S.IsGoodTransversal s

/-- S1.  The counting finish (no probability).  Version 3: with `[Nonempty V]`; the version without
it is false, see `not_countingFinishV1`. -/
def CountingFinish : Prop :=
  ∀ (V K : Type) [DecidableEq V] [DecidableEq K] [Nonempty V] (S : StarSystem V K) (ℓ : ℕ),
    1 ≤ ℓ →
    (∀ d ∈ S.classes, ℓ ≤ (S.list d).card) →
    (∀ c ∈ S.cand, ∑ R ∈ S.conf.filter (fun R => c ∈ R), (2 / (ℓ : ℝ)) ^ (R.card - 1) ≤ 1 / 2) →
    ∃ s : K → V, S.IsGoodTransversal s

/- ## 5. The assembly -/

/-- M3 + M5 interface: the Star Transversal Theorem gives the Stage Lemma for suitable constants.
The paper has `σ = 6/5`, `τ = 23/20`. -/
def StageFromStar (σ τ : ℝ) : Prop :=
  StarTransversalTheorem → ∃ (C₁ : ℝ) (Nstar : ℕ), 0 < C₁ ∧ StageLemma C₁ Nstar σ τ

end Erdos1194Log
