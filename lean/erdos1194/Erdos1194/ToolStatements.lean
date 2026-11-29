import Erdos1194.ProbStatements
import Erdos1194.Tails

/-!
# Erdős 1194, upper side: statements of the second wave (version 1 of 2026-11-29)

Statements only (`def … : Prop`); no proof, no `sorry`.

* Probability toolkit: `BernsteinUpper`, `BernsteinUpperSimple`, `BernsteinLower` (tools (P1), (P1′),
  (P2) of STT_PROOF §2), `LemmaT` ((P4) there; Lemma T of PAPER_G §4).
* Asymptotic inequalities: `AsymPowLog`, `AsymExp`, `StageNumerics` (module F1).
* The items of Lemma 4: `ThinItem` and `Lemma4Items`.  Items (a)–(g) are PAPER_G Lemma 4; items
  (h), (i) are STT_PROOF §10.3 (Lemma 4⁺).
-/

namespace Erdos1194Log

open Finset Erdos207 Erdos207.FiniteLaw
open scoped NNReal

/- ## 1. Probability toolkit -/

/-- (P1): Bernstein upper tail for `X = Σ a_i·1[bit i]`, `0 ≤ a_i ≤ b`, `E X ≤ μ`:
`P(X ≥ E X + t) ≤ exp(-t² / (2b(μ + t/3)))`. -/
def BernsteinUpper : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (p : I → ℝ≥0) (hp : ∀ i, p i ≤ 1) (a : I → ℝ)
    (b μ t : ℝ), 0 < b → (∀ i, 0 ≤ a i ∧ a i ≤ b) → ∑ i, a i * (p i : ℝ) ≤ μ → 0 < t →
    ((independentBits p hp).probability
      (fun ω => (∑ i, a i * (p i : ℝ)) + t ≤ wsum a ω) : ℝ) ≤
      Real.exp (-(t ^ 2) / (2 * b * (μ + t / 3)))

/-- (P1′): if `t ≥ μ` then `P(X ≥ μ + t) ≤ exp(-3t/(8b))`. -/
def BernsteinUpperSimple : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (p : I → ℝ≥0) (hp : ∀ i, p i ≤ 1) (a : I → ℝ)
    (b μ t : ℝ), 0 < b → (∀ i, 0 ≤ a i ∧ a i ≤ b) → ∑ i, a i * (p i : ℝ) ≤ μ → 0 < t → μ ≤ t →
    ((independentBits p hp).probability (fun ω => μ + t ≤ wsum a ω) : ℝ) ≤
      Real.exp (-(3 * t) / (8 * b))

/-- (P2): lower tail, `P(X ≤ E X - t) ≤ exp(-t² / (2bμ))`. -/
def BernsteinLower : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (p : I → ℝ≥0) (hp : ∀ i, p i ≤ 1) (a : I → ℝ)
    (b μ t : ℝ), 0 < b → (∀ i, 0 ≤ a i ∧ a i ≤ b) → ∑ i, a i * (p i : ℝ) ≤ μ → 0 < t →
    ((independentBits p hp).probability
      (fun ω => wsum a ω ≤ (∑ i, a i * (p i : ℝ)) - t) : ℝ) ≤
      Real.exp (-(t ^ 2) / (2 * b * μ))

/-- (P4), Lemma T.  A family `F j`, `j ∈ S`, of `i`-subsets of the coordinates, every set at most
`m` times; `mu l` bounds the conditional means for the sets `T` with `l` elements.  Then, except
with probability `(1 + |I|)^(i-1)·e^{-s}`, at most `m·i!·Π_{l<i} max(e²·mu l, s)` members are
selected. -/
def LemmaT : Prop :=
  ∀ (I J : Type) [Fintype I] [DecidableEq I] [DecidableEq J] (p : I → ℝ≥0) (hp : ∀ e, p e ≤ 1)
    (S : Finset J) (F : J → Finset I) (i m : ℕ) (mu : ℕ → ℝ) (s : ℝ),
    1 ≤ i → (∀ j ∈ S, (F j).card = i) →
    (∀ X : Finset I, (S.filter (fun j => F j = X)).card ≤ m) →
    (∀ T : Finset I, T.card < i →
      ∑ j ∈ S.filter (fun j => T ⊆ F j), ∏ e ∈ F j \ T, (p e : ℝ) ≤ mu T.card) →
    1 ≤ s →
    ((independentBits p hp).probability (fun ω =>
        (m : ℝ) * i.factorial * ∏ l ∈ Finset.range i, max (Real.exp 2 * mu l) s <
          ((S.filter (fun j => F j ⊆ selectedByBits ω)).card : ℝ)) : ℝ) ≤
      (1 + (Fintype.card I : ℝ)) ^ (i - 1) * Real.exp (-s)

/- ## 2. Asymptotic inequalities (module F1) -/

/-- Normal form: `c·N^a·(log N)^b ≤ c'·N^a'·(log N)^b'` for large `N`, if `a < a'` and `c' > 0`. -/
def AsymPowLog : Prop :=
  ∀ c c' a a' b b' : ℝ, 0 < c' → a < a' → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    c * (N : ℝ) ^ a * Real.log N ^ b ≤ c' * (N : ℝ) ^ a' * Real.log N ^ b'

/-- `exp(-c·N^b) ≤ N^(-m)` for large `N`, if `c, b > 0`. -/
def AsymExp : Prop :=
  ∀ c b m : ℝ, 0 < c → 0 < b → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    Real.exp (-(c * (N : ℝ) ^ b)) ≤ (N : ℝ) ^ (-m)

/-- The numerical facts of PAPER_G §3–§4 on the data of a stage, for `N ≥ N*(C₁, θ)`. -/
def StageNumerics : Prop :=
  ∀ C₁ σ θ : ℝ, 0 < C₁ → 0 < θ → θ < 1 → ∃ Nstar : ℕ, ∀ D : StageData, D.Hyp C₁ Nstar σ →
    3 ≤ D.N ∧ 1 ≤ Real.log D.N ∧
    0.99 * (D.P : ℝ) ≤ D.W ∧
    (D.N : ℝ) ^ 3 / D.W ≤ 1.02 * Real.log D.N / C₁ ∧
    (D.Phi0.card : ℝ) ≤ 4.1 * (D.N : ℝ) ^ 2 ∧
    D.n ≤ 2 * D.N ∧
    D.D0 θ ≤ D.W ∧
    ((D.keepProb θ : ℝ≥0) : ℝ) = D.D0 θ / D.W

/- ## 3. The items of Lemma 4 -/

/-- One item of Lemma 4: for `N ≥ N*(C₁)` the property `E` of the kept set fails with probability
at most `ε`. -/
def ThinItem (T : ThinParams) (σ ε : ℝ) (E : StageData → Finset (ℤ × ℤ) → Prop) : Prop :=
  ∀ C₁ : ℝ, 0 < C₁ → ∃ Nstar : ℕ, ∀ D : StageData, D.Hyp C₁ Nstar σ → D.I.Nonempty →
    ((D.thinLaw T.θ).probability (fun ω => ¬ E D (D.kept ω)) : ℝ≥0) ≤ ε

/-- T4a: Lemma 4(a). -/
def Lemma4a (T : ThinParams) (σ : ℝ) : Prop :=
  ThinItem T σ (1 / 40) (fun D Ω' => D.ThinSizes T Ω')

/-- T4b: Lemma 4(b). -/
def Lemma4b (T : ThinParams) (σ : ℝ) : Prop :=
  ThinItem T σ (1 / 40) (fun _ Ω' => StageData.ThinNoCommonPoint Ω')

/-- T4c: Lemma 4(c). -/
def Lemma4c (T : ThinParams) (σ : ℝ) : Prop :=
  ThinItem T σ (1 / 40) (fun D Ω' => D.ThinPartners T Ω')

/-- T4d: Lemma 4(d). -/
def Lemma4d (T : ThinParams) (σ : ℝ) : Prop :=
  ThinItem T σ (1 / 40) (fun D Ω' => D.ThinPartnersInClass T Ω')

/-- T4e: Lemma 4(e), on the event (b). -/
def Lemma4e (T : ThinParams) (σ : ℝ) : Prop :=
  ThinItem T σ (1 / 40) (fun D Ω' => StageData.ThinNoCommonPoint Ω' → D.ThinCommonPartners T Ω')

/-- T4f, first half: triples through two and quadruples through three candidates. -/
def Lemma4f3 (T : ThinParams) (σ : ℝ) : Prop :=
  ThinItem T σ (1 / 80) (fun D Ω' => D.ThinTriples2 T Ω' ∧ D.ThinQuads3 T Ω')

/-- T4f, second half: quadruples through two candidates and triples through one candidate, on the
event of the first half. -/
def Lemma4f2 (T : ThinParams) (σ : ℝ) : Prop :=
  ThinItem T σ (1 / 80) (fun D Ω' => D.ThinTriples2 T Ω' → D.ThinQuads3 T Ω' →
    D.ThinQuads2 T Ω' ∧ D.ThinTriples1 T Ω')

/-- T4g: Lemma 4(g), on the event "quadruples through two candidates". -/
def Lemma4g (T : ThinParams) (σ : ℝ) : Prop :=
  ThinItem T σ (1 / 40) (fun D Ω' => D.ThinQuads2 T Ω' → D.ThinQuads1 T Ω')

/-- T4h: new item (h), on the event "quadruples through two candidates". -/
def Lemma4h (T : ThinParams) (σ : ℝ) : Prop :=
  ThinItem T σ (1 / 40) (fun D Ω' => D.ThinQuads2 T Ω' → D.ThinQuadsClass T Ω')

/-- T4i: new item (i), on the events (b), (e), (f). -/
def Lemma4i (T : ThinParams) (σ : ℝ) : Prop :=
  ThinItem T σ (1 / 40) (fun D Ω' => StageData.ThinNoCommonPoint Ω' →
    D.ThinCommonPartners T Ω' → D.ThinTriples1 T Ω' → D.ThinQuads2 T Ω' → D.ThinCommonDeg T Ω')

end Erdos1194Log
