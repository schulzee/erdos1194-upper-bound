import Mathlib
import FormalConjectures.ErdosProblems.«1194»

/-!
# Erdős 1194, upper side `a_n ≤ C n^3 / log n`: definitions

Every definition that crosses a module boundary is in this file.  The file has no `sorry`.
The statements are in `Erdos1194/Statements.lean`; the paper-to-Lean table is in `FREEZE.md`.

Conventions.  The construction works with finite sets of integers (`Finset ℤ`); the final set is a
`Set ℕ` (formal-conjectures vocabulary).  `Real.log` is the natural logarithm.
-/

namespace Erdos1194Log

open Finset

/- ## 1. Layer 1 vocabulary -/

/-- Sidon property, additive form: `a + d = b + c` only trivially. -/
def IsSidon (X : Finset ℤ) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X, a + d = b + c → (a = b ∧ c = d) ∨ (a = c ∧ b = d)

instance : DecidablePred IsSidon := fun X => by unfold IsSidon; infer_instance

/-- `𝒟(X)`: the set of differences of two distinct elements. -/
def diffs (X : Finset ℤ) : Finset ℤ := X.offDiag.image (fun p => p.1 - p.2)

/-- `r_X(u)`: the number of `(x₁,x₂,x₃,x₄)`, `x₁ ≠ x₂`, `x₃ ≠ x₄`, `(x₁-x₂)-(x₃-x₄) = u`. -/
def rep (X : Finset ℤ) (u : ℤ) : ℕ :=
  ((X.offDiag ×ˢ X.offDiag).filter (fun q => (q.1.1 - q.1.2) - (q.2.1 - q.2.2) = u)).card

/-- `N_j = 2^j N₀`. -/
def Nseq (N₀ j : ℕ) : ℕ := 2 ^ j * N₀

theorem Nseq_succ (N₀ j : ℕ) : Nseq N₀ (j + 1) = 2 * Nseq N₀ j := by
  unfold Nseq; ring

theorem Nseq_pos {N₀ : ℕ} (h : 1 ≤ N₀) (j : ℕ) : 1 ≤ Nseq N₀ j := by
  unfold Nseq
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by positivity) (by omega))

theorem le_Nseq (N₀ j : ℕ) : N₀ ≤ Nseq N₀ j := by
  unfold Nseq
  exact Nat.le_mul_of_pos_left _ (by positivity)

theorem mem_diffs {X : Finset ℤ} {x : ℤ} :
    x ∈ diffs X ↔ ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ a - b = x := by
  unfold diffs
  simp only [mem_image, mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb, hab⟩, h⟩
    exact ⟨a, ha, b, hb, hab, h⟩
  · rintro ⟨a, ha, b, hb, hab, h⟩
    exact ⟨a, b, ⟨ha, hb, hab⟩, h⟩

theorem diffs_mono {X Y : Finset ℤ} (h : X ⊆ Y) : diffs X ⊆ diffs Y := by
  intro x hx
  rw [mem_diffs] at hx ⊢
  obtain ⟨a, ha, b, hb, hab, e⟩ := hx
  exact ⟨a, h ha, b, h hb, hab, e⟩

/-- `r` is non-decreasing in the set (no Sidon hypothesis). -/
theorem rep_mono {X Y : Finset ℤ} (h : X ⊆ Y) (u : ℤ) : rep X u ≤ rep Y u := by
  unfold rep
  refine card_le_card fun q hq => ?_
  simp only [mem_filter, mem_product, mem_offDiag] at hq ⊢
  exact ⟨⟨⟨h hq.1.1.1, h hq.1.1.2.1, hq.1.1.2.2⟩, ⟨h hq.1.2.1, h hq.1.2.2.1, hq.1.2.2.2⟩⟩, hq.2⟩

@[simp] theorem rep_empty (u : ℤ) : rep ∅ u = 0 := by simp [rep]

@[simp] theorem diffs_empty : diffs ∅ = ∅ := by simp [diffs]

theorem isSidon_empty : IsSidon ∅ := by
  intro a ha; simp at ha

/-- The invariant (R1)–(R4) after the stage with parameters `N = N_j`, `P = P_j`; `K = κ_j`. -/
structure StageInv (N P : ℕ) (K : ℝ) (A : Finset ℤ) : Prop where
  /-- (R1), first part. -/
  sidon : IsSidon A
  /-- (R1), second part: `|A_j| ≤ 2 N_{j+1} = 4 N_j`. -/
  card : A.card ≤ 4 * N
  /-- (R2): `[1, N_{j+1}] ⊆ 𝒟(A_j)`, `N_{j+1} = 2 N_j`. -/
  cov : ∀ m : ℤ, 1 ≤ m → m ≤ 2 * N → m ∈ diffs A
  /-- (R3): `r_{A_j}(u) ≤ κ_j` for `u ≠ 0`. -/
  cod : ∀ u : ℤ, u ≠ 0 → (rep A u : ℝ) ≤ K
  /-- (R4): `A_j ⊆ [0, 3 P_j]`. -/
  bd : ∀ a ∈ A, 0 ≤ a ∧ a ≤ 3 * P

/- ## 2. One stage: candidates and the conflict system `H₀` -/

/-- The data of one stage. -/
structure StageData where
  N : ℕ
  P : ℕ
  A : Finset ℤ
  I : Finset ℤ
  L : ℤ

/-- The points of the candidate `c = (d, z)`: `z` and `z + d`. -/
def pt (c : ℤ × ℤ) : Finset ℤ := {c.2, c.2 + c.1}

/-- The points of a set of candidates. -/
def pts (S : Finset (ℤ × ℤ)) : Finset ℤ := S.biUnion pt

/-- The candidates of `S` have pairwise distinct classes. -/
def DistinctClasses (S : Finset (ℤ × ℤ)) : Prop := ∀ c ∈ S, ∀ c' ∈ S, c.1 = c'.1 → c = c'

/-- Condition (g1) for the forbidden set `Φ`. -/
def G1 (Φ : Finset ℤ) (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → ∀ x ∈ pt c, ∀ x' ∈ pt c', x - x' ∉ Φ

/-- (g1) and (g2).  The paper uses the word "good" only for sets with pairwise distinct classes. -/
def Good (Φ : Finset ℤ) (S : Finset (ℤ × ℤ)) : Prop := G1 Φ S ∧ IsSidon (pts S)

/-- A bad set: pairwise distinct classes, and not good. -/
def Bad (Φ : Finset ℤ) (S : Finset (ℤ × ℤ)) : Prop := DistinctClasses S ∧ ¬ Good Φ S

instance : DecidablePred DistinctClasses := fun S => by unfold DistinctClasses; infer_instance
instance (Φ : Finset ℤ) : DecidablePred (G1 Φ) := fun S => by unfold G1; infer_instance
instance (Φ : Finset ℤ) : DecidablePred (Good Φ) := fun S => by unfold Good; infer_instance
instance (Φ : Finset ℤ) : DecidablePred (Bad Φ) := fun S => by unfold Bad; infer_instance

namespace StageData

variable (D : StageData)

/-- `W = P - 2N` (an integer; it is positive in every application). -/
def W : ℤ := (D.P : ℤ) - 2 * D.N

/-- `Φ₀ = 𝒟(A) ∪ [-2N, 2N]`. -/
def Phi0 : Finset ℤ := diffs D.A ∪ Finset.Icc (-(2 * (D.N : ℤ))) (2 * D.N)

/-- The candidates `Ω = I × [0, W)`; the first component is the class. -/
def Cand : Finset (ℤ × ℤ) := D.I ×ˢ Finset.Ico 0 D.W

/-- `H₀`: the minimal bad sets of candidates. -/
def H0 : Finset (Finset (ℤ × ℤ)) :=
  D.Cand.powerset.filter (fun S => Bad D.Phi0 S ∧ ∀ T ∈ S.ssubsets, Good D.Phi0 T)

/-- The hypotheses of the Stage Lemma on the data of a stage. -/
structure Hyp (C₁ : ℝ) (Nstar : ℕ) (σ : ℝ) : Prop where
  hN : Nstar ≤ D.N
  hPlo : C₁ * (D.N : ℝ) ^ 3 / Real.log D.N ≤ D.P
  hPhi : D.P ≤ D.N ^ 4
  hA : ∀ a ∈ D.A, 0 ≤ a ∧ a < D.P
  sidon : IsSidon D.A
  card : D.A.card ≤ 2 * D.N
  cod : ∀ u : ℤ, u ≠ 0 → (rep D.A u : ℝ) ≤ (D.N : ℝ) ^ σ
  hI : ∀ d ∈ D.I, 1 ≤ d ∧ d ≤ 2 * D.N ∧ d ∉ diffs D.A
  hL0 : D.A = ∅ → D.L = 0
  hL : ∀ a ∈ D.A, a + D.P + 1 ≤ D.L
  hL3 : D.L ≤ 3 * D.P

/-- The conclusion (S1)–(S4) of the Stage Lemma, with the exponent `τ` of the increment. -/
def Concl (τ : ℝ) : Prop :=
  ∃ B : Finset ℤ, (∀ b ∈ B, 0 ≤ b ∧ b < D.P) ∧
    IsSidon B ∧ B.card = 2 * D.I.card ∧
    (∀ d : ℤ, 1 ≤ d → d ≤ 2 * D.N → (d ∈ diffs B ↔ d ∈ D.I)) ∧
    Disjoint (diffs B) (diffs D.A) ∧
    ∀ u : ℤ, u ≠ 0 →
      (rep (D.A ∪ B.image (fun b => b + D.L)) u : ℝ) ≤ rep D.A u + (D.N : ℝ) ^ τ

/-- `n = |I|`, the number of classes. -/
def n : ℕ := D.I.card

/-- `W` as a natural number. -/
def Wn : ℕ := D.W.toNat

/-- `H′`: the members of `H₀` inside a set `Ω′` of kept candidates. -/
def H' (Ω' : Finset (ℤ × ℤ)) : Finset (Finset (ℤ × ℤ)) := D.H0.filter (fun R => R ⊆ Ω')

/-- `D₀ = N^θ`. -/
noncomputable def D0 (θ : ℝ) : ℝ := (D.N : ℝ) ^ θ

end StageData

/- ## 3. The abstract star system -/

/-- A star system: candidates, each in one class; conflicts are sets of 2, 3 or 4 candidates of
pairwise different classes. -/
structure StarSystem (V K : Type) [DecidableEq V] [DecidableEq K] where
  cl : V → K
  cand : Finset V
  classes : Finset K
  conf : Finset (Finset V)
  conf_sub : ∀ S ∈ conf, S ⊆ cand
  conf_card : ∀ S ∈ conf, 2 ≤ S.card ∧ S.card ≤ 4
  conf_inj : ∀ S ∈ conf, Set.InjOn cl (S : Set V)

namespace StarSystem

variable {V K : Type} [DecidableEq V] [DecidableEq K] (S : StarSystem V K)

/-- The list of a class. -/
def list (d : K) : Finset V := S.cand.filter (fun c => S.cl c = d)

/-- `d_j(c)`: number of conflicts of size `j` through `c`. -/
def deg (j : ℕ) (c : V) : ℕ := (S.conf.filter (fun R => c ∈ R ∧ R.card = j)).card

/-- Number of conflicts that contain the set `T`. -/
def codeg (T : Finset V) : ℕ := (S.conf.filter (fun R => T ⊆ R)).card

/-- (Q3) Number of conflicts through `c` that meet the class `f` in another candidate. -/
def classDeg (c : V) (f : K) : ℕ :=
  (S.conf.filter (fun R => c ∈ R ∧ ∃ c' ∈ R, c' ≠ c ∧ S.cl c' = f)).card

/-- (Q4) Number of candidates that share a conflict with `c₁` and a conflict with `c₂`. -/
def commonDeg (c₁ c₂ : V) : ℕ :=
  (S.cand.filter (fun x => x ≠ c₁ ∧ x ≠ c₂ ∧ (∃ R ∈ S.conf, c₁ ∈ R ∧ x ∈ R) ∧
    ∃ R ∈ S.conf, c₂ ∈ R ∧ x ∈ R)).card

/-- A conflict-free transversal: one candidate of each class, no conflict inside. -/
def IsGoodTransversal (s : K → V) : Prop :=
  (∀ d ∈ S.classes, s d ∈ S.list d) ∧ ∀ R ∈ S.conf, ¬ R ⊆ S.classes.image s

/-- The hypotheses of the Star Transversal Theorem for the list size `ℓ`. -/
def Admissible (k a : ℕ) (α : ℝ) (ℓ₀ ℓ : ℕ) : Prop :=
  ℓ₀ ≤ ℓ ∧ S.classes.card ≤ ℓ ^ a ∧
  (∀ d ∈ S.classes, ℓ ≤ (S.list d).card) ∧
  (∀ c ∈ S.cand, ∀ j : ℕ, 2 ≤ j → j ≤ 4 →
    (S.deg j c : ℝ) ≤ α * (ℓ : ℝ) ^ (j - 1) * Real.log ℓ) ∧
  (∀ T : Finset V, T ⊆ S.cand → 2 ≤ T.card → S.codeg T ≤ k) ∧
  (∀ c ∈ S.cand, ∀ f : K, S.classDeg c f ≤ k) ∧
  (∀ c₁ ∈ S.cand, ∀ c₂ ∈ S.cand, c₁ ≠ c₂ → S.commonDeg c₁ c₂ ≤ k)

end StarSystem

/- ## 4. Sanity examples (kernel-checked by `decide`) -/

example : rep {0, 1, 3} 1 = 4 := by decide
example : rep {0, 1, 3} 7 = 0 := by decide
example : diffs {0, 1, 3} = {-3, -2, -1, 1, 2, 3} := by decide
example : IsSidon {0, 1, 3} := by decide
example : ¬ IsSidon {0, 1, 2} := by decide
example : pt (3, 5) = {5, 8} := by decide
example : pts {(3, 5), (1, 10)} = {5, 8, 10, 11} := by decide
example : DistinctClasses {(3, 5), (1, 10)} := by decide
example : ¬ DistinctClasses {(3, 5), (3, 10)} := by decide
-- (g1) fails: the difference 10 - 8 = 2 is forbidden
example : ¬ G1 {2} {(3, 5), (1, 10)} := by decide
example : G1 {100} {(3, 5), (1, 10)} := by decide
-- (g2) fails: 5, 8, 11, 12 with 8 - 5 = 11 - 8
example : Bad ∅ {(3, 5), (1, 11)} := by decide
example : ¬ Bad ∅ {(3, 5), (1, 20)} := by decide
-- two candidates of one class are neither good-with-distinct-classes nor bad
example : ¬ Bad ∅ {(3, 5), (3, 6)} := by decide

end Erdos1194Log
