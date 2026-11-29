import Erdos1194.ToolStatements

/-!
# Erdős 1194, upper side: the interface of the Star Transversal Theorem (module M4)

Definitions and statements (`def … : Prop`) of STT_PROOF §3–§8.  No proof, no `sorry`.
(The only proof term is `min_le_left` inside `State.law`.)

Sections of this file and of the paper proof:

* §1  constants and schedule (STT_PROOF §4.1), `ScheduleLemma` (§4.2–§4.3);
* §2  trimmed systems (§3.1), states, live conflicts, residues, weights (§3.2);
* §3  `LocalBounds` (§3.3);
* §4  the random experiment of one round (§5.1–§5.2), `RoundDeterministic` (§5.3);
* §5  the numerical conditions (n1)–(n13) (§6.10), `Numerics`;
* §6  the quantities of §6.2–§6.8 and the tail statements `ClaimA`, `ClaimShrink`,
      `DestroyInequality`, `ExpectY`, `Dist1`, `Dist2`, `DegOver`;
* §7  `WeightRecursion`, `RoundLemma` (§7).

Conventions.  A state is a record of total functions; the values of `m` on unserved classes and
of `L` on served classes have no meaning.  All counts of conflicts are counts of LIVE CONFLICTS
(indexed by the conflict, not by its residue).  The constants are `α = 1/200`, `γ = 1/100`,
`δ = 1/1000`.
-/

namespace Erdos1194Log

open Finset Erdos207 Erdos207.FiniteLaw
open scoped NNReal

namespace STT

/- ## 1. Constants and schedule (STT_PROOF §4) -/

/-- `α = 1/200`. -/
noncomputable def alpha : ℝ := 1 / 200

/-- `γ = 1/100`. -/
noncomputable def gamma : ℝ := 1 / 100

/-- `δ = 1/1000`. -/
noncomputable def delta : ℝ := 1 / 1000

/-- `ε = ℓ^(-1/3)`. -/
noncomputable def eps (ℓ : ℕ) : ℝ := (ℓ : ℝ) ^ (-(1 / 3 : ℝ))

/-- `ω₀ = 6·α·log ℓ`. -/
noncomputable def om0 (ℓ : ℕ) : ℝ := 6 * alpha * Real.log ℓ

/-- `s = (4a + 4)·log ℓ + 7`. -/
noncomputable def sPar (a ℓ : ℕ) : ℝ := (4 * (a : ℝ) + 4) * Real.log ℓ + 7

/-- `ω_i = ω₀·(1 - ε/2)^i`. -/
noncomputable def omSeq (ℓ : ℕ) (i : ℕ) : ℝ := om0 ℓ * (1 - eps ℓ / 2) ^ i

/-- `λ′ = ⌈λ·(1 - ε·ω - γ·ε)⌉`. -/
noncomputable def nextLam (ℓ lam : ℕ) (om : ℝ) : ℕ :=
  ⌈(lam : ℝ) * (1 - eps ℓ * om - gamma * eps ℓ)⌉₊

/-- `λ₀ = ℓ`, `λ_{i+1} = ⌈λ_i·(1 - θ_i)⌉` with `θ_i = ε·ω_i + γ·ε`. -/
noncomputable def lamSeq (ℓ : ℕ) : ℕ → ℕ
  | 0 => ℓ
  | i + 1 => nextLam ℓ (lamSeq ℓ i) (omSeq ℓ i)

/-- (E1): `10⁷·k²·(1 + ω₀)³·s³·ε ≤ 1`. -/
def CondE1 (k a ℓ : ℕ) : Prop :=
  10 ^ 7 * (k : ℝ) ^ 2 * (1 + om0 ℓ) ^ 3 * sPar a ℓ ^ 3 * eps ℓ ≤ 1

/-- (E2): `ε·ℓ^(3/4) ≥ 10¹⁰·k²·(1 + ω₀)·s⁴`. -/
def CondE2 (k a ℓ : ℕ) : Prop :=
  10 ^ 10 * (k : ℝ) ^ 2 * (1 + om0 ℓ) * sPar a ℓ ^ 4 ≤ eps ℓ * (ℓ : ℝ) ^ (3 / 4 : ℝ)

/-- (E3): `ℓ^0.13 ≥ 2·(1 + 8·ω₀)^0.04`. -/
def CondE3 (ℓ : ℕ) : Prop :=
  2 * (1 + 8 * om0 ℓ) ^ (0.04 : ℝ) ≤ (ℓ : ℝ) ^ (0.13 : ℝ)

/-- The round conditions (RC) of STT_PROOF §5 for a state with list size `lam` and cap `om`:
`1/8 < ω ≤ ω₀`, `ℓ^(3/4) ≤ λ ≤ ℓ`, `ε·λ ≥ 10¹⁰·k²·(1 + ω₀)·s⁴` (E2′), and (E1). -/
def RoundCond (k a ℓ lam : ℕ) (om : ℝ) : Prop :=
  1 / 8 < om ∧ om ≤ om0 ℓ ∧ (ℓ : ℝ) ^ (3 / 4 : ℝ) ≤ lam ∧ lam ≤ ℓ ∧
  10 ^ 10 * (k : ℝ) ^ 2 * (1 + om0 ℓ) * sPar a ℓ ^ 4 ≤ eps ℓ * lam ∧
  CondE1 k a ℓ

/-- Lemma S with the conditions (E1)–(E3): for large `ℓ` there is a first round `T` with
`ω_T ≤ 1/8`; (a) `1/8 < ω_i ≤ ω₀` before; (b) `θ_i ≤ 10⁻⁷`; (c) `ℓ^(3/4) ≤ λ_i ≤ ℓ` and
(d) `ε·λ_i ≥ 10¹⁰·k²·(1 + ω₀)·s⁴` for `i ≤ T`. -/
def ScheduleLemma : Prop :=
  ∀ k a : ℕ, 1 ≤ k → 1 ≤ a → ∃ ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ₀ ≤ ℓ →
    CondE1 k a ℓ ∧ CondE2 k a ℓ ∧ CondE3 ℓ ∧
    ∃ T : ℕ, omSeq ℓ T ≤ 1 / 8 ∧ (∀ i, i < T → 1 / 8 < omSeq ℓ i) ∧
      (∀ i, omSeq ℓ i ≤ om0 ℓ) ∧
      (∀ i, eps ℓ * omSeq ℓ i + gamma * eps ℓ ≤ 1 / 10 ^ 7) ∧
      (∀ i, i ≤ T → (ℓ : ℝ) ^ (3 / 4 : ℝ) ≤ lamSeq ℓ i ∧ lamSeq ℓ i ≤ ℓ ∧
        10 ^ 10 * (k : ℝ) ^ 2 * (1 + om0 ℓ) * sPar a ℓ ^ 4 ≤ eps ℓ * lamSeq ℓ i)

/- ## 2. Trimmed systems and states (STT_PROOF §3.1, §3.2) -/

section Defs

variable {V K : Type} [DecidableEq V] [DecidableEq K]

/-- The trimmed system of §3.1 as a star system of its own: every list has exactly `ℓ` candidates,
every candidate is in a list, and (Q0), (Q2), (Q3), (Q4) hold with the constant `k`. -/
def Trimmed (S : StarSystem V K) (k a ℓ : ℕ) : Prop :=
  S.classes.card ≤ ℓ ^ a ∧
  (∀ d ∈ S.classes, (S.list d).card = ℓ) ∧
  (∀ c ∈ S.cand, S.cl c ∈ S.classes) ∧
  (∀ T : Finset V, T ⊆ S.cand → 2 ≤ T.card → S.codeg T ≤ k) ∧
  (∀ c ∈ S.cand, ∀ f : K, S.classDeg c f ≤ k) ∧
  (∀ c₁ ∈ S.cand, ∀ c₂ ∈ S.cand, c₁ ≠ c₂ → S.commonDeg c₁ c₂ ≤ k)

/-- The degree part of (Q1) with `α = 1/200`. -/
def DegBound (S : StarSystem V K) (ℓ : ℕ) : Prop :=
  ∀ c ∈ S.cand, ∀ j : ℕ, 2 ≤ j → j ≤ 4 →
    (S.deg j c : ℝ) ≤ alpha * (ℓ : ℝ) ^ (j - 1) * Real.log ℓ

/-- The data of a state `(U, m, L, λ, ω)` (§3.2). -/
structure State (V K : Type) where
  /-- the unserved classes -/
  U : Finset K
  /-- the chosen candidate of a served class -/
  m : K → V
  /-- the list of an unserved class -/
  L : K → Finset V
  /-- the list size `λ` -/
  lam : ℕ
  /-- the weight cap `ω` -/
  om : ℝ

namespace State

variable (S : StarSystem V K) (X : State V K)

/-- `M`: the image of `m` (the chosen candidates of the served classes). -/
def M : Finset V := (S.classes \ X.U).image X.m

/-- `𝓛`: the listed candidates. -/
def listed : Finset V := X.U.biUnion X.L

/-- The residue `res R = R ∖ M`. -/
def res (R : Finset V) : Finset V := R \ X.M S

/-- `𝓡`: the live conflicts. -/
def live : Finset (Finset V) := S.conf.filter (fun R => X.res S R ⊆ X.listed)

/-- `𝓡_j(c)`: the live conflicts with `c` in the residue and a residue of size `j`. -/
def Rj (j : ℕ) (c : V) : Finset (Finset V) :=
  (X.live S).filter (fun R => c ∈ X.res S R ∧ (X.res S R).card = j)

/-- `d_j(c) = |𝓡_j(c)|` (live conflicts, with multiplicity of the residue). -/
def d (j : ℕ) (c : V) : ℕ := (X.Rj S j c).card

/-- The weight `w(c) = d₂(c)/λ + 2·d₃(c)/λ² + 3·d₄(c)/λ³`. -/
noncomputable def w (c : V) : ℝ :=
  (X.d S 2 c : ℝ) / X.lam + 2 * (X.d S 3 c : ℝ) / (X.lam : ℝ) ^ 2 +
    3 * (X.d S 4 c : ℝ) / (X.lam : ℝ) ^ 3

/-- `P(c)`: the pair partners of `c` (a set). -/
def P (c : V) : Finset V :=
  X.listed.filter (fun s => s ≠ c ∧ ∃ R ∈ X.live S, X.res S R = {c, s})

/-- The structure of a state: `U ⊆ classes`, `m(d) ∈ L₀(d)`, `L(d) ⊆ L₀(d)`, `|L(d)| = λ`. -/
def Struct : Prop :=
  X.U ⊆ S.classes ∧ (∀ d ∈ S.classes \ X.U, X.m d ∈ S.list d) ∧
  (∀ d ∈ X.U, X.L d ⊆ S.list d ∧ (X.L d).card = X.lam)

/-- (J1): no conflict is inside `M`. -/
def J1 : Prop := ∀ R ∈ S.conf, ¬ R ⊆ X.M S

/-- (J2): no conflict `R` and no listed `c ∈ R` have `R ∖ {c} ⊆ M`. -/
def J2 : Prop := ∀ R ∈ S.conf, ∀ c ∈ X.listed, c ∈ R → ¬ R \ {c} ⊆ X.M S

/-- (J3): `w(c) ≤ ω` for every listed candidate. -/
def J3 : Prop := ∀ c ∈ X.listed, X.w S c ≤ X.om

/-- A state of the trimmed system `S`. -/
def IsState : Prop :=
  X.Struct S ∧ 1 ≤ X.lam ∧ 0 < X.om ∧ X.J1 S ∧ X.J2 S ∧ X.J3 S

end State

/- ## 3. Lemma D3: the local bounds (STT_PROOF §3.3) -/

/-- Lemma D3.  (K2) at most `k` live conflicts through two (or more) listed candidates;
(K3) at most `k` live conflicts through `s` with another member in the class `f`, and at most `k`
candidates `c ∈ L(f)` with `s ∈ P(c)`; (K4) at most `k` common neighbours of two candidates. -/
def LocalBounds : Prop :=
  ∀ (k a : ℕ) (V K : Type) [DecidableEq V] [DecidableEq K] (S : StarSystem V K) (ℓ : ℕ),
    Trimmed S k a ℓ → ∀ X : State V K, X.IsState S →
    (∀ T : Finset V, T ⊆ X.listed → 2 ≤ T.card →
      ((X.live S).filter (fun R => T ⊆ R)).card ≤ k) ∧
    (∀ s ∈ X.listed, ∀ f : K,
      ((X.live S).filter (fun R => s ∈ R ∧ ∃ c' ∈ R, c' ≠ s ∧ S.cl c' = f)).card ≤ k) ∧
    (∀ s ∈ X.listed, ∀ f ∈ X.U, ((X.L f).filter (fun c => s ∈ X.P S c)).card ≤ k) ∧
    (∀ c₁ ∈ X.listed, ∀ c₂ ∈ X.listed, c₁ ≠ c₂ →
      (X.listed.filter (fun x => x ≠ c₁ ∧ x ≠ c₂ ∧ (∃ R ∈ X.live S, c₁ ∈ R ∧ x ∈ R) ∧
        ∃ R ∈ X.live S, c₂ ∈ R ∧ x ∈ R)).card ≤ k)

/- ## 4. The round: random experiment and deterministic part (STT_PROOF §5) -/

namespace State

variable (S : StarSystem V K) (ℓ : ℕ) (X : State V K)

/-- The coordinates `E = 𝓛 × {sel, coin}`; `true` is `sel`, `false` is `coin`. -/
abbrev Coord : Type := {c : V // c ∈ X.listed} × Bool

/-- `p = ε/λ`. -/
noncomputable def pSel : ℝ := eps ℓ / X.lam

/-- `κ = ε·ω`. -/
noncomputable def kap : ℝ := eps ℓ * X.om

/-- `θ = κ + γ·ε`. -/
noncomputable def theta : ℝ := X.kap ℓ + gamma * eps ℓ

/-- `ρ_c = κ - p·|P(c)|`, the probability of the coin of `c`. -/
noncomputable def rho (c : V) : ℝ := X.kap ℓ - X.pSel ℓ * (X.P S c).card

/-- The probability of a coordinate: `p` for `(c, sel)`, `ρ_c` for `(c, coin)` (cut to `[0, 1]`;
in a state with (RC) the cut has no effect). -/
noncomputable def coordP (e : X.Coord) : ℝ≥0 :=
  min 1 (if e.2 then Real.toNNReal (X.pSel ℓ) else Real.toNNReal (X.rho S ℓ e.1.1))

/-- The product measure of the round. -/
noncomputable def law : FiniteLaw (X.Coord → Bool) :=
  independentBits (X.coordP S ℓ) (fun _ => min_le_left _ _)

variable (o : X.Coord → Bool)

/-- `Sel`: the selected candidates of an outcome. -/
def Sel : Finset V := (X.listed.attach.filter (fun c => o (c, true) = true)).image Subtype.val

/-- The candidates `c` with `Z_c = 1`. -/
def Coin : Finset V := (X.listed.attach.filter (fun c => o (c, false) = true)).image Subtype.val

/-- `c` is blocked: a live conflict has `c` in its residue and the rest of the residue selected. -/
def Blocked (c : V) : Prop :=
  ∃ R ∈ X.live S, c ∈ X.res S R ∧ X.res S R \ {c} ⊆ X.Sel o

/-- `c` is killed: blocked or `Z_c = 1`. -/
def Killed (c : V) : Prop := X.Blocked S o c ∨ c ∈ X.Coin o

/-- The class `f` is clean: exactly one candidate of `L(f)` is selected and it is not blocked. -/
def Clean (f : K) : Prop :=
  f ∈ X.U ∧ ∃ c, X.L f ∩ X.Sel o = {c} ∧ ¬ X.Blocked S o c

open Classical in
/-- `M′`: the selected candidates of the clean classes. -/
noncomputable def Mnew : Finset V :=
  (X.Sel o).filter (fun c => ∃ f, X.Clean S o f ∧ c ∈ X.L f)

open Classical in
/-- `U′`: the classes that are not clean. -/
noncomputable def Unew : Finset K := X.U.filter (fun f => ¬ X.Clean S o f)

open Classical in
/-- `Surv(d)`: the candidates of `L(d)` that are not killed. -/
noncomputable def Surv (d : K) : Finset V := (X.L d).filter (fun c => ¬ X.Killed S o c)

/-- `X'` is a new state of the round for the outcome `o` (§5.2): `U′`, `m′` (an extension of `m`
by the selected candidates of the clean classes), lists `L′(d) ⊆ Surv(d)` of size `λ′`, `ω′`. -/
def IsNext (X' : State V K) : Prop :=
  X'.U = X.Unew S o ∧
  (∀ d ∈ S.classes \ X.U, X'.m d = X.m d) ∧
  (∀ f ∈ X.U, X.Clean S o f → X'.m f ∈ X.L f ∩ X.Sel o) ∧
  (∀ d ∈ X.Unew S o, X'.L d ⊆ X.Surv S o d ∧ (X'.L d).card = nextLam ℓ X.lam X.om) ∧
  X'.lam = nextLam ℓ X.lam X.om ∧ X'.om = X.om * (1 - eps ℓ / 2)

/-- `𝓞(R) = res(R) ∖ {c}`. -/
def others (c : V) (R : Finset V) : Finset V := X.res S R \ {c}

open Classical in
/-- `X_j(c)`: the conflicts of `𝓡_j(c)` with another residue member killed or in a clean class. -/
noncomputable def Xj (j : ℕ) (c : V) : ℕ :=
  ((X.Rj S j c).filter (fun R => ∃ c' ∈ X.others S c R,
    X.Killed S o c' ∨ X.Clean S o (S.cl c'))).card

/-- `S¹_i(c) = Σ_{R ∈ 𝓡_i(c)} |𝓞(R) ∩ Sel|`.  It is `0` for `i ≥ 5`. -/
def S1 (i : ℕ) (c : V) : ℕ := ∑ R ∈ X.Rj S i c, (X.others S c R ∩ X.Sel o).card

/-- `S²_i(c)`: the pairs `(R, Q)`, `R ∈ 𝓡_i(c)`, `Q ⊆ 𝓞(R) ∩ Sel`, `|Q| = 2`.  It is `0` for
`i ≥ 5`; the paper uses `i = 4`. -/
def S2 (i : ℕ) (c : V) : ℕ :=
  ∑ R ∈ X.Rj S i c, ((X.others S c R ∩ X.Sel o).powersetCard 2).card

end State

/-- Lemma R0 (deterministic).  For a state `X`, an outcome `o` and a new state `X'`:
the structure, (J1), (J2) hold for `X'`; (b) `𝓡′ ⊆ 𝓡` and `res′ R = res R ∖ M′`;
(c) `d′_j(c) + X_j(c) ≤ d_j(c) + S¹_{j+1}(c) + S²_{j+2}(c)` for `c ∈ 𝓛′`, `j ∈ {2, 3, 4}`. -/
def RoundDeterministic : Prop :=
  ∀ (V K : Type) [DecidableEq V] [DecidableEq K] (S : StarSystem V K) (ℓ : ℕ)
    (X : State V K), X.IsState S → ∀ (o : X.Coord → Bool) (X' : State V K), X.IsNext S ℓ o X' →
    X'.Struct S ∧ X'.J1 S ∧ X'.J2 S ∧
    (X'.live S ⊆ X.live S ∧ ∀ R ∈ X'.live S, X'.res S R = X.res S R \ X.Mnew S o) ∧
    (∀ c ∈ X'.listed, ∀ j : ℕ, 2 ≤ j → j ≤ 4 →
      X'.d S j c + X.Xj S o j c ≤ X.d S j c + X.S1 S o (j + 1) c + X.S2 S o (j + 2) c)

/- ## 5. The numerical conditions (STT_PROOF §6.10) -/

/-- The conditions (n1)–(n13) for `p = ε/λ`, `κ = ε·ω`, `θ = κ + γ·ε`, and the basic facts
`0 < ε ≤ 1`, `1/8 < ω`, `1 ≤ λ`, `7 ≤ s`, `1 ≤ k`.  Where the paper has `ω₀` in (n4), the
condition is stated with `ω ≤ ω₀` (the form that the proof uses). -/
structure NumCond (k : ℕ) (ε ω lam s : ℝ) : Prop where
  eps_pos : 0 < ε
  eps_le : ε ≤ 1
  om_gt : 1 / 8 < ω
  lam_ge : 1 ≤ lam
  s_ge : 7 ≤ s
  k_ge : 1 ≤ k
  n1a : ε * ω + gamma * ε ≤ 1 / 10
  n1b : 3 * (ε * ω) + ε ≤ 1
  n2 : 11 * (ε * ω + gamma * ε) ^ 2 ≤ gamma * ε
  n3 : 1 / lam ≤ delta
  n4 : 8 * (k : ℝ) * (ω + 1) * s ≤ gamma ^ 2 * (ε * lam)
  n5a : Real.exp 2 * k * ε * ω * s ≤ gamma / 4
  n5b : 2 * (k : ℝ) * s ^ 2 ≤ gamma * (ε * lam) / 4
  n5c : Real.exp 2 * (ε / lam) * k ≤ s
  n6a : 2 * Real.exp 2 * k * ε ^ 2 * ω * s ^ 2 ≤ gamma / 4
  n6b : 6 * (k : ℝ) * s ^ 3 ≤ gamma * (ε * lam) / 4
  n6c : Real.exp 2 * (ε / lam) ^ 2 * k ≤ s
  n7 : 18 * ((k : ℝ) ^ 2 + k) * s ≤ delta ^ 2 * (ε * lam)
  n8 : 24 * (k : ℝ) * s ≤ delta ^ 2 * (ε * lam)
  n9a : 2 * Real.exp 2 * k * ε * s ≤ delta
  n9b : 2 * (k : ℝ) * s ^ 2 ≤ delta * ε * ω * lam
  n9c : 2 * Real.exp 2 * k * (ε / lam) ≤ s
  n10a : 4 * Real.exp 2 * k * ε * s ≤ delta
  n10b : 4 * (k : ℝ) * s ^ 2 ≤ delta * ε * ω * lam
  n10c : 2 * Real.exp 2 * k * ε ≤ s
  n11a : 118 * Real.exp 2 * (k : ℝ) ^ 2 * ε * ω * s ^ 3 ≤ delta
  n11b : 118 * (k : ℝ) ^ 2 * s ^ 4 ≤ delta * ε * ω * lam
  n11c : 2 * Real.exp 2 * k * ε * ω ≤ s
  n11d : 4 * Real.exp 2 * (k : ℝ) ^ 2 * (ε / lam) ≤ s
  n12a : 36 * (k : ℝ) ≤ delta * lam
  n12b : 24 * (k : ℝ) ^ 2 * s ≤ delta * ε * ω * lam / 2
  n13a : 288 * Real.exp 2 * (k : ℝ) ^ 2 * ε * (1 + ω) ^ 2 * s ≤ delta
  n13b : 16 * (k : ℝ) ^ 2 * s ^ 2 ≤ delta * ε * ω * lam
  n13c : 12 * Real.exp 2 * (k : ℝ) ^ 2 * ε * (1 + ω) ≤ s

/-- Module R5: the round conditions give (n1)–(n13). -/
def Numerics : Prop :=
  ∀ (k a ℓ lam : ℕ) (om : ℝ), 1 ≤ k → 1 ≤ a → RoundCond k a ℓ lam om →
    NumCond k (eps ℓ) om lam (sPar a ℓ)

/- ## 6. The probabilistic part of the round (STT_PROOF §6) -/

/-- The standing hypotheses of §5–§7: a state of a trimmed system with `U ≠ ∅` and (RC). -/
structure RoundCtx (k a : ℕ) (S : StarSystem V K) (ℓ : ℕ) (X : State V K) : Prop where
  hk : 1 ≤ k
  ha : 1 ≤ a
  trimmed : Trimmed S k a ℓ
  isState : X.IsState S
  nonempty : X.U.Nonempty
  rc : RoundCond k a ℓ X.lam X.om

/-- A cause for a conflict `R ∈ 𝓡_j(c)` (§6.3): `z c′` (the coin of `c′`), `b c′ s` (the pair
partner `s` of `c′` is selected), `u c′ s` (the candidate `s` of the class of `c′` is selected). -/
inductive Cause (V : Type) where
  | z (c' : V) : Cause V
  | b (c' s : V) : Cause V
  | u (c' s : V) : Cause V
  deriving DecidableEq

/-- The variable of a cause, as a pair (candidate, `true` for `sel` / `false` for `coin`). -/
def Cause.var : Cause V → V × Bool
  | Cause.z c' => (c', false)
  | Cause.b _ s => (s, true)
  | Cause.u _ s => (s, true)

namespace State

variable (S : StarSystem V K) (ℓ : ℕ) (X : State V K) (o : X.Coord → Bool)

/-- The error unit `δ·ε·ω·λ^(j-1)`. -/
noncomputable def err (j : ℕ) : ℝ := delta * eps ℓ * X.om * (X.lam : ℝ) ^ (j - 1)

open Classical in
/-- The number of killed candidates of `L(d)`. -/
noncomputable def killedCount (d : K) : ℕ := ((X.L d).filter (fun c => X.Killed S o c)).card

/-- The event of Claim A for the class `d`: `#killed ≤ λ·(κ + γ·ε)`. -/
def ClaimAEvent (d : K) : Prop := (X.killedCount S o d : ℝ) ≤ X.lam * X.theta ℓ

/-- (B-i): `X_j(c) ≥ (j-1)·(κ + ε)·d_j(c) - 6·δ·ε·ω·λ^(j-1)`. -/
def BiEvent (j : ℕ) (c : V) : Prop :=
  ((j : ℝ) - 1) * (X.kap ℓ + eps ℓ) * X.d S j c - 6 * X.err ℓ j ≤ X.Xj S o j c

/-- (B-ii): `S¹_{j+1}(c) ≤ j·d_{j+1}(c)·ε/λ + δ·ε·ω·λ^(j-1)`. -/
def BiiEvent (j : ℕ) (c : V) : Prop :=
  (X.S1 S o (j + 1) c : ℝ) ≤ j * X.d S (j + 1) c * X.pSel ℓ + X.err ℓ j

/-- (B-iii): `S²₄(c) ≤ δ·ε·ω·λ`. -/
def BiiiEvent (c : V) : Prop := (X.S2 S o 4 c : ℝ) ≤ X.err ℓ 2

/-- The event of Claim B for `c` and `j`.  ((B-ii) for `j = 4` and (B-iii) for `j ≠ 2` are not
needed; (B-ii) for `j = 4` is true for every outcome because `S¹₅ = 0`.) -/
def ClaimBEvent (j : ℕ) (c : V) : Prop :=
  X.BiEvent S ℓ o j c ∧ X.BiiEvent S ℓ o j c ∧ X.BiiiEvent S ℓ o c

/-- `N = ⋃_{R ∈ 𝓡_j(c)} 𝓞(R)`. -/
def nbr (j : ℕ) (c : V) : Finset V := (X.Rj S j c).biUnion (X.others S c)

/-- `g(c′) = #{R ∈ 𝓡_j(c) : c′ ∈ 𝓞(R)}`. -/
def gW (j : ℕ) (c c' : V) : ℕ := ((X.Rj S j c).filter (fun R => c' ∈ X.others S c R)).card

/-- `G(f) = #{R ∈ 𝓡_j(c) : 𝓞(R) ∩ L(f) ≠ ∅}`. -/
def GW (j : ℕ) (c : V) (f : K) : ℕ :=
  ((X.Rj S j c).filter (fun R => (X.others S c R ∩ X.L f).Nonempty)).card

/-- `h(s) = Σ_{c′ ∈ N, s ∈ P(c′)} g(c′)`. -/
def hW (j : ℕ) (c s : V) : ℕ :=
  ∑ c' ∈ (X.nbr S j c).filter (fun c' => s ∈ X.P S c'), X.gW S j c c'

/-- `Y^z = Σ_{c′ ∈ N} g(c′)·Z_{c′}`. -/
def Yz (j : ℕ) (c : V) : ℕ := ∑ c' ∈ X.nbr S j c ∩ X.Coin o, X.gW S j c c'

/-- `Y^b = Σ_{s ∈ 𝓛, s ≠ c} h(s)·Sel(s)`. -/
def Yb (j : ℕ) (c : V) : ℕ := ∑ s ∈ (X.listed.erase c) ∩ X.Sel o, X.hW S j c s

/-- `Y^u = Σ_{s ∈ 𝓛} G(cl s)·Sel(s)`. -/
def Yu (j : ℕ) (c : V) : ℕ := ∑ s ∈ X.listed ∩ X.Sel o, X.GW S j c (S.cl s)

/-- `Y = Y^z + Y^b + Y^u`. -/
def Y (j : ℕ) (c : V) : ℕ := X.Yz S o j c + X.Yb S o j c + X.Yu S o j c

/-- `Dist₁ = Σ_{f ∈ U} G(f)·n_f·(n_f - 1)`, `n_f = |L(f) ∩ Sel|`. -/
def Dist1 (j : ℕ) (c : V) : ℕ :=
  ∑ f ∈ X.U, X.GW S j c f * ((X.L f ∩ X.Sel o).card * ((X.L f ∩ X.Sel o).card - 1))

open Classical in
/-- `Dist₂ = Σ_{f ∈ U} G(f)·β_f`, `β_f` = the number of selected blocked candidates of `L(f)`. -/
noncomputable def Dist2 (j : ℕ) (c : V) : ℕ :=
  ∑ f ∈ X.U, X.GW S j c f * ((X.L f ∩ X.Sel o).filter (fun s => X.Blocked S o s)).card

/-- The causes for `R` (seen from `c`). -/
def causes (c : V) (R : Finset V) : Finset (Cause V) :=
  (X.others S c R).image Cause.z ∪
  (X.others S c R).biUnion (fun c' => ((X.P S c').erase c).image (Cause.b c')) ∪
  (X.others S c R).biUnion (fun c' => (X.L (S.cl c')).image (Cause.u c'))

/-- The variables with value `1`. -/
def onVars : Finset (V × Bool) :=
  (X.Sel o).image (fun v => (v, true)) ∪ (X.Coin o).image (fun v => (v, false))

/-- The true causes for `R`. -/
def trueCauses (c : V) (R : Finset V) : Finset (Cause V) :=
  (X.causes S c R).filter (fun e => e.var ∈ X.onVars o)

/-- `Deg`: the pairs (R, degenerate pair of true causes); degenerate = the same variable. -/
def Deg (j : ℕ) (c : V) : ℕ :=
  ∑ R ∈ X.Rj S j c, (((X.trueCauses S o c R).powersetCard 2).filter
    (fun Q => ∃ v ∈ Q.image Cause.var, ∀ e ∈ Q, e.var = v)).card

/-- `Over`: the pairs (R, proper pair of true causes); proper = two different variables. -/
def Over (j : ℕ) (c : V) : ℕ :=
  ∑ R ∈ X.Rj S j c, (((X.trueCauses S o c R).powersetCard 2).filter
    (fun Q => ¬ ∃ v ∈ Q.image Cause.var, ∀ e ∈ Q, e.var = v)).card

/-- The number of coordinates, `|E| = 2·|𝓛|`. -/
def nE : ℕ := Fintype.card X.Coord

end State

/-- Module R1, Claim A: for every unserved class the event of Claim A fails with probability at
most `3·(1 + |E|)²·e^{-s}`. -/
def ClaimA : Prop :=
  ∀ k a : ℕ, ∃ ℓ₀ : ℕ, ∀ (V K : Type) [DecidableEq V] [DecidableEq K] (S : StarSystem V K)
    (ℓ : ℕ) (X : State V K), ℓ₀ ≤ ℓ → RoundCtx k a S ℓ X → ∀ d ∈ X.U,
    (((X.law S ℓ).probability (fun o => ¬ X.ClaimAEvent S ℓ o d) : ℝ≥0) : ℝ) ≤
      3 * (1 + (X.nE : ℝ)) ^ 2 * Real.exp (-sPar a ℓ)

/-- Module R2: (B-ii) fails with probability `≤ e^{-s}` (for `j ∈ {2, 3}`), and (B-iii) fails with
probability `≤ (1 + |E|)·e^{-s}`. -/
def ClaimShrink : Prop :=
  ∀ k a : ℕ, ∃ ℓ₀ : ℕ, ∀ (V K : Type) [DecidableEq V] [DecidableEq K] (S : StarSystem V K)
    (ℓ : ℕ) (X : State V K), ℓ₀ ≤ ℓ → RoundCtx k a S ℓ X → ∀ c ∈ X.listed,
    (∀ j : ℕ, 2 ≤ j → j ≤ 3 →
      (((X.law S ℓ).probability (fun o => ¬ X.BiiEvent S ℓ o j c) : ℝ≥0) : ℝ) ≤
        Real.exp (-sPar a ℓ)) ∧
    (((X.law S ℓ).probability (fun o => ¬ X.BiiiEvent S ℓ o c) : ℝ≥0) : ℝ) ≤
      (1 + (X.nE : ℝ)) * Real.exp (-sPar a ℓ)

/-- Module R3 (deterministic): `X_j(c) ≥ Y - Dist₁ - Dist₂ - Deg - Over` for every outcome; the
identities (6.1); the bounds `g ≤ k`, `G ≤ k`, `h ≤ k²` of the coefficients.  The bound for `G(f)`
is for `f ∈ U` only: `X.L f` has no meaning for a class outside `U` (cross-read of merge round 2). -/
def DestroyInequality : Prop :=
  ∀ (k a : ℕ) (V K : Type) [DecidableEq V] [DecidableEq K] (S : StarSystem V K) (ℓ : ℕ),
    Trimmed S k a ℓ → ∀ X : State V K, X.IsState S → ∀ c ∈ X.listed, ∀ j : ℕ, 2 ≤ j → j ≤ 4 →
    (∀ o : X.Coord → Bool, X.Y S o j c ≤
      X.Xj S o j c + X.Dist1 S o j c + X.Dist2 S o j c + X.Deg S o j c + X.Over S o j c) ∧
    ∑ c' ∈ X.nbr S j c, X.gW S j c c' = (j - 1) * X.d S j c ∧
    ∑ f ∈ X.U, X.GW S j c f = (j - 1) * X.d S j c ∧
    (∀ c', X.gW S j c c' ≤ k) ∧ (∀ f ∈ X.U, X.GW S j c f ≤ k) ∧ X.GW S j c (S.cl c) = 0 ∧
    (∀ s, s ≠ c → X.hW S j c s ≤ k ^ 2)

/-- Module R4a, (6.4): `Y ≥ (j-1)·(κ + ε)·d_j(c) - 2·δ·ε·ω·λ^(j-1)` except with probability
`e^{-s}`. -/
def ExpectY : Prop :=
  ∀ k a : ℕ, ∃ ℓ₀ : ℕ, ∀ (V K : Type) [DecidableEq V] [DecidableEq K] (S : StarSystem V K)
    (ℓ : ℕ) (X : State V K), ℓ₀ ≤ ℓ → RoundCtx k a S ℓ X → ∀ c ∈ X.listed,
    ∀ j : ℕ, 2 ≤ j → j ≤ 4 →
    (((X.law S ℓ).probability (fun o =>
      (X.Y S o j c : ℝ) < ((j : ℝ) - 1) * (X.kap ℓ + eps ℓ) * X.d S j c - 2 * X.err ℓ j) :
        ℝ≥0) : ℝ) ≤ Real.exp (-sPar a ℓ)

/-- Module R4b, §6.5: `Dist₁ ≤ δ·ε·ω·λ^(j-1)` except with probability `(1 + |E|)·e^{-s}`. -/
def Dist1 : Prop :=
  ∀ k a : ℕ, ∃ ℓ₀ : ℕ, ∀ (V K : Type) [DecidableEq V] [DecidableEq K] (S : StarSystem V K)
    (ℓ : ℕ) (X : State V K), ℓ₀ ≤ ℓ → RoundCtx k a S ℓ X → ∀ c ∈ X.listed,
    ∀ j : ℕ, 2 ≤ j → j ≤ 4 →
    (((X.law S ℓ).probability (fun o => X.err ℓ j < (X.Dist1 S o j c : ℝ)) : ℝ≥0) : ℝ) ≤
      (1 + (X.nE : ℝ)) * Real.exp (-sPar a ℓ)

/-- Module R4c, §6.6: `Dist₂ ≤ δ·ε·ω·λ^(j-1)` except with probability
`((1 + |E|) + (1 + |E|)² + (1 + |E|)³)·e^{-s}`. -/
def Dist2 : Prop :=
  ∀ k a : ℕ, ∃ ℓ₀ : ℕ, ∀ (V K : Type) [DecidableEq V] [DecidableEq K] (S : StarSystem V K)
    (ℓ : ℕ) (X : State V K), ℓ₀ ≤ ℓ → RoundCtx k a S ℓ X → ∀ c ∈ X.listed,
    ∀ j : ℕ, 2 ≤ j → j ≤ 4 →
    (((X.law S ℓ).probability (fun o => X.err ℓ j < (X.Dist2 S o j c : ℝ)) : ℝ≥0) : ℝ) ≤
      ((1 + (X.nE : ℝ)) + (1 + (X.nE : ℝ)) ^ 2 + (1 + (X.nE : ℝ)) ^ 3) * Real.exp (-sPar a ℓ)

/-- Module R4d, §6.7: `Deg ≤ δ·ε·ω·λ^(j-1)` except with probability `e^{-s}`, and
`Over ≤ δ·ε·ω·λ^(j-1)` except with probability `(1 + |E|)·e^{-s}`. -/
def DegOver : Prop :=
  ∀ k a : ℕ, ∃ ℓ₀ : ℕ, ∀ (V K : Type) [DecidableEq V] [DecidableEq K] (S : StarSystem V K)
    (ℓ : ℕ) (X : State V K), ℓ₀ ≤ ℓ → RoundCtx k a S ℓ X → ∀ c ∈ X.listed,
    ∀ j : ℕ, 2 ≤ j → j ≤ 4 →
    (((X.law S ℓ).probability (fun o => X.err ℓ j < (X.Deg S o j c : ℝ)) : ℝ≥0) : ℝ) ≤
      Real.exp (-sPar a ℓ) ∧
    (((X.law S ℓ).probability (fun o => X.err ℓ j < (X.Over S o j c : ℝ)) : ℝ≥0) : ℝ) ≤
      (1 + (X.nE : ℝ)) * Real.exp (-sPar a ℓ)

/- ## 7. The weight recursion and the Round Lemma (STT_PROOF §7) -/

/-- Lemma R6: for an outcome with Claim A (all classes) and Claim B (all listed `c`, all `j`), a
new state has (J3): `w′(c) ≤ ω′` for every `c ∈ 𝓛′`. -/
def WeightRecursion : Prop :=
  ∀ k a : ℕ, ∃ ℓ₀ : ℕ, ∀ (V K : Type) [DecidableEq V] [DecidableEq K] (S : StarSystem V K)
    (ℓ : ℕ) (X : State V K), ℓ₀ ≤ ℓ → RoundCtx k a S ℓ X →
    ∀ (o : X.Coord → Bool) (X' : State V K), X.IsNext S ℓ o X' →
    (∀ d ∈ X.U, X.ClaimAEvent S ℓ o d) →
    (∀ c ∈ X.listed, ∀ j : ℕ, 2 ≤ j → j ≤ 4 → X.ClaimBEvent S ℓ o j c) →
    X'.J3 S

/-- The Round Lemma (R7): a state with `U ≠ ∅` and (RC) has a successor state with `U′ ⊆ U`,
`m′` an extension of `m`, `λ′ = ⌈λ·(1 - ε·ω - γ·ε)⌉`, `ω′ = ω·(1 - ε/2)`. -/
def RoundLemma : Prop :=
  ∀ k a : ℕ, ∃ ℓ₀ : ℕ, ∀ (V K : Type) [DecidableEq V] [DecidableEq K] (S : StarSystem V K)
    (ℓ : ℕ) (X : State V K), ℓ₀ ≤ ℓ → RoundCtx k a S ℓ X →
    ∃ X' : State V K, X'.IsState S ∧ X'.U ⊆ X.U ∧ (∀ d ∈ S.classes \ X.U, X'.m d = X.m d) ∧
      X'.lam = nextLam ℓ X.lam X.om ∧ X'.om = X.om * (1 - eps ℓ / 2)

end Defs

end STT
end Erdos1194Log
