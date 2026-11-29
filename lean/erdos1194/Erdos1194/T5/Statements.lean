import Erdos1194.ToolStatements

/-!
# Erdős 1194, upper side: Lemma 5 (module T5) — definitions and case statements

Definitions and statements only; no proof of a case statement, no `sorry`.
Source: the paper, §6 (proof of Lemma 5).

## Encoding

* A *slot* is the content of one of the four places of `x₁ - x₂ - x₃ + x₄ = u`:
  `Sum.inl a` is the old point `a` (in `A`); `Sum.inr (c, ε)` is the new point of the candidate
  `c = (d, z)` with the point index `ε`: `L + z` for `ε = false`, `L + z + d` for `ε = true`.
* A *decorated solution* (`Dec`) is a quadruple of slots `(s₁, s₂, s₃, s₄)`.
  `decSols A L Ω' u` is the finite set of the decorated solutions over the old points `A` and the
  candidates `Ω'`, with at least one new coordinate, `x₁ ≠ x₂`, `x₃ ≠ x₄` and the equation.
  "Kept" decorated solutions are those of `decSols D.A D.L (D.kept ω) u`.
* `Dec.cands s` is the set `𝒮` of the candidates of `s`; `i := |𝒮|`.  `Dec.nOld s` is the number
  `o` of old coordinates.  The case `(i, o)` is the set of the decorated solutions with these
  two numbers; `caseCount D Ω' u i o` is its number of elements.
* There is no separate object for a "pattern": the pattern of a decorated solution is the
  quadruple of slots with the candidates replaced by labels.  A proof can read it from the slots.

## The case statements

`CaseItem T σ i o` is a statement in the style of `ThinItem`: for `N ≥ N*(C₁)`, except with
probability `1/100`, on the event of Lemma 4(a) the case `(i, o)` has at most `N^(1 + 15θ/2)`
kept decorated solutions for every `u ≠ 0`.  The paper proves `Λ₉·N·D₀⁷·(log N)⁶ =
Λ₉·N^(1+7θ)·(log N)⁶` for every case; the factor `N^(θ/2)` absorbs `Λ₉`, the constant `1.02/C₁`
of `η_N ≤ 1.02·log N/C₁`, and the logarithms.  The ten pairs `(i, o)` with `1 ≤ i`, `i + o ≤ 4`
are all the cases.  The four statements with `i = 1` are proved in `T5/CaseOne.lean`.
The six statements with `i ≥ 2` are collected in `CaseBounds`.

| statement | paper §6 |
|---|---|
| `CaseItem _ _ 1 3` | "i = 1", `o = 3` |
| `CaseItem _ _ 1 2`, `1 1`, `1 0` | "i = 1", `o ≤ 2` (with the cancelling case) |
| `CaseItem _ _ 2 2` | "i = 2" (i) and (ii) (`Dec.cancel` separates them) |
| `CaseItem _ _ 2 1` | "i = 2" (iii) |
| `CaseItem _ _ 2 0` | "i = 2" (iv): splits 3 + 1 and 2 + 2 |
| `CaseItem _ _ 3 1` | "i = 3" (i) |
| `CaseItem _ _ 3 0` | "i = 3" (ii) |
| `CaseItem _ _ 4 0` | "i = 4" |

Non-vacuity: the hypotheses `D.Hyp C₁ Nstar σ ∧ D.I.Nonempty` are satisfiable
(`hyp_nonvacuous`, `Sanity2.lean`); each of the ten cases is a non-empty set for suitable data
(the examples at the end of this file, checked by the kernel).
-/

namespace Erdos1194Log

namespace T5

open Finset

/-- A slot: an old point (`Sum.inl a`) or a candidate with a point index (`Sum.inr (c, ε)`). -/
abbrev Slot := ℤ ⊕ ((ℤ × ℤ) × Bool)

/-- The coordinate that a slot stands for. -/
def slotVal (L : ℤ) : Slot → ℤ
  | Sum.inl a => a
  | Sum.inr x => L + x.1.2 + if x.2 then x.1.1 else 0

/-- The candidate of a slot (empty for an old point). -/
def slotCand : Slot → Finset (ℤ × ℤ)
  | Sum.inl _ => ∅
  | Sum.inr x => {x.1}

/-- `1` for an old point, `0` for a new point. -/
def slotOld : Slot → ℕ
  | Sum.inl _ => 1
  | Sum.inr _ => 0

@[simp] theorem slotVal_inl (L a : ℤ) : slotVal L (Sum.inl a) = a := rfl
@[simp] theorem slotVal_inr (L : ℤ) (x : (ℤ × ℤ) × Bool) :
    slotVal L (Sum.inr x) = L + x.1.2 + if x.2 then x.1.1 else 0 := rfl
@[simp] theorem slotCand_inl (a : ℤ) : slotCand (Sum.inl a) = ∅ := rfl
@[simp] theorem slotCand_inr (x : (ℤ × ℤ) × Bool) : slotCand (Sum.inr x) = {x.1} := rfl
@[simp] theorem slotOld_inl (a : ℤ) : slotOld (Sum.inl a) = 1 := rfl
@[simp] theorem slotOld_inr (x : (ℤ × ℤ) × Bool) : slotOld (Sum.inr x) = 0 := rfl

/-- The slots over the old points `A` and the candidates `Ω'`. -/
def slots (A : Finset ℤ) (Ω' : Finset (ℤ × ℤ)) : Finset Slot :=
  A.disjSum (Ω' ×ˢ (Finset.univ : Finset Bool))

/-- A quadruple of slots, for the places 1, 2, 3, 4 of `x₁ - x₂ - x₃ + x₄ = u`. -/
abbrev Dec := Slot × Slot × Slot × Slot

/-- Equality of slots is decidable.  (Stated as one instance: the search for the instance of
the fourfold product is otherwise longer than the default limit.) -/
instance instDecidableEqSlot : DecidableEq Slot := instDecidableEqSum

instance instDecidableEqDec : DecidableEq Dec := instDecidableEqProd

/-- The set `𝒮` of the candidates of a quadruple of slots. -/
def Dec.cands (s : Dec) : Finset (ℤ × ℤ) :=
  slotCand s.1 ∪ slotCand s.2.1 ∪ slotCand s.2.2.1 ∪ slotCand s.2.2.2

/-- The number `o` of old coordinates. -/
def Dec.nOld (s : Dec) : ℕ := slotOld s.1 + slotOld s.2.1 + slotOld s.2.2.1 + slotOld s.2.2.2

/-- The conditions of a decorated solution, without the membership of the slots: at least one new
coordinate, `x₁ ≠ x₂`, `x₃ ≠ x₄`, and `x₁ - x₂ - x₃ + x₄ = u`. -/
def Dec.IsSol (L u : ℤ) (s : Dec) : Prop :=
  s.nOld < 4 ∧ slotVal L s.1 ≠ slotVal L s.2.1 ∧ slotVal L s.2.2.1 ≠ slotVal L s.2.2.2 ∧
    slotVal L s.1 - slotVal L s.2.1 - slotVal L s.2.2.1 + slotVal L s.2.2.2 = u

instance (L u : ℤ) : DecidablePred (Dec.IsSol L u) := fun s => by
  unfold Dec.IsSol; infer_instance

/-- The decorated solutions for `u` over the old points `A` and the candidates `Ω'`. -/
def decSols (A : Finset ℤ) (L : ℤ) (Ω' : Finset (ℤ × ℤ)) (u : ℤ) : Finset Dec :=
  (slots A Ω' ×ˢ slots A Ω' ×ˢ slots A Ω' ×ˢ slots A Ω').filter (Dec.IsSol L u)

/-- The cancelling configuration of the paper: two equal old coordinates in the places `(1, 3)`
or in the places `(2, 4)`. -/
def Dec.cancel (s : Dec) : Prop :=
  (∃ a : ℤ, s.1 = Sum.inl a ∧ s.2.2.1 = Sum.inl a) ∨
    ∃ a : ℤ, s.2.1 = Sum.inl a ∧ s.2.2.2 = Sum.inl a

/-- The number of decorated solutions of the case `(i, o)`: `i` candidates, `o` old
coordinates. -/
def caseCount (D : StageData) (Ω' : Finset (ℤ × ℤ)) (u : ℤ) (i o : ℕ) : ℕ :=
  ((decSols D.A D.L Ω' u).filter (fun s => s.cands.card = i ∧ s.nOld = o)).card

/-- The property of the kept set for the case `(i, o)`: on the event of Lemma 4(a), at most
`N^(1 + 15θ/2)` decorated solutions for every `u ≠ 0`. -/
def CaseEvent (T : ThinParams) (i o : ℕ) (D : StageData) (Ω' : Finset (ℤ × ℤ)) : Prop :=
  D.ThinSizes T Ω' → ∀ u : ℤ, u ≠ 0 →
    (caseCount D Ω' u i o : ℝ) ≤ (D.N : ℝ) ^ (1 + 15 / 2 * T.θ)

/-- The case statement for `(i, o)`: the property `CaseEvent` fails with probability at most
`1/100`, for `N ≥ N*(C₁)`. -/
def CaseItem (T : ThinParams) (σ : ℝ) (i o : ℕ) : Prop :=
  ThinItem T σ (1 / 100) (CaseEvent T i o)

/-- The case statements of Lemma 5 with `i ≥ 2` (the leaves of module T5). -/
structure CaseBounds : Prop where
  /-- "i = 2" (i), (ii): two candidates, two old coordinates. -/
  case22 : CaseItem paperThin (6 / 5) 2 2
  /-- "i = 2" (iii): two candidates, one old coordinate. -/
  case21 : CaseItem paperThin (6 / 5) 2 1
  /-- "i = 2" (iv): two candidates, no old coordinate. -/
  case20 : CaseItem paperThin (6 / 5) 2 0
  /-- "i = 3" (i): three candidates, one old coordinate. -/
  case31 : CaseItem paperThin (6 / 5) 3 1
  /-- "i = 3" (ii): three candidates, no old coordinate. -/
  case30 : CaseItem paperThin (6 / 5) 3 0
  /-- "i = 4": four candidates. -/
  case40 : CaseItem paperThin (6 / 5) 4 0

/- ## Non-vacuity of the cases (kernel-checked)

Old points `{0, 1}`, `L = 10`, candidates `(1, 0)`, `(2, 5)`, `(3, 9)`, `(4, 20)` with the points
`10, 11`; `15, 17`; `19, 22`; `30, 34`. -/

section Examples

/-- The candidates of the examples. -/
def exΩ : Finset (ℤ × ℤ) := {(1, 0), (2, 5), (3, 9), (4, 20)}

/-- The test of the examples: `s` is a decorated solution of the case `(i, o)`.  The first five
conditions say `s ∈ decSols {0, 1} 10 exΩ u` (`mem_decSols` in `T5/Basics.lean`). -/
def exCase (u : ℤ) (i o : ℕ) (s : Dec) : Prop :=
  s.1 ∈ slots {0, 1} exΩ ∧ s.2.1 ∈ slots {0, 1} exΩ ∧ s.2.2.1 ∈ slots {0, 1} exΩ ∧
    s.2.2.2 ∈ slots {0, 1} exΩ ∧ Dec.IsSol 10 u s ∧ s.cands.card = i ∧ s.nOld = o

instance (u : ℤ) (i o : ℕ) (s : Dec) : Decidable (exCase u i o s) := by
  unfold exCase; infer_instance

example : exCase 10 1 3 (Sum.inr ((1, 0), true), Sum.inl 0, Sum.inl 1, Sum.inl 0) := by decide
example : exCase 1 1 2 (Sum.inr ((1, 0), true), Sum.inl 0, Sum.inr ((1, 0), false), Sum.inl 0) := by
  decide
example : exCase (-11) 1 1
    (Sum.inr ((1, 0), false), Sum.inr ((1, 0), true), Sum.inr ((1, 0), false), Sum.inl 0) := by
  decide
example : exCase 2 1 0 (Sum.inr ((1, 0), true), Sum.inr ((1, 0), false),
    Sum.inr ((1, 0), false), Sum.inr ((1, 0), true)) := by decide
example : exCase (-4) 2 2
    (Sum.inr ((1, 0), false), Sum.inl 0, Sum.inr ((2, 5), false), Sum.inl 1) := by decide
example : exCase (-16) 2 1
    (Sum.inr ((1, 0), false), Sum.inr ((1, 0), true), Sum.inr ((2, 5), false), Sum.inl 0) := by
  decide
example : exCase 1 2 0 (Sum.inr ((1, 0), false), Sum.inr ((1, 0), true),
    Sum.inr ((2, 5), false), Sum.inr ((2, 5), true)) := by decide
example : exCase (-24) 3 1
    (Sum.inr ((1, 0), false), Sum.inr ((2, 5), false), Sum.inr ((3, 9), false), Sum.inl 0) := by
  decide
example : exCase 3 3 0 (Sum.inr ((1, 0), false), Sum.inr ((1, 0), true),
    Sum.inr ((2, 5), false), Sum.inr ((3, 9), false)) := by decide
example : exCase 6 4 0 (Sum.inr ((1, 0), false), Sum.inr ((2, 5), false),
    Sum.inr ((3, 9), false), Sum.inr ((4, 20), false)) := by decide

end Examples

end T5

end Erdos1194Log
