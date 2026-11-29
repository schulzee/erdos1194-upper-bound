import Erdos1194.T5.CaseOne
import Erdos1194.Thin4ab
import Erdos1194.Bernstein
import Erdos1194.Asymptotics

/-!
# Erdős 1194, upper side: Lemma 5 (module T5) — the summation over the cases (no `sorry`)

`lemma5_of_caseItems`: the ten case statements give Lemma 5.
`lemma5_of`: the six case statements with `i ≥ 2` (`T5.CaseBounds`) give Lemma 5; the four
statements with `i = 1` are theorems of `T5/CaseOne.lean`.

Probabilities: Lemma 4(a) fails with probability at most `1/40`, each case with probability at
most `1/100`; `1/40 + 10/100 = 1/8 ≤ 1/4`.  Numbers: `10·N^(1 + 15θ/2) ≤ N^(23/20)` for `θ = 1/60`
and large `N` (`asymPowLog`; `1 + 1/8 < 23/20`).
-/

namespace Erdos1194Log

open Finset Erdos207 Erdos207.FiniteLaw
open scoped NNReal

/-- The ten case statements give Lemma 5. -/
theorem lemma5_of_caseItems
    (hall : ∀ p ∈ T5.casePairs, T5.CaseItem paperThin (6 / 5) p.1 p.2) :
    Lemma5 paperThin (6 / 5) (23 / 20) := by
  have ha : Lemma4a paperThin (6 / 5) :=
    lemma4a_of stageNumerics asymExp bernsteinUpperSimple bernsteinLower
  have hitem := ha.and
    (T5.thinItem_all T5.casePairs (fun p => T5.CaseEvent paperThin p.1 p.2) hall)
  intro C₁ hC
  obtain ⟨N₁, h1⟩ := hitem C₁ hC
  obtain ⟨N₂, h2⟩ := asymPowLog 10 1 (1 + 15 / 2 * paperThin.θ) (23 / 20) 0 0 one_pos
    (by norm_num [paperThin])
  refine ⟨max N₁ N₂, fun D hD hne => ?_⟩
  have hp := h1 D (hD.mono (le_max_left _ _)) hne
  have hnum := h2 D.N ((le_max_right _ _).trans hD.hN)
  simp only [Real.rpow_zero, mul_one, one_mul] at hnum
  have hcard : (T5.casePairs.card : ℝ) = 10 := by
    have : T5.casePairs.card = 10 := by decide
    rw [this]
    norm_num
  rw [hcard] at hp
  have hGood : ∀ ω : {c // c ∈ D.Cand} → Bool,
      (D.ThinSizes paperThin (D.kept ω) ∧
        ∀ p ∈ T5.casePairs, T5.CaseEvent paperThin p.1 p.2 D (D.kept ω)) →
      (D.ThinSizes paperThin (D.kept ω) ∧ ∀ u : ℤ, u ≠ 0 →
        (rep (D.A ∪ (pts (D.kept ω)).image (fun b => b + D.L)) u : ℝ) ≤
          rep D.A u + (D.N : ℝ) ^ (23 / 20 : ℝ)) := by
    rintro ω ⟨hsz, hcase⟩
    refine ⟨hsz, fun u hu => ?_⟩
    have hA := T5.rep_le_add_card_decSols D.A D.L (D.kept ω) u
    have hB := T5.card_decSols_le D (D.kept ω) u
    have hAB : (rep (D.A ∪ (pts (D.kept ω)).image (fun b => b + D.L)) u : ℝ) ≤
        rep D.A u + ∑ p ∈ T5.casePairs, (T5.caseCount D (D.kept ω) u p.1 p.2 : ℝ) := by
      exact_mod_cast hA.trans (Nat.add_le_add_left hB _)
    have hS := Finset.sum_le_card_nsmul T5.casePairs
      (fun p => (T5.caseCount D (D.kept ω) u p.1 p.2 : ℝ)) _
      (fun p hp => hcase p hp hsz u hu)
    rw [nsmul_eq_mul, hcard] at hS
    linarith
  have hmono := (D.thinLaw paperThin.θ).probability_mono
    (fun ω (h : ¬ (D.ThinSizes paperThin (D.kept ω) ∧ ∀ u : ℤ, u ≠ 0 →
        (rep (D.A ∪ (pts (D.kept ω)).image (fun b => b + D.L)) u : ℝ) ≤
          rep D.A u + (D.N : ℝ) ^ (23 / 20 : ℝ))) hG => h (hGood ω hG))
  have hnot := (D.thinLaw paperThin.θ).probability_not
    (fun ω => D.ThinSizes paperThin (D.kept ω) ∧ ∀ u : ℤ, u ≠ 0 →
        (rep (D.A ∪ (pts (D.kept ω)).image (fun b => b + D.L)) u : ℝ) ≤
          rep D.A u + (D.N : ℝ) ^ (23 / 20 : ℝ))
  have hle1 := (D.thinLaw paperThin.θ).probability_le_one
    (fun ω => D.ThinSizes paperThin (D.kept ω) ∧ ∀ u : ℤ, u ≠ 0 →
        (rep (D.A ∪ (pts (D.kept ω)).image (fun b => b + D.L)) u : ℝ) ≤
          rep D.A u + (D.N : ℝ) ^ (23 / 20 : ℝ))
  have hmono' := NNReal.coe_le_coe.mpr hmono
  rw [hnot, NNReal.coe_sub hle1, NNReal.coe_one] at hmono'
  show (3 / 4 : ℝ) ≤ (((D.thinLaw paperThin.θ).probability
    (fun ω => D.ThinSizes paperThin (D.kept ω) ∧ ∀ u : ℤ, u ≠ 0 →
        (rep (D.A ∪ (pts (D.kept ω)).image (fun b => b + D.L)) u : ℝ) ≤
          rep D.A u + (D.N : ℝ) ^ (23 / 20 : ℝ)) : ℝ≥0) : ℝ)
  linarith

/-- **T5, summation.**  The six case statements with `i ≥ 2` give Lemma 5; the four statements
with `i = 1` are `T5.caseItem_13` and `T5.caseItem_1low`. -/
theorem lemma5_of : T5.CaseBounds → Lemma5 paperThin (6 / 5) (23 / 20) := by
  intro h
  apply lemma5_of_caseItems
  intro p hp
  simp only [T5.casePairs, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact T5.caseItem_13
  · exact T5.caseItem_1low (by norm_num)
  · exact T5.caseItem_1low (by norm_num)
  · exact T5.caseItem_1low (by norm_num)
  · exact h.case22
  · exact h.case21
  · exact h.case20
  · exact h.case31
  · exact h.case30
  · exact h.case40

end Erdos1194Log
