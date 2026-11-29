import Erdos1194.Statements

/-!
# Erdős 1194, upper side: module L1, the far block (Lemma 1; complete proof, no `sorry`)
-/

namespace Erdos1194Log

open Finset

/-- Module L1. -/
theorem farBlock : FarBlock := by
  intro A B P L M hA hAb hB hBb hdisj hL
  have hL1 : M + P + 1 ≤ L := by have := le_max_left P M; omega
  have hL2 : M + M + 1 ≤ L := by have := le_max_right P M; omega
  -- a difference of `A` is not a difference of `B`
  have cross : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b₁ ∈ B, ∀ b₂ ∈ B, a₁ - a₂ = b₁ - b₂ →
      a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ h1 a₂ h2 b₁ h3 b₂ h4 h
    by_cases hne : a₁ = a₂
    · exact ⟨hne, by omega⟩
    · exfalso
      have hb : b₁ ≠ b₂ := by omega
      have m1 : a₁ - a₂ ∈ diffs A := mem_diffs.mpr ⟨a₁, h1, a₂, h2, hne, rfl⟩
      have m2 : a₁ - a₂ ∈ diffs B := mem_diffs.mpr ⟨b₁, h3, b₂, h4, hb, h.symm⟩
      exact Finset.disjoint_left.mp hdisj m1 m2
  -- every element is old (in `[0, M]`) or new (`y + L`, `y ∈ [0, P)`)
  have key : ∀ x ∈ A ∪ B.image (fun b => b + L),
      (x ∈ A ∧ 0 ≤ x ∧ x ≤ M) ∨ (∃ y ∈ B, x = y + L ∧ 0 ≤ y ∧ y < P) := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact Or.inl ⟨h, hAb x h⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      exact Or.inr ⟨y, hy, rfl, hBb y hy⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb c hc d hd h
    rcases key a ha with ⟨ha, ha0, ha1⟩ | ⟨a', ha', rfl, ha0, ha1⟩ <;>
    rcases key b hb with ⟨hb, hb0, hb1⟩ | ⟨b', hb', rfl, hb0, hb1⟩ <;>
    rcases key c hc with ⟨hc, hc0, hc1⟩ | ⟨c', hc', rfl, hc0, hc1⟩ <;>
    rcases key d hd with ⟨hd, hd0, hd1⟩ | ⟨d', hd', rfl, hd0, hd1⟩ <;>
    first
      | omega
      | exact hA a ha b hb c hc d hd h
      | (have h5 := hB a' ha' b' hb' c' hc' d' hd' (by omega); omega)
      | (have h5 := cross c hc d hd a' ha' b' hb' (by omega); omega)
      | (have h5 := cross b hb d hd a' ha' c' hc' (by omega); omega)
      | (have h5 := cross a ha c hc b' hb' d' hd' (by omega); omega)
      | (have h5 := cross a ha b hb c' hc' d' hd' (by omega); omega)
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx'
    have h1 := hAb _ hx
    have h2 := hBb y hy
    omega
  · intro x hx hpos
    obtain ⟨p, hp, q, hq, hpq, rfl⟩ := mem_diffs.mp hx
    rcases key p hp with ⟨hp, hp0, hp1⟩ | ⟨p', hp', rfl, hp0, hp1⟩ <;>
    rcases key q hq with ⟨hq, hq0, hq1⟩ | ⟨q', hq', rfl, hq0, hq1⟩
    · exact Or.inl (mem_diffs.mpr ⟨p, hp, q, hq, hpq, rfl⟩)
    · omega
    · right; right
      exact max_lt (by omega) (by omega)
    · right; left
      exact mem_diffs.mpr ⟨p', hp', q', hq', by omega, by omega⟩

end Erdos1194Log
