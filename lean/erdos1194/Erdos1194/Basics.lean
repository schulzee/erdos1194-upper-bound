import Erdos1194.Statements

/-!
# Erdős 1194, upper side: basic lemmas shared by the modules of the conflict system

Membership in `pt`, `pts`; symmetry of `diffs` and of `Φ₀`; `[-2N, 2N] ⊆ Φ₀`.
(Collected at the merge of the work packages WP-1 … WP-5; no `sorry`.)
-/

namespace Erdos1194Log

open Finset

theorem neg_mem_diffs {X : Finset ℤ} {x : ℤ} (h : x ∈ diffs X) : -x ∈ diffs X := by
  obtain ⟨a, ha, b, hb, hab, e⟩ := mem_diffs.mp h
  exact mem_diffs.mpr ⟨b, hb, a, ha, Ne.symm hab, by omega⟩

theorem mem_pt {c : ℤ × ℤ} {x : ℤ} : x ∈ pt c ↔ x = c.2 ∨ x = c.2 + c.1 := by
  unfold pt
  simp

theorem mem_pts {S : Finset (ℤ × ℤ)} {x : ℤ} : x ∈ pts S ↔ ∃ c ∈ S, x ∈ pt c := by
  unfold pts
  simp

/-- `Φ₀` is symmetric. -/
theorem neg_mem_Phi0 (D : StageData) {x : ℤ} (h : x ∈ D.Phi0) : -x ∈ D.Phi0 := by
  unfold StageData.Phi0 at h ⊢
  rw [mem_union] at h ⊢
  rcases h with h | h
  · exact Or.inl (neg_mem_diffs h)
  · rw [mem_Icc] at h
    exact Or.inr (mem_Icc.mpr ⟨by omega, by omega⟩)

/-- `Φ₀` contains the interval `[-2N, 2N]`. -/
theorem mem_Phi0_of_le (D : StageData) {x : ℤ} (h1 : -(2 * (D.N : ℤ)) ≤ x)
    (h2 : x ≤ 2 * (D.N : ℤ)) : x ∈ D.Phi0 := by
  unfold StageData.Phi0
  exact mem_union_right _ (mem_Icc.mpr ⟨h1, h2⟩)

end Erdos1194Log
