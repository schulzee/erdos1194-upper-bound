import Erdos1194.Statements

/-!
# Sanity examples for `H₀` and the statements (kernel-checked)

A tiny stage: `N = 1`, `P = 5`, `A = ∅`, `I = {1, 2}`; `W = 3`, six candidates.
-/

namespace Erdos1194Log

/-- The tiny stage. -/
def tiny : StageData := ⟨1, 5, ∅, {1, 2}, 0⟩

example : tiny.W = 3 := by decide
example : tiny.Phi0 = {-2, -1, 0, 1, 2} := by decide
example : tiny.Cand.card = 6 := by decide
-- two candidates with the common point 0: (g1) fails (0 ∈ Φ₀)
example : Bad tiny.Phi0 {(1, 0), (2, 0)} := by decide
example : ({(1, 0), (2, 0)} : Finset (ℤ × ℤ)) ∈ tiny.H0 := by decide
-- a singleton is not in H₀
example : ({(1, 0)} : Finset (ℤ × ℤ)) ∉ tiny.H0 := by decide
-- two candidates of one class are not in H₀
example : ({(1, 0), (1, 1)} : Finset (ℤ × ℤ)) ∉ tiny.H0 := by decide
example : tiny.ClassRange := by unfold StageData.ClassRange; decide

end Erdos1194Log
