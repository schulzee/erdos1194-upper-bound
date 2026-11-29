import Erdos1194.Schedule
import Erdos1194.STT.Statements

/-!
# Non-vacuity tests (merge round 2)

A statement with hypotheses that no object satisfies is true and useless; a statement that asks
for an object of a possibly empty type is false (this happened: `CountingFinish`,
`StarTransversalTheorem` of version 2).  The theorems below show, with explicit small objects,
that the hypotheses of the main statement shapes are satisfiable.  No `sorry`.
-/

namespace Erdos1194Log

open Finset

/-- The hypotheses of the Stage Lemma (and of every statement of the form
`∀ D, D.Hyp C₁ Nstar σ → D.I.Nonempty → …`: `ThinItem`, `Lemma4`, `Lemma5`, `ThinnedExists`,
`Application`, `StageNumerics`) are satisfiable for every `C₁ > 0`, every threshold and every `σ`. -/
theorem hyp_nonvacuous (C₁ : ℝ) (hC : 0 < C₁) (Nstar : ℕ) (σ : ℝ) :
    ∃ D : StageData, D.Hyp C₁ Nstar σ ∧ D.I.Nonempty := by
  obtain ⟨N₀, hN, h8, P, hP⟩ := schedule C₁ Nstar (6 / 5) (23 / 20) hC stageParams_paper
  obtain ⟨h1, h2, -⟩ := hP 0
  have hpos := Nseq_pos (by omega : 1 ≤ N₀) 0
  refine ⟨⟨Nseq N₀ 0, P 0, ∅, {1}, 0⟩,
    ⟨le_trans hN (le_Nseq N₀ 0), h1, h2, by simp, isSidon_empty, by simp, ?_, ?_, fun _ => rfl,
      by simp, by positivity⟩, by simp⟩
  · intro u _
    rw [rep_empty]
    simpa using Real.rpow_nonneg (Nat.cast_nonneg (Nseq N₀ 0)) σ
  · intro d hd
    rw [mem_singleton] at hd
    subst hd
    refine ⟨le_rfl, ?_, by simp⟩
    show (1 : ℤ) ≤ 2 * ((Nseq N₀ 0 : ℕ) : ℤ)
    omega

/-- A star system with one class, `n` candidates and no conflict. -/
def oneClass (n : ℕ) : StarSystem (Fin n) Unit where
  cl := fun _ => ()
  cand := univ
  classes := {()}
  conf := ∅
  conf_sub := by simp
  conf_card := by simp
  conf_inj := by simp

/-- The hypotheses of the Star Transversal Theorem are satisfiable for all `k`, `a`, `α > 0`,
`ℓ₀`, by a system with a non-empty set of classes and a non-empty type of candidates. -/
theorem admissible_nonvacuous (k a : ℕ) (α : ℝ) (hα : 0 < α) (ℓ₀ : ℕ) :
    (oneClass (ℓ₀ + 1)).Admissible k a α ℓ₀ (ℓ₀ + 1) ∧ (oneClass (ℓ₀ + 1)).classes.Nonempty ∧
      Nonempty (Fin (ℓ₀ + 1)) := by
  refine ⟨⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, by simp [oneClass], ⟨0⟩⟩
  · simp only [oneClass, card_singleton]
    exact Nat.one_le_pow _ _ (by omega)
  · intro d _
    simp [oneClass, StarSystem.list]
  · intro c _ j _ _
    have hlog : 0 ≤ Real.log ((ℓ₀ + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ℓ₀ + 1))
    have : (0 : ℝ) ≤ α * ((ℓ₀ + 1 : ℕ) : ℝ) ^ (j - 1) * Real.log ((ℓ₀ + 1 : ℕ) : ℝ) := by positivity
    simpa [oneClass, StarSystem.deg] using this
  · intro T _ _
    simp [oneClass, StarSystem.codeg]
  · intro c _ f
    simp [oneClass, StarSystem.classDeg]
  · intro c₁ _ c₂ _ _
    simp [oneClass, StarSystem.commonDeg]

/-- The hypotheses of the counting finish are satisfiable (same system). -/
theorem countingFinish_hyp_nonvacuous (n : ℕ) :
    (∀ d ∈ (oneClass (n + 1)).classes, n + 1 ≤ ((oneClass (n + 1)).list d).card) ∧
    (∀ c ∈ (oneClass (n + 1)).cand, ∑ R ∈ (oneClass (n + 1)).conf.filter (fun R => c ∈ R),
      (2 / ((n + 1 : ℕ) : ℝ)) ^ (R.card - 1) ≤ 1 / 2) := by
  refine ⟨fun d _ => by simp [oneClass, StarSystem.list], fun c _ => ?_⟩
  simp [oneClass]

/-- A trimmed system exists (`k = a = 1`, `ℓ = 2`); with `STT.initState_isState` this gives a
state, so `IsState` is satisfiable. -/
theorem trimmed_nonvacuous : STT.Trimmed (oneClass 2) 1 1 2 ∧ STT.DegBound (oneClass 2) 2 := by
  refine ⟨⟨by simp [oneClass], ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro d _
    simp [oneClass, StarSystem.list]
  · intro c _
    simp [oneClass]
  · intro T _ _
    simp [oneClass, StarSystem.codeg]
  · intro c _ f
    simp [oneClass, StarSystem.classDeg]
  · intro c₁ _ c₂ _ _
    simp [oneClass, StarSystem.commonDeg]
  · intro c _ j _ _
    have hlog : 0 ≤ Real.log ((2 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
    have : (0 : ℝ) ≤ STT.alpha * ((2 : ℕ) : ℝ) ^ (j - 1) * Real.log ((2 : ℕ) : ℝ) := by
      unfold STT.alpha
      positivity
    simpa [oneClass, StarSystem.deg] using this

end Erdos1194Log
