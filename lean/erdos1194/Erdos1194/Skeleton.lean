import Erdos1194.ProbBasics
import Erdos1194.Bernstein
import Erdos1194.LemmaT
import Erdos1194.Asymptotics
import Erdos1194.CountingFinish
import Erdos1194.CommonTriples
import Erdos1194.STT.Round
import Erdos1194.Thin4ab
import Erdos1194.Thin4cde
import Erdos1194.Thin4fg
import Erdos1194.Thin4hi
import Erdos1194.Application
import Erdos1194.T5.Assembly
import Erdos1194.STT.Deterministic
import Erdos1194.STT.Schedule
import Erdos1194.STT.Destroy
import Erdos1194.STT.ClaimA
import Erdos1194.STT.Shrink
import Erdos1194.STT.Weight
import Erdos1194.STT.ExpectY
import Erdos1194.STT.DegOver
import Erdos1194.T5.CaseTwo
import Erdos1194.T5.CaseThree
import Erdos1194.T5.CaseFour
import Erdos1194.Schedule
import Erdos1194.StageStep
import Erdos1194.Limit
import Erdos1194.ConflictSystem

/-!
# Erdős 1194, upper side: the end-to-end skeleton

Part A: the implications between the frozen statements.  Every proof in part A is complete.
Part B: the leaf module theorems.  Each one is `sorry` until its work package is done; the list is
in `SORRY_LIST.md`.  A leaf that has a proof moves to its own file and is imported here.
Part C: the main theorem, assembled from part A and part B.
-/

namespace Erdos1194Log

open Finset Erdos207
open scoped NNReal

/- ## Part A. Proved implications -/

/-- The Stage Lemma in the vocabulary of `StageData`. -/
theorem stageLemma_of_data {C₁ : ℝ} {Nstar : ℕ} {σ τ : ℝ}
    (h : ∀ D : StageData, D.Hyp C₁ Nstar σ → D.Concl τ) : StageLemma C₁ Nstar σ τ := by
  intro N hN P hPlo hPhi A hA hSid hcard hcod I hI L hL0 hL hL3
  exact h ⟨N, P, A, I, L⟩ ⟨hN, hPlo, hPhi, hA, hSid, hcard, hcod, hI, hL0, hL, hL3⟩

/-- The case `I = ∅` of the Stage Lemma: `B = ∅`. -/
theorem StageData.concl_of_empty (D : StageData) (τ : ℝ) (hI : D.I = ∅) : D.Concl τ := by
  refine ⟨∅, by simp, isSidon_empty, by simp [hI], ?_, by simp, ?_⟩
  · intro d _ _
    simp [hI]
  · intro u _
    have h0 : (0 : ℝ) ≤ (D.N : ℝ) ^ τ := Real.rpow_nonneg (Nat.cast_nonneg _) τ
    simp only [image_empty, union_empty]
    linarith

/-- M5 glue (module A2): the Star Transversal Theorem, the application, the thinned system and
Lemma 2 give the Stage Lemma. -/
theorem stageFromStar_of {T : ThinParams} {σ τ : ℝ} {k a : ℕ}
    (hApp : Application T σ k a) (hThin : ThinnedExists T σ τ) (hTr : TransversalLemma) :
    StageFromStar σ τ := by
  intro hSTT
  obtain ⟨α, hα, ℓ₀, hS⟩ := hSTT k a
  obtain ⟨C₁, hC₁, N₁, hA1⟩ := hApp α ℓ₀ hα
  obtain ⟨N₂, hT⟩ := hThin C₁ hC₁
  refine ⟨C₁, max N₁ N₂, hC₁, stageLemma_of_data fun D hD => ?_⟩
  by_cases hIe : D.I = ∅
  · exact D.concl_of_empty τ hIe
  have hne : D.I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hIe
  obtain ⟨Ω', hΩ', hgood, hinv⟩ := hT D (hD.mono (le_max_right _ _)) hne
  obtain ⟨S, ℓ, hcl, hcand, hclasses, hconf, hadm⟩ :=
    hA1 D (hD.mono (le_max_left _ _)) hne Ω' hΩ' hgood
  obtain ⟨s, hs1, hs2⟩ := hS (ℤ × ℤ) ℤ S ℓ hadm
  have hTrsub : S.classes.image s ⊆ S.cand := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hc
    exact (mem_filter.mp (hs1 d hd)).1
  have hcls : ∀ d ∈ S.classes, (s d).1 = d := by
    intro d hd
    have h := (mem_filter.mp (hs1 d hd)).2
    rw [hcl] at h
    exact h
  have huniq : ∀ d ∈ D.I, ∃! c, c ∈ S.classes.image s ∧ c.1 = d := by
    intro d hd
    rw [← hclasses] at hd
    refine ⟨s d, ⟨mem_image_of_mem s hd, hcls d hd⟩, ?_⟩
    rintro c ⟨hc, hcd⟩
    obtain ⟨d', hd', rfl⟩ := mem_image.mp hc
    rw [hcls d' hd'] at hcd
    rw [hcd]
  have hnoconf : ∀ R ∈ D.H0, ¬ R ⊆ S.classes.image s := fun R hR hsub =>
    hs2 R (hconf R hR (hsub.trans hTrsub)) hsub
  obtain ⟨hB1, hB2, hB3, hB4, hB5⟩ :=
    hTr D hD.hI (S.classes.image s) (hTrsub.trans (hcand.trans hΩ')) huniq hnoconf
  refine ⟨pts (S.classes.image s), hB1, hB2, hB3, hB4, hB5, ?_⟩
  intro u hu
  have hsub : D.A ∪ (pts (S.classes.image s)).image (fun b => b + D.L) ⊆
      D.A ∪ (pts Ω').image (fun b => b + D.L) :=
    union_subset_union_right
      (image_subset_image (biUnion_subset_biUnion_of_subset_left _ (hTrsub.trans hcand)))
  have h1 : (rep (D.A ∪ (pts (S.classes.image s)).image (fun b => b + D.L)) u : ℝ) ≤
      rep (D.A ∪ (pts Ω').image (fun b => b + D.L)) u := by
    exact_mod_cast rep_mono hsub u
  exact h1.trans (hinv u hu)

/-- The first stage (`j = 0`): `A = ∅`, `I = [1, 2N]`, `L = 0`. -/
theorem firstStage {C₁ : ℝ} {Nstar : ℕ} {σ τ : ℝ} (h : StageLemma C₁ Nstar σ τ) {N P : ℕ}
    (hN : Nstar ≤ N) (hPlo : C₁ * (N : ℝ) ^ 3 / Real.log N ≤ P) (hPhi : P ≤ N ^ 4) :
    ∃ A : Finset ℤ, StageInv N P ((N : ℝ) ^ τ) A := by
  obtain ⟨B, hB, hS, hc, hS2, -, hS4⟩ := h N hN P hPlo hPhi ∅ (by simp) isSidon_empty (by simp)
    (by
      intro u _
      rw [rep_empty]
      simpa using Real.rpow_nonneg (Nat.cast_nonneg N) σ)
    (Finset.Icc 1 (2 * (N : ℤ)))
    (by
      intro d hd
      rw [mem_Icc] at hd
      exact ⟨hd.1, hd.2, by simp⟩)
    0 (fun _ => rfl) (by simp) (by positivity)
  refine ⟨B, hS, ?_, ?_, ?_, ?_⟩
  · rw [hc, Int.card_Icc]
    omega
  · intro m h1 h2
    exact (hS2 m h1 h2).mpr (mem_Icc.mpr ⟨h1, h2⟩)
  · intro u hu
    have h4 := hS4 u hu
    simpa using h4
  · intro a ha
    have h5 := hB a ha
    exact ⟨h5.1, by have := h5.2; omega⟩

/-- M1 glue (module L4): the schedule, the step and the limit give Theorem R. -/
theorem theoremR_of (hSch : Schedule) (hStep : StageStep) (hLim : Limit) : TheoremR := by
  intro C₁ Nstar σ τ hC hpar hSL
  obtain ⟨N₀, hN₀, h8, P, hP⟩ := hSch C₁ Nstar σ τ hC hpar
  let K : ℕ → ℝ := fun j => ∑ i ∈ range (j + 1), (Nseq N₀ i : ℝ) ^ τ
  have hNs : ∀ j, Nstar ≤ Nseq N₀ j := fun j => le_trans hN₀ (le_Nseq N₀ j)
  have step : ∀ (j : ℕ) (A : Finset ℤ), StageInv (Nseq N₀ j) (P j) (K j) A →
      ∃ A' : Finset ℤ, A ⊆ A' ∧ StageInv (Nseq N₀ (j + 1)) (P (j + 1)) (K (j + 1)) A' ∧
        ∀ m ∈ diffs A', 0 < m → m ∉ diffs A → (Nseq N₀ (j + 1) : ℤ) < m := by
    intro j A hA
    obtain ⟨-, -, -, h4, -, h6⟩ := hP j
    obtain ⟨g1, g2, -, -, g5, -⟩ := hP (j + 1)
    have hK : K (j + 1) = K j + (Nseq N₀ (j + 1) : ℝ) ^ τ := Finset.sum_range_succ _ _
    rw [hK]
    exact hStep C₁ Nstar σ τ hSL (Nseq N₀ j) (Nseq N₀ (j + 1)) (P j) (P (j + 1)) (K j) A
      (Nseq_succ N₀ j) (Nseq_pos (by omega) j) (hNs (j + 1)) g1 g2 (by omega) g5 h6 hA
  obtain ⟨A₀, hA₀⟩ := firstStage hSL (hNs 0) (hP 0).1 (hP 0).2.1
  have hK0 : K 0 = (Nseq N₀ 0 : ℝ) ^ τ := by simp [K]
  have hA₀' : StageInv (Nseq N₀ 0) (P 0) (K 0) A₀ := by rw [hK0]; exact hA₀
  let seq : (j : ℕ) → {A : Finset ℤ // StageInv (Nseq N₀ j) (P j) (K j) A} := fun j =>
    Nat.rec (motive := fun j => {A : Finset ℤ // StageInv (Nseq N₀ j) (P j) (K j) A})
      ⟨A₀, hA₀'⟩
      (fun j ih => ⟨Classical.choose (step j ih.1 ih.2),
        (Classical.choose_spec (step j ih.1 ih.2)).2.1⟩) j
  refine hLim (1.01 * C₁) N₀ P K (fun j => (seq j).1) h8 (fun j => (hP j).2.2.1) ?_
    (fun j => (seq j).2) ?_
  · intro j
    exact (Classical.choose_spec (step j (seq j).1 (seq j).2)).1
  · intro j
    exact (Classical.choose_spec (step j (seq j).1 (seq j).2)).2.2

/-- Top glue: Theorem R and the Stage Lemma for some constants give the main statement. -/
theorem main_of {σ τ : ℝ} (hpar : StageParams σ τ) (hR : TheoremR)
    (hStage : ∃ (C₁ : ℝ) (Nstar : ℕ), 0 < C₁ ∧ StageLemma C₁ Nstar σ τ) : MainStatement := by
  obtain ⟨C₁, Nstar, hC, h⟩ := hStage
  exact hR C₁ Nstar σ τ hC hpar h

/- ## Part B. Leaf module theorems (work packages; see `WORKPLAN.md` and `SORRY_LIST.md`) -/

-- M1
-- `farBlock : FarBlock` is proved in `Erdos1194/FarBlock.lean`
-- `schedule : Schedule` is proved in `Erdos1194/Schedule.lean`
-- `stageStep : StageStep` is proved in `Erdos1194/StageStep.lean`
-- `limit : Limit` is proved in `Erdos1194/Limit.lean`

-- M2
-- `transversalLemma : TransversalLemma` is proved in `Erdos1194/Transversal.lean`
-- M2 is complete: `transversalLemma`, `h0Structure`, `h0Pairs`, `h0Relation`, `patternCount`,
-- `h0Triples`, `h0Quads`, `h0CommonPartners`, `phi0Codegree`, `h0QuadsClass`, `repBasics` are proved
-- (`Erdos1194/ConflictSystem.lean` and the modules that it imports).

-- M3: Lemma 4 is complete (`Thin4ab.lean`, `Thin4cde.lean`, `Thin4fg.lean`, `Thin4hi.lean`).
-- Lemma 5: all ten cases are proved (`Erdos1194/T5/CaseOne.lean`, `CaseTwo.lean`, `CaseThree.lean`,
-- `CaseFour.lean`).  There is no leaf left: this file has no `sorry`.

-- M4: the statements of the round (`Erdos1194/STT/Statements.lean`).  The counting finish, the
-- assembly and the Round Lemma glue are proved (`CountingFinish.lean`, `STT/Assembly.lean`,
-- `STT/Round.lean`).

-- M5
-- `application` is proved in `Erdos1194/Application.lean`

/- ## Part C. The chain to the main statement -/

/-- Milestone M1: Theorem R, with a complete proof (no `sorry` below it). -/
theorem theoremR : TheoremR := theoremR_of schedule stageStep limit

theorem lemma4a : Lemma4a paperThin (6 / 5) :=
  lemma4a_of stageNumerics asymExp bernsteinUpperSimple bernsteinLower

theorem lemma4b : Lemma4b paperThin (6 / 5) := lemma4b_of stageNumerics asymPowLog

theorem lemma4 : Lemma4 paperThin (6 / 5) :=
  lemma4_of_items lemma4a lemma4b lemma4c lemma4d lemma4e lemma4f3 lemma4f2 lemma4g lemma4h lemma4i

theorem lemma5 : Lemma5 paperThin (6 / 5) (23 / 20) :=
  lemma5_of ⟨T5.caseItem_22, T5.caseItem_21, T5.caseItem_20, T5.caseItem_31, T5.caseItem_30, T5.caseItem_40⟩

theorem thinnedExists : ThinnedExists paperThin (6 / 5) (23 / 20) := thinnedExists_of lemma4 lemma5

theorem sttLocalBounds : STT.LocalBounds := localBounds
theorem sttRoundDeterministic : STT.RoundDeterministic := roundDeterministic
theorem sttScheduleLemma : STT.ScheduleLemma := scheduleLemma
theorem sttNumerics : STT.Numerics := numerics
theorem sttDestroyInequality : STT.DestroyInequality := destroyInequality_of localBounds
theorem sttClaimA : STT.ClaimA := claimA_of localBounds numerics
theorem sttClaimShrink : STT.ClaimShrink := claimShrink_of localBounds numerics
theorem sttDist1 : STT.Dist1 := dist1_of localBounds numerics sttDestroyInequality
theorem sttWeightRecursion : STT.WeightRecursion := weightRecursion_of roundDeterministic numerics
theorem sttExpectY : STT.ExpectY := expectY_of localBounds numerics sttDestroyInequality
theorem sttDist2 : STT.Dist2 := dist2_of localBounds numerics sttDestroyInequality
theorem sttDegOver : STT.DegOver := degOver_of localBounds numerics sttDestroyInequality

theorem sttRoundLemma : STT.RoundLemma :=
  roundLemma_of sttNumerics sttRoundDeterministic sttClaimA sttClaimShrink sttDestroyInequality
    sttExpectY sttDist1 sttDist2 sttDegOver sttWeightRecursion

theorem starTransversal : StarTransversalTheorem :=
  starTransversal_of sttRoundLemma sttScheduleLemma countingFinish

theorem stageFromStar : StageFromStar (6 / 5) (23 / 20) :=
  stageFromStar_of application thinnedExists transversalLemma

/-- The main theorem (modulo the leaves of part B). -/
theorem erdos_1194_upper_log : MainStatement :=
  main_of stageParams_paper theoremR (stageFromStar starTransversal)

end Erdos1194Log
