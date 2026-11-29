import Erdos1194.FarBlock

/-!
# Erdős 1194, upper side: module L4a, one step of the construction (complete proof, no `sorry`)

Step `j - 1 → j` of §7 of the paper: `I_j = [1, 2N_j] ∖ 𝒟(A_{j-1})`, `L_j = 2P_j + 1`,
`A_j = A_{j-1} ∪ (L_j + B_j)`; (R1)–(R5) from the Stage Lemma and Lemma 1.
-/

namespace Erdos1194Log

open Finset

/-- Module L4a. -/
theorem stageStep : StageStep := by
  intro C₁ Nstar σ τ hSL N N' P P' K A hN' hN1 hNs hPlo hPhi hPP h2N hK hInv
  subst hN'
  have hAne : A ≠ ∅ := by
    intro h
    have h1 := hInv.cov 1 le_rfl (by omega)
    rw [h] at h1
    simp at h1
  have hIsub : (Finset.Icc 1 (2 * ((2 * N : ℕ) : ℤ))).filter (fun d => d ∉ diffs A) ⊆
      Finset.Icc (2 * (N : ℤ) + 1) (4 * N) := by
    intro d hd
    rw [mem_filter, mem_Icc] at hd
    rw [mem_Icc]
    by_contra hcon
    have h1 : d ≤ 2 * (N : ℤ) := by
      have := hd.1.2
      push_cast at this
      omega
    exact hd.2 (hInv.cov d hd.1.1 h1)
  have hIc : ((Finset.Icc 1 (2 * ((2 * N : ℕ) : ℤ))).filter (fun d => d ∉ diffs A)).card ≤
      2 * N := by
    have h1 := card_le_card hIsub
    rw [Int.card_Icc] at h1
    omega
  obtain ⟨B, hB, hBS, hBc, hS2, hS3, hS4⟩ := hSL (2 * N) hNs P' hPlo hPhi A
    (fun a ha => ⟨(hInv.bd a ha).1, by have := (hInv.bd a ha).2; omega⟩) hInv.sidon
    (by have := hInv.card; omega)
    (fun u hu => (hInv.cod u hu).trans hK)
    ((Finset.Icc 1 (2 * ((2 * N : ℕ) : ℤ))).filter (fun d => d ∉ diffs A))
    (fun d hd => by
      rw [mem_filter, mem_Icc] at hd
      exact ⟨hd.1.1, hd.1.2, hd.2⟩)
    (2 * (P' : ℤ) + 1) (fun h => absurd h hAne)
    (fun a ha => by have := (hInv.bd a ha).2; omega) (by omega)
  obtain ⟨hSid, -, hNew⟩ := farBlock A B (P' : ℤ) (2 * (P' : ℤ) + 1) ((P' : ℤ) - 1) hInv.sidon
    (fun a ha => ⟨(hInv.bd a ha).1, by have := (hInv.bd a ha).2; omega⟩) hBS hB
    (disjoint_comm.mp hS3) (by rw [max_eq_left (by omega)]; omega)
  refine ⟨A ∪ B.image (fun b => b + (2 * (P' : ℤ) + 1)), subset_union_left,
    ⟨hSid, ?_, ?_, ?_, ?_⟩, ?_⟩
  · calc (A ∪ B.image (fun b => b + (2 * (P' : ℤ) + 1))).card
        ≤ A.card + (B.image (fun b => b + (2 * (P' : ℤ) + 1))).card := card_union_le _ _
      _ ≤ A.card + B.card := Nat.add_le_add_left card_image_le _
      _ ≤ 4 * (2 * N) := by rw [hBc]; have := hInv.card; omega
  · intro m h1 h2
    by_cases hm : m ∈ diffs A
    · exact diffs_mono subset_union_left hm
    · have hmI : m ∈ (Finset.Icc 1 (2 * ((2 * N : ℕ) : ℤ))).filter (fun d => d ∉ diffs A) :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, h2⟩, hm⟩
      obtain ⟨b₁, hb₁, b₂, hb₂, hne, hd⟩ := mem_diffs.mp ((hS2 m h1 h2).mpr hmI)
      exact mem_diffs.mpr ⟨b₁ + (2 * (P' : ℤ) + 1),
        mem_union_right _ (mem_image_of_mem _ hb₁), b₂ + (2 * (P' : ℤ) + 1),
        mem_union_right _ (mem_image_of_mem _ hb₂), by omega, by omega⟩
  · intro u hu
    have h1 := hS4 u hu
    have h2 := hInv.cod u hu
    linarith
  · intro a ha
    rcases mem_union.mp ha with h | h
    · have := hInv.bd a h
      omega
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp h
      have := hB b hb
      omega
  · intro m hm hpos hnot
    rcases hNew m hm hpos with h | h | h
    · exact absurd h hnot
    · by_contra hle
      have h2 : m ≤ 2 * ((2 * N : ℕ) : ℤ) := by push_cast at hle ⊢; omega
      have hmI := (hS2 m (by omega) h2).mp h
      have h3 := mem_Icc.mp (hIsub hmI)
      push_cast at hle
      omega
    · have h1 := lt_of_le_of_lt (le_max_left _ _) h
      push_cast
      omega

end Erdos1194Log
