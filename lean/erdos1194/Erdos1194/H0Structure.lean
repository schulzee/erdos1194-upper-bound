import Erdos1194.Transversal

/-!
# Erdős 1194, upper side: module C1, first part: Lemma 3(a) (complete proof, no `sorry`)

A minimal bad set has 2, 3 or 4 members: a set with at most one member is good; in a set with more
than 4 members every failure of (g1) or (g2) lies in a proper subset with at most 4 members.
-/

namespace Erdos1194Log

open Finset

/-- Module C1, Lemma 3(a). -/
theorem h0Structure : H0Structure := by
  intro D R hR
  unfold StageData.H0 at hR
  rw [mem_filter, mem_powerset] at hR
  obtain ⟨-, ⟨hDC, hnotgood⟩, hmin⟩ := hR
  refine ⟨?_, ?_, hDC⟩
  · by_contra hlt
    have hle : R.card ≤ 1 := by omega
    rw [Finset.card_le_one] at hle
    apply hnotgood
    constructor
    · intro c hc c' hc' hne
      exact absurd (hle c hc c' hc') hne
    · intro a ha b hb e he f hf h
      obtain ⟨ca, hca, ha'⟩ := mem_pts.mp ha
      obtain ⟨cb, hcb, hb'⟩ := mem_pts.mp hb
      obtain ⟨ce, hce, he'⟩ := mem_pts.mp he
      obtain ⟨cf, hcf, hf'⟩ := mem_pts.mp hf
      rw [hle cb hcb ca hca] at hb'
      rw [hle ce hce ca hca] at he'
      rw [hle cf hcf ca hca] at hf'
      rw [mem_pt] at ha' hb' he' hf'
      omega
  · by_contra hgt
    have hgt' : 4 < R.card := by omega
    apply hnotgood
    constructor
    · intro c hc c' hc' hne x hx x' hx'
      have hsub : ({c, c'} : Finset (ℤ × ℤ)) ⊆ R := by
        intro y hy
        rw [mem_insert, mem_singleton] at hy
        rcases hy with h | h <;> rw [h] <;> assumption
      have hT := hmin {c, c'} (mem_ssubsets.mpr ⟨hsub, fun hRT => by
        have h1 := card_le_card hRT
        have h2 := Finset.card_le_two (a := c) (b := c')
        omega⟩)
      exact hT.1 c (by simp) c' (by simp) hne x hx x' hx'
    · intro a ha b hb e he f hf h
      obtain ⟨ca, hca, ha'⟩ := mem_pts.mp ha
      obtain ⟨cb, hcb, hb'⟩ := mem_pts.mp hb
      obtain ⟨ce, hce, he'⟩ := mem_pts.mp he
      obtain ⟨cf, hcf, hf'⟩ := mem_pts.mp hf
      have hsub : ({ca, cb, ce, cf} : Finset (ℤ × ℤ)) ⊆ R := by
        intro y hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with h | h | h | h <;> rw [h] <;> assumption
      have hT := hmin {ca, cb, ce, cf} (mem_ssubsets.mpr ⟨hsub, fun hRT => by
        have h1 := card_le_card hRT
        have h2 := Finset.card_le_four (a := ca) (b := cb) (c := ce) (d := cf)
        omega⟩)
      exact hT.2 a (mem_pts.mpr ⟨ca, by simp, ha'⟩) b (mem_pts.mpr ⟨cb, by simp, hb'⟩)
        e (mem_pts.mpr ⟨ce, by simp, he'⟩) f (mem_pts.mpr ⟨cf, by simp, hf'⟩) h

end Erdos1194Log
