import Erdos1194.Basics

/-!
# Erdős 1194, upper side: module C0, Lemma 2 (transversals; complete proof, no `sorry`)

A set of candidates with exactly one candidate of each class and with no member of `H₀` inside is
good; its point set satisfies (S1), (S2), (S3).
-/

namespace Erdos1194Log

open Finset

/-- A bad set contains a member of `H₀` (a bad subset of least cardinality). -/
theorem exists_H0_subset (D : StageData) {S : Finset (ℤ × ℤ)} (hS : S ⊆ D.Cand)
    (hbad : Bad D.Phi0 S) : ∃ R ∈ D.H0, R ⊆ S := by
  have hne : (S.powerset.filter (fun T => Bad D.Phi0 T)).Nonempty :=
    ⟨S, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hbad⟩⟩
  obtain ⟨R, hR, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  rw [mem_filter, mem_powerset] at hR
  refine ⟨R, ?_, hR.1⟩
  unfold StageData.H0
  rw [mem_filter, mem_powerset]
  refine ⟨hR.1.trans hS, hR.2, ?_⟩
  intro T hT
  rw [mem_ssubsets] at hT
  by_contra hTg
  have hTbad : Bad D.Phi0 T :=
    ⟨fun c hc c' hc' h => hR.2.1 c (hT.1 hc) c' (hT.1 hc') h, hTg⟩
  have h1 := hmin T (mem_filter.mpr ⟨mem_powerset.mpr (hT.1.trans hR.1), hTbad⟩)
  have h2 := Finset.card_lt_card hT
  omega

/-- Module C0. -/
theorem transversalLemma : TransversalLemma := by
  intro D hI S hS huniq hno
  have hcand : ∀ c ∈ S, c.1 ∈ D.I ∧ 0 ≤ c.2 ∧ c.2 < D.W := by
    intro c hc
    have h := hS hc
    unfold StageData.Cand at h
    rw [mem_product, mem_Ico] at h
    exact h
  have hDC : DistinctClasses S := by
    intro c hc c' hc' h
    obtain ⟨c₀, -, hu⟩ := huniq c.1 (hcand c hc).1
    rw [hu c ⟨hc, rfl⟩, hu c' ⟨hc', h.symm⟩]
  have hgood : Good D.Phi0 S := by
    by_contra hbad
    obtain ⟨R, hR, hRS⟩ := exists_H0_subset D hS ⟨hDC, hbad⟩
    exact hno R hR hRS
  obtain ⟨hg1, hsid⟩ := hgood
  have h0Phi : ∀ x : ℤ, -(2 * (D.N : ℤ)) ≤ x → x ≤ 2 * D.N → x ∈ D.Phi0 := by
    intro x h1 h2
    unfold StageData.Phi0
    exact mem_union_right _ (mem_Icc.mpr ⟨h1, h2⟩)
  have hAPhi : ∀ x ∈ diffs D.A, x ∈ D.Phi0 := by
    intro x hx
    unfold StageData.Phi0
    exact mem_union_left _ hx
  have hdiff : ∀ x ∈ diffs (pts S), x ∉ D.Phi0 ∨ ∃ c ∈ S, x = c.1 ∨ x = -c.1 := by
    intro x hx
    obtain ⟨p, hp, q, hq, hpq, rfl⟩ := mem_diffs.mp hx
    obtain ⟨c, hc, hpc⟩ := mem_pts.mp hp
    obtain ⟨c', hc', hqc⟩ := mem_pts.mp hq
    by_cases hcc : c = c'
    · subst hcc
      right
      refine ⟨c, hc, ?_⟩
      rw [mem_pt] at hpc hqc
      omega
    · left
      exact hg1 c hc c' hc' hcc p hpc q hqc
  refine ⟨?_, hsid, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨c, hc, hbc⟩ := mem_pts.mp hb
    obtain ⟨h1, h2, h3⟩ := hcand c hc
    have h4 := hI c.1 h1
    rw [mem_pt] at hbc
    unfold StageData.W at h3
    omega
  · have hpair : ∀ c ∈ S, (pt c).card = 2 := by
      intro c hc
      have h4 := hI c.1 (hcand c hc).1
      unfold pt
      exact Finset.card_pair (by omega)
    have hdisj : ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → Disjoint (pt c) (pt c') := by
      intro c hc c' hc' hne
      rw [Finset.disjoint_left]
      intro x hx hx'
      exact hg1 c hc c' hc' hne x hx x hx'
        (by rw [sub_self]; exact h0Phi 0 (by omega) (by omega))
    have hSI : S.card = D.I.card := by
      apply Finset.card_bij (fun c _ => c.1)
      · intro c hc
        exact (hcand c hc).1
      · intro c hc c' hc' h
        exact hDC c hc c' hc' h
      · intro d hd
        obtain ⟨c, ⟨hc, hcd⟩, -⟩ := huniq d hd
        exact ⟨c, hc, hcd⟩
    unfold pts
    rw [Finset.card_biUnion (fun c hc c' hc' hne => hdisj c hc c' hc' hne),
      Finset.sum_congr rfl hpair, Finset.sum_const, smul_eq_mul, hSI]
    omega
  · intro d h1 h2
    constructor
    · intro hd
      rcases hdiff d hd with h | ⟨c, hc, h⟩
      · exact absurd (h0Phi d (by omega) h2) h
      · have h4 := hI c.1 (hcand c hc).1
        have h5 : d = c.1 := by omega
        rw [h5]
        exact (hcand c hc).1
    · intro hd
      obtain ⟨c, ⟨hc, hcd⟩, -⟩ := huniq d hd
      exact mem_diffs.mpr ⟨c.2 + c.1, mem_pts.mpr ⟨c, hc, mem_pt.mpr (Or.inr rfl)⟩, c.2,
        mem_pts.mpr ⟨c, hc, mem_pt.mpr (Or.inl rfl)⟩, by omega, by omega⟩
  · rw [Finset.disjoint_left]
    intro x hx hxA
    rcases hdiff x hx with h | ⟨c, hc, h⟩
    · exact h (hAPhi x hxA)
    · have h4 := hI c.1 (hcand c hc).1
      rcases h with h | h
      · rw [h] at hxA
        exact h4.2.2 hxA
      · have h5 := neg_mem_diffs hxA
        rw [h, neg_neg] at h5
        exact h4.2.2 h5

end Erdos1194Log
