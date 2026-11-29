import Erdos1194.H0Structure

/-!
# Erdős 1194, upper side: modules C1 (c) and C2 (complete proofs, no `sorry`)

* `h0Relation_of : H0Pairs → H0Relation` — Lemma 3(c).  A member `R` of `H₀` with at least three
  candidates satisfies (g1), and it carries a non-trivial relation `x₁ + x₄ = x₂ + x₃` in which
  every candidate of `R` owns a point.  The proof does not use the hypothesis `H0Pairs`
  (`h0Relation` is the statement without hypothesis).
* `patternCount : PatternCount` — the generic pattern count.

Reusable lemmas: `mem_H0_iff`, `H0_good_of_ssubset`, `H0_g1_of_three`, `H0_not_sidon_of_three`,
`H0_eq_of_bad_subset`, `pair_subset`, `quad_subset`.
-/

namespace Erdos1194Log

open Finset

/-- Membership in `H₀`, unfolded. -/
theorem mem_H0_iff (D : StageData) {R : Finset (ℤ × ℤ)} :
    R ∈ D.H0 ↔ R ⊆ D.Cand ∧ Bad D.Phi0 R ∧ ∀ T ∈ R.ssubsets, Good D.Phi0 T := by
  unfold StageData.H0
  rw [mem_filter, mem_powerset]

/-- Every proper subset of a member of `H₀` is good. -/
theorem H0_good_of_ssubset (D : StageData) {R T : Finset (ℤ × ℤ)} (hR : R ∈ D.H0) (hT : T ⊆ R)
    (hne : T ≠ R) : Good D.Phi0 T :=
  ((mem_H0_iff D).mp hR).2.2 T (mem_ssubsets.mpr ⟨hT, fun h => hne (Subset.antisymm hT h)⟩)

/-- A subset of a member of `H₀` that is not good is the whole member. -/
theorem H0_eq_of_bad_subset (D : StageData) {R T : Finset (ℤ × ℤ)} (hR : R ∈ D.H0) (hT : T ⊆ R)
    (hbad : ¬ Good D.Phi0 T) : T = R := by
  by_contra hne
  exact hbad (H0_good_of_ssubset D hR hT hne)

/-- A pair of members of `S` is a subset of `S`. -/
theorem pair_subset {S : Finset (ℤ × ℤ)} {c c' : ℤ × ℤ} (hc : c ∈ S) (hc' : c' ∈ S) :
    ({c, c'} : Finset (ℤ × ℤ)) ⊆ S := by
  intro y hy
  rw [mem_insert, mem_singleton] at hy
  rcases hy with h | h <;> rw [h] <;> assumption

/-- A set of four members of `S` is a subset of `S`. -/
theorem quad_subset {S : Finset (ℤ × ℤ)} {c₁ c₂ c₃ c₄ : ℤ × ℤ} (h₁ : c₁ ∈ S) (h₂ : c₂ ∈ S)
    (h₃ : c₃ ∈ S) (h₄ : c₄ ∈ S) : ({c₁, c₂, c₃, c₄} : Finset (ℤ × ℤ)) ⊆ S := by
  intro y hy
  simp only [mem_insert, mem_singleton] at hy
  rcases hy with h | h | h | h <;> rw [h] <;> assumption

/-- A member of `H₀` with at least three candidates satisfies (g1). -/
theorem H0_g1_of_three (D : StageData) {R : Finset (ℤ × ℤ)} (hR : R ∈ D.H0) (h3 : 3 ≤ R.card) :
    G1 D.Phi0 R := by
  intro c hc c' hc' hne x hx x' hx'
  have hT : Good D.Phi0 {c, c'} := by
    refine H0_good_of_ssubset D hR (pair_subset hc hc') fun h => ?_
    have h2 := Finset.card_le_two (a := c) (b := c')
    rw [h] at h2
    omega
  exact hT.1 c (by simp) c' (by simp) hne x hx x' hx'

/-- The point set of a member of `H₀` with at least three candidates is not a Sidon set. -/
theorem H0_not_sidon_of_three (D : StageData) {R : Finset (ℤ × ℤ)} (hR : R ∈ D.H0)
    (h3 : 3 ≤ R.card) : ¬ IsSidon (pts R) := fun hs =>
  ((mem_H0_iff D).mp hR).2.1.2 ⟨H0_g1_of_three D hR h3, hs⟩

/-- Module C1, Lemma 3(c), without hypothesis. -/
theorem h0Relation : H0Relation := by
  intro D _ R hR h3
  refine ⟨H0_g1_of_three D hR h3, ?_⟩
  have hns := H0_not_sidon_of_three D hR h3
  unfold IsSidon at hns
  push Not at hns
  obtain ⟨a, ha, b, hb, e, he, f, hf, hrel, hnt1, hnt2⟩ := hns
  obtain ⟨ca, hca, ha'⟩ := mem_pts.mp ha
  obtain ⟨cb, hcb, hb'⟩ := mem_pts.mp hb
  obtain ⟨ce, hce, he'⟩ := mem_pts.mp he
  obtain ⟨cf, hcf, hf'⟩ := mem_pts.mp hf
  refine ⟨a, ha, b, hb, e, he, f, hf, hrel, ?_, ?_⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hnt1 h1 h2
    · exact hnt2 h1 h2
  · have hTR : ({ca, cb, ce, cf} : Finset (ℤ × ℤ)) = R := by
      refine H0_eq_of_bad_subset D hR (quad_subset hca hcb hce hcf) fun hg => ?_
      rcases hg.2 a (mem_pts.mpr ⟨ca, by simp, ha'⟩) b (mem_pts.mpr ⟨cb, by simp, hb'⟩)
        e (mem_pts.mpr ⟨ce, by simp, he'⟩) f (mem_pts.mpr ⟨cf, by simp, hf'⟩) hrel with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hnt1 h1 h2
      · exact hnt2 h1 h2
    intro c hc
    rw [← hTR] at hc
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with h | h | h | h <;> subst h
    · exact ⟨a, ha', Or.inl rfl⟩
    · exact ⟨b, hb', Or.inr (Or.inl rfl)⟩
    · exact ⟨e, he', Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨f, hf', Or.inr (Or.inr (Or.inr rfl))⟩

/-- Module C1, Lemma 3(c), in the form of the work plan. -/
theorem h0Relation_of : H0Pairs → H0Relation := fun _ => h0Relation

/-- Module C2.  The tuple `t` goes to (pattern, classes, base points of the free members). -/
theorem patternCount : PatternCount := by
  intro m Pat _ _ I W free F pat hI hfree hinj
  classical
  have hcard : ((Finset.univ : Finset Pat) ×ˢ Fintype.piFinset (fun _ : Fin m => I) ×ˢ
      Fintype.piFinset (fun _ : {i // i ∈ free} => Finset.Ico (0 : ℤ) W)).card =
      Fintype.card Pat * I.card ^ m * W ^ free.card := by
    rw [card_product, card_product, Fintype.card_piFinset, Fintype.card_piFinset,
      Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ,
      Finset.card_univ, Fintype.card_fin, Fintype.card_coe, Int.card_Ico, mul_assoc]
    simp
  rw [← hcard]
  refine Finset.card_le_card_of_injOn
    (fun t => (pat t, fun i => (t i).1, fun i : {i // i ∈ free} => (t i.1).2)) ?_ ?_
  · intro t ht
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_univ, true_and,
      Fintype.mem_piFinset, Finset.mem_Ico]
    exact ⟨fun i => hI t ht i, fun i => hfree t ht i.1 i.2⟩
  · intro t ht t' ht' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact hinj t ht t' ht' h1 (fun i => congrFun h2 i)
      (fun i hi => congrFun h3 ⟨i, hi⟩)

end Erdos1194Log
