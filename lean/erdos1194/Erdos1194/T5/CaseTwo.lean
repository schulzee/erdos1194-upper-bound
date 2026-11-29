import Erdos1194.T5.CaseTwoTools

/-!
# Erdős 1194, upper side: Lemma 5 (module T5) — the cases with two candidates (no `sorry`)

* `caseItem_21`: two candidates, one old coordinate (paper §6, "i = 2" (iii)).
* `caseItem_22`: two candidates, two old coordinates (paper §6, "i = 2" (i), (ii)).
* `caseItem_20`: two candidates, no old coordinate (paper §6, "i = 2" (iv)).

Method.  Lemma T (`c7a_family`) for the family of the decorated solutions over all candidates,
with `F s := s.cands`.  The multiplicity is at most `1250` (injective code, `c7a_mult`).  The
number of members is counted by the elimination of the base point of a candidate that holds
one coordinate (`c7a_count_key`).
-/

namespace Erdos1194Log

namespace T5

open Finset Erdos207 Erdos207.FiniteLaw
open scoped NNReal

/- ## 1. General facts on the families of decorated solutions -/

/-- No cancellation with at most one old coordinate. -/
theorem c7a_not_cancel {s : Dec} (h : s.nOld ≤ 1) : ¬ s.cancel := by
  obtain ⟨s1, s2, s3, s4⟩ := s
  rintro (⟨a, h1, h3⟩ | ⟨a, h2, h4⟩)
  · dsimp only at h1 h3
    subst h1 h3
    simp only [Dec.nOld, slotOld_inl] at h
    omega
  · dsimp only at h2 h4
    subst h2 h4
    simp only [Dec.nOld, slotOld_inl] at h
    omega

/-- Lemma T for a family of decorated solutions with two candidates. -/
theorem c7a_dec_family (D : StageData) (C₁ : ℝ) (hC : 0 < C₁) (Fc : c7a_Facts D C₁)
    (hA : IsSidon D.A) (u : ℤ) (S : Finset Dec)
    (hS : ∀ s ∈ S, s ∈ decSols D.A D.L D.Cand u ∧ s.nOld ≤ 2 ∧ ¬ s.cancel)
    (hS2 : ∀ s ∈ S, s.cands.card = 2) (X₀ X₁ : ℝ) (hX₀ : 1 ≤ X₀) (hX₁ : 1 ≤ X₁)
    (h0 : (S.card : ℝ) * ((D.keepProb paperThin.θ : ℝ≥0) : ℝ) ^ 2 ≤
      c7a_Lam C₁ * X₀ * Real.log D.N)
    (h1 : ∀ e ∈ D.Cand,
      ((S.filter (fun s => e ∈ s.cands)).card : ℝ) * ((D.keepProb paperThin.θ : ℝ≥0) : ℝ) ≤
        c7a_Lam C₁ * X₁ * Real.log D.N) :
    (((D.thinLaw paperThin.θ).probability (fun ω =>
        (1250 : ℝ) * 2 * (c7a_Gam C₁ * X₀ * Real.log D.N * (c7a_Gam C₁ * X₁ * Real.log D.N)) <
          ((S.filter (fun s => s.cands ⊆ D.kept ω)).card : ℝ)) : ℝ≥0) : ℝ) ≤
      (1 + (D.Cand.card : ℝ)) * Real.exp (-(100 * Real.log D.N)) := by
  have h := c7a_family D C₁ hC Fc S Dec.cands 1250 X₀ X₁ hX₀ hX₁
    (fun s hs => cands_subset (hS s hs).1) hS2 (c7a_mult hA S hS hS2) h0 h1
  exact_mod_cast h

/-- The mean `μ₁` of a family of decorated solutions, with the count by the code. -/
theorem c7a_dec_mu1 (D : StageData) (C₁ : ℝ) (hC : 0 < C₁) (Fc : c7a_Facts D C₁)
    (hA : IsSidon D.A) (u : ℤ) (S : Finset Dec)
    (hS : ∀ s ∈ S, s ∈ decSols D.A D.L D.Cand u ∧ s.nOld ≤ 2 ∧ ¬ s.cancel)
    (hS2 : ∀ s ∈ S, s.cands.card = 2) (e : ℤ × ℤ) :
    ((S.filter (fun s => e ∈ s.cands)).card : ℝ) * ((D.keepProb paperThin.θ : ℝ≥0) : ℝ) ≤
      c7a_Lam C₁ * ((D.N : ℝ) * D.D0 paperThin.θ) * Real.log D.N := by
  apply c7a_mu1' hC Fc
  exact_mod_cast c7a_deg hA S hS hS2 e

/-- The count through a candidate `e` whose partner holds one coordinate, in a stage. -/
theorem c7a_lon_count {D : StageData} {C₁ : ℝ} (Fc : c7a_Facts D C₁) (u : ℤ) (o : ℕ)
    (ho : o ≤ 3) (S : Finset Dec)
    (hS : ∀ s ∈ S, s ∈ decSols D.A D.L D.Cand u ∧ s.nOld = o) (e : ℤ × ℤ) :
    ((S.filter (fun s => c7a_nOther e s = 1)).card : ℝ) ≤
      81 * ((2 * (D.N : ℝ)) ^ o * (4 * (D.N : ℝ)) * 2 ^ (3 - o)) := by
  have hN := Fc.hN
  have hn : 2 * (D.I.card : ℝ) ≤ 4 * (D.N : ℝ) := by
    have h : (D.I.card : ℝ) ≤ 2 * (D.N : ℝ) := Fc.hn
    linarith
  refine c7a_count_key (A := D.A) (I := D.I) (L := D.L) (u := u) Fc.hI e _ _ (by linarith)
    (by linarith) Fc.hA hn o ho _ ?_
  intro s hs
  obtain ⟨h1, h2⟩ := mem_filter.mp hs
  exact ⟨(hS s h1).1, (hS s h1).2, h2⟩

theorem c7a_aux2 (c1 c2 e : ℤ × ℤ) (hcard : ({c1} ∪ {c2} : Finset (ℤ × ℤ)).card = 2)
    (he : e ∈ ({c1} ∪ {c2} : Finset (ℤ × ℤ))) :
    (if c1 = e then 0 else 1) + (if c2 = e then 0 else 1) = 1 := by
  have h12 : c1 ≠ c2 := by
    rintro rfl
    simp at hcard
  simp only [mem_union, mem_singleton] at he
  rcases he with rfl | rfl
  · simp [Ne.symm h12]
  · simp [h12]

theorem c7a_aux3 (c1 c2 c3 : ℤ × ℤ)
    (hcard : ({c1} ∪ {c2} ∪ {c3} : Finset (ℤ × ℤ)).card = 2) :
    ∃ e ∈ ({c1} ∪ {c2} ∪ {c3} : Finset (ℤ × ℤ)),
      (if c1 = e then 0 else 1) + (if c2 = e then 0 else 1) + (if c3 = e then 0 else 1) = 1 := by
  by_cases h12 : c1 = c2
  · subst h12
    have h13 : c1 ≠ c3 := by
      rintro rfl
      simp at hcard
    exact ⟨c1, by simp, by simp [Ne.symm h13]⟩
  · by_cases h13 : c1 = c3
    · subst h13
      exact ⟨c1, by simp, by simp [Ne.symm h12]⟩
    · by_cases h23 : c2 = c3
      · subst h23
        exact ⟨c2, by simp, by simp [h12]⟩
      · exfalso
        have e : ({c1} ∪ {c2} ∪ {c3} : Finset (ℤ × ℤ)) = {c1, c2, c3} := by
          ext x
          simp
        rw [e, Finset.card_eq_three.mpr ⟨c1, c2, c3, h12, h13, h23, rfl⟩] at hcard
        omega

/- ## 2. The case with one old coordinate -/

/-- With two candidates and one old coordinate, one candidate holds two coordinates and the
other holds one. -/
theorem c7a_shape21 {s : Dec} (hc : s.cands.card = 2) (ho : s.nOld = 1) :
    ∃ e ∈ s.cands, c7a_nOther e s = 1 := by
  obtain ⟨s1, s2, s3, s4⟩ := s
  rcases s1 with a1 | x1 <;> rcases s2 with a2 | x2 <;> rcases s3 with a3 | x3 <;>
    rcases s4 with a4 | x4 <;> simp [Dec.nOld] at ho <;>
  · simp only [Dec.cands, slotCand_inl, slotCand_inr, Finset.empty_union,
      Finset.union_empty] at hc ⊢
    simp only [c7a_nOther, c7a_other, zero_add, add_zero]
    exact c7a_aux3 _ _ _ hc

/-- The family of the case `(2, 1)`. -/
def c7a_S21 (D : StageData) (u : ℤ) : Finset Dec :=
  (decSols D.A D.L D.Cand u).filter (fun s => s.cands.card = 2 ∧ s.nOld = 1)

/-- **Lemma 5, case `i = 2`, `o = 1`** (paper §6, "i = 2" (iii)). -/
theorem caseItem_21 : CaseItem paperThin (6 / 5) 2 1 := by
  apply c7a_item 1 (fun C₁ => 2500 * c7a_Gam C₁ ^ 2)
  intro C₁ hC D Fc hA
  have hN := Fc.hN
  have hD0 := Fc.hD0
  refine ⟨fun u _ ω => (1250 : ℝ) * 2 * (c7a_Gam C₁ * D.D0 paperThin.θ ^ 2 * Real.log D.N *
      (c7a_Gam C₁ * ((D.N : ℝ) * D.D0 paperThin.θ) * Real.log D.N)) <
        (((c7a_S21 D u).filter (fun s => s.cands ⊆ D.kept ω)).card : ℝ), ?_, ?_⟩
  · intro u _
    have hS : ∀ s ∈ c7a_S21 D u, s ∈ decSols D.A D.L D.Cand u ∧ s.nOld ≤ 2 ∧ ¬ s.cancel := by
      intro s hs
      obtain ⟨h1, -, h3⟩ := mem_filter.mp hs
      exact ⟨h1, by omega, c7a_not_cancel (by omega)⟩
    have hS2 : ∀ s ∈ c7a_S21 D u, s.cands.card = 2 := fun s hs => (mem_filter.mp hs).2.1
    refine c7a_dec_family D C₁ hC Fc hA u _ hS hS2 _ _ (one_le_pow₀ hD0)
      (by nlinarith) ?_ (fun e _ => c7a_dec_mu1 D C₁ hC Fc hA u _ hS hS2 e)
    have hcount : ((c7a_S21 D u).card : ℝ) ≤
        D.Cand.card * (81 * ((2 * (D.N : ℝ)) ^ 1 * (4 * (D.N : ℝ)) * 2 ^ (3 - 1))) := by
      apply c7a_card_le_sum (c7a_S21 D u) D.Cand (fun e s => c7a_nOther e s = 1)
      · intro s hs
        obtain ⟨h1, h2, h3⟩ := mem_filter.mp hs
        obtain ⟨e, he, hoth⟩ := c7a_shape21 h2 h3
        exact ⟨e, cands_subset h1 he, hoth⟩
      · intro e _
        exact c7a_lon_count Fc u 1 (by norm_num) _
          (fun s hs => ⟨(mem_filter.mp hs).1, (mem_filter.mp hs).2.2⟩) e
    have h := c7a_mu0 hC Fc _ _ 1 2592 hcount (le_of_eq (by ring)) (by norm_num) (by norm_num)
      (by norm_num)
    rwa [one_mul] at h
  · intro ω u _ _ hf _
    rw [c7a_caseCount_eq D (D.kept_subset ω) u 2 1]
    have hle := not_lt.mp hf
    have e : (1250 : ℝ) * 2 * (c7a_Gam C₁ * D.D0 paperThin.θ ^ 2 * Real.log D.N *
        (c7a_Gam C₁ * ((D.N : ℝ) * D.D0 paperThin.θ) * Real.log D.N)) =
        2500 * c7a_Gam C₁ ^ 2 * ((D.N : ℝ) * D.D0 paperThin.θ ^ 3 * Real.log D.N ^ 2) := by ring
    rw [e] at hle
    exact hle

/- ## 3. The case with two old coordinates: the pairs of new points with the difference `u` -/

/-- The ordered pairs of new slots of two distinct candidates with the difference `u` of the
values (second minus first). -/
def c7a_P (D : StageData) (u : ℤ) : Finset (((ℤ × ℤ) × Bool) × ((ℤ × ℤ) × Bool)) :=
  ((D.Cand ×ˢ (Finset.univ : Finset Bool)) ×ˢ (D.Cand ×ˢ (Finset.univ : Finset Bool))).filter
    (fun q => q.1.1 ≠ q.2.1 ∧ slotVal D.L (Sum.inr q.2) - slotVal D.L (Sum.inr q.1) = u)

/-- The pair of candidates of a pair of new slots. -/
def c7a_PF (q : ((ℤ × ℤ) × Bool) × ((ℤ × ℤ) × Bool)) : Finset (ℤ × ℤ) := {q.1.1, q.2.1}

theorem c7a_mem_P {D : StageData} {u : ℤ} {q : ((ℤ × ℤ) × Bool) × ((ℤ × ℤ) × Bool)} :
    q ∈ c7a_P D u ↔ q.1.1 ∈ D.Cand ∧ q.2.1 ∈ D.Cand ∧ q.1.1 ≠ q.2.1 ∧
      slotVal D.L (Sum.inr q.2) - slotVal D.L (Sum.inr q.1) = u := by
  unfold c7a_P
  simp only [mem_filter, mem_product, mem_univ, and_true]
  tauto

/-- At most `4n·|Ω|` pairs: the first slot, the class and the point index of the second. -/
theorem c7a_P_card (D : StageData) (u : ℤ) :
    (c7a_P D u).card ≤ D.Cand.card * (4 * D.I.card) := by
  have h := card_le_card_of_injOn (s := c7a_P D u)
    (t := (D.Cand ×ˢ (Finset.univ : Finset Bool)) ×ˢ D.I ×ˢ (Finset.univ : Finset Bool))
    (fun q => (q.1, q.2.1.1, q.2.2)) ?_ ?_
  · rw [card_product, card_product, card_product, card_univ, Fintype.card_bool] at h
    linarith
  · intro q hq
    obtain ⟨h1, h2, -, -⟩ := c7a_mem_P.mp (mem_coe.mp hq)
    unfold StageData.Cand at h2
    exact mem_coe.mpr (mem_product.mpr ⟨mem_product.mpr ⟨h1, mem_univ _⟩,
      mem_product.mpr ⟨(mem_product.mp h2).1, mem_univ _⟩⟩)
  · intro q hq q' hq' h
    obtain ⟨-, -, -, e1⟩ := c7a_mem_P.mp (mem_coe.mp hq)
    obtain ⟨-, -, -, e2⟩ := c7a_mem_P.mp (mem_coe.mp hq')
    obtain ⟨⟨c, ε⟩, ⟨⟨d, z⟩, ε'⟩⟩ := q
    obtain ⟨⟨c₂, ε₂⟩, ⟨⟨d₂, z₂⟩, ε₂'⟩⟩ := q'
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
    simp only [slotVal_inr] at e1 e2
    have hz : z = z₂ := by linarith
    rw [hz]

/-- At most `8n` pairs through a candidate (two orientations, two point indices on the candidate
and two on its partner, `n` classes of the partner). -/
theorem c7a_P_deg (D : StageData) (u : ℤ) (e : ℤ × ℤ) :
    ((c7a_P D u).filter (fun q => e ∈ c7a_PF q)).card ≤ 8 * D.I.card := by
  have hsub : (c7a_P D u).filter (fun q => e ∈ c7a_PF q) ⊆
      (c7a_P D u).filter (fun q => q.1.1 = e) ∪ (c7a_P D u).filter (fun q => q.2.1 = e) := by
    intro q hq
    obtain ⟨h1, h2⟩ := mem_filter.mp hq
    unfold c7a_PF at h2
    rcases mem_insert.mp h2 with h3 | h3
    · exact mem_union_left _ (mem_filter.mpr ⟨h1, h3.symm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h1, (mem_singleton.mp h3).symm⟩)
  have hA : ((c7a_P D u).filter (fun q => q.1.1 = e)).card ≤ 4 * D.I.card := by
    have h := card_le_card_of_injOn (s := (c7a_P D u).filter (fun q => q.1.1 = e))
      (t := (Finset.univ : Finset Bool) ×ˢ D.I ×ˢ (Finset.univ : Finset Bool))
      (fun q => (q.1.2, q.2.1.1, q.2.2)) ?_ ?_
    · rw [card_product, card_product, card_univ, Fintype.card_bool] at h
      linarith
    · intro q hq
      obtain ⟨-, h2, -, -⟩ := c7a_mem_P.mp (mem_filter.mp (mem_coe.mp hq)).1
      unfold StageData.Cand at h2
      exact mem_coe.mpr (mem_product.mpr ⟨mem_univ _,
        mem_product.mpr ⟨(mem_product.mp h2).1, mem_univ _⟩⟩)
    · intro q hq q' hq' h
      obtain ⟨hq1, hqe⟩ := mem_filter.mp (mem_coe.mp hq)
      obtain ⟨hq1', hqe'⟩ := mem_filter.mp (mem_coe.mp hq')
      obtain ⟨-, -, -, e1⟩ := c7a_mem_P.mp hq1
      obtain ⟨-, -, -, e2⟩ := c7a_mem_P.mp hq1'
      obtain ⟨⟨c, ε⟩, ⟨⟨d, z⟩, ε'⟩⟩ := q
      obtain ⟨⟨c₂, ε₂⟩, ⟨⟨d₂, z₂⟩, ε₂'⟩⟩ := q'
      dsimp only at hqe hqe'
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      subst hqe
      subst hqe'
      simp only [slotVal_inr] at e1 e2
      have hz : z = z₂ := by linarith
      rw [hz]
  have hB : ((c7a_P D u).filter (fun q => q.2.1 = e)).card ≤ 4 * D.I.card := by
    have h := card_le_card_of_injOn (s := (c7a_P D u).filter (fun q => q.2.1 = e))
      (t := (Finset.univ : Finset Bool) ×ˢ D.I ×ˢ (Finset.univ : Finset Bool))
      (fun q => (q.2.2, q.1.1.1, q.1.2)) ?_ ?_
    · rw [card_product, card_product, card_univ, Fintype.card_bool] at h
      linarith
    · intro q hq
      obtain ⟨h2, -, -, -⟩ := c7a_mem_P.mp (mem_filter.mp (mem_coe.mp hq)).1
      unfold StageData.Cand at h2
      exact mem_coe.mpr (mem_product.mpr ⟨mem_univ _,
        mem_product.mpr ⟨(mem_product.mp h2).1, mem_univ _⟩⟩)
    · intro q hq q' hq' h
      obtain ⟨hq1, hqe⟩ := mem_filter.mp (mem_coe.mp hq)
      obtain ⟨hq1', hqe'⟩ := mem_filter.mp (mem_coe.mp hq')
      obtain ⟨-, -, -, e1⟩ := c7a_mem_P.mp hq1
      obtain ⟨-, -, -, e2⟩ := c7a_mem_P.mp hq1'
      obtain ⟨⟨⟨d, z⟩, ε'⟩, ⟨c, ε⟩⟩ := q
      obtain ⟨⟨⟨d₂, z₂⟩, ε₂'⟩, ⟨c₂, ε₂⟩⟩ := q'
      dsimp only at hqe hqe'
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      subst hqe
      subst hqe'
      simp only [slotVal_inr] at e1 e2
      have hz : z = z₂ := by linarith
      rw [hz]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))

/-- A pair of candidates has at most `8` pairs of new slots. -/
theorem c7a_P_mult (D : StageData) (u : ℤ) (X : Finset (ℤ × ℤ)) :
    ((c7a_P D u).filter (fun q => c7a_PF q = X)).card ≤ 8 := by
  by_cases hX : X.card = 2
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hX
    have h := card_le_card_of_injOn (s := (c7a_P D u).filter (fun q => c7a_PF q = {a, b}))
      (t := (Finset.univ : Finset (Bool × Bool × Bool)))
      (fun q => (decide (q.1.1 = a), q.1.2, q.2.2)) (fun q _ => mem_coe.mpr (mem_univ _)) ?_
    · simpa using h
    · have key : ∀ q ∈ (c7a_P D u).filter (fun q => c7a_PF q = {a, b}),
          (q.1.1 = a ∧ q.2.1 = b) ∨ (q.1.1 = b ∧ q.2.1 = a) := by
        intro q hq
        obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
        obtain ⟨-, -, hne, -⟩ := c7a_mem_P.mp hq1
        unfold c7a_PF at hq2
        have m1 : q.1.1 ∈ ({a, b} : Finset (ℤ × ℤ)) := by rw [← hq2]; simp
        have m2 : q.2.1 ∈ ({a, b} : Finset (ℤ × ℤ)) := by rw [← hq2]; simp
        simp only [mem_insert, mem_singleton] at m1 m2
        rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2
        · exact absurd (m1.trans m2.symm) hne
        · exact Or.inl ⟨m1, m2⟩
        · exact Or.inr ⟨m1, m2⟩
        · exact absurd (m1.trans m2.symm) hne
      intro q hq q' hq' h
      have k1 := key q (mem_coe.mp hq)
      have k2 := key q' (mem_coe.mp hq')
      obtain ⟨⟨c, ε⟩, ⟨c', ε'⟩⟩ := q
      obtain ⟨⟨c₂, ε₂⟩, ⟨c₂', ε₂'⟩⟩ := q'
      dsimp only at k1 k2
      simp only [Prod.mk.injEq] at h
      obtain ⟨hd, rfl, rfl⟩ := h
      rcases k1 with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rcases k2 with ⟨t1, t2⟩ | ⟨t1, t2⟩
      · rw [r1, r2, t1, t2]
      · exfalso
        rw [r1, t1] at hd
        simp [Ne.symm hab] at hd
      · exfalso
        rw [r1, t1] at hd
        simp [Ne.symm hab] at hd
      · rw [r1, r2, t1, t2]
  · have h0 : (c7a_P D u).filter (fun q => c7a_PF q = X) = ∅ := by
      rw [filter_eq_empty_iff]
      intro q hq hqX
      apply hX
      rw [← hqX]
      unfold c7a_PF
      exact card_pair (c7a_mem_P.mp hq).2.2.1
    rw [h0, card_empty]
    norm_num

/-- Lemma T for the pairs of new points with the difference `u`. -/
theorem c7a_P_prob (D : StageData) (C₁ : ℝ) (hC : 0 < C₁) (Fc : c7a_Facts D C₁) (u : ℤ) :
    (((D.thinLaw paperThin.θ).probability (fun ω =>
        (8 : ℝ) * 2 * (c7a_Gam C₁ * D.D0 paperThin.θ ^ 2 * Real.log D.N *
          (c7a_Gam C₁ * D.D0 paperThin.θ * Real.log D.N)) <
          (((c7a_P D u).filter (fun q => c7a_PF q ⊆ D.kept ω)).card : ℝ)) : ℝ≥0) : ℝ) ≤
      (1 + (D.Cand.card : ℝ)) * Real.exp (-(100 * Real.log D.N)) := by
  have hN := Fc.hN
  have hD0 := Fc.hD0
  have hn : (D.I.card : ℝ) ≤ 2 * (D.N : ℝ) := Fc.hn
  have hN2 : (D.N : ℝ) ≤ (D.N : ℝ) ^ 2 := by nlinarith
  have hN3 : (D.N : ℝ) ≤ (D.N : ℝ) ^ 3 := by nlinarith
  have h := c7a_family D C₁ hC Fc (c7a_P D u) c7a_PF 8 (D.D0 paperThin.θ ^ 2)
    (D.D0 paperThin.θ) (one_le_pow₀ hD0) hD0 ?_ ?_ (c7a_P_mult D u) ?_ ?_
  · exact_mod_cast h
  · intro q hq
    obtain ⟨h1, h2, -, -⟩ := c7a_mem_P.mp hq
    unfold c7a_PF
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact h1
    · rw [mem_singleton.mp hx]
      exact h2
  · intro q hq
    unfold c7a_PF
    exact card_pair (c7a_mem_P.mp hq).2.2.1
  · have hc : ((c7a_P D u).card : ℝ) ≤ D.Cand.card * (4 * (D.I.card : ℝ)) := by
      exact_mod_cast c7a_P_card D u
    have h := c7a_mu0 hC Fc _ _ 1 8 hc (by nlinarith) (by norm_num) (by norm_num) (by norm_num)
    rwa [one_mul] at h
  · intro e _
    have hc : (((c7a_P D u).filter (fun q => e ∈ c7a_PF q)).card : ℝ) ≤ 8 * (D.I.card : ℝ) := by
      exact_mod_cast c7a_P_deg D u e
    exact c7a_mu1 hC Fc _ 16 (by nlinarith) (by norm_num) (by norm_num)

/- ## 4. The case with two old coordinates -/

/-- With two candidates and two old coordinates each candidate holds one coordinate. -/
theorem c7a_shape22 {s : Dec} (hc : s.cands.card = 2) (ho : s.nOld = 2) {e : ℤ × ℤ}
    (he : e ∈ s.cands) : c7a_nOther e s = 1 := by
  obtain ⟨s1, s2, s3, s4⟩ := s
  rcases s1 with a1 | x1 <;> rcases s2 with a2 | x2 <;> rcases s3 with a3 | x3 <;>
    rcases s4 with a4 | x4 <;> simp [Dec.nOld] at ho <;>
  · simp only [Dec.cands, slotCand_inl, slotCand_inr, Finset.empty_union,
      Finset.union_empty] at hc he
    simp only [c7a_nOther, c7a_other, zero_add, add_zero]
    exact c7a_aux2 _ _ _ hc he

open Classical in
/-- The family of the case `(2, 2)` without cancellation. -/
noncomputable def c7a_S22 (D : StageData) (u : ℤ) : Finset Dec :=
  (decSols D.A D.L D.Cand u).filter (fun s => s.cands.card = 2 ∧ s.nOld = 2 ∧ ¬ s.cancel)

theorem c7a_mem_S22 {D : StageData} {u : ℤ} {s : Dec} :
    s ∈ c7a_S22 D u ↔ s ∈ decSols D.A D.L D.Cand u ∧ s.cands.card = 2 ∧ s.nOld = 2 ∧
      ¬ s.cancel := by
  unfold c7a_S22
  simp only [mem_filter]

open Classical in
/-- The cancelling decorated solutions of the case `(2, 2)` over `Ω'`. -/
noncomputable def c7a_C22 (D : StageData) (Ω' : Finset (ℤ × ℤ)) (u : ℤ) : Finset Dec :=
  (decSols D.A D.L Ω' u).filter (fun s => s.cands.card = 2 ∧ s.nOld = 2 ∧ s.cancel)

theorem c7a_mem_C22 {D : StageData} {Ω' : Finset (ℤ × ℤ)} {u : ℤ} {s : Dec} :
    s ∈ c7a_C22 D Ω' u ↔ s ∈ decSols D.A D.L Ω' u ∧ s.cands.card = 2 ∧ s.nOld = 2 ∧
      s.cancel := by
  unfold c7a_C22
  simp only [mem_filter]

/-- Lemma T for the case `(2, 2)` without cancellation: `μ₀ ≤ Λ·N·D₀²·log N`,
`μ₁ ≤ Λ·D₀·log N`. -/
theorem c7a_S22_prob (D : StageData) (C₁ : ℝ) (hC : 0 < C₁) (Fc : c7a_Facts D C₁)
    (hA : IsSidon D.A) (u : ℤ) :
    (((D.thinLaw paperThin.θ).probability (fun ω =>
        (1250 : ℝ) * 2 * (c7a_Gam C₁ * ((D.N : ℝ) * D.D0 paperThin.θ ^ 2) * Real.log D.N *
          (c7a_Gam C₁ * D.D0 paperThin.θ * Real.log D.N)) <
          (((c7a_S22 D u).filter (fun s => s.cands ⊆ D.kept ω)).card : ℝ)) : ℝ≥0) : ℝ) ≤
      (1 + (D.Cand.card : ℝ)) * Real.exp (-(100 * Real.log D.N)) := by
  have hN := Fc.hN
  have hD0 := Fc.hD0
  have hD2 : 1 ≤ D.D0 paperThin.θ ^ 2 := one_le_pow₀ hD0
  have hS : ∀ s ∈ c7a_S22 D u, s ∈ decSols D.A D.L D.Cand u ∧ s.nOld ≤ 2 ∧ ¬ s.cancel := by
    intro s hs
    obtain ⟨h1, -, h3, h4⟩ := c7a_mem_S22.mp hs
    exact ⟨h1, le_of_eq h3, h4⟩
  have hS2 : ∀ s ∈ c7a_S22 D u, s.cands.card = 2 := fun s hs => (c7a_mem_S22.mp hs).2.1
  have hlon : ∀ e : ℤ × ℤ, (((c7a_S22 D u).filter (fun s => c7a_nOther e s = 1)).card : ℝ) ≤
      81 * ((2 * (D.N : ℝ)) ^ 2 * (4 * (D.N : ℝ)) * 2 ^ (3 - 2)) := fun e =>
    c7a_lon_count Fc u 2 (by norm_num) _
      (fun s hs => ⟨(c7a_mem_S22.mp hs).1, (c7a_mem_S22.mp hs).2.2.1⟩) e
  refine c7a_dec_family D C₁ hC Fc hA u _ hS hS2 _ _ (by nlinarith) hD0 ?_ ?_
  · have hcount : ((c7a_S22 D u).card : ℝ) ≤
        D.Cand.card * (81 * ((2 * (D.N : ℝ)) ^ 2 * (4 * (D.N : ℝ)) * 2 ^ (3 - 2))) := by
      apply c7a_card_le_sum (c7a_S22 D u) D.Cand (fun e s => c7a_nOther e s = 1)
      · intro s hs
        obtain ⟨h1, h2, h3, -⟩ := c7a_mem_S22.mp hs
        have hne : s.cands.Nonempty := card_pos.mp (by omega)
        obtain ⟨e, he⟩ := hne
        exact ⟨e, cands_subset h1 he, c7a_shape22 h2 h3 he⟩
      · intro e _
        exact hlon e
    exact c7a_mu0 hC Fc _ _ (D.N : ℝ) 2592 hcount (le_of_eq (by ring)) (by norm_num)
      (by norm_num) (by linarith)
  · intro e _
    have hle : (((c7a_S22 D u).filter (fun s => e ∈ s.cands)).card : ℝ) ≤
        (((c7a_S22 D u).filter (fun s => c7a_nOther e s = 1)).card : ℝ) := by
      have : ((c7a_S22 D u).filter (fun s => e ∈ s.cands)).card ≤
          ((c7a_S22 D u).filter (fun s => c7a_nOther e s = 1)).card := by
        apply card_le_card
        intro s hs
        obtain ⟨h1, h2⟩ := mem_filter.mp hs
        obtain ⟨-, k2, k3, -⟩ := c7a_mem_S22.mp h1
        exact mem_filter.mpr ⟨h1, c7a_shape22 k2 k3 h2⟩
      exact_mod_cast this
    exact c7a_mu1 hC Fc _ 2592 (hle.trans ((hlon e).trans (le_of_eq (by ring)))) (by norm_num)
      (by norm_num)

/-- A cancelling decorated solution with two candidates and two old coordinates: an old point
`a` twice in the places `(1, 3)` or `(2, 4)`, and two new slots of distinct candidates with the
difference `u`. -/
theorem c7a_cancel_shape {A : Finset ℤ} {L : ℤ} {Ω' : Finset (ℤ × ℤ)} {u : ℤ} {s : Dec}
    (hs : s ∈ decSols A L Ω' u) (hc : s.cands.card = 2) (ho : s.nOld = 2) (hcan : s.cancel) :
    ∃ a ∈ A, ∃ x y : (ℤ × ℤ) × Bool, x.1 ∈ Ω' ∧ y.1 ∈ Ω' ∧ x.1 ≠ y.1 ∧
      slotVal L (Sum.inr y) - slotVal L (Sum.inr x) = u ∧
      (s = (Sum.inl a, Sum.inr x, Sum.inl a, Sum.inr y) ∨
        s = (Sum.inr y, Sum.inl a, Sum.inr x, Sum.inl a)) := by
  obtain ⟨s1, s2, s3, s4⟩ := s
  obtain ⟨m1, m2, m3, m4, -, -, -, he⟩ := mem_decSols.mp hs
  rcases hcan with ⟨a, h1, h3⟩ | ⟨a, h2, h4⟩
  · dsimp only at h1 h3
    subst h1 h3
    rcases s2 with a2 | x2 <;> rcases s4 with a4 | x4 <;> simp [Dec.nOld] at ho
    simp only [Dec.cands, slotCand_inl, slotCand_inr, Finset.empty_union,
      Finset.union_empty] at hc
    have hne : x2.1 ≠ x4.1 := by
      intro h
      rw [h] at hc
      simp at hc
    dsimp only at he
    refine ⟨a, mem_slots_inl.mp m1, x2, x4, mem_slots_inr.mp m2, mem_slots_inr.mp m4, hne, ?_,
      Or.inl rfl⟩
    simp only [slotVal_inl] at he
    omega
  · dsimp only at h2 h4
    subst h2 h4
    rcases s1 with a1 | x1 <;> rcases s3 with a3 | x3 <;> simp [Dec.nOld] at ho
    simp only [Dec.cands, slotCand_inl, slotCand_inr, Finset.union_empty] at hc
    have hne : x3.1 ≠ x1.1 := by
      intro h
      rw [h] at hc
      simp at hc
    dsimp only at he
    refine ⟨a, mem_slots_inl.mp m2, x3, x1, mem_slots_inr.mp m3, mem_slots_inr.mp m1, hne, ?_,
      Or.inr rfl⟩
    simp only [slotVal_inl] at he
    omega

/-- The cancelling decorated solutions of the case `(2, 2)` over `Ω'`: at most `2·|A|` for every
pair of new slots over `Ω'` with the difference `u`. -/
theorem c7a_C22_card (D : StageData) {Ω' : Finset (ℤ × ℤ)} (hΩ : Ω' ⊆ D.Cand) (u : ℤ) :
    (c7a_C22 D Ω' u).card ≤
      2 * (D.A.card * ((c7a_P D u).filter (fun q => c7a_PF q ⊆ Ω')).card) := by
  have hsub : c7a_C22 D Ω' u ⊆
      (D.A ×ˢ (c7a_P D u).filter (fun q => c7a_PF q ⊆ Ω')).image
        (fun r => ((Sum.inl r.1, Sum.inr r.2.1, Sum.inl r.1, Sum.inr r.2.2) : Dec)) ∪
      (D.A ×ˢ (c7a_P D u).filter (fun q => c7a_PF q ⊆ Ω')).image
        (fun r => ((Sum.inr r.2.2, Sum.inl r.1, Sum.inr r.2.1, Sum.inl r.1) : Dec)) := by
    intro s hs
    obtain ⟨h1, h2, h3, h4⟩ := c7a_mem_C22.mp hs
    obtain ⟨a, ha, x, y, hx, hy, hne, heq, hform⟩ := c7a_cancel_shape h1 h2 h3 h4
    have hmem : (a, (x, y)) ∈ D.A ×ˢ (c7a_P D u).filter (fun q => c7a_PF q ⊆ Ω') := by
      refine mem_product.mpr ⟨ha, mem_filter.mpr ⟨c7a_mem_P.mpr ⟨hΩ hx, hΩ hy, hne, heq⟩, ?_⟩⟩
      unfold c7a_PF
      intro c hc
      rcases mem_insert.mp hc with rfl | hc
      · exact hx
      · rw [mem_singleton.mp hc]
        exact hy
    rcases hform with rfl | rfl
    · exact mem_union_left _ (mem_image.mpr ⟨(a, (x, y)), hmem, rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(a, (x, y)), hmem, rfl⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have h1 := card_image_le (s := D.A ×ˢ (c7a_P D u).filter (fun q => c7a_PF q ⊆ Ω'))
    (f := fun r => ((Sum.inl r.1, Sum.inr r.2.1, Sum.inl r.1, Sum.inr r.2.2) : Dec))
  have h2 := card_image_le (s := D.A ×ˢ (c7a_P D u).filter (fun q => c7a_PF q ⊆ Ω'))
    (f := fun r => ((Sum.inr r.2.2, Sum.inl r.1, Sum.inr r.2.1, Sum.inl r.1) : Dec))
  rw [card_product] at h1 h2
  omega

/-- **Lemma 5, case `i = 2`, `o = 2`** (paper §6, "i = 2" (i), (ii)). -/
theorem caseItem_22 : CaseItem paperThin (6 / 5) 2 2 := by
  apply c7a_item 2 (fun C₁ => 2564 * c7a_Gam C₁ ^ 2)
  intro C₁ hC D Fc hA
  have hN := Fc.hN
  have hD0 := Fc.hD0
  refine ⟨fun u b ω => if b then
      (8 : ℝ) * 2 * (c7a_Gam C₁ * D.D0 paperThin.θ ^ 2 * Real.log D.N *
        (c7a_Gam C₁ * D.D0 paperThin.θ * Real.log D.N)) <
        (((c7a_P D u).filter (fun q => c7a_PF q ⊆ D.kept ω)).card : ℝ)
    else
      (1250 : ℝ) * 2 * (c7a_Gam C₁ * ((D.N : ℝ) * D.D0 paperThin.θ ^ 2) * Real.log D.N *
        (c7a_Gam C₁ * D.D0 paperThin.θ * Real.log D.N)) <
        (((c7a_S22 D u).filter (fun s => s.cands ⊆ D.kept ω)).card : ℝ), ?_, ?_⟩
  · intro u b
    cases b
    · simpa using c7a_S22_prob D C₁ hC Fc hA u
    · simpa using c7a_P_prob D C₁ hC Fc u
  · intro ω u _ _ hf ht
    simp only [Bool.false_eq_true, if_false] at hf
    simp only [if_true] at ht
    have hf' := not_lt.mp hf
    have ht' := not_lt.mp ht
    have hsplit : caseCount D (D.kept ω) u 2 2 ≤
        ((c7a_S22 D u).filter (fun s => s.cands ⊆ D.kept ω)).card +
          (c7a_C22 D (D.kept ω) u).card := by
      unfold caseCount
      refine (card_le_card ?_).trans (card_union_le _ _)
      intro s hs
      obtain ⟨h1, h2, h3⟩ := mem_filter.mp hs
      by_cases hcan : s.cancel
      · exact mem_union_right _ (c7a_mem_C22.mpr ⟨h1, h2, h3, hcan⟩)
      · obtain ⟨k1, k2⟩ := (c7a_mem_decSols_kept (D.kept_subset ω)).mp h1
        exact mem_union_left _ (mem_filter.mpr ⟨c7a_mem_S22.mpr ⟨k1, h2, h3, hcan⟩, k2⟩)
    have hC22 := c7a_C22_card D (D.kept_subset ω) u
    have hreal : (caseCount D (D.kept ω) u 2 2 : ℝ) ≤
        (((c7a_S22 D u).filter (fun s => s.cands ⊆ D.kept ω)).card : ℝ) +
          2 * ((D.A.card : ℝ) *
            (((c7a_P D u).filter (fun q => c7a_PF q ⊆ D.kept ω)).card : ℝ)) := by
      exact_mod_cast hsplit.trans (Nat.add_le_add_left hC22 _)
    have hGam := c7a_Gam_pos hC
    have hl0 : 0 ≤ Real.log D.N := by linarith [Fc.hlog]
    have hT0 : 0 ≤ (8 : ℝ) * 2 * (c7a_Gam C₁ * D.D0 paperThin.θ ^ 2 * Real.log D.N *
        (c7a_Gam C₁ * D.D0 paperThin.θ * Real.log D.N)) := by positivity
    have hAc : (D.A.card : ℝ) *
        (((c7a_P D u).filter (fun q => c7a_PF q ⊆ D.kept ω)).card : ℝ) ≤
        2 * (D.N : ℝ) * ((8 : ℝ) * 2 * (c7a_Gam C₁ * D.D0 paperThin.θ ^ 2 * Real.log D.N *
          (c7a_Gam C₁ * D.D0 paperThin.θ * Real.log D.N))) :=
      mul_le_mul Fc.hA ht' (Nat.cast_nonneg _) (by linarith)
    have e : (1250 : ℝ) * 2 * (c7a_Gam C₁ * ((D.N : ℝ) * D.D0 paperThin.θ ^ 2) * Real.log D.N *
          (c7a_Gam C₁ * D.D0 paperThin.θ * Real.log D.N)) +
        2 * (2 * (D.N : ℝ) * ((8 : ℝ) * 2 * (c7a_Gam C₁ * D.D0 paperThin.θ ^ 2 * Real.log D.N *
          (c7a_Gam C₁ * D.D0 paperThin.θ * Real.log D.N)))) =
        2564 * c7a_Gam C₁ ^ 2 * ((D.N : ℝ) * D.D0 paperThin.θ ^ 3 * Real.log D.N ^ 2) := by ring
    linarith

/- ## 5. The case without old coordinates: the shapes -/

/-- The places `(1, 4)` have one candidate and the places `(2, 3)` have one candidate (both
candidates are active). -/
def c7a_AT (s : Dec) : Prop :=
  slotCand s.1 = slotCand s.2.2.2 ∧ slotCand s.2.1 = slotCand s.2.2.1

/-- The places `(1, 2)` have one candidate and the places `(3, 4)` have one candidate (no
candidate is active). -/
def c7a_IN1 (s : Dec) : Prop :=
  slotCand s.1 = slotCand s.2.1 ∧ slotCand s.2.2.1 = slotCand s.2.2.2

/-- The places `(1, 3)` have one candidate and the places `(2, 4)` have one candidate (no
candidate is active). -/
def c7a_IN2 (s : Dec) : Prop :=
  slotCand s.1 = slotCand s.2.2.1 ∧ slotCand s.2.1 = slotCand s.2.2.2

theorem c7a_aux4 (c1 c2 c3 c4 : ℤ × ℤ)
    (hcard : ({c1} ∪ {c2} ∪ {c3} ∪ {c4} : Finset (ℤ × ℤ)).card = 2) :
    (∃ e ∈ ({c1} ∪ {c2} ∪ {c3} ∪ {c4} : Finset (ℤ × ℤ)),
      (if c1 = e then 0 else 1) + (if c2 = e then 0 else 1) + (if c3 = e then 0 else 1) +
        (if c4 = e then 0 else 1) = 1) ∨
      (c1 = c4 ∧ c2 = c3) ∨ (c1 = c2 ∧ c3 = c4) ∨ (c1 = c3 ∧ c2 = c4) := by
  obtain ⟨a, b, hab, hX⟩ := card_eq_two.mp hcard
  have m : ∀ c ∈ ({c1} ∪ {c2} ∪ {c3} ∪ {c4} : Finset (ℤ × ℤ)), c = a ∨ c = b := by
    intro c hc
    rw [hX] at hc
    simpa using hc
  have h1 := m c1 (by simp)
  have h2 := m c2 (by simp)
  have h3 := m c3 (by simp)
  have h4 := m c4 (by simp)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    rcases h4 with h4 | h4 <;> simp only [h1, h2, h3, h4] <;>
  first
  | (left; refine ⟨a, ?_, ?_⟩ <;> simp [hab, Ne.symm hab]; done)
  | (left; refine ⟨b, ?_, ?_⟩ <;> simp [hab, Ne.symm hab]; done)
  | (right; simp [hab, Ne.symm hab])

/-- Without old coordinates all four slots are new. -/
theorem c7a_allnew {s : Dec} (ho : s.nOld = 0) :
    ∃ x1 x2 x3 x4 : (ℤ × ℤ) × Bool, s = (Sum.inr x1, Sum.inr x2, Sum.inr x3, Sum.inr x4) := by
  obtain ⟨s1, s2, s3, s4⟩ := s
  rcases s1 with a1 | x1 <;> rcases s2 with a2 | x2 <;> rcases s3 with a3 | x3 <;>
    rcases s4 with a4 | x4 <;> simp [Dec.nOld] at ho
  exact ⟨x1, x2, x3, x4, rfl⟩

/-- The shapes of the case `(2, 0)`: one candidate holds one coordinate; or the split
`(1, 4) | (2, 3)`; or the splits `(1, 2) | (3, 4)`, `(1, 3) | (2, 4)`. -/
theorem c7a_shape20 {s : Dec} (hc : s.cands.card = 2) (ho : s.nOld = 0) :
    (∃ e ∈ s.cands, c7a_nOther e s = 1) ∨ c7a_AT s ∨ c7a_IN1 s ∨ c7a_IN2 s := by
  obtain ⟨x1, x2, x3, x4, rfl⟩ := c7a_allnew ho
  simp only [Dec.cands, slotCand_inr] at hc ⊢
  simp only [c7a_nOther, c7a_other, c7a_AT, c7a_IN1, c7a_IN2, slotCand_inr,
    Finset.singleton_inj]
  exact c7a_aux4 _ _ _ _ hc

/-- The new part of a slot (a default value for an old point). -/
def c7a_ns : Slot → (ℤ × ℤ) × Bool
  | Sum.inl _ => ((0, 0), false)
  | Sum.inr x => x

/-- The split `(1, 4) | (2, 3)`: at most `16n·|Ω|` decorated solutions (the slot of the place 2,
the point index of the place 3, the class of the places 1, 4 and their point indices). -/
theorem c7a_AT_card (D : StageData) (u : ℤ) (S : Finset Dec)
    (hS : ∀ s ∈ S, s ∈ decSols D.A D.L D.Cand u ∧ s.nOld = 0 ∧ c7a_AT s) :
    S.card ≤ D.Cand.card * (16 * D.I.card) := by
  have h := card_le_card_of_injOn (s := S)
    (t := (D.Cand ×ˢ (Finset.univ : Finset Bool)) ×ˢ (Finset.univ : Finset Bool) ×ˢ D.I ×ˢ
      (Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool))
    (fun s => (c7a_ns s.2.1, (c7a_ns s.2.2.1).2, (c7a_ns s.1).1.1, (c7a_ns s.1).2,
      (c7a_ns s.2.2.2).2)) ?_ ?_
  · rw [card_product, card_product, card_product, card_product, card_product, card_univ,
      Fintype.card_bool] at h
    linarith
  · intro s hs
    obtain ⟨h1, h2, -⟩ := hS s (mem_coe.mp hs)
    obtain ⟨x1, x2, x3, x4, rfl⟩ := c7a_allnew h2
    obtain ⟨m1, m2, -, -, -⟩ := mem_decSols.mp h1
    have c1 := mem_slots_inr.mp m1
    have c2 := mem_slots_inr.mp m2
    unfold StageData.Cand at c1
    refine mem_coe.mpr ?_
    simp only [c7a_ns, mem_product, mem_univ, and_true, true_and]
    exact ⟨c2, (mem_product.mp c1).1⟩
  · intro s hs t ht h
    obtain ⟨h1, h2, h3⟩ := hS s (mem_coe.mp hs)
    obtain ⟨k1, k2, k3⟩ := hS t (mem_coe.mp ht)
    obtain ⟨x1, x2, x3, x4, rfl⟩ := c7a_allnew h2
    obtain ⟨y1, y2, y3, y4, rfl⟩ := c7a_allnew k2
    have e1 := (mem_decSols.mp h1).2.2.2.2.2.2.2
    have e2 := (mem_decSols.mp k1).2.2.2.2.2.2.2
    simp only [c7a_AT, slotCand_inr, Finset.singleton_inj] at h3 k3
    obtain ⟨c1, ε1⟩ := x1
    obtain ⟨c2, ε2⟩ := x2
    obtain ⟨c3, ε3⟩ := x3
    obtain ⟨c4, ε4⟩ := x4
    obtain ⟨b1, δ1⟩ := y1
    obtain ⟨b2, δ2⟩ := y2
    obtain ⟨b3, δ3⟩ := y3
    obtain ⟨b4, δ4⟩ := y4
    dsimp only at h3 k3 e1 e2
    simp only [c7a_ns, Prod.mk.injEq] at h
    obtain ⟨⟨g2, g2'⟩, g3, g1, g1', g4⟩ := h
    obtain ⟨h31, h32⟩ := h3
    obtain ⟨k31, k32⟩ := k3
    subst h31 h32 k31 k32 g2 g2' g3 g1' g4
    obtain ⟨d, z⟩ := c1
    obtain ⟨d', z'⟩ := b1
    dsimp only at g1
    subst g1
    simp only [slotVal_inr] at e1 e2
    have hz : z = z' := by linarith
    rw [hz]

/- ## 6. The case without old coordinates: the family -/

open Classical in
/-- The family of the case `(2, 0)`: one candidate holds one coordinate, or the split
`(1, 4) | (2, 3)`. -/
noncomputable def c7a_S20 (D : StageData) (u : ℤ) : Finset Dec :=
  (decSols D.A D.L D.Cand u).filter (fun s => s.cands.card = 2 ∧ s.nOld = 0 ∧
    ((∃ e ∈ s.cands, c7a_nOther e s = 1) ∨ c7a_AT s))

theorem c7a_mem_S20 {D : StageData} {u : ℤ} {s : Dec} :
    s ∈ c7a_S20 D u ↔ s ∈ decSols D.A D.L D.Cand u ∧ s.cands.card = 2 ∧ s.nOld = 0 ∧
      ((∃ e ∈ s.cands, c7a_nOther e s = 1) ∨ c7a_AT s) := by
  unfold c7a_S20
  simp only [mem_filter]

open Classical in
/-- The decorated solutions of the case `(2, 0)` over `Ω'` with the splits `(1, 2) | (3, 4)` or
`(1, 3) | (2, 4)`. -/
noncomputable def c7a_I20 (D : StageData) (Ω' : Finset (ℤ × ℤ)) (u : ℤ) : Finset Dec :=
  (decSols D.A D.L Ω' u).filter (fun s => s.cands.card = 2 ∧ s.nOld = 0 ∧
    (c7a_IN1 s ∨ c7a_IN2 s))

theorem c7a_mem_I20 {D : StageData} {Ω' : Finset (ℤ × ℤ)} {u : ℤ} {s : Dec} :
    s ∈ c7a_I20 D Ω' u ↔ s ∈ decSols D.A D.L Ω' u ∧ s.cands.card = 2 ∧ s.nOld = 0 ∧
      (c7a_IN1 s ∨ c7a_IN2 s) := by
  unfold c7a_I20
  simp only [mem_filter]

/-- Lemma T for the case `(2, 0)`: `μ₀ ≤ Λ·D₀²·log N`, `μ₁ ≤ Λ·N·D₀·log N`. -/
theorem c7a_S20_prob (D : StageData) (C₁ : ℝ) (hC : 0 < C₁) (Fc : c7a_Facts D C₁)
    (hA : IsSidon D.A) (u : ℤ) :
    (((D.thinLaw paperThin.θ).probability (fun ω =>
        (1250 : ℝ) * 2 * (c7a_Gam C₁ * D.D0 paperThin.θ ^ 2 * Real.log D.N *
          (c7a_Gam C₁ * ((D.N : ℝ) * D.D0 paperThin.θ) * Real.log D.N)) <
          (((c7a_S20 D u).filter (fun s => s.cands ⊆ D.kept ω)).card : ℝ)) : ℝ≥0) : ℝ) ≤
      (1 + (D.Cand.card : ℝ)) * Real.exp (-(100 * Real.log D.N)) := by
  classical
  have hN := Fc.hN
  have hD0 := Fc.hD0
  have hS : ∀ s ∈ c7a_S20 D u, s ∈ decSols D.A D.L D.Cand u ∧ s.nOld ≤ 2 ∧ ¬ s.cancel := by
    intro s hs
    obtain ⟨h1, -, h3, -⟩ := c7a_mem_S20.mp hs
    exact ⟨h1, by omega, c7a_not_cancel (by omega)⟩
  have hS2 : ∀ s ∈ c7a_S20 D u, s.cands.card = 2 := fun s hs => (c7a_mem_S20.mp hs).2.1
  refine c7a_dec_family D C₁ hC Fc hA u _ hS hS2 _ _ (one_le_pow₀ hD0) (by nlinarith) ?_
    (fun e _ => c7a_dec_mu1 D C₁ hC Fc hA u _ hS hS2 e)
  have hsplit : (c7a_S20 D u).card ≤
      ((c7a_S20 D u).filter (fun s => ∃ e ∈ s.cands, c7a_nOther e s = 1)).card +
        ((c7a_S20 D u).filter (fun s => c7a_AT s)).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro s hs
    rcases (c7a_mem_S20.mp hs).2.2.2 with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hs, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hs, h⟩)
  have hL : (((c7a_S20 D u).filter (fun s => ∃ e ∈ s.cands, c7a_nOther e s = 1)).card : ℝ) ≤
      D.Cand.card * (81 * ((2 * (D.N : ℝ)) ^ 0 * (4 * (D.N : ℝ)) * 2 ^ (3 - 0))) := by
    apply c7a_card_le_sum _ D.Cand (fun e s => c7a_nOther e s = 1)
    · intro s hs
      obtain ⟨h1, e, he, hoth⟩ := mem_filter.mp hs
      exact ⟨e, cands_subset (c7a_mem_S20.mp h1).1 he, hoth⟩
    · intro e _
      refine c7a_lon_count Fc u 0 (by norm_num) _ (fun s hs => ?_) e
      obtain ⟨k1, -, k3, -⟩ := c7a_mem_S20.mp (mem_filter.mp hs).1
      exact ⟨k1, k3⟩
  have hAT : (((c7a_S20 D u).filter (fun s => c7a_AT s)).card : ℝ) ≤
      D.Cand.card * (16 * (D.I.card : ℝ)) := by
    have := c7a_AT_card D u ((c7a_S20 D u).filter (fun s => c7a_AT s)) (fun s hs => by
      obtain ⟨k1, -, k3, -⟩ := c7a_mem_S20.mp (mem_filter.mp hs).1
      exact ⟨k1, k3, (mem_filter.mp hs).2⟩)
    exact_mod_cast this
  have hn : (D.I.card : ℝ) ≤ 2 * (D.N : ℝ) := Fc.hn
  have hcount : ((c7a_S20 D u).card : ℝ) ≤ D.Cand.card * (2624 * (D.N : ℝ)) := by
    have h1 : ((c7a_S20 D u).card : ℝ) ≤
        (((c7a_S20 D u).filter (fun s => ∃ e ∈ s.cands, c7a_nOther e s = 1)).card : ℝ) +
          (((c7a_S20 D u).filter (fun s => c7a_AT s)).card : ℝ) := by exact_mod_cast hsplit
    have hc0 : (0 : ℝ) ≤ (D.Cand.card : ℝ) := Nat.cast_nonneg _
    have h2 : (D.Cand.card : ℝ) * (16 * (D.I.card : ℝ)) ≤ D.Cand.card * (32 * (D.N : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hc0
    have e : (D.Cand.card : ℝ) * (81 * ((2 * (D.N : ℝ)) ^ 0 * (4 * (D.N : ℝ)) * 2 ^ (3 - 0))) +
        D.Cand.card * (32 * (D.N : ℝ)) = D.Cand.card * (2624 * (D.N : ℝ)) := by
      norm_num
      ring
    linarith
  have h := c7a_mu0 hC Fc _ _ 1 2624 hcount (by nlinarith) (by norm_num) (by norm_num)
    (by norm_num)
  rwa [one_mul] at h

/- ## 7. The case without old coordinates: no active candidate -/

/-- The relation of the classes of two candidates without an active candidate: `α·d + β·d' = u`
with `α, β ∈ {-1, 0, 1}`, not both zero (the signs are independent). -/
def c7a_rel (u d d' : ℤ) : Prop :=
  d ∈ ({u + d', u, u - d', d' - u, -u, -d' - u} : Finset ℤ) ∨ d' ∈ ({u, -u} : Finset ℤ)

instance (u d d' : ℤ) : Decidable (c7a_rel u d d') := by
  unfold c7a_rel
  infer_instance

/-- The pairs of candidates in the relation: at most `8K` for every candidate, if every class
has at most `K` candidates. -/
theorem c7a_rel_card (Ω' : Finset (ℤ × ℤ)) (u : ℤ) (K : ℕ)
    (hK : ∀ v : ℤ, (Ω'.filter (fun c => c.1 = v)).card ≤ K) :
    ((Ω' ×ˢ Ω').filter (fun q => c7a_rel u q.1.1 q.2.1)).card ≤ Ω'.card * (8 * K) := by
  have hsub : (Ω' ×ˢ Ω').filter (fun q => c7a_rel u q.1.1 q.2.1) ⊆
      Ω'.biUnion (fun c' =>
        ({u + c'.1, u, u - c'.1, c'.1 - u, -u, -c'.1 - u} : Finset ℤ).biUnion
          (fun v => (Ω'.filter (fun c => c.1 = v)).image (fun c => (c, c')))) ∪
      Ω' ×ˢ (Ω'.filter (fun c => c.1 = u) ∪ Ω'.filter (fun c => c.1 = -u)) := by
    rintro ⟨c, c'⟩ hq
    obtain ⟨hm, hr⟩ := mem_filter.mp hq
    obtain ⟨hc, hc'⟩ := mem_product.mp hm
    rcases hr with hr | hr
    · exact mem_union_left _ (mem_biUnion.mpr ⟨c', hc', mem_biUnion.mpr ⟨c.1, hr,
        mem_image.mpr ⟨c, mem_filter.mpr ⟨hc, rfl⟩, rfl⟩⟩⟩)
    · refine mem_union_right _ (mem_product.mpr ⟨hc, ?_⟩)
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with hr | hr
      · exact mem_union_left _ (mem_filter.mpr ⟨hc', hr⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hc', hr⟩)
  have h1 : (Ω'.biUnion (fun c' =>
        ({u + c'.1, u, u - c'.1, c'.1 - u, -u, -c'.1 - u} : Finset ℤ).biUnion
          (fun v => (Ω'.filter (fun c => c.1 = v)).image (fun c => (c, c'))))).card ≤
      Ω'.card * (6 * K) := by
    refine card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (6 * K) (fun c' _ => ?_)).trans (by rw [smul_eq_mul])
    refine card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ K (fun v _ => card_image_le.trans (hK v))).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right K Finset.card_le_six
  have h2 : (Ω' ×ˢ (Ω'.filter (fun c => c.1 = u) ∪ Ω'.filter (fun c => c.1 = -u))).card ≤
      Ω'.card * (2 * K) := by
    rw [card_product]
    refine Nat.mul_le_mul_left _ ((card_union_le _ _).trans ?_)
    have a := hK u
    have b := hK (-u)
    omega
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have e : Ω'.card * (8 * K) = Ω'.card * (6 * K) + Ω'.card * (2 * K) := by ring
  rw [e]
  exact Nat.add_le_add h1 h2

/-- The decorated solutions without an active candidate: at most `32` for every pair of
candidates in the relation.  Here `u ≠ 0` is used. -/
theorem c7a_I20_card (D : StageData) (Ω' : Finset (ℤ × ℤ)) (u : ℤ) (hu : u ≠ 0) :
    (c7a_I20 D Ω' u).card ≤
      32 * ((Ω' ×ˢ Ω').filter (fun q => c7a_rel u q.1.1 q.2.1)).card := by
  have hsub : c7a_I20 D Ω' u ⊆
      (((Ω' ×ˢ Ω').filter (fun q => c7a_rel u q.1.1 q.2.1)) ×ˢ
        ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool) ×ˢ
          (Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool))).image
        (fun r => ((Sum.inr (r.1.1, r.2.1), Sum.inr (r.1.1, r.2.2.1), Sum.inr (r.1.2, r.2.2.2.1),
          Sum.inr (r.1.2, r.2.2.2.2)) : Dec)) ∪
      (((Ω' ×ˢ Ω').filter (fun q => c7a_rel u q.1.1 q.2.1)) ×ˢ
        ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool) ×ˢ
          (Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool))).image
        (fun r => ((Sum.inr (r.1.1, r.2.1), Sum.inr (r.1.2, r.2.2.1), Sum.inr (r.1.1, r.2.2.2.1),
          Sum.inr (r.1.2, r.2.2.2.2)) : Dec)) := by
    intro s hs
    obtain ⟨h1, -, h3, h4⟩ := c7a_mem_I20.mp hs
    obtain ⟨x1, x2, x3, x4, rfl⟩ := c7a_allnew h3
    obtain ⟨m1, m2, m3, m4, -, -, -, he⟩ := mem_decSols.mp h1
    have c1 := mem_slots_inr.mp m1
    have c2 := mem_slots_inr.mp m2
    have c3 := mem_slots_inr.mp m3
    have c4 := mem_slots_inr.mp m4
    obtain ⟨⟨d1, z1⟩, ε1⟩ := x1
    obtain ⟨⟨d2, z2⟩, ε2⟩ := x2
    obtain ⟨⟨d3, z3⟩, ε3⟩ := x3
    obtain ⟨⟨d4, z4⟩, ε4⟩ := x4
    dsimp only at he c1 c2 c3 c4
    simp only [slotVal_inr] at he
    have hb : ∀ b1 b2 b3 b4 : Bool, (b1, b2, b3, b4) ∈
        ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool) ×ˢ
          (Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool)) := fun b1 b2 b3 b4 =>
      mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _,
        mem_product.mpr ⟨mem_univ _, mem_univ _⟩⟩⟩
    rcases h4 with h4 | h4
    · simp only [c7a_IN1, slotCand_inr, Finset.singleton_inj, Prod.mk.injEq] at h4
      obtain ⟨⟨r1, r2⟩, r3, r4⟩ := h4
      subst r1 r2 r3 r4
      have hrel : c7a_rel u d1 d3 := by
        unfold c7a_rel
        simp only [mem_insert, mem_singleton]
        cases ε1 <;> cases ε2 <;> cases ε3 <;> cases ε4 <;> simp at he <;> omega
      exact mem_union_left _ (mem_image.mpr ⟨(((d1, z1), (d3, z3)), (ε1, ε2, ε3, ε4)),
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨c1, c3⟩, hrel⟩, hb _ _ _ _⟩, rfl⟩)
    · simp only [c7a_IN2, slotCand_inr, Finset.singleton_inj, Prod.mk.injEq] at h4
      obtain ⟨⟨r1, r2⟩, r3, r4⟩ := h4
      subst r1 r2 r3 r4
      have hrel : c7a_rel u d1 d2 := by
        unfold c7a_rel
        simp only [mem_insert, mem_singleton]
        cases ε1 <;> cases ε2 <;> cases ε3 <;> cases ε4 <;> simp at he <;> omega
      exact mem_union_right _ (mem_image.mpr ⟨(((d1, z1), (d2, z2)), (ε1, ε2, ε3, ε4)),
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨c1, c2⟩, hrel⟩, hb _ _ _ _⟩, rfl⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  refine (Nat.add_le_add card_image_le card_image_le).trans ?_
  rw [card_product, card_product, card_product, card_product, card_univ, Fintype.card_bool]
  omega

/-- On the event of Lemma 4(a): at most `2048·N·D₀²` decorated solutions of the case `(2, 0)`
without an active candidate. -/
theorem c7a_I20_bound (D : StageData) {C₁ : ℝ} (Fc : c7a_Facts D C₁) {Ω' : Finset (ℤ × ℤ)}
    (hΩ : Ω' ⊆ D.Cand) (hsz : D.ThinSizes paperThin Ω') (u : ℤ) (hu : u ≠ 0) :
    ((c7a_I20 D Ω' u).card : ℝ) ≤ 2048 * ((D.N : ℝ) * D.D0 paperThin.θ ^ 2) := by
  have hD0 : 0 ≤ D.D0 paperThin.θ := by linarith [Fc.hD0]
  have hN0 : (0 : ℝ) ≤ (D.N : ℝ) := by linarith [Fc.hN]
  have hK : ∀ v : ℤ, (Ω'.filter (fun c => c.1 = v)).card ≤ ⌊2 * D.D0 paperThin.θ⌋₊ := fun v =>
    Nat.le_floor (card_class_le hΩ hsz hD0 v)
  have hKr : ((⌊2 * D.D0 paperThin.θ⌋₊ : ℕ) : ℝ) ≤ 2 * D.D0 paperThin.θ :=
    Nat.floor_le (by positivity)
  have h1 := (c7a_I20_card D Ω' u hu).trans
    (Nat.mul_le_mul_left 32 (c7a_rel_card Ω' u _ hK))
  have h2 : ((c7a_I20 D Ω' u).card : ℝ) ≤
      32 * ((Ω'.card : ℝ) * (8 * ((⌊2 * D.D0 paperThin.θ⌋₊ : ℕ) : ℝ))) := by
    exact_mod_cast h1
  have h3 : (Ω'.card : ℝ) ≤ 2 * (D.N : ℝ) * (2 * D.D0 paperThin.θ) :=
    (card_kept_le hΩ hsz).trans (mul_le_mul_of_nonneg_right Fc.hn (by positivity))
  have h4 : (Ω'.card : ℝ) * (8 * ((⌊2 * D.D0 paperThin.θ⌋₊ : ℕ) : ℝ)) ≤
      2 * (D.N : ℝ) * (2 * D.D0 paperThin.θ) * (8 * (2 * D.D0 paperThin.θ)) :=
    mul_le_mul h3 (by linarith) (by positivity) (by positivity)
  have e : 32 * (2 * (D.N : ℝ) * (2 * D.D0 paperThin.θ) * (8 * (2 * D.D0 paperThin.θ))) =
      2048 * ((D.N : ℝ) * D.D0 paperThin.θ ^ 2) := by ring
  linarith

/-- **Lemma 5, case `i = 2`, `o = 0`** (paper §6, "i = 2" (iv)). -/
theorem caseItem_20 : CaseItem paperThin (6 / 5) 2 0 := by
  apply c7a_item 0 (fun C₁ => 2500 * c7a_Gam C₁ ^ 2 + 2048)
  intro C₁ hC D Fc hA
  have hN := Fc.hN
  have hD0 := Fc.hD0
  have hlog := Fc.hlog
  refine ⟨fun u _ ω => (1250 : ℝ) * 2 * (c7a_Gam C₁ * D.D0 paperThin.θ ^ 2 * Real.log D.N *
      (c7a_Gam C₁ * ((D.N : ℝ) * D.D0 paperThin.θ) * Real.log D.N)) <
        (((c7a_S20 D u).filter (fun s => s.cands ⊆ D.kept ω)).card : ℝ), ?_, ?_⟩
  · intro u _
    exact c7a_S20_prob D C₁ hC Fc hA u
  · intro ω u hu hsz hf _
    have hf' := not_lt.mp hf
    have hsplit : caseCount D (D.kept ω) u 2 0 ≤
        ((c7a_S20 D u).filter (fun s => s.cands ⊆ D.kept ω)).card +
          (c7a_I20 D (D.kept ω) u).card := by
      unfold caseCount
      refine (card_le_card ?_).trans (card_union_le _ _)
      intro s hs
      obtain ⟨h1, h2, h3⟩ := mem_filter.mp hs
      obtain ⟨k1, k2⟩ := (c7a_mem_decSols_kept (D.kept_subset ω)).mp h1
      rcases c7a_shape20 h2 h3 with h | h | h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨c7a_mem_S20.mpr ⟨k1, h2, h3, Or.inl h⟩, k2⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨c7a_mem_S20.mpr ⟨k1, h2, h3, Or.inr h⟩, k2⟩)
      · exact mem_union_right _ (c7a_mem_I20.mpr ⟨h1, h2, h3, Or.inl h⟩)
      · exact mem_union_right _ (c7a_mem_I20.mpr ⟨h1, h2, h3, Or.inr h⟩)
    have hI := c7a_I20_bound D Fc (D.kept_subset ω) hsz u hu
    have hreal : (caseCount D (D.kept ω) u 2 0 : ℝ) ≤
        (((c7a_S20 D u).filter (fun s => s.cands ⊆ D.kept ω)).card : ℝ) +
          ((c7a_I20 D (D.kept ω) u).card : ℝ) := by exact_mod_cast hsplit
    have hNpos : (0 : ℝ) ≤ (D.N : ℝ) := by linarith
    have hD00 : 0 ≤ D.D0 paperThin.θ := by linarith
    have q0 : 0 ≤ (D.N : ℝ) * D.D0 paperThin.θ ^ 2 := by positivity
    have hl2 : 1 ≤ Real.log D.N ^ 2 := one_le_pow₀ hlog
    have hDl : 1 ≤ D.D0 paperThin.θ * Real.log D.N ^ 2 := by nlinarith
    have hI2 : (D.N : ℝ) * D.D0 paperThin.θ ^ 2 ≤
        (D.N : ℝ) * D.D0 paperThin.θ ^ 3 * Real.log D.N ^ 2 := by
      have := le_mul_of_one_le_right q0 hDl
      have e : (D.N : ℝ) * D.D0 paperThin.θ ^ 2 * (D.D0 paperThin.θ * Real.log D.N ^ 2) =
          (D.N : ℝ) * D.D0 paperThin.θ ^ 3 * Real.log D.N ^ 2 := by ring
      linarith
    have e : (1250 : ℝ) * 2 * (c7a_Gam C₁ * D.D0 paperThin.θ ^ 2 * Real.log D.N *
        (c7a_Gam C₁ * ((D.N : ℝ) * D.D0 paperThin.θ) * Real.log D.N)) =
        2500 * c7a_Gam C₁ ^ 2 * ((D.N : ℝ) * D.D0 paperThin.θ ^ 3 * Real.log D.N ^ 2) := by ring
    rw [e] at hf'
    linarith

end T5

end Erdos1194Log
