import Erdos1194.ConflictSystem

/-!
# Erdős 1194, upper side: module C5, second item: Lemma C (complete proof, no `sorry`)

`h0CommonTriples : H0CommonTriples`.  For two candidates `c₁`, `c₂` with disjoint point sets, the
number of 3-sets `T` of candidates with `T ∪ {c₁} ∈ H₀` and `T ∪ {c₂} ∈ H₀` is at most
`9216 (n³ W + n² W²)`.

## Encoding (prefix `ct_`)

A triple is a tuple `t : Fin 3 → ℤ × ℤ`.  The relation of a quadruple `{t 0, t 1, t 2, c}` is
written with the sign `+1` at the member `t 0`:

`ct_Rel s1 s2 s3 e0 e1 e2 e3 t0 t1 t2 c`:
`pp e0 t0 + sg s1 * pp e1 t1 + sg s2 * pp e2 t2 + sg s3 * pp e3 c = 0`

(`pp`, `sg` of `H0Quads.lean`).  A pattern of one relation is `ct_Pat` (3 signs and 4 point
indices, 128 patterns); a pattern of the two relations is `ct_Pat × ct_Pat` (16384 patterns).
The sum of the signs is not a part of the encoding; it is not necessary (see `ct_no_eq`).

## The count

`ct_tuples_card` is a statement about tuples only (no `H₀`): the tuples of candidates that have
a relation with `c₁` and a relation with `c₂` are at most `16384 (n³ W + n² W²)`.  For one pattern
(`ct_fiber_card`):

* Case I, the signs at `t 1`, `t 2` are not the same in the two relations: the classes and one
  base point determine the tuple (`n³ W`).
* Case II, the signs are the same: the point indices at `t 0`, `t 1`, `t 2` are not all the same
  (`ct_no_eq`: if not, a point of `c₁` is a point of `c₂`); the difference of the two relations
  determines one class; two classes and two base points determine the tuple (`n² W²`).

Every 3-set comes from at least two tuples (exchange of two members), so the number of 3-sets is
at most `8192 (n³ W + n² W²)`.
-/

namespace Erdos1194Log

open Finset

/- ## 1. The relation with a normalised sign -/

/-- The relation of the members `t0, t1, t2, c`; the sign of `t0` is `+1`. -/
def ct_Rel (s1 s2 s3 e0 e1 e2 e3 : Bool) (t0 t1 t2 c : ℤ × ℤ) : Prop :=
  pp e0 t0 + sg s1 * pp e1 t1 + sg s2 * pp e2 t2 + sg s3 * pp e3 c = 0

/-- A pattern of one relation: three signs and four point indices. -/
abbrev ct_Pat : Type := (Bool × Bool × Bool) × Pat4

/-- The relation with the pattern `p`. -/
def ct_RelP (p : ct_Pat) (t0 t1 t2 c : ℤ × ℤ) : Prop :=
  ct_Rel p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 t0 t1 t2 c

theorem ct_sg_not (b : Bool) : sg (!b) = -sg b := by
  cases b <;> simp [sg]

/-- A signed relation gives a relation with the sign `+1` at the first member. -/
theorem ct_RelP_of_SRel {a b e c : ℤ × ℤ} (h : ∃ q : SPat, SRel q a b e c) :
    ∃ p : ct_Pat, ct_RelP p a b e c := by
  obtain ⟨⟨⟨s1, s2, s3, s4⟩, ⟨e1, e2, e3, e4⟩⟩, h⟩ := h
  have h' : sg s1 * pp e1 a + sg s2 * pp e2 b + sg s3 * pp e3 e + sg s4 * pp e4 c = 0 := h
  cases s1
  · refine ⟨((!s2, !s3, !s4), (e1, e2, e3, e4)), ?_⟩
    show pp e1 a + sg (!s2) * pp e2 b + sg (!s3) * pp e3 e + sg (!s4) * pp e4 c = 0
    rw [ct_sg_not, ct_sg_not, ct_sg_not]
    have e : sg false = -1 := by simp [sg]
    rw [e] at h'
    linear_combination -h'
  · refine ⟨((s2, s3, s4), (e1, e2, e3, e4)), ?_⟩
    show pp e1 a + sg s2 * pp e2 b + sg s3 * pp e3 e + sg s4 * pp e4 c = 0
    have e : sg true = 1 := by simp [sg]
    rw [e] at h'
    linear_combination h'

/-- Two tuples with the same classes and the same relation: a linear relation between the
differences of the base points. -/
theorem ct_rel_diff {s1 s2 s3 e0 e1 e2 e3 : Bool} {t0 t1 t2 t0' t1' t2' c : ℤ × ℤ}
    (h : ct_Rel s1 s2 s3 e0 e1 e2 e3 t0 t1 t2 c) (h' : ct_Rel s1 s2 s3 e0 e1 e2 e3 t0' t1' t2' c)
    (c0 : t0.1 = t0'.1) (c1 : t1.1 = t1'.1) (c2 : t2.1 = t2'.1) :
    (t0.2 - t0'.2) + sg s1 * (t1.2 - t1'.2) + sg s2 * (t2.2 - t2'.2) = 0 := by
  unfold ct_Rel pp at h h'
  rw [c0, c1, c2] at h
  linear_combination h - h'

/-- The difference of the two points of a candidate with the indices `e`, `e'`; a function of the
class. -/
def ct_dl (e e' : Bool) (d : ℤ) : ℤ := (if e then d else 0) - (if e' then d else 0)

theorem ct_dl_self (e : Bool) (d : ℤ) : ct_dl e e d = 0 := by
  unfold ct_dl
  exact sub_self _

theorem ct_dl_inj {e e' : Bool} (hne : e ≠ e') {d d' : ℤ} (h : ct_dl e e' d = ct_dl e e' d') :
    d = d' := by
  unfold ct_dl at h
  cases e <;> cases e' <;>
    first
    | exact absurd rfl hne
    | (simp only [if_true, Bool.false_eq_true, if_false] at h; omega)

/-- The difference of the two relations of one tuple (same signs at `t1`, `t2`): the base points
cancel. -/
theorem ct_cls {s1 s2 s3 s3' e0 e1 e2 e3 e0' e1' e2' e3' : Bool} {t0 t1 t2 c₁ c₂ : ℤ × ℤ}
    (h₁ : ct_Rel s1 s2 s3 e0 e1 e2 e3 t0 t1 t2 c₁)
    (h₂ : ct_Rel s1 s2 s3' e0' e1' e2' e3' t0 t1 t2 c₂) :
    ct_dl e0 e0' t0.1 + sg s1 * ct_dl e1 e1' t1.1 + sg s2 * ct_dl e2 e2' t2.1
      + (sg s3 * pp e3 c₁ - sg s3' * pp e3' c₂) = 0 := by
  unfold ct_Rel at h₁ h₂
  have a0 : pp e0 t0 - pp e0' t0 = ct_dl e0 e0' t0.1 := by unfold pp ct_dl; ring
  have a1 : pp e1 t1 - pp e1' t1 = ct_dl e1 e1' t1.1 := by unfold pp ct_dl; ring
  have a2 : pp e2 t2 - pp e2' t2 = ct_dl e2 e2' t2.1 := by unfold pp ct_dl; ring
  rw [← a0, ← a1, ← a2]
  linear_combination h₁ - h₂

/-- Two candidates with disjoint sets of non-negative points have no points `x`, `y` with
`± x = ± y`. -/
theorem ct_no_eq {c₁ c₂ : ℤ × ℤ} (hp₁ : ∀ b, 0 ≤ pp b c₁) (hp₂ : ∀ b, 0 ≤ pp b c₂)
    (hdisj : Disjoint (pt c₁) (pt c₂)) {s3 s3' e3 e3' : Bool}
    (h : sg s3 * pp e3 c₁ - sg s3' * pp e3' c₂ = 0) : False := by
  have m1 : pp e3 c₁ ∈ pt c₁ := mem_pt_iff_pp.mpr ⟨e3, rfl⟩
  have m2 : pp e3' c₂ ∈ pt c₂ := mem_pt_iff_pp.mpr ⟨e3', rfl⟩
  have a := hp₁ e3
  have b := hp₂ e3'
  have heq : pp e3 c₁ = pp e3' c₂ := by
    generalize pp e3 c₁ = x at h a
    generalize pp e3' c₂ = y at h b
    cases s3 <;> cases s3' <;>
      simp only [sg, if_true, Bool.false_eq_true, if_false] at h <;> omega
  rw [heq] at m1
  exact Finset.disjoint_left.mp hdisj m1 m2

/-- Case I, the signs at `t1` are different: `u2 = 0` gives `u0 = u1 = 0`. -/
theorem ct_core_one {s1 s1' s2 s2' : Bool} {u0 u1 u2 : ℤ}
    (h : u0 + sg s1 * u1 + sg s2 * u2 = 0) (h' : u0 + sg s1' * u1 + sg s2' * u2 = 0)
    (hne : s1 ≠ s1') (hu : u2 = 0) : u0 = 0 ∧ u1 = 0 := by
  subst hu
  cases s1 <;> cases s1' <;>
    first
    | exact absurd rfl hne
    | (simp only [sg, if_true, Bool.false_eq_true, if_false, mul_zero, add_zero] at h h'
       constructor <;> omega)

/-- Case I, the signs at `t1` are the same and the signs at `t2` are different: `u1 = 0` gives
`u0 = u2 = 0`. -/
theorem ct_core_two {s1 s2 s2' : Bool} {u0 u1 u2 : ℤ}
    (h : u0 + sg s1 * u1 + sg s2 * u2 = 0) (h' : u0 + sg s1 * u1 + sg s2' * u2 = 0)
    (hne : s2 ≠ s2') (hu : u1 = 0) : u0 = 0 ∧ u2 = 0 := by
  subst hu
  cases s2 <;> cases s2' <;>
    first
    | exact absurd rfl hne
    | (simp only [sg, if_true, Bool.false_eq_true, if_false, mul_zero, add_zero] at h h'
       constructor <;> omega)

/- ## 2. Two counts of tuples -/

theorem ct_ext {t t' : Fin 3 → ℤ × ℤ} (h0 : t 0 = t' 0) (h1 : t 1 = t' 1) (h2 : t 2 = t' 2) :
    t = t' := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Tuples that are determined by the classes and the base point of the member `j`: at most
`n³ W`. -/
theorem ct_card_le_cube (hPC : PatternCount) (I : Finset ℤ) (W : ℕ) (j : Fin 3)
    (G : Finset (Fin 3 → ℤ × ℤ)) (hI : ∀ t ∈ G, ∀ i, (t i).1 ∈ I)
    (hW : ∀ t ∈ G, ∀ i, 0 ≤ (t i).2 ∧ (t i).2 < (W : ℤ))
    (hinj : ∀ t ∈ G, ∀ t' ∈ G, (∀ i, (t i).1 = (t' i).1) → (t j).2 = (t' j).2 → t = t') :
    G.card ≤ I.card ^ 3 * W := by
  have h := hPC 3 Unit I W {j} G (fun _ => ()) hI (fun t ht i _ => hW t ht i)
    (fun t ht t' ht' _ hcl hfree => hinj t ht t' ht' hcl (hfree j (mem_singleton_self j)))
  rw [Fintype.card_unit, one_mul, card_singleton, pow_one] at h
  exact h

/-- Tuples that are determined by the classes of the members `a`, `b` and the base points of the
members `1`, `2`: at most `n² W²`. -/
theorem ct_card_le_sq (I : Finset ℤ) (W : ℕ) (a b : Fin 3)
    (G : Finset (Fin 3 → ℤ × ℤ)) (hI : ∀ t ∈ G, ∀ i, (t i).1 ∈ I)
    (hW : ∀ t ∈ G, ∀ i, 0 ≤ (t i).2 ∧ (t i).2 < (W : ℤ))
    (hinj : ∀ t ∈ G, ∀ t' ∈ G, (t a).1 = (t' a).1 → (t b).1 = (t' b).1 →
      (t 1).2 = (t' 1).2 → (t 2).2 = (t' 2).2 → t = t') :
    G.card ≤ I.card ^ 2 * W ^ 2 := by
  have hc : (Finset.Ico (0 : ℤ) (W : ℤ)).card = W := by simp
  have hcard : ((I ×ˢ I) ×ˢ (Finset.Ico (0 : ℤ) (W : ℤ) ×ˢ Finset.Ico (0 : ℤ) (W : ℤ))).card
      = I.card ^ 2 * W ^ 2 := by
    rw [card_product, card_product, card_product, hc]
    ring
  rw [← hcard]
  refine Finset.card_le_card_of_injOn
    (fun t => (((t a).1, (t b).1), ((t 1).2, (t 2).2))) ?_ ?_
  · intro t ht
    have ht' := mem_coe.mp ht
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Ico]
    exact ⟨⟨hI t ht' a, hI t ht' b⟩, hW t ht' 1, hW t ht' 2⟩
  · intro t ht t' ht' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact hinj t (mem_coe.mp ht) t' (mem_coe.mp ht') h1 h2 h3 h4

/- ## 3. The count for one pattern -/

/-- The tuples with one given pattern of the two relations. -/
theorem ct_fiber_card (hPC : PatternCount) (I : Finset ℤ) (W : ℕ) (c₁ c₂ : ℤ × ℤ)
    (hp₁ : ∀ b, 0 ≤ pp b c₁) (hp₂ : ∀ b, 0 ≤ pp b c₂) (hdisj : Disjoint (pt c₁) (pt c₂))
    (s1 s2 s3 e0 e1 e2 e3 s1' s2' s3' e0' e1' e2' e3' : Bool)
    (G : Finset (Fin 3 → ℤ × ℤ)) (hI : ∀ t ∈ G, ∀ i, (t i).1 ∈ I)
    (hW : ∀ t ∈ G, ∀ i, 0 ≤ (t i).2 ∧ (t i).2 < (W : ℤ))
    (h₁ : ∀ t ∈ G, ct_Rel s1 s2 s3 e0 e1 e2 e3 (t 0) (t 1) (t 2) c₁)
    (h₂ : ∀ t ∈ G, ct_Rel s1' s2' s3' e0' e1' e2' e3' (t 0) (t 1) (t 2) c₂) :
    G.card ≤ I.card ^ 3 * W + I.card ^ 2 * W ^ 2 := by
  by_cases hs1 : s1 = s1'
  · subst hs1
    by_cases hs2 : s2 = s2'
    · -- Case II
      subst hs2
      refine le_trans ?_ (Nat.le_add_left _ _)
      -- the base point of `t 0` is determined by the classes and the other base points
      have hbase : ∀ t ∈ G, ∀ t' ∈ G, (∀ i, (t i).1 = (t' i).1) → (t 1).2 = (t' 1).2 →
          (t 2).2 = (t' 2).2 → t = t' := by
        intro t ht t' ht' hcl z1 z2
        have hd := ct_rel_diff (h₁ t ht) (h₁ t' ht') (hcl 0) (hcl 1) (hcl 2)
        simp only [z1, z2, sub_self, mul_zero, add_zero] at hd
        exact ct_ext (Prod.ext (hcl 0) (by linarith)) (Prod.ext (hcl 1) z1)
          (Prod.ext (hcl 2) z2)
      by_cases he0 : e0 = e0'
      · by_cases he1 : e1 = e1'
        · by_cases he2 : e2 = e2'
          · -- all point indices are the same: no tuple
            subst he0 he1 he2
            rcases G.eq_empty_or_nonempty with hG | ⟨t, ht⟩
            · rw [hG]; exact Nat.zero_le _
            · exfalso
              have h := ct_cls (h₁ t ht) (h₂ t ht)
              rw [ct_dl_self, ct_dl_self, ct_dl_self, mul_zero, mul_zero, add_zero, add_zero,
                zero_add] at h
              exact ct_no_eq hp₁ hp₂ hdisj h
          · -- the class of `t 2` is determined
            subst he0 he1
            refine ct_card_le_sq I W 0 1 G hI hW ?_
            intro t ht t' ht' d0 d1 z1 z2
            have h := ct_cls (h₁ t ht) (h₂ t ht)
            have h' := ct_cls (h₁ t' ht') (h₂ t' ht')
            rw [ct_dl_self, ct_dl_self, mul_zero, add_zero, zero_add] at h h'
            have hd : sg s2 * ct_dl e2 e2' (t 2).1 = sg s2 * ct_dl e2 e2' (t' 2).1 := by
              linarith
            have d2 := ct_dl_inj he2 (sg_cancel hd)
            refine hbase t ht t' ht' ?_ z1 z2
            intro i
            fin_cases i
            · exact d0
            · exact d1
            · exact d2
        · -- the class of `t 1` is determined
          subst he0
          refine ct_card_le_sq I W 0 2 G hI hW ?_
          intro t ht t' ht' d0 d2 z1 z2
          have h := ct_cls (h₁ t ht) (h₂ t ht)
          have h' := ct_cls (h₁ t' ht') (h₂ t' ht')
          rw [ct_dl_self, zero_add, d2] at h
          rw [ct_dl_self, zero_add] at h'
          have hd : sg s1 * ct_dl e1 e1' (t 1).1 = sg s1 * ct_dl e1 e1' (t' 1).1 := by
            linarith
          have d1 := ct_dl_inj he1 (sg_cancel hd)
          refine hbase t ht t' ht' ?_ z1 z2
          intro i
          fin_cases i
          · exact d0
          · exact d1
          · exact d2
      · -- the class of `t 0` is determined
        refine ct_card_le_sq I W 1 2 G hI hW ?_
        intro t ht t' ht' d1 d2 z1 z2
        have h := ct_cls (h₁ t ht) (h₂ t ht)
        have h' := ct_cls (h₁ t' ht') (h₂ t' ht')
        rw [d1, d2] at h
        have hd : ct_dl e0 e0' (t 0).1 = ct_dl e0 e0' (t' 0).1 := by linarith
        have d0 := ct_dl_inj he0 hd
        refine hbase t ht t' ht' ?_ z1 z2
        intro i
        fin_cases i
        · exact d0
        · exact d1
        · exact d2
    · -- Case I, free member 1
      refine le_trans (ct_card_le_cube hPC I W 1 G hI hW ?_) (Nat.le_add_right _ _)
      intro t ht t' ht' hcl z1
      have hd := ct_rel_diff (h₁ t ht) (h₁ t' ht') (hcl 0) (hcl 1) (hcl 2)
      have hd' := ct_rel_diff (h₂ t ht) (h₂ t' ht') (hcl 0) (hcl 1) (hcl 2)
      obtain ⟨u0, u2⟩ := ct_core_two hd hd' hs2 (by linarith)
      exact ct_ext (Prod.ext (hcl 0) (by linarith)) (Prod.ext (hcl 1) z1)
        (Prod.ext (hcl 2) (by linarith))
  · -- Case I, free member 2
    refine le_trans (ct_card_le_cube hPC I W 2 G hI hW ?_) (Nat.le_add_right _ _)
    intro t ht t' ht' hcl z2
    have hd := ct_rel_diff (h₁ t ht) (h₁ t' ht') (hcl 0) (hcl 1) (hcl 2)
    have hd' := ct_rel_diff (h₂ t ht) (h₂ t' ht') (hcl 0) (hcl 1) (hcl 2)
    obtain ⟨u0, u1⟩ := ct_core_one hd hd' hs1 (by linarith)
    exact ct_ext (Prod.ext (hcl 0) (by linarith)) (Prod.ext (hcl 1) (by linarith))
      (Prod.ext (hcl 2) z2)

/- ## 4. The count of the tuples -/

/-- Sum over the patterns: if every element of `F` has a pattern, and the elements with one
pattern are at most `B`, then `|F| ≤ (number of patterns) · B`. -/
theorem ct_card_of_patterns {α P : Type} [Fintype P] (F : Finset α) (B : ℕ)
    (rel : P → α → Prop) (hex : ∀ t ∈ F, ∃ π, rel π t)
    (hB : ∀ π : P, ∀ G : Finset α, (∀ t ∈ G, t ∈ F ∧ rel π t) → G.card ≤ B) :
    F.card ≤ Fintype.card P * B := by
  classical
  have hsub : F ⊆ (univ : Finset P).biUnion (fun π => F.filter (fun t => rel π t)) := by
    intro t ht
    obtain ⟨π, hπ⟩ := hex t ht
    exact mem_biUnion.mpr ⟨π, mem_univ _, mem_filter.mpr ⟨ht, hπ⟩⟩
  calc F.card
      ≤ ((univ : Finset P).biUnion (fun π => F.filter (fun t => rel π t))).card :=
        card_le_card hsub
    _ ≤ ∑ _π : P, B := by
        refine card_biUnion_le.trans (sum_le_sum fun π _ => ?_)
        exact hB π _ (fun t ht => mem_filter.mp ht)
    _ = Fintype.card P * B := by
        rw [sum_const, card_univ, smul_eq_mul]

/-- The tuples of candidates that have a relation with `c₁` and a relation with `c₂`
(no hypothesis on `H₀`). -/
theorem ct_tuples_card (hPC : PatternCount) (I : Finset ℤ) (W : ℕ) (c₁ c₂ : ℤ × ℤ)
    (hp₁ : ∀ b, 0 ≤ pp b c₁) (hp₂ : ∀ b, 0 ≤ pp b c₂) (hdisj : Disjoint (pt c₁) (pt c₂))
    (F : Finset (Fin 3 → ℤ × ℤ)) (hI : ∀ t ∈ F, ∀ i, (t i).1 ∈ I)
    (hW : ∀ t ∈ F, ∀ i, 0 ≤ (t i).2 ∧ (t i).2 < (W : ℤ))
    (h₁ : ∀ t ∈ F, ∃ p : ct_Pat, ct_RelP p (t 0) (t 1) (t 2) c₁)
    (h₂ : ∀ t ∈ F, ∃ p : ct_Pat, ct_RelP p (t 0) (t 1) (t 2) c₂) :
    F.card ≤ 16384 * (I.card ^ 3 * W + I.card ^ 2 * W ^ 2) := by
  have hcard : Fintype.card (ct_Pat × ct_Pat) = 16384 := by
    have e : Fintype.card ct_Pat = 128 := by simp
    rw [Fintype.card_prod, e]
  rw [← hcard]
  refine ct_card_of_patterns F _
    (fun π t => ct_RelP π.1 (t 0) (t 1) (t 2) c₁ ∧ ct_RelP π.2 (t 0) (t 1) (t 2) c₂) ?_ ?_
  · intro t ht
    obtain ⟨p, hp⟩ := h₁ t ht
    obtain ⟨p', hp'⟩ := h₂ t ht
    exact ⟨(p, p'), hp, hp'⟩
  · intro π G hG
    obtain ⟨⟨⟨s1, s2, s3⟩, ⟨e0, e1, e2, e3⟩⟩, ⟨⟨s1', s2', s3'⟩, ⟨e0', e1', e2', e3'⟩⟩⟩ := π
    exact ct_fiber_card hPC I W c₁ c₂ hp₁ hp₂ hdisj s1 s2 s3 e0 e1 e2 e3
      s1' s2' s3' e0' e1' e2' e3' G
      (fun t ht => hI t (hG t ht).1) (fun t ht => hW t (hG t ht).1)
      (fun t ht => (hG t ht).2.1) (fun t ht => (hG t ht).2.2)

/- ## 5. The quadruples of `H₀` -/

/-- The points of a candidate with a class in `[1, 2N]` are not negative. -/
theorem ct_pp_nonneg (D : StageData) (hD : D.ClassRange) {c : ℤ × ℤ} (hc : c ∈ D.Cand)
    (b : Bool) : 0 ≤ pp b c := by
  obtain ⟨h1, h2, -⟩ := cand_bounds D hc
  have h3 := (hD _ h1).1
  unfold pp
  cases b
  · simp only [Bool.false_eq_true, if_false, add_zero]; exact h2
  · simp only [if_true]; omega

/-- A quadruple `T ∪ {c}` of `H₀`, `T = {a, b, e}`: a relation for the tuple `(a, b, e)` and
`c`, for every order of the members of `T`. -/
theorem ct_rel_of_mem (hRel : H0Relation) (D : StageData) (hD : D.ClassRange)
    {T : Finset (ℤ × ℤ)} {c : ℤ × ℤ} (h3 : T.card = 3) (hc : c ∉ T) (hR : insert c T ∈ D.H0)
    {a b e : ℤ × ℤ} (hT : T = {a, b, e}) (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) :
    ∃ p : ct_Pat, ct_RelP p a b e c := by
  have h4 : (insert c T).card = 4 := by rw [card_insert_of_notMem hc, h3]
  have ha : a ∈ insert c T := mem_insert_of_mem (by rw [hT]; simp)
  have hb : b ∈ insert c T := mem_insert_of_mem (by rw [hT]; simp)
  have he : e ∈ insert c T := mem_insert_of_mem (by rw [hT]; simp)
  obtain ⟨x, hx, hq⟩ := quad_srel_three hRel D hD hR h4 ha hb he hab hae hbe
  have hcx : c = x := by
    have hmem : c ∈ ({a, b, e, x} : Finset (ℤ × ℤ)) := by
      rw [← hx]; exact mem_insert_self _ _
    rw [hT] at hc
    simp only [mem_insert, mem_singleton] at hmem hc
    tauto
  rw [← hcx] at hq
  exact ct_RelP_of_SRel hq

/- ## 6. The target -/

/-- Module C5, Lemma C of STT_PROOF §10.2. -/
theorem h0CommonTriples_of : H0Relation → PatternCount → H0CommonTriples := by
  classical
  intro hRel hPC D hD c₁ hc₁ c₂ hc₂ hdisj
  set S := (D.Cand.powersetCard 3).filter (fun T => c₁ ∉ T ∧ c₂ ∉ T ∧
      insert c₁ T ∈ D.H0 ∧ insert c₂ T ∈ D.H0) with hS
  set F := (Fintype.piFinset fun _ : Fin 3 => D.Cand).filter (fun t =>
      ({t 0, t 1, t 2} : Finset (ℤ × ℤ)) ∈ S ∧
      (∃ p : ct_Pat, ct_RelP p (t 0) (t 1) (t 2) c₁) ∧
      ∃ p : ct_Pat, ct_RelP p (t 0) (t 1) (t 2) c₂) with hF
  have hFmem : ∀ t, t ∈ F ↔ (∀ i, t i ∈ D.Cand) ∧ ({t 0, t 1, t 2} : Finset (ℤ × ℤ)) ∈ S ∧
      (∃ p : ct_Pat, ct_RelP p (t 0) (t 1) (t 2) c₁) ∧
      ∃ p : ct_Pat, ct_RelP p (t 0) (t 1) (t 2) c₂ := by
    intro t
    rw [hF, mem_filter, Fintype.mem_piFinset]
  have hcard : F.card ≤ 16384 * (D.I.card ^ 3 * D.Wn + D.I.card ^ 2 * D.Wn ^ 2) :=
    ct_tuples_card hPC D.I D.Wn c₁ c₂ (ct_pp_nonneg D hD hc₁) (ct_pp_nonneg D hD hc₂) hdisj F
      (fun t ht i => (cand_bounds D (((hFmem t).mp ht).1 i)).1)
      (fun t ht i => (cand_bounds D (((hFmem t).mp ht).1 i)).2)
      (fun t ht => ((hFmem t).mp ht).2.2.1) (fun t ht => ((hFmem t).mp ht).2.2.2)
  have hfib : ∀ T ∈ S, 2 ≤ (F.filter (fun t => ({t 0, t 1, t 2} : Finset (ℤ × ℤ)) = T)).card := by
    intro T hTS
    have hTS' := hTS
    rw [hS, mem_filter, mem_powersetCard] at hTS'
    obtain ⟨⟨hsub, h3⟩, hn₁, hn₂, hR₁, hR₂⟩ := hTS'
    obtain ⟨a, b, e, hab, hae, hbe, hT⟩ := card_eq_three.mp h3
    have hT' : T = {b, a, e} := by
      rw [hT]; ext y; simp only [mem_insert, mem_singleton]; tauto
    have ha : a ∈ D.Cand := hsub (by rw [hT]; simp)
    have hb : b ∈ D.Cand := hsub (by rw [hT]; simp)
    have he : e ∈ D.Cand := hsub (by rw [hT]; simp)
    have ht1 : (![a, b, e] : Fin 3 → ℤ × ℤ) ∈ F := by
      refine (hFmem _).mpr ⟨?_, ?_, ?_, ?_⟩
      · intro i
        fin_cases i
        · exact ha
        · exact hb
        · exact he
      · show ({a, b, e} : Finset (ℤ × ℤ)) ∈ S
        rw [← hT]; exact hTS
      · exact ct_rel_of_mem hRel D hD h3 hn₁ hR₁ hT hab hae hbe
      · exact ct_rel_of_mem hRel D hD h3 hn₂ hR₂ hT hab hae hbe
    have ht2 : (![b, a, e] : Fin 3 → ℤ × ℤ) ∈ F := by
      refine (hFmem _).mpr ⟨?_, ?_, ?_, ?_⟩
      · intro i
        fin_cases i
        · exact hb
        · exact ha
        · exact he
      · show ({b, a, e} : Finset (ℤ × ℤ)) ∈ S
        rw [← hT']; exact hTS
      · exact ct_rel_of_mem hRel D hD h3 hn₁ hR₁ hT' hab.symm hbe hae
      · exact ct_rel_of_mem hRel D hD h3 hn₂ hR₂ hT' hab.symm hbe hae
    have hne : (![a, b, e] : Fin 3 → ℤ × ℤ) ≠ ![b, a, e] := by
      intro h
      exact hab (congrFun h 0)
    have hsub2 : ({![a, b, e], ![b, a, e]} : Finset (Fin 3 → ℤ × ℤ)) ⊆
        F.filter (fun t => ({t 0, t 1, t 2} : Finset (ℤ × ℤ)) = T) := by
      intro t ht
      rw [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact mem_filter.mpr ⟨ht1, hT.symm⟩
      · exact mem_filter.mpr ⟨ht2, hT'.symm⟩
    have h2 := card_le_card hsub2
    rw [Finset.card_pair hne] at h2
    exact h2
  have h2 := two_mul_card_le_of_fibers F S
    (fun t => ({t 0, t 1, t 2} : Finset (ℤ × ℤ))) (fun t ht => ((hFmem t).mp ht).2.1) hfib
  show S.card ≤ K_ct * (D.n ^ 3 * D.Wn + D.n ^ 2 * D.Wn ^ 2)
  unfold K_ct StageData.n
  generalize D.I.card ^ 3 * D.Wn + D.I.card ^ 2 * D.Wn ^ 2 = X at hcard ⊢
  omega

/-- Module C5, second item: Lemma C. -/
theorem h0CommonTriples : H0CommonTriples := h0CommonTriples_of h0Relation patternCount

end Erdos1194Log
