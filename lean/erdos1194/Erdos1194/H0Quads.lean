import Erdos1194.H0Structure

/-!
# Erdős 1194, upper side: modules C3 (quadruples) and C5 (first item); Lemma 3(e)

`h0Quads_of : H0Relation → PatternCount → H0Quads` and `h0QuadsClass_of : H0Quads → H0QuadsClass`.
The file has no `sorry`.

Encoding of a pattern.  A point of a candidate `c = (d, z)` is `pp b c` with `b : Bool`
(`false`: the base point `z`; `true`: the point `z + d`).

* `Pat4 = Bool × Bool × Bool × Bool` (16 patterns): the point index of the member in each of the
  four places of the relation `x₁ + x₄ = x₂ + x₃` (`PRel`).  The members are listed in the order
  of the places `x₁, x₂, x₃, x₄`.
* `SPat = Pat4 × Pat4` (256 patterns): a sign and a point index for each of four members that are
  listed in an arbitrary order (`SRel`: the signed sum of the four points is zero).  The signed
  form is invariant under every permutation of the members.

In a quadruple of `H₀` the four places of the relation of Lemma 3(c) belong to the four members,
one place each (`quad_relation`).  The member in each place is therefore not a part of the pattern.
-/

namespace Erdos1194Log

open Finset

/- ## 1. Points and patterns -/

/-- The point of the candidate `c` with index `b`: `false` gives `z`, `true` gives `z + d`. -/
def pp (b : Bool) (c : ℤ × ℤ) : ℤ := c.2 + if b then c.1 else 0

theorem mem_pt_iff_pp {c : ℤ × ℤ} {x : ℤ} : x ∈ pt c ↔ ∃ b : Bool, x = pp b c := by
  rw [mem_pt]
  constructor
  · rintro (h | h)
    · exact ⟨false, by simp [pp, h]⟩
    · exact ⟨true, by simp [pp, h]⟩
  · rintro ⟨b, rfl⟩
    cases b <;> simp [pp]

/-- Two candidates with the same class and the same base point have the same points. -/
theorem pp_congr (b : Bool) {c c' : ℤ × ℤ} (h1 : c.1 = c'.1) (h2 : c.2 = c'.2) :
    pp b c = pp b c' := by
  unfold pp
  rw [h1, h2]

/-- A point with a given index determines the base point, when the class is known. -/
theorem pp_cancel (b : Bool) {c c' : ℤ × ℤ} (h1 : c.1 = c'.1) (h : pp b c = pp b c') :
    c.2 = c'.2 := by
  unfold pp at h
  rw [h1] at h
  linarith

/-- The sign of a place: `true` is `+1`, `false` is `-1`. -/
def sg (b : Bool) : ℤ := if b then 1 else -1

theorem sg_ne_zero (b : Bool) : sg b ≠ 0 := by
  cases b <;> simp [sg]

/-- The point indices of the four places. -/
abbrev Pat4 : Type := Bool × Bool × Bool × Bool

/-- Signs and point indices of four members. -/
abbrev SPat : Type := Pat4 × Pat4

/-- The relation `x₁ + x₄ = x₂ + x₃`; the members `c, a, b, e` hold the places `x₁, x₂, x₃, x₄`. -/
def PRel (p : Pat4) (c a b e : ℤ × ℤ) : Prop :=
  pp p.1 c + pp p.2.2.2 e = pp p.2.1 a + pp p.2.2.1 b

/-- The signed relation between one point of each of four candidates. -/
def SRel (q : SPat) (c₁ c₂ c₃ c₄ : ℤ × ℤ) : Prop :=
  sg q.1.1 * pp q.2.1 c₁ + sg q.1.2.1 * pp q.2.2.1 c₂ + sg q.1.2.2.1 * pp q.2.2.2.1 c₃
    + sg q.1.2.2.2 * pp q.2.2.2.2 c₄ = 0

theorem SRel_of_PRel {p : Pat4} {c a b e : ℤ × ℤ} (h : PRel p c a b e) :
    ∃ q : SPat, SRel q c a b e := by
  refine ⟨((true, false, false, true), p), ?_⟩
  unfold PRel at h
  show sg true * pp p.1 c + sg false * pp p.2.1 a + sg false * pp p.2.2.1 b
    + sg true * pp p.2.2.2 e = 0
  simp only [sg, if_true, Bool.false_eq_true, if_false]
  linarith

/-- Exchange of the second and the third member. -/
theorem SRel_swap23 {c a b e : ℤ × ℤ} (h : ∃ q : SPat, SRel q c a b e) :
    ∃ q : SPat, SRel q c b a e := by
  obtain ⟨⟨⟨s1, s2, s3, s4⟩, ⟨e1, e2, e3, e4⟩⟩, h⟩ := h
  refine ⟨((s1, s3, s2, s4), (e1, e3, e2, e4)), ?_⟩
  have h' : sg s1 * pp e1 c + sg s2 * pp e2 a + sg s3 * pp e3 b + sg s4 * pp e4 e = 0 := h
  show sg s1 * pp e1 c + sg s3 * pp e3 b + sg s2 * pp e2 a + sg s4 * pp e4 e = 0
  linarith

/-- Exchange of the third and the fourth member. -/
theorem SRel_swap34 {c a b e : ℤ × ℤ} (h : ∃ q : SPat, SRel q c a b e) :
    ∃ q : SPat, SRel q c a e b := by
  obtain ⟨⟨⟨s1, s2, s3, s4⟩, ⟨e1, e2, e3, e4⟩⟩, h⟩ := h
  refine ⟨((s1, s2, s4, s3), (e1, e2, e4, e3)), ?_⟩
  have h' : sg s1 * pp e1 c + sg s2 * pp e2 a + sg s3 * pp e3 b + sg s4 * pp e4 e = 0 := h
  show sg s1 * pp e1 c + sg s2 * pp e2 a + sg s4 * pp e4 e + sg s3 * pp e3 b = 0
  linarith

/- ## 2. Candidates and members of `H₀` -/

/-- Class and base point of a candidate; the bound on the base point is in terms of `D.Wn`. -/
theorem cand_bounds (D : StageData) {c : ℤ × ℤ} (hc : c ∈ D.Cand) :
    c.1 ∈ D.I ∧ 0 ≤ c.2 ∧ c.2 < (D.Wn : ℤ) := by
  unfold StageData.Cand at hc
  rw [mem_product, mem_Ico] at hc
  refine ⟨hc.1, hc.2.1, ?_⟩
  unfold StageData.Wn
  rw [Int.toNat_of_nonneg (by omega)]
  exact hc.2.2

theorem H0_subset_Cand (D : StageData) {R : Finset (ℤ × ℤ)} (hR : R ∈ D.H0) : R ⊆ D.Cand := by
  unfold StageData.H0 at hR
  exact mem_powerset.mp (mem_filter.mp hR).1

/-- A class has at most `Wn` candidates. -/
theorem card_class_le (D : StageData) (f : ℤ) (P : ℤ × ℤ → Prop) [DecidablePred P] :
    (D.Cand.filter (fun c' => c'.1 = f ∧ P c')).card ≤ D.Wn := by
  have hsub : D.Cand.filter (fun c' => c'.1 = f ∧ P c') ⊆
      (Finset.Ico 0 D.W).image (fun z => (f, z)) := by
    intro c' hc'
    rw [mem_filter] at hc'
    have h := hc'.1
    unfold StageData.Cand at h
    rw [mem_product] at h
    exact mem_image.mpr ⟨c'.2, h.2, Prod.ext hc'.2.1.symm rfl⟩
  calc (D.Cand.filter (fun c' => c'.1 = f ∧ P c')).card
      ≤ ((Finset.Ico 0 D.W).image (fun z => (f, z))).card := card_le_card hsub
    _ ≤ (Finset.Ico 0 D.W).card := card_image_le
    _ = D.Wn := by rw [Int.card_Ico, sub_zero]; rfl

/-- In a quadruple of `H₀` the four places of the relation belong to the four members. -/
theorem quad_relation (hRel : H0Relation) (D : StageData) (hD : D.ClassRange)
    {R : Finset (ℤ × ℤ)} (hR : R ∈ D.H0) (h4 : R.card = 4) :
    ∃ c₁ c₂ c₃ c₄ : ℤ × ℤ, R = {c₁, c₂, c₃, c₄} ∧ ∃ p : Pat4, PRel p c₁ c₂ c₃ c₄ := by
  obtain ⟨hg1, x₁, hx₁, x₂, hx₂, x₃, hx₃, x₄, hx₄, hrel, -, hall⟩ := hRel D hD R hR (by omega)
  obtain ⟨c₁, hc₁, h₁⟩ := mem_pts.mp hx₁
  obtain ⟨c₂, hc₂, h₂⟩ := mem_pts.mp hx₂
  obtain ⟨c₃, hc₃, h₃⟩ := mem_pts.mp hx₃
  obtain ⟨c₄, hc₄, h₄⟩ := mem_pts.mp hx₄
  have h0 : (0 : ℤ) ∈ D.Phi0 := by
    unfold StageData.Phi0
    exact mem_union_right _ (mem_Icc.mpr ⟨by omega, by omega⟩)
  have key : ∀ c ∈ R, ∀ c' ∈ R, ∀ x, x ∈ pt c → x ∈ pt c' → c = c' := by
    intro c hc c' hc' x hx hx'
    by_contra hne
    exact hg1 c hc c' hc' hne x hx x hx' (by rw [sub_self]; exact h0)
  refine ⟨c₁, c₂, c₃, c₄, ?_, ?_⟩
  · apply Subset.antisymm
    · intro c hc
      obtain ⟨x, hx, h⟩ := hall c hc
      simp only [mem_insert, mem_singleton]
      rcases h with h | h | h | h
      · exact Or.inl (key c hc c₁ hc₁ x hx (h ▸ h₁))
      · exact Or.inr (Or.inl (key c hc c₂ hc₂ x hx (h ▸ h₂)))
      · exact Or.inr (Or.inr (Or.inl (key c hc c₃ hc₃ x hx (h ▸ h₃))))
      · exact Or.inr (Or.inr (Or.inr (key c hc c₄ hc₄ x hx (h ▸ h₄))))
    · intro c hc
      simp only [mem_insert, mem_singleton] at hc
      rcases hc with h | h | h | h <;> rw [h] <;> assumption
  · obtain ⟨b₁, e₁⟩ := mem_pt_iff_pp.mp h₁
    obtain ⟨b₂, e₂⟩ := mem_pt_iff_pp.mp h₂
    obtain ⟨b₃, e₃⟩ := mem_pt_iff_pp.mp h₃
    obtain ⟨b₄, e₄⟩ := mem_pt_iff_pp.mp h₄
    refine ⟨(b₁, b₂, b₃, b₄), ?_⟩
    show pp b₁ c₁ + pp b₄ c₄ = pp b₂ c₂ + pp b₃ c₃
    rw [← e₁, ← e₂, ← e₃, ← e₄]
    exact hrel

/-- A given member of a quadruple can be put in the first place (symmetry of the relation). -/
theorem quad_relation_at (hRel : H0Relation) (D : StageData) (hD : D.ClassRange)
    {R : Finset (ℤ × ℤ)} (hR : R ∈ D.H0) (h4 : R.card = 4) {c : ℤ × ℤ} (hc : c ∈ R) :
    ∃ a b e : ℤ × ℤ, R = {c, a, b, e} ∧ ∃ p : Pat4, PRel p c a b e := by
  obtain ⟨c₁, c₂, c₃, c₄, rfl, ⟨p1, p2, p3, p4⟩, hp⟩ := quad_relation hRel D hD hR h4
  have hp' : pp p1 c₁ + pp p4 c₄ = pp p2 c₂ + pp p3 c₃ := hp
  simp only [mem_insert, mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨c₂, c₃, c₄, rfl, (p1, p2, p3, p4), hp⟩
  · refine ⟨c₁, c₄, c₃, ?_, (p2, p1, p4, p3), ?_⟩
    · ext y; simp only [mem_insert, mem_singleton]; tauto
    · show pp p2 c + pp p3 c₃ = pp p1 c₁ + pp p4 c₄
      linarith
  · refine ⟨c₁, c₄, c₂, ?_, (p3, p1, p4, p2), ?_⟩
    · ext y; simp only [mem_insert, mem_singleton]; tauto
    · show pp p3 c + pp p2 c₂ = pp p1 c₁ + pp p4 c₄
      linarith
  · refine ⟨c₂, c₃, c₁, ?_, (p4, p2, p3, p1), ?_⟩
    · ext y; simp only [mem_insert, mem_singleton]; tauto
    · show pp p4 c + pp p1 c₁ = pp p2 c₂ + pp p3 c₃
      linarith

/-- Two given members of a quadruple can be listed first, with a signed relation. -/
theorem quad_srel_two (hRel : H0Relation) (D : StageData) (hD : D.ClassRange)
    {R : Finset (ℤ × ℤ)} (hR : R ∈ D.H0) (h4 : R.card = 4) {c c' : ℤ × ℤ} (hc : c ∈ R)
    (hc' : c' ∈ R) (hne : c ≠ c') :
    ∃ a b : ℤ × ℤ, R = {c, c', a, b} ∧ ∃ q : SPat, SRel q c c' a b := by
  obtain ⟨a, b, e, rfl, p, hp⟩ := quad_relation_at hRel D hD hR h4 hc
  have hs := SRel_of_PRel hp
  simp only [mem_insert, mem_singleton] at hc'
  rcases hc' with h | rfl | rfl | rfl
  · exact absurd h.symm hne
  · exact ⟨b, e, rfl, hs⟩
  · refine ⟨a, e, ?_, SRel_swap23 hs⟩
    ext y; simp only [mem_insert, mem_singleton]; tauto
  · refine ⟨a, b, ?_, SRel_swap23 (SRel_swap34 hs)⟩
    ext y; simp only [mem_insert, mem_singleton]; tauto

/-- Three given members of a quadruple can be listed first, with a signed relation. -/
theorem quad_srel_three (hRel : H0Relation) (D : StageData) (hD : D.ClassRange)
    {R : Finset (ℤ × ℤ)} (hR : R ∈ D.H0) (h4 : R.card = 4) {c c' c'' : ℤ × ℤ} (hc : c ∈ R)
    (hc' : c' ∈ R) (hc'' : c'' ∈ R) (hne : c ≠ c') (hne' : c ≠ c'') (hne'' : c' ≠ c'') :
    ∃ a : ℤ × ℤ, R = {c, c', c'', a} ∧ ∃ q : SPat, SRel q c c' c'' a := by
  obtain ⟨a, b, rfl, hs⟩ := quad_srel_two hRel D hD hR h4 hc hc' hne
  simp only [mem_insert, mem_singleton] at hc''
  rcases hc'' with h | h | rfl | rfl
  · exact absurd h.symm hne'
  · exact absurd h.symm hne''
  · exact ⟨b, rfl, hs⟩
  · refine ⟨a, ?_, SRel_swap34 hs⟩
    ext y; simp only [mem_insert, mem_singleton]; tauto

/- ## 3. The three counts of Lemma 3(e) -/

/-- Double counting: if every element of `Q` has at least two preimages in `F`, then
`2 |Q| ≤ |F|`. -/
theorem two_mul_card_le_of_fibers {α β : Type*} [DecidableEq β] (F : Finset α) (Q : Finset β)
    (g : α → β) (hmaps : ∀ t ∈ F, g t ∈ Q)
    (hfib : ∀ R ∈ Q, 2 ≤ (F.filter (fun t => g t = R)).card) : 2 * Q.card ≤ F.card := by
  have hsum := Finset.card_eq_sum_card_fiberwise (s := F) (t := Q) (f := g)
    (fun t ht => hmaps t (mem_coe.mp ht))
  have hle := Finset.card_nsmul_le_sum Q (fun R => (F.filter (fun t => g t = R)).card) 2 hfib
  rw [smul_eq_mul, ← hsum] at hle
  rw [mul_comm]
  exact hle

/-- The tuples `(a, b, e)` with `{c, a, b, e} ∈ H₀` and `c + e = a + b` (as points) are at most
`16 n³ W²`: the base point of `e` is determined by the pattern, the classes and `a`, `b`. -/
theorem quads_one_tuples (hPC : PatternCount) (D : StageData) (c : ℤ × ℤ)
    (F : Finset (Fin 3 → ℤ × ℤ)) (hF : ∀ t, t ∈ F ↔
      (∀ i, t i ∈ D.Cand) ∧ (({c, t 0, t 1, t 2} : Finset (ℤ × ℤ)) ∈ D.H0 ∧
        ({c, t 0, t 1, t 2} : Finset (ℤ × ℤ)).card = 4 ∧
        ∃ p : Pat4, PRel p c (t 0) (t 1) (t 2))) :
    F.card ≤ 16 * D.n ^ 3 * D.Wn ^ 2 := by
  classical
  have h := hPC 3 Pat4 D.I D.Wn {0, 1} F
    (fun t => if h : ∃ p : Pat4, PRel p c (t 0) (t 1) (t 2) then h.choose else default)
    (fun t ht i => (cand_bounds D (((hF t).mp ht).1 i)).1)
    (fun t ht i _ => (cand_bounds D (((hF t).mp ht).1 i)).2) ?_
  · have e1 : Fintype.card Pat4 = 16 := by simp
    have e2 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    rw [e1, e2] at h
    exact h
  · intro t ht t' ht' hpat hcl hfree
    have hp := ((hF t).mp ht).2.2.2
    have hp' := ((hF t').mp ht').2.2.2
    simp only [dif_pos hp, dif_pos hp'] at hpat
    have h1 := hp.choose_spec
    have h2 := hp'.choose_spec
    rw [← hpat] at h2
    generalize hp.choose = p at h1 h2
    unfold PRel at h1 h2
    have a0 := pp_congr p.2.1 (hcl 0) (hfree 0 (by simp))
    have a1 := pp_congr p.2.2.1 (hcl 1) (hfree 1 (by simp))
    have a2 : pp p.2.2.2 (t 2) = pp p.2.2.2 (t' 2) := by linarith
    have z2 := pp_cancel _ (hcl 2) a2
    funext i
    fin_cases i
    · exact Prod.ext (hcl 0) (hfree 0 (by simp))
    · exact Prod.ext (hcl 1) (hfree 1 (by simp))
    · exact Prod.ext (hcl 2) z2

/-- Every quadruple through `c` comes from at least two tuples (exchange of `a` and `b`). -/
theorem quads_one_fiber (hRel : H0Relation) (D : StageData) (hD : D.ClassRange) (c : ℤ × ℤ)
    (F : Finset (Fin 3 → ℤ × ℤ)) (hF : ∀ t, t ∈ F ↔
      (∀ i, t i ∈ D.Cand) ∧ (({c, t 0, t 1, t 2} : Finset (ℤ × ℤ)) ∈ D.H0 ∧
        ({c, t 0, t 1, t 2} : Finset (ℤ × ℤ)).card = 4 ∧
        ∃ p : Pat4, PRel p c (t 0) (t 1) (t 2))) :
    ∀ R ∈ D.H0.filter (fun R => c ∈ R ∧ R.card = 4),
      2 ≤ (F.filter (fun t => ({c, t 0, t 1, t 2} : Finset (ℤ × ℤ)) = R)).card := by
  classical
  intro R hR
  rw [mem_filter] at hR
  obtain ⟨hRH, hcR, h4⟩ := hR
  obtain ⟨a, b, e, rfl, ⟨p1, p2, p3, p4⟩, hp⟩ := quad_relation_at hRel D hD hRH h4 hcR
  have hRC := H0_subset_Cand D hRH
  have ha : a ∈ D.Cand := hRC (by simp)
  have hb : b ∈ D.Cand := hRC (by simp)
  have he : e ∈ D.Cand := hRC (by simp)
  have hab : a ≠ b := by
    rintro rfl
    have hsub : ({c, a, a, e} : Finset (ℤ × ℤ)) ⊆ {c, a, e} := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy ⊢
      tauto
    have h3 := card_le_card hsub
    have h3' := Finset.card_le_three (a := c) (b := a) (c := e)
    omega
  have hswap : ({c, b, a, e} : Finset (ℤ × ℤ)) = {c, a, b, e} := by
    ext y; simp only [mem_insert, mem_singleton]; tauto
  have hp' : pp p1 c + pp p4 e = pp p2 a + pp p3 b := hp
  have ht1 : (![a, b, e] : Fin 3 → ℤ × ℤ) ∈ F := by
    refine (hF _).mpr ⟨?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ha
      · exact hb
      · exact he
    · exact hRH
    · exact h4
    · exact ⟨(p1, p2, p3, p4), hp⟩
  have ht2 : (![b, a, e] : Fin 3 → ℤ × ℤ) ∈ F := by
    refine (hF _).mpr ⟨?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hb
      · exact ha
      · exact he
    · show ({c, b, a, e} : Finset (ℤ × ℤ)) ∈ D.H0
      rw [hswap]
      exact hRH
    · show ({c, b, a, e} : Finset (ℤ × ℤ)).card = 4
      rw [hswap]
      exact h4
    · refine ⟨(p1, p3, p2, p4), ?_⟩
      show pp p1 c + pp p4 e = pp p3 b + pp p2 a
      linarith
  have hne : (![a, b, e] : Fin 3 → ℤ × ℤ) ≠ ![b, a, e] := by
    intro h
    exact hab (congrFun h 0)
  have hsub : ({![a, b, e], ![b, a, e]} : Finset (Fin 3 → ℤ × ℤ)) ⊆
      F.filter (fun t => ({c, t 0, t 1, t 2} : Finset (ℤ × ℤ)) = {c, a, b, e}) := by
    intro t ht
    rw [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact mem_filter.mpr ⟨ht1, rfl⟩
    · exact mem_filter.mpr ⟨ht2, hswap⟩
  have h2 := card_le_card hsub
  rw [Finset.card_pair hne] at h2
  exact h2

/-- Quadruples through one candidate.  The tuples `(a, b, e)` with `{c, a, b, e} ∈ H₀` and
`c + e = a + b` (as points) are at most `16 n³ W²`; every quadruple comes from at least two of
them (exchange of `a` and `b`). -/
theorem quads_one (hRel : H0Relation) (hPC : PatternCount) (D : StageData) (hD : D.ClassRange)
    (c : ℤ × ℤ) :
    (D.H0.filter (fun R => c ∈ R ∧ R.card = 4)).card ≤ 8 * D.n ^ 3 * D.Wn ^ 2 := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin 3 → ℤ × ℤ), ∀ t, t ∈ F ↔
      (∀ i, t i ∈ D.Cand) ∧ (({c, t 0, t 1, t 2} : Finset (ℤ × ℤ)) ∈ D.H0 ∧
        ({c, t 0, t 1, t 2} : Finset (ℤ × ℤ)).card = 4 ∧
        ∃ p : Pat4, PRel p c (t 0) (t 1) (t 2)) :=
    ⟨(Fintype.piFinset fun _ => D.Cand).filter (fun t =>
      ({c, t 0, t 1, t 2} : Finset (ℤ × ℤ)) ∈ D.H0 ∧
        ({c, t 0, t 1, t 2} : Finset (ℤ × ℤ)).card = 4 ∧
        ∃ p : Pat4, PRel p c (t 0) (t 1) (t 2)), fun t => by
      rw [mem_filter, Fintype.mem_piFinset]⟩
  have hcard := quads_one_tuples hPC D c F hF
  have hmaps : ∀ t ∈ F, ({c, t 0, t 1, t 2} : Finset (ℤ × ℤ)) ∈
      D.H0.filter (fun R => c ∈ R ∧ R.card = 4) := by
    intro t ht
    obtain ⟨-, h1, h2, -⟩ := (hF t).mp ht
    exact mem_filter.mpr ⟨h1, mem_insert_self _ _, h2⟩
  have h2 := two_mul_card_le_of_fibers F (D.H0.filter (fun R => c ∈ R ∧ R.card = 4))
    (fun t => ({c, t 0, t 1, t 2} : Finset (ℤ × ℤ))) hmaps
    (quads_one_fiber hRel D hD c F hF)
  have e : 16 * D.n ^ 3 * D.Wn ^ 2 = 2 * (8 * D.n ^ 3 * D.Wn ^ 2) := by ring
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos 1)
  rw [← e]
  exact le_trans h2 hcard

/-- Cancellation of a sign. -/
theorem sg_cancel {s : Bool} {x y : ℤ} (h : sg s * x = sg s * y) : x = y :=
  mul_left_cancel₀ (sg_ne_zero s) h

/-- Quadruples through two candidates: the third member is free, the fourth is determined by its
class and the pattern. -/
theorem quads_two (hRel : H0Relation) (hPC : PatternCount) (D : StageData) (hD : D.ClassRange)
    (c c' : ℤ × ℤ) (hne : c ≠ c') :
    (D.H0.filter (fun R => c ∈ R ∧ c' ∈ R ∧ R.card = 4)).card ≤ K_quad * D.n ^ 2 * D.Wn := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin 2 → ℤ × ℤ), ∀ t, t ∈ F ↔
      (∀ i, t i ∈ D.Cand) ∧ (({c, c', t 0, t 1} : Finset (ℤ × ℤ)) ∈ D.H0 ∧
        ({c, c', t 0, t 1} : Finset (ℤ × ℤ)).card = 4 ∧
        ∃ q : SPat, SRel q c c' (t 0) (t 1)) :=
    ⟨(Fintype.piFinset fun _ => D.Cand).filter (fun t =>
      ({c, c', t 0, t 1} : Finset (ℤ × ℤ)) ∈ D.H0 ∧
        ({c, c', t 0, t 1} : Finset (ℤ × ℤ)).card = 4 ∧
        ∃ q : SPat, SRel q c c' (t 0) (t 1)), fun t => by
      rw [mem_filter, Fintype.mem_piFinset]⟩
  have hcard : F.card ≤ 256 * D.n ^ 2 * D.Wn := by
    have h := hPC 2 SPat D.I D.Wn {0} F
      (fun t => if h : ∃ q : SPat, SRel q c c' (t 0) (t 1) then h.choose else default)
      (fun t ht i => (cand_bounds D (((hF t).mp ht).1 i)).1)
      (fun t ht i _ => (cand_bounds D (((hF t).mp ht).1 i)).2) ?_
    · have e1 : Fintype.card SPat = 256 := by simp
      have e2 : ({0} : Finset (Fin 2)).card = 1 := by decide
      rw [e1, e2, pow_one] at h
      exact h
    · intro t ht t' ht' hpat hcl hfree
      have hp := ((hF t).mp ht).2.2.2
      have hp' := ((hF t').mp ht').2.2.2
      simp only [dif_pos hp, dif_pos hp'] at hpat
      have h1 := hp.choose_spec
      have h2 := hp'.choose_spec
      rw [← hpat] at h2
      generalize hp.choose = q at h1 h2
      unfold SRel at h1 h2
      have a0 := pp_congr q.2.2.2.1 (hcl 0) (hfree 0 (by simp))
      have a1 : sg q.1.2.2.2 * pp q.2.2.2.2 (t 1) = sg q.1.2.2.2 * pp q.2.2.2.2 (t' 1) := by
        rw [a0] at h1
        linarith
      have z1 := pp_cancel _ (hcl 1) (sg_cancel a1)
      funext i
      fin_cases i
      · exact Prod.ext (hcl 0) (hfree 0 (by simp))
      · exact Prod.ext (hcl 1) z1
  have hsub : D.H0.filter (fun R => c ∈ R ∧ c' ∈ R ∧ R.card = 4) ⊆
      F.image (fun t => ({c, c', t 0, t 1} : Finset (ℤ × ℤ))) := by
    intro R hR
    rw [mem_filter] at hR
    obtain ⟨hRH, hcR, hc'R, h4⟩ := hR
    obtain ⟨a, b, rfl, hq⟩ := quad_srel_two hRel D hD hRH h4 hcR hc'R hne
    have hRC := H0_subset_Cand D hRH
    have ha : a ∈ D.Cand := hRC (by simp)
    have hb : b ∈ D.Cand := hRC (by simp)
    refine mem_image.mpr ⟨![a, b], (hF _).mpr ⟨?_, hRH, h4, hq⟩, rfl⟩
    intro i
    fin_cases i
    · exact ha
    · exact hb
  have h1 := le_trans (card_le_card hsub) (le_trans card_image_le hcard)
  have h2 : 256 * D.n ^ 2 * D.Wn ≤ K_quad * D.n ^ 2 * D.Wn := by
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    unfold K_quad
    norm_num
  exact le_trans h1 h2

/-- Quadruples through three candidates: the fourth member is determined by its class and the
pattern. -/
theorem quads_three (hRel : H0Relation) (hPC : PatternCount) (D : StageData)
    (hD : D.ClassRange) (c c' c'' : ℤ × ℤ) (hne : c ≠ c') (hne' : c ≠ c'') (hne'' : c' ≠ c'') :
    (D.H0.filter (fun R => c ∈ R ∧ c' ∈ R ∧ c'' ∈ R ∧ R.card = 4)).card ≤ K_quad * D.n := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin 1 → ℤ × ℤ), ∀ t, t ∈ F ↔
      (∀ i, t i ∈ D.Cand) ∧ (({c, c', c'', t 0} : Finset (ℤ × ℤ)) ∈ D.H0 ∧
        ({c, c', c'', t 0} : Finset (ℤ × ℤ)).card = 4 ∧
        ∃ q : SPat, SRel q c c' c'' (t 0)) :=
    ⟨(Fintype.piFinset fun _ => D.Cand).filter (fun t =>
      ({c, c', c'', t 0} : Finset (ℤ × ℤ)) ∈ D.H0 ∧
        ({c, c', c'', t 0} : Finset (ℤ × ℤ)).card = 4 ∧
        ∃ q : SPat, SRel q c c' c'' (t 0)), fun t => by
      rw [mem_filter, Fintype.mem_piFinset]⟩
  have hcard : F.card ≤ 256 * D.n := by
    have h := hPC 1 SPat D.I D.Wn ∅ F
      (fun t => if h : ∃ q : SPat, SRel q c c' c'' (t 0) then h.choose else default)
      (fun t ht i => (cand_bounds D (((hF t).mp ht).1 i)).1)
      (fun t ht i _ => (cand_bounds D (((hF t).mp ht).1 i)).2) ?_
    · have e1 : Fintype.card SPat = 256 := by simp
      rw [e1, Finset.card_empty, pow_zero, pow_one, mul_one] at h
      exact h
    · intro t ht t' ht' hpat hcl _
      have hp := ((hF t).mp ht).2.2.2
      have hp' := ((hF t').mp ht').2.2.2
      simp only [dif_pos hp, dif_pos hp'] at hpat
      have h1 := hp.choose_spec
      have h2 := hp'.choose_spec
      rw [← hpat] at h2
      generalize hp.choose = q at h1 h2
      unfold SRel at h1 h2
      have a1 : sg q.1.2.2.2 * pp q.2.2.2.2 (t 0) = sg q.1.2.2.2 * pp q.2.2.2.2 (t' 0) := by
        linarith
      have z1 := pp_cancel _ (hcl 0) (sg_cancel a1)
      funext i
      fin_cases i
      exact Prod.ext (hcl 0) z1
  have hsub : D.H0.filter (fun R => c ∈ R ∧ c' ∈ R ∧ c'' ∈ R ∧ R.card = 4) ⊆
      F.image (fun t => ({c, c', c'', t 0} : Finset (ℤ × ℤ))) := by
    intro R hR
    rw [mem_filter] at hR
    obtain ⟨hRH, hcR, hc'R, hc''R, h4⟩ := hR
    obtain ⟨a, rfl, hq⟩ := quad_srel_three hRel D hD hRH h4 hcR hc'R hc''R hne hne' hne''
    have hRC := H0_subset_Cand D hRH
    have ha : a ∈ D.Cand := hRC (by simp)
    refine mem_image.mpr ⟨![a], (hF _).mpr ⟨?_, hRH, h4, hq⟩, rfl⟩
    intro i
    fin_cases i
    exact ha
  have h1 := le_trans (card_le_card hsub) (le_trans card_image_le hcard)
  have h2 : 256 * D.n ≤ K_quad * D.n := by
    apply Nat.mul_le_mul_right
    unfold K_quad
    norm_num
  exact le_trans h1 h2

/- ## 4. The targets -/

/-- Module C3, Lemma 3(e). -/
theorem h0Quads_of : H0Relation → PatternCount → H0Quads := by
  intro hRel hPC D hD
  refine ⟨?_, ?_, ?_⟩
  · intro c _
    exact quads_one hRel hPC D hD c
  · intro c _ c' _ hne
    exact quads_two hRel hPC D hD c c' hne
  · intro c _ c' _ c'' _ hne hne' hne''
    exact quads_three hRel hPC D hD c c' c'' hne hne' hne''

/-- Module C5, first item: sum of the two-candidate bound over the candidates of the class `f`. -/
theorem h0QuadsClass_of : H0Quads → H0QuadsClass := by
  intro hQ D hD c hc f
  obtain ⟨-, h2, -⟩ := hQ D hD
  have hS := card_class_le D f (fun c' => c' ≠ c)
  refine le_trans (card_le_card (t := (D.Cand.filter (fun c' => c'.1 = f ∧ c' ≠ c)).biUnion
    (fun c' => D.H0.filter (fun R => c ∈ R ∧ c' ∈ R ∧ R.card = 4))) ?_) ?_
  · intro R hR
    rw [mem_filter] at hR
    obtain ⟨hRH, hcR, h4, c', hc'R, hne, hf⟩ := hR
    exact mem_biUnion.mpr ⟨c', mem_filter.mpr ⟨H0_subset_Cand D hRH hc'R, hf, hne⟩,
      mem_filter.mpr ⟨hRH, hcR, hc'R, h4⟩⟩
  · calc ((D.Cand.filter (fun c' => c'.1 = f ∧ c' ≠ c)).biUnion
          (fun c' => D.H0.filter (fun R => c ∈ R ∧ c' ∈ R ∧ R.card = 4))).card
        ≤ ∑ c' ∈ D.Cand.filter (fun c' => c'.1 = f ∧ c' ≠ c),
            (D.H0.filter (fun R => c ∈ R ∧ c' ∈ R ∧ R.card = 4)).card := card_biUnion_le
      _ ≤ ∑ _c' ∈ D.Cand.filter (fun c' => c'.1 = f ∧ c' ≠ c), K_quad * D.n ^ 2 * D.Wn :=
          Finset.sum_le_sum (fun c' hc' =>
            h2 c hc c' (mem_filter.mp hc').1 (mem_filter.mp hc').2.2.symm)
      _ = (D.Cand.filter (fun c' => c'.1 = f ∧ c' ≠ c)).card * (K_quad * D.n ^ 2 * D.Wn) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ D.Wn * (K_quad * D.n ^ 2 * D.Wn) := Nat.mul_le_mul_right _ hS
      _ = K_quad * D.n ^ 2 * D.Wn ^ 2 := by ring

end Erdos1194Log
