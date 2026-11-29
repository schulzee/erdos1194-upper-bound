import Erdos1194.H0Structure

/-!
# Erdős 1194, upper side: module C3, Lemma 3(d): triples of `H₀` (complete proof, no `sorry`)

## The pattern encoding (also for the quadruples and for Lemma 5)

* `pval c b` is the point of the candidate `c` with the index `b : Bool`
  (`false`: the base point `c.2`; `true`: the point `c.2 + c.1`).
* A tuple of `m` candidates is a function `q : Fin m → ℤ × ℤ`.
* A place is `p : Fin m × Bool` (member index, point index); `patVal q p` is its point.
* A pattern is `π : Pattern m = Fin 4 → Fin m × Bool`: the place that stands in each of the four
  positions of the relation `x₀ + x₃ = x₁ + x₂`.  `Fintype.card (Pattern m) = (m * 2) ^ 4`
  (`1296` for `m = 3`, `4096` for `m = 4`).
* `Realizes q π`: the four points of `π` satisfy the relation, and the relation is not trivial.

`exists_pattern` gives a pattern for every set of candidates that satisfies (g1) and carries a
relation in the form of `H0Relation`; every member has a position.

## The count

For `c ≠ c'` the map `R = {c, c', (f, w)} ↦ (π, f)` is injective on the triples of `H₀` through
`c`, `c'`: the base point `w` is determined (`third_unique_core`, the argument `κ ≠ 0` of the
paper).  The count through one candidate is the sum over the second candidate.

The proof uses `H0Relation` only.  The hypotheses `H0Pairs` and `PatternCount` of the frozen
implication are not used: (g1) for the pair `{c, c'}` comes from the first item of `H0Relation`.
-/

namespace Erdos1194Log

open Finset

/- ## 1. The pattern encoding -/

/-- The point of the candidate `c` with index `b`: `false ↦ c.2`, `true ↦ c.2 + c.1`. -/
def pval (c : ℤ × ℤ) (b : Bool) : ℤ := c.2 + (if b then c.1 else 0)

theorem pval_false (c : ℤ × ℤ) : pval c false = c.2 := by simp [pval]

theorem pval_true (c : ℤ × ℤ) : pval c true = c.2 + c.1 := by simp [pval]

theorem pval_mem_pt (c : ℤ × ℤ) (b : Bool) : pval c b ∈ pt c := by
  rw [mem_pt]
  cases b
  · exact Or.inl (pval_false c)
  · exact Or.inr (pval_true c)

theorem exists_pval_of_mem_pt {c : ℤ × ℤ} {x : ℤ} (h : x ∈ pt c) : ∃ b, x = pval c b := by
  rcases mem_pt.mp h with h | h
  · exact ⟨false, by rw [pval_false, h]⟩
  · exact ⟨true, by rw [pval_true, h]⟩

/-- A pattern for a tuple of `m` candidates: the place (member, point index) in each of the four
positions of the relation `x₀ + x₃ = x₁ + x₂`. -/
abbrev Pattern (m : ℕ) : Type := Fin 4 → Fin m × Bool

theorem card_pattern (m : ℕ) : Fintype.card (Pattern m) = (m * 2) ^ 4 := by
  simp [Pattern]

/-- The point at the place `p` of the tuple `q`. -/
def patVal {m : ℕ} (q : Fin m → ℤ × ℤ) (p : Fin m × Bool) : ℤ := pval (q p.1) p.2

theorem patVal_mem_pt {m : ℕ} (q : Fin m → ℤ × ℤ) (p : Fin m × Bool) :
    patVal q p ∈ pt (q p.1) := pval_mem_pt _ _

/-- The points of the pattern `π` in the tuple `q` satisfy `x₀ + x₃ = x₁ + x₂`, and this relation
is not trivial. -/
def Realizes {m : ℕ} (q : Fin m → ℤ × ℤ) (π : Pattern m) : Prop :=
  patVal q (π 0) + patVal q (π 3) = patVal q (π 1) + patVal q (π 2) ∧
  ¬ ((patVal q (π 0) = patVal q (π 1) ∧ patVal q (π 2) = patVal q (π 3)) ∨
     (patVal q (π 0) = patVal q (π 2) ∧ patVal q (π 1) = patVal q (π 3)))

/-- A point of a set of candidates that the tuple `q` enumerates stands at a place of `q`. -/
theorem exists_place_of_mem_pts {m : ℕ} (q : Fin m → ℤ × ℤ) {R : Finset (ℤ × ℤ)}
    (hR : ∀ a ∈ R, ∃ j, a = q j) {x : ℤ} (hx : x ∈ pts R) :
    ∃ p : Fin m × Bool, x = patVal q p ∧ q p.1 ∈ R := by
  obtain ⟨a, ha, hxa⟩ := mem_pts.mp hx
  obtain ⟨j, hj⟩ := hR a ha
  obtain ⟨b, hb⟩ := exists_pval_of_mem_pt hxa
  refine ⟨(j, b), ?_, ?_⟩
  · rw [hb, hj]; rfl
  · rw [← hj]; exact ha

/-- A set `R` of candidates with (g1) (`0 ∈ Φ`) that the injective tuple `q` enumerates, with a
relation in the form of `H0Relation`: there is a pattern that `q` realizes, and every member of
`R` has a position in it. -/
theorem exists_pattern {m : ℕ} {Φ : Finset ℤ} (h0 : (0 : ℤ) ∈ Φ) (q : Fin m → ℤ × ℤ)
    (hq : Function.Injective q) {R : Finset (ℤ × ℤ)} (hRq : ∀ a ∈ R, ∃ j, a = q j)
    (hG : G1 Φ R)
    (hrel : ∃ x₁ ∈ pts R, ∃ x₂ ∈ pts R, ∃ x₃ ∈ pts R, ∃ x₄ ∈ pts R, x₁ + x₄ = x₂ + x₃ ∧
      ¬ ((x₁ = x₂ ∧ x₃ = x₄) ∨ (x₁ = x₃ ∧ x₂ = x₄)) ∧
      ∀ c ∈ R, ∃ x ∈ pt c, x = x₁ ∨ x = x₂ ∨ x = x₃ ∨ x = x₄) :
    ∃ π : Pattern m, Realizes q π ∧ ∀ j, q j ∈ R → ∃ i, (π i).1 = j := by
  obtain ⟨x₁, h1, x₂, h2, x₃, h3, x₄, h4, hsum, hnt, hmem⟩ := hrel
  obtain ⟨p1, e1, m1⟩ := exists_place_of_mem_pts q hRq h1
  obtain ⟨p2, e2, m2⟩ := exists_place_of_mem_pts q hRq h2
  obtain ⟨p3, e3, m3⟩ := exists_place_of_mem_pts q hRq h3
  obtain ⟨p4, e4, m4⟩ := exists_place_of_mem_pts q hRq h4
  rw [e1, e2, e3, e4] at hsum hnt
  refine ⟨![p1, p2, p3, p4], ⟨hsum, hnt⟩, ?_⟩
  intro j hj
  have key : ∀ p : Fin m × Bool, q p.1 ∈ R → patVal q p ∈ pt (q j) → p.1 = j := by
    intro p hp hx
    by_contra hne
    exact hG (q p.1) hp (q j) hj (fun h => hne (hq h)) _ (patVal_mem_pt q p) _ hx
      (by rw [sub_self]; exact h0)
  obtain ⟨x, hx, hor⟩ := hmem (q j) hj
  rcases hor with h | h | h | h
  · exact ⟨0, key p1 m1 (by rw [← e1, ← h]; exact hx)⟩
  · exact ⟨1, key p2 m2 (by rw [← e2, ← h]; exact hx)⟩
  · exact ⟨2, key p3 m3 (by rw [← e3, ← h]; exact hx)⟩
  · exact ⟨3, key p4 m4 (by rw [← e4, ← h]; exact hx)⟩

/- ## 2. The base point of the third member is determined -/

/-- The arithmetic core of Lemma 3(d).  Two relations with the same pattern: every position holds
an "old" point (a point of the set `O`, the same in the two relations; `k` is false) or a point of
the new candidate (`w` or `w + f` in the first relation, `w₂` or `w₂ + f` in the second).  No
difference of two old points is `±f`.  If the new candidate has a position and the first relation
is not trivial, then `w = w₂`. -/
theorem third_unique_core {f w w₂ : ℤ} (hf : f ≠ 0) {O : Finset ℤ}
    (hO : ∀ P ∈ O, ∀ Q ∈ O, P - Q ≠ f ∧ P - Q ≠ -f)
    {x1 x2 x3 x4 y1 y2 y3 y4 : ℤ} {k1 k2 k3 k4 : Prop}
    (h1 : (x1 ∈ O ∧ y1 = x1 ∧ ¬ k1) ∨ (x1 = w ∧ y1 = w₂) ∨ (x1 = w + f ∧ y1 = w₂ + f))
    (h2 : (x2 ∈ O ∧ y2 = x2 ∧ ¬ k2) ∨ (x2 = w ∧ y2 = w₂) ∨ (x2 = w + f ∧ y2 = w₂ + f))
    (h3 : (x3 ∈ O ∧ y3 = x3 ∧ ¬ k3) ∨ (x3 = w ∧ y3 = w₂) ∨ (x3 = w + f ∧ y3 = w₂ + f))
    (h4 : (x4 ∈ O ∧ y4 = x4 ∧ ¬ k4) ∨ (x4 = w ∧ y4 = w₂) ∨ (x4 = w + f ∧ y4 = w₂ + f))
    (hT : k1 ∨ k2 ∨ k3 ∨ k4)
    (hx : x1 + x4 = x2 + x3) (hy : y1 + y4 = y2 + y3)
    (hnt : ¬ ((x1 = x2 ∧ x3 = x4) ∨ (x1 = x3 ∧ x2 = x4))) : w = w₂ := by
  rcases h1 with ⟨o1, e1, n1⟩ | t1 <;> rcases h2 with ⟨o2, e2, n2⟩ | t2 <;>
    rcases h3 with ⟨o3, e3, n3⟩ | t3 <;> rcases h4 with ⟨o4, e4, n4⟩ | t4 <;>
  first
  | (clear hT; omega)
  | (have hh := hO _ o1 _ o2; clear hT; omega)
  | (have hh := hO _ o1 _ o3; clear hT; omega)
  | (have hh := hO _ o2 _ o4; clear hT; omega)
  | (have hh := hO _ o3 _ o4; clear hT; omega)
  | (rcases hT with h | h | h | h <;> contradiction)

/-- No difference of two points of `c`, `c'` is `±f`, if `{c, c'}` satisfies (g1) for a set
`Φ ⊇ [-2N, 2N]` and `f` is a third class in `[1, 2N]`. -/
theorem old_diff_ne {Φ : Finset ℤ} {N : ℤ} (hΦ : ∀ x : ℤ, -(2 * N) ≤ x → x ≤ 2 * N → x ∈ Φ)
    {c c' : ℤ × ℤ} {f : ℤ} (hG : ∀ x ∈ pt c, ∀ x' ∈ pt c', x - x' ∉ Φ)
    (hf1 : 1 ≤ f) (hf2 : f ≤ 2 * N) (hc : 1 ≤ c.1) (hc' : 1 ≤ c'.1)
    (hfc : f ≠ c.1) (hfc' : f ≠ c'.1) :
    ∀ P ∈ pt c ∪ pt c', ∀ Q ∈ pt c ∪ pt c', P - Q ≠ f ∧ P - Q ≠ -f := by
  intro P hP Q hQ
  rcases mem_union.mp hP with hP | hP <;> rcases mem_union.mp hQ with hQ | hQ
  · rw [mem_pt] at hP hQ; omega
  · have h := hG P hP Q hQ
    constructor <;> intro e <;> exact h (hΦ _ (by omega) (by omega))
  · have h := hG Q hQ P hP
    constructor <;> intro e <;> exact h (hΦ _ (by omega) (by omega))
  · rw [mem_pt] at hP hQ; omega

/-- The tuple `(c, c', c'')`. -/
def tri (c c' c'' : ℤ × ℤ) : Fin 3 → ℤ × ℤ := ![c, c', c'']

/-- A place of the tuple `(c, c', (f, w))` holds a point of `c` or `c'` (independent of `w`), or
the point `w` or `w + f` of the third member. -/
theorem tri_place_alt (c c' : ℤ × ℤ) (f w w₂ : ℤ) (p : Fin 3 × Bool) :
    (patVal (tri c c' (f, w)) p ∈ pt c ∪ pt c' ∧
        patVal (tri c c' (f, w₂)) p = patVal (tri c c' (f, w)) p ∧ ¬ p.1 = 2) ∨
      (patVal (tri c c' (f, w)) p = w ∧ patVal (tri c c' (f, w₂)) p = w₂) ∨
      (patVal (tri c c' (f, w)) p = w + f ∧ patVal (tri c c' (f, w₂)) p = w₂ + f) := by
  obtain ⟨j, b⟩ := p
  fin_cases j
  · exact Or.inl ⟨mem_union_left _ (pval_mem_pt c b), rfl, (show (0 : Fin 3) ≠ 2 by decide)⟩
  · exact Or.inl ⟨mem_union_right _ (pval_mem_pt c' b), rfl, (show (1 : Fin 3) ≠ 2 by decide)⟩
  · right
    cases b
    · exact Or.inl ⟨pval_false _, pval_false _⟩
    · exact Or.inr ⟨pval_true _, pval_true _⟩

/- ## 3. The counts -/

theorem card_Cand (D : StageData) : D.Cand.card = D.n * D.Wn := by
  unfold StageData.Cand StageData.n StageData.Wn
  rw [card_product, Int.card_Ico, sub_zero]

/-- Lemma 3(d), second count: the triples of `H₀` through two candidates. -/
theorem h0Triples_two (hRel : H0Relation) (D : StageData) (hCR : D.ClassRange)
    {c c' : ℤ × ℤ} (hc : c ∈ D.Cand) (hc' : c' ∈ D.Cand) (hne : c ≠ c') :
    (D.H0.filter (fun R => c ∈ R ∧ c' ∈ R ∧ R.card = 3)).card ≤ K_tri * D.n := by
  classical
  have hΦ : ∀ x : ℤ, -(2 * (D.N : ℤ)) ≤ x → x ≤ 2 * D.N → x ∈ D.Phi0 := by
    intro x h1 h2
    unfold StageData.Phi0
    exact mem_union_right _ (mem_Icc.mpr ⟨h1, h2⟩)
  have hcI : ∀ a ∈ D.Cand, a.1 ∈ D.I := by
    intro a ha
    unfold StageData.Cand at ha
    exact (mem_product.mp ha).1
  have hex : ∀ R ∈ D.H0.filter (fun R => c ∈ R ∧ c' ∈ R ∧ R.card = 3),
      ∃ p : Pattern 3 × ℤ, p.2 ∈ D.I ∧ ∃ w : ℤ, R = {c, c', (p.2, w)} ∧
        Realizes (tri c c' (p.2, w)) p.1 ∧ (∃ i, (p.1 i).1 = 2) ∧ p.2 ≠ c.1 ∧ p.2 ≠ c'.1 ∧
        ∀ x ∈ pt c, ∀ x' ∈ pt c', x - x' ∉ D.Phi0 := by
    intro R hR
    rw [mem_filter] at hR
    obtain ⟨hRH, hcR, hc'R, hcard⟩ := hR
    have hRH' := hRH
    unfold StageData.H0 at hRH'
    rw [mem_filter, mem_powerset] at hRH'
    obtain ⟨hsub, ⟨hDC, -⟩, -⟩ := hRH'
    obtain ⟨hG, hrel⟩ := hRel D hCR R hRH (by omega)
    have h1 : ((R.erase c).erase c').card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hc'R⟩), card_erase_of_mem hcR, hcard]
    obtain ⟨c'', hc''⟩ := card_eq_one.mp h1
    have hc''m : c'' ∈ (R.erase c).erase c' := by rw [hc'']; exact mem_singleton_self _
    rw [mem_erase, mem_erase] at hc''m
    obtain ⟨hn', hn, hc''R⟩ := hc''m
    have hReq : R = {c, c', c''} := by
      ext a
      simp only [mem_insert, mem_singleton]
      constructor
      · intro ha
        by_cases h1 : a = c
        · exact Or.inl h1
        by_cases h2 : a = c'
        · exact Or.inr (Or.inl h2)
        have h3 : a ∈ (R.erase c).erase c' := mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, ha⟩⟩
        rw [hc''] at h3
        exact Or.inr (Or.inr (mem_singleton.mp h3))
      · intro ha
        rcases ha with h | h | h <;> rw [h] <;> assumption
    obtain ⟨f, w⟩ := c''
    have hq : Function.Injective (tri c c' (f, w)) := by
      intro i j h
      fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact absurd h hne
      | exact absurd h.symm hne
      | exact absurd h hn
      | exact absurd h.symm hn
      | exact absurd h hn'
      | exact absurd h.symm hn'
    have hRq : ∀ a ∈ R, ∃ j, a = tri c c' (f, w) j := by
      intro a ha
      rw [hReq] at ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    obtain ⟨π, hπ, hall⟩ :=
      exists_pattern (hΦ 0 (by omega) (by omega)) (tri c c' (f, w)) hq hRq hG hrel
    refine ⟨(π, f), hcI _ (hsub hc''R), w, hReq, hπ, hall 2 hc''R, ?_, ?_, ?_⟩
    · intro h
      exact hn (hDC _ hc''R _ hcR h)
    · intro h
      exact hn' (hDC _ hc''R _ hc'R h)
    · intro x hx x' hx'
      exact hG c hcR c' hc'R hne x hx x' hx'
  choose! g hg using hex
  have hcardT : ((univ : Finset (Pattern 3)) ×ˢ D.I).card = K_tri * D.n := by
    rw [card_product, card_univ, card_pattern]
    rfl
  rw [← hcardT]
  apply card_le_card_of_injOn g
  · intro R hR
    exact mem_product.mpr ⟨mem_univ _, (hg R (mem_coe.mp hR)).1⟩
  · intro R hR R' hR' hgg
    obtain ⟨hfI, w, hReq, hπ, ⟨i, hi⟩, hfc, hfc', hG⟩ := hg R (mem_coe.mp hR)
    obtain ⟨-, w', hReq', hπ', -, -, -, -⟩ := hg R' (mem_coe.mp hR')
    rw [← hgg] at hReq' hπ'
    have hf := hCR _ hfI
    have hcc := hCR _ (hcI c hc)
    have hcc' := hCR _ (hcI c' hc')
    have hO := old_diff_ne hΦ hG hf.1 hf.2 hcc.1 hcc'.1 hfc hfc'
    have hT : ((g R).1 0).1 = 2 ∨ ((g R).1 1).1 = 2 ∨ ((g R).1 2).1 = 2 ∨ ((g R).1 3).1 = 2 := by
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr (Or.inl hi))
      · exact Or.inr (Or.inr (Or.inr hi))
    have hw : w = w' :=
      third_unique_core (by omega) hO
        (tri_place_alt c c' (g R).2 w w' ((g R).1 0))
        (tri_place_alt c c' (g R).2 w w' ((g R).1 1))
        (tri_place_alt c c' (g R).2 w w' ((g R).1 2))
        (tri_place_alt c c' (g R).2 w w' ((g R).1 3))
        hT hπ.1 hπ'.1 hπ.2
    rw [hReq, hReq', hw]

/-- Lemma 3(d), first count: the triples of `H₀` through one candidate. -/
theorem h0Triples_one (hRel : H0Relation) (D : StageData) (hCR : D.ClassRange)
    {c : ℤ × ℤ} (hc : c ∈ D.Cand) :
    (D.H0.filter (fun R => c ∈ R ∧ R.card = 3)).card ≤ K_tri * D.n ^ 2 * D.Wn := by
  classical
  have hsub : D.H0.filter (fun R => c ∈ R ∧ R.card = 3) ⊆
      (D.Cand.erase c).biUnion
        (fun c' => D.H0.filter (fun R => c ∈ R ∧ c' ∈ R ∧ R.card = 3)) := by
    intro R hR
    rw [mem_filter] at hR
    obtain ⟨hRH, hcR, hcard⟩ := hR
    obtain ⟨c', hc'R, hc'ne⟩ := exists_mem_ne (by omega : 1 < R.card) c
    have hsubR : R ⊆ D.Cand := by
      have h := hRH
      unfold StageData.H0 at h
      exact mem_powerset.mp (mem_filter.mp h).1
    exact mem_biUnion.mpr ⟨c', mem_erase.mpr ⟨hc'ne, hsubR hc'R⟩,
      mem_filter.mpr ⟨hRH, hcR, hc'R, hcard⟩⟩
  calc (D.H0.filter (fun R => c ∈ R ∧ R.card = 3)).card
      ≤ ((D.Cand.erase c).biUnion
          (fun c' => D.H0.filter (fun R => c ∈ R ∧ c' ∈ R ∧ R.card = 3))).card :=
        card_le_card hsub
    _ ≤ ∑ c' ∈ D.Cand.erase c, K_tri * D.n := by
        refine card_biUnion_le.trans (sum_le_sum fun c' hc' => ?_)
        exact h0Triples_two hRel D hCR hc (mem_of_mem_erase hc') (ne_of_mem_erase hc').symm
    _ = (D.Cand.erase c).card * (K_tri * D.n) := by rw [sum_const, smul_eq_mul]
    _ ≤ (D.n * D.Wn) * (K_tri * D.n) :=
        Nat.mul_le_mul_right _ ((card_erase_le).trans (le_of_eq (card_Cand D)))
    _ = K_tri * D.n ^ 2 * D.Wn := by ring

/-- Module C3, Lemma 3(d). -/
theorem h0Triples_of : H0Pairs → H0Relation → PatternCount → H0Triples := by
  intro _ hRel _ D hCR
  exact ⟨fun c hc => h0Triples_one hRel D hCR hc,
    fun c hc c' hc' hne => h0Triples_two hRel D hCR hc hc' hne⟩

end Erdos1194Log
