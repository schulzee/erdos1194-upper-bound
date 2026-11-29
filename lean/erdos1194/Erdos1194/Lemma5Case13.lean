import Erdos1194.Defs
import Erdos1194.Tails

/-!
# Erdős 1194, upper side: Lemma 5, case `i = 1`, `o = 3` (early test T-c; no `sorry`)

One new coordinate, held by the candidate `c = (d, z)` with the point `L + z + ε·d`, `ε ∈ {0, 1}`,
in one of the four places of `x₁ - x₂ - x₃ + x₄ = u`; three old coordinates in `A`.
For each place the old triple satisfies `e + e' - e'' = v` with `v = (new point) - u` (places 1, 4)
or `v = u + (new point)` (places 2, 3); here `e, e'` are the two old coordinates of equal sign.

Content: (1) a candidate carries at most `16·|A|` decorated solutions (paper: `32 N`, `|A| ≤ 2N`);
(2) all candidates together carry at most `8·n·|A|^3` (paper: `8·(2N)^3·n`);
(3) the tail bound of the paper for the number of kept decorated solutions, from (T1).
Not in this file: the decomposition of the increment `Y(u)` into the cases (leaf "decorated
solutions" of module T5).  The side conditions `x₁ ≠ x₂`, `x₃ ≠ x₄` are dropped; this only
enlarges the counted set.
-/

namespace Erdos1194Log

open Finset Erdos207 Erdos207.FiniteLaw
open scoped NNReal

/-- (E2): in a Sidon set the equation `e + e' = v` has at most 2 ordered solutions. -/
theorem sidon_sum_card_le_two {A : Finset ℤ} (hA : IsSidon A) (v : ℤ) :
    ((A ×ˢ A).filter (fun q => q.1 + q.2 = v)).card ≤ 2 := by
  by_cases h : ((A ×ˢ A).filter (fun q => q.1 + q.2 = v)) = ∅
  · rw [h]; simp
  obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr h
  rw [mem_filter, mem_product] at hq
  have hsub : (A ×ˢ A).filter (fun q => q.1 + q.2 = v) ⊆ {(q.1, q.2), (q.2, q.1)} := by
    intro r hr
    rw [mem_filter, mem_product] at hr
    rw [mem_insert, mem_singleton]
    rcases hA q.1 hq.1.1 r.1 hr.1.1 r.2 hr.1.2 q.2 hq.1.2 (by rw [hq.2, hr.2]) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact Prod.ext h1.symm h2
    · right; exact Prod.ext h2 h1.symm
  exact (card_le_card hsub).trans Finset.card_le_two

/-- The old triples of one place: `e + e' - e'' = v`. -/
def T3 (A : Finset ℤ) (v : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (A ×ˢ A ×ˢ A).filter (fun q => q.1 + q.2.1 - q.2.2 = v)

/-- For a Sidon set, `e + e' - e'' = v` has at most `2·|A|` solutions. -/
theorem T3_card_le {A : Finset ℤ} (hA : IsSidon A) (v : ℤ) : (T3 A v).card ≤ 2 * A.card := by
  have h := Finset.card_le_mul_card_image (f := fun q : ℤ × ℤ × ℤ => q.2.2) (T3 A v) 2 (by
    intro c _
    refine le_trans (Finset.card_le_card_of_injOn (fun q : ℤ × ℤ × ℤ => (q.1, q.2.1))
      (t := (A ×ˢ A).filter (fun r => r.1 + r.2 = v + c)) ?_ ?_) (sidon_sum_card_le_two hA _)
    · intro q hq
      simp only [T3, coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq] at hq ⊢
      exact ⟨⟨hq.1.1.1, hq.1.1.2.1⟩, by have := hq.1.2; have := hq.2; omega⟩
    · intro q hq q' hq' h
      simp only [T3, coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq] at hq hq'
      have h' : (q.1, q.2.1) = (q'.1, q'.2.1) := h
      have h1 : q.1 = q'.1 := (Prod.mk.inj h').1
      have h2 : q.2.1 = q'.2.1 := (Prod.mk.inj h').2
      have h3 : q.2.2 = q'.2.2 := by rw [hq.2, hq'.2]
      exact Prod.ext h1 (Prod.ext h2 h3))
  have himg : ((T3 A v).image (fun q : ℤ × ℤ × ℤ => q.2.2)).card ≤ A.card := by
    apply card_le_card
    intro c hc
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hc
    simp only [T3, mem_filter, mem_product] at hq
    exact hq.1.2.2
  calc (T3 A v).card ≤ 2 * ((T3 A v).image (fun q : ℤ × ℤ × ℤ => q.2.2)).card := h
    _ ≤ 2 * A.card := Nat.mul_le_mul_left 2 himg

/-- (E1): a triple determines the base point; summed over the base points `z ∈ [0, W)`. -/
theorem T3_sum_shift_le (A : Finset ℤ) (W k : ℤ) :
    ∑ z ∈ Finset.Ico 0 W, (T3 A (z + k)).card ≤ A.card ^ 3 := by
  have h := Finset.sum_card_fiberwise_eq_card_filter (A ×ˢ A ×ˢ A) (Finset.Ico 0 W)
    (fun q : ℤ × ℤ × ℤ => q.1 + q.2.1 - q.2.2 - k)
  have e : ∑ z ∈ Finset.Ico 0 W, (T3 A (z + k)).card =
      ∑ z ∈ Finset.Ico 0 W,
        ((A ×ˢ A ×ˢ A).filter (fun q : ℤ × ℤ × ℤ => q.1 + q.2.1 - q.2.2 - k = z)).card := by
    apply Finset.sum_congr rfl
    intro z _
    unfold T3
    congr 1
    apply Finset.filter_congr
    intro q _
    constructor <;> intro h <;> omega
  rw [e, h]
  calc ((A ×ˢ A ×ˢ A).filter _).card ≤ (A ×ˢ A ×ˢ A).card := Finset.card_filter_le _ _
    _ = A.card ^ 3 := by rw [card_product, card_product]; ring

/-- The number of decorated solutions with `i = 1`, `o = 3` that the candidate `c` carries. -/
def w13 (A : Finset ℤ) (L u : ℤ) (c : ℤ × ℤ) : ℕ :=
  ∑ ε ∈ ({0, 1} : Finset ℤ),
    (2 * (T3 A (c.2 + (L + ε * c.1 - u))).card + 2 * (T3 A (c.2 + (u + L + ε * c.1))).card)

/-- A candidate carries at most `16·|A|` decorated solutions (paper: `32 N`). -/
theorem w13_le {A : Finset ℤ} (hA : IsSidon A) (L u : ℤ) (c : ℤ × ℤ) :
    w13 A L u c ≤ 16 * A.card := by
  unfold w13
  have h : ∀ ε ∈ ({0, 1} : Finset ℤ),
      2 * (T3 A (c.2 + (L + ε * c.1 - u))).card + 2 * (T3 A (c.2 + (u + L + ε * c.1))).card ≤
        8 * A.card := by
    intro ε _
    have h1 := T3_card_le hA (c.2 + (L + ε * c.1 - u))
    have h2 := T3_card_le hA (c.2 + (u + L + ε * c.1))
    omega
  have h3 := Finset.sum_le_card_nsmul _ _ _ h
  have h4 : ({0, 1} : Finset ℤ).card = 2 := by decide
  rw [h4, smul_eq_mul] at h3
  omega

/-- All candidates together carry at most `8·n·|A|^3` decorated solutions
(paper: `8·(2N)^3·n`). -/
theorem w13_sum_le (A I : Finset ℤ) (W L u : ℤ) :
    ∑ c ∈ I ×ˢ Finset.Ico 0 W, w13 A L u c ≤ 8 * I.card * A.card ^ 3 := by
  rw [Finset.sum_product]
  have h : ∀ d ∈ I, ∑ z ∈ Finset.Ico 0 W, w13 A L u (d, z) ≤ 8 * A.card ^ 3 := by
    intro d _
    unfold w13
    rw [Finset.sum_comm]
    dsimp only
    have h2 : ∀ ε ∈ ({0, 1} : Finset ℤ), ∑ z ∈ Finset.Ico 0 W,
        (2 * (T3 A (z + (L + ε * d - u))).card + 2 * (T3 A (z + (u + L + ε * d))).card) ≤
          4 * A.card ^ 3 := by
      intro ε _
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have a1 := T3_sum_shift_le A W (L + ε * d - u)
      have a2 := T3_sum_shift_le A W (u + L + ε * d)
      omega
    have h3 := Finset.sum_le_card_nsmul _ _ _ h2
    have h4 : ({0, 1} : Finset ℤ).card = 2 := by decide
    rw [h4, smul_eq_mul] at h3
    omega
  have h5 := Finset.sum_le_card_nsmul _ _ _ h
  rw [smul_eq_mul] at h5
  calc _ ≤ I.card * (8 * A.card ^ 3) := h5
    _ = 8 * I.card * A.card ^ 3 := by ring

/-- The tail bound for the decorated solutions carried by the kept candidates of a set `S`. -/
theorem case13_tail_general {A : Finset ℤ} (hA : IsSidon A) (hne : A.Nonempty)
    (S : Finset (ℤ × ℤ)) (L u : ℤ) (p : ℝ≥0) (hp : p ≤ 1) (s M : ℝ)
    (hM : ∑ c ∈ S, (w13 A L u c : ℝ) ≤ M) :
    ((independentBits (fun _ : {c // c ∈ S} => p) (fun _ => hp)).probability
      (fun ω => Real.exp 2 * (M * p) + 16 * A.card * s ≤
        wsum (fun c : {c // c ∈ S} => (w13 A L u c.1 : ℝ)) ω) : ℝ) ≤ Real.exp (-s) := by
  have hb : (0 : ℝ) < 16 * A.card := by
    have : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr hne
    linarith
  have ha : ∀ c : {c // c ∈ S},
      0 ≤ (w13 A L u c.1 : ℝ) ∧ (w13 A L u c.1 : ℝ) ≤ 16 * A.card := by
    intro c
    have h := w13_le hA L u c.1
    have h' : ((w13 A L u c.1 : ℕ) : ℝ) ≤ ((16 * A.card : ℕ) : ℝ) := Nat.cast_le.mpr h
    push_cast at h'
    exact ⟨Nat.cast_nonneg _, h'⟩
  have hμ : ∑ c : {c // c ∈ S}, (w13 A L u c.1 : ℝ) * (p : ℝ) ≤ M * p := by
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ p.coe_nonneg
    have h1 : ∑ c : {c // c ∈ S}, (w13 A L u c.1 : ℝ) = ∑ c ∈ S, (w13 A L u c : ℝ) :=
      Finset.sum_coe_sort S (fun c => (w13 A L u c : ℝ))
    rw [h1]
    exact hM
  exact chernoff_weighted (fun _ => p) (fun _ => hp) (fun c : {c // c ∈ S} => (w13 A L u c.1 : ℝ))
    (16 * A.card) hb ha (M * p) s hμ

/-- Lemma 5, case `i = 1`, `o = 3`: with probability at least `1 - e^{-s}` the kept candidates
carry fewer than `e²·8·n·|A|^3·p + 16·|A|·s` decorated solutions.
(Paper: `e²·128·N·D₀·η_N + 4800·N·log N`, with `|A| ≤ 2N`, `s = 100 log N`, `b = 48 N`.) -/
theorem case13_tail {A I : Finset ℤ} (hA : IsSidon A) (hne : A.Nonempty) (W L u : ℤ)
    (p : ℝ≥0) (hp : p ≤ 1) (s : ℝ) :
    ((independentBits (fun _ : {c // c ∈ I ×ˢ Finset.Ico 0 W} => p) (fun _ => hp)).probability
      (fun ω => Real.exp 2 * (8 * I.card * (A.card : ℝ) ^ 3 * p) + 16 * A.card * s ≤
        wsum (fun c : {c // c ∈ I ×ˢ Finset.Ico 0 W} => (w13 A L u c.1 : ℝ)) ω) : ℝ) ≤
      Real.exp (-s) := by
  have h := w13_sum_le A I W L u
  have h' : ((∑ c ∈ I ×ˢ Finset.Ico 0 W, w13 A L u c : ℕ) : ℝ) ≤
      ((8 * I.card * A.card ^ 3 : ℕ) : ℝ) := Nat.cast_le.mpr h
  push_cast at h'
  exact case13_tail_general hA hne (I ×ˢ Finset.Ico 0 W) L u p hp s _ h'

end Erdos1194Log
