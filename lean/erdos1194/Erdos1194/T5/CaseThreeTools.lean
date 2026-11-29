import Erdos1194.T5.CaseOne
import Erdos1194.LemmaT

/-!
# Erdős 1194, upper side: Lemma 5 (module T5) — tools for the cases with three candidates

No `sorry`.  All names have the prefix `c7b_`.

* The four places of a decorated solution as a function `c7b_get s : Fin 4 → Slot`; the equation
  as a signed sum; `c7b_z`: the base point of the candidate in the place `k`, computed from the
  equation and the three other places (fact (E1) of the paper, for every place: no hypothesis
  "active" is necessary, because only the place `k` is replaced).
* Patterns: `c7b_Pat := Fin 4 → Option (Fin 3 × Bool)` (old, or a label and a point index).
  `c7b_gen`: the decorated solution of a pattern, an old point, two candidates, and the class of
  a third candidate whose base point is eliminated.  `c7b_par`: every decorated solution with at
  most one old point, candidates `c₀, c₁, c₂`, and `c₂` in exactly one place, has this form.
  `c7b_gen_card`: the count.
* `c7b_cnt`: the number of places of a candidate; `c7b_cnt_three`.
* `c7b_triv`: decorated solutions with at most one old point and candidates in `{t₀, t₁, c₂}`,
  `c₂ ∈ Ω₂`: at most `|Ω₂|·|Pat × Bool|` (the old point is determined: `code_inj`).
* `c7b_lemT`: Lemma T for the family of the decorated solutions of a case `(i, o)` over all
  candidates, with `F s := s.cands`; the conclusion is a bound for `caseCount` of the kept set.
-/

namespace Erdos1194Log

namespace T5

open Finset Erdos207 Erdos207.FiniteLaw
open scoped NNReal

/- ## 1. The four places as a function; the equation -/

/-- The slot in the place `j`. -/
def c7b_get (s : Dec) : Fin 4 → Slot := ![s.1, s.2.1, s.2.2.1, s.2.2.2]

/-- The quadruple of slots of a function on the places. -/
def c7b_mk (w : Fin 4 → Slot) : Dec := (w 0, w 1, w 2, w 3)

/-- The signs of the places in `x₁ - x₂ - x₃ + x₄`. -/
def c7b_sgn : Fin 4 → ℤ := ![1, -1, -1, 1]

theorem c7b_sgn_sq (k : Fin 4) : c7b_sgn k * c7b_sgn k = 1 := by
  fin_cases k <;> rfl

theorem c7b_sum_eq (L : ℤ) (s : Dec) :
    ∑ j, c7b_sgn j * slotVal L (c7b_get s j) =
      slotVal L s.1 - slotVal L s.2.1 - slotVal L s.2.2.1 + slotVal L s.2.2.2 := by
  rw [Fin.sum_univ_four]
  show 1 * slotVal L s.1 + -1 * slotVal L s.2.1 + -1 * slotVal L s.2.2.1 + 1 * slotVal L s.2.2.2 = _
  ring

/-- The signed sum of the places other than `k`. -/
def c7b_rest (L : ℤ) (w : Fin 4 → Slot) (k : Fin 4) : ℤ :=
  ∑ j ∈ univ.erase k, c7b_sgn j * slotVal L (w j)

theorem c7b_rest_congr (L : ℤ) {w w' : Fin 4 → Slot} {k : Fin 4} (h : ∀ j, j ≠ k → w j = w' j) :
    c7b_rest L w k = c7b_rest L w' k := by
  unfold c7b_rest
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (Finset.ne_of_mem_erase hj)]

/-- The base point of a candidate of the class `d` with the point index `ε` in the place `k`,
computed from the equation. -/
def c7b_z (L u : ℤ) (w : Fin 4 → Slot) (k : Fin 4) (d : ℤ) (ε : Bool) : ℤ :=
  c7b_sgn k * (u - c7b_rest L w k) - L - if ε then d else 0

/-- Fact (E1): the equation determines the base point of the candidate in the place `k`. -/
theorem c7b_z_eq {L u : ℤ} {w : Fin 4 → Slot} (heq : ∑ j, c7b_sgn j * slotVal L (w j) = u)
    {k : Fin 4} {c : ℤ × ℤ} {ε : Bool} (hk : w k = Sum.inr (c, ε)) :
    c.2 = c7b_z L u w k c.1 ε := by
  have h1 : c7b_sgn k * slotVal L (w k) + c7b_rest L w k = u := by
    rw [← heq]
    unfold c7b_rest
    exact Finset.add_sum_erase univ (fun j => c7b_sgn j * slotVal L (w j)) (mem_univ k)
  have h2 : slotVal L (w k) = L + c.2 + if ε then c.1 else 0 := by
    rw [hk]
    rfl
  rw [h2] at h1
  unfold c7b_z
  have hs := c7b_sgn_sq k
  linear_combination (c7b_sgn k) * h1 - (L + c.2 + if ε then c.1 else 0) * hs

/- ## 2. Patterns -/

/-- A pattern: for every place "old" (`none`) or a label of a candidate and a point index. -/
abbrev c7b_Pat := Fin 4 → Option (Fin 3 × Bool)

/-- The number of the triples (pattern, place, point index). -/
def c7b_K : ℕ := Fintype.card (c7b_Pat × Fin 4 × Bool)

/-- The number of the pairs (pattern, order bit). -/
def c7b_K2 : ℕ := Fintype.card (c7b_Pat × Bool)

/-- The label of a slot: `0` for the candidate `c₀`, `1` for `c₁`, `2` for every other one. -/
def c7b_lab (c0 c1 : ℤ × ℤ) : Slot → Option (Fin 3 × Bool)
  | Sum.inl _ => none
  | Sum.inr x => some (if x.1 = c0 then 0 else if x.1 = c1 then 1 else 2, x.2)

/-- The slot of a label. -/
def c7b_slot (a : ℤ) (x : Fin 3 → ℤ × ℤ) : Option (Fin 3 × Bool) → Slot
  | none => Sum.inl a
  | some q => Sum.inr (x q.1, q.2)

theorem c7b_vec_lab {c0 c1 c2 c : ℤ × ℤ} (hc : c = c0 ∨ c = c1 ∨ c = c2) :
    ![c0, c1, c2] (if c = c0 then 0 else if c = c1 then 1 else 2) = c := by
  by_cases h0 : c = c0
  · rw [if_pos h0, h0]
    rfl
  · by_cases h1 : c = c1
    · rw [if_neg h0, if_pos h1, h1]
      rfl
    · have h2 : c = c2 := by tauto
      rw [if_neg h0, if_neg h1, h2]
      rfl

theorem c7b_slot_lab {a : ℤ} {c0 c1 c2 : ℤ × ℤ} {t : Slot} (hold : ∀ a', t = Sum.inl a' → a' = a)
    (hc : ∀ c ε, t = Sum.inr (c, ε) → c = c0 ∨ c = c1 ∨ c = c2) :
    c7b_slot a ![c0, c1, c2] (c7b_lab c0 c1 t) = t := by
  rcases t with a' | ⟨c, ε⟩
  · rw [hold a' rfl]
    rfl
  · show Sum.inr (![c0, c1, c2] (if c = c0 then 0 else if c = c1 then 1 else 2), ε) =
      Sum.inr (c, ε)
    rw [c7b_vec_lab (hc c ε rfl)]

theorem c7b_slotNew_lab {t0 t1 c2 : ℤ × ℤ} {t : Slot} (h : slotCand t ⊆ {t0, t1, c2}) :
    slotNew t = (c7b_lab t0 t1 t).map (fun r => (![t0, t1, c2] r.1, r.2)) := by
  rcases t with a | ⟨c, ε⟩
  · rfl
  · have hc : c = t0 ∨ c = t1 ∨ c = c2 := by simpa using h
    show some (c, ε) = some (![t0, t1, c2] (if c = t0 then 0 else if c = t1 then 1 else 2), ε)
    rw [c7b_vec_lab hc]

/-- The decorated solution of the old point `a`, the candidates `c₀`, `c₁`, the class `d` of a
third candidate, a pattern, the place `k` of the third candidate and its point index: the base
point of the third candidate is computed from the equation. -/
def c7b_gen (L u a : ℤ) (c0 c1 : ℤ × ℤ) (d : ℤ) (q : c7b_Pat × Fin 4 × Bool) : Dec :=
  c7b_mk (Function.update (fun j => c7b_slot a ![c0, c1, (d, 0)] (q.1 j)) q.2.1
    (Sum.inr ((d, c7b_z L u (fun j => c7b_slot a ![c0, c1, (d, 0)] (q.1 j)) q.2.1 d q.2.2),
      q.2.2)))

/-- **Parametrization.**  A quadruple of slots that satisfies the equation, with at most the old
point `a`, with candidates among `c₀, c₁, c₂`, and with `c₂` in the place `k` only, is
`c7b_gen` of a pattern. -/
theorem c7b_par {L u a : ℤ} {c0 c1 c2 : ℤ × ℤ} {s : Dec}
    (heq : ∑ j, c7b_sgn j * slotVal L (c7b_get s j) = u)
    (hold : ∀ j a', c7b_get s j = Sum.inl a' → a' = a)
    (hcand : ∀ j c ε, c7b_get s j = Sum.inr (c, ε) → c = c0 ∨ c = c1 ∨ c = c2)
    {k : Fin 4} {ε : Bool} (hk : c7b_get s k = Sum.inr (c2, ε))
    (huniq : ∀ j ε', c7b_get s j = Sum.inr (c2, ε') → j = k) :
    ∃ q : c7b_Pat × Fin 4 × Bool, s = c7b_gen L u a c0 c1 c2.1 q := by
  refine ⟨(fun j => c7b_lab c0 c1 (c7b_get s j), k, ε), ?_⟩
  have hoff : ∀ j, j ≠ k →
      c7b_slot a ![c0, c1, (c2.1, 0)] (c7b_lab c0 c1 (c7b_get s j)) = c7b_get s j := by
    intro j hj
    apply c7b_slot_lab (hold j)
    intro c ε' h
    rcases hcand j c ε' h with h0 | h1 | h2
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · rw [h2] at h
      exact absurd (huniq j ε' h) hj
  have hz : c2.2 = c7b_sgn k * (u - c7b_rest L (c7b_get s) k) - L - if ε then c2.1 else 0 :=
    c7b_z_eq heq hk
  have hz' : c7b_z L u (fun j => c7b_slot a ![c0, c1, (c2.1, 0)] (c7b_lab c0 c1 (c7b_get s j)))
      k c2.1 ε = c2.2 := by
    unfold c7b_z
    rw [c7b_rest_congr L hoff]
    exact hz.symm
  have hfun : Function.update
      (fun j => c7b_slot a ![c0, c1, (c2.1, 0)] (c7b_lab c0 c1 (c7b_get s j))) k
      (Sum.inr ((c2.1, c7b_z L u
        (fun j => c7b_slot a ![c0, c1, (c2.1, 0)] (c7b_lab c0 c1 (c7b_get s j))) k c2.1 ε),
        ε)) = c7b_get s := by
    funext j
    by_cases hj : j = k
    · rw [hj, Function.update_self, hz', hk]
    · rw [Function.update_of_ne hj]
      exact hoff j hj
  exact (congrArg c7b_mk hfun).symm

/-- The count of the parametrization. -/
theorem c7b_gen_card (L u : ℤ) (A' : Finset ℤ) (C0 C1 : Finset (ℤ × ℤ)) (I' : Finset ℤ)
    (S : Finset Dec)
    (h : ∀ s ∈ S, ∃ a ∈ A', ∃ c0 ∈ C0, ∃ c1 ∈ C1, ∃ d ∈ I', ∃ q : c7b_Pat × Fin 4 × Bool,
      s = c7b_gen L u a c0 c1 d q) :
    S.card ≤ A'.card * C0.card * C1.card * I'.card * c7b_K := by
  have h1 := card_le_of_code S (A' ×ˢ C0 ×ˢ C1 ×ˢ I') id
    (fun (y : ℤ × (ℤ × ℤ) × (ℤ × ℤ) × ℤ) (q : c7b_Pat × Fin 4 × Bool) =>
      c7b_gen L u y.1 y.2.1 y.2.2.1 y.2.2.2 q)
    (Set.injOn_id _) (by
      intro s hs
      obtain ⟨a, ha, c0, h0, c1, h1, d, hd, q, hq⟩ := h s hs
      exact ⟨(a, c0, c1, d), mem_product.mpr ⟨ha, mem_product.mpr ⟨h0, mem_product.mpr ⟨h1, hd⟩⟩⟩,
        q, hq⟩)
  rw [card_product, card_product, card_product] at h1
  unfold c7b_K
  calc S.card ≤ A'.card * (C0.card * (C1.card * I'.card)) *
        Fintype.card (c7b_Pat × Fin 4 × Bool) := h1
    _ = A'.card * C0.card * C1.card * I'.card * Fintype.card (c7b_Pat × Fin 4 × Bool) := by ring

/- ## 3. The places of a candidate -/

/-- The kind of a slot: `none` for an old point, `some c` for a point of the candidate `c`. -/
def c7b_kind : Slot → Option (ℤ × ℤ)
  | Sum.inl _ => none
  | Sum.inr x => some x.1

theorem c7b_kind_none {t : Slot} : c7b_kind t = none ↔ ∃ a, t = Sum.inl a := by
  rcases t with a | x <;> simp [c7b_kind]

theorem c7b_kind_some {t : Slot} {c : ℤ × ℤ} : c7b_kind t = some c ↔ ∃ ε, t = Sum.inr (c, ε) := by
  rcases t with a | ⟨c', ε⟩
  · simp [c7b_kind]
  · constructor
    · intro h
      have h' : c' = c := Option.some.inj h
      exact ⟨ε, by rw [h']⟩
    · rintro ⟨ε', h⟩
      have h' := Sum.inr.inj h
      show some c' = some c
      rw [(Prod.mk.inj h').1]

theorem c7b_mem_slotCand {t : Slot} {c : ℤ × ℤ} : c ∈ slotCand t ↔ c7b_kind t = some c := by
  rcases t with a | x <;> simp [c7b_kind, eq_comm]

theorem c7b_slotOld (t : Slot) : slotOld t = if c7b_kind t = none then 1 else 0 := by
  rcases t with a | x <;> simp [c7b_kind]

theorem c7b_mem_cands {s : Dec} {c : ℤ × ℤ} :
    c ∈ s.cands ↔ ∃ j, c7b_kind (c7b_get s j) = some c := by
  unfold Dec.cands
  simp only [mem_union, c7b_mem_slotCand]
  constructor
  · rintro (((h | h) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact Or.inl (Or.inl (Or.inl hj))
    · exact Or.inl (Or.inl (Or.inr hj))
    · exact Or.inl (Or.inr hj)
    · exact Or.inr hj

theorem c7b_nOld (s : Dec) :
    s.nOld = (univ.filter (fun j : Fin 4 => c7b_kind (c7b_get s j) = none)).card := by
  rw [Finset.card_filter, Fin.sum_univ_four]
  unfold Dec.nOld
  rw [c7b_slotOld, c7b_slotOld, c7b_slotOld, c7b_slotOld]
  rfl

/-- The number of the places of the candidate `c`. -/
def c7b_cnt (s : Dec) (c : ℤ × ℤ) : ℕ :=
  (univ.filter (fun j : Fin 4 => c7b_kind (c7b_get s j) = some c)).card

/-- The four places: the old ones and the places of the candidates. -/
theorem c7b_cnt_sum (s : Dec) : s.nOld + ∑ c ∈ s.cands, c7b_cnt s c = 4 := by
  have hm : ∀ j, c7b_kind (c7b_get s j) ∈ insert none (s.cands.image some) := by
    intro j
    cases hk : c7b_kind (c7b_get s j) with
    | none => exact mem_insert_self _ _
    | some c => exact mem_insert_of_mem (mem_image_of_mem _ (c7b_mem_cands.mpr ⟨j, hk⟩))
  have h := Finset.card_eq_sum_card_fiberwise (f := fun j : Fin 4 => c7b_kind (c7b_get s j))
    (s := univ) (t := insert none (s.cands.image some)) (fun j _ => hm j)
  rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)] at h
  rw [c7b_nOld]
  have h4 : (univ : Finset (Fin 4)).card = 4 := by simp
  rw [h4] at h
  exact h.symm

theorem c7b_cnt_pos {s : Dec} {c : ℤ × ℤ} (h : c ∈ s.cands) : 1 ≤ c7b_cnt s c := by
  obtain ⟨j, hj⟩ := c7b_mem_cands.mp h
  exact Finset.card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩

theorem c7b_cnt_three {s : Dec} {c0 c1 c2 : ℤ × ℤ} (hc : s.cands = {c0, c1, c2}) (h01 : c0 ≠ c1)
    (h02 : c0 ≠ c2) (h12 : c1 ≠ c2) :
    s.nOld + c7b_cnt s c0 + c7b_cnt s c1 + c7b_cnt s c2 = 4 ∧ 1 ≤ c7b_cnt s c0 ∧
      1 ≤ c7b_cnt s c1 ∧ 1 ≤ c7b_cnt s c2 := by
  have h := c7b_cnt_sum s
  rw [hc, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton] at h
  refine ⟨by omega, c7b_cnt_pos ?_, c7b_cnt_pos ?_, c7b_cnt_pos ?_⟩ <;> rw [hc] <;> simp

/-- The candidate `c` is in exactly one place. -/
def c7b_Once (s : Dec) (c : ℤ × ℤ) : Prop :=
  ∃ k ε, c7b_get s k = Sum.inr (c, ε) ∧ ∀ j ε', c7b_get s j = Sum.inr (c, ε') → j = k

theorem c7b_once_of_cnt {s : Dec} {c : ℤ × ℤ} (h : c7b_cnt s c = 1) : c7b_Once s c := by
  unfold c7b_cnt at h
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h
  have hkm : k ∈ univ.filter (fun j : Fin 4 => c7b_kind (c7b_get s j) = some c) := by
    rw [hk]
    exact mem_singleton_self k
  obtain ⟨ε, hε⟩ := c7b_kind_some.mp (mem_filter.mp hkm).2
  refine ⟨k, ε, hε, fun j ε' hj => ?_⟩
  have hjm : j ∈ univ.filter (fun j : Fin 4 => c7b_kind (c7b_get s j) = some c) :=
    mem_filter.mpr ⟨mem_univ j, c7b_kind_some.mpr ⟨ε', hj⟩⟩
  rw [hk] at hjm
  exact mem_singleton.mp hjm

theorem c7b_get_mem {A : Finset ℤ} {L : ℤ} {Ω : Finset (ℤ × ℤ)} {u : ℤ} {s : Dec}
    (hs : s ∈ decSols A L Ω u) (j : Fin 4) : c7b_get s j ∈ slots A Ω := by
  obtain ⟨h1, h2, h3, h4, -⟩ := mem_decSols.mp hs
  fin_cases j
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- One old coordinate: every old slot is this one. -/
theorem c7b_old_one {A : Finset ℤ} {L : ℤ} {Ω : Finset (ℤ × ℤ)} {u : ℤ} {s : Dec}
    (hs : s ∈ decSols A L Ω u) (hold : s.nOld = 1) :
    ∃ a ∈ A, ∀ j a', c7b_get s j = Sum.inl a' → a' = a := by
  rw [c7b_nOld] at hold
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hold
  have hkm : k ∈ univ.filter (fun j : Fin 4 => c7b_kind (c7b_get s j) = none) := by
    rw [hk]
    exact mem_singleton_self k
  obtain ⟨a, ha⟩ := c7b_kind_none.mp (mem_filter.mp hkm).2
  refine ⟨a, ?_, fun j a' hj => ?_⟩
  · have h := c7b_get_mem hs k
    rw [ha] at h
    exact mem_slots_inl.mp h
  · have hjm : j ∈ univ.filter (fun j : Fin 4 => c7b_kind (c7b_get s j) = none) :=
      mem_filter.mpr ⟨mem_univ j, c7b_kind_none.mpr ⟨a', hj⟩⟩
    rw [hk] at hjm
    rw [mem_singleton.mp hjm, ha] at hj
    exact (Sum.inl.inj hj).symm

/-- No old coordinate. -/
theorem c7b_old_zero {s : Dec} (hold : s.nOld = 0) :
    ∀ j a', c7b_get s j = Sum.inl a' → a' = 0 := by
  intro j a' hj
  rw [c7b_nOld, Finset.card_eq_zero] at hold
  have hjm : j ∈ univ.filter (fun j : Fin 4 => c7b_kind (c7b_get s j) = none) :=
    mem_filter.mpr ⟨mem_univ j, c7b_kind_none.mpr ⟨a', hj⟩⟩
  rw [hold] at hjm
  exact absurd hjm (notMem_empty j)

/-- A decorated solution with at most the old point `a`, the candidates `c₀, c₁, c₂`, and `c₂` in
exactly one place is `c7b_gen` of a pattern. -/
theorem c7b_ready {A : Finset ℤ} {L : ℤ} {Ω : Finset (ℤ × ℤ)} {u : ℤ} {s : Dec}
    (hs : s ∈ decSols A L Ω u) {a : ℤ} (hold : ∀ j a', c7b_get s j = Sum.inl a' → a' = a)
    {c0 c1 c2 : ℤ × ℤ} (hc : s.cands = {c0, c1, c2}) (honce : c7b_Once s c2) :
    ∃ q : c7b_Pat × Fin 4 × Bool, s = c7b_gen L u a c0 c1 c2.1 q := by
  obtain ⟨k, ε, hk, huniq⟩ := honce
  have heq : ∑ j, c7b_sgn j * slotVal L (c7b_get s j) = u := by
    rw [c7b_sum_eq]
    exact (mem_decSols.mp hs).2.2.2.2.2.2.2
  refine c7b_par heq hold (fun j c ε' h => ?_) hk huniq
  have hm : c ∈ s.cands := c7b_mem_cands.mpr ⟨j, c7b_kind_some.mpr ⟨ε', h⟩⟩
  rw [hc] at hm
  simpa using hm

/-- The count for a set of decorated solutions over the candidates of a stage: the old point in
`A'`, the candidates `c₀ ∈ C₀`, `c₁ ∈ C₁`, and a third candidate in exactly one place. -/
theorem c7b_count (D : StageData) (u : ℤ) (A' : Finset ℤ) (C0 C1 : Finset (ℤ × ℤ))
    (S : Finset Dec)
    (h : ∀ s ∈ S, s ∈ decSols D.A D.L D.Cand u ∧
      (∃ a ∈ A', ∀ j a', c7b_get s j = Sum.inl a' → a' = a) ∧
      ∃ c0 ∈ C0, ∃ c1 ∈ C1, ∃ c2, s.cands = {c0, c1, c2} ∧ c7b_Once s c2) :
    S.card ≤ A'.card * C0.card * C1.card * D.I.card * c7b_K := by
  refine c7b_gen_card D.L u A' C0 C1 D.I S (fun s hs => ?_)
  obtain ⟨hs1, ⟨a, ha, hold⟩, c0, h0, c1, h1, c2, hc, honce⟩ := h s hs
  obtain ⟨q, hq⟩ := c7b_ready hs1 hold hc honce
  have hc2 : c2 ∈ D.Cand := cands_subset hs1 (by rw [hc]; simp)
  unfold StageData.Cand at hc2
  exact ⟨a, ha, c0, h0, c1, h1, c2.1, (mem_product.mp hc2).1, q, hq⟩

/- ## 4. Candidates in a fixed set of three: the old point is determined -/

theorem c7b_not_cancel {s : Dec} (h : s.nOld ≤ 1) : ¬ s.cancel := by
  unfold Dec.nOld at h
  rintro (⟨a, h1, h3⟩ | ⟨a, h2, h4⟩)
  · rw [h1, h3, slotOld_inl] at h
    omega
  · rw [h2, h4, slotOld_inl] at h
    omega

/-- The code of a pattern with the candidates `t₀, t₁, c₂`. -/
def c7b_code (t0 t1 c2 : ℤ × ℤ) (q : c7b_Pat × Bool) :
    (Option ((ℤ × ℤ) × Bool) × Option ((ℤ × ℤ) × Bool) × Option ((ℤ × ℤ) × Bool) ×
      Option ((ℤ × ℤ) × Bool)) × Bool :=
  (((q.1 0).map (fun r => (![t0, t1, c2] r.1, r.2)),
    (q.1 1).map (fun r => (![t0, t1, c2] r.1, r.2)),
    (q.1 2).map (fun r => (![t0, t1, c2] r.1, r.2)),
    (q.1 3).map (fun r => (![t0, t1, c2] r.1, r.2))), q.2)

/-- Decorated solutions with at most one old coordinate and with candidates in `{t₀, t₁, c₂}`,
`c₂ ∈ Ω₂`: at most `|Ω₂|·c7b_K2`. -/
theorem c7b_triv {A : Finset ℤ} (hA : IsSidon A) (L : ℤ) (Ω : Finset (ℤ × ℤ)) (u : ℤ)
    (t0 t1 : ℤ × ℤ) (Ω2 : Finset (ℤ × ℤ)) (S : Finset Dec)
    (h : ∀ s ∈ S, s ∈ decSols A L Ω u ∧ s.nOld ≤ 1 ∧ ∃ c2 ∈ Ω2, s.cands ⊆ {t0, t1, c2}) :
    S.card ≤ Ω2.card * c7b_K2 := by
  classical
  refine card_le_of_code S Ω2 code (fun c2 q => c7b_code t0 t1 c2 q) ?_ ?_
  · intro s hs t ht hst
    obtain ⟨hs1, hs2, -⟩ := h s (mem_coe.mp hs)
    exact code_inj hA hs1 (h t (mem_coe.mp ht)).1 (by omega) (c7b_not_cancel hs2) hst
  · intro s hs
    obtain ⟨-, -, c2, hc2, hsub⟩ := h s hs
    obtain ⟨k1, k2, k3, k4⟩ := s.slotCand_subset_cands
    refine ⟨c2, hc2, (fun j => c7b_lab t0 t1 (c7b_get s j), orderBit s), ?_⟩
    exact Prod.ext (Prod.ext (c7b_slotNew_lab (k1.trans hsub))
      (Prod.ext (c7b_slotNew_lab (k2.trans hsub)) (Prod.ext (c7b_slotNew_lab (k3.trans hsub))
        (c7b_slotNew_lab (k4.trans hsub))))) rfl

/- ## 5. Lemma T for the decorated solutions of a case -/

/-- The decorated solutions of the case `(i, o)` over all candidates. -/
def c7b_set (D : StageData) (u : ℤ) (i o : ℕ) : Finset Dec :=
  (decSols D.A D.L D.Cand u).filter (fun s => s.cands.card = i ∧ s.nOld = o)

/-- **Lemma T for a case.**  The family is `c7b_set D u i o` with `F s := s.cands`.  `m` bounds
the number of the decorated solutions with the same set of candidates; `mu l` bounds
`|{s : T ⊆ cands s}|·p^(i - l)` for the sets `T` of `l` candidates.  Then, except with
probability `(1 + |Ω|)^(i-1)·e^{-s}`, the case has at most `m·i!·Π_{l<i} max(e²·mu l, s)` kept
decorated solutions. -/
theorem c7b_lemT (D : StageData) (θ : ℝ) (u : ℤ) (i o m : ℕ) (mu : ℕ → ℝ) (s : ℝ) (hi : 1 ≤ i)
    (hmult : ∀ X : Finset (ℤ × ℤ), ((c7b_set D u i o).filter (fun t => t.cands = X)).card ≤ m)
    (hmu : ∀ T : Finset (ℤ × ℤ), T ⊆ D.Cand → T.card < i →
      (((c7b_set D u i o).filter (fun t => T ⊆ t.cands)).card : ℝ) *
        ((D.keepProb θ : ℝ≥0) : ℝ) ^ (i - T.card) ≤ mu T.card)
    (hs : 1 ≤ s) :
    (((D.thinLaw θ).probability (fun ω =>
      (m : ℝ) * i.factorial * ∏ l ∈ Finset.range i, max (Real.exp 2 * mu l) s <
        (caseCount D (D.kept ω) u i o : ℝ)) : ℝ≥0) : ℝ) ≤
      (1 + (D.Cand.card : ℝ)) ^ (i - 1) * Real.exp (-s) := by
  set F : Dec → Finset {c // c ∈ D.Cand} := fun t => t.cands.subtype (fun c => c ∈ D.Cand)
    with hF
  have hmapF : ∀ t ∈ c7b_set D u i o,
      (F t).map (Function.Embedding.subtype _) = t.cands := by
    intro t ht
    rw [hF]
    simp only [Finset.subtype_map]
    exact Finset.filter_true_of_mem (cands_subset (mem_filter.mp ht).1)
  have hcardF : ∀ t ∈ c7b_set D u i o, (F t).card = i := by
    intro t ht
    rw [← Finset.card_map (Function.Embedding.subtype _), hmapF t ht]
    exact (mem_filter.mp ht).2.1
  have hsubF : ∀ t ∈ c7b_set D u i o, ∀ T : Finset {c // c ∈ D.Cand},
      T ⊆ F t ↔ T.map (Function.Embedding.subtype _) ⊆ t.cands := by
    intro t ht T
    rw [← hmapF t ht]
    exact Finset.map_subset_map.symm
  have h := lemmaT {c // c ∈ D.Cand} Dec (fun _ => D.keepProb θ) (fun _ => min_le_left _ _)
    (c7b_set D u i o) F i m mu s hi hcardF (by
      intro X
      refine (card_le_card ?_).trans (hmult (X.map (Function.Embedding.subtype _)))
      intro t ht
      obtain ⟨h1, h2⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨h1, by rw [← h2, hmapF t h1]⟩) (by
      intro T hT
      have h1 := hmu (T.map (Function.Embedding.subtype _)) (by
        intro c hc
        obtain ⟨x, _, rfl⟩ := mem_map.mp hc
        exact x.2) (by rw [card_map]; exact hT)
      rw [card_map] at h1
      refine le_trans (le_of_eq ?_) h1
      have e1 : (c7b_set D u i o).filter (fun t => T ⊆ F t) =
          (c7b_set D u i o).filter
            (fun t => T.map (Function.Embedding.subtype _) ⊆ t.cands) :=
        filter_congr (fun t ht => hsubF t ht T)
      rw [e1, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      rw [Finset.prod_const]
      congr 1
      have hTF : T ⊆ F t := (hsubF t (mem_filter.mp ht).1 T).mpr (mem_filter.mp ht).2
      have h2 := Finset.card_sdiff_add_card_eq_card hTF
      have h3 := hcardF t (mem_filter.mp ht).1
      omega) hs
  rw [Fintype.card_coe] at h
  have h' : (((D.thinLaw θ).probability (fun ω =>
      (m : ℝ) * i.factorial * ∏ l ∈ Finset.range i, max (Real.exp 2 * mu l) s <
        (((c7b_set D u i o).filter (fun j => F j ⊆ selectedByBits ω)).card : ℝ)) : ℝ≥0) : ℝ) ≤
      (1 + (D.Cand.card : ℝ)) ^ (i - 1) * Real.exp (-s) := h
  refine le_trans ?_ h'
  have hmono : (D.thinLaw θ).probability (fun ω =>
      (m : ℝ) * i.factorial * ∏ l ∈ Finset.range i, max (Real.exp 2 * mu l) s <
        (caseCount D (D.kept ω) u i o : ℝ)) ≤
      (D.thinLaw θ).probability (fun ω =>
      (m : ℝ) * i.factorial * ∏ l ∈ Finset.range i, max (Real.exp 2 * mu l) s <
        (((c7b_set D u i o).filter (fun j => F j ⊆ selectedByBits ω)).card : ℝ)) := by
    apply (D.thinLaw θ).probability_mono
    intro ω hω
    refine lt_of_lt_of_le hω ?_
    have hsub : (decSols D.A D.L (D.kept ω) u).filter
        (fun t => t.cands.card = i ∧ t.nOld = o) ⊆
        (c7b_set D u i o).filter (fun j => F j ⊆ selectedByBits ω) := by
      intro t ht
      obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨decSols_mono (D.kept_subset ω) u ht1, ht2⟩, ?_⟩
      intro e he
      have he1 : e.1 ∈ t.cands := Finset.mem_subtype.mp he
      obtain ⟨_, hω'⟩ := thin_mem_kept.mp (cands_subset ht1 he1)
      exact mem_selectedByBits_iff.mpr hω'
    unfold caseCount
    exact_mod_cast card_le_card hsub
  exact_mod_cast hmono

end T5

end Erdos1194Log
