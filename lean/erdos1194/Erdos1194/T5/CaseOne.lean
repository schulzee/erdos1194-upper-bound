import Erdos1194.T5.Basics
import Erdos1194.Lemma5Case13
import Erdos1194.Asymptotics

/-!
# Erdős 1194, upper side: Lemma 5 (module T5) — the cases with one candidate (no `sorry`)

* `caseItem_13`: the case `i = 1`, `o = 3` (paper §6, "i = 1", first part).  The count is at most
  the weighted sum `Σ_{c kept} w13(c)` of `Lemma5Case13.lean`; tail bound (T1) with
  `s = 100·log N`; union over the values `u ∈ uRange D`.
* `caseItem_1low`: the cases `i = 1`, `o ≤ 2` (paper §6, "i = 1", second part).  Deterministic on
  the event of Lemma 4(a): without cancellation the map `code` (new part of the slots and one
  order bit) is injective by the Sidon property; with cancellation the class of the candidate
  is `u` or `-u`.
-/

namespace Erdos1194Log

namespace T5

open Finset Erdos207 Erdos207.FiniteLaw
open scoped NNReal

/- ## 1. The case `i = 1`, `o = 3`: counting -/

/-- The decorated solutions with the new slot `x` in the place 1, 2, 3 or 4 and three old
points. -/
def set13 (A : Finset ℤ) (L u : ℤ) (x : Slot) : Finset Dec :=
  (T3 A (slotVal L x - u)).image (fun q => (x, Sum.inl q.1, Sum.inl q.2.1, Sum.inl q.2.2)) ∪
  (T3 A (u + slotVal L x)).image (fun q => (Sum.inl q.1, x, Sum.inl q.2.2, Sum.inl q.2.1)) ∪
  (T3 A (u + slotVal L x)).image (fun q => (Sum.inl q.1, Sum.inl q.2.2, x, Sum.inl q.2.1)) ∪
  (T3 A (slotVal L x - u)).image (fun q => (Sum.inl q.2.2, Sum.inl q.1, Sum.inl q.2.1, x))

theorem set13_card_le (A : Finset ℤ) (L u : ℤ) (x : Slot) :
    (set13 A L u x).card ≤
      2 * (T3 A (slotVal L x - u)).card + 2 * (T3 A (u + slotVal L x)).card := by
  unfold set13
  have u1 := card_union_le
    ((T3 A (slotVal L x - u)).image (fun q => ((x, Sum.inl q.1, Sum.inl q.2.1, Sum.inl q.2.2) : Dec)) ∪
      (T3 A (u + slotVal L x)).image (fun q => ((Sum.inl q.1, x, Sum.inl q.2.2, Sum.inl q.2.1) : Dec)) ∪
      (T3 A (u + slotVal L x)).image (fun q => ((Sum.inl q.1, Sum.inl q.2.2, x, Sum.inl q.2.1) : Dec)))
    ((T3 A (slotVal L x - u)).image (fun q => ((Sum.inl q.2.2, Sum.inl q.1, Sum.inl q.2.1, x) : Dec)))
  have u2 := card_union_le
    ((T3 A (slotVal L x - u)).image (fun q => ((x, Sum.inl q.1, Sum.inl q.2.1, Sum.inl q.2.2) : Dec)) ∪
      (T3 A (u + slotVal L x)).image (fun q => ((Sum.inl q.1, x, Sum.inl q.2.2, Sum.inl q.2.1) : Dec)))
    ((T3 A (u + slotVal L x)).image (fun q => ((Sum.inl q.1, Sum.inl q.2.2, x, Sum.inl q.2.1) : Dec)))
  have u3 := card_union_le
    ((T3 A (slotVal L x - u)).image (fun q => ((x, Sum.inl q.1, Sum.inl q.2.1, Sum.inl q.2.2) : Dec)))
    ((T3 A (u + slotVal L x)).image (fun q => ((Sum.inl q.1, x, Sum.inl q.2.2, Sum.inl q.2.1) : Dec)))
  have i1 := card_image_le (s := T3 A (slotVal L x - u))
    (f := fun q => ((x, Sum.inl q.1, Sum.inl q.2.1, Sum.inl q.2.2) : Dec))
  have i2 := card_image_le (s := T3 A (u + slotVal L x))
    (f := fun q => ((Sum.inl q.1, x, Sum.inl q.2.2, Sum.inl q.2.1) : Dec))
  have i3 := card_image_le (s := T3 A (u + slotVal L x))
    (f := fun q => ((Sum.inl q.1, Sum.inl q.2.2, x, Sum.inl q.2.1) : Dec))
  have i4 := card_image_le (s := T3 A (slotVal L x - u))
    (f := fun q => ((Sum.inl q.2.2, Sum.inl q.1, Sum.inl q.2.1, x) : Dec))
  omega

/-- The weight `w13` of `Lemma5Case13.lean`, with the values of the two slots of `c`. -/
theorem w13_eq (A : Finset ℤ) (L u : ℤ) (c : ℤ × ℤ) :
    w13 A L u c =
      2 * (T3 A (slotVal L (Sum.inr (c, false)) - u)).card +
        2 * (T3 A (u + slotVal L (Sum.inr (c, false)))).card +
      (2 * (T3 A (slotVal L (Sum.inr (c, true)) - u)).card +
        2 * (T3 A (u + slotVal L (Sum.inr (c, true)))).card) := by
  have e1 : c.2 + (L + 0 * c.1 - u) = slotVal L (Sum.inr (c, false)) - u := by
    show c.2 + (L + 0 * c.1 - u) = L + c.2 + 0 - u
    ring
  have e2 : c.2 + (u + L + 0 * c.1) = u + slotVal L (Sum.inr (c, false)) := by
    show c.2 + (u + L + 0 * c.1) = u + (L + c.2 + 0)
    ring
  have e3 : c.2 + (L + 1 * c.1 - u) = slotVal L (Sum.inr (c, true)) - u := by
    show c.2 + (L + 1 * c.1 - u) = L + c.2 + c.1 - u
    ring
  have e4 : c.2 + (u + L + 1 * c.1) = u + slotVal L (Sum.inr (c, true)) := by
    show c.2 + (u + L + 1 * c.1) = u + (L + c.2 + c.1)
    ring
  unfold w13
  rw [Finset.sum_pair (by norm_num : (0 : ℤ) ≠ 1), e1, e2, e3, e4]

/-- A decorated solution with three old coordinates is in `set13` for its new slot. -/
theorem mem_set13 {A : Finset ℤ} {L : ℤ} {Ω' : Finset (ℤ × ℤ)} {u : ℤ} {s : Dec}
    (hs : s ∈ decSols A L Ω' u) (hold : s.nOld = 3) :
    ∃ c ∈ Ω', ∃ ε : Bool, s ∈ set13 A L u (Sum.inr (c, ε)) := by
  obtain ⟨s1, s2, s3, s4⟩ := s
  obtain ⟨m1, m2, m3, m4, -, -, -, he⟩ := mem_decSols.mp hs
  rcases s1 with a1 | x1 <;> rcases s2 with a2 | x2 <;> rcases s3 with a3 | x3 <;>
    rcases s4 with a4 | x4 <;> simp [Dec.nOld] at hold
  · obtain ⟨c, ε⟩ := x4
    refine ⟨c, mem_slots_inr.mp m4, ε, ?_⟩
    dsimp only [slotVal_inl] at he
    unfold set13
    refine mem_union_right _ (mem_image.mpr ⟨(a2, a3, a1), ?_, rfl⟩)
    simp only [T3, mem_filter, mem_product]
    exact ⟨⟨mem_slots_inl.mp m2, mem_slots_inl.mp m3, mem_slots_inl.mp m1⟩, by omega⟩
  · obtain ⟨c, ε⟩ := x3
    refine ⟨c, mem_slots_inr.mp m3, ε, ?_⟩
    dsimp only [slotVal_inl] at he
    unfold set13
    refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(a1, a4, a2), ?_, rfl⟩))
    simp only [T3, mem_filter, mem_product]
    exact ⟨⟨mem_slots_inl.mp m1, mem_slots_inl.mp m4, mem_slots_inl.mp m2⟩, by omega⟩
  · obtain ⟨c, ε⟩ := x2
    refine ⟨c, mem_slots_inr.mp m2, ε, ?_⟩
    dsimp only [slotVal_inl] at he
    unfold set13
    refine mem_union_left _ (mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨(a1, a4, a3), ?_, rfl⟩)))
    simp only [T3, mem_filter, mem_product]
    exact ⟨⟨mem_slots_inl.mp m1, mem_slots_inl.mp m4, mem_slots_inl.mp m3⟩, by omega⟩
  · obtain ⟨c, ε⟩ := x1
    refine ⟨c, mem_slots_inr.mp m1, ε, ?_⟩
    dsimp only [slotVal_inl] at he
    unfold set13
    refine mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_image.mpr ⟨(a2, a3, a4), ?_, rfl⟩)))
    simp only [T3, mem_filter, mem_product]
    exact ⟨⟨mem_slots_inl.mp m2, mem_slots_inl.mp m3, mem_slots_inl.mp m4⟩, by omega⟩

/-- **Case `i = 1`, `o = 3`, counting**: the decorated solutions with three old coordinates are
at most `Σ_{c ∈ Ω'} w13(c)`. -/
theorem card_nOld3_le (A : Finset ℤ) (L : ℤ) (Ω' : Finset (ℤ × ℤ)) (u : ℤ) :
    ((decSols A L Ω' u).filter (fun s => s.nOld = 3)).card ≤ ∑ c ∈ Ω', w13 A L u c := by
  have hsub : (decSols A L Ω' u).filter (fun s => s.nOld = 3) ⊆
      Ω'.biUnion (fun c => set13 A L u (Sum.inr (c, false)) ∪ set13 A L u (Sum.inr (c, true))) := by
    intro s hs
    obtain ⟨hs1, hs2⟩ := mem_filter.mp hs
    obtain ⟨c, hc, ε, hmem⟩ := mem_set13 hs1 hs2
    refine mem_biUnion.mpr ⟨c, hc, ?_⟩
    cases ε
    · exact mem_union_left _ hmem
    · exact mem_union_right _ hmem
  refine (card_le_card hsub).trans (card_biUnion_le.trans (Finset.sum_le_sum fun c _ => ?_))
  have h1 := card_union_le (set13 A L u (Sum.inr (c, false))) (set13 A L u (Sum.inr (c, true)))
  have h2 := set13_card_le A L u (Sum.inr (c, false))
  have h3 := set13_card_le A L u (Sum.inr (c, true))
  rw [w13_eq]
  omega

theorem caseCount_13_le (D : StageData) (Ω' : Finset (ℤ × ℤ)) (u : ℤ) :
    caseCount D Ω' u 1 3 ≤ ∑ c ∈ Ω', w13 D.A D.L u c := by
  refine le_trans (card_le_card ?_) (card_nOld3_le D.A D.L Ω' u)
  intro s hs
  obtain ⟨h1, h2⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨h1, h2.2⟩

/- ## 2. The case `i = 1`, `o = 3`: the statement -/

/-- **Lemma 5, case `i = 1`, `o = 3`** (paper §6, "i = 1", `o = 3`).  Tail bound (T1) with
`s = 100·log N` for every `u ∈ uRange D`; the threshold `e²·8n|A|³p + 1600|A|·log N` is at most
`N^(1 + 15θ/2)` for large `N`. -/
theorem caseItem_13 : CaseItem paperThin (6 / 5) 1 3 := by
  apply thinItem_of_bad_events
  intro C₁ hC
  obtain ⟨N₁, hN₁⟩ := stageNumerics C₁ (6 / 5) paperThin.θ hC (by norm_num [paperThin])
    (by norm_num [paperThin])
  obtain ⟨N₂, hN₂⟩ := asymPowLog (Real.exp 2 * (131 / C₁)) (1 / 2) (1 + paperThin.θ)
    (1 + 15 / 2 * paperThin.θ) 1 0 (by norm_num) (by norm_num [paperThin])
  obtain ⟨N₃, hN₃⟩ := asymPowLog 3200 (1 / 2) 1 (1 + 15 / 2 * paperThin.θ) 1 0 (by norm_num)
    (by norm_num [paperThin])
  refine ⟨max N₁ (max N₂ N₃), fun D hD _ => ?_⟩
  obtain ⟨h3, hlog, -, heta, -, hn, hD0W, hkp⟩ := hN₁ D (hD.mono (le_max_left _ _))
  have hα := hN₂ D.N (((le_max_left _ _).trans (le_max_right _ _)).trans hD.hN)
  have hβ := hN₃ D.N (((le_max_right _ _).trans (le_max_right _ _)).trans hD.hN)
  simp only [Real.rpow_zero, mul_one, Real.rpow_one] at hα hβ
  have hN3 : (3 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast h3
  have hNpos : (0 : ℝ) < (D.N : ℝ) := by linarith
  have hD0 : 0 < D.D0 paperThin.θ := Real.rpow_pos_of_pos hNpos _
  have hWr : (0 : ℝ) < ((D.W : ℤ) : ℝ) := lt_of_lt_of_le hD0 hD0W
  have hpow0 : 0 ≤ (D.N : ℝ) ^ (1 + 15 / 2 * paperThin.θ) := Real.rpow_nonneg hNpos.le _
  by_cases hne : D.A.Nonempty
  swap
  · -- no old point: the case is empty
    refine ⟨Unit, ∅, fun _ _ => False, ?_, by rw [Finset.sum_empty]; norm_num⟩
    intro ω hω
    exfalso
    apply hω
    intro _ u _
    have h := caseCount_13_le D (D.kept ω) u
    have hA0 : D.A = ∅ := not_nonempty_iff_eq_empty.mp hne
    have hz : ∑ c ∈ D.kept ω, w13 D.A D.L u c = 0 := by
      rw [hA0]
      simp [w13, T3]
    rw [hz] at h
    have h0 : caseCount D (D.kept ω) u 1 3 = 0 := by omega
    rw [h0, Nat.cast_zero]
    exact hpow0
  -- the threshold of the tail bound is at most `N^(1 + 15θ/2)`
  have hA : (D.A.card : ℝ) ≤ 2 * (D.N : ℝ) := by exact_mod_cast hD.card
  have hn' : (D.I.card : ℝ) ≤ 2 * (D.N : ℝ) := by
    have h : D.I.card ≤ 2 * D.N := hn
    exact_mod_cast h
  have hq : 0 ≤ D.D0 paperThin.θ / (D.W : ℝ) := (div_pos hD0 hWr).le
  have hND : (D.N : ℝ) * D.D0 paperThin.θ = (D.N : ℝ) ^ (1 + paperThin.θ) := by
    unfold StageData.D0
    rw [Real.rpow_add hNpos, Real.rpow_one]
  have hlog0 : 0 ≤ Real.log D.N := by linarith
  have hthr : Real.exp 2 * (8 * D.I.card * (D.A.card : ℝ) ^ 3 *
        ((D.keepProb paperThin.θ : ℝ≥0) : ℝ)) + 16 * D.A.card * (100 * Real.log D.N) ≤
      (D.N : ℝ) ^ (1 + 15 / 2 * paperThin.θ) := by
    rw [hkp]
    have s1 : (D.I.card : ℝ) * (D.A.card : ℝ) ^ 3 ≤ 16 * (D.N : ℝ) ^ 4 := by
      calc (D.I.card : ℝ) * (D.A.card : ℝ) ^ 3
          ≤ (2 * (D.N : ℝ)) * (2 * (D.N : ℝ)) ^ 3 :=
            mul_le_mul hn' (pow_le_pow_left₀ (Nat.cast_nonneg _) hA 3) (by positivity)
              (by positivity)
        _ = 16 * (D.N : ℝ) ^ 4 := by ring
    have s2 : 8 * D.I.card * (D.A.card : ℝ) ^ 3 * (D.D0 paperThin.θ / (D.W : ℝ)) ≤
        128 * ((D.N : ℝ) * D.D0 paperThin.θ) * ((D.N : ℝ) ^ 3 / (D.W : ℝ)) := by
      have h := mul_le_mul_of_nonneg_right s1 hq
      calc 8 * D.I.card * (D.A.card : ℝ) ^ 3 * (D.D0 paperThin.θ / (D.W : ℝ))
          = 8 * ((D.I.card : ℝ) * (D.A.card : ℝ) ^ 3 * (D.D0 paperThin.θ / (D.W : ℝ))) := by ring
        _ ≤ 8 * (16 * (D.N : ℝ) ^ 4 * (D.D0 paperThin.θ / (D.W : ℝ))) := by linarith
        _ = 128 * ((D.N : ℝ) * D.D0 paperThin.θ) * ((D.N : ℝ) ^ 3 / (D.W : ℝ)) := by ring
    have hND0 : 0 ≤ (D.N : ℝ) * D.D0 paperThin.θ := mul_nonneg hNpos.le hD0.le
    have s3 : 128 * ((D.N : ℝ) * D.D0 paperThin.θ) * ((D.N : ℝ) ^ 3 / (D.W : ℝ)) ≤
        128 * ((D.N : ℝ) * D.D0 paperThin.θ) * (1.02 * Real.log D.N / C₁) :=
      mul_le_mul_of_nonneg_left heta (mul_nonneg (by norm_num) hND0)
    have s4 : 128 * ((D.N : ℝ) * D.D0 paperThin.θ) * (1.02 * Real.log D.N / C₁) ≤
        131 / C₁ * ((D.N : ℝ) * D.D0 paperThin.θ) * Real.log D.N := by
      have h0 : 0 ≤ (D.N : ℝ) * D.D0 paperThin.θ * Real.log D.N / C₁ :=
        div_nonneg (mul_nonneg hND0 hlog0) hC.le
      have e : 131 / C₁ * ((D.N : ℝ) * D.D0 paperThin.θ) * Real.log D.N -
          128 * ((D.N : ℝ) * D.D0 paperThin.θ) * (1.02 * Real.log D.N / C₁) =
          0.44 * ((D.N : ℝ) * D.D0 paperThin.θ * Real.log D.N / C₁) := by ring
      linarith
    have s5 : Real.exp 2 * (8 * D.I.card * (D.A.card : ℝ) ^ 3 *
        (D.D0 paperThin.θ / (D.W : ℝ))) ≤
        Real.exp 2 * (131 / C₁ * ((D.N : ℝ) * D.D0 paperThin.θ) * Real.log D.N) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 2).le
    rw [hND] at s5
    have s6 : 16 * (D.A.card : ℝ) * (100 * Real.log D.N) ≤ 3200 * (D.N : ℝ) * Real.log D.N := by
      have h := mul_le_mul_of_nonneg_right hA hlog0
      linarith
    have e2 : Real.exp 2 * (131 / C₁ * (D.N : ℝ) ^ (1 + paperThin.θ) * Real.log D.N) =
        Real.exp 2 * (131 / C₁) * (D.N : ℝ) ^ (1 + paperThin.θ) * Real.log D.N := by ring
    linarith
  refine ⟨ℤ, uRange D, fun u ω => Real.exp 2 * (8 * D.I.card * (D.A.card : ℝ) ^ 3 *
        ((D.keepProb paperThin.θ : ℝ≥0) : ℝ)) + 16 * D.A.card * (100 * Real.log D.N) ≤
      wsum (fun c : {c // c ∈ D.Cand} => (w13 D.A D.L u c.1 : ℝ)) ω, ?_, ?_⟩
  · intro ω hω
    unfold CaseEvent at hω
    push Not at hω
    obtain ⟨-, u, -, hu⟩ := hω
    have hmem : u ∈ uRange D := by
      by_contra hno
      have h0 := caseCount_eq_zero (D.kept_subset ω) hno 1 3
      rw [h0, Nat.cast_zero] at hu
      linarith
    refine ⟨u, hmem, ?_⟩
    have hc := caseCount_13_le D (D.kept ω) u
    have hc' : (caseCount D (D.kept ω) u 1 3 : ℝ) ≤ ∑ c ∈ D.kept ω, (w13 D.A D.L u c : ℝ) := by
      exact_mod_cast hc
    have hw := wsum_kept D ω (fun c => (w13 D.A D.L u c : ℝ))
    show Real.exp 2 * (8 * D.I.card * (D.A.card : ℝ) ^ 3 *
        ((D.keepProb paperThin.θ : ℝ≥0) : ℝ)) + 16 * D.A.card * (100 * Real.log D.N) ≤
      wsum (fun c : {c // c ∈ D.Cand} => (w13 D.A D.L u c.1 : ℝ)) ω
    linarith
  · have hprob : ∀ u ∈ uRange D, (((D.thinLaw paperThin.θ).probability
        (fun ω => Real.exp 2 * (8 * D.I.card * (D.A.card : ℝ) ^ 3 *
            ((D.keepProb paperThin.θ : ℝ≥0) : ℝ)) + 16 * D.A.card * (100 * Real.log D.N) ≤
          wsum (fun c : {c // c ∈ D.Cand} => (w13 D.A D.L u c.1 : ℝ)) ω) : ℝ≥0) : ℝ) ≤
        Real.exp (-(100 * Real.log D.N)) := by
      intro u _
      exact case13_tail hD.sidon hne D.W D.L u (D.keepProb paperThin.θ) (min_le_left _ _)
        (100 * Real.log D.N)
    refine (Finset.sum_le_sum hprob).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hWn : D.Wn ≤ D.N ^ 4 := by
      have h1 : D.Wn ≤ D.P := by
        unfold StageData.Wn StageData.W
        omega
      exact h1.trans hD.hPhi
    have hb : D.A.card + 2 * (D.n * D.Wn) ≤ 6 * D.N ^ 5 := by
      have h1 : D.n * D.Wn ≤ 2 * D.N * D.N ^ 4 := Nat.mul_le_mul hn hWn
      have h2 : D.N ≤ D.N ^ 5 := Nat.le_self_pow (by norm_num) _
      have h3 : 2 * D.N * D.N ^ 4 = 2 * D.N ^ 5 := by ring
      have h4 := hD.card
      linarith
    have hcardN : (uRange D).card ≤ (6 * D.N ^ 5) ^ 4 :=
      (uRange_card_le D).trans (Nat.pow_le_pow_left hb 4)
    have hcard : ((uRange D).card : ℝ) ≤ 1296 * (D.N : ℝ) ^ 20 := by
      have h : ((uRange D).card : ℝ) ≤ ((6 * D.N ^ 5) ^ 4 : ℕ) := by exact_mod_cast hcardN
      push_cast at h
      have e : (6 * (D.N : ℝ) ^ 5) ^ 4 = 1296 * (D.N : ℝ) ^ 20 := by ring
      linarith
    have hexp : Real.exp (-(100 * Real.log D.N)) = ((D.N : ℝ) ^ 100)⁻¹ := by
      have e1 : (D.N : ℝ) ^ (100 : ℝ) = (D.N : ℝ) ^ (100 : ℕ) := by
        exact_mod_cast Real.rpow_natCast (D.N : ℝ) 100
      rw [← e1, ← Real.rpow_neg hNpos.le, Real.rpow_def_of_pos hNpos]
      congr 1
      ring
    rw [hexp]
    have h80 : (129600 : ℝ) ≤ (D.N : ℝ) ^ 80 := by
      calc (129600 : ℝ) ≤ 3 ^ 80 := by norm_num
        _ ≤ (D.N : ℝ) ^ 80 := pow_le_pow_left₀ (by norm_num) hN3 80
    have hpos100 : (0 : ℝ) < (D.N : ℝ) ^ 100 := by positivity
    calc ((uRange D).card : ℝ) * ((D.N : ℝ) ^ 100)⁻¹
        ≤ 1296 * (D.N : ℝ) ^ 20 * ((D.N : ℝ) ^ 100)⁻¹ :=
          mul_le_mul_of_nonneg_right hcard (inv_nonneg.mpr hpos100.le)
      _ ≤ 1 / 100 := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ hpos100 (by norm_num)]
          have e : (D.N : ℝ) ^ 100 = (D.N : ℝ) ^ 20 * (D.N : ℝ) ^ 80 := by ring
          have h20 : (0 : ℝ) ≤ (D.N : ℝ) ^ 20 := by positivity
          have h := mul_le_mul_of_nonneg_left h80 h20
          rw [e]
          linarith

/- ## 3. The cases `i = 1`, `o ≤ 2`: the injective code -/

/-- The new part of a slot. -/
def slotNew : Slot → Option ((ℤ × ℤ) × Bool)
  | Sum.inl _ => none
  | Sum.inr x => some x

/-- The order bit of the two old points, if they are in the places `(1, 4)` or `(2, 3)` (the pairs
of places with equal signs). -/
def orderBit : Dec → Bool
  | (Sum.inl a, _, _, Sum.inl b) => decide (a ≤ b)
  | (_, Sum.inl a, Sum.inl b, _) => decide (a ≤ b)
  | _ => true

/-- The code of a quadruple of slots: the new parts and the order bit. -/
def code (s : Dec) :
    (Option ((ℤ × ℤ) × Bool) × Option ((ℤ × ℤ) × Bool) × Option ((ℤ × ℤ) × Bool) ×
      Option ((ℤ × ℤ) × Bool)) × Bool :=
  ((slotNew s.1, slotNew s.2.1, slotNew s.2.2.1, slotNew s.2.2.2), orderBit s)

/-- (E2), sum: in a Sidon set an ordered pair is determined by its sum and its order. -/
theorem sidon_sum_eq {A : Finset ℤ} (hA : IsSidon A) {a a' b b' : ℤ} (ha : a ∈ A) (ha' : a' ∈ A)
    (hb : b ∈ A) (hb' : b' ∈ A) (h : a + a' = b + b')
    (hk : decide (a ≤ a') = decide (b ≤ b')) : a = b ∧ a' = b' := by
  rw [decide_eq_decide] at hk
  rcases hA a ha b hb b' hb' a' ha' h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, h2.symm⟩
  · subst h1 h2
    have : a = b := by omega
    exact ⟨this, this.symm⟩

/-- (E2), difference: in a Sidon set a pair of distinct elements is determined by its
difference. -/
theorem sidon_diff_eq {A : Finset ℤ} (hA : IsSidon A) {a a' b b' : ℤ} (ha : a ∈ A) (ha' : a' ∈ A)
    (hb : b ∈ A) (hb' : b' ∈ A) (h : a - a' = b - b') (hne : a ≠ a') : a = b ∧ a' = b' := by
  rcases hA a ha b hb a' ha' b' hb' (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, h2⟩
  · exact absurd h1 hne

theorem cancel_13 (a b : ℤ) (x y : Slot) (h : a = b) :
    Dec.cancel (Sum.inl a, x, Sum.inl b, y) := Or.inl ⟨a, rfl, by rw [h]⟩

theorem cancel_24 (a b : ℤ) (x y : Slot) (h : a = b) :
    Dec.cancel (x, Sum.inl a, y, Sum.inl b) := Or.inr ⟨a, rfl, by rw [h]⟩

/-- **Injectivity of the code** (paper §6, (E2)): a decorated solution with at most two old
coordinates and without cancellation is determined by its code. -/
theorem code_inj {A : Finset ℤ} (hA : IsSidon A) {L : ℤ} {Ω' : Finset (ℤ × ℤ)} {u : ℤ}
    {s t : Dec} (hs : s ∈ decSols A L Ω' u) (ht : t ∈ decSols A L Ω' u) (hold : s.nOld ≤ 2)
    (hnc : ¬ s.cancel) (hcode : code s = code t) : s = t := by
  obtain ⟨s1, s2, s3, s4⟩ := s
  obtain ⟨t1, t2, t3, t4⟩ := t
  obtain ⟨m1, m2, m3, m4, -, h12, h34, he⟩ := mem_decSols.mp hs
  obtain ⟨n1, n2, n3, n4, -, -, -, ge⟩ := mem_decSols.mp ht
  simp only [code, Prod.mk.injEq] at hcode
  obtain ⟨⟨e1, e2, e3, e4⟩, ek⟩ := hcode
  rcases s1 with a1 | x1 <;> rcases s2 with a2 | x2 <;> rcases s3 with a3 | x3 <;>
    rcases s4 with a4 | x4 <;> rcases t1 with b1 | y1 <;> rcases t2 with b2 | y2 <;>
    rcases t3 with b3 | y3 <;> rcases t4 with b4 | y4 <;>
    simp only [slotNew, reduceCtorEq, Option.some.injEq] at e1 e2 e3 e4 <;>
    (try simp [Dec.nOld] at hold) <;> (try subst e1) <;> (try subst e2) <;> (try subst e3) <;>
    (try subst e4) <;>
    dsimp only [slotVal_inl] at he ge h12 h34
  · obtain ⟨r1, r2⟩ := sidon_diff_eq hA (mem_slots_inl.mp m1) (mem_slots_inl.mp m2)
      (mem_slots_inl.mp n1) (mem_slots_inl.mp n2) (by omega) h12
    rw [r1, r2]
  · obtain ⟨r1, r2⟩ := sidon_diff_eq hA (mem_slots_inl.mp m1) (mem_slots_inl.mp m3)
      (mem_slots_inl.mp n1) (mem_slots_inl.mp n3) (by omega)
      (fun h => hnc (cancel_13 _ _ _ _ h))
    rw [r1, r2]
  · obtain ⟨r1, r2⟩ := sidon_sum_eq hA (mem_slots_inl.mp m1) (mem_slots_inl.mp m4)
      (mem_slots_inl.mp n1) (mem_slots_inl.mp n4) (by omega) ek
    rw [r1, r2]
  · have r1 : a1 = b1 := by omega
    rw [r1]
  · obtain ⟨r1, r2⟩ := sidon_sum_eq hA (mem_slots_inl.mp m2) (mem_slots_inl.mp m3)
      (mem_slots_inl.mp n2) (mem_slots_inl.mp n3) (by omega) ek
    rw [r1, r2]
  · obtain ⟨r1, r2⟩ := sidon_diff_eq hA (mem_slots_inl.mp m2) (mem_slots_inl.mp m4)
      (mem_slots_inl.mp n2) (mem_slots_inl.mp n4) (by omega)
      (fun h => hnc (cancel_24 _ _ _ _ h))
    rw [r1, r2]
  · have r1 : a2 = b2 := by omega
    rw [r1]
  · obtain ⟨r1, r2⟩ := sidon_diff_eq hA (mem_slots_inl.mp m3) (mem_slots_inl.mp m4)
      (mem_slots_inl.mp n3) (mem_slots_inl.mp n4) (by omega) h34
    rw [r1, r2]
  · have r1 : a3 = b3 := by omega
    rw [r1]
  · have r1 : a4 = b4 := by omega
    rw [r1]
  · rfl

/- ## 4. The cases `i = 1`, `o ≤ 2`: counting -/

/-- A code from one candidate, the point indices of the four places and the order bit. -/
def decode (c : ℤ × ℤ) (π : Option Bool × Option Bool × Option Bool × Option Bool) (k : Bool) :
    (Option ((ℤ × ℤ) × Bool) × Option ((ℤ × ℤ) × Bool) × Option ((ℤ × ℤ) × Bool) ×
      Option ((ℤ × ℤ) × Bool)) × Bool :=
  ((π.1.map (Prod.mk c), π.2.1.map (Prod.mk c), π.2.2.1.map (Prod.mk c),
    π.2.2.2.map (Prod.mk c)), k)

theorem slotNew_eq_map {t : Slot} {c : ℤ × ℤ} (h : slotCand t ⊆ {c}) :
    slotNew t = ((slotNew t).map Prod.snd).map (Prod.mk c) := by
  cases t with
  | inl a => rfl
  | inr x =>
    obtain ⟨c', ε⟩ := x
    have hc : c' = c := by simpa using h
    rw [hc]
    rfl

/-- If `c` is the only candidate of `s`, the code of `s` comes from `c`, four point indices and
the order bit. -/
theorem code_eq_decode {s : Dec} {c : ℤ × ℤ} (hc : s.cands = {c}) :
    code s = decode c ((slotNew s.1).map Prod.snd, (slotNew s.2.1).map Prod.snd,
      (slotNew s.2.2.1).map Prod.snd, (slotNew s.2.2.2).map Prod.snd) (orderBit s) := by
  obtain ⟨h1, h2, h3, h4⟩ := s.slotCand_subset_cands
  rw [hc] at h1 h2 h3 h4
  exact Prod.ext (Prod.ext (slotNew_eq_map h1) (Prod.ext (slotNew_eq_map h2)
    (Prod.ext (slotNew_eq_map h3) (slotNew_eq_map h4)))) rfl

/-- The cancelling decorated solutions of one candidate `c`: the old point `a` twice in the
places `(1, 3)` or `(2, 4)`, the two other places with points of `c`. -/
def cancSet (A : Finset ℤ) (c : ℤ × ℤ) : Finset Dec :=
  (A ×ˢ (Finset.univ : Finset (Bool × Bool))).image
      (fun q => (Sum.inl q.1, Sum.inr (c, q.2.1), Sum.inl q.1, Sum.inr (c, q.2.2))) ∪
    (A ×ˢ (Finset.univ : Finset (Bool × Bool))).image
      (fun q => (Sum.inr (c, q.2.1), Sum.inl q.1, Sum.inr (c, q.2.2), Sum.inl q.1))

theorem cancSet_card_le (A : Finset ℤ) (c : ℤ × ℤ) : (cancSet A c).card ≤ 8 * A.card := by
  have hc : (A ×ˢ (Finset.univ : Finset (Bool × Bool))).card = A.card * 4 := by
    rw [card_product]
    rfl
  unfold cancSet
  refine (card_union_le _ _).trans ((add_le_add card_image_le card_image_le).trans ?_)
  rw [hc]
  omega

/-- A cancelling decorated solution with one candidate `c` and at most two old coordinates: the
class of `c` is `u` or `-u`, and the solution is in `cancSet A c`. -/
theorem cancel_one {A : Finset ℤ} {L : ℤ} {Ω' : Finset (ℤ × ℤ)} {u : ℤ} (hu : u ≠ 0) {s : Dec}
    (hs : s ∈ decSols A L Ω' u) {c : ℤ × ℤ} (hc : s.cands = {c}) (hold : s.nOld ≤ 2)
    (hcan : s.cancel) : (c.1 = u ∨ c.1 = -u) ∧ s ∈ cancSet A c := by
  obtain ⟨s1, s2, s3, s4⟩ := s
  obtain ⟨m1, m2, m3, m4, -, -, -, he⟩ := mem_decSols.mp hs
  obtain ⟨k1, k2, k3, k4⟩ := Dec.slotCand_subset_cands (s1, s2, s3, s4)
  rw [hc] at k1 k2 k3 k4
  rcases hcan with ⟨a, h1, h3⟩ | ⟨a, h2, h4⟩
  · dsimp only at h1 h3
    subst h1 h3
    rcases s2 with a2 | ⟨c2, ε2⟩ <;> rcases s4 with a4 | ⟨c4, ε4⟩ <;> simp [Dec.nOld] at hold
    have e2 : c2 = c := by simpa using k2
    have e4 : c4 = c := by simpa using k4
    have he' : a - (L + c2.2 + if ε2 then c2.1 else 0) - a +
        (L + c4.2 + if ε4 then c4.1 else 0) = u := he
    rw [e2, e4] at he' ⊢
    refine ⟨?_, ?_⟩
    · cases ε2 <;> cases ε4 <;> simp at he' <;> omega
    · unfold cancSet
      exact mem_union_left _ (mem_image.mpr ⟨(a, ε2, ε4),
        mem_product.mpr ⟨mem_slots_inl.mp m1, mem_univ _⟩, rfl⟩)
  · dsimp only at h2 h4
    subst h2 h4
    rcases s1 with a1 | ⟨c1, ε1⟩ <;> rcases s3 with a3 | ⟨c3, ε3⟩ <;> simp [Dec.nOld] at hold
    have e1 : c1 = c := by simpa using k1
    have e3 : c3 = c := by simpa using k3
    have he' : (L + c1.2 + if ε1 then c1.1 else 0) - a -
        (L + c3.2 + if ε3 then c3.1 else 0) + a = u := he
    rw [e1, e3] at he' ⊢
    refine ⟨?_, ?_⟩
    · cases ε1 <;> cases ε3 <;> simp at he' <;> omega
    · unfold cancSet
      exact mem_union_right _ (mem_image.mpr ⟨(a, ε1, ε3),
        mem_product.mpr ⟨mem_slots_inl.mp m2, mem_univ _⟩, rfl⟩)

/-- Counting with an injective code, for an abstract finite type `P` of patterns: if `f` is
injective on `S` and every value `f s` has the form `g c π` with `c ∈ Ω`, then
`|S| ≤ |Ω|·|P|`.  (The type `P` is abstract here: with a concrete large product type the term
`Finset.mem_univ` reaches the recursion limit.) -/
theorem card_le_of_code {α β γ P : Type} [Fintype P] [DecidableEq β] (S : Finset α)
    (Ω : Finset γ) (f : α → β) (g : γ → P → β) (hinj : Set.InjOn f (S : Set α))
    (hmaps : ∀ s ∈ S, ∃ c ∈ Ω, ∃ π : P, f s = g c π) : S.card ≤ Ω.card * Fintype.card P := by
  have hm : ∀ s ∈ S, f s ∈ (Ω ×ˢ (Finset.univ : Finset P)).image (fun q => g q.1 q.2) := by
    intro s hs
    obtain ⟨c, hc, π, h⟩ := hmaps s hs
    exact mem_image.mpr ⟨(c, π), mem_product.mpr ⟨hc, mem_univ π⟩, h.symm⟩
  refine (card_le_card_of_injOn f (fun s hs => mem_coe.mpr (hm s (mem_coe.mp hs)))
    hinj).trans (card_image_le.trans ?_)
  rw [card_product, card_univ]

/-- **Cases `i = 1`, `o ≤ 2`, counting** (paper §6): at most `162·|Ω'|` decorated solutions
without cancellation (`81` patterns, two solutions each), and `8·|A|` cancelling ones for every
candidate of the classes `u` and `-u`. -/
theorem card_one_low_le {A : Finset ℤ} (hA : IsSidon A) (L : ℤ) (Ω' : Finset (ℤ × ℤ)) {u : ℤ}
    (hu : u ≠ 0) :
    ((decSols A L Ω' u).filter (fun s => s.cands.card = 1 ∧ s.nOld ≤ 2)).card ≤
      162 * Ω'.card + 8 * A.card * (Ω'.filter (fun c => c.1 = u ∨ c.1 = -u)).card := by
  classical
  have hnc : ((decSols A L Ω' u).filter
      (fun s => s.cands.card = 1 ∧ s.nOld ≤ 2 ∧ ¬ s.cancel)).card ≤ 162 * Ω'.card := by
    have hinj : Set.InjOn code (((decSols A L Ω' u).filter
        (fun s => s.cands.card = 1 ∧ s.nOld ≤ 2 ∧ ¬ s.cancel) : Finset Dec) : Set Dec) := by
      intro s hs t ht h
      obtain ⟨hs1, -, hold, hnc⟩ := mem_filter.mp (mem_coe.mp hs)
      exact code_inj hA hs1 (mem_filter.mp (mem_coe.mp ht)).1 hold hnc h
    have h := card_le_of_code _ Ω' code (fun c (q : (Option Bool × Option Bool × Option Bool ×
        Option Bool) × Bool) => decode c q.1 q.2) hinj (by
      intro s hs
      obtain ⟨hs1, hcard, -, -⟩ := mem_filter.mp hs
      obtain ⟨c, hc⟩ := card_eq_one.mp hcard
      have hcΩ : c ∈ Ω' := cands_subset hs1 (by rw [hc]; exact mem_singleton_self c)
      exact ⟨c, hcΩ, (((slotNew s.1).map Prod.snd, (slotNew s.2.1).map Prod.snd,
        (slotNew s.2.2.1).map Prod.snd, (slotNew s.2.2.2).map Prod.snd), orderBit s),
        code_eq_decode hc⟩)
    have h162 : Fintype.card
        ((Option Bool × Option Bool × Option Bool × Option Bool) × Bool) = 162 := by
      simp [Fintype.card_prod, Fintype.card_option]
    rw [h162] at h
    omega
  have hcn : ((decSols A L Ω' u).filter
      (fun s => s.cands.card = 1 ∧ s.nOld ≤ 2 ∧ s.cancel)).card ≤
      8 * A.card * (Ω'.filter (fun c => c.1 = u ∨ c.1 = -u)).card := by
    have hsub : (decSols A L Ω' u).filter (fun s => s.cands.card = 1 ∧ s.nOld ≤ 2 ∧ s.cancel) ⊆
        (Ω'.filter (fun c => c.1 = u ∨ c.1 = -u)).biUnion (cancSet A) := by
      intro s hs
      obtain ⟨hs1, hcard, hold, hcan⟩ := mem_filter.mp hs
      obtain ⟨c, hc⟩ := card_eq_one.mp hcard
      have hcΩ : c ∈ Ω' := cands_subset hs1 (by rw [hc]; exact mem_singleton_self c)
      obtain ⟨hcl, hmem⟩ := cancel_one hu hs1 hc hold hcan
      exact mem_biUnion.mpr ⟨c, mem_filter.mpr ⟨hcΩ, hcl⟩, hmem⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ _ (fun c _ => cancSet_card_le A c)).trans ?_
    rw [smul_eq_mul]
    exact le_of_eq (by ring)
  have hsplit : (decSols A L Ω' u).filter (fun s => s.cands.card = 1 ∧ s.nOld ≤ 2) ⊆
      (decSols A L Ω' u).filter (fun s => s.cands.card = 1 ∧ s.nOld ≤ 2 ∧ ¬ s.cancel) ∪
        (decSols A L Ω' u).filter (fun s => s.cands.card = 1 ∧ s.nOld ≤ 2 ∧ s.cancel) := by
    intro s hs
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hs
    by_cases hcan : s.cancel
    · exact mem_union_right _ (mem_filter.mpr ⟨h1, h2, h3, hcan⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨h1, h2, h3, hcan⟩)
  exact (card_le_card hsplit).trans ((card_union_le _ _).trans (add_le_add hnc hcn))

/- ## 5. The cases `i = 1`, `o ≤ 2`: the statement -/

/-- On the event of Lemma 4(a) every class (also a number that is not a class) has at most
`2·D₀` kept candidates. -/
theorem card_class_le {D : StageData} {T : ThinParams} {Ω' : Finset (ℤ × ℤ)} (hΩ : Ω' ⊆ D.Cand)
    (hsz : D.ThinSizes T Ω') (hD0 : 0 ≤ D.D0 T.θ) (d : ℤ) :
    ((Ω'.filter (fun c => c.1 = d)).card : ℝ) ≤ 2 * D.D0 T.θ := by
  by_cases hd : d ∈ D.I
  · exact (hsz d hd).2
  · have h0 : Ω'.filter (fun c => c.1 = d) = ∅ := by
      rw [filter_eq_empty_iff]
      intro c hc hcd
      have h := hΩ hc
      unfold StageData.Cand at h
      exact hd (hcd ▸ (mem_product.mp h).1)
    rw [h0, card_empty, Nat.cast_zero]
    linarith

/-- On the event of Lemma 4(a): `|Ω'| ≤ n·2D₀`. -/
theorem card_kept_le {D : StageData} {T : ThinParams} {Ω' : Finset (ℤ × ℤ)} (hΩ : Ω' ⊆ D.Cand)
    (hsz : D.ThinSizes T Ω') : (Ω'.card : ℝ) ≤ D.n * (2 * D.D0 T.θ) := by
  have h := Finset.card_eq_sum_card_fiberwise (f := fun c : ℤ × ℤ => c.1) (s := Ω') (t := D.I)
    (fun c hc => by
      have h := hΩ hc
      unfold StageData.Cand at h
      exact (mem_product.mp h).1)
  rw [h]
  push_cast
  have h2 := Finset.sum_le_card_nsmul D.I
    (fun d => ((Ω'.filter (fun c => c.1 = d)).card : ℝ)) (2 * D.D0 T.θ) (fun d hd => (hsz d hd).2)
  rw [nsmul_eq_mul] at h2
  exact h2

/-- **Lemma 5, cases `i = 1`, `o ≤ 2`** (paper §6, "i = 1", `o ≤ 2`).  Deterministic on the event
of Lemma 4(a): at most `162·|Ω'| + 8·|A|·4D₀ ≤ 712·N·D₀` decorated solutions. -/
theorem caseItem_1low {o : ℕ} (ho : o ≤ 2) : CaseItem paperThin (6 / 5) 1 o := by
  apply thinItem_of_forall (by norm_num)
  intro C₁ hC
  obtain ⟨N₁, hN₁⟩ := stageNumerics C₁ (6 / 5) paperThin.θ hC (by norm_num [paperThin])
    (by norm_num [paperThin])
  obtain ⟨N₂, hN₂⟩ := asymPowLog 712 1 (1 + paperThin.θ) (1 + 15 / 2 * paperThin.θ) 0 0 one_pos
    (by norm_num [paperThin])
  refine ⟨max N₁ N₂, fun D hD _ Ω' hΩ hsz u hu => ?_⟩
  obtain ⟨h3, -, -, -, -, hn, -, -⟩ := hN₁ D (hD.mono (le_max_left _ _))
  have hα := hN₂ D.N ((le_max_right _ _).trans hD.hN)
  simp only [Real.rpow_zero, mul_one, one_mul] at hα
  have hN3 : (3 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast h3
  have hNpos : (0 : ℝ) < (D.N : ℝ) := by linarith
  have hD0 : 0 < D.D0 paperThin.θ := Real.rpow_pos_of_pos hNpos _
  have hND : (D.N : ℝ) * D.D0 paperThin.θ = (D.N : ℝ) ^ (1 + paperThin.θ) := by
    unfold StageData.D0
    rw [Real.rpow_add hNpos, Real.rpow_one]
  have hcount := card_one_low_le hD.sidon D.L Ω' hu
  have hsub : caseCount D Ω' u 1 o ≤
      ((decSols D.A D.L Ω' u).filter (fun s => s.cands.card = 1 ∧ s.nOld ≤ 2)).card := by
    refine card_le_card (fun s hs => ?_)
    obtain ⟨h1, h2⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨h1, h2.1, by rw [h2.2]; exact ho⟩
  have hf : ((Ω'.filter (fun c => c.1 = u ∨ c.1 = -u)).card : ℝ) ≤ 4 * D.D0 paperThin.θ := by
    have h1 : (Ω'.filter (fun c => c.1 = u ∨ c.1 = -u)).card ≤
        (Ω'.filter (fun c => c.1 = u)).card + (Ω'.filter (fun c => c.1 = -u)).card := by
      rw [filter_or]
      exact card_union_le _ _
    have a := card_class_le hΩ hsz hD0.le u
    have b := card_class_le hΩ hsz hD0.le (-u)
    have h2 : ((Ω'.filter (fun c => c.1 = u ∨ c.1 = -u)).card : ℝ) ≤
        (Ω'.filter (fun c => c.1 = u)).card + (Ω'.filter (fun c => c.1 = -u)).card := by
      exact_mod_cast h1
    linarith
  have hΩc := card_kept_le hΩ hsz
  have hR : (caseCount D Ω' u 1 o : ℝ) ≤ 162 * Ω'.card +
      8 * D.A.card * (Ω'.filter (fun c => c.1 = u ∨ c.1 = -u)).card := by
    exact_mod_cast hsub.trans hcount
  have hn' : (D.n : ℝ) ≤ 2 * (D.N : ℝ) := by exact_mod_cast hn
  have hA' : (D.A.card : ℝ) ≤ 2 * (D.N : ℝ) := by exact_mod_cast hD.card
  have t1 : (Ω'.card : ℝ) ≤ 2 * (D.N : ℝ) * (2 * D.D0 paperThin.θ) :=
    hΩc.trans (mul_le_mul_of_nonneg_right hn' (by linarith))
  have t2 : (D.A.card : ℝ) * ((Ω'.filter (fun c => c.1 = u ∨ c.1 = -u)).card : ℝ) ≤
      2 * (D.N : ℝ) * (4 * D.D0 paperThin.θ) :=
    mul_le_mul hA' hf (Nat.cast_nonneg _) (by linarith)
  have t3 : (caseCount D Ω' u 1 o : ℝ) ≤ 712 * ((D.N : ℝ) * D.D0 paperThin.θ) := by
    have e : 8 * (D.A.card : ℝ) * ((Ω'.filter (fun c => c.1 = u ∨ c.1 = -u)).card : ℝ) =
        8 * ((D.A.card : ℝ) * ((Ω'.filter (fun c => c.1 = u ∨ c.1 = -u)).card : ℝ)) := by ring
    rw [e] at hR
    linarith
  rw [hND] at t3
  linarith

end T5

end Erdos1194Log
