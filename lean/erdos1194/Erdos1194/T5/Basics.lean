import Erdos1194.T5.Statements
import Erdos1194.ProbBasics
import Erdos1194.Basics

/-!
# Erdős 1194, upper side: Lemma 5 (module T5) — general tools (no `sorry`)

* Membership in `slots` and `decSols`.
* `rep_le_add_card_decSols`: `Y(u) ≤` the number of kept decorated solutions (no hypothesis).
* `card_decSols_le`: the split of the decorated solutions into the ten cases `(i, o)`.
* `uRange`: the finite set of the values `u` with a decorated solution; `uRange_card_le`.
* `wsum_kept`: a weighted sum of the bits is a sum over the kept candidates.
* `thinItem_all`, `thinItem_of_forall`, `ThinItem.imp`: tools for statements of the form `ThinItem`.
-/

namespace Erdos1194Log

namespace T5

open Finset Erdos207 Erdos207.FiniteLaw
open scoped NNReal

/- ## 1. Slots and decorated solutions -/

theorem mem_slots_inl {A : Finset ℤ} {Ω' : Finset (ℤ × ℤ)} {a : ℤ} :
    (Sum.inl a : Slot) ∈ slots A Ω' ↔ a ∈ A := by
  unfold slots
  simp

theorem mem_slots_inr {A : Finset ℤ} {Ω' : Finset (ℤ × ℤ)} {x : (ℤ × ℤ) × Bool} :
    (Sum.inr x : Slot) ∈ slots A Ω' ↔ x.1 ∈ Ω' := by
  unfold slots
  simp

theorem slots_mono {A : Finset ℤ} {Ω' Ω'' : Finset (ℤ × ℤ)} (h : Ω' ⊆ Ω'') :
    slots A Ω' ⊆ slots A Ω'' := by
  intro t ht
  cases t with
  | inl a => exact mem_slots_inl.mpr (mem_slots_inl.mp ht)
  | inr x => exact mem_slots_inr.mpr (h (mem_slots_inr.mp ht))

theorem slots_card (A : Finset ℤ) (Ω' : Finset (ℤ × ℤ)) :
    (slots A Ω').card = A.card + 2 * Ω'.card := by
  unfold slots
  rw [card_disjSum, card_product, card_univ, Fintype.card_bool]
  ring

/-- The candidate of a slot over `Ω'` is in `Ω'`. -/
theorem slotCand_subset {A : Finset ℤ} {Ω' : Finset (ℤ × ℤ)} {t : Slot} (ht : t ∈ slots A Ω') :
    slotCand t ⊆ Ω' := by
  cases t with
  | inl a => simp
  | inr x =>
    rw [slotCand_inr, singleton_subset_iff]
    exact mem_slots_inr.mp ht

theorem mem_decSols {A : Finset ℤ} {L : ℤ} {Ω' : Finset (ℤ × ℤ)} {u : ℤ} {s : Dec} :
    s ∈ decSols A L Ω' u ↔ s.1 ∈ slots A Ω' ∧ s.2.1 ∈ slots A Ω' ∧ s.2.2.1 ∈ slots A Ω' ∧
      s.2.2.2 ∈ slots A Ω' ∧ Dec.IsSol L u s := by
  unfold decSols
  simp only [mem_filter, mem_product]
  tauto

theorem decSols_mono {A : Finset ℤ} {L : ℤ} {Ω' Ω'' : Finset (ℤ × ℤ)} (h : Ω' ⊆ Ω'') (u : ℤ) :
    decSols A L Ω' u ⊆ decSols A L Ω'' u := by
  intro s hs
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem_decSols.mp hs
  exact mem_decSols.mpr ⟨slots_mono h h1, slots_mono h h2, slots_mono h h3, slots_mono h h4, h5⟩

theorem slotCand_card_add_old (t : Slot) : (slotCand t).card + slotOld t = 1 := by
  cases t <;> simp

theorem Dec.slotCand_subset_cands (s : Dec) :
    slotCand s.1 ⊆ s.cands ∧ slotCand s.2.1 ⊆ s.cands ∧ slotCand s.2.2.1 ⊆ s.cands ∧
      slotCand s.2.2.2 ⊆ s.cands := by
  unfold Dec.cands
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro x hx <;> simp only [mem_union] <;> tauto

/-- `i + o ≤ 4`. -/
theorem Dec.cands_card_add_nOld_le (s : Dec) : s.cands.card + s.nOld ≤ 4 := by
  unfold Dec.cands Dec.nOld
  have h1 := slotCand_card_add_old s.1
  have h2 := slotCand_card_add_old s.2.1
  have h3 := slotCand_card_add_old s.2.2.1
  have h4 := slotCand_card_add_old s.2.2.2
  have u1 := card_union_le (slotCand s.1 ∪ slotCand s.2.1 ∪ slotCand s.2.2.1) (slotCand s.2.2.2)
  have u2 := card_union_le (slotCand s.1 ∪ slotCand s.2.1) (slotCand s.2.2.1)
  have u3 := card_union_le (slotCand s.1) (slotCand s.2.1)
  omega

/-- `i ≥ 1` if there is a new coordinate. -/
theorem Dec.cands_card_pos {s : Dec} (h : s.nOld < 4) : 1 ≤ s.cands.card := by
  have h1 := slotCand_card_add_old s.1
  have h2 := slotCand_card_add_old s.2.1
  have h3 := slotCand_card_add_old s.2.2.1
  have h4 := slotCand_card_add_old s.2.2.2
  obtain ⟨s1, s2, s3, s4⟩ := s.slotCand_subset_cands
  unfold Dec.nOld at h
  have hor : 1 ≤ (slotCand s.1).card ∨ 1 ≤ (slotCand s.2.1).card ∨
      1 ≤ (slotCand s.2.2.1).card ∨ 1 ≤ (slotCand s.2.2.2).card := by omega
  rcases hor with h | h | h | h
  · exact h.trans (card_le_card s1)
  · exact h.trans (card_le_card s2)
  · exact h.trans (card_le_card s3)
  · exact h.trans (card_le_card s4)

/-- The candidates of a decorated solution over `Ω'` are in `Ω'`. -/
theorem cands_subset {A : Finset ℤ} {L : ℤ} {Ω' : Finset (ℤ × ℤ)} {u : ℤ} {s : Dec}
    (hs : s ∈ decSols A L Ω' u) : s.cands ⊆ Ω' := by
  obtain ⟨h1, h2, h3, h4, -⟩ := mem_decSols.mp hs
  unfold Dec.cands
  exact union_subset (union_subset (union_subset (slotCand_subset h1) (slotCand_subset h2))
    (slotCand_subset h3)) (slotCand_subset h4)

/- ## 2. `Y(u) ≤` the number of decorated solutions -/

/-- Every point of `A ∪ (L + pt(Ω'))` is the value of a slot; the slot is new if the point is not
in `A`. -/
theorem exists_slot {A : Finset ℤ} {Ω' : Finset (ℤ × ℤ)} {L x : ℤ}
    (hx : x ∈ A ∪ (pts Ω').image (fun b => b + L)) :
    ∃ t ∈ slots A Ω', slotVal L t = x ∧ (slotOld t = 1 → x ∈ A) := by
  by_cases hA : x ∈ A
  · exact ⟨Sum.inl x, mem_slots_inl.mpr hA, rfl, fun _ => hA⟩
  · rcases mem_union.mp hx with h | h
    · exact absurd h hA
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp h
      obtain ⟨c, hc, hbc⟩ := mem_pts.mp hb
      rcases mem_pt.mp hbc with rfl | rfl
      · refine ⟨Sum.inr (c, false), mem_slots_inr.mpr hc, ?_, by simp⟩
        show L + c.2 + 0 = c.2 + L
        ring
      · refine ⟨Sum.inr (c, true), mem_slots_inr.mpr hc, ?_, by simp⟩
        show L + c.2 + c.1 = c.2 + c.1 + L
        ring

theorem slotOld_le_one (t : Slot) : slotOld t ≤ 1 := by
  cases t <;> simp

/-- **The increment is at most the number of decorated solutions** (paper §6: "`Y(u) ≤` the
number of kept decorated solutions").  No hypothesis on `A`, `L`, `Ω'`, `u`. -/
theorem rep_le_add_card_decSols (A : Finset ℤ) (L : ℤ) (Ω' : Finset (ℤ × ℤ)) (u : ℤ) :
    rep (A ∪ (pts Ω').image (fun b => b + L)) u ≤ rep A u + (decSols A L Ω' u).card := by
  classical
  have hsub : ((A ∪ (pts Ω').image (fun b => b + L)).offDiag ×ˢ
        (A ∪ (pts Ω').image (fun b => b + L)).offDiag).filter
        (fun q => (q.1.1 - q.1.2) - (q.2.1 - q.2.2) = u) ⊆
      (A.offDiag ×ˢ A.offDiag).filter (fun q => (q.1.1 - q.1.2) - (q.2.1 - q.2.2) = u) ∪
        (decSols A L Ω' u).image (fun s : Dec =>
          ((slotVal L s.1, slotVal L s.2.1), (slotVal L s.2.2.1, slotVal L s.2.2.2))) := by
    rintro ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ hq
    simp only [mem_filter, mem_product, mem_offDiag] at hq
    obtain ⟨⟨⟨h1, h2, h12⟩, ⟨h3, h4, h34⟩⟩, he⟩ := hq
    obtain ⟨t1, ht1, v1, o1⟩ := exists_slot h1
    obtain ⟨t2, ht2, v2, o2⟩ := exists_slot h2
    obtain ⟨t3, ht3, v3, o3⟩ := exists_slot h3
    obtain ⟨t4, ht4, v4, o4⟩ := exists_slot h4
    by_cases hall : x1 ∈ A ∧ x2 ∈ A ∧ x3 ∈ A ∧ x4 ∈ A
    · apply mem_union_left
      simp only [mem_filter, mem_product, mem_offDiag]
      exact ⟨⟨⟨hall.1, hall.2.1, h12⟩, ⟨hall.2.2.1, hall.2.2.2, h34⟩⟩, he⟩
    · apply mem_union_right
      refine mem_image.mpr ⟨(t1, t2, t3, t4),
        mem_decSols.mpr ⟨ht1, ht2, ht3, ht4, ?_, ?_, ?_, ?_⟩, ?_⟩
      · show slotOld t1 + slotOld t2 + slotOld t3 + slotOld t4 < 4
        have b1 := slotOld_le_one t1
        have b2 := slotOld_le_one t2
        have b3 := slotOld_le_one t3
        have b4 := slotOld_le_one t4
        by_contra hc
        exact hall ⟨o1 (by omega), o2 (by omega), o3 (by omega), o4 (by omega)⟩
      · show slotVal L t1 ≠ slotVal L t2
        rw [v1, v2]
        exact h12
      · show slotVal L t3 ≠ slotVal L t4
        rw [v3, v4]
        exact h34
      · show slotVal L t1 - slotVal L t2 - slotVal L t3 + slotVal L t4 = u
        rw [v1, v2, v3, v4]
        omega
      · show ((slotVal L t1, slotVal L t2), (slotVal L t3, slotVal L t4)) = ((x1, x2), (x3, x4))
        rw [v1, v2, v3, v4]
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 := card_image_le (s := decSols A L Ω' u) (f := fun s : Dec =>
    ((slotVal L s.1, slotVal L s.2.1), (slotVal L s.2.2.1, slotVal L s.2.2.2)))
  exact h1.trans (Nat.add_le_add_left h2 _)

/- ## 3. The split into the cases `(i, o)` -/

/-- The ten cases `(i, o)`: `1 ≤ i`, `i + o ≤ 4`. -/
def casePairs : Finset (ℕ × ℕ) :=
  {(1, 3), (1, 2), (1, 1), (1, 0), (2, 2), (2, 1), (2, 0), (3, 1), (3, 0), (4, 0)}

/-- **Every decorated solution is in exactly one case** (paper §6: "every pattern is in exactly
one case"); here the inequality that the proof needs. -/
theorem card_decSols_le (D : StageData) (Ω' : Finset (ℤ × ℤ)) (u : ℤ) :
    (decSols D.A D.L Ω' u).card ≤ ∑ p ∈ casePairs, caseCount D Ω' u p.1 p.2 := by
  classical
  have hsub : decSols D.A D.L Ω' u ⊆ casePairs.biUnion (fun p =>
      (decSols D.A D.L Ω' u).filter (fun s => s.cands.card = p.1 ∧ s.nOld = p.2)) := by
    intro s hs
    have hsol := (mem_decSols.mp hs).2.2.2.2
    have h1 := Dec.cands_card_pos hsol.1
    have h2 := Dec.cands_card_add_nOld_le s
    refine mem_biUnion.mpr ⟨(s.cands.card, s.nOld), ?_, mem_filter.mpr ⟨hs, rfl, rfl⟩⟩
    clear hsol hs
    generalize s.cands.card = i at *
    generalize s.nOld = o at *
    have hi : i ≤ 4 := by omega
    have ho : o ≤ 4 := by omega
    interval_cases i <;> interval_cases o <;> first | omega | decide
  exact (card_le_card hsub).trans card_biUnion_le

/-- The pairs of `casePairs`. -/
theorem mem_casePairs {i o : ℕ} : (i, o) ∈ casePairs ↔ 1 ≤ i ∧ i + o ≤ 4 := by
  constructor
  · intro h
    simp only [casePairs, mem_insert, mem_singleton, Prod.mk.injEq] at h
    omega
  · rintro ⟨h1, h2⟩
    have hi : i ≤ 4 := by omega
    have ho : o ≤ 4 := by omega
    interval_cases i <;> interval_cases o <;> first | omega | decide

/- ## 4. The values `u` with a decorated solution -/

/-- The values `u` for which a decorated solution over all candidates can exist. -/
def uRange (D : StageData) : Finset ℤ :=
  (slots D.A D.Cand ×ˢ slots D.A D.Cand ×ˢ slots D.A D.Cand ×ˢ slots D.A D.Cand).image
    (fun s : Dec => slotVal D.L s.1 - slotVal D.L s.2.1 - slotVal D.L s.2.2.1 + slotVal D.L s.2.2.2)

theorem mem_uRange_of_mem_decSols {D : StageData} {Ω' : Finset (ℤ × ℤ)} (hΩ : Ω' ⊆ D.Cand)
    {u : ℤ} {s : Dec} (hs : s ∈ decSols D.A D.L Ω' u) : u ∈ uRange D := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem_decSols.mp hs
  unfold uRange
  refine mem_image.mpr ⟨s, ?_, h5.2.2.2⟩
  simp only [mem_product]
  exact ⟨slots_mono hΩ h1, slots_mono hΩ h2, slots_mono hΩ h3, slots_mono hΩ h4⟩

/-- Outside `uRange` every case is empty. -/
theorem caseCount_eq_zero {D : StageData} {Ω' : Finset (ℤ × ℤ)} (hΩ : Ω' ⊆ D.Cand) {u : ℤ}
    (hu : u ∉ uRange D) (i o : ℕ) : caseCount D Ω' u i o = 0 := by
  unfold caseCount
  rw [card_eq_zero, filter_eq_empty_iff]
  intro s hs
  exact absurd (mem_uRange_of_mem_decSols hΩ hs) hu

/-- At most `(|A| + 2nW)⁴` values `u` have a decorated solution. -/
theorem uRange_card_le (D : StageData) : (uRange D).card ≤ (D.A.card + 2 * (D.n * D.Wn)) ^ 4 := by
  unfold uRange
  refine card_image_le.trans ?_
  rw [card_product, card_product, card_product, slots_card, thin_card_cand]
  exact le_of_eq (by ring)

/- ## 5. Tools for `ThinItem` -/

/-- A weighted sum of the bits is the sum of the weights of the kept candidates. -/
theorem wsum_kept (D : StageData) (ω : {c // c ∈ D.Cand} → Bool) (f : ℤ × ℤ → ℝ) :
    wsum (fun c : {c // c ∈ D.Cand} => f c.1) ω = ∑ c ∈ D.kept ω, f c := by
  unfold wsum StageData.kept
  rw [Finset.sum_map, selectedByBits, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rfl

/-- Finitely many items with the same failure probability give one item for the conjunction. -/
theorem thinItem_all {T : ThinParams} {σ ε : ℝ} {ι : Type} (s : Finset ι)
    (E : ι → StageData → Finset (ℤ × ℤ) → Prop) (h : ∀ j ∈ s, ThinItem T σ ε (E j)) :
    ThinItem T σ (s.card * ε) (fun D Ω' => ∀ j ∈ s, E j D Ω') := by
  classical
  intro C₁ hC
  choose N hN using fun j : {j // j ∈ s} => h j.1 j.2 C₁ hC
  refine ⟨s.sup (fun j => if hj : j ∈ s then N ⟨j, hj⟩ else 0), fun D hD hne => ?_⟩
  have hcov : ∀ ω, ¬ (∀ j ∈ s, E j D (D.kept ω)) → ∃ j ∈ s, ¬ E j D (D.kept ω) := by
    intro ω hω
    by_contra hno
    push Not at hno
    exact hω hno
  refine (thin_prob_union_le _ s (fun j ω => ¬ E j D (D.kept ω)) _ hcov).trans ?_
  have hterm : ∀ j ∈ s,
      (((D.thinLaw T.θ).probability (fun ω => ¬ E j D (D.kept ω)) : ℝ≥0) : ℝ) ≤ ε := by
    intro j hj
    refine hN ⟨j, hj⟩ D (hD.mono ?_) hne
    have h1 := Finset.le_sup (f := fun j => if hj : j ∈ s then N ⟨j, hj⟩ else 0) hj
    simpa [hj] using h1
  have h2 := Finset.sum_le_card_nsmul s _ ε hterm
  rwa [nsmul_eq_mul] at h2

/-- A property that holds for every outcome (for `N ≥ N*(C₁)`) is an item with every failure
probability `ε ≥ 0`. -/
theorem thinItem_of_forall {T : ThinParams} {σ ε : ℝ} (hε : 0 ≤ ε)
    {E : StageData → Finset (ℤ × ℤ) → Prop}
    (h : ∀ C₁ : ℝ, 0 < C₁ → ∃ Nstar : ℕ, ∀ D : StageData, D.Hyp C₁ Nstar σ → D.I.Nonempty →
      ∀ Ω' : Finset (ℤ × ℤ), Ω' ⊆ D.Cand → E D Ω') :
    ThinItem T σ ε E := by
  apply thinItem_of_bad_events
  intro C₁ hC
  obtain ⟨Nstar, hN⟩ := h C₁ hC
  refine ⟨Nstar, fun D hD hne => ⟨Unit, ∅, fun _ _ => False, ?_, by simpa using hε⟩⟩
  intro ω hω
  exact absurd (hN D hD hne _ (D.kept_subset ω)) hω

/-- A weaker property (on subsets of the candidates) is an item with the same probability. -/
theorem ThinItem.imp {T : ThinParams} {σ ε : ℝ} {E₁ E₂ : StageData → Finset (ℤ × ℤ) → Prop}
    (h : ThinItem T σ ε E₁) (himp : ∀ D Ω', Ω' ⊆ D.Cand → E₁ D Ω' → E₂ D Ω') :
    ThinItem T σ ε E₂ := by
  intro C₁ hC
  obtain ⟨Nstar, hN⟩ := h C₁ hC
  refine ⟨Nstar, fun D hD hne => le_trans ?_ (hN D hD hne)⟩
  have hmono : (D.thinLaw T.θ).probability (fun ω => ¬ E₂ D (D.kept ω)) ≤
      (D.thinLaw T.θ).probability (fun ω => ¬ E₁ D (D.kept ω)) :=
    (D.thinLaw T.θ).probability_mono
      (fun ω hω h1 => hω (himp D (D.kept ω) (D.kept_subset ω) h1))
  exact_mod_cast hmono

end T5

end Erdos1194Log
