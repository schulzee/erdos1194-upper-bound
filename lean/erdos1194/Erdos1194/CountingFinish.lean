import Erdos1194.Statements

/-!
# Erdős 1194, upper side: the counting finish (Lemma F, module S1)

Source: the proof of the Star Transversal Theorem, §8, Lemma F (no probability).

## Encoding

A partial transversal on a set `J` of classes is a **finset `T` of candidates** with
`T ⊆ S.cand`, `S.cl` injective on `T`, `T.image S.cl = J`, and no conflict inside `T`.
`S.cfPT J` is the finset of these sets (the set `𝒯(J)` of the paper).

## Results

* `StarSystem.cf_growth`: `(ℓ/2)·|𝒯(J)| ≤ |𝒯(J ∪ {d})|` (the claim of Lemma F).
* `StarSystem.cf_card_ge`: `(ℓ/2)^|J| ≤ |𝒯(J)|` for `J ⊆ S.classes`.
* `StarSystem.countingFinish_finset`: a conflict-free transversal as a finset (no hypothesis on
  the types).
* `countingFinish_of_nonempty`, `countingFinish_of_classes_nonempty`: the conclusion (a function
  `s : K → V`) when `V` is nonempty, or when `S.classes` is nonempty.
* `countingFinish : CountingFinish` (the frozen statement of version 3, with `[Nonempty V]`).
* `not_countingFinishV1`, `not_starTransversalTheoremV1`: the statements of version 2 (without
  `[Nonempty V]`) are false: for `V = Empty`, `K = Unit` and the empty star system all hypotheses
  hold, and there is no function `Unit → Empty`.
-/

namespace Erdos1194Log

open Finset

namespace StarSystem

variable {V K : Type} [DecidableEq V] [DecidableEq K] (S : StarSystem V K)

/- ### Partial transversals -/

/-- `𝒯(J)`: the conflict-free partial transversals on the set `J` of classes, as finsets of
candidates. -/
def cfPT (J : Finset K) : Finset (Finset V) :=
  S.cand.powerset.filter (fun T =>
    (∀ x ∈ T, ∀ y ∈ T, S.cl x = S.cl y → x = y) ∧ T.image S.cl = J ∧ ∀ R ∈ S.conf, ¬ R ⊆ T)

theorem cf_mem {J : Finset K} {T : Finset V} : T ∈ S.cfPT J ↔
    T ⊆ S.cand ∧ (∀ x ∈ T, ∀ y ∈ T, S.cl x = S.cl y → x = y) ∧ T.image S.cl = J ∧
      ∀ R ∈ S.conf, ¬ R ⊆ T := by
  unfold cfPT
  rw [mem_filter, mem_powerset]

theorem cf_mem_list {d : K} {c : V} : c ∈ S.list d ↔ c ∈ S.cand ∧ S.cl c = d := by
  unfold list
  rw [mem_filter]

/-- The empty set is the partial transversal on the empty set of classes. -/
theorem cf_empty_mem : (∅ : Finset V) ∈ S.cfPT ∅ := by
  rw [cf_mem]
  refine ⟨empty_subset _, ?_, image_empty _, ?_⟩
  · intro x hx
    exact absurd hx (notMem_empty x)
  · intro R hR hsub
    have h2 := (S.conf_card R hR).1
    rw [subset_empty.mp hsub, card_empty] at h2
    omega

/-- A member of a partial transversal on `J` has its class in `J`. -/
theorem cf_cl_mem {J : Finset K} {T : Finset V} (hT : T ∈ S.cfPT J) {y : V} (hy : y ∈ T) :
    S.cl y ∈ J := by
  obtain ⟨-, -, himg, -⟩ := S.cf_mem.mp hT
  rw [← himg]
  exact mem_image_of_mem _ hy

/-- Extension of a partial transversal by a candidate of a new class. -/
theorem cf_insert_mem {J : Finset K} {d : K} (hd : d ∉ J) {T : Finset V} (hT : T ∈ S.cfPT J)
    {c : V} (hc : c ∈ S.list d) (hgood : ∀ R ∈ S.conf, c ∈ R → ¬ R.erase c ⊆ T) :
    insert c T ∈ S.cfPT (insert d J) := by
  obtain ⟨hsub, hinj, himg, hfree⟩ := S.cf_mem.mp hT
  obtain ⟨hcc, hcd⟩ := S.cf_mem_list.mp hc
  have hnot : ∀ y ∈ T, S.cl y ≠ d := by
    intro y hy h
    exact hd (h ▸ S.cf_cl_mem hT hy)
  rw [cf_mem]
  refine ⟨insert_subset hcc hsub, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases mem_insert.mp hx with hx | hx
    · rcases mem_insert.mp hy with hy | hy
      · rw [hx, hy]
      · rw [hx] at hxy
        exact absurd (hxy.symm.trans hcd) (hnot y hy)
    · rcases mem_insert.mp hy with hy | hy
      · rw [hy] at hxy
        exact absurd (hxy.trans hcd) (hnot x hx)
      · exact hinj x hx y hy hxy
  · rw [image_insert, himg, hcd]
  · intro R hR hRs
    by_cases hcR : c ∈ R
    · exact hgood R hR hcR (subset_insert_iff.mp hRs)
    · exact hfree R hR ((subset_insert_iff_of_notMem hcR).mp hRs)

/-- Removal of a subset `Q` of a partial transversal: the rest is a partial transversal on the
other classes. -/
theorem cf_sdiff_mem {J : Finset K} {T Q : Finset V} (hT : T ∈ S.cfPT J) (hQ : Q ⊆ T) :
    T \ Q ∈ S.cfPT (J \ Q.image S.cl) := by
  obtain ⟨hsub, hinj, himg, hfree⟩ := S.cf_mem.mp hT
  rw [cf_mem]
  refine ⟨sdiff_subset.trans hsub, ?_, ?_, ?_⟩
  · intro x hx y hy
    exact hinj x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1
  · ext e
    rw [mem_image, mem_sdiff]
    constructor
    · rintro ⟨x, hx, hxe⟩
      obtain ⟨hxT, hxQ⟩ := mem_sdiff.mp hx
      refine ⟨hxe ▸ S.cf_cl_mem hT hxT, ?_⟩
      intro hF
      obtain ⟨q, hq, hqx⟩ := mem_image.mp hF
      have hqx' : q = x := hinj q (hQ hq) x hxT (hqx.trans hxe.symm)
      exact hxQ (hqx' ▸ hq)
    · rintro ⟨heJ, heF⟩
      rw [← himg] at heJ
      obtain ⟨x, hxT, hxe⟩ := mem_image.mp heJ
      refine ⟨x, mem_sdiff.mpr ⟨hxT, fun hxQ => heF ?_⟩, hxe⟩
      rw [← hxe]
      exact mem_image_of_mem _ hxQ
  · intro R hR hRs
    exact hfree R hR (hRs.trans sdiff_subset)

/-- The partial transversals on `J` that contain `Q` inject into the partial transversals on
`J` without the classes of `Q`. -/
theorem cf_card_superset_le (J : Finset K) (Q : Finset V) :
    ((S.cfPT J).filter (fun T => Q ⊆ T)).card ≤ (S.cfPT (J \ Q.image S.cl)).card := by
  refine card_le_card_of_injOn (fun T => T \ Q) ?_ ?_
  · intro T hT
    have hT' : T ∈ (S.cfPT J).filter (fun T => Q ⊆ T) := hT
    obtain ⟨h1, h2⟩ := mem_filter.mp hT'
    exact S.cf_sdiff_mem h1 h2
  · intro T hT T' hT' h
    have h1 : T ∈ (S.cfPT J).filter (fun T => Q ⊆ T) := hT
    have h2 : T' ∈ (S.cfPT J).filter (fun T => Q ⊆ T) := hT'
    have e1 : T \ Q ∪ Q = T := sdiff_union_of_subset (mem_filter.mp h1).2
    have e2 : T' \ Q ∪ Q = T' := sdiff_union_of_subset (mem_filter.mp h2).2
    have h' : T \ Q = T' \ Q := h
    calc T = T \ Q ∪ Q := e1.symm
      _ = T' \ Q ∪ Q := by rw [h']
      _ = T' := e2

/- ### The induction step -/

/-- Induction hypothesis of Lemma F for the set `J`: the growth bound for all smaller sets. -/
def cfIH (ℓ : ℕ) (J : Finset K) : Prop :=
  ∀ J' : Finset K, J'.card < J.card → ∀ e : K, e ∈ J → e ∉ J' → J' ⊆ J →
    ((ℓ : ℝ) / 2) * (S.cfPT J').card ≤ (S.cfPT (insert e J')).card

/-- The induction hypothesis applied `|F|` times: `(ℓ/2)^|F|·|𝒯(J ∖ F)| ≤ |𝒯(J)|`. -/
theorem cf_remove {ℓ : ℕ} {J : Finset K} (IH : S.cfIH ℓ J) (F : Finset K) (hF : F ⊆ J) :
    ((ℓ : ℝ) / 2) ^ F.card * (S.cfPT (J \ F)).card ≤ (S.cfPT J).card := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert e F' he ih =>
    have heJ : e ∈ J := hF (mem_insert_self e F')
    have hF' : F' ⊆ J := (subset_insert e F').trans hF
    have hnot : e ∉ J \ insert e F' := by
      intro h
      exact (mem_sdiff.mp h).2 (mem_insert_self e F')
    have hlt : (J \ insert e F').card < J.card := by
      apply card_lt_card
      refine ⟨sdiff_subset, fun h => hnot (h heJ)⟩
    have hins : insert e (J \ insert e F') = J \ F' := by
      ext x
      simp only [mem_insert, mem_sdiff]
      constructor
      · rintro (hx | ⟨hx, hx'⟩)
        · rw [hx]
          exact ⟨heJ, he⟩
        · exact ⟨hx, fun h => hx' (Or.inr h)⟩
      · rintro ⟨hx, hx'⟩
        by_cases hxe : x = e
        · exact Or.inl hxe
        · exact Or.inr ⟨hx, fun h => h.elim hxe hx'⟩
    have h1 := IH (J \ insert e F') hlt e heJ hnot sdiff_subset
    rw [hins] at h1
    have h2 := ih hF'
    rw [card_insert_of_notMem he, pow_succ]
    have hpos : (0 : ℝ) ≤ ((ℓ : ℝ) / 2) ^ F'.card := by positivity
    calc ((ℓ : ℝ) / 2) ^ F'.card * ((ℓ : ℝ) / 2) * (S.cfPT (J \ insert e F')).card
        = ((ℓ : ℝ) / 2) ^ F'.card * (((ℓ : ℝ) / 2) * (S.cfPT (J \ insert e F')).card) := by ring
      _ ≤ ((ℓ : ℝ) / 2) ^ F'.card * (S.cfPT (J \ F')).card :=
          mul_le_mul_of_nonneg_left h1 hpos
      _ ≤ (S.cfPT J).card := h2

/-- For a conflict `R` through `c`: at most the fraction `(2/ℓ)^(|R|-1)` of the partial
transversals on `J` contains `R ∖ {c}`. -/
theorem cf_bad_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {J : Finset K} (IH : S.cfIH ℓ J) {R : Finset V} {c : V}
    (hc : c ∈ R) :
    (((S.cfPT J).filter (fun T => R.erase c ⊆ T)).card : ℝ) ≤
      (2 / (ℓ : ℝ)) ^ (R.card - 1) * (S.cfPT J).card := by
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  rcases Finset.eq_empty_or_nonempty ((S.cfPT J).filter (fun T => R.erase c ⊆ T)) with h0 | ⟨T, hT⟩
  · rw [h0, card_empty, Nat.cast_zero]
    positivity
  · obtain ⟨hTJ, hQT⟩ := mem_filter.mp hT
    obtain ⟨hsub, hinj, himg, hfree⟩ := S.cf_mem.mp hTJ
    have hFJ : (R.erase c).image S.cl ⊆ J := by
      rw [← himg]
      exact image_subset_image hQT
    have hcard : ((R.erase c).image S.cl).card = R.card - 1 := by
      rw [card_image_of_injOn, card_erase_of_mem hc]
      intro x hx y hy hxy
      exact hinj x (hQT (mem_coe.mp hx)) y (hQT (mem_coe.mp hy)) hxy
    have h1 := S.cf_card_superset_le J (R.erase c)
    have h2 := S.cf_remove IH _ hFJ
    rw [hcard] at h2
    have h1' : (((S.cfPT J).filter (fun T => R.erase c ⊆ T)).card : ℝ) ≤
        (S.cfPT (J \ (R.erase c).image S.cl)).card := by exact_mod_cast h1
    have hinv : (2 / (ℓ : ℝ)) ^ (R.card - 1) * ((ℓ : ℝ) / 2) ^ (R.card - 1) = 1 := by
      have h21 : 2 / (ℓ : ℝ) * ((ℓ : ℝ) / 2) = 1 := by field_simp
      rw [← mul_pow, h21, one_pow]
    calc (((S.cfPT J).filter (fun T => R.erase c ⊆ T)).card : ℝ)
        ≤ (S.cfPT (J \ (R.erase c).image S.cl)).card := h1'
      _ = (2 / (ℓ : ℝ)) ^ (R.card - 1) *
            (((ℓ : ℝ) / 2) ^ (R.card - 1) * (S.cfPT (J \ (R.erase c).image S.cl)).card) := by
          rw [← mul_assoc, hinv, one_mul]
      _ ≤ (2 / (ℓ : ℝ)) ^ (R.card - 1) * (S.cfPT J).card :=
          mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The partial transversals on `J` that the candidate `c` extends without a conflict. -/
def cfGood (J : Finset K) (c : V) : Finset (Finset V) :=
  (S.cfPT J).filter (fun T => ∀ R ∈ S.conf, c ∈ R → ¬ R.erase c ⊆ T)

/-- At least one half of the partial transversals on `J` is extended by `c` without conflict. -/
theorem cf_good_ge {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {J : Finset K} (IH : S.cfIH ℓ J) {c : V}
    (hw : ∑ R ∈ S.conf.filter (fun R => c ∈ R), (2 / (ℓ : ℝ)) ^ (R.card - 1) ≤ 1 / 2) :
    ((S.cfPT J).card : ℝ) / 2 ≤ (S.cfGood J c).card := by
  have hsplit : (S.cfGood J c).card +
      ((S.cfPT J).filter (fun T => ¬ ∀ R ∈ S.conf, c ∈ R → ¬ R.erase c ⊆ T)).card =
      (S.cfPT J).card := by
    unfold cfGood
    exact card_filter_add_card_filter_not _
  have hbad : ((S.cfPT J).filter (fun T => ¬ ∀ R ∈ S.conf, c ∈ R → ¬ R.erase c ⊆ T)) ⊆
      (S.conf.filter (fun R => c ∈ R)).biUnion
        (fun R => (S.cfPT J).filter (fun T => R.erase c ⊆ T)) := by
    intro T hT
    obtain ⟨hTJ, hn⟩ := mem_filter.mp hT
    push Not at hn
    obtain ⟨R, hR, hcR, hsub⟩ := hn
    exact mem_biUnion.mpr ⟨R, mem_filter.mpr ⟨hR, hcR⟩, mem_filter.mpr ⟨hTJ, hsub⟩⟩
  have hb1 : (((S.cfPT J).filter
      (fun T => ¬ ∀ R ∈ S.conf, c ∈ R → ¬ R.erase c ⊆ T)).card : ℝ) ≤
      ∑ R ∈ S.conf.filter (fun R => c ∈ R),
        (((S.cfPT J).filter (fun T => R.erase c ⊆ T)).card : ℝ) := by
    have h := (card_le_card hbad).trans card_biUnion_le
    exact_mod_cast h
  have hb2 : ∑ R ∈ S.conf.filter (fun R => c ∈ R),
      (((S.cfPT J).filter (fun T => R.erase c ⊆ T)).card : ℝ) ≤
      ∑ R ∈ S.conf.filter (fun R => c ∈ R),
        (2 / (ℓ : ℝ)) ^ (R.card - 1) * (S.cfPT J).card :=
    sum_le_sum (fun R hR => S.cf_bad_le hℓ IH (mem_filter.mp hR).2)
  rw [← sum_mul] at hb2
  have hb3 : (∑ R ∈ S.conf.filter (fun R => c ∈ R), (2 / (ℓ : ℝ)) ^ (R.card - 1)) *
      ((S.cfPT J).card : ℝ) ≤ 1 / 2 * (S.cfPT J).card :=
    mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)
  have hs : ((S.cfGood J c).card : ℝ) +
      (((S.cfPT J).filter (fun T => ¬ ∀ R ∈ S.conf, c ∈ R → ¬ R.erase c ⊆ T)).card : ℝ) =
      (S.cfPT J).card := by exact_mod_cast hsplit
  linarith

/-- The step of Lemma F: `(ℓ/2)·|𝒯(J)| ≤ |𝒯(J ∪ {d})|`, from the induction hypothesis for `J`. -/
theorem cf_step {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hw : ∀ c ∈ S.cand,
      ∑ R ∈ S.conf.filter (fun R => c ∈ R), (2 / (ℓ : ℝ)) ^ (R.card - 1) ≤ 1 / 2)
    {J : Finset K} (IH : S.cfIH ℓ J) {d : K} (hd : d ∉ J) (hL : ℓ ≤ (S.list d).card) :
    ((ℓ : ℝ) / 2) * (S.cfPT J).card ≤ (S.cfPT (insert d J)).card := by
  have hP : ((S.list d).sigma (fun c => S.cfGood J c)).card ≤ (S.cfPT (insert d J)).card := by
    refine card_le_card_of_injOn (fun p => insert p.1 p.2) ?_ ?_
    · intro p hp
      have hp' : p ∈ (S.list d).sigma (fun c => S.cfGood J c) := hp
      obtain ⟨h1, h2⟩ := mem_sigma.mp hp'
      unfold cfGood at h2
      obtain ⟨h3, h4⟩ := mem_filter.mp h2
      exact S.cf_insert_mem hd h3 h1 h4
    · rintro ⟨c, T⟩ hp ⟨c', T'⟩ hp' h
      have hp1 : (⟨c, T⟩ : Σ _ : V, Finset V) ∈ (S.list d).sigma (fun c => S.cfGood J c) := hp
      have hp2 : (⟨c', T'⟩ : Σ _ : V, Finset V) ∈ (S.list d).sigma (fun c => S.cfGood J c) := hp'
      obtain ⟨h1, h2⟩ := mem_sigma.mp hp1
      obtain ⟨h1', h2'⟩ := mem_sigma.mp hp2
      have hT : T ∈ S.cfPT J := by
        unfold cfGood at h2
        exact (mem_filter.mp h2).1
      have hT' : T' ∈ S.cfPT J := by
        unfold cfGood at h2'
        exact (mem_filter.mp h2').1
      have hcd : S.cl c = d := (S.cf_mem_list.mp h1).2
      have hcd' : S.cl c' = d := (S.cf_mem_list.mp h1').2
      have hcT : c ∉ T := fun hc => hd (hcd ▸ S.cf_cl_mem hT hc)
      have hcT' : c' ∉ T' := fun hc => hd (hcd' ▸ S.cf_cl_mem hT' hc)
      have h' : insert c T = insert c' T' := h
      have hcc : c = c' := by
        have hmem : c ∈ insert c' T' := h' ▸ mem_insert_self c T
        rcases mem_insert.mp hmem with hc | hc
        · exact hc
        · exact absurd (hcd ▸ S.cf_cl_mem hT' hc) hd
      subst hcc
      have hTT : T = T' := by
        rw [← erase_insert hcT, h', erase_insert hcT']
      subst hTT
      rfl
  have hsum : ((S.list d).card : ℝ) * (((S.cfPT J).card : ℝ) / 2) ≤
      ∑ c ∈ S.list d, ((S.cfGood J c).card : ℝ) := by
    calc ((S.list d).card : ℝ) * (((S.cfPT J).card : ℝ) / 2)
        = ∑ _c ∈ S.list d, (((S.cfPT J).card : ℝ) / 2) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ S.list d, ((S.cfGood J c).card : ℝ) :=
          sum_le_sum (fun c hc => S.cf_good_ge hℓ IH (hw c (S.cf_mem_list.mp hc).1))
  have hcs : (((S.list d).sigma (fun c => S.cfGood J c)).card : ℝ) =
      ∑ c ∈ S.list d, ((S.cfGood J c).card : ℝ) := by
    rw [card_sigma]
    push_cast
    rfl
  have hP' : (((S.list d).sigma (fun c => S.cfGood J c)).card : ℝ) ≤
      (S.cfPT (insert d J)).card := by exact_mod_cast hP
  have hL' : (ℓ : ℝ) ≤ (S.list d).card := by exact_mod_cast hL
  have hN : (0 : ℝ) ≤ ((S.cfPT J).card : ℝ) / 2 := by positivity
  have hmul : (ℓ : ℝ) * (((S.cfPT J).card : ℝ) / 2) ≤
      ((S.list d).card : ℝ) * (((S.cfPT J).card : ℝ) / 2) :=
    mul_le_mul_of_nonneg_right hL' hN
  calc ((ℓ : ℝ) / 2) * (S.cfPT J).card = (ℓ : ℝ) * (((S.cfPT J).card : ℝ) / 2) := by ring
    _ ≤ ((S.list d).card : ℝ) * (((S.cfPT J).card : ℝ) / 2) := hmul
    _ ≤ ∑ c ∈ S.list d, ((S.cfGood J c).card : ℝ) := hsum
    _ = (((S.list d).sigma (fun c => S.cfGood J c)).card : ℝ) := hcs.symm
    _ ≤ (S.cfPT (insert d J)).card := hP'

/- ### Lemma F -/

/-- The claim of Lemma F: `(ℓ/2)·|𝒯(J)| ≤ |𝒯(J ∪ {d})|` for `J ⊆ classes`, `d ∈ classes ∖ J`. -/
theorem cf_growth {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hlist : ∀ d ∈ S.classes, ℓ ≤ (S.list d).card)
    (hw : ∀ c ∈ S.cand,
      ∑ R ∈ S.conf.filter (fun R => c ∈ R), (2 / (ℓ : ℝ)) ^ (R.card - 1) ≤ 1 / 2) :
    ∀ n : ℕ, ∀ J : Finset K, J.card ≤ n → J ⊆ S.classes → ∀ d ∈ S.classes, d ∉ J →
      ((ℓ : ℝ) / 2) * (S.cfPT J).card ≤ (S.cfPT (insert d J)).card := by
  intro n
  induction n with
  | zero =>
    intro J hJ hJc d hd hdJ
    refine S.cf_step hℓ hw ?_ hdJ (hlist d hd)
    intro J' h
    omega
  | succ n ih =>
    intro J hJ hJc d hd hdJ
    refine S.cf_step hℓ hw ?_ hdJ (hlist d hd)
    intro J' h e heJ heJ' hJ'
    exact ih J' (by omega) (hJ'.trans hJc) e (hJc heJ) heJ'

/-- `(ℓ/2)^|J| ≤ |𝒯(J)|` for every set `J` of classes. -/
theorem cf_card_ge {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hlist : ∀ d ∈ S.classes, ℓ ≤ (S.list d).card)
    (hw : ∀ c ∈ S.cand,
      ∑ R ∈ S.conf.filter (fun R => c ∈ R), (2 / (ℓ : ℝ)) ^ (R.card - 1) ≤ 1 / 2)
    (J : Finset K) (hJ : J ⊆ S.classes) :
    ((ℓ : ℝ) / 2) ^ J.card ≤ (S.cfPT J).card := by
  induction J using Finset.induction_on with
  | empty =>
    have h : 0 < (S.cfPT ∅).card := card_pos.mpr ⟨∅, S.cf_empty_mem⟩
    have h' : (1 : ℝ) ≤ (S.cfPT ∅).card := by exact_mod_cast h
    simpa using h'
  | insert d J hd ih =>
    have hJ' : J ⊆ S.classes := (subset_insert d J).trans hJ
    have h1 := S.cf_growth hℓ hlist hw J.card J le_rfl hJ' d (hJ (mem_insert_self d J)) hd
    have h2 := ih hJ'
    have hpos : (0 : ℝ) ≤ (ℓ : ℝ) / 2 := by positivity
    rw [card_insert_of_notMem hd, pow_succ]
    calc ((ℓ : ℝ) / 2) ^ J.card * ((ℓ : ℝ) / 2) = ((ℓ : ℝ) / 2) * ((ℓ : ℝ) / 2) ^ J.card := by ring
      _ ≤ ((ℓ : ℝ) / 2) * (S.cfPT J).card := mul_le_mul_of_nonneg_left h2 hpos
      _ ≤ (S.cfPT (insert d J)).card := h1

/-- **Lemma F, finset form.**  There is a set `T` of candidates with exactly one member in each
class of `S.classes` and no conflict inside.  No hypothesis on the types `V`, `K`. -/
theorem countingFinish_finset (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (hlist : ∀ d ∈ S.classes, ℓ ≤ (S.list d).card)
    (hw : ∀ c ∈ S.cand,
      ∑ R ∈ S.conf.filter (fun R => c ∈ R), (2 / (ℓ : ℝ)) ^ (R.card - 1) ≤ 1 / 2) :
    ∃ T : Finset V, T ⊆ S.cand ∧ (∀ x ∈ T, ∀ y ∈ T, S.cl x = S.cl y → x = y) ∧
      T.image S.cl = S.classes ∧ ∀ R ∈ S.conf, ¬ R ⊆ T := by
  have h := S.cf_card_ge hℓ hlist hw S.classes (Subset.refl _)
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hpos : (0 : ℝ) < (S.cfPT S.classes).card := lt_of_lt_of_le (by positivity) h
  have hpos' : 0 < (S.cfPT S.classes).card := by exact_mod_cast hpos
  obtain ⟨T, hT⟩ := card_pos.mp hpos'
  exact ⟨T, S.cf_mem.mp hT⟩

/-- A finset transversal gives a function transversal when `V` is nonempty. -/
theorem cf_transversal_of_finset [Nonempty V] {T : Finset V} (hsub : T ⊆ S.cand)
    (himg : T.image S.cl = S.classes) (hfree : ∀ R ∈ S.conf, ¬ R ⊆ T) :
    ∃ s : K → V, S.IsGoodTransversal s := by
  classical
  have hex : ∀ d ∈ S.classes, ∃ c ∈ T, S.cl c = d := by
    intro d hd
    rw [← himg] at hd
    exact mem_image.mp hd
  refine ⟨fun d => if h : ∃ c ∈ T, S.cl c = d then h.choose else Classical.arbitrary V, ?_, ?_⟩
  · intro d hd
    have h := hex d hd
    rw [cf_mem_list]
    simp only [dif_pos h]
    exact ⟨hsub h.choose_spec.1, h.choose_spec.2⟩
  · intro R hR hRs
    apply hfree R hR
    intro x hx
    obtain ⟨d, hd, hdx⟩ := mem_image.mp (hRs hx)
    have h := hex d hd
    simp only [dif_pos h] at hdx
    rw [← hdx]
    exact h.choose_spec.1

end StarSystem

/- ### The counting finish in function form -/

/-- **Lemma F (counting finish)** for a nonempty type of candidates: the conclusion of
`CountingFinish`. -/
theorem countingFinish_of_nonempty {V K : Type} [DecidableEq V] [DecidableEq K] [Nonempty V]
    (S : StarSystem V K) (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (hlist : ∀ d ∈ S.classes, ℓ ≤ (S.list d).card)
    (hw : ∀ c ∈ S.cand,
      ∑ R ∈ S.conf.filter (fun R => c ∈ R), (2 / (ℓ : ℝ)) ^ (R.card - 1) ≤ 1 / 2) :
    ∃ s : K → V, S.IsGoodTransversal s := by
  obtain ⟨T, hsub, -, himg, hfree⟩ := S.countingFinish_finset ℓ hℓ hlist hw
  exact S.cf_transversal_of_finset hsub himg hfree

/-- **Lemma F (counting finish)** for a nonempty set of classes (then `V` is nonempty). -/
theorem countingFinish_of_classes_nonempty {V K : Type} [DecidableEq V] [DecidableEq K]
    (S : StarSystem V K) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hne : S.classes.Nonempty)
    (hlist : ∀ d ∈ S.classes, ℓ ≤ (S.list d).card)
    (hw : ∀ c ∈ S.cand,
      ∑ R ∈ S.conf.filter (fun R => c ∈ R), (2 / (ℓ : ℝ)) ^ (R.card - 1) ≤ 1 / 2) :
    ∃ s : K → V, S.IsGoodTransversal s := by
  obtain ⟨d, hd⟩ := hne
  have hcard : 0 < (S.list d).card := lt_of_lt_of_le hℓ (hlist d hd)
  obtain ⟨c, -⟩ := card_pos.mp hcard
  have : Nonempty V := ⟨c⟩
  exact countingFinish_of_nonempty S ℓ hℓ hlist hw

/-- Module S1: the counting finish (Lemma F). -/
theorem countingFinish : CountingFinish := by
  intro V K _ _ _ S ℓ hℓ hlist hw
  exact countingFinish_of_nonempty S ℓ hℓ hlist hw

/- ### Record: the statements of version 2 (without `[Nonempty V]`) are false -/

/-- `CountingFinish` as it was frozen in version 2 (no `[Nonempty V]`).  False. -/
def CountingFinishV1 : Prop :=
  ∀ (V K : Type) [DecidableEq V] [DecidableEq K] (S : StarSystem V K) (ℓ : ℕ), 1 ≤ ℓ →
    (∀ d ∈ S.classes, ℓ ≤ (S.list d).card) →
    (∀ c ∈ S.cand, ∑ R ∈ S.conf.filter (fun R => c ∈ R), (2 / (ℓ : ℝ)) ^ (R.card - 1) ≤ 1 / 2) →
    ∃ s : K → V, S.IsGoodTransversal s

/-- `StarTransversalTheorem` as it was frozen in version 2 (no `[Nonempty V]`).  False. -/
def StarTransversalTheoremV1 : Prop :=
  ∀ k a : ℕ, ∃ α : ℝ, 0 < α ∧ ∃ ℓ₀ : ℕ,
    ∀ (V K : Type) [DecidableEq V] [DecidableEq K] (S : StarSystem V K) (ℓ : ℕ),
      S.Admissible k a α ℓ₀ ℓ → ∃ s : K → V, S.IsGoodTransversal s

/-- The empty star system on `V = Empty`, `K = Unit`. -/
def cfEmptySystem : StarSystem Empty Unit where
  cl := fun _ => ()
  cand := ∅
  classes := ∅
  conf := ∅
  conf_sub := by simp
  conf_card := by simp
  conf_inj := by simp

/-- `CountingFinishV1` is false: for `V = Empty`, `K = Unit`
and the empty star system all hypotheses hold, but there is no function `Unit → Empty`. -/
theorem not_countingFinishV1 : ¬ CountingFinishV1 := by
  intro h
  obtain ⟨s, -⟩ := h Empty Unit cfEmptySystem 1 le_rfl (by simp [cfEmptySystem])
    (by simp [cfEmptySystem])
  exact (s ()).elim

/-- `StarTransversalTheoremV1` is false for the same reason. -/
theorem not_starTransversalTheoremV1 : ¬ StarTransversalTheoremV1 := by
  intro h
  obtain ⟨α, -, ℓ₀, h⟩ := h 0 0
  have hadm : cfEmptySystem.Admissible 0 0 α ℓ₀ ℓ₀ := by
    refine ⟨le_rfl, by simp [cfEmptySystem], by simp [cfEmptySystem], by simp [cfEmptySystem],
      ?_, by simp [cfEmptySystem], by simp [cfEmptySystem]⟩
    intro T _ _
    simp [StarSystem.codeg, cfEmptySystem]
  obtain ⟨s, -⟩ := h Empty Unit cfEmptySystem ℓ₀ hadm
  exact (s ()).elim

end Erdos1194Log
